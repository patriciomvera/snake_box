import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136349911810076) (lf 90119) (lf 90119)) (lf 1384489) (lf 7315628109) (lf 134706483716307)) (node (node (lf 87420906365063) (lf 133053121708086) (lf 87420906365063) (lf 87420906365063)) (lf 132503030800529) (lf 7852433491) (lf 3293467)) (node (lf 100615582834823) (lf 94300641405253634983526424) (lf 105180088500219139439820828) (lf 3457359)) (node (lf 18144022454287) (lf 56630687899719) (lf 136905372803273) (lf 3408249))) (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 113813078204559) (lf 136905641320661)) (node (node (lf 720655664502898824) (lf 786499) (lf 720655664502898824) (lf 720655664502898824)) (lf 133603213598867) (lf 12617996333166656798742) (lf 3309863)) (node (lf 720660063086346376) (lf 103916399648939) (lf 12986944728738600517664) (lf 3211609)) (node (lf 2214846489) (lf 118211393151111) (lf 129207851638955) (lf 3473791))) (node (node (node (lf 1812062219) (lf 15436374118) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 62128917192721) (lf 16712106168)) (node (node (lf 10403111059) (lf 15369683030) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 53332287332377) (lf 3211577)) (node (lf 85232590957988797898440714) (lf 103916332548268) (lf 1892455) (lf 3539297)) (node (lf 1335331) (lf 15638012041) (lf 13429734148749316948012) (lf 128652524994576))) (node (node (node (lf 86321394720907) (lf 1876142) (lf 86321394720907) (lf 86321394720907)) (lf 11745452199) (lf 133605092925651) (lf 3285391)) (node (node (lf 47830836387863) (lf 16107044960) (lf 47830836387863) (lf 47830836387863)) (lf 101717107859607) (lf 120410617757850) (lf 3227973)) (node (lf 8043618172539944263818) (lf 581699) (lf 1908841) (lf 3285391)) (node (lf 1876141) (lf 129207314784459) (lf 1657386792259289136) (lf 128653061865496)))) (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 15906480269) (lf 134156727894194)) (node (node (lf 113810124972175) (lf 117660227125306) (lf 113810124972175) (lf 113810124972175)) (lf 32439284424723) (lf 7852499029) (lf 3440927)) (node (lf 118209782145171) (lf 136901614280857) (lf 6510338079) (lf 3244369)) (node (lf 10551960966121102983182) (lf 56630151012359) (lf 9150634525732254580904) (lf 3187075))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 10994520700901422022666) (lf 113813011087502) (lf 1103514964915290292)) (node (node (lf 792721505079361672) (lf 16241279043) (lf 792721505079361672) (lf 792721505079361672)) (lf 3825639475) (lf 14430126230) (lf 3326251)) (node (lf 828750302635262088) (lf 102816351084699) (lf 63229100089443) (lf 3440987)) (node (lf 6509830175) (lf 1035941177416278150) (lf 129758144315562) (lf 85771570872336))) (node (node (node (lf 5033385995) (lf 16107462768) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 1728595) (lf 7852630077)) (node (node (lf 14161240211) (lf 133055269191766) (lf 14161240211) (lf 14161240211)) (lf 31339772796967) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 102814874558611) (lf 1499311) (lf 1612345848116297798) (lf 3359079)) (node (lf 811043) (lf 58829174317131) (lf 132507057627309) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 16241770610) (lf 112711552966797) (lf 112711552966797)) (lf 3288702993) (lf 133604958691475) (lf 3449251)) (node (node (lf 47832446984211) (lf 16242221170) (lf 47832446984211) (lf 47832446984211)) (lf 1515577) (lf 120410617757850) (lf 3162439)) (node (lf 33537319477261) (lf 630857) (lf 66527500755017) (lf 3482023)) (node (lf 56628540137479) (lf 120410416439435) (lf 16175169712) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 117658348077086) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 44535523139599) (lf 8121131123)) (node (node (lf 113810124955783) (lf 126456320278586) (lf 113810124955783) (lf 113810124955783)) (lf 92484965266054652776169490) (lf 134154714497172) (lf 3195173)) (node (lf 6715326495144419672198) (lf 33539064422427) (lf 6376054863) (lf 3277139)) (node (lf 10805829775) (lf 98531217821732469624815622) (lf 59930564976683) (lf 3416479))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 62127843434569) (lf 66528305946681)) (node (node (lf 5570224147) (lf 13825212494) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 53332287348821) (lf 3277107)) (node (lf 50031738724379) (lf 4094124061) (lf 133606435250403) (lf 3244381)) (node (lf 2214797329) (lf 5973286983) (lf 7584194667) (lf 11678122000))) (node (node (node (lf 13624254603) (lf 16644333688) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 63228026216531) (lf 208914994659388)) (node (node (lf 99516071190675) (lf 126458467762266) (lf 99516071190675) (lf 99516071190675)) (lf 1396146674501828630) (lf 51133398212635) (lf 3408193)) (node (lf 120409073885339) (lf 4094107697) (lf 128108608643271) (lf 3178857)) (node (lf 1859747) (lf 58829174300683) (lf 1974385) (lf 11678187544))) (node (node (node (lf 17043571204103) (lf 113261912113206) (lf 17043571204103) (lf 17043571204103)) (lf 7583703057) (lf 133605361344659) (lf 3383707)) (node (node (lf 47832446984199) (lf 133056342933606) (lf 47832446984199) (lf 47832446984199)) (lf 3825655833) (lf 6241869909) (lf 3424585)) (node (lf 6936696433977169445004) (lf 1745097) (lf 13282160193960348811304) (lf 3391859)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 64329148555347) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 126454441230366) (lf 1543626759) (lf 1543626759)) (lf 12416589993) (lf 100948774286038799349235726) (lf 7852679221)) (node (node (lf 26940249612303) (lf 136351925076026) (lf 26940249612303) (lf 26940249612303)) (lf 133603213615283) (lf 48934106488855) (lf 3326245)) (node (lf 84122774184073) (lf 1414163272303001626) (lf 53332555800609) (lf 3424599)) (node (lf 720663361889681550) (lf 127008023060679) (lf 1630362445917274154) (lf 3359103))) (node (node (node (lf 92919001391241) (lf 14631067738) (lf 92919001391241) (lf 92919001391241)) (lf 8633913990596238000266) (lf 62128917192781) (lf 1693419988130136120)) (node (node (lf 10134659219) (lf 133054732320846) (lf 10134659219) (lf 10134659219)) (lf 12148170901) (lf 53332287348761) (lf 3408183)) (node (lf 50029859659787) (lf 4094124061) (lf 1876195) (lf 3408225)) (node (lf 88521357631633) (lf 7047159881) (lf 7315742765) (lf 113259361976336))) (node (node (node (lf 11476885643) (lf 13825851470) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 102157552558725185994768402) (lf 3187075)) (node (node (lf 117110136348821) (lf 136354072559706) (lf 117110136348821) (lf 117110136348821)) (lf 101717107957927) (lf 12765570287955624935450) (lf 3522881)) (node (lf 120409073868947) (lf 175925887434800) (lf 127558852821190) (lf 3391851)) (node (lf 1482915) (lf 99740291233316286277107722) (lf 62129454063665) (lf 117657945423896))) (node (node (node (lf 9961593089371192508422) (lf 15369420854) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524493969) (lf 1089990970819895442) (lf 3211543)) (node (node (lf 118207768879251) (lf 136355146301546) (lf 118207768879251) (lf 118207768879251)) (lf 3825639449) (lf 53332555767837) (lf 3342667)) (node (lf 846763051944411276) (lf 1630279) (lf 132506789404873) (lf 3309941)) (node (lf 127005875298439) (lf 6241755211) (lf 1666395641519816786) (lf 119857237147676))))) (node (node (node (node (node (lf 155655) (lf 10603487262) (lf 155655) (lf 155655)) (lf 3288670247) (lf 100344827939109294114947084) (lf 134706483716275)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 6241853525) (lf 3490077)) (node (lf 118207768879239) (lf 101717107974297) (lf 6510338139) (lf 3490127)) (node (lf 18144022421519) (lf 56629748359175) (lf 136905372803241) (lf 3424633))) (node (node (node (lf 4765048839) (lf 1425443) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 13893189830) (lf 136905641320629)) (node (node (lf 792713258540826760) (lf 15435874371) (lf 792713258540826760) (lf 792713258540826760)) (lf 6863008549520194945170) (lf 12617996332616565440534) (lf 3162411)) (node (lf 828750302635278484) (lf 12550824107) (lf 12986944728738600452128) (lf 3342681)) (node (lf 53328528793625) (lf 127007486173319) (lf 129758144512202) (lf 3506559))) (node (node (node (lf 2885804043) (lf 15704342563) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 101553310987325458780586000) (lf 136905574121656)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 66526963769417) (lf 3359035)) (node (lf 87421711769747) (lf 1532087) (lf 57731273482311) (lf 3162467)) (node (lf 319523) (lf 127556839325832) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 112709673787531) (lf 15436464230) (lf 112709673787531) (lf 112709673787531)) (lf 11745452175) (lf 118211795902611) (lf 3293443)) (node (node (lf 47832447000599) (lf 16241279072) (lf 47832447000599) (lf 47832447000599)) (lf 12282388631) (lf 14698561690) (lf 3260741)) (node (lf 8043618172539877081226) (lf 614467) (lf 66528037642343) (lf 3375473)) (node (lf 1026919682631073954) (lf 120410282221707) (lf 16175169768) (lf 131951596797976)))) (node (node (node (node (lf 1335431) (lf 102265185058846) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 129756131049612) (lf 134156727763122)) (node (node (lf 113811198713999) (lf 119859250413626) (lf 113811198713999) (lf 113811198713999)) (lf 63225878470707) (lf 16443416787) (lf 3490079)) (node (lf 118208171532423) (lf 136901614182553) (lf 6376087639) (lf 3260753)) (node (lf 10551960966121102950414) (lf 56630687883271) (lf 9150666052578913616040) (lf 3219847))) (node (node (node (lf 11208351879) (lf 12482723875) (lf 11208351879) (lf 11208351879)) (lf 10994736873683535806474) (lf 53331750412365) (lf 1117027413064843444)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 118211594469526) (lf 3211569)) (node (lf 1269787) (lf 1548349) (lf 13060772241828601151522) (lf 3473755)) (node (lf 2214830105) (lf 1035945575462789254) (lf 1062978719843958954) (lf 86871082516496))) (node (node (node (lf 5033517067) (lf 16241279011) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 50033618231379) (lf 7852499005)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 103972048137830297449857048) (lf 3522875)) (node (lf 120407060603027) (lf 1499295) (lf 1612345848116297766) (lf 3424615)) (node (lf 1368227) (lf 58829979623499) (lf 1080994218402152620) (lf 86871619387416))) (node (node (node (lf 918828891648401546) (lf 16644423800) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703085) (lf 133605361377491) (lf 3482023)) (node (node (lf 30238650327047) (lf 16644874360) (lf 30238650327047) (lf 30238650327047)) (lf 3825655861) (lf 53332555817045) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 696393) (lf 66527500754985) (lf 3506545)) (node (lf 10846928731713944436742) (lf 129206509461643) (lf 16175136944) (lf 10940022812)))) (node (node (node (node (lf 89070240874630) (lf 119857371365406) (lf 89070240874630) (lf 89070240874630)) (lf 12416524455) (lf 44535523106831) (lf 66528306159701)) (node (node (lf 113811198697607) (lf 128655343566906) (lf 113811198697607) (lf 113811198697607)) (lf 92487031301390908245950482) (lf 1761367) (lf 3227941)) (node (lf 7896026205551422750854) (lf 32439015923739) (lf 6376054815) (lf 3342675)) (node (lf 10671579287) (lf 118211393167559) (lf 58830516477995) (lf 3441021))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 129204361715851) (lf 62128917192783) (lf 66527500640313)) (node (node (lf 3422773267) (lf 126457662455886) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 66526426882133) (lf 3309875)) (node (lf 32437673615379) (lf 499771) (lf 1053968771944571042) (lf 3342685)) (node (lf 6509830169) (lf 7047028807) (lf 62129722712141) (lf 100065222246416))) (node (node (node (lf 10403045515) (lf 12215238710) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 50033618214931) (lf 208914457788476)) (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 50033349713947) (lf 3440961)) (node (lf 120407194820755) (lf 4094107681) (lf 128108608643239) (lf 3211625)) (node (lf 1315079681447624738) (lf 58829979607051) (lf 62129722695761) (lf 100065759117336))) (node (node (node (lf 43432789811215) (lf 117659958689846) (lf 43432789811215) (lf 43432789811215)) (lf 11216124826914660876304) (lf 1089990970954121427) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 136354877866086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120639543) (lf 6241869901) (lf 3162443)) (node (lf 720662262378037388) (lf 1876169) (lf 13282196222757367775272) (lf 3424627)) (node (lf 127004935774343) (lf 1053962173263995018) (lf 64329148555315) (lf 10469531676)))) (node (node (node (node (lf 2617368583) (lf 128653464518686) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 12322848423588720623630) (lf 8121131093)) (node (node (lf 44532435656719) (lf 13825065027) (lf 44532435656719) (lf 44532435656719)) (lf 133602810945683) (lf 47834326425623) (lf 3162407)) (node (lf 101715094462613) (lf 1414163272302936090) (lf 53332555735073) (lf 3473751)) (node (lf 1318945) (lf 118210990497927) (lf 1630361895557480490) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 786467) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 53331750395921) (lf 1693419987324829752)) (node (node (lf 10403094675) (lf 136353267253326) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 66526426882121) (lf 3424567)) (node (lf 50031738740763) (lf 499765) (lf 1908965) (lf 3440993)) (node (lf 88521357598865) (lf 99135754527527676485877768) (lf 59930564993069) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 14362722390) (lf 13624369291) (lf 13624369291)) (lf 11879702699) (lf 102158438002440724053245970) (lf 3195139)) (node (node (lf 954862087519248530) (lf 1876064) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957911) (lf 12765570287405265141786) (lf 3547567)) (node (lf 120409073868939) (lf 175925887434784) (lf 127558852821158) (lf 3457387)) (node (lf 1417385) (lf 120410416455883) (lf 1657386792527921232) (lf 119856968712216))) (node (node (node (lf 87420906365067) (lf 126456051843126) (lf 87420906365067) (lf 87420906365067)) (lf 132503030849705) (lf 1744981) (lf 3277079)) (node (node (lf 87421443301511) (lf 133057014022256) (lf 87421443301511) (lf 87421443301511)) (lf 8120639541) (lf 6510321741) (lf 3375437)) (node (lf 846764701413179532) (lf 47834058006599) (lf 132506789404841) (lf 3342709)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1666395641519816754) (lf 10469769244))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940039198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 15906480331) (lf 134706483585203)) (node (node (lf 113809185431687) (lf 12482797626) (lf 113809185431687) (lf 113809185431687)) (lf 32439284441139) (lf 7852466261) (lf 3359007)) (node (lf 118209782161559) (lf 101717107875993) (lf 6510338135) (lf 3539279)) (node (lf 17044242358287) (lf 56630687948871) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 11208302727) (lf 1425571) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 13893189774) (lf 134706483601589)) (node (node (lf 792721505079378060) (lf 15704342595) (lf 792721505079378060) (lf 792721505079378060)) (lf 8929061900174174208146) (lf 118211661586583) (lf 3244331)) (node (lf 828746454143238280) (lf 12550824091) (lf 12986944728738332016672) (lf 3359067)) (node (lf 2214846481) (lf 127008023044231) (lf 129758144512170) (lf 3539327))) (node (node (node (lf 5033287691) (lf 15704809578) (lf 5033287691) (lf 5033287691)) (lf 3288702989) (lf 101553901283135817486237712) (lf 16712007864)) (node (node (lf 14161207443) (lf 128657222615126) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 53332287234073) (lf 3391803)) (node (lf 87421711769739) (lf 1532079) (lf 57731273482279) (lf 3309923)) (node (lf 352291) (lf 1663051) (lf 132507057873069) (lf 133050571571216))) (node (node (node (lf 95118293082253) (lf 15704899690) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 133605361361107) (lf 3326211)) (node (node (lf 30238650327059) (lf 16643981408) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 14698496154) (lf 3293509)) (node (lf 1286173) (lf 680003) (lf 62129454243913) (lf 3408241)) (node (lf 1368103) (lf 129206375243915) (lf 132506990739632) (lf 133051108442136)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 1695823) (lf 133605831098546)) (node (node (lf 113810124955787) (lf 12483035194) (lf 113810124955787) (lf 113810124955787)) (lf 63225610002451) (lf 14295916693) (lf 3522847)) (node (lf 118209782210711) (lf 33539064487979) (lf 6376087631) (lf 3342673)) (node (lf 10551960965571011592206) (lf 98530627489893313900199942) (lf 1925227) (lf 3375485))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 62127843434573) (lf 2039929)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 14430027926) (lf 3244337)) (node (lf 32437673631771) (lf 4094124085) (lf 13060808270625620115490) (lf 3490139)) (node (lf 2214830097) (lf 1646665) (lf 129207784521898) (lf 9663963152))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 63227757764691) (lf 208914994790492)) (node (node (lf 7748434236364146507923) (lf 14630518874) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772698647) (lf 1794139) (lf 3350935)) (node (lf 102814874558603) (lf 1433759) (lf 1612345848116068390) (lf 3457383)) (node (lf 1400995) (lf 58829979639883) (lf 1067481769849749676) (lf 10200834072))) (node (node (node (lf 1171471) (lf 102266795671606) (lf 1171471) (lf 1171471)) (lf 3288670225) (lf 120410953375891) (lf 3514795)) (node (node (lf 47830836371463) (lf 128658296356966) (lf 47830836371463) (lf 47830836371463)) (lf 66524279136309) (lf 53332555817037) (lf 3293511)) (node (lf 85837127663781805736280076) (lf 1459212463857270850) (lf 66528037642313) (lf 3539313)) (node (lf 10847144904496058220550) (lf 129207314768011) (lf 132506990739632) (lf 11678220316)))) (node (node (node (node (lf 1105927) (lf 10603986974) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 43435743043599) (lf 66528306159669)) (node (node (lf 113811198828687) (lf 131953878499386) (lf 113811198828687) (lf 113811198828687)) (lf 92487031319405306755432466) (lf 48934106587207) (lf 3260709)) (node (lf 1253401) (lf 11584825526706189451290) (lf 6375989279) (lf 3359063)) (node (lf 10671579279) (lf 127007486189767) (lf 1630362445917470794) (lf 3506557))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 53331750412305) (lf 1693419988130267224)) (node (node (lf 5570256915) (lf 128656685744206) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 53332287348809) (lf 3326259)) (node (lf 50029859659795) (lf 4094124085) (lf 1089997568963535010) (lf 3318163)) (node (lf 6509830161) (lf 5973352521) (lf 62129722712109) (lf 102264245534736))) (node (node (node (lf 11476787339) (lf 12483674170) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 63227757748243) (lf 3129438)) (node (node (lf 117108525703317) (lf 131956025983066) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3473729)) (node (lf 120407194820747) (lf 4094042145) (lf 128108608413863) (lf 3309929)) (node (lf 1384611) (lf 99739700883462732043010058) (lf 62129722695729) (lf 102264782405656))) (node (node (node (lf 43432789794827) (lf 119858981978166) (lf 43432789794827) (lf 43432789794827)) (lf 97318524526737) (lf 981902380739747986) (lf 3244303)) (node (node (lf 84023517546404981246148614) (lf 131957099724906) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136297) (lf 6241869853) (lf 3195211)) (node (lf 846764701413228692) (lf 1745101) (lf 13282196226605859799080) (lf 3539315)) (node (lf 127005875364007) (lf 1679437) (lf 64329148424243) (lf 113260167282716)))) (node (node (node (node (lf 4764852231) (lf 131951999451166) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 12322848423588720590862) (lf 8121131061)) (node (node (lf 97316510998665) (lf 14362001475) (lf 97316510998665) (lf 97316510998665)) (lf 133603213631667) (lf 12617996333166656897094) (lf 3211559)) (node (lf 101715094462601) (lf 11584825526706189451290) (lf 53332287299617) (lf 3490135)) (node (lf 2214846493) (lf 127007083520135) (lf 130307900334283) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 1335392) (lf 110512261243017) (lf 110512261243017)) (lf 3288703019) (lf 62128917192777) (lf 16712106216)) (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 66526426882073) (lf 3506487)) (node (lf 50031738707987) (lf 499757) (lf 1941733) (lf 3490145)) (node (lf 88521223381137) (lf 15638012103) (lf 7584194637) (lf 9664462864))) (node (node (node (lf 13624500363) (lf 14631157850) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 102158438020455122562727954) (lf 3227907)) (node (node (lf 1237015) (lf 15435874400) (lf 1237015) (lf 1237015)) (lf 12416639143) (lf 120410684874907) (lf 3178821)) (node (lf 6862900449933387776138) (lf 175925887369248) (lf 127558852591782) (lf 3244397)) (node (lf 1482921) (lf 129206509478091) (lf 1657386792527921200) (lf 10201333784))) (node (node (node (lf 96216999387275) (lf 128655075131446) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849681) (lf 5973385299) (lf 3244315)) (node (node (lf 100615985504407) (lf 136355548954736) (lf 100615985504407) (lf 100615985504407)) (lf 8120639529) (lf 53332555702301) (lf 3359055)) (node (lf 1302559) (lf 56630151028807) (lf 136904835915977) (lf 3252619)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 1666395641519685682) (lf 128653330300956))))) (node (node (node (node (node (lf 1138823) (lf 11678236702) (lf 1138823) (lf 1138823)) (lf 2751782921) (lf 13758980237) (lf 134156727894226)) (node (node (lf 96217938927759) (lf 113262180548666) (lf 96217938927759) (lf 96217938927759)) (lf 63225878454323) (lf 5973385237) (lf 3408159)) (node (lf 118208171532435) (lf 136901614297241) (lf 6510338127) (lf 3211601)) (node (lf 10551960966121102983190) (lf 47834057990151) (lf 8855486620552901755048) (lf 3506553))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 13893157006) (lf 136905641074869)) (node (node (lf 792721505079378056) (lf 16107044931) (lf 792721505079378056) (lf 792721505079378056)) (lf 1482805) (lf 14430126278) (lf 3309867)) (node (lf 828750302635278472) (lf 12550758555) (lf 1859683) (lf 3391835)) (node (lf 53328528793617) (lf 963883583378350214) (lf 1062978719843958954) (lf 83572547584016))) (node (node (node (lf 2885902347) (lf 16107044899) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 101553901350691461164236816) (lf 7852630109)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 66526963769369) (lf 3440955)) (node (lf 120407194837147) (lf 1532063) (lf 57731273252903) (lf 3342691)) (node (lf 417827) (lf 50033081294923) (lf 130307900154029) (lf 136349106503696))) (node (node (node (lf 112710479126669) (lf 16107552880) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 120410819158163) (lf 3350935)) (node (node (lf 47830836371475) (lf 15436914790) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 120410617757850) (lf 3342661)) (node (lf 33537319477275) (lf 811075) (lf 62129454243881) (lf 3457393)) (node (lf 56628540153895) (lf 129207314800843) (lf 132506990739632) (lf 136349643374616)))) (node (node (node (node (lf 1335435) (lf 113260301500446) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 44535523139655) (lf 2007157)) (node (node (lf 113811198697611) (lf 15369453626) (lf 113811198697611) (lf 113811198697611)) (lf 63225878437907) (lf 16443416725) (lf 3178789)) (node (lf 118209782145159) (lf 33539064487963) (lf 6376087583) (lf 3162451)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 59930565173323) (lf 3391869))) (node (node (node (lf 11208417415) (lf 13825064995) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 53331750412361) (lf 66528306077785)) (node (node (lf 3422740499) (lf 119860592590926) (lf 3422740499) (lf 3422740499)) (lf 3825639445) (lf 118211594469526) (lf 3162419)) (node (lf 50029859676187) (lf 4094124077) (lf 13060808272824643371042) (lf 3539291)) (node (lf 6509830173) (lf 5436416071) (lf 1941613) (lf 10939924496))) (node (node (node (lf 11476770955) (lf 16643981347) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 63228026200147) (lf 208914994790460)) (node (node (lf 86321931657363) (lf 15369715802) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828646) (lf 51133398278219) (lf 3375425)) (node (lf 120407060603019) (lf 102266796621982) (lf 1612345298024710182) (lf 3506535)) (node (lf 1466531) (lf 50033081278475) (lf 1080994217999302828) (lf 10939990040))) (node (node (node (lf 17043571204107) (lf 12214362166) (lf 17043571204107) (lf 17043571204107)) (lf 7583703081) (lf 133605092909203) (lf 3547567)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 3825655849) (lf 6510321755) (lf 3342663)) (node (lf 86322065875085) (lf 1679561) (lf 66528037642281) (lf 3359091)) (node (lf 127005338443943) (lf 981897982156300426) (lf 1990771) (lf 100066027552796)))) (node (node (node (node (lf 1006706695) (lf 15369224222) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 12322848423588720623686) (lf 7852679253)) (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 48934106587159) (lf 3309861)) (node (lf 31338296188951) (lf 1414163272303001642) (lf 53332555800657) (lf 3408215)) (node (lf 10671546511) (lf 113812943986823) (lf 1630362445917470762) (lf 3539325))) (node (node (node (lf 110511187370119) (lf 14630469667) (lf 110511187370119) (lf 110511187370119)) (lf 6862972516324592599178) (lf 62127843434513) (lf 1693419988130267192)) (node (node (lf 5570453523) (lf 131955220676686) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 66526963769431) (lf 3359031)) (node (lf 32437673615371) (lf 4094124077) (lf 1089999767986790562) (lf 3375457)) (node (lf 88521357631641) (lf 7047094345) (lf 7315742797) (lf 9664225296))) (node (node (node (lf 13624270987) (lf 1425475) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 63228026183699) (lf 3162371)) (node (node (lf 117110136316053) (lf 133055537627226) (lf 117110136316053) (lf 117110136316053)) (lf 12416639155) (lf 12765570287955625000986) (lf 3506497)) (node (lf 120409073901723) (lf 3825606689) (lf 127008828350631) (lf 3342697)) (node (lf 1417379) (lf 99740291179273090748661770) (lf 62129722499121) (lf 113259898847256))) (node (node (node (lf 43432789794823) (lf 12214599734) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 1089988771796639890) (lf 3326223)) (node (node (lf 87421443301523) (lf 133056611369066) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 6510321749) (lf 3244363)) (node (lf 846764701413228684) (lf 125358554317000) (lf 136905372803303) (lf 3277173)) (node (lf 127005338427527) (lf 5436448843) (lf 63228563054643) (lf 117658213859356)))) (node (node (node (node (lf 2617434119) (lf 133051511095326) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 12322848423038629232654) (lf 13724918087124272185396)) (node (node (lf 6493974569610265067656) (lf 14630469699) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945163411) (lf 12617996333166656897046) (lf 3260711)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 12986944728738600517712) (lf 3539287)) (node (lf 53328528793629) (lf 127008023109831) (lf 130307900137643) (lf 3441023))) (node (node (node (lf 1138699) (lf 15435874339) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 53331750363153) (lf 136905574121656)) (node (node (lf 14161191059) (lf 14362083414) (lf 14161191059) (lf 14161191059)) (lf 12416622741) (lf 66526963769429) (lf 3522871)) (node (lf 85232590831888008332066826) (lf 499741) (lf 2007269) (lf 3514795)) (node (lf 88521290481808) (lf 13490512009) (lf 7584194605) (lf 126453501706256))) (node (node (node (lf 7453250302387237781643) (lf 1425504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702671) (lf 120410953392339) (lf 3260675)) (node (node (lf 30238650343447) (lf 15704342624) (lf 30238650343447) (lf 30238650343447)) (lf 12416639127) (lf 14698561738) (lf 3195205)) (node (lf 8043618172539944263826) (lf 175925618933792) (lf 127008761233574) (lf 3309933)) (node (lf 1482925) (lf 113813212455051) (lf 1657386792527724592) (lf 126454038577176))) (node (node (node (lf 113809185431691) (lf 131953610063926) (lf 113809185431691) (lf 113809185431691)) (lf 132503030833297) (lf 6241820755) (lf 3277083)) (node (node (lf 118208171548823) (lf 136355683172466) (lf 118208171548823) (lf 118208171548823)) (lf 8120639513) (lf 6510321693) (lf 3440975)) (node (lf 18144022454295) (lf 43435608825863) (lf 136904835915945) (lf 3375481)) (node (lf 8486322021408760414342) (lf 5436448781) (lf 1666395090623021106) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec2480c46b094d 0x141c20b490384e2 0xde42a449058866 0x24261bc84a6920f) (w 0x1a12481c9030bc1 0x242e36786858f36 0x243646e856311c9 0x61a487c79b0d9d)) (q (w 0x22c21249118276 0x1b6633786d89227 0x1b4c48ac7850f05 0x246609d888c922f) (w 0x1cea48dc5310ab1 0x247e3c1891d8f0a 0x142429249218a4a 0x158c31a49238352))) (q (q (w 0x234409d8890924b 0x24a63428736924f 0x19b4495c7a30ca9 0x62c497c68b125b) (w 0x19c43cc86549263 0x1dfa49ac77f1267 0x1e6c39b49378f36 0x1cdc3cd87989273)) (q (w 0x149449ec6551277 0x25063cd86c2927f 0x74c37287350d2d 0x18e24a2c36d1287) (w 0x19ac3a64947926a 0x4a4a5c54f1293 0x24d4492494d853e 0x254649b86b6929f)))) (q (q (q (w 0x162a4a9c3e709bd 0xa42134955842e 0x25663cd876292af 0x1e924adc66f0d19) (w 0x1ffa4aec6550cde 0xde424e495f8662 0xd6c19887f892c3 0x259608184ac92c7)) (q (w 0x6a44b3c13b0311 0x240e2b1890292d3 0x25ae28185091025 0x25ac466850f1029) (w 0x6a40d287bc92d7 0x226425b893e92db 0x17824b7c889111a 0xd7c29289718c66))) (q (q (w 0x25ce36787370ec6 0x25d60e782a10025 0x1a3c357c7890d5d 0xb3a4bbc1d30526) (w 0xccc1ac497985e6 0x25f6160862a92f7 0x25fe30e83350c9d 0x1d262ed89590e91)) (q (w 0x25660d180df0315 0x1b3a4c0c2b50545 0xd6c18b89839282 0x1b824c2c1a90666) (w 0xdb439889878efa 0x20d400947318a02 0x262e338878c9313 0x1b5c4c6c73f0e79))))) (q (q (q (q (w 0x26463b48700931f 0x1aea381c73f0e05 0x24a429146bb8cd2 0x1e3c3c886d09327) (w 0x265e2858812932b 0x26660a5814f0025 0x1cdc4cdc79b0e49 0x267e33686c8933b)) (q (w 0x1a1c4d0c7910d89 0x267e4cf872c9347 0x266641689991115 0x53441cc8390025) (w 0x5264cc81510292 0x4a0a6c99b0f19 0x20b40094999907a 0x26961cf8422905b))) (q (q (w 0x1afa4d3c79f0ca9 0x263c1ae495d92ba 0x141c28888be9353 0x22c404a885e9357) (w 0x22b404a885a935b 0x57a4d6c9ad0a0a 0x22b20afc161001a 0x20420b0c80f0a26)) (q (w 0x5860b085150a22 0x18e24d7c79b0d6d 0x26bc36749b1922e 0x26d614183189367) (w 0x1a2c169866d0d79 0x26de3c287188d7b 0x1e6c38a49b98d12 0x1a224dec77f1377)))) (q (q (q (w 0x20a400949bf8d76 0x21cc17988ca9053 0x21cc25b88829383 0x1e443c749c390ee) (w 0x19b6336868a938b 0x1a2e43b82f311c9 0x1a5414a86610d61 0x230441a81e28cc3)) (q (w 0x271e36e836c906b 0x199e0e986670d31 0xabe1b682af1285 0x205234cc0c509c5) (w 0x10a24a1c5130a0a 0x141444449c9894a 0x11b425449cb911a 0x273e0638012939b))) (q (q (w 0xb5418c89a10d71 0x274e02c801293a3 0x1bf24eac5310b49 0x1e4439349d78f36) (w 0x276e1c9842693b3 0x277646385771185 0x22f24cbc9971021 0x265e4cb85130a1e)) (q (w 0x1e624efc3e909bd 0x243e32a835d121e 0xcfc3f649e1867e 0x27962b1854c93c7) (w 0x4a4f3c8250025 0x142440848319062 0x206a4a1c943117e 0x27ae40f89e98a52)))))) (q (q (q (q (q (w 0x20124f6c52911bd 0x181a41ec83d0a12 0x169a4f7c5390a7e 0x27c61ee822d0b8e) (w 0x7f24f9c4630951 0x85c2f541fd8396 0x1cfc3d149f58422 0x14ec29f863e8f47)) (q (w 0x27e6335876693ef 0x27ee42d84b710d5 0x16a24fec5790785 0x109a4ffc24d04ae) (w 0x11242744a018746 0x1dce3c287729407 0x1e6c3b74a058d8e 0x19444ca835a940f))) (q (q (w 0x282e22f83769413 0x28363b887910d71 0xf0a3b7c98b0edd 0x1dfc31d498b843a) (w 0x28464a0877e941f 0x1e0c32886690f25 0x42c08380128cd3 0x173629e85cc9427)) (q (w 0xc6250ac9c50f01 0x195a50bc35b1306 0x143478a198f12 0x18444104a1b83a6) (w 0x1dc63c88770943b 0x195e32c86570009 0x109a32cc9c50ec9 0x18442fe4a1f8062)))) (q (q (q (w 0x288e0a989989443 0x254616989510c75 0x1f9e17882f30fcd 0x1b2a512c2f310a5) (w 0x1844328466f8cde 0x74429c8534944f 0xc644a0878c8a6b 0x16402d85ac9453)) (q (w 0x28a651486509457 0x1b52507c563141d 0x1424407466b8cd6 0x145440a46d58a0e) (w 0x285a36ac6d51162 0x19ac3b34a178662 0x285e1458a168cd7 0x4a516c28b0bfd))) (q (q (w 0x1424403483d907a 0x1da43ad4a2f90be 0x28c614583188eb7 0x11da3acc7910eb1) (w 0x3dc0094a338916 0x14a42cd4a3581f6 0x28e63378316946f 0x17aa51dc5af0bc5)) (q (w 0x1e243874a3d84ce 0x1bca51fc6dd0e1f 0xf5436e86f38f12 0x2544f34a4186da) (w 0xf9c27440918122 0x29162d886529487 0x1d8a523c5610c79 0xe4c2564a499376))))) (q (q (q (q (w 0x293623584e89497 0x1d2a527c5b10bbd 0xe7c2144a518f0a 0x2956029842494a7) (w 0x295e0178033095d 0x12a252cc3930845 0x24dc37e4a5b8182 0x17a410d8588926f)) (q (w 0xe842574a5d8bc6 0x1914160862894bf 0x1e4438b4a618c7a 0x2996307863c94c7) (w 0x8742c34a678ac2 0x1662534c63d0c82 0x1f3c0094a6b8eb6 0x19c43c686528f9f))) (q (q (w 0x1450c86dc8ce3 0xa2450d4a1986da 0x7540094a6d850a 0x18f429f8a6083ab) (w 0x2164288885a94df 0x29ce337831894e3 0x29d642d850b10b9 0x29de42982f10fa1)) (q (w 0x1482299c5390a65 0x110429249a99352 0x1dae39f876a94f3 0x139253dc46b0951) (w 0x11942714a7d87c2 0x18f410e864094ff 0x198633081d29503 0x1a1a541c46b09bd)))) (q (q (q (w 0x268c0c44a858f22 0x2a1e19981a50632 0x1482544c611128d 0x27643ce4a8b927a) (w 0x2a3e32a84d5151b 0x2862548c50309de 0x181a549c3c7079e 0x268c18d4a958a62)) (q (w 0x137c02d83f0952f 0x26fc0c54a9989c6 0xcfc1ad4a9b85a2 0x26c64d8835a953b) (w 0x2a7e26a86710e49 0x18d2550c4a50921 0x156430385610c1e 0x2a962d885949547))) (q (q (w 0x1c9a553c5770bd5 0x4ec26c8911150a 0xdb44c38708950b 0x112c50c44438886) (w 0x128424e80e7130f 0x261e22989869553 0x153c2a4856703d5 0x2ab63d086549557)) (q (w 0x1d363a68aaf8ed2 0x1cb2558c5610bd5 0xd4c31c492d925a 0x24a42924ab38a42) (w 0x1cc21a8189156b 0x2ae60968186956f 0x158c26389210c75 0xddc22f83ee9243))))))) (q (q (q (q (q (q (w 0x2af61cf84ae9577 0x295255fc4ef09b1 0x1e7432a4a5580b6 0x184455986509583) (w 0x1b3437c4ab3896e 0x2b0e00283d70cca 0x17723b5c76b0e79 0x1a5c0e9856704de)) (q (w 0xcf41b686e50e6a 0x193432984850566 0x194a562c7630f1a 0x176a563c52306aa) (w 0x162a564c565087a 0x189431081e30b8a 0x25764ae82d09597 0x1c02566c1b50f61))) (q (q (w 0x1fb2567c41f155e 0x24bc0c34ad181aa 0x2b564df82d095a7 0xad456bc5c503c5) (w 0x2b663208a8114d2 0x247638c891d0a41 0x1fb255acab5030d 0x15ec2ad4adb835e)) (q (w 0x149256fc1f115bb 0x13bc5454ae1885e 0x2b960cf87ec95c7 0x2b9e3a2852f0a91) (w 0x1fb2574c1a30fa1 0x13d41958aeb82f2 0x1c72576c64d0c9e 0x12843d1c6550f46)))) (q (q (q (w 0x24be497891095df 0x48a578c80710aa 0x1e445604af381ba 0x193457bc78f15eb) (w 0x2bee30784ef15f3 0x1e7257ec1a9100d 0xdb257fc78f0f22 0x48c3e846e78dce)) (q (w 0x128417481170336 0x1ce438b86390a42 0x19343c787910f02 0x45e307848f09de) (w 0x1282580c4ef0a41 0x193406e878f14c6 0x298e30784ef022e 0x4ac0a88ae5030d))) (q (q (w 0x1e6c3c6864e95cb 0x173c0f98adc9607 0xcc2ad4add83c6 0x2b740ed8acb0ab2) (w 0xdd429886070c4a 0x143c0d18af0960b 0x1f441a1885f100e 0x12a406e8105021a)) (q (w 0x158c3a68548821b 0x2b5c534474d90ce 0x2bc614c8ad79502 0x2bc4583c9810c81) (w 0x182c25480c315e3 0x140c57d4b098c42 0x2c3642f8b0b8b5e 0xb4429089390d6d))))) (q (q (q (q (w 0x26564ca86529273 0x2c3e19981b306b6 0x24e2588c34710aa 0x13bc4298a250352) (w 0x24e614188070a06 0x1f4417b84ef1621 0x214c2d7893901fe 0x109249cc4a901ba)) (q (w 0x28940d48a9b00da 0x1f4407f880710a6 0x12a406e8939098e 0x2c3430582830a06) (w 0x20944308b0910d6 0x1522086c85d021a 0x43442f47498e92 0x24e61998854821b))) (q (q (w 0x1d9a54dc807068e 0x2c262ed8aaf955e 0x43608683ab0845 0x2c3628681b315c5) (w 0x1d8c3c68ac70bbd 0x291c2a44ac78e6e 0x1e7c3c2874b148f 0x21845344b118caa)) (q (w 0x188456c860a9627 0x1c7256cc861104a 0x3bc577471d8e7e 0x1e64199867095df) (w 0xd1c338c65510aa 0x2c5e5778b15900e 0xe14277850d10a6 0x2bfc3294b198b5e)))) (q (q (q (w 0xa743384b1b8caa 0x298c30584ef1632 0x19c62d7850d070a 0x19c258cc23512e9) (w 0x2c76435885b13f6 0x19543cc83331605 0x1d344314b0390aa 0x4ec1998a728e9b)) (q (w 0xd2c32a88070f4a 0x2b46568849094e7 0x2c7442f4b1f89ea 0x21641d484a715b2) (w 0x436431885d021a 0x2b66151800d046d 0x195418f866f0f49 0x19343178548963b))) (q (q (w 0x1e6c3c2878d0e96 0x432590c7990f3e 0xfac009410d89be 0x129c25483a90186) (w 0x151c24d82d49647 0x18d426a8853022e 0x1ae4392829f0186 0x1e443cd80130f02)) (q (w 0x21643c7878d07d6 0x209427786710c9a 0xa0c30783c50b5e 0x181c310886b0c1a) (w 0x253c43341178b3a 0x1e061a388068a8f 0x2174431811710bd 0x45c4fd885e822f)))))) (q (q (q (q (q (w 0x1674303862114ea 0x273c271411790b6 0x1834591811707da 0x436086859d104a) (w 0x257208bc6db0d7d 0x12a235fc0e305ee 0x108a592c4a70062 0x298c42c8b2786f2)) (q (w 0x188443585af0ce2 0x190a338c86310be 0x29cc42a4b29860e 0x182c141829d14e7) (w 0x2c9442d8a750ce2 0x108a338c10d10ba 0x147a595c425005a 0xe1458b4b2d927a))) (q (q (w 0x16bc2778b2b10b2 0x29d4338885f10a6 0x43442e8b2510b6 0x2094578467190c6) (w 0x1902578c62110c2 0x1f443058af1060e 0x244fd84b90c42 0x2bc60868b2510b6)) (q (w 0x217a58bcb210ca9 0x10a2338c67115e2 0x2bc652f83a10052 0x193a57dcafb10bd) (w 0x2bea57fc65515fe 0x16743038b2514ea 0x4342d7885d0ce2 0x1cfc3ca86528ce3)))) (q (q (q (w 0xce418c47958e7a 0x2c8626f867095f7 0x2c9453883251605 0x181c3068a7f0c1e) (w 0x19c4590859d07ce 0x147a086c10d0b5e 0x8da192c5db0ed6 0x2b7c15146718652)) (q (w 0x94458c85cf03c6 0xb544294adf8a62 0x156c17281fa9607 0x2c0a172c5311596) (w 0x15ec2ad82e303ca 0x1ae417281db0b9e 0x16c576878f0f22 0x4c56f85ad00a2))) (q (q (w 0x16bc25480dd0186 0x20944308b0506ea 0xa0c24786250c1e 0x43429886070c1a) (w 0x7ec1f5894c85cb 0x16b42ac855b074e 0x14c40ed82511596 0x217c4fd8a628d73)) (q (w 0x78c2bd855906f2 0x216c53a86b90b9e 0xdd42d7885d05ca 0x18944128861160a) (w 0x181c310886b0c1a 0x273a172c10d0a62 0xb9453f84df00b6 0x4342988b050c1a))))) (q (q (q (q (w 0x129a086c861104a 0x1ec2172cb250752 0x2640cd8267014a 0x183c57c409980da) (w 0x2f40cf8aea8d73 0x2240098807018e 0x110419587b100fe 0x1cdc3c6851f0ca6)) (q (w 0x195454587990f36 0x2b2456249cf904a 0x1e643cd87631597 0x208c42b8655139e) (w 0x201a4e7c86310ce 0x2bae3d88adf8112 0x273e57889cf0849 0x1cdc3b18acb0a3d))) (q (q (w 0x215c32a87990f36 0x10cc43188671046 0x219c4e78acb90b2 0x108c59583aa939f) (w 0x219c4e78acb15db 0x148c4948188939f 0x1ec409d8441034e 0x4c046807f100e)) (q (w 0x20942128b2b00da 0x273a494c8550a06 0x182a4e7c4ef0a06 0xfd42d789cf0d72) (w 0x140c2e18409080a 0x2184086837709de 0x273e0d485208d73 0x2c0e02a8b19046d)))) (q (q (q (w 0x19c235cc6b910bd 0x137c42e467180b2 0x4341bb84050d72 0x2c6456c46b990c2) (w 0x15642ad803303e2 0xaec0f1862b0afe 0x14c4303860d0b5a 0xddc20285c70d72)) (q (w 0x4364308825021a 0x1cdc22081a70a45 0x2343cd87b1100e 0x1954009879900fe) (w 0x10945958aed08de 0x16bc5658867104a 0x148a35cc867021a 0x4ec0d484d7133a))) (q (q (w 0xd0c1a58855100e 0x13bc35c499d8a06 0x29a2565c50307ea 0x218456583770916) (w 0x2c5c1924acb821a 0x16b43d885270882 0x24a4009823500fe 0x2cac576837908de)) (q (w 0x16bc4128423084a 0x218c2b184ef0a06 0x10cc5844ad9821a 0x140c2d78ad910b2) (w 0x2b2c431886b0ac6 0x1272565c86710be 0x10cc1c285db1492 0x292457688589493)))))))) (q (q (q (q (q (q (q (w 0x1f4425c8b0c9493 0x2b5c576830910b2 0x216c43088250c82 0x59c0ba87ec95af) (w 0x59e0cd832b0256 0x1ca4580865309ae 0x1e6c3c287370f1a 0xe1424e87150e32)) (q (w 0x2b5c4fd8aed10b2 0x1184246848b10b6 0x2b2c2e1837709de 0x43422485af10c2) (w 0x2b2e42f850310c6 0xf1456bc4491521 0x69c4034ad9821a 0x2b645654b018f62))) (q (q (w 0x26420e4acb90be 0x1d8c37f85250bbe 0x1c643cd87850e6e 0x10cc282849d0e2a) (w 0x1fb427f86b88133 0x16b402c823702a2 0x139428288250c02 0x170c20283f50b8e)) (q (w 0x216c430846506ee 0x434565885d08d6 0x3bc0c34ad990be 0x51c3468807160b) (w 0x13fc3d287ed0db6 0x214c35c86550a32 0x264272812b0a0a 0xfd45768859070a)))) (q (q (q (w 0x218c2048867080a 0x112442f846b10b6 0x11941bb85c30b5e 0x21840868acb10ba) (w 0x12e43e88ad91652 0x1d1429787490ac2 0x12c41b686e50e6a 0x215c2248099096a)) (q (w 0xe1441185ef0b1a 0x102457688590866 0x219c42f840507ea 0x218423283770b86) (w 0x2b2c42e846b10b6 0x2662d78863021a 0x21ac4fd85631491 0x10142e188670132))) (q (q (w 0x119442d83770a0a 0x217c565885d08d6 0x43422485af10c2 0x1e2436e409990c6) (w 0x1fb2346c36d0e86 0x1ae60cd819f02e6 0x152236ec7350ef1 0xb644c047498ac6)) (q (w 0xb5c3204a498c86 0x156c10986449597 0x171c0f14ad98afe 0x2c36245862306ee) (w 0x156a58bc2370b59 0x1ec2590c57f03e2 0x1484220819b0152 0x1e3c3c887390a3e))))) (q (q (q (q (w 0x2ca628184ef0c9a 0x217423889d309c9 0x7cc10a82111652 0x1014204855b0b5a) (w 0x122c58683770afe 0x16bc43088250c1e 0x85604c8531021a 0x156c1d28b191491)) (q (w 0x10cc19285610ab2 0x10144d285ad10b2 0x2184412837708ea 0x85430480cb0b5e) (w 0x274e08680990a62 0xe3c30f86dd0dd9 0x10cc21e82b30042 0x147c326849d093e))) (q (q (w 0x1e4439b878d0e2e 0x2a7c39287270f36 0x9442d683c509aa 0x11ec23085cf10b6) (w 0x140c27789d306ea 0x17bc4308857099a 0x150408684490b5e 0x18b443380990a62)) (q (w 0x16b433884e48dbb 0x11941bb84050b8e 0x182442e86718a62 0x26429882150dba) (w 0x2094430810d10ce 0x1b841b6421590be 0x10cc4998ac68dbb 0x11d420289a510b2)))) (q (q (q (w 0x133404c85af06ee 0x32c43084ef0a06 0x5ec3f646e1821a 0x100c29181690336) (w 0x1d84371836d0872 0x1934159861f0eee 0x1e6c37d87370f1a 0xf1426a8a9f0e4a)) (q (w 0x95c12c84b50b5a 0x12342e7885b04a2 0x1b841ba847b08c2 0x140c2778b0b0c12) (w 0x11242d785ef10ae 0x18b443380990a62 0x217c430810d042a 0x156c0f9801282d3))) (q (q (w 0x16b4272857f00b2 0xddc3048405161a 0x217423284710ce2 0x434430882502d2) (w 0x10920b4c0990a62 0x21643d886b915be 0x135c21984410256 0x1ce4392851f0a42)) (q (w 0x1e3c3c687910f36 0x183c31582c50c9a 0x856277850310c2 0x2164201c4331659) (w 0x18240658475134a 0x140c2668449042a 0x48a10ac4ef0a62 0x1ce425285230336)))))) (q (q (q (q (q (w 0x1e3c2c587910ab2 0x18ac162864d03ba 0x1932162c60f12fa 0x7ea32cc5db0cb2) (w 0x15642ad8297074a 0xa8a35cc58b03c6 0x1b86412899d0646 0x1bb60f88b190545)) (q (w 0x182435c81dd0dc1 0x1f4442c8433058a 0x27ec263846f134a 0x10242d684ef042a) (w 0x20941bb84050b8e 0x43422485af10c2 0x21ac43380990a62 0xe9a10ac50302d2))) (q (q (w 0x156c019801307d6 0x9442c585ad0ab2 0xe8c0fd42c583b6 0x78c2ac855b052e) (w 0xe8c37646b98b16 0x77429885590ab6 0x156c01983a68dc3 0x158437dc5590ddb)) (q (w 0x1e3e1d1855e8e73 0x26761f5801303e6 0xe8c4e9cb030849 0x16b437082170abe) (w 0x14c435c899d0a62 0x1da438d849c8d73 0x176c2af876706f2 0x1bec2b0858b042e)))) (q (q (q (w 0xb1435c88590866 0x122c42d89fb0c12 0x209410a846908c2 0x43422485af10c2) (w 0x5a443380990a62 0x25542af42158a06 0x2cac39c42c58ab2 0x16430780130c6a)) (q (w 0x11ac33884e50c12 0xddc20285ad08e2 0x1e6c3bf853108ca 0x27ec282849d0e2a) (w 0x85442e846b10b6 0x21ac0868449104a 0x14c40b482c506f2 0x1b120b4c8610132))) (q (q (w 0x19c618d821595ea 0x18f20b4c16910bd 0x274c2d646b98aee 0x1b16298801307d6) (w 0x157c370c02b084d 0x14c436287398746 0x1d9e1f78b168d8b 0x1c1d381fb0abd)) (q (w 0x78c14b82990ece 0x1d9e29886fb0af6 0x1d9c2e288250d89 0x1194230848b0c12) (w 0x17142e1837708d2 0x434430882502d2 0x18f204cc0990a62 0x4362bb83770916))))) (q (q (q (q (w 0x13540b4c3c515d9 0x1b1638c87850e52 0xb923b3c13b1535 0x255604c85a307ba) (w 0x10924cec333062d 0x29262d489d380aa 0x174c532ca650c99 0x108c1bc85490ac2)) (q (w 0x1cdc3c6874b0a3e 0x1e643cf879b0f0a 0x219c43184ef0caa 0x201a563c3dd0a06) (w 0x1ec403680891262 0x2b7e220851d084a 0x3e4574cae9100d 0x284e41280131426))) (q (q (w 0x284c00682351251 0x1e6c39b8adf0a46 0x140c27786550f32 0x2b1c25480dd07ba) (w 0x2641ee85a915e2 0xb944aa852710ce 0x137a494c86106ee 0x2b1e42e895587c2)) (q (w 0x217c43083771252 0x2b7e1bc84aa9253 0x1cdc578c1a90a45 0x13bc32a87990f36) (w 0x2c2e1ee8aec95eb 0x261c54980e90945 0x1d14297854f03d2 0xf3c1b686e50e6a)))) (q (q (q (w 0x147c48284b50962 0x1cdc38c874b0e02 0x1e843cd87850ed2 0xe1428287990f3e) (w 0x2c2c42c86550866 0xfd42c6882310ae 0x218c433886106ee 0x13bc42d850510a6)) (q (w 0x2c5e01a80a0961b 0x21841bb8b0d158d 0x2ca61a38854961b 0x24a42f78b0d10bd) (w 0x2cb600d854e961b 0x1d14350852f1556 0x12c41b686e50e6a 0x1c0428f841d096a))) (q (q (w 0x1e143b487370e96 0x1e643cf87a10f36 0xe14282882310ae 0x1cd457347018866) (w 0x144c386630aca 0x12841e784530032 0x1c54482841d093a 0x1cfc3cd874f0dfa)) (q (w 0x141428f873d0e6e 0x21621e7c433070a 0x13bc32a87011616 0x219c1fa858d0bde) (w 0x216c28282c710c6 0x24a44308377158e 0x4e426c46fd961a 0x112c0768aa91526))))))) (q (q (q (q (q (q (w 0x1c9c24e84a108a6 0x1e1438c879d0f22 0x183c32847018f3e 0x1bf637e885e8e2b) (w 0x152239ec5270a91 0x1e7c3c2874b1212 0xf742d185270caa 0x140c04c886106ee)) (q (w 0x1da6372836c8e9f 0x181a3d0c50f0ca9 0x152430789098a4e 0x1e143bf874b124a) (w 0x158c3cc879f0f36 0x183415d862a9253 0x1d3c42f4aa98c0e 0x218c49486548e9f))) (q (q (w 0xb92494c8670a06 0x1bf443585630e9e 0x24a23a7c86310ce 0x27ec5858859070a) (w 0x216c42e886b10c6 0x21743a7885f12aa 0x1bf4430837712aa 0x1d3e48f86348dfb)) (q (w 0x182a494c19f0a41 0x92c0f18b030c46 0x2cac2f185e90b06 0x2aae1ee85a9084a) (w 0xac43bcc7790c3d 0x194439a885512f6 0x201c54d86e5068e 0x17a4380836d04ce)))) (q (q (q (w 0x147c24e842f0896 0x1434316882310ae 0x1e3439b86cf09de 0x1e1438c87990f36) (w 0x8242ba47018f3e 0x14bc104c5490a9e 0x1b9439a87450eaa 0x1c0425a84b106da)) (q (w 0x19543cf87850e96 0x215c172885b070a 0xfd42c685ef1046 0x1434431862d0ba2) (w 0xddc37e8aab10b2 0x217c41288610132 0x6a40da8aea8dcb 0x12a407c87d08e03))) (q (q (w 0x26452e4719898e 0x1b9637286fd10c2 0x2b1a37eca3f06d9 0x1b9643083770dca) (w 0x16a411a82e3160d 0x2c940618b230026 0x2c4a3ccc8250952 0x9c0904a3f8c42)) (q (w 0x109c51a80d50756 0x6bc38087d10fda 0x66c0d488070366 0x125c26a4a35904a) (w 0x1e6c35b872505a2 0xb5c429835f0d9e 0x28d4571864105d2 0x2bb413383c507d6))))) (q (q (q (q (w 0x28fc14186210bd2 0x2642668a7510b6 0x267442a42d789de 0x1ade14182230646) (w 0x1524392c5610bc5 0x19543cf87850e96 0x28fc16b8859070a 0x133453a886310b6)) (q (w 0x1cfc39642d78132 0x1e6416b885e8e97 0x182c30385270132 0x13a216bc6e50c42) (w 0x2c8c0098b0702b6 0x2c9432080c305be 0x2b2c58347998952 0x16a42748323018e))) (q (q (w 0x1e063c088548f3f 0x21641c28a711621 0x1e6442d879f07ce 0xb5c42e8863104a) (w 0x181c293860b0132 0xb4216bc6e50c42 0x2c8c2d1479981de 0x17a42a3479f964a)) (q (w 0xfac19182370496 0x21ac41285a30b4a 0x16f41e7499d90c6 0x297443343cf89de) (w 0xe1453183cf146b 0x216c4fd899d10b2 0x208c42b86030f3e 0x16342f78861104a)))) (q (q (q (w 0x218c16b886b0132 0x1d321e7c6e50c1e 0x129c1bc860394ba 0x218a3cfc86b10c2) (w 0x27ec52e85478a8e 0x21ac04c88610f3e 0x1834293860f05ae 0x24dc49243cf879e)) (q (w 0x27ec1c28a35120a 0xf9c42c82e510b6 0xf3c42e84df078a 0xb5c435809910c2) (w 0xf3e42f860f10c6 0x28bc42e819309c5 0x1e7e254885f0a06 0x1e7c53a895314e1))) (q (q (w 0x29ca1e7c3cf0f3f 0x1afe35f88530686 0x1e0609781310f01 0x2b4249bc0d50921) (w 0xf1458f84d90f02 0x1b2c39386b70b52 0x1e943ce86db0f22 0xa0c35f86550fa2)) (q (w 0xf3c43586e50c16 0x1afe42d809905ae 0x4a10ac2150631 0xb940618b231492) (w 0x209435f84a9164a 0x1afe1e7860b0132 0x21ac43083850c05 0x2164172885b10c6)))))) (q (q (q (q (q (w 0x26435f885d12a6 0xf3c303852705ae 0x1741f742d78f3e 0x19421e7c5a50b46) (w 0x1e4c2908abf02ce 0x59e277873b0e52 0x13bc3d0893b0a45 0x1afe49e85228c07)) (q (w 0x1b2e32a8a8d09ad 0x1b6e13385610bc9 0x2412372c385082d 0x93411b4727870a) (w 0x158431a43218642 0x1e0643586fb13f6 0x1e1436383330639 0x215459287810f06))) (q (q (w 0x4ac06383290026 0x183c111882514fe 0x181c310860d0506 0x217c1ba805d07de) (w 0x19443b38abe863b 0x1e6c39f878d0e5a 0x1adc42a86c30d92 0xc8e27785030646)) (q (w 0x18e41d1894d1449 0x59c3c287831546 0x183c306882513f6 0x59e281886b0c0e) (w 0x59c35bc39f094d 0x188418e83e710ba 0x181c4ea805d091e 0x26429885a3078a)))) (q (q (q (w 0x21720b3c85f05ae 0x59c1bb83e10646 0x181c307886110be 0x14c430685a3078a) (w 0x59e04c82d713aa 0x14ca16bc5770bc5 0x73c152431d83a2 0x7ee0e581fa854b)) (q (w 0x14da191c53f0c51 0x73411b453383a2 0x8e60e68238846f 0xa8a0ffc1cb03fd) (w 0x14fc4be42a3839e 0x18a629f862a8a6f 0x162a2c3c53b0b0d 0x14f42e7458b8a76))) (q (q (w 0x172e29e85ca8b9f 0x26022c4c53b0b11 0x234048462b839e 0x2460e78320811b) (w 0xe42115c1c50455 0xd8c1ec432186c2 0xf5e1b183d68723 0xa521eac36307a9)) (q (w 0x71c1494295838e 0xa460e382908527 0x11720f5c1c303d5 0xd9422c43d986ca) (w 0x116e1b2845a88b3 0x7b2114c1c50451 0xd841c741ed8386 0xe361b0838c871f))))) (q (q (q (q (w 0x14aa22ec1c90a59 0x724297452b8392 0x14be28489588a5b 0x27ca361c9ad1285) (w 0xe544fe46c781f2 0x1d9e28789108e5b 0x25a23c1c503157d 0x71c4bb47918a12)) (q (w 0x1e6e1b18ac28f27 0x2ada3cec3631525 0x140c571479f8a2a 0x20961b289868f43) (w 0x180a488c5091569 0x142457246038a12 0x25360058adc9277 0x12331c6630009))) (q (q (w 0x196c00246658cca 0x197632e80048cb7 0x74a002c65f0009 0x1a440e9465f8d1e) (w 0x1a4634981d28d1f 0x74a349c69503a5 0x1b7c1b641d38d2e 0xdb6371836c8d2b)) (q (w 0x19521ddc6f10775 0x1e141dd46558f4a 0x1a0e39f86828777 0x1ba234bc7890e85) (w 0x1e2434d46df8f12 0x1a8e3c486a28d37 0x196a371c78b0de9 0x1e2c347465b8f16)))) (q (q (q (w 0x1a563c586948d1f 0x1a4232ec77d0cb9 0x1df436e46918efa 0x1a7e3b0869e8dbb) (w 0x12374c7610e15 0x1d8434940058ec2 0xdb63b0836c8d27 0x198a340c7350d01)) (q (w 0x1cd43b446638e6a 0x19de36686768de3 0x1ad2354c6cd0d51 0x1b3433246b58d9a) (w 0x72e0e580128ccb 0x4a0ecc1d90025 0x70400941d183a2 0x7360e680128383))) (q (q (w 0x4a0e7c1cf0025 0x201400941d783ae 0x1bd642080128d9b 0x4a385c84d0025) (w 0x1fac00947359092 0x1d0e42880128e7f 0x4a3b0c8450025 0x2c0f140138f5e)) (q (w 0x3e00781e28017 0x1172008c01103c5 0xd9c29541e386ce 0x14ae1b3852c88bb) (w 0x1b0a296c5390a65 0x144c58245339356 0x1da62878a848d87 0x2bba3bec1a70f3d))))))))) (q (q (q (q (q (q (q (q (w 0x14f44a647858a26 0x1e2e4e5896e8f13 0x1e7e25d84b30de1 0x1e96212805513cd) (w 0x136c2518185083d 0x2ab44ec89b71322 0xa8a3d7cac1134e 0xe9423a47eb83f2)) (q (w 0x1b92402c0cb039e 0x16242f546e5879a 0x16262e6825503b6 0x18aa420c13115f5) (w 0xd4431b484585b6 0x27143bf85dd0c9e 0x2ab4560893313f2 0x3c00581ce9093))) (q (q (w 0x2146198835a909b 0x18224a6c1310fd9 0x25124acc4750196 0x15ac4a24969876a) (w 0x24cc367496f8ad2 0x25f655785de92ef 0x214a4c0c34b100d 0x267640389878696)) (q (w 0xc624d5c6630d65 0xf8c27249ad8666 0x18e44de849e9397 0xcc40968318937b) (w 0x28be1ed8aec93e7 0x28d6304848b0c19 0xfca51fc189100d 0x298e213842300ae)))) (q (q (q (w 0x178c2f582550b99 0x2a943ad8aac94e3 0x1992539c86510ce 0x62c542c0ed01ce) (w 0x2a4e19e8666951b 0x4c4329814d09b1 0xd720a6c33909ea 0x2422555c3330cd6)) (q (w 0x25dc1af49098892 0x2ad64ca835c955f 0x258249cc3431271 0x199438949618892) (w 0x4400589e6956f 0x11243054abf801e 0x2b1e06e81989587 0x2c6a568c2251289))) (q (q (w 0x2b7643288670b62 0x17ac2d782671569 0x219a55ac5770bc6 0x16c44be4ae38b62) (w 0x12bc1d289e692fb 0x165c02583d495cb 0x2bae22484e295cf 0x115c3ce4aef8256)) (q (w 0x2c0e57b865095f7 0x26f2582c5af0c99 0x25dc1ad49bd81c6 0x2c1e2d785e892ef) (w 0x27844e282670ca6 0x264420f49e19582 0x1c1d58426961b 0x242c1ad43ab80ae))))) (q (q (q (q (w 0x2c4e2fa86509623 0x2b4a58dc34310a9 0x61c4034b1f81ba 0x16b412885ce9647) (w 0x12b2598c5a3165f 0x38c24f4b3381ba 0x26f617b89bc966b 0x1d7a59bc6f10ea9)) (q (w 0x92459cc5c10de2 0x1a3c3a985709677 0x2cfe02b89e6967b 0x12a459280c113cd) (w 0x137c271805b1683 0x279a5a2c45f1687 0x2d1e26e8a551656 0x251257fc5b115fd))) (q (q (w 0x279a5a4c5bf0b7a 0x176a5a5c15502a6 0x19bc4204b4d8b62 0x1994377838e969f) (w 0x2d4e1e284de96a3 0x1c0c25184170892 0x2d564d3892b136e 0x1bea598c3e71661)) (q (w 0x11242544b578aee 0x2d6e307864096b3 0xb842544b5d85d2 0x2d7e199890e85c3) (w 0x19ae1af866b0bc1 0x2afa547c3cd151d 0x1bf422d4abf90c2 0x1354207851e96c3)))) (q (q (q (w 0x26dc4ec898d093a 0x2d8e4d38ac11256 0x15c2190c01d0641 0x2d9e31a8b65841e) (w 0xa2c4294b69928e 0x2d8a5b5c34b10aa 0x3fc2544b6d88a2 0x2dc629385fe96df)) (q (w 0x148c5b78181100d 0x263422484d90836 0x24ac54789d90e06 0x13525b9c3cd1582) (w 0x11245bac5a3078a 0x29745bbc1670a62 0x9fc55f4b7990c2 0x105c375832096f7))) (q (q (w 0x130c28b86950836 0x2dfe0d987d096fb 0x264434861115f1 0x82c31b4b818b5e) (w 0x11725c1c56f0bc2 0xab42fd86370ac6 0x1d145c181d30556 0x19442df85bd0de2)) (q (w 0x27e426184bf0c9a 0x100c3b98915138a 0x18444d38ac1155a 0xbb41684b858866) (w 0x1e740e980ad0166 0x16fc1c4820303d6 0x176c2f0874d0a96 0x1a743a285630a56)))))) (q (q (q (q (q (w 0x135c34a86f110c6 0x130c25f83c716ee 0x45c52889d913f2 0x2b0455684031522) (w 0x2e042198655134e 0x2e1443481670892 0x215c41184ef10ce 0x19325c3c86b10ca)) (q (w 0x13bc3088b850b62 0x208c4358ac1138a 0x31423c4b8990ae 0xe645c5c4ad094e) (w 0x2e3e0d48a9a971b 0x2b044e286110ca2 0x9242e04b9190d6 0x18445c9c64d0ca2))) (q (q (w 0x148c21586dd0eba 0x2b044e288571722 0x2e4643584bf0986 0x15622e0c75d0b81) (w 0x2e561cc875d8af2 0x4e420f80770cc9 0x2dbc253880706f2 0x1364381882310ae)) (q (w 0x1124495874b079a 0x10ac3738a8f08ae 0x131c3e88b9116e6 0x215c4fd84c3097e) (w 0x21ac495898d1712 0x28ee2b08a3a9723 0x245430886350c9a 0x2e4456089c5134e)))) (q (q (q (w 0x2e265c4886710d6 0xd7a5c8cb6f15f9 0xd0c51286370db6 0x278a36dc33310aa) (w 0x4140fd49e3836e 0x2e262778b88972f 0x14c45ccc3990ab1 0x176c2b0856310c6)) (q (w 0x2ab45b989f910ca 0xbb431b4b9b8866 0x80c0f581d30c3a 0x158c1c4854b0bc2) (w 0x294441188630e9a 0x2ab44fc89a7122a 0x14c41e74b9d90ce 0x1a743a2852b173a))) (q (q (w 0x16fc2de86950de2 0x2e1c1b78b9b0b5e 0x103442b8b7310ca 0x27ec25f84c3099a) (w 0x131c3e88b8910d2 0x2e1e433843310d6 0x116a5cdc36f079d 0xdb440381350e22)) (q (w 0x27642158b6f09b2 0x2a3c5608b730892 0x2e525b9c857079a 0x6a458a4b958a62) (w 0x2e7e05a845a973b 0x15242078a910f06 0x1bc438887450a56 0x2e74291842b06da))))) (q (q (q (q (w 0x27144c6864d0c5e 0x2b044958a5113b2 0x218c2d78857134e 0x2dcc4328099172a) (w 0x12dc25f84c70fa2 0x178a5cec8690986 0x3fc2564ba1877a 0x2e960d488071747)) (q (w 0x74a5d3cb791742 0xd741028ba9867a 0x14ac153854b06be 0x1d1413f8863157e) (w 0x2e5413385610b0a 0x17a42f186f10f62 0x148c215843516f2 0x29444ec898d174e))) (q (q (w 0x269c560892b0db2 0x21a441188570caa 0x131c3e88b7310ca 0x2e7426184b7097e) (w 0x21ac5c489fb170e 0x2de65ca809896e7 0x13525c3c26706bd 0x105a5cec783173e)) (q (w 0x2592190c41b0642 0x2e6c5bb4b9f874a 0x100a5bbc4cd0a62 0x15ac5d44bab96e6) (w 0x2e74295840f0a92 0xdb437887110e8a 0x147c30e861b0856 0x27144c6864d0ca6)))) (q (q (q (w 0x2b044958a5113b2 0x26443183ad134e 0x208c42b858d16f2 0x2de62d7849310d2) (w 0x2d842d784810c99 0x147c05a842f0856 0x27644e2898d09b2 0xf345478ac11256)) (q (w 0x124c42b8b7910ca 0x2e9c1a58a7696f3 0x6a42b088070c76 0x24544ec886b0bc6) (w 0x21a44d38ac11516 0x2dcc5d5886716f2 0x18d25cec86b1712 0x2d8424087258e4a))) (q (q (w 0x147c05a842f0856 0x24544ec898d09b2 0x2a3c4d38ac11256 0x2de45ce8865079a) (w 0x2e2443588570926 0x2de65d5886716e6 0x107a5cec5311551 0x1e7432b84d90082)) (q (w 0x14ac250854f003e 0x10ac37889c70e8a 0x2764381898d0a3e 0x2b0449589b714a2) (w 0x2d8c2258453134e 0x2e744318ba7870a 0x163404c8371075a 0x21a4411885710c2))))))) (q (q (q (q (q (q (w 0x216c5b184491712 0x107a5d5cb7316f2 0x2eb61c384a10032 0x11c217842b104a) (w 0x263426c85990a3e 0x26dc4ec87590e06 0xf344d38ac11256 0x208c2d78bab10ca)) (q (w 0x2dcc5bc885b16c6 0x2e9c29888629757 0x59c1b783ad079e 0x103441188570b1a) (w 0x2d8c2248869099a 0x166c1c281e2974f 0x195c0208047083e 0x1bc44e38745175a))) (q (q (w 0x136428f842f0856 0x27643ac8703131a 0x269c560892b136e 0x2eac5d38865079a) (w 0x216c5b184530896 0x2e24411885716f2 0x6a44c04b6396e6 0x2de629885a296e7)) (q (w 0x7aa5b1c4ef16c5 0x18ec1038017059a 0x15a41dd841d0a9a 0x215c34f836d085e) (w 0x2ea200bc91514a2 0x83c2b482ad0de2 0x184454486350c9e 0x13ec00b871107b2)))) (q (q (q (w 0x245441188570b5e 0x24ac3818ac1138a 0x127425080b108fe 0x7ae1c289a7136e) (w 0x81e1fd83f9082d 0x105c02280190cc9 0x184439243bb883a 0x81c00b871107b2)) (q (w 0x128423f80b103d6 0x26dc48a8703093a 0x21ac1c289a71256 0x5e4fd885b16c6) (w 0x29c45ce89611235 0x7ae1b783710af2 0x127425080b107b1 0x21942ca840f0d3f))) (q (q (w 0x21a40f181eb0132 0x7ae2d7886310c2 0x7ac3088b671511 0x271c3a987450e1e) (w 0x10ac27b86950de2 0x2d8c4358857085e 0x5c2e889fb10b6 0x1d644d38915136e)) (q (w 0x39c4ce41eb9582 0x51c0cc472581d2 0x1c4a4b0c183100e 0x128405883d90776) (w 0x2d4c2ca499d893a 0x1124551853110ca 0x2b043ac89a7122a 0x2a8e1bc886910ba))))) (q (q (q (q (w 0x2d4e04c85791235 0x2d4c43283d10b29 0x2a8c24f87250cca 0x1bc4373874503c6) (w 0x26741bc837b070e 0x218c411885710d2 0x2b043ac89a7136e 0x2d9e2d7892b0e06)) (q (w 0x184454483530c9d 0x149427d84f716ce 0x216c5b1886b03d6 0x2b044e2801713f6) (w 0x7ae2d7892b131a 0x103c5a9859510c9 0x1c3c0f1869f06f2 0x10bc37889c70e8a))) (q (q (w 0x21a42d7886310ae 0x10bc1bd899c96cf 0x18d4325835c9713 0x178c2f4856104ce) (w 0x245432a86d90a36 0x24545b44ba7934e 0x1b44b04b69934e 0x13924b0c0dd0336)) (q (w 0x1c943324ba9828e 0xf145bc886507a2 0x2a8c24f89610836 0x2e9c2928b690c8e) (w 0x78c34f87ed070e 0x1d4c3a2870f09fe 0x1a5437886e7138e 0x21a44c688630ba2)))) (q (q (q (w 0x24ac3818b8910ba 0x215c41189a7136e 0x1d4c5b4472589f6 0x258420e4aa38d2a) (w 0x10bc1bd85250942 0x13ec30887ed1546 0x21ac42b872509fe 0x27ec42d8b6310ba)) (q (w 0x269c4db80170ba2 0x7ac495898d0e06 0x1bf434f401789ee 0x59c1d6836c83d7) (w 0x127434f84490e22 0x59a392c86910ae 0x2e9e430837708ca 0x18e25d5c14709c5))) (q (q (w 0x1d4c5b2c63516ca 0x3144f34bad8d2a 0x177c121864e975f 0x17ec15481d30b7e) (w 0x15b4378874508ba 0x18445448b830c6a 0x27144d389150ee6 0x2e0e55689f91582)) (q (w 0x2ec62ed86470c69 0x21a439283791235 0x208c42b858d1706 0x2ece43189a7136e) (w 0x8a25dac3571511 0xf4411e81d312fe 0x2ed40f18a730b2e 0x2ecc43285b10bbe)))))) (q (q (q (q (q (w 0x2b044e287591046 0x1d144338aad13f2 0x1b7437886a50ac6 0x2ec42b0856f0ada) (w 0x245442b84fb09ee 0x149455689f9134e 0x219c219892b131a 0x2ece22486069763)) (q (w 0x216c4fd80171761 0x116200bcb6310d6 0x2ec62fd85f9016e 0x2ede2358b9502cd) (w 0x137c27183ed1681 0x170c1f085a29773 0xe9452b855c9777 0x138c1f6814b13ce))) (q (q (w 0x170c5054a5789be 0x282e43085e314ae 0x1394236814f13cd 0x15641d28a5789be) (w 0x105c1e28a0b0a5a 0xeb421785610766 0x17bc3088aa30c6a 0x1c0c4d3891510ae)) (q (w 0x282e2a085d11256 0x137c27183e31681 0x21a42358bb71532 0x5c435840d1416) (w 0x13dc27d8b6310ba 0xd72505c4ff0fda 0x74c19e864f048e 0x2ef6411851b05f6)))) (q (q (q (w 0x107420b80450721 0x2ec42a18529177f 0x271c37b870f177a 0x15ac2b486dd0de2) (w 0x215c54486110c6a 0x24543b986550db2 0x1c0c56089c5134e 0x150e27b84fb1256)) (q (w 0x2a8a5a1c46b1685 0x215c21784330a86 0x2a8e30884f709f6 0x21ac505854310c5) (w 0x5c5a188690926 0x177a2a1cb6310ba 0x24945c185b1176a 0x2a8c292854310ce))) (q (q (w 0x13dc5a188690c22 0x21ac411885709f6 0x5c2498b6310ba 0x24ac4c689a7122a) (w 0x2ba22a1caad13f2 0x282e509810b0206 0x2df41e28b9f14ad 0x12fc249885710c6)) (q (w 0x279a509c4c70fa2 0x2ee44b28aa388da 0x40c52b4ae987da 0x2efc1bc84ad15d2) (w 0x145c509852910ca 0x12fc42b86dd0dee 0x217426387d10986 0x2ec427f87ed09f6))))) (q (q (q (q (w 0x269c49587730e06 0x13ec30889c70e1e 0x12fc261849310ae 0x37407f8b229427) (w 0x10041fc85949647 0x2d8c509801696fb 0x2d0c434886b0a86 0x5e5b1885d002e)) (q (w 0x24544e2898d1565 0x21ac4d38ac11256 0x1d5a2a1c01710b6 0xeb459e4a138cce) (w 0x1e0412482ad041e 0x193432886350c72 0x1e06431886b1046 0x2de4559c3e1174d))) (q (q (w 0x2d4e48d8b530af2 0x1e041bc861b0e49 0x2174435853116a6 0x219c431886910b6) (w 0x16e415686668f03 0x194431a820f0eae 0x24544a38b690c9a 0x2d4e56089c5134e)) (q (w 0xbf431d820d06b1 0x165432485b903a6 0x1c3c0f1869f081e 0x186c37889c70e8a) (w 0x1e044328b530c3a 0x21ac206882310ae 0x150c201885b16c6 0x24544db86550db2)))) (q (q (q (w 0x2b044e28759134e 0x263428f842b085e 0x19423c0c0171256 0x2b044e2894706a6) (w 0x2d4c30d81ea96a7 0x21ac42b8781070a 0x2a2c2a1885b16c6 0x10ac21789a7136e)) (q (w 0x5c495898d0a3e 0x6a44c08a248a87 0x282c57247818c72 0x137c27183e3018e) (w 0x26062358bb71532 0x182c4c08bb90639 0x1844434846b0c0e 0x219c5458b530c1e))) (q (q (w 0x5c435840d0806 0x150e5b1885d0a86 0x21845ce837102cd 0xce41458a289303) (w 0x53c0ad87ed10aa 0xfb442984e90256 0x12a459289e7020a 0x184426387d10e32)) (q (w 0x2e4c3b78bb082b7 0x1d143af870f08ba 0xf0a514c6f1138e 0x157408281fb007a) (w 0xe642bc8965095a 0x117c51483f506ee 0x215c430858d02b6 0x217425f84b70986)))))))) (q (q (q (q (q (q (q (w 0x18442e884c70fa2 0x184436d403d8a82 0x269c48a86550db2 0x2ec42c783210a3a) (w 0x1a544e386eb0e1e 0x193432885af0b6e 0x24ac3b989c50e06 0xf443289a71582)) (q (w 0x12dc26188570a82 0xf64348611097e 0x2aec4f3839b15d1 0x1f44430815b08da) (w 0x168c1f683e1098e 0x184432685af081a 0xc8637e8bb082b7 0x56c43285290b6e))) (q (q (w 0x2b043b989c50c9a 0xf44318535134e 0x217442b88690c22 0x2d0c25f84b70986) (w 0x2d8c42e89fb002e 0x2ada01ec86b0a86 0x17e42fd8bb1016e 0x153c01f862f03d2)) (q (w 0xde44f388530a92 0x12a42538b25020a 0x12dc41188570e32 0x56e26387d1097e) (w 0x197c1e485bb0b29 0xfc33286570dce 0x214c4f3828d03ce 0xe2425681050206)))) (q (q (q (w 0x18542a4854b06f2 0x11b42fc85ff0c5e 0x208c42b815b0892 0x1f4442e84bf0986) (w 0x16ee4318529098e 0x208c42b858d1709 0xf4433801710d6 0x295c56d46db90d2)) (q (w 0xde41d28905078a 0x2d8c42e89fb174a 0x1c0c2a184c70fa2 0x10cc495898d0a46) (w 0x21ac00b803d10ce 0x21a436d88650b76 0x21ac2a18b6313f6 0x1d644d3877314a2))) (q (q (w 0x53c52645bb9582 0x67c1e287ed0db7 0x282c1bc8807120a 0x11ac25484a716de) (w 0x1c0c4c685230b76 0xf443384331256 0x2d8c42e89fb002e 0x21ac2a184c70fa2)) (q (w 0xf601c8220802f 0x264128836f0b9d 0x150e2988b790b5a 0x3ec0a380810331) (w 0x6d43e887ed0f62 0x201c0cd81b3035e 0x139402c85ac8b77 0x157c1de855a92cb))))) (q (q (q (q (w 0x201c27f89289453 0x55e0a881570fda 0x61a494c3a50959 0x1b3c1af49939326) (w 0x40c07c89e695cb 0x2d8e06780cc96a7 0x11de27280c908ed 0x2da61ba83e112aa)) (q (w 0x138c305812b1369 0xfbc00684749707 0x2e96076879c970b 0x19425dac3850939) (w 0x4d45d24bb78c62 0x2ef626b84a309aa 0xd625e0c91b10c5 0x186c5a482fd04de))) (q (q (w 0x2f0e32986510c3a 0x10b45e2c5bd0bb5 0x2e361b88b8c885b 0x2f1e1b7857914e1) (w 0x13925e4c0dd16b1 0x5c42f4bcb878a 0x2f365e484d6802f 0x13fc2ce8ba90fd9)) (q (w 0x15dc55a86fb0bc6 0x35c57984a2979f 0xddc2a48abf0be2 0x170c2b085830c9e) (w 0x17a42f585af0b8a 0xd741ad826705d2 0x26dc52889c50db2 0xe144d38ac10caa)))) (q (q (q (w 0x21841998bcf10c6 0x201c00b8493081a 0x13941f0810c81af 0x51c3f6410d89c6) (w 0x148c03684ff0332 0x26444c680dd083a 0xe14556892b16aa 0x201c54d8bce95e7)) (q (w 0x1fb42248baa979f 0x2a2c4db84ff093a 0x218a5d5c385134e 0x1f4425c8bab179e) (w 0x124c403840d01ae 0x218453040d7802e 0x5c2c08bd186e2 0x201c594886901ae))) (q (q (w 0x1fb427f89e081af 0x12e43e889e3036e 0x10345e788631756 0x217c00b8493100e) (w 0x16045e8801693c3 0x217c00b80d713c2 0x177c106857281af 0x11242fc86470bb6)) (q (w 0x1d5457984e308ba 0x1bc40db81470d2e 0x13ec3e887ed138e 0x12e425884b509fe) (w 0x27e44c685250a46 0x269c556892b0ee6 0x215c06b88670866 0x201c42f80170c5a)))))) (q (q (q (q (q (w 0x107a06bc8690b1a 0x11241e284a312c2 0x2d2c3f684e309ca 0x264440385bb035e) (w 0xe144d38aad136e 0x4341b88a6092c3 0x218c2bb85bb1696 0x201c00b886112c2)) (q (w 0x66407d8bae821b 0xf141f6841b00da 0x1f440a384e309ca 0x66c0d781b30fda) (w 0x219c2198aad1322 0x201c42f80d7021a 0x2a6c174835a81af 0x88c18b410d8c82))) (q (q (w 0x214c2d7828b0b4a 0xd1c1a58b1510aa 0x2b044d088071536 0x18fa4f0c53512c3) (w 0x2bce17489e38c1e 0x2ca634886a50455 0x11c10582eb047a 0xc5c18c835b06ba)) (q (w 0x2b0432a89a10db2 0xd2c42a88530516 0x21a44118a9b068e 0x29825d5c58d100e) (w 0xf841f68abb077a 0x2ee42728b45095a 0x16ec3e88b4b01fe 0x2eac40388610366)))) (q (q (q (w 0x35c42d8017081a 0x1bcc4e340d790be 0xe141fc85bb977e 0x120c2198727096a) (w 0x35e06b885c87f3 0xd2c01989f503f5 0x2eae2bb85590ab6 0x13ec59bcb370ae5)) (q (w 0x149410683b909ee 0x26342ed85df0a46 0x2ebe556892b13f2 0x219c2198bb98b62) (w 0x18b442b85411756 0x17fa5e7c865002e 0x214c145831915de 0x2a6c1a3834b10aa))) (q (q (w 0x191c2ca4aef900e 0x139422483c50bf2 0x13fc3f6814709c6 0x1dcc4d08aee97a3) (w 0x218c29489a71582 0x201c42e8bcf17a7 0x1e542914bcf90ca 0x21a23cac4ff0672)) (q (w 0x35c296885f179e 0x219c5d58bd2979f 0x219440380170866 0x7941ab82ce97ab) (w 0x156c32788530be6 0x201c54d834b15de 0x176c2ef856115df 0x1dcc4d089c513f2))))) (q (q (q (q (w 0x269c5608aad0d76 0x2eac43288670b62 0x2f4c5ea8807002e 0x21744348bcf10ca) (w 0x35e06b852d10be 0x2daa5e7c03303f5 0x2f3c2ac4b6b868e 0x1b640864bcf8ab6)) (q (w 0x2a6c328860f0caa 0x12b2086cac1138a 0x122c5304bd38732 0x2f3a5eac5770d72) (w 0x156c56c864505ba 0x137c2ce85e285bb 0x21842bb82dd17aa 0x18fe174863e97ab))) (q (q (w 0x5a5ebc5c30bc5 0xa344294bd597aa 0x11544f385ff03f2 0x1a5c32b845d0156) (w 0x157c42d837b138e 0x7403a847b168a 0x241420d837706f2 0x168c1e283e107da)) (q (w 0x15f42ed842d0b5e 0x215c43082dd0ac2 0x10cc2a0858d1046 0x24ec147885497b3) (w 0x195c22a80e70bfe 0x7403a847b138e 0x241420d837706f6 0x129c1e283e110b6)))) (q (q (q (w 0x215c43084df09c6 0x2bc2147c4331046 0xa3c22485f90c8e 0x15f42a885db085a) (w 0x269c3b980170ac2 0x19b455689f91322 0x149c219892b131a 0xa3c27d840286f7)) (q (w 0xf144828379092a 0x122c42d85f909be 0x18f41b88b450c1e 0x2f64293837b14c2) (w 0x1dcc434801710c2 0x2ab44fc8991134e 0x2f54433892b0cda 0x39c251428f90be))) (q (q (w 0x185c5c9437b88aa 0x195c3af89c709ee 0x1d403b837b0cc6 0x105c20f842f0856) (w 0xfb45a0885b070a 0x215c26f84e3078a 0xb9a3afc58d1046 0x160c15d800903fa)) (q (w 0x191424583231466 0x1f4442983070c82 0x128c25c80dd01de 0x218c42d8385093a) (w 0x170c2d141fd8892 0x28ce2c083769277 0x1d7c0fe8b4514c2 0x1744431886910c2))))))) (q (q (q (w 0x148a0fec5351776 0x10740c1852507f2 0x26442c6838516aa 0x10cc495898d155a) (w 0x17f414686568ebf 0x13043238853138e 0x279c2928523021e 0x1f44224846d1416)) (q (w 0x1d457484a7095a 0x106c1bc838906fa 0x168c1e283ed120a 0x15842ed842d0b5e) (w 0x215c4308b4514c2 0x216c21988691046 0x14d40fe88670ebe 0x27e44c6828f10c6))) (w 0x26dc3b989c51322 0x269c5608aad1256 0x35c42f801710ae 0x1fd90ba)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,136351119556687),(30,70124486732194071539032209),(70,113810124980367),(72,851278747542053002),(76,1094505017351143598),(107,8929007809693672398878),(134,9187262226725739954206),(139,3547447),(164,707150362641645626),(166,3984920108318981578781),(171,871575983245397609597494870104),(173,4126125181804858188639876288527372633315688537),(175,981886983952629915),(176,117661569892447),(179,1094503916161794222),(180,1035945575932559435),(224,80273610948643),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,1819482839713120290),(234,92918531571846),(235,95117554827398),(236,99515601338502),(241,194621209362531),(245,465525221353553111618991873852613650333762),(246,1324114368224616454),(253,819750800968704134),(254,8929282573251675635791),(255,1035927981128999046),(259,12322848430735546228806),(260,891425031574052344718489616454),(266,423371354281492506),(276,1342104577746755594),(277,1342130966025822218),(283,837765199746654346),(284,1053944578930204810),(328,11289668611578937106450),(329,11289920813158069854226),(330,11289920815357093109778),(337,837769598330101906),(338,1089973376486105234),(343,1703910595355811673423779280994325),(354,74962256293719262832951494),(363,136905372827879),(366,1121523866068074670),(368,968389381022212263),(370,1035946125889749192),(398,15705358563),(400,61479147849322213754589565080956371010),(401,134706416484532),(402,279807093712985205293582057552),(438,1805989635164799042),(445,103367400751573946060759059),(454,12027664488512367419398),(455,12027736546106405347334),(456,12175328519691929477130),(469,8486466158039729242251),(477,67963555842068352477073370509482319890),(487,8707921672962785788108),(490,12175256455500821782538),(491,12175328513094859710474),(492,12470512453668838203410),(508,3724378273398822601350042644508433372909527106),(513,4169401061505434845263),(534,1657386792259280973),(545,237709877973728782491457175568),(556,12470404365078758055954),(557,12470512451469814947858),(558,194620672491619),(571,8929210537655790100682),(661,194621209395299),(662,16242262243),(663,10551974489564368805902),(665,14362468447),(666,16242229475),(667,136355885252793),(673,8966198612941531070638),(675,72544035462844520277459032),(707,1080992019110232232),(708,74962293214232306819629256),(709,1117024664621220008),(733,454634856384087294663106886058077541941314),(736,14610325769466728251436),(741,131957302050988),(742,130307833036972),(743,131957301805228),(769,436899197002973215),(788,136355885252788),(789,837771247731761298),(799,136905574121529),(810,3539038),(811,14351864145614343323654),(812,4280153591239116816464),(813,14499438098204019736582),(814,14647012050793696149510),(815,1747425245675192354),(816,282267860300142206238763270162),(817,14942159955973048975366),(818,15089733908562725388294),(819,1842000837849972770),(820,207265727217724),(821,4169432579003828797472),(822,3514655),(823,3547451),(824,423371354281426970),(827,3350799),(832,3318043),(833,3514653),(834,3383583),(837,136351656443961),(838,1598824052305756226),(839,1769943243812044834),(840,1787957642321526818),(841,1805972040831008802),(842,1769960838145835074),(843,3187043),(844,120406859243667),(845,3186983),(847,6937420966373282454330931436748870),(849,3186987),(852,3350827),(855,3186995),(858,3350835),(859,127008023134415),(860,136905574195431),(861,3449143),(862,1292563883072208918),(863,436900847076114464),(865,10551929453568162258970),(866,6957436011155763432541146084761682),(867,118211795427475),(869,423388948615282714),(870,711649014735487006),(874,13825720415),(876,3547457),(877,8966104026352293486731),(878,1787975236655317058),(879,3187015),(880,113812742398087),(881,3219787),(882,826976288808761382545797021775),(883,1837514832556392514),(884,3285329),(886,70126220951341723301773511),(888,1824004033674281026),(889,3187019),(890,1035908187906162790),(893,8560329705974331457736),(894,1526766458267828290),(896,932340789974671393),(897,3514703),(901,1089951383434608754),(903,3187027),(906,208923651702844),(908,64987511220504433540210777),(910,3514711),(914,465545327549641549699088304010208299548742),(915,100949475365906288218857546),(918,1085494517682479240),(920,237712598388891330331636416540),(922,1080944184179867760),(924,127008761307271),(926,1612413468148555846),(927,702641815480746012),(929,1116972981198831736),(932,13208413754460270772294),(933,3514715),(934,72544035462844519069499462),(935,1589837196700745816),(940,3416427),(941,3481963),(942,1085494518957547718),(944,1053922586415644778),(947,10551947470165694996502),(948,27808651491856696322809878),(949,3023201),(951,3121523),(952,3416435),(953,3449203),(956,14905509707841683488820),(958,3579064710499651502097),(960,113645447055712126442864673),(961,1558298803491651610),(962,396364600662482975),(964,71637378225854510466957447),(965,9150548933140145455136),(967,1040455772629418119),(968,10551974509357457203214),(969,34456378341592113233592338),(970,32644576221327636767703069),(972,11437373169657520209951),(973,262466865186225991416331452422),(974,225330477507074490447171829766),(975,14942407684193755168834),(976,53332421574688),(977,2809950),(978,7637861869309471637638),(983,232760233658150531925342208031),(999,684627416971264024),(1011,136349642858551),(1013,69822329082286605218234503),(1026,69823509818040105039192202),(1042,225331384349017657608356577286),(1044,819735405792378934),(1046,837749804301860922),(1048,927821796849270862),(1050,963869287847886934),(1052,981864992377716826),(1054,711649014735487071),(1056,1414180314733232157),(1058,837771247530205330),(1060,4464634545524142047326),(1062,8412526043962317013138),(1064,1441184320109936669),(1152,133605361377478),(1153,111227595520068409375907920),(1154,12322934001327489499206),(1155,1612398074985767010),(1156,134156726853715),(1157,2629919),(1158,1117019159009239136),(1159,51681073430560),(1160,29319698112917294823981078),(1161,113813010899089),(1162,3449209),(1163,3088705),(1164,837722313356206107),(1165,1094503917638443206),(1166,12654903335411828588576),(1167,3088737),(1168,2454451367624149564049094705676313),(1169,1585320401054597151),(1170,13872496542763753201752),(1171,8486484160886587252763),(1172,127008022642823),(1173,3506270),(1174,2842718),(1175,3468397745861227175958),(1176,423355959239426062),(1177,3383390),(1178,3088478),(1179,1098995421160906905),(1180,12282347581),(1181,1085496717980836042),(1182,2891870),(1183,436900846807679008),(1184,3383611),(1185,14362591327),(1186,207996898847144976917209612322),(1187,544999332895195192),(1188,3481959),(1189,1914086473058533414),(1190,783712103176822811),(1191,4464634545523806421080),(1192,36573843362457421347078166),(1193,129207314825423),(1194,129207314825421),(1195,113812742267015),(1196,73753441132045579415355603),(1197,3547423),(1198,423369154989801494),(1199,1080949679992578107),(1200,71032730614370344121368606),(1201,96722109052197495193927712),(1202,1058470171944501387),(1203,86441664500191847218667534),(1204,1805342453135150661179098718863394),(1205,14631026783),(1206,9663946783),(1207,2454431560583041301546289728946210),(1208,111225640025567413313937456),(1209,1020099166546597750554042433568),(1210,1094477525801844870),(1211,51681073496096),(1212,1396182408629731366),(1213,175925820325936),(1214,508965588073840688),(1215,1711434386102509621),(1216,9150679564477508763822),(1217,2629947),(1218,3578934093467349237791),(1219,11678244918),(1220,963850593868234838),(1221,905332389169143944),(1222,3514721),(1223,2892097),(1224,3481935),(1225,240188780772685932243049463830),(1226,176478864769084),(1227,119861130018911),(1228,80273610948704),(1229,3383643),(1230,31243321877580584061201579937868077580969868541986),(1231,2842939),(1232,3416379),(1233,2580767),(1234,127008023109834),(1235,3440734),(1236,29319919527920163138961440),(1237,11326598117525976858630),(1238,172627285393434),(1239,3383607),(1240,4464634531777025081376),(1241,2629943),(1242,1414228693312036890),(1243,3449175),(1244,2810143),(1245,3383639),(1246,299616551824215101230518034457),(1247,2547999),(1248,1117010367546572857),(1249,1117010367546597430),(1250,3416445),(1251,1747442840008982594),(1252,7933050325029493072014),(1253,120410281820299),(1254,120410952876179),(1255,12986944728738600517663),(1256,18136064257745605194104854),(1257,113813010866315),(1258,1094504467595583658),(1259,3383631),(1260,3416411),(1261,118211393167502),(1262,9187528005075795230806),(1263,120410617798795),(1264,599234011892312375984973905950),(1265,136904768422005),(1266,13208413754460270542886),(1267,95667310641286),(1268,8633787858466026315806),(1269,8929278060856559296542),(1270,1053905541636317280),(1271,16309330130),(1272,8670987641972487217325),(1273,1414162721943052317),(1274,16174620839),(1275,16711983288),(1276,3481969),(1277,1117010367009792089),(1278,1085494517279801480),(1279,129206173802669),(1280,127007485706375),(1281,120410080493651),(1282,3039547),(1283,3383667),(1284,522468138336845856),(1285,7932883661052659376161),(1286,3039543),(1287,15200662114420902264888),(1288,3088699),(1289,1625828055736188962),(1290,3121529),(1291,34758794281953104350126106),(1292,207996898847144967019859886086),(1293,163423802844818827630396653574),(1294,1116979576859156510),(1295,113809588076679),(1296,1666398390298755122),(1297,8080390061846948790368),(1298,100067236061241),(1299,1711434386572542012),(1300,127008761258150),(1301,129207784136843),(1302,13651108582383788974135),(1303,8486488679886425268424),(1304,11585073225236054728730),(1305,9187564044325960188108),(1306,133605831123122),(1307,13355960682153647882282),(1308,1950091627960090666),(1309,16174129257),(1310,16175136817),(1311,86444616281004057234194446),(1312,222854597391614747001399820298),(1313,1058466323049865370),(1314,1711429987989159996),(1315,13208990287230585815110),(1316,1062978718568890507),(1317,118211393167510),(1318,1094495120404332698),(1319,1657386792460615728),(1320,3449191),(1321,1040449725315760270),(1322,13892804747),(1323,8080642289267020898438),(1324,118211393175753),(1325,118211594117267),(1326,9150670557827942875336),(1327,968389382498336903),(1328,1121529363693338836),(1329,1053962173465329862),(1330,1711504763168587868),(1331,16711065705),(1332,9187577558973267345608),(1333,1914089222441615402),(1334,1338785127390257708630002326650886),(1335,136905439903956),(1336,132506856521932),(1337,8855491093357478527050),(1338,119861130149983),(1339,100067236315193),(1340,106389641527148872540094481),(1341,133605361377430),(1342,129207314784410),(1343,133605361361050),(1344,16712106153),(1345,133605361377482),(1346,123615875086320927760375818),(1347,28411933701941508876410894),(1348,544998783139381304),(1349,436900847076180000),(1350,67962582286409492337299852447543574538),(1351,3948026620722459328591),(1352,53332421525578),(1353,1842005786189168674),(1354,1099011915513651410),(1355,1292566082363932698),(1356,1053962723422486732),(1357,11677442078),(1358,175925618802717),(1359,32644465531862044113453116),(1360,9002979499001490104468),(1361,8080642294214823067782),(1362,1630365194696540234),(1363,136905372786864),(1364,9150679560628882538706),(1365,202863855140896),(1366,3473502),(1367,51680804995104),(1368,16174678121),(1369,8966176086145422131374),(1370,9187564043217320509472),(1371,12507189738243388162054),(1372,86441664356061815668711446),(1373,564565645462391544464620978314),(1374,1040449725517127830),(1375,98967724851368),(1376,3407966),(1377,134156727500883),(1378,68457533962634561813402957438960287778),(1379,720663361889615895),(1380,13577312604388663763017),(1381,136905573720243),(1382,95667176087585),(1383,423381800648753166),(1384,17780128354218605611770854808033230882),(1385,423355959239458838),(1386,1292563883072307222),(1387,116004987035722),(1388,136904701657257),(1389,95667981393953),(1390,8855491093357210075196),(1391,118211594076231),(1392,106389051217824415813804064),(1393,131953073168491),(1394,226503153811488),(1395,7343049349592778218679346689310795),(1397,14698102867),(1398,1035945575932575944),(1399,284383559286102733752279852176935657347128677907046430),(1400,12986944728738600452127),(1401,136904767873081),(1402,436900847009005599),(1403,3121246),(1404,63778922938460),(1405,2332702434897596765213021073326086),(1406,95668115611681),(1407,522479686363365436),(1408,783713206245531681),(1409,63777983397948),(1410,208923115028572),(1411,16174678125),(1412,508966138500857936),(1413,8671005660219421860040),(1414,15680155844453767626766),(1415,3984933619666612846617),(1416,157783945576480),(1417,14020043460559512240179),(1418,783685715099353118),(1419,5903647234054167822471),(1420,8966176068551625236614),(1421,12282347578),(1422,423370803921633306),(1423,680095222927187994),(1424,1121523315976364201),(1425,708166688654197874973787553818),(1426,14430126215),(1427,13893189703),(1428,32038452879353364712013834),(1429,13893189767),(1430,13208332681418425622535),(1431,8855504637700056121546),(1432,8855495625552529318092),(1433,14430027799),(1434,103366625961301253300871193),(1435,297137347494770285183347736616),(1436,277331515939597768003812868140),(1437,277331515939597768003812868157),(1438,277330306866150144393414508578),(1439,914326391666892934),(1441,133605361377454),(1442,120410953392302),(1443,8080624277617290469522),(1444,279807395206457740615961870370),(1445,986383986577334406),(1446,1657386792460812368),(1447,1950108670390321181),(1448,2068998919981883390543564107759622),(1449,968369587665166474),(1451,75264524642109967228846280),(1452,14429634643),(1453,16711614581),(1454,16711065657),(1455,51681006321696),(1456,282276323961615262142807162898),(1457,63475173277808086433841299),(1458,931039717331005828323848421448),(1459,18180583259938992494884435251912248526217659813596875088060492),(1460,1090000317138518221),(1461,95668182868019),(1462,284755528955165385041084342351),(1463,118211594150041),(1464,1666456664415027250),(1465,100616991678497),(1466,856725842479827993193997885522),(1467,57494040027610030316928122996459798619),(1468,1094504467595583690),(1469,8892141388779387945105),(1470,1630361895557636173),(1471,95667712958497),(1472,71637525682697013197258844),(1473,94909679945351480543248443),(1474,65894353330339971014951115),(1475,175933739171872),(1476,31243321877581082602834589758426393108004337106978),(1477,1089990971021230278),(1478,1089998118048161993),(1479,95664021676065),(1480,7933045803284635066401),(1482,8966203116541158547657),(1483,64986183027920525952475270),(1484,1044962122311327945),(1485,8707921672962785788105),(1486,74962366992199753001500882),(1487,127008022667399),(1488,132506990485703),(1489,118210788843673),(1490,15121733229686741401824852754185773074),(1491,8966176086145489240238),(1492,120410080534685),(1493,9187564043226314031263),(1494,62476170260689030679289816832616759362),(1495,2434168959531839649102668092686368),(1496,916177787583101432530488442964),(1497,134156727894099),(1498,103366958029716727928602703),(1499,14020070482157679116345),(1500,2434168959229608194199010799009824),(1501,1085496717980950733),(1502,31608786462671182272850976799686987851706164068383),(1503,6775141880085588885621298107613254),(1504,8966176093291911954534),(1505,7708107967586952826349834388078626),(1506,1657386792259289165),(1507,132506856513737),(1508,14429085719),(1509,14698102859),(1510,104580015920006067334103063),(1511,8560329705972183711912),(1512,61484137579599212373226930445082173533),(1513,127008023060630),(1515,132506923630797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b42e38059046d 0x12542fc428f8b46 0x2ba62be85588ebf 0x147a5a0c57d1731) (w 0x29825aac4f70962 0xd6a5c9c3710b02 0x2e66199865116ba 0x137a5eac219157d)) (q (w 0x2e1c2f4447788ee 0x117c1704b8785d2 0x1bec322855b179e 0x15dc5c98ad914c2) (w 0x215c0d48bae85c3 0x129a5ecc5410c5a 0xccc1ad4aa39546 0x2cde1068b3697b7))) (q (q (w 0x11b45eec14b09c5 0x295c1f189e717bf 0x10cc2d88bd897c3 0x103443082e110ce) (w 0xccc1ae42e1802e 0x219429682e097c7 0xdd42458a9885c3 0x2f964308a610c7a)) (q (w 0x2b4c05980750cad 0x2f843f64be79262 0x2f9c505819f000e 0x17fc1fa8617138e) (w 0x11241bb80dd0bf2 0x216c2538b45095a 0xde41c2838906fa 0x2e4c5f285610a92)))) (q (q (q (w 0x1034411885710c2 0x1dcc5288529002e 0x217c1708863134e 0x17ea5a2c86510d2) (w 0x199c1148619050e 0x1932354c8230d52 0x1aa437384f70c2e 0x176c2ef823d0ace)) (q (w 0xf441e48ac90b2e 0x219c53984330b62 0x1e343b1852910ae 0x1d644d387731266) (w 0x218c5a288651582 0x217c42e886905c2 0xb7206bc1fd01ae 0x1a740f641fd8aee))) (q (q (w 0x16042ed886685c3 0x175c329469d8ac2 0x197c35182288d53 0x269c3b985f88453) (w 0x11745b585fe968b 0x1d144f0858d0a82 0x2a443b983c70de2 0x12d42288857134e)) (q (w 0x35c2778b6d0962 0x1e724f0c80710d2 0x2ef426b8387026a 0x2a444f0871d0e96) (w 0x12d422888231256 0x35c2778b6d0962 0x2dba4f0c85f10d2 0x6cc2ff87d10892))))) (q (q (q (q (w 0x25845b5810d0a4e 0x21a44d38773100e 0x217c00b80d709de 0x178a5b6c9e110b6) (w 0x2ef63078b05960a 0x2bc25f0c5770d72 0x2db45f088670866 0x13bc499878d0e6e)) (q (w 0x2bc600b80d710be 0x180c00a842f0f39 0x185c23181a913ce 0x170c11a864d06ee) (w 0x168c2d688550b5e 0x135c1e2813b026a 0x2e4c17284491522 0x13bc206882310c2))) (q (q (w 0x1d2c499878d002e 0x14d443480d71256 0x219c2198af497c3 0x216c5b68af117c2) (w 0x278606b885f13c2 0x49a578cbcd030d 0xc2c5bf4af58072 0x2aac2f04b6d957e)) (q (w 0x161c0ee83229557 0xf142d54bcd94d2 0x16c42f886588b57 0xf344338a730866) (w 0x21a406b84ef151e 0x16dc50c465990ca 0x16541c4837d008e 0x218c29485490b36)))) (q (q (q (w 0x1d643c186590aee 0x113c22b874b14a2 0x2a3c49589a71582 0x21a400b882310ae) (w 0x35c2778865079a 0x178c433437d8ac2 0x183c32685af0b62 0x5c499878d0c7a)) (q (w 0xdf406b84ef10ca 0x2bea06bc9e110be 0x6cc292437d889e 0x1e8c2288bb48713) (w 0x59c1de84aa889f 0x17a413f87b08957 0x24e45044659886a 0xba418387d10366))) (q (q (w 0x278656c8bce8f47 0x2ace2be8ab30a85 0x148a57dc4710c19 0x172455f476b8ed6) (w 0x187c1b58572976b 0x2f8620284de86d7 0xc1c3e884b90711 0x2f962198b4c8713)) (q (w 0x1c0c38e84f71339 0x10cc1c2892b0806 0x13ec5c48b3697cf 0x2f9c2018b550bbe) (w 0x1cdc21985b117ca 0x1c7438189330ec6 0x2d544ce4b379256 0x13bc3c68b049713)))))) (q (q (q (q (q (w 0x1ae43078933160b 0x5c20188670aee 0x2dda5f4c85f09de 0x2f942ed88650b5e) (w 0x219c3b1874b0866 0x15842bb89331256 0x13bc06b8017081a 0xec420b4beb90be)) (q (w 0x11f405a8b61085e 0xf3454785b70f06 0x19342d78b7710ca 0x1c0c3a5863d0c1e) (w 0x215c499892b0f1a 0x5c06b85ef081a 0x2fac5f4885f09de 0xc745d98a8e97d3))) (q (q (w 0x25744294bb390ca 0x12ac14180dd05b6 0xb6e06b82e90c16 0x12ae55f830916fd) (w 0x93c42a81771299 0x4ac2d489ff045e 0xf14255c4ab129b 0xb6c22484d709aa)) (q (w 0x148c43285af0336 0x161c2198be50d3a 0x216c42f84ef10ce 0x1d2c49987630e6e) (w 0x19042b08be91256 0x12aa16dc0171502 0x152420785230336 0x13541e285a30a4e)))) (q (q (q (w 0x59c04c844909ae 0x2a0416d85811766 0x13bc00b80d70c82 0x1d2c499873710be) (w 0x218c4d38a511256 0x148a16dc56117d2 0x103e21985e106aa 0x12ae224860116e9)) (q (w 0x1124172458782ce 0x16042c38865151e 0x19442d7840f10ce 0x103416d860f0c9a) (w 0x217c277801701ae 0x1e343b1873710b6 0x2fa4495874b1266 0x1d2c25542db8ac2))) (q (q (w 0x16c443285af1256 0x24cc3c6860f0c9a 0x12ae06b885f09de 0x2d8405b80b112b9) (w 0x25345b649ff88fa 0x27fc26b84d5078a 0x214c2558167075a 0x148c432819b0f46)) (q (w 0x10cc20185b10b7a 0x24ac3a585ef10ae 0x16bc32282e90c46 0xb6c31e860f0c9a) (w 0x13bc00b873701ae 0x12ae499878d10be 0x2dea3d1cb8f170d 0x10d42f687b10432))))) (q (q (q (q (w 0x12ac3d18866929b 0x183c32686510b5e 0x1e3416d863d0c8a 0x13bc00b89330d9e) (w 0xf1c37842db90be 0x127426a84b50962 0x14ac30387450892 0x12ae29385ef0b1a)) (q (w 0x10ac020801b1431 0x107c2258453085e 0xf3454786e50f06 0x24ac3a5870309de) (w 0x16042c346e5870a 0x161c20788668b0f 0x183c32686510b5e 0x153437288650956))) (q (q (w 0x1d2c52883850a92 0x1cdc3b1878d0e3a 0x24cc49589a710c6 0x208c42b856117d6) (w 0x217c277801701ae 0x12ae31e8016881f 0x152419d85671691 0x12d437887450a56)) (q (w 0x10cc20185bd16aa 0x215c32287a310ce 0x1b3c00b85ef1046 0x19444d38a510e6e) (w 0x2ddc43183850b1a 0x183c32685af01ae 0x24cc3c6840f0956 0x24ac3a5885f09de)))) (q (q (q (w 0x2c144334587881a 0x19342c388650b62 0x24cc3c684ab0c1e 0xb6c207885f09de) (w 0xb6c5a1885c85b7 0x1cf45dd440f81ae 0x16044318ba7070a 0x218a255c5610aee)) (q (w 0x1bdc5df83851566 0x10b45aa84b50dba 0x12ac43384330806 0x217c00b88570b1a) (w 0x1cdc06b82db10ba 0x24ac38189330ec6 0x103c42d89a714a2 0x14741ad45878ac2))) (q (q (w 0x3a433383bb0676 0x1f44183885303ce 0x12e41fa823b0dce 0xddc55f84b50962) (w 0x119415a849d0946 0x181c30482e90892 0x208c42b88610c82 0xb6c42e885f002e)) (q (w 0x105a372c38501ae 0x2afc2d7858f0cb2 0x1b9430786230c9a 0xc741c285490a9a) (w 0x15dc2c1858110c6 0x161c4328be510ce 0x217c06b80170ac2 0x24cc3c687630d9e))))))) (q (q (q (q (q (q (w 0x2944495871d0e06 0x161e207885b134e 0x19661bc83851781 0x183c32685bd0b75) (w 0x100c5aa84b50c7a 0x217c00b88570866 0x24cc3c6873705b6 0x19642c6892b0e06)) (q (w 0x35c207885b0b0e 0x219c5de863c881f 0x24cc3c68017081e 0x16c4532440f8b0e) (w 0x161c499878d002e 0x148a207c40f10ca 0x19442d7894d171e 0x191430786230c9a))) (q (q (w 0x161c20788670c7a 0x35c49987370f1a 0x2f9a207c85f002e 0x2194559886307f2) (w 0x208c42b85d117ca 0x24cc3b1885f0bde 0x2d0c42d892b0e06 0xb6c42e8017081e)) (q (w 0x102a1fcc56101ae 0x1fb40348417078a 0x2afc2e4885f09fe 0x1b9431083770c46) (w 0xc742b083850a9a 0x218c4d38a510956 0x2d0c42d85830aee 0x24ac381871d081e)))) (q (q (q (w 0xb6c42e89330d9e 0xfe4433858101ae 0x7aa034c861002e 0xe14034842f0a2e) (w 0xfe4433857710c6 0x24ac38e85ef10ae 0x216c42f84fb09ee 0x217400b840f1686)) (q (w 0x1b72034c0d705b6 0x2efc39286f7096a 0x17bc42b858d0cb2 0x90c19d866683d7) (w 0x83431e860f0c9e 0x2cdc1dc85df0dce 0x7ac4328be50b62 0x18b441188570866))) (q (q (w 0x24cc3c687630bde 0x13dc495871d0e06 0x2d0c42d885f09f6 0xb6c42e8017081e) (w 0x1c921fcc06901ae 0x17bc32c81eb0a2e 0x2a645f085e283d7 0x218c0ed8bcf0c02)) (q (w 0x2e24292838516da 0x17bc206882310ae 0x12ae1c4862310ba 0xb3c16980e90529) (w 0xccc19d86670406 0x2afc11d835f06b6 0x1b9c3e886b50616 0x12ac25a84b90a32))))) (q (q (q (q (w 0x208c42b838910a6 0x24cc39b86cf0bde 0x18f431189a70d76 0xfe4433864505d2) (w 0x2d0c42d806903d6 0x1c0c38e84f709f6 0x5c42e840f1256 0x5e06b885f05b6)) (q (w 0x1a7c1c28b670bc5 0x10bc28b836d0e22 0x1a41fc8867002e 0x13dc27d8b4310b6) (w 0x2b04207871d0eb2 0x217c2f788571256 0x5e06b82db10ba 0x2f52034c065013d))) (q (q (w 0x35e2f185eb0b8a 0xb720f5c9590c0d 0xf1459342db8a62 0x266c16ec49d09aa) (w 0x1c0421243f99376 0x2cc41ba8476881f 0x108c2bb85510957 0x17722c3c3e715da)) (q (w 0x219c56e85b106aa 0x4ac0ca8a3e86ab 0x26ec24e844909d2 0x14843a0873712b6) (w 0x10941bc870100da 0x65600b88590846 0x290232cc39f0ab1 0x1d2c16e46e58096)))) (q (q (q (w 0x5c42c892b0e3a 0x28fa39ec45105bb 0x28fa3d1c06d011a 0x1124274812b1696) (w 0x2cac1bc806d093a 0x8da4a6c423084a 0x282c5ac495984a2 0x103c1e283eb1522)) (q (w 0x218c294854893ff 0x108c4d28a3f86f2 0x1adc51f84a69483 0xf145488a3f8892) (w 0x27fc4328a659482 0x21643d089a714a2 0x279a547c869002e 0x16b43e882350d8e))) (q (q (w 0x1b429a83770a5e 0x109459589a50726 0x2a3a11ac8610846 0x2b14433452f8ac2) (w 0xfd42d185af0b86 0x269411a88630a6a 0x257211ac82310ae 0x2d4c2a48a770bee)) (q (w 0x12a4431837901ba 0x2a4422486b7094e 0x214c11a83c507d6 0xed409d88550686) (w 0x27fc086852315e2 0x5c42c8a6510ca 0x24cc39b852f0ac2 0x2944495874b0cda)))))) (q (q (q (q (q (w 0x1aaa086c869134e 0x12b211ac2730d1e 0x1522297c3a112ae 0x174c548895d0bee) (w 0xb7c30183c510a6 0x21944b085a313fe 0xba42f188670b62 0x1adc29a88630c8a)) (q (w 0x129c1bc801710b2 0x298424584a901ba 0x16bc4d38a5110c2 0x21a4499878d0c9a) (w 0x436086863d0c1e 0x29041e28a3f09a9 0x180e245837685bf 0x279a086c10d10bd))) (q (q (w 0xf5a355c08500fe 0x148a4abc9c70de6 0x16344ab83f7081e 0x1241e2885910ae) (w 0x195c078898692c3 0x128c54680ad100e 0x1094207837900da 0x216441188570846)) (q (w 0x2d3443340ad802e 0x27824c3c5610aee 0xe264c386450712 0xf2c4e380ad0dcd) (w 0x5c42b896110ca 0x24cc39b84b1096a 0xf1439e871d0cda 0x1d2c26a84d70092)))) (q (q (q (w 0x2b643484511256 0x109a1e5c3c5081d 0x2b442d49618e02 0x108a056c85f021a) (w 0x43600b885907ce 0x158452883db1481 0x2d0432c89a706ee 0x117c08688650a5a)) (q (w 0x218442d86b7073e 0x43600b885910d2 0x18f4530848b12a5 0x218421183950b0e) (w 0x12e459a458787ce 0x5c2c38858930f 0x2b442e810d0926 0x191418389e08b0f))) (q (q (w 0x28fe137866693ff 0x193437382430c32 0x2b742d884390bba 0x27fc2b0857710ce) (w 0x12d425884b90fa2 0xe243c6882310ae 0x219449987370ec6 0x15842bb83548713)) (q (w 0x2a2c0d987d113fe 0x219449987630712 0x137c23386aa86ab 0xd521c4c42508ee) (w 0x217c08685870a5a 0x436056885d10d2 0x8dc236832709d1 0x14bc212805513ce))))) (q (q (q (q (w 0xf9c2d185ad04a2 0x19345388ae280ab 0x18f4530860f06ea 0x2a8a193c86510c2) (w 0x29042a483e906f2 0xc9a1aac52f0a52 0x21a443283550ac2 0x27fe5058a8a8b0f)) (q (w 0x269c3c68a510b0d 0x216442d80551266 0x11da02ac85d002e 0x161e1f38aed06e2) (w 0xd7454586490ebd 0x16bc2f482670e02 0x109c1e28a730b2a 0x15842a483790846))) (q (q (w 0x14a400b8859064e 0x2944499878d0d9e 0x2b043ac89a70ee6 0x124c2c3886910ca) (w 0x2174431853500aa 0x2b4086801710b2 0x2cfc213405590be 0x2b61cf89a50a5e)) (q (w 0x2b2086c04912ad 0x201a193c6b708da 0xf9c25545878316 0x1274010838e8957) (w 0x3142564021893e 0x2b635b839f015a 0x192642d89fb0e79 0x216402a885f015a)))) (q (q (q (w 0x161a3afc869002e 0x161e03680dd032e 0x2e023afc75f10b9 0x108c520c5a30726) (w 0x27fa532c01710b2 0x279c22484a90e32 0x29941e283eb09aa 0x1d2c00b88590a5e)) (q (w 0x282c25647199256 0x14d438c864893ff 0x154435885f0ebe 0x2162324c85d10d2) (w 0x2e2a38cc017015a 0x16b23afc3710726 0x2902532c3eb13a6 0xf9c19384230a6a))) (q (q (w 0xc9e435801710b2 0xf9c4fd819510b5 0x217c02a801710b2 0x6563248055064e) (w 0x131c2568b530fa1 0x19261ee893a864f 0x139449dc0c9168d 0x2e5a520c3e712a6)) (q (w 0xc9c25687d1000e 0x1cf442e4327898e 0x21643808a8a8e7b 0x5c42c8425002e) (w 0x138c0a58ada94ef 0xe8c24e89e70892 0x24ac38e896106f2 0x1cf400b88591516)))))))) (q (q (q (q (q (q (q (w 0x5c42c8a7707d2 0x27ec434885b0e7a 0x1cf602a885f0e32 0xe3248fc91f0a41) (w 0x152c34a80230dd6 0x158c21e84390c26 0x215c433874d0a8e 0x269c5288863002e)) (q (w 0x282c22484ae94ef 0x109c1e2805709aa 0xf2c2ca4a8f8846 0xf2e1c98a5d0b5e) (w 0x29dc551c861151e 0x5c42c8a8b0a3e 0x1d2c49987370a52 0x218c56087591256))) (q (q (w 0xb7a559c49310d6 0x5c42c88670ac6 0x269c528892b0e96 0x2b1642e886910c6) (w 0x11242698b230951 0x18bc2d785f90b2a 0x2b1455182df14ba 0x2acc263875f0fa2)) (q (w 0x5c42c886110ba 0x24ac3a5866d0a52 0x1d644d3877314a2 0x21a443588631582) (w 0x108c1f489fe85bf 0x147c53b83cb09a7 0x5c42c88611516 0x1d6449987370a52)))) (q (q (q (w 0x124c43588631582 0x17e431783548797 0x13341e5815b0892 0x14a400b885905be) (w 0x218c4d3877314a2 0x165a0adc86910d6 0x74c2da85dd047a 0x18ec2a586f1040a)) (q (w 0x10f421c86130c2a 0x215c43385470ac6 0x1dfc3b185291046 0x1d644d38a511266) (w 0x286216fc8631582 0x16542cb83f70096 0x15842b485e30b5e 0x15242268455003e))) (q (q (w 0xde42a7849d0942 0x2a2c28f82df12c2 0x215c0ad885b13f6 0x14a400b88591046) (w 0x24ac38e89330e6e 0x2b043ac89a714a2 0x21a4432886b10c6 0x15442f81950e7a)) (q (w 0x56e1358a3e80ab 0x6562b581e70a95 0x103a16fc0ef0315 0x10921aac85d07ce) (w 0x103e35583cb878a 0x59c224846f1522 0x59a309ca8f0726 0x134c235873d8726))))) (q (q (q (q (w 0x24ac3a5861310ba 0x148400b885900aa 0x24f428f84410f62 0xdda4ffc86710be) (w 0x29de0b38a3f88d2 0x21841d1839513ce 0x15f453b86aa951f 0xf74547891b084e)) (q (w 0x2184298854314ca 0x109c2e9890694ef 0x14ac0d48701162a 0xb7422586f10e8a) (w 0x21642c685ef10ae 0x10f421c8521002e 0xd544d38a510a3e 0x218c29089ff10b6))) (q (q (w 0x219c22087b114ee 0x15442f893d0a3e 0x13521aac01710b2 0xdaa483caa51212) (w 0x90c33387570ef6 0xacc2ed85df041a 0x1de6378877886d7 0x24f42908b8f15b9)) (q (w 0xd56435885f06aa 0xb72484c01d071d 0x260642d89810892 0x22425080ed100d) (w 0x108c212866506f2 0x1b9c48383c507a6 0x10e421e860f0f62 0x1d6428f864d0882)))) (q (q (q (w 0x1cdc3c6871d0e96 0x24ac560844b08a6 0x21942d882dd1266 0x219c41188571302) (w 0x241e42d801710b2 0x29ca4c0c3e70a85 0x1a5c37981e315ce 0x10e421e861b138e)) (q (w 0x1e343ac851f0c9a 0x16c44998ac10e6e 0x241c42e898110ca 0x216442b85410e32) (w 0x18b443385ef002e 0x1a5e42f805506aa 0x1ec4309835315b9 0x1d2c28f863b0882))) (q (q (w 0x24cc49587370efe 0x158c00b88590f42 0x254a379c86710c6 0x183c2a3471988d6) (w 0x11ac38c831d0c0e 0x5c42c86f310ba 0x1a5c42f805506aa 0x194c12185dc8de7)) (q (w 0x1bc41028b4903a6 0x149c21c843d0a96 0x2944303851f0c76 0x1cdc3b1877f0f1a) (w 0x1124225860f0c3a 0xb742a38933134e 0x218c2b1882310ae 0xde439242dd90ce)))))) (q (q (q (q (q (w 0x1c7428f84390846 0x24cc495861b0e6e 0x21741f388670a8e 0x1aaa392c01710b2) (w 0x17bc392490788e2 0x90c10586668e4b 0x10f437385dd0c76 0x186c3b1877f0872)) (q (w 0x24cc56e83250c3a 0x1c9443285b10a8e 0x158c379885b05ba 0x208c42b869710c6) (w 0xd54433805510be 0xacc21c877885bb 0x59a192c64d06d6 0x2a3c48d857d15ae))) (q (q (w 0xf141ee83eb10ba 0xc921aac5431302 0x2b7449987630f1a 0x215c1aa88650b62) (w 0x150443385ef1046 0x2b442d84b1096a 0xc9600b885910d6 0xacc1aac4850ef1)) (q (w 0x150e1f5842486d7 0x1ec42a3c6ab13ce 0x181a34bc4410a5e 0x1c9623086f38c42) (w 0xdae329836b0c99 0x2b3239ec73d094d 0x11bc34b85230c26 0x2174495874b0e7a)))) (q (q (q (w 0x5c42c885b0e32 0x184e433805510be 0xf9c4c0ca9110b9 0xde424a8423078a) (w 0x174c3a2852b0a92 0x215c21c836b0de2 0x174e25884b50b1a 0x1aac21383970a8d)) (q (w 0x11d43108a688a8f 0x2164430854702ce 0x4824ffc4cd002e 0x201c0678a7781ee) (w 0xec0d781a90fda 0x2a8e0da87b10336 0x59c22481691521 0x6d43d889ff1546))) (q (q (w 0x10920b4c01710b2 0x59a4ffc3e70d56 0x21744ff84711546 0x148c0da87b102d2) (w 0x269c3c68a510ba6 0x21ac43385ef1266 0x124c00b885910c6 0x24f430984b90fa2)) (q (w 0x217c02a82dd064a 0x159c121869282d3 0x187c2ed85df0eee 0xdac24282b30872) (w 0x1d8c3c68ac90c9a 0x21942d8893315ba 0x215c192886302d2 0x1542f7885f1046))))) (q (q (q (q (w 0x27ea0b4c2dd10ce 0x5c42c862d015a 0x174e1ee8424864b 0x21842a386ab06ee) (w 0x240c0da876a8c27 0x11bc34b86130f62 0x5c42c873d08c2 0x152c011838c8d2f)) (q (w 0x112426a858f0e9a 0x16cc34a86eb1722 0x158c42b85230bb6 0x1d8c39b886710c6) (w 0x2944495874b1266 0x1e2011c017134e 0xfc2a6818b03d2 0x2d4c1bc880710a6))) (q (q (w 0x129c5b780dd020a 0x103c26a438d8952 0x19dc1c6844908de 0x110421c87b10dce) (w 0x12dc42b80230a3a 0x218c34b88650ac6 0x19b443384c3097e 0x269c528892b0e96)) (q (w 0x18b44fd84c70fa2 0x2174192801710b2 0x5a431689fb1686 0x8e02a885f05ba) (w 0x19620b4c4050bc5 0x15dc35c86b70c02 0xddc2c08a7085bb 0x16a429787a4864b)))) (q (q (q (w 0xe3639e846f0132 0x266c26a83c514b2 0x1ec40da85210e6e 0x1124230846f0c26) (w 0x217c38c873d10ba 0x147623784a8881f 0x16ce03f86ab1416 0xf7c505851d13cd)) (q (w 0xc94300c5b3084a 0x14bc0da87250f62 0xb74207831d1516 0x8c02a885f10c2) (w 0xb6a207c01710b2 0xdbc58542db8aee 0x191431180d68c27 0x1c0429040d78c7a))) (q (q (w 0xfe41bc8737084e 0x217442d86c5093a 0x59c5d3844907f3 0xb6c30980d70b02) (w 0x2ed233bc01710b2 0x17ac53886230432 0x15dc35c86450bc6 0x2a6c38a81ea8d2f)) (q (w 0xdbc1ba8a2f139e 0xfcc23286068d8b 0xdc43108aed0756 0x1e3436283ab864a) (w 0x1a5c18e89330e6e 0x5c42c867710c2 0x8c02a885f081e 0x16041f5838c87e7))))))) (q (q (q (q (q (q (w 0x11bc29780d713ce 0x11ac4c0440f8e7a 0x1524254858f0892 0x108c21283790b0e) (w 0x2ac23e8b608b0f 0xf7c42e89e709aa 0x15842c383c507b6 0xed41b585af0bc6)) (q (w 0x124c2f788570a46 0x24cc3c687370a5e 0x2944495874b0cda 0x219416e8863134e) (w 0x5c42c886b081e 0x18043d8458787ea 0x21642978587036a 0x1c941924587802e))) (q (q (w 0x103c18e88610b0e 0x5c42c886b05ba 0xd7c5c7835885bb 0x190439782e90db2) (w 0x18841e2826709aa 0x2bb422485e910ba 0x59c04c8ba706ee 0xb6c30980d70b02)) (q (w 0x26600b885910c2 0x214c09c81e90cc9 0x183c32889391536 0x12542b0854d03d6) (w 0x135426c85e308a6 0x1b9c42e83c5080a 0xdd41fa8a2f15da 0x12d4411885706de)))) (q (q (q (w 0xeac431885b0962 0x269c3c6874b14a2 0x1a5c18e89331256 0x21ac16e88610132) (w 0x195a04cc01710b2 0x2641f940d78166 0x8c435805510be 0xb7610c85ea8133)) (q (w 0xeae4f3802b0abd 0x21841bb846102cd 0x103e077876687e7 0xfca170c20305c1) (w 0x108a1c6c38d07ba 0xe4c2978427167e 0xe3639e846f071a 0x39401f83f51431))) (q (q (w 0xb444f38377003e 0xa0c0658461059e 0x24e4304860710a6 0x1934329860f0c62) (w 0x218452e85af162a 0x1aec316882310ae 0x14bc56089c5134e 0xc7429084c3097e)) (q (w 0x2b41c689330e6e 0x16221f9c01710b2 0x29742128587880a 0xfcc0da87b10b66) (w 0xe34056862d10c2 0x298a1f9c01710b2 0xfcc1b783931202 0xe3600b8859071a))))) (q (q (q (q (w 0x2a3c23483ab084d 0x14c43248a6506ee 0xfe21d5c16710c2 0x27ec1d58aed07ce) (w 0x5c42c81670892 0x19a43c041678c5a 0x15440b48a708757 0x2a6c1d5860f0c0e)) (q (w 0x5a638081a9084a 0x2a6c2b08a3d06b1 0x1dfc51281a90c76 0x127438f89bb0db2) (w 0x25841bc81690892 0x5c42c8a8b16e6 0x59c31689fb10b6 0x2bb42c38a5c82d3))) (q (q (w 0x5c42c886102d2 0x2a2a0b3c1670c5a 0x5a61c6862d13f6 0x2afc40380d114ed) (w 0x17ac2e281a90502 0x151c4b083bd1742 0x6cc3e8803b0336 0x298a068c1b50f62)) (q (w 0xef45548427120e 0x1cb40688a71063a 0x6cc3d887d10076 0xdc41b78861036a) (w 0x217c1c6816702d2 0x5c42c802300aa 0x18ea011c0990c5a 0x2b243724055926a)))) (q (q (q (w 0x29cc3ac89f90b2e 0x215c2948ac1155a 0x219443385b1002e 0x128448489308133) (w 0x622068c9a7136e 0x89c09b8599008a 0x1b7c54280d082cf 0x145c21e86e7138e)) (q (w 0x1962068c4fb09ee 0x158453841698aee 0x10941bc83db0a92 0x15ec193438d884e) (w 0xc9e1cf86590abe 0x24a429a828f1661 0x5441d084290052 0xa3e1f384e514ae))) (q (q (w 0xa3c04c80ad10c5 0x13fc3f684fb09ee 0x217c01184ef10ba 0xa3e434801710b2) (w 0x2baa1d5c3a30851 0xe3c42a849d02ae 0x271c00081670dbe 0x215c292843d01a2)) (q (w 0x217427d84f71046 0x5c42f802309de 0x19b449987370b62 0x2b043ac892b0e3a) (w 0x145c5ec89fa8003 0x2642d888630002 0xa3c42d8a4110ca 0x13dc00b885910ce)))))) (q (q (q (q (q (w 0x8c277885d09f6 0x2162000c86910be 0x2172068c0171482 0x217c01184ef1482) (w 0xc920abc01710b2 0x139427183db08be 0xe3403681890256 0x2ec41db86fc82cf)) (q (w 0x59c43586110c6a 0x19b43b88a510a4a 0x2b044d387370efe 0x218c29489331256) (w 0x13dc42b8861015a 0x8c277885d09f6 0x216442d886510be 0xc9c43540ad802e))) (q (q (w 0x21840b3416982d2 0x1844261832082cf 0x1dc4528816710d6 0x24ac56089a70cda) (w 0x2b40b488630a52 0x13ec27b885710b6 0x217c01184ef10ba 0x2b6432801710b2)) (q (w 0x2eb20b3c52d03f9 0x1dfc2928635076e 0x119c27141698e6e 0xddc0c489e70256) (w 0x157c2bc806d0056 0xa3e4308559084e 0x12744f3844917b9 0xf6c14783790746)))) (q (q (q (w 0x13fc3f6894d07d2 0x5c42c84ef10ba 0x18440b489bb0d0a 0x13dc27d85d10a82) (w 0x21ac42b885f0046 0x55c29680ad02ce 0x271a0b3c8690002 0x10c2a48657076e)) (q (w 0x2b4c0c480ed0936 0x2dc22484e30256 0x165432385fb0bf2 0x14944a683c50b36) (w 0x1c743ac877114a2 0x2b044d387370cda 0x218c29489331256 0x13dc411885702ce))) (q (q (w 0x8c277885d09f6 0x219400b885910be 0x40ab852d015a 0x10406b416790d2) (w 0xe2c2ff893115a6 0x294410484950932 0x14a456089a70ee2 0x1bc43aa81fd10c6)) (q (w 0x12dc4fd84b5138e 0x14b4056849302ce 0x42e8815710ca 0x13ec27b882310ae) (w 0x6434885f0046 0x110453c84b7175d 0x2642d889330e6e 0x266432885710ce))))) (q (q (q (q (w 0x276a056c2270b35 0x117c2368377011a 0x13941ed84e310c2 0x1fb40008807028e) (w 0x217400b885909fe 0x35e42f802309de 0x2240dc8ac7093d 0x26449587b10e3a)) (q (w 0x21740a3801710b2 0x281c5b585fc8133 0x2eac435861102d2 0x174429688570a82) (w 0x112406b885b0132 0x51c27283e709c6 0x201c00b885910ba 0x13fc3f688690002))) (q (q (w 0x8c27784f709f6 0x1dc45e8409990be 0x21942948ac10eb2 0x1fb40a384e507ce) (w 0x8c277885d09fe 0x55e00b885910be 0x27ec5d58bb910cd 0x218c04c8517096e)) (q (w 0x14b406b885b02ae 0x51c27283e710ca 0x215c4348001100e 0x13bc42e84ff0fda) (w 0x5c42c885f0046 0x279c58f8a5e8003 0x4ac0a3814b100e 0x1fb423589df09c6)))) (q (q (q (w 0x400b885909fe 0x217c01184ef10ba 0x25341e28a728133 0x5c42c854103c6) (w 0x35e495871d0cda 0x35a0b3c47117b9 0x1cdc292843d0d1a 0x35e42b88671266)) (q (w 0xe8c2bc86e10ab9 0xf6c23289e706ee 0x218427284e307d2 0x183c3258b8283fb) (w 0x26842bb886b02d2 0xac34386850aba 0x215c213893b0f46 0x215409585d10a82))) (q (q (w 0x53c4f383a302a2 0x216c06880d703fa 0x13dc27d85ef0132 0x13fc3f6800102ce) (w 0x8c42f84ef10ba 0x2c6a06bc01710b2 0x3bc5468853026e 0x1b404687a3100e)) (q (w 0xde41c084270dce 0x208c42b849f093a 0xa0c0218b1c82d3 0xddc3888a35000a) (w 0xde41cb80b10d3e 0x201c21381870312 0x5440a387a310aa 0x5a422484e30256))))))))) (q (q (q (q (q (q (q (q (w 0xfa41ed89e7002a 0x24ac336871d129a 0x35c43180d1063a 0x13dc411885710c2) (w 0x26442d85ef09f6 0x5c42c800102ce 0x13bc42e84ff0fda 0xf0a068c02310be)) (q (w 0x24cc2d887630d3a 0xddc4338397006e 0x119443289e7064a 0x138c1f383e907b6) (w 0x5c42c886109ca 0xc6c19a8292806f 0x6243328043063e 0x19b44d080ef01ce))) (q (q (w 0x1ad44958ac115a6 0x21544f38807002a 0x4ac0a8814f028e 0x12e437387d1006e) (w 0x34428b89fb096a 0x17bc04c885b02ce 0x13ec42e87ed0002 0x215c27784ff09ee)) (q (w 0x6011885f1046 0xe7c25680c50d6d 0x26622486b6806f 0x1912068c74f0a49) (w 0x5a62bf80d78616 0xd7a0fec39515d1 0x1b3c292863b0bb2 0x269c499898d122a)))) (q (q (q (w 0xe5c21342099256 0xa4e1cf84d2851f 0x216c1bc878510a5 0xa4c2ac8b7315de) (w 0x26842ef85db0ac2 0x1aec3b987630f1a 0x16c44d389331582 0x219428d851910ce)) (q (w 0x8c277885d1482 0x5c42c885f0002 0xddc2338bdc863f 0xe241f483db13ce) (w 0x25840da83a30f62 0xc7c5e388610526 0x13fc3f68a410a5a 0x8c277885d0002))) (q (q (w 0x21a400b885910be 0x218c0ab8afc8527 0x217c00088690526 0x1aac0468b0082af) (w 0xddc06a81208527 0x279c1cb80270062 0x109421383e907b6 0x6cc3e8819b10c2)) (q (w 0x1fb40ab81670526 0x8c277885d09fe 0x5c42c885f0002 0x5e228849e8003) (w 0x279a011c4510939 0x18444d8415787d2 0xc7e4998a0e8527 0x2d22190c99f0635))))) (q (q (q (q (w 0xb12193c61d0c36 0x3140e543898a62 0xe84256438b805e 0xffc24382ae871b) (w 0x5b40b5820b048a 0x50e0a1882882d7 0x13a20b6c331121d 0x91623684af0842)) (q (w 0x16b2157c2ff1105 0x137421443978a62 0x50a1e1ca5f0742 0x26545f14143828a) (w 0xfe61f3887487e7 0x19921ffc4c71515 0xd6a210c133026e 0x1942233c2fb0676))) (q (q (w 0x121e19d835b0562 0x126e09a81390cc5 0x20a2257c3dd1225 0x2c43c8011001e) (w 0x1376047842889a7 0x151e27280c909bd 0x134a2c3c3330525 0x2ec0bd44d390f2)) (q (w 0x85c0ff40bb82ee 0x2de42988b2e83ff 0xa6431186088b13 0x16ce1ca83768b1f) (w 0x1fa2300c46d14b5 0x21421346138672 0x129c4a146698742 0x180630084e28cef)))) (q (q (q (w 0x304274468d88da 0xe844b5883d0952 0x277c4a186d50cee 0x20f234bc96b0daa) (w 0x25ac34b83e90c02 0x1b544a186770742 0x19de14585fa8c03 0x1bda34bcbcd14c1)) (q (w 0x2834169469d8d22 0x191430782e90bf2 0xe2c25646ab8c7a 0x7944a846c5894e) (w 0x1b862ac855f0ac2 0x109441e805309c9 0x180423686d50a5e 0x20f2372c94312d6))) (q (q (w 0x1b5437283e90a5e 0x250c4b5860108da 0x1b5606181ce8c03 0x181c372c2bb0545) (w 0x16e432746eb8c1a 0x1c06235860c8dfb 0x11ac30382bb0c19 0x1c54151860c8e2b)) (q (w 0xfc4270471588d6 0x1cb61a686008e33 0x15642af821703f5 0x1d361cf84ac8e7b) (w 0x48a3a7c72d10b9 0x140c42f476b819e 0x1dde396874f8e9e 0x217a3c0c1551445)))))) (q (q (q (q (q (w 0x25642d147a38e5a 0x1cb442c47a58b5a 0x1f3a3d8c7a30a0e 0x157a3f6c7d9020e) (w 0x2343004823873e 0x65e0cb8600811b 0x14ca046c08d0f61 0x1ddc0468153048a)) (q (w 0x2360cb86010f62 0x2dbc091845f01b5 0x36e17482f10f9e 0x1c2c06d81af142d) (w 0x1cfc0e881d90e2a 0x216206dc829105a 0x141c39680db0786 0x4ac1a3834b0f46))) (q (q (w 0x1ddc0cc8155028e 0x1cb442d8601011a 0x216a06dc7a30a0a 0x65e3d185050e5a) (w 0x279c1f4815509c9 0x272427442458216 0x13a61cc83768787 0x36c0cb824510b1)) (q (w 0x141c3bb872d0c02 0x41c42d40db8f46 0x23406d81530332 0x14143bb872d0c02) (w 0xe7c39e408d8f46 0x2340c7860081b7 0x91614585fc831f 0x14ce1e285af0b51)))) (q (q (q (w 0x17f23bbc9f711d5 0xfa41e145fd8ee2 0x279c396874f031e 0x180439681070216) (w 0x1d3e14582ce8787 0x12a4272846d02ad 0x217c281838d10ba 0x55e0c7872d0786)) (q (w 0x14e429d865911cd 0xf0e1b38a1a831f 0x157a0abc1570f61 0x55a015c02b005a) (w 0x65c04686010322 0x55e50a864e811b 0x156a0c8ca7f06ed 0xcd418b41978aee))) (q (q (w 0xd3453a4335850a 0x14a42fd4601932e 0x169420285ac8e5b 0x1ec61c2841c8f47) (w 0x225440e812d0ffd 0x20f62e285a48f9f 0xd1442ac08d0001 0x32c320862b10b3)) (q (w 0x106a315c6090c0e 0x28e432a485d8866 0x2c416485f8666 0x2186008888f001e) (w 0x205c005800f0d99 0x18da431c8170022 0x247c31c415782ae 0x219e51483a690cb))))) (q (q (q (q (w 0x156a473c5310abd 0x131c3ed48eb8a62 0xf3420b490391b2 0xde4586872a920f) (w 0x184445c472b89aa 0x244e48e80169213 0x2b0a48ec52910f5 0x16c440d491f8c1e)) (q (w 0x24e61288862926b 0x24ee13d827710c5 0x20f249ec5c50b51 0xfec4b44943845a) (w 0x176c121820b055a 0x25362ee864f0c9a 0xfb44a8c14f09c9 0x2586219852292b3))) (q (q (w 0x4824b4c5630bb9 0x15dc2f2496b8076 0x138c02d815c9303 0xb74322415d89be) (w 0xf3426c42dd8b06 0x5460a884e2932b 0x11e45c580090751 0x273e2d88b089393)) (q (w 0x16743158acb0c11 0x27de1a4880693cf 0x14844fdc4ef1025 0x202c3f4898d02a2) (w 0x18e4199833f0f0e 0x5460d982ff1362 0x7bc151800d0f49 0x2c6443182ff83e2)))) (q (q (q (w 0x14c4303860d0c46 0x27fe56c88628f0f 0x2992505c5310c46 0x182406586cd0a62) (w 0x282e1d185311416 0x2de436683dd147d 0x205c50582510462 0x1b32505c3950746)) (q (w 0x1e8c1f5837708d2 0x14c440b8a0b0b5a 0x156a505c3950746 0x1e1c4318a0f8afe) (w 0x1e8c1ee8b790b8e 0x181c310862306ee 0xe8c29888171416 0x12ec08645c7872a))) (q (q (w 0x127426a84d70966 0x19343c689bb1336 0x265c0bc87e909ea 0x203423880c91026) (w 0x1b32086c4491022 0xb0c0864a0b94ca 0x2fc0f5860f0c52 0x10245548a0b08e2)) (q (w 0xfd41ee8b790b5e 0x14c42c6881706ea 0x5ca086c821081a 0x210429087e90336) (w 0x1c7c4dd866f0e6e 0x205427784b7093a 0x1fa419581789417 0x13c505880a942b))))))) (q (q (q (q (q (q (w 0xfac2d68b1900b2 0x11a440989970d9a 0x20442248465091a 0x13e2988a350506) (w 0x218c2bd82ff0ab5 0x16b42c482511632 0x18d217fc53116f2 0x1fa42b088411422)) (q (w 0x76c1278179179e 0x202c14182370122 0x218c2bd85e68123 0x167c04889431276) (w 0x45c0f289788123 0x19342bd87970ab6 0x169441e85af10c6 0x205427784b70122))) (q (q (w 0x24640483eb0506 0x96412b81790fd1 0x21062d785cf029a 0x76c116858b179d) (w 0x205426381509277 0x87410f81250f96 0x218c11b81ef0ab6 0x24442089d51276)) (q (w 0x1b5414f80c71016 0xf141f586cd12ea 0x123c409899705fe 0x181c4a9860f0c4a) (w 0x4341bb8a35009e 0xe5440885c71042 0x14c440b839f0746 0x12a41d3404f86f2)))) (q (q (q (w 0x8dc0f78a290123 0x174027853110c6 0x2f3c1de8090821b 0x30c08681db045a) (w 0x24065829b053e 0x8da086c04f0a62 0x2aa20a8c1db0692 0xe561f78375100a)) (q (w 0x14c4027805d102e 0x171e0bc86128747 0x2c744d0812b062e 0x218c127824d1582) (w 0x189424782a302a2 0xf841bb84650c0e 0xe941ce81610746 0x205c405810d0d9a))) (q (q (w 0x174111804f0a62 0xf840c8410d8506 0xca41ce8395102e 0x14c440b810d12ea) (w 0x11d2086c05d009e 0x1b320a8c3a70012 0x5420c8c3a508de 0x1b32194c37707c2)) (q (w 0xdbc1ce83cf08e2 0x183451a81910652 0x205c2cf805d021a 0x1b32086c04f0a62) (w 0x2e141cac47107da 0xe641ce8aa90747 0x1e8c027881706e2 0x242309c531021a))))) (q (q (q (q (w 0x162a048c0090186 0x1e2437d81db107a 0x189404886cd074a 0x13c1f684650c0e) (w 0x184c1bb8a350b4a 0x14c440b810d0f46 0x193c27a8a148123 0x123c499878d0c9a)) (q (w 0xe9c23086070c1e 0x1434003805100b6 0xddc048881307de 0x16943d185af0c26) (w 0x203c2988817021a 0x189417f4091809e 0xdd451a84610c0e 0x8cc403410d8a62))) (q (q (w 0xbfe29880910b5a 0xe940c8810d1551 0x4360488531102e 0x54629881511551) (w 0xbdc40a84ef161d 0x202c40481250f96 0xa6414b82b50572 0x2de412885af0f12)) (q (w 0x14c451a83750b5a 0xe9c013803102a2 0x205c40982ff021a 0xc60488821009e) (w 0x119430386250f11 0x12ec36e415186ea 0x2efc24e86f70966 0x176c3b189d71376)))) (q (q (q (w 0x112405187ab086e 0x20742c58aa90436 0xddc1fa8bbb0812 0x1584015802702a2) (w 0x20440b086fb074e 0xde42c6880d102e 0x16bc410804f101e 0x2442d68b7904a2)) (q (w 0x9e01884cd0a62 0x9c52680590219 0x14c404885ad0062 0x183406384e6804f) (w 0xd0c3d2403188e2 0x12f44de880903ea 0xe2c05f81250f96 0x183c55485370892))) (q (q (w 0xbfc366803103d6 0xefc514881102c2 0x9c1b88399073a 0x14c440b88210122) (w 0x9444ff4027809e 0xe741d18b790b5a 0x1884027853106de 0x24e2018c0270c46)) (q (w 0x1bec3d18b790afe 0x64401883770652 0x18840278531102e 0x1e1a018c0270c46) (w 0x218c2bf855b0066 0x9c2988b7904a2 0x7bc58c82368123 0x218c2bf855b0066)))))) (q (q (q (q (q (w 0x1b32051c0270a62 0x156c5e78033053e 0x1fa45a78704817f 0x2f440a8179120a) (w 0x203c1bc86cd018e 0x27dc151410d8506 0x8bc405810d0012 0xb5c40e80a3049a)) (q (w 0xf8420284071026 0xddc3d18091078a 0x188c310804f102e 0x246298860d004e) (w 0x95c3c685c70c9d 0x169449985af04b2 0x14c40ed80bf045a 0x31c05e880b13fe))) (q (q (w 0xe740b086cd12ea 0x1834048857d0732 0x14c430786230062 0x18aa018c027009e) (w 0x14c4048c609052e 0x32c56582a28147 0x2fe29886070c12 0x28c05f829d0c55)) (q (w 0x9c29880310c12 0x16944f385ac8063 0x14c401380310462 0x28a416c86448147) (w 0x28c31083770afa 0x2c8443182310f46 0x9c0188817052e 0xd144f040a38a62)))) (q (q (q (w 0x2c643d183770afa 0x205c31086230546 0xc400680070a62 0x28c31580a3004e) (w 0xe8a051c0270a62 0x16b43d183770732 0xc4003804f102e 0x14c40518a350c1a)) (q (w 0x13c11889fe809f 0xc405186090c46 0xdda013c531004e 0x1622018c5c30af2) (w 0x13e018858b06de 0xa5c3048a350c46 0x8c45bc873d10c6 0x205c003805d0466))) (q (q (w 0x246c298855f042e 0x7dc36640a3804e 0x181c30482370196 0x8da05fc6230b1e) (w 0x32c14c86cd03ee 0x13a086c6070c12 0x218c05f810d0c4a 0x85c40b82510b3e)) (q (w 0x9c48d85310abe 0xd0c11b404f8146 0x13bc40a415183ea 0xbcc31b419189aa) (w 0x265c0c88729122a 0x1b341ca846f1026 0x544404880703ee 0x183c3128aa90892))))) (q (q (q (q (w 0x77c05f810d1042 0x1584298855f102e 0xf1405180271236 0x1b32027c04f16f2) (w 0xa7c39e40a38fd6 0x28e2af80a30012 0x13c431822d100d 0x246c298855f042e)) (q (w 0xd14151404f804e 0x201c05fc1df03ea 0x162c1b886290c12 0x9c48d855f042e) (w 0x16943d185cf03be 0x18aa086c531009e 0x246c2be83770c42 0x14c402787a3004e))) (q (q (w 0x16c4204151902e 0x54414e880b0146 0x119424686011026 0x28d43928607017e) (w 0x4342be83770c42 0x246c40b85cf03be 0x1e8c2d280270abe 0x14c402785ad078a)) (q (w 0xbdc07186e08147 0x49440a87cb096e 0x157c39e802f004a 0x5e2012c8111012) (w 0x7dc366805100b6 0x265c0a687e9004a 0x202c23084651026 0xadc15a82b90c0e)))) (q (q (q (w 0x28d431282970532 0x20f4018882110c6 0x85c40b80a30aee 0xf14013891b0abe) (w 0x13c2d285af0b5a 0xa6c51a40258a62 0x205c41e803110c6 0x9c48d855f042e)) (q (w 0x94298804f0b4a 0xdc431083888147 0x2aa42be8376817f 0x205c0658607017e) (w 0x13c3d180271236 0x9605180250a62 0x15f431481df0b9d 0x943048a3506ee))) (q (q (w 0x13c2d287a30146 0x205c29880271236 0x9e02d8162804b 0x2ab2027c3e70849) (w 0x1f2a051c5291296 0x32c15240bf898e 0x193a086c2bb0c0a 0xef417241258ede)) (q (w 0xb8c372414d894e 0x118425486070186 0x9440f4151946a 0x7d62c185ea8323) (w 0x8be29f853b0c79 0x25b43d581b51029 0x21fc21988708463 0xa660698128852f)))))))) (q (q (q (q (q (w 0x48415e819302e1 0x20a20c9c0d30532 0x3de07e80f701f6 0x5a07ec0111099) (w 0x8b449e40178a16 0xa962828b54853b 0x2e4a15ac50f12cd 0x144c1bd42b786e6)) (q (w 0xb6628982de8573 0xf0a16fc5091255 0x14f401842e38392 0xbfe4f78aa88063) (w 0x255a194c36516c1 0x1434227437386c6 0x64e0db819286f7 0x2a320dbc36f145d))) (q (q (w 0x14543d743898a26 0xe8e2828986872b 0x2172011c50b0045 0x141c4b043a78a0e) (w 0xf0e2838402877b 0x100e32e867500f1 0x1822203c88f10c1 0x1bb221bca350c52)) (q (w 0x152a227c91b0a62 0xf9c272448f8a52 0xcc2aa81fe897b 0x142e1d484ac8a0b) (w 0x144e2ad8a290b15 0x16942d1805d046d 0x14de50985728a2b 0x156e049808f0d99)))) (q (q (q (w 0x15fe2d287a30b9d 0x22fa2c4c8670abd 0x163e47188cd002e 0x166a2e3c6111191) (w 0x440e84601879a 0x14e629c800b001e 0xc8a302c0110395 0x8fc11443238916)) (q (w 0x18a630888828c27 0xeaa33ac5630c6d 0x11ac59243ab8126 0x1b960ad86e68dc3) (w 0x289a376c76f144d 0x247c32846fb95ee 0x1d2c3c6872589ae 0x203a394c92b1266))) (q (q (w 0xe144ce476f870a 0x1e261f38aec8f0f 0x9640f80251035 0x17ea3d5c28b05a1) (w 0x496199828b024a 0x1fb23d7c34d0fa1 0x7323e8c4930216 0x1fe23f5c0110016)) (q (w 0x15dc5e747ed825a 0x1fb609d87ec900b 0x1f6607780df0fb1 0x23444683ff0fa9) (w 0x44005899887ff 0x4ec3f44807801e 0x384439483d8262 0x201a070c7d90fa6))))) (q (q (q (q (w 0x11ac27147d991b6 0x210607782d2900f 0x8aa426c6d50951 0x217618b8319008e) (w 0x74a204c4090b9d 0x732430c2050562 0x217a433c0f90206 0x1c742c7491f8516)) (q (w 0x91622882448b1f 0x2aba49cc00d0545 0xc8426c493b85e6 0x96412a80a4927b) (w 0x255e27b86f09297 0x5824b0c33b1525 0x2f12255c9970956 0x56c3bd49678872))) (q (q (w 0x1e3435486be92db 0xac43bc46a99266 0x193c1ad84fb09ee 0x1b9a4bac5b1148a) (w 0xd524c3c4fb09ee 0x1afc57c8a8b0872 0x25d419d815b130e 0x1b3c3b1878d1592)) (q (w 0x187a1aac5b11266 0x16b24b6c2b112da 0x130c570497587da 0x255e27d8956933b) (w 0x7b23c7c1f70f1d 0x2bc14a49bd803e 0x279e111833493c3 0x28024f7c06d084d)))) (w 0x59c3fb49f7810a 0x27fe27784ff117a 0x500c75b0b2d 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,12618090910408166268950),(16,6937391252185562137352696987500616),(17,12618090910408166268998),(18,1040418382992457758),(19,8043694749126906568850),(21,127008760782983),(24,8892398125847945208020),(27,127008023109779),(30,70124486732194071539032209),(39,129207314800782),(42,544992735825428536),(52,53199119357155448965939336),(70,95),(72,1121530463943147701),(76,127008023109715),(81,4243233078744483151910),(86,13355924648406880313355),(93,846764701413171340),(95,5829855740962542395422),(104,299616552193190518950048956448),(107,136904768299161),(109,69823804979453883109982342),(112,963870386016215063),(123,716156463526002742),(126,1026919683100868776),(134,134704335896755),(139,3547447),(146,4280162598437968633911),(161,6715331001493094449206),(164,707150362641645626),(166,1049465171444646094),(168,1094498968695120058),(171,4464634542775094181944),(173,1842034373491564578),(174,8080619762471717273746),(175,981886983952629915),(176,117661569892447),(179,133605360902291),(180,136904701190297),(181,25942680018056641724588249374025461175121772519450),(182,423370803787333661),(199,125908511481958),(200,1058472916629209118),(201,6678437513345541177480),(202,13208413748962376736809),(203,1121528813870399654),(219,1035948325181448397),(224,80273610948643),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,1819482839713120290),(234,92918531571846),(235,95117554827398),(236,99515601338502),(241,194621209362531),(245,9003105606939157643476),(246,1324114368224616454),(250,136905372336297),(253,819750800968704134),(254,1121523315976560841),(255,1049465169229701254),(259,12322848430735546228806),(260,36574175444404037701009440),(266,423371354281492506),(276,17531343043977814615539722),(277,1342130966025822218),(279,2040037),(280,10604380193),(282,33851841631293856366739472),(283,837765199746654346),(284,1053944578930204810),(290,111829918476942290041921591),(327,113812943519879),(328,11289668611578937106450),(329,4464630028177397710880),(330,11289920815357093109778),(331,8855364996965891448886),(332,6789217058629136621704),(334,1085496716369977517),(337,837769598330101906),(338,1585320400987529296),(343,1116992766971658265),(346,10551947470165694996494),(347,136905439977673),(348,12618090908207934595091),(354,74962256293719262832951494),(363,136905372827879),(364,10551929453568162258958),(365,9187573055923731357870),(366,16712081577),(367,28723388447),(368,1765467132310904838),(369,29922832695026112912244742),(370,1035946125889749192),(383,1117026313418997970),(398,15705358563),(399,4464621029226762141752),(400,1562782060006162458),(401,134706416476340),(402,9187564044875716001996),(403,299616854756740847033538379810),(404,34457559077345613054541842),(410,1414162722278776874),(426,163354479913167633028073466904378591166496),(437,7707612789455434022482883107160130),(438,1805989635164799042),(441,32039633624114613744893962),(445,4243215057748501389391),(446,284753715160549037883389132806),(452,8296213655892576140887563882840074),(453,116009685147786),(454,118211392749703),(455,12027736546106405347334),(456,12175328519691929477130),(458,27506272499040244306853919),(459,1094503917571096746),(465,12618009843415447429145),(467,12322934001327489499150),(469,1040445326933483655),(477,67963555842068352477073370509482319890),(478,12987016787981905813536),(481,508960090381549647),(485,13892698187),(487,8707921672962785788108),(490,12175256455500821782538),(491,12175328513094859710474),(492,12470512453668838203410),(505,3984911084076289884192),(508,8670902071378999722038),(511,6862873409089941487648),(513,193138594659002634868287946758),(515,837768498281513018),(516,131957301543053),(519,86441553801713007995387935),(528,123615100291544634567647238),(534,1657386792259280973),(539,1117026313418735794),(545,237709877973728782491457175568),(551,73450914556265487358607560),(556,12470404365078758055954),(557,12470512451469814947858),(558,194620672491619),(563,175929981050912),(571,1089991520709935306),(579,1711543786435682336),(583,13208386729564038815782),(589,122407096840658888262115334),(597,73148867582310617263095903),(599,1058459725644292241),(606,129207314800794),(617,819754099772031030),(622,932356186829086859),(628,8523422700980582056135),(642,128106460790951),(645,8486470661089399062662),(649,9150666051479267508390),(650,8707921672960638042284),(654,133605092409491),(661,194621209395299),(662,16242262243),(663,14430101639),(665,129204025663563),(666,16242229475),(667,297137347494716228791800496162),(668,124806650757288),(673,129206508961931),(675,14698496147),(685,7637740263321761865758),(703,1080993118353195178),(707,4464630028177330602016),(708,8523413693231168536710),(709,1117024664621220008),(711,129666223359703027364331542),(725,1062978719843696715),(729,8523422699330979070151),(733,454634856384087294663106886058077541941314),(736,14610325769466728251436),(739,1089988765688963158),(741,131957302050988),(742,130307833036972),(743,131957301805228),(745,129206509478030),(766,1878064824006098994),(768,13355924648408021327914),(769,1103507267192979656),(770,68915413320611904489603206),(777,18438258805646468030152714),(788,1116992770998689846),(789,1121530463943147702),(799,136905574121529),(804,1085496717980852429),(810,3539038),(811,14351864145614343323654),(812,1044962122311327951),(813,14499438098204019736582),(814,14647012050793696149510),(815,1747425245675192354),(816,282267860300142206238763270162),(817,14942159955973048975366),(818,15089733908562725388294),(819,1842000837849972770),(820,118211392708743),(821,4169432579003828797472),(822,3514655),(823,3547451),(824,423371354281426970),(826,13872496542763753201720),(827,13651113095330338922551),(832,3318043),(833,3514653),(834,3383583),(837,136351656443961),(838,14698602643),(839,1769943243812044834),(840,1787957642321526818),(841,1805972040831008802),(842,1769960838145835074),(843,75264561576132711257112776),(844,120406859243667),(845,3186983),(846,1490720066915074082),(847,6937420966373282454330931436748870),(849,3186987),(852,34155733495852520373100576),(853,616564261504849560192244039702),(855,3186995),(858,3350835),(859,127008023134415),(860,136905574195431),(861,3449143),(862,1292563883072208918),(863,436900847076114464),(865,10551929453568162258970),(866,118210788909194),(867,118211795427475),(869,423388948615282714),(870,711649014735487006),(874,98416425255046),(876,3547457),(877,8966104026352293486731),(878,1787975236655317058),(879,3187015),(880,133605361377415),(881,3219787),(882,279799839124937244004267204642),(883,1837514832556392514),(884,3285329),(885,8966135548799832473746),(886,1670901989926207548),(888,1824004033674281026),(889,1121529913046376658),(890,1035908187906162790),(893,544998783139414076),(894,1711431637256339501),(896,1094498968963571890),(897,3514703),(901,1089951383434608754),(903,3187027),(906,73450582456316567458594962),(908,70730241067229276640854154),(910,3514711),(914,7708172377343631250118097261527066),(915,100949475365906288218857546),(916,73448811005867911578877978),(917,492728548786953075409384194062),(918,13651113095330943262770),(920,237712598388891330331636416540),(922,1080944184179867760),(924,127008761307271),(926,8523413684433464967302),(927,702641815480746012),(929,1116972981198831736),(932,13208413754460270772294),(933,3514715),(934,127008023109782),(935,11437499272096421175334),(940,3416427),(941,3481963),(942,1085494518957547718),(943,1089990971021189321),(944,1053922586415644778),(947,10551947470165694996502),(948,27808651491856696322809878),(949,6789122481387425939603),(951,7600770183740147687454),(952,3416435),(953,3449203),(955,15369437304),(956,297140974714950986839901093940),(958,3579064710499651502097),(960,986375739971518560),(961,1558298803491651610),(962,396364600662482975),(963,31243321877582079523831428445331070963849705832482),(964,8671005662968670707912),(965,9150548933140145455136),(967,1040455772629491847),(968,10551974509357457203214),(969,34456378341592113233592338),(970,32644576221327636767703069),(972,11437373169657520209951),(973,262466865186225991416331452422),(974,225330477507074490447171829766),(975,14942407684193755168834),(976,53332421574688),(977,129207784546474),(978,8670987639222433071242),(981,11437499272096421175318),(983,10671554584),(984,100949106390486919353589774),(999,8855274911783164182555),(1000,7932816107608877383704),(1004,98967590600800),(1011,136349642858551),(1013,8412526040113959207050),(1014,981870484633411611),(1026,75264524642109965081100456),(1027,133605361377434),(1041,1040455773166624934),(1042,225331384349017657608356577286),(1044,819735405792378934),(1046,837749804301860922),(1048,927821796849270862),(1050,963869287847886934),(1052,981864992377716826),(1054,711654509138894875),(1056,11437373169657520111647),(1058,837771247530205330),(1060,4464634545524142047326),(1062,968389380619190406),(1064,1441184320109936669),(1066,174),(1068,187),(1070,94911671576630870917136428),(1071,51681006338090),(1072,14905496164052754554914),(1073,810742502202261534),(1074,299616551934922590019721297952),(1075,968367938397724810),(1139,1094503917571063974),(1141,1094503917638443174),(1152,133605361377478),(1153,9150566928848098377817),(1154,12322934001327489499206),(1155,100949253964441708053258310),(1156,1089984367642452046),(1157,2629919),(1158,1117019159009239136),(1159,51681073430560),(1160,29319698112917294823981078),(1161,2332717293200714834256562932154390),(1162,3449209),(1163,3088705),(1164,837722313356206107),(1165,1094503917638443206),(1166,8486321992267675230262),(1167,517965638153986090),(1168,2454451367624149564049094705676313),(1169,1585320401054597151),(1170,13872496542763753201752),(1171,8486484160886587252763),(1172,127008022642823),(1173,3506270),(1174,2842718),(1175,3468397745861227175958),(1176,423355959239426062),(1177,3383390),(1178,1053929181807484958),(1179,1098995421160906905),(1180,837769598330101899),(1181,544987235649716256),(1182,232760536037143348928926007322),(1183,436900846807679008),(1184,3383611),(1185,1085496717980590253),(1186,207996898847144976917209612322),(1187,544999332895195192),(1188,3481959),(1189,1067448230181216398),(1190,517290344560671891711789696769938986311714),(1191,4464634545523806421080),(1192,120410080518283),(1193,129207314825423),(1194,129207314825421),(1195,1824011181640712258),(1196,129207314391179),(1197,3547423),(1198,423369154989801494),(1199,1080949679992578107),(1200,224854221848610),(1201,96722109052197495193927712),(1202,1058470171944501387),(1203,1657386792259428429),(1204,13577348635934797389872),(1205,7416311777694326096017),(1206,297140974715081595626134577186),(1207,2454431560583041301546289728946210),(1208,111225640025567413313937456),(1209,1020099166546597750554042433568),(1210,1058470171944239243),(1211,51681073496096),(1212,1396182408629731366),(1213,175925820325936),(1214,508965588073840688),(1215,1711434386102509621),(1216,1121528814205984944),(1217,2629947),(1218,3578934093467349237791),(1219,1837521980522823746),(1220,963850593868234838),(1221,905332389169143944),(1222,3514721),(1223,2892097),(1224,3481935),(1225,240188780772685932243049463830),(1226,104576031423286146071388186),(1227,119861130018911),(1228,80273610948704),(1229,3383643),(1230,106389936675054051289276448),(1231,2842939),(1232,3416379),(1233,2580767),(1234,127008023109834),(1235,3440734),(1236,29319919527920163138961440),(1237,11326598117525976858630),(1238,172627285393434),(1239,3383607),(1240,4464634531777025081376),(1241,2629943),(1242,1414228693312036890),(1243,3449175),(1244,2810143),(1245,3383639),(1246,1324114368224616471),(1247,2547999),(1248,1117010367546572857),(1249,1117010367546597430),(1250,3416445),(1251,1747442840008982594),(1252,599232500292500700848365093064),(1253,120410281820299),(1254,120410952876179),(1255,508965588745044048),(1256,18136064257745605194104854),(1257,113813010866315),(1258,1094504467595583658),(1259,3383631),(1260,3416411),(1261,118211393167502),(1262,9187528005075795230806),(1263,120410617798795),(1264,11289920815357093109783),(1265,136904768422005),(1266,13208413754460270542886),(1267,1414224295198384181),(1268,8633787858466026315806),(1269,8929278060856559296542),(1270,1053905541636317280),(1271,13893156879),(1272,8670987641972487217325),(1273,1414162721943052317),(1274,16174620839),(1275,127007485730951),(1276,3481969),(1277,981871586695684126),(1278,1085494517279801480),(1279,8966081470963714334806),(1280,1914089222441812010),(1281,120410080493651),(1282,3039547),(1283,3383667),(1284,522468138336845856),(1286,3039543),(1287,1121523315976249510),(1292,207996898847144967019859886086),(1293,163423802844818827630396653574),(1294,1116979576859156510),(1295,113809588076679),(1296,1666398390298755122),(1299,1711434386572542012),(1300,127008761258150),(1301,129207784136843),(1302,13651108582383788974135),(1304,11585073225236054728730),(1305,9187564044325960188108),(1306,133605831123122),(1307,13355960682153647882282),(1309,16174129257),(1313,1058466323049865370),(1314,1711429987989159996),(1315,13208990287230585815110),(1316,1062978718568890507),(1317,118211393167510),(1318,1094495120404332698),(1319,1657386792460615728),(1320,3449191),(1321,1040449725315760270),(1322,13892804747),(1326,9150670557827942875336),(1330,129207784562827),(1331,16711065705),(1332,9187577558973267345608),(1333,1914089222441615402),(1334,1338785127390257708630002326650886),(1335,136905439903956),(1336,132506856521932),(1341,133605361377430),(1342,129207314784410),(1343,133605361361050),(1344,16712106153),(1345,133605361377482),(1347,28411933701941508876410894),(1348,544998783139381304),(1349,436900847076180000),(1352,53332421525578),(1354,1099011915513651410),(1355,1292566082363932698),(1356,1053962723422486732),(1358,175925618802717),(1359,32644465531862044113453116),(1360,9002979499001490104468),(1362,1630365194696540234),(1363,136905372786864),(1365,4169432579004030124064),(1366,3473502),(1368,16174678121),(1370,9187564043217320509472),(1371,12507189738243388162054),(1372,86441664356061815668711446),(1373,564565645462391544464620978314),(1374,1040449725517127830),(1376,3407966),(1380,13577312604388663763017),(1383,423381800648753166),(1384,17780128354218605611770854808033230882),(1385,423355959239458838),(1386,1292563883072307222),(1387,116004987035722),(1388,136904701657257),(1391,118211594076231),(1394,226503153811488),(1397,14698102867),(1401,136904767873081),(1402,6789163015433339715729),(1404,63778922938460),(1405,1094498968963268755),(1407,522479686363365436),(1409,63777983397948),(1411,16174678125),(1416,157783945576480),(1417,14020043460559512240179),(1419,5903647234054167822471),(1422,423370803921633306),(1426,14430126215),(1428,32038452879353364712013834),(1429,13893189767),(1430,13208332681418425622535),(1433,14430027799),(1436,277331515939597768003812868140),(1437,277331515939597768003812868157),(1438,277330306866150144393414508578),(1440,1121523315976626377),(1442,522480785271013458),(1444,279807395206457740615961870370),(1446,1657386792460812368),(1448,2068998919981883390543564107759622),(1451,75264524642109967228846280),(1453,16711614581),(1454,16711065657),(1455,51681006321696),(1457,63475173277808086433841299),(1458,931039717331005828323848421448),(1460,1090000317138518221),(1464,1666456664415027250),(1470,1630361895557636173),(1473,94909679945351480543248443),(1478,1089998118048161993),(1482,8966203116541158547657),(1484,14020966784795389943840),(1485,8707921672962785788105),(1486,74962366992199753001500882),(1487,127008022667399),(1488,132506990485703),(1489,118210788843673),(1490,15121733229686741401824852754185773074),(1492,120410080534685),(1496,916177787583101432530488442964),(1499,14020070482157679116345),(1501,1085496717980950733),(1503,6775141880085588885621298107613254),(1505,7708107967586952826349834388078626),(1508,14429085719),(1509,14698102859),(1511,8560329705972183711912),(1513,127008023060630),(1515,132506923630797),(1517,175925820325920),(1519,120410952933523),(1520,130306826453197),(1521,175925820260384),(1522,13577312603838975057999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151a505c4ef0a45 0x130c5a44a1187ce 0x2cac4c44a13897e 0x28561f4838a9313) (w 0x116a50bc3e71655 0x4dc32b445b88fa 0x28964e089769447 0x6a4284833312ed)) (q (w 0xba432089c0945f 0x6c0c54a39945e 0xc6c21080eb05a6 0x261c34289af1282) (w 0xd6c50484c30d9e 0x227446589c11362 0x142419988731066 0x7bc50749af8352))) (q (q (w 0x4ec3944a0f8a62 0x1ca6284833309de 0x91c09b80771435 0xb2c327831b0316) (w 0x19b43c6866f0512 0x24cc32a885f16be 0x20cc44e88ad05be 0xbac0d485090666)) (q (w 0x28f4131804e947b 0x88c5178729117a 0x188c41a8201118a 0x21cc51c860f135e) (w 0x1ca6462822d0446 0x23222e0c6910b81 0x21cc2848729123e 0x1ca640888bf0446)))) (q (q (q (w 0x6a428483331449 0x231c4ee85ea923f 0x28045564a258a82 0x1ae44634a2f8b62) (w 0x88c284891f145e 0xc742938811117e 0x222439486090b1a 0x193c58388c6923f)) (q (w 0x2d7c3c6826706aa 0x20cc44e88c31266 0x28e60d485090666 0x28f613d82771069) (w 0x28e457f88c7144a 0x14244d7862d0c46 0x183c2f782230666 0x22243948811117e))) (q (q (w 0x6a44bb4729923e 0x23442f491f8a12 0xa2c4448223135f 0x222443987291192) (w 0x13940a789888e53 0x262627788bd13fe 0x20444ffc91f117d 0x27044ff4a258666)) (q (w 0x16a251fc8110666 0x27fa520c5c307ba 0x9dc2f449ff8666 0x188c2c188350b8a) (w 0x289417486410c8a 0x14ac1d88548906b 0x175c3a389871246 0x2d7c327865102b6))))) (q (q (q (q (w 0x6a439b878d1292 0x23445f8933155a 0x15841998833113a 0xbac32086450c1e) (w 0x20d44638a2505d2 0x17bc46288111186 0x1e340b08932906b 0x183c1bb864f03fa)) (q (w 0x16bc31587a3146a 0x28fc41a89d50a62 0x231419988731182 0x1e5c08b874e906b) (w 0x55c32781250a8a 0xccc46589c10b8e 0x265a092c8731192 0x1e34499816107ce))) (q (q (w 0xba4320860f0c9e 0x16b42d7812513fe 0xccc46185350b4a 0x1a9442e41259022) (w 0x19bc5af823d0d22 0x22fc32a885f0352 0x55e1998833011a 0x24cc2fd85270955)) (q (w 0x281442e4161940e 0x1a4429386a50bf6 0x193c2d785bf0b4a 0x277430781610f1a) (w 0xbac32286410aee 0x289417489c105de 0xccc41981250a82 0x21cc464828b118a)))) (q (q (q (w 0x28e445f4125906a 0x289417986090c1e 0x17bc2c68873063a 0x101453841619022) (w 0x1fdc2bb898905ae 0x12ae0d48ab509fe 0x193c2d78a3d1301 0x151635c860f0c46)) (q (w 0x16c45f28a670c9d 0x187a2a2c545118e 0x56c32784f70ef6 0x12ac46385b10d52) (w 0x1d8c3c68545115a 0xccc419893316be 0x6a404685ef0b1a 0xbac17984ab917e))) (q (q (w 0x21cc0b08a251382 0x11620b0c1251022 0x17fc34986170e22 0x894099813b0bf6) (w 0x2b0442f82150ee2 0x6c49845458666 0x4cc17180eb05aa 0x6a408b8227044a)) (q (w 0x195442f82150a8a 0xccc419808d117e 0xbbc17582e38516 0x4940b088c9144a) (w 0x204444488730e52 0x5860d488be824b 0x11d63068a3508e9 0x1c92092c34d0249)))))) (q (q (q (q (q (w 0x282a2a2c9c513b2 0x3ac32b45bf8882 0x3ac03889308b8f 0x9a4175865f0cae) (w 0xccc5af891f04da 0x1a4e11182648c2f 0x1ab4461835504e5 0x55c34886170956)) (q (w 0xbbc1758133026e 0x85411e89c105e6 0x22745af885f123e 0x17bc19988731066) (w 0x204409282830a12 0x20440b088bf1112 0xbac171815684e7 0x9cc4648a2505de))) (q (q (w 0x49414188731022 0x264a092c34d1112 0x55e284813b09de 0x197a139c4390dc9) (w 0x23456042e38d36 0x12ae18c89a106ab 0x28c210ac28b0429 0x15d230bc6cf1282)) (q (w 0x15d62a5854f0766 0x288a092c12510b5 0x1a9632f86918266 0x152a2e3c0e50b8d) (w 0x18542fd46a98a56 0x1ab63a281d308ba 0x1512372c0e11021 0x4ec4da84ef0276)))) (q (q (q (w 0x1a5439084c88a8b 0x92c12a85a88e4b 0x17ac2e48a328e53 0xd2442d45c98bd2) (w 0x14a42ff4797824a 0x20ce17486448fef 0xa6241ac7570ae9 0xbcc3f742998606)) (q (w 0xa564d5829490bb 0x50242fc4ef11b1 0x21fa0a0c65d0cfa 0x128a33ec4d30b06) (w 0xa52439c36106ca 0xd7a14ac1c70166 0x22fe17788ad84da 0x23060778ad50d85))) (q (q (w 0x197a461c4ef0ca1 0x1dc0a048c585d6 0x13bc581414180ea 0x1f9c15787d29197) (w 0x38407187ca855f 0x3c3f547e78926 0x1d2c24b84d68fd7 0x9fc14080fc9313)) (q (w 0x24ac4c48ad2932f 0x10cc49f49899516 0x26d617989769357 0x13e627e84f90dcd) (w 0x13f640489b51041 0xc024c4c13b1311 0x15dc32249b58d82 0x22f407788749383))))) (q (q (q (q (w 0x19441fe8b3a917b 0xc2429c464d8c9a 0x27641fb84d893bb 0x27fe2768ac10d7e) (w 0x3f2502c961130d 0x4ec43642bb8576 0x288e03381729417 0x2ee20580bb004d)) (q (w 0x2bd2512c0d3023d 0x19e407a4a33860a 0x19e61db877881eb 0x2822c2c5850bd5) (w 0x2ec0bb4a3980c2 0x6bc0da87a88177 0x13641be84d68f53 0xc24311864086fb))) (q (q (w 0xbcc25b863a947b 0x295e1c2854e947f 0x22da52cc0430cc5 0x200252dc8b50b62) (w 0xbcc45d485d90ba 0x3540944a5f90e2 0x5b60d7816c94c3 0x298e14584510bfd)) (q (w 0x299e42388a71289 0x2862538c4ef11a5 0xf4c26d444d889a 0x92c3f54a738272) (w 0x4423a421b8436 0x3f423a424b81fa 0x27604e840a94eb 0x1f2a53bc19f1571)))) (q (q (q (w 0x29d253cc1a90366 0x20e253ac0110a72 0x233c008800f0016 0x1f5426388988023) (w 0x20e61f387a4898f 0x2692467c4050bd1 0xb1435b8b8d142a 0x144c2a0839f031e)) (q (w 0x3c0058604831f 0x28562208a4e8c0b 0x16b2527c5b115f1 0x12e44444a85839a) (w 0x252c2e544b98faa 0xffe1ff88988b97 0x156a12cc2590811 0x3fc3e84095812a))) (q (q (w 0x156e0e188608813 0x1ec23e8c2c70fcd 0x143448347b18a22 0x21862848a768fcf) (w 0x2672287c50f14e5 0x140c2df45078a0e 0x8a60e282288b7f 0x264a309c1c50c25)) (q (w 0x71c53645098a12 0x7860f085c8920f 0x2b3a2e4c5031225 0x140c2a249138a1a) (w 0x264e28689948a8b 0x232a13fc27f03c1 0x14341be45038a06 0x1436288878686fb))))))) (q (q (q (q (q (q (w 0x237a288c2510fd5 0x1dbc40c47878b62 0x232e439889c8edf 0x22324cac2570afd) (w 0x2cca444c889096e 0x974212499d86f2 0x2d244a6425d8b52 0x1d3410b818e929b)) (q (w 0x23820c7c6591046 0x196647e88c7096e 0x15fa444c8891131 0x10cc3d84a6d839a) (w 0x29de0d987d494e7 0x2546c6110a05 0x119c0ad4a8f8692 0x210c4528b489527))) (q (q (w 0x150e03f85429537 0x5c24bac23312e9 0x6a43f44aa3837a 0x6a440747e9835e) (w 0x2abe0d488189553 0x282559c1a90d99 0x6452c4ab58076 0xcbc3334a5983a6)) (q (w 0x2afe14f8afa9573 0x142e23c83710a15 0x2b0e0e381c90bfd 0x1fda02ec05d13a5) (w 0x142c25447f788a2 0x22b617e88ac8a17 0x7440ec81cf086d 0x1e4e11e879293a7)))) (q (q (q (w 0x2562c2fd0469 0x3243064001869a 0x6cc3d34ac7818e 0x6bc39f47a7836a) (w 0x2b2e0a58ab28e7f 0x113240bc1a9102d 0xfb426f444d88aa 0x2b3e23084a8959b)) (q (w 0xa7e14f846f0c19 0xb9256ac3e309bd 0x101423b4adb88be 0x14f42f1440586ea) (w 0x74441144778a76 0x15c1cf80370d8a 0x2b5454c4037884e 0x2b365668a988a77))) (q (q (w 0x1c6600680c10e31 0x24a41d2802f0abd 0x1b963e886e495ab 0x29b23e8c5b11535) (w 0x2402536c1d103ae 0x2aac43644e989d2 0x234499490190fe 0x13f604684fc9267)) (q (w 0xb601680290959 0x2a6e046813b09ad 0x237a554caa91161 0x6a44094aab8352) (w 0x2aae555881a95bb 0x24b2570c08d16bd 0x264e4c9892d811a 0x1fe6409819d0ff1))))) (q (q (q (q (w 0x23409883391279 0x24f60468a8a8263 0x297a000c08d0001 0x2b82571c08d151e) (w 0x188c35c4ae784ce 0x1f740d887bc95d3 0x23454741b18f4e 0x247c4e28bb68f4f)) (q (w 0x2a2e0468ac11516 0x2a6a547cadd1199 0xb4a190c13b0642 0x2112560c2f503ce) (w 0x8bc53448458186 0x1a1c4d0854494d3 0x18f42a886068a8b 0x24d649a881c8c0f))) (q (q (w 0x2382016c02d162d 0xb242a747878f0e 0x22bc21988d495db 0x1fec0ce881495df) (w 0x30c3064af18fd2 0x61a57ac4a90dd6 0x48235ec08d0d7a 0x207257bc0cf01f2)) (q (w 0x197a57dc80f0866 0x1f45594afd85f6 0x243e046890e95ff 0x2b7a4bbc08d12ed) (w 0x11243954adf8892 0x1cae04684a9095a 0x2c061d281f70abd 0x7ce1d281f30ab9)))) (q (q (q (w 0x24ea4d3c08d134d 0x6a4410493b811a 0x6a44044b0391ca 0x2343654b0590ee) (w 0x242648488ba8d97 0x99c03681e504c9 0x45c1af818b05a6 0x2c2604686d912b6)) (q (w 0x61a432c08d10c9 0x2340c54187811a 0x1276046849c8317 0x1482292c08d0a49) (w 0x2340c44521811a 0x636046818c8313 0x135a26cc08d09b1 0x23426a44d7811a))) (q (q (w 0x148e046852289ab 0x128228fc08d0a3d 0x23425144a1811a 0x127e046849e8947) (w 0x25ca26dc08d09b5 0x23420d4973811a 0x1076046841c8837 0x105a20cc08d0831)) (q (w 0x23420f4417811a 0x24c60468930883f 0x26a254fc08d153d 0x23454349a9811a) (w 0x2a260468a88950f 0x2572490c08d1241 0x2344a3495d811a 0x21260468848928f)))))) (q (q (q (q (q (w 0x24aa32ac08d0ca9 0x234556492b811a 0x2c2e0468bbe955b 0x2c721ddc08d0775) (w 0x23434f4b0d811a 0x2b4e0468ad28d3f 0x1e52103c08d040d 0x2342dd4795811a)) (q (w 0x8604680208b77 0x273a49fc08d127d 0x23405149cf811a 0x2c3e0468b448147) (w 0x1afa068c08d01a1 0x2344a746bf811a 0x2be60468af8929f 0x28ba37dc08d0df5))) (q (q (w 0x2344be4a2f811a 0x2626046898892fb 0x19c24ffc08d13fd 0x2344394671811a) (w 0x5b6046816c90e7 0xc7a10ac08d0429 0x234527431f811a 0x1560468054949f)) (q (w 0x26aa465c08d1195 0x23410449ab811a 0x236046892e8413 0x2022497c71d0941) (w 0x4c2070c0e10dca 0x188c125413189ea 0x1ca42f441eb83d6 0x9dc42a424b8b8a)))) (q (q (q (w 0x1b9612d885489eb 0x135a394c9b90945 0x62a58ac68713b2 0xf6c4d24b1780e6) (w 0x14b436288229633 0x215258dc39f07ce 0xfa458d4b1d84ca 0x26764ce841c9637)) (q (w 0x1ae44e082c10645 0x2c7e03081728647 0x1b9a590cbc909b5 0x1072591c4c1098a) (w 0xfa43854b2786f2 0x19042c086029657 0xd0c08646038c8a 0x148a086c64105ce))) (q (q (w 0x622173c42b09da 0x2d450c4343825a 0x11b455e4b2f88fe 0x15ec182803c957b) (w 0x954553403d83e2 0x83c29b41f185ae 0x147c49987369663 0x207c1a688688a3f)) (q (w 0x12dc28f4b338352 0x2cd64ad86548a3f 0x24cc36c878d1785 0x28e259bc3330caa) (w 0x24cc3674a3980fe 0x27141aa435986b2 0x2cce59988e29677 0x2cfe030814502e5))))) (q (q (q (q (w 0x1b2a5a1c7330a01 0x114426d4b4588a2 0x1c144ad8188968f 0xc2c18487ea8e0b) (w 0x2d3e14588949697 0x18f25a9c34910fd 0x2d5635c863d829a 0x11ca5acc00d07dd)) (q (w 0x1c1420d44739392 0x137c27183c50256 0x27262c085ea8e0b 0x2b9206bc58301ad) (w 0x13d42f44ae59266 0x2d8622884d696bf 0x15225b3c4510945 0x27e44b843818702))) (q (q (w 0xd524b8caad15ca 0xa2c4ae4b6b8ee2 0x2dbe38e84a296db 0x24aa5b9cb3b0c9d) (w 0x17f41aa4b758e3a 0x63420a84a28bfb 0x2644556441589b6 0x20461a3881096ef)) (q (w 0x2de60418035014d 0x5860b088110f2d 0x1482408ca6b1559 0x2de442a4a6b89de) (w 0x2dee03380a896f3 0x2dca5bfc75b1559 0x25245564b818b62 0x109c1ed85b2970b)))) (q (q (q (w 0x110429143db884a 0x2e1e15586608b67 0x28525c4c4330a49 0x83459e4a1584e2) (w 0x2e2e1798976967b 0x216a408c3cd1021 0x136a092c125068a 0x21f4228885b879a)) (q (w 0x194a5c7c87510e2 0x89450d4b919676 0x62418d80430032 0x2684495866d15a6) (w 0x743314a1b86aa 0xe9e48283a70082 0x241625884b50dcd 0x243a5c9c4ff0d7d))) (q (q (w 0x24bc4954b9784e2 0x2e425d3c385125f 0x184457c4b918666 0x9a41368afc95f3) (w 0x238257ec35d06b6 0x6744284bab8352 0x424087873490a3 0x43e5b585fa8213)) (q (w 0x22625bfcb7f0b35 0x1fe44b14bad85e6 0x4ec44a47f99116 0x10042e0496391aa) (w 0x2ece30885fa975f 0x2c325dac3331701 0x26cc5ed4b0d8516 0x165445249b38f56)))))))) (q (q (q (q (q (q (q (w 0x56a5dbc36306ce 0xbcc49d891f065a 0xd3440f8345112e 0x212c45484390dce) (w 0x12fc26188811666 0x273c47b4bb991fe 0x1c2c36383770ba6 0x23a4213805d0726)) (q (w 0x248413387e504ca 0xbcc0458b330cd6 0x22040f288ff0ac6 0x2ee4104466b8692) (w 0x220447f82f31666 0x2792335c3490cd6 0x19ac2138379170a 0x19a447188ff0116))) (q (q (w 0x4ec04c84da8cd7 0xf9c58488d70e5e 0x14b41e285a101ba 0x23c40c78a530e9a) (w 0x2ccc47f82f30cd6 0x225c1a488810116 0x17441a6881f068a 0x276422484da8133)) (q (w 0x1d9c09d86870d6e 0xf1458d80dd11ae 0x22c5998a530e9a 0xd3440f8345112e) (w 0x1d9c09d8b208cd7 0x13c5da88f68d6f 0x29a430786b711ae 0x10941e285d11666)))) (q (q (q (w 0x27644ad84270726 0x26433583550caa 0x207c1a288970116 0x167c11c4099869a) (w 0x8e6132805d04a2 0x17ac2f4839f03fe 0x9f43348425084e 0xd241a2809911f6)) (q (w 0x2bac25140998116 0x103c077812b11ae 0xd34440881f0d86 0x109c1bc8b330692) (w 0x128c23e83d883ff 0x122430f42518942 0x1e341998b910c9e 0x2ccc570459f9266))) (q (q (w 0x7fc4644669912e 0x238a04cc0990116 0x22a417581d3074e 0x171c4ae41ff9096) (w 0xd6c196830f0cbe 0x4cc27283c503fe 0x212c454812b026e 0x1b3c000881f1666)) (q (w 0x7fe49587031266 0x198c18c832d03a5 0x3940758075120e 0x19bc4ad8ad30312) (w 0x7fc46b43a78caa 0x26445c83a70276 0x1954495895b0e3a 0x207c599884b1152))))) (q (q (q (q (w 0x1f141a488810002 0x9bc138826b10d2 0x8e204cc8970cd2 0x17a421284270a0a) (w 0xd2413e808b0bd6 0x8e659a82b483ff 0x26447d81ff10a9 0xcbc35281888a0b)) (q (w 0x256c07582eb05de 0x19544988ae5121e 0x13942368b2a8cd3 0x235c09584a9071a) (w 0x3bc15a81891192 0x1954498895b01ba 0x19ae000881f1666 0x171c18c832d0cbd))) (q (q (w 0x1a4446246a5830a 0x241c3528ad312ba 0x243a352c6550cde 0x22fc3528269065e) (w 0x1bc03889330d9e 0x2ccc42588a90cd6 0xd244408001103e 0x14143e2889710aa)) (q (w 0xfac11985ac8a0b 0x103c35b88c88cd7 0x1c2e1238bae8d6f 0x1904307864f0ca2) (w 0x82c17582f311fe 0x1e345f18bdb05d2 0xccc599884b0d9e 0x16341a488811266)))) (q (q (q (w 0x2f2c46b472f90aa 0xc6c40885990256 0x19bc121823d048e 0x16661aa87590caa) (w 0x1a923a6c20b17b5 0xcbc177807500ee 0x1b3c1ae835f0cd2 0x1d341d346699266)) (q (w 0x207c33489330d9e 0x22a44258b330002 0x235c46784e4874f 0x16641d3812b0276) (w 0x440f866904ce 0xe9e454884b1666 0x207c59983cd0d6d 0xc341ad45998002))) (q (q (w 0xc36101820b059e 0xba4179860311fd 0x1b3c54c8bdb11d2 0xe9c2cc88d71266) (w 0x21a41a4888111f6 0x256c495874b1666 0x26439788f70caa 0x26644b85051172)) (q (w 0x1a621d3c3e712c9 0x2c9c25645058182 0x180e0de896a8b33 0x1a66077872905b1) (w 0x29e43ee81a11029 0x1ade4f688dc8343 0x206c4078be51039 0x26dc575849e8e53)))))) (q (q (q (q (q (w 0xe145b3472f934e 0x1cb639688d28e9b 0x1904245c48b08f1 0x1f964fd88148f8b) (w 0x43a408c81711b5 0x43e40f881913d6 0x230a40bc4ef1311 0x271418c8a9b0bea)) (q (w 0x4ec34389a113b2 0x28a240fc4ef056a 0x12dc29041f783ee 0x220613e85ea9097) (w 0x1442147c085051d 0xa0401e45118a7a 0xa060dc8b3e807b 0x2b3229dc9df0a75))) (q (q (w 0x11dc52e453d93be 0x1c66062871888ef 0x12a244bc1c51651 0xd9459748a98196) (w 0x11361b2844c9173 0x22a2117c22f0d2d 0x12dc43246978186 0x22a6179880890cb)) (q (w 0x208c1cf80070d89 0xcdc37e400781b6 0xcde2d8879481b7 0x13fc27281490fe1) (w 0x211430546c5899a 0x1e5653b888c8dfb 0x2372303c6210c0d 0x112426b4845955e)))) (q (q (q (w 0xccc2a2879089af 0x17a410d85e28a8b 0x5ea10dc7a30b86 0x1360b1815f009a) (w 0x203c457813b110d 0x178e09d885a82bf 0x18323c8c939046d 0x58a150c46f0542)) (q (w 0x10d435f405380a6 0x2eac40e4163834e 0x66c0bb8af0834f 0x2326454882090b7) (w 0x23f2467cbad10d9 0x56a46bc87f05e6 0xbcc5ed48db85d6 0x332474c8d911c7))) (q (q (w 0xcfc3f840cd81f2 0x1340ba433f8666 0x23c627788ae809b 0xfca47bc3850939) (w 0xfdc1b943f38666 0x168c28885ac91f7 0x23fe1a582308a23 0x24860f7827b0441)) (q (w 0x1ea43fd81ad0f79 0x1b6e1f686da835b 0x14423d4c4331129 0x7d249cc53115b2) (w 0x188c04841f584f6 0x3040e8860c8123 0xfb425484e30daa 0x188e541846b164a))))) (q (q (q (q (w 0x261a4b2c2750461 0x14862908525085e 0x11c4b5c23d112d 0x5aa4efc319062e) (w 0x1b843cb416b876a 0x100439849eb896e 0x294e28d881493db 0x215200bcb75002d)) (q (w 0x15540864095812a 0x41418384ad0952 0x49c15f8120821b 0x4bc41e87f0857f) (w 0x61a097c7ed1116 0xcc43fa4555962a 0x1fd602b840a8fdb 0x94241eca0b10e9))) (q (q (w 0x6743ff4387870e 0xdc4d24a0b903a 0x12d427c40378a5e 0xada27cc5231246) (w 0xff42ca42b78bde 0x8142a5492387ee 0x27241bb420f841e 0x26962988ac68a97)) (q (w 0x2136230884d1469 0x1f263e481af0fb9 0x1f240d981ab0ff5 0x224c29488908357) (w 0x1fee48e887c8f93 0x63248ec4b7127d 0x84440249c9966a 0x2072108c1971302)))) (q (q (q (w 0x9123e1c7c3034a 0x13bc28f42458c22 0x20407d8198900b 0x297609d84da81f7) (w 0x238446f86b71549 0x24ac49f858e94ef 0x2a661a581a08b1f 0x2a6e5ed890b0ecd)) (q (w 0x289250fc029143d 0x19405043038606 0x2894519800a944b 0xd2c57888110606) (w 0x66c47f8085006a 0x2922042ca990202 0x304521410187d6 0x17402f4303818a))) (q (q (w 0x1fc52a83df00c6 0x1afc2eb8b9080bf 0x9c4572406395c2 0x24f4318850287bf) (w 0x87c2c548ff92ee 0x12dc18f421f8782 0xbf4319894c8783 0x26542d2463385f6)) (q (w 0xb2c4378a1a929b 0x9b415481c5015e 0x25dc33884ab15a6 0x662154c33315c2) (w 0x65a4cac14500f6 0xda302c6050a72 0x1bf43204037873e 0x1bf623086210952))))))) (q (q (q (q (q (q (w 0x92c2f4825d046d 0x8de52083dd0b86 0x42c083815503a1 0x42e2358a7b09c6) (w 0x5720dcc1b91329 0x42e23587150216 0x92e1bb8607094d 0x181e253855115e9)) (q (w 0x129c30385510541 0x72430088428c0f 0x264c4584601838a 0x1dec2cf499391be) (w 0x26bc0ad85f30b3f 0x1d6c2d883350b2e 0x2e0432a866f155a 0x56c2cf49958666))) (q (q (w 0x12ac0bf82d08b3f 0x1b64175828517b6 0x28961998655022e 0x10f44f9813b0a01) (w 0x1ccc373828b1462 0x1954337815b0b3e 0x28945c883fb0666 0x17cc33c85dc8a03)) (q (w 0xcd42cb89af132a 0x19bc556875b13f2 0xccc5c084890caa 0xcd62d88b9107f6) (w 0xfec19a83b715a1 0x25ec4be85dd05de 0x195436c8aad13f2 0x2e441998b810912)))) (q (q (q (w 0x63c3cb43358b62 0x17c420b849d1176 0x17bc38e87030b26 0x107400c84a08be3) (w 0x2d41ea84590cc6 0x17c42ff8aa5099e 0xecc1dc856511e6 0x1c0c455884f0dce)) (q (w 0x2ab43ad892b0e3a 0x12242e883550ee2 0x16c45c883331702 0x1c4c37c8899044e) (w 0x2df429485368767 0x1d6c2ec83b306d2 0x167c0ad8b91155a 0x9ac0e988990b62))) (q (q (w 0x20821b4c26f109e 0x273c28083b3869a 0xa2c518852d06d2 0x26542cf88550bde) (w 0x19bc455884f066a 0xccc5c084890caa 0x226447c85b11722 0x28941d9886a86d3)) (q (w 0x1a421b4c89906d2 0xece0c5818700e2 0x165a1efc1a507bd 0x34220ec1c50392) (w 0x3462ea85d71426 0x20e204cc3450131 0x2c426d43a7874e 0x24ac3a5813515a6))))) (q (q (q (q (w 0x26604c88688a03 0x14de4f989a30685 0x10522ecc4331725 0x25da20ac45301ce) (w 0x56c4b08b810562 0x17c64b08b8a8563 0x25122f9c3b71679 0x90c1da84bf0566)) (q (w 0x24541ad80550c6e 0x19e649986cf134e 0x255c37884bf1279 0x9a421f843b03a6) (w 0x24cc3678467115a 0xe840498428887f 0x2ddc3f3409387ce 0x25dc187895c8743))) (q (q (w 0x1c4c128473395a6 0x20e63088b808fcf 0x21a613881a515c1 0x21ae039899d162d) (w 0x271a473c8e70131 0x29e24a2c4eb09da 0xdda3d7c7dd0f5e 0x16bc5c849958dfa)) (q (w 0x1c063808098933b 0x268e3d9807310e1 0x27e63e380731175 0xaea509c7510ae9) (w 0x183404c42bb8a7e 0x183648383168a7f 0x112429385f70a7d 0x147628e80988bef)))) (q (q (q (w 0x22544af8a0b121d 0x1b2c3c68b12920f 0x1812512c9330956 0x4a2519c1f115d2) (w 0x87e10f858b043a 0x10c42f0835700a9 0x10c649987630ada 0x202a001c003070d)) (q (w 0x91c2e0438792f6 0x11443088b0e9483 0x26b609d89ac9493 0x2a5220ac1350829) (w 0x277a312cb9d0c4a 0x2956105828b05d6 0x2620cfc19f066d 0x2fc410433793aa))) (q (q (w 0x11ae2358098817f 0x26214dc29b0131 0x182c04c46098c12 0x14c629880988c17) (w 0x11e2296c5ef0a59 0x118404c44798bde 0x1196232809888c3 0x262234c4690131)) (q (w 0x11bc04c447188e2 0x1886310809888df 0x14d24eaca4d0131 0x17bc53745358bde) (w 0x29be53f8098949b 0x26217fc2ff0131 0x2e5404c4a7f973a 0x246e48d80989533)))))) (q (q (q (q (q (w 0x26251aca350131 0x17bc5c642db85b6 0x2b365c18098958f 0x2da23afc5ef0ebd) (w 0x59c04c4ad18bde 0x1c5638a809882cf 0x8ba315c62b0131 0x10dc04c422f8bde)) (q (w 0x113e2278098886f 0x262370c6e10131 0x1bac04c415182a2 0x201e40380988dd7) (w 0x26253dca7b0131 0xe5c04c447588ea 0x283e5078098872f 0x2620c7c5ef031d))) (q (q (w 0xa7c04c4a95952a 0x2afe55f8098853f 0x262202c5ef0809 0x17bc28549d393a6) (w 0x2bae57a80988a17 0x262541ca830131 0x13a404c4ae995d2 0x24262f7890889d3)) (q (w 0x262191c5ef0645 0x17bc2394a7594ea 0x7ae0f5809888e7 0x1f12475c8eb0131) (w 0x17bc08747c58bde 0x122e2f7848a821f 0x262379c6f30131 0x24e404c46238c46)))) (q (q (q (w 0x24604880989273 0x2624f5c9eb0131 0xa8404c46db8db6 0x15162a280988543) (w 0x262085c10b0131 0x92c04c49a5934a 0x1bf637e80988497 0x262426c84d0131)) (q (w 0x17bc2c74acf959e 0x17be30380988b1f 0x262303c9950131 0x28f404c49959466) (w 0x26631280989467 0xcbc18a823d06b9 0xbbc17582cb0cbe 0x225218ac66f0db2))) (q (q (w 0x434322462592be 0x257e1788976821b 0x9d613c8275001d 0x9e655685291401) (w 0x9ca500c3330c9d 0x26ac4434273887a 0x2db251ec895111a 0x1f8c43f8af585e2)) (q (w 0x2c5603b818c9627 0x193a58dc9ab10fd 0x27b63088a2713da 0x2d1a590c2e91511) (w 0x6bc43b4b27808a 0x28403080f69653 0x2ca43f74b2b8332 0x1f4c0d988769653))))) (q (q (q (q (w 0x1ecc0da88768fa7 0x20241a68852965f 0x2cae5958b049667 0x66c08f80f71609) (w 0x47c0b78b2a823f 0x2ca40cd80a100c2 0x2cae0cd8128823f 0x2c1403d80811051)) (q (w 0x2ca459580cf0103 0x3ec414411f823e 0x3dc09080cf02de 0x2c1459480610336) (w 0x5be129834081f7 0x27c1a381931546 0x2c1407b807b028a 0x46c07d8b290336))) (q (q (w 0x3ec050411b823e 0x48406780810336 0x206594819b0236 0x21e582808710a5) (w 0x66408c828101ed 0x2ca40cd8b050286 0x2cbc0438081006a 0xba457240818fa6)) (q (w 0x3de1998976810f 0x21aa07dc86d0102 0x193a08dc68513ae 0x1eca08fc6d1138a) (w 0x13bc35f414390d2 0x99c0438644828b 0x64e0958a02810f 0x1d72140c60f0c6d)))) (q (q (q (w 0x3bc569475d9742 0x18dc48b835a8fa7 0x26f4167485385e6 0x9f442a491785a2) (w 0x1c040618a7a937b 0x30453d40c38e2a 0x138c02d86e11052 0x16ea38ac46b1506)) (q (w 0x24ac35f8703040e 0x21bc49f84b1096a 0x1c5409284cd0102 0x134a541c58d0866) (w 0x65c0f889c10426 0x26e40c441f195d2 0x199438780750d3e 0x3b437389c70842))) (q (q (w 0xfec27b84d381ce 0x209c42585070a4a 0x494266808110de 0xdc422749b98e2a) (w 0x183c31a82ff0ac2 0x245424e8449152a 0x26e439b873b1376 0x14c40f888831386)) (q (w 0x7c62068715024a 0x2474283842b09a5 0x21bc41388831386 0x1c5409284cd0102) (w 0x291a17fc92b131a 0x1bcc31084d38a4e 0x294423d846505fe 0x2b9c2f649b9934e))))))))) (q (q (q (q (q (q (q (q (w 0x170c29385490ac2 0x23da2f6c0811776 0x270c17f884b08fe 0x1c5409280811106) (w 0xbfe495898d0e3a 0x20432282e917b5 0x17b41bb82ff0b02 0x269c36c8a511372)) (q (w 0x7c443d88790caa 0x21dc4368a8310fe 0x2044d5887683e3 0x1c54092849910fe) (w 0x250c39e42ff83e2 0x2a5437582bb0012 0x15e41bb8465146a 0x246c10b82ff1776))) (q (q (w 0xe1443d853111ce 0x49443c81f106f2 0x1d545b240098e2a 0x85e1db838083e3) (w 0x7c215dc4510041 0x220c43789570c52 0x52c0a7882883e3 0x21c458d887685ff)) (q (w 0xc2420343818102 0x1d3c5068a628613 0x17b625a879c8af3 0x1812122c6ed0489) (w 0x9dc4e086b90582 0xbcc1ad427784f6 0x1bb65b7892a8c53 0x17f239ec2b716ad)))) (q (q (q (w 0x114410a8b450c96 0x2cec522464b8516 0x18a44c7884a9237 0x28d62d882789373) (w 0xd7a541c56b0c6d 0xba43bb498f931e 0xbcc25b82088eef 0x21541a688109547)) (q (w 0x2f6c31487769023 0xccc3d388791022 0xd1444789330d9e 0x2acc4cc477790aa) (w 0x1fe118807f1023 0x5ca43cc9ef1261 0x2152028c05100b6 0x6f458f405b89ba))) (q (q (w 0x31450f811289bb 0x2acc0c541138f4e 0x1b401486cd1332 0x10a4447c0c501ba) (w 0x44c252892b0cda 0x16e08984a500b6 0x109a4f7c3451109 0x1294495866d111e)) (q (w 0x16e089805b07d2 0x2a441e280950851 0x129406288130892 0x16e40a805b0226) (w 0x2bc204ac2f30e65 0x21e2214c19b00a2 0x44c252805b01ba 0x44c252842680b7))))) (q (q (q (q (w 0x44c014807e8227 0xa6000805b018a 0x86a02dc5830c89 0x1ddc1bb41138eee) (w 0xdde3bb8aba8437 0x29fa162c7770589 0x1ddc00744a58eee 0x2e3bb800a801f)) (q (w 0x3f2192c7770649 0x1ddc3f540fd8eee 0x1fae3bb89968b07 0x2d2a274c77709d1) (w 0x1ddc53a488f8eee 0x7ae3bb81ea932f 0x152a1edc77707b5 0x1ddc125454b8eee))) (q (q (w 0x18163bb86048497 0x262303c7770c0d 0x1ddc4ca40998eee 0x9d63bb8274932b) (w 0xf6213bc77704ed 0x1bb423e80b5156e 0x10403b8385174e 0x25b21ecc93115a6)) (q (w 0x246c4bb890f0912 0x3bc46544899702 0x2c1c5db4777913a 0x25b62c683550eb2) (w 0x16bc49d82d71155 0x107c20b8bb70136 0x24ac1aa87030eb2 0x1edc2c6836306c2)))) (q (q (q (w 0x26e4b6826704fa 0x21524b6c3471019 0x1dda04dc89b0136 0x24ac38e880d006e) (w 0x203250fc3470136 0xc3c1ad4a75869a 0x1e6445081a90d86 0xbcc4e088aa94ff)) (q (w 0x256c08b8a7f05d2 0x3bc439871f0db2 0x2214000880d14ff 0xdc44e4a1f943e) (w 0x1bb204dc09b143e 0x52c0ba4a1f81de 0x13bc111832082eb 0x86c44f83330f46))) (q (q (w 0x14c454c81510186 0xc861a2888506ca 0xccc5ed8a5517c5 0x1dd436c866f1533) (w 0xd9c190828b0bfe 0xd1444282c706ca 0xc8604d88a51142 0x1dd61b283671459)) (q (w 0x22144718aa71155 0x1b643db827d068a 0x21cc34c871f00e6 0x6a4190889d01de) (w 0xc861b283611142 0x226c01b8a7f1139 0x2972190c9ef0642 0x1dd234cc36506c6)))))) (q (q (q (q (q (w 0xc8442b477596d6 0x1fca439c96d0643 0x29bc0bc889f0262 0x86c15180bd018e) (w 0x9341278113086e 0x84428a822303be 0xb1c1b183370eba 0xd3443988850a62)) (q (w 0xc84406809b114a 0x15ec4fa88ea817b 0x1714298843701fa 0x227c2778a9e818f) (w 0x2f3c01884651142 0xb6c06381dd0132 0xd3405e85af0666 0x2034163836506c6))) (q (q (w 0x26c45285310642 0xc63ba8873110a 0x203401883471109 0x11ac4a940318642) (w 0x2214207889e8133 0x61c0958345097a 0x13c44f409b81de 0x20341a288850d32)) (q (w 0x22c0d287b6817b 0x256c4ec809b017a 0x3bc465871f0e2e 0x26e44e834d101a) (w 0x158405ec8810f6d 0x252420f854900e6 0x3bc465871b1322 0x22741b3836306c2)))) (q (q (q (w 0x107a063c0311146 0x31c53a40fd96ee 0x2f204dc09b1136 0x26444d841f00e6) (w 0x24ac3a58699113e 0xd8c1b08aad1322 0xd14442834d101a 0x1a6204cc5610136)) (q (w 0x2e142a4409b925a 0x228c1b383610132 0x1a6453a40998062 0x27bc3ba8098817b) (w 0x31e3ba88848133 0x215a089c5610501 0x28ec2ca40998132 0x2ab4528875b0a92))) (q (q (w 0xd9c1b18361134e 0x26445280311146 0x26604d889e8063 0x215c1a288850c46) (w 0x4c61a288568137 0x4c444280c30131 0x29d4163809b063a 0xd3442b409990ae)) (q (w 0x26c50f880c8137 0xd941b08099113a 0x26e09880c68133 0x1ddc53a40998132) (w 0x1c7405e889f0186 0x2214298892b0e96 0x215c04c809b068a 0x1d6c5524099858e))))) (q (q (q (q (w 0xd8c04c88a5155a 0xc601888a706ce 0x26629883450185 0x215c018834910dd) (w 0xf841bb84e28063 0x2f623486f28137 0xcc0e583eb089d 0x173c0ed85130b16)) (q (w 0x4e40c440c78a62 0x2c440c3413180ea 0x152456f85fe82f3 0x624485835e83bf) (w 0x93622f821a8423 0x61a127c3e713a9 0x22e424f4281952e 0x6d44c785b28547))) (q (q (w 0xe7c3c2812485b7 0x14c421b432186f2 0x44e0898608866f 0x12921a3cbd30435) (w 0x14c4006846f109a 0xd1e567834686c3 0xd840e6823310a9 0x14c41a387a31252)) (q (w 0xf94048893886c3 0xd861b08531068e 0x9840fd81db0f21 0x17bc29f88eb0536) (w 0x73423782a1053e 0xd1c3d1892906c2 0x745a841fb8a62 0x1bb425a8041026a)))) (q (q (q (w 0x114400b893115a6 0xec431a429b8062 0x286214fc5690a92 0x135426d8041040e) (w 0x12ec259879d1226 0x20fa150c03108a2 0xd1e0e181c914ae 0x25121b0c4b70a49)) (q (w 0x19b421781310b8e 0xc4495893f127a 0x25141d883a086c7 0x61a1b2c0310a2e) (w 0x239a1b3c2d1137e 0xbe494802f074a 0x25da1bbc47d09a9 0x29641a1439f8c4a))) (q (q (w 0x19b4143823d0416 0x12ac338839f120e 0x2074423892b15a6 0x282c31287ff112a) (w 0x1f4c46343a18062 0xe7c16584aa874b 0x21fc312889515a6 0x56409588550692)) (q (w 0x54c0a58a0b103a 0x11c40acc4e302a7 0x24bc209893e873f 0x32e065815887d7) (w 0xb542ad81e90cc5 0x56601880ef0f32 0x20721d0c7cf0741 0xde421344138352))))))) (q (q (q (q (q (q (w 0x231c22480ef0dda 0x2d4c1a6881d08da 0x24c2227c06d086f 0x10dc045844f0f86) (w 0x20741a4887f01de 0x215423688c7069a 0x21fa1a6c15309c6 0x3e425444378f4e)) (q (w 0x1a1c4d089f2889f 0xe1410386be894b 0x1a8448281ed0856 0x1dc1f586630cca) (w 0x1c0c5698931026e 0x6a426ac0311256 0x257435d82d5040a 0x22dc42380ab134e))) (q (q (w 0x2254145834d11c2 0x231c077839f10b2 0x1294430458b903a 0x10de2c58436894b) (w 0x11b400681090951 0x37c5894109886e 0x162e43f881d0fc6 0x162c06680cf0741)) (q (w 0x22540a980ab0212 0x11b4065839f10b2 0x662065c001086e 0x1472044c1bb0112) (w 0x19455a40cd81f2 0xe92084c08b037a 0x1e9c43f88e10352 0x29aa0a9c001103a)))) (q (q (q (w 0x1b0c0ddc6850e6e 0x196443f81a9073f 0x6ee0dd81868743 0x1c24098806f0889) (w 0x13ac4a286dd0b8e 0xfdc26c43a58062 0x1424343832913b2 0x131427781870aaa)) (q (w 0x3e43f181a30982 0x235405584a901ba 0x124c4708001103a 0x61e065815308de) (w 0x68e0d180df0375 0x61c0d1844f0fc5 0x1e9c43f815308de 0x440e80cb11aa))) (q (q (w 0xc43cf415391c2 0x68e018865c830f 0x198a002c0310009 0xc433244378062) (w 0xe2601883888983 0x1bc21b6c03106d9 0xc44e344c58062 0x155601886e68a3b)) (q (w 0x195a2c5c0310d29 0xc432d45ef8062 0xeee01883ba8c4b 0x1de21b5c03106d5) (w 0xc42dd46578062 0x196e01887308b77 0x126a32ec0311691 0xc4193449b8062))))) (q (q (q (q (w 0x10860188420864f 0x2ce2331c03112dd 0xc44ab46658062 0x1436018850c8d2b) (w 0x171a34cc031130d 0xc434845c78062 0x1936018864c8d23 0x50214ac0310529)) (q (w 0xc459141418062 0x1b9e0188b368dbb 0x1a92378c0311435 0xc433446a58062) (w 0x110e01884428cd3 0x2412384c0310e49 0xc420147178062 0x9ce01882728807))) (q (q (w 0x14820b5c03102d5 0xc427c45218062 0xcd6018833489f3 0x342319c0310c65) (w 0xc41d940d18062 0x19e601886788767 0x281221fc031087d 0xc4306471b8062)) (q (w 0x1c7e01889448c1b 0xf62392c03113d9 0x278416940318062 0x7fe1a281fe87b3) (w 0x1092097c17d025d 0x137a047c08f07d2 0x67c43b43e98646 0x67e43e886d0fde)))) (q (q (q (w 0x21f444988e311f1 0x23e04788548e63 0x7440478a111509 0x2cf23aec547011e) (w 0x2b9421782b30486 0x24744a38055123e 0x17bc28e47758352 0x123e5c2848e8eef)) (q (w 0x4062e18101046d 0x22e211bc2070e2d 0xb423bcc3af07f6 0x1e4617986390bea) (w 0x197a1f5c3eb1261 0x243c572833d05fa 0x1e7e49986cf08ce 0x1d341c282b90281))) (q (q (w 0x2b61e880ac8f6f 0x1f0e18b80470631 0x1f3e25582cb15a5 0x197a30bc61706b9) (w 0xf9c3ae47e38bde 0x14c437547f3942e 0x21360418afe901b 0x4a242bc1a91015)) (q (w 0x52c27341298616 0x21860308ab289cf 0x1ae406b86270c09 0x144629c85108c0b) (w 0x48c23182c10921 0x2c041198867039a 0x29e406a819b0b5a 0xb0614e85110fd2)))))) (q (q (q (q (q (w 0x8cc1328557094d 0x766254810303b2 0x2b74026832b1519 0x1b1c42681d908be) (w 0xd1428882c10a62 0x2c0c13e80d50336 0x29e43f4829d0c0a 0x8cc13241d98462)) (q (w 0x2bdc0f9884d03aa 0x76401c81ef0af6 0x9f43f48a790336 0x12dc59041d58462) (w 0x15ec0b088eb1242 0x4a458181d503de 0x8c43f4803901aa 0x29020eac19b14f2))) (q (q (w 0x2e44215861d1006 0x251c3c2833306b2 0x215c56e84ef100a 0x204234834509ce) (w 0x88417483051512 0x12dc100858d0ba2 0xe406a81291606 0x66c53c827b0fd2)) (q (w 0x22c5548385109a 0x75455781610462 0xe45308213043a 0x66c11887e914f2) (w 0x2324544850c8253 0x1e14381871d1006 0xe1425b88051256 0x8c401c80a683ab)))) (q (q (q (w 0x29e13d819b14f2 0x7740ba83450681 0xfbc094417583b6 0x22c03e884d02ea) (w 0x1fa401c8b7b01aa 0x66c53c823104f6 0x218404f407d814e 0x2bdc090884d0206)) (q (w 0x29e401c80d500fa 0x66c118827b0fd2 0x1f42c2821a80fb 0x29e43f4803916f6) (w 0x1f60cd827b0462 0x2d82053c4ef0b91 0x1c12094c31b133e 0x1c1c22341758866))) (q (q (w 0x12c43ce41d98b16 0x114420a8395096a 0x1c74336838506f6 0x3f20eec92b0e96) (w 0x2d3c43f40fd870a 0x7ce1dc8b3083df 0xd741af8b89055a 0xd9a100c6cf0e6e)) (q (w 0x100a109c2f701be 0xa2c109421d8086 0x28c44c186288427 0x8ce2e3871e8443) (w 0x5aa13dcb3d0c6d 0x1afc48f890f0d06 0x1e6a0b5c2df127a 0x1e0c365804508ae))))) (q (q (q (q (w 0x24ac3a5882f11e2 0x62403b837c808b 0xab636f851c853b 0x17842ef82490401) (w 0x6241d2829c8493 0x17bc38f42c195a6 0x105c20d801d0762 0xbde098813509a2)) (q (w 0x1d9c03b862501e9 0x147207ac131056a 0x4c42e38363097e 0xb0215ac92b0cda) (w 0x19b4215842f0866 0xafa160c92b0e96 0x86a15fc103006a 0x52c521430581aa))) (q (q (w 0x3e40ae414b88da 0x86a18dc46b14f6 0x1a540e943418732 0x1433d80f2868b) (w 0x2c1cd898a81e7 0x2e03380650436 0x4118819b0059 0x682016c0010342)) (q (w 0x35400540658002 0xd415f81270242 0xb403281030462 0x457880010336) (w 0xb642b888c8017 0x2042090c46d09cd 0x2bc4005812112a2 0xafe5ef8af08243)))) (q (q (q (w 0x27c13ac27510a9 0x34c06a821b0076 0x184214805707c6 0x2c0cd82bf1022) (w 0x4841188af10342 0x5dc069816e813f 0x2732090c06109ba 0x15c2724107820e)) (q (w 0x2e8a02bc0ff0332 0x1c0c5e5841f06f2 0x664418806d1256 0x4c3d784090112) (w 0x2c4cc81b50366 0x4e04f819b020e 0x2bd202bc19b00ad 0x1ebc0d881b901ba))) (q (q (w 0x1e541a58081100e 0x4e04f801300ae 0x66403d873f1331 0x4c0d581ad01fe) (w 0x27c0cd81070016 0x51c39f87808027 0x27c083801302aa 0xd4c5b640138016)) (q (w 0x35426e4057842a 0x22623084a680f7 0x129a04fc26f0cbd 0x22c42a40ff8052) (w 0x1b1c033821a820f 0x17412d8811014a 0x22c578800b0336 0x17c408405d8462)))))))) (q (q (q (q (q (q (q (w 0x544575821b08de 0x16bc2d28aab0a52 0x17413282670bba 0x1d240f285270692) (w 0x7fc0d3856313ca 0x2c045842706f2 0x269c52889330ec6 0x44228b030462)) (q (w 0x43d3834e80bb 0x2bdc408405d80ba 0x2bc402e803b1472 0x4118800b0336) (w 0x212202ec0010342 0x219c3b5405f8c22 0xf3c2d283e51022 0xba402f85af0b46))) (q (q (w 0x2c0cd85630cea 0x1dfc578853500ca 0x17442280131266 0x17e0008b030c22) (w 0x28020a3cb9b08ed 0x51c0d341518c22 0x5442d7853500be 0x2c0c02e89330f1a)) (q (w 0x17e000802d0026 0x51e42a83490101 0x2aac29485fb0516 0x2c0c30883550ee2) (w 0x4016884500be 0x556333855480bf 0x4820bbc35712d1 0x66605480a100a6)))) (q (q (q (w 0x6ae25683a9077e 0x204403080130336 0x2c02e8065019a 0x4118805f15e2) (w 0x46413a80a8835b 0x6ce03080d30363 0x238448684110bb5 0x13bc4e485af0b86)) (q (w 0x2aac10d87e50816 0x118426d86cb079a 0x24ac3a58a8f0892 0xec17289330ec6) (w 0x14409580530142 0x6b406e81b302e6 0x8c4554881100c2 0x4578800b0336))) (q (q (w 0x19402f80cd0026 0x534322405180ba 0x2045b682e90f8a 0x2c28580dd020a) (w 0x12a4301847280bb 0x17407c80cf0d8e 0x1760d0823115e2 0x12a410d80c91445)) (q (w 0x17e07c80cf0d8e 0x12b42458379148d 0xb0c0b740658952 0x47408c8641009a) (w 0x14a44d38a5100ca 0x150c51c80a51556 0x17c408807f00c2 0x2bc4005805d0ebe))))) (q (q (q (q (w 0xb40d088450462 0x4c00080510336 0x35404e821a80bb 0x3c0bd802704aa) (w 0xe401d816f0242 0x1fc0308a39014a 0x2bc40d0819b1022 0x14c05240278462)) (q (w 0x18402684dd02de 0x6ac0cd81b280cb 0x2044013806100ca 0x2c02e8a33019a) (w 0x6841188af10026 0x9e02880010336 0x17a028c0610331 0x33c07c819b0c06))) (q (q (w 0x457880010462 0x1fe183810c80bb 0x5ec25480d508f1 0x85402b832b01ba) (w 0x464254409d8336 0x137406a847900a2 0x1fc040809d0256 0x18401680130336)) (q (w 0x2bc4005805d1022 0x14600080270462 0x4f40e1801f01e5 0x2744bc87ab0276) (w 0x124c040828b05e6 0x18401f802d022a 0x2bc4005805d1022 0x2a3c32a81170462)))) (q (q (q (w 0x19200fc0010026 0x354091804d057a 0x66c08284a908f2 0x20441188af10026) (w 0xfe005800100ba 0x4028801f1605 0x2a84044401f807e 0x102c4de85ca807f)) (q (w 0xaf4091803f0436 0xec129800f0586 0x28405283970072 0x10a4026805300b2) (w 0x9c009819b02e6 0x2c02e881100c2 0x7c000823115e2 0x1840cd81b0803f))) (q (q (w 0x8c4005805d1022 0x4578801f01a6 0x2a410c8126807f 0x1fd405240518072) (w 0x144007816f04ae 0xfc25683990436 0x204403080270336 0x34c118800b00ba)) (q (w 0x4578801f01aa 0x86c12a80ba804f 0x29401c803b001e 0x9c42d80530142) (w 0x18400f80d301aa 0x66c57882311022 0x17400080130016 0x2e42c80010342)))))) (q (q (q (q (q (w 0x121c21784850cad 0x1e844618a2511fe 0x27fc19984ef028a 0x24cc3678355138a) (w 0x146c1218652801f 0x13142ed85dd03a6 0x4e30d8967064e 0x10f428f86470bb5)) (q (w 0xbd417686350026 0x1544e287630efe 0x4e25b83551266 0x1b2a00fc0011555) (w 0xe42013cad31792 0xad201cc1a30dee 0x24cc39b808d05ce 0xbdc15a8ad2807f))) (q (q (w 0x1afc336870309da 0x26ac219892b0986 0x23d400f8843116a 0x12841d7852480a3) (w 0x14e27d86990e2e 0x108202cc4c10e2d 0x37453d405d80ee 0x196558805480c3)) (q (w 0x28a03fc37109d1 0x2dfa044c01b003a 0xb5204ec0470092 0x12641dd40a18516) (w 0xc446840a981ce 0xccc4af40bb906e 0x33e14185f68193 0xcbc1ae40d38dda)))) (q (q (q (w 0x3ce09d81ba81ab 0x1aec4db8791093d 0x2740c44105922a 0x1041fd82a2813b) (w 0x24f438e83af003a 0x24ac4978ad31262 0x5c41b858f119a 0x24fc4178778802f)) (q (w 0x10400e83eb127a 0x1c7424f8ad31262 0x466497810d9256 0x128208ec4650de5) (w 0x2e9c38e88b1021a 0xfac46e41219256 0x222a090c1211166 0x1c6c4af40a7814e))) (q (q (w 0xaec36f871e8247 0x24fc38e8023075e 0x1472011c92b127a 0x10bc34f813d8e1e) (w 0x26dc4c8820709ee 0x269c556893d127e 0x4843b7892e829b 0x29e053888c82df)) (q (w 0x1d40c4804901f9 0x81c21788f7089a 0x3b44ad89b71322 0x269c556893d127e) (w 0x5ce1c28ba70caa 0x5ee0f684370d41 0x17e414584511115 0x246446641998bf6))))) (q (q (q (q (w 0x6ae1a88a548347 0x17bc0e9832f15f9 0x22b40c580ed086e 0x4dc3a086d912b6) (w 0x10d43be85250266 0x21c441389a30f66 0x28607780a0835b 0x20720d8c0ef0119)) (q (w 0x6ce41088c90412 0x17bc201871f0b65 0x6e63f28062836b 0x1c5c07380ed0981) (w 0x8e011829b13fe 0x3bc413817310e1 0x22cc4d588ee82e7 0x2a411b83bc8377))) (q (q (w 0x8660b9816e840f 0x6ea11bc5ef0ea1 0x2a620b7c16f02e6 0xd544d089330d9e) (w 0x8c593823882e7 0x1d2c43b886d107a 0xd543b88ac31256 0xa6c0d1402388a2)) (q (w 0x2b0c01180ef0d86 0x24ac1aa866d0ee2 0xe02011c12508a2 0x1b0c5c741bb9386) (w 0x956199848884a7 0x20ec470825791be 0x99612a88d284b7 0x246a13ac5630025)))) (q (q (q (w 0x17a2151c7e50666 0x6b444142bb84fa 0x6b63cb886d1386 0x27e425b810d0f09) (w 0x19b40d680ef05b2 0x13f2086c7971256 0xb0e40582bf8666 0x22644108a870f8d)) (q (w 0x220c4fc82d885db 0x24ac336810d08ce 0xb0c3cb86550db2 0x21f412a887e821b) (w 0xcd217ac82710da 0x2443843078b3e 0x12dc1f5400981de 0xb8e1718916864f))) (q (q (w 0x1d1a1a5c0a90e2d 0x13621a8c52b0982 0x1dda1a9c6bf0822 0x19449884bf00ee) (w 0x2b942838267056a 0xb9c41588cf1132 0x68c09d8135107a 0x24ac3368131131a)) (q (w 0x21b428382b480cb 0x24ac4c682e71132 0xd8c2e38364856b 0x19b4098888311f2) (w 0xcf413d43659256 0x624277835284f7 0x21da1a9c92b0cda 0x2234472837d91c6))))))) (q (q (q (q (q (q (w 0xad4446439586a6 0xf3428085ee856b 0x19b4098887d0a3a 0xd24032439b9256) (w 0xd544ec8349072a 0x19642a86550db2 0xe563c184111009 0xccc1ac82e105a5)) (q (w 0xe5441d868b0c4a 0x3bc4e48b1500ea 0x195408b813b0102 0x19b41aa89d9082a) (w 0x5f4581892b0e3a 0xd24170c00b02c2 0x1e8c5ac43958a82 0xa0c1118475072e))) (q (q (w 0x21521d2c9ad0ce2 0x5f4032802d072a 0x18a43d3887480cb 0x236432a83330db2) (w 0x19454783959116 0xccc518406582fa 0xccc11043bb9106 0x3bc0fd8796877f)) (q (w 0xdc01143cf81ba 0x1e5a1f2c54107c7 0x238c43843ef806e 0x2a22204c8871176) (w 0x1022205c899119e 0x1e9c32a86d907c6 0xa521f1c0650a82 0x257403780710556)))) (q (q (q (w 0xaae4bb893115a6 0xccc3d38a5f12ed 0x106e01b8065110e 0x10a6446888914d5) (w 0x1e6451f820d0cc1 0x45c48a833d06be 0x26e409a861d0db2 0xe7c43287410e76)) (q (w 0x2234444842909de 0x233c44c882b0f2e 0xe7e3d383e310da 0x21da1f1c81711c9) (w 0x3bc54d4429902e 0x1e5c1f1842905e6 0xe7e20d839f0f4e 0xe521f1c0371179))) (q (q (w 0x5f45544395873e 0x106e0ff8854873f 0x5f41188065073e 0x23c40314065872a) (w 0x10cc0a24395916e 0x221c4468895073f 0x11862e3865e88af 0xfe01f84c306c5)) (q (w 0x17c23c848d0099 0x1360de84a9158e 0x4ec495874b06a5 0xb6c037823280bf) (w 0x1343dc82710422 0x1fb43cb84c301ba 0x8241b387d70656 0xa2c10982211546))))) (q (q (q (q (w 0x20bc45d887114be 0x4ec0be805f116e 0x6f603287a708ae 0x24ec03a826f0d49) (w 0xd9c19780eb0472 0x2394470828b0442 0x22c443b868b1076 0x19422b813b037a)) (q (w 0xcac02641bd8f4e 0x1fe43cb87bb01ba 0x9c4481895d12ee 0xa2c1798aa30db2) (w 0x21d432a893b1356 0x222c46c88d5119a 0x5f43d381bd115e 0x11044b9404d80ca))) (q (q (w 0xdc44441bd84e2 0x233c104888c8423 0x10341f242139132 0x84a110c7a7009a) (w 0x2a8c1f742338422 0x236446a88cd10ea 0x1e9c02680650442 0x2040778056809b)) (q (w 0x5f401681a30f4e 0x13400581a902c2 0x88607783ee809b 0xfc046432b811a) (w 0x22dc47087a710fe 0x23f446a8847112a 0x8042f0403f80ca 0xe7c44642018866)))) (q (q (q (w 0x220c1e7836486a7 0x178c0284363909e 0x12a430084490736 0x141c48e879703f6) (w 0x27fc1de848306c6 0x1dc09d84331356 0x1cdc04680dd0472 0x146495874b1266)) (q (w 0x171c197832d013d 0x1a2c43b897715ca 0x1d43ac80511076 0xd4c11c808d06aa) (w 0x194026803f0f4e 0x22d4287840280a3 0xf3c07283290e96 0x27fc49583df0032))) (q (q (w 0x221c4178239011a 0x2a8c10484c3097e 0x22ec458887114be 0x1e9c0be805102be) (w 0x222a01fc04d007e 0x236443a82f301ee 0x225201fc7a7007e 0xfc03280518466)) (q (w 0x7ec32c409f8f4e 0x1bac1e7802901e6 0x1940a988e110fe 0x13429887a7007e) (w 0x7ea079c09f0276 0xf3c046415381f2 0x27c02687a71106 0x270c3d0868a8467)))))) (q (q (q (q (q (w 0xbcc157882902a6 0x19ac3c782330f4e 0x54e0268531007e 0x82643b89c30411) (w 0xa0c47589150225 0x103c46081e50d12 0x14c410483cf0d7a 0x2152089c7970276)) (q (w 0x8cc01b811302a6 0xfc026809f01e6 0xe843cb40f38f4e 0xfc03288e1006e) (w 0x44e04f813b0f4e 0x1bc20a9c32b1105 0x10f407385551572 0x247404689ff09d6))) (q (q (w 0xbf4413887d1312 0x4ec179868b05f6 0x8cc0d882088467 0x44c0a980370f2e) (w 0x27c07987a7007e 0xbcc1f18732813f 0x27c44588d910ea 0xb201fc03f0f4e)) (q (w 0x15040be8aa905c2 0x5f4547803f0f4e 0xc1410f409f807e 0x79429888eb1452) (w 0x1b408b85d31082 0x1a2c07789c90caa 0x66c03281a10346 0x6a4026817d15e2)))) (q (q (q (w 0x5843d38081013e 0x14fa032c03f0016 0xf4c2248b7f0a4e 0x1d2c201850f044e) (w 0xa24420801b1256 0x19544ae81170506 0x20ec3458aab1392 0x5f40168a8f0346)) (q (w 0x20407781a50352 0x1e9c032800b02c2 0x13401f809f081a 0x10ac27d8522807f) (w 0x199c36e8520809b 0x2ec2032c04d05f2 0x119c5d7409f88ba 0x2714367864f0ca2))) (q (q (w 0x1c6a079c6870d0a 0x247c0b184c304da 0x2264415840b1276 0x1d52089c8cf10da) (w 0x221a0a9c5710d2a 0x1e9c3da888d0226 0x58e2e383b28227 0xbac364865f0cda)) (q (w 0x6ae13682690356 0x3ac11584370d4d 0x4cc0d589b3130a 0xa2c13482ed026e) (w 0x213c44187c713f2 0x1c0c43541ab82fa 0x6c632a892b12b6 0x1a843568a0d122d))))) (w 0x5f40d8810c843f 0x2564414410d886a 0x8ce49484a908da 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,159),(1,846853145309220564802562342919),(2,1805962143481282566),(3,8523413693780991590574),(4,4766908536861892264854642502131735),(5,1761313),(7,3579078221300412710938),(8,981883686357368922),(9,299615645498825804127662260257),(11,539806538902922684068173963286),(15,15704342561),(16,846849518089030855946956030024),(17,36225803781362843976263949142540419103),(18,1040418382992457758),(19,7932514332890752081946),(20,14161666199),(21,127008760782983),(22,102265185058849),(23,1058472920454586482),(24,2312449737668424247267662166745110),(27,15503909071),(28,262470491963684835303855570950),(30,8892371075658583056529),(31,1117019715812147231),(34,296760453908689378751869314483243358216198),(38,1585320400450592800),(39,129207314800782),(40,614090803558053603543922196512),(41,1010265470147006238399377178646),(42,66527433523256),(43,4243016879569996300310),(44,240187269430925959919615164422),(45,136905372401833),(46,123615579906890551015989263),(47,3579078221300412710943),(48,120410952581143),(49,508960090381312032),(50,7139648364731397417396468090929177),(52,53199119357155448965939336),(61,7859020125214430339211),(62,72846451389718905391685665),(63,8523382168583398826098),(64,12214255649),(66,113811735502881),(67,136904768364576),(68,517972787932028935),(70,409860003831472150),(71,14698537099),(72,136904365744242),(73,8670956121173276352647),(74,4464377808454443851798),(76,71032915284528045936205938),(77,581898015085780434982102319242),(78,86442144147048117584379915),(79,61483975614934581462045618537627304020),(80,93695994163116321102151711),(81,517972787932479526),(83,539798076422185381665695858710),(84,8296332498741585417643786171047959),(86,13355924648407215857675),(93,4665493985154719288114523450630166),(94,1121520566324584562),(95,9150296712870456139806),(97,8338914727845095194738),(99,2765619115073187683853327991137435515696070770),(100,32439284269081),(101,131956093378672),(102,118207768846450),(103,6644457523),(104,20106926475568271857422264861098000416),(105,445904196563525654),(106,1441184319573172256),(107,136905372278937),(109,1711431637256331309),(112,963870386419859479),(121,47688508807581841740682793094459179040),(122,389298149470488493894053819065873750753298),(123,3959881760),(125,102266795655222),(126,463918595677175822),(127,118211393142935),(128,1085496716705767610),(130,127243907144467899847467030),(131,13892722831),(132,62569327544399744113778833),(133,66196621561622239141576818),(134,41210246506279450356178465717441781777),(135,70730646661362233630933022),(137,614080526028096146744568709151),(139,3547447),(140,62263258774868300262531094),(141,124829523335493560442282001),(142,1121520566727778418),(143,176479401771068),(144,69520835082764143993020438),(145,240188477803248680044937347097),(146,14362787926),(148,284754017687187867269845041178),(151,981886983817388059),(152,10551947481160811274251),(158,186372858675272),(160,1825612476385536330874805383479311),(161,6715263423302984974367),(162,53332421509152),(163,442401),(164,707150362641645626),(165,8670956121173276205203),(166,282279648729002655303472824352),(168,1711434386572673083),(169,33853797224885590445064232),(170,25390246441294179946790946),(171,29319808793396580555415574),(172,421969577030705656456758333513648002187274),(173,1842034373491564578),(174,8080619762471717273746),(175,8043708259925788049435),(176,14362001441),(177,7890565455356656166736593024065546),(179,120407060537458),(180,136904701190297),(181,240188175128977338628191789082),(182,53330273763357),(183,326709291727606777539542656153031392100383),(185,517972235223752736),(186,542281209981927381692559122446),(187,111225640025577860217905185),(188,2213861508018545573910),(189,30829084315358019092299782),(195,1824024375511933004),(196,1288047087694594062),(197,1288047087694561294),(198,1288046537603203086),(199,74962256293718162583183475),(200,1058472916629209118),(201,120410079911963),(202,13208413748962376736809),(203,1121528813870399654),(204,916141522391061676920597569591),(207,579412160151487515409336680479),(208,10604445729),(209,981886979790856219),(211,131951999451169),(213,22655572608584767733387140034741231985956906860575),(214,337595669013095149313563947844282762919967),(216,7932460283098153869329),(217,614090801750051959004069101598),(218,3925084978689973278402217170071018896395157510),(219,1035948325181448397),(220,65892286849084670406295582),(221,9150666042132076609590),(222,15200662114420499152913),(224,80273610948643),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,1819482839713120290),(234,337590351127395392591666076479480075509815),(235,95117554827398),(236,33853465102418673146593296),(238,2332732149387843712023336314986502),(239,7505377983404543734616880419979314),(240,1121528812594921645),(241,194621209362531),(245,616562451916671906465533198450),(246,1324114368224616454),(247,8855274924974552252467),(248,511825889608644089368301604118825305440310),(249,297137347494792792734781767714),(250,136905372328105),(251,1040455772226838663),(253,1058472920454709362),(254,1121523315976560841),(255,132505044115601),(256,560846487607681651636061299322229667151904),(259,32156760399551767357608660848379656954602322124823),(260,614082943732057839522166521888),(263,1612345298024603689),(264,9150625505885796638778),(265,74960263824619689279438880),(266,517946946456313882),(267,13208332681419567013961),(268,313094008879944619647467889291617976451103),(269,14228750536),(270,23575640055607891937320966),(271,549916411850412382347336318298506356129826),(272,8523328109434951163927),(276,2140056523923073073162),(277,1342130966025822218),(279,9187559539075991535731),(280,10604380193),(281,581901642010853752308191379510),(282,33851841631293856366739472),(283,1625818158386462726),(284,409860003831472142),(290,299616249518986732075791900727),(292,4594454426482128090202614201080814515964362784),(293,75264155635162102235725938),(294,986406530055766216),(295,8670956121173276180594),(296,846853145309220564801958363154),(297,470998320466051795553780915749505871372314),(298,36271980955053266743607328),(299,579392210366513015872219791392),(300,16108069005),(301,72544182793598880442703904),(302,8707921662516351344815),(306,4746623625383600260047433713860640),(313,34155733450810476248571938),(314,299615645461932315980243157025),(315,1121528813869998255),(316,517973337956999210),(317,511804786775564539324151780088649898926114),(319,1121528812594897041),(320,18136064199188913963876374),(327,113812943544455),(328,11289668611578937106450),(329,4464630028177397710880),(330,34456525915544701768908806),(331,8855364996965891448886),(332,6752323570481717518472),(333,19109721485375612037220243545558081558),(334,470998318052133057068914682586814413529114),(335,113652235457531251960594505),(336,3858483556694910315956127808927458315494113286),(337,8043492047008077144094),(338,1585320400987529296),(340,55010072661427373574668305),(341,282267860447734166629275320337),(342,179775788908616),(343,136351656902713),(344,123616834501668592320528416),(346,41209840848156351547838317052777717783),(347,136905372541043),(348,12618090908207934595091),(349,132506990272657),(351,9150404802557497311262),(352,19109620058469290697643035966793048090),(353,9150422830156790104094),(354,9150666051479267770566),(363,136905372827879),(364,10551929453568162258958),(365,4169401060403506970641),(366,16712081577),(367,28723388447),(369,6287799533827022899667315183648802),(370,1035946125889749192),(371,12986944727088460570656),(378,594281947880438504288783089696),(379,3724613747301147556555900317651756403315171355),(383,8080493645739030790198),(385,1058466322848080019),(387,2434171436923296900327142016319522),(388,75262495293066586417733690),(390,792375319070627035314632597536),(394,8783244017685417764519338093789207),(397,66196621561609045002100850),(398,15705358563),(399,544997684231733304),(400,69823103931107737904537631),(401,1121528813870276723),(402,1121528814071611596),(403,36573585103549432626143254),(410,297139765530764353641893986338),(411,9150643533478043730034),(415,12483526717),(416,1040449725651321031),(417,10551803340134145040398),(418,29319882544340230889340962),(419,1612415116274950179),(421,55497236438131415986974252714487439383),(422,1080984320984899696),(424,34458297014635613919461382),(425,6862697752210927206432),(426,416),(428,4026990640),(432,12987052816778589241376),(436,9150639005135377670199),(437,940870701837821535947617566792),(438,220457719136328),(441,32039633624114613744893962),(443,12765561280206480253002),(445,4243215057748501389391),(446,11806735928833190879264),(448,1080977172481114166),(451,11806753963569981030430),(452,1012721393541430119660534218762),(453,116009685147786),(454,118211392749703),(455,12027736546106405347334),(456,12175328519691929477130),(458,72543592885088742634119200),(459,1058472919582457970),(465,12618009843415447429145),(466,28684590284638259265889703599286033100552655855642),(467,8670987648569691291822),(469,1040445326933483655),(477,94909827244530060749135898),(478,12987016787981905813536),(479,4464630012234143367194),(480,4464621029226963460152),(481,508960090381549647),(485,13892698187),(487,71032915135853724371771415),(490,12175256455500821782538),(491,12175328513094859710474),(492,6288304630892586417713187142393894),(493,1040451924674601102),(495,62126165319697),(500,9187564043225844498547),(501,29319698144468330805977110),(505,486439341250707488),(508,8670902071378999722038),(511,9150422813659686715424),(513,23575307942155871548686342),(514,1067473522573025395),(515,837768498281513018),(516,96723216082074683948253216),(517,9150422830153904881722),(521,1080950779504500769),(522,856757880895007686586643243027),(523,1504246261309063238),(524,12322785372643846045710),(525,16174932113),(526,199018853261347),(527,1504245711217672206),(528,15089702383366206349318),(532,55009482491732649385918495),(534,1657386792259280973),(536,4464621020979418177569),(539,1823976541990764550),(543,36573585076511342321729553),(545,29017319088589939268976656),(550,284752506234715910803514540038),(551,118211594100883),(556,12470404365078758055954),(557,12470512453119216607250),(558,194620672491619),(560,136189121980540461583488442378),(562,120410819158130),(563,175929981050912),(565,120410953375858),(567,118211661160562),(568,120410684416114),(569,69521278363136448215449715),(579,1711543786435682336),(580,36271980955053266810716192),(583,517972787999858726),(589,14942272545964605792262),(590,1540279456911474758),(592,1540279456911376406),(593,1540278906820018198),(594,3578934090167539179542),(597,32989308665882),(599,1058459725644292241),(604,7896044216647773003834),(606,129207314800794),(608,1841990940500246534),(611,9150422813660022513722),(617,13208990287238907355206),(618,132044015322234732487722010273600252330002),(619,1558361475721682970),(620,1558296054712582170),(621,1558295504352788506),(634,16174686381),(636,1010265461108056599134906605597),(640,409868250168680467),(641,63778184716348),(642,14698078355),(643,12987052816778052313120),(644,29319845686869884500394006),(646,465561775529117575924051373723523234783266),(649,9150666051479267508390),(650,8707921672960638042284),(654,213310893555784),(656,15054128484548048707616),(657,1585320401323032608),(661,194621209395299),(662,15705333875),(663,14430101639),(664,129208120270962),(665,129204025663563),(666,15436898419),(667,2176940998273362272270),(669,128657559011467),(670,120410617774219),(671,124258908258418),(673,129206508986507),(674,4206294548001371447310),(675,14698496147),(677,1121528812595151024),(682,224306009833544),(685,1819518574713471015),(698,891425031574052344718489354278),(700,284755831075917288663650066470),(703,1080993118353195178),(705,98967590625448),(707,4464630028177330602016),(708,8523413693231168536710),(709,216059672625224),(716,12323393397626606575630),(719,297140067983800864764466700322),(725,1062978719843696715),(733,6774587278111916776881606179225670),(735,12987016787981838319633),(736,277331515939561726010775109666),(739,14351814606019314769930),(742,130307833036972),(743,131957301805228),(745,129206509478030),(748,508960089508675613),(758,16118735368545661489750376910095007750),(759,1751918947952836614),(760,15089981618088579448864),(761,277330306866190676790396420130),(766,63779392602162),(770,9187564043225441599641),(771,9187446934790850691186),(772,134155586650226),(773,134154512908402),(774,6368825186185023938097789209231366),(777,2250764014361141116938),(779,34758831188952051725107226),(784,136905641074802),(785,129207314866290),(788,1441218405239021600),(789,1121530462801936498),(793,63145794026134200302842725932959473698),(798,9187577553474702426318),(799,136905574121529),(804,1085496717980852429),(805,4243161012352003268634),(806,940869492838205937824014409800),(810,432),(811,36272091640008665385730100),(813,29017651170518961222123548),(814,34156176172663297475412002),(815,1747425245675192354),(816,282267860300142206238763270162),(817,299613227610234533879222730786),(818,33853944816845430664527916),(819,1842000837849972770),(820,23878461900913993993945119),(822,3514655),(823,3547451),(824,32989308600346),(827,13651113095330338922551),(828,20106683047030483524762469595795963936),(830,75264229273503114548084790),(832,3318043),(837,136351656443961),(838,14698602643),(839,1769943243812044834),(840,14351832620417824284678),(841,792729752825872427),(842,222657614946376),(843,14429872275),(844,224306882388040),(845,3186983),(846,1490720066915074082),(849,3186987),(850,9804172110392769374371233895020576774),(852,108211921663782136115421222),(853,616564261504849560192244039702),(855,3186995),(858,3350835),(859,1053968764360220768),(860,136905574195431),(861,3449143),(863,53332488618016),(865,10551929453568162258970),(866,66196141946249930454310970),(867,118211795427475),(870,711649014735487006),(874,98416425255046),(876,3547457),(877,8670956121169920614514),(878,1837521980254421017),(880,120410952753266),(881,3219787),(882,1450155),(883,4464621023177971556386),(884,3285329),(886,47834259308566),(888,17779641534292111047536384762055966738),(890,1035908187906162790),(893,66528171753532),(894,1121514519010951282),(896,1017933926738837618),(897,3514703),(900,36271058496239748084465688),(901,277331515939638287204775952418),(906,986406528108871734),(907,1837521980254511180),(908,8634062628077853401235),(909,3579087224651511037986),(910,3514711),(914,7707615265637301317279372867502108),(915,100949475365906288218857546),(916,911196413097220814963944988702),(917,64985297241889629805297678),(918,916146359274931756155043266610),(919,986372986695770134),(920,96723216208175473514856480),(921,2176968032515577339926),(922,1080944184179867760),(924,127008761307271),(926,75264524642109967228846195),(929,1116972981198831736),(933,3514715),(934,103367400792108542871592982),(935,11437499272096421175334),(940,3416427),(941,3481963),(942,1058466322848497798),(943,981902930159935603),(944,1053922586415644778),(948,27808651491856696322809878),(951,8486430102296889712670),(953,3449203),(954,20106845318691549277119608290722201631),(962,396364600662482975),(963,131957099700320),(964,8671005662968670707912),(965,9150548933140145455136),(967,1040455772629491847),(969,282266651374322594358569009170),(971,14362820694),(972,11437373169657520209951),(974,225330477507074490447171829766),(975,1747463179094736928),(976,53332421574688),(977,129207784546474),(978,8670987639222433071242),(979,183),(980,8855274878243026100282),(981,11437499272096421175318),(984,12322888959833724805134),(987,3813583975953095399874167421898407295639011343),(993,1414163272303001611),(996,8634112156672665083962),(999,18136064266755552825303066),(1000,70726329902555008782991400),(1001,391843406298734618),(1004,98967590600800),(1009,15717659148631343712256006),(1010,119857371389982),(1011,1010262439420710375717817466898),(1012,86871888371745),(1013,1085466478256726161),(1017,15772377295),(1019,111829881547431942942285874),(1021,8634112154473641828406),(1026,544988887333396560),(1027,120410952908914),(1030,71032915243979706371031154),(1032,711649014735487009),(1035,3579078225698459222047),(1039,284755528844340787814806577166),(1041,1040455773166624934),(1042,225331384349017657608356577286),(1044,819735405792378934),(1046,837749804301860922),(1049,16712007737),(1050,1010267275345448851108805279782),(1052,544998784414605372),(1054,8043618185727237677083),(1056,11437373169657520111647),(1058,126454441230369),(1061,12987052816778924843040),(1064,1441184320109928477),(1065,4464634540573118095392),(1066,174),(1068,187),(1069,846763601700159521),(1070,1116992773615460380),(1071,1117012562409168989),(1073,810742502202261534),(1076,62126366646289),(1084,932353976664580118),(1092,1117010367815032890),(1095,1121498023584948377),(1099,3910943954999190028298),(1108,819742001720664094),(1116,230281935322067111757144473606),(1118,8043744286519219970071),(1119,1441182120080048145),(1122,14314930136616895053858),(1124,1116992773749678110),(1127,1116994974383554617),(1131,1117024661197946937),(1133,15089945590392078868514),(1137,1441218405171912736),(1139,1058472919313989746),(1140,96723216136065094663987232),(1147,12618036865563303231567),(1149,32039633637626512138633226),(1152,594267440622677873383816167456),(1156,1117005965138223182),(1159,4026925088),(1160,29319698112917294823981078),(1162,3449209),(1165,62129588371516),(1166,544988887064903712),(1167,53330340937759),(1169,1630361895557537869),(1170,13872496542763753201752),(1171,8486484160886587252763),(1172,127008022642823),(1173,428),(1176,17594266599438),(1177,413),(1178,1080992564033462302),(1179,1098995421160906905),(1181,66524144861216),(1182,53332488683552),(1183,53332220182560),(1184,3383611),(1185,1085496717980590253),(1187,66528238829624),(1189,1067448230181216398),(1190,1080993118353334442),(1191,544999334170386520),(1193,129207314825423),(1194,129207314825421),(1196,129207314391179),(1197,3547423),(1198,30790016974870),(1200,224854221848610),(1201,8855419042361449373723),(1202,797233352923136033),(1205,3910943957747969097738),(1208,4464621021529240895520),(1210,1058470171944280203),(1211,4026990624),(1212,1396182408629731366),(1213,175925820325936),(1214,62129588273200),(1215,1711434386102509621),(1216,1121528814205984944),(1218,3578934093467349237791),(1222,3514721),(1225,8634004020802041372698),(1226,1121528813869924466),(1227,8043744285425212391538),(1228,80273610948704),(1229,3383643),(1230,15905554491),(1233,7600878292668978028559),(1234,1058472916428152946),(1235,420),(1236,3579082729847909646368),(1237,508960090113040416),(1238,1414180314733232159),(1239,3959832618),(1240,4464634531777025081376),(1241,4243016880121228558358),(1242,118479157797546218477649944),(1243,3449175),(1245,3383639),(1246,16174686353),(1248,136905372786872),(1249,1117010367546597430),(1250,3416445),(1252,17044175241230),(1253,120410281820299),(1255,62129588469840),(1256,18136064257745605194104854),(1257,1116972981198831730),(1259,3383631),(1261,118211393167502),(1262,9187500967539139477657),(1263,777458383419313630123598946344),(1265,136904768422005),(1267,1414224295198384181),(1268,8633787858466026315806),(1269,66195551420748845068066905),(1272,8670987641972487217325),(1273,1414162721943052317),(1275,127007485730951),(1277,981871586695684126),(1278,1085494517279801480),(1279,436899196801646618),(1281,120410080493651),(1283,3383667),(1284,522468138336845856),(1287,9187537021625127215218),(1288,129207314800787),(1289,960749673774033640112840310822),(1290,1657386792460754961),(1291,129207314800775),(1294,1116979576859156510),(1296,1666398390298755122),(1298,4243165518150721036314),(1299,1711434386572542012),(1300,127008761258150),(1301,129207784136843),(1303,62129588420650),(1305,136901345615986),(1306,517976086736068650),(1307,13355960682153647882282),(1310,8855364999164310536224),(1311,13872496536165609562167),(1312,277331515939561726011110653986),(1314,1711429987989159996),(1316,544998783407841367),(1317,118211393167510),(1318,136904768651379),(1319,63779258589276),(1320,3449191),(1321,711619873851318302),(1325,1080992567254687822),(1327,1117005969499996217),(1329,111829881506892948957519927),(1330,129207784562827),(1331,594245071879327059109264850984),(1332,1121530463741853896),(1334,1080993112984207494),(1335,120410818691186),(1336,1053962166686457949),(1337,100949475365906288218857486),(1339,109416642166248085255880778),(1341,120410952876146),(1342,129207314784410),(1344,16712106153),(1345,13872496542763081728041),(1348,66528171720760),(1349,4464548965583128100895),(1351,119857371365409),(1352,53332421525578),(1353,123624471516800687834152992),(1354,1099007517198532722),(1358,175925618802717),(1359,3984911101120263831612),(1360,9002979499001490104468),(1362,1630365194696540234),(1363,136905372786864),(1364,113260301500449),(1365,128653464518689),(1366,424),(1368,16174678121),(1374,8523382168583599734931),(1375,1017933924591100018),(1376,11437526317883373985814),(1377,203417369329699),(1378,299615341533174274666979934224),(1380,13577312604388663763017),(1381,542265495569847111220554637345),(1382,94909679837260135241580603),(1383,118211795402866),(1384,1058466323318284403),(1385,17594266632214),(1386,127008761372807),(1387,116004987035722),(1388,136904701657257),(1389,8486488680436583743688),(1392,3959816224),(1393,136353266909241),(1394,3758489632),(1398,108202661326179745518772275),(1399,8855419053355559501905),(1400,10604478497),(1401,136904767873081),(1404,66528171884636),(1405,8855364983771751915550),(1408,1040455773166362759),(1409,136350046027809),(1412,1072108970797892674968132771862),(1413,827043686533867342118183862342),(1414,517946396431958042),(1415,63779392733266),(1418,10551893411576601034759),(1419,10551893412126692392977),(1420,1040451924875927757),(1422,96768433111182),(1426,14430126215),(1430,13208332681418425622535),(1433,12214255646),(1440,1121523315976626377),(1441,123313975794438577060413468),(1443,12765664862997775466522),(1446,1657386792460812368),(1450,9187577559522016379086),(1453,16711614581),(1454,16711065657),(1455,16175169709),(1457,63475173277808086433841299),(1462,517946396499173398),(1464,1666456664415027250),(1465,7785513020),(1468,792721505616273543),(1470,1630361895557636173),(1471,58830449360938),(1472,63779258589244),(1475,282268767215867846095158919186),(1476,12987016787981637378080),(1480,7248511035),(1483,62126433763345),(1484,14020966784795389943840),(1487,127008022667399),(1490,15121733229686741401824852754185773074),(1491,463919145969901590),(1492,120410080534685),(1497,1666398390298886194),(1501,1085496717980950733),(1513,127008023060630),(1515,132506923630797),(1517,175925820325920),(1520,130306826453197),(1521,175925820260384),(1522,13577312603838975057999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b44e182fb0525 0xd0c06e87ef0466 0x9a413680f3162e 0x163401f88270f66) (w 0x44c19987a70ba2 0x1a5410f40f38c22 0x8341dc81c5047a 0x214c4c282931412)) (q (w 0x1844079828b05e6 0x2b840d585410666 0x3ce2c687a70226 0xbcc1df81851365) (w 0x2b840d580f31346 0x3ce2c687a70226 0x3cc0d5c17310e1 0x3ce08987a70b1a))) (q (q (w 0x120c1dc89c50e49 0x282442981ad8da2 0xa2c47185370526 0x1a2c03983330c22) (w 0x239445887bd10ee 0xfc266811301e6 0x24ec44c40738f4e 0x130c19d827a81e7)) (q (w 0x24cc20589770efe 0x226430888cf1056 0x130c10681528227 0x18441498a0910a6) (w 0x223408980f282a7 0x1e9c2e8854110da 0x10bc1bf841881e7 0x1d1421b869500ee)))) (q (q (q (w 0x11241e285ff08ba 0x87e2c684e309ca 0x1214120842f0cc9 0x26a432883f30a46) (w 0x263418b804d043e 0x25044eb8a07138a 0x1b5c09581370266 0x2f8c30b86cf0da2)) (q (w 0x87e199828b0b1a 0x220c119c58d02e5 0x1d14388809e8483 0x7c434a836d096e) (w 0x289c026850709ee 0x281c4e28915131a 0x1b3c36886d30dae 0x91c5b9409f8c22))) (q (q (w 0x2f8c5ed820b046a 0xccc308809f08ce 0x16342668541104e 0x256404d84e4813f) (w 0x130c26086988137 0x4dc09981c501d6 0x26144d982931412 0xbcc1998611077e)) (q (w 0x3cc120809f0516 0x17443d38073012e 0x13ec45c4073807e 0x4dc0758a210986) (w 0x26cc50382931412 0x1b3c1458333077e 0x10244388a5f1212 0x3cc1208073105e))))) (q (q (q (q (w 0x4b40d640738f4e 0x238c14988531412 0x1a2c1998611077e 0x3cc03988e510ee) (w 0x1ce01f84cd0f4e 0x25c43678a930d31 0x26ac49986bf0986 0x226444a888d0866)) (q (w 0x27e039882b110e 0x220a079c7630401 0xccc0a941ad82e6 0x211c43f88d7043e) (w 0x18ca0a9c58d035a 0x2f6c1798631104e 0x12fc36787630f1a 0x8064d589330986))) (q (q (w 0x15043d381ad02a6 0x27c039803f0b1a 0x21541a481aa82a7 0x54e04f858d02a6) (w 0xcbc196826f05c5 0xa2c31486690357 0x45c3d388770d16 0x22c449986550d9e)) (q (w 0x54c470883b11ca 0x1ce2a08073013e 0x22243d388cf0ee9 0x15042e886230f2e) (w 0x22644158073007e 0x222449f409f911a 0x10cc42a83490132 0xfc446809f112a)))) (q (q (q (w 0x13438b409980e6 0x2b4c03b87370842 0x27e49883eb1266 0x1e9c0048327109e) (w 0x1cc01f86230f2e 0x1dc35241538132 0x24c4135826f00ea 0x354079421f8cd2)) (q (w 0x1a2c4bb40d58d9e 0x26419988550692 0xab4010409982a6 0x212c22483b707f6) (w 0x263454a863b06c2 0x183c30d89bb122a 0x26c436786d30dae 0x12dc199854117b6))) (q (q (w 0xfc311879715c6 0x201a010c8bb110e 0xbc38086d51456 0x22c2017c53103f6) (w 0x8603980990042 0x2154039c3ab0eb9 0x412079c3e70133 0xeac42a410581de)) (q (w 0xfc079802082a7 0x25607780948043 0x144c06381db0a29 0xf840fc88e71452) (w 0x2afc01787a514da 0x2032017c3490a62 0x31e5378465134a 0x76e34580ef16d9)))))) (q (q (q (q (q (w 0xb40b087a70102 0x7e60be81a90016 0x1fac03442418042 0xf414c83370fb2) (w 0xae298802b006a 0x31c10d839d13f9 0xd42988bbb0056 0xd3c0fb82c48057)) (q (w 0x203422486ed06f2 0x2664015802f0012 0x66c01f895902ce 0x8c457881a102c2) (w 0x8400581a902fa 0xe9a010c2410a62 0x14c401083e700e6 0x1afa010c03f0482))) (q (q (w 0x221c44688950866 0xbe444840a8057 0x239401ac0ef013d 0xdf201ec84f1106) (w 0x1cdc204803d1096 0x932034c9330d9e 0x1ce0a784e31396 0x27ca0fbc7170a41)) (q (w 0x226444188010516 0x8d404b810c8483 0x26bc10582eb044a 0x2394145866917b6) (w 0x174442788991106 0x24cc36787310812 0x24ea086c7a70042 0x44e446886d0226)))) (q (q (q (w 0x2b120d8c4350361 0x2f6c23380db104e 0x6c4126c61111c6 0x2b84499878d0d9e) (w 0x1cc4086811306fa 0x1b3c2e885410812 0x44e01087a71266 0x1b3c48e84350499)) (q (w 0xdf457089330f1a 0x1024398810d005e 0x24cc36781130f2e 0xbe01085d10f4e) (w 0x11b41cc80730e85 0x1e5c58084a9095a 0x90410f80dd01de 0x226444188fd10aa))) (q (q (w 0x19bc296884f1176 0x9bc38d410d8caa 0xac283893b0c52 0x221c446889510da) (w 0x24cc39b86cf1056 0xcb410182e28057 0x24ec314874f065e 0x211c43f88d703de)) (q (w 0x269c35d89330d9e 0x7be2a082010227 0x247c1af828b0355 0x7bc4178a5f10e2) (w 0x269c35d89330d9e 0x18a20f7c5410226 0x24ec14581ab8356 0x7bc41d88770d16))))) (q (q (q (q (w 0x1aec086802b0226 0x1e9c49989a70d9e 0x8401f8541005e 0x12fc290402b83f2) (w 0xbe02685070aaa 0x1e3c06e8abd0e85 0x208c0f2800705aa 0xc5a003c883011e)) (q (w 0xbbc352832f044a 0xb643cc81370036 0x1c3cb80a10d86 0xa2c33686bb0cde) (w 0x220c49589a70caa 0x213c44c88f90f4e 0x1e010852d007e 0x17ca086c1c7135d))) (q (q (w 0x251c02a82430c2a 0x233c49f893b0c52 0x20ac446821110da 0xedc31a41138a82) (w 0x12dc082861103e2 0x17442a0891d1096 0x24cc3bf8737134e 0x21da0f7c0370f2e)) (q (w 0xdc3cb81ef03b6 0x195436c87a70226 0x1e01585d1000e 0x112425a838f0945) (w 0x1084271872f0dde 0x1b0c16c801b0256 0x239444180ef0142 0x24ac38e866d109e)))) (q (q (q (w 0x2f8a089c9a70d76 0x1b3c1ed847b04e6 0x1ecc083891d1266 0x21fc10481bd05f6) (w 0x269c25b8105104e 0xa2c3cc41059266 0x44c08288770d16 0x269c35d87a700a2)) (q (w 0x1504003818f0f2e 0x1034010852d007e 0x2142003c1f90056 0x1b3c09683310f9e) (w 0x4ac403402b9266 0x1b3c1998bdb0f9e 0xf43cb40519266 0x2c0c003803f00a2))) (q (q (w 0x1e9c441889902fa 0x29ec3cb403d9176 0x195a028c0dd01de 0x1afc5c8865107fa) (w 0x416499878d0666 0x14c32b80db0ccd 0x12d4258810509f6 0x4ac17782eb0e5e)) (q (w 0x1ccc39b878d0e3a 0x3bc499892b15a6 0x44e0158882820b 0x1c4c25a838f04a1) (w 0x4cc210872f0dde 0x3bc36180150256 0x1c740b387970e86 0x200449580370cda))))))) (q (q (q (q (q (q (w 0xf4206808f0226 0x226447287a71106 0x15040be884f1606 0xf601f8007099a) (w 0x14ec0e781d10e01 0x25e2089c46b02ce 0xbc10186b507b2 0x90c4c686bb046a)) (q (w 0xb7c4d381b10676 0x20ac2e8893b123e 0x1dd20c7c86d110e 0x233c0c787971112) (w 0xf42a0882b110e 0x63e2e880070f4e 0x1c5417980610e65 0x76e075818a839f))) (q (q (w 0x209c17e84210de1 0xccc5ed84670d32 0x10bc07780e701da 0x1b3c204873107d6) (w 0x1e9c034891d1266 0x8401e8797096e 0x1c01f818f039e 0x3da034c7a7007a)) (q (w 0x1e9c034888d0d16 0x131c089831a80d3 0x10cc3c5821313d6 0xfc0be8887112a) (w 0x1e9c01e80070042 0x2540dd411380d2 0xfc08981cf0f2e 0x1a43d3803d000e)))) (q (q (q (w 0x10dc29380ac8227 0x1d6419681d30186 0x9bc07580e50f2e 0x2541aa897704d6) (w 0x1a2c4708669043e 0x223441d88b110ee 0xfc034811311be 0x1e9c01e80070042)) (q (w 0x165c293860880d3 0x89406d85b90c1e 0x17444bd8203046a 0x1b3c0d4883b034a) (w 0xd543ac89330f1a 0x3bc4ae82850506 0xb44d386bb1082 0x204005816102fa))) (q (q (w 0x1a6c00181ec8227 0x9bc0ad865f0e26 0x24ac38e835904d6 0x210408988e10666) (w 0x269c4ae86bb050a 0x204077883b0d16 0xb45558aa90352 0x1e9c034800b02c2)) (q (w 0xfc266854102fa 0x1cba001c0070042 0x1eca034cad30256 0x2b8421f885503fe) (w 0x2474077886d104e 0xdc3cb84b700d2 0x1e9c001803d007e 0x44e2328acc8103))))) (q (q (q (q (w 0x21dc01b80950f2d 0xc0408095911a 0x5b2040c03d0f4e 0xf6c3f7847b04e6) (w 0x2154414808b02ce 0x6f417d87b313ee 0x21fc4998209127e 0x204047886d104e)) (q (w 0x1e9c01b8797096e 0xf401f80070006 0x3bc25b80688103 0xc01b87970102) (w 0xc04a803f007a 0x266201ec03d0f4e 0x8c40d4816713ee 0xc047803d15e2))) (q (q (w 0xe0be803f000e 0x1e498805d15a5 0xf6a01ec8070f2d 0xbcc1b4403f8116) (w 0x264c466405d91ae 0x25609586708103 0x220a0b6c69310a9 0x1a4432f418f8f4e)) (q (w 0x19cc37183d68377 0x1e620180790a02 0x220a0dec0750311 0x9c416d41cf8692) (w 0x14d41a483a683db 0x7c609584bc83df 0xa2c49d82f30355 0x1b3c477883f10f6)))) (q (q (q (w 0x6ae4d386bb1266 0x21b44678a830be1 0x221c308802f0f4e 0x1cdc41588991122) (w 0x7fe00189330efe 0x2902100ca410c9d 0x119c327882705fa 0x238c026833317b6)) (q (w 0x10240d68ae10c22 0x1b3c2e881ff0f4e 0x1634499878d0e6e 0x193c17e870a835b) (w 0x2f6c57084670ca2 0x20ec47286110666 0x1e340d681ff911a 0x17442c689330d9e))) (q (q (w 0x217c09d8a24835b 0x5cc0e7420991b2 0x22641998209074e 0x130c32641cf8b1a) (w 0x13bc0a287a1097e 0x1c6a104c9330f1a 0x18a431b8af90ad6 0x21b446785af0986)) (q (w 0xf9c0f785a30816 0x224430882091116 0x1b3c2c685351056 0x17020f7c9330efe) (w 0xbf427d8247106e 0x119c545864f0a06 0x18441998ae117b6 0x846499878d0d9e)))))) (q (q (q (q (q (w 0xf9c2d185af02a1 0x14d40e781ef0422 0xc499878d0b1a 0x24cc367878d03fe) (w 0x5460d685d10b1a 0x23c0a580931059 0x130c31986368297 0x1d8c3bf878d097e)) (q (w 0x158c3088933129e 0x20ac44c88951122 0x63e0b9818e835b 0x18ca0e7c17310e9) (w 0xbcc4a788270986 0x1d8c3c684f711ae 0x24cc54589770356 0x63c3d386110666))) (q (q (w 0x5442c68003035a 0x214c1a48876831f 0x18442b1833310aa 0x223447288dd11c2) (w 0x5460018151031e 0x1afc2db843f0889 0x1a54017879f15f2 0x1acc35a86af0dd2)) (q (w 0x248c35f402f8d62 0xcf438d84bf0cc6 0x18a40ca840b0c6e 0xbc14882c705e6) (w 0x119c14f85fb016e 0x1dfc52887730eb2 0xd542e886d9131a 0x24ac5878933134e)))) (q (q (q (w 0x1f240d686550c22 0x20ac44c88931122 0x8942dc8596805f 0x197c0b18234831f) (w 0x220c1dd82eb026e 0x82c0c788550692 0x25dc336866f0eb2 0x14a432a835515c2)) (q (w 0x213c47988f91256 0x54401783330ba2 0xbf410041958006 0x25dc3c684fb05f6) (w 0xccc4998ae11516 0xa7c0aa41ab9086 0x36c3fd887b104e 0x13dc17982fb05fa))) (q (q (w 0x1dfc3c68a5109f6 0x269c54589770356 0x1e9c30883331266 0x54401785d1032a) (w 0x2b2434c41958006 0x6b615885b10357 0x23cc47c88fd148a 0x24cc3c68763109e)) (q (w 0x23d442180d083df 0x299c294829e81a3 0x91c068883911de 0x2a2c32784fb09ee) (w 0x82c0f7861108ce 0x29441998ae117b6 0x269c367877f0f1a 0xc01781951266))))) (q (q (q (q (w 0x11fc0aa402f82a2 0xa7c06d820b16fa 0x1d644bb86fb08ce 0x1b3c3bf878d14a2) (w 0xd541998ae1161e 0x23743088933134e 0x237c446883b11ca 0xc0a8802f0d6e)) (q (w 0x8941238596805f 0x16bc08f835a81a3 0x2bc14386f0823f 0x5b20a8cad30956) (w 0x11fc392415584ce 0x4ec096830f0df6 0x10cc17b83bc82db 0x7be0f38978832b))) (q (q (w 0x1b41bc84271175 0x3bc16c80310dda 0x133442a83491106 0x24ac33688f3109e) (w 0x138c40384490f2e 0x21dc077873283ff 0x276c10d42018d16 0x9bc13586a48423)) (q (w 0x842109c66900ea 0x90606e85d3159e 0x25da121c2bb10a9 0x1e9c126c8830f9e) (w 0x226419988d90276 0x2b04317867884d3 0x1e840a28209009a 0x1cdc0d182b506a6)))) (q (q (q (w 0xbcc49d89a70d76 0x20f4471888b1056 0x22442c689330d9e 0x24cc367883d11c6) (w 0x3e434b8b628413 0x1ed42a189d308de 0x5141ff843f0a5e 0x4bc09581a309de)) (q (w 0x8240af888b1056 0x5f441e893b11c6 0x222a104c9330d9e 0x25aa136c82b056a) (w 0x2b845ed867105fa 0x163403a826d0666 0x2b4c49986cf08ce 0xbc13482090312))) (q (q (w 0xc3d3892b0cda 0x9b4120840884db 0x824569818900da 0x24cc49586cf0cda) (w 0x9a401780030f4e 0x4e40f482948413 0x233c36188410f32 0xc448888b10da)) (q (w 0x39c3c94241805e 0x20f456984ab0ce2 0x2b845ed88e305fa 0x119c3d382410666) (w 0x269c367866d0d76 0x8243cb89331256 0xb42104c02f04d2 0x197a134cac1170e)))))))) (q (q (q (q (q (q (q (w 0x3ac2e3829503de 0x7be09c813504d2 0x2234013c4ef004d 0x119c314833d03de) (w 0x2244445886d119e 0x269c35d882b1132 0x1e9c00189330d9e 0x4ec47441ef805e)) (q (w 0x3d443a4269907a 0x2bc02180190806 0x19c40c487cf038e 0x9a41548ad30956) (w 0xccc5ed82af022a 0x24ac336849303de 0x82449986cf0e62 0x119c12040f58f4e))) (q (q (w 0x10a443a41ef9132 0x1e5c0f782690d86 0x1b3c33686bb01ea 0x1e9c499892b134e) (w 0xfdc024803881eb 0x50201cc7b1083e 0x1264ae89310166 0x4ac017880701e9)) (q (w 0x2cc5608b868283 0x25dc4ae86bb067a 0x5043cb80ef134e 0x224444c882b005e) (w 0x1e9c467886d0006 0xbc0308ad30167 0x1f4c3cb406181ea 0x1e9c43680b300c2)))) (q (q (q (w 0x40c07c874280c3 0xc7442e86db14f6 0x1c54061802b11c6 0x24cc367833312ee) (w 0x3d400181fe8167 0xebc24e40f9805e 0x138c1c484490d32 0x212c48e872f030a)) (q (w 0x238c41382011386 0x1b3c095813701f2 0x24ac38e866d0e6e 0xabc05987971266) (w 0x1e9c030833312ee 0x2ce001802f01ea 0x2b4c17d80af0f25 0x9343e784ab0ce2))) (q (q (w 0x2b844bb820b0166 0xbc3d380610666 0x186525821a805f 0x11ac00686db02b9) (w 0x2be0f886c2801b 0x2ce27783cb0ed1 0x133401887a70011 0x1d3407682a08013)) (q (w 0x19b41bd8385082a 0x24ac3a5871d0e06 0x109404587a481eb 0x2922045c2310a86) (w 0x3d4554808b0d6e 0x24ac3a58b47078a 0x2c0c00188450a6a 0x5840d4883b02fa))))) (q (q (q (q (w 0x2a3c0d1802f0016 0x22e01781a902fa 0x3d626c85330ca5 0x1d45d384bb1049) (w 0x136c07e818300ee 0x2e9207cc00b02c2 0x133c47b86ed0976 0x105427984f101f2)) (q (w 0x24ac3a5866d0e3a 0x3e60058161070a 0x88c07c80f50101 0x5f454783330ce2) (w 0x1d2c499878d1076 0x2060d488b11256 0x10c2f7852b1659 0x12540c6851d0e8a))) (q (q (w 0x3e624b84bb030e 0x2c0c040841b0461 0x5da081c17d108a 0x506492831f0c8e) (w 0x12ec07c8443139d 0x11fc22984f30282 0x2c0b084db09b2 0x1dfc3b181a9034a)) (q (w 0x24ac3a5866d1266 0x3e62b189a714a2 0x3d648d80f51555 0x12ec22189cf06e5) (w 0x3d427984f10282 0x19c411180f90096 0x40c47085630666 0x1e343a58081081a)))) (q (q (q (w 0x24cc49587630efe 0x22c0d2800b02c2 0x22340018845151e 0x68c41d817d1606) (w 0x10c2040c02f0352 0x22e00581610976 0x1b9c32d84830281 0x1dfc3b1808b085a)) (q (w 0x762045c5631266 0x3f425d84b307ee 0x5840458ba70f62 0x3d649587030016) (w 0x2c3c2fd829f02d9 0x1dfc30887f30d6e 0x1dcc52889330f1a 0x60407a8aa9134e))) (q (q (w 0x1334422883b02fe 0x5f40d2819d0352 0x2044147821a81f3 0x23c118847108ca) (w 0x4ac0db80f909c6 0x5fc0c080f51552 0x13344228b031076 0x2c0d2819d0352)) (q (w 0x7e401740f582fa 0x1d425d844c81f3 0x6345d38b150946 0x169c5554103870a) (w 0x60c07e83c50b22 0x193c20085af0206 0x58429a86110df6 0x19b4499878d0016)))))) (q (q (q (q (q (w 0x5f4422892b0e3a 0x13043f341038446 0x2c542518075016e 0x2de38e866d031a) (w 0xe442238593042d 0x12c26086f90e1a 0x39c3d880fd07ee 0x40c05b818301da)) (q (w 0x2c0b083850116 0x24ac381819d034a 0x5f442289a714a2 0x19c425581a91076) (w 0x8740c6404b8666 0x21443b80ef0512 0x3e40b38811002a 0x19c40258aa9011e))) (q (q (w 0x20ec07a83330956 0x5f44468b0315e2 0x13340d481a502c2 0x2c495866d0102) (w 0x942017c003005e 0xe438986ff136e 0x5fc0c081330842 0xe60058161070a)) (q (w 0xbc2bb8087154d 0x20616e89948097 0xb02042c27710a9 0x2bbc4b188b7108e) (w 0x8e400c8212810f 0x84a045c877043e 0x22c47040b780ee 0x223441d88b1119a)))) (q (q (q (w 0x3d6137835e8117 0x19bc443828b1359 0x2bbc04386550866 0xccc10a4087852e) (w 0x3e64b1889510fe 0x135a081c1451115 0x37439b84a91336 0x13bc0ab87970a46)) (q (w 0x6ea0a0c13b102e 0x9bc13580eb05d6 0x854334821f12ee 0xccc0a0883710ea) (w 0x50445741578206 0x21c07c810302ae 0x21e02587a70116 0x2c2a045c7a9110d))) (q (q (w 0x162c1d883b9169a 0x17c1ca41418dc6 0x3d20abcaef0116 0x1dc0ed40f585de) (w 0x55e0ab814482bb 0x222c46a8837043d 0x59c1e7826482cf 0x21d441b802f0c5a)) (q (w 0x55c457888b11aa 0x59e3d3804b010e 0x21dc04683cf04ad 0x223441d88cd11c2) (w 0x12c04387a702ce 0xb92025c02f0c5a 0x24c43cb841115ae 0x24ac38e81450e9a))))) (q (q (q (q (w 0x11ec00a879c810f 0x12b439584730752 0x3b40ee416785ca 0x3740c281670f2e) (w 0xa7415b8135010e 0x514336874b085e 0x224444384ef1256 0x145c5cc40879056)) (q (w 0x170c2c0860682cf 0x2bca0b6c5e90bd6 0x273c5c08bdb0ac2 0x21c44541778666) (w 0x5fe09d8026810f 0x644ff800f0089 0x73c04682390276 0x40a007c58d010e))) (q (q (w 0x17b443840458116 0x5bc25880e71586 0x1e5c22880ef168e 0x8e409d817f0032) (w 0x3c02281cf011a 0x24ac4d3874b0ee6 0x1e9c025802f02fa 0x9f40b6400f8b1a)) (q (w 0x221c0d887b50033 0x105402c812081cf 0x574073879701de 0x1c743a582e70262) (w 0x24cc49587370cda 0x20ac445888710da 0x17c0d887ba80b3 0x22f405d40198032)))) (q (q (q (w 0x6600c8797102e 0x3bc02fc0270f2d 0x22bc0af8871011a 0x5f41a780590032) (w 0x3c01787a70096 0x6640b8796801f 0x37445e82130b31 0x24ac10f80eb0e06)) (q (w 0x2bbc457887511aa 0x3c0228157106e 0x21c017400f8f4e 0x4ec129805e80b3) (w 0x17e495874b0cda 0x11245aa408780b2 0x1e5c22a81588177 0x1cb42ff860f0176))) (q (q (w 0xa2c29480ad01a2 0x22bc43a88d30cd2 0x16404388d1106e 0x1d644d387730d76) (w 0x77a02cc02f06aa 0x22f407787090aca 0x14a42418b7d01ba 0x1afc145821f01be)) (q (w 0x21d446a81cf127e 0x234441b8aef115e 0x1d6402c804500be 0x269c1aa8a510ee6) (w 0x1e9c025802f0c5a 0x116c5484059801e 0x128202fc4930f42 0x1e5c1c280ef0e2e))))))) (q (q (q (q (q (q (w 0x14260871100be 0x1404173813102ba 0xf3439b866d0e3a 0x21b444989331256) (w 0x17e4158891110e 0x6602f801902fe 0x16c0dd823b0021 0x1f3c17782eb1466)) (q (w 0x3245ed87db05d2 0x24cc36788370666 0x22bc495866d02ba 0x4600c888b10ea) (w 0x6441b826511a9 0x3c02c8011008a 0x1e9c025802f0c5a 0x171c18a8bda801f))) (q (q (w 0x23411c86cf00ea 0x68c43b89330caa 0x223441d88b1119a 0x138a007c7a7001e) (w 0xba44e040118646 0x10840fb401997b6 0x211c04f804d01da 0x13dc30c82728097)) (q (w 0x16e1b7807e80b3 0x26aa03fc14f1395 0x22c1c28031040e 0x24cc39b8891112a) (w 0x29441a3892b0e06 0x1245694087934e 0x2364de8aa68093 0x2ee44381b10f6a)))) (q (q (q (w 0x1e5c361812b0021 0x21b4495866d0176 0x47c4c040bb805e 0x9dc19982e90c1e) (w 0x5f41a789c10d72 0x6205dc0bb005e 0x13e200cc9330d9e 0x1edc260844d0856)) (q (w 0x12d415c86ed00ea 0x3bc16c86c302ba 0x221c4368219070a 0x1cdc0be882b1122) (w 0x24ac38e866d1266 0x4cc10284d481a3 0x3bc36180a10f32 0x1aec495866d0516))) (q (q (w 0x8f448740df934e 0xf440f386130452 0xa9c13c8595091e 0x17ac20385af0ac2) (w 0x9f40fa85e904fe 0x1ed444987c910aa 0x21b410d81b11776 0x2b6c29a8891110e)) (q (w 0x19f41538234823f 0x2b840c7820f04fe 0x3ec3d987fb149a 0x174443d882710fa) (w 0x8d2090c9a714a2 0x63c105813185d6 0x1f045708bdb0a52 0x24cc36787bf0f5a))))) (q (q (q (q (w 0x82c11e8130829f 0x10745708bdb135e 0x9f42f485af02e6 0x2eec090828b029e) (w 0x24cc36785d10436 0x47c0d888550a6a 0x17ea090c2b715b6 0x14a41458bdb16ba)) (q (w 0x48445a88b310e2 0x2b6c08f821b1776 0x1dcc49986cf056e 0x130208fc535134e) (w 0xae40768421037a 0xe14026809f0e2e 0xd1c06f887b0432 0x19b4499873702fa))) (q (q (w 0x269c528892b0e3a 0x1b40f2815481db 0xb640508ae1135e 0x34407688710516) (w 0x1aec3ac811f0f2e 0x24ac4d383550cda 0x1e9c007802f0176 0x1d8c124890e8177)) (q (w 0x1124355411f9266 0x157425380dd03ca 0x4862be839917a6 0x356138811b01a9) (w 0x56c34786dd1369 0x12940bc8911050e 0x62208dc26f025a 0x19b40ae82130842)))) (q (q (q (w 0x14f40e8412d9256 0x117c2548b250a0a 0x29342be821a8263 0x1a4c14041318262) (w 0x13940e8812b0106 0x31408d87ef00e6 0x129c133826b01ba 0x154c2a88901095a)) (q (w 0xfd41f08a4d0ac2 0x18b4098836f06ea 0x21b4199887f104e 0xa5c06a87b30a5a) (w 0x21b4438882710fe 0x29b2041c62d0a82 0xfc2062c9750d1a 0x138438c811100f6))) (q (q (w 0x1ee10d845f0952 0x27145ed8b5d0c9d 0x2f943b687650db2 0x16c41998a4d0ac2) (w 0x67c17f807b06ea 0x2d0458080c510fa 0x3543d988550106 0x21b4413887f052e)) (q (w 0x2ec007862d10e2 0x5f401787a70a82 0x2b4c06e892880f7 0x48404d812b0292) (w 0x133444a85d90fe2 0x1cca041c52d0a4e 0x129c06e85510c7e 0x17fc30784490952)))))) (q (q (q (q (q (w 0x269c3b9828b0bf6 0x20c44340d58a4e 0xee42b9408381aa 0x1d4c0628893139e) (w 0x215427b8b010282 0x22c02680f5077a 0x13343168a3d112a 0x1d8c39b86cf0a82)) (q (w 0x20c49587031266 0x1ec017800f0176 0x8f409987e28107 0x8543e182ef05d6) (w 0x19a41998bdb135e 0x19bc49986cf108e 0x24ac336815d0caa 0x5dc0b940c58516))) (q (q (w 0x10cc06ac9330d9e 0x72451788428223 0x444062411b838a 0x2ec03d8083018b) (w 0x9cc0bb4083805e 0x2b845ed84f705d6 0x20bc45b817300c6 0x24cc3678083110e)) (q (w 0x1ee01780bb00f6 0xa5c04f804d0695 0x21c443688270702 0x24ac38189330e6e) (w 0x12446d87168107 0x22c2ec804d023e 0x24cc39b882b112a 0x70c06f404981de)))) (q (q (q (w 0x269c35d80490142 0x100a045c0ef0232 0x4cc1998b970036 0x221c41788b70142) (w 0xb6436180410116 0x269c33686bb0106 0x150403d87971256 0x3c266802f0c5a)) (q (w 0x26a03dc0bb0f4e 0xa1c1d684ab0256 0x19443e83010992 0x1fbc13586c10e42) (w 0x13dc0a0820b02ee 0x17640318ae1009a 0x3ec43f82970666 0x21c443688270702))) (q (q (w 0x1cdc36784cd0c5a 0x24ac38189330ec6 0x48c38440658926 0x2b6c117409b8906) (w 0x3d41de809b075a 0x20ac51e8895009a 0x24cc39b86cf0c5a 0x19406280650926)) (q (w 0x31615881aa813f 0x18c57080f50359 0x20bc45b817301bf 0x19404f88b3110e) (w 0x19649987630d9e 0x4cc1998b970805 0x20bc45b801b0082 0x3b405082d90d86))))) (q (q (q (q (w 0x1943cb80d10106 0x24ac4d3866d0d76 0x3c01780bb00f6 0x2f8416b407b8f4e) (w 0x27e02d846b0496 0x138c0a480c10215 0x11ac2668a7b0dc2 0x34637081d08183)) (q (w 0x16c06587ff00e6 0x5d408d821280b7 0xac336815d00b6 0x16e298846b1256) (w 0x20bc45b82551169 0x14c404f80c100b6 0x3c31687150186 0x16e017807b0f4e))) (q (q (w 0x5f41a78277154d 0x1e5a039c02f0f4e 0x71408640838106 0x1dc024804b0426) (w 0x1cdc0778ad31262 0x236c02940499266 0x22dc3998ae100c6 0x1c740248887105e)) (q (w 0x1a4499892b0e6e 0x1e5c039808301de 0x1334316854100b6 0x12601787a7001e) (w 0x53438b81670151 0x209c43684cd009a 0x1cdc36787150f2e 0x24ac38189330f1a)))) (q (q (q (w 0x1c543cb83850062 0x133443d8871104e 0x8140e1817a8097 0x12b422f834080b7) (w 0x16c16a40698952 0x16e14587ab0266 0x86a039c32110f1 0x18843204077875a)) (q (w 0xa436a853e8107 0x27e19189528053 0xba429f838b024d 0x79416a82d30506) (w 0xf8410d8a290076 0x17fa01dc53107da 0x2a9418983c51406 0x4ac43d87fb146a))) (q (q (w 0xacc2b387e28153 0x17fc2fd81df0162 0x269c3b98a510632 0x2c606e86550cde) (w 0x291422c84fb0279 0x63c188848102b2 0x14a451a872d0bfe 0x1dcc35d878d0516)) (q (w 0x4dc1aa8759134e 0x2b2409d88370266 0x30649987630b62 0x14a411f82270161) (w 0x3ac10a828b161a 0x9c46840b195a6 0x3b60e483508197 0x42e005827502c1))))))))) (q (q (q (q (q (q (q (q (w 0x65444580870079 0x1cdc41588871356 0x24ac381866d1266 0x222a01ec12b112a) (w 0x3bc3cb80c300be 0x18202fc31d10da 0x18610d839301fe 0x2252043c4511521)) (q (w 0x3fe44587b50b7e 0x43657d87e50d7d 0x28aa088c46d089d 0x137c272844916e2) (w 0x46608886cd07da 0x29cc25a80890899 0x183c224863d0f2e 0x2b45be85fb0bfe))) (q (q (w 0xa2c4d583bd13d2 0x202c4078819103a 0x24ac4c687031006 0xd543ac89a70ee6) (w 0x4665cf8118823f 0x13fc19c8b5b0ca1 0x1e5a090c9330f1a 0x3740ef41238186)) (q (w 0x45c4f4828b0f56 0x269c3b98a510caa 0x27a450e8676824f 0x16aa09ec80b1032) (w 0x8b442a41418b5e 0x53613088548293 0x21520a7c26310a9 0x27c442a415584be)))) (q (q (q (w 0x57e257885482af 0x21520b3c94310a9 0x97442a416d941e 0x5d64ba885482df) (w 0x21520bccb0910a9 0x42442a40938126 0x5ee4b288548213 0x215203ec07d10a9)) (q (w 0xfc42a40e781ce 0x52e0a58854807f 0x42a0b0c00b02c1 0x160410d410b9006) (w 0x11741458bb282fb 0x78a0bfc541004a 0x74c0c780db143a 0x1d140bf85b112fe))) (q (q (w 0x15bc3c687730d2a 0x24cc4d3875b0ada 0x203c1e18aad0026 0x12dc40e88030a82) (w 0x14c2009c1611042 0x274206dc52714c6 0x42c4bb417f83ca 0x582085c80b0666)) (q (w 0x204c3f28a09048a 0xbc16141838666 0x12f450b8aca830b 0x205404781850fd2) (w 0xff43324185805e 0x2e44123861b0ad2 0xd64281880500aa 0xafc0b084b70666))))) (q (q (q (q (w 0x16340c288130fca 0x232440c8821102a 0x179a02ac02f1016 0x12040ea851b133a) (w 0x12dc47b8561128e 0x1c740b08267147e 0x24ac4bb83590efe 0x207402a880f1266)) (q (w 0x206446483330216 0xb1c40588151042 0x6d202ac001005e 0x4d422886ed003a) (w 0x12f400b888b096a 0xb64077812b0082 0x202c44688950d86 0x256c49987371056))) (q (q (w 0xb1c092840d0caa 0x42e000880a802f 0x40c108847b04e5 0x1ed40a5815f020e) (w 0x2b941ef87f10676 0x1b3c4158a9d123e 0x10e403c41359266 0x12f4081888b0882)) (q (w 0x24c4569812b0082 0x20ac2c682cd03d2 0x278a03cc40d1122 0x11242a685fd0ac2) (w 0x37425684a906f2 0x294432a811705aa 0x11ec3844185934e 0x10e40af82110f42)))) (q (q (q (w 0x40c07f888b087a 0x2b4c036812b097a 0x1e40c282cb1262 0x124c09a82e905e2) (w 0x18b4405807b002e 0x154495898d111a 0x8cc00088951122 0x2e441118140802f)) (q (w 0x20543f289af1522 0x2a3c228864b0276 0x216a03cc28b02c2 0x4ac2d2894d04b2) (w 0xccc4d782150446 0x5c29a802d0516 0x1b140b540178002 0x24c19f87f10256))) (q (q (w 0xf9c415814b049e 0x4d40578124826b 0x19b400b82c7026b 0xf141bb41419256) (w 0x121c212836b0cba 0x1e84277843d0872 0x3fc4458107028a 0x20ac00b862d0282)) (q (w 0x1e34495898d0e96 0x15449986cf01ea 0x188c0924141912a 0x50401e80450d86) (w 0x2234405892b0cda 0x153201ec017058e 0x100c2ea8141803a 0x258c4938b970b3e)))))) (q (q (q (q (q (w 0x294449887cf0082 0xbac1998ae1134e 0x52e49986cf17b6 0x5ae40e81b91029) (w 0xb2416582890296 0x82c17589df038e 0x1fcc1998ae117b6 0x5c316858d081a)) (q (w 0x19bc49986cf007a 0x22ca0a5c0550caa 0x87c20185d50282 0x269c52888690b3e) (w 0x4dc49882eb15c2 0x24cc3678bdb0f9e 0x3b441a41418666 0x23bc45b815d000e))) (q (q (w 0x256c3e781370282 0xb240e389a714a2 0xbac4ef82890596 0x2b8410586550cde) (w 0xccc49986cf17b6 0x188c0298124800f 0x207440a815b00c6 0x277c0e382cb000e)) (q (w 0x2b845ed820b05d6 0x1b3c2c682c70666 0x195433789330e6e 0x2052003c92b0e3a) (w 0x52c003800f021a 0xf400b80550c5a 0x41c02740078002 0x218a01ec0010462)))) (q (q (q (w 0x183c5348a810212 0x14e51981a90a06 0x7a400e80d30a9d 0x19c414480430806) (w 0x3bc0d189ad1392 0x1954337883b102a 0x14c19989a714a2 0x68454780970666)) (q (w 0x2bc4422802d0462 0xf4206816100aa 0xf60008017000e 0x12d45c885bd0b75) (w 0x2bec152850d0a32 0x5841c281a90826 0x14e269862a8087 0x16f432d895500ed))) (q (q (w 0x183c310864f0ca2 0x7a401c4077899a 0x182c14184ab05aa 0x1bb4224847d00ee) (w 0x238440a80ef0f0a 0x163426683330086 0x45c499878d0e6e 0x24ac38e87030caa)) (q (w 0x21141c28af102ca 0x269c5288aa9068e 0x279c32b403982c2 0xf1c2d784b50b52) (w 0x2e441e182a5078a 0x27ec57d85030e4e 0x1cdc0b081a90826 0x1c0c32a866f1266))))) (q (q (q (q (w 0x132a021c3331256 0x13042a487230aca 0x2c54067844b00ea 0x10543c286ed1392) (w 0x205407781a3135a 0xe4547804311c2 0x2aa408a8385068e 0x18b4422802d0342)) (q (w 0x256c0038161002e 0x1d2c38e86550cde 0x1544d38a511256 0x5c2003c001007a) (w 0x6fc0358641057a 0x106c31380d90d8e 0x299410d8407105a 0x4bc297864902ce))) (q (q (w 0x222c3af80270256 0x14d440587f305ba 0x5e0038055111a 0x12c4548813911f5) (w 0x5c09284510d86 0x222c08187a1076a 0xb1c446880b0fe6 0x19544ad840d0b1a)) (q (w 0x2e6200bc0010466 0x24cc3c686cf09de 0x19544ad81348073 0x243a01ec80b058e) (w 0xdac2e0833d048e 0x1e8424383b50876 0xf444584ef028a 0x163420d87b5117e)))) (q (q (q (w 0x1e3436785d10c5a 0x1c02a882b1266 0xf600b888d0002 0x99c17480830a95) (w 0x1b3c021cae117b6 0x15400381011266 0x18200bc03d002e 0x5bc2f4403d8dfa)) (q (w 0x1e22030c5c307ba 0x17145af406b856e 0x73418184a880eb 0xf9c049845f0b5a) (w 0x16bc54f4077811e 0x24e2d685a5078a 0x1f5425c80e3014d 0x29e44682c7024a))) (q (q (w 0x1e240aa83710a95 0x1912067c101009e 0x265a069c08302fa 0x28cc069830b00ea) (w 0x151403680b280eb 0x38e000823081b3 0x21c44541018836 0x40400b4087911a)) (q (w 0x2ec4054017800e 0x5c11980bb911a 0x6045294101800e 0xf145c880fd082e) (w 0x88c2d285ad0b5e 0x1c0c19989af042a 0x2aa41c2828b1256 0x4040b08845005a))))))) (q (q (q (q (q (q (w 0x4060008535002e 0x202c07380090249 0x20ac4468891110e 0x29f406940098002) (w 0x2f6c56982e90256 0x1b3c00b880f00a2 0x14602a80071266 0x30c00680cd01a1)) (q (w 0x10e5dd8042801b 0x277c40c876f15d9 0x2f6c17782eb006a 0x10c293833315c2) (w 0x16340068125068e 0x195433789330d9e 0x2402889a714a2 0x1c00082c7002e))) (q (q (w 0x284a01ac10100aa 0x4cc34880ed0592 0x1f3c0ae89df026e 0x1f343e582ef05d6) (w 0x3241998bdb0fbe 0x18b42c6803515c2 0x256c49986cf0ba2 0x269c52886550cde)) (q (w 0xb1c00b800900a2 0x40402a80070002 0x4941658030806b 0xbbc175800d13be) (w 0x3241998bdb0fba 0x20ec46e88150cd2 0x13340048051006a 0x416380170b1a)))) (q (q (q (w 0x24cc36780070202 0x2602a86550cde 0x202c40a80391025 0x400b8009001e) (w 0x1433f400980aa 0x1f0c07480f1027e 0x1954337895d0956 0x2440b38862800b)) (q (w 0x17144ee400d8002 0x15845eb85e501a6 0x1f400685270a92 0x364de80010352) (w 0x35c310827f0fb1 0x294416380531466 0x269c528800d134e 0x8c40d08aa9070a))) (q (q (w 0x40048161108a 0x5c02a80070202 0x205425b81b2800f 0x70c17140099042) (w 0x1d3c197832d0406 0x195408b897715ca 0x28740c1400d8516 0x281c08c40179042)) (q (w 0x238c2c386cf017e 0xb1c41088a9002e 0x161a00bc8150516 0x5c0924031896e) (w 0xb1c41088a90062 0x12dc5444017902a 0x22a440a801702c2 0x8440582c71042))))) (q (q (q (q (w 0x64200bc001000e 0x5c00380210002 0x269c3b98198802f 0x223404588868043) (w 0x18b400385411016 0x16340b98031802e 0x29b405c8aa0806b 0xd40928ad500d2)) (q (w 0x5d43f984cd058e 0x1622021c0070436 0x2c11881a116f2 0x86c31380430336) (w 0x1b942c1855f1452 0x15fc0008ad9029a 0x10e00380170fe6 0x443468a2b0395))) (q (q (w 0x27c2ac873d0066 0x5c0218577032e 0x2b540e64011800e 0x2b4427285471456) (w 0x1c00883e10f46 0x2c340c985fe8023 0xce4d387730516 0x10e446807b1015)) (q (w 0x4405802d015d 0xf9c2d482230066 0xc2028c65512b6 0x16840194031805a) (w 0x1902019c5270446 0x17ec307816913ba 0xc401a828b0342 0x149c26680510002)))) (q (q (q (w 0x4409881250b9e 0x269c3b982c7000e 0xb40214031802e 0x1462ce83e8806b) (w 0x1c00b82d70061 0x1c00b803100a2 0xf8404c40318022 0x1fc2028c0070062)) (q (w 0x221c02185d91752 0x2c0198895111a 0x442d4805115a2 0x10a019c03107c2) (w 0x17fc14580518002 0x2c6422489a70ee6 0xcc2028be10016 0xc40088527000e))) (q (q (w 0x5c01883e107d2 0x403c4011800e 0x36c0008a8e8063 0x1dcc00382330062) (w 0x15442114031934e 0x223c010860f0c86 0x168c2d487d50a4e 0x21c22883c50746)) (q (w 0x1c74018888d1116 0x4942e780111256 0xb1c00b8007006e 0xb6000802c8043) (w 0xc611980451119 0xd2019c0210022 0x36c54740458002 0x1dcc000816100f2)))))) (q (q (q (q (q (w 0x44029c007134e 0x860108033008a 0x14240c580710935 0x40e9880b0442) (w 0x1b644ad835d067a 0x9c43a082eb05de 0x13bc07f844103da 0x2254446888b0f6a)) (q (w 0x57c11980071056 0x57c07180110042 0x14c02240218042 0x4401080310067) (w 0x27040b483088043 0x8401b8011014e 0x38c1198007002e 0x5c0108007011a))) (q (q (w 0x2145534011806a 0x8cc00080108063 0x15dc3028a4c8023 0x8400880010342) (w 0x1a008c017000e 0x8c405402181e6 0xb1c4458001006e 0x8420680070a82)) (q (w 0xec458540218466 0x142029c6f90aaa 0x75a010c0210466 0xf9c04781531422) (w 0x225a028c011000e 0x1402382eb05de 0x200c19989af0956 0x13340b0858d0002)))) (q (q (q (w 0x15614581a9035e 0x2843cc82051189 0x411588150d46 0x20ec14581610b1a) (w 0x19542558047022e 0xa2c02a8333135e 0x84008823b008a 0x20cc2bc404580a2)) (q (w 0x79404985270aa6 0x11440838333163a 0x2a3c118817b0fca 0x40d4814902c2) (w 0x68c0bf8b1c808f 0x5ec40a810701de 0xb40a481610462 0xa2c02383330002))) (q (q (w 0x4400b8007005a 0x82008c0450042 0x4600880450066 0x2f40f581570435) (w 0x2994536802903f6 0x7f43f9816d0e72 0x4400b80218a62 0x1244464029800e)) (q (w 0x238405b88b08067 0x124022c9311076 0x940148033079e 0x400380110b1a) (w 0x139411180948053 0x66c063803b072e 0x45c16380070022 0xe92019c0290caa))))) (q (q (q (q (w 0x19bc0198a8f0346 0xf3c0d483330caa 0x163401282310342 0x4400580210a62) (w 0xa40168007002e 0x5c00880810002 0x158c0934007800e 0x2324004881d024a)) (q (w 0xbc41088191016 0x206a004c007058e 0x240038815023e 0x23c346882c8017) (w 0x37c3b040118a5e 0x266437a87350382 0x5e49987630d9e 0x2e443ef80c50fb9))) (q (q (w 0x3d42d880c915c2 0x24cc3b186cf02e6 0x5c1a681110236 0x23c003852f0022) (w 0x5e417582288023 0x2dfc2ca82230b6a 0x4ac02084e5078a 0x3d407782d90d86)) (q (w 0x1f2444988951016 0x19544ad89330d9e 0x49400383550eb2 0x28da012c2c70022) (w 0x1a9402d83c5044a 0x1b409b801b084a 0x3bc16c86c30142 0x1d6432a811712b6)))) (q (q (q (w 0xa6163812506aa 0x18640c78ac90689 0x27a4087893500c6 0xa4019c819102a) (w 0xd3408d817301ea 0x24cc3b186cf002e 0xa2c04783550eb2 0x1a94294818e802f)) (q (w 0xb64361813700b6 0x195408b895b01de 0xcc01dc3550eb2 0x1d8c367811b01ea) (w 0xa2c1aa87591266 0xc3401d403382e6 0x211c40e8ae1135e 0x24cc36781730066))) (q (q (w 0xce1458655022e 0x940198015002d 0x1c1638011024a 0xf2423f8b428023) (w 0x29dc5c8812d0bfe 0x1e1c47088b10d6e 0xb1c032802b1076 0xa2c26683550eb2)) (q (w 0x5600389a70ee6 0x3d402685650135 0x203c39480631356 0x206440a881d1006) (w 0x1cdc3678493002a 0x2431689330ec6 0x11200ac007006a 0x35200bc07b01de)))))))) (q (w 0x5c40a881d15f6 0xd40b98015024a 0x2600482c70022 0x3fc55281070795) (w 0x1f244498895111a 0xd543ac89330e6e 0x2c2008c009000e 0x56003811b0182))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,159),(1,136354945515551),(2,14955579670786459701862723332285382684),(3,15772106807),(4,594280740172122033813736316960),(5,4868347819561014787254583090741278),(6,4243210536554540228640),(7,981897980946939935),(8,4868347819863246242158240585932832),(9,41210936219627832120083615510249611294),(10,2431073900382273588416477225630125055161925663),(12,1121528813869031456),(15,15704342561),(16,9187559541826045730930),(17,36225803781362843976263949142540419103),(19,7932536850888888934426),(20,35561047630793005474230271170484371487),(22,12482723873),(23,16644522015),(24,16712081639),(26,927843788423847994),(27,15503909071),(28,1121449639636590624),(30,9187446936440386568306),(31,1040451924674601105),(33,7600896314768162766880),(36,8523323605838142373919),(37,338959457200491316658534233359505028284447),(39,129207314800782),(41,8276050094275979201581603682377804),(43,4243016879569996300310),(44,289712729979493965870108385314),(45,51509917566327511716459643920892116998),(46,74962256307206969016918071),(47,318542514921514165190253972799999411740695),(48,132506923425997),(49,508960090381312032),(53,616566986015756821276210618483),(57,571990866776021933899389329430),(58,616566986015702775331231572082),(59,8670987648570228383951),(61,7600896291127454597151),(63,120410281844875),(65,136903493353586),(68,517972787932028935),(71,14698537099),(73,71032730596343301026758716),(78,86442144147048117584379915),(80,93695994163116321102151711),(81,517972787932479526),(84,4126130629480051173269579588554501032159658011),(86,13355924648407215857675),(89,512550096709821963447423983638),(93,72845381528096175938813984),(97,8338914727845095194738),(100,32439284269081),(101,569518312461003295929179299866),(103,616566986015756821276210618554),(108,512541634229084661043201040406),(112,963870386419859479),(121,129208120205519),(122,1441214006856851488),(123,3959881760),(124,72543592795063481814351903),(125,102266795655222),(126,463918595677175822),(130,298107294155138511036368337791148032786463),(131,13892722831),(133,12482723870),(137,94909679837261784509022267),(139,3547447),(141,15704399907),(142,1121520566727778418),(144,1121497468795052061),(145,8338914711901907599446),(146,14362787926),(148,284754017687187867269845041178),(158,7505105642341250392962945882972190),(161,6715263423302984974367),(163,442401),(167,1400975),(168,2332742041724413360315576598388762),(172,421969577030705656456758333513648002187274),(173,1842034373491564578),(176,704545),(177,7890565455356656166736593024065546),(181,8855419026964729823262),(185,517972235223752736),(187,96723252556684628467343392),(197,1288047087694561294),(199,1630361895557357613),(208,10604445729),(211,131951999451169),(219,1035948325181448397),(233,1819482839713120290),(234,337590351127395392591666076479480075509815),(240,1121528812594921645),(249,297137347494792792734781767714),(263,1612345298024603689),(266,517946946456313882),(269,14228750536),(271,279798327340396848424480399382),(280,10604380193),(282,33851841631293856366739472),(283,1625818158386462726),(289,16175169681),(298,36271980955053266743607328),(301,72544182793598880442703904),(316,517973337956999210),(319,1121528812594897041),(333,19109721485375612037220243545558081558),(337,8043492047008077144094),(340,55010072661427373574668305),(341,282267860447734166629275320337),(347,136905372541043),(351,9150404802557497311262),(364,10551929453568162258958),(366,16712081577),(378,594281947880438504288783089696),(387,2434171436923296900327142016319522),(398,15705358563),(402,1121528814071611596),(410,297139765530764353641893986338),(419,1612415116274950179),(426,416),(436,9150639005135377670199),(451,11806753963569981030430),(454,118211392749703),(480,4464621029226963460152),(490,12175256455500821782538),(508,8670902071378999722038),(513,23575307942155871548686342),(515,837768498281513018),(521,1080950779504500769),(525,16174932113),(539,1823976541990764550),(560,136189121980540461583488442378),(562,120410819158130),(568,120410684416114),(580,36271980955053266810716192),(589,14942272545964605792262),(634,16174686381),(662,15705333875),(666,15436898419),(685,1819518574713471015),(698,891425031574052344718489354278),(719,297140067983800864764466700322),(739,14351814606019314769930),(742,130307833036972),(774,6368825186185023938097789209231366),(784,136905641074802),(810,432),(815,1747425245675192354),(816,282267860300142206238763270162),(823,3547451),(832,3318043),(846,1490720066915074082),(852,108211921663782136115421222),(865,10551929453568162258970),(886,47834259308566),(897,3514703),(906,986406528108871734),(909,3579087224651511037986),(916,911196413097220814963944988702),(924,127008761307271),(940,3416427),(953,3449203),(963,131957099700320),(971,14362820694),(972,11437373169657520209951),(979,183),(993,1414163272303001611),(996,8634112156672665083962),(999,18136064266755552825303066),(1000,70726329902555008782991400),(1017,15772377295),(1019,111829881547431942942285874),(1021,8634112154473641828406),(1032,711649014735487009),(1039,284755528844340787814806577166),(1044,819735405792378934),(1046,837749804301860922),(1052,544998784414605372),(1054,8043618185727237677083),(1058,126454441230369),(1068,187),(1099,3910943954999190028298),(1119,1441182120080048145),(1124,1116992773749678110),(1165,62129588371516),(1171,8486484160886587252763),(1173,428),(1177,413),(1179,1098995421160906905),(1182,53332488683552),(1183,53332220182560),(1187,66528238829624),(1189,1067448230181216398),(1197,3547423),(1198,30790016974870),(1200,224854221848610),(1201,8855419042361449373723),(1211,4026990624),(1213,175925820325936),(1214,62129588273200),(1235,420),(1238,1414180314733232159),(1239,3959832618),(1246,16174686353),(1255,62129588469840),(1268,8633787858466026315806),(1290,1657386792460754961),(1305,136901345615986),(1311,13872496536165609562167),(1319,63779258589276),(1320,3449191),(1325,1080992567254687822),(1329,111829881506892948957519927),(1330,129207784562827),(1335,120410818691186),(1336,1053962166686457949),(1351,119857371365409),(1364,113260301500449),(1365,128653464518689),(1368,16174678121),(1392,3959816224),(1394,3758489632),(1400,10604478497),(1409,136350046027809),(1433,12214255646),(1453,16711614581),(1468,792721505616273543),(1472,63779258589244),(1476,12987016787981637378080),(1480,7248511035),(1483,62126433763345),(1517,175925820325920),(1520,130306826453197),(1521,175925820260384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5600a89270195 0xa200bc9ad1199 0x46c07a8017002a 0x1b3c163817301f2) (w 0x1c32a866f1266 0x5ac008828b0012 0x2a008c0090022 0x260048011001e)) (q (w 0x70c0ac813700ad 0x195408b80ef0142 0x12005c28b02c2 0x200c199833506ae) (w 0x63c30c800b103a 0x298c1aa87590c22 0x14a42ff84550bf6 0x58414589a70ee6))) (q (q (w 0x21140168af102ca 0x2600380091556 0x22008c26b03e5 0x6c02d40098002) (w 0x3bc16c86c3026e 0xdc02140158142 0x446440178012 0x150400682c70006)) (q (w 0x293c38d8b808007 0x7416a86ed0bea 0x20b405584030036 0x10444584b5011e) (w 0xb64361829b00e6 0x1ce400b812501de 0x223401a8a15081a 0x1d8c2a0852d058e)))) (q (q (q (w 0x20ac32a811712b6 0x1b3c44a80f51126 0x2440580071266 0x9ac3e18460802f) (w 0x22c419a8333043e 0x24024883b11c2 0x6e14586550cde 0x2b8439480111711)) (q (w 0x2054401881d101e 0x1cdc00485410036 0xbcc00389330ec6 0x193a008c2ef05d6) (w 0xccc2d8801b96b6 0xdc0928015103a 0x24cc3c682c70022 0x5cc32a811712b6))) (q (q (w 0xc2a0800d05d2 0xe0008009002e 0x7c0d3883906d1 0xc0168333000e) (w 0x1426682a28013 0x186419a83570f32 0x195408b81611702 0x7141998af102ca)) (q (w 0x18b40d3828b135e 0xb4003801f0012 0x42a001c0010006 0x121430f4009805e) (w 0x273a006ca4f127a 0x1c6c21e893f0772 0xcec4b0877b001a 0x2234004862d0912))))) (q (q (q (q (w 0x24cc36780f51056 0x1c44988950006 0x440e4009805a 0x2c0c46483c0801b) (w 0x20740b088151032 0x1b3c02e8bda8023 0x1c00482c71266 0xb1c0008010802b)) (q (w 0xfa008c02f002a 0xa8c11883330226 0x183c00086550cde 0x7c0b084b70c72) (w 0xb1c02e89330efe 0xbc00a801106d2 0x5e00380030012 0x69a00ec0011029))) (q (q (w 0x5400e80170002 0x4c40a4017805e 0x2400880170002 0x24da008c015005e) (w 0x4e01f862108ca 0x23b40f483830a99 0x225c30687d10baa 0x9ac2cf825509ee)) (q (w 0x1954337811b00c6 0xccc57089a714a2 0x1b3c5ed82ef05d6 0x41409140159266) (w 0x5442388f512c6 0xccc5ed87cf026e 0x18b40048003058e 0x24cc367831d0022)))) (q (q (q (w 0xb243544017800e 0x1f0c2ea874711da 0x542cf815b04aa 0x294432a866f0236) (w 0xbac1998ae1134e 0x3449986cf17b6 0xc00480110c5a 0x296a00ac017000e)) (q (w 0x1f0449f801300a6 0x175c53887fd0fc2 0x13fc27b84ef09f6 0x2e5c2cf815b04aa) (w 0x2b84316811b00c6 0x4e199892b0e06 0xc3e7810512c5 0xccc4bb80110c5a))) (q (q (w 0x1c47a88470012 0xb1c01b8125001a 0xccc4bb82eb0026 0x3240018011002a) (w 0x3200bc0070012 0xbac00980170092 0x1c00180c912ee 0x2419980150022)) (q (w 0x1c004800304b6 0x12006c0110c5a 0x25f41ab859f050a 0x16c448d851b09de) (w 0xccc0d781a90236 0x4209401382c2 0x72009c01f0026 0xc1c17582850f32)))))) (q (q (q (q (q (w 0x4c41d88e10f0e 0x58400f8655022e 0x1c008862d001a 0x4fa001c0090006) (w 0x409e4009816a 0x1c4d38773005e 0x256c037809c801b 0xa344ae40118caa)) (q (w 0x15d40f484370b8e 0x25840e9865f0eae 0x1b3c1ad833b067a 0x4e4d38a511266) (w 0x1dcc00acb5b0bf5 0x22411b4017934e 0xb2c164818b0aea 0x4c1748017051a))) (q (q (w 0x106c3da88bf0022 0x1b3c2e8880b0176 0x294432a895b1266 0xc006862d134e) (w 0x1c3e488931056 0x17fa009c0011122 0x27a401c81210012 0x1a040b188151032)) (q (w 0x8f40e9865f046a 0x26bc10a87c3038a 0xbac177833315c2 0x256c2e880f705d2) (w 0x1dcc14586550cde 0xc0098001134e 0xb4004c00d000e 0x156c340813e801b)))) (q (q (q (w 0x2c00280a3042a 0xd1c05683850666 0x17ec2ff8aa908aa 0x1fdc0b2841b031e) (w 0x211457882310a52 0x7c0b080030002 0x269c3b98a510012 0xa2c00383550eb2)) (q (w 0x126c0134005801a 0x80c06181d31116 0x1e6416780eb024a 0x45c18e82c712ba) (w 0x2b94002882b0caa 0x1b3c1ad833d0676 0x1982004c0071266 0x1b3c45f82ab01ca))) (q (q (w 0x17c169400b9266 0x1ed411a841b03ce 0xcec19e80090016 0x1744163835b15ca) (w 0x45c49986cf000a 0x224441580070caa 0x13d40f040098006 0x2c51984068017)) (q (w 0xbc43ea808305ba 0x14446800905d2 0x26085802f0006 0x2e163802f057d) (w 0x1e342f485af0035 0x99c00182e91266 0x1b3c5ed833315c2 0x2400580091266))))) (q (q (q (q (w 0x6dc19240098002 0x4e0168008801b 0x7542dc851b1721 0x251c30e861b046a) (w 0x12dc4bd8aa9041a 0x200c20d8097147e 0x211440a8b031192 0x1b3c2e882c70462)) (q (w 0x7c0b089330efe 0x2400380030002 0x2042009c013005e 0x17345f0807f08e2) (w 0x474121827f16f2 0x26f40d08af10336 0x19c2e640178462 0x17a4036894b014a))) (q (q (w 0x5c54783cd01fa 0x211420d89bd1552 0x66c18e8af10462 0xc000801f02c2) (w 0x4c0048007000a 0xbc005880a800b 0x2ac451f40078002 0x99c0b089330efe)) (q (w 0x23244108387102a 0x24cc367802f058e 0x1e00080070006 0x1400380310005) (w 0xc3d388088007 0x18a002c001005e 0x21fc43b887509de 0x1fcc003c00310da)))) (q (q (q (w 0x83c0a840098f4e 0x1c07d83330152 0x21f443f88271012 0xc436887b0ff6) (w 0x1d644d3877314a2 0x1e9c000800906aa 0xbd402780068013 0xc00480050c5a)) (q (w 0x1c0838142800f 0xc436887f1012 0x2e02003c0010f4e 0x2b84031817700b2) (w 0x21f449986cf0666 0x21dc43f882701e6 0x2401188748013 0xc4368809006e))) (q (q (w 0x1c2a08005081a 0xbd2004c0010f4e 0x1c00480210c5a 0x163d38003000a) (w 0x12003c003028d 0x20a2002c003028e 0x3741c684a908c6 0x2603b88750166)) (q (w 0x13bc09482230125 0x1ac43a883d08a2 0x21b419980090f2e 0xadc10d853514ca) (w 0x1401780610006 0x207c1fc85ac8013 0x14d4004806d029e 0x21dc43688090666))))))) (q (q (q (w 0x38406c40098006 0xf4067887500ea 0x18443688770012 0xc0028809005e) (w 0x6400240098002 0x26004800310da 0x24005c02f1665 0xa1c34e40098006)) (q (w 0x166c18b85b707aa 0x52009c18f04f2 0x82c09d80130626 0x2f8c19982a905d2) (w 0x3ec33787730eb2 0x269c1aa80110d9e 0x21b43fd89330caa 0xc43d887d104e))) (q (q (w 0x1c540064011805e 0xaa4095883d14de 0xbc20d87b30022 0x21f44368005081a) (w 0xc59980090006 0x1400c800a8013 0x1e9c004800310da 0x21da002c003028e)) (q (w 0x14001880900f6 0x12402540098f4e 0x202443b802f001e 0x243d380050006) (w 0x42c80070002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h32 h50 h55 h59 h61 h62 h95 h96 h97 h104 h108 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R (R (R (R (R Z2482 u104 104) u108 108) u110 110) u111 111) u128 128)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3959,(R u1 Z8 1),(R u1 Z8 1)⟩,Z970,(R u34 Z1922 34),Z2946⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,Z1227,(R u34 Z2125 34),Z3447⟩,⟨Z546,Z1418,Z2351,Z3684⟩,⟨Z726,Z1754,Z2690,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,Z1997,Z2994⟩,⟨⟨(R Z401 u104 104),(R Z4085 u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1280,(R Z2195 u59 59),Z3505⟩,⟨(R Z613 u108 108),Z1478,(R Z2458 u64 64),Z3726⟩,⟨(R u32 Z783 32),Z1790,Z2745,Z3884⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4006,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),Z2031,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4117,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),Z2236,Z3582⟩,⟨Z643,(R (R Z1548 u96 96) u126 126),Z2594,Z3764⟩,⟨Z830,(R u98 Z1841 98),(R Z2776 u50 50),Z3913⟩⟩,⟨⟨⟨Z275,(R Z4027 u23 23),Z275,Z275⟩,(R u95 Z1166 95),Z2093,Z3324⟩,⟨⟨Z519,(R Z4137 u112 112),Z519,Z519⟩,Z1375,(R (R Z2324 u110 110) u111 111),Z3635⟩,⟨Z668,(R u34 (R u1 Z1663 1) 34),Z2647,Z3823⟩,⟨(R u82 Z912 82),Z1886,(R (R Z2884 u55 55) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z335,Z4054,Z335,Z335⟩,Z1247,(R u34 Z2134 34),Z3463⟩,⟨Z554,Z1436,(R u63 Z2392 63),Z3691⟩,⟨(R Z748 u31 31),Z1765,Z2697,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1044 u23 23),(R (R Z2010 u111 111) u119 119),(R Z3016 u126 126)⟩,⟨⟨(R Z405 u104 104),Z4097,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u18 Z1290 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3525⟩,⟨(R Z617 u108 108),Z1490,Z2499,Z3737⟩,⟨(R u32 Z787 32),(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4010,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),Z2064,(R u62 Z3195 62)⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1343,Z2247,Z3595⟩,⟨Z650,(R u127 (R u95 Z1597 95) 127),(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨(R u18 (R u1 Z840 1) 18),Z1855,Z2795,Z3918⟩⟩,⟨⟨⟨Z293,(R Z4031 u23 23),Z293,Z293⟩,(R u32 Z1196 32),Z2100,Z3333⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3642⟩,⟨Z685,(R u34 Z1719 34),Z2655,Z3830⟩,⟨Z937,Z1893,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),Z1962,(R u62 Z2966 62)⟩,⟨⟨Z344,Z4059,Z344,Z344⟩,Z1256,(R (R Z2166 u108 108) u110 110),Z3489⟩,⟨Z559,Z1455,(R u63 Z2399 63),Z3703⟩,⟨(R u95 Z758 95),Z1770,Z2710,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,Z2017,Z3087⟩,⟨⟨(R u1 Z421 1),(R Z4105 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),Z2224,Z3559⟩,⟨Z628,(R u32 Z1503 32),Z2525,Z3745⟩,⟨(R u32 Z794 32),(R u34 Z1801 34),(R u62 Z2755 62),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4014,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),Z2076,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z488,Z4127,Z488,Z488⟩,(R (R Z1364 u31 31) u59 59),Z2285,Z3615⟩,⟨Z654,(R u32 Z1617 32),Z2623,Z3793⟩,⟨(R u82 (R u65 Z866 65) 82),Z1868,Z2859,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z305,Z4038,Z305,Z305⟩,(R u32 Z1202 32),Z2109,Z3341⟩,⟨⟨Z532,Z4155,Z532,Z532⟩,(R u32 Z1400 32),(R u62 Z2335 62),Z3654⟩,⟨Z718,(R u98 Z1736 98),(R Z2670 u50 50),Z3835⟩,⟨Z952,(R Z1901 u97 97),Z2920,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3975,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1007 82),Z1980,(R u62 Z2972 62)⟩,⟨⟨Z361,Z4063,Z361,Z361⟩,Z1268,Z2179,Z3496⟩,⟨Z593,(R (R Z1470 u31 31) u61 61),Z2448,Z3719⟩,⟨(R Z772 u111 111),Z1780,(R (R Z2724 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,Z1074,Z2025,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4111,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1322 82),Z2230,Z3574⟩,⟨Z633,(R u62 Z1510 62),(R u98 (R u82 Z2577 82) 98),Z3759⟩,⟨Z805,(R u34 Z1813 34),(R u62 Z2762 62),Z3906⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4022 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),Z2086,Z3318⟩,⟨⟨Z504,Z4131,Z504,Z504⟩,Z1369,(R Z2300 u61 61),Z3619⟩,⟨Z663,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨(R u82 Z903 82),Z1877,Z2878,Z3929⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4043,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1214,(R Z2115 u97 97),Z3424⟩,⟨⟨Z542,Z4160,Z542,Z542⟩,(R u32 Z1406 32),Z2342,Z3670⟩,⟨(R Z722 u110 110),Z1746,Z2679,Z3848⟩,⟨Z963,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3961,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z971 18),Z1929,Z2947⟩,⟨⟨Z332,Z4048,Z332,Z332⟩,Z1235,(R u34 Z2128 34),Z3456⟩,⟨Z547,Z1423,(R u63 Z2385 63),Z3686⟩,⟨Z729,Z1756,Z2691,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3981 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2995⟩,⟨⟨(R Z402 u104 104),Z4091,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1282,(R Z2196 u59 59),Z3517⟩,⟨(R Z614 u108 108),(R u95 Z1484 95),(R Z2459 u64 64),Z3732⟩,⟨Z784,Z1791,(R (R Z2747 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4007,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z2033,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),Z2240,Z3589⟩,⟨Z645,(R u127 (R u95 Z1592 95) 127),Z2597,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1850 u104 104) u108 108),Z2782,Z3914⟩⟩,⟨⟨⟨Z277,(R Z4028 u23 23),Z277,Z277⟩,(R u95 Z1169 95),Z2094,Z3325⟩,⟨⟨Z522,(R Z4138 u112 112),Z522,Z522⟩,(R u95 Z1379 95),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3637⟩,⟨Z670,(R u34 (R u1 Z1666 1) 34),Z2652,Z3826⟩,⟨(R u82 (R Z916 u66 66) 82),Z1887,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R (R Z1955 u104 104) u110 110),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z336,Z4055,Z336,Z336⟩,Z1248,(R u98 Z2151 98),Z3465⟩,⟨Z556,Z1440,(R u63 Z2394 63),Z3692⟩,⟨(R Z749 u31 31),Z1766,Z2699,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1046 u23 23),Z2013,(R Z3017 u126 126)⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,(R u18 Z1293 18),(R (R Z2220 u108 108) u123 123),Z3546⟩,⟨Z618,Z1500,(R Z2511 u50 50),Z3738⟩,⟨(R u32 Z789 32),(R Z1796 u97 97),(R Z2751 u125 125),Z3897⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4011,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),Z2065,(R u62 Z3196 62)⟩,⟨⟨(R u65 Z452 65),Z4122,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,Z2249,Z3596⟩,⟨Z651,(R u127 (R u95 Z1598 95) 127),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1860,(R Z2801 u126 126),Z3919⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4032 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1197 32),Z2102,Z3335⟩,⟨⟨Z529,Z4150,Z529,Z529⟩,(R u32 Z1395 32),Z2330,Z3644⟩,⟨Z694,(R u34 Z1720 34),Z2656,Z3831⟩,⟨(R Z938 u23 23),Z1894,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3971,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z998 82),Z1965,Z2968⟩,⟨⟨Z345,Z4060,Z345,Z345⟩,Z1259,Z2170,Z3491⟩,⟨Z564,Z1464,(R u63 Z2401 63),Z3706⟩,⟨(R u95 Z762 95),Z1777,Z2719,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1065,Z2019,Z3091⟩,⟨⟨(R u1 Z423 1),Z4108,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),Z2226,Z3560⟩,⟨Z630,(R u62 (R u32 Z1504 32) 62),(R Z2537 u97 97),Z3749⟩,⟨(R u32 Z796 32),(R u34 Z1802 34),Z2756,Z3901⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4017 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z2077,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),Z2294,Z3616⟩,⟨Z657,(R u32 Z1618 32),Z2624,Z3794⟩,⟨(R (R u18 (R Z900 u2 2) 18) u50 50),Z1872,Z2871,Z3923⟩⟩,⟨⟨⟨Z309,Z4039,Z309,Z309⟩,(R Z1205 u23 23),(R Z2111 u97 97),Z3384⟩,⟨⟨Z534,Z4156,Z534,Z534⟩,(R u32 Z1401 32),(R u62 Z2337 62),Z3661⟩,⟨(R Z719 u110 110),(R u98 Z1737 98),(R Z2671 u50 50),Z3837⟩,⟨Z953,(R Z1903 u97 97),Z2921,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3976,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),(R Z1982 u55 55),(R u62 Z2977 62)⟩,⟨⟨Z362,Z4079,Z362,Z362⟩,Z1271,Z2185,Z3498⟩,⟨Z594,(R (R Z1471 u31 31) u61 61),Z2450,Z3721⟩,⟨Z777,Z1781,(R (R Z2726 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨Z185,(R Z3999 u112 112),Z185,Z185⟩,Z1076,Z2026,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),Z2231,Z3575⟩,⟨Z634,(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2583 82) 98),Z3760⟩,⟨Z808,Z1824,Z2763,Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4023 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1157 95),Z2088,Z3319⟩,⟨⟨(R Z510 u66 66),(R Z4134 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1370,(R Z2302 u61 61),Z3620⟩,⟨Z664,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨(R u82 Z906 82),Z1880,(R (R Z2880 u55 55) u64 64),Z3930⟩⟩,⟨⟨⟨Z328,Z4044,Z328,Z328⟩,Z1215,Z2117,Z3427⟩,⟨⟨Z543,Z4162,Z543,Z543⟩,(R u32 Z1407 32),(R u62 Z2343 62),Z3671⟩,⟨(R Z723 u110 110),Z1751,Z2680,Z3849⟩,⟨Z964,(R u34 Z1916 34),(R (R Z2934 u59 59) u61 61),(R Z3952 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3962,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u98 Z1937 98),Z2948⟩,⟨⟨Z333,Z4051,Z333,Z333⟩,Z1236,(R u34 Z2131 34),Z3460⟩,⟨Z548,Z1428,(R u63 Z2388 63),Z3688⟩,⟨Z735,Z1763,Z2692,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3982 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3001⟩,⟨⟨(R Z403 u104 104),Z4093,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1286,Z2211,Z3521⟩,⟨(R Z615 u108 108),(R u95 Z1485 95),(R Z2460 u64 64),Z3733⟩,⟨(R u32 Z785 32),Z1792,(R (R Z2748 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4008,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1088 18),Z2034,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),Z2241,Z3591⟩,⟨Z646,(R u127 (R u95 Z1594 95) 127),Z2598,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z2783,Z3915⟩⟩,⟨⟨⟨Z287,(R Z4029 u23 23),Z287,Z287⟩,(R Z1178 u119 119),Z2096,Z3327⟩,⟨⟨Z524,(R Z4139 u112 112),Z524,Z524⟩,Z1381,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3639⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2653,Z3827⟩,⟨Z917,Z1888,(R (R Z2907 u119 119) u128 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),Z1958,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z341,(R Z4056 u112 112),Z341,Z341⟩,Z1251,(R u98 Z2152 98),Z3467⟩,⟨Z557,Z1452,(R u63 Z2396 63),Z3696⟩,⟨(R Z750 u31 31),Z1768,Z2700,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3986,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,Z2014,Z3071⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3547⟩,⟨Z621,(R u32 Z1501 32),(R Z2512 u50 50),Z3739⟩,⟨(R u32 Z791 32),Z1799,(R (R Z2752 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),Z2067,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z455,(R Z4124 u112 112),Z455,Z455⟩,Z1349,Z2276,Z3613⟩,⟨Z652,(R u127 (R u95 Z1599 95) 127),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,(R Z2804 u126 126),Z3920⟩⟩,⟨⟨⟨Z300,Z4034,Z300,Z300⟩,(R u32 Z1199 32),Z2103,Z3337⟩,⟨⟨Z530,Z4153,Z530,Z530⟩,Z1398,Z2331,Z3649⟩,⟨Z695,(R (R u34 (R Z1729 u2 2) 34) u50 50),Z2664,Z3832⟩,⟨(R Z940 u23 23),Z1898,(R (R Z2911 u104 104) u128 128),(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3972 u112 112),Z88,Z88⟩,(R u82 Z999 82),Z1971,Z2969⟩,⟨⟨Z346,Z4061,Z346,Z346⟩,Z1260,Z2172,Z3493⟩,⟨Z565,(R Z1468 u31 31),(R u63 Z2402 63),Z3716⟩,⟨(R u95 Z764 95),Z1778,(R (R Z2721 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨Z172,Z3996,Z172,Z172⟩,Z1069,Z2020,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4109,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),Z2228,Z3561⟩,⟨Z631,(R u62 Z1507 62),(R Z2538 u97 97),Z3756⟩,⟨(R u32 Z797 32),(R u34 Z1810 34),Z2757,Z3902⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4018 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),Z2080,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z498,Z4129,Z498,Z498⟩,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3617⟩,⟨Z659,(R u32 Z1620 32),Z2630,Z3799⟩,⟨(R u82 Z901 82),Z1874,Z2872,Z3924⟩⟩,⟨⟨⟨Z315,Z4040,Z315,Z315⟩,Z1211,(R Z2112 u97 97),Z3385⟩,⟨⟨Z536,Z4158,Z536,Z536⟩,Z1403,(R u62 Z2339 62),Z3663⟩,⟨(R Z720 u110 110),(R u98 Z1739 98),(R Z2673 u50 50),Z3841⟩,⟨Z961,Z1905,Z2922,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3977,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),(R Z1983 u55 55),(R u62 Z2978 62)⟩,⟨⟨Z391,Z4081,Z391,Z391⟩,Z1274,(R Z2191 u59 59),Z3500⟩,⟨Z599,(R Z1472 u61 61),Z2453,Z3722⟩,⟨(R u32 Z780 32),Z1782,Z2732,Z3882⟩⟩,⟨⟨⟨Z187,(R Z4000 u112 112),Z187,Z187⟩,(R u18 Z1077 18),Z2028,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),Z2233,Z3578⟩,⟨Z637,(R u62 (R u32 Z1515 32) 62),(R u98 (R u82 Z2586 82) 98),Z3762⟩,⟨Z814,(R u98 Z1828 98),(R u62 Z2767 62),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4024 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,Z2089,Z3321⟩,⟨⟨Z512,(R Z4135 u112 112),Z512,Z512⟩,(R u95 Z1372 95),Z2320,Z3632⟩,⟨Z665,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3813⟩,⟨(R u82 Z907 82),Z1881,(R (R Z2881 u55 55) u64 64),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z329,Z4045,Z329,Z329⟩,Z1218,(R u34 Z2119 34),Z3445⟩,⟨⟨Z544,Z4163,Z544,Z544⟩,(R u32 Z1412 32),Z2344,Z3680⟩,⟨Z724,Z1752,Z2681,Z3854⟩,⟨Z966,(R u34 Z1917 34),(R (R Z2935 u59 59) u61 61),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3963 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z973 18),(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,Z1242,(R u34 Z2132 34),Z3462⟩,⟨Z551,Z1430,(R u63 Z2390 63),Z3690⟩,⟨(R Z747 u31 31),Z1764,Z2696,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3007⟩,⟨⟨(R Z404 u104 104),Z4095,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1288,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3524⟩,⟨(R Z616 u108 108),(R u95 Z1487 95),Z2488,Z3735⟩,⟨Z786,(R Z1794 u97 97),(R Z2749 u119 119),Z3895⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4009,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z2037,(R u62 Z3194 62)⟩,⟨⟨(R u65 Z449 65),Z4120,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2242,Z3593⟩,⟨Z648,(R u127 (R u95 Z1595 95) 127),Z2604,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,Z2789,Z3916⟩⟩,⟨⟨⟨Z288,(R Z4030 u23 23),Z288,Z288⟩,Z1182,Z2097,Z3328⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R Z1391 u123 123),(R (R Z2327 u110 110) u125 125),Z3641⟩,⟨Z674,(R u34 (R u1 Z1669 1) 34),Z2654,Z3829⟩,⟨Z926,Z1892,(R (R Z2908 u104 104) u119 119),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3969,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),Z1959,Z2965⟩,⟨⟨Z342,Z4058,Z342,Z342⟩,Z1254,(R u98 Z2163 98),Z3488⟩,⟨Z558,Z1453,(R u63 Z2398 63),Z3697⟩,⟨(R u95 Z753 95),Z1769,Z2706,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,Z2016,Z3085⟩,⟨⟨(R u1 Z420 1),Z4104,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1302 18),(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z622,(R u32 Z1502 32),(R Z2513 u50 50),Z3741⟩,⟨(R u32 Z793 32),(R u34 Z1800 34),Z2753,Z3899⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4013,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),Z2070,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z486,Z4126,Z486,Z486⟩,(R (R Z1363 u31 31) u59 59),Z2281,Z3614⟩,⟨Z653,(R (R u95 Z1600 95) u96 96),(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,(R Z2805 u126 126),Z3921⟩⟩,⟨⟨⟨Z302,Z4036,Z302,Z302⟩,(R u32 Z1200 32),Z2106,Z3339⟩,⟨⟨Z531,Z4154,Z531,Z531⟩,(R u32 Z1399 32),(R u62 Z2332 62),Z3651⟩,⟨Z702,(R u98 Z1735 98),Z2665,Z3833⟩,⟨Z950,(R Z1900 u97 97),Z2912,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3974,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),(R Z1979 u55 55),(R u62 Z2971 62)⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,Z1265,Z2174,Z3495⟩,⟨Z571,(R (R Z1469 u31 31) u61 61),Z2446,Z3718⟩,⟨(R u95 Z767 95),Z1779,(R (R Z2722 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨Z176,Z3997,Z176,Z176⟩,Z1070,Z2021,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4110,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),Z2229,Z3572⟩,⟨Z632,(R u62 Z1509 62),(R Z2539 u97 97),Z3758⟩,⟨Z804,(R u34 Z1811 34),(R u62 Z2761 62),Z3904⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4020 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z2083,Z3317⟩,⟨⟨Z501,Z4130,Z501,Z501⟩,(R u95 Z1368 95),(R Z2299 u61 61),Z3618⟩,⟨Z660,(R u32 Z1623 32),Z2636,Z3800⟩,⟨(R u82 Z902 82),Z1875,Z2875,Z3928⟩⟩,⟨⟨⟨Z318,(R Z4041 u112 112),Z318,Z318⟩,Z1212,(R Z2114 u97 97),Z3390⟩,⟨⟨Z539,Z4159,Z539,Z539⟩,Z1404,(R u62 Z2341 62),Z3665⟩,⟨(R Z721 u110 110),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,Z3847⟩,⟨Z962,(R u34 Z1906 34),Z2932,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3978,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),(R Z1984 u55 55),(R Z2989 u50 50)⟩,⟨⟨Z400,Z4083,Z400,Z400⟩,Z1277,(R Z2193 u59 59),Z3503⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),(R Z2456 u64 64),Z3724⟩,⟨Z781,Z1789,Z2736,Z3883⟩⟩,⟨⟨⟨Z194,Z4005,Z194,Z194⟩,(R u18 Z1081 18),Z2029,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4115 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1328 82),Z2235,Z3579⟩,⟨Z640,(R u62 (R u32 Z1516 32) 62),(R u98 (R u82 Z2587 82) 98),Z3763⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1829 98),(R u62 Z2768 62),Z3912⟩⟩,⟨⟨⟨Z244,(R (R Z4025 u23 23) u112 112),Z244,Z244⟩,(R u95 Z1163 95),Z2091,Z3323⟩,⟨⟨Z518,(R Z4136 u112 112),Z518,Z518⟩,(R u95 Z1373 95),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3633⟩,⟨Z667,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3816⟩,⟨(R u82 Z910 82),Z1882,(R (R Z2883 u55 55) u64 64),Z3934⟩⟩,⟨⟨⟨Z330,Z4046,Z330,Z330⟩,Z1224,(R u34 Z2122 34),Z3446⟩,⟨⟨Z545,Z4165,Z545,Z545⟩,(R u32 Z1413 32),(R u62 Z2345 62),Z3683⟩,⟨Z725,Z1753,Z2682,Z3858⟩,⟨Z967,(R u34 Z1918 34),(R (R Z2938 u59 59) u61 61),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
