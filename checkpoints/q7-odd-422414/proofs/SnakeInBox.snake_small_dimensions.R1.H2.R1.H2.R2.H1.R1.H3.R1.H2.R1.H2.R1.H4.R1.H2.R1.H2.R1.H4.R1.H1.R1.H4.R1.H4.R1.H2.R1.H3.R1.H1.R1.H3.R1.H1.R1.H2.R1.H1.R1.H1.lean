import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2521582 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849681) (lf 6510338139) (lf 128657893703776)) (node (lf 7600842263877932630150) (lf 103366643761306) (lf 6644457523) (lf 7600842263877932630150)) (node (lf 120409073868947) (lf 129206509478091) (lf 3457327) (lf 120409073868947)) (node (lf 32438747504683) (lf 7852433491) (lf 3539327) (lf 32438747504683))) (node (node (lf 13356032135) (lf 12081062034) (lf 23757406307) (lf 13356032135)) (node (lf 10403094675) (lf 139100906021037) (lf 14020102025498824900668) (lf 10403094675)) (node (lf 10671571086) (lf 13758980237) (lf 3547567) (lf 10671571086)) (node (lf 1053937981860438154) (lf 1728663) (lf 105563317338136) (lf 1053937981860438154))) (node (node (lf 13624254603) (lf 3422871575) (lf 129758144315562) (lf 13624254603)) (node (lf 87421443301523) (lf 12953518256) (lf 1056881) (lf 87421443301523)) (node (lf 4362346513) (lf 1712209) (lf 3490145) (lf 4362346513)) (node (lf 26941189316623) (lf 1794139) (lf 138549069316126) (lf 26941189316623))) (node (node (lf 87420906365067) (lf 106115288703129) (lf 1135039063399170220) (lf 87420906365067)) (node (lf 1269787) (lf 5973286921) (lf 3383707) (lf 1269787)) (node (lf 96218610196615) (lf 132506252353741) (lf 3424627) (lf 96218610196615)) (node (lf 62125695688745) (lf 68725987057755) (lf 1572928) (lf 62125695688745)))) (node (node (node (lf 9799024774) (lf 132504104607913) (lf 6376087583) (lf 1966192)) (node (lf 114908697059465) (lf 68723839311931) (lf 2007157) (lf 114908697059465)) (node (lf 2214813717) (lf 129206509461643) (lf 3506487) (lf 2214813717)) (node (lf 58827026554891) (lf 16443416787) (lf 102264245534736) (lf 58827026554891))) (node (node (lf 92919001325703) (lf 93091568025198314593337364) (lf 132506789159081) (lf 92919001325703)) (node (lf 14161207443) (lf 1135012671898681516) (lf 139104597410012) (lf 14161207443)) (node (lf 2214846481) (lf 15906611405) (lf 3457359) (lf 2214846481)) (node (lf 4094042157) (lf 6510288981) (lf 1245208) (lf 4094042157))) (node (node (lf 11476885643) (lf 170427658059798) (lf 13429734148749316948012) (lf 11476885643)) (node (lf 10268893319) (lf 1745101) (lf 8657969217) (lf 10268893319)) (node (lf 53328528744465) (lf 53331750412305) (lf 3178857) (lf 53328528744465)) (node (lf 1360113478899384334) (lf 12765570287405265141786) (lf 131953073193006) (lf 1360113478899384334))) (node (node (lf 113809185431687) (lf 1531963) (lf 62129454063665) (lf 113809185431687)) (node (lf 6107127827) (lf 13490512009) (lf 3359007) (lf 6107127827)) (node (lf 3288670247) (lf 132505178546321) (lf 3539321) (lf 3288670247)) (node (lf 62126769446957) (lf 6510321741) (lf 119860592590926) (lf 62126769446957)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 106390194929471084095537184) (lf 138554572243056)) (node (lf 7674638247921714299016) (lf 4362575925) (lf 16913440948) (lf 7674638247921714299016)) (node (lf 10478164998020239933452) (lf 1053962173263995018) (lf 3506491) (lf 10478164998020239933452)) (node (lf 96218878664843) (lf 16443482325) (lf 123154966773776) (lf 96218878664843))) (node (node (lf 110512261243017) (lf 16443154611) (lf 59930565173291) (lf 110512261243017)) (node (lf 7748434236364146507923) (lf 11806492703664571351072) (lf 1139544861982818492) (lf 7748434236364146507923)) (node (lf 35736342749209) (lf 114912858300615) (lf 3342675) (lf 35736342749209)) (node (lf 12684992683) (lf 6510288921) (lf 102265185058846) (lf 12684992683))) (node (node (lf 112161729912970) (lf 4362543145) (lf 139104127639757) (lf 112161729912970)) (node (lf 84628054252200188107210772) (lf 113812943986823) (lf 3260675) (lf 84628054252200188107210772)) (node (lf 1417385) (lf 132505178595533) (lf 3309933) (lf 1417385)) (node (lf 97318524477583) (lf 120960977617098) (lf 123157785346106) (lf 97318524477583))) (node (node (lf 96217938911371) (lf 1414162721943142426) (lf 13577380161131920359472) (lf 96217938911371)) (node (lf 32437673615371) (lf 15638143177) (lf 3490079) (lf 32437673615371)) (node (lf 15637749927) (lf 1728595) (lf 3416479) (lf 15637749927)) (node (lf 106114751783085) (lf 139103322218715) (lf 131955220676686) (lf 106114751783085)))) (node (node (node (lf 10134610055) (lf 3959840787) (lf 123709823844560) (lf 10134610055)) (node (lf 1204243) (lf 106115557187765) (lf 1693423836420833336) (lf 1204243)) (node (lf 10551960966121102983182) (lf 7315529805) (lf 3408193) (lf 10551960966121102983182)) (node (lf 129205167055019) (lf 1777875) (lf 138548129792016) (lf 129205167055019))) (node (node (lf 2885804043) (lf 12685058197) (lf 130307900137643) (lf 2885804043)) (node (lf 1237015) (lf 106115490054320) (lf 1056893) (lf 1237015)) (node (lf 53330676293663) (lf 114363102478534) (lf 3318163) (lf 53330676293663)) (node (lf 15906349229) (lf 15101272217) (lf 123155906297886) (lf 15906349229))) (node (node (lf 43433863553039) (lf 466969) (lf 139104127393965) (lf 43433863553039)) (node (lf 972878684850667668) (lf 1646665) (lf 3449251) (lf 972878684850667668)) (node (lf 1368103) (lf 114912858284177) (lf 3457393) (lf 1368103)) (node (lf 96218677297294) (lf 120410617757850) (lf 138550948364346) (lf 96218677297294))) (node (node (lf 113810124955783) (lf 102816351084699) (lf 132506990739632) (lf 113810124955783)) (node (lf 120407194820755) (lf 58829979623499) (lf 3326245) (lf 120407194820755)) (node (lf 12416524425) (lf 14295916691) (lf 3408255) (lf 12416524425)) (node (lf 97318524493969) (lf 139103322218701) (lf 128657491050586) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 106114751766673) (lf 6510338127) (lf 131956428636256)) (node (lf 7600842271574514024582) (lf 102816283967642) (lf 203417436569650) (lf 7600842271574514024582)) (node (lf 120409073868939) (lf 129207314784459) (lf 3522863) (lf 120409073868939)) (node (lf 58827026571307) (lf 6241820693) (lf 83572547584016) (lf 58827026571307))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 1908841) (lf 7305658333200028598407)) (node (lf 14161191059) (lf 139101174472885) (lf 14020102025498824769596) (lf 14161191059)) (node (lf 10671538318) (lf 14832771277) (lf 3178821) (lf 10671538318)) (node (lf 1053944578930204810) (lf 1630359) (lf 113259898847256) (lf 1053944578930204810))) (node (node (lf 10403045515) (lf 170428060811302) (lf 15772237994) (lf 10403045515)) (node (lf 10268893331) (lf 178126521466952) (lf 1056865) (lf 10268893331)) (node (lf 6509830161) (lf 53331750412365) (lf 3514795) (lf 6509830161)) (node (lf 25841409253391) (lf 12765570287955625001034) (lf 105564793733166) (lf 25841409253391))) (node (node (lf 113809185431691) (lf 106115288604825) (lf 1974385) (lf 113809185431691)) (node (lf 2080595979) (lf 14027399367) (lf 3490065) (lf 2080595979)) (node (lf 11678318759) (lf 123709085556881) (lf 3375481) (lf 11678318759)) (node (lf 35737416622097) (lf 6510321755) (lf 128655746220096) (lf 35737416622097)))) (node (node (node (lf 1105927) (lf 132504104607889) (lf 6375989279) (lf 2064508)) (node (lf 114910844559503) (lf 4094124085) (lf 1024117) (lf 114910844559503)) (node (lf 6241394715) (lf 129207314768011) (lf 3522871) (lf 6241394715)) (node (lf 58827831861259) (lf 14832836821) (lf 105562780467216) (lf 58827831861259))) (node (node (lf 110511187370119) (lf 12416622771) (lf 16108036264) (lf 110511187370119)) (node (lf 12013756563) (lf 1581121) (lf 139104597409980) (lf 12013756563)) (node (lf 4362346527) (lf 15906480269) (lf 3490127) (lf 4362346527)) (node (lf 7315365933) (lf 53332287332377) (lf 128653061865496) (lf 7315365933))) (node (node (lf 13624369291) (lf 1515577) (lf 139104396091627) (lf 13624369291)) (node (lf 10671546515) (lf 14228750536) (lf 8657838145) (lf 10671546515)) (node (lf 53330676293657) (lf 62127843434513) (lf 3309929) (lf 53330676293657)) (node (lf 1360112928808026126) (lf 121510733439131) (lf 105565599039546) (lf 1360112928808026126))) (node (node (lf 96217938927759) (lf 1414163272303001642) (lf 13577380161132188991568) (lf 96217938927759)) (node (lf 6107389979) (lf 14564335817) (lf 3408159) (lf 6107389979)) (node (lf 7046832169) (lf 132506252353681) (lf 3187075) (lf 7046832169)) (node (lf 35737416572945) (lf 8389402717) (lf 123159127523406) (lf 35737416572945)))) (node (node (node (lf 9597689991) (lf 3959857203) (lf 106390194929471084095471648) (lf 9597689991)) (node (lf 936845489248256140) (lf 68723839311925) (lf 16443408564) (lf 936845489248256140)) (node (lf 1302559) (lf 5436448843) (lf 3522875) (lf 1302559)) (node (lf 129204361732267) (lf 14832803989) (lf 1179664) (lf 129204361732267))) (node (node (lf 900812294115631238) (lf 12685090997) (lf 59930564976683) (lf 900812294115631238)) (node (lf 99516071190675) (lf 11806492703664571285536) (lf 1139544861982818492) (lf 99516071190675)) (node (lf 53328528793625) (lf 114912858300559) (lf 3359067) (lf 53328528793625)) (node (lf 15906218155) (lf 15101272277) (lf 105563719991326) (lf 15906218155))) (node (node (lf 1171471) (lf 4362543129) (lf 139104127639725) (lf 1171471)) (node (lf 84628054252200188107210760) (lf 13490512007) (lf 3293443) (lf 84628054252200188107210760)) (node (lf 1482921) (lf 114912858316945) (lf 3285391) (lf 1482921)) (node (lf 96768768688294) (lf 990912328639266970) (lf 1523770) (lf 96768768688294))) (node (node (lf 113810124955787) (lf 103916399648939) (lf 132507057856689) (lf 113810124955787)) (node (lf 50029859659787) (lf 14564270217) (lf 3522847) (lf 50029859659787)) (node (lf 12416589993) (lf 6107586579) (lf 3539325) (lf 12416589993)) (node (lf 97318524526737) (lf 139103053766869) (lf 138552290541646) (lf 97318524526737)))) (node (node (node (lf 11208351879) (lf 483379) (lf 15101296856) (lf 11208351879)) (node (lf 1812111379) (lf 106115557187757) (lf 1693423835615526968) (lf 1812111379)) (node (lf 10551960966121102950414) (lf 14027432139) (lf 3440961) (lf 10551960966121102950414)) (node (lf 129204361715851) (lf 1777863) (lf 86871619387416) (lf 129204361715851))) (node (node (lf 5033287691) (lf 16443220149) (lf 15839617226) (lf 5033287691)) (node (lf 2080579607) (lf 106115490054320) (lf 8658067569) (lf 2080579607)) (node (lf 2214797329) (lf 114363102478478) (lf 3375457) (lf 2214797329)) (node (lf 15906218125) (lf 14564270233) (lf 1294366) (lf 15906218125))) (node (node (lf 25840603750411) (lf 4362543157) (lf 1135039063399416012) (lf 25840603750411)) (node (lf 7969822186296669536392) (lf 5973352521) (lf 3482023) (lf 7969822186296669536392)) (node (lf 3154452519) (lf 132506252353743) (lf 3482023) (lf 3154452519)) (node (lf 1450033) (lf 1810525) (lf 113262583201856) (lf 1450033))) (node (node (lf 113811198697607) (lf 846779546229620890) (lf 132506990543024) (lf 113811198697607)) (node (lf 102815008776331) (lf 58829979639883) (lf 3309863) (lf 102815008776331)) (node (lf 15637881001) (lf 14698569875) (lf 3441023) (lf 15637881001)) (node (lf 132503030849705) (lf 1008927827197329612) (lf 131956025983066) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 6510338079) (lf 138553498501216)) (node (lf 82209907429036952849072136) (lf 1548349) (lf 203417436438578) (lf 82209907429036952849072136)) (node (lf 981871590588432522) (lf 129207314800843) (lf 3424565) (lf 981871590588432522)) (node (lf 32438747488267) (lf 14564368595) (lf 86871082516496) (lf 32438747488267))) (node (node (lf 84122371432583) (lf 4094074931) (lf 7584161833) (lf 84122371432583)) (node (lf 10403111059) (lf 139101174472877) (lf 14020102025498287898684) (lf 10403111059)) (node (lf 87421510402190) (lf 15906513101) (lf 3293509) (lf 87421510402190)) (node (lf 4094009387) (lf 118761350283414) (lf 119856968712216) (lf 4094009387))) (node (node (lf 11476787339) (lf 170428060811286) (lf 1941613) (lf 11476787339)) (node (lf 87421443301511) (lf 1679561) (lf 1056833) (lf 87421443301511)) (node (lf 6510092321) (lf 53331750412361) (lf 3539297) (lf 6510092321)) (node (lf 1360113478899417126) (lf 12765570287955625000986) (lf 123156980039726) (lf 1360113478899417126))) (node (node (lf 87420906365063) (lf 105565532881064) (lf 62129722695729) (lf 87420906365063)) (node (lf 3959676955) (lf 14564270279) (lf 3522841) (lf 3959676955)) (node (lf 11275657350) (lf 132506252353737) (lf 3424633) (lf 11275657350)) (node (lf 62126769446959) (lf 8389369947) (lf 131954281152576) (lf 62126769446959)))) (node (node (node (lf 1543626759) (lf 7084346957107568115856) (lf 1843297) (lf 131957099724906)) (node (lf 792713258540826760) (lf 4094124077) (lf 958517) (lf 792713258540826760)) (node (lf 6241394709) (lf 981897982156300426) (lf 3359035) (lf 6241394709)) (node (lf 10994736874783114616842) (lf 16443449557) (lf 113259361976336) (lf 10994736874783114616842))) (node (node (lf 92919001391241) (lf 12685058227) (lf 15638003880) (lf 92919001391241)) (node (lf 14161240211) (lf 35738222010417) (lf 139104597278908) (lf 14161240211)) (node (lf 6509830175) (lf 12322848423588720623630) (lf 3162451) (lf 6509830175)) (node (lf 7315234829) (lf 6510288969) (lf 131951596797976) (lf 7315234829))) (node (node (lf 13624500363) (lf 4362543157) (lf 132507057873101) (lf 13624500363)) (node (lf 10671546503) (lf 1630279) (lf 3162371) (lf 10671546503)) (node (lf 53330676293649) (lf 62128917192721) (lf 3342697) (lf 53330676293649)) (node (lf 97318524510375) (lf 121510733373595) (lf 113262180548666) (lf 97318524510375))) (node (node (lf 113810124972175) (lf 1414163272303001626) (lf 13577380161132188991536) (lf 113810124972175)) (node (lf 32437673615379) (lf 15638077641) (lf 3440927) (lf 32437673615379)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 3375485) (lf 11879653543)) (node (lf 62126769446953) (lf 123709890978005) (lf 1687630) (lf 62126769446953)))) (node (node (node (lf 11208302727) (lf 434227) (lf 106390194929471083827036192) (lf 11208302727)) (node (lf 936845489248256136) (lf 68723839311917) (lf 7047159865) (lf 936845489248256136)) (node (lf 18144022421519) (lf 7315497035) (lf 3350935) (lf 18144022421519)) (node (lf 129205167038635) (lf 16443416725) (lf 128652524994576) (lf 129205167038635))) (node (node (lf 900812294652502150) (lf 12416622741) (lf 1630362445917274154) (lf 900812294652502150)) (node (lf 117108257235091) (lf 11806492703664302850080) (lf 1056863) (lf 117108257235091)) (node (lf 35736342749201) (lf 114912858267791) (lf 3391835) (lf 35736342749201)) (node (lf 12685025453) (lf 14564368537) (lf 113260301500446) (lf 12685025453))) (node (node (lf 25840603766799) (lf 532537) (lf 139104396091597) (lf 25840603766799)) (node (lf 828746454143238280) (lf 13893165191) (lf 3326211) (lf 828746454143238280)) (node (lf 1482925) (lf 123709085573321) (lf 3375473) (lf 1482925)) (node (lf 96768768688270) (lf 120960977617050) (lf 128655343566906) (lf 96768768688270))) (node (node (lf 113811198697611) (lf 103916399648923) (lf 132507057660081) (lf 113811198697611)) (node (lf 50031738740763) (lf 15638012041) (lf 3178789) (lf 50031738740763)) (node (lf 11879653513) (lf 1522266157712302098) (lf 3359103) (lf 11879653513)) (node (lf 132503030849709) (lf 139103053766861) (lf 123159932829786) (lf 132503030849709)))) (node (node (node (lf 13355835527) (lf 417811) (lf 15101296848) (lf 13355835527)) (node (lf 5570224147) (lf 139101174472891) (lf 2072701) (lf 5570224147)) (node (lf 10551960965571011592206) (lf 14832738507) (lf 3473729) (lf 10551960965571011592206)) (node (lf 129205167022219) (lf 1777815) (lf 95667712540696) (lf 129205167022219))) (node (node (lf 5033385995) (lf 16443154581) (lf 15839617194) (lf 5033385995)) (node (lf 2080563219) (lf 12953551032) (lf 8658067553) (lf 2080563219)) (node (lf 4362346521) (lf 114363102445710) (lf 3408225) (lf 4362346521)) (node (lf 1433647) (lf 123709622493337) (lf 128653464518686) (lf 1433647))) (node (node (lf 25840603750407) (lf 35737953443865) (lf 1080994218401956012) (lf 25840603750407)) (node (lf 972878684850667656) (lf 5436416009) (lf 3514795) (lf 972878684850667656)) (node (lf 3154436103) (lf 123709085573265) (lf 3506545) (lf 3154436103)) (node (lf 35737416622125) (lf 53332555817045) (lf 119859653066816) (lf 35737416622125))) (node (node (lf 113811198828687) (lf 103366643826858) (lf 132506722107568) (lf 113811198828687)) (node (lf 120407194820747) (lf 58829979607051) (lf 3326247) (lf 120407194820747)) (node (lf 15637749897) (lf 119860996235410) (lf 3473791) (lf 15637749897)) (node (lf 106114751783057) (lf 1135028616763703500) (lf 138553095848026) (lf 106114751783057))))) (node (node (node (node (lf 1204363) (lf 106114751733905) (lf 6376087631) (lf 1917034)) (node (lf 97316511015049) (lf 4362575931) (lf 203416228479026) (lf 97316511015049)) (node (lf 981886983751221386) (lf 120410416439435) (lf 3424567) (lf 981886983751221386)) (node (lf 58827831894059) (lf 14832804051) (lf 95667175669776) (lf 58827831894059))) (node (node (lf 92918464454791) (lf 4094107701) (lf 1621357445551554600) (lf 92918464454791)) (node (lf 12013723795) (lf 1135011022429913260) (lf 139104127525053) (lf 12013723795)) (node (lf 2214846489) (lf 14027432077) (lf 3342661) (lf 2214846489)) (node (lf 7315234859) (lf 1777753) (lf 123155503644696) (lf 7315234859))) (node (node (lf 13624270987) (lf 170428060712982) (lf 68727060930667) (lf 13624270987)) (node (lf 10671562903) (lf 1745097) (lf 8657969249) (lf 10671562903)) (node (lf 35736342700049) (lf 62128917192783) (lf 3342691) (lf 35736342700049)) (node (lf 1360113478899417102) (lf 12765570287955624935450) (lf 1425454) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 101716906541208) (lf 62129722499121) (lf 96216999387271)) (node (lf 6107160603) (lf 15638012103) (lf 3391773) (lf 6107160603)) (node (lf 1384489) (lf 123709085524113) (lf 3449251) (lf 1384489)) (node (lf 62125695688721) (lf 6510321749) (lf 138551351017536) (lf 62125695688721)))) (node (node (node (lf 2617368583) (lf 8855234388183685070992) (lf 106390194929471084095537232) (lf 138554169589866)) (node (lf 936828446616682632) (lf 8389107771) (lf 139104664330421) (lf 936828446616682632)) (node (lf 6241624097) (lf 1053955576194228362) (lf 3391803) (lf 6241624097)) (node (lf 102816082665643) (lf 14564368533) (lf 119856431841296) (lf 102816082665643))) (node (node (lf 110511187435657) (lf 12148170901) (lf 1925227) (lf 110511187435657)) (node (lf 14161436819) (lf 11806492703664571351088) (lf 139104060407996) (lf 14161436819)) (node (lf 18144022437905) (lf 12322848423588720590862) (lf 3277139) (lf 18144022437905)) (node (lf 11879686315) (lf 53332287234073) (lf 138548666662936) (lf 11879686315))) (node (node (lf 112709673787531) (lf 466997) (lf 132507057873069) (lf 112709673787531)) (node (lf 1253401) (lf 13893181639) (lf 3187075) (lf 1253401)) (node (lf 160532187676712) (lf 123709085573325) (lf 3457387) (lf 160532187676712)) (node (lf 97318524510351) (lf 120410684874907) (lf 119859250413626) (lf 97318524510351))) (node (node (lf 113811198713999) (lf 1414163272302936090) (lf 13577380161132188794928) (lf 113811198713999)) (node (lf 50029859659795) (lf 14027399305) (lf 3473695) (lf 50029859659795)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 3391869) (lf 12416524455)) (node (lf 62126769446929) (lf 123709890977997) (lf 128656685744206) (lf 62126769446929)))) (node (node (node (lf 13355786375) (lf 3959857203) (lf 123709890961617) (lf 13355786375)) (node (lf 936845489248239752) (lf 8389140541) (lf 1693423836420964408) (lf 936845489248239752)) (node (lf 10551960966121102983190) (lf 6241787981) (lf 3375425) (lf 10551960966121102983190)) (node (lf 102816082649227) (lf 14564352199) (lf 131951059927056) (lf 102816082649227))) (node (node (lf 900812294652559497) (lf 16443187381) (lf 1630361895557480490) (lf 900812294652559497)) (node (lf 116560313360530) (lf 106115557171377) (lf 25636634718) (lf 116560313360530)) (node (lf 53328528793617) (lf 113813078204559) (lf 3490139) (lf 53328528793617)) (node (lf 15906250925) (lf 15101272265) (lf 119857371365406) (lf 15906250925))) (node (node (lf 43432789811215) (lf 466985) (lf 139104396091565) (lf 43432789811215)) (node (lf 972861642219094152) (lf 113263121064070) (lf 3350935) (lf 972861642219094152)) (node (lf 12081004712) (lf 132505178595529) (lf 3408241) (lf 12081004712)) (node (lf 96768768655502) (lf 120960977551514) (lf 131953878499386) (lf 96768768655502))) (node (node (lf 96217938911367) (lf 103916399583387) (lf 132506990739664) (lf 96217938911367)) (node (lf 102815008776339) (lf 1663051) (lf 3309861) (lf 102815008776339)) (node (lf 15637815465) (lf 14698586323) (lf 3383707) (lf 15637815465)) (node (lf 106114751783081) (lf 139103322218709) (lf 1785946) (lf 106114751783081)))) (node (node (node (lf 11208417415) (lf 102816485367955) (lf 15101264080) (lf 11208417415)) (node (lf 10134659219) (lf 139100906021045) (lf 14020102025498824900700) (lf 10134659219)) (node (lf 10671571094) (lf 15906480331) (lf 3522881) (lf 10671571094)) (node (lf 837765199746654346) (lf 1728711) (lf 102264782405656) (lf 837765199746654346))) (node (node (lf 10403029131) (lf 3825524759) (lf 129758144315562) (lf 10403029131)) (node (lf 2080563207) (lf 12953551024) (lf 8658067521) (lf 2080563207)) (node (lf 6509830169) (lf 113813011087502) (lf 3440993) (lf 6509830169)) (node (lf 26941189349415) (lf 123709622395033) (lf 131951999451166) (lf 26941189349415))) (node (node (lf 43433863667727) (lf 4362543145) (lf 1135037413930401964) (lf 43433863667727)) (node (lf 972878684850651272) (lf 7047159881) (lf 3547567) (lf 972878684850651272)) (node (lf 1324083581899038726) (lf 132505178595473) (lf 3391859) (lf 1324083581899038726)) (node (lf 35737416622121) (lf 53332555817037) (lf 123158187999296) (lf 35737416622121))) (node (node (lf 7600770206283894702214) (lf 103366643826842) (lf 7852417075) (lf 7600770206283894702214)) (node (lf 120409073901723) (lf 120410416455883) (lf 3309867) (lf 120409073901723)) (node (lf 1400875) (lf 5973385299) (lf 3506559) (lf 1400875)) (node (lf 132504104607919) (lf 1135030266232471756) (lf 1835104) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x184e2c881e70b89 0x170e0f381ef0b85 0x170c2c381e50b15 0x170e17582ca8b0f) (w 0x185619f82e30675 0x13a230bc055038d 0x45c28b84e98aee 0x186e1d885a88c33)) (q (w 0x16b230ec5770a2d 0xcea30fc6030762 0x137c28f462186a6 0x186e30d85fe8a3f) (w 0x146c311c5670ac9 0xad228dc2b5092e 0xeec165462583de 0x15942b3853e8c4f))) (q (q (w 0x17dc07a85d28a7f 0x13842ba84b68acb 0x18a62bb853a89c3 0x14ec315c5770ae9) (w 0x18be20a862d896e 0x164a286c5770a19 0x1612318c609069a 0x158a319c5bf069a)) (q (w 0xc6c2e1462b8c56 0x15d42bb85548c6b 0xd4c1ac82ca8c6f 0xd6626f84f286a7) (w 0x138e2ae854309c5 0xad22aec19903b1 0x15fc25b463983ca 0x12dc26f85808aff)))) (q (q (q (w 0x156c27744f389e6 0x29409044ef8a02 0x314091463b8246 0xd340a484148c7b) (w 0x18fe0c381c68293 0x4d609c81350b21 0xad420a849508e1 0x190628b853b0aaa)) (q (w 0x10b2321c2550485 0x2ec08d464585ce 0x6cc25546478266 0x112c23b46498362) (w 0x1936225843a8c97 0x107a327c26102ad 0x15c429e4651877e 0xd6c20f453d8ade))) (q (q (w 0x1956063811e8ca7 0x48232bc0c70245 0x31c06b465980fa 0xeec06b465b8772) (w 0x150c2a0465d818e 0x14a62ad85288cbf 0x14aa330c365083d 0x1364283452b8a86)) (q (w 0x15bc2b8851889b3 0x14ce2bb85328a0f 0x15b2287c5710a1d 0x6d415345778a66) (w 0xb2a331c2bd0582 0xfe41fb866586aa 0x1992333c41b083e 0xee420d466587de))))) (q (q (q (q (w 0x15ee2bd84b68cd3 0xb2c1fc834f0839 0x19ae33383bf077a 0x19b61fc83f70595) (w 0x12bc337c1b7057d 0x98c3274671854a 0xfd417f83d68c9f 0xed61da86268ce7)) (q (w 0xcfa280c4db0a01 0xd3c16546278746 0x3e407e80088ceb 0x19e626c84ec8cef) (w 0x752281c4df0a05 0x7c415f41918322 0xfd4165467b854a 0x19fe2b8856e8cfb))) (q (q (w 0x177a278c4dd09e1 0x1504209468184aa 0x7c40ab44dd89ba 0x1a0e15282be8a83) (w 0x135e0a784d709f1 0x48227cc30707ad 0x30408f468580e2 0x15060fb85408183)) (q (w 0x22343c29d04fd 0xaea344c0fb01ee 0x3e408f468b83fe 0x14d62b885348d1b) (w 0x177a347c2cf0679 0x1a0a348c4c50986 0x18142e281570a82 0xa9410282be8d07)))) (q (q (q (w 0x1a561c980b68d27 0xc7416546978472 0x1a5a34cc41d0672 0xc1c1e84697813e) (w 0xacc30e85748d37 0x1a7614b861d896e 0x16ea34fc0a10d29 0x17d2350c5ff080a)) (q (w 0x130c2ff46a381ce 0x11e4176842c8d4b 0x3942dd46a788f6 0x13cc08d46a98ba6) (w 0xbac178847c89e7 0x136e26d85588d57 0x156630283e50be9 0x99a356c32508c1))) (q (q (w 0xad2357c15102aa 0x2ac11046b183c6 0x1582359c27d0502 0xc6c18845618ace) (w 0x117a35ac33d067e 0x1ade23e8479064a 0x10b423e46b982f6 0x117c16283250d77)) (q (w 0x1afe35c86bd8d4e 0xc3a360c2d50679 0x1b0e1ea83d9063a 0x1b161ec839f067d) (w 0x47a363c2d50045 0x141c15846c98196 0xb5419f45078946 0x1b3611982a68d97)))))) (q (q (q (q (q (w 0x22367c5630935 0x1b4e06686d18196 0x29407e80cd0011 0x9fa36ac1230242) (w 0x1a2236bc22b0466 0x1b660918121019a 0x24346c0cb0d19 0x1b7603980790db7)) (q (w 0x6c40d046df8daa 0x1332370c27f0506 0x427a86e38ad6 0x60c0c486e5829e) (w 0x157e2b8855e8dcf 0x17da374c37b0d85 0x10042f686a10dba 0x2da36ec5ff0806))) (q (q (w 0x37414c838f871e 0x178a375c2bd01aa 0x122c2e046ed84aa 0x133c26680008ddf) (w 0x133e33f8556899b 0x68a2abc48b0909 0x1bc60ec81d7035e 0x58c36382ef006d)) (q (w 0x82415382ba806f 0x1b52379c15102a6 0x10042fb46d58dba 0x1bd616a86b48dbb) (w 0x1b5636a86dd0bfd 0x1a8236ec2ff067d 0xd5c16546a18daa 0xca419c84610dab)))) (q (q (q (w 0xf641eb839f06ee 0x1be610d82708def 0x128a26fc4df0a25 0x33409145138916) (w 0x1436286856c8df7 0x110a37ec0790245 0xcfa37fc0490096 0x6cc37b4701860a)) (q (w 0x1bde18284430876 0x11e423d82ed06d9 0x1c0e369811e86db 0x1c1602280470885) (w 0xad2383c3a107b1 0x112c21e470984aa 0x1c360cc81d48e17 0x1c3e24482850959))) (q (q (w 0x16ca388c44b0951 0x114090471384aa 0x19f238bc0490e2b 0xdec1ec43f387e6) (w 0x2a408f467d8202 0xed406183a48153 0xf6c24484ac8e33 0x1c7608083d48e37)) (q (w 0xe7c16783f30d35 0xfca34dc307067e 0x1c7e19f83d1059e 0x12a22a7c55b0a9d) (w 0x7522adc4af0476 0x752390c1b1036a 0x7c0b2472382da 0x5b60ea81d902da))))) (q (q (q (q (w 0x1c7a392c2310925 0x76238fc33f073e 0x124a393c6f10092 0x1ca625784a90476) (w 0x492395c21b04d9 0xd5c19e47078e0e 0x1cbe23a845c8e5b 0x47a398c391095d)) (q (w 0x15ac296473381c2 0x15ae24585f28a5b 0x107c332c3ed0cc9 0xd6c20c47358836) (w 0x18f603c863c8e6f 0x11ba312c4b50c49 0x78c2cb473983b6 0x17260de81e50b92))) (q (q (w 0x11ba39dc4470949 0xfbc165473d888e 0x1d061c582ca8e7f 0xce23a1c3ef07a1) (w 0xe1c20d4745859e 0x11ec0bb842c8e8f 0xedc165474988ee 0xb94165474b8766)) (q (w 0x1d3e3a5841e8e9b 0x10d23a8c3ed0e7d 0xd5433a47538a9e 0x1ab40dc866e8ceb) (w 0xb0411982be8cdf 0x81c01a808e8eab 0x148a3abc0610126 0x148e16180010dc6)))) (q (q (q (w 0x84e10982190dc9 0x99a10cc29d07f9 0x1b8e15f82bd02e6 0x4823acc3650595) (w 0x101c2d2475b80c2 0xc8c20d475d8b46 0x294091475f883e 0x1074175841a8ec3)) (q (w 0xe361c684a88ec7 0x1d961ec831d07a9 0x12623b3c3630839 0x122c315c4b70c56) (w 0x18b631684108ed3 0xc3a3b5c5350af1 0x1db61ea83d10096 0x19e612286790235))) (q (q (w 0x1dbe25f82970561 0x45a3b8c32908bd 0xef4165477381ea 0xd843ac4775877e) (w 0xbec07383c68eb3 0x11dc0db87708eef 0xc9421f477988fa 0x10fe17586350596)) (q (w 0x160a3bdc0e5022d 0xf841e3477d8252 0x1c8e39181d88eff 0x10ea3c0c1790065) (w 0xcf23c1c30108a2 0xd1c235478580da 0x1e1e1a2841488d7 0x12da3c4c2070581))))))) (q (q (q (q (q (q (w 0xf84316478b8af2 0x15bc2b885788f1b 0x15e624f856f896e 0xb02293c5270585) (w 0x15b4250478f82f2 0x1e4e03981248f23 0x103e2ba8629081d 0x9c42bac4df0b01)) (q (w 0x14842854629896e 0x12dc12285810a17 0xcec00e83388f2b 0x1e66147826c8f2f) (w 0x10623cdc50b0491 0x12da3cec329064a 0xc0c3a146378c6e 0x1e7e07a83c68e87))) (q (q (w 0x12da161c5250585 0x150c29b440f881e 0x14de2ba84b68a4b 0x10f421d804d0619) (w 0x14de29b826c8a87 0xf122bac2850575 0x107a3b5c4b70ed6 0x48a3d0c41d0716)) (q (w 0x4623d1c11f0086 0x101432347a580ae 0x1dce20487728c8f 0x5223bfc4010efd) (w 0x10043c64149898e 0x1a7625f869c8f1b 0x2320c4c50c81 0x135400044d389a6)))) (q (q (q (w 0x6268800089ab 0x53a268c4f5029d 0x1414114414f89ee 0x13d62c084b68453) (w 0x139a25bc57d096d 0x159c11444e78ae2 0x139629084e48453 0x134a000c5530001)) (q (w 0x14e416144d38a72 0x13de28a84fc8587 0x191226ac51509a9 0xe2439244fd82e2) (w 0x1456192872e8a0b 0x1aea290c4bd0f19 0x14e622f81b702a2 0x3ac3cc45538e92))) (q (q (w 0x15c6194847a8acf 0x1b822bec0490341 0x145a2c0c007015a 0x18dc237464589c2) (w 0xce402383108c6f 0x6dc22f46bb867a 0x1172392c47708fa 0x135a397c4ad0372)) (q (w 0x1140d0478d852a 0x1e9e32282b48f33 0x41a3d4c20502ad 0xa7425747ab800a) (w 0x15d612585748f5b 0xf4231bc4470c6d 0x13c408b47af8636 0xa1415f47b18afe))))) (q (q (q (q (w 0x147c15847b383b6 0x1ede12582bc8f6b 0xf123dcc6450561 0x11fe251856708fe) (w 0x118239cc4450e71 0x10ec22187bb8366 0x1efe00d80088f7b 0x6ac22482c30aa1)) (q (w 0x1f0603281228357 0x106a3e1c0c90011 0xa1415e47c58766 0x81414d82be8f8f) (w 0x12a639784a88f93 0x11fa397c3050f79 0xf1223fc3e501d6 0x12ba3e5c0e707ca))) (q (q (w 0xca43a4423b8476 0x1f3e18e843a8f9b 0xe32207c347081d 0x1f46394838d8716) (w 0x150a3e9c447093d 0xafa3eac44b058a 0xb8c23b47d78416 0xbb423c47d985ce)) (q (w 0xc7c18742ed88f6 0xa8c10381568fb7 0x1134181843a8fbb 0x1f8610582c08fbf) (w 0xf5a3e9c48b0fa5 0xa7414047e38616 0x1f9e11682208fcb 0x192a3f4c2830502)))) (q (q (q (w 0xad23f5c2eb05e2 0x1d6420e47ed8a2e 0x160605785808fdf 0xaf406e869701bd) (w 0x1f163e287ee8d2f 0x2da22ac4550e51 0x27e06e80df013e 0x1c3e315870f0561)) (q (w 0x10ec22183290f75 0x137626e857e8f77 0x170e1c583230b85 0x832144c2890561) (w 0xc7c1e8420d835e 0x115c25547f18652 0x11fe147847e8fe7 0x67a3fac06d0241))) (q (q (w 0x18c00447f78366 0x114c25547f980d2 0xb2c22887288ff7 0x1ff6022833a88a3) (w 0x135a29fc53f0821 0x9f20f4c1e903da 0x80c32747ff853a 0x200614e82bd057e)) (q (w 0x1882401c3090675 0xd4436a46218602 0x1fac1c682ca86a3 0x12c090438d8896) (w 0x1d2418f85388dab 0x21e04380328a73 0x117222ac2c908a9 0x11a415a48058592)))))) (q (q (q (q (q (w 0x188c28b84150936 0x15fc2bd84e10cbe 0x1146336845088d3 0xb1417287eb0d75) (w 0x19e605d86788fd7 0x9ba403c3b70cd9 0xca423b480989be 0x6dc255480b8596)) (q (w 0x203e0368122901b 0x1672408c0eb0789 0x6641414813827e 0x3b407884d4902b) (w 0x96c14982b081e3 0x7740ef84d084b7 0x3bc07984d2902f 0x7740ef814e81df))) (q (q (w 0xa04116828281e7 0x206e03381d69033 0xa0240ec20103a9 0x5940ec481f8332) (w 0x8b425648218e46 0x1cfe1c5873e9047 0x20961eb80ad07a1 0x209e1c5838507a9)) (q (w 0x110c21e831f0619 0x20ae1ae841c9053 0x81c416c2630581 0x20c613082bc905f) (w 0xcec19e831d0e99 0x20ce03781d68e9b 0x9f241ac17102c9 0x46241bc2810156)))) (q (q (q (w 0xcf241cc0e70812 0xf5241dc2d500d2 0x8c4110483d87e6 0x2106222846e907f) (w 0x210e05380190011 0xaa2422c503038d 0x5fc37c4847845a 0x212605380088df3)) (q (w 0x20840b281510345 0x212e41080490de2 0x1fa2426c1a50dc9 0x5bc0b2484f832e) (w 0x214e0a3862490a3 0xa0414182990441 0x215e194846090ab 0x1fde22187f70875))) (q (q (w 0x110a42cc0fd0241 0x157c242485b860a 0x157e10d8242890b 0x1cb242ec1b908c1) (w 0xb9c19e42d185a2 0x17f21abc3570e4a 0xc7c22147258916 0x17c279472d887a)) (q (w 0x16cc09b858a90bf 0x3942da41378bbe 0xfac20848618b9a 0x2196227843c90c7) (w 0xa02235c4c708d5 0x2176396843d10ba 0x1eb227fc4d309fd 0x48a433c44507b6))))) (q (q (q (q (w 0x302434c0c500ee 0x6c0b240c181f2 0x63c435c1d503a6 0x74c02187be90db) (w 0xa0441b87bf83aa 0xf2c1c3837c90df 0x21ce1bd83a490e3 0x2229fc53f0931)) (q (w 0x2bc1ec487581f6 0x21e6119827c90ef 0x21ee0b9816f03a5 0x124a43ec2a10d65) (w 0x19240d987318e62 0x64c229843c8c93 0x63c390828090ff 0x21e611588789103))) (q (q (w 0x17c2248c7310921 0x1742398c349069a 0x113c35348838d12 0x221e1d885a4910b) (w 0x1742444c75908f9 0x112c23c488b87c6 0x223e03b81d4911b 0x223e447885103a5)) (q (w 0x1b22448c2a7057d 0x88413f46c981ee 0x13400448938dae 0xf8c1f585fc912b) (w 0x22662458598912f 0x3ec09080450501 0x106c3af83fc9137 0x484421827e913b)))) (q (q (q (w 0x25419380509087 0x226c4214095811a 0x3741c780d4864f 0x1bea014c0c50052) (w 0xca422e407780ee 0x12b42558199071f 0xaf237dc23710f2 0x5d406a48438532)) (q (w 0xa6410f827a9137 0x73c0f881f702ae 0x227e0b781d684f7 0x110a450c1991051) (w 0x21ec0ab48a38332 0x1b0a452c29b0532 0xff2054c0070152 0x1562453c2c5058e))) (q (q (w 0x229c3b14559912e 0x12ac1c784ac914f 0xaf2454c237071f 0x206a37dc2990df6) (w 0xd9c165481b82c2 0x7c0eb48ab86c6 0x7d40ab48ad8032 0xfcc1fd48af83f6)) (q (w 0xfee1c883230cda 0x68a458c3470825 0x21ec459c1d7008a 0x22d60b9816f02a2) (w 0x1c4245bc29d0575 0x12ba11dc44b0476 0x10621fdc4ab07f6 0x112c25548b98eb2)))))))) (q (q (q (q (q (q (q (w 0x22f617d83c69177 0xcea45fc3e10b6d 0x94c3d348c1860a 0x166a461c14b0996) (w 0xb241b748c58762 0x1dd433048c7858e 0x8243d448c9858a 0x5dc0b881d68f53)) (q (w 0xd5e16283569197 0x233616283110c29 0x233e1ed83d50ab1 0x4d42c2814d0b71) (w 0x5360208050826b 0x1352468c3ef0e95 0xb2a469c52700b6 0x6dc28a48d5891e))) (q (q (w 0x21c605688708a2b 0x59209ac135026d 0x10243cf41378042 0x1cf625d873c8f3f) (w 0x1cea289c4b90a25 0x3143e0473b8976 0x1dde203877691af 0x1e923e5c4090f95)) (q (w 0xbac3f547a58816 0x96e25c825a85d7 0x1d323f5c4c71161 0x55437d474d8716) (w 0x22160a888848df7 0x2a2014c1530051 0xc3ab40a981f2 0x1d5e25c876881f3)))) (q (q (q (w 0x141a207c4c7081d 0x100c3f54507897e 0x1f4e26087d28ed3 0x213a3f5c5c30e99) (w 0x14014484f800e 0x103e201840e8053 0xc42458c1b308b9 0x181246cc04b079a)) (q (w 0xa5c28348db825a 0x237600f81228a0f 0x1b123d5c0030f55 0xd242cc48df860a) (w 0x6cc0d148e18be6 0x55a471c439009a 0x1340cf48e58546 0x17aa473c43d0876))) (q (q (w 0x48a474c5910696 0x1d400448eb80d6 0x23be147851291db 0x23c621e872d08c1) (w 0xb5a21bc2fb086d 0x11d421d48f3858e 0x2c41c280da91eb 0x29408248f7816a)) (q (w 0x23ee195805091f3 0x13f60eb84fd0679 0x1fca052c0a504fd 0x2123f9c4570922) (w 0x122c308408589c6 0x23f617f874a89c7 0x20dc140804b0209 0x40443b827e8097))))) (q (q (q (q (w 0x23fe0cc886e90ef 0x1cf2267c4cf0e79 0x554454490189b6 0x240e24884aa9153) (w 0x141628288710959 0xe3c48188050925 0x23c40db843c900b 0x24160f38584836f)) (q (w 0x15be25c856f0a25 0x15ba3dfc1010f7d 0x17041f586a1050a 0x1a5a483c5b9053a) (w 0x1a5e160841b02ea 0x9fa484c21b0489 0x107c350490b853e 0x243e0c78836921b))) (q (q (w 0x74a488c29d0955 0x1372489c15902fe 0x4fc2c149158986 0x130c31749178286) (w 0x101c20485b49233 0x247605d85a89237 0x213248fc35f08f9 0x7160e481c50072)) (q (w 0xaca426c17302ad 0x4c4158492183ca 0xcac230492384a6 0x1f0e06187c28657) (w 0x22617780890065 0x161e2e485870bc9 0x1e9a2e4c63f0c0d 0x7f415f463f84aa)))) (q (q (q (w 0x249610182be8f4f 0x4620b0c16103ad 0x1122493c0f500aa 0xa4c3c644498aa2) (w 0xc9e193811e8527 0x110a2a8c1b910dd 0xeb43c3430b8616 0x46008815e8f0f)) (q (w 0x20920afc3e10825 0xc143cb478d860a 0x202640484f49253 0x101620281390f71) (w 0x24ae22683010881 0xc0e22683030881 0xf1a496c35d083d 0x75a497c4a50866))) (q (q (w 0xd340af493180a6 0x2fc266415f8976 0x24d61a787749267 0x8b6116822b0d15) (w 0x20d249bc2ed07e5 0xc943ba48358036 0x24ee33a84189273 0x106c20e83bd1155)) (q (w 0x5ec44688b4927b 0x24fe1f184dc911b 0x11ec35583290595 0x95c0ad82428653) (w 0x24ce05e89329283 0x6140ae815b0425 0x16c26942138302 0x112c23d494380ba)))))) (q (q (q (q (q (w 0xca61c58328928b 0x107420d89390fa1 0xd6c23e493987e2 0x2526336841a928f) (w 0x1b12277c4ef038d 0x252e22187050092 0x22324a6c18704d5 0x10a4165488d83f6)) (q (w 0x2406480851c8853 0x1c224a7c18f0d6d 0x6c4154495183c6 0x75a4a9c27f0506) (w 0x75c2e3495580f6 0x14c0ac81c112af 0x7ac15a495983b6 0xe9c06d495b84a2))) (q (q (w 0x257e0ac855c92bb 0x165a4b0c07b03b1 0x1cc6398858d068e 0x7524b1c3490bd1) (w 0x9642d041f383e6 0x174469496584aa 0x20e41b9837f0626 0xb6c1ac83c5078e)) (q (w 0x137427a862d0a6a 0x17607383e30f16 0x1f6a1e2c2550561 0x163a3edc04d0872) (w 0x1702469c59907c2 0xf9c29348bf917e 0x9543dc43e987d2 0x259e27888388f73)))) (q (q (q (w 0x127c25183190355 0x14d418983c68357 0xc4e1ef878b09ba 0x41600180050209) (w 0xc6626281e50c7d 0x35a251c21b0a6d 0x55a4b4c38b0726 0x25ae0bb81af835e)) (q (w 0x16d62da89270b19 0x249e0aa82a3071d 0x1702482c9050b7d 0xa8c41848db91b6) (w 0x54c0aa820e92db 0x4b40a1858492df 0x25ce14d892492e3 0x4ce09c81330b41))) (q (q (w 0x4e6096813f0b35 0x160a4bac3b10b45 0x104c4ba83490762 0xa9449249778822) (w 0x25ee02a858892f3 0x167a4bec3b10b5d 0xd1c30f497f8762 0x1034208841312ea)) (q (w 0x25d609f85a28c3f 0x1ec24c0c13f0b59 0x239a430c85f10c2 0xd1c31748e78896) (w 0x17342da85e89307 0x1b3e27086ce8b6b 0x1fea406c80d071d 0xe243b647fb854a))))) (q (q (q (q (w 0x12b4257849308b2 0x114c24887fa88b3 0x222c2e74453854a 0xb0415287dc8923) (w 0x111c2bc47dd857a 0x222e1f588e08ff7 0x21620cfc717033d 0x18436a471780c2)) (q (w 0x260420789748dab 0x10c083440f8c5a 0x24c177803490b3 0xc7446c4975811a) (w 0x23ee0dd88fa91b3 0xcaa044c0130111 0x6f42c341bb8376 0x161e11988a88657))) (q (q (w 0x292229c15508a5 0x98c34b40a5814e 0x18e626486388d2f 0x57a201c4030f0d) (w 0x5543f9415f8802 0x101626584048f0f 0x18b23f9c40b10bd 0x100402e485f897a)) (q (w 0x1006261840280bb 0x2542201c4071179 0x131431f48a9898a 0x18de25d86368c7f) (w 0x235202ec12d00b9 0xfce1f984ad08aa 0x173a267c4cf0fa5 0x2e439948bd87ca)))) (q (q (q (w 0x18142ac856e8e67 0x154094883891ab 0x20e62e085990bfa 0x107a3bec77d0b35) (w 0x49c3be49518eea 0x106c1de87ee9303 0x261e0298122930b 0x17da478c1b911e1)) (q (w 0xfc420e498981d6 0x128624584a09317 0x25c42c881290b71 0x184e309860292e3) (w 0x263630481e70b25 0x263e14780e504d9 0x1612477c3e511dd 0x1df64c0877d0276))) (q (q (w 0xb02459c8b303a5 0x564378498183ee 0x3ac07285b69323 0xc143dd88249327) (w 0x265e09685b2932b 0x266616786730595 0x1fda401c0631005 0x66c185499b860a)) (q (w 0x26761f185dc8617 0x1ac24cbc145132d 0x1343fe46458c8a 0x1c2c0d887868d63) (w 0xc7c3a447fd91ce 0x239e35d8339058a 0x1c3e27085170e1d 0x208a49bc4a7126d))))))) (q (q (q (q (q (q (w 0xba406d48238462 0xfac2f342e585ca 0x258e4b1858e933f 0x162a4d0c3330619) (w 0x20724d1c1450286 0x102c2f4481d80de 0x17b248dc91b0b6e 0x16ea205c5bb0816)) (q (w 0x17b2204c5f70812 0x1c924d2c5f7080e 0x55a2b5c56b080e 0x16220c8c5410322) (w 0x18961588625050e 0x11740aa81b908b1 0xfc43b683770e52 0x12d431244598d42))) (q (q (w 0x173420385ce8c4b 0x17f420385f28e4b 0x269e1bd871c880f 0x26a63a583250fa1) (w 0x1ebc3b649ab8836 0x1ca43ce84588f5f 0x92c48444598d42 0xe643f849ad8172)) (q (w 0x11623f8c74b0fa2 0xe643a144598eb2 0x23f435049af8e96 0xf441cb83389363) (w 0x1a8420c840b1362 0x106c3a586a0872f 0x102c1cb83d1869e 0xc043a543978d42)))) (q (q (q (w 0x26c620e86a08603 0x26c24d9c74b0ccd 0x246c1e8c6a107a2 0xfbc3a74397872e) (w 0x102a48dc6a1072e 0x246c1cb86a10cca 0x12e0258442872f 0x1022205c3b7083d)) (q (w 0x3fc1934397872e 0x246e0a085828813 0x11423e0c0cd0f81 0x1cfc35049b58766) (w 0x190a39fc9b1134a 0x1cfc48649b1842a 0x243606388ea8e7f 0x141a4dbc871023d))) (q (q (w 0xe6c47349b98916 0x1e841cd86989377 0x1a6639f86a1083e 0x1cfe44c85070b31) (w 0xe5c16a80cd0749 0x1f8e07e87e29133 0x1a82204c409072d 0xb02205c6990816)) (q (w 0x5e4044469982de 0x31c32b865b01b2 0x102c3508417072e 0x5e600e83a48113) (w 0x26dc1d249bd8246 0x102c3508417072e 0x7bc4808852882f 0x1a82429c40b0682))))) (q (q (q (q (w 0x1b4c1cb46698cd2 0x4f44dc860a9203 0x214c30349b784aa 0x1d2a429c2550c16) (w 0x26e620586a1069e 0x16a24dfc41b0d41 0x19d41c989b70112 0x26944dc841b07b6)) (q (w 0x1a824dbc40b0d42 0x102c1a7874b0cce 0x26de4d289b70d42 0x1a84205835b0c11) (w 0x99c03e889e9383 0x79c3aa82c10b8e 0x181c2c984cf03b6 0x27041cb835d0c16))) (q (q (w 0xf6c33a83930112 0x26fc20586a10682 0x26944db85e11372 0x1a844d2834f1366) (w 0x65c41042678816 0xd943a887c4913f 0x141a4dbc40b0d42 0xfb445585970282)) (q (w 0x141e20586a107b6 0x106c4dcc3990f5d 0x99c4db86089383 0x26e64dc89be936f) (w 0x954429813d0e7d 0xb8c20b80c70b52 0xf6c1f687511156 0x99c20583970d42)))) (q (q (q (w 0x99c20586a11382 0x1abc3664853936e 0x181a357c2c1057e 0xd0435781db099e) (w 0x11c36144cf8816 0xe5c07f86d907b2 0xf6c26746d984ce 0x105c06383a10db2)) (q (w 0x26dc205875105c6 0xe5c35088530bc2 0x99c20589b904ce 0x26a422c44cf8c16) (w 0x133c1f887af06ee 0x1166133840b0d42 0xf4420586650d41 0x1caa133c26708b2))) (q (q (w 0x142c26f89090e66 0xe5c14785130ae6 0x1c9412c840707b6 0x1844271850687a3) (w 0x102c35083ed0eb2 0x11660668894880f 0x1a3420b843d0876 0x1d441718267072e)) (q (w 0x136c420840b0d42 0x189439f851d03de 0x12d44558407027a 0x16a41ed840b0682) (w 0xf4435083ed04aa 0x11643dd44078b52 0xe5c3468417087a 0x1d64171866f04ce)))))) (q (q (q (q (q (w 0x1a841f6840b0ea2 0x16a41e884070bc2 0x10fc07086f887a3 0x137c48480b9023e) (w 0xecc24c85690a16 0x9642b589bf074e 0x102c1cb86a1096a 0x1c943ae83d104ce)) (q (w 0x1a844d789be880f 0xf461e8840704ce 0x1bfc203c7050241 0xa0c0ce8008887f) (w 0x6406582670fce 0x3fc204811f0242 0xf461e889a5072e 0x102606680790249))) (q (q (w 0xccc18486d10245 0x19d41c387bb1132 0xd6c13383970836 0xd3c3a5840b0d42) (w 0xf44184c6a10816 0xf4606686fc869f 0x1d643e283930111 0x1eea044c6a10816)) (q (w 0x10c334875f061a 0xee41338123023e 0x2241cb80c70d42 0x19a41a74089869e) (w 0xe9400e800888b3 0x48c08f80430796 0xee41cb80c70182 0x3061a784590d42)))) (q (q (q (w 0x35c06e8235016d 0xc240608088869f 0x30622585428113 0x102a184c3250875) (w 0xf2e04486a11356 0xb8c20b843f1201 0xe5c35083cb0cda 0x22613380890816)) (q (w 0x1382133c13d1235 0x100c2fe43978112 0x16aa1e5c60f0be6 0x1ecc39d440b84b2) (w 0x168409385b2882f 0x105e20b873c88b3 0x22449180bb0c31 0x12d619185708933))) (q (q (w 0x67a191c3230f99 0x98c4c044cf8362 0x138e1b3841e89c3 0x141e26084c50bc9) (w 0x2242fa88870c59 0x177c09585b88a3b 0x112c176456b932e 0x18460a285dc8ae3)) (q (w 0x176a260c4c10c11 0x13142f34619828a 0x4f42cd46258972 0x170222cc4590256) (w 0x166e2f9860f0eee 0x107a334c1fb02c1 0x65c00446a18772 0x76c142886e8db3))))) (q (q (q (q (w 0x5042c246f98562 0x1be637c82b48dfb 0x1daa30cc6190bd5 0xfec3a447058112) (w 0x4ac37e47258896 0x23bc28685668dfb 0x14fe044853e8a1b 0x46a08bc089022d)) (q (w 0x22420a411b8112 0x10460448410882b 0x47208cc0890231 0x2240a4411d8112) (w 0xf1e04483c68293 0x104a1e1c0890785 0x2241e444138112 0x159e04486408793))) (q (q (w 0xcba196c0890659 0x224279432f8112 0x1906044869c89e7 0x1d5a316c0890c59) (w 0x2243bd469d8112 0x1cee04487948e67 0x13d2315c0890c55 0x2242bd44f58112)) (q (w 0x1cf6044878a8af7 0x12da2bfc0890afd 0x22431444b78112 0x1cfe04487b08c53) (w 0x18ba23fc08908fd 0x224408462f8112 0x1d7604488c28eaf 0x15e226ec08909b9)))) (q (q (q (w 0x2242b745798112 0x14de04485368adf 0x246231fc0890c7d 0x22448a476b8112) (w 0x1dee044892e8eef 0x187231bc0890c6d 0x22449f461d8112 0x1e56044885e8f17)) (q (w 0xc4a3d7c0890f71 0x22440443138112 0x1ece04489768f63 0xc6230fc0890c3d) (w 0x22433c43198112 0x128e04484a28cf3 0x16d23dcc0890ff5 0x22446a45b58112))) (q (q (w 0x1fee04488628f9b 0x2182367c0890d9d 0x22420748098112 0x19160448644881f) (w 0x11a2408c0891305 0x22438744698112 0x1c3e4b3857e8113 0x174a420c5250afd)) (q (w 0x20d40ea4853851e 0x39c08b483583a6 0x15e02b811a90bf 0x149a025c1990095) (w 0xcba1d5c3ab075e 0xca420f42cd859a 0xf7c209432f8f8a 0x13bc08d43af8686))))))))) (q (q (q (q (q (q (q (q (w 0x26c29143df80aa 0xd6427a409b8706 0x35a08ec11d0707 0xee4277c41b0d3e) (w 0x218e1dc869690c3 0x18a2443c1990e45 0xb341d24895830e 0x226616b83a4859b)) (q (w 0x185a461c31b1341 0x2584476461783ce 0x23b643883a491ab 0x113e21e844f10b9) (w 0xc32480c2330959 0x10447d4915863a 0x1aca020c33b0122 0x1494201487990f2))) (q (q (w 0x24661b983c891f7 0x115248dc74b0d21 0x189448d892387f2 0x252248dc5070d22) (w 0x19844a4492f89c6 0xfc43ea866c927f 0x141c49f86908fab 0x1fb2283c6251236)) (q (w 0x15408c4625872e 0x17262e485d28d23 0x1cce399885f0b9d 0x177c2d386a30931) (w 0x112c1fd44998a0e 0x10ec18d85428d47 0x2d605a80de8fdb 0x1fa06fc1990df1)))) (q (q (q (w 0x9542ed401b8036 0x246e0f7846e90bf 0x1cf20f9c19303e5 0x15dc1e34485890a) (w 0x25261af847a8aef 0x7fc43788a50581 0x1ed427a48a58332 0x258618283d88f6b)) (q (w 0x10423a9c753096d 0x7c4437496787c2 0x1e424bbc18f0536 0x1e4622384bb072e) (w 0x104a4c0c0af0441 0xefc2714983869a 0x24f44d0c66d132f 0x19263248878934b))) (q (q (w 0x11ba4d4c3e3078d 0x219e1a6898310ce 0x20124c1c2630575 0x26de0c7838f0462) (w 0x1ada4dcc1990e15 0x146a23cc4790aa2 0x11ec23b81db0846 0x154617d87528a37)) (q (w 0x15f613f857d04f9 0x1cda23cc94f08f1 0xec29147538e96 0x1d5c3cf809d06fe) (w 0x46400685250626 0x39439f857f09e2 0xb6e26e862d05b6 0xafc15e8173035d))))) (q (q (q (q (w 0x6be1c1811882e7 0xe0e25e83eb09b9 0x1d2a26ec0eb1351 0x15e2291c93f1246) (w 0xd943a845798916 0x1d5e1db89b486cb 0x178a2c3c5871009 0x18942d9479f8256)) (q (w 0xa64418494f8a0e 0x4cc2ef49b582ae 0x1e6e3cd84f48267 0x115e0a884570d4d) (w 0x160a4dfc21b0c51 0xc144a549c184b2 0x21f60aa887c9297 0x1c08085810d85))) (q (q (w 0x271601580da9387 0x5de4a281770c95 0xaf24e3c1d90b8d 0x8344a249c990f2) (w 0x1a8a0bbc70b02ee 0x5ca351c9450ae2 0x19e24a2c2bd0456 0x1d0233cc2530262)) (q (w 0xbce06a80d905e6 0x1142023c0471185 0x4921dfc3bd077e 0x170c1944451814a) (w 0x4c609881328653 0x1772099c3210299 0x141c2bf414d81ce 0x230e14b85de8e83)))) (q (q (q (w 0x1cc639888e90c05 0x10f2409c8130b89 0x7f416048e98332 0x1f43b086589397) (w 0xcec28a83fa8ec3 0xc7c45845158c2a 0x9fc28a88d90f5a 0xe3c0eb85410462)) (q (w 0xc7e14e89770332 0xc6e19f831b0679 0x262c20e82eb0cd9 0xcf2175c35b0cce) (w 0x9dc3df451580de 0x1eb641182208c2b 0x1152214c4291111 0x21f422e43f587ea))) (q (q (w 0xb5436e44559162 0xddc41e445d80f6 0x1fc420d46dd858e 0x222610389828fe3) (w 0x1bf42d981290b15 0x4c606781308dfb 0x1fea432c19510c9 0x12fc14447fb897a)) (q (w 0x12fe26489208513 0x256a25ec4bd12cd 0x130c29f44c9898a 0xb1616283228a7f) (w 0x1ee2191c45508b5 0x31c44c44558976 0x128625c84a088b7 0x1922234c4cb08d1)))))) (q (q (q (q (q (w 0x131428d44bb8542 0x146e0cc89b68997 0xaca044c4c50111 0x15e2159c2ab0a0e) (w 0x131c40844c58972 0x113e0cc844e898f 0x17225dc1550975 0x1ec0b0405d8986)) (q (w 0x19260ed89308af3 0xd841c2838d0ed9 0x10da1c2c98b0fde 0xafa1c6c3c90902) (w 0x20321e4c1f10e42 0xa941fb82bf0926 0x222c31644938ce2 0x49c2d347218c5e))) (q (q (w 0x208c0ab476d8272 0x118623085428f73 0x11da3f7c1b703a9 0x11343f6847b12d6) (w 0x2ec2d2444d8e5a 0x166e2cd85fc88ef 0x21aa315c2590c55 0x1c03f41938326)) (q (w 0x9542f2480d800a 0x12bc39c82ba9023 0xb6e1f182da8e73 0x15fa226c44d0181) (w 0x187e30f88238cbe 0x1612144c2550511 0x208a445c5bf03de 0xeec01948238a0e)))) (q (q (q (w 0x236606180b09163 0x248614382970bb1 0x1b1246ac8d503b1 0xc404f4931860e) (w 0xe2c2e1880a8063 0x177c0a085909017 0xd1c2ed41419346 0xd1c2eb495b8bca)) (q (w 0x314009812292cf 0xfc43ab841a92d7 0x25de455874e8eaf 0x15ba4c1c1390b71) (w 0x86c286498b87ca 0xfe41fb89768a1b 0x268e4b6815692ef 0x1df437e867b09c2))) (q (q (w 0x98415c49b792ee 0x1df410781570546 0xc4336420f8dfa 0xfdc0a982630eea) (w 0x114c249403187f2 0x1bf4018820f02aa 0x1ad2018c9b70efa 0x1c242f1420f8006)) (q (w 0x124e42084028573 0x35a3bac2fb0659 0x1caa11ac0dd046a 0x13ac28789090aea) (w 0x246a275c4ed09b2 0x8dc48045758696 0x18bc1f18962846f 0x21423848418c5a))))) (q (q (q (q (w 0x1682042c2df05c2 0x83a170c5a7028a 0x1f40ec88210042 0x14c4af85ca841f) (w 0x191c3b9824708e3 0x141c27a83590a16 0x2ec206813112ca 0x1fec2f347738b42)) (q (w 0x141c20a83410c96 0x1fee20681310762 0x191c123890908e1 0x11c605d83590a16) (w 0x23042c588250ff1 0x17944ad8149060a 0xd041ed84230ff6 0x15a420a84110936))) (q (q (w 0x1dcc2ee84710a8a 0x4c44b283b10a0e 0x13d20a4c5a1081a 0xb7404d44238a0e) (w 0x344123800f00b6 0x142c323811701a6 0xc5c211835909ca 0xec428384150822)) (q (w 0x208c05d840d0262 0x25942d081490b8e 0x26e4cb8750801f 0x30622587cf0181) (w 0x3463e288c90ea1 0x1ec2069c0530cad 0x182a098c5370426 0xa5c3054149888e)))) (q (q (q (w 0x10b4178865285bb 0x1d444f42f18856 0x211c40f43178006 0x14941e34415902a) (w 0x10ae0f286248847 0x106a216c8f10879 0x1fba238c41d126a 0x126e0cc870d03fe)) (q (w 0x55a272c15110d9 0xb043aa87c902f6 0x124c2f5447988f2 0xd943a744938c02) (w 0x1143f443658f8a 0x10b40db88fe8a6f 0x8ac15e442d8332 0x79c1ef422b8442))) (q (q (w 0xf7e14287b683cf 0x72410981310e76 0x84e27a8503038e 0xa141258131048d) (w 0x84c0ed82bf0582 0x266a098c4f50a16 0xd1429342139296 0xeac316862f07ba)) (q (w 0xd162bf865f075e 0x9760ef825d0c49 0x20821d5c37b12c1 0x66e038819b0006) (w 0xebe00f80190ab9 0x1c421eec3470705 0x1d3420f4545926e 0xbb41fd847a8ad3))))))) (q (q (q (q (q (q (w 0x18be0c7887c87f7 0x191e19f804d0d69 0x20d227ec4fd08f9 0x4bc02b447388e6) (w 0x4be147856e80af 0x110a386c48b0f21 0x25943da471185ee 0x9aa283c5a10a0e)) (q (w 0x137c3a6c55f1226 0xb823b9c21b0a16 0x1f0436d47918556 0x4e448b86db8e2e) (w 0x130c44a47b18b4e 0x1bfc0b685ab0b3a 0x38409185a70436 0x48407d859f0092))) (q (q (w 0x5b63e0800900c2 0x3ac3eb82850945 0x14ac1d382cc8b3b 0x16b41a3857f081e) (w 0x1b405685a30b3a 0x167c091811f00a6 0xf8c0b686c90196 0x1e442d084c30272)) (q (w 0x4e63d885a50b4e 0x5b62aa853b10cd 0x16dc2fd81e70b1d 0xafc4b786e283cf) (w 0x13cc072897a859b 0xfc41c243e38e7e 0xca175c2eb127e 0xe9406d82e5002e)))) (q (q (q (w 0xb9629c833a8067 0xf52093c1270b51 0x12e4305438587e2 0x12e61ad833a881f) (w 0x45a207c523081d 0x103c35244c389d6 0x13ae14e857c881f 0xafa2cec6930af9)) (q (w 0x103c26045a38412 0xd742b4882a881f 0x18ec08381208983 0xa2c10b826c8ad3) (w 0x9b63b3874a842f 0xdac19745ab8836 0x82441645fb8416 0x1a9605c83a48c77))) (q (q (w 0x1a12371c9bb0f39 0x1c342f2476781fa 0x253a2f2c5e70bc6 0x1e4638985b31116) (w 0xa3c2d980e50945 0x116437e89a50bce 0x6ba3d8c40f0ad6 0x172a0d7c40f00be)) (q (w 0x1642c447b18f62 0x86c0e1879a8f6f 0x17b23cdc40f137e 0x18b23e7c59300b2) (w 0x103c1d8862b0e36 0xad620782b48e37 0x1042157c40f055d 0x103c24b4411881e))))) (q (q (q (q (w 0x11be207846e892f 0x129224fc40f093d 0x103c23644a5881e 0x104e207841288db) (w 0x13ca158c40f0561 0x103c31644f3881e 0x1cee207873a8c5b 0x13d21cbc40f072d)) (q (w 0x103c2bd44f5881e 0x1cf6207873c8af7 0x12da2bfc40f0afd 0x103c31444b7881e) (w 0x1cfe207873e8c53 0x1dea23fc40f08fd 0x103c30e477b881e 0x1e2e207878a8c3b))) (q (q (w 0x6aa3d7c40f0f5d 0x103c3f941ab881e 0xc4e20783128faf 0x128a3d9c40f0f65) (w 0x103c36744a3881e 0x1fbe20788088d9f 0x1472322c40f0c89 0x103c384451d881e)) (q (w 0x1be620786f88e13 0x1892382c40f0e09 0x103c4df4625881e 0xf1620783c48fe7) (w 0x1542387c40f0e1d 0x103c06f4551881e 0xb6e20782da81bf 0x1c8208ec40f0239)))) (q (q (q (w 0x103c2424721881e 0x1fe62078840890b 0x1ed230fc40f0c3d 0x103c2ba47b5881e) (w 0x1fee20788948aeb 0x212315c40f0c55 0x103c39c4085881e 0xae620782b88e73)) (q (w 0x124a12ec40f04b9 0x103c2154493881e 0xd1620783448857 0x5b2098c40f0261) (w 0x103c1f1416d881e 0x103e12a858a87c7 0xe3204dc09b1279 0x2674201438d85f6))) (q (q (w 0x11e60ff84789013 0x181235cc1510d71 0x1c4369482392fa 0x15fa038c121023e) (w 0x1aca412c3e511f6 0x1dc43a484182e6 0x22038c07101ee 0x1dec137484780ee)) (q (w 0x9be07583e5051e 0xd262ed83490eed 0x17322a8c5510bed 0x1dee2eb85d1098e) (w 0x4ba433c21b0ff5 0x28c1a7486d87d6 0xb8c177865d074a 0x31c2e1866d07ee)))))) (q (q (q (q (q (w 0xb241c982f28147 0x19761f0877685e7 0x128a22bc1b508ad 0x115c3c3487581c2) (w 0x222e1fc82ca88af 0x5162e581450ba1 0x178444ac2870945 0x3ac2fa489f9312)) (q (w 0x3643c0896881d7 0x39c0d743938726 0xaba3c0c5bb0256 0x1b9c142825103be) (w 0x84410a821d04fa 0x11ec30442af82fe 0x76c0f284450682 0x261c0e385510eea))) (q (q (w 0x12dc29485030dce 0x90c0ae89410782 0x1cec05c84f50a16 0x3a448c452984aa) (w 0x424086840281d3 0x123414882290f6a 0x3a412a857b0a52 0x3a639e853505f6)) (q (w 0xabc141800b0d11 0x1ed2005c21102fe 0x9fc1e182850216 0xe3421b80e10902) (w 0x3a42e982110016 0x181c17d889f04aa 0x147c1e082ab0f02 0x153c39e853509ea)))) (q (q (q (w 0xf6c39c400b896e 0x3a625b877709b6 0x90a084c1ff0d45 0x472008c2450022) (w 0x25dc3b6410b8f36 0x177a086c1130efa 0x476170813d027e 0x4ec2c5874b09c5)) (q (w 0x4741fc85a10cda 0x99c3a5892e8453 0x8a608e83f90452 0xabe2c7813b0b49) (w 0x25dc170c13b0b25 0x1e3c04642fb8b52 0x67c4148492811b 0x48c36480e100d6))) (q (q (w 0x1b4c004880f023e 0x1b6c2fa87c112f2 0x204c3cd8130871b 0x4c40fe81d48263) (w 0x38402488830172 0xe3403081210246 0x260c1ed813f0f82 0x4e4114810d05f6)) (q (w 0x4ec2d3410d85f6 0xbec08689170b22 0xaf425d864e821b 0x1802114c5d1053a) (w 0x55c341845310ce 0xbee24e826304c2 0xa8c0ab869f1135 0xbec15e82c1054a))))) (q (q (q (q (w 0x31c08f80e10452 0x5d44584229821a 0x1a7c06a80d912d6 0xa8c4b880c7023e) (w 0x50408682bd0582 0xbee0a18588854b 0x86c3fd81430b29 0x171c32a80e105f6)) (q (w 0x55c33d84530976 0x8a4152826304c2 0x50e086814112e2 0x43444580a30ca1) (w 0xc2051c14307ee 0x50c051810d1192 0x432018c1430cda 0x2392051c0311342))) (q (q (w 0x50e3d3867b09c2 0x13440ad81e10391 0x61408581151266 0x1fcc281828d0516) (w 0x50c2e284f50946 0x4b430185d101ca 0xf6c3d9410b9002 0x50e10d874c822b)) (q (w 0x786490828f0bcd 0x50a114c0710b8d 0x24720a1c24b050a 0x24842e5428b8772) (w 0x19d419e41e183c2 0xe1c33a428d86ee 0x17fa152c471083e 0x140c27a42fb8eee)))) (q (q (q (w 0x21121c6c5c70b92 0x68a21bc4f50f9e 0x128a0d1c1d50792 0xa7423c43c981ca) (w 0x16f223cc1ff057e 0x16fc2e08637085a 0xe5c0b644818b62 0x18cc2c2848112e2)) (q (w 0x76c0ff81fd0b7e 0x46a0b6c5b90b62 0x147c1ac82b50c92 0xc1418489288903) (w 0xd0c20943098e5e 0x127603281248687 0x59225dc3050e3d 0x55a26dc55d110e))) (q (q (w 0x66444388811032 0x15761af883a8a53 0xf1a2c2c3b10c59 0x1fcc292817f0e22) (w 0x3ac2fa857f0926 0x5460a881928b4b 0xf8425e853d093d 0x77411284d68327)) (q (w 0xd1439d87b504ba 0x52e0a582530eba 0x8962f8885f0855 0x1aba129c3190c11) (w 0xfc43f8425d83fe 0x306060823a8633 0x1ca211dc19d0e15 0x30422643458fb6)))))))) (q (q (q (q (q (q (q (w 0x10ae0fd847c8183 0xec0d684d30891 0x129404e800d062a 0x45c3e583c70222) (w 0x13a429984e70cfe 0xee1f285170a32 0x171a04ec54d084d 0xba41d2411181be)) (q (w 0x6b61dc865b08b6 0xba63a783f90839 0x113a18ac1130ed9 0xa742ce43f990fe) (w 0xc5618a84988893 0x146a16dc12d05b5 0x44c3f7444d853a 0x1b144a5884a889f))) (q (q (w 0x1d41838003062e 0x1cc031897080eb 0x25443be44999262 0x19d21f7c66507de) (w 0xfbc1e9841d06ee 0x1cc03183070932 0x19943a240639262 0x1ce18384f90ea2)) (q (w 0xf6c19c834105f5 0x18c039830707ae 0x18e18383d9073e 0x1702039c6b90de5) (w 0x164a17dc5b90706 0x219c2c443078d22 0x15fc27886910b2a 0x219c2e943398b8e)))) (q (q (q (w 0x263c34d860e8707 0x137c1c185d50436 0x171c02180e109ea 0x18c081894b00ea) (w 0x16f443385b087a7 0x126610e824887df 0x171c4a583d307dd 0x3f408180e100ea)) (q (w 0x1e34004406380c6 0x1640e3407580c6 0x97c26843d383c6 0x96c30e8625052a) (w 0x1fb212fc3970a2e 0x1d214ac35b08ea 0x237400443ef9252 0x12f6418817288eb))) (q (q (w 0x74c12581590485 0x9c4142817f0576 0x86c28485110e56 0x149c17e84d484e3) (w 0xc4c1e3800d06e6 0x39c387873f0e0a 0x22217ec57f0a4a 0x4b42d8408987b6)) (q (w 0xdce10586ae8627 0x134e4e083b10d9d 0x171a26ac48b0c55 0xf7c39d44e79396) (w 0x245a1efc21b0946 0x4e609f840d0272 0x1b24441875b0011 0x128a09fc7c104d2))))) (q (q (q (q (w 0x1744075828f851e 0x17440758130881b 0x54c4ba81fd0272 0x4e42d4813b0b22) (w 0xafc42682bc8263 0x4c4206860512f2 0xfc09f86db0f82 0x18409180b90242)) (q (w 0x4e42d4813b0b22 0x103415186048263 0xa8e103820302ae 0x4c4151808d12e9) (w 0x1f040308121007e 0x4ec2c8813f0db6 0x1692046c1390b52 0x1b4c40784a3021e))) (q (q (w 0x4fc2e880eb011a 0x16a409d85910db6 0x201c136408d8272 0x61437240eb925e) (w 0x13542ec410f8302 0x7240ae815b021e 0x88c1d38503038e 0x22c0ab841f09ea)) (q (w 0x1abc0ed82070406 0x41c029809901d6 0x2342d486770ad2 0x1b4408f408b8f82) (w 0x22045c7c10116 0x22c3e081318d92 0x105c22185d48117 0x175c2ec85550ada)))) (q (q (q (w 0x106c1ed83df072e 0xd041b583630e96 0xfc45380b901f2 0x48c07080fb0092) (w 0x18438b875b01d6 0xfe046808b0daa 0x1cea045c13b0b11 0x82417840f99382)) (q (w 0x1f1419783b71016 0x165a09cc35b0ca6 0xb842d4413f8276 0x166201fc03f04db) (w 0x43409782a38276 0xfc2e380710116 0x23420d83db0b52 0x234428682ae821b))) (q (q (w 0x22c174841d0546 0x171c08685a900e2 0x48a157c08d007e 0x128a170c10d073a) (w 0x18ac24484b3050a 0x47c05c890885e3 0xbc427a80e10a16 0x1652178c259074e)) (q (w 0x73c31b84410276 0xbc415186af03b6 0x18d4192813f05c2 0xabc1a083610b86) (w 0x22c08683b30e96 0x171c038808d0b52 0x6c40ea408b807e 0x7f403580eb0d9a)))))) (q (q (q (q (q (w 0x1c404589cb0f4e 0xfe046803f0b8e 0xfc035c1270b75 0xa144188840807f) (w 0x4bc2b785890117 0x16c2046c1290b32 0x1704097856f0116 0x106c05183db011a)) (q (w 0x174a045c03f0772 0x15fc292859b025e 0x25cc4da408d925a 0x20bc3378543011a) (w 0x106c1ed875f0136 0xee420f836b125a 0x22c20d80a3011b 0x55a045c03f0772))) (q (q (w 0x28e01f8889124a 0x25cc46d886d0625 0xfc131815712f2 0xb02086c08b0b72) (w 0xa9a093c10d0406 0x28c04589070fba 0xfa086c10d024e 0x1742093c157105e)) (q (w 0x434142812d0792 0x28c093808b0536 0x4361f584c48147 0xfc05182610fc1) (w 0x42e085803e824f 0x394085828f11b5 0x22c093812d0ba2 0x22c43685b88217)))) (q (q (q (w 0x49c3ee88da824f 0x28c130810b0b62 0x984421808b007e 0x22c4b8803f0146) (w 0x20b4131889a8117 0x22051c0a102ae 0x195432b80430c7a 0x193c01481568217)) (q (w 0x31c051810b0102 0x19c432a86570086 0xfc045896d0062 0x28c33b81068053) (w 0xa4038867b10d2 0x195432b8043018e 0xa601f808b12da 0x25e4038c0a30011))) (q (q (w 0x31c4b680290f82 0x22c32a86570086 0x25ac0434029807e 0x8e406c80d50776) (w 0x31c32b8755057a 0xfc13081530116 0xb040da80708103 0x195c02180c7057a)) (q (w 0x6dc1c640718caa 0x5cc0ed820503e2 0x1f4c2ea4087857e 0x128c2b685d9117a) (w 0x1a9c21e8609072e 0xa1415b81b90362 0x1b243468157010e 0x195c02180530012))))) (q (q (q (q (w 0x1c4131865501c2 0xfc04580290102 0xa1425185d280e3 0x21e0708053010e) (w 0x2102085c4cf02e5 0x1eac375864f0536 0x4c00280c70caa 0x21c32741278cae)) (q (w 0x195c32a80ff0cc6 0xa40408071024e 0x502014c03f0116 0x4c032802910c2) (w 0x50201fc0cd023e 0xa401f82350772 0x48c0098065019a 0xc414403f819a))) (q (q (w 0x17840a3859280e3 0xa403280818b52 0xfe0668123007e 0x19601f80290df9) (w 0xa4032802508b1 0xfc0354065807e 0x35c34a841a810f 0x21c06483b9046a)) (q (w 0xfc2b58065000a 0xa42b5403f8052 0x116404d86fc80cb 0x19da043c0650052) (w 0x1c5c133408b807e 0x162a064c7030caa 0x19542d4813b0e2e 0xfc01480c90012)))) (q (q (q (w 0x21e043808b0d1a 0x1844414800b0bc1 0x1fcc0bf85c70052 0x23ac0a2808701c2) (w 0x5040368619018e 0x31c0918029023a 0x177a005c029023a 0x514070800b112a)) (q (w 0x474063811f0052 0xd4c19d400b8052 0x2c03081228117 0xa408e8141018e) (w 0x24c0ba80348017 0x11ec1954035811e 0xee4040408f83b6 0x35e20f80c98052))) (q (q (w 0x2841d283350359 0x47c0218107015a 0x32413680c70cae 0x2c043803f01ae) (w 0x116c1bc80088087 0xfc1ae83671156 0x2861dc841f0772 0x4f42e5812f0bcd)) (q (w 0xa4174841d07b6 0x2262050c0a10b52 0x22ac00480cb06f2 0x1d2c1b3835d007e) (w 0x10c00580a106c6 0x16a409e85e08143 0x1d1c22d40c98052 0xd9c455874b0192))))))) (q (q (q (q (q (q (w 0x10c005803f06c6 0x1d2c02780348193 0xfc350841f076e 0xd74064403580c2) (w 0x2c02180a1006a 0x128a01ac06b0017 0x4ac2d840439326 0x26943d881e10086)) (q (w 0x2c0438029006a 0x13e28f84f4806b 0xa400580350df9 0x2e014800b0ad6) (w 0x171a01ac81d0b8d 0x3843f9406180de 0x21e10085c680d7 0x106c050c2d711d9))) (q (q (w 0x2c01f86d7125a 0x2cc11a80d9005e 0xee401f80090186 0xbcc455402f80ca) (w 0x107c13280090186 0xee401f80290836 0x22aa017c02f00ca 0x107c00480c312d2)) (q (w 0xbc016803f0836 0xa437e80650772 0x1162017c02908b2 0x16a2059c029019e) (w 0x30e03280b30d42 0x1e7c17b819d0885 0x39c2928825078e 0x176c3a885dd0afe)))) (q (q (q (w 0xf6c061835d06ce 0xbc4d285e70016 0x19405985a90b66 0x2cc2d4893d0052) (w 0xa601486fd00ca 0xa6014812b0b75 0xbe01f800b0262 0xbc07d85370241)) (q (w 0x2e00580290d92 0x25e4327878902ad 0x2644124402992da 0x13d4279850b00a6) (w 0xfe26b83e8805f 0x18b2032c18f0b8d 0x3c2d940898112 0x1be42e3400f8bbe))) (q (q (w 0x30e29485c68167 0x542064c0df0b61 0x228c2e340cf83e2 0x366142887481af) (w 0x32206fc1f509c9 0x7bc20740c98512 0x171a083c2b30562 0x24cc268411d83aa)) (q (w 0x7bc1a68566824f 0x15141c4883c8253 0xfd435185710596 0x4be27f818c8257) (w 0x4c61f4829103d1 0x17b209dc4930be9 0xfa41a1413d8aa2 0xa440a784d70586))))) (q (q (q (q (w 0x10041d481aa827f 0x122c1f0865d0a42 0x14ec2ec85cf0b9a 0x6aa0a0c3970ada) (w 0x197429083a9075a 0x5161cb856d07c2 0xb2a0a3c2870789 0x164a0a7c3530d1e)) (q (w 0x5462ff85a9134a 0x112c32582e70e91 0x6364d2896482eb 0xfba0c7c66d1275) (w 0x19c2e341ab8682 0xd5c29c84b880cf 0x3cc12f41ad86b6 0x96c02d8943099a))) (q (q (w 0xaca02dc3970a2e 0x14c08c41b581e6 0x6e60f682b4836f 0x7862e7865d0bb1) (w 0x6e20f4c9670b99 0x138c3a841b984a2 0x9bc2f741ed8836 0x7d60d888b283df)) (q (w 0x19fc29a850f03dd 0x80603784c083df 0x80e20e876306dd 0x121c241838106e9) (w 0xf842458454840b 0x8d62fb860b0c12 0x11b2128c1130d51 0x95c212855f02d2)))) (q (q (q (w 0x10c4304821709a2 0x1334000852f040a 0x86c3f981a50316 0xe5c2aa83c10946) (w 0x137c2bd856109b2 0xb6c2fb400189ea 0x1cfc05e80bf0002 0x2c2ff860704a2)) (q (w 0xe40d2812e8003 0x3425187f3017a 0x1cfc01cc4f10232 0x40de842f0afe) (w 0x1f5c2f6412f81ca 0x14c4210820482d3 0x3b4078c0f10a8e 0x2fc1e08561085e))) (q (q (w 0x86c000821302d2 0x62e09785c70af6 0x157c113894109a1 0x62c0d785ec834b) (w 0x4bc2e380010426 0x89c4a0810e8003 0x2f405f81c30abe 0x1cfc08c84a30fe6)) (q (w 0x171c10d80010aca 0x15ec26c857f09e2 0x18a2000c00b025e 0x46402981d502fe) (w 0x86c072827109e2 0x13f2087c00103fe 0x219a097c35f00de 0x43c2e381130d52)))))) (q (q (q (q (q (w 0x4541eb410f8c0e 0x5640e988e30c9e 0x74a08ac24b0abe 0x9ac0bf81d50036) (w 0xdb408a868b050a 0x1f7c185812b0dee 0x44c2b2821b03fe 0x38408780cf0002)) (q (w 0x15ec26c83970a76 0x1f8200dc4f509be 0x1e9c14287730496 0x13d4000801b03fe) (w 0x130c01c82708037 0x7fc0de810f085e 0x3c2000c01b0002 0x3b407a821b017e))) (q (q (w 0x17da00dc57b0ac2 0x6c2e381690426 0x69200dc42f01ea 0x60408c89330386) (w 0x128c27884d9030a 0x86c2bf857b0fe6 0x43c000801b0b8e 0x4087801b0e7e)) (q (w 0x62e9800b0bfe 0xe4a00dc8df0e65 0xe94453803985aa 0xee439a889d054a) (w 0x24743358471011a 0x3b600081130172 0x13cc07080530035 0x15fc27880ed0e7e)))) (q (q (q (w 0x199c3ce872e8037 0x44d783050876 0x19d401c83a481e3 0x107c20d82a506aa) (w 0x448e82010772 0x159439f40398172 0x3c6078803901eb 0x15941dc892d060d)) (q (w 0x84c2e38001123a 0x1cfc078857f09e2 0x3c607882130aca 0xbbc1718873069d) (w 0x107c3af88c706de 0x448e809b0772 0x268c230410f8172 0xee43af84e1019e))) (q (q (w 0x26940464115923a 0x15940d785b50257 0x44c48e81150b8e 0x15fc278810f0002) (w 0x1f1c13540f181e2 0x92c0ac81d902fe 0x136410d89090492 0x14c27a84df0af6)) (q (w 0x39439f411589e6 0xd92072c5d301e2 0x3c600080e50fbe 0x193a0b4c68b0b8d) (w 0x227414a82f3110a 0x24744c283b9083e 0x30400080f50172 0x2c072801b01e2))))) (q (q (q (q (w 0xe410d802e8037 0xbe2e980630036 0xbc2e9810f0229 0x14c260402f8016) (w 0x3b400084f307c6 0xe6005802f0b8e 0xbc2e3810f089d 0x4e4017c00b0072)) (q (w 0x247422740398002 0x344175825d0b8e 0xe60008039005e 0xe43be82eb06e5) (w 0x4089802f01a2 0x1594076873e805f 0x247201cc00b005e 0x4089873f0256))) (q (q (w 0x268a072c02f0aca 0x138446383fd0cf6 0xce420d841f0ebe 0x439f891d0516) (w 0xbc2b280390036 0x7bc2f9401b81ca 0x2c00d40398bd2 0x6c2fd80008037)) (q (w 0xe4c00b83a481cb 0x24fc44e838712d2 0xa2c48e841b0cc2 0x6c2b2873f0172) (w 0x2c0728001005e 0x1bc0fe81a28003 0x6e00085ba802f 0x4da017c0e10fea)))) (q (q (q (w 0x20cc273870102de 0x3960de806f03fa 0x84a076c3db0eed 0x5bc0ab40e581ca) (w 0x75c0f984e70eaa 0x3c60de806f03fa 0xbdc1a088030fed 0x15fc29284dd0f16)) (q (w 0x16e400080f10b62 0x39600080e50b6e 0x2e401783df0ba5 0x642072c0e5101e) (w 0x5c3d388b50466 0xe0c2e384e700de 0x5e0728607005e 0x2312017c86d0b81))) (q (q (w 0x55c3b5802f12da 0x7fc0f881f70c66 0x128c2e38285057e 0x11d4393406f90ce) (w 0x39632c807d0ec2 0xa1408f89ad0579 0x86c433894d01c2 0x3d636f801a81e3)) (q (w 0x1e2c14281090c65 0x171c2d885b70086 0x42d8802f0002 0x1ff4319878a8087) (w 0x6f400085b70b72 0x42423f85c08213 0x137c2bf85250086 0x16c41cb856d09ea)))))))))) (q (q (q (q (q (q (w 0x407a85b70b72 0x264c0374043802e 0x181c00085b90b62 0x10e07a80170086) (w 0x1be0cd83d10011 0x1bc07280031095 0x1be32c807d0ec2 0x110c17b84dd0bed)) (q (w 0x15fc2928453033e 0x1f62ff806f0ba6 0xd34084c48b0289 0x173c2c481e10bb2) (w 0x21b42fe410f885e 0x18240af860a8227 0x36408f41158b26 0x92412580b9057a))) (q (q (w 0x42206cc21b0abe 0x197c089811508c6 0x10bc087860b0afe 0x5c07a804300fa) (w 0x17d423f8604802f 0x149403e80170ba2 0x15b427a84df0afe 0x5e07a8043072e)) (q (w 0x171c03ec0f10ba5 0x181c27a850b09be 0x5c03e860681eb 0x137c285806f0b8e) (w 0x39200bc04309ea 0x10e32c820f0092 0xb043aa888d02ad 0x1cc2024c7fd03fe)))) (q (q (q (w 0x1be30f8777121a 0x1f6185868d108d 0x21410b81a7007d 0x384029843708de) (w 0x47c091898d0b26 0x1a3400480cd0f82 0x15541a384f509be 0x15fc32f8769072e)) (q (w 0x1da41ed87e3098e 0x171c2f6860902b6 0x142c2e980d900fa 0x6c2bf84f50cbe) (w 0x12201fc5ff002e 0xbc2dc404988ae 0x21602480010b62 0x33c0ff87551121))) (q (q (w 0xe9c1e78178819f 0x1f04390811f0246 0x33c3fb8009019a 0x101a024c0490d1a) (w 0x17fc042804901fa 0x47a01fc017007e 0x1bc065849100d6 0x1dc414817f0012)) (q (w 0x5540cf40498336 0x25fc3bd406b8216 0x1ac21f882880df 0xfc00d804900ef) (w 0x16c2024c5ff002e 0x502017c001005e 0x7fc16082bf0286 0x142c0608463085e))))) (q (q (q (q (w 0xbc03b84f509be 0x1434302402f8182 0x30401785d10bea 0xbe00b803f0092) (w 0x3c42e38767108d 0x13d426f850b0ba6 0x401786070b76 0x5c01785bb0152)) (q (w 0x34c3ba403f8002 0x173c2e681e900de 0x14c3ba85f68093 0x14ac1a381590de2) (w 0xf7a037c6090afe 0x1e8c34280b901c2 0x3642e385ed00de 0x15fc295804901e2))) (q (q (w 0x16ec27a84df0a16 0x5c01f80010c0e 0xb02000c5ff005e 0xafa00bc1ff111e) (w 0x5640ff801703ea 0x174c07880d90b8e 0x137c28586070036 0x6000802f09ea)) (q (w 0x195a00bc0390b99 0x1562017c65510b2 0x10443b583db0356 0x1eca01cc57f0cbe) (w 0xfe390897d07d6 0x171c0ff807310d5 0xfa024c17f030e 0x31c051406f8cbe)))) (q (q (q (w 0x25b4039c02f0caa 0x1de229801b1272 0x20a2042c7831365 0x1fcc05c817f0f46) (w 0x9642e989891212 0x2143ab84f50a16 0x400d80770b52 0x142c078860680ef)) (q (w 0x3d2042c4f509be 0x10e00d83190086 0x181a051c9ab05d1 0x17dc4c485ed0806) (w 0x149405183db0ba6 0x1dc18c80430afe 0x19bc21e40438002 0x155c1b887430e9e))) (q (q (w 0x86c03e806b0c16 0x6c2bd85610ba6 0x182a03bc0010086 0xe5c2b685d311de) (w 0x1de02180770bee 0x1c3203ec1fd0b8d 0x1824303860b10a6 0xd9203bc04300ee)) (q (w 0x34412e806b0606 0x1abc3aa807280d7 0xb143a78295110a 0x400d806b0f8a) (w 0x167a035c04300ee 0x91c20582590092 0x14c0e181230172 0xdcc0ed84370b92)))))) (q (q (q (q (q (w 0x34412e85c70d5e 0x4e427a850b0a06 0x2b422d40498036 0xbc32a83b9000a) (w 0x12400d81391192 0x2143db85c8805f 0x1abc1b985c703b6 0x140c39e801704ba)) (q (w 0x12400d813909ea 0x1dc000806b005e 0xac1a740018086 0x6f40b14017818a) (w 0xae0cc85c68037 0x171a017c07b0b8d 0x7fc2e3404383f6 0x1ae0de81a08093))) (q (q (w 0x171a039c1970b8d 0x7442e3407783ee 0x20e0de808280f7 0x171a042c1cf0b8d) (w 0x7342e340a383f2 0xde0de80368153 0x1602060c7230b8d 0x20842e340cf837a)) (q (w 0x34e41985c681a3 0x171a06cc84f0b8d 0x1bec2e340e58a82 0x3d643785c681e3) (w 0x171a07ec8af0b8d 0x22842e3410b90f6 0x44e13d85c6821f 0x171a095c8ad0b8d)))) (q (q (q (w 0x5842e341419196 0x51648785c68287 0x171a0acc7bf0b8d 0x6f44b7415f845a) (w 0x58e0de879882c3 0x1b820b7c30b0b8d 0x6f41064179837a 0x61641a85c68303)) (q (w 0x171a025c04b0b8d 0x20542e34187903e 0x6461fc85c68317 0x15f20cbc8a50b8d) (w 0x23a42e34199837a 0x67e4dc85c68337 0x270a0d0c86b0b8d 0x11342e341a3837a))) (q (q (w 0x69e33485c6834b 0x171a0d5c6150b8d 0x11742e341c3863e 0x73e2bc85c6839b) (w 0x171a0e8c8d50b8d 0x6f40bb41d39036 0x75618b85c682ef 0x171a0ebc42d0b8d)) (q (w 0x10542e341d98936 0x7a64aa85c683c3 0xb320f7c3af0b8d 0x18bc2e341f1837a) (w 0x7d60de844883e7 0x171a0fbc4730b8d 0x6f427541f989fa 0x7f636c85c683f7))))) (q (q (w 0x171a06fc0df0b8d 0x5b42e341ff88f2 0x80624085c682db 0x171a102c4db0b8d) (w 0x3242e3420d8856 0x6f60de86128193 0x171a097c12f0b8d 0x2c000420f8a2a)) (w 0x1b40ba833c8003 0x51c2f0417586be 0xe5c28b85d30002 0x18016)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,186),(5,33),(7,8670978626523740962880),(8,11438305414780050325544),(11,65289816583988174828748935),(13,11275657263),(20,139101174177937),(21,129205167022126),(23,113809051148334),(24,139103053152289),(25,534853572365972554773314044048),(26,1085481321059459118),(27,4239536165119956175670735270895663),(28,76170997614356403990495264),(29,53337808909400814550790875937740374031),(31,106394770212925612774662176),(32,71636529590043331395698824),(33,132503030800430),(35,119860794843279),(36,132504104607790),(37,8670951602728899690542),(39,321),(43,10551893411576533925905),(45,309504656600051881609282052102),(46,53332421238815),(48,113809185431598),(49,14698537099),(50,102815948431406),(51,79724190687278),(53,1053936882281431087),(55,129666592240507224387756064),(56,1058465773025312903),(57,102815813951534),(58,1058466873409659014),(59,106114751733806),(61,97317987409966),(62,106114751537198),(64,105563317993505),(65,7600770205733803311151),(66,97318255845422),(67,132503030603822),(68,9334489398843762212896),(69,954876934013198478),(70,9298172429179248910481),(71,8707800057076181770287),(74,6494028612805793497224),(77,123709756219537),(78,1837530227665338408),(79,7969948304130679447688),(80,66801121454999589233016966),(81,97318121644078),(82,103366643605651),(84,97318256042030),(89,96720965417101575888158752),(90,7969952807728494829704),(96,93469830922286),(97,1058448727105191982),(100,6490952952744180517953367980638238),(103,1053958323831988271),(104,93468018917422),(105,932341891030196270),(107,129206173786158),(108,102814673100846),(111,132503701921838),(114,106114953125934),(116,626455997486003321131781193760),(117,16980385937),(118,121502545084448),(119,1824007878944710662),(120,9335133471323024957486),(121,1819489987075645487),(122,846779546095403054),(124,684626311553138704),(126,132503232192558),(130,119857371897991),(131,96721149767475111555203104),(132,4612190479866279976992),(133,101716235460654),(134,8389492833),(135,8670951612624504176686),(136,96722736381093845670412320),(137,58337570675911231357968430),(138,106394770366043598904582176),(139,1288047087694594070),(140,1288047087694594062),(141,1288047087694561294),(142,96768432914478),(147,1918659564041710788618),(148,15200626076825239683089),(149,96767157788718),(151,1085481321462112302),(152,34155733491337925965094961),(153,13624508557),(154,1008911880251637793),(155,13356040359),(156,132506252337345),(157,70730425570698803507068954),(158,981897975713062954),(159,58487999416265658161303822772975501344),(160,128104447197230),(161,792726452680319022),(162,846779545893888046),(164,138546049294443),(165,29319808788896280469512214),(166,981890276178255899),(167,954876934147416206),(168,139094663561232),(172,8080516174183534911534),(175,1085473625216540718),(176,1080963428250681391),(177,1053936882281472047),(180,1085473625686343726),(182,67706967138855685026332702),(183,129207314243630),(185,106115490021547),(186,9335137998013738508433),(187,76473450479729097831481391),(188,8633918497493259206703),(192,7084346955458032042031),(194,128104917188654),(195,1058449279075696686),(197,1058448728715903022),(198,1139534413668950073),(199,9335065929974676054216),(200,1058448728380358702),(201,37783211994024354503131168),(203,1085496715766095918),(204,8633923006042299793455),(205,129758144192558),(207,1139543212647997486),(208,96768433127470),(209,8634062628076712517679),(210,76473413397078220318531630),(211,1085460428459401262),(213,8080525187430506258478),(214,9298244509317771944078),(215,355810211233259546),(218,122113313990051685376319520),(219,1288108110657085466),(220,1441214007527940128),(221,138554573168781),(222,8855446040868395819055),(225,5132043903511762050327267536650286),(226,6125438744705404038538038238920710),(230,986402131606036526),(231,932341891231440942),(232,932338592495321134),(233,792726452881645614),(234,113812003971118),(235,1135039063264813102),(236,9298217465177468682286),(240,76170997470230225832067118),(243,4868318094491412269968084883996694),(244,932341891030114350),(246,123709756735633),(247,1058448726903808046),(248,8855306453472962019375),(249,139100771688494),(250,76473450475217251531636783),(251,1085497817961938990),(252,8892267506061762740270),(253,76473192036149335736811567),(254,842267148361449518),(255,1085496166010282030),(256,1072106246840982281625681518614),(257,8855450586256848289936),(258,1058448726299820078),(262,1085495067505139758),(263,936862535235280942),(268,66801195268999683409158331),(274,72543150100170132588716064),(276,12550660142),(277,106115490013330),(282,1135039062123307105),(283,139102986379445),(285,1139543212647997579),(297,131945757794336),(326,8302021237500062253198),(329,1842040971433844776),(344,1441187618913452064),(346,1441187618644951072),(348,11806970155047147929632),(354,16175046861),(360,1085481323139809415),(366,16911966269),(370,76171219020321841917526158),(374,132506990485680),(381,9298167906332932571166),(382,264948488252807816898867888159),(384,1058469622054510795),(388,9298240006267497734279),(394,67707889543610068929839135),(397,113813212414094),(401,1080994218401956027),(403,103366643671194),(404,132505983983792),(405,1080969473349263407),(406,1504246261309063182),(407,132506252345520),(418,9335043409777113260203),(420,62266763696777452650233873),(424,132505379938511),(425,116562259992721),(427,9298244509316563935374),(428,3547423),(450,1139534415481421978),(455,9335151511563211866284),(459,413),(469,1058466322848104595),(474,14564294809),(479,1139539913442271385),(481,1558296054712647754),(482,175926223011872),(483,1558296054712582170),(485,856730678146176996341057290266),(488,13892837511),(489,11142189240628413808657),(494,563012082338488352),(505,9335137989217175961781),(506,139104395944141),(509,1139543212715114672),(512,1585320400450560032),(513,12765628834750780792858),(514,436884902009831455),(515,129203287834763),(516,113810125045895),(519,105562780409872),(521,1585320401323032608),(529,1932094823784333338),(532,8892344070006086434985),(539,927820691297132586),(552,6936818032266620067982),(555,16980517037),(564,4169401058205087760416),(565,13577312604388730871887),(571,981868287690530839),(578,7785300018),(587,206715971502136),(588,170426852622355),(590,716157013214765191),(591,1711436585663037532),(592,208915598770236),(594,1711436585126035516),(596,9335151511563212128460),(602,132505983885488),(603,424),(605,1139539913039536270),(606,106115489947801),(607,11806425149670160719904),(611,508960090113040416),(612,1441187617638187025),(613,72846488431796697214418976),(617,5608458773935159451664),(619,224853617901608),(620,3449143),(628,3383583),(631,68010047157495888950247560),(632,3514655),(633,17594266599438),(634,432),(635,3350823),(640,3481903),(641,3547439),(642,1139526716819398811),(643,864774695365640216),(645,3547447),(649,208915598639164),(654,8265123213309704355872),(655,3547457),(657,16980517089),(658,3514715),(659,224306009833544),(661,3514703),(662,3187027),(665,3383643),(671,4280081524847911829536),(679,3481963),(681,9298244509316631068872),(683,203418040418354),(684,138553499271261),(685,139104060407989),(686,132505043869831),(688,3449203),(693,123158188507169),(695,8389361724),(698,13577312604387052888081),(699,1715922041670549530),(701,420),(703,428),(706,53332488224793),(707,9335133493863080468652),(721,132504104698025),(725,15101296785),(737,14832836817),(754,9298240005715928809532),(779,11142342353119804121105),(781,15033630809),(782,35738154827808),(784,1058459725644046478),(785,3449209),(786,35737886392352),(787,113813010702478),(790,53332488683552),(792,131951059804241),(796,11806425149669892284448),(797,132504104542361),(799,4362469408),(800,68723839205408),(801,170428664791078),(802,292764765259038737),(803,8634058125027579355278),(806,139104396075210),(807,106115288629401),(810,10671571097),(811,10671562894),(815,3514721),(818,1013431426891784399),(822,139103322218696),(825,1139531116141191322),(828,292761465650356238),(830,120410080764051),(832,123158187999289),(835,1139516821147631770),(836,102815008776326),(840,10551749296938616569873),(841,139104395731117),(843,1013428676367556761),(844,106114684625063),(846,8389328952),(849,1139543212648005808),(850,118761350283287),(853,132505715417264),(854,1135039063399211180),(856,114363102224523),(857,103366643843242),(858,8634058125027579117706),(859,9298244509318241452204),(861,8634058125577939419334),(862,9298244509314483323048),(863,9298244509315087335596),(864,114363101986951),(865,8634062630277010899082),(866,986402131404865678),(867,7637699726526800527495),(868,12550660243),(869,113813010628743),(875,102816753819802),(878,139102919499930),(881,596758736424455115552935502029),(882,1918659564040838266886),(883,32340684347767820887670790),(884,8634062628074497925258),(886,128655746220089),(887,138549069258782),(890,8634058125023820988551),(895,15771852939),(899,986399379740115086),(900,175926222913568),(901,139104396075178),(902,68727060914236),(903,50029926801422),(905,105563719933982),(906,94018915745931),(908,945868085222645907),(909,1139514066327568409),(910,990912328639144083),(912,9298086833844199817248),(914,1139543212648104124),(916,139104060408020),(918,15772262570),(920,1080987069696835665),(923,1085491220020134095),(927,17594266632214),(928,3506368),(932,132506990543048),(933,15101272268),(935,15101198540),(936,123709890977992),(937,1085491220020060364),(938,12953493680),(940,132506252378321),(943,15101264077),(946,120410617782426),(948,12987016787981905813536),(949,53332220182560),(951,1441220604597829664),(952,1135037413930541228),(955,53332488618016),(956,9298244509318241820880),(959,12765709902292852490266),(962,936862535235395729),(963,139104395690157),(967,106114684625033),(968,8855301933380122443806),(969,932332544376094859),(970,563003285909995552),(971,114363102478471),(976,15101239504),(978,10551893412126692425745),(980,132504104632497),(982,139102986330258),(983,4362567712),(985,106393072869272050417238048),(986,35738154893344),(988,1139531664017686696),(989,1135039063265091786),(990,1135039063264952522),(992,10671497351),(993,10268893322),(994,16175079644),(996,132504104689837),(998,1135030266030194748),(1000,139104060408025),(1002,9335137998014946975950),(1004,132506990485703),(1010,1139516821147566234),(1011,12685041810),(1012,102815746965650),(1013,121510599188622),(1020,8043708236831950307360),(1023,1139516821147631786),(1026,9335133493863080427692),(1028,7018253522752993774118776129191962),(1030,927828394523099279),(1031,113810125013137),(1032,131954281152569),(1035,1747432393037717551),(1036,102816485294234),(1041,1135030261601239129),(1042,563008783400951834),(1043,120411087610010),(1044,1058465773025312906),(1045,123709823770769),(1046,106114684625049),(1047,106114214731921),(1048,106115490029721),(1051,103366643761299),(1052,86447494243330725455560751),(1053,114363102011527),(1055,16443138194),(1060,98416425255046),(1064,12416508038),(1066,869297543829471378),(1067,1135039063399309484),(1069,129207314800810),(1070,9298240006265349947546),(1071,113262583201849),(1073,123708011520153),(1074,132506923262125),(1080,14832787611),(1083,986399381686542483),(1084,103366643884202),(1086,139100771688618),(1097,846779546699251858),(1099,138553095626845),(1107,138553566380233),(1108,1441187618040840209),(1115,1139516821147680944),(1116,1085491220020134100),(1117,1139544862318485692),(1119,9298140884736309698590),(1120,1058466322915647630),(1121,1008911878036652093),(1123,1080981022584717456),(1126,8634058125027780444298),(1127,1135030265493799005),(1129,9298140877039728304144),(1131,87421443252359),(1132,7748434236364347834515),(1136,9298086833846011830353),(1139,8892384605701536342214),(1142,995414278193504406),(1145,117111814414470),(1146,1085496716839960753),(1147,527418073891008798754985894024),(1148,981871590588473482),(1150,1013430327245922507),(1153,139104060145844),(1154,8855148803289835233310),(1155,8265010643666361106462),(1157,1139513522210095258),(1160,1139544861982597307),(1162,995415378242396298),(1166,10200801303),(1167,1085495067438088337),(1169,139104395993293),(1171,9335151511563211907253),(1172,1058466322915647623),(1173,1085496716705767594),(1177,213857092165642),(1179,9335137990317962666160),(1181,1013430876934668495),(1182,123709823328401),(1183,139104395993304),(1185,1823983689688825871),(1186,106115490013355),(1187,1085495068646301872),(1188,1085497266461343889),(1192,123709018439833),(1193,9298023807094487400602),(1195,96768164479022),(1196,3288653839),(1198,6789090952341407989849),(1202,12886147129),(1214,1134990677303369817),(1216,14161445043),(1221,8389353532),(1222,131951059410991),(1226,9298240006267497734291),(1227,123708548259985),(1228,9335038906177552965786),(1231,1135012665723953216),(1234,139103321661585),(1235,120960977428627),(1236,1558298803491651610),(1240,170428664815654),(1245,8892384605702140330191),(1246,972892978904481927),(1250,65289410679054060817121415),(1251,93469629595694),(1252,106115490078890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521582,get4 s2521582 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521582 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc1418487bb00e9 0x4be043812e80eb 0x51e4cf83490b15 0xae2109c35f0f09) (w 0xcb210bc60d03ca 0x15d402c834b0866 0x21c197405987a6 0xa4c04e421b86d6)) (q (w 0x15643bb87cc813b 0x8b61348000844f 0xac22183050bd9 0x21e407442338002) (w 0x17fc14e8347025a 0x8cc30485e10b76 0x8ce000802b03ae 0x1a042358495098d))) (q (q (w 0x1554088881110be 0x415583970a2e 0x110c22283050ad6 0x8cc155802b0336) (w 0xc1406b42338002 0x1e942cb40d78002 0x5b439880e90be2 0x21403e80a90386)) (q (w 0x161c34388b701c2 0xa742ff8065034a 0x1f6000822d0016 0x20dc074c83f071d) (w 0xa7403e887d0ffe 0x83c318416d8002 0x1ca41ed87770682 0x19cc36e83231332)))) (q (q (q (w 0xf3439441c38002 0xbc0e6833f0646 0x2014004848f05aa 0x19413b8101071e) (w 0x17fa107c00100e6 0x70e119820f0386 0xf1420081310ed1 0x14ec28b85ed0c7e)) (q (w 0x17842ff8609072e 0x13d41ac816d0386 0xd640b6856b0466 0x2ca098c23309ea) (w 0xe5c28b85e104aa 0x13d41ac816d0ad6 0x8cc09881c38002 0x182c223810c8263))) (q (q (w 0x43630385ff0c12 0x182430583dd0bd9 0x8cc098810c841f 0x4c61e285e4821b) (w 0x145c09882dd0bc1 0x2604361422d872e 0x440c828301b2 0x87e10f80008467)) (q (w 0x2124c2990001 0x6540004251853e 0x6760ce8000832b 0x2015c02b0001) (w 0x40400041038206 0x3fe07f80008203 0x207dc0fb0001 0x9d4000425984f2))))) (q (q (q (q (w 0x3de07b800084b7 0x212ec27d0001 0x9fc000425f8502 0x996141800084c7) (w 0x2032c0650001 0xa74000407380e6 0x9a614d800084cf 0x2135c2730001)) (q (w 0x9dc000426d8542 0x9c6344800084df 0x2139c6d70001 0x1f2400042198432) (w 0x33e067800084eb 0x213bc71d0001 0x21740004279906e 0x9f642a800084f7))) (q (q (w 0x206cc0d90001 0x22dc000427f8fca 0x3c607880008503 0x2141c3270001) (w 0x224c00040f581ea 0x43e0878000850f 0x2144c6c90001 0x29400041138226)) (q (w 0xa2e43b8000814b 0x2147c9110001 0x242c0004291920e 0x5160a280008527) (w 0x214ac7ff0001 0x2cc000415982b2 0xa664a980008167 0x20bcc1790001)))) (q (q (q (w 0x1acc000429b90f2 0x12e0258000853b 0x20c3c1870001 0x644000418b8316) (w 0x65e0cb80008323 0x20ccc1990001 0x67c000419b8336 0x68e0d18000833f)) (q (w 0x20d2c1a50001 0x269c000429f8646 0x6ae0d580008543 0x2151c4510001) (w 0x219400042a58fd2 0xaae43e8000854f 0x2088c1110001 0x75400042af8d0e))) (q (q (w 0x75e0eb800083ab 0x20ecc1d90001 0x7bc00041e183c2 0x7ce0f9800083df) (w 0x20fac1f50001 0x7ec00042b39032 0x7f60fe800083f7 0x206fc0df0001)) (q (w 0x272400042298452 0x7fe0ff8000856f 0x215cc67d0001 0x30c0004205840a) (w 0x611d80008187 0x74a060c0c102ad 0x10c49b41d38146 0x37c12881570542)))))) (q (q (q (q (q (w 0x18b41d885068477 0x8e41bd88cf11b2 0x7f411d82850532 0xac08681ff04c6) (w 0xf541a080ec8473 0x3b616a8377067a 0xb2a0e7c043039d 0xb4436282ff01da)) (q (w 0x43411c80ed805e 0x10c49b83d68473 0x9441fa8157061e 0x51a11dc0730056) (w 0x51e0ed80870c3a 0xa140ab82490d7a 0x4c4ae42c38056 0x4ac390803f0c9e))) (q (q (w 0x74c15480b70286 0x8ec16181530086 0x14ec1bd83770012 0x17fc11c86c3072e) (w 0x1cc08680df04c6 0x1a9439f41d38056 0xd043b582fb074e 0xb54165833d06ee)) (q (w 0xbc168802f039a 0x12435e41cd821a 0xfcc0e685fe8473 0xbc0e782d102ae) (w 0x8da0e6c10d01be 0x5a409586ab11da 0x160a0e7c2d30092 0x4fc264816b09a6)))) (q (q (q (w 0x2540d487b307ce 0x8dc11e80db0e12 0x23b400a85ed095a 0x145c09586ab12ae) (w 0xb4c16c83970a76 0xfcc0e785e10f5e 0x2413781cd01be 0x43407080730202)) (q (w 0x36e0ed863e802b 0x14c095c1190b75 0x178406d8015027f 0x13d41ac83f3039e) (w 0x9bc03981010012 0x69a00ac10d01c2 0x540ab813f827e 0x13d41ac810d01be))) (q (q (w 0x38403981010012 0x13d41ac813e802b 0x178406d86bc827f 0x37c00a813f0472) (w 0x1cc0808009021a 0x74c2ff802b01c2 0xcdc19881f8802b 0x1b0c07e8329074a)) (q (w 0x2bc10f828b04ee 0x1cc08681fd1092 0xac00a826b04b2 0x5412c80ed027f) (w 0x19c04940ed821a 0x27143bb87b30682 0xe8402883db01b6 0x1ee41fa83f30732))))) (q (q (q (q (w 0x8bc0a9826b050e 0x1cc00286c30442 0xac1cb853b04b2 0x144245860a80a3) (w 0x1b0c1b884850bc2 0x8840af85ff01da 0x43406f813f000a 0x96410880730056)) (q (w 0x51c2ef4015802a 0x6ac0ed80490c3a 0x35c12e8265050a 0x65c0f04051833e) (w 0x14ec019803e80cf 0x24e3908397074e 0x16e42f587a50b21 0x8bc27a809306b2))) (q (q (w 0xa6c043804303de 0x5641e780090442 0x19c070810104b6 0x67c0b7844300a2) (w 0x35c00a810d01be 0x614199820c80a3 0x3f40ab80c107b2 0x8cc1598265015e)) (q (w 0x1782033c0df054a 0x24e024808781b6 0x54086806702b2 0x16b200ac00b00a2) (w 0x259433c831508d2 0x1c641d3800f0b76 0x26040538135074a 0x1841428211066e)))) (q (q (q (w 0xacc152827f00a6 0x30c0c3818b0886 0x242007c02b0e5a 0x22c0a783530642) (w 0x1843e1802d11ee 0xac4083824b12ca 0xa4c142860902ae 0x13d428f80d904c6)) (q (w 0x87c402405180ca 0x144045c26b00cf 0xd640b685e100ca 0x7f400a800f09ea) (w 0x8601086b481af 0x35a076c02f03d2 0x3c06c80ed0016 0x19c0fe40d7802a))) (q (q (w 0x98c16a806780ca 0x5b42f0861d050a 0x1ad40ed84f506b2 0x5400780d7010a) (w 0xd640b6856b01b2 0x70c00a800f09ea 0xf12007c015001e 0x178427a851f050a)) (q (w 0x35c033826281af 0x43c27a835902da 0x19e00a800f01b2 0x194033800501d1) (w 0xd640b680d704c6 0x3c06c810f09ea 0x35a033c00b002a 0x5b4033825f0ad6))))))) (q (q (q (q (q (q (w 0x3c08784f506b2 0xbf2007c01501b2 0x18b42fe83ad0752 0x17fa033c8970a26) (w 0x4360eb8607046a 0x43209fc28504bd 0x1782007c015001e 0x34c2c9410d878a)) (q (w 0xe944028153026e 0x3b40fe88f9015a 0x18fc23481db074e 0x9bc03281d504aa) (w 0x182401583970252 0xd6400a816d0bc2 0x2b6015800f09ea 0x5405682350c0d))) (q (q (w 0xa72056c00b0056 0x12a069c26701e2 0x34e0eb80d301ae 0xd64303816d0469) (w 0x5405680d309ea 0x2403d802081db 0x35c13c80f503a2 0x5406980ed03aa)) (q (w 0x83a010c00b015a 0x8427a835900fa 0xf6c258407d8056 0x119c24b87770912) (w 0x11141cb856308ca 0x1784304863f04aa 0x1f41078607027a 0x3c0bf802b04de)))) (q (q (q (w 0x43a03ec021002a 0x5b410740ad8dfe 0x8405684f506b2 0x972069c015001e) (w 0x35c076c27901d2 0x84056807d0556 0x83c0698015001e 0x3e2ff800b0042)) (q (w 0x8605680d9021d 0x46c07080530185 0x11c23e407d822e 0x30a056c04903b2) (w 0xdc407083a5066e 0x34e17b83c3078e 0x2ec2d783b50ab2 0x13a4299807d0172))) (q (q (w 0x179c12a81110a2e 0x34a078c02b1256 0xd64299807d0172 0x127c1d385730ada) (w 0x3c424583e10326 0x11140fb80ad0bee 0xac0cf843d0886 0x32203ec015001e)) (q (w 0x15cc38985b30a3e 0x11140fb849f015a 0xac21e86ef0886 0x1f445f819f0b82) (w 0x17fc00a800f033e 0x65c01a813480fb 0x84015800f00fa 0x3c0ff8035802a))))) (q (q (q (q (w 0x135c10a801080fb 0xbe40f5852709ee 0xfec22284350b26 0x6a41d686070752) (w 0x142c2a781db050a 0x12dc31f84050112 0x462056c25509ea 0x13ec05f895901de)) (q (w 0x95400882450c86 0x1782008c50b06b2 0x5fc2fb812f015a 0x39c0db80c0815b) (w 0x1f0c01940c184a2 0x8bc2d0807b0fd6 0x10c28281d10f72 0xa7438d82790536))) (q (q (w 0x30407a825f04ba 0x4bc0ea84f506b2 0x13c059407b81be 0x17dc056807b04aa) (w 0xd403e80150b76 0x19a027c5ff001e 0x181c35f8169050a 0x19e1cb856d0092)) (q (w 0x50403dc0530e1d 0x18fc0ed86b70d7a 0x1f606f85f70bc2 0x2b62f082550165) (w 0x19e06f806700f9 0x1f606f81850d6d 0x19e00780670b75 0x17fc00a8035009e)))) (q (q (q (w 0x13c0ff8134809f 0x13e01a800f025e 0x3d4222817f0279 0x306133860707f6) (w 0xfec222813d0c0d 0x1014059828502fe 0x178412a84f50a3e 0x13c00a800f0182)) (q (w 0x18fc2f0404f806a 0x3c049804e8167 0xd400a80670b76 0x512007c00b0bfe) (w 0x3a00ac15704da 0x13cc2e0400f8452 0x2e405282850ade 0xb3c19e83a500a6))) (q (q (w 0x23f41ed86650ea2 0xdec15c82a1070a 0x13ca01ac1fd001e 0x25442e0804f923a) (w 0x15b419983db0a26 0xf641ea8765070a 0xa140298981072e 0xacc14e80d104ca)) (q (w 0xf5201ac00f006a 0xb5419e828d0cca 0xd60078035005e 0x19e01586e903f9) (w 0xfb442b80a30851 0xa840ab807f070a 0x1cb40cd819106f6 0x8cc15282b30186)))))) (q (q (q (q (q (w 0xd400780d900ce 0xfc41a283d680cf 0x55c072814280ff 0x84402b80f88127) (w 0x20c413185a9123a 0x15e2bf84f10492 0x24c34b8053009d 0x16ec0f6805702ae)) (q (w 0x155c305404f801e 0x4c414282630422 0x145c03285ed009e 0x3c1bb807f072e) (w 0xe642bd856106e2 0x364152802b0d86 0x13e0338005006a 0xbd404280a90045))) (q (q (w 0x1d443b8877905da 0xe7c02787591172 0x1fc03283a10732 0x36401586c306ee) (w 0xd40338005054a 0xc0420c4023801e 0x6144a34035894e 0x11c01a81d701fa)) (q (w 0x61c221819b0566 0x13e01580210186 0xd6c0b4817b0419 0xabc10f81a502ae) (w 0x2c202bc06504ce 0x12a4257839504d6 0xe6c49d82c9053e 0x191c336839f0746)))) (q (q (q (w 0x532033c073119a 0x1e4408c808500a2 0x19c029805700c2 0x3c027857f09e2) (w 0x8c027808b0046 0x19b2028c00f00ca 0x248c3a986bb059e 0xb54323405786b6)) (q (w 0x1440fe8067805e 0x3c011804f00ae 0x41c0c682b080a3 0xabc14285e100ff) (w 0x24e1cb851704c6 0x1c62045c6090116 0xb1c1bc896505ae 0x178402184290562))) (q (q (w 0xa4c157828502ae 0x248c1cb851704c6 0x13c03281fd0116 0x23cc21440a3801e) (w 0x55c07e80a5874a 0x28c10f80af1092 0x7f404589230e96 0x1cc032800f009e)) (q (w 0x24e04986088117 0x24e04987e701d1 0x28e13182af01ad 0x2e400f86ed0401) (w 0xdf409e83a50b7a 0xfdc2f0844505a6 0x1eb40af84ab0cda 0x28c3f38221107e))))) (q (q (q (q (w 0x1404989230e96 0x13c02884f50116 0x1940bf800f0046 0x1dc34c8956803f) (w 0x46c387847680a3 0x142045c57f09e2 0x1dc416808b00a6 0x16ec032824902ae)) (q (w 0x145c13182850262 0x255a028c04f072e 0x1dc03d82bb10a2 0x1784008863e80f7) (w 0x9ac0ab816700f6 0x17dc0288211043e 0x7c03281fd0b76 0x46011800f09ea))) (q (q (w 0x42028c2491061 0x3c011804f00ce 0x11ec371845e80cf 0x19c1ad81ad010a) (w 0x1940078023009e 0x5c44ab4067803e 0x203203dc6b70d7a 0x36c007807b0436)) (q (w 0x7f400881ff0bc2 0x13c033801f00ca 0xaea008c023001e 0x182203dc24904e6) (w 0x22e303813d0292 0x1872049c04f02fe 0xa62051c5e105ba 0x76c35e81530442)))) (q (q (q (w 0x1404981ff0146 0x19400f80670022 0x460078023009e 0x7e0d0810b0581) (w 0x47403b8165138d 0x7c08982a480cf 0x14152401f80ce 0x4c200fc011003e)) (q (w 0x145c03f4067827e 0x182414285e1072e 0x7c007801104be 0xe5c28b801f00ce) (w 0x440078023009e 0x9fc024807c803f 0x3f402b80a48093 0x1405780a7002a))) (q (q (w 0xa9415982650e96 0x56007804f1246 0x12400a808700f9 0x3c0278011003e) (w 0xa341d240118046 0x2e448e83b905aa 0xbc2dd80158e7e 0x384007810103fa)) (q (w 0xe6c0c7401f8022 0x1cc01586b5119a 0x46414087908047 0x8c029808500c2) (w 0xe3c2c38805091e 0x9bc03280e1001e 0xac2bf84f10022 0x12f4116401f803e)))))))) (q (q (q (q (q (q (q (w 0x9bc070873f123a 0x4400f85bb0056 0x8e01786c0803f 0x1cdc04284b50aa5) (w 0x239c4dd81ad059e 0x8c0fe810100ae 0xac007801f06b6 0x26c2c9401f8022)) (q (w 0x13c439f87a5123a 0x3c2f685bb0afe 0x7c008802381c2 0x265c08280a08057) (w 0x1e942c983b9127a 0x2e42bf84f10bda 0x16ec070873f123a 0x44007801f0056))) (q (q (w 0x14c00a80d0803f 0x16ec2bf84f10232 0x4400f80e1001e 0x1a5c1248156802b) (w 0xae14283c50bca 0x5600880150045 0x12a011c1050409 0x75c0118047006a)) (q (w 0x1d3a011c19b0886 0x3c396802306b6 0x75437a80d08047 0x15fc278812a805f) (w 0x384011802f00a6 0x8e00a801f0022 0x145c14282670219 0x7c0f980ed072e)))) (q (q (q (w 0xbe00a80230042 0xac1e282690bc9 0x20c414e402b850a 0xee401580ad123a) (w 0x384007873f123a 0xe5c28b801f0022 0xbc00a80230042 0x4140b2400f8b76)) (q (w 0x14c4e3811d0086 0x15fc27880e10232 0x7c00a800f0b76 0x1dbc2e0400f8022) (w 0x3a008c7130b66 0x20942f3400f8016 0x562f185db0bba 0x1cfa007c229001d))) (q (q (w 0x15fc2788119001a 0x4040818008801b 0x181446187cc803f 0x182430b85928043) (w 0x12dc2808437120a 0xabc13389448047 0x1a410380908057 0x39c3bf402f804e)) (q (w 0x4cc01788390bee 0x1ddc1a0879705ee 0xa443e68559025a 0x15fc29284f1050a) (w 0xd61ae883a805f 0xf942db847703cd 0x20e4021c8630a26 0x15b4017800b006a))))) (q (q (q (q (w 0xa142bf839709e2 0x1d4004826302ae 0x5fc007819d032a 0x89a017c2210056) (w 0x18c005834106ba 0x98c14281790d62 0x20e40218226806b 0x1ac4031800b0682)) (q (w 0xa14134817902ae 0x15b42bf84f102fe 0xbc1318035072e 0xbe015800f0442) (w 0xd62ac85131045 0x193c01680b5013d 0x4b401c83a7006a 0x6540ab82910f9a))) (q (q (w 0xb614283970ada 0x1e843dd831d0431 0x2654016835d1056 0x1564289402d82e6) (w 0x15b42bf84f11072 0x10a01ac285072e 0xa1441c80350016 0xe5c2b6857f09e2)) (q (w 0x17dc08a85fe806b 0xd44a282628087 0x6544ca8157005a 0x6c40b9402d82fe) (w 0xbc003802d00d6 0x17b2016c02b001e 0x2541a08053065a 0x14ac09982f7012e)))) (q (q (q (w 0x1ab404b402f8afe 0x9c017843b0376 0x674016802b040e 0x674004819502ae) (w 0x3c0bf802d0046 0x1c341428262804f 0x9c30486070c16 0x252013c02b0442)) (q (w 0x1400380830f1e 0x8c0ca8157040e 0x3c016802702fe 0x8c0d1808a8047) (w 0x5fc007802d004e 0x9fc13d40238056 0x262c2fc40278046 0xf6c13b402b8e1a))) (q (q (w 0x1824305802b0ade 0xa741528285019e 0x3c013802304fe 0x9e12985e08047) (w 0x2c011802b801e 0x240c0d988048047 0x3c0058026805b 0x1a8c003806a805f)) (q (w 0x99c34987a90442 0x240a003c27f055e 0x8c003844b01ae 0x109c24b4035801e) (w 0x1b941d68549091a 0x54401e80891266 0x111405e80bb086a 0x6fc48184f30232)))))) (q (q (q (q (q (w 0x181c14281dd0382 0x95445483c50c7e 0x15fc278815d02b6 0x153c1cb85630a2e) (w 0x72a01ec00f096e 0x3cc05f86e71286 0x18fc0b38247043a 0x181c0ab82550c86)) (q (w 0x118c22b803d1362 0x15ec26c84b70a02 0xd42f085bb001e 0xd60078023000e) (w 0x25240ab817d0081 0x247201ec91f06be 0x164a020c4f30c76 0x17c02a85ed007a))) (q (q (w 0x55c104800f00a6 0x8c15381570082 0xb7c04e403d8b76 0x59c020c69d092e) (w 0x55c2458255078a 0x145c2b1860b0bc2 0xa9c01a8463072e 0xf1201ec03d0046)) (q (w 0x95428b85630082 0x85412782428083 0x14b40778374808f 0xb7c21385490a96) (w 0x1a7424b848506fe 0x158c0ad823f0482 0x12605f848b072e 0x1b9c12b816b092d)))) (q (q (q (w 0x12402381c90396 0x13cc08c80bd017e 0xe5c2b1857f09e2 0x15ec26c84b70a02) (w 0xb92023c48b0c0e 0x17b42c9835706be 0x11c029805f00aa 0x16ec231800f0c16)) (q (w 0x2c01a8023007a 0x9cc12482bc8047 0xae01580358046 0x5540fd8231124d) (w 0x12dc28081c6807b 0x12601a80b2808f 0x1240ef83970081 0x118c007860b0916))) (q (q (w 0x12601a85e10056 0x60424483690995 0x112c35188bb0e4a 0x95402482510e16) (w 0x8c0a9800f0bc2 0x126201ac0350056 0x56c0934049817a 0x72427981830312)) (q (w 0x12e25b8501008e 0x1260e080491285 0x18fc2f0820b00f5 0x88c02580550b26) (w 0x46407189328097 0x3cc40b804909e6 0x12c0ed807b0bc2 0x8c11185bb0c0e))))) (q (q (q (q (w 0x13642bf84f10056 0x2c00780350af6 0xc1447a89288047 0x14fa015c755003e) (w 0x92c13083e10c36 0x17dc09c82bd0bfe 0x6bc2f6848b0056 0x38400785bb0c16)) (q (w 0x15da015c2490046 0xbdc2fb84a107ca 0x10f4221885b088a 0x17b42d1828504de) (w 0x16ec0ab860b035e 0xa9c01180e1001e 0x16ac2ff402b8056 0xbdc1e3877f07b6))) (q (q (w 0x1d431085f70f7a 0x6bc30585ed0b26 0x46402986910a4a 0x384015857f09e2) (w 0xae2dd800f0046 0x125c020816b0569 0x188c28b848b04aa 0x118c08c84ed09d2)) (q (w 0x38401585e10c16 0xec0da40358046 0x2404c82dd1286 0xd7c46085f70aba) (w 0xd402980550b26 0x1bfc231842f0446 0x17b401585e10c16 0x8c070800f035e)))) (q (q (q (w 0xe5c2458040806b 0x178401a815702ce 0xa9c231802b0c16 0xe5c28b8010806b) (w 0x9a008c0350056 0x4600780110056 0xcf4013c053008d 0x76c16583510fb2)) (q (w 0xf3418e89150722 0x9bc25784ab0d46 0x112c000864d02fe 0x542000c00f0e16) (w 0xae00785f700ba 0xaa01ac1db057d 0x1a4408c80530976 0x1cfc05d857f09e2))) (q (q (w 0x3c008802301c2 0x93411f81c48023 0x18e425f81e50372 0x17b2015c6090bc2) (w 0x38400781af0022 0x1af2008c5bb0046 0xee105863b04ea 0x94417801b0d8d)) (q (w 0x8d404685fe8037 0x16a401d801b003e 0x6bc30385ed0b26 0x1cfc05d80b90d22) (w 0x15fc278811900a6 0x8c00880e1001e 0x182c02d85e08023 0x13c408c800f001a))))))) (q (q (q (q (q (q (w 0x2f400880e10afe 0x16ec01180e10e7e 0xbdc4d485f68023 0xd7c2ae833b003e) (w 0x16a40a880290056 0x38400785ed0b26 0x7d4055822a8037 0x14c00d401f84ce)) (q (w 0x3408c80bd0176 0x38439f8691035e 0xd6428183970a2e 0x3c2bf852509ea) (w 0x3601180110b76 0x99c01e802d0539 0x2c0064011803e 0x6e066849c801b))) (q (q (w 0x97c151817f004d 0x8840aa806a803f 0x16a2011c179054a 0x962f685f70296) (w 0x19042528445011d 0x15643bb8341052e 0x1c1a013c3970ada 0xa94004804d008a)) (q (w 0x101c0044029801a 0x16142d0402b801a 0x156431688230ede 0xb627a851f12ca) (w 0x49405c80c70049 0xa9400480450bc2 0x17fc014800d001e 0x1782012c00d0512)))) (q (q (q (w 0x14c023859303c6 0x3c066801b024a 0x3400282a502fe 0x15bc4704025804a) (w 0xccc0bb40298eee 0x32c0ba81250c9a 0xbc012802b001e 0x4242f3403b801a)) (q (w 0x78c2c9403d8bba 0x147c1e28285003e 0xf42ef401f89ea 0x494036801f007b) (w 0x10bc231800f0196 0xbc012802b0756 0x34204803b001a 0xe8c092403b804a))) (q (q (w 0x189a020c06d0426 0x1ac0b18793009a 0xf14142878704be 0x10400640498bc2) (w 0x178400f80228083 0x7e007800d00c6 0x16442c188d30b09 0x31c4b285e10c8a)) (q (w 0x147c0248041003e 0xbc007800d09ea 0x3408f80250076 0x18c4248178803f) (w 0xa5c4704025801e 0x104c01688d70052 0x42ac8021007a 0x3fc231857f0cbe))))) (q (q (q (q (w 0x34017801f04e2 0x20242f14029885e 0xee2ef85db0bba 0x16a43da82850e35) (w 0x8bc019403d92ca 0xa7414d850502a6 0x1fe414283a70332 0x147c01e88d7078a)) (q (w 0x1ac06680ff09ea 0x9c422b85ff01f6 0x3fc2bf85250076 0x235c016403381c2) (w 0x15641e5813b004e 0x149401d82710066 0xa407080ff0afe 0x3400f802f001e))) (q (q (w 0x34138801e804f 0x156420980208053 0xc441a0865f0002 0xc6c19f833d0afe) (w 0x3ec014807905aa 0x9c006801f01fe 0x1141524001805e 0x60058000803f)) (q (w 0x862bf865f0085 0x9e00682670505 0x3413e87150011 0xa600682890002) (w 0xa1c15d81610441 0x6f2016c267055e 0xb4023857f00de 0x14c152817f0036)))) (q (q (q (w 0x3c00280cd024a 0x400680290caa 0xabc41f828e805b 0xfc2ff402f8896) (w 0xb4017857f0cbe 0x3c32a801b0046 0x140018001001a 0x3413880038052)) (q (w 0x9bc01a8436800b 0x3c07d882902fe 0x143e0800301fe 0x37200dc00d0002) (w 0x195c13a80130c9e 0x4ec3ca83a70f66 0x442ac80210796 0x149432f87c10036))) (q (q (w 0x400780cd0afe 0x3400180ff01c2 0x26340234003800a 0x5fc10f8007000b) (w 0x14c407827f055e 0xc1415c4007824a 0x9ec0bf80048023 0xe4084897c800b)) (q (w 0x17fc2ac851d085e 0x1c008800508c6 0x32c092880f00a6 0x432a800f0056) (w 0x1600680030812 0xe92003c0270001 0x1d941ff8337104e 0x49406782a10572)))))) (q (q (q (q (q (w 0x3c03180250012 0x186c31640098812 0x1c00485590bfe 0x3400180050caa) (w 0x1e138800c800b 0x99c14a84391205 0x15fc211851c8013 0x54c11080090ab2)) (q (w 0x1b2c19e82f7006e 0x33416a87c10cae 0x4007800700f2 0x3fc07b80e10006) (w 0x1bd2000c00d000a 0x3fc000827100f2 0xc006800501f6 0xe00f80228003))) (q (q (w 0xaa000c00b0001 0xa5c2cc40058512 0x1784003c6450f6a 0x164408400992ca) (w 0x48400c80048023 0xa002c00d023e 0x47c090800f0196 0x9c4001c005001a)) (q (w 0x343e08005801a 0xcac31285e08033 0x110200dc9650102 0xc342ad890304de) (w 0x6c491844b0faa 0xc07f80fb001e 0x7e0008019001a 0x6400f80810011)))) (q (q (q (w 0xf6c3d64009801e 0xa1420184570332 0x1ed42ca858d0b1e 0x149400d85e10c8a) (w 0x3dc07089650e82 0x204007800901fe 0x6e00680030032 0x2044b280070029)) (q (w 0x3c00480190036 0x3400180ff01c2 0x231c00b836e8013 0x24fc3af841f000a) (w 0xc07b89a5077e 0x5e000800d0012 0x1c1e282ad0c7d 0x13d428f85e1000f))) (q (q (w 0x5c00288d70016 0x5e0068009001e 0x8943128011081d 0x1d04295832b042e) (w 0x155427a85030a3e 0x148c0004011872e 0x1f4419282028037 0x44018841b083a)) (q (w 0x269400780170bc2 0x46004801b0002 0x2c27a851f000d 0x38400a827111ae) (w 0x2400b801101fe 0x1e0068003001e 0x99c075852303e1 0x260008007001e))))) (q (q (q (w 0x3fc0f8826f00e1 0xff41c589bc8017 0x1f140668871058a 0x4006800301fe) (w 0x3c00c80050016 0x3400180070012 0x17dc4c5860a8017 0x1d22008c1f1050a)) (q (w 0x1f143b888ed0b86 0x48c00e801104ea 0x2c13887c1019a 0x3fc0078009114e) (w 0x3400180070002 0x9a40b982b68013 0xef405b80d50c9e 0x314091801309de))) (q (w 0x1c004805104e2 0x3400180f70002 0x341e880048003 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h51 h55 h60 h61 h78 h80 h95 h97 h107 h123
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u14 := (R (R (R Z3955 u51 51) u78 78) u115 115)
  have u17 := (R (R Z4005 u51 51) u115 115)
  have u81 := (R (R Z4006 u51 51) u115 115)
  have u27 := (R (R (R Z4044 u51 51) u91 91) u115 115)
  have u33 := (R (R Z4091 u51 51) u115 115)
  have u50 := (R (R Z4141 u51 51) u115 115)
  have u114 := (R (R Z4142 u51 51) u115 115)
  have u57 := (R (R (R Z4155 u51 51) u115 115) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521582 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1218,(R u63 Z2385 63),Z4136⟩,⟨Z349,(R (R Z1497 u95 95) u125 125),(R u57 Z2932 57),Z349⟩,⟨Z663,Z1881,Z3540,Z663⟩,⟨Z1025,(R u34 Z2125 34),Z3886,Z1025⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),(R u65 Z130 65)⟩,⟨(R u65 Z437 65),Z1535,(R Z3199 u61 61),(R u65 Z437 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1938 98),Z3620,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R Z1072 u81 81),(R u123 (R u107 Z2212 107) 123),Z3925,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R u27 Z1355 27),(R (R Z2750 u119 119) u125 125),(R u65 Z227 65)⟩,⟨Z539,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 (R u60 Z3269 60) 63),Z539⟩,⟨(R u14 Z791 14),Z2011,Z3762,(R u14 Z791 14)⟩,⟨Z1135,Z2276,Z3980,Z1135⟩⟩,⟨⟨Z328,Z1432,(R Z2805 u114 114),Z328⟩,⟨Z618,(R u34 Z1814 34),Z3341,Z618⟩,⟨Z949,Z2051,Z3837,Z949⟩,⟨Z1189,Z2332,(R (R Z4073 u51 51) u115 115),Z1189⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1226,(R u63 Z2398 63),(R (R Z4154 u51 51) u115 115)⟩,⟨Z386,Z1504,Z2965,Z386⟩,⟨(R u14 Z672 14),Z1894,Z3578,(R u14 Z672 14)⟩,⟨Z1039,(R u98 Z2151 98),Z3902,Z1039⟩⟩,⟨⟨Z175,Z1311,Z2692,Z175⟩,⟨(R u65 Z447 65),(R Z1552 u78 78),(R (R Z3224 u125 125) u128 128),(R u65 Z447 65)⟩,⟨(R u14 Z779 14),(R u98 Z1948 98),Z3684,(R u14 Z779 14)⟩,⟨(R u18 Z1087 18),(R u60 Z2235 60),(R (R Z3934 u51 51) u115 115),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2776 u50 50),(R u65 Z237 65)⟩,⟨(R u107 Z547 107),(R u98 Z1739 98),(R u63 Z3273 63),(R u107 Z547 107)⟩,⟨Z795,Z2020,Z3793,Z795⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2302 u61 61),Z4030,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z333,Z1447,Z2878,Z333⟩,⟨(R u14 Z625 14),(R u98 Z1829 98),Z3460,(R u14 Z625 14)⟩,⟨(R u18 Z971 18),Z2056,Z3864,(R u18 Z971 18)⟩,⟨Z1197,(R u14 Z2344 14),Z4104,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,Z2458,Z4164⟩,⟨Z402,(R u14 Z1512 14),(R (R (R Z3013 u114 114) u121 121) u124 124),Z402⟩,⟨(R u14 Z695 14),(R Z1903 u97 97),Z3595,(R u14 Z695 14)⟩,⟨Z1052,(R u98 Z2160 98),Z3909,Z1052⟩⟩,⟨⟨Z187,(R u82 Z1323 82),Z2707,Z187⟩,⟨Z455,(R Z1629 u31 31),(R Z3228 u125 125),Z455⟩,⟨Z783,Z1985,Z3706,Z783⟩,⟨(R u82 Z1107 82),(R u60 Z2242 60),Z3965,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u27 Z1399 27),Z2787,(R (R Z298 u66 66) u78 78)⟩,⟨Z588,Z1779,Z3323,Z588⟩,⟨(R u82 Z906 82),Z2040,Z3816,(R u82 Z906 82)⟩,⟨Z1161,(R (R Z2323 u111 111) u125 125),Z4056,Z1161⟩⟩,⟨⟨Z340,(R (R Z1473 u31 31) u61 61),(R Z2884 u55 55),Z340⟩,⟨Z632,(R u98 Z1839 98),Z3465,Z632⟩,⟨(R u82 Z1000 82),Z2064,Z3875,(R u82 Z1000 82)⟩,⟨Z1210,Z2358,Z4110,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u27 Z1247 27),(R (R Z2482 u111 111) u128 128),(R u65 Z125 65)⟩,⟨Z406,Z1527,(R u60 (R Z3094 u59 59) 60),Z406⟩,⟨(R Z748 u31 31),(R u34 Z1917 34),Z3615,(R Z748 u31 31)⟩,⟨Z1064,(R u123 (R u107 Z2199 107) 123),Z3917,Z1064⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1331 82),Z2736,(R u1 Z206 1)⟩,⟨Z512,(R (R Z1653 u80 80) u95 95),(R u63 (R u60 Z3265 60) 63),Z512⟩,⟨Z787,(R (R Z2005 u111 111) u119 119),Z3756,Z787⟩,⟨(R u82 Z1120 82),(R u107 Z2256 107),Z3972,(R u82 Z1120 82)⟩⟩,⟨⟨Z310,(R u60 (R u27 Z1404 27) 60),Z2799,Z310⟩,⟨(R Z614 u80 80),Z1799,Z3333,(R Z614 u80 80)⟩,⟨Z917,Z2044,Z3829,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z4064,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z344,Z1490,(R (R Z2907 u119 119) u128 128),Z344⟩,⟨Z657,Z1860,Z3496,Z657⟩,⟨(R u82 Z1010 82),(R u107 Z2094 107),Z3882,(R u82 Z1010 82)⟩,⟨Z1214,Z2369,Z4128,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1222,(R u63 Z2390 63),Z4137⟩,⟨Z352,(R (R Z1499 u95 95) u125 125),(R (R (R u57 Z2934 57) u59 59) u61 61),Z352⟩,⟨Z664,Z1886,Z3543,Z664⟩,⟨Z1027,(R u34 Z2135 34),Z3895,Z1027⟩⟩,⟨⟨Z139,Z1288,Z2647,Z139⟩,⟨(R u65 Z441 65),Z1539,(R Z3200 u61 61),(R u65 Z441 65)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1942 98),Z3632,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R Z1074 u81 81),(R u123 (R u107 Z2216 107) 123),Z3928,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u65 Z231 65)⟩,⟨(R u107 Z542 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u60 Z3270 60) 63),(R u107 Z542 107)⟩,⟨(R u14 Z792 14),Z2013,Z3763,(R u14 Z792 14)⟩,⟨Z1141,(R Z2297 u61 61),Z4019,Z1141⟩⟩,⟨⟨Z330,Z1437,Z2859,Z330⟩,⟨(R u14 Z620 14),(R u98 Z1826 98),Z3397,(R u14 Z620 14)⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z2052,Z3858,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨Z1190,(R u14 Z2333 14),Z4074,Z1190⟩⟩⟩,⟨⟨⟨Z88,Z1228,(R u63 Z2402 63),(R (R Z4157 u51 51) u115 115)⟩,⟨Z389,(R u14 Z1506 14),(R u60 (R u57 Z2966 57) 60),Z389⟩,⟨(R u14 Z675 14),Z1898,Z3579,(R u14 Z675 14)⟩,⟨Z1043,(R u98 Z2154 98),Z3903,Z1043⟩⟩,⟨⟨Z176,(R u82 Z1316 82),(R (R (R Z2695 u114 114) u115 115) u124 124),Z176⟩,⟨(R u65 Z449 65),Z1606,(R (R Z3225 u125 125) u128 128),(R u65 Z449 65)⟩,⟨(R u14 Z780 14),(R u98 Z1950 98),Z3686,(R u14 Z780 14)⟩,⟨(R u18 Z1094 18),Z2236,Z3935,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2781,(R u65 Z238 65)⟩,⟨(R u107 Z551 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3274 63),(R u107 Z551 107)⟩,⟨Z796,Z2021,Z3799,Z796⟩,⟨(R (R Z1155 u31 31) u55 55),Z2309,Z4050,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z334,(R (R Z1469 u31 31) u61 61),(R Z2880 u55 55),Z334⟩,⟨(R u14 Z628 14),(R u98 Z1836 98),Z3462,(R u14 Z628 14)⟩,⟨(R u18 Z983 18),Z2057,Z3866,(R u18 Z983 18)⟩,⟨Z1199,(R u14 Z2345 14),Z4105,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u27 Z1236 27),Z2459,(R u65 Z115 65)⟩,⟨(R Z403 u80 80),Z1513,(R (R (R Z3015 u114 114) u121 121) u124 124),(R Z403 u80 80)⟩,⟨Z724,(R u34 Z1906 34),Z3596,Z724⟩,⟨Z1053,(R u98 Z2161 98),(R (R Z3912 u51 51) u115 115),Z1053⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1325 82),Z2710,(R Z190 u66 66)⟩,⟨Z488,(R Z1630 u31 31),(R Z3229 u128 128),Z488⟩,⟨Z784,Z1988,Z3733,Z784⟩,⟨(R u82 Z1109 82),(R u107 Z2250 107),Z3966,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R u27 Z1400 27),Z2788,Z300⟩,⟨Z590,(R u107 Z1781 107),Z3325,Z590⟩,⟨(R u82 Z907 82),Z2041,Z3823,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2324 u111 111),(R (R Z4059 u51 51) u115 115),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z341,Z1478,Z2898,Z341⟩,⟨Z633,(R u98 Z1840 98),Z3467,Z633⟩,⟨(R u82 Z1007 82),(R u57 Z2083 57),Z3879,(R u82 Z1007 82)⟩,⟨Z1211,Z2361,Z4113,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u65 Z126 65)⟩,⟨(R u1 Z411 1),Z1528,(R u60 (R Z3096 u59 59) 60),(R u1 Z411 1)⟩,⟨(R Z749 u31 31),(R u98 Z1932 98),Z3616,(R Z749 u31 31)⟩,⟨Z1065,(R u123 (R u107 Z2204 107) 123),Z3919,Z1065⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1332 82),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u1 Z207 1)⟩,⟨(R u27 Z518 27),(R (R Z1654 u95 95) u128 128),(R u63 Z3266 63),(R u27 Z518 27)⟩,⟨(R u14 Z788 14),(R (R Z2008 u111 111) u119 119),Z3758,(R u14 Z788 14)⟩,⟨(R u82 Z1121 82),(R u107 Z2258 107),(R (R Z3975 u51 51) u115 115),(R u82 Z1121 82)⟩⟩,⟨⟨Z314,(R u60 Z1407 60),(R Z2800 u114 114),Z314⟩,⟨Z615,(R u34 Z1810 34),Z3335,Z615⟩,⟨(R u27 Z922 27),Z2045,Z3830,(R u27 Z922 27)⟩,⟨Z1182,Z2329,Z4067,Z1182⟩⟩,⟨⟨Z345,(R Z1494 u95 95),(R (R Z2909 u119 119) u128 128),Z345⟩,⟨Z658,Z1866,Z3505,Z658⟩,⟨(R u82 Z1011 82),(R u107 Z2103 107),Z3883,(R u82 Z1011 82)⟩,⟨Z1215,(R Z2377 u78 78),Z4129,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,(R u63 Z2392 63),Z4140⟩,⟨Z378,Z1500,(R (R (R u57 Z2935 57) u59 59) u61 61),Z378⟩,⟨(R Z666 u78 78),Z1892,Z3566,(R Z666 u78 78)⟩,⟨Z1037,(R u98 Z2145 98),Z3897,Z1037⟩⟩,⟨⟨Z172,(R u18 Z1293 18),(R u60 Z2665 60),Z172⟩,⟨(R u65 Z443 65),Z1541,(R Z3201 u61 61),(R u65 Z443 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1943 98),Z3639,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R (R u107 Z2218 107) u111 111),Z3930,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2753,(R u65 Z232 65)⟩,⟨Z543,(R u98 Z1735 98),(R u63 (R u60 Z3271 60) 63),Z543⟩,⟨(R u14 Z793 14),Z2016,Z3764,(R u14 Z793 14)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2299 u61 61),Z4025,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z331,(R (R Z1442 u91 91) u124 124),Z2872,Z331⟩,⟨(R u14 Z621 14),(R u98 Z1827 98),Z3439,(R u14 Z621 14)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2054,Z3860,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1191,(R u14 Z2339 14),Z4075,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1229,Z2435,Z4158⟩,⟨(R Z400 u80 80),(R u14 Z1508 14),(R u60 (R u57 Z2969 57) 60),(R Z400 u80 80)⟩,⟨(R u14 Z684 14),(R Z1900 u97 97),Z3589,(R u14 Z684 14)⟩,⟨(R Z1046 u17 17),(R u98 Z2157 98),Z3906,(R Z1046 u17 17)⟩⟩,⟨⟨Z184,(R u82 Z1319 82),(R (R (R Z2697 u114 114) u115 115) u124 124),Z184⟩,⟨(R u65 Z450 65),Z1617,(R (R Z3226 u125 125) u128 128),(R u65 Z450 65)⟩,⟨(R u14 Z781 14),(R Z1982 u55 55),Z3697,(R u14 Z781 14)⟩,⟨(R u18 Z1095 18),(R u60 Z2240 60),Z3936,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u27 Z1395 27),Z2782,(R u65 Z239 65)⟩,⟨(R u107 Z556 107),Z1746,Z3317,(R u107 Z556 107)⟩,⟨Z797,Z2031,Z3800,Z797⟩,⟨Z1156,Z2311,Z4053,Z1156⟩⟩,⟨⟨Z335,(R (R Z1470 u31 31) u61 61),(R Z2881 u55 55),Z335⟩,⟨Z630,(R u98 Z1837 98),Z3463,Z630⟩,⟨(R u82 Z997 82),Z2059,Z3873,(R u82 Z997 82)⟩,⟨Z1200,Z2356,(R (R Z4108 u51 51) u115 115),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1239 27) 57),Z2460,(R u65 Z117 65)⟩,⟨(R Z404 u80 80),Z1515,(R u60 Z3091 60),(R Z404 u80 80)⟩,⟨Z729,(R u34 Z1911 34),Z3613,Z729⟩,⟨Z1058,(R u98 Z2163 98),Z3913,Z1058⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1328 82),(R (R Z2724 u55 55) u61 61),(R Z191 u66 66)⟩,⟨Z489,(R Z1631 u31 31),(R u63 Z3235 63),Z489⟩,⟨Z785,Z1991,Z3735,Z785⟩,⟨(R u82 Z1113 82),(R u107 Z2253 107),Z3969,(R u82 Z1113 82)⟩⟩,⟨⟨Z308,(R u60 (R u27 Z1401 27) 60),Z2793,Z308⟩,⟨(R Z612 u80 80),(R u107 Z1790 107),Z3327,(R Z612 u80 80)⟩,⟨(R u82 Z910 82),Z2042,Z3826,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z4060,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z342,Z1479,Z2901,Z342⟩,⟨Z634,(R u98 Z1841 98),Z3488,Z634⟩,⟨(R u82 Z1008 82),(R (R Z2086 u33 33) u43 43),Z3880,(R u82 Z1008 82)⟩,⟨Z1212,Z2363,Z4124,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u65 Z127 65)⟩,⟨(R u1 Z421 1),Z1530,Z3177,(R u1 Z421 1)⟩,⟨(R Z750 u31 31),(R u98 Z1936 98),Z3617,(R Z750 u31 31)⟩,⟨Z1069,(R u123 (R u107 Z2206 107) 123),Z3922,Z1069⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1334 82),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u1 Z212 1)⟩,⟨(R u27 Z524 27),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3267 63),(R u27 Z524 27)⟩,⟨(R u14 Z789 14),(R (R Z2009 u111 111) u119 119),Z3759,(R u14 Z789 14)⟩,⟨Z1129,Z2262,Z3976,Z1129⟩⟩,⟨⟨Z317,Z1411,(R Z2802 u114 114),Z317⟩,⟨(R Z616 u80 80),(R u34 Z1812 34),Z3337,(R Z616 u80 80)⟩,⟨(R u27 Z934 27),Z2046,Z3831,(R u27 Z934 27)⟩,⟨Z1184,Z2330,Z4069,Z1184⟩⟩,⟨⟨Z346,(R (R Z1495 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),Z346⟩,⟨Z659,Z1872,Z3506,Z659⟩,⟨(R u82 Z1012 82),(R (R Z2115 u97 97) u121 121),Z3884,(R u82 Z1012 82)⟩,⟨Z1216,(R Z2380 u78 78),Z4132,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1225,(R u63 Z2396 63),(R (R Z4153 u51 51) u115 115)⟩,⟨Z385,(R u14 Z1503 14),(R (R (R u57 Z2938 57) u59 59) u61 61),Z385⟩,⟨(R Z669 u78 78),Z1893,Z3575,(R Z669 u78 78)⟩,⟨Z1038,(R u98 Z2148 98),Z3900,Z1038⟩⟩,⟨⟨Z173,(R u18 Z1299 18),(R (R Z2670 u50 50) u51 51),Z173⟩,⟨(R u65 Z446 65),(R Z1551 u78 78),Z3223,(R u65 Z446 65)⟩,⟨(R u14 Z778 14),(R u98 Z1944 98),Z3641,(R u14 Z778 14)⟩,⟨(R u18 Z1083 18),Z2223,Z3931,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2755,(R u65 Z233 65)⟩,⟨(R u107 Z545 107),(R u98 Z1736 98),(R u63 Z3272 63),(R u107 Z545 107)⟩,⟨Z794,Z2019,Z3774,Z794⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2300 u61 61),(R (R Z4028 u51 51) u115 115),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,(R (R Z1444 u91 91) u124 124),Z2875,Z332⟩,⟨(R u14 Z622 14),(R u98 Z1828 98),Z3452,(R u14 Z622 14)⟩,⟨Z970,Z2055,Z3861,Z970⟩,⟨Z1192,(R u14 Z2342 14),Z4078,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1231,Z2456,Z4161⟩,⟨(R Z401 u80 80),(R u14 Z1510 14),Z3010,(R Z401 u80 80)⟩,⟨(R u14 Z687 14),(R Z1901 u97 97),Z3591,(R u14 Z687 14)⟩,⟨Z1051,(R u98 Z2158 98),Z3908,Z1051⟩⟩,⟨⟨Z185,(R u82 Z1322 82),Z2700,Z185⟩,⟨(R u65 Z452 65),(R Z1628 u31 31),(R (R Z3227 u125 125) u128 128),(R u65 Z452 65)⟩,⟨Z782,(R Z1983 u55 55),Z3703,Z782⟩,⟨(R u82 Z1103 82),Z2241,Z3939,(R u82 Z1103 82)⟩⟩,⟨⟨Z277,(R u60 (R u27 Z1398 27) 60),Z2783,Z277⟩,⟨Z565,(R u107 Z1777 107),Z3318,Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2039,Z3806,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1158,Z2320,Z4055,Z1158⟩⟩,⟨⟨Z336,(R (R Z1471 u31 31) u61 61),(R Z2883 u55 55),Z336⟩,⟨Z631,(R u98 Z1838 98),Z3464,Z631⟩,⟨(R u82 Z998 82),Z2060,Z3874,(R u82 Z998 82)⟩,⟨Z1202,Z2357,Z4109,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u57 Z1242 57),Z2472,(R u65 Z118 65)⟩,⟨(R Z405 u80 80),(R u14 Z1516 14),(R u60 (R Z3093 u59 59) 60),(R Z405 u80 80)⟩,⟨(R Z747 u31 31),(R u34 Z1916 34),Z3614,(R Z747 u31 31)⟩,⟨Z1063,(R u107 Z2198 107),Z3914,Z1063⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1329 82),(R (R Z2726 u55 55) u61 61),(R Z193 u66 66)⟩,⟨(R (R Z510 u66 66) u78 78),Z1643,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z510 u66 66) u78 78)⟩,⟨Z786,Z1997,Z3739,Z786⟩,⟨(R u82 Z1115 82),(R u107 Z2254 107),Z3971,(R u82 Z1115 82)⟩⟩,⟨⟨Z309,(R u60 (R u27 Z1403 27) 60),Z2794,Z309⟩,⟨(R Z613 u80 80),(R (R Z1795 u97 97) u115 115),Z3328,(R Z613 u80 80)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2043,Z3827,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z4061,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z343,Z1481,(R (R Z2906 u119 119) u128 128),Z343⟩,⟨Z656,Z1852,Z3495,Z656⟩,⟨(R u82 Z1009 82),(R u107 Z2091 107),Z3881,(R u82 Z1009 82)⟩,⟨Z1213,Z2367,(R (R Z4127 u51 51) u115 115),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1267,(R (R (R Z2486 u80 80) u111 111) u128 128),(R u65 Z128 65)⟩,⟨(R u65 Z434 65),Z1533,(R Z3198 u61 61),(R u65 Z434 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1937 98),Z3619,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R Z1070 u81 81),(R u123 (R u107 Z2210 107) 123),Z3924,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),(R u27 Z1349 27),(R (R Z2749 u113 113) u119 119),(R u65 Z225 65)⟩,⟨(R u27 Z529 27),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3268 63),(R u27 Z529 27)⟩,⟨(R u14 Z790 14),(R (R Z2010 u111 111) u119 119),Z3760,(R u14 Z790 14)⟩,⟨Z1130,Z2267,Z3977,Z1130⟩⟩,⟨⟨Z320,(R u60 Z1412 60),(R Z2804 u114 114),Z320⟩,⟨(R Z617 u80 80),(R u34 Z1813 34),Z3339,(R Z617 u80 80)⟩,⟨(R (R Z940 u17 17) u51 51),Z2047,Z3835,(R (R Z940 u17 17) u51 51)⟩,⟨Z1187,Z2331,Z4070,Z1187⟩⟩,⟨⟨Z348,(R (R Z1496 u95 95) u125 125),(R u57 Z2922 57),Z348⟩,⟨Z660,Z1880,Z3524,Z660⟩,⟨Z1023,(R u34 Z2119 34),Z3885,Z1023⟩,⟨Z1217,(R Z2381 u78 78),(R (R Z4135 u51 51) u115 115),Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
