import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129204361715851) (lf 1080978823225868432) (lf 1139544861982818492)) (node (lf 11745222795) (lf 92487031319405306755432466) (lf 6510338139) (lf 95667175669776)) (node (lf 7896026205551422750854) (lf 4501284810151336230938) (lf 4501501009324950700074) (lf 12482723875)) (node (lf 18143888220177) (lf 12027664485213765386246) (lf 2007157) (lf 16107044931))) (node (node (lf 13355835527) (lf 15906250925) (lf 14832803989) (lf 8658034801)) (node (lf 936845489248256136) (lf 7852171315) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 32437673615371) (lf 4094124061) (lf 139104127639757) (lf 16241680498)) (node (lf 1859747) (lf 13490512009) (lf 2040023) (lf 1876058))) (node (node (lf 5033385995) (lf 97318524477583) (lf 53332287348761) (lf 3326245)) (node (lf 117108257235091) (lf 279253966913945622) (lf 61029808136231) (lf 10940022812)) (node (lf 3394471143134332141580) (lf 1135011022429913260) (lf 1974385) (lf 133052584837166)) (node (lf 96218610196615) (lf 7315497035) (lf 16712114361) (lf 15704342629))) (node (node (lf 17043571204107) (lf 97318524526737) (lf 4501428942933745877018) (lf 3162467)) (node (lf 47832447049751) (lf 66524279136281) (lf 66528037642343) (lf 100066161770526)) (node (lf 3468267126628559273998) (lf 576494841190875168) (lf 132506722107568) (lf 117660227125306)) (node (lf 12416589993) (lf 13960298638) (lf 8255135803) (lf 133056611369066)))) (node (node (node (lf 1204363) (lf 8633859947400709554314) (lf 133604958691475) (lf 1056831)) (node (lf 11745353871) (lf 133603213615283) (lf 6376087583) (lf 117657408552976)) (node (lf 972861642219094152) (lf 103916399648923) (lf 129207851638955) (lf 14362632278)) (node (lf 53328528777233) (lf 13490512007) (lf 139104933028083) (lf 14362034262))) (node (node (lf 7305658333200028598407) (lf 1433647) (lf 52232641470535) (lf 1056881)) (node (lf 3422773267) (lf 12148170901) (lf 1089999767986790562) (lf 10201096216)) (node (lf 87421711769747) (lf 8389107765) (lf 9298240007368016167116) (lf 16912769148)) (node (lf 1482915) (lf 15638143177) (lf 1990839) (lf 16241279066))) (node (node (lf 13624270987) (lf 96768768655502) (lf 66526963769369) (lf 3277107)) (node (lf 117108525703317) (lf 12416639143) (lf 495452590436827174) (lf 117658213859356)) (node (lf 121506572230797) (lf 516143) (lf 4722875450107926216784) (lf 12214362166)) (node (lf 127005875364007) (lf 15906480331) (lf 136905641238713) (lf 16241279077))) (node (node (lf 25840603750407) (lf 132503030849681) (lf 53332555817045) (lf 3309933)) (node (lf 87421443301511) (lf 101717107974297) (lf 132506789404873) (lf 10603937822)) (node (lf 10671571094) (lf 614467) (lf 67627817787443) (lf 15369453626)) (node (lf 15637749897) (lf 62128917192781) (lf 4722929499901061333084) (lf 136355548954736)))) (node (node (node (lf 1105927) (lf 4094009387) (lf 1744981) (lf 909407)) (node (lf 114908697059469) (lf 133603213598867) (lf 4722803383716721393744) (lf 126453501706256)) (node (lf 972878684850651272) (lf 103366643826858) (lf 129758144315562) (lf 1876131)) (node (lf 6509830169) (lf 15503777927) (lf 139104933028021) (lf 126458199326806))) (node (node (lf 110511187435657) (lf 61026049777679) (lf 423386199232135190) (lf 3285391)) (node (lf 10403111059) (lf 16443187381) (lf 958565) (lf 15369175064)) (node (lf 102814874558603) (lf 103916399665309) (lf 9298240007367613317292) (lf 117659421818926)) (node (lf 1482925) (lf 1663051) (lf 1117025763931635894) (lf 15435874400))) (node (node (lf 7453250302387237781643) (lf 3288719401) (lf 119311441666201) (lf 3195205)) (node (lf 30238650343447) (lf 12282290327) (lf 15638257831) (lf 126454307012636)) (node (lf 990878240020267148) (lf 4228341791) (lf 132507057856721) (lf 15369420854)) (node (lf 8486322021408760414342) (lf 14027432077) (lf 8389615723) (lf 16912449637))) (node (node (lf 87420906365063) (lf 1080961229026328744) (lf 68725718605853) (lf 3309941)) (node (lf 118207768879239) (lf 136901614182553) (lf 132506789159081) (lf 128653464518686)) (node (lf 18144022470673) (lf 1679561) (lf 549502933931802674) (lf 133053390143546)) (node (lf 90068884478223274941366282) (lf 62128917192721) (lf 139104664527069) (lf 138555109113976)))) (node (node (node (lf 11208302727) (lf 11879686315) (lf 14832836821) (lf 8658067577)) (node (lf 792713258540826760) (lf 8929061901273685835922) (lf 4722803382616941264928) (lf 136349106503696)) (node (lf 50029859676187) (lf 102816283967642) (lf 110016382146554406048989228) (lf 15704809578)) (node (lf 811043) (lf 5973352521) (lf 9298276040563618513076) (lf 136353804124246))) (node (node (lf 2885787659) (lf 4058562945784431820814) (lf 1777753) (lf 3178789)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 2007269) (lf 133051108442136)) (node (lf 837755303000948874) (lf 139100906021021) (lf 7449960551) (lf 15369355310)) (node (lf 1368103) (lf 129206375243915) (lf 576527280542253112) (lf 16643981408))) (node (node (lf 112710479126669) (lf 7583703085) (lf 1117012018962530504) (lf 3162439)) (node (lf 47830836371475) (lf 3825655849) (lf 127008828350631) (lf 136349911810076)) (node (lf 990895282651824268) (lf 4228358201) (lf 132506990739664) (lf 133053121708086)) (node (lf 11879653543) (lf 14027382927) (lf 8255332443) (lf 133056342933606))) (node (node (lf 10671497359) (lf 1466419) (lf 139103053717661) (lf 83572547584016)) (node (lf 100615985488007) (lf 1116994424494424216) (lf 9150666052578913616040) (lf 138549069316126)) (node (lf 53328528793625) (lf 1876173) (lf 16443662515) (lf 737347)) (node (lf 102815948431499) (lf 14027399313) (lf 139104597410012) (lf 102815948431499))))) (node (node (node (node (lf 1138823) (lf 129205167022219) (lf 1728595) (lf 1056891)) (node (lf 96217938911367) (lf 102816619602099) (lf 6510338135) (lf 100065222246416)) (node (lf 1253401) (lf 4501284810151336165402) (lf 4501501008774590709802) (lf 12483584058)) (node (lf 2214830105) (lf 12027736542807803314182) (lf 68727597867123) (lf 16241279043))) (node (node (lf 11208417415) (lf 15906349229) (lf 16443416725) (lf 8658034785)) (node (lf 936845489248239752) (lf 7852204085) (lf 133606435250403) (lf 95667712540696)) (node (lf 50029859659787) (lf 8389107771) (lf 139104127639725) (lf 16643981347)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 2039991) (lf 15435874394))) (node (node (lf 13624254603) (lf 96218744414351) (lf 66526426882073) (lf 3162411)) (node (lf 99516339626131) (lf 279253966913847318) (lf 495453140528414790) (lf 95667980976156)) (node (lf 86322065875085) (lf 1135011022027194524) (lf 62129856946257) (lf 136351119769646)) (node (lf 127005338443943) (lf 7315529805) (lf 16712016089) (lf 15705350250))) (node (node (lf 17043571204103) (lf 132503030849709) (lf 4501428942933745811482) (lf 3260771)) (node (lf 87421443301523) (lf 8120639541) (lf 66527500755017) (lf 102265185058846)) (node (lf 87421577519247) (lf 576494841190809632) (lf 1085497268139327664) (lf 12482986042)) (node (lf 11879653513) (lf 13960265870) (lf 2072701) (lf 136355146301546)))) (node (node (node (lf 1335435) (lf 8633913990596238000266) (lf 133055269994707) (lf 1007727)) (node (lf 6420178585566483398790) (lf 133602810945683) (lf 6376054815) (lf 9664413712)) (node (lf 972878684850667668) (lf 103916399583387) (lf 129758144512202) (lf 737315)) (node (lf 6509830173) (lf 118210990497927) (lf 139104664576213) (lf 14362083414))) (node (node (lf 84122371432583) (lf 61026184060971) (lf 423386749323591750) (lf 1056865)) (node (lf 10134659219) (lf 16443154611) (lf 827491) (lf 117657945423896)) (node (lf 87421711769739) (lf 4094009373) (lf 9298240007368016167084) (lf 100067235512366)) (node (lf 1417385) (lf 14564270217) (lf 1892567) (lf 16643981402))) (node (node (lf 11476885643) (lf 96218677297294) (lf 136903762043093) (lf 3309875)) (node (lf 954862087519248530) (lf 100617327796375) (lf 15638257891) (lf 10469720092)) (node (lf 121508719730843) (lf 516127) (lf 4722875450107926216752) (lf 117659958689846)) (node (lf 127005338427527) (lf 13758980237) (lf 136905641107641) (lf 16242221170))) (node (node (lf 87420906365067) (lf 132503030833297) (lf 53332555817037) (lf 3211631)) (node (lf 100615985504407) (lf 136901614297269) (lf 132506789404841) (lf 10603986974)) (node (lf 10671571086) (lf 680003) (lf 67627683438643) (lf 126456320278586)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 4722929499901061333052) (lf 138554572243056)))) (node (node (node (lf 4764917767) (lf 3020251149) (lf 14564368595) (lf 909375)) (node (lf 114910844559503) (lf 6863008549520194945170) (lf 4722803383716721393696) (lf 128652524994576)) (node (lf 1269787) (lf 103366643826842) (lf 129207784521898) (lf 15435874339)) (node (lf 6509830161) (lf 1035945575462789254) (lf 136905641074869) (lf 128657222615126))) (node (node (lf 110512261177481) (lf 2287612463763440320526) (lf 14564384967) (lf 3293443)) (node (lf 12013723795) (lf 12685058197) (lf 1876195) (lf 126454038577176)) (node (lf 102815008776339) (lf 139100906021045) (lf 7584211051) (lf 11677679662)) (node (lf 1876141) (lf 12175328511995280900106) (lf 2039929) (lf 15704342624))) (node (node (lf 42333143965709) (lf 3288719377) (lf 136903762043033) (lf 3227973)) (node (lf 47830836387863) (lf 828762948696850582) (lf 128108608413863) (lf 128653330300956)) (node (lf 990895282651873428) (lf 4228309039) (lf 132507057856689) (lf 126456051843126)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 8389615707) (lf 16913309820))) (node (node (lf 96216999387271) (lf 1080961229026328720) (lf 68725987057749) (lf 3252619)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 136904835670185) (lf 131951999451166)) (node (lf 2214846493) (lf 1745097) (lf 549502383035138098) (lf 136351925076026)) (node (lf 90068884532266470469812234) (lf 16174948557) (lf 139104664527037) (lf 90068884532266470469812234)))) (node (node (node (lf 13355786375) (lf 12684992683) (lf 16443449557) (lf 8658067569)) (node (lf 936828446616682632) (lf 1482805) (lf 1859683) (lf 138548129792016)) (node (lf 50031738724379) (lf 1548349) (lf 139104396091627) (lf 16107044899)) (node (lf 1368227) (lf 14027399367) (lf 9150688575524852891828) (lf 138552827412566))) (node (node (lf 1812062219) (lf 4058562945234340462606) (lf 53332287348821) (lf 3227941)) (node (lf 7748434236364146507923) (lf 1499191) (lf 1892455) (lf 136349643374616)) (node (lf 837756402512576650) (lf 139100905971869) (lf 7449960495) (lf 126455514972206)) (node (lf 56628540153895) (lf 15772246155) (lf 576527279736946744) (lf 16912449632))) (node (node (lf 918828891648401546) (lf 3288670225) (lf 51133398278171) (lf 3162443)) (node (lf 47832446984211) (lf 3825655833) (lf 15503777959) (lf 138548935098396)) (node (lf 1302559) (lf 4094107697) (lf 132506990739632) (lf 136351656640566)) (node (lf 12416524455) (lf 13624729743) (lf 8255332411) (lf 136354877866086))) (node (node (lf 11745239183) (lf 63225610018867) (lf 139103053652125) (lf 85771570872336)) (node (lf 118208171532423) (lf 1531963) (lf 1925227) (lf 11677319203)) (node (lf 2214846481) (lf 1876181) (lf 16309313747) (lf 786499)) (node (lf 129205167038635) (lf 16174948497) (lf 139104597409980) (lf 129205167038635))))) (node (node (node (node (lf 1204359) (lf 6862972516324592599178) (lf 63228026216531) (lf 1056879)) (node (lf 10671480967) (lf 100617462112403) (lf 6510338079) (lf 102264245534736)) (node (lf 119309428007063) (lf 4501284809600976371738) (lf 130307900334283) (lf 1335363)) (node (lf 53328528777241) (lf 14430052551) (lf 112434676543674628493180980) (lf 16643981379))) (node (node (lf 13355901063) (lf 15906218125) (lf 9003002018649834406036) (lf 1056889)) (node (lf 1204243) (lf 12416622771) (lf 1053968771944571042) (lf 100065759117336)) (node (lf 50031738740763) (lf 68723570860061) (lf 139104396091597) (lf 16644333688)) (node (lf 1384611) (lf 15638077641) (lf 1990887) (lf 15704342618))) (node (node (lf 10403045515) (lf 96768768688294) (lf 66526963769429) (lf 3244331)) (node (lf 117110136283283) (lf 279253416822489110) (lf 495453140528414758) (lf 100066027552796)) (node (lf 121506572230805) (lf 516155) (lf 62129856913457) (lf 138550143057966)) (node (lf 100616656707719) (lf 14027432139) (lf 16712016057) (lf 16107044965))) (node (node (lf 25840603766799) (lf 97318524493969) (lf 4501428942383386017818) (lf 3309923)) (node (lf 100615582834835) (lf 8120639529) (lf 66527500754985) (lf 10603749406)) (node (lf 87421510402190) (lf 576494840922374176) (lf 1990771) (lf 12483035194)) (node (lf 15637815465) (lf 13557612686) (lf 68727732084797) (lf 138554169589866)))) (node (node (node (lf 1335443) (lf 1417261) (lf 117661972979858) (lf 1007711)) (node (lf 1187857) (lf 102816619585683) (lf 53332555800657) (lf 9664462864)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 129758144512170) (lf 1335386)) (node (lf 2214797329) (lf 15503909063) (lf 139104664576181) (lf 14362124374))) (node (node (lf 92919001325703) (lf 61026184060967) (lf 423386749323591702) (lf 3162371)) (node (lf 10403094675) (lf 12685090997) (lf 860261) (lf 10201284632)) (node (lf 102815008792731) (lf 8389107757) (lf 8855504637150434525356) (lf 102266258800686)) (node (lf 1482921) (lf 15638012041) (lf 1892535) (lf 16912449626))) (node (node (lf 13624369291) (lf 1450033) (lf 119311441764505) (lf 3350935)) (node (lf 1237015) (lf 12282388647) (lf 128108608643239) (lf 10469769244)) (node (lf 121506572181645) (lf 4228341815) (lf 4722875450107926020144) (lf 12214550582)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 1121530463204868280) (lf 16643981413))) (node (node (lf 96216999387275) (lf 132503030800529) (lf 68725987057755) (lf 3285391)) (node (lf 118208171548823) (lf 101717107875993) (lf 136905372803273) (lf 15369224222)) (node (lf 10671538318) (lf 811075) (lf 549502933931933778) (lf 128655343566906)) (node (lf 1400875) (lf 62128917192777) (lf 4722929499901061201980) (lf 136355683172466)))) (node (node (node (lf 4765048839) (lf 7315234859) (lf 14832804051) (lf 778303)) (node (lf 97316510998665) (lf 8929043885775664726162) (lf 4722803383716721328160) (lf 131951059927056)) (node (lf 17044376608787) (lf 103366643761306) (lf 1941613) (lf 15436374118)) (node (lf 352291) (lf 1646665) (lf 139104664330421) (lf 131955757547606))) (node (node (lf 900812294115631238) (lf 4058562945784431853606) (lf 14430036119) (lf 3326211)) (node (lf 12013756563) (lf 16443220149) (lf 1908965) (lf 128653061865496)) (node (lf 102815008776331) (lf 103916399599773) (lf 7584211047) (lf 11677728814)) (node (lf 1876149) (lf 15772262603) (lf 576527280542384216) (lf 16107044960))) (node (node (lf 86321394720907) (lf 7583703087) (lf 136903762026649) (lf 3293509)) (node (lf 47832447000599) (lf 1515577) (lf 15504007367) (lf 131951865233436)) (node (lf 990895282651873420) (lf 4228309023) (lf 132507057660081) (lf 128655075131446)) (node (lf 1384489) (lf 14027415751) (lf 8389615675) (lf 128658296356966))) (node (node (lf 9731956871) (lf 1080961229026295952) (lf 68725987057741) (lf 3187075)) (node (lf 100615985488019) (lf 1116994424628740248) (lf 8855486620552901755048) (lf 133051511095326)) (node (lf 53328528793629) (lf 1876169) (lf 16443662563) (lf 138550948364346)) (node (lf 102816082665643) (lf 14027432081) (lf 139104664395965) (lf 102816082665643)))) (node (node (node (lf 10134610055) (lf 15906218155) (lf 14564368533) (lf 8658067553)) (node (lf 7674638247921714299016) (lf 3825639475) (lf 63229100089443) (lf 85772107743256)) (node (lf 32437673615379) (lf 4094124085) (lf 132507057873101) (lf 16107462768)) (node (lf 1400995) (lf 14564270279) (lf 2040051) (lf 786522))) (node (node (lf 2885804043) (lf 97318524510375) (lf 53332287348809) (lf 3260709)) (node (lf 86321931657363) (lf 31339772698647) (lf 61029942616135) (lf 138548666662936)) (node (lf 1286173) (lf 139100905906333) (lf 7449927727) (lf 128654538260526)) (node (lf 56628540203047) (lf 128656552321162) (lf 16712114409) (lf 15435874405))) (node (node (lf 918828892453707914) (lf 7583703081) (lf 67626206978075) (lf 3342667)) (node (lf 30238650327047) (lf 8120639543) (lf 1044962122311188646) (lf 10940039198)) (node (lf 3468267126628559306774) (lf 279256166004293664) (lf 1085497268139327664) (lf 138550679928886)) (node (lf 11342766217) (lf 13960298694) (lf 8255266907) (lf 138553901154406))) (node (node (lf 96217938911371) (lf 63225878470707) (lf 138553297895628) (lf 86871082516496)) (node (lf 118209782210711) (lf 67624059232283) (lf 61030076604459) (lf 11678277678)) (node (lf 53328528793617) (lf 125358554317000) (lf 16309313715) (lf 15435874371)) (node (lf 102816082649227) (lf 132505178579089) (lf 139104597278908) (lf 102816082649227))))) (node (node (node (node (lf 1335431) (lf 8633913991695816810658) (lf 118211795902611) (lf 1056863)) (node (lf 11745222791) (lf 102816485367955) (lf 6376087639) (lf 9664225296)) (node (lf 828746454143238280) (lf 103916399648939) (lf 130307900137643) (lf 14362001443)) (node (lf 2214830097) (lf 15503794375) (lf 112434676557187076642734132) (lf 16912449603))) (node (node (lf 13356032135) (lf 8707709976289488486540) (lf 1761367) (lf 8657969249)) (node (lf 3422740499) (lf 12685058227) (lf 1089997568963535010) (lf 102264782405656)) (node (lf 50031738707979) (lf 4094074909) (lf 139104396091565) (lf 16912449571)) (node (lf 1417379) (lf 14027399305) (lf 1990871) (lf 16107044954))) (node (node (lf 11476787339) (lf 96768768688270) (lf 66526963769417) (lf 3326251)) (node (lf 99516339658901) (lf 12416639155) (lf 495453140528185382) (lf 102265050841116)) (node (lf 103914386186381) (lf 516151) (lf 62129856716849) (lf 102266795671606)) (node (lf 100617059360903) (lf 14832738507) (lf 136905641238745) (lf 16108003440))) (node (node (lf 25840603750411) (lf 132503030849705) (lf 1810525) (lf 3244397)) (node (lf 118207768879251) (lf 8120639513) (lf 136905372803303) (lf 117658348077086)) (node (lf 87421510402190) (lf 581699) (lf 67627817787475) (lf 12483076154)) (node (lf 15637881001) (lf 1712209) (lf 68727731888189) (lf 133057014022256)))) (node (node (node (lf 89070240874630) (lf 3288703019) (lf 133055135768722) (lf 1007679)) (node (lf 97316511015053) (lf 133603213631667) (lf 53332555800609) (lf 15369109520)) (node (lf 972878684850667656) (lf 846779546229620890) (lf 1062978719843958954) (lf 1335392)) (node (lf 53328528744465) (lf 14430036103) (lf 139104933028053) (lf 15369683030))) (node (node (lf 92919001391241) (lf 61026184060943) (lf 423386749323493398) (lf 3187075)) (node (lf 12013707411) (lf 12416622741) (lf 893029) (lf 10201333784)) (node (lf 102814874558611) (lf 8389107741) (lf 9298226494919463764140) (lf 11677491246)) (node (lf 1876137) (lf 8560262142083443769480) (lf 1761463) (lf 1876064))) (node (node (lf 13624500363) (lf 3288719405) (lf 136903762043081) (lf 3178821)) (node (lf 30238247673875) (lf 12282388631) (lf 15638257863) (lf 15369207836)) (node (lf 846763051944411276) (lf 4228341807) (lf 4722875450107657584688) (lf 12214599734)) (node (lf 8486322024707362447522) (lf 15906513101) (lf 8389615731) (lf 16644874360))) (node (node (lf 9731956875) (lf 797232803100295312) (lf 53332555816989) (lf 3342703)) (node (lf 100615582834823) (lf 136901614280857) (lf 136905372803241) (lf 126454441230366)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 549502933931933746) (lf 131953878499386)) (node (lf 58827831894059) (lf 53331750363153) (lf 4722929499900524331068) (lf 138554706460786)))) (node (node (node (lf 9597689991) (lf 7315365933) (lf 16443416787) (lf 576527829895462974)) (node (lf 114910844559501) (lf 8929061900174174208146) (lf 4722803383716452892704) (lf 133050571571216)) (node (lf 32437673631771) (lf 846779546229620890) (lf 68727060930667) (lf 15704342563)) (node (lf 417827) (lf 5436416071) (lf 9298276040563618513108) (lf 133055269191766))) (node (node (lf 1138699) (lf 4058562945784431853582) (lf 972895731106496662) (lf 3350935)) (node (lf 14161240211) (lf 16443154581) (lf 1941733) (lf 131951596797976)) (node (lf 711654513434574986) (lf 139100906021037) (lf 7584210991) (lf 11677769774)) (node (lf 1026919682631073954) (lf 13758980235) (lf 576527280542384184) (lf 16241279072))) (node (node (lf 95118293082253) (lf 3288702993) (lf 136903761928345) (lf 3342661)) (node (lf 30238650327059) (lf 3825655861) (lf 15504007335) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 4228243487) (lf 132506789224625) (lf 131953610063926)) (node (lf 3825606697) (lf 14027415695) (lf 8255332459) (lf 131956831289446))) (node (node (lf 96217938927759) (lf 1080961228892078224) (lf 68725987057693) (lf 3219847)) (node (lf 118208171532435) (lf 1116994424628641944) (lf 9150634525732254580904) (lf 136350046027806)) (node (lf 2214846489) (lf 1745101) (lf 16443662547) (lf 14362001475)) (node (lf 129204361732267) (lf 16174948553) (lf 139104127525053) (lf 129204361732267)))) (node (node (node (lf 11208351879) (lf 12685025453) (lf 16443482325) (lf 1056893)) (node (lf 936845489248256140) (lf 4094074931) (lf 106993846205060452603936802) (lf 86871619387416)) (node (lf 50029859659795) (lf 4094124077) (lf 132507057873069) (lf 16241279011)) (node (lf 1466531) (lf 15638012103) (lf 2040039) (lf 827482))) (node (node (lf 2885902347) (lf 97318524510351) (lf 66526963769431) (lf 3309861)) (node (lf 99516071190675) (lf 279253966913945638) (lf 61029808365607) (lf 86871887822876)) (node (lf 33537319477275) (lf 851282596235411612) (lf 13503521126143666995246) (lf 131953073193006)) (node (lf 100617059377319) (lf 5436448843) (lf 16712114393) (lf 15436914790))) (node (node (lf 1171471) (lf 7583703057) (lf 4501428942933745877066) (lf 3318163)) (node (lf 47830836371463) (lf 66524279136297) (lf 1908841) (lf 95668115193886)) (node (lf 3468267126628559306766) (lf 576494841190875184) (lf 132506990543024) (lf 12482797626)) (node (lf 15637749927) (lf 114362766901390) (lf 8255266875) (lf 131957099724906))) (node (node (lf 10671480971) (lf 63225610002451) (lf 121510263619740) (lf 10939924496)) (node (lf 7896026202252887867526) (lf 4501284810151336230954) (lf 4501501009324950700106) (lf 12215148598)) (node (lf 6509830175) (lf 1630279) (lf 1099011914909499570) (lf 15704342595)) (node (lf 129205167055019) (lf 132505178546321) (lf 139104060407996) (lf 129205167055019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fce12f82550d01 0xf823fac3a306f9 0x1cea3fbc3e50736 0x1cfa3fcc7d70a6e) (w 0x1fe63fc85350a7a 0x1ee23fdc25306c9 0x1aca3fec7b109c2 0x4940ae47ff8892)) (q (w 0x22a401c34b1003 0xfd41f04805808e 0x1f6c3ff87b0900f 0x202609287648fff) (w 0x16d2228c45106f9 0xd1c395480b89c2 0xd2c0b0480d8692 0x1f5c1f88690901f))) (q (q (w 0x204e29a86169023 0x20561a382dd057d 0x1fd240bc1b90989 0x206e1f18819878a) (w 0xdf240ec193092d 0x10aa40fc3f507f2 0x7fc125482186fe 0x20960de82349047)) (q (w 0xd92413c3e7092d 0x11bc36a482984aa 0x384400482b8f4e 0x1b52416c48302fe) (w 0x2c40b5482f8642 0x7fc371483182da 0x3a40b648338dbe 0x17742ef8762906b)))) (q (q (q (w 0xd141a38746906f 0x14cc29c87d69073 0x120424187889077 0x1e2c243879c907b) (w 0x57a41ec83d107f 0x210e0bf8841824a 0x1ba240dc81b07c9 0x1baa422c481090a)) (q (w 0x2116422879d0912 0x211e0bf817b0d19 0x21261a483450e59 0x212e344838d0d21) (w 0x21360cf8291001d 0x13da427c0fd02dd 0xd7a428c39f09a6 0x138426348538646))) (q (q (w 0x215627085ba898f 0x215e12380490a21 0x216610d821d0bf5 0x18740bf832306c1) (w 0x217628d855890b7 0xd8a42fc51b0a15 0x3b40b648618696 0x2196076816890c7)) (q (w 0x5aa433c6df0e62 0x1c2400748698112 0x1caa436c07d10d7 0x1f4007486f8112) (w 0x41a438c72b0dfe 0xd141b1487385da 0x21de31586ea90eb 0x1b8a43cc4870dd1))))) (q (q (q (q (w 0x174c3ba434d869a 0x18ac3b2487b8ec6 0x21fe30f87ba90fb 0x3a440c62b0f39) (w 0x4bc09888838e1a 0x219441e48858ec6 0x2226394800e910f 0x3a445c70f001d)) (q (w 0x4a409587038e06 0xdbc31b8656911b 0x1134228488f8c82 0x2246044873288a3) (w 0x222a449c07f1105 0x1fc007489580fe 0x225424188978e12 0x5ac0b480e301da))) (q (q (w 0x226e04487349133 0x226c24180890e61 0x1c46388800e913b 0x227e3d784810f41) (w 0x22863dd84810f59 0x228e25b84b90bf1 0x3a452c0b10201 0xb743cc46ff8dfe)) (q (w 0x10fc3ad48a78e96 0x1ee2454c74f0e96 0x5aa455c74f05ba 0x22be09a88ad80fe) (w 0x3a458c089048d 0x173c2f648b3826a 0xa043188648916b 0x1c240db46318c7a)))) (q (q (q (w 0x193c1b7463d8f1e 0x12dc25c85fa8c9f 0x1f4c39481b6916f 0x68c31b86408e53) (w 0x19061a386e08c6f 0x5a23e9c07d02d5 0x22ee09988b981c6 0x220a459c7091165)) (q (w 0x91245ec1350266 0x1f40b748bf83fe 0x21ba461c1351183 0x3a462c349068e) (w 0x1442463c1350266 0x2240b748c983fe 0x2336251850c9197 0xf8a467c6250ded))) (q (q (w 0x18943dc48d1870a 0x17843d248d38c56 0x1b9a41bc8370eda 0x12243c4487990f2) (w 0x1bc243cc8790916 0x92a46ac6f30a66 0x10143d148d78392 0xc8436d48d98fb2)) (q (w 0x173c30b48db8646 0x1b5c190877091bb 0xd2c1a486de91bf 0x238e37e800e91c3) (w 0x2b421081450195 0x1bd424e86f091cb 0x23a60fe824691cf 0xd5c11c48eb8102)))))) (q (q (q (q (q (w 0x156c1d284f691db 0x14d43ef48ef8abe 0xa0c18848f18a72 0xe8c1d4856091e7) (w 0x1f7c29d873e91eb 0x14dc299873c91ef 0x144425448f791ee 0x10fc3a148f9809a)) (q (w 0x14ec3d948fb8e62 0x1e7247fc73511fb 0x240636687bb08e2 0x240e1fb84e9075d) (w 0x241625b83cf0a61 0xf8a483c5830b71 0xcbc1b049098722 0xbdc0d682f49217))) (q (q (w 0x185430387fa85eb 0x243622185b885ef 0xc02487c4271079 0x18342b7491184fa) (w 0x1ecc3d8849d1227 0x24563dc87bb0b06 0x245e1f283c50779 0x145c280491987c6)) (q (w 0x145c2ad87b49237 0x183448d491d8a2a 0x4b4375491b8c22 0xd94197817b0d9a) (w 0x1a3430a860706be 0x82448d87b504d2 0xc4c18881ed0096 0x16ac3d8849d0e1e)))) (q (q (q (w 0x1e2c2d387b70f66 0x214c3b2491f849a 0x6c415282ad123e 0x181c12681e105e6) (w 0x1e2c2d782d50c2a 0x24740f388ee90a7 0x246c28087b50a2a 0x246e3d786110c1a)) (q (w 0x6ac1a1812d1089 0xc4418c82ad05e6 0x24740f6891a923b 0x245413c827d0eca) (w 0x1ec43db849d10a6 0x16bc2d585a70e9e 0x243c3c587bb0f66 0x156c1e7852e90a7))) (q (q (w 0x243e0d781e70ac2 0xbca48ac4e10a91 0xd8248dc1ab0362 0x1409c491d8316) (w 0x24860f0826e923f 0x1e8a0e7c1db039d 0xbda491c74d037a 0x114421b42f78326)) (q (w 0x249e22485b8924b 0x24a6306827d0add 0x224a495c2790add 0x21442988938902) (w 0x4cc0b4492d908a 0x12744948763125f 0x1d343d187a90b06 0x16bc42984810f4a))))) (q (q (q (q (w 0x24b407b85a70b56 0x79c1d7492d908a 0x24b6496883c9263 0x3ec499c0f7001d) (w 0x14be25b852e926b 0x24de2d585a70fb1 0x24dc3c885a50f2d 0xa941568312926f)) (q (w 0x218c49386ac9273 0x20f42d387a90b06 0x120416a8607125a 0x1eac450884510a6) (w 0x8ea429c8530902 0x1854308892d83de 0xc6410d82089277 0x168441e493d8626))) (q (q (w 0x231c49e485390a6 0x1c3c49ec07f010a 0x18e433a862c927f 0x16da4a0c1a30002) (w 0x24fc422494389be 0x8a402f893b0eca 0x1e4342493f84f2 0x1c434549458dc6)) (q (w 0xc644228947917a 0xbdc2428481128a 0x184449d823b03da 0x24fc13c805f0c2a) (w 0x1bc449e876c85ef 0x1c643f0848504fa 0x9e411482f70f66 0xbdc2d3883c85ef)))) (q (q (q (w 0x24fe1eb856085ef 0xafa4a2c5830ded 0x224217bc61505ee 0x211444dc89b0902) (w 0x252217bc2f71293 0x20fa17bc2f7037a 0x20fe17b87b10b56 0x1c243b080891279)) (q (w 0x1e8a384c48310f2 0x20fc41e84810b56 0x16bc3a642f785ee 0x24f624082f7107f) (w 0xb4c38481b91259 0x160c24e856f04f2 0x1e643cb879101ea 0x168c2d485ad10d6))) (q (q (w 0x22743a5807f010a 0x24f443c87930f36 0x1854308860d0906 0x24b617b805f10a6) (w 0xb4c49ec1b90991 0x15bc2b682790852 0x222c07a86110c1a 0x160c24e807f010a)) (q (w 0x1edc3d888790f16 0x16a42d685af0f72 0x1eec3d9874f0b46 0xbde42982f7125a) (w 0x1ee444c82e10d5d 0x16bc2d088aa8853 0x32a429c2f7107a 0xb7417b441d883a))))))) (q (q (q (q (q (q (w 0x22660b4884485ef 0x1f6c496c5ab0f31 0x167c2d087909293 0x1c224a4c9491297) (w 0x127430689291256 0x214c24182f71292 0x1c242d087aa8e13 0xbde17b88530902)) (q (w 0x1f8a384c2530471 0x160c450492b85ba 0x251437c494d8f56 0x6f43848688928b) (w 0x252443c889d00f2 0xbdc4a685b30b42 0x1e9402f86150c22 0xbde42984810906))) (q (q (w 0x1c262ce85a10f2d 0x1c243f685a70f31 0x20f42d387a8913b 0x214c24082f7129b) (w 0x1d2c2d4879685ef 0x16bc2d38758929f 0x94c11b494f929e 0x254e19288b492a3)) (q (w 0xbdc41fc83f1079 0x217bc8530902 0xe4a316c62f0c5a 0x9e4162462f8736) (w 0x249e170892690a7 0x15c24aac02507c5 0xb8416149578b06 0xf9431783e092b3)))) (q (q (q (w 0x256e0f683028c5f 0x864105495d848e 0x2586453836092bf 0x257e125895f0491) (w 0xd824b1c24d06c5 0x9341b249658636 0x66c0ce824a92cf 0x1aea4afc95f12d3)) (q (w 0x1caa4b5c2db05ba 0x249c356496d85ba 0x181c4b7c863124f 0x1eac2c185af0e9a) (w 0x169c24087a90b42 0x1ee42c1891292e3 0x1ec43d9849d0b42 0x25c42d387b70b56))) (q (q (w 0x244e17b883d1142 0x231c09a838f1231 0xf94027888a92e7 0xc6421a80fb01ee) (w 0x244c13c897302de 0x12742c189290eca 0x1d3c3dc87b10f6e 0x22844b8870f0f66)) (q (w 0x16ac2d085af05ee 0xbde422883d0b4e 0xdf2489c2e10b71 0x9f4182492987ee) (w 0x8ea4b8c6150c1a 0xc942f6423b837a 0x25ce306860708ee 0x5a402380851265))))) (q (q (q (q (w 0x20f40ce884502d6 0x24ce0f689710226 0x181c45e808512dd 0x168424087ab0b06) (w 0x221e443892692df 0x1eac3b1858312de 0x24cc41e85a11142 0x20fc42284810c0e)) (q (w 0x249e240894d0902 0x129a499c4811299 0x5b24b8c1a10966 0x4a44418975810a) (w 0x25bc3b189730d96 0x24d42d087ab0b06 0xeec44384810e1a 0x129c3d585130b06))) (q (q (w 0x1c3441f85a10b56 0x159441e889f1142 0x120442289271266 0x1d92443c2f70c0e) (w 0x228613c827d0632 0x24d444a83bb07c9 0x1c3c21a80fb01ee 0x12c0268512924f)) (q (w 0x24044a986cc9267 0x231c3b2888b0252 0x21143dd870f0c0e 0x2114493816c8c0f) (w 0x21441e888705ee 0x249c44c89330c0e 0x1ee44b887b70b06 0x21142d085ab0b4e)))) (q (q (q (w 0x221c3dd82f7107a 0x1ee42c187b685ef 0x1d3a303c5a10b4e 0x169c3db85af1142) (w 0x11c0248512910f 0x228616e83649133 0xafa4a9c51b0a19 0x25be30a8735037a)) (q (w 0x25ce41e892702d1 0x1204386893502d1 0x25ce41e83bb12e6 0x25de0dc81ed0495) (w 0x91a4bcc0270491 0x9f43b2497b83fe 0x224042896f118e 0x1ec42d7874f02da))) (q (q (w 0x24d42d387b70b56 0x20f44b9804d0e1e 0x16842d788ab108a 0x2494356470f907a) (w 0x1eac44182e1016e 0x2141ed889f107e 0x13441e85a1076a 0x1c3c240884512e6)) (q (w 0x13441e893502da 0xafa492c84512e6 0x6f43b1896f84fa 0x25343d18891117a) (w 0x16ac30a8085107e 0x1c3449a816d124a 0x25cc026870f0902 0x17fa386c845107a)))))) (q (q (q (q (q (w 0xfc42a7470f8a0e 0x146c2fc489189c2 0x1d3c2d187b8924b 0x25ce02f8236929b) (w 0x129a4bec27d0ae5 0x129a4bfc59f0b3a 0x129a4c0c5a90b5a 0x22f410249838342)) (q (w 0x24d40b680850112 0x24d24c2c19d0096 0x26140b5816900fe 0x144c4228481033a) (w 0x169c4c1850b0a46 0x1c3444f883d0b56 0x231c102498585ee 0x5b402580850112))) (q (q (w 0x21144c2892702d2 0x142c2918513033a 0x20f42d585a71306 0x1c3617b870d113e) (w 0x249e0d8859b10b1 0x8e24c1c41b0b35 0x3441604985837a 0x10da4c4c2e1130f)) (q (w 0xb024c5c45101ce 0x6f449d498d84fa 0x17fc15a85f89277 0x86c10f8246931f) (w 0x264e0ec82469323 0x92c0ec802303a1 0x10d40b64995848e 0x12c1254435908a)))) (q (q (q (w 0xad42cd499792be 0xf1c1e485ff0bf2 0xbdc44f83bd06ee 0x1342d385a10e1a) (w 0x1d3c240883e913f 0x211444f816a907f 0x26662018572913f 0x10d621a889f07c9)) (q (w 0x17f42bf82a70525 0xfdc1f142938b52 0x266e2aa852c913f 0x156221ac4351079) (w 0xfc424c499d89d2 0x267e18d83628933 0x26863d884810f45 0x3dc0b449a38b56))) (q (q (w 0x269e422883d134b 0x12044d388bd0ec5 0xafa4d3c005108a 0x1d9446388870852) (w 0x168430a81bd134e 0x268c422800d000a 0x20f42d7883f107a 0x21444988948853)) (q (w 0x10a4443c435108a 0x1ecc24087a48853 0x10d402f893a9127 0x1c344d0883f1126) (w 0x10a441e85ab0b5e 0x20fe20f85fe8853 0x86c42c821d124e 0x3421482090366))))) (q (q (q (q (w 0x168438682f70012 0x221c114883d0b4e 0xbde21a88451136 0x20d2214c6750cb5) (w 0x94c34a4435810a 0x8a412a865b8e7e 0x196e3f9865a8e1b 0xf823f9c41906f9)) (q (w 0xe141ee48358112 0x21160d88276907b 0x15642af81e509ed 0x221e1ce837c90b3) (w 0x9ce13a81ab04e5 0x92a13ac4e10a95 0x2241f2454b8402 0x1a86350800e9127))) (q (q (w 0x3a44ac5810b71 0x1ac0b541a5834a 0x249e058816c9137 0x68a49dc28f0631) (w 0x106c2fc488f911e 0x1e2408d86c89343 0x1cc424387329347 0x17d415a8342934f)) (q (w 0x129625984a49353 0xce0d7803306f9 0xd824d5c3f1092d 0x1d0a4d6c60f0c06) (w 0x25b416049af8b3a 0x26ce2fe87449363 0x15a4318c6310345 0x17843d345698542)))) (q (q (q (w 0x26de2ee87a6936b 0x572306c60d02b9 0x25c24dcc48b01a6 0xc8c18049bb89b2) (w 0x187430b49bd86a2 0x16ac25349bf8902 0x101423044a78b4e 0x242a4e1c5e11383)) (q (w 0x18941b0490b8c3e 0x271e3148616938b 0x139c2b049c9901a 0x273609284629397) (w 0x273e15582b50621 0x27461a8811702b9 0x274e27084490b75 0x27562e9846d08c5))) (q (q (w 0xf824c9c9930495 0x19724ebc04d008a 0x41d986350c9a 0x276617385ba8c6b) (w 0x142a4edc7f90c2d 0xf8a4eec3b50a42 0x64c4d549df80f2 0x35421749e18d02)) (q (w 0x2796035816493c7 0x1d124f3c11902b9 0x188430c873f0a36 0x27ae237849293d3) (w 0x27b61aa80e102b9 0x124a4f7c2031275 0x119c24949f188da 0x27d623685e893e7)))))))) (q (q (q (q (q (q (q (w 0x1b0a4fbc4770925 0x11b423787450672 0x119c23689b313f3 0x195e32b836e9367) (w 0x1caa4fdc5d50c2d 0x138426149fd86aa 0x280639f87f913ff 0x174c2c0851513e9)) (q (w 0x1cea501c58b0e8a 0xd544c34a019402 0x1cac1aa89b0930f 0x28161f384949363) (w 0x281e3a2846d0921 0x1cec39f87f91229 0x5f42494a0987ce 0x282428d8a069417))) (q (q (w 0x125a503c3e70a2a 0x281c3a14a0982fa 0x16741c983dd11f6 0x1ccc2d389a70e6a) (w 0x28362e98616940f 0x280e3998a030e69 0x26c2507c8fb0e69 0x2cc0b486df01c2)) (q (w 0x1cac37e800f016a 0x1cc42d483bb04f2 0x15fc2ce87430b4e 0x26c650385051406) (w 0x281e192811b0601 0xf72508c1910925 0x1242509c3e10042 0x244a50aca1307ce)))) (q (q (q (w 0xf9c50949138886 0x1cfc3fc84e10a92 0x5a250bc73b0a2a 0x11b450a4a1981d2) (w 0x23ec50b851b0e8a 0x169c2ce8743134e 0x285639987351362 0xdfc33284a11401)) (q (w 0x1d432a83e30cbe 0xfc41f4868106de 0x1bec39783e707da 0x199639f84fb0e6e) (w 0x11b44d982930e89 0x2452149c6fd08ce 0x145439f87f90cca 0x10d435146658e76))) (q (q (w 0x124c0bf81910dbe 0x169c2ce88fb134e 0x1cd450a85050526 0x1ccc4d88a03000a) (w 0x1bee4b685ba8527 0x1cec39f891589c2 0x26c6012816c92db 0x26ba149c5a50525)) (q (w 0x1b7a149c29313d2 0xe4a4d7c68100f2 0x169c4d9c3dd1426 0xa4c1be83cf0792) (w 0x1182149c5a50e72 0x54c3614a01824a 0x4fe18d8113027e 0x202a501c48108bd))))) (q (q (q (q (w 0x23ec249480b8b02 0x194e329836e942b 0x285e1e483cf1365 0x2792501c46d1405) (w 0x19944f0800f118e 0x3842f086df0e5a 0x23ec21689c9019a 0x27a4398872b0dfa)) (q (w 0x1cd43a1873f0ff2 0x10442048733134e 0x159439c8a1706fa 0x16a42d282930806) (w 0xf92332c59d0b4e 0x3c1dd8513008e 0x44c23048c78726 0x38435186df1432))) (q (q (w 0x1bf4463842d01aa 0x11b42e987310e56 0x1ccc4d3873511f6 0x14743a2837d0812) (w 0x16742bd86650a36 0x100c2d285a90b4e 0x125a149c7390526 0xed44d944098322)) (q (w 0x195632a836e8af7 0x16d2332c46d0e65 0x26ba463c4e10c42 0x3a4d7c17f0326) (w 0x24d40b6812900e2 0x1b7c36186810256 0x5fc0c5819310ce 0x124237ec4270dfa)))) (q (q (q (w 0x17844e648678c46 0x178408d8462926b 0x273602d81569393 0x17b24f0c5d313b5) (w 0x174c24989d5027e 0x27f436f413f88da 0x27f6311873493d3 0x119c23685f90e89)) (q (w 0x16a44b6486790ce 0x167439a88fb0e86 0xf9c433496d8b4e 0x169c3a1873511f6) (w 0x1ce4149859d10b2 0x1cca433c73312da 0x108c20f8745027e 0x21641e2837d0b16))) (q (q (w 0x1cd447d880b0e7e 0x16042ba850b0762 0x1cec149873910ce 0x169c4d3859d0e86) (w 0x4fe2ce874313fa 0x4fa149c4e70ab1 0xb9c4e2413f8b4a 0x202e16d83648aeb)) (q (w 0xa5a252c1a10949 0x66c0e64297833e 0x74e0cd81d2839b 0x166a2cbc4b90b2d) (w 0x684254459b8972 0xa560cf82948953 0x81a102c19d0409 0x6741054207833a)))))) (q (q (q (q (q (w 0x8260ce82088417 0xa620e8c19b03a1 0x12d44284299833e 0x166625c859890a3) (w 0x13d2296c4b70a59 0x12d427c44f5896a 0x14c625b853089f3 0x14aa294c4b70a51)) (q (w 0x12d427b452b896e 0x73e0cd81ce89ef 0x25fa433c4b91305 0x6844c0496d8342) (w 0x129e0d084a692ff 0x16120f8c19503e1 0xda41d945858962 0x7ce0ca81f28767))) (q (q (w 0xa022c3c4b10b0d 0x12bc28c4281832e 0xe0e1b38382895f 0x127a1c0c3670701) (w 0x664250449f8332 0x14661c389028943 0x200a481c4b71335 0x1f42a548038912)) (q (w 0x260624089d48a97 0x26aa4b4c9691329 0x121442149838c4e 0x20b61aa882c9087) (w 0x15a24cac5d3137d 0xda431a45698962 0x18d61a5885a86d3 0x262242dc1a111f1)))) (q (q (q (w 0xd5416048f986aa 0x266e241842e9313 0x124a4d3c5d308bd 0x17544de49ab8c56) (w 0x26fe24089f0937b 0x11824eac48502b9 0x187c46e49fd8902 0x274e31189d291bb)) (q (w 0x12624f1c44113c5 0x18cc00044998c4e 0x18ce31c81a28003 0x68a31cc63b0345) (w 0x19441b741a38c7e 0x18ee335853e86df 0x198229fc66f0a7d 0x19d432c463f8cea))) (q (q (w 0x190e33a86428ca3 0x18e21b7c67706dd 0x19cc32946398ce6 0x196633686628ca7) (w 0x1952000c65f0001 0x193432346558cbe 0x66e0cd800e8c8f 0x3a0d4c1a9001d)) (q (w 0x67400741a18342 0x67e0cf800e833b 0x3a0d3c1a7001d 0x1b74007464d8e0a) (w 0x198638a800e8cbf 0x3a331c721001d 0x1b04007466b8e3a 0x19be392800e8cdb))))) (q (q (q (q (w 0x3a339c719001d 0x1c0db400f8cfe 0x2e00581b6800f 0x127a006c00d036d) (w 0xdb425041b786da 0x6de25581b6893f 0x12a224fc4ab093d 0x77c42844a18966)) (q (w 0x19d61e789028953 0x210a33bc48b13d9 0x65c2b4467f86a2 0x1b0624489348ad3) (w 0x26fa36ec04b10b5 0x121c4e147058c3a 0x1c661bf83dc8e2b 0x158238ec5390c2d))) (q (q (w 0x14bc11081ab09ee 0x2c003819e8e43 0x210e2ee86168e4b 0x223a428c3d30abd) (w 0x822271c4e309ca 0x4dc18944e58096 0x223e191887490b7 0x192a481c1250601)) (q (w 0x354216464b8002 0x270e08c8676926b 0x26224f6c52510b1 0x23dc30b4a1781c2) (w 0xf7402483bc9433 0x8842974a1b87c6 0xd8250ec5590ac2 0x4b41894a1f85ce)))) (q (q (q (w 0x288e19686369443 0x157a512c0470411 0x1c4714a2792ce 0x1582514c00b001a) (w 0x582515c4e712c6 0x46c2304a2d81c2 0xc1c983e2945f 0x26cc1de8a318092)) (q (w 0x28d62ec86169467 0x28de22180d30859 0x1764238832f0bd9 0xce42fe4a398b06) (w 0x28f62d589da9477 0x15b251fc01f0335 0x290e24d8a418b02 0x85c25786550cd1))) (q (q (w 0x2916038816c8cd3 0x185a523c583118d 0xb541b24a498bae 0x29362ed86169497) (w 0x156a527c1130ced 0xad42ff4a518a3e 0x295615a859a94a7 0x17fa52bc5d908bd)) (q (w 0x142a52ac5f914aa 0x1ce45144a59878e 0x296e0c589aa9453 0x297623389f90bfd) (w 0x297e23c847b06f9 0x100c22f4a618bfe 0x299610f85fe94c7 0x1a8a4d0c4191341))))))) (q (q (q (q (q (q (w 0x4a447146fd8dfa 0x22d410b84ae94cf 0x16ac42c42178bd2 0x29a61558312895f) (w 0x85e3298667042d 0x1562329c1910df9 0x156a1cdc39f0736 0x21d2333c55f074a)) (q (w 0xa8c2c246fd849a 0xd82151c5b50b76 0x159c463458582fe 0x29ae07188e28acf) (w 0xc54536c2a70529 0x2172538c31914df 0x274a539c3a30752 0x4c418a4a7585c2))) (q (q (w 0x238a53cc20314ef 0xc5253dc0f101ce 0x149452a4a7d83f6 0x44405580ca94ff) (w 0x28145154a81821e 0x18e432281f0940b 0x191629285f88c73 0xdf2515c51d0a15)) (q (w 0xdf2225c44f0896 0x1fd2227c45708aa 0x17fa3fac419079a 0x17f2541c523066e) (w 0x2a1e2c88a858666 0xc4418a80b50529 0x148c19e85fe9513 0x2a360c984949517)))) (q (q (q (w 0x9ba547c02f021d 0xcf45144a918432 0x2a2c3614a298676 0x26aa549c46708de) (w 0x9ac2b14a958322 0x28161918a048ac7 0x2624eac0cd13a9 0xce423f4a9780ae)) (q (w 0x2a6e29385fa9533 0x5aa38cc3b10e31 0x1c6422f4a9d80f2 0x101421547198856) (w 0xf741ce89b2953f 0x2a8e3fa85f89543 0x238a552c3b506f9 0xeca553c07500de))) (q (q (w 0x161a214c64f0852 0xa862b685730542 0x1c722b6c4411269 0x24d639e85878bae) (w 0x10f421d80410851 0x10638c845f08c2 0x1732214c5d913b5 0xefc22f44618b02)) (q (w 0x1cbc39b84950082 0x432020c4fb0e62 0x6e1c980250036 0x1cc420285d90081) (w 0x29ac0b640418b42 0xf8436f83bb086a 0x6444d7817f0d46 0x2a3434040418082))))) (q (q (q (q (w 0x1041f3842907f6 0x1c7439e40418b3e 0x1cec2ec8041077f 0x1cd43a087330b3e) (w 0x10ac00983828083 0x101438c4013885a 0x29cc4d084588707 0xed451547198a36)) (q (w 0x30606080ba9457 0x1cea45ac5831169 0x17643994a6b8e3a 0x2aa61b9847e951b) (w 0x194e39a86530925 0x216251eca8d1479 0x100c21b838507aa 0xeec3998a7b08be))) (q (q (w 0x85c28a83c10a16 0x1cbc39b87390bd2 0x1d0c2c1854109f6 0x16ac39c84a70e8a) (w 0xe141ea84ae842f 0xf0453184368783 0x1ccc1d883bb14f6 0x10e410b851b0a16)) (q (w 0x11243518445088e 0x1043a18653147a 0x1ce425387350e82 0x1cec49a8741151a) (w 0x17a210bc7410b56 0xf062c184910a86 0x12441f383830e65 0x85c47d87310e82)))) (q (q (q (w 0x1d0454687350082 0x85e1e387f28083 0x1b7a2a1c9e10e65 0x194e066816d02fe) (w 0x201a49ac3bb07c1 0x541c04807876a 0xf242ac4015898a 0x24a61f989288703)) (q (w 0x1c7241ec3f71079 0x15ea4f0c73d0ba2 0x26841be457b86e2 0x116251ec51b14e6) (w 0x5aa531c37106ee 0x2a361f28a7b809a 0x1c82555c0e11005 0xe0450e47218792))) (q (q (w 0x1c8639088588703 0x278250ec2910631 0x16943a2873b027e 0x169c2ce8a14955b) (w 0x2ac639a8041155f 0x238c0bf88310dbd 0xf8c1f083890776 0x2ab41fb8ab1135e)) (q (w 0x1042d287450a86 0x1cec3a289e10e6a 0x1bea2a1c0410b4a 0x13842d388fb0b52) (w 0x1d0c2d2873b0e7e 0x26bc24946fb8b3a 0x4fc1cd83f707c6 0x16742d388fb0a36)))))) (q (q (q (q (q (w 0x28c429283bc9063 0x1ce639c89b310b2 0x26c1f080430779 0x1ce41b88031135e) (w 0x1a8c0c9868107f6 0x1bec4188aaf0322 0x16942d3859d0a86 0xf92020c7350082)) (q (w 0x160c2da45438722 0x1cd433287448df7 0x16ac39846658082 0x14341dd82048e73) (w 0x2a4c52e87458a16 0x10a41df88318a36 0x176439c873b12e2 0x199439a87330e82))) (q (q (w 0x20c44ed43bf8082 0x4a39cc9710853 0x1cbc39b864f0ca2 0xfb424b4013880a) (w 0x12ec234846b0026 0x1d0439983bf0e7e 0x2492009c7350082 0x4c41889e19486)) (q (w 0x1cd402085d908ce 0x1ccc3a083bf080a 0x176433287390cca 0x1ccc3a087350082) (w 0x1ce61bb8a7e8027 0x119c39c88211435 0x1042ec8a190b3e 0x1d0439984050026)))) (q (q (q (w 0x1cd44138665077e 0x1764009873d14d6 0x10a2009c7330e82 0x10439a86650bb2) (w 0x1cf424e82a08853 0x167c39d89710852 0x23ec21e86550ce2 0x109c2028013087e)) (q (w 0x11ac23485d9077e 0x1cd439787370e66 0x1d0433285e30082 0x7360ec81cc8027) (w 0x2172150c3cf06f9 0x28a409f84f107ee 0x1b0c233851b0bfe 0x19c415143bf88de))) (q (q (w 0xe5427082a38caa 0x167409f873b0e86 0x1cdc1df873f0b4a 0x4c2b285e30e5e) (w 0x1ccc234846b0cca 0x29aa09fc7350082 0x4fc39e85dd0b4a 0x130a09fc7330026)) (q (w 0x167447d4015802a 0x4c39a813f0b4e 0x4fe1bb852c8027 0x194c1dfc4050859) (w 0x10424785ab0e62 0x4c4d787350026 0x4a40b344298e6a 0x1ccc21487408987))))) (q (q (q (q (w 0x26c0f18a288853 0x275c02a8155013e 0x176421489da8ca7 0x1d0a214c7330e82) (w 0x123c2d4859d122a 0x1cec39a80410026 0x10a6214873f0b4a 0x1b7c54e843514cd)) (q (w 0x1a8c4d7817f0ca6 0x1b0c21483fb0322 0x119c332873308de 0x1a0439a80130082) (w 0x4e39a80130326 0x5a2020c84d0625 0x29cc50d442981ea 0x1c52247c371073a))) (q (q (w 0x16342fe46538236 0x19c62a885f88ccb 0x1562340c40514ad 0x4a38ac37d07a6) (w 0x171c2fc40138c56 0x1cd239bc5250ab2 0x3ac0b640138026 0x1cf603c816c8e73)) (q (w 0x1cc2418c3cb00b5 0x5ac37048fb8882 0x26be2e9874c922b 0x1b124edc2030629) (w 0x11b4237875d0672 0x28a62ee87549433 0x26aa521c2010a21 0x7f418a4a5788de)))) (q (q (q (w 0x299e09486fe94bb 0x26aa535c1ed046d 0x14dc4374a7f88ee 0x2ab6173875a9527) (w 0x672557c1ff0631 0x11243824ab18096 0x2ad60f682469567 0x1d3255bc4491305)) (q (w 0x4ac5334ab988da 0x1104241849694cf 0x2af610183189577 0x1d1a55fc25f06c5) (w 0x258c1234ac18baa 0x2b1612a83629587 0xb8e171832906c1 0x93e12782510c65))) (q (q (w 0x296a563c07b12f5 0x5cc1b14a5b88de 0x2b2e15383189593 0x15541f14acd862a) (w 0x3400586fe959f 0x2a4c1f14ad18ea2 0x128412084dc95a7 0x1cac3a985a51036)) (q (w 0x1d5447a853b0a72 0xea41b9875110ba 0x260a56ac3a3073a 0x2b663418ad782fa) (w 0x206c569807b0dc2 0xdcc30884390ea2 0x1d5c29b872b0746 0xe7455c875d15aa))))))))) (q (q (q (q (q (q (q (q (w 0x7c12081cc9573 0x1b845058682839b 0x90640d886f00f6 0x13743ab81cd0ac1) (w 0x7363aa84a10a66 0x1d643a583830e99 0x10e43a985a50b56 0x2ae41d186110c16)) (q (w 0x10e43a882409417 0xe741b986110c0a 0x282c29e872b1572 0x16940e642418e9e) (w 0xf8c3aa85390ea6 0x16ac5318a1a839b 0x14e43a981cd09ce 0x7363aa85330eae))) (q (q (w 0x2b42505c46f13f9 0x29644924a63800e 0x28f427385c712e2 0x156252cc85d0a36) (w 0x11b41c14ab98b86 0x1474225874f0e96 0x1d4452c875d1572 0x734308860b0872)) (q (w 0x18144fa43838eb2 0x1d743a785830c16 0x1d640e685150a36 0x181421c86fa93eb) (w 0x27d42ac84df0eb2 0x1c6237dc3830eb6 0x27d437d875d095e 0x9043a883830eb6)))) (q (q (q (w 0x13441224383839a 0xe0e1c1874c895f 0x99c2b081df0489 0x141c2bf828b15a2) (w 0x167442c851f0a0a 0xdf437f841b0826 0xf8c1da83bb010e 0xe0c120875107ba)) (q (w 0x1d4c29e872b039a 0x17fa0e6c3830b4a 0x264c531428b8672 0x17f454585070676) (w 0x11bc3ae86c51342 0x106c20c875108da 0x2b5c3a743838e9a 0x2b4c03d86e10d06))) (q (q (w 0x1cac308843907c6 0x7360e687570a6e 0x92237dc17d13e1 0x9a412349f580e6) (w 0x2b460ff831494b3 0xf9c30886051039 0xfec341874f0872 0xe0c248481d839a)) (q (w 0xe0e30886050872 0x1cac1f281cd07ce 0x1d5c549881b0a6e 0x12463a78751103a) (w 0x249434186fb0eb9 0x1cac29b875707f6 0x181421c83d70706 0x1d443fa83e70c22))))) (q (q (q (q (w 0x282434143838836 0xf9c308860507f6 0x14dc03d872a8df7 0xf9437d87570802) (w 0x73412084390706 0xddc3a784910dc2 0x1bee2aa82468707 0xfcc1fa8ad90ead)) (q (w 0x184421c875106fa 0x124437081cd0482 0xe0e3a6874f0706 0x91a1fac5570491) (w 0x10e4504449184c6 0x1d3c1f386110c0a 0x14cc3ab83fb0d06 0x206e1c18755039a))) (q (q (w 0x21bc4498a7b0779 0x14ec395881b0dc2 0x1d54299875707e6 0xfd20e6c1cd0706) (w 0x2041f2438389a2 0x206e54f875887eb 0x20764c981d10495 0x92a504c2a70bf9)) (q (w 0x169440d4a9389b6 0x206e1bf86110872 0x7341bf8439153d 0x2162569c74b0c22) (w 0x28ac1f9851d12da 0x1d443a985350eae 0xddc2cf845895ab 0x7341208ad5071a)))) (q (q (q (w 0x1d64569874c95ab 0x732569c1cd0866 0x5fc24944338866 0x10e423686110c0a) (w 0x14d43ab8a3d0eba 0x1d3456985a50ea6 0xe4a56acad50ea2 0x1b84219886f1362)) (q (w 0x1d4c29e874f15aa 0x7341208ad30b4a 0x10ce2b289ba8483 0x1d4c1c6881b0e95) (w 0x73412087550a72 0x9a412441cd8e9a 0x206e096816a8483 0x16c2569c08907c5))) (q (q (w 0x2b4a56ac4a50afe 0x2b5e0ff8917922e 0x92a48ac34b1229 0x1bfc011802515ae) (w 0x20e448a81350162 0x21bc1a586e1101a 0x21be1a586e10692 0x1bfa48ac08902d9)) (q (w 0x1b8256bc1350266 0x2034437834b122a 0x298e3a88a6290df 0xc4a1a7c34f0c2d) (w 0xf1c4434ad98522 0x54a443c3e107c6 0x185a56dc339025e 0x2b7e1a58add8c56)))))) (q (q (q (q (q (w 0x13da570c07b0491 0x133c1cf89b30b42 0x2b8e26d81d0899f 0x742572c2210bfd) (w 0x70c1224ae783be 0xc5405a831095d3 0x2bb610f855e95d7 0x2bbe08c848902bd)) (q (w 0x105e2bb84170b35 0xf8a2bbc1890d7d 0xf72578c38f00ea 0xaac14a4af387ee) (w 0x2cc00e819e95eb 0x6ac13188ee95ef 0x2bee16d86ae95f3 0xd0a57ec2db06c1))) (q (q (w 0x2cc0cf4aff854e 0x2c0e0fe8a709603 0x92a582c1b90589 0x2a32583c19d0336) (w 0x3dc4414a8d80fe 0x3ec0b64b0981f6 0x1ed41fd868c9617 0x140a586c25504a6)) (q (w 0x229c1b24b0f8762 0x17ec1e9847e9623 0x190c3194b138bfa 0x2c5612a880a8c87) (w 0x12ae1b684ab1281 0x8da4a0c2230a61 0x2407f4b1784aa 0x6f43d84b198006)))) (q (q (q (w 0x227e1c4889e9637 0xe4a58ec39f07c5 0x3a44414b1f87ee 0x2c8e0b68b2181c6) (w 0x24224acc0d512b1 0x94c1b14b25810a 0x2ca6042816a964f 0x5aa595c39f0725)) (q (w 0x12742b74b2d8256 0x2cc62768558965f 0x2cce28683c90a25 0x2cd61ab83530dc1) (w 0x218258dcb1b0e9d 0x4b40b44b3784aa 0x2cee28f850c9673 0xc5259ec0a3108d))) (q (q (w 0x2506599850d1282 0x1f2c00580070cc5 0x1c0ce8244967f 0x2c003819b0016) (w 0x2c00387029683 0x1c4414b438ed2 0x20c0b64b458016 0xd343704b4781d2)) (q (w 0x114575865e869b 0xc541238245003e 0x11451f4b4983ea 0x27f251fc247048a) (w 0x345a14b4b880a 0x27a659a89e89687 0x28fa59ac1350629 0x345a04b4d95d6))))) (q (q (q (q (w 0x2d365a683149683 0xd2c3204b4f83ea 0x2d4e202857096a3 0x197a207c415081d) (w 0x3437680070016 0x107c2cd4b558dda 0x2d662ff8b578bf6 0x87c5adc2c70621)) (q (w 0x2d765aa86e30432 0x7d45ae82c90489 0x23841a286e316aa 0xd2c5a882ed05d2) (w 0x15841e7852e96bb 0x4cc0b74b5f8ab6 0x5a45ae4b6181c6 0x2d96156831096c7))) (q (q (w 0x2d9e0f081db0489 0xcdc2918b571505 0x2da63078b4a96af 0x10325b5c3371511) (w 0x20fc2cd440d882a 0x20fe2938af8882b 0x7dc5b6c5230a19 0x2dc6041816e96df)) (q (w 0x2dce0fa89910629 0x3a4071887102d5 0xd245ae8b6301d6 0xa945b24b63868e) (w 0x1d1c5a38ad696cb 0xd1c1a28b5d101a 0x10542cc4b7596c6 0x11b423786da882b)))) (q (q (q (w 0x2dde0e3824a8b33 0x1d9409a81331115 0x1dac448868496f3 0x184c30487730ede) (w 0x1ce45ba4891868a 0x2d740448b7596ba 0x4d404288e296f7 0x2d8c5ae88490266)) (q (w 0x2d765ba8b7b0692 0x1cfa5b1c46f16d1 0x1a8c39d873513a6 0x274c3b74b758e86) (w 0x1d9423786c696f7 0x2dfe28d855a96fb 0x26925c0c1291349 0x1f400749a58266))) (q (q (w 0x21c25c1c08300ee 0x21c61148083068e 0x1eb25c2c46d13f9 0x16662cc86cb08ee) (w 0x160c34b4b878926 0x18242dc4b898d36 0x5ac02383149717 0xd4c3984b8d826a)) (q (w 0x2bdc1894b8f8e96 0x16242fd4af782d6 0x2e4e2ce82949723 0x41a57bcb8d15ed) (w 0x3a4016810f083a 0x2e361e9852c883b 0x41a5cac3330621 0x4d40b54b97815a))))))) (q (q (q (q (q (q (w 0x2e6e0ed82489733 0x1a925cec13302d5 0x21c40b54b9f868e 0xd1c5314ba1901a) (w 0x9409a89169747 0x2b5c0b680231046 0x8c0b64ba5901a 0x2e925d4c823174f)) (q (w 0x2e844068871068e 0x2e860ff851290e3 0x21c256ac5a515a9 0x2402438c8c5173a) (w 0x169425249018b32 0x2dc575857f03fe 0x2e342fe4ad995b2 0x2e761588b8d8bf6))) (q (q (w 0x2e9612281ff16bd 0x27d25d5c1cb0491 0x6745aa8bad8382 0x66a5d7c1f503fa) (w 0x91c122807300da 0x21c45a84baf975e 0x74011824890e3 0x99c1318b549763)) (q (w 0x297c1e6847e9767 0x8845a44bb5883e 0x1bb44bf4b498446 0x2ee60fb8b3a976f) (w 0x156a5ddc5370a9d 0x1d432f4bbd83c2 0x174c3744bbf80de 0x11c1054bc18df2)))) (q (q (q (w 0x6ac5b38bc38492 0x9d25e2c1e103b6 0x2d5213ac53d04aa 0x4225e3c26b04da) (w 0x17643744bc98062 0x294c4924bcb8dea 0x2ed42ff4a538a36 0x139c2ad4bb58bf6)) (q (w 0x64c3158494979b 0x28be2f08a2e979f 0x2f462c883330bf5 0x168c5e9cb5115b9) (w 0x2f4e17b8bd297ab 0x2f4a54ac2f71529 0x1bd437785d70a72 0x1bac2d1859d0b3e))) (q (q (w 0x2f4428d8bd38de2 0x17c40f085cc97af 0x2f6627785590ac2 0x14942278a950d3d) (w 0x1bb421c87f50ab2 0x2f6e375846709de 0xf9c5e38bcf0cf9 0x1a7c2208a94979f)) (q (w 0x156c2f885cd05e2 0x1b9c5ed8bd9179e 0x119c17b86eb0b42 0x175c5ea4a9589de) (w 0x1bc429c859d0dea 0x167c37784ef16fe 0x1bac2d086e70906 0x217452486f0979f))))) (q (q (q (q (w 0x1bac31589290dea 0x173429e858f05ee 0x2ecc0f086df13d2 0x167427786ed179e) (w 0x27a62cf86ef0b46 0x62c16d862b06c1 0x1afc5a8869f0dd6 0x149418d8339089e)) (q (w 0x27a42df85f90bfa 0x2a5437685a30dc2 0x2a56473856e93d3 0x27a65eb89e916a9) (w 0x8125e7ca950de9 0x142c5bf804f1766 0x9f45e7851b0a1a 0x25b42cf86e10dde))) (q (q (w 0x13bc0d686ed0b46 0x162437a85db0b02 0x1bc25e7c9e90dc6 0x176c3158bd58e3a) (w 0x1bbc0f086f516fe 0x2f3c2cf85cd0b3a 0x13bc2d1834d0dc6 0x2f3e37582f713d2)) (q (w 0x1bd434f80d51319 0xbbc370834d0dce 0x168c2d0859d05aa 0x2f5e2c886e30b9a) (w 0x17ea212c9990849 0x101451749998a36 0x119c52f86e90d7e 0xdf25ecc6f50dda)))) (q (q (q (w 0x239c1598525084a 0x2f6449285fd0bf2 0x1bd42ed86ed0906 0x1b9c37a827d0dd6) (w 0x168c2d0859d0dc2 0x167c3778bd709da 0x1b8c5e78b550b22 0xbdc56e442593d2)) (q (w 0x1bc429c85df0dd6 0x139c37785c7124a 0x1ba452d86be979f 0x1bac1a28bcf14be) (w 0x1b8c37684ed05ee 0x2f3e212843913d2 0x1bb43fa885d17a5 0x202a5e9cbcf084a))) (q (q (w 0x19f40c98bd78c56 0x1b841a6824d178e 0x1a7c37585a30ac2 0x1bb42fc8525089e) (w 0x2684494434d8b7e 0x2f661a685550dda 0xbdc375862b0811 0x156c292844f0d3e)) (q (w 0xf9c21c86ed17b2 0x2f3c21289e9069a 0x18ac38e434d97a6 0xbdc1a2859f0dde) (w 0x249437885df0dd6 0x1b8c5e9834d0b22 0x1774374434d93d2 0x10961ff837c8813)))))) (q (q (q (q (q (w 0x1bac46784491421 0x119c34f834d0dee 0x1ba2467c3330bfa 0x175437c49e988da) (w 0x18ac43f4a118dc6 0x2f3e0c88bd690ff 0x2f4e3ad84430d49 0x1aba5ebc3a509f1)) (q (w 0x1ee25ecc43f0886 0x2f665ec86bb0882 0x2f6e3c584490d55 0x1e625eec5150bd5) (w 0x28ba5eccbd917b6 0x16bc4354a2f88de 0x1ae422087b697b7 0x2f86023824497bf))) (q (q (w 0x205a5f1c1bf16a9 0x80442b48178c26 0x2f865f0824890af 0x9225f2c5a50de9) (w 0x1fda5f3c1e503be 0x2d7a5f4c371077a 0x90c18c4beb89de 0x2fb607a828d02de)) (q (w 0x2c02474c07d11d1 0x2fbe189831503fa 0x19725f8c3470e95 0x64c37546478c8e) (w 0x17232ec8470cfa 0x189c5dd48478086 0x2fd608b830097e7 0xdf25fbc0c70221)))) (q (q (q (w 0x62c1b14bf98b2a 0xbbc5fb4bfb8642 0x3a437f4bfd889e 0xeb40884bff81c6) (w 0x25b21d4c4f70752 0x12cc4bf496d8966 0x129e25984a692ff 0x103a33ac2210ce9)) (q (w 0x10c41840b7816e 0x20c64628b50881f 0x2b8a462c07b154d 0x1e45df4aa7804e) (w 0x2efe0758bfe95c7 0x1c925ffc61f111d 0xfdc5984725801a 0x22d630c88b49663))) (q (q (w 0x2912600c487077d 0x6cc41f4c0381d2 0x12460fb8490907f 0x281a36ec4b30db9) (w 0x12244204a078ba6 0x123e1d1848e8913 0x28b2171c61905c5 0x121456f48418916)) (q (w 0x6660cc84aa890b 0x9d2255c1b116ad 0x183c30642758c42 0x278e24189e28c1b) (w 0x221a483c619120d 0xd1c58a48878832 0x2b7e1a48b16945b 0x107253fc18b14fd))))) (q (q (q (q (w 0x6ac5f5441d835a 0x2d5e0da8bfc962b 0x28e25f5c6190c2d 0x122c51b4a398c32) (w 0x28de30f85ec8917 0x119250fc623143d 0x121c22f4bfd890e 0x301e2408494980b)) (q (w 0x202a11bc349046d 0xd144fd480b868e 0x138e25684e293f7 0x2f3a604c623092d) (w 0xd244144bcf868e 0xd3e2f0834e9817 0x289a1e0c6110781 0xd1450246118c4a))) (q (q (w 0x30362408492940b 0x1222241c4830ad9 0x121c54f435186a2 0x15b61aa88408913) (w 0x296a148c29115b1 0x1fd444348418902 0x2a7e0d98af894b7 0x28b256cc0091605)) (q (w 0x14dc56f4a2d8c52 0x1076002841c95bf 0x223a57cc5cf17d5 0x64450f488f8c56) (w 0x245e0448916943f 0x1a024fdc61f13f5 0x18a46054487890e 0xf0630283c08d03)))) (q (q (q (w 0xef2502c62b1409 0x1da45a14b03809a 0x302e1a586169687 0x27fa607c32f146d) (w 0x46c5a549ff8a6a 0xc48f4c1188de 0x9c2698ae6923f 0x30561d884fe9827)) (q (w 0x13c60bc21d0415 0x2f8460b4c198a0e 0xdc42974c17848a 0xc9619288b49837) (w 0x2da260ec4df0989 0x2c7c4494b6988da 0x12dc2ad4b1f906a 0x6fc4774c1f896a))) (q (q (w 0x306c27b4c218392 0x308e09484289837 0x245c612cbe90725 0x30a6027862e984f) (w 0xf84615c3b117f9 0x2cb603e8b2c985b 0x5a2617c5a90fcd 0x21444f4c3181d6)) (q (w 0x30d603b816c9867 0x30de07a80f9160d 0x10145fe4c3982da 0x21c040865e9877) (w 0x30fe52386f8987b 0x2552620cc010dd1 0x80461c4c43810e 0x2ccc2984c39847e)))))))) (q (q (q (q (q (q (q (w 0x13843f645318a1a 0x345834c458fb2 0x2c006866e988f 0x18ba624c7cf000e) (w 0x31360018c4b8776 0x313e3cb85830f35 0x912628c0b1026d 0x2da44444c5383ee)) (q (w 0x6fc1694b698cc6 0x157c1eb850a98ab 0x3166058831298af 0x17fa62dc4711169) (w 0x105454d4c5d8a4e 0x1409b4c5f8a4e 0x2c00681a098c3 0x1c92631c4b3000e))) (q (q (w 0x340cd4c658506 0x31a624e857298cf 0x31ae3f585830fcd 0xf92597c60f165d) (w 0x4da4bcc08712f2 0xc4c15c81fd015a 0x13409b4c6d8622 0x1d2a637caeb062a)) (q (w 0x2bac5c94bd397a6 0x21c2a14b938622 0x31c60ff8b4c8a87 0xf7a639c1cb12e1) (w 0x144a26cc90509b2 0x62c24a49058776 0x31de0e282d298eb 0x92a63cc8d712e1)))) (q (q (q (w 0x9946324c7b80e6 0x71c03982d30492 0xa3c1884c7d81de 0x32065ec849298ff) (w 0x1432641c1c70cbd 0x1b8c0ff8b49176e 0x2ecc4704b49868a 0x3216039865e976f)) (q (w 0x2c4643c0450cbd 0x168c2cd4c89803a 0x14b41bb83d30bfa 0x14b62d481ab035a) (w 0x7fc4118aeb1879 0x6fc29683450dc6 0x14b6470826716a2 0x14ac0ff897f0a61))) (q (q (w 0x6ac1a286e30a5a 0x14b6470826716a2 0x184c30788e70a01 0x197a645c6f10a2e) (w 0x322c37c4c8d9762 0x31062218c409917 0x251427088cf0de5 0x185430485b90b76)) (q (w 0x2d7416a83450dc6 0x1bbc37a82b10dee 0x1bdc22185a90b5a 0x1b9c5ae869f0b46) (w 0x1b8c0fa8b550b5e 0x18565a888e1068a 0x14542ad88550de5 0x184c30786090a02))))) (q (q (q (q (w 0x1b8c45f88e70de2 0x78447086ef068a 0x16b416482d503ce 0x16bc37384430b52) (w 0x185437b8b5d0d3e 0x6c45ce42c983da 0xbe45b388e08c2b 0x19042d182c916ca)) (q (w 0xb265ae83450dc6 0x166a17cc33716a9 0x4fe5c68b59027e 0xc4418c80451321) (w 0x233e2d1864090ab 0x316c37c833305f1 0x1ba42d481bf0dea 0x2c409782d30d7e))) (q (q (w 0xb2457583190636 0x190414688cf0dee 0xc4217cc3450dc6 0xbe44704b9d851a) (w 0x4c464188e085f3 0x320e32083450dc6 0x1bdc37c8c5b0dd1 0x16a437a831b119e)) (q (w 0xc6464186bf0c82 0x316e17c83450dc6 0x2384199833717c5 0x19041a286e318b6) (w 0x316e00e8c8697c7 0xb4c62d824b11c1 0xbe432082c917c6 0x2f8e1a286e30632)))) (q (q (q (w 0x92a641c8991045 0xcdc63281bf187a 0x2f8c32082f90dda 0xd0a643c3450dc6) (w 0xbe461e4c8f8506 0x1bbc59786f09923 0x9e464888d71046 0xa3c37a8c87128a)) (q (w 0xd14371864117c6 0x2d2454a4b2f919e 0x6fc0e48c650dde 0x1bb46438945165e) (w 0x1bd413c88cf0c1e 0x1b8c3208be3051e 0xc44597c8e1068a 0x2d625f1c3450dc6))) (q (q (w 0x1432643c13f0442 0x28fa648c5310442 0x2d24632850d0a5a 0xc5417c86410dda) (w 0x238459783450dc6 0x2f8c13c8a950a5b 0x1bd430784bb12e2 0x1b8c3208b2f18fe)) (q (w 0x16b43204a95868a 0x2f8e2d686ee9693 0x28fa54ac641152a 0x2d244b8852d190e) (w 0xc5417c854111c2 0x2a544a283110506 0x2cbc4678c7f0dea 0x14b61a286e30c82)))))) (q (q (q (q (q (w 0x1bcc5db8a3f11c1 0xc4418a82830a5a 0xd1437182f9165e 0x4fc64542f98c82) (w 0x7fc0fa81ed0de6 0x168c17c83450dc6 0x14b632085ad0dde 0x2edc124801703d5)) (q (w 0x3194166865f0a5a 0xb243768283051a 0xbe40fe81f50c82 0xb4a467c3450dc6) (w 0x6fc1248a959912 0x19041648b55176e 0xd1437182f903ea 0xb241218a94965f))) (q (q (w 0xf9254ac2f90c82 0x184c30785030762 0x94281c2f903da 0x190416481c705a6) (w 0x1b8c47081ff0de2 0x24a25a4c2f9068a 0x8f45af85610b2a 0x2c409782d318da)) (q (w 0x1bb45978b490cbe 0x7f40fa86410592 0xc4c54a82f903fe 0x2cbe47083450dc6) (w 0x31f434f82e71219 0x92405882770cbe 0x2e342c0881705a6 0x14b464584e1035a)))) (q (q (q (w 0xc4c54a8b2f0de6 0xb2430486ed119e 0x1bdc0fe81f503da 0x239c2d786e70b46) (w 0x7fc32085ad0dde 0xbe41a286e311c2 0x2c440b82d28a5b 0xc4c54a8b490cbe)) (q (w 0x23840fe86410592 0x1bbc1a286e305f2 0x21c5f3481789be 0x205c1468c650cbe) (w 0x16b437788e70a5a 0x7f40fa86410dda 0xd1437188e103fe 0x239c281452d85f2))) (q (q (w 0x16b400e80250dde 0x190416481c705a6 0xc1c47081ff0de2 0xd1437182f90a5a) (w 0x205e60d8b5e8a07 0xccc64586f31842 0x1bb40df823d16aa 0x1b8c0ff81f503da)) (q (w 0x168c25d82f9068a 0x310434f48cf8c82 0x233c16980cd01ca 0x190416485a30dee) (w 0x197c29683070dea 0x1b8c47081fd0a06 0x1b9c5f182f9068a 0x19042d486410b5e))))) (q (q (q (q (w 0x11c02783e08593 0xbe629a86ee808f 0x318a281c43f0925 0xc4a296cb6516ce) (w 0x160c60746418666 0x2c0038672919f 0x2baa473c7c3001a 0x1c0ce490d83ea)) (q (w 0xd141814a95801a 0x14f429d87d4965f 0x2ede42480129693 0x23b208bc1170d95) (w 0x176c4884be380ca 0x45e09281169223 0x303e1a981bd12dd 0x306e06a84411801))) (q (q (w 0x31062ed85d70ed9 0x31b607080d10d55 0x220a63ec6230c2d 0x321e336888b08de) (w 0x2c00680071115 0x6240c286789913 0x25be1a2896e830b 0xc00f820b048d)) (q (w 0x46c09286be9917 0x325608c86c69927 0x76c0e78c8b03a1 0x1a94069874a839f) (w 0x2c0074c6d98da 0x32263d78c889917 0x2c00680070cc1 0x3459f4c978f7e)))) (q (q (q (w 0x1d6c0de87da967f 0x326e17b86169933 0xb0a64ec3fb0ac1 0xd141804c9f81c2) (w 0x2db60fd8b6c9943 0x2562651c1ed0469 0x5dc1b04ca5837a 0x3c40ce4ca785b6)) (q (w 0x16444694ca981ce 0x14cc3da4cab90fe 0x14f430b4cad8f66 0x32c6032880e995f) (w 0xb22659c34b0591 0x24a442e435786ae 0x78413845978b2e 0x26c0f18270996b))) (q (q (w 0x1dc52c4cb7813e 0x32ee2f084629973 0x149c3c985330f29 0x88404f4a8b9516) (w 0x7041244225844a 0x32fe02f8350997b 0x288a660cc4f0b6d 0x4ac4354a238652)) (q (w 0x5aa662cb471987 0x2bdc0b44cc79986 0x17643c44af7825a 0x332e1118b4c9993) (w 0x195a0f9c03d03e5 0x8e2239c47508e6 0x1e220f9c23503e6 0xa1c189423588da))))))) (q (q (q (q (q (q (w 0x33360968a9c8473 0x21aa42ac1fd10a9 0xec43604ccf825e 0x334e09488b899a3) (w 0x5aa66ac0751211 0x4943c44cd780ee 0x336e0fb88cc99b3 0x92266ec081048d)) (q (w 0x226a66fc087038e 0x20c4354ce18256 0x3396090862c99c7 0xd82673c24d17fd) (w 0xc8c30f8ce9868a 0x2f3410e8b5e99d7 0x99c131863c979b 0x33be1a2861699db))) (q (q (w 0x326a678c3b50a21 0x18d43c54cf3868a 0x1b9c2ce8635914e 0xd14481878899eb) (w 0x9f419185d519ef 0x33d4373874b0f2e 0x33e60bf878a99eb 0x1d8267dc61f06c1)) (q (w 0x33dc3734cf599ea 0x33f62ce88a699ef 0xc0467fc11310d1 0x9f419185d5068a) (w 0x44c4ad4d018f2e 0xd140b6816b12d2 0x340e675876092b7 0x61c3558cd30d91)))) (q (q (q (w 0x1f4344886b031a 0x256c682c0770106 0x1d8419185d51a06 0x12c435495b99ea) (w 0x256e67e895a9a07 0x256a683c0e30985 0x34043b0495b8b4a 0x44c6504d018e96)) (q (w 0x342e16e8cea9a13 0x256e67a895b1a01 0x2c41238bb11a05 0x1aac66286c899eb) (w 0x5ac058818d030e 0x2ad2662cd0502da 0xd140af830300be 0x25761a2895c8607))) (q (q (w 0x328255ac5a50f21 0x11c43c449a39346 0x340e06e862c9a03 0x1e22682cafd0d55) (w 0x343e6368d0d9006 0x344605980b502d1 0x344e3ca8535126d 0x18f268ac56504ce)) (q (w 0xc0a68bc33b067a 0x33f41b043038c16 0x2dfa68dc3451a33 0x14640e74d1d89d6) (w 0x256c3cd851b182e 0x17fc3338a5e9a3f 0x148c66d4d218a4e 0x14cc29a87930f22))))) (q (q (q (q (w 0x336e3c78d210f2a 0x305c29c81c30f21 0xd92690c51b0f26 0x1d841a2824d19fa) (w 0x292c15c4d238c56 0x98c31e858d018e 0x345c1268605068a 0x292e2b28d131a2a)) (q (w 0x297c2fc858b1251 0x1e3c690855f0cce 0x158268ac5651a26 0x347c1d3c3ad074e) (w 0xae452f8d1311ea 0x163406385fd0bf6 0x345468b8cdb0c7a 0x15943b0878f1496))) (q (q (w 0x1e221d6c95b0f36 0x346c3b04a4b8bc2 0x1e2c2f08adc9a27 0x1d841a2878910f2) (w 0x2a9c1f143ad875a 0x1e2c315836295bb 0x7c5734d1f868a 0x1b241908d1a9a4b)) (q (w 0x349e2f08cee9a37 0x33f467486251139 0x1b2419085650ec2 0x1d821d6c761075a) (w 0xeb43738c6d1a1a 0x2dfc29c8792875b 0x77c3c885350f2a 0xc40504d0d8386)))) (q (q (q (w 0x345c332863c9a53 0x34ae31483648ccb 0x347a696c62b17f5 0x12fc4a44d1f849a) (w 0xf40af44bf8b66 0x3740cc8121060a 0x15bc25f82c501ae 0x1e5c13e85db068a)) (q (w 0x229c16c85fd0b02 0x1e6c3a5834506ca 0xc7418f831b049a 0x12143c5862b05ee) (w 0x4863cb85db0f16 0x6663cb85db19dd 0x48668f81210dcd 0x1e42181ccd90605))) (q (q (w 0xc0c3b044bf8a72 0x13a41fb85608607 0x165429c837d0f22 0x149428d863d0f26) (w 0x16da66cc78f1a42 0x1e6445383650a8a 0x14d43c8859f0c0a 0xd145458cd90f2a)) (q (w 0x16043b0895b0f36 0x250e45389428a8b 0x1e6c2fe85450bfd 0xc0e181831b12b6) (w 0x1e5c13e85db19ed 0x1e2a2a2c7610e96 0x1d840cc8a8b8c56 0x1d8417b81210606)))))) (q (q (q (q (q (w 0x4861d686e712b6 0x484364832117e9 0x9f42ed86e7068a 0x1d843a583ad0f2e) (w 0x66668985448243 0x18943cc859d0a89 0x345433241998332 0x2bc0a9430399b6)) (q (w 0x17f214cc299016a 0xc8436482990af2 0x1d8409081990636 0x1e5a090c95b0f36) (w 0x1d8413c827d075a 0x178448141998e96 0xa6637383450f12 0x374316803d0609))) (q (q (w 0xd140ae815f01ae 0x18cc1d6c1250bc2 0x1c1c3c6877705b2 0xffc69445458e96) (w 0x96c12e86890f2a 0x57c1d6805f0c66 0xd14383878d0eee 0x15141b2824d024a)) (q (w 0x297c3c4878b0c56 0xc7c190831d0d92 0x1d2c1a2878f0532 0x48468788790dce) (w 0x256c3cd87610332 0x99433241218dce 0x345468b419984c2 0x33e409042998606)))) (q (q (q (w 0x348c3cb41218dce 0x1e2c3b0874b04fa 0xd1414c86168607 0x9f43cb895b0f36) (w 0x178418187610e96 0xa663c482f70ec2 0x21ac68b80bd02a5 0x914041807d1a1a)) (q (w 0xbfc08981ed048e 0x1e242f083450602 0x48414c86fd0f36 0x21b214cc76112b6) (w 0xc060b4816b01c6 0x178417b82990c2d 0x34143b083450f12 0xa663a58761068a))) (q (q (w 0xc0e0638d0902a5 0xc0c35582db06bd 0x345c31e85db04fa 0x66413082650f2e) (w 0x1a245458345049a 0x2d1c6634199998a 0x33d40b543039a0e 0x1a2403b8c35075b)) (q (w 0x2a2c14c8199198a 0x1d2c4ad879b0242 0x4a443541998ec2 0x2d1c181830100fa) (w 0x259a180c1210533 0xb6c5458303868a 0x160449245458d56 0x19960dc896e8af3))))) (q (q (q (q (w 0x338a1d6c3ad02d9 0x1bf60b4816d0252 0x54a383c5db19e5 0x21ac37e81290156) (w 0x15141d6808300fa 0xc6c090874b0602 0x1e2a055c7610332 0x2ac14c86ab0322)) (q (w 0xd1448840ab8242 0xc060c5878a8333 0xeb63b080ab1a35 0x1e5c2ed827d1345) (w 0x1b24190874b075a 0x2a2c18087610156 0x1e2a055c0ab0d92 0x157c1f382f718ea))) (q (q (w 0x204a180c6c908ce 0x1c244a483ad8bb6 0x29322a2c5b3068a 0x64418146fd8a72) (w 0xc0e14c86ab0f16 0x13b42cf81cf0b99 0x149c60b849317b2 0x23d433385f10a36)) (q (w 0xbdc3c78a5f08ce 0xb6c181878b0322 0x2ac3a582990d56 0x1d844ad879b0242) (w 0x64417b8c80839f 0x1c1a181c6ab0f16 0x16cc38489490a6a 0xa640e787950606)))) (q (q (q (w 0x2ac23381210ec2 0xd145fd878a8243 0x9343b081210d92 0xd1448e878a839f) (w 0x1d8409086c90642 0x1c743c94299914e 0xc042ed851b0607 0x15143ca87091292)) (q (w 0x2ac4ad879b068a 0xa642d981cf0ec2 0x2ae545812105ee 0x2812090c59f0f21) (w 0x14f43ca8791046a 0x18d437341cf8a6e 0x1cc429e8948846b 0x1e6c11a89fb0b66))) (q (q (w 0x8d643c80ab0ec2 0x2a7460181291985 0x64c36486ab0d12 0x33ea14cc18b0322) (w 0x1d841a2879b0646 0xeec683886a8603 0xfec66a807907c2 0x64c36486ab0d12)) (q (w 0x1e44180818b0322 0x14ec29e87950f26 0x185c3c587310a6e 0x17540558345114e) (w 0x8d43cd87610c3e 0xa640e7430185ee 0x1e2c18089fb0e62 0x1e6c055876105ee)))))))))) (q (q (q (q (w 0xf4c1be41cf846a 0x1e5a11ac55f11ea 0x14f455a429992de 0x1516116896e8603) (w 0x9f417fc34505fd 0x47608e8ce48c6b 0x33ba06bc0d71a05 0x292c384c53d0c56)) (q (w 0x33ca3c6c78b05ee 0x21b629e878b0c56 0x2ac398878d0ec1 0x1d842d282988f1b) (w 0x8b41af42998e96 0xd1414c8617068a 0xbdc05587310ec2 0x292c3c8878b0c56))) (q (q (w 0xa663b088a70f1a 0xa621afc58f1251 0x2ad214cc78d0242 0x1cc417b878b0e12) (w 0x165a3c6c7610156 0x17ec23c8a5f09d2 0x1e543c9851b0bfe 0x185c3c785370a76)) (q (w 0xd1438487910f1a 0xbdc0e780ab0e62 0x1b2418d878b0c56 0x292c3b082990642) (w 0x21b409041cf8ec2 0x1cc43b081cf1496 0x19c00040ab8156 0x162c2fe400180d2)))) (q (q (q (w 0x73e28d855e8243 0x8d214ccc6d0dcd 0x16a405542358832 0x1616315858489d3) (w 0x1e242cbc46d1169 0x1d843c583230f2e 0x13a63cc879b09d2 0x22d22cbc3230b2d)) (q (w 0x88428847098646 0xff421242218432 0x1e3602b809e884b 0x13a605585a309d1) (w 0x18f452984670d81 0x922436c76104ce 0x21b40e78c2107ae 0x146c28583b10f12))) (q (w 0x1e4441f85390f26 0x2ac3c785ad12fe 0xab42fd486d8dce 0x29344a748798562) (w 0xaec3b0834510da 0x2ac3c5862b05ee 0x86d8f2a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122406174417886809864421391),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,95663820357678),(10,98531513050719486512644168),(13,569517707961641409315949715604),(25,954875282531164297),(32,8965964399367460831366),(35,13960044683),(85,117660227911766),(91,133055739748507),(96,64383048328715367900954771),(107,117570471175457090184601610),(139,85765866643483),(142,117570471193471488694116358),(144,1139544311153205436),(159,626472622208523650349258932396),(194,684626314707345437),(204,517946946456313882),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194620672491619),(230,119309226336310),(231,1139543212648169648),(232,1035927981128999046),(233,1035927981531652230),(248,10994736874783114616842),(249,6044430440735662447284741625708582),(258,837765199746654346),(259,1053944579064430763),(260,1053937981860438154),(261,1053944578930204810),(267,1026942225639629000),(272,129206173704365),(274,1067467472507117710),(282,8892357585753643548848),(283,495422350444281870),(284,846779546430816403),(285,33249260347934903093248014),(288,1085463728604979342),(295,14315123789751940145186),(313,131953275027600),(314,544997684567400495),(320,11289920815357093109778),(325,1139540462862295197),(328,9003105586046356021395),(329,1121528814205984976),(330,1089971177462849682),(331,1089973376486105234),(332,7896026205551489368087),(336,1067478470241165512),(337,174245177351909003295848051172846326054978),(356,10603716638),(369,563016478035976224),(378,136351858475160),(379,95),(380,1035914783298019358),(383,549472143847866410),(384,1094492364644991023),(385,579420620639823329968979099710),(402,4612231017210392829981),(422,9335174030106943537182),(423,4722861930511809863727),(424,409860003831472142),(427,10603716655),(431,9335174032310597877969),(436,32039338462675541940060166),(439,14499591248083033849922),(448,9298244509318241714379),(449,8892380109248801398926),(461,132506990485703),(467,132504641470601),(468,74961998034774438123348116),(470,38689869487768475837907003),(473,1486246156249423882),(479,4243174525351855054870),(480,2535603294400293739227754827317336),(506,111063963394187),(516,86869673861150),(518,121510397894802),(519,111611974123661),(522,9150688575525389566132),(523,136355885244596),(526,6789163014883785252999),(530,1085492868750647441),(532,100615985512595),(537,124807925784691),(538,10671562887),(549,1121521666105204940),(551,1121521666105114777),(552,1026940026482163865),(560,1121523865061097589),(569,123315045737123898500644930),(577,436896998114123801),(578,67077592064031),(579,517964540790104138),(580,517963990832963654),(581,544983389170819097),(583,139104395927753),(584,1085496714558021774),(588,4169401060405654323217),(591,194621209395299),(592,16242262243),(594,15705358563),(595,1859799),(596,136355079839911),(597,9335169527061300076717),(599,1049465718582927530),(607,1035945569489346646),(609,716158662482223246),(611,4464621033075656671270),(615,1049453075944235176),(620,5111761502976456159723668949491854),(625,2454431560583041301546289728946210),(626,1053937981860438171),(628,138552827920470),(634,1080992019110232232),(635,1117020816129196200),(636,1117024664621220008),(641,38690090776634818378260512),(652,1085494518286459016),(660,1135039063399416012),(661,1135039063399415980),(662,8375664084311025746090),(663,1135037413930401964),(664,9298240006267967209642),(671,15053047628335269330990),(673,127007150432391),(674,34760712756848120325087279),(677,1058442130840871051),(689,8892393620597372199057),(691,37178933583191771301216339),(692,37178785752499914044407826),(694,391843406298734606),(698,544969643799085081),(699,5829873742162616893457),(700,1139543212648267893),(701,1058472370632261837),(706,436883252742389791),(707,4722884455657577889854),(715,4612231017210728636475),(716,138548934877277),(717,1117027414004367540),(771,118205889552480),(774,553960348433203222),(776,72846488431799445792161824),(778,9335133493863080468661),(790,14351864145614343323654),(791,1035945575596540038),(792,2312442300355490579888528234397714),(793,14315123789751604543522),(794,4501523500931586908202),(795,15089887040847405711394),(796,2150183021712667094620374800023562),(797,14462751817976563679278),(798,963869287847886934),(799,3187043),(800,1139513522210095258),(801,11031603344631304355874),(802,1139544862318362829),(803,2711851),(805,11326598117525976858630),(806,80273610948675),(807,14315123807345938333762),(808,3187015),(809,4243165518152532975645),(810,14942313105852063088706),(811,15052993570294320398402),(812,3285347),(813,131953073455153),(814,10604380193),(815,711649014735487006),(816,1035908187906162790),(817,1089951383434608754),(818,752164363649351735),(819,132506990485680),(820,2271899778577775247328590166507581),(821,1080944184179867760),(822,702641815480746012),(823,1116972981198831736),(824,9335151512112900833489),(825,1053922586415644778),(826,130307833077937),(827,391843406298734618),(831,436899195593678862),(832,62126165450784),(848,684627416971264024),(864,414381198463688735),(878,1090000867430719627),(893,8892398111550401233038),(894,38689869460746878073684027),(895,819735405792378934),(897,837749804301860922),(898,563003285842886688),(899,70376462598203),(900,563016481593065531),(902,131951059410991),(903,9335110968169368879275),(904,125903880405126),(906,72846340947973834312122568),(908,9335169526511544508630),(910,4722915980854969483326),(912,5111781311226121239412233716981960),(914,1026919683100868776),(916,1135006073687965820),(923,76473745654662473696542925),(924,100615985504398),(926,10671538321),(930,8707921672960638042284),(966,7674638263315883761806),(1001,96217939001483),(1017,1026942225639637192),(1018,125359158403281),(1019,13557637262),(1020,131956831797359),(1021,4722645736836022140945),(1022,1117019159009239136),(1023,1117019161626460249),(1024,28413114347620815381717014),(1025,409860003831472150),(1026,6420237140058287759494),(1027,129206374768782),(1028,837722313356206107),(1029,576490992094674969),(1030,12215238719),(1031,423355959239426062),(1032,8855473062466563088465),(1033,4722915984153504366654),(1034,66524144877606),(1035,5111781311226231937892171847663784),(1036,1026940026280878283),(1037,102815008792718),(1038,8486322025257252274310),(1039,125358554357905),(1040,896268008799526994),(1041,1058448728514674830),(1042,33249260347934903160397866),(1043,7711315536895518900256),(1044,4722875423716157022240),(1045,1080949679992873053),(1046,3579078225698459410463),(1047,1080949679992578107),(1048,12214984767),(1049,8670739917045080899614),(1050,114362766712991),(1051,15704998011),(1052,12483739711),(1053,131956831281259),(1054,132505581207753),(1055,9335169526511208620205),(1056,53332421574685),(1057,4722861937658837033022),(1058,1080963428250878096),(1059,918845935957803149),(1060,12483674175),(1061,896295497529737232),(1062,1094477525801844870),(1063,968374535870169230),(1064,1085489020191482032),(1065,806178421851078678),(1066,842270998598623371),(1067,1062978716488294539),(1068,74962293209726508034818248),(1069,56826413405898744144216202),(1070,1139543212648366288),(1071,1139543212648317130),(1072,576493740873744415),(1073,118208171548814),(1074,118208171557017),(1075,1117027414004408500),(1076,11745353882),(1077,963850593868234838),(1078,626472621175262755404039192662),(1079,12214329398),(1080,12550848575),(1081,6752269523437428572296),(1082,576493741612072992),(1083,10604257310),(1084,139104060121269),(1085,138550948356154),(1086,12483305530),(1087,2064513),(1088,1056858),(1089,80273610948698),(1090,707150362641645626),(1091,1026942225639669902),(1092,1134987379708313724),(1093,80273610948704),(1094,6862904954082770862138),(1095,563003283695075360),(1096,614090803521065516708879917104),(1097,111063963394207),(1098,1103452285570842680),(1099,7895922616162386493526),(1100,129207784038539),(1101,87421510361227),(1102,8053997654),(1103,132504641192071),(1104,4722911452513108885536),(1105,16980418780),(1106,7896026205551691227270),(1107,1117010367546572857),(1108,1117010367546597430),(1109,136351656443961),(1110,10671571083),(1111,12550660235),(1112,96768768688287),(1113,64684431147823790921138262),(1114,563016481593065532),(1115,16980418748),(1116,87421510426771),(1117,102815008759955),(1118,842260551895662682),(1119,1058448728581857446),(1120,788217356300238987),(1121,842269348257251467),(1122,80274080784430),(1123,544999334170386520),(1124,1062978718233223343),(1125,96217939001494),(1126,1094504467595583658),(1127,4612235524110098858013),(1128,118211460276366),(1129,2031745),(1130,1080992564033478686),(1131,1040432130981970062),(1132,1089997560506671187),(1133,138548934582331),(1134,563013182722654270),(1135,1089973374874959933),(1136,11678236735),(1137,783706608773414958),(1138,121508115734677),(1139,1053941280395296874),(1140,842269899086880907),(1141,102816149790859),(1142,4058499894839288782862),(1143,74962293209726508034556072),(1144,131957099716711),(1145,846779546565255338),(1146,132505715417264),(1147,131957100232815),(1148,544965794837291033),(1149,7895990143215137570841),(1150,128650310320175),(1151,128654538301536),(1152,16912711773),(1154,129207784259723),(1155,563016481593032760),(1156,127007552815239),(1157,562984042040131613),(1158,846779546028318867),(1159,76171219020309195453202601),(1161,4722911482202070376473),(1162,11745353878),(1163,1053951176201199754),(1164,128656149168266),(1165,136351858475181),(1167,102265051635847),(1168,833263249520951440),(1169,1035927975893524519),(1170,1139544862318485724),(1171,87421577486478),(1172,132506453704913),(1173,1117021357562339383),(1174,136354944974934),(1175,102815008735379),(1176,65289669010057027776749704),(1177,129207784136843),(1178,129206576070795),(1179,7651246166),(1180,102816753819802),(1181,1094477526070542490),(1182,752161617823416390),(1183,1085495067169652879),(1184,76171182131347188388020378),(1185,614088687310567357556127072342),(1186,9298275992726473170974),(1187,6899798441129872670736),(1188,8053899350),(1189,16710942806),(1190,8053850166),(1191,7651115062),(1192,4058562945234340290574),(1193,1139543212648317098),(1194,114359343890567),(1195,4612235524110098776114),(1196,4464503913093844484121),(1198,53199193063047703353057306),(1199,8633913992245169733770),(1200,614082943732089349876553842720),(1201,797207506949996576),(1202,851250702478409760),(1204,8486322025257252348046),(1205,136349642858551),(1206,2040035),(1207,517946396499173414),(1208,16242229475),(1209,5276264235128024588330),(1210,10671538311),(1211,96216797241383),(1212,111062486999175),(1213,1058448728581857422),(1214,4501523521823851372599),(1215,1859767),(1216,563003285842771994),(1217,4169401061505165950993),(1218,33249260347934903160397838),(1219,252231819058208793),(1220,252231819058208790),(1221,68916704763853643288092819),(1222,4243030392569445408790),(1223,139104060407989),(1224,103915594293390),(1225,96218677321870),(1226,563010433071145022),(1227,8633913992245169840270),(1228,1139544862318485692),(1229,436897548205604886),(1230,1085497268072218825),(1231,851250702478344224),(1232,139104060383445),(1234,118210050646163),(1235,4612109407376003186762),(1236,1103503417425625244),(1237,436900847076180000),(1238,67623992098848),(1239,100063947743286),(1240,109412078436487),(1241,1035945575999684808),(1242,131949650640955),(1243,131949650641003),(1244,3210012709596625584153),(1245,133056142303399),(1246,562982392370028570),(1247,4722929486155488100384),(1248,36876480672772091640733722),(1249,3357699264821437128733),(1250,544969643799281696),(1251,549501284328915006),(1252,3468402267055859392541),(1253,1121528813870252208),(1254,4462635249165255837419295248351370),(1255,134702725243050),(1256,3468253615829677219862),(1257,4464621029226963206169),(1258,5571353593511147724826),(1259,13959913611),(1260,576527279736946713),(1261,1058449279075696779),(1262,139103993348301),(1263,114362498146449),(1264,626470506330026353220102545490),(1265,436896997308817433),(1266,716157013214765195),(1267,28413114347605971907616790),(1268,711637467111596062),(1269,38689205319406831901343773),(1270,626472622171585122908373622984),(1271,8966176068551893532811),(1272,38690238350587407987572768),(1273,8154037394664548139040),(1274,792729752825897095),(1275,38690238350587407785787421),(1276,57128644842754463595454510),(1278,4501442453732627988506),(1279,544997684231815238),(1280,36875705900513246224801823),(1281,4612235510914348630090),(1283,4612095880082298912797),(1284,1139544860908757171),(1285,4501442453182267760666),(1286,4722929493302515032126),(1287,1117010367009726510),(1288,1135009371282956318),(1289,13960298631),(1290,5030567472635424364516660964868128),(1291,391843957598208031),(1292,57128644878783260614418486),(1293,128656820764870),(1294,1094477525197996179),(1295,544988885387018265),(1296,846779546229530781),(1297,15089999657227509891106),(1298,1053937981860438159),(1299,72846488431803294082859040),(1300,1053942376617959478),(1301,132506923581645),(1302,508936997617008665),(1303,3579091738697908314141),(1304,8486466158589485056139),(1305,8634112172072069857480),(1306,4722884457306241327166),(1307,563017031415988284),(1308,563016481593057309),(1309,1139544860908806301),(1310,9335137998015148269772),(1311,792729753094414482),(1312,1103448986633388114),(1313,1062978718233125003),(1314,87421241925767),(1315,4612231017211802476632),(1316,4722884457307113766974),(1317,117655999266875),(1319,698105774689484831),(1320,1085496718383251629),(1321,1139543212648267957),(1322,9335169527061367455956),(1323,3579091738698310746141),(1324,1085463728873414798),(1325,125359158403214),(1326,846779546028163211),(1327,1139536064882999453),(1328,9335115476166841434269),(1329,819754099772031030),(1330,1139540462862213293),(1331,6715331001493094449206),(1332,1103485275349622938),(1333,6309281903255759478798),(1334,1089975025887764626),(1335,73146911988722182323912850),(1336,8929066404872709161106),(1337,1139543212648243401),(1338,4464621029226963197977),(1339,846779545692643467),(1340,1058449279075721355),(1341,111611101692043),(1342,1058449279075852442),(1343,563003286044213277),(1344,65289816507438526236926088),(1345,1139539913106481325),(1346,1139544860908806325),(1347,1139547609687875765),(1348,8929070911221921120426),(1349,14362353750),(1350,13288857739),(1351,7969822195092963901585),(1352,797232803033186448),(1353,1040440927074992270),(1354,8412526040113959207050),(1355,6494033123002691993736),(1356,9335047913376606298299),(1357,1139544862318100653),(1358,10671571089),(1359,9150670557827942441133),(1360,1035947225669828810),(1361,9335151509363786195153),(1362,1058471270986375368),(1363,109413622153383),(1364,121509726724252),(1365,3357699267022003896351),(1366,1116992766971658265),(1367,1058448728716075162),(1368,94018647244934),(1369,4612231007314720849945),(1371,36574175444404033942659089),(1372,1121528814205870288),(1373,4722803379867624931353),(1374,1058448728715903115),(1375,4722875423716425334801),(1376,837769594638655542),(1377,52896777140706607632973856),(1378,4722875423716425457696),(1379,1058448728581857425),(1380,4722645739035112497181),(1381,851283146058317978),(1382,102816485294234),(1383,1085497815613186190),(1384,1058449279075868826),(1385,114362498277535),(1386,614092012926716688527107997874),(1387,6899902026121131114550),(1388,8929066404873044705419),(1389,9335043396029929128083),(1390,936848789326848142),(1391,62125561430030),(1392,96768768655505),(1393,80274080784414),(1394,1139531664621707437),(1395,1049465169229701254),(1396,1040428282691272873),(1397,103366643761299),(1398,1085497266528559277),(1399,3357586662186302021646),(1400,118211459817607),(1401,132504708784326),(1402,1103514961828012178),(1403,103366643671197),(1404,4612231017211601076286),(1405,83569326628919),(1406,4722645739035582267417),(1407,1135011021960085660),(1408,98416425255046),(1409,128656552321179),(1410,752135226322731030),(1411,788210208669253766),(1412,968361341193633882),(1413,118208171458695),(1414,114905407954991),(1415,7489927593560938135594),(1416,614082943732089349876553744416),(1417,1139544860371943580),(1418,9298280541963685331113),(1419,4169459590705384341518),(1420,963870386017198219),(1421,1035927976296177703),(1422,128107064926350),(1423,72846267097936696846835846),(1424,716156463526002778),(1425,716156462922023002),(1426,127007552954503),(1427,4722645739035045396497),(1428,10671571079),(1429,1049465171377447046),(1430,96217939026059),(1431,549472143847800858),(1432,136905372827849),(1433,129207784546474),(1434,846779545692659851),(1435,4722875422616041291807),(1436,102815008792726),(1437,1085496717980573866),(1438,7674638245172531699743),(1439,8929251051358054056050),(1440,8412526042313250930856),(1441,837768498281513018),(1442,8412526040113757700186),(1443,96217938993287),(1444,128658296397871),(1445,36876480686282890522845210),(1446,846779546095444138),(1447,846779546095444141),(1448,12215107647),(1449,4501528034769931788338),(1450,810742502202261534),(1451,9187397382547679944840),(1452,9335169527061367193780),(1453,846779546699489450),(1454,12416393279),(1455,9298244509318241452204),(1456,842260551761551502),(1457,34760196392146287500435482),(1458,102816753819818),(1459,101716571013289),(1460,41875590571869138056984573562346528794),(1461,76473487157030168680571050),(1462,1139539913509134509),(1463,1139539913509036205),(1464,788217356300238983),(1465,842269349196808334),(1466,74962256289185971424395310),(1467,824254950485901447),(1468,716157561896435770),(1469,594267438372170602137740836889),(1470,837755298839748666),(1471,1139543212648366256),(1472,118208171581587),(1473,788217355763310608),(1474,4612235510914348630042),(1475,76168082596386720312918048),(1476,9298248963432396005392),(1477,544999332492337208),(1478,9335151511563211866284),(1479,963870387493060671),(1480,1139547611231781052),(1481,9187325328253854843050),(1482,1139513522210095274),(1483,6789099961190064480392),(1484,102815008669835),(1485,833262699832221838),(1486,846779546565165203),(1487,100065759191064),(1488,1058470170803527855),(1489,819754099772031039),(1490,623994626140594960057253593254),(1491,91819892392071),(1492,8670811983991746445447),(1493,1040428282691043463),(1494,792729753027223687),(1495,463043982848657011876903919646),(1496,96768768532615),(1497,8892141388779454971934),(1498,9335115476167445512380),(1499,102266259095598),(1500,1085496717980590253),(1501,4722875446807511826479),(1502,1085497268139139241),(1503,716156463526002742),(1504,138549069307934),(1505,70729023428980979902275750),(1506,1053944579802652841),(1507,8892141388778314014750),(1508,7969898747490334834833),(1509,133051511169054),(1510,623997044324487282614945054891),(1511,53330005327897),(1512,1139547610761617589),(1513,9150548930945954291766),(1514,579403695678348725160533016606),(1515,1117024664621293736),(1516,136353804386393),(1517,824239005419749462),(1518,8744333220418295857212),(1519,1089954680358510679),(1520,96768768655499),(1521,4058499894839288782865),(1522,127004197142558),(1523,128104850071694),(1524,128656350494858),(1525,4612235524109763330110),(1526,56524034363536646295732371),(1527,6936818041062713122950),(1528,117659958689855),(1529,4169432588351288246319),(1531,7969822201690302128264),(1532,9335156008563756302517),(1534,4501415429385480650778),(1535,68723436552224),(1536,517963990832963606),(1537,87421443252359),(1538,4501419935184466886730),(1539,4722803382617142591520),(1540,4464548966684519170080),(1541,576527829895462943),(1542,4722803382617142657056),(1543,4243215040154167599151),(1544,36876480686282340498366493),(1545,128106460790951),(1546,7489927593561005318242),(1547,8744810635517526139046),(1548,130305752514731),(1549,4243188036150669795353),(1550,1049399193229869094),(1551,16175112368),(1552,614091105974070521880817033383),(1553,100615985537171),(1554,70730646913609444308893830),(1555,579425459516180490733518667910),(1556,8486466138244425801862),(1557,7489927583114235363354),(1558,62869382044766838754787354),(1559,131953677189232),(1560,100615985512601),(1561,132504641331335),(1562,96217938968721),(1563,6752296548333794738314),(1564,8670793970693822570655),(1565,4501523517975896342554),(1566,788216806007496734),(1567,623969536834336478325738504222),(1568,128655343706227),(1569,114360954577031),(1570,9150675058121249792105),(1571,564555066033151200969620537478),(1572,1116991675178483832),(1573,8671005660215059243142),(1574,1058472370631721099),(1575,9298249001915302977622),(1576,711654513434615946),(1577,1058442681200779430),(1578,6789226075725204103318),(1579,8892393622247847624847),(1580,846779546229465235),(1581,5829869268257387700254),(1582,1139543211641372845),(1583,76473708765689468830515373),(1584,711654513434509447),(1585,124806650757288),(1586,8412557571359201657000),(1587,68915413320611904489603206),(1588,4501523526773063172146),(1589,9298249016208954138736),(1590,963870386016215063),(1591,7490224873471770607772),(1592,1058449279075877039),(1593,1089995916138832007),(1595,6789226075724801294471),(1596,8929246549407895470222),(1597,788223404419457159),(1598,4501550550019692281918),(1599,1094478076094898346),(1601,8670987630975357599883),(1602,52896334436872588398510110),(1603,702641815480746077),(1604,98967590600800),(1605,564555065922452710034360025104),(1606,53199193135121246081597470),(1607,76169300347255247863120028),(1608,9298240006267967250602),(1609,711654509138894875),(1610,6862891406993494630427),(1611,1035926881885814886),(1612,9150620988537844391975),(1613,70376932360254),(1614,132506721845393),(1615,3210012722792375828511),(1616,549472143847866394),(1617,6309281903255759478822),(1618,36573806464468972835561497),(1619,4722645739035582259225),(1620,968367938397724810),(1621,16443154561),(1622,131957099716704),(1623,4722915978655341985839),(1624,3468199572634148716561),(1625,1294399),(1626,1080965627274182828),(1627,72543223806133316550246540),(1628,1085463728873529489),(1629,3468402267055859392538),(1630,792729753027199111),(1631,644064778452729887),(1632,623994927707701334441653354552),(1636,117655999504470),(1637,8744598960837414461610),(1638,102815008792721),(1639,64684431138816591129526358),(1640,914281307998478367),(1641,87421711753363),(1642,127007552839815),(1643,96217939001489),(1646,96768768688267),(1647,100617126535303),(1648,87421711687819),(1651,97315168149536),(1652,576493741612138528),(1653,68723436617760),(1654,8892294512816187367510),(1655,576527829895462971),(1656,129758144340138),(1657,70376932360251),(1662,1094492369409720377),(1663,11745353755),(1664,963839045975851037),(1667,716158662683549838),(1669,563016477834666016),(1672,12013789331),(1676,601703543339235547127562600480),(1678,9335137998015349260457),(1682,1049465169229701263),(1683,576521231751929915),(1685,508940846511816736),(1686,436883252675215389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240e2af86671769 0x2f9a488cc390155 0x24445bf88ef0112 0x16b43c7851b12a6) (w 0x176c18180ab12fe 0x21b42d6894f0f22 0x2ac15d8761068a 0x13a43c5862b05ee)) (q (w 0xc0e05585a30f2a 0x16b44a783ad0f21 0x2ac15d8761068a 0xeb63c5862b05ee) (w 0xc0a274c0e510d5 0x31f2181c731075a 0xbdc3b083451496 0xc0c3c8853d0f16))) (q (q (w 0xffc4ce43038f32 0xc0c2d680aa875b 0x9d628a82748607 0xc0a436c1b91945) (w 0x2eea181c0ab0b46 0xeb4530491189c2 0x256e1a28812923b 0x1bf24b3ca390d91)) (q (w 0x2c7442c46fd868a 0x27ee60a8aa09347 0x2fda502c18d0d55 0x1241104a3985d2) (w 0x29360c386c89497 0x20ee41d88f10fa9 0x1e92478c2dd06c1 0x1ea2530c5d10ba6)))) (q (q (q (w 0x192c1404aa18b9e 0x1fc423687aa8c97 0x2c7613c8814956b 0x22825fac1f516bd) (w 0x7f453b4bfb84a6 0x30562758c9c94ef 0x292261cc9c30f55 0x21c1244c758a76)) (q (w 0xd9c1b584309903 0x65c054864a9947 0x65e0438baa8153 0xbe2325c25b06c9) (w 0x185a17cc6f30b4a 0x2044c94bab9966 0x11b42e985ec9987 0x2a862e98aa0998b))) (q (q (w 0x331e2e885cf0fc1 0x31ea66cc6770eb9 0x17643d64c7b83fe 0x21c1254cdb8fde) (w 0x339629987a699c7 0x336a67ac83b0c2d 0x10fc3d54aa19542 0x13bc136856099b7)) (q (w 0x9841234cf787f6 0x1a9267dc1f519f3 0x1a7a556c96b155a 0x340e2138c6d01aa) (w 0x2a52682c3490d45 0x14846784a958016 0x25460f6895099e3 0x3426006800b026d))))) (q (q (q (q (w 0x34362ec85dd0fc1 0x1d3a552caa50a15 0x2d2430b4d0f8cee 0x343453c86629a27) (w 0x14942ff4d158bb2 0x322268bca5f06fa 0x261268dc3370666 0xb7450b49858a7a)) (q (w 0x30e661c86d89a3f 0x34863f4851b0fc5 0x14ec379851b0de1 0x11bc6064d238a6e) (w 0x28d43f64d298da6 0x34c616e88289a5f 0x73a699c5dd0f65 0xc4269ac3fb04da))) (q (q (w 0x1f2c59f4a6b94d6 0x1a6416e8682967f 0xd8c1b082531a6f 0x34ee2eb87e69a73) (w 0x238a69ec3490e69 0x11b460348e38692 0x2b421180ca9a7f 0x1fac23687a68197)) (q (w 0x1a6c236868a9a83 0x27a64f486f89a87 0xc626a2c045026d 0x1e5a6a3c725152a) (w 0xc9c1b04d498b9e 0x1b8447886f6864f 0x353619788b49a97 0x1bba5a9c60b16a5)))) (q (q (q (w 0x2ffc37c4d4f97ca 0x317619e8c5c9aa3 0x2ffa6a9c5d50f59 0x178430b8351045e) (w 0x12c425685b49aab 0x1e24070874c895b 0x16d60f682368963 0x17a42f683c30cd1)) (q (w 0x183622e860c8787 0x124a334c26b0f19 0xd2c1b2460d8c1a 0x27123c6c17f0c56) (w 0x175c3d445e78bce 0x333a6abcd0d0f4a 0x15c0aa4ccf8262 0x356621f870482ab))) (q (q (w 0x34a2630c00318c1 0x356e3f187a5087e 0x35764418a350cc5 0x357e0058c650c81) (w 0x322e003800d1915 0x4ea6b0c4770dad 0x19a26b1c003000a 0x4943a34d6587f6)) (q (w 0x35a655086169acf 0x4420aac33d02a9 0x31c0834d6b806a 0x31c19d81529adb) (w 0x354e2f08d529adf 0x2a3a6b8c2dd0f19 0x146c5e84a8f85da 0x34c63128d309ae7)))))) (q (q (q (q (q (w 0x3052527ca4f0625 0x13c464e4c1584da 0x4bc4454d7584da 0x187c6aa4d778262) (w 0x15404d461f8696 0x35e62f0879c9aab 0x15c0fd851f044d 0x35f601781069af7)) (q (w 0x35fe37781bd1029 0x36060c581930cf5 0x185a6c1c0e50cbd 0x17743f24d859aae) (w 0x16ea530ca610f5a 0x361e31582dd087e 0x1d324dbc9b70fbd 0x174c3d34a299452))) (q (q (w 0x1c40b24d898fd6 0xcc45aa416581d2 0xcc431e4d8b866a 0x298c16e8c489b1b) (w 0x279609589e49b1f 0x2c003800d0cd5 0x9f420285729b23 0x36562f086e89b27)) (q (w 0x365e2ad822316bd 0x36663f2846d0f49 0x366e1be85211549 0x185a6cec1751385) (w 0x86454a4d9f9092 0x1dc42ef87e09b43 0x175c3c94da39882 0x175c3f24da58f2e)))) (q (q (q (w 0x1bc42ef86e29b4f 0x5d40be867a9b53 0x1f8c2ee87aa82fb 0x1f542ee87a29b57) (w 0x36be2ea876c9b5b 0x36c62ef85d10ee9 0x177e3a385df0ea9 0x36ce37885d10df1)) (q (w 0x5f60be85770cf9 0x21ea2bbc5db0de9 0x3654371487b9aa6 0x365625b87449aa7) (w 0x36d62ed85d50fdd 0x36d43ba85cf0ee1 0x36de2e9868a9b6b 0x1a6a6dcc5d30f45))) (q (q (w 0x5c43664db79b6e 0x36ee2e987a082e3 0x1baa4d7c9af0eb9 0x356c3c94dbd8cee) (w 0x36fe0c886b69ab7 0x37062ec85e10ee1 0x37043b185db0f51 0x5fc0c8869e9b87)) (q (w 0x1ab42f086a69b8b 0x1ab42ec86b89b8f 0x1d342f087469b93 0x185c220860c9b97) (w 0x345a2460d81a6 0x37366e48616968b 0x2d126c8c7c71b21 0x11243b94b458f42))))) (q (q (q (q (w 0x322e3478c8a9b9f 0x61434e818f0cf5 0x63e6e786a6830b 0x35026e7c4770db1) (w 0x1fc26a0cd431306 0x14ec6ad4dcf9b9e 0x374622086b29ab7 0x36ba6e9c12d0629)) (q (w 0x146c3a24daf9b62 0x226644c8c4c8e8b 0x1fba6eac5ad0ff1 0x1f72663ccc71b4e) (w 0x1f924dfc7a3137e 0x26fa6d3cdb11b5e 0x27f26d7c6170a7a 0x1eb26d8c46d024a))) (q (q (w 0x1fba6ebc775024a 0x1c6334d619ac2 0x26d43b74c678016 0x1dcc5bd876a936b) (w 0x3766092877096f7 0x2d7a5becb7d0ec5 0x36d430b4ddb89d6 0x274440186ca9bbb)) (q (w 0x1f9c51a87a69bbf 0x378e2e787289bc3 0x144a6f2c7f91ad1 0x11043ca4de798de) (w 0x4ac4564de98d6e 0x1a9c2208760915b 0x14a41e782248883 0x1ac53d42258a56)))) (q (q (q (w 0x14ae07c8a448a53 0x1a9a53dc4771169 0xd1457c4b7b96f6 0x198c33787031112) (w 0x37ae095816895f3 0x32a581c3c71605 0x22461e40cb856e 0x316e0b18c5a987b)) (q (w 0xc12681c2bb1a05 0xd145034305868a 0x18561568614940f 0x3162517c481145d) (w 0xd1c6534c598166 0x1fee1a487fa994f 0x23ba6bdc26b1af5 0x6c462f48ef983e))) (q (q (w 0x2fb60998bec98bf 0x2fea68acd151b81 0xd4c4c24bfb8692 0x32c60bd8cb0930b) (w 0x364a698c3531a61 0x188c2dc4d938bb2 0x37be30c85b69bdb 0x279a6f8c3471141)) (q (w 0x12041df49e78902 0x352e1648d4a877f 0x28d2151c4ad0545 0x2c462d44818902) (w 0x316e1aa8c9e895b 0x33124c6c3451319 0xcd46bd4c9f8c3a 0x2fee3128bfa998b))))))) (q (q (q (q (q (q (w 0x34b21e0c60b0781 0x18946f84d2d868a 0x16161a585849af7 0x279a11acc1f0469) (w 0x5d457749e782ea 0x3e407a819c95df 0x37ce10e8a949be3 0x321c4358b4b0cc5)) (q (w 0x37d609a8113117a 0x11fc1b883cd10b1 0x6d42ff85fb083e 0x17843454df796b2) (w 0x33844454df98d0a 0x37f607c89749bf7 0x1dda6ffcdc30c2d 0x88c2984ca39946))) (q (q (w 0x1b4408d87a29c03 0x3816186816e9c07 0x216e16980e510b5 0x2e2c5c4849918d5) (w 0x260c3b244999a82 0x35061a2876f0d0a 0x1d92703c535137d 0x1f6a3b0c761087e)) (q (w 0x1dcc3f4895b92b6 0x382e21f8c009c13 0x38363f085390fb1 0x383e3f285390fb9) (w 0x23ba25fc4bf0f25 0x141c3174817902e 0xe9c01a4e11848e 0x1a340b886ea806b)))) (q (q (q (w 0x204626417182fa 0x1eec21f879a82fb 0x1db429c876a874f 0x1b4429c86d29c27) (w 0x1e8c29c87a49c2b 0x1f9c2e787ea9c2f 0x386e11f83e09c33 0x2adc3424e1d8a22)) (q (w 0xf0255bc6a70eca 0x4a70fc7a308da 0x2f543774e219a26 0x1dac2f087a297ab) (w 0x1dbc29a876a9c47 0x1ed429a87b09c4b 0x2f0e5e182449c4f 0x18f4624843f1911))) (q (q (w 0x15de2bb86e29c53 0x38ae3b285db0f6d 0x1fa43ca843f0f69 0x38be3b087729c5b) (w 0x1ba2718c46f0f55 0x2a52719cc93022e 0x14d43ed4e3583ea 0x2adc3b74e378fd2)) (q (w 0x291c3b84ab78ee6 0x38e63ba876f0ed6 0x14c242bc51510ad 0xb9c3404e3b833a) (w 0x38fe17386a09c7b 0x34141a482e716e9 0x4cc2144b759bca 0x1fe44248ddc9c83))))) (q (q (q (q (w 0x2e6603e8b989bbb 0x2dd45ec84991c7e 0x390e4c1800e8933 0x5ac722c12d1be9) (w 0x2dd424c80770c1e 0x2fb416944999966 0x31aa5f6c28d01ea 0x1dc6f68b891306)) (q (w 0x3d409982d502de 0xd2c164849917da 0x2e0a24ccb7517b2 0x64435049838326) (w 0x260c0b581351707 0x2e266e28e411b8a 0x35a441d81ff1281 0x324451f4e4792e2))) (q (q (w 0x391c6b4883b03fe 0x88c5754e4792e2 0x7fc28685311c93 0x12647238d691076) (w 0x12665ba89711712 0x1b1c6708c2315f1 0x1dd455b82c913ee 0x2f641a286130696)) (q (w 0xc8c64f49f78932 0x2ade3f58c6b0f4e 0x27dc71c86171c0e 0x27de24c8db517b2) (w 0x1aca57cc1910d4d 0xd140c886170a6a 0x36d44fb8dbf15f2 0x2e1a24cc5a90932)))) (q (q (q (w 0x16bc24c49f78262 0x19ac29a86608933 0x238409a816896eb 0x31ac45d88e298d7) (w 0x2222471c8e101d6 0x230c3318661148e 0x32cc5ae80eb17da 0x230c3354a4791c6)) (q (w 0xb240758c6b97da 0x238c5238b5d0696 0x260c0b64a478932 0xd245074e4781d6) (w 0x230c5ed4a0f8b5e 0xd2c16480eb17da 0x2d74523843f141e 0x30fc37a4a478932))) (q (q (w 0x291c6f24c3f8dde 0x250649989409bcb 0x381c5508a470c2d 0x392e45d8e469c0f) (w 0x1264703817f187e 0x7f44a04c3f9bca 0x14c4724866a9283 0x33d44a081ff0a1a)) (q (w 0x379461f8e191283 0xe9a61fca4712e2 0x33d62d7894f0b9e 0x381e29a85af0f21) (w 0x185a67ac2bb19e9 0x250421f8cf51c0e 0x30fc21f8de519ea 0x25062d48971148e)))))) (q (q (q (q (q (w 0x97c4484a479bba 0x22460758c350d0a 0xd143b7834b0592 0x1f7470f87d8987f) (w 0x308c7234cf58a6a 0x36d467a86169bbb 0x12644a08a47187e 0x12664a08e39156e)) (q (w 0x291e21f85af0605 0x313224cc9410932 0x16a424c494180de 0x13844ec8d048933) (w 0x283c47183490e76 0xc5419b8d5e8e77 0xc64165824a91c7 0x230c09a807d13b3))) (q (q (w 0x274c3304ab783fa 0x2adc72086a11c7e 0x230c61a8e4293a7 0x274c5ae80eb17da) (w 0x21aa4e9c34b0592 0x2d740758bed1186 0x2ade2d7843f17b2 0x274c5f6ce4b1711)) (q (w 0x1cec1a582c9156e 0x1a9c1738b7a8e77 0x30d46a049d3868a 0xb2442489d301d6) (w 0x63a4e9c73b0696 0xd2c16483451122 0x391c09486c69123 0x274c57c818b1862)))) (q (q (q (w 0x21241a582c91122 0x19aa39dc3450e76 0x19aa448c0f51732 0xb2444888c3125e) (w 0x1dbc1a4834b0e7e 0x5ba39dc3450e76 0x7e46af473f80f2 0x7e409f489191c6)) (q (w 0xa0c147819f14f2 0xce418a8313051a 0x1a041738dcc91c7 0x1cec00987f90b52) (w 0x1e8c24087d8925f 0x274e19c8af68903 0x62c0c88dc50d3a 0xc62497c499125e))) (q (q (w 0x80c6c24b7b8b6a 0x1fe412a899f062a 0x2e6639d85a90026 0x19b419c819d0629) (w 0x39432f888313ce 0xa346ae49e7819a 0x4c12a899f0626 0xa340ce4c3f8b52)) (q (w 0x30fa67ac3150626 0x2e6639d87f91732 0x185c6ab82750a21 0x12c02680130ff2) (w 0x1cec3fc85a90902 0x17646fa44819732 0x22f409685af0cc6 0x21b442d4c3f8266))))) (q (q (q (q (w 0x95409b828d173a 0x4bc68a888490b7 0x1a0430b82d510b6 0x267c2d482fb0026) (w 0x4c12a85a9187e 0x1cec3fc8b990902 0x3cc2744481925e 0x30c447186be81e7)) (q (w 0x5fc0c5892f0932 0x4c435f44e98902 0x3ac6c1485b826a 0x4cc096866c90db) (w 0x1afc097865e91c7 0x5fc274885b11c6 0x3782240c4810316 0x12043fc873b0b52))) (q (q (w 0x13a62eb87de8903 0x37e442dc06f1269 0x24be41b83e707e2 0x24d638185e11105) (w 0x41a5cccb7d0925 0x16a46e14c31817a 0x12043fc8617187f 0xcec00644818e76)) (q (w 0xc452f815502a6 0x24d268ac0bd005e 0x5a249acd530852 0x3506350865f10da) (w 0x357609580eb0d39 0x21b6058886d0d41 0x354c0228d5d02d9 0x360e094882a9abf)))) (q (q (q (w 0x20ea4ecc1fd13b1 0x241441d4c4b9896 0x6fc25b8890920b 0x22460fe8c830a1a) (w 0x25c448286171aae 0x36160fe8319051e 0x14429080970801 0x20412383e10fee)) (q (w 0x20ec10083bb0a22 0x1524126885680a3 0x16a42bb44018a9e 0x24bc27084008a93) (w 0x14430b88371c46 0x120439d84991b0a 0x153e39d86168803 0x215e02285af1895))) (q (q (w 0x16a46ab89710a25 0x153c497c04b009a 0x3152200c40110ae 0xcdc1b0800d05aa) (w 0x33d407986410636 0x21ac355878f051a 0x7fc146831881e7 0x1bbc40087a29897)) (q (w 0x200629a80cd01ea 0x18ba46cc5a911b1 0x17c33f4c2b9856 0x1e8c09288d91856) (w 0x200446586ef0a6a 0x312c71285350606 0x151c1b2467f9076 0x16bc33f4547892e)))))))) (q (q (q (q (q (q (q (w 0x120439d854f16ea 0x16a4331454f8802 0x355a33fc8830bb2 0x30fc62588018b52) (w 0x1004240854f0cfe 0x31565ba86168a9f 0x11bc2d785030f21 0x4bc40987a30da2)) (q (w 0x153c39d840118aa 0x1ec46c8c2a8a07 0x44c3d18c091022 0x204c3c8854f148e) (w 0x140e39d84810a06 0x140a2a3c5470c2d 0x2d9c16945038b5e 0xcdc25b800d037e))) (q (q (w 0x7fc575850d0666 0x2d42d489711aae 0x19fc61f88118162 0x1264200854f0a06) (w 0x5fc35f44018902 0x5fc6a045038316 0x40c281833914ee 0x185a2a7cb891c96)) (q (w 0x5fc377405180a2 0x23660c88d408cff 0x33d262ac05102fe 0x204c33f4d418672) (w 0x126462a84291b0b 0x315620084810e76 0x2e2472581310a05 0x215e42b86169713)))) (q (q (q (w 0x1b426e6c73b1025 0x3734330818b1846 0x1cec2008c5510ae 0x37360bf865e98ab) (w 0x36126f0c503025e 0x3156200873b18aa 0x30fa5c1ce471705 0x5fc2a44bed97da)) (q (w 0x24d22a4c0090a9e 0x140c2a48d4102fe 0x2e240bf8d5e8a93 0x378461f454f827a) (w 0x140c08185490a9e 0x100462a8bed1b8a 0x232a081c4810932 0x1526335840181ea))) (q (q (w 0x120439d849900a2 0x27644da454f8206 0x40c240807d02de 0x40c24085490a9e) (w 0x264c11082768a93 0x30d430b883b147e 0xc8450f86b701d6 0x4d4095876f0daa)) (q (w 0x2402680450096 0x360c52384928a9f 0x153e2a7866b0266 0x24bc33588111369) (w 0x12642a4854f1023 0x152608184810e76 0xb4a2a7c0310135 0xb9c0df86b713ce))))) (q (q (q (q (w 0xcdc2c28d9105aa 0x33d4146831b0666 0x1bcc240873b0932 0x30ba2c2c1030cd6) (w 0x32fc6154935880a 0x4943ca893513b3 0x152437987a70b5e 0x161449ac1030ede)) (q (w 0x1cec240854900a2 0x224427440518932 0xc6414789710fce 0x34ea274c9b503fa) (w 0x19ac62587df0b52 0x126402884e9136a 0x215a028c1030902 0x38b2274c0510e76))) (q (q (w 0x20ac24945498b5e 0x19ac2a48935025e 0x2044081805109d2 0x40c240849900a2) (w 0x1b546ee86f280a3 0x1446df818b02fe 0x204a028c4810206 0x1f6c3f487430692)) (q (w 0x16a43f6410380a2 0x3ac5ec83bf0903 0x230c24cc799019a 0x185c1a586f70b5e) (w 0x1443f487db0a6a 0x13a602887ab0206 0x185c1a584010ded 0x1f6c29a84e90cde)))) (q (q (q (w 0x382408180510fd2 0x1f4427410380a2 0x1eac2ec84808a93 0x40e08180510903) (w 0x17643b989ef0fd9 0x16163d58dab0bc2 0x1cee3b985e10f55 0x1fa4274895b0ee5)) (q (w 0x302c37b44e980a2 0x1fa43ed85350266 0x40c02884e90cde 0x19ba081c0511c12) (w 0x40a274c133026a 0x31f2028c0510902 0x40e50a83491ab6 0x1b5c70a83491469))) (q (q (w 0x31d2240c46f0d86 0x1ccc3d287a90692 0x1f4c2d481030902 0xc5459d8afe8207) (w 0x40c10189530632 0x14445685a912e2 0x1bc461e8c4c8207 0x2429e85390dbe)) (q (w 0x40c16486170dde 0x2cec64741038b5e 0x80c4a98319062a 0x1b7e5a584be8903) (w 0x383470a846f0232 0x25c4240834b0c2e 0x238471044818b52 0xce453b481182b6)))))) (q (q (q (q (q (w 0x10fc249846d1c1e 0x22644088c0b097e 0x25c408180510902 0x385c30b44818b52) (w 0x1e9470b8a489023 0x12043d488990696 0x16bc08185a912e2 0x1b2c4808d4c8207)) (q (w 0x27e424944818f5a 0x213e5078cf50692 0x1b4242bc1030c2e 0x26fc6068d4108de) (w 0x215c29e8791087e 0x40c42780130b5e 0x11b42148888909f 0x2adc1a582c90926))) (q (q (w 0x321a42bc34b0592 0xb246a084930852 0x213c08188570696 0x215c55b8cb290af) (w 0x67c18c4857909e 0x383a448cc4b03fe 0x185a49ac61713e2 0x24d421f895b897e)) (q (w 0x198429c8672926b 0x1b5c70a8a34937f 0x224442b849308de 0x24d46a0884f0206) (w 0x213c081889110ae 0x10fc22480f293cf 0x224442b893513ce 0x16a42d78103109e)))) (q (q (q (w 0xb24200873281e7 0x1cca427c34b0692 0x220c3d1884f195e 0x204242bc0f30206) (w 0x220c42788571122 0x10b2079c0f30206 0x38bc0b78405019a 0xb242a4807d0606)) (q (w 0xd1442487710696 0x3cc5db8d130207 0x16bc4b888989023 0xda45fe48119022) (w 0x1bc406f80d9024a 0x36601b85390e2e 0x1bbc09280811855 0x382c06688c101b2))) (q (q (w 0x3834249840508d6 0xc0c21f86171c26 0x37e172864a81b3 0x3cc08185af01b1) (w 0x1bec28740d99022 0x8041dd808107c2 0x3642d7817c8207 0x2d246cf40d99022)) (q (w 0x27b41be4369976e 0xda607983688a1f 0x36ba06cc5a901b1 0x86c62f464b887e) (w 0x1f7237dc74512a6 0x14f43b587d90b2e 0x25c437d8bb71b3e 0x16a4028836901e6))))) (q (q (q (q (w 0x327c1ac8b8a86d3 0xd143b887750b06 0xd2c20082c886b3 0x21621a5c3450e06) (w 0xf741b883790792 0xd2c30b48119436 0xd2e07980d906d2 0x1bc4424c12513b1)) (q (w 0x384c1b485390802 0xc0c20280d9137e 0x2124377484f81e6 0x26fc202884f0802) (w 0x3641a58e131c1a 0xd2e079830306d2 0x1c0c33185971111 0x10fc4f887748b2f))) (q (q (w 0x124c42489e8909f 0x165c2008849880a 0x3641b4884f087e 0x1fba42bc0f30606) (w 0xc0c21f885713e2 0x315c124485781e6 0x228c0068267037e 0x27cc44cc51b14a6)) (q (w 0x20fc4a9819d13b3 0xc0c21f834b10ae 0x1441b480d901e6 0xfcc28740d992e2) (w 0xc8c51b434b86ee 0x3621b4c46d0b06 0x1e8a06cc5a90b5e 0x143e3b18345195e)))) (q (q (q (w 0x385a42bccef0ec5 0x25c444188570206 0x279e028850f176e 0x16a28fc51f153d) (w 0x6fc0ab8ae11456 0xa14392834104ce 0x104c08542858012 0x2f414280bb0816)) (q (w 0x3942f684671202 0x271416a82e70d5a 0x1e843d685830646 0x27643d48763068a) (w 0x279c42b8e170a3e 0xc0c21f850f176e 0x25c407980d900a2 0x1b5a06cc5a90b5e))) (q (q (w 0x80c21f8d4114ae 0x2a846ab8953129e 0x176415d89711b82 0x3ce06c80510b52) (w 0x2ec17380e51b91 0x295420b8423138a 0x10fc4d58467124a 0xa3418d83330f12)) (q (w 0x80c4418cf50b5e 0x2a846ab89530a36 0xa1630789711b86 0xd064a9821b0e89) (w 0x36407985a90509 0x297467a40d980a2 0xa161558a0881e7 0xe861ce83a10219))))))) (q (q (q (q (q (q (w 0x1e6a20bc321165d 0x24a41ee450f9a92 0x27660978b868bdb 0x21aa4f3c9f701b1) (w 0x32ca4f6c88316d2 0x27b608989ed0266 0x24d43d488850901 0x16bc17d8cc713da)) (q (w 0x221606c89e70903 0x12fc3cb8cb311b9 0x4d42d7843f074e 0x364240888501b2) (w 0xd141ac87628903 0x165e2cb888286b3 0x12041ac8cc71269 0x331c70b8856910b))) (q (q (w 0x215c2d7888490af 0x12062408a470902 0x2e1242bc477146d 0x198c444886b080a) (w 0x44c4ec8aa11106 0x1e5a442c9711266 0x10fc3c48ccf12ce 0x12042d78885074e)) (q (w 0x24cc06c488581b2 0x192a46ec48112e2 0x1fba325c3031b6a 0x2e1c09487051092) (w 0x21261818db5109e 0x90c11e8e111841 0x213c5ee850c909f 0xc8c4e282d505a6)))) (q (q (q (w 0x1ea43d687630b06 0x192c5db88490f42 0x36d4028848112e2 0x165c05880b506b2) (w 0x16bc06c888511ba 0x38521acc885148e 0x32cc30b8e1713d6 0x2eaa240c1350262)) (q (w 0x12042d789bf1c8a 0x24cc0ce448181b2 0x355c240459792a6 0x25c406c80510b2e) (w 0x16bc36f448186b2 0x385c7068e1508de 0xc2c6fb464b9756 0x1b7e4b8851b12a6))) (q (q (w 0x4bc36f8d570c95 0x44c02884810266 0x256a240c35901b2 0x4d4325ccb30b5e) (w 0x120421f80d917b6 0x2124099864a9093 0x1206240843f01b2 0x25c42cb812f0dbd)) (q (w 0x165c6ab84808b2f 0x12061ac80d900a2 0x370c30b83451731 0x210470a45978902) (w 0x33ba2cbc5971c2e 0x165c0958703137e 0x165e2408dc301b2 0x275a325ccb31bfd))))) (q (q (q (q (w 0x3642cb813b104e 0x165e2408a470902 0x1dc43b18b630d8d 0x370c1818617068a) (w 0x384c6088e148dbf 0xc0c36f8e171c1a 0x370c08981290b5e 0x192c24080d90b2e)) (q (w 0x208440845978902 0x1bbc29c86f08c97 0x1014413864a8dbf 0xc0c2cb8e171c1a) (w 0x16bc0288481148e 0x226421f89f28b2f 0x2a7c2d7819d0606 0x146c4a986fb1266))) (q (q (w 0xd644b880d90b2e 0x18ba06cc48100a2 0xe4a1acc04d008a 0x16a406c43a18742) (w 0x3ac0c88d0481b3 0x19e2240c8e102d2 0x226c2cbc1930322 0x355c689464b81d6)) (q (w 0x1c0e06c84810026 0x10a40b4864b11b1 0x2a3c54a442982b6 0xcc4205837b0826) (w 0xa3467a83190176 0x2ee05e80e5198a 0x373405d86fb1ad1 0x25c402887031282)))) (q (q (q (w 0x14f4281865d1b8a 0x120400984290cfe 0x238a05dc5af01b2 0x3572205c1350316) (w 0x1140b6818b0322 0x3c436873c8827 0x104c0ad81930322 0x64c03c867a8903)) (q (w 0x2c4094816d0316 0x120605d80d90902 0x192e28181311bc1 0x4c33f853d1bfe) (w 0x36405d848111c2 0x12060bf8d528177 0xfec42d467b8c2e 0x2ee2d480ba8e07))) (q (q (w 0x27a336c18b0cd9 0x140c02a806d07f6 0x2f5204fc65d04d2 0x35046638cb302fe) (w 0x19ea410c5031122 0x2cac2ae467b9966 0xfec1f185af1c22 0x208433d455d80f6)) (q (w 0x36405d8429013e 0x157436f409f80a2 0x1974134817f013e 0x36421480510176) (w 0x1dc6c0409f8b52 0x2e0c058812902da 0xc41c944138826 0xfec1f180a10853)))))) (q (q (q (q (q (w 0x19741348dc500f6 0x19ee03d8a588abb 0x27c20985af0ab9 0x27e02880bb01b2) (w 0x185a05dc17f0dd9 0x14f41a4866f0b0a 0x36604f87db0e86 0x3642a484991181)) (q (w 0x104e04f87ab0cde 0x14f41a48d2f0f55 0x16a404f87db0e86 0x1f8a200c4130802) (w 0x161408184138e3a 0x19bc2008cb30fb6 0x27c4b8805101b2 0x28d43d540d98b52))) (q (q (w 0x1d0c29e84011966 0x16a404f87ed0fb6 0x176444884128207 0x12666d886f68827) (w 0x2264285846719a1 0x147c24c87f11a42 0x1dcc24285390fc6 0x15043cc84050826)) (q (w 0x100437b8cb30fb6 0x14408180d90012 0x1eac3f685d912e2 0x3662d485af013e) (w 0x257a081c2e70ff5 0x38d2200c1c7010e 0x104e124824b03c2 0x121625981b31b29)))) (q (q (q (w 0xc6224cc089160d 0x1241f1451f83fa 0x15761ac816a8093 0xe0639084b50701) (w 0x15622c2c1ff04dd 0x263238ec4b5096e 0x3444c64721819a 0xa6668182988e87)) (q (w 0x30d2410c0fb1489 0x69c71d482781da 0x213e58c816e9093 0x2122436c8cf0fb9) (w 0xb6c3fd48498342 0x226618d8afc910b 0x15640f282190b09 0x2a9a2c2c55f0a1a))) (q (q (w 0x23664af820b0356 0x19aa46ec59f1365 0x2072470c133026a 0x1f1c1be48e383fa) (w 0x250606a898c926b 0x4d444d495b85c2 0x2766042816e92cf 0x279e31086190fd5)) (q (w 0x377a4f5cc170abd 0x186c3f449ed85ee 0xbdc50049ef8c32 0x27ce0bf87b293e3) (w 0x1a4a4fbc1770d5d 0x5fc37449f98326 0x27ce4f986f09403 0x282637481730d95))))) (q (q (q (q (w 0x2722507c1770d39 0x64435a49c985ee 0x124e17b8492942b 0x11f61b8837308f9) (w 0x1a324fcc9f90f65 0x165e2cb86af031a 0x2d12522ca010f39 0x2142523c26d04d6)) (q (w 0x8861e38221079a 0xb7e16f81bb0585 0x1fc2428cce10ce5 0x5cc50749e793ce) (w 0x285650a87b2941f 0x140c36681730dd5 0x57617b815c94af 0x296605e80e70211))) (q (q (w 0x199a52ec2f71a4d 0xc8467446678a36 0x2aa61b88aa8956f 0x1b2a4f8c5e113e1) (w 0xb743084b4b8316 0x1a7c0c186be96d3 0xd245624a0f941e 0x279e4f789e69707)) (q (w 0x145e28b861b0bd1 0x1024f7c1ab1bb5 0x72c4fa404194ee 0x4bc0ce8a3e93eb) (w 0xbdc0af4b858262 0x2e1e1338cbc82bf 0x219222fc2f708bd 0x2f9c27c4b89825a)))) (q (q (q (w 0x2e6609781a09717 0xc425d5cce10d41 0x104426812f033a 0x4c45cc404194ee) (w 0x125617b84949733 0x6725eac11302bd 0xc6c5a64bdb83fa 0x23225eec361049a)) (q (w 0x1d5a1e9c3d3078e 0x1a2a5f6c7d7037a 0xbdc63e4bfd97f6 0xbdc6d586169817) (w 0x210e17b88428c2f 0xd92608c18b0da5 0x62c3da4bdd97ba 0x34c43da4c178daa))) (q (q (w 0x5fc37b4c218f72 0x5fc3704c2b8f72 0x17743564c2f8e9e 0x2ed442c4c3f8d6a) (w 0x582625c8b70a36 0xbdc215416185ee 0x125e17b84968857 0x10ba231c2f708c5)) (q (w 0xbdc218442f85ee 0x10b617b842c8863 0x203a232c2f708c9 0xbdc4d3480f85ee) (w 0x26ae17b89aa934f 0x2faa4e8c2f713a1 0xbdc51a4beb85ee 0x4e17b8012946b))))))))) (q (q (q (q (q (q (q (q (w 0xd3a53fc2f714fd 0xbdc2c3434f85ee 0x302617b8c088b0f 0x2eda524c2f71491) (w 0xbdc65d4bb785ee 0x283617b8a0c98ab 0x32c237ec2f70df9 0xbdc30f4c7585ee)) (q (w 0x183617b860c8c3f 0x204a4e3c2f7138d 0xbdc4e0481385ee 0x31f617b8ca29383) (w 0x14204fc2f7013d 0xbdc2a3405185ee 0x36617b80d88a8f 0xb2c0cf801d0495))) (q (q (w 0x745bb42f7851a 0x321e089846496ef 0x26ca647c5391935 0xa643704c9f8526) (w 0x354216429998da 0x328e23889c898db 0x582657c37f085d 0x7c0e84cb18532)) (q (w 0x34941234cbb848e 0x200c64a4cc7848a 0x34246a34c9582ba 0x33a60ff8de699a3) (w 0x542677c0d1101d 0xc6c5c14d0380aa 0x344e02f81609a13 0x1fea690c05f101d)))) (q (q (q (w 0x200c3d44d25831a 0x269e1d889a69a4f 0x562697c3e70929 0x149c5764d3b94be) (w 0x350657786d695db 0x351e0b481290cc5 0x198a6a4c9e51806 0x326a6a6c07100d6)) (q (w 0x35763f38d5b8a6e 0x1b5c0c98d490d2d 0x1bd40c886b90316 0x10942a74d4982fe) (w 0x198a6afc47914be 0x352407180e919c2 0x1bd435c86d70d2e 0x5fc0c8818b0326))) (q (q (w 0x35a62cf87d89a93 0x360e07480e30cc5 0x28a6c2c7f50221 0x26a6cac1090fea) (w 0x25c0ac4d9f8292 0x2af609a8abc9b5f 0x1ea26d8c5331935 0x1bc6aa4dc1824a)) (q (w 0x17f419c8dc29aab 0x35266a487b69bb7 0x106e550841b1bb5 0x370c57b83391541) (w 0x2f5438783149bb7 0x35246ab83e300be 0x370c19c88190c1e 0xdf41ce8ddb0dea))))) (q (q (q (q (w 0x17fa1cec7cb0836 0x355c1ce870f8a42 0xe765508dc30672 0xc4c15585bf10cd) (w 0xe8c5094ddb8bfa 0x198c38787cb06fa 0xce46ab8ddb025e 0x370c20d839d1542)) (q (w 0x2a8419c89da873b 0xe746ab8dc30262 0xe8e1a489c6873b 0x1ce220dc7050f51) (w 0x1d6417386b900f2 0x18946a48d310a8e 0x4d46e1470f8692 0x38f435c8d8302d6))) (q (q (w 0x1d0403c8d490e7a 0x1c3e3a087ed0e1e 0x1c3c21f8d31129d 0x1c3e3a087ed1a92) (w 0x326a145c51b0515 0x10ec3cb47399aae 0x2276224889c938f 0x73a4edcd1d12e1)) (q (w 0x1a5c3f38ddb87f6 0x2a84126825304aa 0xce436b4ddd9aae 0x37862cf87ec9bbf) (w 0x16ac3cb4de5887e 0x12aa6fac43f1bcf 0x370c0fd850d12da 0x37de6ab8aa10a46)))) (q (q (q (w 0x1f9a1d1c5370745 0x10e451e84930c4e 0x1d434b4dff8f96 0x12541f383f107c6) (w 0xe246a487b70c4e 0x227c03a85849c0f 0x381c3f3851b1252 0x297c233812f0cc6)) (q (w 0x382610184790f96 0x2cc42fd8a6916b1 0x42435c4a698a36 0x2cfc019816101a2) (w 0xc4c62c8287015e 0xce46a4815b06ae 0x271c32740338e82 0x1a41f1862d070a))) (q (q (w 0x1a5c019805f00ce 0xfc41f480a50eb2 0x12540ce8cf507ce 0x189c7038dff0926) (w 0x1f247048a690fce 0x11ec233871f0f06 0x297c1ca87b708f2 0x80c0fd83390f96)) (q (w 0xce6a481ff0e82 0x1f9c1f386270929 0x14241c38af307ba 0x119c6a4803312e2) (w 0xce3db87cb14be 0x1f2c59f8c651729 0x30dc614824a80cf 0xb462d682d101f2)))))) (q (q (q (q (q (w 0x67a1abc1c71045 0xc621cacce30102 0x92a4e3c28d0162 0xb2c63282451496) (w 0x12745874a4b83fa 0x67c1668ce294d3 0x7fc40e4af3851a 0x2e561bf8430961f)) (q (w 0x7f44c98b730015 0x37fe013891899eb 0x17f2703c3e71811 0xd3437b4e09855a) (w 0x387e1d884869c23 0x311e0058007188d 0x231412044918922 0x18ac6444e218026))) (q (q (w 0x1ed271cc21f1c6b 0x1d3a71dc62b0c52 0x18ac3d887b7181e 0x6bc0d98e34981f) (w 0xcdc71a4e3f836a 0x390643f8bd10bf6 0x822721c5a111a5 0x86402383bd1c36)) (q (w 0x78443c8a949c37 0x1554494858f0b9a 0x327a722c2190aae 0x386c1b88525078e) (w 0x21fc71d8e3f1c8a 0x15642de8644993f 0x21fc70d8e3b0a4a 0x21fc71f8e448c8b)))) (q (q (q (w 0x327c3228e3b1c8f 0x1b32322c8d31c86 0x194e31587b70ca6 0x86c7208b9110fa) (w 0x21fc2c781ab0a4e 0x2046144e4988ce 0x81e103820b0006 0x39062ad84ef1c81)) (q (w 0x22432e8cb11c21 0x21fc304824900be 0xc6144cb19c86 0x38d2512c209144a) (w 0x90c65882ef05e2 0x23ac1de89790c5e 0x15442d185cd144a 0x297c72482071c82))) (q (q (w 0x2a2c1f983f70b66 0x167c2c788811c86 0x21fc3228c1f1252 0x1ec2614c8d31c76) (w 0x86c3004cb18c56 0xa646894e498a4e 0xbc4317865d1c22 0xef42e68979163e)) (q (w 0x23ac5a085510b46 0x81c5128a871c82 0x163c2cf8c291c92 0x38ec1f98c1f1252) (w 0x16cc721887f0c12 0x26ca4bcc64511a6 0x11c29284ed077a 0x38ec4e5855f0ac2))))) (q (q (q (q (w 0x390c469864512f2 0xbbc54a404790fe 0xa4c2bd464585e2 0x25e6598892906fa) (w 0x21f42c28e471c81 0x25b428583b11392 0x119c52f86cd1102 0x2cc44bc858f124a)) (q (w 0x146c72188d30c56 0x11e023887f1c76 0x11c60f8e470e39 0x2ed2023c8d31c76) (w 0x17340f088791c72 0x161643f86750aae 0x194a614c62b0f65 0x297c23388810b3a))) (q (q (w 0x343a329ce3f10fe 0x194c2fc4d0f8c56 0x390443e8e431516 0x163c2c2887f0b1e) (w 0xfdc43f83f306fa 0xd72329c8d31c7e 0x4c3158597161a 0xab471a8b6705e2)) (q (w 0x149c2a885cd05aa 0x11c304831b0ca6 0xfdc1f9837d0b1e 0xd7643f88d31c7e) (w 0x303c43e8b651511 0x194e16a85a30b3a 0x2c362e685511769 0x2d9c607ccbb0489)))) (q (q (q (w 0x18242d186530026 0x11c2c2835d161a 0xfcc1be859f0b1e 0x21fc4698e3f07ee) (w 0xd744b6895286bb 0xd7602388d310fe 0x161627781e10ac1 0x158429284ed1465)) (q (w 0x272e0e7855f1396 0x21fc57682ad1c69 0x154c2e485fa9467 0x49468745c99396) (w 0x21f4044865d10ee 0xa9455383110496 0x9bc71a8a1b0b46 0x21742ac85270a4a))) (q (q (w 0x2a2c4408a330b92 0x21fc72189cb008e 0x1726469835d0b0a 0x1eda43bc27d142d) (w 0x140424e8cbb8c56 0x7bc65886050c06 0x99c009887d1852 0x16442f98a891c6a)) (q (w 0x154c2e685a30b3e 0x182428a85270a36 0x38d20f7c87f0b3a 0x21fc2ff898f15da) (w 0x254c1de83c70a03 0x26cc4b884ef1462 0x7bc59882930ab2 0xd744e585c90b3a))))))) (q (q (q (q (q (q (w 0x11c4698e4310fe 0x7be4b6850c808f 0x1732023c0471c75 0x1614519429385de) (w 0x123c71d435d91a6 0x234a2c2c04710fe 0x1726721858511ba 0x18ac4a68c6d0d5d)) (q (w 0x32ec20280470872 0x16cc4408e431516 0x234c2e483f3089e 0x234c2ce80471c7e) (w 0x28f471d45c99c76 0x1724023887f076a 0x28c439b83bc8be7 0x13fc28a89a08e6f))) (q (q (w 0x20642ce8cbb093a 0xec443f86050c06 0x11c2e48cb111a6 0x18ac71f85f30f66) (w 0x38fc10b85f30e6e 0x390c43f88d31c76 0x11e2e48585008e 0x11e023859f11a5)) (q (w 0x1814301844b13f5 0x127429285151146 0x146c614859d1976 0x21fc280859f1962) (w 0x234c0238e3b19ee 0x154c2d089ca842f 0x17f41ae82170b9a 0x14042938e351956)))) (q (q (q (w 0x11c4698e3b19ee 0xfec71d421790fe 0x194c2e6435d808e 0x146c2fb8553193e) (w 0x167c30482690026 0x272c1358e351956 0x11c67b887f06ba 0x254a225c8d31c76)) (q (w 0xf1c4b883bd040a 0x2f444d9859d1462 0x38d42cf844b1662 0x21fc4e5826b04d2) (w 0x38ec67b835d042e 0x234c2d088d3008e 0x1494247837c808f 0x11c20c8e3f10fe))) (q (q (w 0x2ae471d835d042e 0xd744698e3b008e 0x15fc4bf8ad4808f 0x85e1908198840b) (w 0x2d021aec58f0b99 0x13b42b0444b9736 0x13fe5ea8314893b 0x1ce2280c6710b99)) (q (w 0x1940af457f808e 0x17265a48c9a8b0b 0x11c64d45f3976e 0x1dc424387628c0b) (w 0xd3414c8a0f13da 0x9400d891f1196 0xd0411f83e31656 0x108454a8bd10606))))) (q (q (q (q (w 0x2bb41de837d12a6 0x28c41e3846714be 0x26cc2fc85fb0762 0x13bc2de85c50aa6) (w 0x168c2ce871d09da 0x17162d089cb12da 0x11c1ed824b0be5 0x194e6e289f68be7)) (q (w 0x58402f85f307c1 0x355c1a682990ca6 0x6b455385270b3a 0x168c41c82ef1436) (w 0x15642928e1b16ca 0x17342d089cb10ba 0xef22f9c5910b8a 0x194e1f08b03109e))) (q (q (w 0x194c044807904dd 0xab417785fd0be6 0x168c0d685910b9a 0x149c42e85a11396) (w 0x17ce2e285590a4a 0x2242e4c5c90025 0x26fa329c0471062 0x4c1338081001a)) (q (w 0x1c740108c9b1692 0x272c293859d1aae 0x862928a1b0b42 0xef4001881d0b91) (w 0x11c5a8802107c2 0x386c2ce8d570b46 0x862d089cb0a4a 0xc40e880d0b91)))) (q (q (q (w 0x8432983e1077a 0x355c2928e1b0be6 0x272c2e2885d0ab2 0x16842d1859d008e) (w 0x26fc64d40218b3e 0xfec32e8d2e8b8b 0x6644a645f3808e 0x1d943db833d022e)) (q (w 0x17cc6448d1b0dd6 0x842d9831b0b3a 0x6cc2938bb48be7 0x1254644465387ee) (w 0x19741f380470ca6 0x163c2fe465387f6 0x19c61fb892914be 0x17ce01085f30ca5))) (q (q (w 0x194e0238bc50b91 0x2a245128d130491 0xfec32e8d570ca6 0x16740d5834d1966) (w 0xa640f08b7f03b6 0x168427785cd05e2 0x168c0d789290b1e 0x1cde02383608ca7)) (q (w 0x173416a89650ca5 0x6bc27789290b1e 0xfec32e80470be6 0x17ce659859f0042) (w 0x155c1038cc70b91 0x1d94360879c8ca7 0x213e64a87629063 0x142c1d884951061)))))) (q (q (q (q (q (w 0x16842a88dc30ca6 0x16742e689710b46 0xf9c02382ad0666 0x164465983fb0cba) (w 0x213a2a8c1b1069a 0x35cc3b2483193da 0x329c29c83210f66 0x1abc3ce85d91936)) (q (w 0x1ec43db86cd0e9e 0x2c3417782eb1a5e 0xd342a8859d0ce2 0x17cc0d881b50b22) (w 0xfec32e83f7008e 0xbae010859f1966 0x1aba1afc4b906bd 0x1546023874f194e))) (q (q (w 0x197416a831b0e6d 0x17f428083fb1966 0x84175846706be 0x119c0c9849485d7) (w 0x11c45187af0d1e 0x13bc5de85cc8be7 0x254c68685c48ce3 0x3454a88830b3a)) (q (w 0x2e8c63180070016 0x11c24a45c5808e 0x35aa427c3e70d1f 0xfec4278185086a) (w 0xec462a418587ee 0x194c3ce850b0236 0x61436687651c56 0x173441c89710b42)))) (q (q (q (w 0xcec15983330b3a 0x17cc02385c5055a 0x19c41f383fb0b46 0x1eca0c2c5f70bea) (w 0x22c42e442b38a72 0x16744b889531b46 0xcdc10d821f1072 0x6162d18047030a)) (q (w 0x15fa2aec0030ab9 0x25c44a985a3101a 0x15545da45c58b3a 0x17122e4c3f71162) (w 0x172440680131692 0xfec2d185f312a6 0x6142ce897107ce 0x172628d8bb48b8b))) (q (q (w 0x15740ed8aa71231 0xd7c7228b0d0492 0x17242d180890b42 0x1684512455d87ee) (w 0x17242ae835f1536 0x17cc1fb81850b8a 0x17f20c2c3e707f6 0x2d242bf455d86be)) (q (w 0x168c2ce8229101a 0x171640680128aff 0x17e429385550895 0xd7c28082ad0b82) (w 0xd7c492444b8112 0x157422585c50afe 0xfec2d185f3030a 0x167439c418587ce))))) (q (q (q (q (w 0x17141af89251692 0x119c2ae844b101a 0x11c2d185f3030a 0x8417583fb07ce) (w 0x98c5a740218b3e 0xbae0bb880a830b 0x2f72225cdb90fb9 0x191c0f8450183fe)) (q (w 0x7dc67c41f18766 0x157630d8c9a8767 0x15fe0238cb31935 0x170663d828918e5) (w 0x33f22f9c3fb0abd 0x62c24a45f58b52 0x1334528863c8c8f 0x7fc676824515d2))) (q (q (w 0x1cc01580a0899b 0x21ac66782388ca7 0x338445d886a8ce3 0x259c435480d9806) (w 0x5cc37388bb1806 0x203437341738606 0x1e2c0c8817f0d56 0x60c0b986aa901b)) (q (w 0x20e6506878882e7 0x1b2243eccb50221 0x5ce1818173101a 0x3a40b4812d0605) (w 0x20340bd86e6901b 0x1a2452681730d12 0x5cc3448a0502e6 0x22ec44b881a901b)))) (q (q (q (w 0x5ec35586c90dce 0x2034181818d030e 0x26aa0b9c1730d12 0x3bc439480d88ce) (w 0x17c0af402d805a 0x172c15882f29037 0x50c00e810890e7 0x21fe01580a30142)) (q (w 0x28a440c3351b19 0x5421fec05907fa 0x941d74897817a 0x23760b9849491a7) (w 0x25360d681b104e1 0x2f724b3c3f10929 0x17442ae498f83ea 0x210e42187888abb))) (q (q (w 0x326a4d0c1731621 0x95417549cb97e2 0x27de51a878893db 0x2d8460188b302d5) (w 0x27ee23784949167 0x229c3404a0582e6 0xe8c2ec87970b3a 0x286e3c4873102e6)) (q (w 0xa52512c299101d 0x2f3c35540b98172 0x1e5c5c789f68d57 0x28ce4fb87969463) (w 0x18c2526cb8f1935 0x15a42db429f853e 0x13841b2825d04b2 0x5cc053859d0f32)))))))) (q (q (q (q (q (q (q (w 0xafc16187910f2e 0xbec3c885351936 0x1d2c3cb85a50bea 0x9665f880470156) (w 0x9764a4853513ed 0x15a63c98da51b61 0x2fc43a582dd04b9 0x338a12ec259008e)) (q (w 0x5cc28049f78396 0x9642b2825d0ad2 0x2ac50d804717e2 0x976299884284b3) (w 0x1b9a2aec5330ab9 0x11c12e456982be 0x267c544425d97e2 0x11c0b98a870b3a))) (q (q (w 0x7fc122824d17e2 0x1e4c12c81b90156 0x3242528ca1b04ba 0x7fc122854112da) (w 0x1e4c12c81b90156 0x21aa545ca1b04ba 0x320c2fb8aeb010e 0x25b441181ff0a1a)) (q (w 0x2ac50d8a8b14a2 0x9743c982590372 0x44c099856884b3 0x229c280456982e6) (w 0x2fc412e879304b2 0x5cc0558a1b008e 0x15841ec84dc84b3 0x13ac0e1825d8492)))) (q (q (q (w 0x386a1ecc63d19da 0x17ea50dc2490aaa 0x35ea528c333139e 0x7fc4a94a8b82e6) (w 0x2a2e545874a95ab 0x286a586c87916b1 0x2b54044889309b6 0x136c1f24a1b8a4a)) (q (w 0xd408444db8486 0x2c4c20c84db15c2 0x1e542a18671114a 0x17f40d688eb04b2) (w 0x2c0c50d80ab0666 0x24e415882af0bfa 0xf64199887916ca 0x1e5456a82f51236))) (q (q (w 0xae201ac0ab04b2 0xccc1438595018a 0x156c494852707b2 0x72c268886b0ac2) (w 0xc4a17ac8eb0f1e 0x21ac19982870ad2 0x7d402f808707b2 0xd417a82450492)) (q (w 0x1e542d988eb17e2 0x2a2c12680ab04b2 0xbd625f8c9a806b 0x36940238bf1006a) (w 0x2ac12c879515aa 0xf6622785cc806b 0x167c5f8804705e9 0x2b546d280350f32))))) (q (q (q (q (w 0xd612c87950156 0x2c4226dc4bb1291 0x37ba2a1c24d17e2 0x15a62d984df114e) (w 0x144c2aa83d712f5 0x150a48dc1ff0a1a 0x150e30c85b302e6 0x150c2b4891b0ac1)) (q (w 0x150e12c87950156 0x15a62ad8ccb16bd 0x19c64408a770ce1 0x1d2c0b9824d1af5) (w 0x246c4a185689237 0x16cc12c87950156 0x1e6c2a1879b0c32 0x5cc453890a9287))) (q (q (w 0x22450dcb510b66 0x245c50d4a8b8f36 0x1b2454582490952 0x27bc2d9879b0ce2) (w 0x2ac12c8795032e 0x27bc31e8b5f03fa 0x2ac0fa82590f2a 0x313c2a189431236)) (q (w 0x12a601a879b09b6 0x2ac0ff84bf1395 0x16c226dc79b0c32 0x1aaa2a1c4a90b66) (w 0x154c2e6878b089e 0x2ccc2868b65139e 0x7fc676824d0f1e 0x18663cc879505ea)))) (q (q (q (w 0x2c542b083d70a25 0x1e546078cc7048e 0x7fc17a467184b2 0x11c5f886190ce2) (w 0x143c12c80ab0e96 0x150c3cc84a9006a 0xbd648d8798806b 0x22043648d01146d)) (q (w 0x313c17a8b4d0636 0x1e640d6879b0a1e 0x1e544b884cd0b3e 0xd425081ff04b2) (w 0x146c52842f58156 0x25c426681ff05ea 0x1e5405580350942 0x9bc333403584b2))) (q (q (w 0x229c5138bb5084a 0x1e3c0b9863d0b22 0x17fc20f8047171e 0x9643ca851b0bf6) (w 0xbd6055863d0666 0x2712254c2e11bd9 0x2fec34444cd85ba 0x150e01a8a4c8a1f)) (q (w 0x18663c583e711b9 0xf9c0b98d3f0f11 0x1e3c2e4879b0f16 0x150c29d879307ee) (w 0x9643ca80350e62 0x1e6c23686188a87 0x1e2450286c90672 0x150c3c583e70156)))))) (q (q (q (q (q (w 0x28c22a1c7971992 0x2e3c4d04619806a 0x14f43c8859f006a 0x1e542b0824d0c32) (w 0x150c01a873104b2 0x19c60b98a268c33 0x3694355c53b1935 0x3304398851b0f26)) (q (w 0xd45c788a70ce2 0x139c3cc84df0a86 0x150e12c87950c32 0x150c3c8853d1465) (w 0xd601a8731171e 0x2d9449c851b09c9 0x11c01a454390f2 0xa242068204806b))) (q (q (w 0x21c65e440d8522 0x2d340fe886b0c33 0x146c206863d19da 0xa462fe85fb0522) (w 0xdf427889290ac1 0x33b42c5878f0a4a 0x18f467689030b1a 0xd43c782910b1a)) (q (w 0x167412c87950156 0x5cc68c4291806a 0xc6c5f88047006a 0x5cc4b242918522) (w 0x289c212850e881b 0x1582287c78f02e6 0xd94344824d084a 0x14941be84f117f6)))) (q (q (q (w 0x162c3cc88a70a1e 0x1e3c3a581730b12 0x11c01a82590f2a 0x13c6148873117e2) (w 0x146c3c9853b1085 0x2fc420687310bf6 0x33f412c8795008e 0xa4401a863d09e2)) (q (w 0x13962728310881b 0xa2419982f50c82 0x2ac01a840d035a 0x139418942918522) (w 0x1e64453850e85eb 0x6145c8858b0e62 0xa4419b85271536 0xd412c87950e96))) (q (q (w 0xa465f880470156 0x11c0b984ef12c1 0x1922206c2590f2a 0x29c140849f0cb2) (w 0x6f415f82c3098a 0x1e6c0b9890a814f 0x10342fa88810d92 0xc6c0558291006a)) (q (w 0x2582140c0ab10e2 0x205a206c04702e6 0x20e2272c1ff0b4a 0x1e6c02380350602) (w 0x2d32180cbf10522 0xc04009818509ca 0x9643ca8291006a 0x13965f882810156))))) (q (q (q (q (w 0x2ac14884db1699 0x1e5427587990502 0x326a26dc4e504b2 0x2fc402384f18a7a) (w 0x13ac3c884db0e62 0x136e27282590f2a 0x1cc42068329014d 0x182c2e8879318e2)) (q (w 0x13ac3c888a709b6 0x159417d874b09ca 0x1e54148879b006a 0xa0426f80ab04b2) (w 0x167401a40a797e2 0x2092053c0a70503 0xa0458843298a7a 0x5cc5f880a7049a))) (q (q (w 0x35ec3cc40a7808e 0xd43a581730b3a 0x2fd42b44281849a 0x1e2457786c8881b) (w 0x2d443c58319025e 0x22c4426886b0dce 0x91c00f805f11d6 0x29c20681ff048a)) (q (w 0x9643ca80350522 0x2ac18087310502 0xcd41988b40806b 0xb640ca8642814f) (w 0x6f41b2832903e6 0x216428289b28157 0x129c4b684b3094a 0x10ec21e865683e7)))) (q (q (q (w 0xa062cf875a84b3 0x208c55780231601 0xc061918b2e8523 0xfdc21dc23f07c5) (w 0x1bfa21ec3850cce 0x169c07d80f715b2 0x2b642d28968894b 0x169461344db83fa)) (q (w 0x14e453444e58112 0xc640f687530c5e 0x2c0427287590bae 0x136c1488755094a) (w 0x141656b88cb0112 0x167c5e98c010e99 0x2efc27287590a0a 0x129426d80350522))) (q (q (w 0x22456b88cb019a 0x169425084dc894b 0x155c5f38bd689cb 0x33ca282c59f09ba) (w 0x297c529450f808e 0x165c2488bff0eba 0x1d5c7108267113e 0x14143a9850f0a6a)) (q (w 0x14243a38dcb0272 0x8a43a8891703fe 0x310c07480050006 0x2ec4126886910de) (w 0x941f2802319c6 0x4e6044816d0112 0x15a60448a931039 0xf842b4804f11b1))))))) (q (q (q (q (q (w 0x1f4a2c4c08907c6 0x2242b488d90096 0xef22e8c139094a 0x17441f283c5151a) (w 0x4e425280890b12 0x10146438868878b 0xd41d8874d1b96 0x16942d583e50eb2)) (q (w 0x1294044881d0ad2 0x22449344a58272 0xf1425282010dfe 0x4e6044816b0272) (w 0x5a21e2c46f1391 0x20c58544a594ce 0xc404a8d3a8b13 0x17d628d88c88ba3))) (q (q (w 0x25c4482892f0afd 0x7245758c7f0cd6 0x15fe0e380f311c2 0x11c65989b71935) (w 0x15fc0ff883b0c87 0x7240e380f311c2 0xccc19b8d908aff 0x326a2bfc1bf0afe)) (q (w 0x195e55786499076 0xc2c29885870fbd 0x38646358cb30cae 0x11c2d4897f0fce) (w 0x1f1c6328d91055a 0x1f5c2bf81c7037e 0x20ec51a45318392 0x143432cc7a70caf)))) (q (q (q (w 0x88c2d4897f0fce 0x238465980470436 0x19c629881c70392 0x32ca344ce190c91) (w 0x25c428686891196 0x86c02386711276 0x15fc0e485310446 0x88c0e380f28447)) (q (w 0x4bc098866a81e7 0x7d416683108a63 0x12c18842cd8446 0x279c32b87e68ce3) (w 0x2e742d185a903fe 0x3194338866b0f4e 0x6fc0e487c7059a 0x71c07982230afe))) (q (q (w 0x71c07988e11966 0x230c482864281e7 0x16a42d689711906 0x3642111c1fd01e6) (w 0xab41228b67043e 0x232a166c0f3055b 0xb3665982cd0616 0x19ac12580831965)) (q (w 0xb34169828d060e 0x1f7a166c22301e6 0x235c41187d718d2 0x9e4146866b0106) (w 0x1e9c202860f0446 0x16a43f385af0f2a 0x2d6c169457f81e6 0xb34079857f0c87))))) (q (q (q (q (w 0xc345b8866a8aff 0x1faa32bc223051a 0x20c20989070c2a 0xc4c3f488e10886) (w 0xb545ae85a30d6e 0x15fc0ff865705a6 0x1f1c65985af0f2a 0xb3407985a90fce)) (q (w 0x104e32c87e6859b 0x16b420980871045 0x19ac16680f30b52 0x88e0238223051a) (w 0x88c16982ad0c85 0x11c52440f381e6 0x1f7c16685a90fce 0x16b407981ff1076))) (q (q (w 0x19ac470851e81e7 0x88e07980f501f2 0x92c5bb80450cd5 0x32cc56442ad81e6) (w 0x311c126833313ce 0xc6c3e38991147e 0x14c402286d50de6 0xab40df81c70cd6)) (q (w 0x3cc4e382230632 0x1bcc0bd88608447 0x93403e8695008e 0x92c12282f700da) (w 0x3cc18d82230596 0x1b4167831080db 0x16b4324406d81e6 0x32cc02381ff0447)))) (q (q (q (w 0x3cc03681fd1be2 0x1f7c2d487e70bae 0x1b62d1806d03fe 0x326a079c2dd0ee5) (w 0xab6659804711aa 0x1d6437a8d490ad9 0x1e9c092876e8597 0x1d6469887ec859b)) (q (w 0x2af41018a6e859f 0x104e02f898485ef 0x147e0d5852711dd 0x2ba2298c61b1025) (w 0x28f4010457f84ce 0x185603c88628baf 0x186e29a8df50fb1 0x37d43ec8c450029))) (q (q (w 0x194431f843f093e 0x1f243c184450c9e 0x1fb430d83e90732 0xe6627887d8802b) (w 0x124a24fc51d12f1 0x190e3cb861b887e 0x19466a48df50925 0x379a32bc2dd1bc1)) (q (w 0x804289465981c2 0x195c1b246718776 0x14d44a987e68d13 0x1b263ec89711c1a) (w 0x370c19c8a791aad 0x73c0f2885c8e97 0x1e3e4e98dc28f07 0x1e4e59f85d91689)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,122406174417886809864421391),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677450286),(10,614091403704001915259332534353),(13,569517707961641409315949715604),(16,139104932995288),(22,824251650810216583),(25,5132048863735432946818898486771743),(26,14362787926),(32,8965964399368870273158),(35,129),(36,114362834010251),(40,74962256289190918019350625),(51,626470806790395641032617558130),(54,1080966727188471920),(79,74961887142613322904313953),(83,68915745429563624255717533),(84,282270278373146871828672757766),(85,11693239783929981943220384888061919906716881092640),(91,133055739748507),(92,1089987120515678387),(93,125904685375521),(96,64383048328715367900954771),(101,134700644655253),(107,117570471175457090184601610),(108,74961887142624318423302241),(111,4722911452512169230353),(121,1116994966062047287),(129,4722911444265227984913),(139,85765866643483),(142,117570471193471488694116358),(144,1139544311153205436),(156,100067303481398),(159,626472622208523650349258932396),(170,9335043388333347782801),(174,279240771163602966),(175,279240771163602958),(176,279240771163570190),(178,716157013416091783),(184,86871888756769),(185,14362001441),(190,1058472370631991435),(194,1085470876840091821),(199,9150422813660022513722),(203,127005405601927),(204,517946946456313882),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194620672491619),(230,119309226336310),(231,1139543212648169648),(232,1035927981128999046),(233,1035927981531652230),(247,136905037275306),(248,32039338462682140754927626),(249,1085493969268900040),(258,74962403921718345767469234),(259,8634112172070593200299),(260,1053937981860438154),(261,1053944578930204810),(267,517946396431851546),(272,1085496717645291693),(273,8855491098307294347326),(274,9298240007368015487118),(282,1085489020795486384),(283,495422350444281870),(284,846779546430816403),(285,33249260347934903093248014),(288,1085463728604979342),(295,14315123789751940145186),(300,123314123386405015691821122),(302,72846340961487379557114022),(313,131953275027600),(314,1067419639724433455),(320,127005807804470),(322,139102986346675),(325,9335137998014611153053),(328,71031291772857638706069642),(329,9187577554574280925337),(330,1089971177462849682),(331,1089973376486105234),(332,963870386419859479),(335,2312442301262406305528384630046738),(336,1067478470241165512),(337,21270163250965454503833656164096737346),(342,1080992564033568798),(345,128650310377568),(356,10603716638),(357,8929043873676674129934),(358,1080966172666748955),(359,74962329859956496182665248),(360,7896030718497435869326),(367,4464575970687882436630),(369,563016478035976224),(373,576490992094666777),(378,8633923006042299809964),(379,599234010305928438636254216331),(380,1094506661450473502),(383,549472143847866410),(384,563017027590373402),(385,14362820694),(386,549471593488007194),(402,4612231017210392829981),(403,4722645736836424794141),(404,3800308532600855978026),(416,76473450479738993235148974),(421,76473708761179824573751496),(422,9335174030106943537182),(423,576521231550341167),(424,409860003831472142),(427,8670811988390866698375),(428,1035945572442398854),(430,9335174025162094452920),(431,1139547611366039761),(436,37783433413509930180894779),(439,14499591248083033849922),(448,623996742093032377856596467912),(449,8892380109248801398926),(458,6604722601792438943887),(460,73148498165486801627103279),(461,132506990485703),(462,8929215042900993204338),(464,569517102945257196904988704902),(465,8188207151),(467,1135024762164027481),(468,74961998034774438123348116),(470,1085497268072161425),(473,1058442131310518414),(479,4243188036150737166358),(480,309521584070648515997811310680),(481,1427417854162500322854617336213607913999630402),(482,436899196600541213),(489,1058467422225785007),(492,75264635327079107953885337),(506,111063963394187),(510,8892253978219175354504),(512,8633913996643820191879),(516,86869673861150),(517,6899798441129268748321),(518,76171219020335034714685615),(519,111611974123661),(521,644071375254192175),(522,9150688575525389566132),(523,549471592951029786),(525,8928787144307517358112),(526,6789163014883785252999),(530,1085492868750647441),(532,69521130730605173451858054),(533,48384350765126),(534,48384350765078),(535,48384350666774),(536,47834259308566),(537,124807925784691),(538,10671562887),(541,936857586023915691),(542,76473450479732946726412459),(544,7896044216647773003834),(549,138553901146214),(551,1121521666105114777),(552,1026940026482163865),(559,549489738181656650),(560,1121523865061097589),(561,549489738181591066),(562,549489187821797402),(569,123315045737123898500644930),(574,16913244361),(576,837756400364691489),(577,436896998114123801),(578,129207985717422),(579,517964540790104138),(580,517963990832963654),(581,544983389170819097),(583,139104395927753),(584,72846451628415734097707150),(585,576514084792107040),(586,576514084792041504),(587,576514084523606048),(588,788217355763269766),(590,1121528812326690992),(591,75264524660125465250005197),(592,16242262243),(594,6715331001492758904886),(595,1859799),(596,4464634536726706446361),(597,9335169527061300076717),(598,85222285762590),(599,1049465718582927530),(600,963870381855465495),(607,1053968771004096598),(609,716158662482223246),(611,4464621033075656671270),(614,544969643799273504),(615,1049453075944235176),(620,5111761502976456159723668949491854),(621,56523997470041351514079371),(625,2454431560583041301546289728946210),(626,1053969871657287846),(628,9150427321111833264248),(632,576527829425438767),(634,1080992019110232232),(635,1117020816129196200),(636,1117024664621220008),(639,56826413369817162244677646),(640,71031291772843339081515040),(641,86871888371745),(642,571996610170284746407102693518),(647,8188182587),(651,4612235521361185693788),(652,1085494518286459016),(655,9335169526511208628397),(660,111611101716619),(661,100615985438855),(662,8375664084311025746090),(663,1135037413930401964),(664,563017031214751806),(671,15053047628335269330990),(673,76473450263543670596026540),(674,34760712756848120325087279),(675,316949526463956654768890773536),(676,7932924206644854997131),(677,1058442130840871051),(679,7674750842310646415500),(680,819738701508083743),(686,68727060914238),(689,8892393620597372199057),(691,37178933583191771301216339),(692,7342623892687260213382),(694,391843406298734606),(698,544969643799085081),(699,1089973375009251358),(700,1139543212648267893),(701,1058472370632261837),(703,1085494515534741673),(706,2287607951916737445905),(707,576523981403512894),(708,118209245339783),(715,10201727009),(716,138548934877277),(717,1117027414004367540),(730,770176012641493006),(736,581900431904289392926215250055),(738,12215238702),(740,76473450479740094089068732),(744,5132014187207831127102937038463113),(747,9335174030111171969228),(751,1053944579600900150),(755,37783470306985980622995488),(758,1085492868750590150),(761,132506990280849),(762,9335137998013403193519),(770,8188182590),(771,118205889552480),(774,2596420805395865422849153186390041),(776,72846488431799445792161824),(778,118208171548817),(779,9150638973249540440126),(780,96768768680071),(781,4722911471757045719072),(783,4612095878432226017311),(790,14351864145614343323654),(791,1035945575596540038),(792,2312442300355490579888528234397714),(793,14315123789751604543522),(794,4501523500931586908202),(795,15089887040847405711394),(796,2150183021712667094620374800023562),(797,14462751817976563679278),(798,963869287847886934),(799,3187043),(800,1139513522210095258),(801,599227661268384916815253045280),(802,9187505471138766872729),(803,576514084792041501),(804,8855491124145817600062),(805,6899793937529641377825),(806,80273610948675),(807,14315123807345938333762),(808,73148535058974399290679388),(809,7674638264415126954119),(810,14942313105852063088706),(811,1089998111067545655),(812,8929264525865199591447),(813,131953073455153),(814,10604380193),(815,711649014735487006),(816,1035908187906162790),(817,1089951383434608754),(818,752164363649351735),(819,1139543212648112304),(820,8892267487368790024334),(821,1080944184179867760),(822,5756041752418271895585),(823,1116972981198831736),(824,129207784300683),(825,1053922586415644778),(826,130307833077937),(827,391843406298734618),(829,132502896590993),(831,1035914782559707169),(832,62126165450784),(836,599232799203086725201732698144),(839,53332488618016),(848,684627416971264024),(853,576527829693874223),(864,414381198463688735),(868,9335142498862103412847),(878,1090000867430719627),(879,1053968767246000158),(893,626472622208528154501192302766),(894,576523981403512891),(895,819735405792378934),(897,132506922918027),(898,563003285842886688),(899,70376462598203),(900,563016481593065531),(902,131951059410991),(903,614091405917818391128955560033),(904,125903880405126),(906,72846340947973834312122568),(908,9335169526511544508630),(910,16175112400),(912,680106769611423799),(914,1026919683100868776),(916,1135006073687965820),(923,34088887451680),(924,1089999761274945598),(925,136351925100664),(926,10671538321),(927,87421510402193),(929,4243016880121228550169),(930,76473450479738993033724076),(933,1139543757168926843),(944,963872582959571002),(961,1139543212648169641),(966,53330072436767),(967,1139543757303292027),(969,1089970077414260859),(1001,96217939001483),(1017,1026942225639637192),(1018,125359158403281),(1019,13557637262),(1020,131956831797359),(1021,576491541783379985),(1022,1117019159009239136),(1023,1117019161626460249),(1024,15704973435),(1025,409860003831472150),(1026,6420237140058287759494),(1027,129206374768782),(1028,837722313356206107),(1029,576490992094674969),(1030,121502545149984),(1031,17594266599438),(1032,9150670556728431083718),(1033,576527830096863294),(1034,66524144877606),(1035,623996742093032377854448730280),(1036,1026940026280878283),(1037,644048833722179610),(1038,8486322025257252274310),(1039,125358554357905),(1040,118208171483271),(1041,1058448728514674830),(1043,968370137823649937),(1044,4722875423716157022240),(1045,1080949679992873053),(1046,3579078225698459410463),(1047,1080949679992578107),(1048,6862891391048831197206),(1049,8670739917045080899614),(1050,114362766712991),(1051,15704998011),(1053,131957100691567),(1054,132505581207753),(1055,9335169526511208620205),(1056,53332421574685),(1058,1080963428250878096),(1059,918845935957803149),(1060,9298240006262598221958),(1061,896295497529737232),(1062,1094477525801844870),(1063,114905475416096),(1064,70728027219216661935603818),(1065,806178421851078678),(1066,842270998598623371),(1067,4612235521360111566877),(1068,74962293209726508034818248),(1069,129206576095371),(1070,1139543212648366288),(1071,1139543212648317130),(1073,118208171548814),(1074,118208171557017),(1075,1117027414004408500),(1076,11745353882),(1077,963850593868234838),(1078,623991297536010052495511093277),(1079,12214329398),(1080,12550848575),(1081,1103501218134016168),(1082,576493741612072992),(1083,4243142982560129671199),(1084,139104060121269),(1085,16912957563),(1086,594276507382172844923626356872),(1087,534852967607865303783185719431),(1089,80273610948698),(1090,4722614206689821532177),(1091,1026942225639669902),(1092,1134987379708313724),(1093,80273610948704),(1094,6862904954082770862138),(1095,563003283695075360),(1096,71031291808897980798419078),(1097,111063963394207),(1098,1103452285570842680),(1099,8117274542246364078220),(1100,6973445754703065645081),(1101,87421510361227),(1102,513463689807577113),(1103,132504641192071),(1104,4722911452513108885536),(1105,16980418780),(1106,7896026205551691227270),(1108,1117010367546597430),(1109,136351656443961),(1110,10671595659),(1111,12550660235),(1112,96768768688287),(1113,64684431147822691342467158),(1114,563016481593065532),(1115,16980418748),(1116,87421510426771),(1117,102815008759955),(1118,842260551895662682),(1119,1058448728581857446),(1120,788217356300238987),(1121,842269348257251467),(1122,80274080784430),(1123,544999334170386520),(1125,96217939001494),(1126,1094504467595583658),(1127,4612235524110098858013),(1128,118211460276366),(1129,70125667467947568205463687),(1130,1080992564033478686),(1131,1040432130981970062),(1133,138548934582331),(1135,1089973374874959933),(1136,8855279415932480438384),(1137,69520134529876093897367686),(1138,121508115734677),(1139,1053941280395296874),(1140,842269899086880907),(1142,4058499894839288782862),(1144,4722911452513444487200),(1145,846779546565255338),(1146,132505715417264),(1147,131957100232815),(1148,544965794837291033),(1149,7895990143215137570841),(1150,128650310320175),(1151,128654538301536),(1152,16912711773),(1156,127007552815239),(1158,846779546028318867),(1159,76171219020309195453202601),(1160,38690090848697359412887599),(1161,4722911482202070376473),(1162,11745353878),(1163,1053951176201199754),(1164,128656149168266),(1166,626470506366937860168507170961),(1167,102265051635847),(1168,833263249520951440),(1169,1035927975893524519),(1170,1139544862318485724),(1171,87421577486478),(1172,132506453704913),(1173,1117021357562339383),(1174,136354944974934),(1176,65289669010057027776749704),(1177,129207784136843),(1178,1080980472493310064),(1179,7651246166),(1180,102816753819802),(1182,752161617823416390),(1183,1085495067169652879),(1184,4243142982560129671193),(1186,9298275992726473170974),(1187,6899798441129872670736),(1188,8053899350),(1189,16710942806),(1190,131953543487662),(1191,7651115062),(1192,6309281903255692124174),(1193,1139543212648317098),(1194,114359343890567),(1195,4612235524110098776114),(1196,4464503913093844484121),(1197,4464630027627574779929),(1198,53199193063047703353057306),(1199,8633913992245169733770),(1201,797207506949996576),(1203,4722875442960026304529),(1205,136349642858551),(1206,2040035),(1207,517946396499173414),(1208,16242229475),(1209,5276264235128024588330),(1210,10671538311),(1211,96216797241383),(1213,1058448728581857422),(1214,4501523521823851372599),(1215,1859767),(1216,563003285842771994),(1217,6457076578413041164321),(1218,463901001410535438),(1219,252231819058208793),(1220,252231819058208790),(1221,68916704763853643288092819),(1222,517946396499173398),(1223,56523739206602820701061152),(1224,103915594293390),(1225,96218677321870),(1226,563010433071145022),(1227,8633913992245169840270),(1228,1139544862318485692),(1229,436897548205604886),(1230,1085497268072218825),(1231,851250702478344224),(1233,614091105974093065720967069838),(1234,118210050646163),(1235,914299450007707730),(1236,1103503417425625244),(1237,53332488683552),(1238,67623992098848),(1239,138550679920694),(1240,109412078436487),(1241,1035945575999684808),(1242,131953878589552),(1243,131957099815024),(1244,3210012709596625584153),(1245,133056142303399),(1246,562982392370028570),(1247,8634112134683976319087),(1248,4501523518525920698394),(1249,3357699264821437128733),(1250,544969643799281696),(1254,4462635249165255837419295248351370),(1255,134702725243050),(1256,265729972281516054),(1257,139100771573917),(1258,5571353593511147724826),(1259,13959913611),(1260,87421510402183),(1261,76473487400253688770855081),(1262,139103993348301),(1263,114362498146449),(1264,626470506330026353220102545490),(1265,436896997308817433),(1266,716158662482206859),(1268,1134993974026280990),(1269,72846414644858892733243558),(1270,4722875419867262214169),(1272,414381199000559647),(1273,128653464518689),(1274,1040428282691068039),(1275,127005338452103),(1276,128652524994593),(1277,4722803382066648186909),(1278,4501442453732627988506),(1279,544997684231815238),(1280,86867928891425),(1281,4612235510914348630090),(1283,562999985160208413),(1284,86871888314401),(1285,4501442453182267760666),(1286,576529479162880062),(1287,86871888822305),(1288,1135009371282956318),(1289,13960298631),(1290,128653061865505),(1291,391843957598208031),(1292,57128644878783260614418486),(1294,1094477525197996179),(1295,544988885387018265),(1296,846779546229530781),(1297,15089999657227509891106),(1298,64684246675877797279555598),(1299,72846488431803294082859040),(1300,128655075270710),(1301,132506923581645),(1302,508936997617008665),(1303,436899197137412125),(1306,576523981604741182),(1307,563017031415988284),(1308,7969817698090674757768),(1309,1139544860908806301),(1310,9335137998015148269772),(1311,792729753094414482),(1312,1103448986633388114),(1313,1062978718233125003),(1314,10603937825),(1315,1085466478122246234),(1317,4766930814040091064588401508540555),(1319,56826413405859704702500895),(1320,1139540460647653546),(1321,1139543212648267957),(1322,9335169527061367455956),(1323,10604478497),(1324,7969961800084342595720),(1325,125359158403214),(1326,70376126898235),(1327,1139536064882999453),(1328,16913350779),(1329,819754099772031030),(1330,1139540462862213293),(1331,6715331001493094449206),(1333,465521978620906287563681423374),(1334,1089975025887764626),(1336,8929066404872709161106),(1337,1139543212648243401),(1338,4464621029226963197977),(1339,846779546028187787),(1340,1058449279075721355),(1341,4612231017210728382493),(1342,1058449279075852442),(1343,68725987016733),(1344,65289816507438526236926088),(1345,1139539913106481325),(1346,1139544860908806325),(1347,1139547609687875765),(1348,8929070911221921120426),(1350,13288857739),(1351,7969817691493336531089),(1352,797232803033186448),(1354,1026919682631098536),(1355,6494033123002691993736),(1356,9335047913376606298299),(1357,1139544862318100653),(1358,10671571089),(1359,9150670557827942441133),(1360,16913416315),(1361,9335151509363786195153),(1362,8707921674062834335944),(1363,109413622153383),(1364,14832705692),(1365,3357699267022003896351),(1366,136351656902713),(1367,1058448728716075162),(1368,94018647244934),(1369,4612231007314720849945),(1370,1135043453593067613),(1371,576493191654801437),(1372,1121528814205870288),(1373,4722803379867624931353),(1374,1058448728715944075),(1375,4722875423716425334801),(1376,837769594638655542),(1377,52896777140706607632973856),(1378,4722875423716425457696),(1379,1058448728581857425),(1381,851283146058317978),(1382,102816485294234),(1383,1085497815613186190),(1384,1058449279075868826),(1385,114362498277535),(1386,9335137998015013806255),(1388,8929066404873044705419),(1389,9335043396029929128083),(1390,936848789326848142),(1391,62125561430030),(1392,96768768655505),(1393,80274080784414),(1394,1139531664621707437),(1395,1049465169229701254),(1396,1040428282691272873),(1397,103366643761299),(1398,1139543210836074669),(1399,3579078211952684802062),(1400,118211459817607),(1401,6899906540717217235082),(1402,1103514961828012178),(1403,103366643671197),(1404,837753100084658209),(1405,83569326628919),(1406,4722645739035582267417),(1407,1135011021960085660),(1408,98416425255046),(1410,752135226322731030),(1411,788210208669253766),(1412,968361341193633882),(1414,9335169527061367193785),(1415,71032878246906568029356166),(1417,1139544860371943580),(1418,9298280541963685331113),(1419,4169459590705384341518),(1420,963870386017198219),(1421,1035927976296177703),(1422,98414411309094),(1423,72846267097936696846835846),(1424,716156463526002778),(1425,716156462922023002),(1426,127007552954503),(1427,4722645739035045396497),(1428,10671571079),(1430,96217939026059),(1431,549472143847800858),(1432,136905372827849),(1433,129207784546474),(1434,846779545692659851),(1435,4722875422616041291807),(1436,102815008792726),(1437,1085496717980573866),(1438,7674638245172531699743),(1439,1089970077414260850),(1440,8412526042313250930856),(1441,837768498281513018),(1442,98967590600794),(1443,96217938993287),(1444,128658296397871),(1445,85768417263649),(1446,846779546095444138),(1449,4280162600086766542898),(1450,810742502202261534),(1451,9187397382547679944840),(1452,9335169527061367193780),(1455,9298244509318241452204),(1456,842260551761551502),(1457,34760196392146287500435482),(1458,102816753819818),(1459,101716571013289),(1460,72846488431799445792153632),(1461,76473487157030168680571050),(1462,1139539913509134509),(1463,1139539913509036205),(1464,788217356300238983),(1465,842269349196808334),(1466,8855473063568490938479),(1468,716157561896435770),(1469,56523849801488973494083598),(1470,102265051127866),(1471,1139543212648366256),(1472,118208171581587),(1473,576522878737309728),(1474,6899875013319594303622),(1475,1085463728806281351),(1476,968376734893449369),(1477,9150666052577034363022),(1478,9335151511563211866284),(1480,1139547611231781052),(1481,9187325328253854843050),(1482,109407246106646),(1483,6789099961190064480392),(1484,1022419930287661190),(1487,100065759191064),(1488,1058470170803527855),(1490,623994626140594960057253593254),(1491,91819892392071),(1492,8670811983991746445447),(1493,48060594291948071934803992),(1494,792729753027223687),(1495,463043982848657011876903919646),(1496,96768768532615),(1497,8892141388779454971934),(1498,9335115476167445512380),(1500,1085496717980590253),(1501,4722875446807511826479),(1503,716156463526002742),(1504,138549069307934),(1505,8633913992795529773222),(1507,8892141388778314014750),(1508,7969898747490334834833),(1509,133051511169054),(1510,623997044324487282614945054891),(1511,53330005327897),(1512,1139547610761617589),(1515,1117024664621293736),(1516,136353804386393),(1517,842269349062525062),(1518,56523739193092021818949664),(1519,1089954680358510679),(1520,96768768655499),(1521,4058499894839288782865),(1522,127004197142558),(1523,128104850071694),(1524,128656350494858),(1525,563017031751680062),(1526,8855473083357954695207),(1527,6936818041062713122950),(1529,4169432588351288246319),(1531,7969822201690302128264),(1532,9335156008563756302517),(1533,544965794635972625),(1534,5313207278264977317920),(1535,68723436552224),(1536,517963990832963606),(1537,87421443252359),(1538,4501419935184466886730),(1539,4722803382617142591520),(1540,544988887132012576),(1541,549505682375450686),(1542,4722803382617142657056),(1543,8486322025807343861928),(1544,1053928081825996833),(1545,128106460790951),(1546,132506654679185),(1547,131951865233441),(1548,130305752514731),(1549,4243188036150669795353),(1550,1049399193229869094),(1551,16175112368),(1552,9150665977250756026400),(1553,100615985537171),(1554,70730646913609444308893830),(1555,579425459516180490733518667910),(1557,136350046027809),(1558,62869382044766838754787354),(1559,100066161770529),(1560,6789108968389319221384),(1561,132504641331335),(1562,96217938968721),(1563,6752296548333794738314),(1564,74959156740737793943404575),(1565,4501523517975896342554),(1566,96217066496030),(1567,128653062004760),(1568,128655343706227),(1571,8412526041763293757582),(1572,1116991675178483832),(1573,76473708761182573486997692),(1574,1058472370631721099),(1576,711654513434615946),(1577,1058442681200779430),(1578,414381198463688730),(1579,8892393622247847624847),(1580,103366643605651),(1581,391843957598109727),(1582,1139543211641249949),(1583,9335169527061702738093),(1584,86871888846983),(1585,124806650757288),(1586,8412557571359201657000),(1587,1026919682631073959),(1591,7490224873471770607772),(1592,1058449279075877039),(1594,25840603807761),(1595,6789226075724801294471),(1596,8929246549407895470222),(1597,8670811983992216232071),(1598,14361845782),(1600,96768768655495),(1602,52896334436872588398510110),(1604,98967590600800),(1605,810742502202146832),(1606,53199193135121246081597470),(1607,576527829694210110),(1608,9298240006267967250602),(1609,711654509138894875),(1611,1035926881885814886),(1612,9150620988537844391975),(1613,70376932360254),(1614,132506721845393),(1616,549472143847866394),(1617,562999986166915101),(1618,36573806464468972835561497),(1620,968367938397724810),(1622,131957099716704),(1623,109407313256470),(1625,1294399),(1626,1080965627274182828),(1627,72543223806133316550246540),(1628,1085463728873529489),(1631,644064778452729887),(1633,96218677321867),(1634,8892389092256384262289),(1635,8597218666330316988586),(1638,102815008792721),(1640,68915671611059932532818076),(1641,87421711753363),(1642,127007552839815),(1643,96217939001489),(1644,76169041809058652980764698),(1645,1116946039942357079),(1646,96768768688267),(1647,100617126535303),(1648,87421711687819),(1649,96218677297287),(1650,131948845293658),(1651,97315168149536),(1652,71032730677460326759514268),(1653,68723436617760),(1655,247715573772001294),(1656,139103993176234),(1657,70376932360251),(1658,68915671611061580860604555),(1659,136905372278929),(1661,842269349196734606),(1663,11745353755),(1665,8117274542246028517515),(1666,95667712679960),(1667,716158662683549838),(1668,851250705900888096),(1669,563016477834666016),(1672,12013789331),(1674,626466574443091730571835089033),(1675,76473450448206100000374941),(1678,9335137998015349260457),(1679,544983387359035423),(1680,78617229123606),(1681,9335119941277587988510),(1682,576491541783322641),(1683,8928737574470683975702),(1684,579403091215366856953171738656),(1685,508940846511816736),(1686,53330273763357),(1688,544997681010171936),(1689,128651115626587),(1690,1139543212647850129),(1691,1116992772810154000),(1692,614073270923579870046956412960),(1694,11677728831),(1695,4722929486155488034848),(1696,599210131327383571590562439182),(1697,1134986277444886544),(1698,711654513434574991),(1699,73145878858448118838509682),(1700,16241279009),(1701,74960116142588953004081182),(1702,8928940284290255675506),(1703,86869069840414),(1704,9297870614329553059870),(1705,102265185591326),(1706,936835043887767688),(1707,16242262139),(1708,4612231007314721300512),(1709,576527830096527407),(1710,73148867100368275818135599),(1711,5132046385739734056614862401945740),(1712,9298248970028995846237),(1713,102265185853575),(1714,1085462628489371790),(1715,6863008500583537827867),(1716,136905438937190),(1718,6789217056979600720008),(1719,9335043392731394293913),(1720,544988884917157919),(1722,132504641413265),(1723,842259452384034912),(1724,8255176763),(1725,66524144861216),(1726,6789163011584847675537),(1727,69519064343934264601337886),(1728,85771571437601),(1729,8928940288138948984946),(1730,68916926120267930039124104),(1731,544992736026746935),(1732,138554572234864),(1733,6973711525362110013470),(1735,9150404814659709632569),(1737,4243192539750297198647),(1738,4624936612328326437093035213947016),(1739,9298244509318241558704),(1740,1135035756072149085),(1741,9335110972568959090888),(1742,3579078225698190778397),(1743,66800826086393288456257672),(1744,1026919682966642856),(1747,138554170097787),(1748,1053944577990287390),(1749,136355146326136),(1750,128658296496230),(1751,66498631664601462463430801),(1753,1135035759562022942),(1754,138554706968699),(1755,138548129783824),(1757,15368953979),(1758,5829603520688892936218),(1759,1080947480969617441),(1760,1089933785946120219),(1761,16241868923),(1762,86871619936289),(1763,102264782938136),(1764,133051108515864),(1765,102266796204086),(1766,5829828728713110102049),(1767,9298275991627162722397),(1768,8486186877131357364311),(1769,846779545692659869),(1770,131953677680751),(1771,1135009369000501275),(1772,8929061863884383838235),(1773,1139543212647907473),(1774,1089938737439580207),(1775,9335142476323255894044),(1776,133056410091634),(1777,9297969755651815989363),(1778,8929264525868018638935),(1779,133056410042454),(1780,8855401009271242760281),(1781,87421711728779),(1782,544999333096521784),(1784,824252750724522122),(1785,1067478468093370536),(1787,16241762427),(1788,102264246067216),(1789,5866771760855215292512),(1790,12282224775),(1791,1053934131556204679),(1792,76171182140359338062487722),(1793,1035913683047768091),(1794,6899888521919587336334),(1795,941318849084194848),(1796,1139544860908789941),(1797,4464630033127280664598),(1798,1089999768120082543),(1799,1135035764393869423),(1800,9335137963375833579550),(1801,1053968769125048378),(1802,1053968767111782428),(1803,128658296397914),(1805,1053956675705643179),(1806,8707921663066107158703),(1807,914293952449568855),(1809,126456320450662),(1810,1080990366889271354),(1811,131956831281248),(1812,9150548929847785488473),(1814,1117024663345430617),(1815,1117010367815032890),(1816,1116958684795871261),(1817,86871888060443),(1819,1117024664419237999),(1822,544997680473178137),(1826,626472924403031012769409671339)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb23cdca2d1b91 0xb9c412c7590b46 0x20e66a48681145a 0x135c4b848439b92) (w 0x76441148619046 0xc420ecc1ff048e 0x3502440c333050a 0x2a843078c710672)) (q (w 0x370c6ab87b70f52 0x2bac0438662914f 0x2bbc36b83390e96 0x2a843078b3f03b2) (w 0x355c0ff87b70f52 0xcdc57248c99b86 0x370c55088a71192 0x229c19984fe914f))) (q (q (w 0x355c0ff8aa10c1e 0x13fe3db817f1b86 0xc443f68b1d0eb1 0x6c41998a8700ce) (w 0x6e40ff81d91542 0x355c27f805f1046 0x31e45b548a79b86 0x7644538c4716de)) (q (w 0x1f2c55084ff00be 0x13fe6e18d5703fe 0x370c6ab808903b1 0x370c5418792914f) (w 0x229c4408d571542 0x370c0ff84ff0dea 0x259a27fcd571542 0x64c3c786d708de)))) (q (q (q (w 0x220637a86030d2e 0x294c54387e70e1e 0x1ea46ab8aa11b86 0x229e37a84ff0f6e) (w 0x232627f870f0f6d 0x1f642d183290eb1 0x13fc0098ddd0b3e 0x232444048d98c1e)) (q (w 0x1edc3d48aa111b2 0x191a440c1ed0dea 0xce436b864788de 0x146c3c185ff07ce) (w 0x7ec54a88810fce 0x355c5508dc30c06 0x229c3db87a90f96 0x1b5c1f386469103))) (q (q (w 0x17fc59f83390f06 0x370c301851b1506 0x1edc3d48d571542 0x2a0c02e8cb68c8f) (w 0x216c67880790f1e 0x2a841f383f10d2e 0x1bd427f87b71aae 0x191c3f388811b86)) (q (w 0xce46e9405d914e 0x62c02e8494914f 0x220445386d708de 0x2a846e186030dea) (w 0x1f9a02ec7b70f52 0x153628a851b0a9a 0x5fc3d4860313f5 0xd8a440c7b700ba))))) (q (q (q (q (w 0x5fc464c60f0c06 0x31844eb866291b3 0x236418d831515d6 0x370c09e888107ce) (w 0x183c27f80131bba 0x22063db805d02b6 0x2a8430586030a99 0x37742ff854d9aae)) (q (w 0xce430784ff0026 0x370c55088810dae 0xc41c483ae91b3 0xdf459f866309e6) (w 0x32406380bd0b36 0x25443e43af8f96 0x54c0ac866310fe 0x25619c83af15b6))) (q (q (w 0x1d2c1ce86971086 0x148428d87e707e2 0x355c54185ff0bfa 0x1edc30784ff0026) (w 0xf9c6e18aa10672 0x220436b88d902b3 0x2542c78a80873b 0xbc2ff85fd0a42)) (q (w 0xd8c35c831b0c8a 0x168c59f875913da 0x37743e58aa1150e 0x7ec101860f0026) (w 0x355c3f38dc3073a 0x1740bf860309fe 0x13ec00a84390f6e 0x355c1f8869707ce)))) (q (q (q (w 0x124a00ac7b70fce 0x1b5a04ac17f0c06 0x5404a846f02b2 0x563db805d0f52) (w 0x355c5508a530c8d 0x377c2ff4015802a 0x180c24a854d08de 0x37743d48aa11b86)) (q (w 0x5fc30784ff0026 0x5600a87b700ba 0x1a5c6ee8ac70e81 0xf9c0e787e707e2) (w 0x1edc6ab8aa11b86 0x2ba44b8405d849a 0xcdc2fb8b3f0a1a 0x2560ff8c710666))) (q (q (w 0x1edc301805d0929 0x125202ec01508ce 0x5423387b70c06 0xe764b983e082b3) (w 0x182c283815907ce 0x183c009805d1aae 0xf1c1ce43af83da 0xcc554847f176a)) (q (w 0x1f2c6ab8dc30c16 0x7b4307801300ba 0x5455085fb083e 0x2aa44b68aa48067) (w 0x1f2c6ab8aa10f1e 0x2d6401986f5002a 0xebc2fd841f035a 0x2541cec0151542)))))) (q (q (q (q (q (w 0x355c6e18aa1002a 0xcc38786f489e7 0x1edc0ac83f10d2e 0x199c5da44ff875e) (w 0x2f4427f87e7039e 0x2a8400a8095075e 0x370c0fd84f3152a 0x180c4cf87cb1aae)) (q (w 0x267a1d7c60f00ba 0x174279c60f0c06 0x15362d18a8889ff 0x1d404e46459b86) (w 0xbc33181370292 0x20e435c8aeb062a 0x1a5c42d86450e1e 0x37dc3f38b3f07e2))) (q (q (w 0x4c3db83e7039e 0x2a846ab8015012a 0x13fc1d7860f1b86 0x119c3db8603092a) (w 0x6b4033409d802a 0x84405541378362 0xb3c2cf87d90652 0xbec305860306c6)) (q (w 0x4c02e87c909f6 0x4dc3ac829b0c1e 0x2746e18015012a 0x2561d78d571542) (w 0x73c055c6670b91 0xccc04a87e7026f 0x355c5508dc3013a 0x300c35c40958f96)))) (q (q (q (w 0x289c09982e7033a 0x164421283130fda 0x9bc54a841f0556 0x183c301839d0bf6) (w 0x146c04a80150f96 0x370c6ab82031542 0x17427980330dea 0xce5508d570a36)) (q (w 0x25c42cf86510fd9 0x1edc301803312a6 0x2a846ab801508ce 0x317c11085d68067) (w 0x2a846e18033066e 0xce00a87cb1aae 0x9c41ce894d0c89 0x27604a80331bee))) (q (q (w 0x26a44d584390b99 0x2a846e1809d0672 0x32d400a84670f6e 0xcc6fb827103ca) (w 0xb4028409d812a 0x1ae418a88e50b5a 0xb3c18d82e7073a 0x2743f6836306ca)) (q (w 0x1f9c4a68df704e2 0x183c30180130066 0x17400a87b71b86 0x1744644015812a) (w 0x98c52887928067 0x7fc550851b04ce 0x198a028cdc31aae 0x143436e897113ee))))) (q (q (q (q (w 0x2b74411405d83fe 0x1a5c13288c500ce 0x148c0ac83e707e2 0x2bac02887e700ba) (w 0x7fc019831b15a2 0x2a846e180150452 0x352404a87b71aae 0x1ba445386ca802b)) (q (w 0x335a019c17b030e 0x1a2c5228c03117a 0x542ec8aa10066 0x1766e18d5703fe) (w 0x19e301846712cd 0x2bd40ec804515e5 0x19c54185fd04ee 0xc445688aa100ba))) (q (q (w 0x1443d381ff15d6 0x17646e18d5718e2 0x17643ce808d002a 0x27545e54051802a) (w 0x2aa401888a7020e 0x44c6e18aa10c1e 0x19e00a85d90f3a 0x19c1be84190221)) (q (w 0x1745688b650552 0x1e4c14283d30f42 0x144345826504c2 0x2a8400a85d918e2) (w 0x370c6ab81ff0622 0x3340ae8bca811b 0x234015810b117a 0xf4c033837d0832)))) (q (q (q (w 0x1e4c1428b650552 0x144345826504c2 0x31c456883110226 0x1740ff87a10c1e) (w 0x2a846ab80150bb2 0x1ec0ec40519b86 0x2dfc55f87a680cf 0x183c301824503be)) (q (w 0x1a2c18d805d03fe 0xccc19b879300ce 0x370c6ab8aa100a2 0xc6c4b180150bb2) (w 0x174307860300a2 0xccc19b879280a3 0x1e9a02ecaa11b86 0x19c5bf868b04be))) (q (q (w 0x31c4122805d03be 0x542ec8aa1049a 0x2366e18d5703fe 0xc6c173854d0f55) (w 0x1a2c0c6836306ca 0x183c30181ad00ce 0x355c0ff80150bb2 0x2340288dc91b86)) (q (w 0x114043888280cf 0x2bac56880150bb2 0x355c0ff806700ba 0x25c45b7408d9b86) (w 0xafa04acc650392 0x6e404a874d05b6 0xc4413c808d1046 0x2a84307806700ba))))))) (q (q (q (q (q (q (w 0x7fc00a85d90f42 0x1446e48dc31aae 0x19e05a8d4480a3 0x370c02e8a7d0f25) (w 0x2914340408d9aae 0x176430780510026 0x2dfc3d38169002a 0x2cc04681e103ce)) (q (w 0x355c5508295016a 0xa9416a80150bb2 0x1a043d3408d858e 0x148c4bf850c812b) (w 0x355c550879303f6 0x2cf42c2409d9b86 0xf5c02d868b04e6 0x254c599851300ea))) (q (q (w 0x114441801712fe 0x6ac30780130226 0x5265c187a6816b 0x2824301897f12a6) (w 0x2d418a831b0672 0x542ec8d571542 0x27430780510026 0x2f2c6e18283051a)) (q (w 0x146c56f87a6813b 0x7b418385a316b2 0x27405ac28300be 0x176430780510026) (w 0x370c5508d57002a 0xc6c0198b26813b 0x22f403583150d16 0x2a846e186031106)))) (q (q (q (w 0x14400980150bb2 0x2d404e80850c1e 0x355c5508dc3051a 0x14400980150bb2) (w 0x1e6c3d3409d8c1e 0x5c01980b5820e 0x22f44a381630a36 0xa5418a82a914a2)) (q (w 0x355c5508dc314da 0x23430780510026 0x542ec809d0e9a 0x180c59b40339a22) (w 0x56469a87a682b3 0xc6c19c805d1412 0x140048aeb0116 0x17646ab8aa11b86))) (q (q (w 0x183c0288013002a 0x3722045c0331796 0x5c500810719de 0x114441879d003a) (w 0x29b414a83150552 0x370c0198bcb0116 0x2743a6808d00be 0x3722019c0150bb2)) (q (w 0x261a045c177020e 0xeac3f9415985b6 0x8da0b1c1070216 0x6744cc80710e1a) (w 0x4c550860b15ea 0x27402f860f00a2 0xc1c6ab820303da 0x2c5a0efcdc30066))))) (q (q (q (q (w 0x17c30780130c16 0x846028803303da 0x1e0c4cc835f16b1 0x3410887a70a36) (w 0x1e8455081df050e 0x355c0fd80150bb2 0x77e6e18033060e 0x2012108cb170f4d)) (q (w 0x2cc057800d1afa 0x1443d08005050e 0x370c01981fb011a 0x2f2c0ac8dc91aae) (w 0x176404e874d03be 0x842046c279002a 0xc1c0468af51332 0x182c04e803303da))) (q (q (w 0x17646ab8aa11b86 0x183c0288013002a 0x1764522403380be 0x183c535408d802a) (w 0x17c6e1809d8c16 0x14400982550066 0x180c0468d090c1e 0x23630780510026)) (q (w 0x25c411b824d1a39 0xf5c288850b03da 0x4c305805d0f06 0x146c02f860f00a2) (w 0x2720efcaa11aae 0x107c49481cf049a 0x370c0ef85ff1332 0x183c02880130f42)))) (q (q (q (w 0x1e9c28d803300be 0x355c00a85d9011a 0x4bc0a7408d9542 0x32c22a8b128423) (w 0x41c08787ab00ba 0x2a8416a82dd083a 0x2c8445d8883002e 0xcc55e80150bb2)) (q (w 0x370c046812d1aae 0x5c169874c802f 0x2dec00f836505aa 0x220c038868b04a6) (w 0x355c55e8b211176 0x17c30780510026 0x23430580330c06 0x5e00a85d91b86))) (q (q (w 0x5a40c3812d0d95 0x220c038868b002e 0x542ec8b211176 0x355c0468033157a) (w 0x274c36540179b86 0xce451042218306 0xc444a88946846f 0x17c305860f0626)) (q (w 0xc6c0ef81488507 0x5c6e482210506 0x370c3018033011a 0x4c00a85d91542) (w 0x254a00bc60f00a2 0x93412a87a713b6 0x372411083628067 0xce019831b0c06)))))) (q (q (q (q (q (w 0x4c02e8dc30616 0x542ec860f00a2 0x5c5918aa11aae 0x5ba046c0150bb2) (w 0x180c56241499642 0x13bc2d841df8c1e 0x37c41268d1d16fe 0x1e9c0b788c91612)) (q (w 0x5246e4822103be 0x355c55e808d0632 0x14400980150bb2 0x17418d80170c1e) (w 0xca046caa11b86 0x1746e1808d060e 0x176430780510026 0xce5508d57002a))) (q (q (w 0x2d840b780eb05ed 0x23418480330292 0x5c00a85d91aae 0x80c59a40339b86) (w 0xbb41748b44811b 0x542ec8b228293 0x355c019808d002e 0xfdc30841df9b86)) (q (w 0x38f43d3851b1896 0x1b2c3d5818305ce 0x2a8463282370b46 0x372430780510026) (w 0x7ec01985ad03be 0x17643d08dc31aae 0x71445e4283802a 0xa0c702831305a6)))) (q (q (q (w 0x5c00a85d91be2 0x370c6ab8033011a 0x1eac13a87a68507 0x1e8c2d189530a1a) (w 0x14400985ad12e2 0x176455082830c1e 0x20a2141cd57002a 0x30cc552429b8c06)) (q (w 0x146c2ff8999083e 0x4c51687a6858f 0x77c6e4860f00a2 0x542ec82830e9a) (w 0x132c5da885c859f 0x2bd44b882371552 0x146c2ff8999058e 0xa0c3d08aa1059e))) (q (q (w 0x23400a85d91106 0xa0e6e18d570066 0x176455082211b85 0x77e0ef8dc9002a) (w 0x4cc110cc5902dd 0x370c00b81df0506 0x172c01042838066 0x25428d8999161a)) (q (w 0x542ec8aa103be 0xcc30780510026 0xce14182d51aae 0x2bd40efc9991299) (w 0xa0e1888aeb1512 0x77e57a81df0529 0x355c55089990169 0x14400980150bb2))))) (q (q (q (q (w 0xcc5e5808b0c1e 0x219c403844e816b 0x9cc5168dc9021a 0x4c3d08d570f4e) (w 0x1d3400b860f00a2 0x2f2c04580150bb2 0x1fd4722408b8066 0x146c2ff878316b2)) (q (w 0x36840f180b50116 0x77c62c8287015e 0x542ec874d0f42 0x2a846ab80510506) (w 0xb7451341df9b86 0x291c1fd8bd10f56 0x180c04e80650d16 0x4c00a85d91b86))) (q (q (w 0xcc5e5860f00a2 0x2a846ab851b049a 0xcc00a85d9148a 0x367c628808a813b) (w 0x17fc20f88e5103e 0xcc00b87a10bf6 0x9cc4a683130406 0x77c04e827103c6)) (q (w 0x7ec00a85d90e9a 0x370c55080510506 0x314405a42c79aae 0x355c6e182030066) (w 0x11e440f8d9e816b 0x2a842f888e5016a 0x5c00a85d90f42 0x78c139894d0626)))) (q (q (q (w 0x7ec028809d04e2 0x36ba05acd571b86 0x1e841f0881f0846 0x17f400a85d9002e) (w 0x32c04542cf9542 0x2d42fe82cf18a2 0x9c40f182c70a0e 0xc4c04e894d04e6)) (q (w 0x17643a6803303be 0xa0c0fd8203002a 0x355c6e18aa100a2 0x24842a18a468117) (w 0x542ec808b196a 0x2a84028828303f6 0xd8a045cd571b86 0x22c18d83391412))) (q (q (w 0x2a846e18603049a 0x542ec80330c1e 0xbc5f1868a8117 0x173204ec2f103d6) (w 0x2d142c88a8714b6 0x9fc00081a3041a 0x23b416282d705b2 0x16843c484b118b6)) (q (w 0x1e7c3d0860b0c1e 0x17643a6870b0ef2 0x2db42ec8b4505de 0x164429083d88003) (w 0x205ac2ef17a2 0x95425d8971002e 0x2dfc3d389ed1b92 0x6f40198bcb0116)))))))) (q (q (q (q (q (q (q (w 0x180c30780510026 0x355c00a85d90e9a 0xd72000cdc31542 0xf8c403881f089e) (w 0xbc447680650d16 0x9544f68dc90002 0x182c3018b7f0f4e 0x2f2c00b87a11aae)) (q (w 0x4c0de808b0066 0x17643a6860f00a2 0x1312000caa1002a 0x182c30782c50ad6) (w 0x168425840cb837a 0x2f2c00084df0196 0x183c02880130066 0x600a85d90e9a))) (q (q (w 0x252065c6030ff5 0xb74065868b1bb6 0x2a8400087ab148a 0x183c02880131aae) (w 0x542ec874d0066 0x167c3d540018116 0x4c340809585ba 0xcc500860f00a2)) (q (w 0x17643d180150bb2 0x17643a68001002a 0x542ec879d002a 0x347402e8bb48197) (w 0x1e9c28d81cf0cce 0x2a8400087a30196 0x542ec87a11aae 0xf5428540018116)))) (q (q (q (w 0x2ed402e8d1d12e2 0x2a8428d81cf0cce 0x542ec87a11aae 0x2e0a065c0010116) (w 0x370c18d83391412 0x183c02880131542 0x180c06587a70066 0x6a0efc0150bb2)) (q (w 0xbc42fe85a10842 0x9d45ac41eb8b1e 0x11540f5420d8f56 0x1e9c3d0820d1b36) (w 0x2a840d687a312e2 0x27b46e480011aae 0x2f2c30780510026 0x180c06587a70066))) (q (q (w 0x542ec81df0e9a 0x2d140fd8b6a83bf 0xdfc30584c683d7 0x14400981bd0002) (w 0x1d3406587a70c1e 0x7aa106c0150bb2 0xe2405a81d3013a 0x2a846e1860b073e)) (q (w 0x404587a11aae 0x1eac30189ed1b92 0x1d343d181bd041a 0x176406587a704aa) (w 0x183c0288013002a 0x7aa000c0331796 0x370c0ef84f5016a 0x37243d08d571542))))) (q (q (q (q (w 0x183c028801313da 0x32c3d380331796 0x8343d5874d0c06 0x400a85d90f46) (w 0x32c14d87a68003 0x14400980150bb2 0xcc522408b8c1e 0x22a04ec0150bb2)) (q (w 0x17643a6809d012a 0x168c000c001002a 0x2564bf80008117 0x31da04ec5ad0001) (w 0x370c000805d060e 0x17444f8c4a80bb 0x180c3ce809f01de 0x12ac0a487ab002e))) (q (q (w 0x542ec80010116 0x370c550809512a6 0x10aa02ec09d1aae 0xf9c1f1837f0ace) (w 0x16bc3c4843f1776 0x1e742d687a309c2 0x22c3d580170c06 0x1743d382550002)) (q (w 0x14400980150bb2 0x183c0b0405d8c1e 0x168c71e87aa8117 0x14400980150bb2) (w 0x37240bb80010c1e 0x2560198bcb00ba 0x1746e481770115 0x268a045c0331796)))) (q (q (q (w 0x291c42e8bd10b5a 0x19434585f307f6 0x14400987a11b86 0xcc5e580170c1e) (w 0x2543d3851b0002 0x2a846ab80150bb2 0x62d78000802f 0x43c480d30115)) (q (w 0x176402e8dc9002e 0x60198bcb002a 0x1c9200ac7f50469 0x464d401784c6) (w 0x1463fc8c9a8067 0x371435781770dd5 0x22e023803280bb 0x326a04ac3cb108d))) (q (q (w 0xd2447d409d8692 0x27205acd051a7a 0x37a43da409d808e 0x1cd405a83be8197) (w 0x144205ac7310026 0x4c468140d38772 0x1eba0a4ca570cba 0x14dc3da40bb8176)) (q (w 0x77e5b186c283a7 0x21c20f5c1ff0a19 0x8c4ba420d8576 0x2244938868846b) (w 0x17b426a81f284e3 0xddc51583b507e6 0x4b40ef41f386e2 0x1cc41a2872d0226)))))) (q (q (q (q (q (w 0x5a20efc7330b5e 0x36205ac0b5019a 0x5bc04285ad0b46 0x2d2139c60901d6) (w 0x1ccc3a082730b5e 0x16a439a874103be 0xd241a382c90e56 0xd1c09c82c8816b)) (q (w 0x80446b41df816a 0x22407e8c3702fa 0x9d64c8830e84e7 0x245407e808905a1) (w 0x2d605a82c903be 0xd6207ec00306b1 0x32ca0efc04b11ae 0x326c05ac0b502b6))) (q (q (w 0xa0e03d83e284ff 0x2b4a14dc43f092d 0x2daa163c3f7070e 0x180c45042cf8362) (w 0xcdc59f42d18c1e 0x183c30188f085db 0xca6277856085df 0x37b21acc4b71be5)) (q (w 0x1774608435d887e 0x34cc3ce435f9696 0x28042ee89f2873b 0xe7441b835f046e) (w 0x7ec59d435f94c2 0xebe31389668757 0x22ca04fc623013d 0x189406f43b990c6)))) (q (q (q (w 0xf2e2d18b9281bf 0x216200acc1f0029 0x22dc5da43d38e3a 0x8ee29e823a87ab) (w 0x18e21aac35502b9 0xde40f94195832a 0x77e02281de83e7 0x18321ecc089184d)) (q (w 0x18842dd417982f2 0x11563108910883b 0x34e224ac13519e9 0x2417b43498692) (w 0x131e315854685ef 0xd8a265c6251935 0x16cc04f44ef808e 0x13ce2e78956813f))) (q (q (w 0x8ea27ac6211025 0xc0ef423b86a6 0x125603e849483bf 0x355a27fc0e916e1) (w 0x2bf461f45118b3a 0x180c189831b1452 0x14861af88010c1e 0x110c217837f122d)) (q (w 0x355c09a859d1b56 0x148e4008a2901aa 0xc422a1c5dd0ce5 0x148c61f45479132) (w 0x225410245218a42 0x110c170842d0806 0x82410e8b911b56 0x109c6ab86030616))))) (q (q (q (q (w 0x200451480d50a42 0x151c5308135187e 0x28a4307835f0c06 0xc4a102cc3f1002) (w 0x30fc51482051132 0xd7c400860f0c06 0x4cc2a188bc840b 0x180c2ee8d288807)) (q (w 0x2d1c201452186be 0x148e0fe820502d2 0x38c59080e90a85 0x148e10281fd0a46) (w 0x264c47385dd1689 0x100c19b83330106 0x298418c8311026a 0x16741a445238a46))) (q (q (w 0x10fc2908bfc8a87 0x28a4530823706be 0x300c30780131002 0x148c18981350806) (w 0x2e441ce8dab040a 0xbd410e8a611aae 0xc6c177421d8a46 0x355c2ce8dab043a)) (q (w 0x8764008a2906be 0x150a11bc5dd0fa9 0x20041af8d570c06 0xc4418d860f0026) (w 0xc6409a84031806 0x20dc1028523043a 0x87633b875a840b 0xbbe19b833318c5)))) (q (q (q (w 0x1b8217ac5111b55 0x1024378440385ba 0x144619c8a4e8813 0x29841af89c30da6) (w 0x10244008a29106e 0x18c2290c5dd040a 0xb743cf870b064e 0x183c6ab856505f6)) (q (w 0x38416e89890c06 0x263c3208cd0864f 0x180c0ea82510026 0x20dc530835f0c1e) (w 0x28a410282f505ba 0x148e29087a11002 0x183c301832b06c1 0xb4429183268657))) (q (q (w 0x19dc08981150656 0xb7441b835f027a 0x102417a88011452 0x1b2a08ac521040a) (w 0x29841af81150a22 0x28a41028409106e 0xd208ac5211002 0x355c40081150b4e)) (q (w 0x1fdc15083e0827b 0xa8608d86cc840b 0x1d92168c40509e5 0x1d9217ac7bb0baa) (w 0x174c3ae432795f2 0x1ab4068874c8657 0x10619c804086bf 0xd863ce8a5d0ec9))))))) (q (q (q (q (q (q (w 0x4ea0fbc1f7181d 0x100c37b44f3808a 0x3ce07987468a23 0x14863ab82dd0fd1) (w 0x1bdc34f8a750de5 0x148e37586ef0dc2 0x16cc3b1818f0e09 0x151e0738c308a87)) (q (w 0x34aa2a6c45114b1 0x159e12a8cb30a22 0x15ae3ce85d30f75 0x1dd22c7c1d10491) (w 0x16ce46d86c7065e 0x112c0de832b1245 0x172e0e5895e8657 0x200bc267002d))) (q (q (w 0x8dc49145d98b4e 0xe541254237837a 0xa3c11b8a28872b 0x8de41b8001027a) (w 0x4c0f6805f0475 0x142c5d08513040a 0x144a102c3b506ee 0x1fba147c50b06b2)) (q (w 0x2cbc182832304fa 0x22c460c855a86b3 0x14122f6c08912f6 0x14322f8c509047a) (w 0x15542f8824b09ae 0x2b4c1c188930bda 0x38437745ed8112 0x176c3ac46038ea6)))) (q (q (q (w 0x2b043ae46098e8e 0x10643fa87148c1b 0x1e842f087688c1f 0x1b340c3868c8c43) (w 0x99c19441879b02 0x188e01581088653 0x371c0c88d79064d 0x189e2ce80008c4b)) (q (w 0x138420e46318e76 0xfc1078194883b 0x20f201fcca105fe 0x1261c289290092) (w 0x83e130826516a9 0x102231cc339141d 0x83c5e0863918e2 0x28742568b968c73))) (q (q (w 0x20cc5b38baf0002 0xbec107822912f6 0x18e4204802f1aa6 0x2d9c08344ad9aa6) (w 0x18e605980af060e 0x4243fa807b0141 0x1bb405e8c5915b6 0x295c5d786458672)) (q (w 0x191e02e802f041e 0x1bcc164855d0de1 0x194441982448ca3 0x8a40ed81e7174a) (w 0x194637c82fb0356 0x2ebc3258639155d 0x83c017897b00e6 0x1bcc27a86f68c73))))) (q (q (q (q (w 0x70c206844f0dde 0x2641248be707a2 0x2f403d81110142 0xbc37682c9175e) (w 0x1bac328863914ae 0x26610784ad0c8e 0x2f40ed8d8502a5 0x1bb45d78249025e)) (q (w 0x1ec107802f0142 0x326a04cca570132 0x6b404c41db8592 0x72c125409980ba) (w 0xb2450686e887a3 0x3242164c6f9008e 0x83c188865f0b82 0x31c453c8aeb04d2))) (q (q (w 0x103617d82291066 0x36cc0edc04703b5 0x2646c5840d11aa 0xfec32944ad94ae) (w 0x58a2e0c269170a 0x54c02c8287191a 0x17040a783131272 0x1bb406384ad04d2)) (q (w 0x295c6c58a7700ba 0x321411241538132 0x15c113890d030a 0x54c1078b5503ea) (w 0x2646c5840d14ee 0x2f4108415394ae 0x84620482ac82c7 0x197c083802318f5)))) (q (q (q (w 0x8a44198aeb16ca 0x9a42e8821105f6 0x31c6c58a770dda 0xaac09e81da8423) (w 0x6c45c68c7111aa 0x32a4080422598e2 0x2f2451c86530c8a 0x297c00a84250062)) (q (w 0x5606386ed08f2 0x165432f84250ca5 0x2d3400a8a3b15b6 0x1bb40638211044a) (w 0x2a5a00acd8b14ee 0x243432f80730056 0x29dc00a820f16aa 0x26452b8d8b02a6))) (q (q (w 0x14f404e401580ba 0x54e2d580348133 0x2462108c5350f7d 0x14cc3b642258006) (w 0x46c23142278ede 0x43c15781088557 0xc540338310855f 0x6cc38e827680cf)) (q (w 0x324c363440d835e 0x45e08b87630232 0x1ab2256c49b1b25 0x359c3a645c185b6) (w 0x18e61338d1c8ba3 0x3822045c0b50115 0x64c34c46458562 0xa2409e46478f72)))))) (q (q (q (q (q (w 0xddc24f46519aae 0xdf4494849c86ef 0x48623c8120893f 0x1aba2f4c61d0bd1) (w 0x1b3230ec69d0316 0x1a7630e81910306 0x892361cdbd0e9d 0x224125881d004e)) (q (w 0x315c11f8012844b 0x17c0f685070476 0x2d1c0718ab08477 0x1b7661a8cd71972) (w 0x1c3e0e7878304dd 0x13260de853d0991 0x2d4a1fac3bb07e9 0x381a38ac58304fa))) (q (q (w 0x37f402e471d887e 0x101409284648e5b 0x1cce21f8c088e63 0x30221abc08706ad) (w 0x1cd63f487b51c5a 0x1f7239dc4f10f21 0x11bc23686d10516 0x1ec421f8c0d08ce)) (q (w 0x1972145c7a30fb6 0xd5c324474b9bfa 0x16a40008047016a 0x11c05a80510b5a) (w 0x19262d485ad0002 0x14f45a4828b0f21 0xa6c3d8428b808e 0x326a14dc7910fb6)))) (q (q (q (w 0x402380b50516 0x4c2d1874b0b52 0x1db632485ad016a 0x186a1c0c3811425) (w 0x14e43f187b31b32 0xf9c30280470536 0x1d2c2d6889f0702 0x1db4324808706ae)) (q (w 0x12fc05a85a90002 0x16a400080b50c0a 0xe063b683570b5a 0xccc64b853911cd) (w 0x2d433a860507aa 0x10341a58e1a8ceb 0x16a400083810cea 0x338c0fa889f0b5a))) (q (q (w 0x21c0e3824904ce 0x168c324876d06ae 0xe060ae86f486af 0x1cd43dc8e3d0d5d) (w 0xfec3968bd9092e 0x4c1ab804707ce 0x14ac37b440d816a 0x5dc37b464982f2)) (q (w 0x26435946758d76 0x1bba3b6c0010e6b 0x122c1bf89df09e2 0xe6420280b50912) (w 0x13c43d1448b816a 0x122c39d44f18002 0x11c05a8bd909e2 0x122e3b6800106ae))))) (q (q (q (q (w 0x1eac3dc853d0c91 0x1db424587990fb6 0x4c1ab8047081a 0x272206c5a9016a) (w 0x19fc145448b8002 0x300c245853d0f62 0x16a405a801306ae 0x19fc3fe428b881a)) (q (w 0x11c12a8bbb08aa 0x5fc3da440d9856 0x103620684558de6 0x16a4000828b00a1) (w 0xa2e2d680b5008e 0x31ec12088010445 0x11c05a828b038e 0x88e2d1835700ea))) (q (q (w 0x255204bc097029d 0x14f452e428b803a 0x1e8a1abc7dd0f5a 0x35b2245c6ef0c3e) (w 0x10646d742e985d2 0x26c40f80c90212 0x106654b8057043e 0x116214bc5a9052d)) (q (w 0x2a3c01480c90712 0x106400381c5005a 0x37f452b80bb05d2 0x1d2c03a802b0b5e) (w 0x2042016c0ef0b46 0xa5c16940759252 0xa5e2d48000838b 0x2fca174c0030801)))) (q (q (q (w 0x35e43b2438984aa 0xb6016872c8803 0x106635685d30d79 0x238a22cc3bb1485) (w 0x2b42278c0030102 0x211230fcaaf15fe 0x13846c34649835a 0x1cee700850c8e5b)) (q (w 0x1d2e07d80f70cdd 0x1db609581290cdd 0x2fbc24a81fd1595 0x1e266e887b0892b) (w 0x54a3c7c5a10069 0x18c08e415381c2 0x18e1a2816102ba 0x198a3c9c0810cdd))) (q (q (w 0x3244638479b826a 0x198a3f9c1ff0e76 0x1f433147fd8266 0x413f48058106) (w 0x20a61c886629023 0x3534601879b02d5 0x14dc408479b9176 0x1aac3f048118e82)) (q (w 0x20ce05a8d570d57 0x1d0241cc04704fd 0x1aaa421c0471066 0x356c3f383fb039e) (w 0x211602380b50e82 0x1fbc422824d179d 0x2f7c44e484588da 0x211424988478d72))))))))) (q (q (q (q (q (q (q (q (w 0x435c8191008e 0x16b41cc44938f52 0x40238741016a 0x37821ccc4930eb2) (w 0x1d0429e87d905ce 0x1ae40c880470ff6 0x124e3a083990d2e 0x1d62081c1910205)) (q (w 0x124c41c8297110a 0x1a5c35c8191008e 0xd921ccc7410732 0x1eda249c047016a) (w 0x11c40843998732 0x3842d687589023 0x1f642d58797108b 0x5843a0853d10b3))) (q (q (w 0x1d046a480b5045e 0x10fc6a4841a90b7 0x16ac20dc7970f6e 0x1d0429e8d6890cf) (w 0xb5405f810a90e3 0x146c1358611167e 0x1fbc0e787830e32 0x1fb46a480b510ce)) (q (w 0xfec66a86630b56 0x1d6205fc3990e06 0x1fb405f80e51ae2 0x3354331885b10e2) (w 0x1f843ec870307f6 0x1edc3a0853b0a7a 0x22c40887e70732 0x73c532870e817f)))) (q (q (q (w 0x2bb462f47198a36 0x106c3f6470f8e1e 0x1f642cf870f0fde 0x210c29b87e70a7a) (w 0x11c05f80011936 0x1f642d58741016a 0x11c0008c9b0a7a 0x161220dc741016a)) (q (w 0x1fbc2e483391bb2 0xfdc57786d71a7e 0x14dc3f3841b07ce 0x210c00087a91936) (w 0x1f2c05f869700ca 0x1edc0238741016a 0x2d41b140bf9a92 0x16166a4841b808e))) (q (q (w 0x35743e583f70b91 0x1aac0238741016a 0x2d412985850636 0x43f780470e82) (w 0x17266c18d468b0b 0x1bd41cc8c0319c2 0xfec3f346ab817e 0x42c286970746)) (q (w 0x2bdc36b45858e82 0xc6c191832f0ee2 0xd8c408c0bf0dea 0xfec34b825310b7) (w 0x1d0405a85370fce 0x22c2c28d49008e 0x352405a885a8b0b 0x2c9c34b485b808e))))) (q (q (q (q (w 0x11c3a080b50d56 0xf82408c8111a92 0x1dc465180790762 0x216c12986970f36) (w 0x1d0440886d70f52 0x161405f86f50732 0x9340e788329023 0x20443f78585008e)) (q (w 0x1d0400083a30fce 0x352402380b506c6 0x1aac3cd88de86c7 0xd8c05f86f50732) (w 0x26642de870e817f 0x2fc4218d5d10ba 0x1fbc1b1831b0002 0x1d0402385851022))) (q (q (w 0x26ec54640bf816a 0x198c1b1c6710a96 0xe6605f8b4704e2 0xc6c670808d11bd) (w 0x2b4c2f88892811b 0x370c64d85350fb2 0x940118c7b0496 0x2c404686631762)) (q (w 0x1dc66b804702da 0x2363f380bf016a 0x3e42c2c80b0eb1 0x1a5c3f3825f0c52) (w 0x3e4138866281f3 0x4a440240f9817e 0x237c07c816d02d2 0x198a07ccd49017e)))) (q (q (q (w 0x2b4409988051752 0xc6c07c85bd817e 0xd8c1cc86b9011a 0x29743d4408d817e) (w 0xf94284850481f3 0xe440e589f71212 0x1dc21b1c087032e 0x19dc0898ad11a4e)) (q (w 0x352418d80bf01c2 0x16b449b86f50eb2 0x2343f385350fb2 0xe660008839011b) (w 0x2fc5a38b2d0b91 0x14262ab84e48a0b 0x7622e4c869017d 0x29c452586299a42))) (q (q (w 0x2406687cb155e 0x40234bc0bf03fa 0x2fc70688d70b56 0x70c133825c8d57) (w 0x155c3f3425d89d6 0x3834299828b09ba 0x8c01287e10942 0x208a275c0bf1762)) (q (w 0x2aba387c023003a 0x1c3c3318b010162 0x1a5c37a4741817e 0x2fc38787cb092a) (w 0x218449944958e82 0x2fc3a08495008a 0x4d41c044959a92 0x3346a480b50226)))))) (q (q (q (q (q (w 0x2040b586aa8703 0x2fc0fe8009092a 0x12546ab88390702 0x12546ab827e8703) (w 0x23c43f6427f808e 0x38342d6859f0eb2 0x2fbc18d804704fe 0x2d41c086630162)) (q (w 0x9fe24a8d49017e 0x181413f849509d5 0x9fe05a84951aae 0x2cfc299825d0fcd) (w 0x7fc0fa84a10fc2 0x98c59f4381817e 0x1f8429987e704ba 0x1ea224ac0bf0942))) (q (q (w 0x14c0f844eb8236 0x2cbc23182130072 0x7fc4e740398282 0x5060af86f480a7) (w 0x5020f8c33305d9 0x2fc05a805f0112 0x84e2ea83008283 0xbb605a865902b9)) (q (w 0x1bd2180c0b512c5 0x134c3ac8ad305da 0x15844f58e0d0392 0x1e5a231c0bf039e) (w 0x14142d586b901aa 0xbb432b86f50586 0x9240dc81c90eb2 0x118c0558e0d0282)))) (q (q (q (w 0x237c05f80b50f96 0x165430040ab8636 0x118e1fb892914be 0x134e2d686890eb1) (w 0x2cfc3e5855508c5 0x118e05f826704c6 0x16b43f68b690eb1 0x294c3008e0d0b22)) (q (w 0x10ec3644657816a 0x195c52f899d0736 0x99c1318b3f0f96 0x134c706443b817e) (w 0x237c231843b0a36 0x2cbc18d80ab049a 0x84c3f782fb016a 0x84e52f86008157))) (q (q (w 0x402380ab19e5 0x134c1cc887489a7 0x14cc6794399808e 0x1f9c1cc8d570fc2) (w 0xe66023824d09a6 0x1f9c3ec853501f1 0x1dc207cc04709a6 0xe0470646019b82)) (q (w 0x24621c0c0bf03fe 0xb2a32bc3e5009e 0x2fc12388b100be 0x139e2738bcc8597) (w 0x71e0e381c9013d 0x1a261248c1307c5 0x1a5e44989bb0a25 0x1612355c24d1a59))))) (q (q (q (q (w 0x2fc706808911ae 0x93404580471a92 0x254c26a85ec8b0b 0x1f9c55684c689ab) (w 0x211c46b84d50b3e 0x2d45ff87ef0d92 0x224045860b1a92 0x1ae42c2824d017e)) (q (w 0x7b435586d70a0a 0x10ea1cccd490732 0x352428d833b08c6 0x99c1318b3f0116) (w 0x4b4568443b817e 0x230c2de44638662 0x5b226ac0bf04fe 0x7c430f8133100a))) (q (q (w 0x98c59f846309aa 0x118e13f80bf04ce 0x1f6446589f70ff9 0x7fc23187e70a6a) (w 0x2fc13f88c30116 0x4cc414891888c7 0x118c70680891196 0x22c05f827f1186)) (q (w 0xe6408985c888c7 0x198a1ccc4630ee2 0x44c09480f9032e 0x1dc410081ed1a92) (w 0x21a405f88b103fe 0x2cba231c399017e 0x1b5c27580ab011a 0x35240ff877108c6)))) (q (q (q (w 0x22c40f6860b008e 0x2361cc80bf0116 0x9fc47487fd1195 0x1a242b040ab817e) (w 0x1dc467f84d284ff 0x14cc0cb87e70156 0x7b404687e11c1a 0x22c6a480bf1162)) (q (w 0x3704269408d8732 0x2ae0f68d490ee2 0x16ac3f6846d0c85 0x19043f784e70f52) (w 0x35240558381050e 0x1f9c04686f5008e 0x65c33187e10a66 0x2ae05f808b1c1a))) (q (q (w 0xdfc32c8de51335 0x16ac1f287590f2e 0x2f84040804f0392 0x23437a80bf0156) (w 0x24da055c08b1c1a 0x2ac12281c90596 0x2fc3f08e0d0a72 0x25ec30040ab8116)) (q (w 0x38433b816100be 0x2d42d689370eb2 0x23437a8d49017e 0x3e20e4c4bb0156) (w 0xb2e0f687a9024a 0x1bd46a480bf048e 0x24fa1c0c1c9011a 0x25ec5d0801f15ce))))))) (q (q (q (q (q (q (w 0x331c2b0401f917e 0x144a11dc23b07ae 0x1dc41c0823b0596 0x2fc05a8759003e) (w 0x25c404686f51a92 0x7243ec85350fce 0x1fb2055c0ab0116 0x2ac2d18cdf013e)) (q (w 0x1dc2055c0bf0392 0x91c4bd81ed01f2 0x38340a08d49017e 0x22c05581131a92) (w 0x16b4176875881f3 0x50604686f51a92 0x2ae07c80ab0226 0xd9416c82e51049))) (q (q (w 0x2ac12680b51a92 0x14c46f40f9808e 0x14e21d851b0bf6 0x35240afc0b502bd) (w 0x2cfa0e4c08d0dea 0x2fc131826700a6 0x2b3a029c31b0156 0x198c4b8850d004e)) (q (w 0x29dc09788230976 0x1b5c29f81ff15a2 0x2ffc1978a230ee2 0xc0418d80530fde) (w 0x352411487c90e3e 0x13ec126808b008e 0x17c05580bf0a82 0x294a029c0f90392)))) (q (q (q (w 0x5043ec40f9901a 0x22c02987e70a6a 0x87c568860080a7 0x2ac04686f5017e) (w 0x21620a0c0530226 0x23437a808b0a6a 0x2346e086f48393 0x2b2c568423b80a6)) (q (w 0x2cfc11d877103fe 0x2fc0e487e704ce 0x50402981130156 0xa9c3148b3e8393) (w 0x2fc0ff8ad10632 0x44c04686f51a92 0x18040e4814100a6 0x14e029808d0dea))) (q (q (w 0x7c41988d611355 0x383424a81ad1a92 0x506055808b00a6 0x198c1c885091211) (w 0x8f40a08313050e 0x1e5c6f28acd047e 0x2fc2d685ab15b2 0x1f9c0558e0d092a)) (q (w 0x22c02987e10a66 0x1e5c422815d0226 0x1bd46a480b50b56 0x22c0298e0d011a) (w 0x1dc46a48d268157 0x23437a88450156 0x379c04580531c1a 0x1edc04580531c1a))))) (q (q (q (q (w 0x22e2a98cc680a7 0x14a046c53b0139 0x11c415540ab8b4e 0x1261b98048817f) (w 0x22d40cc845b0ae1 0x5062ea858304fa 0x335435081291539 0x1acc35a83fb0e06)) (q (w 0x14dc29e853b0d6e 0x17c41f241c98d46 0x1adc29a86b313be 0x94134824b12be) (w 0x4b43508bb10046 0x335c03b816d0162 0x14a012c1c9165a 0x4a40ce41c98b4a))) (q (q (w 0x11ac32741f18256 0x308c5d5423b88d2 0x274c20c42ab8a56 0x18743578dc50c4a) (w 0xaac5cf8c9a8597 0xb2c0128dc50c56 0x165c3578dc50c3a 0xaae2ce8052804b)) (q (w 0xb2e35b80d50ead 0x101435684430f55 0xb961bf842f0862 0x157a176cc1b0f59) (w 0xc061b8852507aa 0x13dc1b9839f00e9 0xe060f682fe80eb 0xe3c04381ff0cad)))) (q (q (q (w 0x1f8c6ab8c8e8733 0x10c602385a7016a 0x42aa88130fd1 0x129c2d3843103d6) (w 0x2d43ed8399147e 0xe3c04383e3000a 0x1d2c4ba4399808e 0x4ee00280030276)) (q (w 0x4ea218c5390c09 0x2d440d413b8732 0x2d456186f70733 0x44c575831b008e) (w 0x5d43dc443b8266 0x1bdc21d81758db2 0x87221dc12f0266 0x4c40ef879902ea))) (q (q (w 0x13a433785ab0dee 0x8720efc11313ee 0x109c07e866f0446 0x1f8a10ec1df0226) (w 0x14c4b885871742 0x2d402684f10b52 0x1e6222dc0470fb6 0x116c337813b043a)) (q (w 0x58437b413b83be 0x77e05a805f0112 0x11c18d80b51585 0x23cc248421d83be) (w 0x14e429a87e30fd2 0x326c46b87db0f9e 0x11c10e8297016a 0x10ec146830e88b7)))))) (q (q (q (q (q (w 0x116c04080870cde 0x2c14125445b843a 0x116c3ad80b503be 0xc3e10e830f04f2) (w 0x87405a88530621 0x8760dc845b0eb6 0x87467187930495 0x77a10ec30f0876)) (q (w 0x1a6404486f702f6 0xca0efc99300f6 0x287405a87db0a6a 0x10ec12282670fd2) (w 0x264c66180870cde 0x384496430f808e 0x77c18785ad0eb6 0x77e4c980890dee))) (q (q (w 0x1eac3f185391469 0x1aec0868451040a 0x1f3c07080d10f32 0xb1402380af016a) (w 0x2d418c82791602 0x14c04486f716ce 0x25c43ed81dd0372 0x19bc21d8a1d0386)) (q (w 0x1d6c6618993010e 0x1e620dfc1df037e 0x5d42d5821d01c2 0x87c19a86f7181e) (w 0x2c04624875b1196 0x2bac18c8acd051a 0x6fc00280090876 0x337404381a683bf)))) (q (q (q (w 0xc54624821f1322 0x8160ef81bf159a 0x312419881750275 0x77c51f81bf043e) (w 0xa360ef813a843b 0x8c00c81070ce9 0xa340ba8a770cde 0x6fc62482a50552)) (q (w 0x874188839502b6 0x4ea00cc1df040a 0x64130869902f6 0x660ef8205147e) (w 0x30f427482350495 0x77c10280190dee 0x1fc42e987aa8033 0x5d60ff80188277))) (q (q (w 0x14a0dfc0470c2d 0x11c50641df943a 0x83e0bf820e840b 0x5de33e81770cf1) (w 0x5dc0c6817b0d3d 0x636191819882ef 0xfa10ec5a90069 0xfe0eb827d05ae)) (q (w 0x18120ebc26318a5 0x2334029423586a6 0xc3e0238706851b 0x14a1a9c5a900a5) (w 0x163402942898512 0x116e25180528877 0x14a231c5650b35 0x15942504471909a))))) (q (q (q (q (w 0x12562be80528923 0xa521b2c04706c9 0x11c24b42958aca 0x12862c58052892f) (w 0x16ea251c0470b71 0x11c2db44d3808e 0x139e02385ee89ab 0x16c2274c0470bd5)) (q (w 0x11c43a44eb8aca 0x14262b289708a0b 0x244a295c56514a9 0x11c51a453f808e) (w 0x15f60238c068ae3 0x202a2c2c0471819 0x159456c4587808e 0xa8e02382a28b17))) (q (q (w 0x2da20ac5650829 0x11c1a740b78aca 0x12ae2b284aa869f 0x14a2c6c56518bd) (w 0x15945ac459b9722 0x4fe2b2813e8b3b 0x29722d2c0470df9 0xbe402945a7808e)) (q (w 0x16a60238d4a85f3 0xf0a2d8c0470ff5 0x11c0bc43c3808e 0x16de2b28db482f3) (w 0x15da2dcc5650df5 0x11c06c45778aca 0x16ee0238bdc81b3 0xbaa2dec5651511)))) (q (q (q (w 0x11c69242eb808e 0x17ae2b28dc28b93 0xd222f7c047156d 0x11c55d4349808e) (w 0x140602385008be3 0x186a17bc56505ed 0x15940004601808e 0x185e2b28a708003)) (q (w 0x186e02385650e71 0xb3a30ec5651aad 0x10402942cf8aca 0x18262b286088083) (w 0xca1acc56506b1 0xd82019c0470aca 0x11c1ab4361808e 0x486090805286af))) (q (q (w 0xa6a081c0470205 0x11c028429b808e 0x1462b280b8808f 0x14a05cc5650d2d) (w 0xb743184053843a 0x20bc3b7421d9b96 0x24d4108837c8acb 0x84641d828f076a)) (q (w 0x5a403c8129030d 0x38c43dc461f82da 0x18ae1a386048c53 0x1262321c1ab121d) (w 0x193e09a85890266 0x232a2c4c5890931 0x16262c480f70c9e 0x1524461807d09b5)))))))) (q (q (q (q (q (q (w 0x207226dc64f0b12 0x1526001807d0402 0x2fe22c4c12b1181 0x6d42ff85fd0a4a) (w 0x195e66d879c8c9f 0x55a32cc1250609 0x14ec00940c38186 0x2d400946638c26)) (q (w 0x19f623786008ceb 0x1e9220bc11b082d 0x14cc3ab468999ca 0x64401246978eaa) (w 0x1a8e4108dfa8d43 0x2aa252cbbf0949 0x15c205bc437016e 0x1aae437874d039a))) (q (q (w 0x13a235cc46f1355 0x11dc19246c98a2a 0x99403b8248864b 0x302c3ad46d78386) (w 0x1a940c8874e8deb 0x1bf60c5874e8df7 0x1bfa383c1930e9d 0x1c7e4f28bc9017a)) (q (w 0x1c7c39ccce1177d 0x2f2238fc75114be 0x1c7c0b280e9028a 0x2efa0a2c75114be) (w 0x5960b3809b00aa 0x5140e684570de9 0x1d3c43789d31b96 0x1a0c617875114be)))) (q (q (q (w 0x1bec37e86c50e0e 0x299c44b86fe828b 0x5ac048806b00e2 0x1bd66018a668123) (w 0x78443940918122 0x2efc31181070bfa 0x1545338143028e 0x244050809b02ca)) (q (w 0x1ac03884a48123 0x35bc53140918122 0xac0178a6702aa 0x2460a28c2f0122) (w 0x2440a1c6fd0d89 0x1c1c34140918df6 0x1d32048c091028b 0x51e3ae886f040a))) (q (q (w 0x50c61786f502d5 0x1ac03886fe82ab 0x41c5df8c2e80e3 0x40435580aa82cb) (w 0x740b2800900d6 0x1ae0aa8111020e 0x2f40b2c071185d 0x1ae0a1815500d6)) (q (w 0x30bc59c860d0c09 0x7340a1809110de 0x30ba035c06b020a 0x552048c1430e72) (w 0x24408480bd02ca 0x22e2035c14300d6 0x50c617807114ce 0x5140aa806b0056))))) (q (q (q (q (w 0x9a424e406b8df6 0x2466e5883880e3 0x41639581390dc1 0xf7a0a1c5350065) (w 0x17cc609852f0792 0x1ec12483fb193a 0x5560e4851e828b 0x820b2c3ff0ac5)) (q (w 0x6620e6c55b0b8e 0x9ac2f9449d8226 0x87c2f98186894b 0x129625281868a3f) (w 0x16722b1c33d0b19 0x147a2e3c1b1066e 0x147e293858d067a 0x183620081931bf1))) (q (q (w 0xe6c1f184130f61 0x104e1be8929133a 0x18144ce853d0d21 0x104c0c9837d1252) (w 0x149c2fd84a10366 0x17141a3824d0a3e 0x229c30682bb04c6 0x6cc0d581b11b42)) (q (w 0x55429385ff08f6 0x104e0c3865d0a3e 0x147c209826b02a9 0x55610f81548827) (w 0x1d92209c51f0826 0x18aa28fc6c70316 0x149c25246238002 0x5962768164894b)))) (q (q (q (w 0x6cc0b28a5f18b9 0x113c01041658a4e 0x5942cb8c5d08f6 0x59620981b3094a) (w 0x6cc62e8b3114bd 0x12962b184138a4e 0xe7401a82dd06b9 0x160430282bb0bb2)) (q (w 0xd1c293833d0bf6 0x104c41f85c51692 0x17145a481bf0576 0xd1c20982bb107e) (w 0x15620dfc4a50392 0x326429e8929183a 0xa3424d8d7b0fb6 0x98c6d085c512a6))) (q (q (w 0xaec0df8137049a 0x5940d981ab0362 0xcf425281210826 0x137c26941bf8a4e) (w 0x6ac0fa8c0e851b 0x2d240c285c4867b 0x6163b58b6d066e 0x98c5dc833d1c25)) (q (w 0x188c0c2853d0b8a 0x820c2c5090576 0x2a7c0e6855f1546 0x6cc29e85c504c6) (w 0x85c36841cd8a4e 0x6fc15d81cd1c06 0x1cda0c2c623030a 0xa843ce41cd81e6)))))) (q (q (q (q (w 0x46e08d87aa8543 0x38cc45883490b89 0x86c0e685f30332 0x16342e3831b043e) (w 0x149c15d81850b3e 0x6161a381bf02ca 0x1b620e6c2dd09a9 0x18a4347411b8236)) (q (w 0x5940e683e70db2 0x157c2ad84df037e 0x7343dc41658a4e 0x149c2ad84df02ca) (w 0xf4a0b2c1850556 0x2aa42cd83cd0392 0x17ec20f847f030a 0x149c0b2821f0bfe))) (q (q (w 0x55454d4165837e 0xaac0c281650b02 0xd1c2664155830a 0x9c4596866082cb) (w 0x1ec40c5867f0da2 0x64421a86b2830b 0x6160c287b10cfe 0x125c1f385c30ac1)) (q (w 0x10e433181850f62 0x1d4a0dfc7d50042 0x184c1b282db0b46 0x20ec0df824d030a) (w 0x84a0c2c7d50cc6 0x1e8c42086d10676 0x115c22787b10a4a 0x325c2c881850d66)))) (q (q (q (w 0x10e40df826704c6 0x198c41d87bf0042 0x23c2b041858faa 0x2c40a7862f00ea) (w 0x2d5c24782af0a32 0x149c2fb83bd001a 0x109400480050a36 0xc42a680bd08f2)) (q (w 0x6fe52f8d7508f6 0x9ac1d488790019 0xeb42f985591662 0x109452f8d75037e) (w 0x2f423c865d0176 0x15c05141bf80ba 0x6fc52b421384d6 0x424078888a837f))) (q (w 0x13ca10dc14d00aa 0xabc0a780f11aee 0x9b4644833b018e 0x84c10d8b3d1abe) (w 0x10940bf805d0062 0x11ec0df837d0cba 0x10dca5708f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1007731),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677450286),(10,6899870500373311791134),(11,8892357563211104788655),(12,1116995523670524024),(13,569517707961641409315949715604),(15,596758131813975842204123791535),(16,139104932995288),(18,10200817688),(22,12282028065),(25,7718420542),(26,14362787926),(28,166075409194569127064610619286742699819025),(31,20273059675297900691747828174088970286),(32,9334894770645156020338),(35,1080990366084055102),(36,1085492868951908491),(40,950359589014364275),(41,14362230870),(46,10604445729),(49,963137300016918435932225585169),(51,6936818038314202529935),(53,12214255649),(54,1080966727188471920),(56,9187564030580252598417),(58,74962293200720958181900456),(69,72846525437937515333279914),(70,8188157999),(72,102266796097590),(74,111611974221965),(75,63173310847859545213141137),(76,8188125231),(78,8188182575),(79,1035928528602734689),(83,68915745429563624255717533),(84,282270278373146871828672757766),(85,1761394),(90,63),(91,8154433776309922652310),(92,71031845175188647159521395),(93,15369224225),(95,4612235507614672707613),(96,64383048328715367900954771),(97,66497856869814173953056908),(101,1080981568514555993),(105,1062978718434410635),(107,117570471175457090184601610),(108,9150620989089882620001),(111,544969642524016657),(121,1116994974383554617),(124,76473450479714248048705568),(126,126458199761035),(129,544988884380098577),(130,100059182383134),(138,128654806835287),(139,837756402578743323),(141,1116978477548396571),(142,117570471193471488694116358),(144,1139527816330846322),(155,9335137998015148032176),(156,100067303481398),(157,138555109105784),(158,15704932475),(159,626472622134709627167352127603),(160,37783396492986988374745143),(161,63229502742590),(162,623994626214359418353954947217),(163,138550679814198),(164,8117409652433872838689),(169,1040431573171953687),(170,139104395567159),(172,30239925461017),(174,279240771163602966),(175,17594266632206),(176,279240771163570190),(177,6936818031167041331340),(178,66524480462880),(184,86871888756769),(185,14362001441),(186,1117021912754937976),(187,86871620321313),(188,33249039117628000964960281),(190,1058472370631991435),(194,9335174026262544769126),(195,10470162465),(198,563013179299782682),(199,9150422813660022513722),(202,262473513392659557448776220682),(203,127005405601927),(204,517946946456313882),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194620672491619),(223,9335137990313868681249),(226,56221839838157080735432850),(227,824254950284402785),(228,1892466),(230,66528238960695),(231,1139543212648169648),(232,1035927981128999046),(233,131948845203503),(235,1085496714558021798),(236,1058448728514699406),(237,86869606776862),(239,842266599142613106),(245,1062978719843836079),(247,136905037275306),(248,770202957992124550),(249,16175161549),(251,71032878224385271357874344),(258,68726859456574),(259,8634112172070593200299),(260,1053937981860438154),(261,1053944578930204810),(262,12549873719),(263,54408192818277211983061025),(264,594280740430493567530088857711),(265,8892267487368790024328),(267,517946396431851546),(269,5132046385739734322361326148788255),(270,102266796204089),(272,6936818032266620067982),(273,117660295028871),(274,8634112154477668941983),(275,1080992565912526906),(282,67077591719983),(283,1053968764896665639),(284,846779546430816403),(285,117269494288334069109948482),(288,1085463728604979342),(295,14315123789751940145186),(300,123314123386405015691821122),(302,1085494518957334697),(312,11745353875),(313,1058446529491361943),(314,56523849896099208473297038),(319,8892267492317867663502),(320,127005807804470),(321,114362498277521),(322,139102986346675),(324,102816485367922),(325,13959880839),(326,128101225529400),(327,1058470170803470504),(328,71031291772857638706069642),(329,9187577554574280925337),(330,819754100241612915),(331,1499259),(332,963870386419859479),(333,9150621006128822747168),(335,2312442301262406305528384630046738),(336,85768349900827),(337,2515318406800537372743199611224130),(341,2039922),(342,1080992564033568798),(343,972877035583225992),(345,128650310377568),(355,1085494517279613087),(356,138549069201438),(357,8855256894083166822423),(358,1080966172666748955),(359,9334894774494520754291),(360,4612231017210325950514),(367,4464575970687882436630),(369,563016478035976224),(370,9150481360456386273302),(372,1053944579668435079),(373,30239791243289),(374,76166901946219207275765785),(375,1139535512979595432),(378,138550948356192),(379,71031291804385585078034547),(380,1080950779638833182),(383,549472143847866410),(384,1139543210634739888),(385,14362820694),(386,549471593488007194),(391,7718420539),(402,4612231017210728374301),(403,102264782405665),(404,1121528812326477993),(405,9298194941127722131495),(414,8486344547104082747565),(416,76473450479738993235148974),(420,9150404794860983148576),(421,76473708761179824573751496),(422,9335174030106943537182),(423,60479246917679),(424,409860003831472142),(425,1499250),(426,247715573772009494),(427,1135033558256541743),(428,76166828159222019569041434),(430,544999333096513592),(431,819738701105192983),(432,12483149920),(433,129208119844999),(434,34088618950688),(436,37783433413509930180894779),(439,14499591248083033849922),(443,9187564045425471832269),(448,770182610516664370),(449,8892380109248801398926),(452,508963939007725615),(458,806240551976616082),(460,78617229123610),(461,132506990485703),(462,15704481888),(464,569517102945257196904988704902),(465,8188207151),(467,1135024762164027481),(469,1085496717980688557),(470,1085497268072161425),(471,508960090381090833),(473,1058442131310518414),(476,6899798440030495686742),(479,4243188036150737166358),(480,309521584070648515997811310680),(481,170161456540441796331366764112777616883778),(482,436899196600541213),(485,1121499673859096746),(488,1040427732599685255),(489,9150670557827942711496),(490,1139540462124204220),(492,70730646913596251310211206),(506,129205905252491),(510,8892253978219175354504),(512,12483256416),(513,819742001720664094),(516,128653464657950),(517,6899798441129268748321),(518,74962256289177170499461153),(519,111611974123661),(522,9150688572223633391731),(523,549489186278031389),(524,138548666654744),(525,4026925088),(526,544997684231733304),(530,1085492868750647441),(532,69521130730605173451858054),(533,48384350765126),(534,48384350765078),(535,48384350666774),(536,67077390786622),(537,124807925784691),(538,10671562887),(541,139104664068210),(542,76473450479732946726412459),(544,7896044216647773003834),(549,138553901146214),(551,1121521666105114777),(552,1026940026482163865),(554,131951999451169),(556,129758144094347),(557,129208120270962),(559,549489738181656650),(560,1121523865061097589),(561,1117027411990839411),(562,549489187821797402),(568,842271545871089778),(569,123315045737123898500644930),(574,16913244361),(576,837756400364691489),(577,436896998114123801),(578,129207985717422),(579,517964540790104138),(580,517963990832963654),(581,69519064361974502238052384),(583,139104395927753),(584,15705333875),(585,3758489632),(586,15235178610),(587,53332220182560),(588,788217355763269766),(590,698121168188039223),(591,9187564041576107311280),(592,139104664330354),(593,66528238829624),(595,1859799),(596,4464634536726706446361),(597,9335169523209788039283),(598,8375339773454902059063),(599,1049465718582927530),(600,963870381855465495),(607,1053968771004096598),(609,716158662482223246),(611,36876406899304394714972192),(612,463924642386993199),(613,67078330368062),(614,544969643799273504),(615,1049453075944235176),(617,66527433523256),(618,66528238960696),(620,5111761502976456159723668949491854),(621,118210050777247),(625,2454431560583041301546289728946210),(626,1053969871657287846),(627,563017030879117372),(628,563017031416119356),(629,1117019165787865203),(631,34088887386144),(632,1035930730847658123),(634,549505682576826430),(635,1117020816129196200),(636,1117024664621220008),(639,788217356300263559),(640,8670811983985236181024),(641,86871888371745),(642,32989308649504),(644,15436898419),(647,8188182587),(648,1116992773749678110),(651,4612235521361185693788),(655,102265050841121),(656,1117024661197946937),(657,74962256289190369874346014),(660,111611101716619),(661,9335169523761758765171),(662,8375664084311025746090),(663,1135037413930401964),(664,563017031214751806),(671,544999332425162777),(673,56220658985295144712355872),(674,34760712756848120325087279),(675,7932928700348475007112),(676,8671005642625087955083),(677,1058442130840871051),(678,68916704736806203980669064),(679,7674750842310646415500),(680,819738701508083743),(686,68727060914238),(690,1080966175620202557),(691,74960116142580705794457630),(692,7342623892687260213382),(693,16912441440),(694,391843406298734606),(696,63229301317694),(698,544969643799085081),(699,837756400364838942),(700,1139543212648267893),(701,1058472370632261837),(702,436899747497377824),(703,1085494515534741673),(706,436899747497443360),(707,30239791251481),(708,788217356501565579),(709,6899902034917157068915),(710,9335169526508390031475),(711,69519950035413760782483590),(715,10201727009),(716,138548934877277),(718,9335169523759611019379),(722,63229100089403),(723,7382720571),(724,9150404802557564420126),(728,30789479956497),(729,138550948626493),(730,770176012641493006),(731,138550948356211),(732,626472622171607639805522198643),(733,6899870506964811710496),(734,6936818044912748806259),(736,83568923975735),(738,12215238702),(740,30789479899153),(741,70730683680983608022089863),(744,837769589873172507),(747,9335174030111171969228),(748,1761403),(751,1053944579600900150),(755,37783470306985980622995488),(756,4612235521360850067548),(757,12483256435),(758,8892389116447317942431),(759,32439351377949),(760,436896997979717657),(761,132506990280849),(762,9335137998013403193519),(768,544988887400505376),(769,8486322015906839584791),(770,8188182590),(771,118205889552480),(772,837769594504372278),(774,102264246067233),(775,8892375604000712237256),(776,72846488431799445792161824),(778,118208171548817),(779,6899902032168378056819),(780,96768768680071),(781,128650578870334),(782,15704481907),(783,87421241942049),(784,15369453691),(786,102264782938145),(787,2039931),(788,136347495669789),(790,14351864145614343323654),(791,1035945575596540038),(792,12483256440),(793,14315123789751604543522),(794,4501523500931586908202),(795,15089887040847405711394),(796,9335137998015349252265),(797,14462751817976563679278),(798,963869287847886934),(799,3187043),(800,1139513522210095258),(801,9298244509315087335593),(802,139102986379445),(803,136349106503713),(804,131953543487632),(805,6899793937529641377825),(806,80273610948675),(807,9335137989766931775669),(808,128655411290235),(809,7674638264415126954119),(810,14942313105852063088706),(811,136345482371159),(812,4501415413990170116127),(813,131953073455153),(814,10604380193),(815,711649014735487006),(816,1035908187906162790),(817,11677851755),(818,752164363649351735),(819,1139543212648112304),(820,8892267487368790024334),(821,1080944184179867760),(822,5756041752418271895585),(823,1116972981198831736),(824,129207784300683),(825,1053922586415644778),(826,1425454),(827,391843406298734618),(829,132502896590993),(830,4464548965035184226333),(831,1035914782559707169),(832,62126165450784),(836,131957099716698),(839,53332488618016),(843,1080992565644091446),(846,10470228001),(848,10201341985),(849,7932816110357320966240),(853,119309226369078),(860,436899197539844125),(864,414381198463688735),(865,6715326464353798193178),(868,1067421839351775292),(875,1040427732532715665),(878,1085463728135282833),(879,1053968767246000158),(895,819735405792378934),(897,132506922918027),(898,563003285842886688),(900,563016481593065531),(902,131951059410991),(903,1058448728514551943),(904,125903880405126),(906,309521584070639497802768932919),(908,76473450479735695975235728),(910,941318849084186656),(912,680106769611423799),(914,1026919683100868776),(916,1135006073687965820),(918,4464621029226963460151),(920,36876480659258542838472735),(921,544988887064903712),(922,1035911485366591512),(923,34088887451680),(925,9298240006267967348906),(926,10671538321),(927,87421510402193),(929,4243016880121228550169),(930,76473450479738993033724076),(933,9150553421901131235448),(944,963872582959571002),(950,9150301219222755262584),(961,1139543212648169641),(964,1035911484024758359),(966,53330072436767),(967,16711598166),(1001,96217939001483),(1017,9298240006267967332527),(1018,125359158403281),(1019,13557637262),(1020,131956831797359),(1023,1117019161626460249),(1024,15704973435),(1025,409860003831472150),(1027,129206374768782),(1028,837722313356206107),(1030,121502545149984),(1031,17594266599438),(1034,66524144877606),(1035,623996742093032377854448730280),(1036,1026940026280878283),(1038,8486322025257252274310),(1039,125358554357905),(1040,118208171483271),(1041,1058448728514674830),(1043,968370137823649937),(1045,1080949679992873053),(1046,3579078225698459410463),(1048,6862891391048831197206),(1050,114362766712991),(1051,15704998011),(1052,999534),(1053,131957100691567),(1054,132505581207753),(1055,9335169526511208620205),(1056,53332421574685),(1060,9298240006262598221958),(1061,896295497529737232),(1063,114905475416096),(1064,70728027219216661935603818),(1066,842270998598623371),(1067,4612235521360111566877),(1070,1139543212648366288),(1071,1139543212648317130),(1073,118208171548814),(1074,118208171557017),(1076,11745353882),(1077,963850593868234838),(1078,623991297536010052495511093277),(1083,4243142982560129671199),(1084,139104060121269),(1085,16912957563),(1089,80273610948698),(1091,1026942225639669902),(1092,1134987379708313724),(1093,80273610948704),(1094,6862904954082770862138),(1095,563003283695075360),(1096,71031291808897980798419078),(1101,87421510361227),(1103,132504641192071),(1105,16980418780),(1106,7896026205551691227270),(1108,1117010367546597430),(1109,136351656443961),(1110,10671595659),(1111,12550660235),(1112,96768768688287),(1114,563016481593065532),(1116,87421510426771),(1117,102815008759955),(1119,1058448728581857446),(1122,80274080784430),(1123,544999334170386520),(1125,96217939001494),(1127,4612235524110098858013),(1128,118211460276366),(1129,70125667467947568205463687),(1130,1080992564033478686),(1131,1040432130981970062),(1136,8855279415932480438384),(1139,1053941280395296874),(1142,4058499894839288782862),(1146,132505715417264),(1147,131957100232815),(1148,544965794837291033),(1150,128650310320175),(1151,128654538301536),(1152,16912711773),(1156,127007552815239),(1158,846779546028318867),(1163,1053951176201199754),(1164,128656149168266),(1166,626470506366937860168507170961),(1167,102265051635847),(1170,1139544862318485724),(1172,132506453704913),(1173,1117021357562339383),(1176,65289669010057027776749704),(1178,1080980472493310064),(1179,7651246166),(1182,752161617823416390),(1184,4243142982560129671193),(1186,9298275992726473170974),(1188,8053899350),(1189,16710942806),(1191,7651115062),(1193,1139543212648317098),(1196,4464503913093844484121),(1197,4464630027627574779929),(1198,53199193063047703353057306),(1205,136349642858551),(1206,2040035),(1207,517946396499173414),(1210,10671538311),(1211,96216797241383),(1213,1058448728581857422),(1214,4501523521823851372599),(1216,563003285842771994),(1217,6457076578413041164321),(1218,463901001410535438),(1221,68916704763853643288092819),(1222,517946396499173398),(1224,103915594293390),(1225,96218677321870),(1226,563010433071145022),(1227,8633913992245169840270),(1228,1139544862318485692),(1229,436897548205604886),(1234,118210050646163),(1235,914299450007707730),(1237,53332488683552),(1238,67623992098848),(1239,138550679920694),(1240,109412078436487),(1241,1035945575999684808),(1242,131953878589552),(1243,131957099815024),(1244,3210012709596625584153),(1246,562982392370028570),(1247,8634112134683976319087),(1248,4501523518525920698394),(1249,3357699264821437128733),(1250,544969643799281696),(1254,4462635249165255837419295248351370),(1255,134702725243050),(1256,265729972281516054),(1257,139100771573917),(1259,13959913611),(1260,87421510402183),(1262,139103993348301),(1263,114362498146449),(1264,626470506330026353220102545490),(1265,436896997308817433),(1266,716158662482206859),(1268,1134993974026280990),(1272,414381199000559647),(1273,128653464518689),(1274,1040428282691068039),(1275,127005338452103),(1276,128652524994593),(1278,4501442453732627988506),(1279,544997684231815238),(1280,86867928891425),(1281,4612235510914348630090),(1283,562999985160208413),(1285,4501442453182267760666),(1288,1135009371282956318),(1290,128653061865505),(1291,391843957598208031),(1292,57128644878783260614418486),(1295,544988885387018265),(1298,64684246675877797279555598),(1300,128655075270710),(1301,132506923581645),(1303,436899197137412125),(1307,563017031415988284),(1308,7969817698090674757768),(1309,1139544860908806301),(1310,9335137998015148269772),(1312,1103448986633388114),(1314,10603937825),(1320,1139540460647653546),(1321,1139543212648267957),(1323,10604478497),(1327,1139536064882999453),(1328,16913350779),(1329,819754099772031030),(1337,1139543212648243401),(1341,4612231017210728382493),(1343,68725987016733),(1346,1139544860908806325),(1352,797232803033186448),(1354,1026919682631098536),(1356,9335047913376606298299),(1358,10671571089),(1363,109413622153383),(1364,14832705692),(1365,3357699267022003896351),(1366,136351656902713),(1367,1058448728716075162),(1369,4612231007314720849945),(1370,1135043453593067613),(1372,1121528814205870288),(1382,102816485294234),(1384,1058449279075868826),(1385,114362498277535),(1386,9335137998015013806255),(1392,96768768655505),(1393,80274080784414),(1396,1040428282691272873),(1397,103366643761299),(1399,3579078211952684802062),(1400,118211459817607),(1405,83569326628919),(1411,788210208669253766),(1415,71032878246906568029356166),(1418,9298280541963685331113),(1420,963870386017198219),(1421,1035927976296177703),(1422,98414411309094),(1423,72846267097936696846835846),(1424,716156463526002778),(1426,127007552954503),(1428,10671571079),(1430,96217939026059),(1432,136905372827849),(1433,129207784546474),(1438,7674638245172531699743),(1440,8412526042313250930856),(1441,837768498281513018),(1442,98967590600794),(1443,96217938993287),(1444,128658296397871),(1445,85768417263649),(1446,846779546095444138),(1450,810742502202261534),(1451,9187397382547679944840),(1455,9298244509318241452204),(1456,842260551761551502),(1458,102816753819818),(1459,101716571013289),(1462,1139539913509134509),(1463,1139539913509036205),(1465,842269349196808334),(1466,8855473063568490938479),(1468,716157561896435770),(1470,102265051127866),(1471,1139543212648366256),(1472,118208171581587),(1474,6899875013319594303622),(1475,1085463728806281351),(1476,968376734893449369),(1477,9150666052577034363022),(1482,109407246106646),(1484,1022419930287661190),(1491,91819892392071),(1494,792729753027223687),(1497,8892141388779454971934),(1500,1085496717980590253),(1504,138549069307934),(1505,8633913992795529773222),(1507,8892141388778314014750),(1508,7969898747490334834833),(1512,1139547610761617589),(1515,1117024664621293736),(1516,136353804386393),(1517,842269349062525062),(1521,4058499894839288782865),(1522,127004197142558),(1523,128104850071694),(1524,128656350494858),(1525,563017031751680062),(1526,8855473083357954695207),(1531,7969822201690302128264),(1533,544965794635972625),(1535,68723436552224),(1536,517963990832963606),(1537,87421443252359),(1538,4501419935184466886730),(1540,544988887132012576),(1546,132506654679185),(1547,131951865233441),(1551,16175112368),(1552,9150665977250756026400),(1553,100615985537171),(1554,70730646913609444308893830),(1557,136350046027809),(1558,62869382044766838754787354),(1561,132504641331335),(1564,74959156740737793943404575),(1565,4501523517975896342554),(1567,128653062004760),(1568,128655343706227),(1571,8412526041763293757582),(1572,1116991675178483832),(1573,76473708761182573486997692),(1574,1058472370631721099),(1578,414381198463688730),(1580,103366643605651),(1581,391843957598109727),(1584,86871888846983),(1585,124806650757288),(1587,1026919682631073959),(1591,7490224873471770607772),(1594,25840603807761),(1598,14361845782),(1600,96768768655495),(1604,98967590600800),(1605,810742502202146832),(1611,1035926881885814886),(1612,9150620988537844391975),(1614,132506721845393),(1618,36573806464468972835561497),(1620,968367938397724810),(1622,131957099716704),(1623,109407313256470),(1625,1294399),(1628,1085463728873529489),(1631,644064778452729887),(1633,96218677321867),(1634,8892389092256384262289),(1635,8597218666330316988586),(1638,102815008792721),(1640,68915671611059932532818076),(1641,87421711753363),(1642,127007552839815),(1643,96217939001489),(1644,76169041809058652980764698),(1647,100617126535303),(1648,87421711687819),(1651,97315168149536),(1652,71032730677460326759514268),(1653,68723436617760),(1659,136905372278929),(1661,842269349196734606),(1667,716158662683549838),(1669,563016477834666016),(1674,626466574443091730571835089033),(1675,76473450448206100000374941),(1679,544983387359035423),(1681,9335119941277587988510),(1685,508940846511816736),(1686,53330273763357),(1688,544997681010171936),(1691,1116992772810154000),(1697,1134986277444886544),(1703,86869069840414),(1704,9297870614329553059870),(1705,102265185591326),(1706,936835043887767688),(1708,4612231007314721300512),(1713,102265185853575),(1714,1085462628489371790),(1719,9335043392731394293913),(1720,544988884917157919),(1723,842259452384034912),(1725,66524144861216),(1727,69519064343934264601337886),(1728,85771571437601),(1731,544992736026746935),(1732,138554572234864),(1735,9150404814659709632569),(1737,4243192539750297198647),(1738,4624936612328326437093035213947016),(1739,9298244509318241558704),(1740,1135035756072149085),(1742,3579078225698190778397),(1747,138554170097787),(1748,1053944577990287390),(1749,136355146326136),(1750,128658296496230),(1751,66498631664601462463430801),(1755,138548129783824),(1757,15368953979),(1759,1080947480969617441),(1762,86871619936289),(1765,102266796204086),(1766,5829828728713110102049),(1767,9298275991627162722397),(1770,131953677680751),(1771,1135009369000501275),(1777,9297969755651815989363),(1781,87421711728779),(1782,544999333096521784),(1790,12282224775),(1791,1053934131556204679),(1797,4464630033127280664598),(1799,1135035764393869423),(1800,9335137963375833579550),(1801,1053968769125048378),(1802,1053968767111782428),(1803,128658296397914),(1806,8707921663066107158703),(1807,914293952449568855),(1809,126456320450662),(1810,1080990366889271354),(1811,131956831281248),(1812,9150548929847785488473),(1814,1117024663345430617),(1815,1117010367815032890),(1819,1117024664419237999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e4080855311a5 0x322451c82af17ee 0xc410981bf04da 0x74445410194ae) (w 0x2840a680550212 0xc410d8101167a 0x1974212817f00ba 0x11e423d81bf06fa)) (q (w 0x23fc04e410194ae 0xe7447a82690026 0xdf40bf810114e6 0x11ec23c8cb30cba) (w 0x198c04e410194ae 0x197465982690026 0x23d453986f10812 0x295c23c847b06fa))) (q (q (w 0x2b8c050414d8202 0x4f469186048427 0xac415288791332 0x2f1c009833b17ee) (w 0xc40a6821304d2 0x32cc32e805d084a 0x11ec080837d037e 0x40605d8a5708f2)) (q (w 0x1b420a6c3630931 0x311a0dfc7b10316 0x260c445421397ce 0x14fa03ec07d0106) (w 0x2f64600421b8b06 0xa9609a858a84d7 0xac600781931115 0xea63b78a2f0da9)))) (q (q (q (w 0x16c2041c08307a1 0x2ad43dc43cd85b6 0x104e2d685c487a3 0x4cc57582430441) (w 0x90e29986048443 0xdd411e8c1f126a 0xc6211ec37b06f2 0x3124473823d163a)) (q (w 0x4cc110833318ce 0xd1c152861d0336 0x2b3463342218372 0x7ac0cd84b70266) (w 0x72c26b822103fe 0x4e42cf82a50386 0x22441142218b5a 0x7945eb423d8442))) (q (q (w 0x2c941c884dd0aae 0x334172891683cb 0xb965b0813302de 0x92c12481e517b6) (w 0x88411e84910112 0x16b401a82a50b3e 0x22417242218826 0x72c0f2423d854a)) (q (w 0x124411e8499032e 0x65e2d682a50b3e 0x15a426b85ed0fe5 0x2240ff88230106) (w 0x16b401a81970b5a 0x79633a81978442 0x1bb211ec5710f41 0x36ec30242a590d2))))) (q (q (q (q (w 0x180431e42e58e52 0x1efc2cf85ab0f9e 0x6cc0d781b50a72 0xa9424244138f5e) (w 0xa3c1d88c55024a 0x119c0d784b3036a 0xa3e3d087691146 0x198c20988690175)) (q (w 0x188414787c30c0a 0x6cc0da833f0296 0x119c25b84b90bf6 0x12e42fd8a991146) (w 0xde41bd88a3096e 0x7ac44787688297 0x1f0c60f8013049a 0x12cc29c82110a7a))) (q (q (w 0x1ebc25b837b06ea 0x6cc64b814b0e52 0x1814147c1b5035e 0x167c0a582ab1bc6) (w 0xa960da81af0366 0x2ac71487050f41 0x6bc0a58729047a 0x1ebc15281b50366)) (q (w 0xf0423687a0847b 0x8440e485ab1c52 0xdec1ba84b30f8e 0x6cc0d787290f5e) (w 0x302219fc7cf036a 0x6bc0d981b51c52 0x12d419f855907ce 0xde63d787cf096e)))) (q (q (q (w 0xde2147c28f0479 0xa9411e828f0b56 0x341c388423d8296 0x322c0498c0319c2) (w 0x6440c986cf0d62 0x156460f80bb14fe 0x12dc25a833f1c52 0x6bc0a587290f5e)) (q (w 0x24e11e81b50366 0x15640c983fb1915 0xdd425981b50422 0x12d41bd81b3035e) (w 0x2ee11e87af096e 0x2ec2cf85ab0125 0x6d40a582e48127 0x2d404981b3035e))) (q (q (w 0x2ee174809e8127 0x52e16e843f098d 0x1bba0d7cdcd1115 0x6d614b81b38132) (w 0xf7a108c2971071 0x198211ec06f103e 0xa3e29e8b490776 0x1daa152c2b30f61)) (q (w 0x8f2159c7a31006 0x196c277423d8126 0xcfe1d387f085cb 0xdd63d385350f45) (w 0x1f6c3d88d590fb9 0x350c34743798f46 0xef41f2437b8d1a 0xf7e717842c874f)))))) (q (q (q (q (q (w 0xedc021854f06f9 0x24c40f806f047a 0x8f623685e880df 0x20621bec09306f9) (w 0x24c22843b78126 0x10b6049898a8827 0x2a006c0930019 0x24c003400b8126)) (q (w 0x11460498a3c800f 0x113a22bc0930fe9 0x24c52f444f8126 0x11ee049872488f3) (w 0x2d0223fc0931251 0x24c48e44858126 0x12ce0498a94894b 0x10921a5c0930695))) (q (q (w 0x24c6ca44258126 0x12de0498c46896b 0x29a25cc09319a1 0x24c44340a78126) (w 0x13ce049881e89df 0x319a28cc0930bad 0x24c24f45278126 0x14fe0498d16893f)) (q (w 0x5a2a9c0930c1d 0x24c1bb40178126 0x1d6049807486ef 0x12209bc093026d) (w 0x24c68a40498126 0x1536049854c8aaf 0x205a049c0930425 0x14f46a742138c86)))) (q (q (q (w 0x158e00a865c8ab3 0x31f22b4c5dd0ef1 0x16463bb858b81c2 0x166e1b5836d12f9) (w 0xd922c8c5910dc9 0x11b44f845c5845e 0x175e19184cc8b8f 0x1334126831b026d)) (q (w 0x7321b2c2dd06ca 0x199c26f84790af2 0x25f20e6c51b0ab6 0x13361b5836d0002) (w 0xd9c215843f0ef5 0x1ddc2cf878506d6 0x266c3bd455b8b56 0x33421a86a90886))) (q (q (w 0xd9c138816d0c9a 0x152415587850112 0x1b92221c55b0576 0x2ac3bb84430b16) (w 0x208a2bcc4cd0887 0x162e0448ad3154e 0x1b920bdc17b0b75 0x1a1c133817b0b16)) (q (w 0x7ac045856104d2 0x7fc2ad84430a12 0x5ee15d85790ebe 0x7a2bcc4cd0ebd) (w 0x7e28481eb0aaa 0xaec221817b0af2 0x1324397417b8ab6 0x1df41b6836702f6))))) (q (q (q (q (w 0xd9c264417b8ab6 0x7ae2ad877d06da 0x15b400f80ab0eed 0x1ec2b086e50cba) (w 0x25ec66388b100be 0x7e0ff855b0576 0x1642221c55503dd 0x110c15d85a10b16)) (q (w 0x7c13382dd0f0a 0x5ec0f5872f03fe 0x1d7c2cd82aa803f 0x1e1200fc01f0c4e) (w 0xd1c0bd801f05ba 0xd1c2b48430803f 0x7c3bf855b0efa 0x1e0429b8234803f))) (q (q (w 0x5ee3978001003e 0xd9c4ff41eb8556 0x8d600f878106da 0x1e1411a81c90ef9) (w 0x20e20bdc17b03d6 0x1e043be81eb8a6a 0x24f44114235803e 0x1d7c11a85dd0efe)) (q (w 0xdb41b387790b4e 0x7c3c0877d0a6a 0x2ac2c8817b0112 0x7c0a18780846b) (w 0x50e3be8235016a 0x50c11482210b21 0x16ac0bd82bb059e 0x7fc2e787870286)))) (q (q (q (w 0x5ec2ed875f0c3a 0x1d7a110c1430392 0x50a106c345041a 0x164211ac4cd0392) (w 0x9e455781330b56 0xdb40a181c90ae6 0x1814299877f06d6 0x7c3c0820d0442)) (q (w 0xd160bd82350ebe 0x330c41182ef09b1 0x215422c86710776 0xc441a2864d0102) (w 0x7244fb857304f2 0x1dfc11a875f03fe 0xdac1b686050a66 0x50c106801f0f02))) (q (q (w 0x10aa00fc22102f6 0x1e12040c36b06ce 0x1d24040843f0b46 0x16bc3bb4081803e) (w 0x1dec00f87490102 0xe1c1da837c803f 0x50e19882388103 0x3de07d80f71111)) (q (w 0x7645b98acd096d 0x101c060417b83fe 0x8361fd8af08183 0x1d3a0d5c1ab03ed) (w 0x64c6bd41f78e0a 0x8863f487570d2a 0xf042d5843f0069 0x1e944ca85411076))))))) (q (q (q (q (q (q (w 0x160c05a8a610a2e 0x8d42ae8d98846b 0x90c3f14235816a 0x8d605a8a61046a) (w 0x8d453082430fc9 0x175c3b74235816a 0x8e63f587570fd2 0x90e11487f90139)) (q (w 0x1d5a023c229008d 0x18142e2816102a6 0x3002023c0470a42 0x2d4102416181c2) (w 0xbbe05a8032840b 0x19dc02f811302f5 0x2d416043458ada 0xcd40fd85bc8583))) (q (q (w 0xd1e71689aa83f7 0x20e21b3c2db0e85 0x232c172436b9076 0xdb60e487f885cb) (w 0x1ed21c3c4050751 0xf0645c81291056 0x1b540c4873d0d29 0x1fe41a741898f6a)) (q (w 0x2d443180890026 0x14470876f0f4e 0xd3e3ca88b90b56 0xe1c3da82ab068d) (w 0x1e9c0c4834f084e 0x4a400288e101c6 0x6263da83c11172 0x17221a3c5f10d6d)))) (q (q (q (w 0x9c41b6434f85b6 0x308c241875686db 0x1e5420281890d6e 0xe1e3da87a706da) (w 0xea406681330e7d 0x6243da80cb077e 0x1e9c1b68795080a 0x1b46ea43c1870e)) (q (w 0x159405a82e480db 0x1a540c080f500da 0xf0436a81890d6e 0xb6c2f7406d870e) (w 0x1d5c0c0c6950302 0x2d41a7801285cb 0x7940fa82748027 0x224059829107b2))) (q (q (w 0x1dbc00982291196 0x14036875705ca 0x1b540c486b70012 0xdb41c383c10d2a) (w 0x16b4044862e8027 0x1d5c23283b11baa 0x44c470876f0302 0xe1c36a83c10026)) (q (w 0x1e9c0028795080a 0xdb430581890d6e 0x9c42d587f88027 0x178430280138026) (w 0x3292036c0b50f4e 0x15d43f44181816a 0xc6c0c486b70556 0x1b43b781330626))))) (q (q (q (q (w 0x2d40098033016a 0xa466c4860484eb 0x1413a803308e1 0x1b43b780130012) (w 0x62435b8183016a 0x274c14840098daa 0x4c036876f0012 0x26343b74009816a)) (q (w 0x1b605a815c8067 0xb0a0aec0b50465 0x2d439b4183816a 0x9d605a82be8467) (w 0x26e2148c0b50589 0x2d44e242bf816a 0xb1605a8bea8587 0x1952172c0b50c21))) (q (q (w 0x7c1b7434f803e 0xdbe00f862c86db 0x287a1c3c0b50ae1 0x2d417143c1816a) (w 0xa8e00f82a285c7 0x25621ecc01f09c5 0x7c2394407816a 0x35e00f80d68857)) (q (w 0xf0a08ec01f0239 0x7c05443c3803e 0x5e605a81788153 0x13d2218c0b515dd) (w 0x2d46954443816a 0x119605a84c688b3 0x16ea239c0b50995 0x2d416f4483816a)))) (q (q (q (w 0x131e05a883085bf 0x157206fc0b501bd 0x7c12c44c9816a 0x132e05a850084b3) (w 0x186a266c0b50a61 0x2d42ba44d9816a 0x13d605a85e689c7 0x8ea031c01f00c5)) (q (w 0x2d40a5401f803e 0x8ee05a83648297 0x171211cc0b50471 0x2d40234365816a) (w 0x5fc5c486f2808f 0x2d63da8c171b7e 0x192a08bc15b022d 0x14e441c440b8816))) (q (q (w 0x7ee0d881fa8a03 0x20e20cbc4db032d 0x19dc34b45179692 0x38434b45319072) (w 0x342c3f1455b91aa 0x15a65a484d88abb 0x20e22b8cc411071 0xa342b045738c4e)) (q (w 0x1be40bf87ba851b 0x15e6089815e8aeb 0x9022c5c24d0925 0x78425b459180e6) (w 0x20e22cdc249038a 0x2d1c33545bb8bd6 0xc0c35b88650256 0x1bcc05280db019e)))))) (q (q (q (q (q (w 0xc7431980d706de 0x1c6c3e2876f0aca 0x2f4015866a814b 0xca067c10b021e) (w 0xc0a06dc2db01a2 0xf40ca410b8b56 0xb340cc876e807b 0x1840678694832b)) (q (w 0x33406b8453006e 0x57c33b806d0606 0xb6429086330e36 0xaec38d87c505aa) (w 0xc7406d86b7059a 0x1dbc0ca8565063e 0x33e5d38498806f 0x22b421a82710931))) (q (q (w 0x3c071861e81b7 0x61c32e88ad086a 0x126c6c9845a801f 0x6440078024832b) (w 0x10d4335400f8326 0x19d429b800919c2 0x14a405c42cd81b6 0x12dc0d4854b0402)) (q (w 0xecc36b8b470392 0x305c29b867504e2 0x1e40c88025059a 0x182c61d42cd801e) (w 0x38c39f81130392 0x943818b4b0cda 0xf841d88b250322 0x277c1c6817300f2)))) (q (q (q (w 0xdbe00782cd07f6 0x167c71484890391 0x341c0d48883034a 0xe340b9836f1aca) (w 0xfec59289df06fe 0x3c03c82cd0e06 0x3732166c191004a 0xdbe38183fb19aa)) (q (w 0x2e2a1bfc17f0de5 0x5cc25684dd0b3e 0xfe40148a0101e2 0xe4401581cb00d6) (w 0x644012802d19aa 0x19d400a86e317ca 0xb34007837f0a6e 0x1ac0ca85128053))) (q (q (w 0xe3446b8a0102e6 0x197c1fa82010776 0x19d400a86e30052 0xb341b7837f0a6e) (w 0x14dc462817f001e 0xb34007836f06fe 0xa60bf86e2802b 0x36ba0a6c2710299)) (q (w 0xdbe281820f0676 0x446178844f0221 0x282178c07b0cb9 0x371432e802f07f6) (w 0x382a178c2f104ce 0x25dc182438d81c2 0x9f447c43b3902a 0xb0e19182c28777))))) (q (q (q (q (w 0x1dcc0c784a90d4d 0x11b4529877487eb 0x11e4327448988ce 0x99432e44a98676) (w 0x3c401582ae895b 0x14a645a8c2a8a43 0x1a8a2b2c4191071 0x226c44545c59702)) (q (w 0x208417d89a516f2 0x175e09e88388b93 0xbba2eecb1b0305 0x64c3d845e78a6e) (w 0x3ec4ba45e98d22 0x1c1c5893081f7 0x1e02c805706fa 0x16840f085af05e5))) (q (q (w 0xac290810f0146 0x17407d865d01e2 0x3ec02e438b81f6 0x42406480068bd7) (w 0x19740158521021e 0x3ec1c585eb01e2 0x1ec2003c0fb14ae 0xa43b2438b8cfe)) (q (w 0xe2c4c2806a8053 0x93433a85ab0b5e 0x26c051805f00e6 0x295c32e802b00b2) (w 0x17400380fb0826 0x3ec32e400781f6 0x1cc015805c80e7 0x103433a407381f6)))) (q (q (q (w 0x168417981e1175a 0x43c29083e70b5e 0x42406484250b56 0x295c02e807301e2) (w 0x1ce00380fb0cba 0x15d411a8607118d 0x129c2fc838b0a16 0x10e42d785ab0156)) (q (w 0xedc2298c2b08ae 0x109422a8413079e 0x197402e8073089a 0x100204dc0fb000e) (w 0x118c05540a38902 0x1134229809b056a 0x26e07d805d00e6 0x174c22185ab0715))) (q (q (w 0x30ac2ff8575148a 0x109422a83cf08a6 0x115c04d865d089a 0x17403980070826) (w 0x18540c3400781f6 0x3b435040738d3a 0x19d429e850e8137 0x130c24c8661111a)) (q (w 0x1c4f285ab02ce 0x1714039809b00f2 0x2e04158409b80e6 0x165c0768deb000e) (w 0x19d2039c0730136 0x7ac1bf409b9972 0x1ed2078c5ab0716 0xe2c07880fb83d6)))))))) (q (q (q (q (q (q (q (w 0x1cc32e83fb0b56 0x42633d867481e3 0x19d2087c5af1155 0x2f9c27b416780f6) (w 0x19d4134807b0ac2 0x20e429a853d08aa 0x1cc1c580f10cba 0x35542a681ae846b)) (q (w 0x295c11a83710062 0x1cc078865d000e 0xc62d0807300ba 0x19d2039c20f0ce9) (w 0x16ac01840f184d2 0xcc40a740318bb2 0x7e418a414f818e 0xcd40b181af0262))) (q (q (w 0x174018800700ae 0xc202bc65d14ae 0x9b41fe4163862a 0x27cc36480d283f3) (w 0x30aa069c5830992 0x2d405580d30b42 0x2c02e802f03f2 0xc452b865d00ae)) (q (w 0x2d605580010aea 0x52408884670a51 0x34e32e805d005e 0x3241be838500dd) (w 0xce42ba80b501a6 0x2ac32e81630636 0x295c098814f0016 0x2e02b803100ba)))) (q (q (q (w 0x27cc037c61d0119 0x2c0fe82030cea 0x12d2005c0ab0062 0x34017854703c2) (w 0x39c05e814f02a2 0x1c00581af025e 0x197452b805d0062 0xa1c060400b80ae)) (q (w 0x2f24017837d001a 0x153409780e7017a 0x15402c81af0826 0x295c32e80570016) (w 0x2e018800700ba 0x3b42e4840b02d1 0x2c003869d030e 0x6442e240078062))) (q (q (w 0x1c5c480250b2e 0x2142003c0310016 0x19ca005c16901c6 0x300c005812b0252) (w 0x28544fc818b0da6 0x9c433a400b93e6 0x123465783e2805f 0xe5c24b403187ce)) (q (w 0x11d42158259085e 0x15e06a82c080ab 0xa3202cc5831bd9 0x125c1f38493049a) (w 0x187400584650fbe 0x1eb453f879c816b 0x7d433a40d38d96 0x4465b9867481cf))))) (q (q (q (q (w 0x19d2095c1d90ce9 0x17941ae4151868a 0x58e41c82e70782 0x20e20ecc39d1071) (w 0x130420341e18c62 0x7e6241867483eb 0x19d20fecdab1071 0x5ec33a42038996)) (q (w 0x83e26586e282f7 0xd5a11ac3bf0ec5 0x200c70b42598916 0x8d611a876484db) (w 0xa3616d8365101d 0x26aa179c1b90305 0xca433a43358912 0xd16404879c8653))) (q (q (w 0x1e9a01fc35b007d 0x6e414843578296 0xd965298b5486b7 0xc120a1c12f0285) (w 0x1194379437189fa 0x389441c43858a22 0x1bbc0f586f2872f 0xefe1528838876f)) (q (w 0xf3e3ed85390fc5 0x3841fec5390ea9 0xcf2200c6df0c06 0x342c107426384c6) (w 0x9b6200826c841f 0xcf63ab85350ea5 0x180207dc0fb0f61 0x128423f440188ba)))) (q (q (q (w 0x1fac29987e4881b 0x6ae13081aa8827 0x2662130c3210b51 0x1ed219dc43b0676) (w 0x298441c44258886 0x10be19185a88857 0x9ba123c2470ce9 0x26642528415035a)) (q (w 0x9be28d858d026e 0x1ab2051c0a31071 0x291220ac7ab09c6 0x5943a6443b82b6) (w 0x2904492444d8646 0x1d94717858508ce 0xc0c202849b0002 0x118e11d874688af))) (q (q (w 0x3841ef44758ee6 0x16ac18184050606 0x1d6a1efc5ad0e8e 0x1b0a240c7b9105a) (w 0x1c746164483887e 0x5843a7835100be 0x1014092815b0906 0x16ac18184810907)) (q (w 0xf7e00085ad07be 0xc0a240ce2f0e09 0xf7c0e444838906 0x1226555875a87bf) (w 0xc0a0fbc8a903ed 0x1eac16e85ab142e 0x1d8c2d6874d04fa 0x19a40a243df87be)))))) (q (q (q (q (q (w 0x5161fd807b04d2 0x42a245c5ab1c5d 0x1044040410b887e 0x3cc23287648103) (w 0x97c24944118916 0x1ac455887684bf 0x5cc0ad80290b5a 0x7241ef800702fe)) (q (w 0x12362db883887bf 0x1d7224bc4f50c01 0xc0a252c8b502ca 0x146c29544a78c02) (w 0x13062d98164896b 0x172a208c4110edd 0x14cc3f444c3810e 0x342c3dd44c98fc6))) (q (q (w 0x138e1d187e88997 0x12da27ac64505a5 0x21c5c38e2f066a 0x16e45dc809f0b5e) (w 0x1d943b985090ec6 0x12da19ac3df08ea 0x27c0438b8701f2 0x1cc43d5879d0cae)) (q (w 0x16e45dc85af0606 0x142442f80010762 0xf5c0498b7e81f3 0xdcc53183d304ce) (w 0x2ee428d84b514a6 0x11e2049c50910be 0x14244a98093087a 0x1d341e286c50906)))) (q (q (q (w 0xec42dc874f0eb6 0x3e4284885f0002 0x254c0f686588127 0x3e613e85090002) (w 0x24c07c823b0f55 0x1362049c3df066a 0x24c1ef80f99c26 0x1eac1e785a6866b)) (q (w 0x145c33a43c587be 0xf1421ec09f05d2 0xcd4049861d07be 0x1e74152838688eb) (w 0x1d4c2808754896b 0xf7c25a847509ef 0x57a23ac0930c3a 0x111c00f80d700c2))) (q (q (w 0xfec3608693016a 0xb741608cbf07c2 0x49438b87c104fa 0xc140dd803c803f) (w 0x3240ab403d902a 0xef41be8043009a 0x2fa2021c34b08f2 0x32fc021c0430092)) (q (w 0xc6c1dd86b5003e 0x18ca00fc1250332 0x212c03080d701be 0x17c1f083e507f6) (w 0x1c4c1a8805f0086 0x7c29c86b30f7a 0xb7416083bb071a 0xc7c18e831b04fa))))) (q (q (q (q (w 0x4940cc83211c2a 0xf41a8401f9c2e 0x9f430e87c10faa 0x4940cc831f063a) (w 0xe34181801f06e2 0x136470b8b49024a 0x24c30e83df078a 0x7e19a847504fa)) (q (w 0x7c3ce82a50b4d 0x7e19a809307be 0x1d4a01ec3cf1071 0xf7c1cb404387fa) (w 0x13d2024c001003e 0x334233859b050a 0x10fc2028c0113fa 0x16bc00280870606))) (q (q (w 0x186092809f038e 0x9f41a8805f0765 0x2dbc0008061067a 0x14241ba81250ff2) (w 0x1241778e371c4e 0x1362024c01f07be 0x7c02480619076 0x126246801f87be)) (q (w 0xc8c5ff824d12b9 0x1eac092835100be 0x19d43b987f10b6e 0x24e1ef87db0a7a) (w 0x11142a083c30d1d 0x3cc2368ded088e 0x160c3b384810b5e 0x16dc3ba80df8ec6)))) (q (q (q (w 0x7c024809309f6 0xfcc18d89cc860b 0x1b6c28280c708ce 0x12dc4fe8c2d0d7a) (w 0x99c20282bf1082 0xcfc2c881d7049a 0x358c66f80870606 0x27c2d781c70006)) (q (w 0x375c3d685b702b6 0x144c0f68358857f 0x163a19ac6c10762 0x96c34d807b041a) (w 0x111c1a781a303aa 0x11ac23483d909a6 0xc7c6bd824d066a 0x1d7416e8199063a))) (q (q (w 0x14f433a82bf0906 0x1f746eb87d10e4e 0x16dc1ef85090f5a 0xc1400f80490126) (w 0x31c15389cc8333 0x75c0e282d30b22 0x3bc33a81c703e6 0xb5436584670a7a)) (q (w 0xc9445a87a3082a 0x16bc1818d590586 0x27c00180051ac6 0xda422640038646) (w 0xf7c0ad81990006 0x7c02480930b6e 0xe641f24003860a 0x2f41d087310762))))))) (q (q (q (q (q (q (w 0x93466f888b01ca 0x43c181817d17fe 0x240416a82e70d5e 0x19d40c6874f0e12) (w 0x1ec429e879d068a 0x1ee43dd804907be 0x7c2db80030eca 0x1d9400f87bb19d6)) (q (w 0x16dc1cb40038006 0x1f740f587ea800b 0x38dc41c40498b6e 0xda41ba88388127) (w 0x1402483df0126 0xc00f85b707be 0x1eec29a82c4800b 0x143dc87b10f6a))) (q (q (w 0x7c2db83df0006 0xc70784d88007 0x1362002c3df003e 0xf7c0018049879e) (w 0x2ee05d867481cb 0x10f441c8d0b0085 0x3e42db800501ca 0x161ef801f0006)) (q (w 0x1ecc3b285a50f61 0xe1ef8003000a 0x129a002c1bb1029 0x7e31880030156) (w 0x7a072c0030155 0x1d9441c876308ba 0xd4c10e89ac803f 0x20e4001801f05fa)))) (q (q (q (w 0x2ac33b8302803f 0xd4c07cc74701df 0x13cc468837c821f 0xc00f810e831b) (w 0x227c1f383d2821f 0xf4a0ccc09f0e66 0x68e28d885d073e 0xd4c03680ab0961)) (q (w 0xc08788390bc2 0xba433a401f803e 0x71666f8674821f 0x71e16f829f0581) (w 0x35c05480050c65 0x48c08f81c701ba 0xc1a98462800b 0xf7c7098e250ee6))) (q (q (w 0xcb4002411f803e 0x1d9c3b1823305c6 0x1dac1a987470e02 0xd4c07980f90ee6) (w 0xf7c001811f0eea 0x11e42508924800b 0x99c3c1866708fe 0x47e19d8c4901f3)) (q (w 0x1ee4055882d0605 0x71e1a987ab0eb6 0xe20ebc71d05c9 0x2d1201cc32108de) (w 0x174419d81cd04ce 0x1b1208bc125022e 0x17ca01cc6830072 0x3e46c741cd84d2))))) (q (q (q (q (w 0x22ac3a680390676 0x73427d822905ba 0x8ec3a740398a36 0x146c08b803903ae) (w 0x7c00283530c16 0xc0c1ef883f0006 0x394181826d01ca 0x7c002835302b6)) (q (w 0x24da01cc3df0006 0x1d4c3d187b1105a 0xd4c01c86750a7a 0xf7c001801f000a) (w 0xcf409280ee8073 0x71c1a9803906ea 0xf7c001801f000a 0x2ac66c8302803f))) (q (q (w 0xc00f83531bae 0xc0c1a98488803f 0x1400187ab01ca 0x3be4558cea8073) (w 0x3bc21f87050899 0x7c001803906a6 0xe0728303000a 0x28432984290505)) (q (w 0x19d413483fb00f6 0x28a002c53d1c4e 0x1974002800302b6 0xf7c0ad838b00ba) (w 0xe001817f000e 0x163b985d50fe1 0x254c3a28219026d 0x160c3d5401f8682)))) (q (q (q (w 0x300201cc56f0f5a 0x2c47f40a19c5a 0x2c3d940a38cc6 0xfec03d827e8017) (w 0x3960fa89e280f7 0x2a2077c0990ea5 0x1a41488183053a 0x134a01dc03b037a)) (q (w 0xcf441c406985c2 0x9c406789968153 0x12c067c8690112 0x1262025c869044a) (w 0x1bda07cc2710a92 0x356444141178b3e 0x2d1c33741258cde 0x46c9803882b7))) (q (q (w 0x354c41c403984fa 0x56e2a4815a837b 0x1ffa09cc1390ce9 0x20d433a41c78b56) (w 0x7ce261866a83af 0x7d650884cd0df1 0x1a635380690ee5 0x1fc210cc2ed0d79)) (q (w 0x20e210ec6bd12b6 0x71c5ec425b8dbe 0x1bbc29a81bc838f 0x247c43441bd8de6) (w 0x80433a426981f2 0x7fe0ff86748403 0x19d2043c0870ce9 0x70433a41cb8396)))))) (q (q (q (q (q (w 0x91612286748383 0x19d2124c2490ce9 0x8a4104426784ce 0x92e12586748413) (w 0x19d2136c2290ff1 0x22433a407780ee 0x8fe11f86748113 0x19d20e1c1c30ce9)) (q (w 0x8a447b426584ca 0x9fe4c8867484e3 0x19d2141c54b0ce9 0x12bc33a429d9326) (w 0xa9e1c18674853f 0x19d215fc81d0ce9 0x245c33a42c1917e 0xb4e5838674858b))) (q (q (w 0x19d216fcae90ce9 0x2d3433a42e1968e 0xb9e5d9867485c7 0x19d2174cb670ce9) (w 0x208c33a42ed9772 0xc16242867485fb 0x19d218ec8cb0ce9 0x2c7c33a432195a6)) (q (w 0xcd65f38674864b 0x19d219fc90d0ce9 0x33ec33a43418a5a 0xd2e70e8674868b) (w 0x19d21a7c2290b71 0x8a400f43518fa6 0x5f60be8674803f 0x19d21acc8910ce9)))) (q (q (q (w 0x27d433a4369970a 0xe0e1148a9086e3 0x19d21c6ccc70ce9 0x12dc33a439f99ae) (w 0xeee67486748743 0x19d21e1cad10ce9 0x22c433a43c5955e 0x29e053867487a7)) (q (w 0x19d21ecc6530ce9 0x2b5433a43fd90d2 0x10a63388674882b 0x19d221ecae10ce9) (w 0x209c33a44458bea 0x11362bf8674888f 0x19d222ec9f70ce9 0xb1c33a446389fe))) (q (q (w 0x9ce1398674858f 0x19d2235c6190ce9 0x5c33a4395872a 0x11d65d68674802f) (w 0x19d2240c2290e31 0xd8c33a425d84ba 0x896112867486c7 0x19d2241c6dd0ce9)) (q (w 0x13c433a42418482 0x12265968674890b 0x19d2246c7f30ce9 0x1c3c33a44a19902) (w 0x22e0458674894f 0x19d20bac1750ce9 0x2e433a40198032 0x10602086748173))))) (q (q (q (q (w 0x19d2257cbdb0ce9 0x1c433a426384c6 0x12c62a4867480e3 0x19d2041c0830ce9) (w 0x136c33a44998932 0x65e0cb8674896b 0x19d225bc5890ce9 0x265c33a407d80fa)) (q (w 0x13365e186748987 0x19d2269c5630ce9 0x83c33a44db961e 0x2960528674841f) (w 0x19d2256c4ad0ce9 0xbc433a414d829a 0xdbe1b7867485e3 0x19d206dc0db0ce9))) (q (q (w 0x8a405144f18c72 0x1ee03d86748147 0x19d2114c22904dd 0x33c33a415b82b6) (w 0x7ce0f98674819f 0x19d207cc0f90ce9 0x12c33a41ab8356 0x5160a286748097)) (q (w 0x19d208fc11f0ce9 0xecc33a41cd839a 0x9a6134867484df 0x31320b9c00702e5) (w 0x3341ad407f80fe 0x2241fe816d0986 0xece6c3803486b7 0x8ea0dec0030379)))) (q (q (q (w 0xd3c28d81cd0cba 0x6f400186f70a12 0xcec5e385f289e7 0x146c37585030cba) (w 0x1bdc0de84f30476 0x50437441bd8006 0x7420a0c6f90646 0x59c078824107b2)) (q (w 0xfec41c853d05e2 0xf0434f842f0cba 0x284437786f70dd6 0x1bcc37186f90646) (w 0x1bbc0de81f50006 0xe5a0dec0030576 0x6ec05241f58002 0x9bc40a898d024e))) (q (q (w 0x2dd40088165063e 0x9f416e85350026 0x4641c826d0112 0x119401a88630ffd) (w 0x22400887d70296 0x9b471383750962 0x6f415d81f51072 0x1dba008c2dd0002)) (q (w 0x1a82052c76b0886 0x9b471380f9086a 0x44052830f024f 0x24c15d81bd0002) (w 0x44c18e40a58002 0x6ee4c6826f019a 0xaec27580070475 0x1d2c0b641f5814a))))))))) (q (q (q (q (q (q (q (q (w 0x13ac258808903ea 0x6f40528509069e 0x63c03440a58576 0x1a141d98765088e) (w 0xaec079876504be 0x6f43b5877309c2 0xc9c17080f880d3 0x1a60de82bb00d2)) (q (w 0x63e15d80f30d01 0x1a40c78d8702e5 0x1dac3b7877309c2 0x2ac01a40698eca) (w 0x7d615d814b031f 0xd4711872d0f4d 0x29441c85e10156 0x1a61b082bb00d2))) (q (q (w 0x90606d891f08c5 0x361c25e89e30d6e 0x1f5c5ba80ab006a 0x182c71381f50026) (w 0xaec25880a500d2 0x10943d84069837a 0xb8401286250322 0x6f415d806901f2)) (q (w 0x90c69889b480d3 0x107471141f580d2 0x10fc12189b505ba 0x9b40fa836102e6) (w 0x38dc0f0406980d2 0x1f4169406980d2 0x7d611d806883c3 0x97e07c84350b2d)))) (q (q (q (w 0x334c0f041cd839a 0x9424182e11b02 0x7340fa41e18322 0xaec0de80690a36) (w 0x7b412683d2839b 0x1eac36c84171a5a 0x1ee43b9811f0c62 0x55405281bd039a)) (q (w 0x18c404c40a580d2 0x47e05281f50fb6 0x1e40e6c1a307c5 0x183441c41f587f6) (w 0x6f40fa85e90a7a 0x1a6034811f014a 0x2ac01a814b0471 0x3ec15d80690022))) (q (q (w 0x20e2008c06910f6 0xaec0de8011024e 0x24a008c06910f6 0x460348011000a) (w 0x24e05586010069 0x3dc18e811304dd 0x2963ba827d0112 0x3de16e85ef0db5)) (q (w 0x3542f880310c01 0xd407b80db0d7a 0x1dd404482bb014a 0x36c07286bc8063) (w 0xc4055803501ee 0x12c403487750fba 0xc641c82bb037a 0x150a052c4fb01bd))))) (q (q (q (q (w 0x1d8453f86c701b6 0x6f400880a50156 0xc60188d0b0062 0x1daa052c0990fb9) (w 0xc40528d0b0132 0xc6034887b00d2 0x1a401884cb0ec9 0x29625881e08063)) (q (w 0xf846838435051d 0x14f40df83fb00f2 0x6440128839001e 0x6f40088031014a) (w 0x37e034887b0576 0x222c072ccd3030d 0x277a07bc2e10906 0x9240f883fb004e))) (q (q (w 0x26c0788077073e 0x12c407b85970d3a 0x1ec417a80990576 0x1a40de803101be) (w 0x33ac3f840278022 0xaec017815a8063 0xaec052803112d6 0x1dcc3dc8011037a)) (q (w 0x1f6c04c802700d2 0x160348027000a 0x38415940118ae6 0xaec00285a1006a) (w 0x14d401b8032804f 0x168401a80e1004e 0x1bca013c2bb000a 0xaaa017c6ef0a6a)))) (q (q (q (w 0x440178005004e 0xe2c0f58454804f 0x9e0028627004e 0x9c15d80db04d1) (w 0x1acc16d89408067 0xd415585350066 0x389415d80050b42 0x30041ba40338022)) (q (w 0x2dd412080cb0596 0x12c400880330012 0x9c2d080350556 0x189c12182bb000a) (w 0xe1c5224027800a 0x1a14446839e8067 0xc9c28f819305c2 0x3843c740378eca))) (q (q (w 0x2964ee851880d3 0xfcc1da834b0abd 0x168400240cb8a3a 0xf9c70f89b281bf) (w 0x16c15a815681f7 0x13b4038847d0526 0xca45a180fb018e 0x1b4089868f07ce)) (q (w 0x11b421c8441098e 0x1d941768763046a 0x32c28480a50eea 0x14f40be8005004e) (w 0xd407080110ed6 0x1c637180df0576 0x3ee37c8dd70ced 0x7bc2af823f07c5)))))) (q (q (q (q (q (w 0x139c347851507ce 0x13a40458460823f 0x18d40f682150a1a 0x6c08f80550c6e) (w 0x1b2c35680c9089e 0x1424385879f0f3a 0xc8c4e883730196 0xb5c16c82d506ce)) (q (w 0xaec01a80e1131a 0x6e15d80351556 0xe0402ac9a70a25 0x1ba419184050117) (w 0x29400d86eb13d2 0xaec01a827d0a12 0x6c673849e8037 0x1424052862701f6))) (q (q (w 0x1401380cb00e2 0x6e15d80df006a 0x1c400d853d04b1 0x9c28480a50022) (w 0xf9c2be401b800a 0x1c648f83930642 0xc7423180e30931 0x8d2038c0db00e2)) (q (w 0xd4353844101aa 0x152064c7650576 0x1c459887f70a0e 0x1d8c202846d0192) (w 0x12c404487650eea 0x9c28480a50036 0xaec00285a1006a 0x36c51786da80e3)))) (q (q (q (w 0x1eec3d684050432 0x247c1c082be8193 0x170406d8b21063a 0x224313832319d6) (w 0x1c4064827d0962 0x6c15d85a1006a 0x140138509014a 0x11b4191808a81ab)) (q (w 0x36c57d408b880a 0x281c04586cd19d6 0x1c413e80c901aa 0x189c15d85a1006a) (w 0x1428480a50036 0x8ac447401b804e 0x1f7413e832305fe 0x6c29e876b0f62))) (q (q (w 0x9c3138509014a 0x141558011000a 0x1c612f865c8037 0x1c403dc0f100f5) (w 0xe2c29e803280e3 0x19840158b568067 0x15ec6b28d07192e 0x33dc03c81bf004a)) (q (w 0x3c29e819107f6 0x1c4019807f0022 0x1c15d8027000a 0x2643d840118036) (w 0x6c03886270022 0xaac15d8027000a 0x9342c34005800a 0x6e01f8bfe8023))))) (q (q (q (q (w 0xe12012c0010821 0x9e37b86eb087e 0x12da01fc3570f55 0x1c8418e40719632) (w 0x2ab403884990252 0x22e1b182bb01b6 0x1b6201fc03f0f39 0x10141d48a2f0296)) (q (w 0xaec01a85db007e 0x1b341508216807f 0x9c045803f807e 0xf7c01285db006a) (w 0x142d582bb000a 0x19941c0824a804b 0x13bc157408b84fa 0x2f46b78557012e))) (q (q (w 0xfe423c836e812f 0x1cc04b8113185a 0x25e05e816702e6 0xc6c04b86650491) (w 0x10140b380cd0116 0x50437b408b82e6 0x1ba4600808b012f 0x1bac21f8839002a)) (q (w 0x5cc32e805d14ae 0xaec37b8403004a 0x141ef85770dc6 0x80405c8282804b) (w 0x941fe814d009a 0x8ec37c4025800a 0xaec37b84030586 0x5540808364809b)))) (q (q (q (w 0x2e64a284a28117 0x5cc178843f0116 0x1bdc20186eb009a 0x141ef86e30576) (w 0xb84446404d804a 0x3263b283f510ca 0x1d94064835d0069 0x32615d80f30ee6)) (q (w 0x16dc2d988570d8d 0x8ec3ba85830192 0x32601287650ee6 0x12241708cd31111) (w 0xd416e82c3043a 0x35615d823b0b56 0x1406a823b0981 0x35602680c9004a))) (q (q (w 0x13c462482c70951 0x22e433740df82aa 0x25ac24482e10eda 0x2702018c0df0062) (w 0x119c06fc7ab0236 0x13c4624894914a6 0x3ee2ed84bb02aa 0x75c190808106d9)) (q (w 0xf9c1f583ef0c76 0x25ac24186990d1e 0x3ec3f88dcf19d6 0x3543e687b90062) (w 0x12ec27d80c9061e 0x1340128541000a 0xe7c1b881f08063 0x3dc2cb80f10136))))))) (q (q (q (q (q (q (w 0x1a72040c48903c2 0xc404081870906 0x960268025000a 0xc637985770745) (w 0x943b98d310edd 0x124c2a2850e809b 0x20601282dd0bb6 0x176c01284e3009a)) (q (w 0x179c3b7404d809a 0xb340e9409b804a 0x94018809b061e 0xc6026800507be) (w 0x7c2d584570ec5 0x13402c8774809b 0x1dcc07987650916 0xd46c987aa809b))) (q (q (w 0x7c24d823b0b56 0x140128031009a 0xfec4ef409b8576 0x18fc1278bfe8193) (w 0x3540db803881ab 0x16ac01a8ceb05ae 0x20439187cd0fe2 0x13ec15d804d0136)) (q (w 0x9401880050976 0x1d9416682ee8073 0x3054045404d8052 0x6543ce40818cba) (w 0x7c1878081059a 0xe40268173004a 0x9600283df0062 0xb343dd87150f39)))) (q (q (q (w 0x941878173012e 0x141ef8039009a 0x1bdc16687b8804b 0xf7c026830f004a) (w 0x12012c039000a 0xa2012c0250392 0x167c0124029806e 0xe8c3f54005800a)) (q (w 0xc6620836a804b 0x52c3d94037800a 0x36c03840398a66 0x240f9803f009b) (w 0x13241138c410072 0x16ac01a83df11aa 0x16ec15d8037000a 0x165a004c0370b3e))) (q (q (w 0xde03b807d01ca 0xd6c46a817f1959 0x242dd822704fa 0x36c1bf4009800a) (w 0x14cc3da8c171b7e 0x9c441c403f8016 0x260028c410012 0x1c606682f30985)) (q (w 0x1bcc37784431855 0x20dc002836a80ef 0x240e4407d800a 0x1441b400980fa) (w 0xfe01f883880fb 0xdc0b6807102d5 0x130c18e4071800a 0x142b840818112))))) (q (q (q (q (w 0xd433e87628117 0xaec06d85ab0d8e 0x91a04bc0290eca 0x46002820b0022) (w 0x444d5804d16f9 0x22404b86a70b56 0xa40458e130916 0x240aa82bb0eca)) (q (w 0xc3718773000a 0x15841fb84a88053 0x133412e84d116aa 0x12440048155000a) (w 0x1436f8003000a 0x98435f858b0006 0x1444045807b0cba 0xa400480030576))) (q (q (w 0xb7413e81ba812f 0x31041e7809b8112 0x22c04b8029000a 0x55433284cc8117) (w 0xb7401480050012 0x37a06ac2dd0b16 0x310406d86d90c52 0x4402686d881bf)) (q (w 0x37c55686bb0bde 0x35404485ab006a 0x240aa82bb0116 0x4604b8029000a) (w 0x3fc2448483030d 0x2c426180230336 0x1c01b816d02d6 0x1415d80970022)))) (q (q (q (w 0x11cc37b40118012 0x8c0e486de8047 0x4400180051b52 0xaec10382248047) (w 0x2ac0e48155000a 0x1f441c40298012 0x440148022806f 0x8e03e809d0023)) (q (w 0x1f8c49580b50391 0x14ec47e87e30216 0x4400280231692 0x1ad2011c5730023) (w 0x285c068803508a6 0x384c13e82bb131a 0x61429c82ab0042 0xa60048011000a))) (q (q (w 0x26340dc80cd0101 0xa41a6800512de 0xaac7098b4902aa 0xa60048011000a) (w 0x113c29283f31571 0x8401482db0d6a 0x2400281850a72 0x124a011c0230022)) (q (w 0x167c0114029845a 0x33ac70740118022 0x8e0028e130022 0x6e5a487c10035) (w 0x2ffa026c0630c65 0xaf4026406384ae 0x37408e89bc809b 0x18c319804d0522)))))) (q (q (q (q (q (w 0x14e438987bd0d22 0xb6416b827d0036 0xec405f8e168037 0x11dc34783e703ae) (w 0xb6c35a80db1c2a 0x1ec011801b0dbe 0x383c70980090576 0x145a480111b4e)) (q (w 0x18e24e831c809b 0xc9415f804f0cc1 0x18c07680e901c6 0x22402685390d66) (w 0x8c16d801b0dbe 0x2d24709832300f6 0xaec01b8e0f054a 0x140088da70012))) (q (q (w 0x19fc24186b28037 0xa9429c8191001e 0x6c00580370146 0x191a005c009000a) (w 0x1c416e896b0906 0xc02586de801f 0x1401b8b490576 0x22005c00b0556)) (q (w 0x122c02c400f801e 0x1dd43b980f30eca 0x6e00580110576 0x8e3f8809b0df1) (w 0x25aa025c5ab0015 0x33ac28882dd01be 0xaec011804b006a 0xc00280111b4e)))) (q (q (q (w 0x15743f240238036 0x1400d80230a76 0x295a00dc0370022 0x3c051865d028a) (w 0x1415d801b0146 0x1601b80110012 0x167c00281c90015 0xbc18740058016)) (q (w 0x5b2004c0030dc6 0x4e4005c2730112 0x26004800f800a 0x1baa008c0050151) (w 0x1437086f70176 0x24018401b8006 0x1b8417c82108013 0x8e0048003000a))) (q (q (w 0x1401183530271 0x16b437040098012 0x8e0048003000a 0x8c2d680050271) (w 0x189c00840098012 0x167c00485a30012 0x3f41a840098012 0x1aa008c007019e)) (q (w 0x309448c40238b5a 0x1b842d08002805f 0x10142e34031800a 0x1d7401883030e9a) (w 0x1b8400180cb0a32 0x143a787470012 0x1437080030556 0x412018c0050272))))) (q (q (q (q (w 0x16943a340378006 0xaac00287530eaa 0x1408280310006 0x142cf80368063) (w 0x146c0cc40318062 0x354437b809f010e 0x27c18181c5049a 0x1bdc01880090b5e)) (q (w 0xc37580030dc6 0xa5c12d80310b46 0xc42d180030062 0xefa007c00f0013) (w 0xa5c01780fd01b2 0x3c04485af021e 0xc42d180090062 0x1baa004c0310b5a))) (q (q (w 0x2c37b802d013e 0x2c008801a8017 0xc002800900d6 0x14004806b0b5a) (w 0x14004806b0b46 0x146e5809c8013 0x90a005c00904da 0x2e004800b052e)) (q (w 0x2400281b50dc1 0x1407740038006 0x146e5400f8012 0x46108800f801e) (w 0x6e3ed809f0f61 0x3c00480110a7a 0x16bc1f3829a805b 0x3c00480110a7a)))) (q (q (q (w 0x1e8c38287dc8063 0x10fc01883e30346 0x4429e87db0f62 0x16bc18180850012) (w 0x2c001802d001e 0x3c14b80090a2e 0x19bc61186d88017 0x187a008c09f0316)) (q (w 0xb66fe888b01ea 0xb2018c28f1071 0xc03f8dfd0022 0x14005806b000e) (w 0x1ac14b80090a2e 0x1bc2001c0050016 0x140484007811a 0x143ab80090a6e))) (q (q (w 0x462d680028017 0x278400f400b8016 0x1614202875d08ce 0x16ac181874d0e0a) (w 0xc08580090c12 0x1d72016c0050eb6 0x116c00f874d0e0a 0xc0858009005a)) (q (w 0x143a780050eb6 0x2e00185ad0016 0x177c3aa808d0011 0x8c008800b000a) (w 0x1462001c0050006 0x168c007400586ee 0xe001859f0006 0xa1c001400985f6)))))))) (q (q (q (q (q (q (q (w 0x3e14480028017 0xa008c3330005 0x7fc001401f8662 0xb623880028047) (w 0xa01bc1350005 0xc24001404b861a 0x13e0988002809b 0xa02cc12d0005)) (q (w 0x4bc00140638266 0x1f6188800280e3 0xa040c3150005 0xc4c001408b862e) (w 0x24619c8002811b 0xa04bc3190005 0xc1c001409b81ce 0x2c619b80028153))) (q (q (w 0xa05dc30b0005 0x273c00140bf9176 0x33e50c80028197 0xa06ac1df0005) (w 0x2bac00140db8582 0x37e0048b7881bb 0xa072c2e30005 0xbf400140e78956)) (q (w 0x3ce088800281db 0xa07acbd10005 0x2d9400140f7934a 0x3f662c800281f7) (w 0xa07fcc6f0005 0xcfc00141058c82 0x43e1a080028217 0xa088c3450005)))) (q (q (q (w 0x35dc001411b998a 0x47e1ac8002823b 0xa093c64b0005 0xda400141299732) (w 0x4be0fc8002825b 0xa098c8e10005 0x16f400141338972 0x4e61dd8002826b)) (q (w 0xa0a0c3c30005 0x29440014145878a 0x29e05380028297 0xa0a6c3b90005) (w 0x1114001415b882a 0x4ae095800282fb 0xa0c2c2030005 0xf2c001418b85ee))) (q (q (w 0x5260a480028323 0xa0c9cb6d0005 0xeac00141958c2e 0x66e16780028333) (w 0xa0d1c6510005 0x28ec001406780ce 0x6de2428002836b 0xa0ddc48d0005)) (q (w 0x129c00141bd8446 0x5d60ba8002837f 0xa00cc0190005 0x274c00141c5959a) (w 0x75e205800283a7 0xa020c0410005 0x98c00141df895e 0x7ae666800283c3))))) (q (q (q (q (w 0xa0f7c4b50005 0x22bc0014197832e 0x7960f2800283e3 0xa0f9c4d30005) (w 0x136c00141438286 0x5ee0bd800283f3 0xa0a8c1510005 0x53c00141fb83f6)) (q (w 0xe5428002829f 0xe82004c0090075 0x3ce079803b853a 0x15b4089805f038a) (w 0x99423a41ff8cee 0x80e2d781bc8403 0xb9a103c26708d5 0xa92105c03b0732))) (q (q (w 0x1ada10ac3cf013e 0x2ab40ac855108ca 0x10b421c86ab0a46 0x2cc32e84eb086e) (w 0xc6c13c83db00a2 0x144c0e2819502ce 0x2ccc0bd8141028a 0x14628480010046)) (q (w 0x5660438dff0941 0x14a028c05100c1 0x28a42ec8dad0e5a 0x7f4011836b136e) (w 0x20ec0ec80231076 0x149a029c0510046 0x67c1ca80b10382 0x3540e28081012e)))) (q (q (q (w 0x14e02881b700a6 0x186011883b0855 0x25c0cf808701e5 0x6dc03080d5038a) (w 0x175a028c05300a2 0x144011804b1076 0x18616e818480a7 0xdac00c8839067a)) (q (w 0x21c6ff40d580a6 0x1f406e802d072a 0x11ec24a819281e7 0x3184048807d001e) (w 0x57c02f81f90256 0x3c01d412b8226 0x4ac2888184801f 0x8cc16e89ae8257))) (q (q (w 0x6ec24a807d0636 0x402980190256 0x4f2095c05101aa 0x409580f3009a) (w 0x14c0db805101aa 0x29140b08076809b 0x10fc000806b02e6 0x1f203bc01902e6)) (q (w 0x2440b381ab001e 0x5c2007ca570cba 0x35604381670252 0x6e429a84e10989) (w 0x354076838b06fe 0x3e00781bb0936 0x49c00f807302b1 0x3c0798a570cba)))))) (q (q (q (q (q (w 0x14c00c804d00ee 0x1b82007c051036e 0x5440c740539af6 0x1de0a8803480e7) (w 0x8c0df80fb020d 0x3541ce844281ab 0xac1008c89018e 0x197408e81670222)) (q (w 0x1343dc805d14ae 0x3c3d887b500a2 0xbbc0a8833c801f 0xdac00083b7006a) (w 0x3c15585a10002 0xac0bf81f28057 0x389c2b9800e8057 0xf5c3c1400f8056))) (q (q (w 0x5f40a58c630076 0xae01189530a36 0x8f2026c0610e99 0x1843ae40518b06) (w 0x1454026805100c3 0x78401585090a1a 0x1cc028c0230032 0x11b40494073801e)) (q (w 0x14402680730eba 0x6400781e10056 0x174c03040518046 0x7840158051009a) (w 0x1360118019001e 0x1b8437c8511041d 0xac0118019009a 0x152026c00f03c2)))) (q (q (q (w 0x1d343ae840508da 0x25b42d080350556 0x101402a40518046 0x54437489e90df2) (w 0x25b42d0803500a2 0xac011804d0556 0x612015c00f03c2 0x168403b404d9156)) (q (w 0xac3a786eb009a 0xac084865c8057 0x1362015c023001e 0x14e40e3404d9c2e) (w 0x108408680518d6a 0x7a426a85810bfa 0x158426f807503ce 0x26ac1f384390892))) (q (q (w 0x4b40ab40618d1e 0x11bc2fe8e150846 0x3f41be806108ce 0xef402d81df107a) (w 0xc6c126830102b2 0x20e416e81650926 0x13ac0f0807b036e 0x4ba01ec03d009a)) (q (w 0x13dc01e801905ba 0x11ca01ec00f0056 0x14fa026c7ab1c2e 0x1040908087113e) (w 0x367470a40418122 0x136020804d1072 0x1b143a688a90d71 0x1bdc36f847280b7))))) (q (q (q (q (w 0xd4020805b009a 0x3c015803d0156 0xb41038132807b 0x409e81a30082) (w 0x385c4e18e148083 0x154c01a81b505de 0x1aac24785bf0b86 0xd3401082ab0b42)) (q (w 0x8401e83be8043 0xac0f081b70082 0x2f40864021801e 0x205c10981df03d2) (w 0x26fa01ec15916be 0x24640a18041871e 0xf4133823f0966 0xe345af403d9952))) (q (q (w 0x14401e858b03c2 0x385425f84390892 0xb74467835d1bda 0x385c707858308da) (w 0x29840db81e1079e 0x84530800f1072 0x10c102403d8056 0x8401e874d0eba)) (q (w 0x84215403d8056 0x2ac25f404d8056 0x385a028c3cf087e 0x13470780510e0a) (w 0xf601e80210056 0xf24028c4cf07b9 0x7845af855f0a5e 0x11b4427805b8652)))) (q (q (q (w 0x102030ce171c1e 0x385425f801f0186 0xf1c0898119080a 0xef4207898108be) (w 0x8fc48c83e10762 0x10670b846d0966 0x3852030c58b00c1 0x17c15c8431014e)) (q (w 0x11fc1248593018a 0x16c4df81d10016 0x78458a8159060a 0x64202dce17036e) (w 0x102039c5cd0196 0xaa400b4041836e 0xf1c089808b02ae 0x3841de840f00da))) (q (q (w 0x13b42d080351366 0xc6c19780731c2a 0x1a3c1f380410836 0xb5402d824d04ce) (w 0x1ec0db843900c2 0x78402182ab14c2 0x1c1470b8e0f08da 0x13436f8e171c1e)) (q (w 0xac010800f007a 0xac0108a61077e 0x3e007807b0cba 0x8c101809f0031) (w 0xae71383868043 0x16bc02a84050f15 0xac0ad87bb1202 0x80c214811f023a))))))) (q (q (q (q (w 0x1e742848023001e 0x3c1a9800f0042 0x80c04f80488057 0x80c10a8838807b) (w 0xae007802b1002 0x10600680b10215 0x3e00785a30055 0x6dc16289b1005d)) (q (w 0x37a015c1ef0112 0x6fc07c402f83ae 0x3c044816d0056 0xd4c010803c8057) (w 0x334075826a8043 0x1e743c580df063a 0x7bc10183530042 0xaa007c02b001e))) (q (q (w 0x4fa007c00f0b46 0x9e468f40218152 0x774122402b806a 0x19241a1403d83c6) (w 0x1260a285d68087 0x156c34480390141 0x4f402486970992 0xfc0a285ab006a)) (q (w 0xfe0a2800f027a 0x13741d2833509f1 0x72c1c8808707c6 0x3c01f81c88093) (w 0x6b45eb84e4807f 0x72c1c880871212 0x8c00781df052a 0x15601184d8809b)))) (q (q (q (w 0x13400580230041 0x128a010c09b007e 0xe416e85831c5a 0x15434b84c90826) (w 0x8c2d580350c3a 0x10f2010c00f0042 0x5da01cc65d095a 0x70c01c4055820e)) (q (w 0x3c026800b0966 0x72401f80210136 0x41c5124021801e 0x16ac01cc035004e) (w 0x104174803d0002 0x7140bd805f001e 0x840ca80b3015e 0x7fc3554041807e))) (q (q (w 0x43c01e8a25021a 0x135c06d821f04ee 0x16ac01a81bb004e 0x5ec02f800102ce) (w 0x65405980af0282 0x8401f800f0082 0x20e40b28696804f 0x64040831b0083)) (q (w 0x9e013861d0042 0x1360cd81c508f5 0x642ba82d11489 0x134013817304f2) (w 0x2dc03f0042 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1007731),(1,139104597278901),(2,1139547611097555158),(3,1053929182410956830),(4,282281460826275313713028448271),(5,12148170899),(6,98967590600851),(7,1884206),(8,16980091061),(9,1080951331609247855),(10,8671010126429210550305),(11,1085466478256726062),(12,136350851334190),(13,1117019163707097190),(15,12685058205),(16,74962256073011540446625838),(17,15771983918),(18,1135039055815196719),(19,614090801750051990341962547232),(20,499930348118138912),(21,7896026217094280831007),(22,98415552807026),(23,87421577379873),(24,8486416584904092368943),(25,1035914783431712801),(26,14362787926),(27,10671579275),(28,2765619111250622671746857817409404029337075726),(29,810742502336348206),(30,93469830881326),(31,74962256073015388737323054),(32,72544183072826457063915552),(33,76171181924154666487349392),(35,614090801749889837661069508639),(36,9150666051479267237934),(37,12013887643),(38,76471273511705928640184435),(39,10537361547),(40,128107064934568),(41,6715326478095076294686),(42,55616417549021551885615137),(43,391843957598208025),(44,10671595675),(45,614090801750097028539877318702),(46,10604445729),(49,10671579283),(51,846770199038492815),(52,1121496366464622615),(53,12214255649),(55,128650578845743),(56,10537361555),(61,132503366148142),(62,12617924778),(63,1058472370631860363),(64,12617859226),(65,1040424983082360878),(67,9597673518),(68,10671480878),(69,103366039781530),(70,12617924762),(72,16980091037),(74,111611974221965),(75,11946770586),(76,8188125231),(77,11611234350),(78,8188182575),(81,128650309918753),(82,1139547611097555170),(85,1761394),(90,70726625077493882205962296),(91,8154433776309922652310),(92,623996739030363891632945168414),(93,12684976283),(95,10671562899),(96,64987621918987124745617555),(100,132504440004753),(103,6973688968326947758134),(105,138548934819928),(107,14351814606019314769930),(108,9150620989089882620001),(110,12617859219),(111,87421577379936),(114,103365905563694),(115,1139547060938580083),(119,1035927978041065519),(120,132503030603822),(122,139104932954293),(123,14429708435),(126,12617703571),(127,914334089859023004),(128,1139543211708235809),(129,544988884380098577),(130,139100369076378),(138,128654806835287),(139,127004197191710),(141,1085496714423672977),(142,86322065752160),(146,614062390369869465734733291552),(147,711653962269073441),(152,1080951332146298992),(153,810742502202261660),(154,846776797584769139),(155,1139543212648005808),(156,8670987631523972481070),(157,138555109105784),(158,15704932475),(160,129205233991726),(161,12147990675),(162,129204562903086),(163,138550679814198),(164,990878789373354017),(165,139104060088490),(166,716156463123382358),(167,815237854552858764),(169,1040431573171953687),(170,139104395567159),(174,216198623455920142),(175,17594266632206),(177,4612231014461949534233),(178,66524480462880),(179,9731956782),(185,704545),(186,136355213410350),(188,4058720595413574082585),(192,4464575984431777832985),(193,30790016876566),(195,10470162465),(196,1080951332012187760),(197,8670789457197181001843),(198,968390481808597134),(202,819748601005752435),(203,1040426082593824814),(204,132506923581613),(205,1139510772894089331),(206,94018043199622),(207,98416089710726),(208,124804368777350),(210,92918531571846),(211,95117554827398),(212,99515601338502),(215,711649014735487009),(217,1035914783901474846),(222,14362796167),(226,12148097178),(227,136349643227225),(228,1892466),(229,127004801294382),(230,76473708761182573487063182),(231,1139543212648169648),(233,16979845277),(237,86869606776862),(239,94018043166766),(242,8523359626942741372974),(245,10671595665),(247,14429708334),(248,1302667),(250,76473708761182573486661777),(251,74961296842294414285389856),(253,1058445979601313907),(258,8389509211),(260,1053936882281431087),(261,4888506426395509272677749470003226),(262,132505580740743),(264,1499246),(269,4612231017210057252889),(272,74962256072996693952176176),(276,5132063720829809807805934358913071),(283,1053968764896665639),(285,9335137998007966294048),(289,131956831371311),(290,96768433111086),(293,93469629595694),(302,1085494518957285422),(306,97318121644078),(310,131956831281199),(312,131957099716655),(314,30790016974886),(319,103915459821614),(320,127005807804470),(322,139102986346675),(325,13959880839),(326,33549720847840844401811478),(330,819754100241612915),(332,963870386419859479),(335,1049465718582886446),(337,307045703955143722258691358792),(339,8892380109248801128494),(341,2039922),(342,1080992564033568798),(344,657604719695413281),(356,138549069201438),(367,1040428282355720238),(370,8892393607397393236000),(372,101716235460654),(373,30239791243289),(375,942190),(386,810744701494034478),(405,9298194941127722131495),(419,72541157491532648604631072),(420,9150404794860983148576),(425,1499250),(426,247715573772009494),(430,544999333096513592),(431,819738701105192983),(440,1040428280677720110),(444,9298276032307884908576),(445,1134986276303536144),(446,14228750536),(449,797231153564221487),(452,508963939007725615),(453,126454441230369),(458,806237802928947246),(461,132506990485703),(465,8188207151),(467,1053954476279447690),(470,1085497268072161425),(471,508960090381090833),(486,247723820176318481),(488,138555109081181),(490,1139540462124204220),(512,37178933502114882306441243),(515,544983387358937113),(516,128653464657950),(518,1139545412074086514),(524,138548666654744),(533,16913350766),(536,436899193714614286),(537,124807925784691),(538,10671562887),(541,6040068127),(549,138553901146214),(550,1085494515199189038),(552,1139543212648243404),(554,131951999451169),(556,62126165458976),(558,127005002620974),(573,98968060395688),(575,16174973137),(576,76473450479735695974989871),(579,517964540790104138),(584,15705333875),(587,37783470306988181323972640),(594,76169041795563251288211488),(601,98967590625448),(620,15704416366),(629,1117019165787865203),(644,15436898419),(648,1116992773749678110),(651,128658296487983),(652,1139547611097555148),(664,594281947732594317574019473434),(679,7674750842310646415500),(684,711631420736790558),(690,138548666548248),(691,74960116142580705794457630),(692,128658296430639),(693,16912441440),(694,391843406298734606),(698,138549069316129),(700,85214298890254),(706,436899747497443360),(715,10201727009),(716,138548934877277),(718,9335169523759611019379),(724,9150404802557564420126),(728,30789479956497),(730,770176012641493006),(748,1761403),(750,69519949675060362066911254),(755,7718445103),(761,132506990280849),(768,544988887400505376),(778,118208171548817),(782,15704481907),(788,136347495669789),(791,1035945575596540038),(793,14315123789751604543522),(811,136345482371159),(814,10604380193),(816,1035908187906162790),(821,1080944184179867760),(823,1116972981198831736),(825,1053922586415644778),(827,391843406298734618),(832,62126165450784),(846,10470228001),(895,819735405792378934),(897,132506922918027),(898,563003285842886688),(902,131951059410991),(916,1135006073687965820),(918,4464621029226963460151),(921,544988887064903712),(922,1035911485366591512),(925,9298240006267967348906),(961,1139543212648169641),(964,1035911484024758359),(966,53330072436767),(1027,129206374768782),(1030,121502545149984),(1031,17594266599438),(1034,66524144877606),(1045,1080949679992873053),(1052,999534),(1060,9298240006262598221958),(1063,114905475416096),(1071,1139543212648317130),(1077,963850593868234838),(1078,623991297536010052495511093277),(1101,87421510361227),(1106,7896026205551691227270),(1108,1117010367546597430),(1127,4612235524110098858013),(1142,4058499894839288782862),(1150,128650310320175),(1152,16912711773),(1156,127007552815239),(1170,1139544862318485724),(1173,1117021357562339383),(1186,9298275992726473170974),(1188,8053899350),(1189,16710942806),(1191,7651115062),(1193,1139543212648317098),(1216,563003285842771994),(1228,1139544862318485692),(1237,53332488683552),(1239,138550679920694),(1248,4501523518525920698394),(1259,13959913611),(1260,87421510402183),(1281,4612235510914348630090),(1285,4501442453182267760666),(1300,128655075270710),(1301,132506923581645),(1307,563017031415988284),(1321,1139543212648267957),(1323,10604478497),(1341,4612231017210728382493),(1358,10671571089),(1364,14832705692),(1366,136351656902713),(1369,4612231007314720849945),(1422,98414411309094),(1426,127007552954503),(1428,10671571079),(1444,128658296397871),(1482,109407246106646),(1504,138549069307934),(1516,136353804386393),(1521,4058499894839288782865),(1522,127004197142558),(1526,8855473083357954695207),(1533,544965794635972625),(1537,87421443252359),(1538,4501419935184466886730),(1546,132506654679185),(1552,9150665977250756026400),(1557,136350046027809),(1561,132504641331335),(1564,74959156740737793943404575),(1567,128653062004760),(1572,1116991675178483832),(1573,76473708761182573486997692),(1581,391843957598109727),(1594,25840603807761),(1604,98967590600800),(1611,1035926881885814886),(1612,9150620988537844391975),(1614,132506721845393),(1641,87421711753363),(1642,127007552839815),(1659,136905372278929),(1688,544997681010171936),(1691,1116992772810154000),(1697,1134986277444886544),(1708,4612231007314721300512),(1720,544988884917157919),(1725,66524144861216),(1727,69519064343934264601337886),(1739,9298244509318241558704),(1749,136355146326136),(1755,138548129783824),(1800,9335137963375833579550),(1814,1117024663345430617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x99405780b300a9 0xb7c174803d052a 0x3c013805b035a 0x3c0e48021007e) (w 0x137415383e28043 0x9e0e58391010e 0x1d743628a7b0e9d 0x2404252403f8eb6)) (q (w 0x50c01f85a91872 0xc6c04d825d0966 0x8c24885ab006a 0x41401381df011a) (w 0x1244007825d0966 0x15604d80210046 0x15202dc65701a5 0x12cc01381df0016))) (q (q (w 0x26c010800f04ba 0x197202ac0230922 0x156010805500f6 0xfa026c04d012d) (w 0x11ec0fd8a5702ca 0x5140a081c50636 0x84226804d02ea 0x25a01fc055001e)) (q (w 0xa7c6cb406180aa 0x13404081c5002e 0x1840078055089a 0x1d3200bc021007e) (w 0x722010c75d03ee 0xd200bc00f002e 0xab401fc5ab0a62 0x8c025813d0226)))) (q (q (q (w 0x1802026c00f002e 0x1c452b40559202 0x1244007804903be 0x12600b804d0046) (w 0x1d3c026c4051415 0xd433b874d0d8a 0x1afc02686ea80c3 0x4f408980610dd2)) (q (w 0x1c42d580350096 0x8c248802703be 0x8e00b800f0092 0x8601a86770041) (w 0x1c4078837103bd 0x1240118a570cba 0x3c0e48017001e 0x212404881348047))) (q (q (w 0x9e038804f0352 0xf40d280ad0071 0x4cc02f804505d2 0x9c00080110076) (w 0x117400b88a50336 0xf9201cc023001e 0x19c07f83950866 0xee09c807d01ba)) (q (w 0x9c01d85ab0071 0x8c00b800f08ba 0x59c10f80428073 0x1cec26b824b048a) (w 0x1174013803b0072 0x9e0118017001e 0xc6c00c861d0081 0xfc12680528073))))) (q (q (q (q (w 0xe400c861d01ca 0x5c0898023004e 0x24044e04027801e 0xc1201cc00100b6) (w 0x67a01dc0e50022 0x1f406e855513ae 0xec10580110296 0x117422681130336)) (q (w 0x14441ae403b801e 0xd401086eb128a 0x44c00c803b0b56 0x3c0118027002e) (w 0x295c093811c8033 0x8c00b800f08ba 0x16b400781c90032 0x5e007859f001e))) (q (q (w 0x26c00cc1970391 0x202010c017001e 0x7bc0f2808904fe 0x72400780170042) (w 0x20c0d34021801e 0x18c01b800f0136 0x3c0108019002e 0x4121400f802e)) (q (w 0x3a00cc00f002f 0xb5c13a40218486 0x194218402384f6 0x1b443d187b10d22) (w 0x20e429e83fb0dde 0x12cc2ce87830122 0x14240cc89530a36 0x3c28b800f0032)))) (q (q (q (w 0x9c0528516804f 0x9e00c8509001e 0x28da014c2dd0051 0x35c2368633065a) (w 0x203c01181230f62 0x160c01487a302be 0x14f438987bd0fba 0x3043304023801e)) (q (w 0x1acc381820d031a 0x1a4413c8035019a 0x205462d818305d6 0x17c118822f00ca) (w 0x325c16e81d50046 0x20e429e8a2b0fb6 0x14240cc8027001e 0x3bc00781b30032))) (q (q (w 0x9e0078517001e 0xdea014c099001d 0x1a4201dc3e707f6 0x203a01ec06519ee) (w 0xa464b803d00d2 0x640138199001e 0x145c00781b30a12 0x6600780ef001e)) (q (w 0x64013c0290715 0xf62e785748033 0x121a00cc0010031 0xf843d883b108da) (w 0x19434887a307f6 0x3c4a5815d00be 0x15b44a5403f8fba 0x1bbc007803f0462)))))) (q (q (q (q (q (w 0x14201fc0211072 0x141c0e24041835a 0xfec64e85f30082 0x3c1298691049a) (w 0xfe0108019007e 0x6401f81ed0389 0xfc28d80f4807f 0x1f6a01fc0210032)) (q (w 0x8a020c03f1af6 0x1041288839045e 0xfc3ed86ef001e 0xe0c1ff82e48047) (w 0x254c28d81371896 0x1f6c16e80230022 0x6b4284800f007e 0x3c04c80210032))) (q (q (w 0x3c28b800f01de 0xf401380218002 0x52410440238042 0xa14001808b056e) (w 0x8c008810114a6 0x8400c81b1001e 0x1ec2001c00f002e 0xf843d183b11302)) (q (w 0x17c032869107f6 0x44c00787dd0af2 0x6cc00780990006 0x40078243001e) (w 0x3f41458030802f 0x11fc275839b016e 0x107c28c845106fa 0x2ec2ff85fb078e)))) (q (q (q (w 0x3c4a9851b10be 0x3c12180198a12 0x15a400080170006 0x1e343d94003801e) (w 0x14ec117859f1256 0x5e001800f09b2 0x5c010c153101d 0x187400780070006)) (q (w 0x1c0378754800f 0x8ec7084007801e 0x1bca00bc00702aa 0x5e00780170bce) (w 0xa011c59f0005 0xe8c02340278b56 0x8c00b800f0002 0x442ca89988063))) (q (q (w 0x30541d68c4906fa 0x8ec28d8699100e 0x5542b6805f00ca 0x8c01380350062) (w 0xc003800f002e 0x5e2f3800e8023 0x161423380cf0bfd 0x146c3a6874f1152)) (q (w 0x1c00b87570063 0x4400185ab0046 0x460108002800f 0x5e0008025001d) (w 0x1ed42d58e2d0e09 0x167c17785370f4e 0xc0038017001e 0x1e746b887aa802f))))) (q (q (q (q (w 0xf841d88c048043 0x8e032805f0076 0x10140118d7b07a1 0x9c01a859f0042) (w 0x3c00882ef045e 0xc00380170002 0x1bac6ac81168023 0x1b9c00180070df2)) (q (w 0x4600886e9004e 0x1d3c3a68d590501 0x442d580350eba 0x16b4001c003000e) (w 0x462d78002800f 0xa00bc5a30005 0x1c00d40218422 0x3c010853d002e))) (q (q (w 0xe0018011037a 0xc00783a308a9 0x24411440078002 0x23c283855e8023) (w 0x7c0a7800b0116 0x1c408d8c151912 0x280c1fd83dd07c6 0x41fd83dd0762)) (q (w 0x2e540b9843b080a 0x1c0c0d780110aea 0x1ac07082ef0146 0x167c1fd8cd5001e) (w 0x101432e8a5700ba 0xc0b980070876 0x3c00180330b5a 0x28c00880b88017)))) (q (q (q (w 0x1bdc21f85111072 0x295c00780010b3e 0x1bac0018173000e 0x3c0d985ad0016) (w 0x652001c0010016 0x543da4007833a 0x14dc051801304da 0xf9c07483468017)) (q (w 0x67401a8b2513b2 0xc0ca818b0b56 0x2c92008c7b50b5a 0x164098882b109e) (w 0x9b413887b50022 0x3c17785370026 0x2c17740118006 0x2e001800f0022))) (q (q (w 0x1e001818b000d 0xf541fd831b0691 0x6428d80051212 0x2146198001001e) (w 0xfcc1d340018006 0x1a008c9090722 0x2d22009c00301ee 0xbbc00780130b56)) (q (w 0x5605f81c68027 0x167c00782ef0a7a 0x30541a440178006 0x294c2ff800d0636) (w 0x39c00b880d0a36 0x36005859f001e 0x343a7823b0f71 0x26aa006c00b0b3e))))))) (q (q (q (q (q (q (w 0x350a00ac599002a 0x2f6455689ab0b62 0x14f400a8a9d19a6 0x240446786cc802b) (w 0x1eec10d86af19a6 0x3400a874f0f72 0xbbc30580030b3e 0x13aa006c035001e)) (q (w 0x2fc3c44015800a 0x543ee846d0b0a 0x1c00687a30f62 0xbbc29e800b0006) (w 0x1e0098035001e 0x24ac3f1843f0169 0x2d2447e87550b3e 0x14ec0098035000e))) (q (q (w 0x1ec2003c00f05de 0x14f42d185ad01b2 0x2ca4003800f05de 0x49443540078006) (w 0x254c39485ab0b3e 0x6a40d386610ce6 0x37c0d0819d034a 0x360018063006e)) (q (w 0x342d581bd0001 0xbbc007853d0a76 0xd401c80070016 0x44c2cf85ab037a) (w 0x14ec003800d00b2 0x2c177800f0a7a 0x21b44a440018006 0x1b4421385af0032)))) (q (q (q (w 0x1e42009c00300b2 0x1b4423780131382 0x44c00087a30f62 0x3c29e800700b2) (w 0x2c00182ef0c16 0x40088b488003 0x1c01b800d010a 0x3c177853d0a76)) (q (w 0xac2000c00b0006 0x1e40c3859719a6 0x7c40b4816b003a 0x1a74601802e800f) (w 0x40038059030e 0xe15580018006 0x2aa005c00106a5 0x40e4400d8002))) (q (q (w 0x4e06885648023 0x4c3ae820506bd 0x25c02f85b48027 0x1ada00ac00f02de) (w 0x2fb420340178d02 0x1a043ab86b70fd2 0x3c0018aad006a 0x34008800106a6)) (q (w 0x6e29e81788033 0xb9412682eb0eb5 0x1bda00ec51b039e 0x1a2a00fc6e10476) (w 0xfec348868d0036 0xfec172401b803a 0x31d400d86bb0cf2 0xa6401a851b003e))))) (q (q (q (q (w 0x640068005155a 0x41a9800f0022 0x6620481da800b 0x45411b8b1d1b55) (w 0x6e0078b49013a 0x1a943a681790e9d 0x640078b490036 0x140078b49006a)) (q (w 0xd4c001800d0022 0x20e2002c05d0002 0x156416440198ab2 0x3c19581828037) (w 0x51c41c800106a6 0xc0088aad000a 0x14009800106a6 0xa32009c00106a6))) (q (q (w 0x14f43a986b301a2 0xd4c008800f0026 0x6400740138002 0x4c00ccbc10002) (w 0x1fa2002c05d000a 0x2ab434087d70302 0xd400780030022 0x5c0008353001a)) (q (w 0xd4c0018aad001e 0xf3434c40138002 0x8ec35d40178476 0x1400781f5002e) (w 0x4e00980110006 0x7d434181030e9d 0x1a943ad86810eae 0x2ab4002800f0026)))) (q (q (q (w 0x41a980110006 0xd4c02b80348027 0x409e82790156 0xd4c0018aad187e) (w 0x2d2441c80130002 0x5e008800f0026 0x20e400083531451 0x3c0098b49002e)) (q (w 0x60409d40138022 0x3401a844b0832 0xd4c0088003001e 0x1f6a00bc0130002) (w 0x1e8a00ec00f0132 0x6043d887dd1566 0x740068035001e 0x440018013002e))) (q (q (w 0x5c39a800106a6 0x1d3a00bc011001e 0x1d7429e894f02c6 0x5c35287530eb6) (w 0xd4c0088003001e 0x1a72009c0130002 0x14009800700b2 0x3c0048676800b)) (q (w 0x23b4004c0e10002 0x3c12a87db1932 0x9b400680351a62 0x4e00780030022) (w 0xfa430084690545 0xd4454838907da 0x1d4c3ad84e1001a 0x4009874f0e9a)))))) (q (q (q (q (q (w 0x178c0018011001e 0x4e00780030ace 0x1f5c01a80090ad9 0x437980ab0eae) (w 0x1f6c09d80288013 0x9b40a3800f1a62 0x440048013001e 0x1a62004c00b0006)) (q (w 0x4e12682530be6 0x1a6402f83fb0399 0x14f40098be311da 0x4e28d87db1932) (w 0x8ec001800d0061 0xc008800f0026 0x24001801f0012 0x125c20087ac8013))) (q (q (w 0x26bc07082dd06aa 0xde2009c56b0276 0x3401a80130052 0x6400180090022) (w 0x17fa004c00b0012 0x1772009c51b0202 0x3840bf82dd0022 0xc615817300d6)) (q (w 0x1bba00bc00f0012 0x5c5f286eb0e5a 0xc615801308aa 0x1ac0008a570122) (w 0x6a004c00902e6 0x40078009002e 0x28a441c40098016 0x1764015813c8027)))) (q (q (q (w 0x3c5a488391b56 0x4c00180110012 0x44004800f1692 0x9e40088d7e8027) (w 0x20e4370800f027a 0x400785590012 0x2c00180130dee 0x4c444d866a8013)) (q (w 0xba005c1891806 0x2a003c007086a 0x1bfc337814d0e5a 0x5ac0f880df0cc2) (w 0x1460180bf00f2 0x672009c0110012 0x1400a809701c6 0xeba00ac001005a))) (q (q (w 0x1ccc36c86990c52 0xfc469b8680802f 0x30843a74017802e 0x3401a80170033) (w 0x3c001801303a6 0x2fec3f4401b8012 0x4c00d87570d2a 0x28a2009c003001e)) (q (w 0x4f46d58237163a 0x2e00580048037 0x4ec0a382dd08b1 0x24005824304aa) (w 0x44009800f04da 0x16421a80148017 0x5c1104015800a 0xd403f80150032))))) (q (q (q (w 0xc005870d0156 0x3c13680090002 0x9b421540038022 0x3c00180130022) (w 0xe0048005000e 0xe4c0d380950a9d 0x3241fd81f10c5e 0x2fc03c861503d6)) (q (w 0x4400480051806 0x1034240400b8006 0x4e000800f124a 0x312c18d8349001d) (w 0x74c00580131552 0xc00080090556 0x6c41c40038022 0x3c15580031692))) (q (q (w 0x152001c0110002 0x4ec2b58253002a 0x2c007860b1b6e 0x1fc01a80010556) (w 0x240088003001a 0x2fec348400d9072 0x3429e87530fb6 0x44000800f0556)) (q (w 0x2d24215400b8016 0x4400780030016 0xd4c0048005000e 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h32 h80 h95 h96 h97 h103 h109 h112 h123 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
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
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1065,(R Z2063 u112 112),(R Z3229 u128 128)⟩,⟨(R u103 Z342 103),Z1260,(R u63 Z2385 63),Z3900⟩,⟨Z564,(R Z1470 u157 157),(R Z2722 u181 181),Z3985⟩,⟨Z788,(R Z1768 u39 39),Z2965,Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1115 82),(R u98 Z2161 98),(R u63 Z3269 63)⟩,⟨(R Z404 u80 80),(R u18 Z1297 18),Z2513,Z3921⟩,⟨Z632,(R u32 Z1503 32),Z2787,Z4012⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R u127 (R u123 Z3050 123) 127),(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),Z1161,Z2230,Z3496⟩,⟨Z489,(R (R Z1364 u59 59) u155 155),Z2613,Z3942⟩,⟨(R Z695 u142 142),(R Z1548 u96 96),Z2859,Z4031⟩,⟨Z949,(R u34 Z1911 34),(R u123 Z3101 123),Z4143⟩⟩,⟨⟨Z302,Z1211,(R Z2299 u173 173),Z3765⟩,⟨Z531,Z1404,Z2652,Z3964⟩,⟨(R Z749 u143 143),(R (R u32 Z1629 32) u160 160),(R (R Z2910 u119 119) u128 128),Z4054⟩,⟨(R u82 Z1007 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R u63 Z3140 63),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1072,Z2100,(R u63 Z3236 63)⟩,⟨(R u103 Z346 103),Z1268,(R u63 Z2398 63),Z3907⟩,⟨(R Z613 u80 80),Z1479,Z2745,Z3996⟩,⟨Z792,(R u103 Z1779 103),Z2992,(R Z4114 u109 109)⟩⟩,⟨⟨Z139,Z1129,Z2181,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R Z2539 u97 97),Z3926⟩,⟨Z645,(R u32 Z1513 32),Z2800,Z4016⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),(R u127 (R u123 Z3057 123) 127),(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),Z2242,Z3559⟩,⟨Z498,(R u123 Z1376 123),(R (R Z2620 u59 59) u179 179),Z3950⟩,⟨Z706,(R u63 (R u32 Z1562 32) 63),(R Z2880 u184 184),Z4036⟩,⟨Z961,(R u98 Z1937 98),Z3112,Z4147⟩⟩,⟨⟨Z317,Z1218,Z2330,Z3816⟩,⟨Z543,Z1423,Z2679,(R Z3971 u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2919,Z4058⟩,⟨(R u82 Z1012 82),Z2025,(R Z3198 u190 190),Z4163⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1081 18),Z2117,(R u63 Z3244 63)⟩,⟨Z383,Z1280,(R Z2456 u176 176),Z3912⟩,⟨(R Z617 u80 80),(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4004⟩,⟨(R u32 Z796 32),(R u103 Z1791 103),Z3004,Z4118⟩⟩,⟨⟨Z185,Z1148,(R (R Z2196 u59 59) u171 171),Z3324⟩,⟨(R u65 Z443 65),(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨Z652,Z1532,Z2805,Z4023⟩,⟨(R u82 Z910 82),Z1852,(R u123 Z3068 123),(R Z4135 u112 112)⟩⟩,⟨⟨Z244,(R u32 Z1187 32),Z2258,Z3633⟩,⟨Z518,(R u123 Z1387 123),(R u123 Z2629 123),Z3955⟩,⟨(R Z719 u80 80),(R u63 Z1569 63),Z2897,Z4043⟩,⟨Z967,(R u98 Z1944 98),(R u63 Z3126 63),Z4151⟩⟩,⟨⟨Z331,(R Z1230 u96 96),Z2339,Z3848⟩,⟨Z547,Z1440,Z2692,Z3976⟩,⟨Z779,(R u98 Z1735 98),(R (R Z2935 u59 59) u185 185),Z4062⟩,⟨Z1046,Z2031,Z3220,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1103 82),(R u98 Z2154 98),(R u63 Z3265 63)⟩,⟨(R Z400 u80 80),Z1287,(R Z2461 u176 176),Z3916⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),Z2776,Z4008⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z3013,Z4122⟩⟩,⟨⟨(R u1 Z200 1),(R Z1154 u151 151),Z2223,Z3488⟩,⟨(R u65 Z452 65),Z1337,(R u98 (R u82 Z2587 82) 98),Z3937⟩,⟨(R Z669 u109 109),Z1536,(R u63 Z2817 63),Z4027⟩,⟨Z917,Z1888,(R (R Z3094 u59 59) u188 188),(R Z4139 u112 112)⟩⟩,⟨⟨Z288,(R u32 Z1197 32),(R Z2270 u112 112),Z3642⟩,⟨Z525,(R u32 Z1399 32),Z2636,Z3959⟩,⟨(R Z723 u80 80),(R u32 Z1607 32),(R (R Z2906 u119 119) u128 128),Z4047⟩,⟨(R u82 Z997 82),(R u103 Z1991 103),(R u63 Z3136 63),Z4155⟩⟩,⟨⟨(R u103 Z335 103),Z1235,Z2374,Z3895⟩,⟨Z555,(R Z1446 u96 96),Z2699,Z3980⟩,⟨Z784,(R u98 Z1740 98),(R u123 Z2942 123),(R Z4083 u109 109)⟩,⟨Z1057,(R u103 Z2044 103),(R (R Z3224 u125 125) u128 128),Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1069,Z2064,(R u63 Z3232 63)⟩,⟨Z343,Z1262,(R u63 Z2388 63),Z3901⟩,⟨Z565,(R Z1471 u157 157),(R Z2726 u181 181),Z3986⟩,⟨(R u32 Z789 32),(R Z1769 u39 39),Z2966,Z4097⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1120 82),(R u98 Z2163 98),(R u63 Z3270 63)⟩,⟨(R Z405 u80 80),(R u18 Z1303 18),Z2525,Z3922⟩,⟨Z633,(R u32 Z1504 32),Z2788,Z4013⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R u127 (R u123 Z3051 123) 127),(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1167,Z2233,Z3517⟩,⟨Z491,(R (R Z1366 u59 59) u155 155),(R (R Z2615 u59 59) u179 179),Z3943⟩,⟨Z702,(R Z1552 u96 96),Z2862,Z4032⟩,⟨Z950,(R u34 Z1917 34),(R u123 Z3105 123),Z4144⟩⟩,⟨⟨Z305,Z1212,(R Z2300 u173 173),Z3771⟩,⟨Z539,(R u32 Z1407 32),Z2655,Z3965⟩,⟨Z761,(R (R u32 Z1630 32) u160 160),(R Z2911 u128 128),(R Z4055 u109 109)⟩,⟨(R u82 Z1008 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3177,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1074,(R (R Z2111 u97 97) u109 109),(R u63 Z3238 63)⟩,⟨Z347,Z1271,(R u63 Z2401 63),(R Z3908 u109 109)⟩,⟨(R Z614 u80 80),Z1481,(R (R Z2747 u119 119) u125 125),(R Z3997 u109 109)⟩,⟨(R u32 Z793 32),Z1781,Z2997,(R Z4115 u112 112)⟩⟩,⟨⟨Z172,Z1133,(R (R Z2191 u59 59) u171 171),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨Z646,(R u32 Z1514 32),Z2801,Z4017⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R u127 (R u123 Z3061 123) 127),(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),Z2252,Z3560⟩,⟨(R Z510 u66 66),Z1381,(R u123 Z2622 123),(R Z3951 u109 109)⟩,⟨Z707,(R u63 (R u32 Z1563 32) 63),(R Z2881 u184 184),Z4039⟩,⟨Z962,(R u98 Z1938 98),Z3113,Z4148⟩⟩,⟨⟨Z328,Z1224,Z2331,Z3820⟩,⟨Z544,Z1424,Z2680,(R Z3972 u112 112)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2930,Z4059⟩,⟨Z1021,Z2026,(R Z3199 u190 190),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1082 18),(R u98 Z2145 98),(R u63 Z3245 63)⟩,⟨Z389,Z1282,(R Z2458 u176 176),Z3913⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4005⟩,⟨(R u32 Z797 32),(R Z1796 u97 97),Z3007,Z4119⟩⟩,⟨⟨Z186,(R Z1150 u151 151),(R u123 Z2204 123),Z3325⟩,⟨(R u65 Z446 65),(R u82 Z1331 82),(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨Z656,Z1533,(R u63 Z2808 63),(R Z4024 u109 109)⟩,⟨(R u82 Z912 82),(R Z1875 u39 39),Z3071,(R Z4136 u112 112)⟩⟩,⟨⟨Z262,(R u32 Z1190 32),Z2259,Z3635⟩,⟨Z519,(R Z1388 u95 95),Z2630,Z3956⟩,⟨(R Z720 u80 80),(R u63 Z1571 63),Z2898,Z4044⟩,⟨Z969,(R u98 Z1948 98),(R u63 Z3127 63),Z4152⟩⟩,⟨⟨Z332,(R Z1232 u96 96),Z2341,Z3854⟩,⟨Z548,(R Z1442 u96 96),Z2693,Z3977⟩,⟨(R u32 Z780 32),(R u98 Z1736 98),(R (R Z2938 u59 59) u185 185),Z4063⟩,⟨Z1048,(R u103 Z2040 103),Z3221,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1107 82),(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨(R Z401 u80 80),Z1288,Z2488,Z3917⟩,⟨Z628,Z1500,Z2781,Z4009⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z3015,Z4123⟩⟩,⟨⟨(R u1 Z205 1),(R Z1155 u151 151),Z2224,Z3491⟩,⟨Z455,Z1341,Z2594,Z3938⟩,⟨(R Z670 u109 109),Z1545,(R u63 Z2821 63),Z4028⟩,⟨Z926,(R u103 Z1894 103),(R (R Z3096 u59 59) u188 188),(R Z4140 u112 112)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1199 32),Z2283,Z3661⟩,⟨Z528,(R u32 Z1400 32),(R u123 Z2640 123),Z3960⟩,⟨Z724,(R u32 Z1617 32),(R (R Z2907 u119 119) u128 128),Z4048⟩,⟨(R u82 Z998 82),(R u103 Z1997 103),(R u63 Z3137 63),Z4156⟩⟩,⟨⟨(R u103 Z336 103),Z1239,Z2375,Z3896⟩,⟨Z556,Z1447,Z2700,Z3981⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),(R u123 Z2952 123),(R Z4085 u112 112)⟩,⟨Z1058,(R u103 Z2047 103),(R (R Z3225 u125 125) u128 128),Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1070,Z2076,(R u63 Z3234 63)⟩,⟨(R u103 Z344 103),Z1264,(R u63 Z2392 63),Z3902⟩,⟨Z601,(R Z1473 u157 157),Z2732,Z3991⟩,⟨Z790,(R u103 Z1777 103),Z2990,Z4099⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1121 82),Z2166,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z406,(R u82 Z1316 82),(R Z2537 u97 97),Z3923⟩,⟨Z634,Z1510,Z2793,Z4014⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),(R u127 (R u123 Z3055 123) 127),(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1177 u95 95) u119 119),Z2235,Z3521⟩,⟨Z495,(R (R Z1367 u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z3944⟩,⟨Z704,(R u63 (R u32 Z1557 32) 63),Z2866,Z4033⟩,⟨Z951,(R u98 Z1932 98),(R u123 Z3106 123),Z4145⟩⟩,⟨⟨Z308,Z1214,(R Z2302 u173 173),Z3773⟩,⟨Z541,(R u32 Z1412 32),Z2656,Z3967⟩,⟨(R (R Z771 u80 80) u95 95),(R (R u32 Z1631 32) u160 160),Z2912,(R Z4056 u112 112)⟩,⟨(R u82 Z1009 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3184,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1076,(R (R Z2112 u97 97) u109 109),(R u63 Z3239 63)⟩,⟨Z353,Z1273,Z2446,(R Z3909 u112 112)⟩,⟨Z615,Z1490,(R (R Z2748 u119 119) u125 125),(R Z3998 u109 109)⟩,⟨(R u32 Z794 32),(R u103 Z1789 103),Z2998,Z4116⟩⟩,⟨⟨Z175,Z1136,(R (R Z2193 u59 59) u171 171),Z3317⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),(R Z3930 u109 109)⟩,⟨Z647,(R u32 Z1515 32),Z2802,Z4018⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R u127 (R u123 Z3062 123) 127),(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1182,Z2253,Z3613⟩,⟨Z512,(R u123 Z1382 123),Z2624,(R Z3952 u112 112)⟩,⟨Z715,(R u63 Z1566 63),(R Z2883 u184 184),(R Z4040 u109 109)⟩,⟨Z964,(R u98 Z1942 98),(R Z3123 u128 128),Z4149⟩⟩,⟨⟨Z329,Z1227,Z2332,Z3823⟩,⟨Z545,Z1428,Z2690,Z3974⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u59 59) u185 185),Z4060⟩,⟨Z1023,Z2028,(R Z3200 u190 190),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1083 18),(R u98 Z2148 98),(R u63 Z3246 63)⟩,⟨Z391,Z1285,(R Z2459 u176 176),Z3914⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),Z2753,Z4006⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z3010,Z4120⟩⟩,⟨⟨(R Z190 u66 66),(R Z1151 u151 151),(R u123 Z2216 123),Z3327⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨Z658,Z1534,(R u63 Z2811 63),(R Z4025 u112 112)⟩,⟨(R u82 Z914 82),(R u103 Z1881 103),(R (R Z3092 u59 59) u188 188),(R Z4137 u112 112)⟩⟩,⟨⟨Z275,(R u32 Z1191 32),Z2265,Z3639⟩,⟨Z522,Z1394,(R u123 Z2634 123),Z3957⟩,⟨(R Z721 u80 80),(R u63 Z1572 63),Z2901,Z4045⟩,⟨Z970,(R u103 Z1985 103),(R u63 Z3128 63),Z4153⟩⟩,⟨⟨(R u103 Z333 103),(R Z1233 u96 96),Z2343,Z3866⟩,⟨Z550,(R Z1443 u96 96),Z2696,Z3978⟩,⟨Z781,(R u98 Z1737 98),(R u123 Z2940 123),Z4064⟩,⟨Z1051,(R u103 Z2041 103),Z3222,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1109 82),(R u98 Z2158 98),(R u63 Z3267 63)⟩,⟨Z402,(R u18 Z1290 18),Z2499,Z3918⟩,⟨Z630,(R u32 Z1501 32),Z2782,Z4010⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),(R u127 (R u123 Z3045 123) 127),(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z1156,Z2228,Z3493⟩,⟨Z486,Z1349,Z2600,Z3939⟩,⟨Z671,Z1546,(R u63 Z2824 63),Z4029⟩,⟨Z935,(R (R Z1903 u97 97) u109 109),(R u123 Z3099 123),Z4141⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1200 32),Z2286,Z3670⟩,⟨Z529,(R u32 Z1401 32),(R Z2643 u119 119),Z3962⟩,⟨(R Z747 u143 143),(R (R u32 Z1627 32) u160 160),(R Z2908 u119 119),Z4049⟩,⟨(R u82 Z999 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3138 63),Z4157⟩⟩,⟨⟨Z340,Z1248,(R (R Z2376 u109 109) u112 112),Z3897⟩,⟨Z557,Z1457,Z2716,Z3982⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2953 123),Z4091⟩,⟨Z1063,Z2053,(R (R Z3226 u125 125) u128 128),Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1071,Z2094,(R u63 Z3235 63)⟩,⟨(R u103 Z345 103),Z1267,(R u63 Z2394 63),Z3904⟩,⟨(R Z612 u80 80),Z1478,Z2736,Z3995⟩,⟨(R u32 Z791 32),(R u103 Z1778 103),Z2991,Z4101⟩⟩,⟨⟨(R u65 Z130 65),Z1126,Z2170,(R u63 Z3272 63)⟩,⟨(R u1 Z420 1),(R u82 Z1319 82),(R Z2538 u97 97),Z3924⟩,⟨Z638,(R u32 Z1512 32),Z2794,Z4015⟩,⟨(R u82 Z902 82),(R u98 Z1838 98),(R u127 (R u123 Z3056 123) 127),(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),Z2240,Z3525⟩,⟨Z497,(R u123 Z1371 123),(R (R Z2619 u59 59) u179 179),Z3945⟩,⟨Z705,(R u63 (R u32 Z1560 32) 63),Z2869,Z4034⟩,⟨Z960,(R u98 Z1936 98),Z3111,Z4146⟩⟩,⟨⟨Z314,Z1215,Z2329,Z3813⟩,⟨Z542,(R u32 Z1413 32),Z2678,Z3970⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 (R u1 Z1663 1) 34),Z2918,Z4057⟩,⟨(R u82 Z1011 82),Z2011,Z3187,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1077 18),(R (R Z2115 u97 97) u109 109),(R u63 Z3240 63)⟩,⟨Z382,Z1274,Z2448,Z3911⟩,⟨(R Z616 u80 80),(R Z1494 u95 95),(R Z2749 u119 119),(R Z4000 u112 112)⟩,⟨Z795,(R u103 Z1790 103),Z3003,Z4117⟩⟩,⟨⟨Z184,Z1139,(R (R Z2195 u59 59) u171 171),Z3318⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112)⟩,⟨Z650,(R u32 Z1516 32),Z2804,Z4020⟩,⟨(R u82 Z909 82),Z1850,(R u127 (R u123 Z3063 123) 127),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1184 32),Z2257,Z3632⟩,⟨Z515,(R u123 Z1383 123),(R u123 Z2628 123),Z3954⟩,⟨(R Z718 u80 80),(R u63 Z1568 63),(R Z2884 u184 184),(R Z4041 u112 112)⟩,⟨Z965,(R u98 Z1943 98),(R u63 Z3125 63),Z4150⟩⟩,⟨⟨(R u103 Z330 103),(R Z1229 u96 96),Z2333,Z3825⟩,⟨Z546,Z1436,Z2691,Z3975⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R (R Z2934 u59 59) u185 185),Z4061⟩,⟨Z1038,Z2029,(R Z3201 u190 190),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1094 18),(R u98 Z2151 98),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z395,Z1286,(R Z2460 u176 176),Z3915⟩,⟨Z621,(R Z1498 u125 125),Z2755,Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z3012,Z4121⟩⟩,⟨⟨Z194,(R Z1153 u151 151),(R Z2218 u111 111),Z3328⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨(R Z666 u109 109),Z1535,(R u63 Z2815 63),Z4026⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1882 103),(R (R Z3093 u59 59) u188 188),(R Z4138 u112 112)⟩⟩,⟨⟨Z287,(R u32 Z1196 32),Z2269,Z3641⟩,⟨Z524,(R u32 Z1395 32),(R u123 Z2635 123),Z3958⟩,⟨Z722,(R u63 Z1573 63),Z2904,Z4046⟩,⟨(R u18 Z981 18),(R u103 Z1988 103),(R u63 Z3135 63),Z4154⟩⟩,⟨⟨Z334,(R Z1234 u96 96),Z2345,Z3868⟩,⟨Z551,(R Z1445 u96 96),Z2697,Z3979⟩,⟨(R u32 Z783 32),(R u98 Z1739 98),(R u123 Z2941 123),Z4081⟩,⟨Z1053,(R u103 Z2043 103),Z3223,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1113 82),(R u98 Z2160 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R Z403 u80 80),(R u18 Z1293 18),Z2511,Z3919⟩,⟨Z631,(R u32 Z1502 32),Z2783,Z4011⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),(R u127 (R u123 Z3049 123) 127),(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),Z1158,Z2229,Z3495⟩,⟨Z488,(R (R Z1363 u59 59) u155 155),Z2607,Z3940⟩,⟨Z674,(R Z1547 u96 96),(R Z2829 u39 39),Z4030⟩,⟨Z948,(R u34 Z1906 34),(R u123 Z3100 123),Z4142⟩⟩,⟨⟨Z300,(R u32 Z1202 32),(R Z2297 u173 173),Z3756⟩,⟨Z530,Z1403,Z2647,Z3963⟩,⟨(R Z748 u143 143),(R (R u32 Z1628 32) u160 160),(R (R Z2909 u119 119) u128 128),Z4051⟩,⟨(R u82 Z1000 82),(R (R u103 Z2006 103) u111 111),(R u63 Z3139 63),Z4158⟩⟩,⟨⟨(R u103 Z341 103),Z1251,(R (R Z2377 u109 109) u112 112),Z3899⟩,⟨Z562,(R Z1469 u157 157),(R Z2721 u181 181),Z3984⟩,⟨(R u32 Z787 32),Z1746,(R Z2963 u125 125),Z4093⟩,⟨Z1064,Z2056,(R (R Z3227 u125 125) u128 128),Z1064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
