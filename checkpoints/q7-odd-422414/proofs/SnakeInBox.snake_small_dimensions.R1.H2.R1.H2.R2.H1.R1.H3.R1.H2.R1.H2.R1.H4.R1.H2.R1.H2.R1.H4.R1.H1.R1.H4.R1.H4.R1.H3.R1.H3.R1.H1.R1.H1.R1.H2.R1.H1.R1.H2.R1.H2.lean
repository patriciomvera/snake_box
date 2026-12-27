import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1126003273486385306) (lf 127008828350631) (lf 16643981336)) (node (lf 10537361547) (lf 1630279) (lf 132507192107217) (lf 15369453626)) (node (lf 11879653513) (lf 53331750412305) (lf 136904835801273) (lf 126458870415456)) (node (lf 132503030833297) (lf 53332555817045) (lf 8658067521) (lf 132503030833297))) (node (node (lf 11476787339) (lf 139100906021045) (lf 136904835915977) (lf 136349911810076)) (node (lf 990895282651824268) (lf 13490512009) (lf 4501537042520553046098) (lf 133053792796736)) (node (lf 837764100167843978) (lf 132505178546321) (lf 8255266875) (lf 133056342933606)) (node (lf 16308986035) (lf 1135028616360984732) (lf 3162419) (lf 16308986035))) (node (node (lf 43433863553039) (lf 4362592303) (lf 68727060930637) (lf 15435874339)) (node (lf 811043) (lf 1679437) (lf 68727597867123) (lf 16913031292)) (node (lf 97318524510375) (lf 14564368595) (lf 139105067180221) (lf 97318524510375)) (node (lf 1515699) (lf 123709890961617) (lf 85771570872336) (lf 1515699))) (node (node (lf 792713258540826760) (lf 811075) (lf 7449960527) (lf 11677769774)) (node (lf 1368103) (lf 4058707078566841499718) (lf 9298276040562678857908) (lf 15435874390)) (node (lf 62126769446959) (lf 53332287348761) (lf 1007735) (lf 62126769446959)) (node (lf 136902151184565) (lf 1876195) (lf 138548129792016) (lf 136902151184565)))) (node (node (node (lf 2617368583) (lf 35738222026797) (lf 1071984270166769830) (lf 102265050841116)) (node (lf 102265051635850) (lf 56630151012359) (lf 132507057856721) (lf 133053390143546)) (node (lf 15637749897) (lf 123709085573325) (lf 1121530463204868280) (lf 136354475212896)) (node (lf 132504104607889) (lf 68725718605853) (lf 8657969249) (lf 132504104607889))) (node (node (lf 13624500363) (lf 106115557138589) (lf 136904835670185) (lf 12482723875)) (node (lf 35736342732825) (lf 15638143177) (lf 138005152948451) (lf 13826023502)) (node (lf 15906218155) (lf 8855446076609772716176) (lf 16846315707) (lf 16241279082)) (node (lf 7852171315) (lf 6376087639) (lf 3293509) (lf 7852171315))) (node (node (lf 13892722831) (lf 4722659250934311747616) (lf 139104396091565) (lf 16241279011)) (node (lf 1859747) (lf 15906480331) (lf 112434528969722038816768052) (lf 13825253454)) (node (lf 131403519221927) (lf 16443449557) (lf 139104664395965) (lf 131403519221927)) (node (lf 1515577) (lf 15101264080) (lf 105562780467216) (lf 1515577))) (node (node (lf 936845489248256136) (lf 1859779) (lf 7449731119) (lf 131953073193006)) (node (lf 11745435815) (lf 114912858300615) (lf 7986896999) (lf 16643981398)) (node (lf 62126769446929) (lf 53332287234073) (lf 974959) (lf 62126769446929)) (node (lf 34638710399019) (lf 1892455) (lf 12482723864) (lf 34638710399019)))) (node (node (node (lf 11275468937) (lf 68723570860061) (lf 62129454243913) (lf 10469687324)) (node (lf 33537051025421) (lf 113263121064130) (lf 1085498367919587536) (lf 113262583201856)) (node (lf 58827831894059) (lf 132506252353743) (lf 8389615731) (lf 16107044965)) (node (lf 8855301943827497287824) (lf 123709890928797) (lf 3187075) (lf 8855301943827497287824))) (node (node (lf 112709673787531) (lf 139101174472861) (lf 9150666052578913616040) (lf 13825064995)) (node (lf 53330676293661) (lf 1663051) (lf 133605898215603) (lf 1597530)) (node (lf 12684992653) (lf 50033618214931) (lf 4722929499901061333052) (lf 136355548954736)) (node (lf 16443154611) (lf 53332555800657) (lf 3162467) (lf 16443154611))) (node (node (lf 113811198697611) (lf 106115557171377) (lf 1080994217999302828) (lf 102266258800686)) (node (lf 1482915) (lf 14027432077) (lf 139104664576213) (lf 131955220676686)) (node (lf 1071953480082866342) (lf 16443416725) (lf 1139548161054572732) (lf 1071953480082866342)) (node (lf 66524816023593) (lf 106994141352965631956762658) (lf 9664413712) (lf 66524816023593))) (node (node (lf 29139004497941) (lf 1745091) (lf 16040911055) (lf 105565599039546)) (node (lf 1035923583082487970) (lf 936862535504150670) (lf 66528440393785) (lf 1876058)) (node (lf 106114751783081) (lf 123159866671304) (lf 909375) (lf 106114751783081)) (node (lf 103916399648939) (lf 4353927054535982366758) (lf 704536) (lf 103916399648939)))) (node (node (node (lf 9597722763) (lf 106115557187757) (lf 108807751488355205353373736) (lf 126454307012636)) (node (lf 990878240020267148) (lf 7047028807) (lf 1085497268139327664) (lf 15369502784)) (node (lf 102815948431499) (lf 123709085556881) (lf 8255332459) (lf 16644874360)) (node (lf 63225878437907) (lf 139103053717661) (lf 3309861) (lf 63225878437907))) (node (node (lf 1171471) (lf 9298023808194401697964) (lf 4501501009324950503466) (lf 737315)) (node (lf 53330676293649) (lf 58829174300683) (lf 1099011914909499570) (lf 1597546)) (node (lf 4058562945784431853606) (lf 16242073794) (lf 139105067245805) (lf 138555109113976)) (node (lf 12685058197) (lf 4722803383716721393696) (lf 3342709) (lf 12685058197))) (node (node (lf 44533509529617) (lf 12953551024) (lf 7584211047) (lf 113261375242286)) (node (lf 1482925) (lf 1695823) (lf 136905641074869) (lf 737366)) (node (lf 1450033) (lf 531476438982516806) (lf 1056887) (lf 1450033)) (node (lf 16711622837) (lf 827491) (lf 9664544784) (lf 16711622837))) (node (node (lf 1269787) (lf 1745101) (lf 1974385) (lf 12482953274)) (node (lf 12416524455) (lf 1712209) (lf 4722911483302723125304) (lf 16241279066)) (node (lf 132504104607919) (lf 4501428942933745877018) (lf 2048238) (lf 132504104607919)) (node (lf 138001394393243) (lf 128108608643239) (lf 15435874328) (lf 138001394393243))))) (node (node (node (node (lf 1335435) (lf 1126002723126591642) (lf 1071984270166999238) (lf 16912449560)) (node (lf 12550643867) (lf 47834058006599) (lf 132507192074449) (lf 126456320278586)) (node (lf 15637815465) (lf 62127843434513) (lf 136905574121688) (lf 15033253984)) (node (lf 106114751733905) (lf 53332555817037) (lf 8658034801) (lf 106114751733905))) (node (node (lf 13624270987) (lf 103916399599773) (lf 136904835915945) (lf 138548935098396)) (node (lf 1269903) (lf 14564335817) (lf 4501537042520553046066) (lf 136352327729216)) (node (lf 1417261) (lf 132506252353681) (lf 8255135803) (lf 136354877866086)) (node (lf 1089973376486105250) (lf 6510338139) (lf 3326259) (lf 1089973376486105250))) (node (node (lf 9731956875) (lf 4228341807) (lf 68727060930605) (lf 15436374118)) (node (lf 1368227) (lf 7315497035) (lf 68727329415221) (lf 13825130574)) (node (lf 97318524510351) (lf 14832804051) (lf 139105067049149) (lf 97318524510351)) (node (lf 1515687) (lf 123709823844560) (lf 10939924496) (lf 1515687))) (node (node (lf 936828446616682632) (lf 1630403) (lf 7449960495) (lf 15369355310)) (node (lf 56628003282983) (lf 4058707078566841499662) (lf 8121147507) (lf 868438)) (node (lf 62125695688721) (lf 66526426882073) (lf 1007727) (lf 62125695688721)) (node (lf 136902151184553) (lf 1908965) (lf 10469212184) (lf 136902151184553)))) (node (node (node (lf 4765048839) (lf 35738222026781) (lf 1071983720075411622) (lf 105563585773596)) (node (lf 1286173) (lf 56630687883271) (lf 132507057856689) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 132505178595533) (lf 136904768684216) (lf 138553498501216)) (node (lf 7084346957107568115856) (lf 68725987057693) (lf 8657969217) (lf 7084346957107568115856))) (node (node (lf 7453250302387237781643) (lf 139101174472885) (lf 9150666052579048063176) (lf 12483584058)) (node (lf 53328528777241) (lf 14564270217) (lf 138005152948403) (lf 704579)) (node (lf 12685025453) (lf 1728595) (lf 138555311407290) (lf 16643981418)) (node (lf 7852204085) (lf 6376087631) (lf 3342661) (lf 7852204085))) (node (node (lf 113811198713999) (lf 4722659250934311682080) (lf 132507057627309) (lf 16241680498)) (node (lf 10773348927599370633250) (lf 13758980237) (lf 139104933028083) (lf 15369617486)) (node (lf 131403519221903) (lf 14564368533) (lf 139104127525053) (lf 131403519221903)) (node (lf 35737953542169) (lf 123709823844560) (lf 13087408144) (lf 35737953542169))) (node (node (lf 936845489248239752) (lf 11953940565911115726914) (lf 16175194343) (lf 133052584837166)) (node (lf 127005338443943) (lf 114912858300559) (lf 7986896983) (lf 16912449622)) (node (lf 106114751783085) (lf 66526963769369) (lf 974943) (lf 106114751783085)) (node (lf 4501284810151336230954) (lf 65427854647335) (lf 12885426200) (lf 4501284810151336230954)))) (node (node (node (lf 13422952585) (lf 68723839311901) (lf 62129454243881) (lf 10469720092)) (node (lf 121506572230797) (lf 1035941177416278210) (lf 1085498367919587504) (lf 12885606464)) (node (lf 58827026554891) (lf 123709085573265) (lf 8389615723) (lf 16108003440)) (node (lf 8855301943827363070096) (lf 139103322218701) (lf 3195139) (lf 8855301943827363070096))) (node (node (lf 95118293049483) (lf 139100905971869) (lf 59930564976683) (lf 13825761358)) (node (lf 35736342700049) (lf 58829174317131) (lf 1126034063570518226) (lf 15033983072)) (node (lf 15906349229) (lf 63228026183699) (lf 4722929499901061201980) (lf 138554572243056)) (node (lf 12685090997) (lf 53332555800609) (lf 3342691) (lf 12685090997))) (node (node (lf 13892968591) (lf 106115490054320) (lf 1135037413527748780) (lf 105564793733166)) (node (lf 1417385) (lf 15906611405) (lf 139104664576181) (lf 133054732320846)) (node (lf 1071953480082866318) (lf 65426915254343) (lf 1139548160517701820) (lf 1071953480082866318)) (node (lf 66524816023577) (lf 106994141370980030466244642) (lf 123154966773776) (lf 66524816023577))) (node (node (lf 14228553877) (lf 1679561) (lf 16040911023) (lf 12482797626)) (node (lf 1384489) (lf 1071971074416656526) (lf 66528440164409) (lf 15435874394)) (node (lf 97318524493969) (lf 136354006204616) (lf 778303) (lf 97318524493969)) (node (lf 103916399648923) (lf 4353927053985891008550) (lf 737304) (lf 103916399648923)))) (node (node (node (lf 10403029131) (lf 106115557187741) (lf 136905372803303) (lf 10469851164)) (node (lf 990895282651873428) (lf 14027399367) (lf 1990771) (lf 126456722931776)) (node (lf 102816082649227) (lf 132505178579089) (lf 8255332443) (lf 16913309820)) (node (lf 11289920812058490978322) (lf 139103053652125) (lf 3326245) (lf 11289920812058490978322))) (node (node (lf 43431850270731) (lf 9298010295745849426076) (lf 4501501008774590709802) (lf 1335386)) (node (lf 319523) (lf 113813212455051) (lf 9224471048769685307570) (lf 16107724912)) (node (lf 4058562945784431853582) (lf 1744981) (lf 139105067245789) (lf 4058562945784431853582)) (node (lf 16443220149) (lf 4722803383716721328160) (lf 3187075) (lf 16443220149))) (node (node (lf 2951695242168969052172) (lf 12953518256) (lf 7584211023) (lf 11677646894)) (node (lf 1876141) (lf 44535523139655) (lf 9298276040563618513076) (lf 15033172054)) (node (lf 35737416622125) (lf 531476438915366982) (lf 1056879) (lf 35737416622125)) (node (lf 12953526441) (lf 860261) (lf 131951059927056) (lf 12953526441))) (node (node (lf 32437539397651) (lf 1876173) (lf 62129722695729) (lf 12482986042)) (node (lf 11342766217) (lf 44535523155985) (lf 136905641238745) (lf 16643981402)) (node (lf 132503030849681) (lf 4501428942933745811482) (lf 8658067577) (lf 132503030849681)) (node (lf 846779546229620890) (lf 131407277777063) (lf 868376) (lf 846779546229620890))))) (node (node (node (node (lf 1597579) (lf 1548349) (lf 1071984270166999206) (lf 10940022812)) (node (lf 102814874558603) (lf 56630151028807) (lf 132507192074417) (lf 12483117114)) (node (lf 12416524425) (lf 62128917192781) (lf 136905574121656) (lf 131956428636256)) (node (lf 132504104607913) (lf 68725987057755) (lf 8658034785) (lf 132504104607913))) (node (node (lf 11476885643) (lf 139100906021037) (lf 136905372803273) (lf 11677319203)) (node (lf 1261710) (lf 15638077641) (lf 4501537042520552914994) (lf 138551351017536)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 16980599027) (lf 138553901154406)) (node (lf 1482805) (lf 6510338135) (lf 3350935) (lf 1482805))) (node (node (lf 96216999387275) (lf 1581121) (lf 110016824881924623227781164) (lf 1335402)) (node (lf 1400995) (lf 14027432139) (lf 68727597867093) (lf 13825163342)) (node (lf 131403519221931) (lf 16443416787) (lf 139104664527069) (lf 131403519221931)) (node (lf 1466535) (lf 15101296856) (lf 95667175669776) (lf 1466535))) (node (node (lf 7674638247921714299016) (lf 1663171) (lf 7449927759) (lf 126455514972206)) (node (lf 56628003266567) (lf 4058707078566841466894) (lf 8121147495) (lf 16107044950)) (node (lf 35737416605713) (lf 53332287332377) (lf 1007711) (lf 35737416605713)) (node (lf 1116998273120764072) (lf 1941733) (lf 1335320) (lf 1116998273120764072)))) (node (node (node (lf 13745036271623) (lf 68723839311931) (lf 1908841) (lf 13087506460)) (node (lf 33537319477275) (lf 98530627489893313900199942) (lf 132507057660081) (lf 138550948364346)) (node (lf 1400875) (lf 123709085573321) (lf 1121530463204868280) (lf 15436914790)) (node (lf 8855234388183685070992) (lf 68725718556701) (lf 8657838145) (lf 8855234388183685070992))) (node (node (lf 86321394720907) (lf 106115557073053) (lf 8855486620552901755048) (lf 12886237248)) (node (lf 35736342732817) (lf 15638012041) (lf 134706483716275) (lf 1597526)) (node (lf 11879686285) (lf 50033618231379) (lf 2072701) (lf 16912449642)) (node (lf 12416622771) (lf 6376054863) (lf 3162439) (lf 12416622771))) (node (node (lf 11745222795) (lf 4722659250934043246624) (lf 139104127393965) (lf 16644333688)) (node (lf 1384611) (lf 14832771277) (lf 136905641320661) (lf 126457662455886)) (node (lf 131403384971431) (lf 16443482325) (lf 1139548161054703836) (lf 131403384971431)) (node (lf 66524816023605) (lf 1859683) (lf 113259361976336) (lf 66524816023605))) (node (node (lf 3422773267) (lf 1646787) (lf 16175194319) (lf 136351119769646)) (node (lf 15503532199) (lf 114912858267791) (lf 7986798679) (lf 15033172058)) (node (lf 97318524526737) (lf 136904298930389) (lf 974911) (lf 97318524526737)) (node (lf 4501284810151336230938) (lf 4353927054535982596166) (lf 1597464) (lf 4501284810151336230938)))) (node (node (node (lf 13423149193) (lf 68723570810909) (lf 66528037642313) (lf 123155772080156)) (node (lf 121508719730843) (lf 126457260597442) (lf 1085498367919390896) (lf 12885639232)) (node (lf 102816082665643) (lf 132505178595473) (lf 8389615707) (lf 16241279077)) (node (lf 1466419) (lf 123709890863261) (lf 3350935) (lf 1466419))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 4501501009324950700106) (lf 704547)) (node (lf 53328528744465) (lf 58829979623499) (lf 1126034063570518194) (lf 1876163)) (node (lf 1433647) (lf 14228807874) (lf 4722929499900524331068) (lf 136355683172466)) (node (lf 12416622741) (lf 4722803383716721393744) (lf 3342697) (lf 12416622741))) (node (node (lf 1187857) (lf 106115490054320) (lf 1957999) (lf 11677491246)) (node (lf 1482921) (lf 14832738445) (lf 139104933028053) (lf 136353267253326)) (node (lf 1071953480082833550) (lf 4353854988144777773126) (lf 1139544861982818492) (lf 1071953480082833550)) (node (lf 66524279021593) (lf 1035953273856082082) (lf 15369109520) (lf 66524279021593))) (node (node (lf 396347555681869844) (lf 1745097) (lf 16040714415) (lf 13087752250)) (node (lf 3825606697) (lf 1071971074416623758) (lf 4722911483303528562776) (lf 868442)) (node (lf 132503030849705) (lf 51133398278219) (lf 4722915986902753198142) (lf 132503030849705)) (node (lf 138001394393267) (lf 131407277777123) (lf 15033171992) (lf 138001394393267)))) (node (node (node (lf 11476770955) (lf 139101174472891) (lf 132506789404873) (lf 131951865233436)) (node (lf 990895282651873420) (lf 14564270279) (lf 64329148555347) (lf 12885770304)) (node (lf 837765199746654370) (lf 132506252353737) (lf 8255332411) (lf 15435907174)) (node (lf 12550840499) (lf 1135030266232471756) (lf 3162407) (lf 12550840499))) (node (node (lf 25839664226311) (lf 9298023808193998979228) (lf 1941613) (lf 15033720928)) (node (lf 352291) (lf 113263389532354) (lf 1126033512673722546) (lf 16241942642)) (node (lf 4058562945784431820814) (lf 6241820755) (lf 139105067245757) (lf 4058562945784431820814)) (node (lf 16443154581) (lf 4722803383716452892704) (lf 3219847) (lf 16443154581))) (node (node (lf 97316511015053) (lf 581699) (lf 7584210991) (lf 11677679662)) (node (lf 1876149) (lf 44535523139599) (lf 9150688575524852891828) (lf 827478)) (node (lf 35737416622121) (lf 1777753) (lf 1056863) (lf 35737416622121)) (node (lf 16711688377) (lf 893029) (lf 133050571571216) (lf 16711688377))) (node (node (lf 50029725442059) (lf 1876181) (lf 62129722499121) (lf 123157785346106)) (node (lf 15637749927) (lf 44535523123217) (lf 136905641238713) (lf 16912449626)) (node (lf 106114751766673) (lf 4501428942383386017818) (lf 8658067569) (lf 106114751766673)) (node (lf 1126003273486450858) (lf 128108608413863) (lf 16107044888) (lf 1126003273486450858))))) (node (node (node (node (lf 13020446858) (lf 35738222026805) (lf 1044962122311188646) (lf 95667980976156)) (node (lf 12550627467) (lf 56630687948871) (lf 132507191877809) (lf 131953878499386)) (node (lf 15637881001) (lf 62128917192721) (lf 136905573990584) (lf 133055940280416)) (node (lf 132503030800529) (lf 53332555816989) (lf 8658034753) (lf 132503030800529))) (node (node (lf 13624369291) (lf 139100906021021) (lf 136905372803241) (lf 11678277678)) (node (lf 18143888220177) (lf 14027399305) (lf 4501537041969656250418) (lf 13825065027)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 16980598971) (lf 16107044970)) (node (lf 3825639475) (lf 6510338127) (lf 3178821) (lf 3825639475))) (node (node (lf 11745239183) (lf 4722659250934311747632) (lf 139104396091597) (lf 16107462768)) (node (lf 1466531) (lf 14832738507) (lf 68727597867061) (lf 123159127523406)) (node (lf 97318524477583) (lf 14832836821) (lf 139104664527037) (lf 97318524477583)) (node (lf 12349489318) (lf 15101296848) (lf 102264245534736) (lf 12349489318))) (node (node (lf 936845489248256140) (lf 1728707) (lf 7449927727) (lf 11677810734)) (node (lf 10847144904496058220550) (lf 4058707078016750108686) (lf 8121147479) (lf 16241279062)) (node (lf 35737416572945) (lf 66526963769417) (lf 1007679) (lf 35737416572945)) (node (lf 1531963) (lf 2007269) (lf 11677319192) (lf 1531963)))) (node (node (node (lf 22541666230281) (lf 68723570860085) (lf 66528037642343) (lf 113260167282716)) (node (lf 51129505521691) (lf 127007486189767) (lf 132506789224625) (lf 13087801408)) (node (lf 58827026571307) (lf 132505178595529) (lf 2056315) (lf 1876074)) (node (lf 8855301943827497320592) (lf 139103322218709) (lf 3162371) (lf 8855301943827497320592))) (node (node (lf 95117487743115) (lf 139101174472877) (lf 9150634525732254580904) (lf 1597603)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 138005018599603) (lf 737347)) (node (lf 15906250925) (lf 63228026216531) (lf 4722929499901061333084) (lf 133057014022256)) (node (lf 12685058227) (lf 1843297) (lf 3318163) (lf 12685058227))) (node (node (lf 13892706443) (lf 4722659249834531618848) (lf 1135039063399366860) (lf 16912769148)) (node (lf 1417379) (lf 15906513101) (lf 136905641320629) (lf 13825294414)) (node (lf 792729753094504590) (lf 14832803989) (lf 1139548161054703804) (lf 792729753094504590)) (node (lf 35737953443865) (lf 63229100089443) (lf 9664380944) (lf 35737953443865))) (node (node (lf 15944596496403) (lf 1679555) (lf 16175194287) (lf 138550143057966)) (node (lf 15503581351) (lf 1071971074416656582) (lf 2039929) (lf 827482)) (node (lf 132503030849709) (lf 136904298930377) (lf 909407) (lf 132503030849709)) (node (lf 4501284810151336165402) (lf 4353927054535982596134) (lf 13825064984) (lf 4501284810151336165402)))) (node (node (node (lf 1138699) (lf 106115557187765) (lf 66528037642281) (lf 15369207836)) (node (lf 846763051944411276) (lf 5436416071) (lf 1085498367650955440) (lf 123158187999296)) (node (lf 96218878664843) (lf 132506252353741) (lf 8389615675) (lf 16242221170)) (node (lf 63225878454323) (lf 139103322218653) (lf 3178789) (lf 63225878454323))) (node (node (lf 918828891648401546) (lf 7084401006900703232156) (lf 4501501009324950700074) (lf 1335382)) (node (lf 53330676293657) (lf 58829979639883) (lf 1126034063570387122) (lf 15436636262)) (node (lf 34637770743847) (lf 133055135768770) (lf 4612235521360850026556) (lf 138554706460786)) (node (lf 16443187381) (lf 3579091739248066953248) (lf 3342701) (lf 16443187381))) (node (node (lf 44532435656719) (lf 12953551032) (lf 7584211051) (lf 13087653934)) (node (lf 1876137) (lf 8707854109071898132620) (lf 139104933028021) (lf 138552290541646)) (node (lf 1071952929991475342) (lf 531476438982516818) (lf 1056891) (lf 1071952929991475342)) (node (lf 12953526453) (lf 1089996469384528034) (lf 126453501706256) (lf 12953526453))) (node (node (lf 396347555681869832) (lf 1876169) (lf 1080995317645164718) (lf 113262180548666)) (node (lf 11879653543) (lf 1071970524325265550) (lf 4722911483303528431672) (lf 16107044954)) (node (lf 106114751783057) (lf 4501428942933745877066) (lf 2056431) (lf 106114751783057)) (node (lf 103916399583387) (lf 128108608643271) (lf 1875992) (lf 103916399583387)))) (node (node (node (lf 10403045515) (lf 103916399665309) (lf 132506789404841) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 64329148555315) (lf 131954281152576)) (node (lf 783720904639398026) (lf 123709085524113) (lf 8255266907) (lf 131956831289446)) (node (lf 16308936883) (lf 1008927826794610844) (lf 3211559) (lf 16308936883))) (node (node (lf 43431850270727) (lf 4362592315) (lf 68727060930667) (lf 1876131)) (node (lf 417827) (lf 112163810721930) (lf 2007157) (lf 16644595832)) (node (lf 4058562945234340462606) (lf 7852433491) (lf 139105067180253) (lf 4058562945234340462606)) (node (lf 12416606375) (lf 4722803382616941264928) (lf 9663873040) (lf 12416606375))) (node (node (lf 114910844559501) (lf 680003) (lf 7449960551) (lf 123156980039726)) (node (lf 1026919682631073954) (lf 43435743043599) (lf 9298262528114529304756) (lf 1876054)) (node (lf 35737416622097) (lf 66526963769431) (lf 1056831) (lf 35737416622097)) (node (lf 16711622825) (lf 958565) (lf 136349106503696) (lf 16711622825))) (node (node (lf 50031738724379) (lf 1026937276964864194) (lf 132507192107241) (lf 12483076154)) (node (lf 12416589993) (lf 62128917192783) (lf 136905641107641) (lf 15369764960)) (node (lf 132504104607917) (lf 1810525) (lf 8658067553) (lf 132504104607917)) (node (lf 1126003273486450842) (lf 131407143526567) (lf 16241279000) (lf 1126003273486450842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cee2e981630cbd 0x1cf60b181690ca5 0x1cf42e281610b91 0x1cfe22d82e08e7b) (w 0x1d0622c845b0d99 0xbca3a1c2a304fd 0xfb23a2c2f70536 0x1174332474789ca)) (q (w 0x119c33447498e3e 0x9323a4c74908b2 0x5a4126474b82be 0x103c27284f48e9b) (w 0x1d4622c85748e9f 0x3841f7475389ca 0x1d5e07e84308eab 0xbd43acc2c50e85))) (q (q (w 0x1d7615d827e8eb7 0xef23afc28106a9 0x584126476185f2 0x1bdc1c3861c8ec7) (w 0x1d9e14082f48ecb 0x1da618380b50779 0x19ea3b5c2430ca5 0x1b823b6c51f0a42)) (q (w 0x1c7a3b7c4e509ce 0x1b623b8c45708be 0x1ba23b9c3a3074a 0x1dbe3b7872309da) (w 0x1dcc36d83a90dd9 0x19b4273865a8ee7 0x1d6e3ad82f68eeb 0x19423bbc1110275)))) (q (q (q (w 0x16823bcc241047e 0x32c0cd85970b76 0xa7c1fe842e8b43 0x1df610682468ef7) (w 0x4e23bfc1b709c1 0x83c298478182c2 0xfc2107c57b098e 0x103c27c43f1881e)) (q (w 0x1e16272857b0f07 0xa6c149830b04fd 0x49c094854e8527 0x1e2607784048f0f) (w 0x194c34d846b0836 0x12da3c5c6a30d3e 0xc441e4478d8996 0x1e4602980a48f1f))) (q (q (w 0x1e4e3568637000d 0x1b04337804d000d 0x8fc12547958c9e 0x1e660c2825a8f2f) (w 0x1a323cdc31d0791 0x19f23cec67b0a2a 0x1c2a3cfc6710b1a 0x163434a47a18b02)) (q (w 0x18ec00347a38dda 0xea437547a58d62 0x1b0400347a78dfa 0x18b400347a98c9e) (w 0x1acc003462d8d1e 0x18ac003463d8c7a 0x4ac11d462b8cea 0x16aa3d5c25704b6))))) (q (q (q (q (w 0x1eb62cd826b0b2a 0xe4c1c7830d04fd 0xf1a3d7c3c50792 0x9fc1c987b18612) (w 0xe4c1c7827e8f67 0x154c09782588f6b 0x14c36247b7845e 0xeb436c47b98cba)) (q (w 0x13c36247bb8756 0x11d42bc47bd8f4a 0x1a4423a86528f7f 0x1f0e184827e8f83) (w 0x1bc23e2c6990d22 0x1a3e3c6df0752 0x1f2613f863f8c7e 0x1f2e1f283e70a99))) (q (q (w 0x1f3637584e70e71 0x9623e7c11702a5 0x37a3e8c22f02d6 0x139c38447d381fa) (w 0x13c05247d58db6 0x37a3ecc0870faf 0x193c33787db82d6 0x14c0a947dd8e36)) (q (w 0x1f8628885328fbf 0x1f763ee81710cdd 0x1f8e36f863701bd 0x153a3f2c5a704d5) (w 0x37a3f3c3e507ce 0x1a2a327c71b0c9e 0x166a3f4c67909ce 0x2922cac0cb0b2a)))) (q (q (q (w 0x132c283459b809a 0x1fb629385788fd7 0x7f23edc1710fb5 0x1fbe10c8255024a) (w 0x142c1f384cf0fa5 0x12d23e9c0c30a0e 0x80a3f8c3e107ce 0x1fce04380a50042)) (q (w 0x18b23fac5270401 0x13432c47f7809e 0x21c3d247f9809e 0x1fde3fb86908ff7) (w 0x1a823fec087000d 0x1a823ffc6a309c6 0x952400c69309d6 0x132c25a480382f2))) (q (q (w 0x16042bd86a2900b 0x9fc18b83c2900f 0x142c26a84250f6a 0xcbc1bc48098a0e) (w 0x20362c386e89017 0x203e36b83110e65 0xc7435486cb0f69 0x5e439948118622)) (q (w 0x132c28148138cde 0x160c2c586a2902b 0x206618b83c6902f 0x1a9434f827f0f6a) (w 0x1b8240dc68f0d32 0x1c2240ec6e50836 0x1c2240fc57f0af6 0x1a8a410c5830b12)))))) (q (q (q (q (q (w 0x1c22411c6970b0a 0x208e411858d0b0e 0x2096332841b0cd1 0x8bc413c17f04b1) (w 0x30c06381c69053 0x20b613182949057 0xbbc13282c704fd 0x6bc0e3482f878e)) (q (w 0x20ac3ed81491063 0x1a1429186f49067 0x116435d476d8eda 0x20c43ed48358d6e) (w 0x1b7a3edc82b01de 0x1022415c71909ce 0x55a418c0ef08e6 0xa54014883781de))) (q (q (w 0x14423a82f505e6 0x1c8419786f29073 0x83410586229077 0x20fe2888574907b) (w 0x2106341820b0c31 0x210e30f820b0d11 0x19ba422c11b02ad 0x1a42423c6070426)) (q (w 0x9a4205484988d2 0x4a40a8484b84c6 0x2136188816f092a 0x189e3138657000d) (w 0x213e36184650dc1 0x18ce3548633000d 0x21461f083e70965 0x125a429c11b02a5)))) (q (q (q (w 0x112c24842938526 0x3c606180f090ab 0x125424982a5085d 0x117c22c872690af) (w 0x13b427486e690b3 0x1c142c2873090b7 0x6740fe48219042 0xf9c282485d842e)) (q (w 0xaa424b485f87c6 0x118c33448618546 0x115c33348638e4e 0x19b2431c86308ba) (w 0x1c0a432c65b06be 0x21a632f886788c6 0x185438583890dd9 0x9d413c832890d7))) (q (q (w 0x21b626084f68653 0x922437c1250325 0x4440f748718426 0xd8c27b48738422) (w 0x21de07f818a90eb 0x8ea43cc43f0a5d 0xf94229487b8366 0x21fe2ae878290fb)) (q (w 0x7fa440c21103dd 0x163a441c1ad0366 0x42cb88858b76 0x43c08988878196) (w 0x44e0ac8494821f 0x1f82444c2b10869 0x163c000488b8422 0xa6c416458f8b22))))) (q (q (q (q (w 0x223621f85348b23 0x164617b859105e5 0x92a447c1250241 0x564126489182b2) (w 0x22561e7843a9127 0x61444bc23b04a9 0x226e06980d51133 0x227634581110cd9)) (q (w 0x14ca44fc30f04fd 0x82c12448a18422 0x229601c813a9147 0x1372453c0210149) (w 0x6ec2a648a98692 0x4ac0a948ab8aa6 0x3dc0a948ad824e 0x22c60ed8254915f))) (q (q (w 0x1242459c48d08a1 0xc1c1df48b5883a 0x22de102824a877f 0x1b5a45cc34d0aa5) (w 0xc441e148bb8982 0x22fe0298626917b 0x1d32460c40d09f1 0x176a3a6c5730aba)) (q (w 0x13e2461c66902be 0x58446148c586c6 0x1cf446148c7826a 0x21fe2b5887e9187) (w 0x1a44347830d0f89 0x2326108860a8f8b 0x9fa465c0250149 0x11d417948cd868e)))) (q (q (q (w 0x3640c948cf80a6 0x1254081842e91a3 0x159444048d38922 0xd2413f48818ae6) (w 0xd24155827e91ab 0x23661a483c491af 0x128246dc36f04fd 0x10f408948dd8982)) (q (w 0x237e06981e48227 0x9fa470c1110ce1 0x6dc26f48e38686 0x2202472c5030a16) (w 0x6bc11b48818222 0x644069818e91cf 0x141c083842c831f 0x40c28541918a06))) (q (q (w 0x23ae1e6843491d3 0xbc23e1c30d0f85 0xbda476c3130092 0xbba477c47500a6) (w 0x1ab2478c46d0622 0x1e4a479c6b10752 0x1a47ac7a50752 0x1bc22f2c5ed0bca)) (q (w 0x13da47bc6cb0756 0x6cc12c48f9897e 0x3640c688fb84b6 0x5403148fd81aa) (w 0x10c033818311ff 0x444285a69203 0x6bc12b45a784d6 0x240e23983d4910b))))))) (q (q (q (q (q (q (w 0x24162a481bb09c1 0xe4052807903dd 0x24261a183c4920f 0x9fa066c0cd000d) (w 0xf9c472490b863a 0x10c052490d8a06 0xf2416683c4921f 0x244e13c83731223)) (q (w 0xea4361491584e6 0x23d248bc7bb0d8a 0x246e48b8919809e 0xc341e4829d05e1) (w 0xd24228854c923b 0xc2448fc57704fe 0x1e9c3da87af0f6e 0x247414a82f11102))) (q (q (w 0x9c04086790c22 0x1f1c2bb80070ffa 0x246c052807911e6 0x11d432d86e30c6e) (w 0x18de48b846d08e2 0x184c44087fb0cf5 0x1ebc3e187a70722 0x29403c83c9078a)) (q (w 0x1bd423a865d1236 0x245c47986370752 0x7240e348818f8e 0xfbc43f80e11243) (w 0x1be41e787fd0346 0x23f437d84b3081e 0xc4c1b683410692 0x15dc2b7856b0f86)))) (q (q (q (w 0x1bdc23a891b014a 0xf5437986f508da 0x11c431b83a90c76 0xd743e3891711e6) (w 0xa54178456b9102 0x15ac3d28027123a 0x246c05286370752 0x15ae48b88f308e2)) (q (w 0x18de2bb81a10405 0x80231dc1db04ad 0x32a3fec5770432 0x4ac12b47ad8f5a) (w 0xf12440c25b10ff 0x154a479c3c70546 0xd242a648fd840a 0xc5c240827f1237))) (q (q (w 0x40c0c6491d8aee 0xeb432d49239102 0xea433d49258cb2 0x1fc30849278cf2) (w 0xea432e49298db2 0xe2429a492b8cb6 0x24be2148502925b 0x24c637283a90ded)) (q (w 0x1a921eac3e107a9 0xa42499c57f0b1a 0xc1c1de4935853a 0x24e61a684b2926f) (w 0x141a49dc20b0f2d 0x1bda49ec503020e 0x68425e493f8a46 0xc641e349418a52))))) (q (q (q (q (w 0x251627185749287 0x251e1d1857f0ae9 0x3e00781d500ed 0x21c24a4c5231015) (w 0xb4c22948718b02 0x252e2c5857488a7 0x124a4a6c4bf09e9 0x10fc21a494f830a)) (q (w 0x524a8c51308ae 0x106c24b42a18542 0xcc419685a692a7 0xcc61b688da865b) (w 0x114a2d3c3171215 0x236e24b8491025e 0x9fa485c2b70875 0x255643084930896))) (q (q (w 0x255e0d881bb03f9 0x2566207836b09f1 0x15324adc5290af1 0x54035495d8a4a) (w 0x14541c2837a92bf 0x22be457815692c3 0x7c179496388ea 0x11a42ba4965804e)) (q (w 0x25a60e984f892cf 0x12d24b5c4e50ae9 0x145432e496d8342 0x25c61c383b892df) (w 0x25ce076841f0809 0xee24bac36b0771 0x10341f64977870a 0x25ee18083bc92f3)))) (q (q (q (w 0x3c24bec3010b89 0x8c412b497f81ee 0x260e14383589303 0x9aa4c2c38b0771) (w 0x145c2ba45ab8b56 0x1d3e3a78668930f 0x140a4c4c2f90775 0xd341e2498b8912)) (q (w 0x15d24c7c349131b 0x1d3c332499189da 0x264e14382e08e9f 0xed24cac0b70771) (w 0x41c12d499785f2 0x266e02485c49333 0x71a14ac29505dd 0x25e4285499d81e2))) (q (q (w 0x267e17f83b492f3 0xf0a4d0c28706a9 0x24224d1c2d3059e 0xd844ca49098682) (w 0x71a4d2c5e70ca6 0x3e428549a783b6 0x10124d4c423080a 0x26b621189ab81da)) (q (w 0x26be267819f0969 0x100a4d8c3610bcd 0x1d5c20549b38522 0x106c28147578806) (w 0x26de265895c936b 0x26da4dcc1dd0ca5 0x1624337865f0f6a 0x26ee32b86630afa)))))) (q (q (q (q (q (w 0x10b24dec07906f5 0x270628589bf81fa 0x1972135c5a904d5 0x6c427045a9870a) (w 0x9224e1c4b3097a 0x160c27a49c58152 0x266a4e3c40f09ca 0xe141dd499b8172)) (q (w 0x272e4c484949393 0xdea4e6c28707d9 0x274629189cf80fe 0xee24e9c1a10ef1) (w 0xe3c4ae49d5815e 0x19ba4ecc4d113af 0x276e1bf83850a9a 0x7aa4eec37f0775))) (q (q (w 0xd1c1e449df832a 0x103424949e1878e 0x27963da895c93c7 0x15d24f3c41b0921) (w 0x1d3c33649e98afa 0x26ec2c1866c93d7 0x27b60ee85069377 0xf5207dc0fb0029)) (q (w 0x31c0d143d58192 0xcd613383348347 0x137a26ec3e709b9 0x3241eb44df87ce) (w 0xa46131829087af 0x47219bc267066d 0x314090411d818a 0x47e062811e8243)))) (q (q (q (w 0x1dea19cc2670671 0xf9c26d477b87c6 0x1dfe1f3877e89b7 0xafa270c3e709c1) (w 0xf9422842bf84ca 0xaf613282bc88a3 0x10aa3acc2650eb1 0xf8c216442b87c6)) (q (w 0x10c61f18430885b 0x10ba227c3e5089d 0x914461442f87c6 0x22fe02788be9187) (w 0x22a246bc3e711ad 0x31444748a987ce 0x240e0648902911f 0x241249ac2631269))) (q (q (w 0x145c1074905869a 0x10661ed8418841f 0x66a264c3df0991 0xf74222419b817e) (w 0x39e05d80e6888b 0xf4212ec25d0519 0x3041e9428d8182 0xf4e1f288b287a3)) (q (w 0x1da2459c3a312c1 0x8fc3be47698b12 0x25862c489368efb 0x213205fc0bf0b41) (w 0x9443ed45a188da 0x213628b88728fb7 0x20e2439c515128d 0x2f40874839800a))))) (q (q (q (q (w 0x43e1d28358817b 0xdda48ec3c11239 0x16341dc49478a2a 0x27c61d383bc93df) (w 0xcb24bbc3a312ed 0x16241da432d84be 0x27d61d1837893e7 0xa4a404c85f1011)) (q (w 0x160441f429384c6 0x25662c28958907f 0x21dfc589077d 0x165c06540018b26) (w 0x32e2cc80ca8b27 0x16b22cbc5bb0b61 0x16ec2ce45998b76 0x62de80008b3b))) (q (q (w 0x168a135c5af04d5 0x30c00345a38b4a 0x34606880068187 0x1a064c0c9000d) (w 0x31c00340c5818a 0x33e0678006818f 0x1a2d2c643000d 0x191c00345ad8c96)) (q (w 0x16c630280068b5f 0x1a2ddc64d000d 0x170c00345bd8c8a 0xe00180de800f) (w 0xa3206fc62f01bd 0x9841e8428d84c2 0xa361ec828c84c3 0x18fa130c3d904c1)))) (q (q (q (w 0x9a41ea43d18d6a 0xf5e1f083d687b3 0x240a2e1c0fd0ef5 0xf9c482460587c2) (w 0x32613480c88c5f 0xf4a06fc6b501bd 0x1adc2d243d3859e 0x16b635e85ac8b4b)) (q (w 0x16c22d7c6bb0b5d 0x1afc2dd45b18c1a 0x16f635c85bc8b77 0x1df2003c5cb000d) (w 0x94441945cb8b02 0x190e121884c8c7f 0x25da322c31d1239 0xea44a446478afe))) (q (q (w 0x193627289588c97 0x264a3bdc28105dd 0x15d23bec45f056e 0x213628f883388be) (w 0x199a481c3410789 0x1df432c4905911a 0x2526334891d8622 0x199c28f82f9120a)) (q (w 0xe4430382110792 0x189a4acc37f068e 0x4ac11d89938102 0x22fc12d8257014a) (w 0x1df427c86590392 0x25242768667081e 0xf1c1ae82f9033e 0x199c4e98653078a)))))))) (q (q (q (q (q (q (q (w 0x247617c891c9293 0x4bc069842f092d 0x25242ba49f790fa 0x9fc22f866d12b2) (w 0x197428f86570cc6 0x24ac328866f0cce 0x2526332865b09da 0x15d44acc9d31371)) (q (w 0x13b44a4836d0a0e 0x199422f865b1256 0x147c32b866304fe 0x149425c86670cba) (w 0x195c1ea84b30a52 0x194c1b689ec9293 0x25242bd85810cda 0xf5425985250cde))) (q (q (w 0x263c32b866304fe 0x252632b866304fe 0x25224c7c5250af1 0x195c331827f1212) (w 0x31a489c9131213 0x40c09589498006 0x95c12d8505033e 0x12e44e9865312b2)) (q (w 0x244c19a86630cae 0x242413c865707aa 0x256613c83349227 0x24224fcc51f0ae9) (w 0x13b442649fb92b2 0x1974332865b1256 0xdda426c9130cce 0x27f632c8913856e)))) (q (q (q (w 0x8ea4ffc9111211 0x14040bf8257035e 0xb4c1ca88db092a 0xc5c48883c7062e) (w 0x1604334866d0ca6 0x14a4337857d0af6 0x12cc25c85770a4a 0xf5442683350cc6)) (q (w 0x213648482790cae 0xdfc1ca88a10c0d 0xc5c18484769403 0x1d3a501c579078e) (w 0xe4c5014a05862e 0x195c1ea86631386 0x1d3a503c90904f2 0xf1c502866311b6))) (q (q (w 0x138406a842f140a 0xd7450385770a4a 0x242413c866d13fe 0x8ea4ffc84d097e) (w 0xe5444082570342 0x274c50184ff0ca6 0x280e26584cf1222 0x196a502c4fd04a9)) (q (w 0xc2432c83ab0efa 0x2642503c3c305f2 0x12f4501865b1256 0x199422f865707aa) (w 0x199c32e851f1212 0x281a4c8c84d13fe 0x147c48486651402 0x19bc25f86670cba))))) (q (q (q (q (w 0x194442689ff0996 0x71a500c9910a52 0x194c12d8a0392fe 0x24ac27685750ef2) (w 0x12ac50084ff0cb6 0x117c4ff89910a52 0x199c32e851f0cca 0x9408f4991909a)) (q (w 0x7fc093811e93ff 0x27ec4c84a018406 0x27ee10687969323 0x19bc33483931031) (w 0x2424336857b0b06 0x22040c289489033 0x244427d84ff0932 0xc5c331865705a6))) (q (q (w 0xf5429484bd078e 0x242418b84cf0cae 0xdec2198536940f 0x1fc108851f03de) (w 0x199c1bf83950c0e 0x19bc2af855d097e 0xc5c50383c70ca2 0x15f42c086690ca6)) (q (w 0x242440c84cb0cde 0x14de15b837c8867 0x21344c889590865 0x19a2219c65d1212) (w 0x206616783171376 0x24e2426c44711a5 0xd1425e49098686 0x15ec3364939896a)))) (q (q (q (w 0x256626884cd0cde 0x25424c8c0790149 0x19643348a07856e 0x28262bc847108d6) (w 0x15e2505c46113f1 0x28363ba850307ea 0x15e2507c8630ae9 0x11842ba4a1188d6)) (q (w 0xbbc01182be9427 0x11c42bc4a1585ea 0x199a50cc659142f 0xf34337865d1412) (w 0x247a504c38f1212 0xf144a8866f0f6e 0x282433389d30ca6 0x19a432b866304fe))) (q (q (w 0x247e219857908d6 0xadc48f88d9096d 0x198c13f8a090cba 0x247e33386570866) (w 0x147c2308a0d0ae9 0x28363ba857493a7 0x198c32b89d30662 0x15d24e9c51f08c2)) (q (w 0x199c2308a1b89ce 0x274c266866d0cb6 0x199c32e851f123e 0x10cc32b866304fe) (w 0x4bc43e491f879a 0x9224e9c491092e 0x25443344a1d83a6 0x247c50c4a1f8cce)))))) (q (q (q (q (q (w 0x2364259491f8866 0x198c13f8a09123e 0x282448184330cae 0x10cc32b866304fe) (w 0x154409984509207 0x2492504c9d7123f 0x240e2198903142e 0x181a492c08303fd)) (q (w 0x19441bf8391139e 0x8444964a21856e 0x289626689b49447 0x2624e7c389139d) (w 0x289e04080a50032 0x12e2514c22d04b1 0x28ae51380c9018e 0x195c51589cf0c0d))) (q (q (w 0x1944292866f0a1e 0x197432c82b70a52 0xd2c1a083490cce 0x199c32c8a21078a) (w 0x143c32b866304fe 0x273e481865d0a52 0x199c108888d0cd1 0x181c337837f0f1e)) (q (w 0x189a510c3c50722 0x288c3034a2b944e 0x14a4328850f1456 0x199c334843f0cba) (w 0xf1a516c5250cde 0xd2c5168a2f8622 0x9fc4e78a21068e 0x149428786570cc6)))) (q (q (q (w 0x24ac48185290ca2 0x1ca4e7c9111207 0x288604c809d0372 0xf1c16889939326) (w 0x281e1e68a06945b 0x47a4a1c3951285 0x80c10c8a318042 0x6844de80a503fe)) (q (w 0x10fc51186510712 0x14d24dec6670a3e 0xe244de86530426 0x26f6333851f087e) (w 0x19a2519c0a90495 0x26f633382b7137a 0x199c431851f1419 0x181c1ca8a2c941b))) (q (q (w 0x28644818279137a 0x1e404e49bd8866 0x28d65088432945b 0x23aa51bc0030c4d) (w 0x28d44de48eb887a 0x9e41b989ce937b 0xb3c1e349cf9206 0x240c1c989cf136e)) (q (w 0xdf24dec9bd0cde 0x9e44c94a3580f2 0x288c30382d1059a 0x19a421f85290ca2) (w 0x14943378903062e 0x264e333851f137a 0x288a51cc41b11b5 0x181c51c8669087e))))) (q (q (q (q (w 0x147c33183c7072a 0x125a51dc66f0cce 0x28ea448c41b1122 0x14a432889cf1326) (w 0x10cc4de85770a4a 0x3dc0e349039206 0x24ac481865c9327 0x19a4512866c9207)) (q (w 0xe3c337857d0af6 0x113c4dd49bd868e 0x26f44ac86691412 0x240c32b866304fe) (w 0xdb4512444f8866 0x10cc508844e92b3 0x19a44ac866c889f 0x113a4dec57d0af6))) (q (q (w 0x9fc4de866f0a4a 0x10cc48186570cc6 0x11ac51c866c889f 0x26ec33786690af6) (w 0x198c32b82d30f6a 0x240c22788190866 0x240c2278819078e 0x240e1e784a09033)) (q (w 0xcbc33384c109c6 0x19bc32d86650a36 0x198c13f865d071e 0x26ee40c866b0cae) (w 0xc4432c83ab1239 0x26ee4dd866c923b 0x199a4dec46d0af1 0x130428d89cf90f2)))) (q (q (q (w 0x19ac336837f0cde 0xe3c32e86691032 0x28ee32b866304fe 0x6424ddc9bb1422) (w 0x198c13f834d068e 0x251a51ec9bb0cae 0x11c43338659056e 0x196c337832f0af2)) (q (w 0x19741c7837f147a 0x19ac32b866304fe 0x199a4a3c92b1032 0x199432e865b123a) (w 0x9fc1a3834d136a 0x273251ec6570cc6 0x28f41e44a3f879e 0x198c13f8347128e))) (q (q (w 0x28da4a3c9bb0cae 0x26ee33181e103c6 0x28f629a843d0929 0xcbc28d831113f9) (w 0x2064335837f0cb6 0x19741a386670792 0x28ec32b866304fe 0xe40ac805a93fb)) (q (w 0x27f649589fc80b7 0xde24dcc7791371 0x16c2e24a3b80fe 0x194c18980a504b2) (w 0x24410282130cb2 0x14d415b8079011a 0xdfc17c837706f2 0x19a433383c9087e))))))) (q (q (q (q (q (q (w 0xcbc28d86070cde 0x23622f89cc80b7 0x8c048c82d05e9 0xa54520c2bf139b) (w 0x247404686591487 0x26d43328667079e 0xe3c32d84eb00b6 0x2064335865d0722)) (q (w 0x27f4281840d0aee 0x9fc1a38947069a 0x15d202dc6570cc6 0x24ac02d491d8a36) (w 0x251e0ca84a480b7 0x29202dc05b0789 0x116c2ba49fd917e 0x291e4d98664948b))) (q (q (w 0xdf2524c4bf0941 0x181c32882b700fe 0x292e118821d0cce 0x2424d0c32f1341) (w 0x13044e34091809e 0x293e1e78434949b 0x932528c5190ae9 0x14742ba4a538392)) (q (w 0x295e21f853094ab 0xb8252cc1031331 0x222a170c461056e 0x138c1ab488b8712) (w 0xd74336865b065e 0x296e40c866b00b6 0x110622184410f59 0x96c12b812b0319)))) (q (q (q (w 0x1eb610282568887 0x296e4958a5b0cb9 0x29760bf821904b1 0x16a52fca0b0ccd) (w 0x198c13f8a5b06da 0x13ac2ba405b8cae 0x2986274857494b7 0x247e26a891f0a99)) (q (w 0xf12531ca130ccd 0x6ec26e4a6586da 0x29a628d837694cf 0x29ae534832f0cb5) (w 0x199a536c0730141 0x299c2a94a6f9226 0x298c32c4a678a9a 0x198c51b4a638eea))) (q (q (w 0x29c605889ee946f 0x19a2539c12b146d 0x147c3334a75933e 0x1282531c65d14c6) (w 0x146c509437586ea 0x29de15b8a4e9427 0xe6e1cc839b04fd 0x16da53cc32b06ed)) (q (w 0xd1c48d4a7b8b2a 0x29f611882589237 0x8c453fc18904b1 0x2ac32985c50c0e) (w 0x1242540c0b7016a 0x124a541c29f0536 0x1e5a542c495054a 0x134c25a4a8782b2))))) (q (q (q (q (w 0x298e16c8a629513 0x11ac139841d13a5 0x2a360c18a369517 0x21e2547c0ab0bcd) (w 0xa7c20248798982 0xbfc4f94a918816 0x2a4e17f83bc93e7 0x2a561018225023d)) (q (w 0x80231bc63712b5 0x25f44f84a97843a 0x27c62d383c692fb 0xa3254cc2a913a5) (w 0x6840e34a9b8b2e 0x2a7e15b82e2953b 0x922550c38b0775 0x62412d4aa38392))) (q (q (w 0x22464c48890954b 0x952553c2ff0775 0xe40524aa983ba 0x28e62358a389557) (w 0x100a556c42504fd 0xa744d94aaf8842 0xd344724ab18806 0x2ad620d89b51567)) (q (w 0x1d0e1a382cd0e85 0x239613a842511c9 0x2ade26b81d90a09 0x154219ec33d0b55) (w 0x19aa55cc4d70442 0x24743354a6194c2 0x2aee0ec8506923b 0x142a55ec1bb09bd)))) (q (q (q (w 0x2b062118abf83be 0x62a561c4d7146d 0x9e402d4ac5824a 0x116c4124ac784ea) (w 0x284c32e482588ca 0x28da509c6670cd6 0x196a564c233046a 0x2b363358acb89d6)) (q (w 0x106c53a4a139426 0x2b3e27489a094eb 0x1992568c4cf1575 0x1992569c65b09da) (w 0x29e42594a7594ea 0x19a420d8ad294f3 0xe141ae8a6313e6 0x2b4e05b89ee93e7))) (q (q (w 0x2b5622581810931 0x179a56bc385133d 0x14140ee8653132a 0x2b661c28a63132b) (w 0xdc456dc2a31515 0x19a456c8add899a 0x284c4f9835d15ae 0x196c276866514c6)) (q (w 0x181a4f9c65f0cde 0xdfc1c385511592 0x199453a842315af 0x2b6623b857894eb) (w 0x265453ac4ed14e9 0x284c265835d0a4a 0x197c4f9865b14c6 0x2b7e0998550932b)))))) (q (q (q (q (q (w 0x28dc4ca837f13b6 0x29d42828ab703be 0x27cc26585250cb6 0x197c5318a1306ba) (w 0x276e2258a36932b 0xbfc4cf83530e7d 0xe1415b841b0cd2 0x26921a9c4ed0cca)) (q (w 0xe14531850b03ba 0x298c337865b06a6 0x2dc1dd43538cce 0xbfc0ee85e70ca6) (w 0x298c50984cb0a0e 0x106c1ea8a788e7f 0x158432b873f0cd2 0x140c2928667056e))) (q (q (w 0x298c50983530996 0x132c292893d15ae 0x298c509899506a6 0x6840ff43538cbe) (w 0x297c1a9865c8e7f 0x11242a743538cba 0x267e276865a932b 0x15d24d2c3350965)) (q (w 0x1084332845b133e 0x298c50983531032 0x27ce10c8254933f 0x267a52fc1a11339) (w 0x19ba4cfc66f12de 0x267c28184bf139e 0xd4c509881906de 0x25be337896f14c6)))) (q (q (q (w 0xdbc4b7879b0cd1 0x298c1a98a131032 0x298c1b783c492df 0x284c1a9881906fe) (w 0xb6456c496f92de 0x140c21084250a4a 0x20641b7896f0996 0xd4e5318a1306a6)) (q (w 0x2923bdc2b10ef5 0x1dec1bb496f8092 0x40c216477b86aa 0x218c20d8664933f) (w 0x181a4e7c66708be 0x2ac1a3834b1456 0x284e32f85e706e2 0x179a531c32f06a9))) (q (q (w 0xa7414a4a75816a 0x12fc3f04a7985de 0x2b661e783ec95af 0x64226cc4d90a0d) (w 0x9fa570c27509aa 0x22fc17b4ae3868a 0x109c20d80f095cb 0x2ba626a827e95cf)) (q (w 0xc542e28a750775 0xd841aa4aeb85f2 0x199420182810bce 0x199c1eb89cf08be) (w 0x196c197891d08aa 0x19ac32f8657159a 0x247e48f827e923b 0xeea4e7c2a50a05))))) (q (q (q (q (w 0x20ca566c307015e 0x247432e4aed8a32 0x2bbe0dd81fe923b 0xbca578c0af0b89) (w 0x14643bd4af38042 0xd4c32c84710cce 0x265c271865d065e 0x28661a98a1895eb)) (q (w 0x2bd63358af50cb5 0x2bd23f0c4c10fc1 0x2474336865f10ca 0x2bde419866495eb) (w 0x138c333851915ea 0x2476335891d0cda 0x2bd6117822b146d 0x69c05f4af98aa2))) (q (q (w 0x2bee0ee8256834f 0x14a4328820d0ca6 0x144c3368535040a 0x2bf63348667087e) (w 0x11c433284ed141d 0x144c57e865b0af2 0xd4c32c866f0cce 0xb1c4664afd923a)) (q (w 0x28662928a18919b 0x199427689f90cb9 0x199c431865b1432 0x283a50cc91d15fa) (w 0x12fc4d24afd89ca 0x13bc506865c95ff 0x2c12e4a0d9432 0xb24248400b87de)))) (q (q (q (w 0x28661dc865e84bb 0x13b43328adb1426 0x199a509ca0d0cb6 0x2c06287857508be) (w 0x9e42e2831513a5 0x197c2f38371016a 0x196456d8a1908da 0x2866506841b06a6)) (q (w 0x11b42bc8b010cc9 0x227a580c3530cb2 0x2864580489f8616 0x274a509ca0d1426) (w 0x11b413f830f084a 0x2c060c28a369433 0x286451b830b10a9 0x106c5128ac115a2))) (q (q (w 0x198c32b84ed0cca 0x3fc4ed4a2588da 0x124424b89d3099e 0x2bdc20d89b50a16) (w 0x276e333851308da 0xd4c32c865b144a 0x197c50989970cde 0x19ba509ca0d123a)) (q (w 0xd7432d8a2513b6 0x2bac1a986590cda 0x196448e865f1426 0x276e506866d06a6) (w 0x125a509c91b04fd 0x11b44c74a2581fe 0x24744ed83530cb2 0xa041ac49db941a))))))))) (q (q (q (q (q (q (q (q (w 0x2c0e01380a495d7 0xb244fb4b0585ee 0x11b445f82f493ef 0x2c260dd8256960f) (w 0xbca585c4e10efe 0x11b424882c9117e 0x96c0d78a72961b 0x5fc24a4a7384ae)) (q (w 0x29cc0d68a370896 0x2c3420f83f70972 0x2c2e13c846d1616 0x2c3632980b70bcd) (w 0x2c1e2778b071616 0x1254585c13304b1 0x29cc0d68a3702fe 0xafc4b280a494e7))) (q (q (w 0x29cc329899b05e6 0x107c1fb894d0972 0x2c1c4e98a15081a 0xd4c32c846d0772) (w 0xfde27788650eea 0x19741fb832b0ef5 0x196c1a9865908da 0x144c27788650eea)) (q (w 0x274a1fbc66f0cce 0x27dc469425d84ba 0x198c32b83f7052a 0x13bc1a9865908da) (w 0xfde2778865132e 0x11b450a829f13a5 0xfdc3bac30f04e6 0x1964506891d0cbe)))) (q (q (q (w 0x11b44c789db06a6 0x24741a98659141a 0x247654085e687ef 0xfdc32f85a90cdd) (w 0x266e25f84a4929b 0x11c420d875f0805 0x6f451a809e93b7 0xb2c564855509ba)) (q (w 0x107c13c84470562 0x146c2018a1505de 0x195c1eb866b0cba 0x181c1bf875f08e2) (w 0x146c50789db070e 0xcbc32b83d707ee 0x196c33584eb0cba 0xd4c32c865f129a))) (q (q (w 0x9e42238a668597 0x197c3b082ca8ebf 0x13ac28d866715ee 0xb2e32e866b0cb6) (w 0xb2a3b0c51b141d 0xb2e32f865b1362 0x26c6238828f155d 0x276e4a6898f0595)) (q (w 0x27de21181df0a09 0x27ae25f84cb13d5 0xd7c130800b0e8d 0x1d244fc840f06ce) (w 0xb2c24d83530cd2 0x1f942cc85970cca 0xe04330865506ce 0x13941fb865f0706))))) (q (q (q (q (w 0x253426589eb0cda 0x1142005c6650596 0x8d44d2826184f2 0xf54005895d0aa2) (w 0x195c4ed847108da 0x14941bf83530cb2 0xe1c303894d0596 0x2e32f83f70cba)) (q (w 0x196c165c32f06ad 0xecc3358acb0cba 0xd9e32f800b07ee 0x25321c0ca750b89) (w 0x2a321b3c367131e 0x95c12c8551036e 0x181c58682310f6e 0xd9c2bb8381151e))) (q (q (w 0xfdc1bf800b129a 0x1dbc2ba400b8cbe 0x2b1c3e183c686cf 0x198c1a986590016) (w 0xa7450a43818cae 0xe5402d83c90767 0x2c56387c30702 0x195c33183530cb2)) (q (w 0xcbc275877a8703 0x1f0c1e4835d0cb6 0xd4c32c800b158e 0xe2428886570cc6) (w 0xe04303866f0cba 0x1f0c1d083c687ef 0x198c1a98659158e 0x206413983810cae)))) (q (q (q (w 0xe0600583f70cd6 0x11c4332845514c1 0x19641c086670a26 0xf221fbc66f06a6) (w 0xfdc40c859786de 0x198c0058ac70f86 0xfde1a986590cae 0x130443c8375143d)) (q (w 0x19742368669079e 0x19941fb866d09ca 0x1964333851308e2 0xdd61c0866f06a6) (w 0x2b1c1ae8aff0e9d 0x11c41ea846d0aee 0xd4c32c83810cae 0xdd433583f70cda))) (q (q (w 0x2b1c3e183c90016 0x196432b86630016 0x13ac3b0437586a6 0xe06335865d0cb6) (w 0xf1a1fbc195038d 0x2b1c3d945998f6a 0x2c1ba86570cc6 0xeca32ac3530cb2)) (q (w 0x11b432a874784e6 0x2c56387c30702 0x195c33183530cb2 0x19562a285028703) (w 0xf0c3da84250922 0x1f0c1c083c88e9f 0x198c1a98659158e 0x263c1c0c00b0cae)))))) (q (q (q (q (q (w 0x132c4d2476186ea 0xdd42928ac70ef7 0x11c41ea800b0702 0xd4c32c87610cae) (w 0x1ecc57e866c8f67 0x11c433386650a3e 0x19741a986590ec2 0x1d1e23687468ec3)) (q (w 0x2a0c1ea85451349 0x1d1c1e18a15051e 0x2064139876108da 0x2b1c3e183810a4a) (w 0x195c33183530cb2 0x95a005c00b06ea 0x40c280835395ea 0x95a1bac4950922))) (q (q (w 0xe0622485411376 0x15fc337837586ea 0x163432985850cda 0x141a3b0c5890cd2) (w 0x1d844dd87b389ae 0x1244081817f146e 0x16343298381092a 0x162433485850cda)) (q (w 0x2be23b0c57f0cde 0x15423f2c42709f6 0x61451b8af509ae 0x1f9424884970892) (w 0x2bd4169854e8fcb 0xaa421384fb04fe 0x25361a386630cae 0x151422489bb0a09)))) (q (q (q (w 0x194c3f2894d0922 0x19a42c2866d0b1a 0x1d842bf866f0b12 0x15442238ae892bb) (w 0x10942138af50aa6 0x14324edc6630cae 0x6144dd8a3709ae 0x27ae24884970892)) (q (w 0x12542a7817f1585 0x26ec12a49f995ea 0x2bd44fc84490916 0x25744fcc9eb084e) (w 0x19b42c686530ec2 0x19bc2c486690b0a 0x2bd412a47618afe 0x25762478501084e))) (q (q (w 0x2bd451b84d70aa9 0x2574249894f02fe 0xe0433186570e86 0x109c57a825892bb) (w 0x5fc4dd4a0d891e 0x257450684930a16 0x253c57a4a0d8702 0x26843354a0f8aa6)) (q (w 0x26ec1a48504943f 0x283c223844904fe 0x195c151874313b6 0x19b42c686530cc6) (w 0x19bc2c486690b0a 0x9fa507c7610afe 0xb342a78a35869a 0x122421389db15ea))))) (q (q (q (q (w 0x276e3318657054a 0x2bd451b84d70a9d 0x2986249894f02fe 0x1434533c54704a9) (w 0x298424684491376 0x1d845068a0f13b6 0x1614336858d0ca6 0x15fc33785890cd2)) (q (w 0x28142a7448d8cbe 0x109c23f848515ea 0x135c28247618aee 0x5fc0c289bb146e) (w 0x26ec533850493b7 0x140a502c9db0892 0xdea506c54d0e86 0x194403f8a0f870e))) (q (q (w 0x154c118821d0c0e 0x155c33186570e86 0x15fc337858d0ca6 0x154c1bf8a6a94c3) (w 0x298428581e315ea 0x126450684cb0cd6 0xadc3b089db140a 0x19bc24685770cce)) (q (w 0x15fc329866d0cd2 0x197c2c685850b12 0x196432e86630cae 0xd74567865a891b) (w 0x106c219866b0cca 0x19a42bd866d084a 0x19741e4800b0afa 0x10ce005848d0cb2)))) (q (q (q (w 0x19ac1eb89a1148d 0xd741b784cf0cb6 0x26ec51b850b0a0a 0x10cc24b817f030a) (w 0x196432e85590cae 0x19b42be8669091a 0x2c2c086530af6 0x1fc32544338cde)) (q (w 0x86432d86510c97 0x181c12c825b1376 0x123c1e2837f0722 0xdb42c086530cba) (w 0x19b433186570b4e 0xc5c227866b0af6 0x19a42468433063a 0x113e005866f0afa))) (q (q (w 0x1d861b6898d0a05 0x113c005857b0cda 0x15f433484330b4e 0x123433186570cde) (w 0xdbc3da44338016 0x195c227c3c9078e 0x10cc246898d8cc6 0x268600585830cda)) (q (w 0x2bd44edc10304b5 0x281628084fb0aaa 0x26cc506cacf0cc9 0x196c32c865707ae) (w 0xb3c5028a478cd6 0xa8c19887431032 0x2816331865706ba 0x195c530c7b50789))))))) (q (q (q (q (q (q (w 0x162c3298a050cc6 0x2c33485830cda 0x140c29d83c494cf 0x15e400585830cda) (w 0x26845028a67054a 0x160c2c5866d0ca6 0x2c246865d0cd2 0x106c50649a18866)) (q (w 0x111c32d866b0922 0xd741b783311032 0x195c3a786630cae 0x123432c865d0cc6) (w 0x195c15485988e9f 0x155c1bb45998cc6 0x28441ea84ba940b 0x2814195832f0cd6))) (q (q (w 0x14fc2a28257035a 0x28dc32d83c706fe 0x11240c282b715ea 0x166424884970cce) (w 0x19b42c386530cae 0x19743a783c90016 0x10cc005848d0cb2 0x266457a45999342)) (q (w 0x291c24784890aaa 0xd2433685870ca6 0xc5c005835d0662 0x198c32b85a7071e) (w 0xf123a7c31d1032 0xf12502c5a7071e 0x16642d3838f0e9e 0x198c32b84331342)))) (q (q (q (w 0x10ce005848d0cba 0xdbc40c8a1f0cb5 0x15ec336855906ba 0x19a423586650792) (w 0x19ba2ccc00b0afa 0x29a23a7c599131a 0x268615b898d865e 0x1264506c17f1601)) (q (w 0x19ac4d284d30a8a 0x1ed4154865b1342 0xf541e3837f071e 0x194c334846b0cce) (w 0x1d3c33685870b06 0x19bc2bb86630cae 0x2c24684330b32 0x12341e4865d0cb2))) (q (q (w 0x120c3b043d58016 0x15ec334866d0b4e 0x2c33186570afa 0x154c1978a4a8907) (w 0x194c19882cf0cb6 0x19ac2c1858b0cda 0x1d0c32288190cd2 0x155c33186570546)) (q (w 0x120c33785770016 0x206426589ce8b33 0x19642cc83c48e9f 0x123421983d50cba) (w 0xcbc53747618016 0x19ac3b0837f0cb6 0x120c33785570e9e 0x123421983d50b32))))) (q (q (q (q (w 0x1d3e32e86590016 0x19b42c18a050cd1 0x120c33785990e9e 0x1964246843307aa) (w 0x197400586630cae 0xdd61ba87e487ab 0x10ce13f82d30921 0x198c32b8747129a)) (q (w 0x120e2368375068e 0x109413f82c714f1 0x120c1c084910836 0x198c32b8375068e) (w 0x1614336858d0ca6 0x19a4236857f0cde 0xe1c1db43758b12 0x13542a882310c0e))) (q (q (w 0x1d0c4ae827f123a 0xdd417c830b061e 0x1974331865706ba 0x1614336858d0ca6) (w 0x19a4236857f0cde 0x1ecc51b43758b12 0x109c24a817f1376 0xe064fc89eb0702)) (q (w 0xc3c13f84d513d9 0x11b41ba83810616 0x194c33686690cde 0x16342c285890afe) (w 0xf5400586630cae 0xb4c4f38a7886eb 0xcc41e382c70703 0x15ec33686630cae)))) (q (q (q (w 0x15f4334831108da 0xdd432f83d50016 0x15f433483110792 0x197c005866f07aa) (w 0x1ed43d843b786ea 0x195c241c36f0662 0xdd432f83d50cc6 0x28bc334448d876e)) (q (w 0x123433683d50b06 0x1ed41ba865f0016 0x160c33483110e8e 0x198c32b848d0cda) (w 0xdd432f83d50016 0xedc33187af076e 0xdd432f83d50cae 0xdd620d84028017))) (q (q (w 0x142a1dbc3090661 0x4bc2a743d583c6 0x16661a484de891b 0x6ec282474f8a0a) (w 0x1ec60d181c68ec3 0x1f96303838b13a9 0x258248ec38b0a65 0x25762e2894d94ea)) (q (w 0x4ac1148a370306 0x181c1c585349343 0x96c333843f1342 0xd7400585670abe) (w 0x19a432f8257040a 0x28dc0be895c9343 0x15b42af886c92bb 0xd740eb895c939f)))))) (q (q (q (q (q (w 0x13e24aec25901fe 0xee24eac56d0abe 0x76c51b49eb951e 0x1f824fcc1b3045a) (w 0xe2c4824a1f8abe 0x257410289f90c0e 0x19a400585670abe 0x241632f866f1342)) (q (w 0x131626384c50881 0x157c20b81d509f1 0x2a3c303495d8ada 0x60c51b82291343) (w 0xee41da83070b8a 0x95c12d812b0abe 0x23a451b4a478016 0x96c09585070376))) (q (q (w 0x16a4523886504ae 0x157c1dc4a478cd2 0x299e1b0865a9497 0x19bc32f8905148d) (w 0x291e0eb8a36920b 0xed418385c502fa 0x2c2af825901fe 0x26e410c89ba94d7)) (q (w 0x27e44f586069373 0x16a4005855f14d6 0x2d41dd49eb8cd2 0x5f42f385c5060e) (w 0x16a4005855f1376 0x27ac43289b904b2 0x19bc48286690016 0xe1c1dd45a98cbe)))) (q (q (q (w 0x26e60e985ca920b 0xef24ddc36b12c1 0x22324f5c361074a 0x584125488d8a26) (w 0xe541c8827e94d7 0x29ce2948a1094df 0x2952538c38714e1 0x6bc1014a7589d2)) (q (w 0x2a362928a109503 0x12ca547c2c91429 0x54a557c3490682 0x57c4fd4ac382f6) (w 0x54a565c0b91593 0xd0419a4ae982de 0x2be60d7855095ef 0x223e0aa888f02ad))) (q (q (w 0x29257ec0eb0809 0x14c17a4aff8106 0x2c1e14e882c9603 0xdca162c2c5057d) (w 0xc4c1e34b0d91e6 0x2c460be8a28961f 0xa82589c22904ad 0xa8603180670202)) (q (w 0x1ac08482ad12bd 0x7f4043811e92bf 0x2c5e0758150962b 0xb2a58cc12b0929) (w 0x4c401b42cb89d6 0x190a58dc0990136 0x28e41b94b1d80fe 0xdea58fc34715b6))))) (q (q (q (q (w 0x44421b4b21856e 0x2c96070813c9647 0xfba559cab30a05 0x44421d4b27881a) (w 0x34c0b788569653 0x4ac0d7823c9657 0x2cbe0e28202965b 0xb1647782c505e9)) (q (w 0x223a598c3cf07e5 0x27ea599c157004a 0x11bc0a94b3582d2 0x3140618156966f) (w 0x98c13288ee9673 0x2cf624785029677 0x24ea582c04f1609 0xc542e9493b815a))) (q (q (w 0x2cfe0b0815f0e0a 0x39607280e3110d 0x2f2443c1610f2d 0x15cc09c813d007a) (w 0x217c38c403d8ade 0xf942488712817b 0x10409e456f87c6 0x2af62a48abc9683)) (q (w 0x4ea5a1c11103d5 0x2a540ff4b4582c2 0x2d1e2ae8796952b 0x11425a4c0e10271) (w 0x3841fb4b4b825e 0x71a1fbc13903d6 0xa7c17a4b4d818e 0x274e236830f13a6)))) (q (q (q (w 0x225a5a7c41b0809 0x3c406a80d301ee 0xc3c4164897838e 0xf241c887c296a3) (w 0x2d5601c813c96a7 0x154a5abc5270a99 0x120c3d7444d889a 0x1ed25acc7730907)) (q (w 0xedc1e34b5b851e 0x20b25aec773078a 0x1dcc17982f7061a 0xaec41682f096bf) (w 0x1f1c3b9833106de 0x26925b0c917009e 0x275e265852513ae 0x39a5b1c29f1059))) (q (q (w 0x3401e80010b3e 0x1dc37a807100de 0x18e4377836300ea 0x605383a90d5e) (w 0x361db834d0a0d 0x437d8b5d03ba 0x25945af87c307d2 0x1a542b580a5004e)) (q (w 0x1ac43e387730e9a 0x245c47a804f002e 0x60b180a70752 0xcc2006c00d0f85) (w 0x341e482f30576 0xf63b98b5d08e2 0x343b98b610791 0x1f1c3b98b5d007a)))))))) (q (q (q (q (q (q (q (w 0x68a006c917009e 0x8ec2bc81c70a4a 0x4ac06a80f70ff6 0x95c12d8443014a) (w 0x1bec0e986950ad6 0x11e400081c9001a 0x4d41d486b10ee6 0x22c48b88f5009e)) (q (w 0xa743ae400180aa 0xf241e382f3068e 0x1dcc236831105ea 0x249c2ae893a801b) (w 0x24c40b180a50ff6 0x1ac447a804f001a 0xf63e389170752 0x77437d8363001d))) (q (q (w 0xf434a84430752 0x154053800101e6 0x1ac40068931026a 0x245c47a804f0f8e) (w 0xa8447640018752 0x6c00085d10626 0xea43b980a5004e 0x17cc48b88f5009e)) (q (w 0x20405240018752 0x13c0008613001b 0x61d4891711ea 0x2c1401288371059) (w 0x1e94007c0a508ea 0x1eec00087b91256 0x245c3b9830d0752 0xf44b287a4807b)))) (q (q (q (w 0x1eec1d487b9014a 0x245c000892b08ea 0xf61e784a28003 0x15629384cb12d9) (w 0x11b4037c4250921 0x1d62be898680e3 0xb9203bc40b0859 0x1624549459f850e)) (q (w 0x1abe32386948c73 0x1cca377caaf1349 0x159c507474d8b16 0xc2d6475d8ae6) (w 0x5ac4a447b98e2e 0x49c09047bb82e2 0xc31548f582a2 0xc3d249318d02))) (q (q (w 0x15cc2b3837a9277 0x283e260888a930f 0xc06280c302a1 0x7c0614a9381be) (w 0x27d25afc15302a2 0x9f44d24b61865e 0x1d725b3c3e716cb 0x2d7c100475d856e)) (q (w 0xd0c19b4b69822a 0x2db61818a9e96d7 0x2dbe10983891119 0x18b25b8c11b0c59) (w 0x2db25b9c6990006 0x2caa5b6c5730ae2 0x24e43bf4b2b88de 0x11bc0a8477f896a))))) (q (q (q (q (w 0x2dde1c58a1e96eb 0x124c24b82cf10f9 0x2dee15b869496f3 0x18b25bec3cf1215) (w 0x45c0624b7f809a 0x2e0e0b78b751703 0xeea5c2c0870c59 0x1dac3384b878602)) (q (w 0x1a5419786928ed7 0x2e2e54882909713 0x2e3634d82870d25 0x2e3e07f80f902a1) (w 0x2d82482c0af1209 0xd0c19a4b918ace 0x22e645c84dc9727 0x2e56349877d0d29))) (q (q (w 0x802595c4491655 0x19725cbc115115a 0x3e40a74b99870e 0x22e426d4b9b81fe) (w 0xc0418386d089b7 0xe141c386229173 0x19f4043863c973b 0x2e461c38b90973f)) (q (w 0x12d25d0c57312c1 0xde25d1c5770c0a 0x199a5d2c5730ace 0x1de43b5475d8eba) (w 0x2e9e2d384968ed7 0x25ea5d4c30305c9 0x19a24bdc5730abe 0x179c332865f0c9a)))) (q (q (q (w 0x19343434bab8cda 0x2ebe1168930975b 0x2dca5d8c3011541 0x18225d9c931047e) (w 0x9625dac67d070e 0xdac3b44bb7824e 0x16542d9828c8ed3 0xf1c16880a0851b)) (q (w 0x13400345b3872a 0x90451b4bb9808e 0x1d7432f4bbb96e6 0x1d7632e86590c0e) (w 0x1bf25dec38b12e9 0x2e765ce86130716 0x177245dc8bb0da5 0x13da5dfc5e10982))) (q (q (w 0x273a5e0c56d0abe 0x8410049cf86d6 0x47a5e1c087014a 0x11ac1ec4bc5824a) (w 0x2f2648883a0978f 0x31c0ff4bcb878a 0x2f3e265854e979b 0x2db25e8c04105c9)) (q (w 0x15cc5254b6d8082 0x2f365e18bcc9497 0xb125e9c21704ad 0xb4c2284bd588ea) (w 0x2f662a8854f17af 0x37a5edc0870149 0xc1c4e44bdd82e2 0x2e562b98b949393)))))) (q (q (q (q (q (w 0x2f7e13982750741 0x23ca435cb9d10d5 0x78c12d4b9d97be 0x2f5e5eb855097c3) (w 0x2ef62b9855f1779 0x2f8e29483d70809 0x2f9618c831f04fd 0xe6c16687b5073d)) (q (w 0xaa44df4be7869a 0x27025f4c5050a0e 0x2fa426f834904ea 0x55401081209383) (w 0x3e40698b8f17d7 0x87412a4b8f81fe 0x9b42d38a8a97db 0x11ac45a4a8b84ea))) (q (q (w 0x2fbe2128498916b 0x2f9e2a78be70aa5 0x2fc620d846b0925 0x28ea5f9c3ab153d) (w 0x11ac2174a3b8a46 0x153a5fac4950932 0x2fde29384d70442 0x2b4a5fcc58d0ae9)) (q (w 0xf0a569c3af0ee6 0xcbc51d4bfb8b4e 0x2ffe19784a697fb 0x135c2aa81b30a09) (w 0x300e190827e9803 0x30161e2834d1795 0x1542603c4e907d9 0x11b424b4c098466)))) (q (q (q (w 0x30360ee89f29817 0xa5441682c71429 0x161439c4c0f8aee 0x1a5a40fc81f0e16) (w 0x15523d0c9330f42 0x2012499c39b046a 0x7740e348058a4a 0x2196432865e9823)) (q (w 0x304e34583630bd1 0x1b8a60ac2a50861 0x14c3618987056e 0x70c0a749878db2) (w 0x5dc1934c1784b6 0x30660128c1702f2 0x261c0528793001e 0x1ab413f83911252))) (q (q (w 0x2ce24c3c37f0dbe 0x306e23a8b3b001e 0x306c60c80950111 0xf1448883c9014a) (w 0xd8c2dd409586ba 0x4cc42b4c198bca 0x77460c4c1b81b6 0x11c193817904b6)) (q (w 0xf2404a804d00a6 0x306204ac35d1222 0x7741938053001e 0x96412b817902ee) (w 0xf240f38987012a 0x3e1ae83c51222 0x2f7a04ac117182d 0x75c12b82290456))))) (q (q (q (q (w 0x305e0ee850a930f 0x261c0018c190fc5 0x9dc12b825b0256 0xc0b58094983b) (w 0x30643c94095809a 0x305c60e81d7012a 0xf140078277054a 0x2d32007c35d0792)) (q (w 0x307e0018c1d8186 0x6ec0958c2181be 0x217c283825704b6 0xd8c2fa4c2383ba) (w 0xd843844c2586be 0x17c2612cc250c02 0x309437486db06d6 0xd740078c23184f))) (q (q (w 0x30a60ed825a801f 0x3e0078c2b82e2 0x1334214891104fd 0x1a8c34b8507157e) (w 0x68c349836306c2 0x1a3c34c835d038e 0xd8c3514c2d81aa 0x3a461681df0d26)) (q (w 0x1a6c5ca869c985b 0x45c0ab87c108e6 0x70c17c8b7f0c5a 0x1a5c0ec8b730792) (w 0x1a4c1b183610d46 0xa9451a4b9586ba 0x142c1e48911078a 0xd8435186970a0e)))) (q (q (q (w 0x30b45ca869306c6 0x3c34c868f0bd6 0x90c11f81e706ba 0x10b42478b36801f) (w 0x9e41934a35854a 0x23bc3484b3784ea 0x30b61c38a3a972b 0x1b0a617c2b70e59)) (q (w 0x71a618c5ef06c2 0x11cc41b4c338362 0x3a40b8814e906f 0x1c0c1b085fa986b) (w 0x17fc1b08706986f 0x5ac11782549873 0x30f601081509877 0x9e41c784510aa9))) (q (q (w 0x19b41b1865a987f 0xf2413f82a5182e 0x195c1ae8ac71222 0x299c32f4c418cc6) (w 0x3c3b585e71882 0x3e121855f03ce 0x2b2a61ecc3d02a9 0x7d40e34acb8afe)) (q (w 0x3f40aa41f58f62 0x28d417a4c418206 0x9cc4e94c4396c6 0x9cc15f874493a7) (w 0x311e05889fa988b 0x1c9a5e7c525179d 0x214a624c5d912c2 0x142c6134853809a))))))) (q (q (q (q (q (q (w 0xa1c5984c4b86ba 0x15c42b683f2989b 0x15cc2b38536989f 0x30c59d86328a6f) (w 0x314e08d80c698a3 0x15e262ac1ff0402 0x23341c04c5788e6 0x169c5f2818c8703)) (q (w 0x316e231877698b3 0x3176139827906e1 0x18121ebc26907ad 0x4bc1e9460584d2) (w 0x15ae2b5877287a7 0x2af262fc2670185 0xf942294abd869a 0x26fe1f189be88a7))) (q (q (w 0x2ae2412c4691049 0x11ac4f34ab98a4e 0x233613288cc93cf 0x2b52630c58113f5) (w 0xc3c0384ad58636 0x1f862bd87e080e3 0xb2a446c57d1119 0x11cc58b4c638752)) (q (w 0x2cae06d8b2a962f 0x1df25f1c57717c5 0xeac567477d8756 0x239613b88e4959f) (w 0x1d1a632c4eb14c5 0x1dcc2d447478546 0x18e61d386388b53 0x2c8a553c589154d)))) (q (q (q (w 0x21444e14b238a42 0x270e28b8a2290a3 0x2b82511c51910f1 0x162c59a4ae184fa) (w 0x2d161208b44966b 0x24ca5f4c85f17d1 0x15ec4a2493381b6 0x255606d895498cf)) (q (w 0x1102522c5891489 0x161450e444187ba 0x31a61d4837c943b 0xeea635c3a906ed) (w 0x147c21d4c6d8746 0x24762bf891c98df 0x4ea262c3dd0989 0x2ec0724c718482))) (q (q (w 0x39623785788177 0x2fca5b7c58b16dd 0x115c4f44bf388c2 0x31ce1d6835493d3) (w 0x282263ac5850779 0x9043b14a098a4a 0x310e23a8c4298ef 0x22421fbc24307ed)) (q (w 0xe8c1dc489188d6 0x252606f894898f3 0x319254bc527152d 0xe9c5534c658752) (w 0x2c8e2318b22954f 0x29c2511c5831445 0x16045644a718746 0x2d1622e8b449593))))) (q (q (q (q (w 0x242a633c51118cd 0xe9c522490b88c2 0x282e1d58a0a874f 0x27ea522c57f1541) (w 0x2dc50e49fb8b1a 0x298e1d48a62943b 0x27a2162c0530589 0x13a457649e98a26)) (q (w 0xea61d4898c9543 0x31da4c6c58d188d 0x258c6214aed8b16 0x22462c6889092c7) (w 0x1142528c4eb14a1 0xc045e84c438252 0xafa1d2c3a5050e 0x138425a4bd1804e))) (q (q (w 0x1fc5b044e19272 0x311a63bc387188f 0x2a4c51b4c478ace 0x125c24a83e30266) (w 0xf24180865e98f7 0x2fd44af82a90b8a 0x196409881330932 0x31ec237846d146e)) (q (w 0x96447d81db03ba 0x31f617c824304b6 0x7240ee84f90cd9 0x261263fc56d0abe) (w 0x952640c5730abe 0x1782641c1d70456 0x482642c6d70602 0x321e0a88c3d0252)))) (q (q (q (w 0x322654981d704a9 0x322e0ed81d71525 0x21f2646c33113d9 0x143164c8f84e6) (w 0x13446581529923 0x79c3b5846f0c5a 0x31f663e8c93847e 0x32562b9856d1305)) (q (w 0x3bc64bc69b001e 0x233c5a888ee9933 0x15cc2b6835896a3 0x324c0e1825a9937) (w 0x1baa64ec46f02aa 0x291630886db148a 0xef2523c1db148d 0x3c2b9855f1342))) (q (q (w 0x268632f824318fa 0x27e412c4c9f8486 0xe844f849f984b6 0x1457a8ca1922a) (w 0x96431381db03ba 0x27e464f8ac704b6 0x90c2af8c9d0cc6 0x6bc0d14c9d9926)) (q (w 0xf8c1f28492993f 0x329647d8c929947 0x10bc653c1dd04b5 0x5442498a8501de) (w 0x329454981270266 0x1c92652cc931946 0x962654c6d7050e 0x324c6148c93194a)))))) (q (q (q (q (q (w 0x245418e805a994b 0x23ec0ed81dd18f6 0x90c2af825b04b2 0x27e44d08ca51926) (w 0x26866498243194a 0x199432c859f0cb5 0x2684235846f08da 0x15cc2b88c9d0072)) (q (w 0x102a2cfcc7d0486 0x3a442b49a185da 0x10ba4fcc46f01de 0x2dfc0aa4c7b991e) (w 0x323e0778be898fb 0x2dca5d4c2871751 0x2e06648819f1702 0x8fc0f38b7f0ed5))) (q (q (w 0x324c64c81549927 0x1a4c11f81e70ed6 0x31144164c99847e 0x1642162c2c5105b) (w 0x1a443168c9d8052 0x3bc0a9823f1932 0x79c3b58c9302aa 0xe1c6234c93994e)) (q (w 0x197c335865b0cba 0x30a623c2430c0e 0x32960018c9981be 0x1a6c655c9830d25) (w 0x329c3b587c108e6 0x79c2b9856d1926 0x324e11f800f0486 0x79c3b58473192d)))) (q (q (q (w 0x325e11f82430f82 0x182a656c23f0d26 0xa1c5ca4caf8156 0xa434d8c9b0502) (w 0x18b40aa815301de 0x1dac007869316fe 0x2e5611f8cad03ce 0x32c62028a910861)) (q (w 0x544659cc3d0189 0x252265ac4731096 0x4c129810b024e 0xf4413680470856) (w 0x5540e3819f018e 0x322a215cc3d02a2 0x1e0c2d24cb787a2 0x15b42af85bb0b5e))) (q (q (w 0x724649859f001e 0x30f4649859f0856 0x2e52215cb95196a 0x2e5465b8151176e) (w 0x6bc1294bb7987a 0x10ac5db81c70f62 0x2e82215cb9503ce 0x940a74bb7801e)) (q (w 0x169265bc04d014a 0x3c3c98633192a 0x10ac23a8cb5196e 0x32d646683c68857) (w 0x1ce24eac00f13a9 0x3265bc725081e 0x96c5ca4cb9809a 0xfc2215c42b0386))))) (q (q (q (q (w 0x271a1f8c5710ada 0x16a45ca4cbb801e 0x10ac121852d0b3e 0x32fe4468666997b) (w 0x245402d88f306fe 0x157c65e8259040a 0x10ac2cf8669172a 0x291a2cfc2431926)) (q (w 0x19bc12d8259045e 0x90c2158b950b3e 0x167e52382568857 0x16a40c1817d15ea) (w 0x11e418385c5172b 0xebc5ca4c93875e 0x3c2b9894c972b 0x10ac5ca82430b8a))) (q (q (w 0x11e4121823f0ca6 0x164c54d8436929b 0x14d41078a2303d2 0x15c42b3855f087e) (w 0x199c12186610c4a 0x23cc1bf866d07d2 0x157c0ee891500b6 0x7a6121823f0ca6)) (q (w 0x15b429288f90a9d 0x77433681c9001e 0x8fc329855f04ae 0xf5c201420f8486) (w 0x298c2a782810aee 0x1974107866b09ba 0x196c20b81e90cde 0x4bc12b81dd0cda)))) (q (q (q (w 0x15b406c81230256 0x194c206842b001e 0x253432f8ac7047e 0x2c820f4c2430abe) (w 0x197432c820f80fe 0x15e4333837f08e2 0x1ec440c852511e6 0x8ac4c080f70c0e)) (q (w 0x10ac2b9856715ea 0x8fc32981e704ae 0xffc25a46258486 0x243c00d80628cc3) (w 0x81465f48f98086 0x291c312866f04ae 0x2a6e121823f0ca6 0x1ec257ac0f703e9))) (q (q (w 0x316406a8cbd81ee 0x23cc40c805b04de 0x291c54d837f078e 0x253432f8ac703d2) (w 0x194c0f3842b0abe 0x7a61218663047e 0x141431380051941 0xd4c12b81bb0452)) (q (w 0x1034331855f158e 0x5fc0c28a37148e 0x8fc32981e90cd2 0x1f924a6c2430856) (w 0xd4c12b88130452 0x171400785730abe 0x61451b8a470312 0x194c0f4866902fe)))))))))) (q (q (w 0x253432f842b047e 0x6c48041e98486 0x4ac312823a8fcb 0x194c0f3842b04ae) (w 0x31fa312c243047e 0x90c11f8653001e 0xef45ca8af0929b 0x15cc2af86691926)) (w 0x8fc329842b001e 0x197c5068af18486 0x8fc329842b0c4a 0x312c2430c0e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,778327),(1,1026919682631073931),(3,9664806928),(5,95663820357678),(6,10537255051),(7,5973205051),(30,36876591452328371157786674),(42,1139547611231699131),(45,8301953677456122576942),(55,9187564047075276095689),(56,1121528814205788361),(58,37783285803525794504884283),(59,594283158540450264216363139238),(70,35667259750294327170621519),(72,8781686121363144245387),(74,8412584591307429970059),(93,2089335797133173826439968242941962),(94,15369437304),(95,34458075442046894512341010),(97,13020487818),(98,13020520586),(99,13020586122),(100,1859722),(101,14905419600110310195234),(102,13020504202),(103,13020536970),(104,13020602506),(111,107214464712872),(114,16779190447),(115,1324114368224616454),(120,126455515512999),(125,13423141001),(135,531478088249958470),(137,1085498366039531569),(142,102266259734699),(143,95669055742090),(144,102266125508746),(199,1080969475564880016),(200,75264635363109006095352008),(205,1378164161628233746),(209,133053390684339),(211,34458075464564892649193490),(244,1040427178481147963),(250,9261355500028216901798),(263,302089711819709745462004637725),(302,9298244511517264969931),(304,131957301878956),(309,14942313105852063088706),(326,282281160255261575416230772770),(328,13826064583),(329,596759038582145566411354333360),(330,71939572706206877792927938),(336,936858133631975564),(350,13826097355),(351,13691871370),(354,8781686120811240472714),(357,517965640301740119),(368,3948026620171965292614),(404,1080987070167130256),(406,2028466291749516060052333485178886),(408,9187505493132019597506),(410,1736915),(411,16242082003),(412,1982675),(414,123314123368387317909225538),(425,9334921797191863697454),(435,74961886894908745120989246),(442,9187564047074940698822),(448,338961285274405783328362387993319444119746),(461,9335079443521531822237),(466,33249260505578484384784401),(467,4501537040870077489214),(468,517964540790104138),(473,8781627574567988461769),(475,75264044999737504878420162),(479,4169401060405654323217),(488,1876106),(489,15906513073),(490,1121523865061171369),(491,1982691),(492,1884387),(504,4464621029225151324198),(507,455598810753072131985264468010),(524,13282196226605859799080),(533,11811676219),(534,1080992019110232232),(535,1117020816129196200),(536,1117024664621220008),(537,4888650044064862661540323073261762),(544,2535581007851665260734022372622370),(545,8855306451275415355536),(546,13429788193594314162220),(550,9335178522163913654445),(551,9335174022963675136194),(552,131957301805228),(553,138554371711148),(577,9335174022963675128002),(582,9335178535356912246957),(610,2535600817311215543840439949131810),(612,13724918087124272185396),(620,1121515068766748853),(621,75567014414489848808702132),(622,1117027414004367540),(623,1135041812513849524),(624,76171551124784806201032882),(667,3948013104425213616154),(693,16040599647),(695,130857253339248),(711,14351864145614343323654),(712,1071983169044562062),(713,14315123789751604543522),(714,15089887040847405711394),(715,136904298856649),(716,1135041812513890484),(717,11745312907),(718,3186983),(719,869298093853868078),(720,8892344067255361183910),(721,3350835),(722,15436169318),(723,8892357587952331268290),(724,9298240000218438680622),(725,15052993570294320398402),(726,16241475698),(727,16107257968),(728,10470113308),(729,1013422628717961364),(733,16644128888),(734,1130602),(737,136355079839911),(741,562985691509096496),(754,1130520),(770,16040878255),(786,69822255295307560862081083),(787,11678072878),(789,12483379258),(790,12886032448),(791,136355885326525),(793,13825556558),(795,133603213525146),(796,508960090113040416),(797,12953551017),(798,15033516128),(799,8818570594063763251375),(801,4612167936026263920666),(802,626470506477604812164561510594),(803,563003285842886688),(805,4243165518152532975645),(806,4464621029226963206169),(807,1135006073687965820),(810,9335174027911947329752),(816,75566866831528410274480295),(855,7084112727590109184032),(887,1126034063570518233),(925,8264925050529462878257),(926,864786795631353905),(927,1126033510123397274),(928,126457662546031),(929,1026942225639678146),(930,1071970524325290126),(931,132505715466441),(932,131956831797359),(933,38688024583651682209234961),(934,1135039056150757441),(935,76171514204269013099806900),(936,38690127764709004070862910),(937,38690127778219802952974398),(938,6161744005855139651682),(939,614090803816416130059610947782),(940,1026940026280878283),(941,589328375478400849638631948430),(942,67707446740689703416479770),(943,76473782579687914745856205),(944,1121523863249158325),(945,38689795484596856347287584),(946,1080949679992873053),(947,1071971074416164935),(948,4464621025928226742289),(949,105565599940671),(950,1523835),(951,16644882551),(952,131956831281259),(953,1835103),(954,138554640031945),(955,33249407921889691860066318),(956,102266258858047),(957,9335178538109382705364),(958,3948067152569081397327),(959,76171551124784806201073842),(960,34156212980577554080808998),(961,38690090871220856651710520),(962,4612231016111619637304),(963,1139548161054187691),(964,1071984270166999215),(965,68311392898444387619962926),(966,9335178538109382574258),(967,132506252411087),(968,13892968602),(969,1130582),(970,138548062683182),(971,4722659249834732945440),(972,132504104665257),(973,132506252411081),(974,138550948356154),(975,1008911882130563130),(976,138553499058305),(977,123158188269658),(978,1130586),(979,16912449631),(980,16912564348),(981,9298028310144627409052),(982,12953518141),(983,9335079445721628926146),(984,1089973376754548902),(985,1139547609419415733),(986,9335079445721964413122),(987,1139548159443738797),(988,1089970077414260850),(989,68915929924028158407221423),(990,9597304910),(991,16778911919),(992,1076465869292830766),(993,8412728724089973891266),(994,8301989711202151415872),(995,1876063),(996,954875284611940490),(997,139105000005852),(998,138555109113975),(999,8781442908839042203787),(1000,139101174358189),(1001,9187573042176412975271),(1002,136354475204704),(1003,13892796555),(1004,13893066891),(1005,8523422688884410425519),(1006,9298028306845622304814),(1007,1071970522580246698),(1008,563016481593065532),(1009,98967590600790),(1010,7674746360701922713739),(1011,139105000005820),(1012,136351925067834),(1013,1139547611231617208),(1014,16980492475),(1015,9224241334399545000109),(1016,137455262802098),(1017,137451504287883),(1018,1139514072368496794),(1019,105562713473088),(1020,78624410157102),(1021,12550627418),(1022,8818412964777196601498),(1023,1117025761380720704),(1024,133053792837696),(1025,1085473625686343855),(1026,1139547611231699122),(1027,136352327803005),(1028,76473745654665222408388792),(1029,36876480672772091640733722),(1030,136348099592257),(1031,9298172437973059895374),(1032,9335137992517120303182),(1033,9298028305192797995054),(1034,1139547611231748312),(1035,136352327802993),(1036,1094498417932353582),(1037,68009899673635630839889984),(1038,1121524407836917846),(1039,138555109933185),(1040,136355549806721),(1041,136354475802753),(1042,1121524411997741135),(1043,132504104698029),(1044,139104395731117),(1045,16644874359),(1046,8781686120812851085450),(1047,589328375773548755368344617158),(1048,127558852591791),(1049,38690127764705705535979582),(1050,131956831969391),(1051,127005338452110),(1052,936862535369744523),(1053,1089997560506671187),(1054,1134992872366907451),(1055,37783285812532993759649854),(1056,8486340029205837258813),(1057,8929061886975671803965),(1058,8781492448434473517195),(1059,9297942725251046023214),(1060,927847083804196911),(1061,130857387450534),(1062,5132063720829920483788770644697288),(1063,126457662529622),(1064,76171551124784806201295058),(1065,1071959527463968907),(1066,8892402627796627202221),(1067,614091106047893552814687125672),(1068,16107036775),(1069,16241320039),(1070,1126006022265544874),(1071,16711983288),(1072,1085498366644265136),(1073,16107552879),(1074,1117015864567865390),(1075,123152752181295),(1076,123156980162656),(1077,138553498763357),(1078,38690238458686994794610744),(1079,8855301943827295961232),(1080,4611978786491785805853),(1081,4612217503663067455550),(1082,38690090871222504845148185),(1083,7084382987553988771984),(1084,316950433490470860305430569052),(1085,9298010295746184970396),(1086,138554371571884),(1087,106115221561517),(1088,12953518253),(1089,1126002723596443802),(1090,106115221594291),(1091,38689795484595757036986400),(1092,7489927593561005318242),(1093,38690238436167345779466269),(1094,563012083009683516),(1095,8781487944834846146698),(1096,41377110001477604666076760561070604320),(1097,6530723898583773806624),(1098,36876480744837932821069866),(1099,623991300155740482876298608796),(1100,5111763965556690314089785361506460),(1101,76171218835662161023672476),(1102,9150422825756194070571),(1103,8892357580805304344770),(1104,38690238463189493366611997),(1105,38688024583653332080656413),(1106,5276264235128024588330),(1107,11476877451),(1108,1117027414004408500),(1109,1139548160517701813),(1110,1071960626908471438),(1111,1071952929991499918),(1112,106115489988777),(1113,563003285842771994),(1114,1085497268072218825),(1115,6973445756352802979872),(1116,1080977166776803345),(1117,9298248997517256466510),(1118,1085491220020134095),(1119,13892706350),(1120,8596759265629327523896),(1121,1080959577744744497),(1122,38690090871215907775381529),(1123,1080943079768596527),(1124,7084252354570109820987),(1125,11476779147),(1126,1026942225639629000),(1127,114363102478511),(1128,8855301946026721869968),(1129,614091106047893552814687387848),(1130,9039931536143424225474),(1131,1103501219409182857),(1132,134705275699413),(1133,76171219038349435975999696),(1134,37783433413511580656353362),(1135,1116998273120764077),(1136,7084387452663326171179),(1137,8412710709141372993730),(1138,9298280542513911234761),(1139,7084401006900636123292),(1140,1121515066820534441),(1141,8744779075131332714570),(1142,1013423729169449105),(1143,113813011087535),(1144,1085491219147604166),(1145,15101296841),(1146,71938059974096597565096074),(1147,15369617503),(1148,114358941212808),(1149,12953493680),(1150,1139548160517701693),(1151,7674746346957356253324),(1152,7674746360701251584139),(1153,36876591452328371157786706),(1154,38689205319406831364448273),(1155,4501284810151336165391),(1156,1126033512673812693),(1157,4501487493027436552234),(1158,9298280542513307254996),(1159,10335953035),(1160,15101264077),(1161,36876185524866912287866959),(1162,16644841677),(1163,1687647),(1164,13892706399),(1165,1139548160517677269),(1166,4612235521360111566877),(1167,5132068675008003042503825859084482),(1168,11946737721),(1169,72544146228911994165379216),(1170,1126003273486450845),(1171,12483027002),(1172,85767678812187),(1173,11677720622),(1174,38690238463185095253000221),(1175,1121530462131003561),(1176,837768498281513018),(1177,76473561164692741804105885),(1178,14564311239),(1179,38689795628729638756548625),(1180,1126033512673747122),(1181,1026919682631073882),(1182,136905573990569),(1183,131949650640955),(1184,133605831098555),(1185,123708816728209),(1186,38690127778220902934364222),(1187,6604483882421530288210),(1188,1026919683100868776),(1189,36876591438814822623879230),(1190,833261595554996283),(1191,8892402629997260972201),(1192,563012083009732682),(1193,9187564047074940551344),(1194,596759038582087010818897346733),(1195,1126034609567867050),(1196,9187573055923462873301),(1197,16309403835),(1198,4464621020978344173593),(1199,1049453074198962316),(1200,4169401061505165950993),(1201,8597218680074145185934),(1202,1071971074416271499),(1203,38690127764698557099524143),(1204,38690090871215907842564121),(1205,38690127778218153685532734),(1206,1126034063570518203),(1207,13892796561),(1208,38689205319406831901343773),(1209,1085498367583994025),(1210,38690090776634818377809945),(1211,4722929486155488100384),(1212,616559428347311871236395253830),(1213,3579064710501799034897),(1214,430846659723621842732498403360),(1215,126455716888743),(1216,139101174431901),(1217,4353895523840026140751),(1218,38690238350587407785787421),(1219,121509525332149),(1220,7711315536895518933024),(1221,9187577559523492823249),(1222,4612122903329330561053),(1223,16980533486),(1224,1163291),(1225,101167016583337),(1226,9335178535360469106861),(1227,7711315536895518933080),(1228,128106058088617),(1229,9039454100151123722290),(1230,1035929081311772840),(1231,1080992019110232241),(1232,71939609680760918351593615),(1233,130307229155533),(1234,1126034063570518228),(1235,106114818842790),(1236,9187550532427432263849),(1237,1071984270166999209),(1238,1121527164602957993),(1239,1126036812349587637),(1240,1121523315976560841),(1241,71939646596776409689555138),(1242,1121530463808970968),(1243,1139547611231781084),(1244,4612230989720387452953),(1245,36574175444404033942659089),(1246,16779190479),(1247,1080992019110232231),(1248,5111783787408652626005323712725159),(1249,4722929492202801815581),(1250,38688024583653881836445721),(1251,544999334170386520),(1252,316950433158321369041252646929),(1253,4888650045271869600873291539251232),(1254,71939572706206877860036747),(1255,37783396492990287110930457),(1256,3468402267055859392541),(1257,1135039611141693582),(1258,544992733744816184),(1259,9335174031210750689505),(1260,1139544312227045589),(1261,128106058154153),(1262,8154037394664548073504),(1263,6604483851631446155306),(1264,15101239504),(1265,1085498367919128681),(1266,626471413319579506172942155970),(1267,1121528814205984976),(1268,4612217505313006010430),(1269,4722803379867624931353),(1270,136905573990593),(1271,3579091739248066830368),(1272,8892357587952868163778),(1273,869297544769175725),(1274,4501442453732627988506),(1275,136905574113449),(1276,74962293209725405033259175),(1277,4612122903329330561056),(1278,13892796462),(1279,95669055742107),(1280,9224214307853307166858),(1281,1035929081311797422),(1282,76473450448213247899869378),(1283,8375384821547146109007),(1284,626471413319597518921848758476),(1285,4722897966455654572094),(1287,38690238458685343916318749),(1288,16779190503),(1289,626473226450018476239028289730),(1290,1071971074416672966),(1291,16779108559),(1292,623997044324460250020454170818),(1293,38690127778218153081495614),(1294,4464548950739855573017),(1295,4612231017210392862780),(1296,990908476791406732),(1297,4612231017211802509404),(1298,8892402627796627038377),(1299,120956816359563),(1300,106114684657821),(1301,990887586070429742),(1302,990895282651758619),(1303,132506252443855),(1304,95669055742095),(1305,38688024583653881299574809),(1306,70428415436174596618125454),(1307,810743601982406702),(1308,76171514199764864455123152),(1309,3468402267056396263453),(1310,4888650036809388863586282358145084),(1311,292188609947429304022713688143),(1312,71939572706206877927170248),(1313,71939572706206877927145666),(1314,76170591479679884573933600),(1315,869296444586426414),(1316,9039454100151123853394),(1317,436899747295911968),(1318,4612231017211802476632),(1319,36876480744838482845556810),(1320,38689869474259875979255870),(1321,6825871803763126566944),(1322,38689980177243965640654907),(1323,38690238463189494776291388),(1324,15637946537),(1325,38690127751196555317272638),(1326,132504104689837),(1327,8966153550553823953064),(1328,9335079445721628868802),(1329,4353949565386287145030),(1330,136904298954965),(1331,783679667449479193),(1332,4243174525901812154442),(1333,38689795484596856615723040),(1334,8117522258919379148940),(1335,8412728729037172129949),(1336,436899197540114461),(1337,133606837903547),(1338,38689869474257676955795515),(1339,302092130261716851470801526863),(1340,71939572746739824530636994),(1341,13466573562360965169186),(1342,139101174366365),(1343,132504104698001),(1344,9224223320000834125978),(1345,1085498367919333575),(1346,1085498367919333552),(1347,6530723898583639613472),(1348,9335178534809706602674),(1349,9298244507668705976521),(1350,139104530342119),(1351,8781717646560535863494),(1352,1071983720075436198),(1353,71939498793112749145948328),(1354,76473782304933148607332490),(1355,1139516821147566234),(1356,76171219038341188296474825),(1357,571996306647440628809885802555),(1358,133603213639846),(1359,33249408066022474269712398),(1360,4722884455657577889854),(1361,6825871803763126665248),(1362,132504104665233),(1363,508960090381475872),(1364,136902151209136),(1365,1261583),(1366,75264524651118265860980930),(1367,1126033512673779925),(1368,71939646596776410427801794),(1369,76171514204269013838307544),(1370,623997044361412295409798979800),(1371,139104932921525),(1372,1139547609687875765),(1373,136905573990581),(1374,134706416558269),(1375,136904768684201),(1376,136904701575337),(1377,8892402596457995182222),(1378,7084346957107501006992),(1379,1013427025824710702),(1380,4611978784841914384401),(1381,4612122903329330552849),(1382,38689795628729639024959505),(1383,4243215057748501389391),(1384,136905506881717),(1385,436899747295928345),(1386,1085495067303846033),(1387,9039481125597178724412),(1388,35667554925223303713710150),(1389,1135039612752437449),(1390,623997044472101772549070520537),(1391,9335178535360200933549),(1392,9335174029561080512725),(1393,9039931532844889342146),(1394,1071970524325265454),(1395,1121528814004191399),(1396,8892402596458196713614),(1397,896281203341721687),(1398,508942495779250208),(1399,9224475521579966939290),(1400,8855220835046289530909),(1401,8781587041621250498699),(1402,75869024256231152859619497),(1403,1777875),(1404,9335178535359059763379),(1405,16711688380),(1406,8781695141208057569449),(1407,12550643854),(1408,1071971074416623791),(1409,13624262795),(1410,130855776862347),(1411,15436816583),(1412,134703127920821),(1413,130305081344173),(1414,1117016417411735764),(1415,123709823770769),(1416,106114483200145),(1417,106115221594269),(1418,75564800543957036742049947),(1419,1040428282691272873),(1420,8892402629995650326701),(1421,66498447057536491931697290),(1422,4612167953619255418909),(1423,76171219006822039091355856),(1424,36876185524866912287842330),(1425,486447590205251631),(1426,6161707950666083065870),(1427,8596714223584733315110),(1428,36876296263881447094837295),(1429,9335169526511208620205),(1430,9298023808193931911324),(1431,1126002722589696154),(1432,35667554925223303646330918),(1433,8781487944834846253198),(1434,4612194960923368357905),(1435,1080981022584717456),(1436,1071963375687286922),(1437,13893132463),(1438,9187577559522083479729),(1439,67707557569739948162424879),(1440,33248374904215516744040465),(1441,36876185380734129878220847),(1442,508942495175229454),(1443,3505174140969902538784),(1444,6161707950666083065898),(1445,131957301805233),(1446,106664977285258),(1447,9187564047074940698790),(1448,1085493967926673583),(1449,68917073748281311054282909),(1450,5276264235128024588326),(1451,1139544861982818491),(1452,9335174022962467061855),(1453,626467483757213892971438072002),(1454,9187505490382569357407),(1455,8781523974182225133723),(1456,36876480686282890522845210),(1457,15638249671),(1458,1126034063570542818),(1459,137455262802146),(1460,619041957887140688030858600621),(1461,16242155731),(1462,34156102417216049057751057),(1463,4612194984015260295197),(1464,864793944537784384),(1465,864790096045736000),(1466,1085464278964977830),(1467,37783396492990287110963229),(1468,9298244511517264707756),(1469,864749957629435968),(1470,302092130261712345671345496106),(1471,105564861489216),(1472,73449327897553578874961984),(1473,1085474174569652390),(1474,105565666893888),(1475,38689205319407381053177873),(1476,105560834465856),(1477,8781690634858309148838),(1478,1035933472713662528),(1479,1071958978312134825),(1480,34760196392146287500435482),(1481,1810643),(1483,75566645218362758362513550),(1484,783679667717914653),(1485,833262149740863630),(1486,138553566240924),(1487,123155704971322),(1488,4169401058204953346065),(1489,9003105614084372316335),(1490,414381199000592410),(1491,596759038582136557562832109744),(1492,279807698138988009812704501774),(1493,74962256289213460691484718),(1494,594267438372170602137740836889),(1495,58337644503434217903071290),(1496,316950432568012039633368227857),(1497,7084387492802749333567),(1498,8264979100320718872634),(1499,4169401044460789563409),(1500,11745222672),(1501,7084360467906450227263),(1502,37783396411906800039993369),(1503,9298248963432396005392),(1504,544999332492337208),(1505,137451571470475),(1506,97318457401482),(1507,16175194339),(1508,9298172444576304496796),(1509,1135030815652741276),(1510,1126006572088516762),(1511,1139547611231781052),(1512,13691871387),(1513,106115422945461),(1514,932353986262057098),(1515,76473782561672416456048812),(1516,9335178535360401997996),(1517,12550520971),(1518,7195099482442733838508),(1519,138553297805468),(1520,136902151110825),(1521,9261310487122358526118),(1522,8412728724089973784721),(1523,626473226450018471840713294012),(1524,9187577558973266985127),(1525,71937949248595609076981926),(1526,1139516821147680944),(1527,9187564045973885362352),(1528,1121528814205984944),(1529,481935193277063182),(1530,74962293209714411527602344),(1531,1139547610761617589),(1532,36876591425296876916187198),(1533,72846193360509896266252482),(1534,34760085716187645504610333),(1535,36876591447815424607707186),(1536,9335174027362191507637),(1537,72846193301957052991029393),(1538,1135041811373031580),(1539,4243246590093725286470),(1540,9335178535359059763357),(1541,1085495067505451184),(1542,1121502422638133421),(1543,75868581678501767857897666),(1544,136902151127206),(1545,1116994968142667834),(1546,1117024664621293736),(1547,136904768684225),(1548,136348703596631),(1549,614091106047866508673444847784),(1550,13020627082),(1551,8412589097106416173224),(1552,1026921882191233192),(1553,136903694753960),(1554,136354474958935),(1555,16644833369),(1556,12953452713),(1557,12953444521),(1558,3579091738697908314141),(1559,1134975281925840971),(1560,113256207949902),(1561,134702523916454),(1562,869290946759827598),(1563,123152416579671),(1564,1089994262777110615),(1565,1139516820946280621),(1566,1071953480082833547),(1567,76473561182720885484126380),(1568,1071984816164249742),(1569,131957301805227),(1570,1071970524257697930),(1571,8929233033659935088699),(1572,72540862316605871957409824),(1573,127558382714969),(1574,292188609947429303471884066854),(1575,463924642387058726),(1576,96218475741262),(1577,873801144060993707),(1578,9224245838549129486490),(1579,16779108527),(1580,4624946526731039330177480918401192),(1581,3947882487389555646478),(1582,15034163405),(1583,14161338506),(1584,562985691509030944),(1585,63228026224727),(1586,517963990832963654),(1587,4612231017211601076286),(1588,4501415429385480650778),(1589,4501419935184466886730),(1590,4722803382617142591520),(1591,4058765635258407272490),(1592,4058576456583313965070),(1593,4353827965996922167366),(1594,4464548966684519170080),(1595,36876480686282340498366493),(1596,4722803382617142657056),(1597,76171477288263418171981992),(1598,8781514966982970359872),(1600,4612122915973982584861),(1601,139101174407344),(1602,9298086833846011830353),(1603,8781717634463827353766),(1604,589328374592849030665542664360),(1605,71939498851664492171223212),(1606,75264635309063060177043649),(1607,9187577558970179903655),(1608,13087801408),(1610,463919145969901631),(1611,1076465869896802363),(1612,810742502202335370),(1613,48384350666815),(1614,8781686120810972037259),(1615,133053592060083),(1617,132507124932784),(1618,1026919682631073959),(1619,16711688368),(1620,9298194954321929101383),(1621,58032793237026040411971648),(1622,131404524937275),(1623,7084252339176946802713),(1624,74962256325246109491724454),(1625,8781523974182225141926),(1626,8412728726838685819080),(1627,9298276032309361516649),(1628,11745337483),(1629,4464634545523806167099),(1630,8929061902373264695465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc45088525188d 0x283612186070cbe 0x1d740e3840115c9 0xcac312819f0972) (w 0x1fc1bd82b113ea 0x2e6432e85670ae6 0x181c32f8af108d6 0x247425f8c470486)) (q (w 0x181c32f85670422 0x106c28244018486 0x100450688128ebb 0x10ac32f8af108f2) (w 0x90c303823f0ca6 0xf241a98b1e8803 0x189c0028c59078e 0x198c2af8ac70856))) (q (q (w 0x100431280d501b2 0x204e121823f0ca6 0xdfc4098a9b0cd1 0x189c0028c59078e) (w 0x35406c8401158e 0x198c215855f0c4a 0x10060f4894d0486 0x194c2d4894d1301)) (q (w 0x90c20081e9047e 0x1cc1bf8a2a8c4b 0x2c4c12b812b1536 0x8fc32984010856) (w 0x157c3128ac70cd2 0x7a60f4894d0486 0x6145238b13146d 0x10ac20081e902fe)))) (q (q (q (w 0x7a6121823f0ca6 0xd4c12b81af112d 0x28dc58981e906a7 0x10ac0bf8a47030a) (w 0x90c0f3823f0ca6 0x75c58983528803 0xf644d2435381aa 0x206447985490c4b)) (q (w 0x149412b855f158e 0x7a41a980f70f62 0x90c215823f0ca6 0x197c40c8b9d03ce) (w 0x1ec42f380a7176e 0x19a40c180f70b8a 0x194c0f4840106a6 0x181c0f3842b047e))) (q (q (w 0x21fc51b48138486 0x194c0f483531026 0x79c121842b047e 0xe45d487f89027) (w 0x2d34040865b014a 0x28dc0c180f70b8a 0x15c440982570256 0x19a432b86650ae6)) (q (w 0x194c0f4840106a6 0x79c121842b047e 0x19b4207894c86a7 0x8fc329835303ba) (w 0x100433481e90cca 0x31445a641e98486 0x1a521a9c0a5004e 0xd4a200c60b12e2))))) (q (q (q (q (w 0x7a43488b3b008e 0x70c0ab4813847e 0x18b243fc8cf0052 0x7a4023887f047e) (w 0x1f0434888cf1026 0x7a411f82430b92 0x2cec02983529027 0x7a421581770b9a)) (q (w 0x247443f8b38923b 0x14c23a8b3b119e 0xbfc40981770b9a 0xbe40f4842b060e) (w 0x11d459d8b389027 0xc0c319887f80a6 0x18b248ec1e9000e 0x10ac11f891d02ee))) (q (q (w 0xaac1e4491d83d2 0x17240b98063002a 0x6c46786910606 0x13417c80a5004e) (w 0x204c215823f0d2e 0x1d841b9494d83d2 0x75c4c38257085a 0x17524b8c34702e2)) (q (w 0x25c404a86cb0606 0x9c01288cf106e 0x11e41e483c7014a 0x5c40bb804d05f2) (w 0x10ac0f4891d129a 0xa0464d86da812b 0xc0c36384751602 0x25340bb80950ba6)))) (q (q (q (w 0x7a4215800f123a 0x1b1a04ac81305f2 0x31a2409c5d30606 0x67c1eb491d865e) (w 0x25c60cf81c6929b 0x67c2678c8f038d 0x1c842078734930f 0x37c0018b3893eb)) (q (w 0x28ae0b58171141b 0x3c2b6855f09e9 0x2a6e00185a4948f 0x75c572c17102d6) (w 0x16ea578c70d0d36 0x2e5638c8b1f8006 0x3fc0b581d703ba 0x70c64b81569733))) (q (q (w 0x2dfc11f869303d2 0x7645b981e9024a 0x2ea611f842b01fe 0x1df25c5cb8b0815) (w 0x2ea43514095812a 0x7a4215823f1732 0x2ede59d8c1c9753 0x14c59d83530b21)) (q (w 0x7a412187c10d22 0x25434e4243847e 0x1a541f482430d26 0x232c41b4095847e) (w 0x212c5a68243809a 0x25434d847301de 0x2565d481e9047e 0xdfc1c383c70c79)))))) (q (q (q (q (q (w 0x1fc3c9832f174a 0x261c58985ad0b62 0x2cec06f87a5064e 0x16ec60e826d04de) (w 0x5ac0bb8ba908f2 0x10ac0f4809502e2 0x1f06584850486a7 0x1c1c3768c630db5)) (q (w 0x10b43ed82569197 0x5ac42f80030f82 0x2ea4215817106a6 0x1f060f48479012a) (w 0x308c12b82a90ec1 0x2ea442f80030f82 0x7a404a817102d6 0x12e23e0c3530856))) (q (q (w 0xcac197873507b2 0x1fc39c8389174a 0x1f6c0dd81af0456 0x2ea458982570c42) (w 0x1c6400186e90df6 0x5c41a9816b0f82 0x25621581e9012a 0x43a1a9c8850005)) (q (w 0x243a087c6970502 0x3640ab8193004a 0x10ac07f81e50386 0x2542778cad08f2) (w 0x8fc31681e916fe 0x2e041eb8cb08f83 0x40c57588309613 0x3c2b9856d1612)))) (q (q (q (w 0x71c34984790856 0x13bc65681570f82 0x8fc0f48b7f012a 0x32744c186908f83) (w 0x15b40ab87c10d36 0x2dfc656800f0ae6 0x8fc349862d03d2 0xf3425c86a08f83)) (q (w 0xd5c1f7832b093a 0x1a6c65d840f097e 0x1f0407080ef038a 0x15cc2b8856d0d26) (w 0x2540f4823f001e 0x12e458286d28f83 0xfbc62883cd093a 0x5240708571050e))) (q (q (w 0xcac0e281e90856 0x15b41ac828106ae 0x291c25f800f0ae6 0x110429a449d812a) (w 0x32a437982830712 0x1864102822b0d9a 0x28ac5898257160a 0x1694386864112ba)) (q (w 0xcfc0d5849d0bf2 0x159c2af8a4713aa 0x3bc0a387c1012a 0x70c0f4842b0292) (w 0xd64140835704be 0x6ae00785730ada 0xe2429984c50a69 0x8141158ca90de6))))) (q (q (q (q (w 0x2c4c12b8b050c32 0x169438686411456 0x6ac2078415082e 0xd5c1ac825f0502) (w 0x15cc2b685670abe 0x51c3e08095001e 0x7a4215814901de 0x131449641ab8386)) (q (w 0x1b0c37586d9050a 0x2c1430882050456 0xfc41408b1304ae 0x32ec20789d503aa) (w 0x17c431a86ab0dc2 0x70c0d587e30f26 0x157c07080ef0292 0x5c40b580950ace))) (q (q (w 0x6ae21581e90f82 0x75637384c10dd5 0x7240e388850f81 0x97e0d5809513aa) (w 0xa1c0ab8c9d0d95 0x30743868359009a 0x97c06f89490fc6 0x5ac00785730ada)) (q (w 0x10ac0f487c102e2 0x2544ea81c9038e 0x2534001425f8356 0x212c6588c1d07c2) (w 0x5ac277847904be 0x10ac0f487c102e2 0x2544ea81c9038e 0x2d940d1425f8356)))) (q (q (q (w 0x181412b81af0c7e 0x7240e3825f0aee 0x79c52389d5097e 0x1f0404a81e90856) (w 0x18fc12b425f8356 0x8fc2398af10e1a 0x103c21581e90f82 0xd4a141c09504be)) (q (w 0x1f040b8816b0e1a 0x8fc2158af1038e 0x103c0f485a50356 0xf5a12fc09504be) (w 0x32400181d712e2 0xa0c12f8cb107c2 0x1f040b581710356 0x10ac23c809509de))) (q (q (w 0xca41b8409583d2 0x2e2c4f688cf076e 0x67c1eb8a911962 0x75c01481c70362) (w 0x212c026800302ae 0x5e42d741ab81de 0x5ac0b887130356 0x2dca0d5c17702f2)) (q (w 0x1a7c0ba816f01a2 0x8fc21581e9012a 0x2e2c24788ce84bf 0x2baa142c4050507) (w 0x1a4c00785730ada 0x23044184329847e 0x3c2b6855f0652 0x2dcc0ec86a30392))))))) (q (q (q (q (q (q (w 0x6ac34f817502de 0x10ac0f48095047e 0xa141eb819f038e 0x97c02681570052) (w 0x1a7c0b7817516e6 0x8fc077884b0356 0x6ae04a81e90856 0x2ce212fc5251511)) (q (w 0x32440f488ef004e 0x2d42194c0a5047e 0x25434f81ab05d2 0xba6194823f03d2) (w 0x1a4417489651671 0x29411f8c9103d2 0x3c2b9856d1956 0x2dfc11f81ab0d36))) (q (q (w 0x2eda174c23f03d2 0x1c4c0298a2b03ae 0x10ac0f4809502f2 0x9c2c8432985d2) (w 0x7a402981ab0652 0xca60f48053014a 0x1b9219fc28714c5 0x1c7c19486d11306)) (q (w 0x15b40d582e902f2 0x7a4215800f0ae6 0x75c12b400f812a 0x30d42d780030357) (w 0x1c4c31f814b028a 0x10ac11f869f02d6 0x7a4007846f012a 0x2561b58bc0801f)))) (q (q (q (w 0x520a2c46f0fd9 0x5fc606414b855a 0x21744ff81fe83d3 0x22c211fc21701b2) (w 0x2ddc33742ad830a 0x1f82174c6070cbe 0x14a40fe43298712 0xfc60d0877e86a7)) (q (w 0x10ae27080ed07b1 0x110622484db1329 0x2a7224ec3631929 0x322a262ca5f01ee) (w 0x1c6a31fc3e10c0a 0x190638c87170982 0x16ec3d484c10f71 0x322320c6410006))) (q (q (w 0x25223e0c3e10006 0xc0614885833a 0x24b60b589f29163 0x25362ee83030da5) (w 0x257639984c10e5d 0x25c631083890df5 0x85c42e814104a9 0x15cc2b6835a8283)) (q (w 0x29e413182ee90bb 0x27561c4888c9307 0x2b324ffc3851119 0x22322b9c5730abe) (w 0x11bc5614a478426 0x804111888494c7 0x6740fd4a798406 0x6841a94a89843e))))) (q (q (q (q (w 0x2b0e61383b886a7 0x136c566c5270a9d 0x2c261b18c6295d7 0x2d962938bd71599) (w 0x149c575826109b9 0xa8c285426196ca 0x67426f42a3854a 0x2ac64044df8342)) (q (w 0x2dde0428a8896cb 0x2e96130812f15d5 0x2de25d4c1031961 0x3bc0e34bd798f6) (w 0x308e0ce8260981b 0x271a61ac0ed1715 0x1d3c60b4c4786c6 0x142a628c4270e9f))) (q (q (w 0xa12634c5050b32 0x20dc0aa888f0052 0x15dc0778b8b00a6 0x15dc1ba428587ae) (w 0x7640ef87c086eb 0x149c11081fe98f7 0x14a4577896c98ff 0x17dc00185e495df)) (q (w 0x1c3c00185bc9903 0x76c3e084e09917 0xc3194c9183ba 0x3c0f74c938d96) (w 0x119c231871c992f 0x2c00786509937 0x13a41e7808c9943 0x32b60078c5a9957)))) (q (q (q (w 0x7f265dc3cf1645 0x3c5a14cbf8a4e 0x13bc05e8c1e9687 0x95c115822f01be) (w 0x33062658504983f 0x148408884630871 0x330e29081ee8873 0x307c662c18517c1)) (q (w 0x140c1e0854c983f 0xf9c26a85a6998f 0x124c24c8577198e 0x13542a28bfa998f) (w 0x1ed41e54cc98a06 0x32fe10e8cbe8797 0x2a4a60fc1dd183d 0x1043694ccb9946))) (q (q (w 0x147428c8684999b 0x161448285b0999f 0x1c3d285bb0142 0xd443b9863d006e) (w 0x13741e2800304f2 0xbe41f381b71152 0x12442aa818902fe 0x15dc60f894f0926)) (q (w 0x75c58f49058a4a 0x25d62c28974963f 0x18f265dccbb0b49 0x75c640800312ea) (w 0x1e924bac773163e 0x2c7e2d8863d070e 0x18f2668c1d70006 0x29c2fa4cd38006)))))) (q (q (q (q (q (w 0x1a66ac5d30c2a 0x335e00185b1015e 0x336605780ab0b7d 0x25d466a81d719ad) (w 0x6c01b497599a2 0x32ea01bc0a10136 0x24c43dc80c3080a 0x6d40018c8b01be)) (q (w 0x1dcc6508975006e 0x6240bc83d3078e 0x10f41f283d701fe 0x2414224844704b2) (w 0x14942938577183e 0x6d62a084928137 0x1a482c57704a2 0x1bfc66949758006))) (q (q (w 0x16143b983b49977 0xbe41bf83af06d6 0x1bc4107861699a3 0xe5c40887b511ee) (w 0x334465d8311063a 0x37c4988c81172a 0x143c60f81d71916 0x5fc4a7837f0a4e)) (q (w 0x26c29f84910926 0xb8a04dc577120a 0x2a6a107c2b70082 0x6d412a48118e1a) (w 0x95a0dac09b0aee 0x241664588f78456 0x14944ce8c9f04ad 0x26c0da818502f2)))) (q (q (q (w 0xc44558494f8a4e 0x15042a18491078a 0x100c131809b04ae 0x253c29283d70aee) (w 0x253c47b8cba929f 0x6d40bf81850136 0x118c3d683f6929f 0x56428789050222)) (q (w 0x1dcc650817f030a 0x5e4293894f075e 0x24c23d6c09b036a 0x5fc0c287ad11ee) (w 0x26e04d81b50a4e 0x1d20dac46b0809 0x3c0f64075801e 0x1eb60b0824683db))) (q (q (w 0x208a482c42307a9 0x15d24a7c7a109ae 0x168c2dc4a9b801e 0x66e0d4819b0992) (w 0x140a0d4c7730ae9 0x1a7a264c3e707c6 0x91a2d1c8c70e7a 0x30122dcc5cb0e9a)) (q (w 0x1b3a39ec3c50a76 0x1cc2602c46908c6 0x2c8a64fc58b0b0e 0x6fc0a84cd1887e) (w 0x99c1388850837f 0x4641a94cd384d2 0x15ac2bc4cd58432 0x335e0d084b68ad7))))) (q (q (q (q (w 0x2d3266dc8531839 0x5f412c4cdd987a 0xa1c23282e499bf 0x237e06c88de99c3) (w 0x91a671c52306f5 0x15b42ac8207039a 0x18441bf809c839b 0x163412583bb0416)) (q (w 0x339617c83af0ee6 0x16343b98c270779 0x16344ee4ce78db6 0x33a60418bcc93bb) (w 0x33ae0b681730fc5 0xa3626084c70519 0x2ea2263c4630ae9 0x39a5d4c78901de))) (q (q (w 0x2609c813b0012 0x22073c08312dd 0x2bb2004c5930b3a 0x11c052459d8392) (w 0x33be22b807499db 0x922678c081121d 0x158429944f189e2 0x213c2ba44f189e2)) (q (w 0x33ce0078248909f 0x1f8a67ac20d0b02 0x2a6a67bc17502de 0x3c0d44cf98a2e) (w 0x33f618983c899f7 0x33fe1e2839117c9 0x1e4a680c2b70869 0x943c94d03809a)))) (q (q (q (w 0x341e49c83349a0b 0x2ec43084d09897a 0x341668281529763 0x169a685c0b30be1) (w 0x8b43f14d0d92b2 0xe4070814e9a1f 0x343e1148d0e9a23 0x141a689cba30af1)) (q (w 0x13da68ac4cf03c2 0x15f44e44d17984e 0x346610889d49393 0x1b9268dcbe50791) (w 0x341268ec46f166a 0x342c05285cf02f6 0x8d43f14d1f9a06 0x16345434d218466))) (q (q (w 0x3c45b4a878db6 0x1b62691c58d116f 0x16341254d258a46 0x1b82693c00f0db6) (w 0x162c1264d2988b2 0x173c1ae89609a57 0x15e423986e09a5b 0x147454d4d2f879e)) (q (w 0x34ce22487e29a63 0x2e9a473c13311cd 0x132c6894d35884a 0x29944f84d138a4a) (w 0x34e600788929a6f 0x292586cb0d0789 0xd2c0504d059a0a 0xf1c5f2805f1a77)))))))) (q (q (q (q (q (q (q (w 0x239c4db4d3d878a 0x132c2a848e79a26 0x117c53a4d138a4a 0x213e48b884e9a7f) (w 0x35061e383d30aa9 0x34cc6a1c46f171d 0x351611787e29a67 0x31826a3c4670ae9)) (q (w 0x3c5514d4982c2 0x25561a489549a97 0x1d742358b790a16 0x1b8435686e5103a) (w 0x353e1e68b229a9b 0x10fc6a8c2b70871 0xfcc14c84189aa7 0x10f4591429987de))) (q (q (w 0x2184169827e87e7 0x11b448b4419892a 0xb544af84989aab 0xf241e3833105a6) (w 0x57c37285cf0646 0x1ab436f815902c2 0xf241ca833092bf 0xf5c2024395878e)) (q (w 0x2d0a6acc46b1aaf 0x135444f4d5b832a 0xf3459186e29abb 0x344c21e8399134a) (w 0xe6629284cb179e 0x247a6a2c22b1a89 0x149413a82791212 0x358619183c69abf)))) (q (q (q (w 0xf12517ca2f122d 0xd1c20c4d639152 0x359e0bf86e49acb 0x1ca6b4c311092d) (w 0x16cc167855509ae 0xe541e2833106da 0x8141058611072e 0x101a2d9c6ad0dbe)) (q (w 0x28742f84d6b87ae 0x19e410686db001e 0x163467d4a1d8dd2 0xadc6714cfb8db6) (w 0x287650e86ea9adb 0x17c26b7c58d1535 0x77c3f14d7183a6 0x112c5564d7383b2))) (q (q (w 0x300a556c495092e 0x2ab65568c038636 0x352a6bac8870dc9 0x1bac10686db0b1a) (w 0x2bdc25c4d4b8cf2 0x1e5a6bcc1c51aef 0x16344c44d7b8b1a 0xe144fd8159147a)) (q (w 0x1b6c2c687730db2 0x19e4375820d0a2e 0x61c0c087e29313 0x7ac03681a6947b) (w 0x924036c00f03de 0x444630815d02b6 0x2624237865b0dc6 0x1b6c2c6800f0dba))))) (q (q (q (q (w 0x19e4375820d0a2e 0x2dc2f841a78936 0x69e36d81a71313 0x3a40a981170fc5) (w 0x261c66e8c1d1772 0x31840e4815902d2 0x163400786ad0492 0x69c3728679041a)) (q (w 0x35f637586db143a 0x35f46bfcd490cb5 0x69c37286eb0cf2 0x36060408c1c9afb) (w 0x291412481c9014a 0x1b0c2e782ff008e 0x3c35684751a3a 0x83436d858d0ee6))) (q (q (w 0x69c37286790dd6 0x19e43758d7f1afa 0x1b6c4c481a70dca 0x1bac1068a86834f) (w 0x34fc6a64a458cf2 0x11e43718a451a96 0x1b6c2c68773001e 0x69c3738a1d0cf2)) (q (w 0x1bac1068d26950f 0x2b5c6474d1d8cf2 0x352c68e815919ba 0x163435686d9070a) (w 0x19e4375820d0db6 0x196c0d386e7143a 0x3bc66e4a87950e 0x347653a86e095af)))) (q (q (q (w 0x29d2522ca450d25 0x29146a58d4d08ce 0x1b6c2c68773001e 0x69c3738a1d0cf2) (w 0x16344438693150e 0x19e4375820d0db6 0x29d250ec693150e 0x2a1e2c68a45801e)) (q (w 0x3472693cd5b1339 0x16343b9800f08e6 0x347622a86e70db6 0x1b942358a870dc1) (w 0x115437386db0ee6 0x287468e865b1a92 0x1a4c0d386eb0cf2 0x69e36d86931312))) (q (q (w 0x28762c687970cf1 0x1b6a543c9f916e9 0x1b9a68ec77317f2 0x138c52a4945928a) (w 0x30341ec4a558dce 0x2a8269fc19f04be 0x138c68e4d4b801e 0x4845ba4d1d8dce)) (q (w 0x14941424d4d987a 0x1b8c22f86e10af2 0x1b6c2c68d389ab7 0x25126bec6790392) (w 0x1b8c4c78d5b0a42 0x16343b98679001e 0x69c34986e90db6 0x228c3084d7f8dca)))))) (q (q (q (q (q (w 0x124c54284fd1266 0x7646b98cf71a66 0x19e400786ad0392 0x216c2ba48a38b1a) (w 0x2a12699c9af150b 0x117c1ec8d330a4a 0x33dc55b881d0836 0x1484372858d001e)) (q (w 0x321a699c6790dc6 0xdfc2a683ef01c2 0x216c1ae83cf0772 0x26bc20685070dce) (w 0x117c1ec8ab709ae 0x1b8c3568ad70dc2 0x132c37787ea935f 0xfbc22489e29b07))) (q (q (w 0xf3c07080e90fc6 0x360c373885b0f62 0x1b8422f83d9135e 0x26be37186ad15ae) (w 0x142c28289550fc5 0xf3c1f7840d156e 0x38407486e710b6 0x26bc66e86e10a4a)) (q (w 0x1b8c6ad8d3315ae 0x1ab43728d7f1146 0x1a4c36d858d0ee6 0x34e433c48a3834e) (w 0x34942ba49558b1a 0x138c37349af801e 0x54446f812093c7 0xd9a46fc0ef187a)))) (q (q (q (w 0x14842c68d25801e 0x237a699c4570cf2 0x1a4c3718d331afa 0x196c45186db0ee6) (w 0x1b6c3b98d3291bf 0x93427989609a73 0x34fc4d78ceb0b9e 0x2b5c0ac8ba907ae)) (q (w 0x163433c800f0d5a 0x1b8c22b86e908f2 0x1a4c46f86e31a72 0x228c0d386db0ee6) (w 0xaa44cf44f38cb6 0xe6a46fc7eb1982 0x1fac6608d130552 0x20143c381be933f))) (q (q (w 0x29d437341bf8996 0x35cc44981bf135f 0x3c2c684570392 0x14944d741bf8cf2) (w 0x3c37083d9037e 0x1b8c22b86790b1a 0x173c18389dc837f 0x13f45c585550096)) (q (w 0x49c5e783d70f12 0x25540aa8151190e 0x7246b981bf01de 0x10b41548506837f) (w 0xcf2449cab709ae 0x16541de83b9060a 0x1284285819706ba 0x104420981230946))))) (q (q (q (q (w 0xfbc3f184bf081a 0x1ec407080e917d2 0x11e431a86dd0d56 0x19e4370885b0dce) (w 0xc1406a8892860b 0x1b844c786e7079e 0x148423c86db0ee6 0x34b2182c4570cf2)) (q (w 0x11e44c387eb19d6 0x746728838867b 0x31c0258837004a 0x3640d782910326) (w 0x1ec44d68a910816 0x71c0ac833d07ae 0x6fc18280ef15ae 0x228c23c84f30dc6))) (q (q (w 0x19e400786ad0cb6 0x1a4c36d858d0ee6 0x41c4d5401d834e 0x6fe3b186e48097) (w 0xc162c688b70cf1 0x111219ec19f04bd 0x1dcc692441194f6 0x1484209c6db0b1a)) (q (w 0x13ce37184630cf2 0x118c33c852119f5 0xc141f9854e9073 0x19e4269833d079a) (w 0xb0c22243058a4a 0x221f9cb230876 0x1f8c0798d7b0412 0x1b7441c81cd060a)))) (q (q (q (w 0x1ba436d800f0c6a 0xfa433c811108c6 0x22d417c8ce681e7 0x82c2a986110736) (w 0x3cc2248797040a 0x163435686df0a4a 0x3c4a286790db6 0x1ba436d858d0ee6)) (q (w 0x3ce33c84630a42 0x7ac0f7807b017d 0x6941198611001e 0x19e408885210dba) (w 0x10f46a740bf8936 0x107c0768493080a 0x10741908496834b 0x154422388e2839b))) (q (q (w 0x134c05f84b70a9e 0x1b7c0d287e3033e 0x14940e686790d5a 0x111c268827e817f) (w 0x18441cd85530aa2 0x1ab436f82050416 0xdfc6b641eb8a4a 0x13442a686d91252)) (q (w 0xc6c11a86c304fe 0x112424a8be7062a 0x1b7c29281eb017e 0x2fe0e686790d5a) (w 0x286050835109b9 0x56c2e780bf1a39 0x3cc0ac815f02ba 0x14843748773001e))))))) (q (q (q (q (q (q (w 0x13cc33c86e308c6 0x118c0078008817f 0x74412640098222 0x8240b0800f0012) (w 0x16341f48887040e 0x18d433c86e90dca 0x1b8c27980bf0dba 0x740d386db0d26)) (q (w 0x267c4ca8d728013 0x1ab436f85250996 0x82c3088a85017f 0x119c0078797040a) (w 0x360a079c6790a42 0x19e400785251546 0xb0c2db8444839b 0x65c591843b0b2a))) (q (q (w 0x73437383cf1686 0x11e429686350dba 0x19e4088852108ce 0x736079815b02ba) (w 0x16dc37383cf07e5 0x81c3088595017e 0x56c0e682050416 0x148408880f302ba)) (q (w 0x1b8423386e307b2 0x163433c86350dba 0x1f8a0e6c4790a5a 0x5645f88449034a) (w 0x106c55b86790f2e 0x357449941a58dc6 0x11244f38a831366 0xf5c4d684030fc6)))) (q (q (q (w 0x81410586110732 0x73420d8ab7034a 0x1dcc33c86ad0dbe 0x28720d2c6db0b1a) (w 0x58469141cd82c2 0x3c4d741d18cf2 0x81e6af89a483d7 0xf640f585250996)) (q (w 0x117435686df0dc2 0x5846bd42098dca 0xe417986c2846b 0x2d1431c82cf0592) (w 0xe6c1ae855508a2 0x2adc26b84210a0e 0xe641eb89ad0fc6 0x35cc0e6820b0c22))) (q (q (w 0x1b8c08886ad0dbe 0x69437281d10412 0x19e43b986db0b1a 0xc165a487b0839b) (w 0x4e40708a530f61 0x8d410586110732 0x4440e881cd01b2 0x1b9422e81610dc6)) (q (w 0x3c00e8009034a 0x1a4c36d858d0cf2 0x1a4c36d8989034e 0x11cc69986e48013) (w 0x35d200ec65b08de 0x35c412641a588d6 0x104a0e6c679001e 0x74633c852108aa))))) (q (q (q (q (w 0x11ac37281610399 0x1634374801d03a2 0x763b986db0dc6 0x1ec43f5835d0c71) (w 0x348411981df01d2 0x11546b741cd8dca 0x1dcc33c86e30a42 0x74636d80090d26)) (q (w 0x239c11ac37f154d 0x1ab40e681d110b6 0x11cc23a86c30dc2 0x1a4c36d81a7003a) (w 0x736004846f0dca 0x1b8433c858d03d5 0x74411a8d1283a3 0x11d437286c3039a))) (q (q (w 0x1b6c22a846f08e6 0x69c004801d0ee6 0x277c40241cd8d26 0xa620e8c205001e) (w 0x65c05d85950b6a 0x22545a182b90332 0x744373885b079e 0x56c372846d0d86)) (q (w 0xf643cb816102ba 0x18d436e86ab0dc2 0x13bc29084550b1a 0x73432d8111003a) (w 0x69c00486e30cf2 0x69410286930db6 0x73432d858d040a 0x1a4c36d80090cf2)))) (q (q (q (w 0x225415b86d88177 0x44429080bf0dce 0x35cc66040bf8cf2 0x132c5e7899508fe) (w 0x104459141998aee 0x22545a182b3032e 0x82c0cc86e7079e 0x5740ad80bf0c22)) (q (w 0x11e423680f30d86 0x18d436e86e10412 0x44429084550a5a 0xc1205fc6e30cf2) (w 0x8d40b0855109ae 0x82c0e48611133e 0x1b0c0b0824b0ec6 0x2fc23584710dca))) (q (q (w 0x73432d81110176 0x1ab436f86e3003a 0x16343b98679001e 0x15dc0d386930db6) (w 0x1b6c4c4800908aa 0x3c3a840098d26 0x6bc0d981c6803b 0x5640e48ad68177)) (q (w 0x16040078c610492 0x35c412440bf841a 0x19e41068581001e 0x3ce37586e90d26) (w 0x65e4f084190791 0x26420ccc95f18c1 0x133c6bc41a59a06 0x54c08b87e30fa6)))))) (q (q (q (q (q (w 0x337460e80e9009a 0x2fc0ac81c907b2 0x15e42958c610492 0x8342c0800f0d5a) (w 0x3cc34986790dd6 0x6660cc865a817f 0x243498679017e 0x20ca05fc0f30dd6)) (q (w 0x1b920d3c6e10ede 0x3c2ba84571ab6 0x34120e6c6e30cf2 0x161c0e641d19a06) (w 0x147437484e30d26 0x2fc4c786790dce 0x138c4c786e6839b 0x148c2c3800f0aea))) (q (q (w 0x2fc371867908c6 0x73432d86930dd2 0x14c41b41cd8db2 0x6940f78b8b021a) (w 0x352c37080ef0b66 0x3c4c786e707ae 0x1b8c33c85230d26 0x2405f81cd0db2)) (q (w 0x16cc4838c5a83d7 0x148c007820992be 0x7ac32d81110db2 0x73437186790d26) (w 0x331a0f5c009017e 0x2adc67b87e30892 0x1b841e783ef081a 0x1ab407080ef01d2)))) (q (q (q (w 0x43468181568533 0xa642d981a503de 0x1a4c007898f0dce 0x1b6437186790a46) (w 0x8220d2c009017e 0x1b940d2865b0222 0x7ac2ac855b0b16 0x3c36c85230dc6)) (q (w 0x2fc00486930cf2 0x35cc40441a5839a 0x1b7c22384490662 0xc7445a41cd8d5a) (w 0x132c4eb89e507b2 0x213a0f5c6ad0dbe 0x1b7c10341ef8ede 0x1ec2103c4cb0d5a))) (q (q (w 0x23642aa420981d2 0x82c3088397161a 0x17c40e98249040a 0x243498679001e) (w 0x2fc0d286e90aba 0xace0ac8b468533 0x14e429f8d4103a1 0x2fc14c85790a82)) (q (w 0xacc14942b98012 0x1844147829f0416 0x28bc1cb87b5071e 0x1b7c2238311142a) (w 0x196c0df89170d5a 0x3c2f881d30572 0x2fc00486930cf2 0xa6437481a50aba))))) (q (q (q (q (w 0xa4e4448982837f 0xa660078d710ec5 0x1ab436f8b59122d 0x2fe0df81a5017e) (w 0x6620d2c46b03dd 0xcc467f419988de 0x173c0dfc943072a 0x270c3088c6102d2)) (q (w 0x1ab436f86e3087e 0x6660cc86e50b02 0xace18c83310789 0x2fc00481990db1) (w 0x3cc34986790dd6 0x66615983c681e7 0x148c007846d0349 0x1ba42c386790db2))) (q (q (w 0x11cc23a81ee834b 0x1b6429181ef801e 0xa62159c6e90b0e 0x354215cc6e90b0e) (w 0xae432d4305887a 0x1a4c0d286e50566 0x2a120d2c679017e 0x1b9410386e10b16)) (q (w 0x3c237860508e6 0x1b6429184550aee 0x44444a86e68567 0x1b8437181eb056e) (w 0x11b423581cd0d86 0x3cc05f84550012 0x73633c86d90a46 0x113c0cc831f0f69)))) (q (q (q (w 0x16cc2c5879683d7 0xacc32d81cd0dca 0x243498679034a 0x2fa0d2c0f3017e) (w 0x19e436c852303de 0x73634986e90b0e 0x1b94371846b034d 0x161c0e6865b02c2)) (q (w 0x2fc349800f0dd2 0x69433c86d90a46 0xb8c68883ee834f 0x43421a847d08f6) (w 0x216c15b8d2f112a 0x1b8436186e30dce 0x11cc23a86e5040e 0x11542bb846f0c0a))) (q (q (w 0x196a0e6c1590db2 0x6940d381cd12be 0x1a4c33c86d90a46 0x69607980bf0012) (w 0x1ba20d3c04118e1 0x196c5a385b30532 0x1b942ae891708ea 0x2434986791aaa)) (q (w 0x3ce0d280f3017e 0x58432d8475122d 0x6940798d550dca 0xdca05fc693017e) (w 0xc443c789e10eea 0x279c4c140f38012 0x3cc19882d3058e 0x1b7c3c78311078e))))))))) (q (q (q (q (q (q (q (q (w 0x173a079c0090d5a 0x7366b081a59a16 0xadc67188a51321 0x19e400786e30222) (w 0xe520f7c4690db2 0x196a103c3910b4e 0x7341bf8d1f03de 0x1b0c34980bf0012)) (q (w 0x2a42f840f381e6 0x173c191819683df 0x73468f865b02be 0x3cc0ac86ad0dbe) (w 0x3ce3498009017e 0xe5c0cbc1ef0c21 0x1a4c07981cd0533 0x1842079c0bf0012))) (q (q (w 0x1e4c2f880810152 0x17c20e6cd03014a 0x19e437482b39372 0x69215cc6930dd6) (w 0x66635686df0332 0x1a4c00480bf0572 0x1a4c0e6865b02c2 0x69607986e5017e)) (q (w 0x19e215ccd0b0d25 0xe52159c6930566 0x173c308839117ca 0x1b7c2f880b30152) (w 0x74432d43218d5a 0x1ba4159815902c2 0x2434981a50642 0x1bac07986e5017e)))) (q (q (q (w 0x11744c78a54834b 0x7340cc865b0dd2 0x2fc0048679001e 0x1a4c07986e50b16) (w 0x1a4c0d28299034a 0x245a079c0bf0012 0x17c405985cf0626 0xa843ad41a5878e)) (q (w 0x1241c8896f0126 0x173c308831319fa 0x245c2f880b30152 0x1ab436f80f3034a) (w 0x24e05f80090d26 0xd2c3088a270f25 0x6642f883730152 0x1a4c00488f3078a))) (q (q (w 0x5842e540f3817e 0x18145e3865b0dca 0x74c3f086e710a2 0x2f9410683950dd2) (w 0xe5c1c886eb066a 0x2cc05485cf0c22 0x1b7c079837f0be2 0x15dc00486790d5a)) (q (w 0x2605f86930126 0x76c6878cdf0fc5 0x343a049c00903ae 0x24c12b825b0306) (w 0x5e44ce40938012 0x337a05fc1dd0836 0x75c0ed87e31a8a 0x60c6a240f38012))))) (q (q (q (q (w 0x24079825704b6 0x1dc442c871c81e7 0x1ca423086d28333 0x144c28a86f4834b) (w 0x74635786a4839b 0x1cd214cc5110df1 0x1e92150c4e709d6 0x21ac1dc42b38c8e)) (q (w 0x80c093823c8643 0x118c528439983fe 0xe1428a853287e7 0xa6628a82988827) (w 0x1066099812b17e1 0x141a20ec86b0775 0x1bf221ac35d1336 0x1a52222c7370a36))) (q (q (w 0x115c368447b870a 0xbfc2ed447d88c2 0x111223fc8b90b9a 0xe2c2b942998532) (w 0x13ce2118408888b 0x1c122b9c34d09bd 0xc0461845b38afa 0xdc22dac3bb0772)) (q (w 0x141c28283470552 0x109c0c384968b6f 0x9042f346af862a 0xc06247638bd6) (w 0xf94566477181be 0x147c394483387ce 0x61c4a448398a36 0x1464369484f8302)))) (q (q (q (w 0x11fc1de48518d9e 0x69e0af81a690b3 0x221e234845d0da1 0x1722444c37f11f9) (w 0x1f2a44ac6910082 0x90432f439f873e 0x90431648a38d2e 0xe1463648a58c4e)) (q (w 0x1ccc1c286f6916f 0x17841c285d09173 0x238e43b850a91b3 0x239e36d858d0d25) (w 0x7b247ec4eb0c3d 0x1bf2483c20b00fe 0x3b43d849298a2e 0x25563b68574928b))) (q (q (w 0xf6e1ef83db09e9 0x2a724afc41b0a15 0x98c201498781da 0x324684499184d2) (w 0x1be41c3861e9337 0x1bd428c86f8933f 0x22144ce48399072 0x26b614c85749357)) (q (w 0x26be001888518fd 0x24a24dcc4d50a0d 0x227439549298a46 0x270e08883f6913b) (w 0x141a4ebc5230dd9 0xbe45f949dd89be 0xa844f186e893bf 0x1bf428f872c8543)))))) (q (q (q (q (q (w 0x142d241cd839a 0x287600185b093c7 0x216c37084eb0e41 0x23f647e8610945f) (w 0x1bd2529c0030b5d 0x1d7252ac72d070a 0x147c34a4a75899e 0x2a16267850494f7)) (q (w 0x351a551cc630d29 0xf3c5ff4b0d89da 0x2d1e22389e6968b 0x1dc25acc1330925) (w 0x14846454ba9824a 0x14843944be79262 0x25225ffcccf0d12 0x8744198261030a))) (q (q (w 0x173c5d886ea84c3 0x31b64a48d089763 0x31fe33b85210d9d 0x331e117822b17cd) (w 0x3376117822b1729 0x339606c822b17b1 0x339e395851f0df5 0x1ce43108b1d0df5)) (q (w 0x1a12675c68b0e56 0xbe420e4cfb8a2e 0x144c346441d892a 0x15fc39945138a42) (w 0x4443934cff8b12 0x316c2ec4d058d0e 0x2ec43614d0b8b8e 0x174c0208c5a9763)))) (q (q (q (w 0x270c4984d118d8e 0x3640c649c39916 0x24a43ce4d1d81aa 0x1cda494c5750f3b) (w 0x1a2268fc51d0a2e 0x347e68f868d0a22 0x16ba690c4e70da9 0x86466f4d2388ba)) (q (w 0x34be0bf82549a5b 0x34ce2fe80b70d3d 0x34e62f985230bd1 0x1ec269fc7c118d9) (w 0x351607684231982 0x15d2529c71314a5 0x147c5904d478542 0x24ee378893a9643))) (q (q (w 0x32fa6a5c1d90f65 0x32fe41988850ee2 0x353e2f880b50b9d 0x17024bac5d512e9) (w 0x336666c85e3016a 0x354664080ab1439 0x1b5a6aac22f19bd 0x32126adc60f0716)) (q (w 0x32161de83b9070a 0x22e646c89611171 0x357e30183610dd5 0x35be0be818914a5) (w 0x2f826b8c4e70fc5 0x2a743a74d738306 0x76c06a80f70206 0x35e64358ac29aeb))))) (q (q (q (q (w 0x1b0a3ccc1db0f31 0x13b43794d219a42 0x13b43924d7b8db2 0xd842fc4d7d8dd6) (w 0x1bec27386d89aff 0x188427386109b0b 0x184458e86e29b0f 0x1f343f48ceb09ce)) (q (w 0x2ac3074d899b0a 0xe143014d8b8bde 0xed446c80b50be6 0x36361d78c2708fe) (w 0x12526c7cc670f71 0x3646099886b132e 0x364e37284e70e61 0x36562fe80ab0c39))) (q (q (w 0x354464080ab0c2d 0x365e05d87b09aa3 0x1bac37481d50a65 0x11ee23d86a483ab) (w 0x25c04e834f00e5 0x366605e8948869f 0x33ea6cdc17d04a5 0x28a464545138a26)) (q (w 0x25244024a298c36 0x297c5e383f099f7 0x297e2948a1112b6 0x25de37989770e49) (w 0x36760e383ff0979 0x32426cfc385154d 0x366a6d0c1d71292 0xfe425c4da3845a)))) (q (q (q (w 0x2d6412a4da58a0a 0x32926d3c57702fe 0x36a66d182570452 0x36ae34184e50d15) (w 0x10ae06a842b134d 0x2e52648c1d71921 0x1c826c7c64f1b1e 0x28426d6c4e309ca)) (q (w 0x13a439a4daf8a56 0x33be2748cee9b63 0x36ce36983010bb9 0x15d26dac52b0af1) (w 0x4443964db79b5a 0x33bc3984db98d1a 0x1ce439a87230e56 0x3544a24cef8d16))) (q (q (w 0x217c0f489aa928b 0x191c49d49ab83ba 0x36b46d887229b77 0x36c60ce823e9b5b) (w 0x28426decdad0ae9 0x95406a80ed03ea 0x31420fac1db030a 0x1b4a628c1db01aa)) (q (w 0x1b926dfc6cd09d2 0x34ba6e0c6d91b3e 0x44464b4d2f845e 0x371664d85749b87) (w 0x33043f583f50ddd 0x2f626e3c5250996 0x14946c1448d891a 0x37262658be89b07))))))) (q (q (q (q (q (q (w 0x2eb63458bad0d05 0x2de25dacbb50cf5 0x107e0698185083e 0x26aa6e5c45d18cd) (w 0x8b46454dcd98a2 0x374649a84069b9f 0x141425584ad142e 0x3b448284231822)) (q (w 0x2d260888b48920b 0x187a6e9c12f0319 0x2bea6eac6210fc2 0x1d743a78dd78376) (w 0x372c3004dd98836 0x372e30185fd0bfe 0x305a6edcd1f0ae9 0x6ec5544ddd8836))) (q (q (w 0x27043d84ddf9a3a 0x32f412d4de190be 0x68e0d1899c9bc7 0x37962e38b430bb1) (w 0x379e3418b430e39 0x287262dcc5b0bf5 0xe1c37c4de98306 0x36740018c5e9bd7)) (q (w 0x2f44ad87ef1b62 0x2a7407681a10a52 0x36c41ff84e08fdf 0x14a40d08a9d12b6) (w 0x138466a87c09b3b 0x334c215823f0186 0x101211fc1a1153a 0x287266ac0ed0206)))) (q (q (q (w 0x8646cd4a1d8c2e 0x85c10c8de89b37 0x37a630b825704b6 0x81411681591385) (w 0x1e74589825704b6 0x1d724e1c46b083e 0x35e256ecddd15ba 0x118c6e74d79875e)) (q (w 0x107c58989c304ae 0x33646bc49c388d6 0x270e1d78add1386 0x2b765898baf04ad) (w 0x6144988d271915 0x95c12d8205045a 0x1b8a5d7c1351626 0x356a693c71d09da))) (q (q (w 0x37945d885b5074a 0x336464d89bd1bce 0x5fc5548205032a 0x225c0cf84ef1b32) (w 0x270c09a879d175e 0xe942bb841c874b 0x36640bf8aa90266 0x67c66c83af09de)) (q (w 0x4d43ce8baf112e 0x270c64d83671386 0x34c44c43a58f3a 0x19e41b0897a883b) (w 0x16d600789bd0cee 0x171c2da85771395 0x4cc304868d0716 0x3c498817f04aa))))) (q (q (q (q (w 0x2ebc44b819f083a 0x3c2f481350f3a 0x225c0cf841d074a 0x1e744e18baf19b2) (w 0x10766d783a5826a 0x1a343048bbd0d15 0x68a2dac00f0bd2 0x2266589825b030a)) (q (w 0x6c428284851b69 0x226c0d181af04aa 0x25ee09a8899112e 0x25ec2da8dad1bb5) (w 0xe9409a889919b2 0x21621d2c41d1936 0x12bc66a441d942e 0x269c20e85b58aee))) (q (q (w 0x96c09a844301da 0x2d462d85e890b3 0x309c0ac8d0b10b2 0x2040528039075e) (w 0x269c2da8cd3169a 0x110c076890504b6 0x1a1a42cc135074a 0x17a42e3868b0ed2)) (q (w 0x241442c8769801e 0x216609a83a50886 0x22662fe83610dc9 0x25ee2e083070c39) (w 0x4d41d289050885 0x216642c8cd91af2 0x241623f8d8d0779 0x2d344e1c0810fad)))) (q (q (q (w 0xdc42bc826d08ee 0x141460b84cd0956 0x1a1c05a8ba09397 0x37942ba800f0bd2) (w 0x312c3ce89cb0ede 0x40c07b89a7032a 0x95c12d8443040a 0xe9442c8749075e)) (q (w 0x13b43724859826a 0x13b430849cb8e3e 0xd8433c4ba18c32 0x26144bd4baf8bd2) (w 0x24dc3994bb1877a 0x258434349378bc2 0x2ec449b4bbd8b8e 0xec4450897a926f))) (q (q (w 0x178c1b086108763 0x12fc1d883bb0716 0xd746af8baf0a0e 0xe943ce8cd9126e) (w 0x24da450c8590763 0x33641d7897b984e 0x21641d288a1175f 0x36b43a48dda90b3)) (q (w 0x25146f08769026a 0xe9409a8b130886 0xec61d8876990b2 0x21663a78ddf0a09) (w 0x31d2450ccd91761 0x178439c8733060e 0xec46138cd91142 0xc1e1d28769075e)))))) (q (q (q (q (q (w 0x37a1d2ccd9126d 0x307412d8b130306 0xdc21d8cda319e2 0x14146d283410842) (w 0xe9a3b4c19f15a2 0x265c4b243a79b12 0x12423880a50112 0x35e46ca83a71b16)) (q (w 0xebc4358c270f3a 0x1a345b28608874f 0x309c1d3800f0bd2 0x6ec44b8769074f) (w 0x62411d819f0176 0x4d412b825b02fa 0xec618383b1075e 0x368c6b98b1301bd))) (q (q (w 0x25146d484068ed3 0x271c27a85a5081a 0xd843b485bb0982 0x3074049826309d6) (w 0x2a942d780c90b5a 0x1ea42f28cf107a2 0x13d61d8830719e2 0x225c28283fb1b69)) (q (w 0x8ec0d780bb0376 0xfee57d825b02fa 0x16ec3b4c38b0fc1 0x225e2d687a90b62) (w 0xee40558dd50c45 0xebc4358c271b96 0x1824194867a9143 0x3c34686890d16)))) (q (q (q (w 0x96c10281891142 0xec427a83fb04ae 0x225a183c135060e 0x18ac3d485b10422) (w 0xdac05a82b28763 0x17942dd80070f52 0x2412159c30703ba 0x324400185771946)) (q (w 0x309c1a78251045a 0x2940e0804f0032 0x7740eb83af0102 0xace18382b303b6) (w 0x9621fdcbad0bd1 0x35e227ac17f16b2 0xacc44bccd903ba 0x3c50d42b3860e))) (q (q (w 0x28a44988b9508c6 0x6240458b111a1e 0x364443d48a18f3a 0x29fc1d78c271142) (w 0x75c23588a18312 0xacc18381db03ba 0x334c0678da0920b 0x24de1e881db03ba)) (q (w 0x15dc5888c991961 0x75c67880c9126e 0x5249bc1db03ba 0xa9e0308067054e) (w 0x265e0e180c91961 0xacc49b83af074d 0xe9e18381dd120a 0xf642bb81c10efd))))) (q (q (q (q (w 0xe9c0ee81d71142 0x1dfe159830703b6 0x36ea450ca9b0c55 0xa9c0be864f1aa2) (w 0x10c67880a50036 0x1dbc3bf87491142 0xacc3ce83a7184e 0x7740eb83af026a)) (q (w 0x319a159c30703b6 0x16ec31587a9001e 0x273c34543a78b5a 0x3c2f4868d0d12) (w 0x209e11688268eff 0x319414081c30815 0x1ee461387e31276 0x7740eb88270f82))) (q (q (w 0xc1a482c46b03b6 0xebc4828897912e 0xd3a482c2b3060e 0x2043e089378066) (w 0x265e0e189971962 0x363a4e7cd23074d 0x221c1168931001e 0x29400c804f069e)) (q (w 0xe944e7c9cf0102 0x75c1d78c27120a 0xacc18381db03ba 0x15d42338810874b) (w 0x75c4138931001e 0xe946d68d1f03b6 0x225c18381dd0566 0xe944e78bae874b)))) (q (q (q (w 0xc1c0ed81dd03ae 0x212c06743a58566 0xacc6d748978386 0xe9c23385a4920b) (w 0x11541d34a1b99e2 0x4cc15388570086 0x286c43d80db0262 0x77453f8189120a)) (q (w 0xe94159830703b6 0x35bc22e8d8e90f7 0x29400d82a702fa 0x273c3bf83b10086) (w 0x75c0ed83a510f6 0xc1c0e481dd0566 0xa8c43e84988567 0x109c3e9837104e6))) (q (q (w 0x26ac0f48c11098a 0x2f1c270893903ba 0x6844ad8a731b62 0xb2c3d241e98a52) (w 0x1b52183c5ad0f26 0x17721d2c5df0082 0xb1c5e843b1999a 0x426084814a8fa7)) (q (w 0x1dd20a5c52d0a25 0x14a466b45138a4a 0x168e09a85a28eeb 0x35ba43dc46b12e5) (w 0x9dc54549058306 0x286e3868ae492e7 0x1e224b6c52912d9 0x3c661478988e6)))))))) (q (q (q (q (q (q (q (w 0xeb61d68ce09453 0x30b2170c3ab05c1 0x11b43574a738746 0x2a2e10e8cc68d5f) (w 0x21d2485c51f1215 0x674577487589ce 0x2b5e2398ad6954b 0x272205fc427017d)) (q (w 0x9043a549c98746 0x2b9660f8c508e97 0x282242bcca310ad 0x149c54a4a09871e) (w 0xfc629483f0952b 0x2baa220c0d90881 0x3041464aeb8a4e 0xa3600785b88183))) (q (q (w 0x34d22dcc5211685 0x11a40d34aef84ea 0x2d0e0ef8d44834f 0x2321eec3dd0821) (w 0x11a409d408d89da 0x91e12082468823 0xb2a556c0db1559 0x7743a742cb8746)) (q (w 0x1d3e42f89c08747 0x13c24e0c5271749 0x3c68844f18ab2 0x2c0623a8b0096b3) (w 0x2c82209c57f0825 0x134450443ab8756 0x3061ef80c09413 0x2d0a1efc26d15dd)))) (q (q (q (w 0x75c0a04aef81aa 0x2c866518d648283 0x13c2556c1811559 0x11d416244f18ada) (w 0x7746ec8dcc858b 0x24ec16587e29687 0x319a5b2c2170f72 0x2e543208463012a)) (q (w 0x322c640864f0f72 0x29740fa81c903ae 0xebc09a81e91686 0x2e945b28256974b) (w 0x7a40fa8b43184e 0xacc52e8135075e 0x2e543b48a1c96cb 0x85c0c2864f0f72))) (q (q (w 0x95c12d82050436 0x190468b476994ba 0x7240ed81d7172a 0x2d0c5b28dad0ed2) (w 0x297409a83af03d2 0x4943fe41e98566 0x257443a476993e6 0x1ff62fe87310dca)) (q (w 0x25ee1d781e912f5 0x94c10081251461 0x94e041821b014a 0x4d41298cd912f5) (w 0x85c57a497b8566 0x27ce12b825b0886 0x25ec42c892304b5 0x7a4159813513e6))))) (q (q (q (q (w 0x10c613830690b3 0x16b2491c3af014a 0x16f42d787a910f2 0xa6449180870b76) (w 0xebc129887990d6 0x95c0fc892292f7 0x35d461041f992f6 0x2bec12d8923842e)) (q (w 0x21646cd81f910be 0x7e60f482b3026a 0x96a11fc529047d 0x8fc27787ef098a) (w 0x7e6159813503f2 0xd3c12c812d0319 0x75c0ed80830436 0x7a409a8baf0fdf))) (q (q (w 0x216615981f903ba 0x96243cc3af10f1 0x86c052834f00ba 0xacc42c88790106) (w 0x7e40ee81d703d2 0xd4c092825883d3 0x14a40d08c910432 0x7a615981f903d2)) (q (w 0x7f20fccdad1359 0x2bac097811f04c2 0x986293821d1b62 0x25842e883870b81) (w 0x16b2159c3b90eca 0x1fec58f879316c2 0x21660438079075e 0x2f0c12c8afb04c1)))) (q (q (q (w 0x7a409a821d0a4e 0x136c13c8b4a84c3 0x136e68e848d09ba 0x1ee450e8c771261) (w 0x125243cc93b0fc6 0x25ee22484410aee 0x2ffc159818310f1 0x8ac12d898104c2)) (q (w 0x309c0f48257045e 0x60c66c4879875e 0x21e46a8825b1302 0x260412b822b045e) (w 0x2842aa487983d2 0x9640c68dd3025a 0xee41bf82b30462 0x2a6c49840a1826a))) (q (q (w 0x2844d6cd550567 0x4d44318bff0542 0x17a2050c3af184e 0x2ffc54d85c7016a) (w 0x75c05089ad10c6 0x2ffc431887903b6 0xa8413081e9026a 0x1ee422e8d308143)) (q (w 0x32b243cca531262 0x44464b80791556 0x5640c289311916 0x34bc12d82050456) (w 0x3c26349ad84ae 0x20a4263c9311916 0x2ffc4d681db03ae 0x9840f482a10142)))))) (q (q (q (q (q (w 0x1ec407b8c208143 0x96c11589ad845e 0x2840ee885f15f6 0x2ef2050c1e904c2) (w 0x3122130c4551a4a 0x139c2e74aab8a42 0x2bd669083a50082 0x2d0e2e784e70bbd)) (q (w 0x32b25a5cd711729 0x1b8c372816382c6 0x1cc40b1872a96c3 0x2bd45a18b6109ce) (w 0x2f0c5e24b618fd2 0x149410e835304b2 0x2d94130898e96cb 0x2aac09a81e90142))) (q (q (w 0x7a40508b65177a 0x284292841d026a 0x60c614426183d2 0x2aae5f38a9a883b) (w 0x75c47b4ba59262 0x26064c08cd891ef 0x1dbc1a780811141 0xed2450c76d08aa)) (q (w 0xdfc4508a1708fe 0x9640c6812d0f6e 0x26040ed8cd90462 0x14941d78c2704c2) (w 0x2845b288f7131e 0x2e92130c13503d2 0x20a4508876f0f32 0x263c22a852504c2)))) (q (q (q (w 0x7a40508b6511ee 0x2d2c5554261826a 0x9846aa841d1262 0x263c22a813516ca) (w 0x9860f488f70142 0x237a1dac15914f9 0x77460f825b1b8e 0x7a4050898f04c2)) (q (w 0x7b403f861a8143 0x10fc38141e98b72 0x1c0c4358a2284c3 0x1262450c7090e16) (w 0x2a6c33e4981881a 0x2aae02083ac94fb 0x21d25b2c88b0be5 0x148c2e84ba58392))) (q (q (w 0x4dc1f74bad8b8e 0x12ca09bc3cf086e 0x4dc2ba43ef84ce 0x4de22e8511087e) (w 0x228410d87ef04ad 0x1c1c0508705026a 0xa840d444378142 0x1174383870b0a22)) (q (w 0x10dc33e800f0e0a 0x10c31e41a98142 0x33c431e4437814a 0x1bb444588a18c2a) (w 0x2f4a21bc437173e 0x297465d8baf83ae 0x222c30a4bb18f32 0x4ac65d8b130dda))))) (q (q (q (q (w 0x1c2c260825704b6 0x2845d8867d0f32 0x10dc0d485f5174a 0x1b6c383870b0982) (w 0x318a0d4c0a10e12 0xb6402787bd1832 0x71c0f980a508ee 0x103c09b41f38af2)) (q (w 0x4d40f944378bf6 0xe24446872883e7 0x7cc30f872f0df2 0x2c2437e41f3840a) (w 0x1ce439b87bd8c06 0x110c10d80f703e6 0x4d44f9825704b6 0xd8c21b85f883e7))) (q (q (w 0x10de15087fd10da 0x129c03c819503f5 0x1cac19783cf06f2 0x10dc37d89710e46) (w 0xa8412c818d024a 0x76c3f781c90532 0x319a0c6c13503e6 0x2e5449d8389143e)) (q (w 0x6341028219143a 0x1fbc0eb81db0e92 0x23120c6c13503e6 0x1ce43018733196e) (w 0xd8c4fa84f8894f 0x6342ff87350e5e 0xa840f981c9094e 0x103c09b86e2831b)))) (q (q (q (w 0x1b9c09bc6e10dca 0xa840c686eb0dd2 0x2e741488406831b 0x285c12980ed0206) (w 0xf5c4f9825b0886 0x94e4f0837283e7 0x70c20244078792 0x10c4203832708e2)) (q (w 0x7cc0ed87ef173a 0x4d448a818d07ae 0xc9c203418d8352 0x289c06641f3922a) (w 0x23cc1b9834b04e2 0x1f843de4431878a 0x1cdc03a872e894f 0x4dc37547ef8d12))) (q (q (w 0x110c68e8cbc826f 0x1ff609a818d04b6 0xa8409b843719dd 0x63467787fd0392) (w 0x10de54d868c826f 0x1d2468f82a1026e 0x19e209bc135031a 0x2a6c34447fd9826)) (q (w 0xa843a4813710db 0x4de0c68d1f026a 0x2e72462c9450885 0x14ac50b81f3139e) (w 0x4d446281d703b6 0x304c5b285e2939f 0x13de26084f706c6 0x1cc4345845d1535))))))) (q (q (w 0x27d6108832893e7 0x1ce227bc4f713e5 0xca430849f38f7a 0x1ba436c8d0f143f) (w 0x2e961028b658dd6 0x6a40c689cf026d 0x2e54194893a826f 0x37a40c6c7b90c9e)) (w 0x95c102821b042e 0x3299b36 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,778327),(1,1026919682631073931),(3,9664806928),(4,12886425686),(5,95663820357678),(6,10537255051),(7,516155),(14,38690127764709004070862907),(27,66498447197157976588845200),(30,36876591452328371157786674),(37,1071983720075305129),(42,1139547611231699131),(45,8301953677456122576942),(54,2474736252199820223822533220450344),(55,9187564047075276095689),(56,1121528814205788361),(58,4612217505313207337019),(59,594283158540450264216363139238),(70,3948071662766516789327),(72,8781686121363144245387),(73,102265118662742),(74,4464634536725028732953),(77,1139548710609158337),(80,869265103337013295),(93,12685058214),(94,15369437304),(95,9187564044323611099313),(96,37783396502000237560561704),(97,13020487818),(98,13020520586),(99,13020586122),(100,1859722),(101,14905419600110310195234),(102,13020504202),(103,13020536970),(104,13020602506),(111,107214464712872),(114,16779190447),(115,113812004118673),(120,126455515512999),(121,139100704350294),(125,13423141001),(132,1908873),(135,67707188567316575732555840),(137,1085498366039531569),(142,102266259734699),(143,95669055742090),(144,102266125508746),(155,5111781311528573888565404454600751),(160,9224241334399343648935),(162,139104395681967),(165,12483272827),(177,4169446078257234583566),(198,623996742129682639735614832669),(199,1080969475564880016),(200,75264635363109006095352008),(203,85767678861345),(204,16108011631),(205,4427745561524495081490),(209,73148498426729669305155752),(210,133054732320879),(211,355820107844632593),(212,623996742129880809661407150127),(213,12953551029),(218,1085495069049110694),(223,9187505493130475708561),(230,2064507),(232,9298023757610289201184),(234,623996742129448425062100811836),(244,47152608380385078343516207),(245,9335174022963675021457),(246,549472143847866394),(247,47283362340893),(249,9150666048179390709904),(250,1090003616478535849),(252,623996742129907795523835510846),(259,75264524628598619060584605),(260,8929061902373264679081),(263,272379150876856109217484234769),(282,995357646566055968),(287,76171477315263022818066606),(289,15503581323),(291,4722659249834531618863),(297,1117016417210335432),(302,9298244511517264969931),(303,1139544311555596466),(304,1008875043591921760),(309,14942313105852063088706),(321,4888650044367204819420921122381990),(322,9261355528618673389743),(326,76171181365643983679062064),(328,13826064583),(329,39549198366138935933062314085122400354),(330,71939572706206877792927938),(332,16913416315),(336,16644980855),(337,136903225057464),(339,792725903125889164),(342,132504104698025),(345,3772973896683362361718803778093150),(348,105558887899153),(350,13826097355),(351,13691871370),(354,1035941725493903498),(357,517967289569181783),(368,481935193277063238),(372,5111721869851849879584009670328366),(386,8744238626131537256495),(387,133050168754264),(400,623989485401690742865248583712),(404,623996742129741194778182484113),(406,2028466291749516060052333485178886),(408,9187505493132019597506),(410,1736915),(411,16242082003),(412,1982675),(414,139104530219189),(415,35667554893689309155221583),(423,846775696529506444),(425,133603280773290),(435,74961886894908745120989246),(442,9261387053816065310918),(448,338961285274405783328362387993319444119746),(458,9187505493131415535773),(460,623997344747949569275357003930),(461,9335079443521531822237),(463,76473782494109624274878620),(465,9298280542513307066548),(466,9150512881256066572303),(467,76171477310755571611058270),(468,517964540790104138),(469,481935743771074586),(470,463918595744325646),(472,8929151952371149299727),(473,8781627574567988461769),(474,139101174210609),(475,75264044999737504878420162),(479,4169401060405654323217),(485,76472970819351584230146242),(488,1876106),(489,15906513073),(490,1121523865061171369),(491,1982691),(492,1884387),(493,576527280676577368),(494,307042983687456028022492430370),(495,75264524673636264870224048),(503,1126034063570518211),(504,9298276039463032807609),(505,38689869460741929801596975),(507,455598810753072131985264468010),(509,74962256289192564803190840),(512,475416127915354379815530004512),(515,136354543042760),(520,2914864813214439653390),(521,563013731606028348),(524,1121528813870096557),(526,12953395345),(527,9298244511517197738153),(533,76171551124784803986423977),(534,1080992019110232232),(535,1117020816129196200),(536,1117016417411342493),(537,4888650044064862661540323073261762),(538,616549754653358691810852618290),(539,623977999573368735107350642782),(540,486447588594638895),(544,76473782579687914745594029),(545,8855306451275415355536),(546,4612194978515822813201),(550,9335178522163913654445),(551,9335174022963675136194),(552,131957301805228),(553,138554371711148),(573,1135012665723953216),(574,131955220668523),(575,1080977169931051089),(577,9335174022963675128002),(582,9335178535360401998001),(590,4464575984433388576793),(595,9297704011932619169852),(610,8966153550553823977646),(611,3772973896683362361718803777962031),(612,16711983320),(620,1121515068766748853),(621,5132068674705845428602064933863568),(622,1117027414004367540),(623,1135041810500378803),(624,76171551124784806201032882),(632,37783396511001936975593504),(633,9187550532425552830630),(634,1085498367650832557),(635,22655951721248822438488073023394043922156949536815),(649,1130537113307701449),(667,3948013104425213616154),(693,16778797151),(695,130857253339248),(697,1135041811104358579),(711,14351864145614343323654),(712,1071983169044562062),(713,14315123789751604543522),(714,15089887040847405711394),(715,136904298856649),(716,1135041812513890484),(717,11745312907),(718,833228057832972320),(719,869298093853868078),(720,8892344067255361183910),(721,1080969473349263407),(722,15436169318),(723,8892357587952331268290),(724,9298240000218438680622),(725,15052993570294320398402),(726,16241475698),(727,16107257968),(728,10470113308),(729,1080987064529297504),(730,9261360026717252886697),(731,1121530462668038328),(732,481918149437308975),(733,16644128888),(734,1130602),(737,136355079839911),(741,562985691509096496),(754,1130520),(770,16040878255),(786,1126034063570550996),(787,11678072878),(789,12483379258),(790,12886032448),(791,136355885326525),(793,13825556558),(795,133603213525146),(796,508960090113040416),(797,12953551017),(798,15033516128),(799,8375691105908857102508),(800,76171477310752275358351477),(801,4612167936026263920666),(802,626470506477604812164561510594),(803,563003285842886688),(805,4243165518152532975645),(806,4464621029226963206169),(807,1135006073687965820),(810,9335174027911947329752),(816,75566866831528410274480295),(855,1121528812259319953),(887,1126034063570518233),(925,8264925050529462878257),(926,1130538211745661084),(927,1126033510123397274),(928,126457662546031),(929,1026942225639678146),(930,1071970524325290126),(931,132505715466441),(932,131956831797359),(933,4722659247634904252433),(934,1135039056150757441),(935,623997044361407791257462669479),(936,38690127764709004070862910),(937,38690127778219802952974398),(938,6161744005855139651682),(939,614090803816416130059610947782),(940,1026940026280878283),(941,589328375478400849638631948430),(942,1121530463808970936),(943,76473782579687914745856205),(944,1121523863249158325),(945,105564793724952),(946,1080949679992873053),(947,1071971074416164935),(948,8818412964777934823578),(949,105565599940671),(950,1523835),(951,16644882551),(952,1026919682631098536),(953,1835103),(954,134156727763131),(955,33249407921889691860066318),(956,102266258858047),(957,9335178538109382705364),(958,3948067152569081397327),(959,76171477310755568859209784),(960,34156212980577554080808998),(961,38690090871220856651710520),(962,4612231016111619637304),(963,1139548161054187691),(964,127558852821167),(965,68311392898444387619962926),(966,9335178538109382574258),(967,132506252411087),(968,13892968602),(969,1130582),(970,138548062683182),(971,4722659249834732945440),(972,16174817449),(973,132506252411081),(974,16912957563),(975,1008911882130563130),(976,138553499058305),(977,123158188269658),(978,1130586),(979,16912449631),(980,16912564348),(981,9298028310144627409052),(982,38689795484596856615796783),(983,9335079445721628926146),(984,1089973376754548902),(985,1139547609419415733),(986,9335079445721964413122),(987,1139548159443738797),(988,1089970077414260850),(989,68915929924028158407221423),(990,1134975283939401815),(991,16778911919),(992,124806650757288),(993,8412728724089973891266),(994,8301989711202151415872),(995,1876063),(996,954875284611940490),(997,139105000005852),(998,138555109113975),(999,8781442908839042203787),(1000,139101174358189),(1001,14832722075),(1002,136354475204704),(1003,13892796555),(1004,13893066891),(1005,8523422688884410425519),(1006,9298028306845622304814),(1007,1071970522580246698),(1008,563016481593065532),(1009,98967590600790),(1010,7674746360701922713739),(1011,139105000005820),(1012,136351925067834),(1013,1139547611231617208),(1014,16980492475),(1015,623994928667193233404341370974),(1016,137455262802098),(1017,137451504287883),(1018,1139514072368496794),(1019,105562713473088),(1020,78624410157102),(1021,12550627418),(1022,136351924822074),(1023,1117025761380720704),(1024,133053792837696),(1025,1085473625686343855),(1026,1139547611231699122),(1027,136352327803005),(1028,76473745654665222408388792),(1029,36876480672772091640733722),(1030,136348099592257),(1031,9298172437973059895374),(1032,1035926881885814886),(1033,8265069165717538734161),(1034,1139547611231748312),(1035,136352327802993),(1036,1094498417932353582),(1037,68009899673635630839889984),(1038,1121524407836917846),(1039,138555109933185),(1040,136355549806721),(1041,136354475802753),(1042,1121524411997741135),(1043,132504104575133),(1044,139104395731117),(1045,16644874359),(1046,8781686120812851085450),(1047,589328375773548755368344617158),(1048,127558852591791),(1049,139103590383803),(1050,131956831969391),(1051,127005338452110),(1052,1982587),(1053,1089997560506671187),(1054,1134992872366907451),(1055,37783285812532993759649854),(1056,8486340029205837258813),(1057,8929061886975671803965),(1058,8781492448434473517195),(1059,9297942725251046023214),(1060,927847083804196911),(1061,130857387450534),(1062,5132063720829920483788770644697288),(1063,8892357563211104788625),(1064,133054732394574),(1065,1071959527463968907),(1066,8892402627796627202221),(1067,74962293218737005958398120),(1068,8929066390578051104865),(1069,16241320039),(1070,47834259308607),(1071,16711983288),(1072,1085498366644265136),(1073,16107552879),(1074,1117015864567865390),(1075,123152752181295),(1076,123156980162656),(1077,138553498763357),(1078,599219198787652120210821726302),(1079,8855301943827295961232),(1080,4611978786491785805853),(1081,4612217503663067455550),(1082,4722911482202070384665),(1083,7084382987553988771984),(1084,40214015111366684178722667959272849455),(1085,132506655146153),(1086,138554371571884),(1087,13892968586),(1088,12953518253),(1089,1126002723596443802),(1090,1026923531391565992),(1091,131955220668463),(1092,1139548160516661309),(1093,38690238436167345779466269),(1094,563012083009683516),(1095,8781487944834846146698),(1096,41377110001477604666076760561070604320),(1097,76473745650164369412497576),(1098,7600923328665922953231),(1099,1071983717323743370),(1100,131948912320601),(1101,76171218835662161023672476),(1102,1116994973847191595),(1103,8892357580805304344770),(1104,123155033882652),(1105,1008911881324986431),(1106,105564794339391),(1107,11476877451),(1108,1117027414004408500),(1109,1139548160517701813),(1110,1071960626908471438),(1111,1071952929991499918),(1112,8412589094906856013991),(1113,563003285842771994),(1114,1085497268072218825),(1115,4722929486155488034848),(1116,623994320662107730375135133728),(1117,9298248997517256466510),(1118,1085491220020134095),(1119,13892706350),(1120,8596759265629327523896),(1121,1080959577744744497),(1122,599235523086565989850484686992),(1123,1080943079768596527),(1124,7084252354570109820987),(1125,133055940132952),(1126,1026942225639629000),(1127,114363102478511),(1128,8855301946026721869968),(1129,614091106047893552814687387848),(1130,9039931536143424225474),(1131,1103501219409182857),(1132,1134986277444886544),(1133,76171219038349435975999696),(1134,37783433413511580656353362),(1135,76473745663680668939780273),(1136,7084387452663326171179),(1137,616564265231515253681335664784),(1138,9298280542513911234761),(1139,123158188269654),(1140,1121515066820534441),(1141,8744779075131332714570),(1142,1013423729169449105),(1143,113813011087535),(1144,1085491219147604166),(1145,15101296841),(1146,71938059974096597565096074),(1147,16980123829),(1148,114358941212808),(1149,12953493680),(1150,133051376918556),(1151,7674746346957356253324),(1152,7674746360701251584139),(1153,36876591452328371157786706),(1154,869293696008462448),(1155,4501415417289309044765),(1156,1126033512673812693),(1157,481939042305957930),(1158,9298280542513307254996),(1159,10335953035),(1160,15101264077),(1161,36876185524866912287866959),(1162,16644841677),(1163,1687647),(1164,13892706399),(1165,1139548160517677269),(1166,4501523517975896342554),(1167,5132068675008003042503825859084482),(1168,11946737721),(1169,5111783783175678078741068192817324),(1170,1126003273486450845),(1171,12483027002),(1172,76169189401042688831897662),(1173,11677720622),(1174,869297544769167533),(1175,1121530462131003561),(1176,837768498281513018),(1177,76473561164692741804105885),(1178,14564311239),(1179,6936786514766011252875),(1180,1126033512673747122),(1181,98967590600794),(1182,136905573990569),(1183,131949650640955),(1184,133605831098555),(1185,123708816728209),(1186,1089998115900424361),(1187,6604483882421530288210),(1188,1026919683100868776),(1189,36876591438814822623879230),(1190,8929151952371149840465),(1191,1103505066894467201),(1192,563012083009732682),(1193,9187564047074940551344),(1194,6862765321050825408574),(1195,1126034609567867050),(1196,9187573055923462873301),(1197,16309403835),(1198,9298249016208954138736),(1199,1121528813870317752),(1200,4169401061505165950993),(1201,8597218680074145185934),(1202,1071971074416271499),(1203,38690127764698557099524143),(1204,38690090871215907842564121),(1205,38690127778218153685532734),(1206,134156727894203),(1207,13892796561),(1208,1116978477884440669),(1209,1135039612752502985),(1210,810742502202146832),(1211,76170812714512378306953248),(1212,616559428347311871236395253830),(1213,626472622208528139655235109037),(1214,430846659723621842732498403360),(1215,126455716888743),(1216,1085497266528452713),(1217,8781686126311013736650),(1218,38690238350587407785787421),(1219,1094501715594903721),(1220,53332085841953),(1221,9187577559523492823249),(1222,4612122903329330561053),(1223,16980533486),(1224,130857454854339),(1225,101167016583337),(1226,9335178535360469106861),(1227,5030631864864080757281806458618013),(1228,128106058088617),(1229,137455262384266),(1230,1035929081311772840),(1231,1089956879381831773),(1232,71939609680760918351593615),(1233,130307229155533),(1234,1126034063570518228),(1235,106114818842790),(1236,9187550532427432263849),(1237,75264524637588223847415976),(1238,5132048861618779753840617100574897),(1239,76472970648190606449524875),(1240,1121523315976560841),(1241,71939646596776409689555138),(1242,1121530463808970968),(1243,1139547611231781084),(1244,1139547609419653304),(1245,36574175444404033942659089),(1246,16779190479),(1247,1080992019110232231),(1248,626472622208523625060424384689),(1249,13892821131),(1250,38688024583653881836445721),(1251,544999334170386520),(1252,4612194978517701885969),(1253,131956831346800),(1254,71939572706206877860036747),(1256,3468402267055859392541),(1257,1135039611141693582),(1258,4612194984015260254237),(1259,123153557487675),(1260,1139544312227045589),(1261,128106058154153),(1262,76171514087164425658630323),(1263,941311152100073486),(1264,15101239504),(1265,15436636262),(1266,626471413319579506172942155970),(1267,1121528814205984976),(1268,4612217505313006010430),(1269,4722803379867624931353),(1270,136905573990593),(1271,3579091739248066830368),(1272,8892357587952868163778),(1273,1135043453861650519),(1274,4612231017210325721117),(1275,136905574113449),(1276,74962293209725405033259175),(1277,4612122903329330561056),(1278,13892796462),(1279,4612194984015663161404),(1280,9224214307853307166858),(1281,1035929081311797422),(1282,76473450448213247899869378),(1283,8375384821547146109007),(1284,9335147007962980720844),(1285,4722897966455654572094),(1286,71939498793112199188775054),(1287,38690238458685343916318749),(1288,16779190503),(1289,626473226450018476239028289730),(1290,1071971074416672966),(1291,16779108559),(1292,623997044324460250020454170818),(1293,8486371567602402451558),(1294,810742502202245148),(1295,47152719195987748139483196),(1296,990908476791406732),(1297,4612231017211802509404),(1298,8892402627796627038377),(1299,120956816359563),(1300,481918149437243418),(1301,71939498851661743459262606),(1302,990895282651758619),(1303,16242229367),(1304,95669055742095),(1305,38688024583653881299574809),(1306,70428415436174596618125454),(1307,810743601982406702),(1308,76171514199764864455123152),(1309,3468402267056396263453),(1310,1085466478122246230),(1311,292188609947429304022713688143),(1312,71939572706206877927170248),(1313,71939572706206877927145666),(1314,4722884457306845331515),(1315,4612194984015327404061),(1316,9039454100151123853394),(1317,436899747295911968),(1318,4612231017211802476632),(1319,36876480744838482845556810),(1320,38689869474259875979255870),(1321,1080962878159519856),(1322,138545579434077),(1323,38690238463189494776291388),(1324,15637946537),(1325,38690127751196555317272638),(1326,132504104689837),(1327,76171477315289411097051304),(1328,9335079445721628868802),(1329,1085463728873414798),(1330,136904298954965),(1331,783679667449479193),(1332,4243174525901812154442),(1333,38689795484596856615723040),(1334,8117522258919379148940),(1335,8412728729037172129949),(1336,436899197540114461),(1337,436899197137412125),(1338,9187573055923462537397),(1339,302092130261716851470801526863),(1340,75566276283478535056892058),(1341,105561371533376),(1342,554653357373378430314184704094),(1343,132504104698001),(1344,9224223320000834125978),(1345,1085498367919333575),(1346,1121529913448792245),(1347,74962293209725405033259178),(1348,842272647530389658),(1349,1139516821281767547),(1350,139104530342119),(1351,8781717646560535863494),(1352,1071983720075436198),(1353,71939498793112749145948328),(1354,9334894772295564476554),(1355,1139516821147566234),(1356,76171219038341188296474825),(1357,4722915986902753198139),(1358,133603213639846),(1359,33249408066022474269712398),(1360,4722884455657577889854),(1361,864754356280025152),(1362,1094498966815809690),(1363,508960090381475872),(1364,136902151209136),(1365,3800421136337515962385),(1366,75264524673627466696597649),(1367,1126033512673779925),(1368,71939646596776410427801794),(1369,76171514204269013838307544),(1370,623997044361412295409798979800),(1371,139104932921525),(1372,1139547609687875765),(1373,136905573990581),(1374,134706416558269),(1375,136904768684201),(1376,136904701575337),(1377,74961665533966115637264416),(1378,7084346957107501006992),(1379,1013427025824710702),(1380,4611978784841914384401),(1381,4612122903329330552849),(1382,1139544861982556347),(1383,4243215057748501389391),(1384,136905506881717),(1385,436899747295928345),(1386,1085495067303846033),(1387,1040438178899951791),(1388,35667554925223303713710150),(1389,1135039612752437449),(1390,7121280983148923166778),(1391,9335178535360200933549),(1392,9335174029561080512725),(1393,9039931532844889342146),(1394,1121529364297031849),(1395,1121528814004191399),(1396,8892402596458196713614),(1397,76473708765686720051503284),(1398,508942495779250208),(1399,1139547610426065065),(1400,8486335537155981230144),(1401,8781587041621250498699),(1402,9150512881255999463439),(1403,1777875),(1404,9335178535359059763379),(1405,16711688380),(1406,8781695141208057569449),(1407,12550643854),(1408,114363102445743),(1409,13624262795),(1410,130855776862347),(1411,15436816583),(1412,544998782938046489),(1413,130305081344173),(1414,38690127697144563225837615),(1415,123709823770769),(1416,106114483200145),(1417,106115221594269),(1418,75564800543957036742049947),(1419,1040428282691272873),(1420,8892402629995650326701),(1421,66498447057536491931697290),(1422,4612167953619255418909),(1423,123155772424285),(1424,72846562277375322143342768),(1425,486447590205251631),(1426,6161707950666083065870),(1427,8596714223584733315110),(1428,36876296263881447094837295),(1429,9335169526511208620205),(1430,9298023808193931911324),(1431,1126002722589696154),(1432,35667554925223303646330918),(1433,8781487944834846253198),(1434,4612194960923368357905),(1435,1080981022584717456),(1436,1071963375687286922),(1437,13893132463),(1438,9187577559522083479729),(1439,67707557569739948162424879),(1440,33248374904215516744040465),(1441,136349106495504),(1442,302093037140544497380322107442),(1443,9335174030110903369933),(1444,50476711734526233094258735),(1445,1116991675178483831),(1446,106664977285258),(1447,9187564047074940698790),(1448,1085493967926673583),(1449,68917073748281311054282909),(1450,5276264235128024588326),(1451,1139544861982818491),(1452,554659402592704747726302478383),(1453,626467483757213892971438072002),(1454,9187505490382569357407),(1455,8781523974182225133723),(1456,74962256181106176900915247),(1457,15638249671),(1458,623996740321942250706145296444),(1459,137455262802146),(1460,619041957887140688030858600621),(1461,16242155731),(1462,34156102417216049057751057),(1463,4612194984015260295197),(1464,864793944537784384),(1465,864790096045736000),(1466,1085464278964977830),(1467,842272647530389643),(1468,9298244511517264707756),(1469,864749957629435968),(1470,302092130261712345671345496106),(1471,105564861489216),(1472,73449327897553578874961984),(1473,1085474174569652390),(1474,105565666893888),(1475,38689205319407381053177873),(1476,105560834465856),(1477,1071983720075477158),(1478,1035933472713662528),(1479,1071958978312134825),(1480,34760196392146287500435482),(1481,1810643),(1482,1116991675178483832),(1483,75566645218362758362513550),(1484,869296444787777656),(1485,833262149740863630),(1486,138553566240924),(1487,123155704971322),(1488,126454307151900),(1489,9003105614084372316335),(1490,76171477090080841150652502),(1491,596759038582136557562832109744),(1492,1026919682966642856),(1493,74962256289213460691484718),(1494,102264246067216),(1495,12953542837),(1497,7084387492802749333567),(1498,1008908581582118970),(1499,113811802939530),(1500,11745222672),(1501,7084360467906450227263),(1503,9298248963432396005392),(1504,544999332492337208),(1507,16175194339),(1508,9298172444576304496796),(1509,1135030815652741276),(1510,1126006572088516762),(1511,1139547611231781052),(1514,932353986262057098),(1515,5111781311226268844891118148878504),(1516,9335178535360401997996),(1517,12550520971),(1518,7195099482442733838508),(1519,138553297805468),(1520,136902151110825),(1521,9261310487122358526118),(1522,8412728724089973784721),(1523,837768498281513083),(1524,9187577558973266985127),(1525,71937949248595609076981926),(1526,1139516821147680944),(1527,9187564045973885362352),(1528,1121528814205984944),(1529,481935193277063182),(1530,74962293209714411527602344),(1531,1139547610761617589),(1532,36876591425296876916187198),(1533,72846193360509896266252482),(1534,34760085716187645504610333),(1535,16241868923),(1536,9335174027362191507637),(1537,8892357580805304238225),(1538,13825335343),(1539,4243246590093725286470),(1540,9335178535359059763357),(1541,1085495067505451184),(1542,127005942497455),(1543,75868581678501767857897666),(1544,136902151127206),(1545,1116994968142667834),(1546,1117024664621293736),(1547,136904768684225),(1548,136348703596631),(1549,614091106047866508673444847784),(1550,13020627082),(1551,139104932995265),(1552,1026921882191233192),(1553,626472622208523625060424376492),(1554,136354474958935),(1555,16644833369),(1557,12953444521),(1559,1134975281925840971),(1560,113256207949902),(1561,134702523916454),(1562,1071983720075477161),(1563,123152416579671),(1564,1089994262777110615),(1565,1139516820946280621),(1566,1071953480082833547),(1567,76473561182720885484126380),(1568,1071984816164249742),(1569,131957301805227),(1570,1071970524257697930),(1571,4464634545523806363673),(1573,127558382714969),(1574,292188609947429303471884066854),(1575,463924642387058726),(1577,873801144060993707),(1578,9224245838549129486490),(1579,16779108527),(1580,4624946526731039330177480918401192),(1582,15034163405),(1583,14161338506),(1584,562985691509030944),(1585,63228026224727),(1586,517963990832963654),(1588,9298280542513306992820),(1589,4501419935184466886730),(1590,75566829870479118196637864),(1591,4058765635258407272490),(1592,4058576456583313965070),(1593,4353827965996922167366),(1594,4464548966684519170080),(1596,4722803382617142657056),(1597,136904432885932),(1598,8781514966982970359872),(1599,113262180917326),(1600,98967590600728),(1601,139101174407344),(1602,5111677294942458833018332706963488),(1603,8781717634463827353766),(1604,589328374592849030665542664360),(1605,98967590600810),(1606,75264635309063060177043649),(1607,9187577558970179903655),(1608,76171551102239317522006188),(1609,927840490828922958),(1610,463919145969901631),(1611,549472143847800858),(1613,15435948079),(1614,8781686120810972037259),(1615,136355549028417),(1616,102266259095598),(1617,132507124932784),(1618,1026919682631073959),(1619,16711688368),(1620,9298194954321929101383),(1621,4243233079294843084879),(1622,481917598943272974),(1623,7084252339176946802713),(1624,74962256325246109491724454),(1625,8781523974182225141926),(1626,8412728726838685819080),(1628,11745337483),(1629,1008905284121591904),(1631,76471679380617293550944424),(1632,1139547611231748280),(1634,136905372475561),(1636,5132066196709962170068373419524290),(1637,72846562092705195218010280),(1639,12483256435),(1640,4612194984015730008111),(1641,1135044561695826115),(1642,1071983720075239593),(1644,85771571437601),(1645,8781523980230143115439),(1646,9335169500120178032760),(1647,106115489964177),(1649,3468402267055859392538),(1650,9335178535360402038965),(1651,16644006008),(1652,1126006572088516765),(1653,9298276008122253246511),(1654,11745312913),(1656,10537279627),(1657,4722659249834733010976),(1658,562985691509096480),(1659,1085466478122491990),(1660,4722929497701635309627),(1661,626472924476817994559859818664),(1662,123709555335313),(1663,138554572284001),(1664,36876296268389996135407695),(1665,11745222742),(1666,1080966172666880043),(1667,1126033512673730738),(1668,137455262777522),(1670,616567590700032066023480500418),(1671,869298643206905942),(1673,1139547611231649980),(1674,1121529912375124149),(1676,4612194984015260246045),(1677,8412728726289198366865),(1678,1080963428250927248),(1679,138554706968699),(1680,136353267245134),(1683,15436013674),(1684,126451421405270),(1685,4169256928722756698144),(1686,106115422855313),(1688,4722897970854976274491),(1689,1080969471202172961),(1691,9187564041576979857602),(1692,12483256344),(1693,8117544790661948219532),(1694,564568668108927922370963021969),(1695,9224466536920633409704),(1696,9335151503315935133873),(1697,1085469777194246313),(1699,74962329616766514150228030),(1700,4612194960923368480800),(1701,139104932790453),(1702,72846562119726792982233254),(1703,79171347464225),(1705,37783101309053013278023727),(1706,139101174341777),(1707,1090001967278514342),(1708,1090003616545956006),(1710,626472924550663518751311913154),(1711,138546787393625),(1712,132506252443793),(1713,9150688575524651630772),(1715,869292046472314966),(1716,8892402627797768069296),(1717,1089998668676251814),(1718,32342234076958386618327066),(1722,9298280515572252156073),(1723,1099011914909556914),(1725,15436013658),(1726,138553901154423),(1727,1035883995898519639),(1728,106664977211547),(1729,1139547611231699128),(1730,16643973210),(1731,136349911801884),(1732,9298276008122253238319),(1735,5111781311526360184714160065200190),(1737,136355548946544),(1738,1080949679992872993),(1739,1089975026156241062),(1740,6789212565475876470904),(1742,623996742166805823010178007214),(1743,4612194978517702271008),(1747,9261351020068693541037),(1748,68915892990001016466546833),(1749,1117019163908300858),(1750,136355684073591),(1753,8929151952371149709393),(1754,138554707394746),(1755,599232496971667882780742369342),(1756,1135009369000632363),(1758,614091407983714103151324545086),(1759,1089997567486255182),(1760,8855000158666092044320),(1761,4501487472134567878682),(1762,69517957543828079224799279),(1764,76473745663680668939780263),(1768,8560329705974532784294),(1769,8855504605810728960144),(1771,136905640911029),(1773,623994926674683664665053741118),(1776,623997044361407791257596919988),(1777,8929093428670436376745),(1781,1089933788496764957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19045ca88750fc5 0x7240eb89cf9902 0x34b420e83291763 0x33c460e4329826e) (w 0x18225dec23b01be 0x2a6c5e1c67b0712 0x1a2a253c4a7178b 0x2f4637d897117fa)) (q (w 0x129e4f984a70c42 0x221c3f78205174a 0x2c4c5ce84070626 0x347c20e82a1177a) (w 0x96c09581370652 0xaca3f7c1a904ae 0x27ce68f82b38542 0x96466f890508ba))) (q (q (w 0x2c4427b8436920b 0x2e9468f82a113e6 0x1fbc0e481d7120a 0x10de09b8329083a) (w 0x294c0248131054d 0x21b2153c45d110e 0x241412882a7086e 0xca468f87ef03ae)) (q (w 0x4de1508137083a 0x86c10b818d1439 0x29745d88257040a 0x5fc4e7418d8f32) (w 0x95c12c81c903ae 0x1f8a153c1370f32 0x32045ca893b1612 0xca612d812b0f32)))) (q (q (q (w 0x10de3de8bc50fc1 0x13de3108bd10e71 0x10de27b8205086d 0x1b1445d888b0c1d) (w 0x1b5436b87bd8cee 0x347c150843708d2 0x1ba450f86d8886f 0x101c18884370dd6)) (q (w 0x8141948b13173a 0x6a409b818d054e 0xc444b386d28653 0x2c4c21bcb9d080e) (w 0xca434487b9001e 0x1e64150825b0256 0x6a409b818d1a3e 0x209c2534329854e))) (q (q (w 0x81468f82a113e6 0x203c3de86d4894f 0x11e45ce84070622 0xc4443082528f7b) (w 0x1ef44138c930f1e 0x2d94253845508d2 0x209c21b4253840a 0x94c34487b9001e)) (q (w 0x1e6415081d704a2 0x6a409b818d1a3e 0x101a09bc329054e 0x6361e484990552) (w 0x6a61c88d3b0789 0x2e52129c1db13e5 0x32ea153c219042e 0x29f409582171aea))))) (q (q (q (q (w 0x1c14275851108ba 0x28436d87070e16 0x4dc57d81dd04b6 0x77442f89228653) (w 0x40c1d144378256 0x36a43d844a781aa 0xc448047bd8476 0x18ac018cc8d17ca)) (q (w 0x141c1b6885f0cea 0xc43c947e183ba 0x141c1b6885f0d5a 0x1f840078a5b03ba) (w 0x141421083291a3e 0x1ef40d7899d0376 0x217c09584370886 0x77412d84a715f6))) (q (q (w 0x243a018c137026a 0x1af42d68be50fca 0x1f8443180308fc3 0x1414283842106da) (w 0x1ef40d781bb133a 0x217c09a83290886 0x129c57d84370256 0xc609b81dd04b6)) (q (w 0x6bc0dd80bf0a09 0x106c0d140bf83ba 0x129c01880bf0746 0x77457d825b086e) (w 0x378a018c135026e 0x4de12b821d11ee 0xd6463182870de5 0x21e409b80308653)))) (q (q (q (w 0x23dc12b821d045e 0xaca09bc2a10062 0x1e0c34542b397fe 0x70c65843a3801e) (w 0x1a1c60983a30d06 0x724150800f0cf2 0xf5c47b81db1382 0x4d412c84db0aee)) (q (w 0xf144548d408747 0x5f41d1857489b7 0x27045ff82a10566 0x23dc09b81db04b2) (w 0x34c449842b38062 0xacc10e822f0f72 0x4d409b81db10c6 0x4de150803111ee))) (q (q (w 0xcbc65f8a3b1261 0xdfc1cb893b143a 0x28465d825909b6 0x23dc3cc88290f72) (w 0x325c03f893a8567 0x2ffc64583a38222 0x8741188931143a 0x1e643f182b3040a)) (q (w 0xc447b81371052 0x96c10e89ac826f 0x4dc0ee885f15f6 0x3242018c03111ee) (w 0x6842948353024a 0x1c2c67c867c826f 0x1d449842b38faa 0x1d60eb864f14a6)))))) (q (q (q (q (q (w 0x32c4a882b504d5 0x223429782150182 0xcec0d48bc30c12 0x19d4339867f0f86) (w 0x30633d843f0c52 0x32e1e483b3080d 0x2db433b84710182 0x1a2c2b389150cf6)) (q (w 0x105400786830d0a 0x1a2c3c284f9082e 0x171c33c8c130d0e 0x306007868d001e) (w 0x24a210ac3030759 0x48c0be812d0182 0x4dc159807501b6 0x18ec12c82570392))) (q (q (w 0x32a03ac0a10062 0x6a46c440c1922a 0x20ac23880c10f86 0x32b2065c76f0d5a) (w 0x1b8c065826b95ea 0x6a467540cb8fd2 0x1afc23880c10f86 0x32c273872b04d6)) (q (w 0x4b43b787e91056 0xacc03a8b4b02fa 0x5640eb863b0142 0xc412b8259026e) (w 0x131a03ac13510c6 0x1e740eb817f1696 0x1d452f825704b2 0x1d601881350c76)))) (q (q (q (w 0x19f2065cd9d0989 0x10c2135c7030b72 0x1a34342888d06fe 0x35411d8a9b040a) (w 0x654135879d0256 0x94406580f7134e 0x1d410281350062 0x16e439342b38142)) (q (w 0x65415982b58d0e 0x32c10280f7134e 0x4d4018807504a2 0x1a345e1888c8567) (w 0x24c434282290677 0x944065812b040a 0x2a6c09a803100ea 0x94406582b30f3a))) (q (q (w 0xace0188075026a 0xacc3438d0507ed 0x32c3ce8159040a 0x4d4018807504a2) (w 0x16d450b8b608567 0x1dbc20e80f7134e 0x2d2c1148d888767 0x4ac15983b307ef)) (q (w 0xc403a82510196 0x10410a40cb826a 0x14a410c8c90842b 0x81419d42b38342) (w 0x8b434286870677 0xacc47d81db1262 0xc403a80cb04b6 0x96c159879d1536))))) (q (q (q (q (w 0xece01880750196 0xecc5a5822d1b11 0x96c15981db11f6 0x218c01880750196) (w 0x83c33b40cb826a 0x19ec20382f90622 0x171c0cf899d12e6 0x96c09581891262)) (q (w 0x1a14050867d00ea 0xc4065879914be 0x24241e2420f826a 0x215c1ec8577155e) (w 0x11ac46084f48767 0x4cc0c685a70766 0x75c12889311826 0x1a0433a820f0392))) (q (q (w 0x19e43f4867d0d16 0x1e6452f80750142 0x63609a80310196 0x4ac1fb800f1251) (w 0x1e6452f807504b6 0x63409a80310196 0x9460618b8a841f 0x17ea1d9c0df0006)) (q (w 0x24a21fbc6e306c6 0x32c09a879914be 0x6360c6800f0062 0x6345a588271b11) (w 0x1e6452f820f03ae 0x63609a80310196 0x4ac2e180bb1915 0x278459088db105e)))) (q (q (q (w 0x25cc3c78311078e 0x326c60286b90e1e 0x63422a846310ce 0x28403a80cb0f32) (w 0x23cc31789a480eb 0x1ebc48a8aaf04fe 0x63629286750197 0x6342dc86b90195)) (q (w 0x149409a83d908ee 0x19ea065c21d040a 0x19dc0208685153e 0x171c33b83030b8e) (w 0x285c15a841d08aa 0x81410e826b0196 0x3dc4d381950142 0x35c0ed825704b6))) (q (q (w 0xc403a8525131e 0x1db40f486f48197 0x65411880cb0b72 0x87412d80f7134e) (w 0x1d40ed8257040a 0x9640928cbe8197 0x63647b821d06a6 0x19e434588750bd1)) (q (w 0x96424684bf0392 0xc429280cb031a 0x25520f4c07504ae 0x263c065818d08aa) (w 0x7a400780750062 0x285c0be8b6083d3 0x9640f4876f1696 0x32c0c688f70a4a))))))) (q (q (q (q (q (q (w 0x28720f4c03100ea 0x2a2c4988c8b0746 0x7a4102822f0462 0x1d447b80cb031a) (w 0x1fc37940cb8062 0x14945b341e98c32 0x1e645e38c6d041f 0x263c47b80cb1052)) (q (w 0xc601880750a4a 0x1c1c3828a4d0e01 0xefc4ae40758e16 0x3202065cbc1177e) (w 0x32a04ac641012a 0x11cc65840cb9172 0x11644bb426b81de 0x19e41af867c856b))) (q (q (w 0xd7c69486e48747 0xc8668f8db70642 0x1bb433e8a0f0c29 0xc86190870b0e0e) (w 0x1d0438f84650da1 0x10562608c46877f 0x19bc32d86650bce 0x105e33586690cda)) (q (w 0x1a2434384150d05 0x2a6c2f486790d1a 0x293220ac1990532 0x1a2434386831826) (w 0x130600786790d1a 0x182220ac2a10829 0x1a1c33e85c7088a 0x351a222c00f0d1a)))) (q (q (q (w 0x116468f868b001e 0x294a263c7310e46 0x322c320864f14ae 0xa6410282170432) (w 0x85c10c8a3689b7 0x212c56b452f9942 0x19f22dac0ef08e6 0x1c822f3c00f0efe)) (q (w 0x1c92314c72908be 0x2a317c72d08be 0x215a174c66b05d2 0x1194363463b97ae) (w 0x25465d46738e02 0x75c5cc81991b1e 0x5ac0b882570392 0x363a33cc17109b6))) (q (q (w 0x32ec5ca8199012a 0x96c10c81c903b6 0x16a433c88fb04b2 0x2f8c52c8cb0812b) (w 0x11cc425857907ae 0x16a404a867981de 0x116452940958062 0x9140eb8af113e6)) (q (w 0xc8233fc16b02e2 0x131c222807519b2 0x6aa03acc2702ee 0x9ac1f087c10fb6) (w 0x1d4190c16b02e2 0x11160cc857480eb 0x131e2f38d1f0542 0x131c077847302a1))))) (q (q (q (q (w 0x96c11d81c9024e 0x1d603a88fb04b2 0x2e5432089c71435 0x19fc12b822914a6) (w 0x5ac0b88075184e 0x1c3454944c78642 0x9ac2f3c45508b2 0x76c31f825314a6)) (q (w 0x23ec12c825b045a 0x16a404a8075098e 0xc420b40758062 0x1f8c1b18784812b) (w 0x2bc43ee8c8114a6 0x95c0e481d71732 0x136c0b58171048a 0x256018809502e2))) (q (q (w 0x16c479837f1445 0x19ac334866d0cde 0x245404a86790cce 0x136a02dc0750062) (w 0x16c12c825b03b6 0x3284190841480b7 0x1ba203ac05b0062 0x16c03a873509ee)) (q (w 0x2e543208c4680eb 0x343c50d8c8114a6 0x19fc12b80750452 0x3284190816b02e2) (w 0x22b203ac03100b6 0x15d422a83bf00a6 0x8ec2608d1f0542 0x94c2f38a52812b)))) (q (q (q (w 0x74345425383b6 0x25400ec7310e46 0x347c1508253045a 0x23ec018805b1942) (w 0x25603a825b04b2 0x76c04a83d704d5 0x16c650807504b6 0x14bc2cf405b8062)) (q (w 0x11bc47d8cca80eb 0x1d63cc807502f2 0x32840998127150d 0x36c0bf8a5d04b2) (w 0x16e018805b00ea 0x25612b813704b1 0x25604a82b3047d 0xfc427081411539))) (q (q (w 0x68429480950c0a 0xcec12b409592b6 0x5c456e41378d0a 0x1e140e4825b026e) (w 0x1ff4343868d0d16 0x254650800f0d06 0x24c209bc03100b6 0x9640a881db024e)) (q (w 0x3bc2398ad711f6 0x3c33a81370642 0xc402d80951942 0x5063ce8366826f) (w 0x4de09b805b012a 0x23d211fc96b0e49 0x3bc2398259187a 0x66409b42538642)))))) (q (q (q (q (q (w 0xc404a8ca104a6 0x10ac4ce409580b6 0x68429483f108de 0x18ea09bc3d912b6) (w 0x5e4401889b1836 0x2c2c42b42b388de 0xacc0eb81db1526 0xace23781791946)) (q (w 0x2de431d80fd1a99 0x209c15940fd88de 0x1a0a07ec17901fa 0x186a159c68508be) (w 0x1bd2190c61908be 0x328219dc6f308be 0x254018813701fa 0x212c65940fd80b6))) (q (q (w 0x32840bc80ef16ea 0xc407e846b12b6 0x1a0a02dc05b012a 0x139454d40959536) (w 0x4de4e485c681fb 0x171a1b3c14305e5 0x10562f4867d1376 0x952104c0d50411)) (q (w 0x2512116c22d02d6 0x15dc330441783b6 0x19f45ac87028857 0x76c0b88ad68983) (w 0x136e6e2800a898f 0x2c4a27bcdc51941 0x564592459f83ae 0x18ee23086cc8bcf)))) (q (q (q (w 0x270231fc1db0411 0x16c10e8259175e 0x47c069818c8c83 0x6841a981ff004a) (w 0x16c293821d0c82 0x110447b8cbe8cc3 0x63410e82ad0a4e 0x16c10e8661055a)) (q (w 0x11bc5958c888cc3 0x32fa156c2ad02f2 0x97c0a68115134e 0x256c0d0835307b2) (w 0x20cc33082ad0c82 0x328212fc05b043a 0xab612f80318062 0x542320c1950b71))) (q (q (w 0x1474383466197d6 0xe8c34546798cfa 0x19fe4eb867c8747 0x2f9c40880fd1729) (w 0x23dc3e88c2b1262 0x1d0603f83aa81fb 0xab40cc825f01f9 0x30ac52940fd80b6)) (q (w 0x18fc549477f8fa2 0x2cac6518c83131e 0x3f4156817908de 0x32b207ec05b04be) (w 0x76c0c6425f8082 0x87412c82571382 0x16c018818d91ee 0xf5c31f826a855b))))) (q (q (q (q (w 0xab4239898f0fda 0xc2156c05b01fa 0xab402d846b0fda 0x20a4549403181fa) (w 0xf8c01881791906 0x28444c7809b03ea 0x16c07e82ad08d6 0x1a2c20a86868063)) (q (w 0x1a0c52686888137 0x30f207ec68d0d0e 0x74c57641f581d2 0x18b42d785e5055b) (w 0x18b40e985e4882b 0x1a7c4b085c88f07 0x74c5d547858482 0x1d8c1d787850ca6))) (q (q (w 0x1a944c2860a8f0b 0x90442382e88f7b 0xebc3c28cf10f7a 0x29402185c885d3) (w 0x21c17480b5016e 0x1a82174c8a50ec6 0x7e23dec6a5149a 0xebc61382e90e92)) (q (w 0x2d42e442e98062 0x1a6c3de869e8fbb 0x1d243b58dda8f7b 0xba63b7803105d2) (w 0x2f6a3f0c22303f5 0x32c3c187ef809a 0xba41d78c270062 0x200e04188588197)))) (q (q (q (w 0x32c0238567014a 0x2e45dc40cb85d2 0x2dc2f2480f96fe 0x2940438b851057) (w 0x6640fc480f901e 0xba4018880f0196 0x182467883a68197 0x15c4346809b130a)) (q (w 0x32c1d78c27001e 0x1bdc10684128137 0x36f415a873312ba 0x309c04d80fd0f7a) (w 0x32c68f8031075e 0x19c405b85e88137 0x36f422c85f881fb 0x3f400787bd016e))) (q (q (w 0x32c68f809b1a66 0x26e1d78c270062 0x4641ec8aa50479 0x21c678863703fe) (w 0x1e1445281a10a52 0x26c1d78c270062 0x2a740a689568197 0x18145d183f109c2)) (q (w 0x5362948cd30342 0x14a41ec8aa509c1 0xad604381f98342 0x534065800b082a) (w 0x32e04d803112b6 0x1a0c2f481d30c99 0xc400786710d0e 0x5343ce8444829b)))))))) (q (q (q (q (q (q (q (w 0x18b2065c76f0196 0xad40a6c5e5016e 0x3c0cc8140856b 0x32c04d82b501fa) (w 0x25ac34d409b8062 0x1a5416586928197 0x50601880fd8d42 0xc40a0835f0d25)) (q (w 0x15b44b487628283 0x904332840f0062 0x50412088650282 0xf646844141875e) (w 0x504174c1a1056b 0x26ba0a0c09b0a4e 0xe9e2938201044a 0x17943c1864d0b49))) (q (q (w 0xebc61343f18fde 0xc41f881408827 0x17a40e983fa8283 0x3c0a08671001e) (w 0x1fbc2d741418062 0x1a1c120866907e3 0x3c0a083fb8d3e 0xba407e41418062)) (q (w 0x29ec34e40fd8a4e 0x17ac1b580fc882b 0xe9c08c89ae81fb 0x26c01880fc874f) (w 0x25840e985be81fb 0xb2c2f9444595da 0xba2270c5f10bfe 0x74c270464d8a4e)))) (q (q (q (w 0x2c04d864d15da 0x17e2270c0fd0282 0x309c27045f9855a 0x89c67444e1875e) (w 0x2c405b85e30bda 0x3f404d852709c2 0x13860d08d0881fb 0x1e0e04380830b61)) (q (w 0x19343978b090ded 0x3f404d85fd0dca 0x3f604385ae8137 0x25ac290c5210d39) (w 0x1d2434d87858ce2 0x74c69c896a8f7b 0x29c430c480f95da 0x33c440788478de6))) (q (q (w 0xc461387bd088a 0x5040058749075e 0x203c00544458136 0x17e600585f9101f) (w 0x2e405b890f0b7d 0x17aa436c7bd10b3 0x21d648787dd8fba 0x504018886d0889)) (q (w 0xc43c244458136 0x1d240a080310d36 0x148c3d247858136 0x2ed41dc486d8c56) (w 0x222e1af800890f3 0x26c3a4880f0b49 0x20ac0a08785088a 0x17aa222c4450f0a))))) (q (q (q (q (w 0x1e16040860b0156 0x1d2401885f90f79 0x16922fcc09b0282 0x2042f1480f92d6) (w 0x226e05b80b11057 0x50404d87bd0bf2 0x169245cc4450062 0x1d4e0a088b90ea6)) (q (w 0x2dc3a9882b10d9 0x11143de85f90162 0x111604d81410062 0x5043a4893f12d5) (w 0x111438f809b0d0e 0x1484338409b8b36 0x2fe42728846888b 0x20444580310196))) (q (q (w 0x26c0a08031010e 0x32c043876c8197 0x203a04dc09b0332 0x32e0cc809b0282) (w 0x1e9428d84e10b59 0x32c43680c90a1e 0x226c3c2409b8136 0x9043a840cb829a)) (q (w 0x19b401886a30e62 0x1fbc04d87230ede 0x26c00e809b0b76 0x19340fc401d8ede) (w 0x7404d8ce68283 0x26e04385ba803b 0x1a4c1af8c630d25 0x2b0a0fcc6a10d2a)))) (q (q (q (w 0x13c3b34521875e 0xbe43078c6508da 0x187c1af8c75159e 0x17e61c386190c22) (w 0x1b6437c824107e5 0x14842fc865d0dea 0x1962290c59b0282 0xebc120886512fa)) (q (w 0x27e1a8809e8bf3 0x5040fc89c30a41 0x136a1a8c01d0062 0x124226dc76f0bf2) (w 0x9ec1f183e5064a 0x22bc0b7800304ee 0x46c026885316ee 0x33c41a884db08de))) (q (q (w 0xc40a081f90a42 0x1b4a0fcc3af003a 0xa45794351850e 0x14860228a6289b7) (w 0xc1a2fcc6470f51 0x16f2183c1f90826 0x256a209c5a508be 0x80c093811f08de)) (q (w 0xc1c29481a103fe 0x1bca0fcc1f9003a 0xd44390430792d6 0xcb21a8cc6306b2) (w 0xd5c324828b052e 0x318c3908c6306b2 0xee463a838307b6 0xc4004835f002e)))))) (q (q (q (q (q (w 0x2c3200bc1f91b5a 0x25465080090ed6 0xc43b78ca11936 0xa2e426827e812b) (w 0xa5e1c2820d09e1 0x292a04ac1f90129 0xe1443983af0746 0x11bc4c782b30d1a)) (q (w 0x191c317823e8707 0xe0c004800f06be 0x8fe237898f0062 0x139434d82970e49) (w 0x11bc4c7823f1b56 0x7e400e8031012a 0x5d40fa4017802e 0x8fe007862a83eb))) (q (q (w 0x9cc13d82c911a5 0x36f214bca1505de 0x104c0fc8017047e 0xc2c1454383802e) (w 0x5c2fc43a384f2 0x742378383131e 0xc4004835f012a 0x3c183401783f2)) (q (w 0x54204ac33b0cf6 0xc1e237817501d2 0x5e0fc80170129 0x5c41c81410ed9) (w 0x1a6c481869c802f 0xe0e0638a9483f3 0x1a421edc1b115f1 0x18ec38e462f971a)))) (q (q (q (w 0x1a941c5860a8c77 0x20e440180168717 0xebc00788788c9b 0x36b43268bff0aea) (w 0xcec53883208ea7 0x100601884010ea6 0xd542368281052d 0xef4197863305f2)) (q (w 0x16b42d28793159e 0x5c20080810f4a 0x1b3a200c01d1b5a 0x18ee31d845f08ca) (w 0x1934018888b0801 0x9c00f85908803 0x14a468389408c9b 0xf6420087538342))) (q (q (w 0x1dac3b684f68ecf 0x14843268c8489ef 0x263c23785f9004a 0x241af84f708de) (w 0x74018876f012a 0x1d9c3b68401002e 0x2e405b85be802f 0x53442c8874812b)) (q (w 0x32c00b8031029b 0x36f200bc0170062 0xc4351824119ce 0x5c391866d08ce) (w 0x1b541d284108197 0x1ce44c7846d113a 0x32c0a0868b13f6 0x53400e85df02be))))) (q (q (q (q (w 0x5c351866d0482 0x5c2dd890f0062 0x263c32387388197 0x1ba461382cb0e6a) (w 0x741d780cb08de 0x5c37d8031029a 0x50623682968197 0x2920a6c03918e1)) (q (w 0x1f3c00142cb8c9a 0x99417744019456 0x444514446784c6 0x3340f28c1c89ef) (w 0x15dc16541e581a2 0x15ac5ed80088a43 0x13c2908001009e 0x148648b80010f26))) (q (q (w 0x15ae1f183e50921 0x79413682630ead 0x3021e8c0c907a2 0x1d9e3b9852108e2) (w 0xdbc466891905e5 0x11c41e483c70ece 0x245c3b985210f8e 0x1e1602589448ecf)) (q (w 0x231460a81c31aad 0x21c41b8009082e 0x11c402780a5004a 0x14843568b5d0626) (w 0x245c3b387730622 0x43c980010f8e 0x8444f681d48f7b 0x29404389270012)))) (q (q (q (w 0xdfc2b2855d009e 0x1ed43d3834d0782 0x9fc3de83910c22 0xc243e3830d0d5a) (w 0x43b98767122e 0x265a0eac0010f26 0x10c460e8d0f0b3e 0x24ac58e8611144e)) (q (w 0xf145ae834b04a6 0x1b8c49387a70f86 0xc4400487c70db2 0x15dc2948525122e) (w 0x1ab40ea87670ee6 0x245a218c5210002 0x24aa2aec521142e 0x18444f68b1d04a6))) (q (q (w 0x1e9c3e18391069a 0x1f1c36c86e3124e 0xf0448b83110012 0x157429485250862) (w 0x1d9c0ea80010d5a 0x58a000c7730a42 0x2b42df41638082 0x75601c8cac815b)) (q (w 0x94e05480b30b81 0x178a1c8c04f0b75 0x2cc2fe40ad815a 0x33465844318bb6) (w 0x106c55840cd8186 0x1a1c523868c8a43 0x12e22aec6090d0a 0x9fa1a6c343069a))))))) (q (q (q (q (q (q (w 0x2b22b2c7130d76 0x2a430440ad84a6 0x42ba42538bd2 0x160c2bd87328aeb) (w 0x1d9e16382bc8b7f 0x1dce23e845b0e4d 0x1a343048b6f0d0d 0x10423d3c67b0d0a)) (q (w 0x346435244118222 0x1a7c30586950d3a 0x15ec2be87308f7b 0x1f3e00089128f8f) (w 0x1b1c34880b90b99 0x17cc05486129007 0x211e00089d0901f 0x213634e80b70bf5))) (q (q (w 0xc21dcc0010771 0x1e6c53748538002 0x219608881a690b3 0x2e1a439cac90bb1) (w 0x133c4da48758002 0x17d405985d290f3 0x2dc31e4095812a 0x440f80309117)) (q (w 0x1a44230869c8063 0x1bd423086c49137 0x1a44232869a913b 0x22ee2138abe9173) (w 0x11f623e87730d9d 0x2a6a18fc31f0791 0x35b439347738002 0x13240c848c18002)))) (q (q (q (w 0x15f42c0869e8323 0x78c4748be091a7 0x16fe2df873891d3 0x1c121ddc0010775) (w 0x104003426184c2 0xde6000837891eb 0x241634885870da9 0x245e37d85870d29)) (q (w 0x205e40b8c9f0d3d 0x1c0a48cc7410c29 0x1b1a491c6c708c2 0x246638186ed1232) (w 0x249e2c4858d0d3d 0x1f7604a87dd0d2d 0x24a636a85830da1 0x24ae39585830e4d))) (q (q (w 0x24fe37d85830ded 0x254665d85851729 0x1a92460c07f1181 0x1ce640387390b0e) (w 0x29aa2aec55d0ce1 0x266424c48078482 0x1f1c2df495597ea 0xadc02082e68b7f)) (q (w 0x4348869d0b92 0x1bf42c086948f8f 0xdde000837692af 0x13ca4aeccf10bc9) (w 0x1a92075c47301d6 0x312279c8d30e9a 0x9f41ce474d8236 0x16cc385439d84f6))))) (q (q (q (q (w 0x147c2f945b399fe 0x3fc46f48d38bf6 0x25a63e08cfa92cf 0x244e000851f1225) (w 0x25de39f802506a5 0x25f636b84610e59 0xef21aac00106a9 0x41bd43bd8002)) (q (w 0xd66000835886f7 0xd5a1adc00106b5 0x41be43578002 0xb8e00082e286fb) (w 0xb9a172c00105c9 0x441f42e78002 0x261600089ee907f 0x29a24b0c00112c1))) (q (q (w 0x444849978002 0x26660008a449123 0x28ea005c0010015 0x44f449a78002) (w 0x26be0008aa0935b 0x32824ddc00114a1 0x467149c18002 0xfce00083f2938f)) (q (w 0x25aa4a5c0011295 0x4050496b8002 0x1d4600087508143 0xca2405c0011015) (w 0x403a43298002 0x14be000852e80eb 0x5a02dc00100b5 0x41a840178002)))) (q (q (q (w 0x76000801c86a3 0xcb2000c0010195 0xb9c17d803b007e 0xee14382b70efa) (w 0x15fc3978c1f0e6d 0xb24520403f8b12 0x32e1888495052a 0xb4c17dc9e70529)) (q (w 0x1e3c1c08330865b 0xc4423686bd0e2e 0x22f21c0c311078e 0x1bc21288e50caa) (w 0x11b4188838106de 0x135c07f87b88703 0x109409785030a16 0x1c5c1b783df00de))) (q (q (w 0x1c5c35e83ca939f 0xd461a886f88797 0xd74198844713ce 0x15644e786e70796) (w 0xf2e1c086bd0e2e 0x95c2bc82170a55 0x5fc24887b90a02 0xcc459082d3030a)) (q (w 0x1af438b83c9078e 0xf2c39b85810d42 0x1040a9800a8797 0x1ee409382e30072) (w 0x155437c81b3056e 0x24f4283898b091e 0x1ed426a87290a06 0xe04369855f0ab6)))))) (q (q (q (q (q (w 0xc8c2ee831d05f2 0x1af438b85a706da 0x329c35043818796 0x273e1c087370b02) (w 0x13621eac42707a9 0x5fc4e744d983c2 0xdb41ea84d90f72 0x1af438b83cb0b4e)) (q (w 0xe0439b85810d42 0x95c55e85048703 0x5fc1e387b903c2 0x2b946538487090a) (w 0x191450243cb8702 0x160439b8485889e 0x1af41c083cb0d42 0x9a41f743818e2e))) (q (q (w 0x132c223827f0797 0xfbe29287cb136e 0x13662598bc70af1 0x191637585810d25) (w 0x279c3ae844b18f5 0xf842d3833107b2 0x160434d49cf8796 0x15641aa49d18e4a)) (q (w 0x273e4e789a493af 0x27a60ee817f04b5 0x35dc4f7c19f1b31 0x774282842713d2) (w 0x14824f4c3d909de 0x13d418887c101be 0x1d7420f81e1078e 0xdbc1f789e90836)))) (q (q (q (w 0x148220fc9cf0aee 0xdd62bb837504c6 0x13d613483e10b4d 0x273e38d85810d31) (w 0x27a636085810d1d 0xd624f9c389108d 0x67c6bb4a058502 0x273c4f489f0941f)) (q (w 0x107e1b783ef083e 0x124422589930c9d 0x1b042d38331174e 0x260c12f86908897) (w 0x61c12e88190b92 0x19c45b985a702ea 0x2de40ac89e90d3a 0x61406f89f084bf))) (q (q (w 0xcc212fcb7904be 0x369c4f485a710aa 0x3dc45848198aee 0xdd40da831108ce) (w 0x160440c8b7904be 0x14a425584a90896 0xf9c1b783ef0aee 0x107c27f84fb099e)) (q (w 0xf1c243825a836b 0xadc4f9425f93d2 0x156c6dc813a8897 0x97c4f844878abe) (w 0xf9c1b783ef0af2 0x6d60da841f09fe 0x97e4d284cf18d9 0x34fa0dac1b50789))))) (q (q (q (q (w 0x140c28584cf01fe 0xf7c0378425025e 0xa1c173406f8992 0x1b5c2c0869085cf) (w 0xe0453281b487bf 0xac414a8690836b 0x182c33889f30e82 0xfbe4f486a50d3a)) (q (w 0x1cb220fc42511b5 0x131424344ab8b02 0x16040ac855f0016 0x2bdc42784bc890f) (w 0x160424380410bc2 0xf7c2af800b139e 0x2b540c38c6c890f 0x13fc24c84870f8e))) (q (q (w 0x2c14384cf09f6 0x2f1c23783df134a 0x157c2ad857708da 0x27443228957139e) (w 0x32b434e448793ce 0x225225ec95b0ce2 0xb5425e803911fe 0x5644f388cd1306)) (q (w 0x121c24884271642 0xb4c1c0836d06de 0x273c4f483c90662 0x14a41f744bd836a) (w 0x157c25e800b01ca 0xdb4537848712ae 0x279c1b7838106fe 0x273c4f4833105a6)))) (q (q (q (w 0x1a321f7c3c9036a 0x188c294872d0e82 0xf7c1f785810af2 0xb4c4f384871306) (w 0xdbc466833114de 0xdfc1c083c906da 0x255c4e789e9036a 0xf640e0834c87df)) (q (w 0x169c26689590a0e 0x6d41c083ef0782 0x12621f7c9cf13d2 0x114e06980ff08a6) (w 0x13d43da833100dd 0xe4c4d283e1178e 0x149426583cb071e 0x2f7c4138d3e80df))) (q (q (w 0x140c26783d50992 0x6d403783ef084a 0x15dc20f44878702 0x6d4037831d090e) (w 0x27b220fc3810992 0x6d403783ef0e7a 0x1bc1f788270702 0x2f2a243c381036a)) (q (w 0x252406f834d14de 0xf5426484870f82 0x1bc1f78d15083e 0xd362bc8381036a) (w 0x242412f88271791 0xf541a68577178e 0x6d403783ef0992 0x2204636425f8702))))))))) (q (q (q (q (q (q (q (q (w 0x26941f384cf09fe 0xfbc2bc8bc7198a 0x97c1b6838100de 0x6bc6bb434d836a) (w 0x37a1eac2570f56 0x5fc1ea8a6f0452 0x13ec280825b04ae 0x331451c88db07b2)) (q (w 0xd342bb85290ad6 0xdbc1c0806f07de 0x1be0da825f0782 0xd620dac2871021) (w 0xa1c1ac42298ab2 0xd361c4891284bf 0xf5619782b718d5 0x315a20fc3850df1))) (q (q (w 0x72414644878a4e 0x16aa146c1610a0e 0x1821b2c36506d2 0xf5c4d943698086) (w 0x1c5c4728ab5117a 0x12f620d846b0d7a 0x19ac17980e116a9 0x1e24290840502b2)) (q (w 0xc5c1eb8ba704ba 0x1c5c25e833106da 0x11ac2b4856d0d7a 0xc5c5a344bd8836) (w 0x169c22489e6898b 0x26d445d84d50f72 0x12f455b84c50662 0x28bc35e87170836)))) (q (q (q (w 0x56456b800a897b 0x149c50b45ab8392 0x187c10988430e6e 0x201c2d582488e83) (w 0x30cc283424b8496 0xf5c5c545ab83b2 0x3ac1b782908f8f 0x11cc3e348199582)) (q (w 0x4ac3dc47c781de 0x77420e8afb04b6 0x22c610e843690ab 0x1d2a462c1dd118a) (w 0x201c33548ff8166 0x940548843106e 0x243c021861f010e 0x12f4397855919e2))) (q (q (w 0x210e2ff85ad145e 0x8400c8a89069d 0x1a2430f808715fe 0x8142d68c610426) (w 0x13ec2bb89b292b3 0x244416785550aa6 0x2cdc151827f0f6a 0x37445604911889e)) (q (w 0x24424c9c4231307 0x8144ac873707ae 0x1c5c12688070392 0x28bc2b685590d7a) (w 0x2cc25e872f02d2 0x5a62ff88430bba 0x13461e886f106d 0x2c23980ef1032))))) (q (q (q (q (w 0x15b4122884302d2 0x5a62d68a2f097a 0x2e7464683191201 0x6c0dd822b0633) (w 0x2314678890f10aa 0x77457d825b0fb6 0x1c5c2d681690d42 0x5a651784bd0d7a)) (q (w 0x2314052831312c9 0x96c60e87db009e 0x1af438b81dd15f6 0xa34335484388e2) (w 0x1a2441b873d0f5e 0x21c0128741076e 0x2942d6800d12ca 0x285c39786bd0e2e))) (q (q (w 0x5a442186a108e2 0x16b2146c4bd145e 0x5a60b4828d009e 0xa82146c3d70815) (w 0x2c841e4416982d2 0x141c2128ae2897b 0x1f6c57d47418a16 0x1af438b8ad71087)) (q (w 0x1c1c2ac80a10016 0x1a840ee856d02d2 0x214c3504855945e 0x16b242ac8550ab2) (w 0x2ba2121ca2f0486 0x2dc2ff486f88de 0x231642a81690e0e 0xee42ee8cf1133d)))) (q (q (q (w 0x5a4383855912c2 0x6f60de85b69223 0x30e42d688c51221 0x6f22dbc1690dce) (w 0xd3c04e809703b2 0x89c57787b8812f 0x107c04c87370372 0x25c20c898506fe)) (q (w 0x21543838081005a 0x5a43738c39145e 0x37ac4c240978542 0x231442a87070c3e) (w 0x2760b486e71872 0x4bc0c583d719a9 0xbe46d98c0b13ce 0x215412281690e0e))) (q (q (w 0xef420d846b0486 0x1c1c2ac809d012e 0x1b9c61c85ad118a 0x28bc2db872f02d2) (w 0x11ac4a940978542 0x5a62248b18813b 0x2720dcc4d51369 0x1d2a0dec9e7025e)) (q (w 0x149c50842438392 0x107e1eb8520869f 0x15d22dbc45d0ae9 0x114c12d4855812e) (w 0x305c4294453830a 0x114c2a58498918b 0x21ba229c25b020e 0x20e42ba4911809a)))))) (q (q (q (q (q (w 0x126401a887c92a7 0x29bc15582a900d6 0xc8c6b08859072e 0x8cc69e406b9286) (w 0x20404c4859872e 0x9044a5402d805a 0x252e155801490fb 0x1cd24acc45d10f9)) (q (w 0x217201fc585007e 0xcbc1ad485d850e 0x26161b1835892cb 0x2dca4cfc30305c9) (w 0x19c45bb80850fc2 0xcbc42e4085801e 0x286e239840a8fc3 0xdda50fcb2d029d))) (q (q (w 0xf344854a23865e 0xa51bc10d1453 0x28ee08d8b97115e 0x1a52174c52905d1) (w 0x1a823f0c6a10fc2 0x3c338895b1546 0x21439e8506948b 0x70c0e286a30d2e)) (q (w 0x2e2c1ae836306c2 0x1a6c5228579186a 0x1fdc01083d70fc2 0x2e14052895b009e) (w 0x17ac316800f0ce2 0x1a7c18182e2810b 0x1a5434d82b708d6 0x1fdc02187e10b92)))) (q (q (q (w 0x1a7431685710072 0x19c40428b850c6e 0x19c45c280a5001e 0x2e1431688a7001e) (w 0x264a042c00f0ce2 0xc440de473d81da 0x229e489869c8fc3 0x1a4a522c7d305e1)) (q (w 0x146c2ba4085810a 0x292e1bf83768a37 0x2472526c32f14e5 0x155c250491d856e) (w 0x2ae43f14a518ab2 0xf5c5584a578012 0x27c4163832c94b3 0xc5c1b6836f08da))) (q (q (w 0x273c39c89e90662 0x275a196c7a109e6 0xd741f78957065e 0x1e8427987390c8a) (w 0x296e567895693af 0xcb43228ca913ad 0xfbc24d89e9083e 0xcb43d0873909e6)) (q (w 0x11ac52d8724883f 0xd7427983ef083e 0xf7c3d087390c8a 0x2b9c5a6432d865a) (w 0x23c412e82bb0a02 0xaee18b846d1602 0x18bc20d846b1561 0x15641aa82810576))))) (q (q (q (q (w 0x273c4f4833106ba 0x126c1eb832d0b02 0x13cc1f78645065e 0xcb64ab87a10e72) (w 0x126c4e78ab31179 0x13cc196873907de 0xac451143558f42 0xd54212829512ae)) (q (w 0x11b445e837f156a 0x273c4f485570622 0x1ce427983ef0936 0xd56322832d0f42) (w 0x1a7220fc9a70c15 0x103465584ab8956 0xd541ef864511b6 0x273c1e18ab513a2))) (q (q (w 0xcb43d083ef0936 0x255a2c0c73909e6 0x28fc4e849d785c2 0x156c2ac840d0836) (w 0xf7c322873907de 0x12ac3d084f306aa 0xd544eb83de947f 0x275e255858105f2)) (q (w 0x275c14389b313a1 0x160418e83d7147e 0x13cc1f7849b13d2 0xf7c32287a10e72) (w 0xbe4170458186aa 0x273c55983c312ae 0xf7c143832d0936 0x11ac4e8864506aa)))) (q (q (q (w 0x13cc1f785810956 0x232196c7a10e72 0x12ac1e7832d081a 0xf7c2c0846b13a2) (w 0x13cc1f7864506aa 0x32ea196c7a10e72 0x253c1aacb730b1a 0xd521efc4490a06)) (q (w 0x162c34b43ef83b2 0x62a255c9270e0a 0x36c1aa44f382d2 0x1a3a2c0c0dd01ae) (w 0xd52322c6b30b1a 0xcb45fb8acd044a 0x1a2c2c386708e73 0x2a0c45a82968f43))) (q (q (w 0xc442b584670f6a 0x208c40b88bd08da 0x161c39a4927865a 0xcbc25d89578d42) (w 0x269c31044bb8656 0xe5c1bf841f0b0e 0x208c19688bd122e 0x2694350441f902e)) (q (w 0xf640f38009065e 0x241c31049cf922e 0x12ec0ca89cf0b0e 0x155c0f38009083e) (w 0xf6448b838f072e 0x1ed41c98a15051e 0x15ac233832d117a 0x205c23688230622))))))) (q (q (q (q (q (q (w 0x107e04d8200851f 0x107c2c38b850401 0x152c2a2828f0f42 0xcb445e89270a7e) (w 0x3112147c8171046 0xa3c26d811f0286 0x112450a829f1ad2 0x119c1c987b5124e)) (q (w 0xc4445e846d0ad6 0xa3e1968823102e 0x136c15f8367023d 0x11b40c74367824a) (w 0x162c2b2441f88ea 0xc4418684bb8f8a 0xcb41c7839306ce 0x1354281454585b2))) (q (q (w 0x1f16247889f0f43 0x9cc22382c705f5 0x160432287c506ce 0xbee19685450956) (w 0x12ac0908145023d 0x49419683c309b6 0x160432287c486cf 0x12ea2a2c32d0622)) (q (w 0x310407f850d09aa 0x64c18683090286 0xd9c2a284ab031e 0xcb4092841f05f6) (w 0x12aa0c7c28f05b2 0x49c3b842fb8976 0x155428381b3127a 0x9f426a838f1886)))) (q (q (q (w 0x12ac186830905f6 0x18521b3c2d9065a 0x107e2c687070c96 0x12ee305864b0d41) (w 0x1ce45e7879f083e 0x13540698449024e 0x3272286c37f065a 0x47608e812100a2)) (q (w 0x151624984270e71 0x47e08f8a311939 0x143408e898b0a89 0x1e8c473830f0736) (w 0x191444f81b909aa 0x63c2368ca30622 0x14361478367065a 0x192e380858d0d35))) (q (q (w 0x1f1622481270aa9 0x1f1408e8145023d 0x227c26a81b90a1a 0x11b41888ca30c8a) (w 0x63c147832d06ce 0x109415f829486cf 0x302c23384db088e 0x1436236809d092a)) (q (w 0x241e397858b0d41 0x1bda493c503051d 0x2e242c586e5065e 0x1c9c481871e939f) (w 0x7e2481c5590aae 0x12fc4e789030b16 0x2d8c40a8907124e 0xe4c2ac8557142a))))) (q (q (q (q (w 0xd9c28684ab0786 0x7e6196828f031e 0x2f6428381b30ee1 0x128425f892f0f0e) (w 0x1a7434d87b5079e 0xcb42ac85570d1e 0x13242bb84ab0786 0x141c0d98a529207)) (q (w 0x15dc497878717b2 0x1c9c38f83cf1492 0x273c481858b0aca 0xe4c1c785590aae) (w 0x240e19684ab0786 0x15dc481877b120d 0xf0c1c783d903f2 0x63c1b3850d0956))) (q (q (w 0x28520fcc32d051e 0x1324481c46716b6 0xf0c1c981f908e2 0x63c1b3850d0956) (w 0x16020c7c28f065a 0x7e6236856b0622 0xd9e381858d0d39 0x1a5c3508a4d0c15)) (q (w 0x1f7c6e1800a8a1b 0x14342c6861500fe 0x141c0d983551266 0x109c3cf89bd0a4a) (w 0x157c2ab84930a8a 0x1e8c473846d031e 0xc2c13f84d5167a 0x7e4187832d0c8a)))) (q (q (q (w 0x8141888367051e 0xc2c13f84d51316 0xa3c32281f9061e 0x107a0c7c311065a) (w 0x15543cf837f0736 0x11b44c58545179e 0xc2c13f84d5167a 0x7e4187832d0c8a)) (q (w 0xdfc1cd84bb0622 0x15145e785550f3e 0x11b459e818f1316 0x9fc26a87a311ce) (w 0x19140fc830f0616 0x63e196828f0622 0xc3e21380ff1815 0x302c22384251485))) (q (q (w 0x11b42338495013a 0x5a40d98354883f 0x303c2aa44bb865a 0x106c24584fd0a9e) (w 0x107c2368467084a 0x14341ef84908a1b 0xc3c196846d0976 0x19521efc28f031e)) (q (w 0x22f43da8071084a 0x11b423381f907be 0xf7e196828f031e 0xd52245c48b0a15) (w 0xcb42a988ab02d2 0xd540b781a28a8b 0x1514293850709ae 0x273415f82c70786)))))) (q (q (q (q (q (w 0x279c2488295084e 0xf7c3f5848b00e2 0x11b40c78467083e 0x12aa038c28f065a) (w 0x1eba0c7c0710792 0xbec13e832d04e2 0xb640c7830d0612 0x1a82038c0710956)) (q (w 0x12aa0c7c7070b1a 0x1a72138c81706de 0x2dca147c72b0b0e 0x12ea1efcb950b0e) (w 0x122e411846d061e 0x249e038874704e1 0x24be2dd85870c59 0x11b42338a110529))) (q (q (w 0x262e4118311124e 0x1cd24e8cc650d41 0xd744e8858718ca 0x23c4140891700e2) (w 0x149429380091046 0x9fa4c5c32d1316 0xdb42338295098a 0x3562262c46d0622)) (q (w 0x122c43b8d13028e 0x9fc1a483470eba 0x106c4f381bd088e 0x11b414a82f3083e) (w 0x7e44c584c50c8a 0x27461968071124e 0x12dc20c81af1a7d 0xf5c07c8d130a4a)))) (q (q (q (w 0x1d7420d84030812 0x275e591800a81f3 0x63a4f4ca8d0659 0x3e414089e918ca) (w 0x1e8c473846d06ba 0xd041a4832d0e86 0x1c432281f9113e 0x14043ef81a281f3)) (q (w 0x155439c812b0926 0x36406984490f8a 0x1c41a4846d065a 0x4743ef899c8f8b) (w 0xd542aa8739035e 0x14142138489091e 0xfba39cc46d065a 0x1d0c3e2873903be))) (q (q (w 0x3e4322889f0692 0x249c0fc84c513a2 0xfbe4c5832d00e2 0xfbc259c5250965) (w 0xd241a080f907b2 0x131432289d1113e 0x1c419681f91316 0xc2417d43ef924e)) (q (w 0xc2625582d905f7 0x162c34c868f04fd 0x9bc22744c58aca 0xc24262826f84f6) (w 0xfbc40b84ab06da 0xc264938071065a 0xcbc1f7c3cf14a1 0x1bdc38f87270e73))))) (q (q (q (q (w 0x1a723e2c58b0dca 0x1a4c34a869b0e72 0xb1c2a684bf0f8a 0x1dec26289070592) (w 0x205c25583d906da 0x1c4196857708da 0x19c239cc309124e 0x12fc2a685271652)) (q (w 0x241c19783cf0942 0x12ac19882c9136e 0xcb42ad85590aae 0x1a5434982650562) (w 0x1c41848699119a 0x13cc2aa47c5924e 0x107c24884fb084e 0x1c4196830b088e))) (q (q (w 0xafc01182ca883f 0x1a6c39c87c5083e 0x1c41848699119a 0x2902279c135124e) (w 0x205c1d1c3a30622 0xcb427987c59046 0x1ce41848265124e 0x2c1c58044f38d32)) (q (w 0x99425583b71317 0x13cc00580710612 0x27462af86990d3a 0x13cc005898b00e1) (w 0xa4f4c55f0d3a 0x22bc51a8911156e 0xc2c17582bf0052 0x1ce419689d113d2)))) (q (q (q (w 0x1a74279800b0612 0x1a643e2855f0d32 0xc241328927065a 0x1c641d142eb8e72) (w 0x249c1968823102e 0x161c39c830904ca 0x14045db43a385d6 0x1ce44e6841f0922)) (q (w 0xcc41648927119a 0xc2413283a300e2 0x12fc5ab8d0489e7 0x1c9c00584a10876) (w 0x241c1e7898b065e 0x1b9437b871f0e4e 0xcc416489b709e6 0x156c2ac8557119a))) (q (q (w 0xac4493832d0abe 0xbac2c5830904ca 0x1ce42b783a300e2 0xbea164c2eb0b16) (w 0xdb416482eb8622 0xe8c493807105b2 0x12cc631818e8593 0xcb43ac83490682)) (q (w 0xc243d188e706ba 0xb242c083d900e2 0xafc4c5841e85f7 0x160446682fb139a) (w 0x1ce41d182c90956 0xb26184892700e2 0x111c15f80231605 0x208c25580f913ce)))))))) (q (q (q (q (q (q (w 0x8e1648309065a 0xdb440b831113c1 0x1bda07cc02300e2 0x8a17dc6950b16) (w 0xb641754341878e 0xbae07c8023124e 0x23341c9856b0989 0x3e41758341065a)) (q (w 0xc2416484710046 0x1b92011c071124e 0x284a038c6930b16 0x155c14940f9916a) (w 0x63c1e7843d0ab6 0xd9c1ed83d9100a 0x1544245875d0c96 0x15142248355129e))) (q (q (w 0x12ac357832d08da 0x141c1e388230046 0xd544a785510916 0x11b435785450892) (w 0x8c1e388230956 0xc4c2554293865a 0x12aa164c023062a 0x203434942eb937a)) (q (w 0x1314138831e8613 0xbac1c78393137a 0xb24011832d0526 0x131413d844e8527) (w 0x119c196827106da 0x205c16482930aee 0xa7c50a42eb8956 0x14ec1c987b50a06)))) (q (q (q (w 0x12ac17583c30992 0x15dc233832d102e 0xd52175c2c90526 0x60467e88231576) (w 0x14ec24a84910206 0x15dc19680230a7e 0xd0617582c90526 0x253c283848b0aa9)) (q (w 0xcb424a818106aa 0x208c35782930aee 0x8c16483410786 0x143428343a385d6) (w 0xe8c2a085390a06 0xcb41a083c31046 0xd0617582c90526 0x28541408c6511cd))) (q (q (w 0xd741648577088e 0x14940c787a30682 0xe8e175832d0526 0xbca1edcb071429) (w 0x10ec15882d700ba 0x2c1e7811107b6 0x12544f3817b0c96 0x1e7c1b3818f0746)) (q (w 0x157c2ad85571046 0xcb429285270046 0xbac16482930aee 0xbac0118d610682) (w 0x2c01c877680bb 0x5ec179879f06ce 0x2c8446687b502b2 0x7e41a0874700ba))))) (q (q (q (q (w 0x15dc293846705d6 0x156c01182c90526 0x1b1a011c32d0abe 0x17601186910b1a) (w 0x1741ae8acf11cd 0x132c29286ee83f3 0xcb43d181f9031e 0x7e632583d91046)) (q (w 0x2b3c0c784cb0ddd 0x208c1ae832d0f46 0xf5a149c8e700ba 0x7e420d8ab1151a) (w 0x12ac4118023065a 0x77c1aa41f98c8a 0x208c1968805035a 0x2f1c2bb8292835b))) (q (q (w 0x7e4255846b0c96 0x156c2ab8d0083f3 0x16342e94293879e 0x1740118041112a) (w 0x5d460083548593 0x208c196848f02de 0xe417142d78956 0x54e237855b02a6)) (q (w 0xbae2ad855716f9 0x7e435c8331051d 0x1aa41988904851f 0x54a1a0c1f90046) (w 0x54e15b82eb021a 0xcc2175c38112ad 0x1a6c2c387230d6e 0xcc448b438183f2)))) (q (q (q (w 0xa3c17581530d62 0xd0417c832d0a4a 0x7e418b846f1946 0x13ec2c386be82a7) (w 0x246c2a689f11036 0xf0423c832d0a5a 0x24ba1d1c1f9063a 0x27e4205441f800a)) (q (w 0x241978c730502 0xbac1c0841b122e 0x149c292815307ae 0x328c24983410746) (w 0xc5c1ae832d0ab2 0xe020a9c46f03f2 0xcbc5588c73050e 0x2448b82eb07ae))) (q (q (w 0x37445585270a4a 0x1564482841f07be 0xf041ae8023065a 0x20421d1c1f9062e) (w 0x1f2c1ba893b067e 0x13d464980df0662 0x1bc1b68c0114ae 0x123c0b781750746)) (q (w 0x8c196855902a6 0x7e418b83c106ba 0x26441c0415388de 0x1ab400287a5159e) (w 0x11bc1ae806f0662 0x54c1f283410912 0x296219fc1f9062e 0xe8e20f80230936)))))) (q (q (q (q (w 0xe8c4ab852501c9 0xcb419f848908de 0x149455743a382a6 0xcfc1e0841f13e2) (w 0xe8c1ec81f907ca 0xc22205c32d02a6 0x102c175848b959e 0xcfc48b83a30702)) (q (w 0xd740a983e50682 0xb8a0a9c1f9062e 0xcfe2ad8587074a 0xadc19f889505c5) (w 0xdb41a0828f122e 0xbe4011855b04fa 0x54c0058323062e 0x27c219fc1f90abe))) (q (q (w 0x26421d1c41f0e32 0xe021d2c41b08d6 0x1c02083a5075a 0xd042d380050d5a) (w 0x54c005832305f2 0x161c1d183170abe 0xc74196852d1036 0xc5e0fc83c108f2)) (q (w 0x1f2c0c585771945 0xc7619680d701b6 0x54c18e833f062d 0x54e0fc83c10646) (w 0xc5e0a989e103f1 0xc7613f82a91561 0x8c18e8393078d 0x15ac20f831703f2)))) (q (q (q (w 0xcfe19681530aee 0xa2c139848b0701 0x15ac1eb8917067e 0x54c1ae832d0aee) (w 0x24140fc82eb062e 0x245a139c41f0046 0xd741c08309159e 0xf7a145c023120a)) (q (w 0xcfe06e80d701b6 0xc721c0c3930ebd 0xe0414583d708d6 0xcb420f8273067e) (w 0x7e417583170046 0x1ac456789e284e7 0xd0419886ad074a 0x7e413982eb06ba))) (q (w 0x1bc41bf83d48517 0x1b2c3e586df0e1e 0x8c19685570516 0xcb413781f905d6) (w 0x9be0fc827302a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019161760890977),(1,1026919682631073931),(3,9664806928),(4,12886425686),(5,11677450286),(6,10537255051),(7,516155),(11,1117019160016003169),(14,1117024664419303521),(17,13893107841),(22,990878239617589387),(24,138555109933249),(27,66498447197157976588845200),(29,149742021958992351863936548954799769665553),(30,36876591452328371157786674),(31,1089977221353717857),(37,1071983720075305129),(42,1139547611231699131),(45,138555109679232),(46,123158188269646),(53,72846193360495599930286225),(54,2474736252199820223822533220450344),(55,1121528813466951794),(56,131954281291862),(58,132504104566830),(59,594283158540450264216363139238),(66,12885426239),(70,3948071662766516789327),(72,8781686121363144245387),(73,102265118662742),(74,123154966519841),(75,16241320050),(77,136351992471672),(78,1121528813870252208),(79,74054823978158554413744268),(80,106111462809647),(86,85771571175457),(93,12685058214),(94,15369437304),(95,9187564022333110132913),(96,1117023564572786895),(97,13020487818),(98,13020520586),(99,13020586122),(100,1859722),(101,596759038508336060572701835440),(102,74962256325246109491937418),(103,13020536970),(104,13020602506),(111,107214464712872),(114,16779190447),(115,113812004118673),(117,1121523314097250473),(120,126455515512999),(121,139100704350294),(124,42041906565857311480522142796698190018),(125,13423141001),(126,131953945960560),(132,1908873),(135,67707188567316575732555840),(137,1085498366039531569),(142,8781686120811978916011),(143,8781686120811173609643),(144,102266125508746),(155,460557220555862567430465732640),(160,9150670554527931424966),(162,139104395681967),(165,12483272827),(166,5276264236777292029994),(169,1085486821235228801),(177,4169446089253156413457),(180,9335137999663073304749),(198,1139547061274288315),(199,1089994268011929714),(200,9187577558973267247304),(203,85767678861345),(204,16108011631),(205,4427745561524495081490),(209,73148498426729669305155752),(210,133054732320879),(211,355820107844632593),(212,1013427026764472460),(213,12953551029),(214,73450582478821921144537217),(218,69519876230419213707763783),(220,9335174030110903435477),(222,1121528813870252205),(223,9187505493130475708561),(230,2064507),(232,9298023757610289201184),(234,644073574545883183),(242,136352462536842),(244,1035913683047768091),(245,9335174022963675021457),(246,549472143847866394),(247,47283362340893),(249,9150666048179390709904),(250,1085498363825430667),(252,123159866507393),(259,75264524628598619060584605),(260,1089973376754507945),(263,139104530243810),(266,4169428079254035619857),(276,70924406284358),(278,869295894897729693),(282,995357646566055968),(287,12483379263),(289,6825871803762119802897),(291,4722659249834531618863),(293,571986935774972421884195864608),(296,8781690634858309107850),(297,837755296960430113),(302,9298244511517264969931),(303,531481386784841807),(304,1080987064260730976),(309,9150666051479267565736),(311,9224462040470314811521),(312,1080983221070987393),(313,9150675064175476605057),(321,4888650044367204819420921122381990),(322,9261355528618673389743),(325,73148904444268618817470593),(326,1090001967211135142),(327,8412692690893766926442),(328,13826064583),(329,38992100920156334622203983),(330,71939572706206877792927938),(331,74962293218733705947373766),(332,16913416315),(336,16644980855),(337,136903225057464),(339,9150454359204419666040),(342,4464621008332886638617),(345,126456320352314),(346,137455262810290),(348,105558887899153),(349,5111783787105867710221116514025666),(350,13826097355),(351,13691871370),(354,1035941725493903498),(356,8265006115323828887567),(357,1071983169044070539),(363,584375406506106659305489293441),(368,481935193277063238),(369,495439944778072078),(370,495439944778039310),(371,4058747614811778531342),(372,16309338299),(373,8929309622893563355250),(381,131954281291866),(386,8744238626131537256495),(387,132502896591017),(388,136352327802966),(391,9187564030580655333545),(395,1085486821503664257),(396,343046003027147288635783011438447001960587),(398,4827785482884358030339310075084994),(399,123709555286161),(400,126454307086364),(404,8486033761890248351823),(406,16913006721),(408,9187505493132019597506),(410,1736915),(411,16242082003),(412,1982675),(413,15435948122),(414,139104530219189),(415,136354811347073),(422,4612167953620799184925),(423,139104396042427),(424,73148498516765373538959447),(425,133603280773290),(426,8265006135117924860033),(427,64877092331602),(428,64877092331590),(429,64877025181766),(434,123314123386405014953541657),(435,123158188269674),(436,792713258406600840),(442,75869282744861207027196110),(443,549489738181656650),(444,549489738181656602),(445,549489738181591066),(446,549489187821797402),(449,9334926302440758395018),(453,9298023790046486437952),(456,136353334550648),(458,9187505493131415535773),(460,623997344747949569275357003930),(461,9335079443521531822237),(462,138553834864861),(463,76473782494109624274878620),(466,136905372786883),(467,9335079424827686338699),(468,517964540790104138),(469,481935743771074586),(470,463918595744325646),(472,8929151952371149299727),(473,589329282578656980075942346920),(474,139101174210609),(475,75264044999737504878420162),(476,576514084792107040),(477,576514084792041504),(478,576514084523606048),(479,131956832059503),(485,137455330025667),(488,9150666055327893946506),(489,15906513073),(491,1982691),(492,1884387),(493,8781686126311013736652),(494,307042983687456028022492430370),(503,4759782451802939383890),(504,131953946124400),(505,4722884455656503885871),(507,8121040985),(509,1080969471201894458),(512,589328374592813001318297878667),(515,136354543042760),(520,32341680539510592244146190),(521,15436169327),(522,12885909568),(523,1089998116370202793),(524,1121528813870096557),(526,12953395345),(527,136352529645697),(533,9003105614086855344295),(534,1080992019110232232),(535,1117020816129196200),(536,1080943082922844193),(537,4888650044064862661540323073261762),(538,616549754653358691810852618290),(539,9298280515572386455729),(540,486447588594638895),(544,76473782579687914745594029),(545,8855306451275415355536),(546,105565599522880),(549,4612167953620597694493),(550,9335178522163913654445),(551,9335174022963675136194),(552,131957301805228),(553,72845935029516825448022185),(563,130855844044995),(573,1135012665723953216),(574,16107815023),(575,1080977169931051089),(577,9335174022963675128002),(578,76473745654672919795343554),(579,139103724593327),(582,9335178535360401998001),(590,4464575984433388576793),(595,9298280542510689689769),(597,131956429291649),(601,1139544862452629714),(605,4888650041646273021931081220554881),(606,72846562295391919676080304),(608,67707446794726304089767983),(610,8855392030665196699777),(611,1040438179503923369),(612,16711983320),(620,1126034063570641106),(621,1071971074416402571),(622,1117027414004367540),(623,1135041810500378803),(624,137455262777531),(632,37783396511001936975593504),(635,481918149437284378),(649,1130537113307701449),(653,4722897970854976249918),(656,616566986126441793166587314370),(663,869298643609649198),(667,3948013104425213616154),(686,76171181937670412097519674),(690,1080980472493310064),(693,132507124932816),(697,1135041811104358579),(698,576527830432464958),(704,125909115338881),(711,14351864145614343323654),(712,1071983169044562062),(713,14315123789751604543522),(714,15089887040847405711394),(715,136904298856649),(716,1135041812513890484),(717,11745312907),(718,833228057832972320),(719,12953493661),(720,8892344067255361183910),(721,1080969473349263407),(722,15436169318),(723,8892357587952331268290),(724,9298240000218438680622),(725,136903694655654),(726,16241475698),(727,16107257968),(728,10470113308),(729,138554573062273),(730,127005942481071),(731,4722915986902954262575),(732,481918149437308975),(733,16644128888),(734,1130602),(735,138555110064257),(737,136355079839911),(741,562985691509096496),(754,1130520),(755,6530899563708252807182),(764,9297780563230612717600),(770,16040878255),(786,1126034063570550996),(787,11678072878),(788,133056342933615),(789,12483379258),(790,12886032448),(791,1035941176878358592),(793,13825556558),(795,133603213525146),(796,508960090113040416),(797,15436726383),(798,15033516128),(799,1089977225179422889),(800,806203161198420015),(801,4612167936026263920666),(802,123158390112385),(803,563003285842886688),(805,1035951072483483750),(806,1071983169044177035),(807,1135006073687965820),(810,9335174027911947329752),(816,8781487945385206186150),(825,1035951073422860384),(828,1089994267609227360),(831,123157785567328),(925,8264925050529462878257),(926,1121523315976552617),(927,1126033510123397274),(928,616566985757439349450776002744),(929,1026942225639678146),(930,1071970524325290126),(931,132505715466441),(932,131956831797359),(933,4722659247634904252433),(934,106665178685611),(935,623997044361407791257462669479),(936,4722915986902954598462),(937,16309305531),(938,6161744005855139651682),(939,614090803816416130059610947782),(941,589328375478400849638631948430),(942,1121530463808970936),(944,1121523863249158325),(945,105564793724952),(946,1080949679992873053),(947,14832746699),(948,8818412964777934823578),(949,105565599940671),(950,1523835),(951,16644882551),(952,1026919682631098536),(953,576527830432464955),(954,134156727763131),(956,102266258858047),(957,9335178538109382705364),(958,3948067152569081397327),(959,9335133471322555146352),(960,34156212980577554080808998),(961,12550627356),(962,8929296115395498295465),(963,1139548161054187691),(964,127558852821167),(965,68311392898444387619962926),(966,9335178538109382574258),(967,132506252411087),(968,13892968602),(969,1130582),(970,138548062683182),(971,4722659249834732945440),(972,16174817449),(973,132506252411081),(974,16912957563),(975,1008911882130563130),(976,1139547610493419733),(977,123158188269658),(978,1130586),(979,9298239979325233831994),(980,16912564348),(981,9298028310144627409052),(982,38689795484596856615796783),(983,9335079445721628926146),(984,1089973376754548902),(985,1139547609419415733),(986,9335079445721964413122),(987,1139548159443738797),(988,1089970077414260850),(989,68915929924028158407221423),(990,9298239982623768707131),(991,16778911919),(992,124806650757288),(993,8412728724089973891266),(995,133056410796207),(996,954875284611940490),(997,139105000005852),(998,138555109113975),(999,4501487489728901693519),(1000,139101174358189),(1001,14832722075),(1002,136354475204704),(1003,13892796555),(1004,13893066891),(1005,8523422688884410425519),(1006,123158188392481),(1007,1071970522580246698),(1008,9187564043226247192749),(1009,98967590600790),(1010,7674746360701922713739),(1011,139105000005820),(1012,136351925067834),(1013,1139547611231617208),(1014,16980492475),(1015,12550791307),(1016,137455262802098),(1017,137451504287883),(1018,1139514072368496794),(1019,105562713473088),(1020,78624410157102),(1021,12550627418),(1022,136351924822074),(1023,1117025761380720704),(1024,133053792837696),(1025,8265069192107898028065),(1026,1139547611231699122),(1027,4722875425365692899360),(1028,76473745654665222408388792),(1029,4501523518525920698394),(1031,85767947296801),(1032,1035926881885814886),(1033,8265069165717538734161),(1034,1139547611231748312),(1035,136355549544577),(1036,9187519003930163273897),(1038,1121524407836917846),(1039,138555109933185),(1040,136355549806721),(1041,136354475802753),(1042,1121524411997741135),(1043,132504104575133),(1044,139104395731117),(1045,85221479514136),(1046,8781686120812851085450),(1047,589328375773548755368344617158),(1048,127558852591791),(1049,139103590383803),(1050,131956831969391),(1051,127005338452110),(1052,1982587),(1053,1089997560506671187),(1054,1134992872366907451),(1055,4612217506412718727230),(1056,8486340029205837258813),(1057,9187519005578558316719),(1058,8781492448434473517195),(1059,414381198463688733),(1060,927847083804196911),(1061,130857387450534),(1062,105560230600737),(1063,8892357563211104788625),(1064,133054732394574),(1065,16644579456),(1066,8928800659505587011646),(1067,74962293218737005958398120),(1068,626466576952029083976605081745),(1069,16241320039),(1070,463918595878543423),(1071,16711983288),(1072,1085498366644265136),(1073,16107552879),(1074,3947959051882494025745),(1075,123152752181295),(1076,123156980162656),(1077,138553498763357),(1078,12483379323),(1079,1085463729074946190),(1080,4611978786491785805853),(1081,43525941669562376266309664),(1082,4722803382616336891921),(1083,7084382987553988771984),(1084,9187573055923462799541),(1085,132506655146153),(1086,4501537040870949789743),(1087,13892968586),(1088,12953518253),(1089,1126002723596443802),(1090,1026923531391565992),(1091,131955220668463),(1092,1139548160516661309),(1093,1008882187195654169),(1094,563012083009683516),(1095,8781487944834846146698),(1096,5050916748227246654317405447618592),(1097,76473745650164369412497576),(1098,7600923328665922953231),(1099,1071983717323743370),(1100,131948912320601),(1101,113262583472192),(1102,13825335386),(1103,8892357580805304344770),(1104,123155033882652),(1105,1008911881324986431),(1106,105564794339391),(1107,7083964105503468544064),(1108,1117027414004408500),(1109,1139548160517701813),(1110,1071960626908471438),(1112,1121502422772441265),(1113,563003285842771994),(1115,4722929486155488034848),(1116,1035941176878686272),(1117,136905372663977),(1118,1085491220020134095),(1119,13892706350),(1120,72539681661931460221165597),(1121,1080959577744744497),(1122,127557845917824),(1123,1080943079768596527),(1124,7084252354570109820987),(1125,133055940132952),(1126,1026942225639629000),(1127,114363102478511),(1128,8855301946026721869968),(1129,1007640),(1130,9039931536143424225474),(1131,1103501219409182857),(1132,1134986277444886544),(1133,76171219038349435975999696),(1134,37783433413511580656353362),(1135,76473745663680668939780273),(1136,7084387452663326171179),(1137,616564265231515253681335664784),(1138,9298280542513911234761),(1139,123158188269654),(1140,136903694753961),(1141,8744779075131332714570),(1142,1013423729169449105),(1143,113813011087535),(1144,1085491219147604166),(1145,15101296841),(1146,648594217945653263),(1147,16980123829),(1148,114358941212808),(1149,12953493680),(1150,133051376918556),(1151,4722659247634904195089),(1152,7674746360701251584139),(1153,5132038959006451269743379106881740),(1154,1117005970171502670),(1155,1090003064104951922),(1156,1126033512673812693),(1157,481939042305957930),(1158,9298280542513307254996),(1159,10335953035),(1161,481935743771099215),(1162,16644841677),(1163,136352327802970),(1164,8265069172313467617339),(1166,36876480731318336772235290),(1167,5132068675008003042503825859084482),(1168,11946737721),(1169,123159127646304),(1170,1126003273486450845),(1172,1117024662808698958),(1173,136355549028458),(1174,869297544769167533),(1176,837768498281513018),(1177,76473561164692741804105885),(1178,14564311239),(1179,6936786514766011252875),(1180,1126033512673747122),(1181,98967590600794),(1182,136905573990569),(1183,136355549028442),(1184,133605831098555),(1185,123708816728209),(1186,1089998115900424361),(1187,6604483882421530288210),(1188,1026919683100868776),(1189,14563999881),(1190,8929151952371149840465),(1192,9150593965844059193473),(1193,1089941486487584830),(1194,74962293209714411527741616),(1196,549504033309073455),(1197,16309403835),(1198,10537279512),(1199,1121528813870317752),(1200,508960090112655377),(1201,8597218680074145185934),(1202,531487984055935046),(1203,76473745663680668939722921),(1204,76473745663674068514472104),(1205,4722915988552020713534),(1206,134156727894203),(1207,13892796561),(1208,1116978477884440669),(1209,1135039612752502985),(1210,810742502202146832),(1211,1126033510123397259),(1212,616559428347311871236395253830),(1213,626472622208528139655235109037),(1214,138552290541679),(1215,126455716888743),(1216,1085497266528452713),(1217,75264192600716639919743142),(1218,545000431936913433),(1219,1094501715594903721),(1220,53332085841953),(1222,4612122903329330561053),(1223,16980533486),(1224,130857454854339),(1225,9187519004479919038630),(1226,9335178535360469106861),(1227,517964540790063178),(1228,576523981604839483),(1229,137455262384266),(1230,1035929081311772840),(1231,4169459600052776476686),(1232,71939609680760918351593615),(1233,130307229155533),(1234,1126034063570518228),(1235,414381199000559645),(1236,9187550532427432263849),(1237,75264524637588223847415976),(1238,563014832191529022),(1239,576523981403512894),(1240,1121523315976560841),(1241,71939646596776409689555138),(1242,1121530463808970968),(1243,1139547611231781084),(1244,1139547609419653304),(1245,4722884457307113709630),(1246,16779190479),(1247,1080992019110232231),(1248,12483674158),(1249,13892821131),(1250,38688024583653881836445721),(1251,414381198463688730),(1252,4612194978517701885969),(1253,131956831346800),(1255,1080969472343171155),(1257,1135039611141693582),(1258,4612194984015260254237),(1259,6419953385241129238587),(1260,1139544312227045589),(1261,128106058154153),(1262,76171514087164425658630323),(1263,941311152100073486),(1264,15101239504),(1266,626471413319579506172942155970),(1267,1121528814205984976),(1269,4722803379867624931353),(1270,136905573990593),(1271,8965946380572113043576),(1273,562999986166915101),(1274,4612231017210325721117),(1275,136905574113449),(1277,4612122903329330561056),(1278,13892796462),(1279,4612194984015663161404),(1280,9224214307853307166858),(1281,1035929081311797422),(1282,109409326530647),(1283,8375384821547146109007),(1284,9335147007962980720844),(1285,4722897966455654572094),(1286,71939498793112199188775054),(1287,1099011914909556917),(1288,16779190503),(1290,1071971074416672966),(1291,16779108559),(1292,623997044324460250020454170818),(1293,1040455772025512102),(1294,810742502202245148),(1295,5111642646223656232253289531670670),(1296,990908476791406732),(1297,4501523518525920698442),(1298,8892402627796627038377),(1299,120956816359563),(1300,1022375945392742442),(1301,71939498851661743459262606),(1302,990895282651758619),(1303,16242229367),(1304,95669055742095),(1305,38688024583653881299574809),(1307,1022411130838671439),(1308,76171514199764864455123152),(1309,5071191729287289058059245665239179),(1310,1085466478122246230),(1314,8154397743114857177230),(1315,4612194984015327404061),(1317,995362593965752394),(1319,36876480744838482845556810),(1321,1080962878159519856),(1322,138545579434077),(1326,132504104689837),(1328,9335079445721628868802),(1331,783679667449479193),(1334,8117522258919379148940),(1335,8412728729037172129949),(1336,436899197540114461),(1338,9187573055923462537397),(1339,302092130261716851470801526863),(1340,75566276283478535056892058),(1343,132504104698001),(1344,9224223320000834125978),(1345,1085498367919333575),(1346,1121529913448792245),(1350,139104530342119),(1351,8781717646560535863494),(1352,1071983720075436198),(1353,71939498793112749145948328),(1355,1139516821147566234),(1356,76171219038341188296474825),(1358,133603213639846),(1361,864754356280025152),(1362,1094498966815809690),(1363,508960090381475872),(1364,136902151209136),(1365,3800421136337515962385),(1366,75264524673627466696597649),(1367,1126033512673779925),(1371,139104932921525),(1375,136904768684201),(1378,7084346957107501006992),(1379,1013427025824710702),(1381,4612122903329330552849),(1383,4243215057748501389391),(1384,136905506881717),(1385,436899747295928345),(1388,35667554925223303713710150),(1389,1135039612752437449),(1391,9335178535360200933549),(1392,9335174029561080512725),(1394,1121529364297031849),(1395,1121528814004191399),(1397,76473708765686720051503284),(1398,508942495779250208),(1403,1777875),(1405,16711688380),(1406,8781695141208057569449),(1407,12550643854),(1408,114363102445743),(1410,130855776862347),(1411,15436816583),(1415,123709823770769),(1418,75564800543957036742049947),(1419,1040428282691272873),(1421,66498447057536491931697290),(1423,123155772424285),(1424,72846562277375322143342768),(1425,486447590205251631),(1426,6161707950666083065870),(1427,8596714223584733315110),(1430,9298023808193931911324),(1431,1126002722589696154),(1432,35667554925223303646330918),(1433,8781487944834846253198),(1434,4612194960923368357905),(1435,1080981022584717456),(1436,1071963375687286922),(1437,13893132463),(1439,67707557569739948162424879),(1440,33248374904215516744040465),(1441,136349106495504),(1442,302093037140544497380322107442),(1444,50476711734526233094258735),(1445,1116991675178483831),(1446,106664977285258),(1447,9187564047074940698790),(1448,1085493967926673583),(1449,68917073748281311054282909),(1455,8781523974182225133723),(1457,15638249671),(1460,619041957887140688030858600621),(1461,16242155731),(1463,4612194984015260295197),(1464,864793944537784384),(1465,864790096045736000),(1466,1085464278964977830),(1469,864749957629435968),(1471,105564861489216),(1472,73449327897553578874961984),(1473,1085474174569652390),(1474,105565666893888),(1477,1071983720075477158),(1479,1071958978312134825),(1480,34760196392146287500435482),(1481,1810643),(1482,1116991675178483832),(1485,833262149740863630),(1486,138553566240924),(1487,123155704971322),(1488,126454307151900),(1489,9003105614084372316335),(1492,1026919682966642856),(1494,102264246067216),(1495,12953542837),(1497,7084387492802749333567),(1499,113811802939530),(1500,11745222672),(1501,7084360467906450227263),(1505,837755300987248698),(1507,16175194339),(1510,1126006572088516762),(1511,1139547611231781052),(1514,932353986262057098),(1518,7195099482442733838508),(1520,136902151110825),(1522,8412728724089973784721),(1524,9187577558973266985127),(1526,1139516821147680944),(1527,9187564045973885362352),(1528,1121528814205984944),(1529,481935193277063182),(1530,74962293209714411527602344),(1533,72846193360509896266252482),(1537,8892357580805304238225),(1538,13825335343),(1539,4243246590093725286470),(1540,9335178535359059763357),(1542,127005942497455),(1543,75868581678501767857897666),(1544,136902151127206),(1548,136348703596631),(1550,13020627082),(1551,139104932995265),(1552,1026921882191233192),(1553,626472622208523625060424376492),(1554,136354474958935),(1555,16644833369),(1557,12953444521),(1559,1134975281925840971),(1560,113256207949902),(1563,123152416579671),(1564,1089994262777110615),(1565,1139516820946280621),(1566,1071953480082833547),(1567,76473561182720885484126380),(1568,1071984816164249742),(1573,127558382714969),(1574,292188609947429303471884066854),(1575,463924642387058726),(1577,873801144060993707),(1578,9224245838549129486490),(1579,16779108527),(1580,4624946526731039330177480918401192),(1582,15034163405),(1583,14161338506),(1584,562985691509030944),(1585,63228026224727),(1586,517963990832963654),(1588,9298280542513306992820),(1589,4501419935184466886730),(1591,4058765635258407272490),(1592,4058576456583313965070),(1596,4722803382617142657056),(1597,136904432885932),(1598,8781514966982970359872),(1599,113262180917326),(1601,139101174407344),(1603,8781717634463827353766),(1605,98967590600810),(1606,75264635309063060177043649),(1607,9187577558970179903655),(1609,927840490828922958),(1610,463919145969901631),(1611,549472143847800858),(1613,15435948079),(1617,132507124932784),(1618,1026919682631073959),(1619,16711688368),(1620,9298194954321929101383),(1622,481917598943272974),(1623,7084252339176946802713),(1624,74962256325246109491724454),(1626,8412728726838685819080),(1628,11745337483),(1629,1008905284121591904),(1631,76471679380617293550944424),(1632,1139547611231748280),(1636,5132066196709962170068373419524290),(1639,12483256435),(1640,4612194984015730008111),(1642,1071983720075239593),(1644,85771571437601),(1645,8781523980230143115439),(1646,9335169500120178032760),(1650,9335178535360402038965),(1652,1126006572088516765),(1654,11745312913),(1656,10537279627),(1657,4722659249834733010976),(1658,562985691509096480),(1659,1085466478122491990),(1662,123709555335313),(1665,11745222742),(1666,1080966172666880043),(1668,137455262777522),(1670,616567590700032066023480500418),(1671,869298643206905942),(1673,1139547611231649980),(1674,1121529912375124149),(1677,8412728726289198366865),(1678,1080963428250927248),(1679,138554706968699),(1680,136353267245134),(1683,15436013674),(1685,4169256928722756698144),(1686,106115422855313),(1691,9187564041576979857602),(1695,9224466536920633409704),(1696,9335151503315935133873),(1697,1085469777194246313),(1700,4612194960923368480800),(1701,139104932790453),(1703,79171347464225),(1705,37783101309053013278023727),(1706,139101174341777),(1710,626472924550663518751311913154),(1711,138546787393625),(1712,132506252443793),(1713,9150688575524651630772),(1715,869292046472314966),(1716,8892402627797768069296),(1717,1089998668676251814),(1723,1099011914909556914),(1725,15436013658),(1726,138553901154423),(1727,1035883995898519639),(1728,106664977211547),(1729,1139547611231699128),(1730,16643973210),(1731,136349911801884),(1737,136355548946544),(1738,1080949679992872993),(1739,1089975026156241062),(1740,6789212565475876470904),(1743,4612194978517702271008),(1747,9261351020068693541037),(1748,68915892990001016466546833),(1750,136355684073591),(1754,138554707394746),(1759,1089997567486255182),(1760,8855000158666092044320),(1761,4501487472134567878682),(1764,76473745663680668939780263),(1769,8855504605810728960144),(1771,136905640911029),(1776,623997044361407791257596919988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc11981e906f9 0x1bcc38e86831076 0xcb42ab86cd1022 0x2b6437a42338046) (w 0x156c2ac8287159e 0xf3c3aa80ba8683 0x156c2ac83410d9e 0x2b3c49d43418046)) (q (w 0x5a411983411926 0x103408184fb0aaa 0xe4c22384950922 0x241eb828b06ea) (w 0x9bc2bb85270ad6 0x8c19682eb04e6 0x5a60a981f906ba 0x8ce0fc8153078d))) (q (q (w 0x9be39185870d35 0x11ac07c88eb0639 0xc5c0a9855b0aae 0xa3c48b82b70a4a) (w 0xcfc20f82330726 0x126c0378905065a 0x3e601181f902d2 0xc2407c825f04dd)) (q (w 0x5a424d806f120a 0x7e41ae80230ab2 0x26dc475877a81f3 0x162c38f41538a4a) (w 0x8ce197835682d3 0xf1a0b4c1690d35 0x1564119426f97ca 0x8ce07c807106ba)))) (q (q (q (w 0x155c1198153120d 0xdb426283930ab6 0x7e407c8271102e 0x1dea0a9c2b7065a) (w 0x54c17d41f98a4a 0x162c368415381f2 0x1c9a119c0230d22 0x3e411981530b16)) (q (w 0x8cc0a9869c84e3 0xf1207cc27101f2 0xb8434e4153872e 0x9ce14d829084e3) (w 0x1a54197837f114d 0x1c425580f9078a 0xf14255428b920e 0x18bc138428f81f2))) (q (q (w 0x172418186950046 0x268c4f242718d3e 0x9c421087b5123e 0xa2c29288150996) (w 0x12ac40b80f9065a 0x2982138c68f0d32 0x1a3c138828b863e 0xcb407c84ab0d32)) (q (w 0xbec170872684e3 0x1c9a148c2710b16 0x205448389cf1226 0xa4414381690842) (w 0xbec3da837f102e 0x1c4c35d8071051e 0x162c19680f90956 0xfb40b4429184e2))))) (q (q (q (q (w 0x1dec2068421079a 0x156c2ac8525102a 0x1aec1c787b5102e 0x9c42c580f90e26) (w 0xa6e19684ab051e 0x1c9c175c2b7132d 0x9c42c582fb06fe 0xa3c14d8907139e)) (q (w 0xabc08280108537 0xa1c0b484210a16 0xa4417c829b0502 0x1ed440b80f90516) (w 0x1aec255832d051e 0x1c4138858b0e26 0xc2436f84848023 0xcbc196857911ce))) (q (q (w 0x1c619786ad0022 0xcb403885270011 0x1e6c5304071865e 0x149426584d8820b) (w 0x5a6196806f031e 0x4407c81050659 0x5a420f833f1046 0x1c6008832b00e2)) (q (w 0xcb407c84c90209 0x1ac40088071122e 0x1c603887a300e2 0x208c07c881516d5) (w 0x135419b4271865a 0x20542bb854d051f 0x9c4196882301f2 0x4ac60188e28523)))) (q (q (q (w 0x3e42a6855309aa 0x300c164429b865a 0x1e7c1b384d50822 0x2c14d85270a06) (w 0x1244249815905ae 0xcb42af82710522 0x1604411801101f2 0x1df447342718c8a)) (q (w 0x155425d829185f2 0xcdc13c84d50e82 0x19142c080f906ce 0x106c32584270f46) (w 0x208c4db801104e2 0xa3c2a68577065a 0xa3e411832d136e 0x12ea14dc525066d))) (q (q (w 0x1fac5e7877b178e 0x9fc166829b066e 0x1094213828f0686 0x4407c832d04e2) (w 0x9c632285811046 0x3e419681ad0fd5 0x293c0c741ad9046 0x106c32583d9035a)) (q (w 0x208c008855b0aae 0x63a0d6c367056e 0x208c07c88150526 0x6e419b418f865a) (w 0x6b440a818f0c96 0x9c421e844906ce 0x208c00880f9065a 0x14e4508418f8f46)))))) (q (q (q (q (q (w 0x9cc20141ad936a 0x11ac01183d704e3 0x126c0d689e70836 0xcb4411818f02d2) (w 0x301a139c01101f2 0xd54143812b1302 0x156c2a988ab11ce 0x192c1b383cf065a)) (q (w 0x208c0c7816904e6 0x234473428f8022 0xa3c2bb8491081a 0x9cc3258367079e) (w 0x44411818f02d2 0xd9c32587a30522 0x208c07c88bb04e6 0xd9c15b8a4b0022))) (q (q (w 0x2363d180710aae 0x23421e8a7706cd 0x63c0b482730c96 0x156c2ab88230f46) (w 0x1f3c358408d8022 0xf0c1bf87b50d72 0x5a61f284250912 0xf0c29384810af1)) (q (w 0xddc0f4837f0d06 0xa4c0a982b706fa 0x23403781ad087a 0xcb407c801100e2) (w 0x19545fd418f8aae 0x1ac42ab807102d2 0xcb407c801107ca 0x5a43d0818f011a)))) (q (q (q (w 0x3e40088071011a 0x33220c7c557065a 0x5a41f2818f0d72 0x3e40088071011a) (w 0x1ae20b4c557065a 0x1adc35686b10efa 0xbe428183e717f6 0x1ae20c7c7a10786)) (q (w 0xfba0d6c6b105d6 0x234008806f00e2 0x1f3c37941e9897e 0xdfc038855703d2) (w 0x155c4a381fc83d3 0x269c34242738ab2 0x7a430d86f504e6 0x169c24c80ff158a))) (q (q (w 0x142c07281ad0516 0x1e84037815300e2 0x14ec1f384bf06fe 0x2340b4818f0a92) (w 0x140c19680f90022 0xf9c2d3407181f2 0x11ac4c8818f93ce 0xcb43d08071136a)) (q (w 0x5a4046801101f2 0xa1c56c86b880e3 0x156408286b70d5a 0x1c420d83e3081a) (w 0x3e4008808d00de 0x412038c55b065a 0x234038841f067e 0x4600880f9065a))))) (q (q (q (q (w 0x106c038c9911365 0x5a60028006811b 0x26a20d6c6550931 0x109c40a846b07ae) (w 0x9ce17c877c83d3 0x63e4da81b9031d 0x1b2c02e81050465 0x8c07c80110d52)) (q (w 0x1d2c32c4011865a 0x2fc42e6880302de 0x324c2248aad031e 0x26440dc80110d22) (w 0x135c0f4841b08d6 0x8e4af81c9136a 0xc22389b10f91 0x227c0de89e70f82))) (q (q (w 0x7a41f384d70046 0x6e420d846b1322 0x2eec2ba4023936a 0x2ecc2ba405d8022) (w 0x104c28c84e903fa 0x1dc464587b91022 0xc3c26b80031292 0x140c22485390a8e)) (q (w 0x4440a84910a16 0x32ea07cc46d0ad6 0x146402e41058f5e 0x252440287b909d2) (w 0x2e4082405d8f82 0x15d40a28bb2820b 0x1ee428c84e900ba 0x204420985bd100a)))) (q (q (q (w 0x443e080031292 0x11b407c84270ad6 0x51604383a680bb 0x109402e8091019d) (w 0x15d202ec46d01f2 0x352c02e40f98022 0x17623684670046 0x1d2a0dcc3e71ab9)) (q (w 0x445b98007020a 0x70c0aa4105819e 0xafc2c841e980a6 0x412119c46d0596) (w 0x7a44e08233009e 0x149c185831508da 0x140c24788bb0992 0x26f428381d90392))) (q (q (w 0x17b404a89ea820b 0x41434786b30d5a 0xc4418a82f90022 0x68c05c8242820b) (w 0x1acc59d8657000e 0x135c0dc80050d1e 0x149c29288bb020a 0x17418a8311137a)) (q (w 0x1b0a02ec0230022 0x26643694105865e 0x149c29286770c76 0x33cc33b41e98d9a) (w 0x7a44ca8205044a 0x24cc2f7860f0152 0x140c28384250392 0x352c64984490d52))))))) (q (q (q (q (q (q (w 0x38c09c41e99176 0x10ec16183dd02ba 0x38e00781111646 0x576007851d0ae9) (w 0x8ce237816f16d1 0x6b40ca84fd1339 0x17340c08c030946 0x1b2c36783cf11fe)) (q (w 0x8cc32c84490aa6 0x18ec0ae8677044a 0x13542658dbf0da6 0x324c36681e9097e) (w 0x214435488bb1a96 0x2b4a0c0c1e90996 0xdfc3da86c706ca 0x165422486a70aa6))) (q (q (w 0x1b240e58631039e 0x22ec6a58c930246 0x1354354827f0582 0x72428584250d96) (w 0x8c34881e90302 0x19620d6c05d0022 0x89433b80e301ca 0x214436783cf035a)) (q (w 0x11e429681810396 0x1b4c09186cd0c62 0x1a440f484cb0c76 0x22ec6a58c930022) (w 0x1742f7802300ba 0xf3c08284a081c7 0x38c28786cf0d8a 0x12fc2658dbf0da6)))) (q (q (q (w 0x1b34348801103d2 0x15d2011c02300ba 0x15f436b405d89da 0x416112844c81c7) (w 0x20fa091cafb0319 0x1bac5c58461145e 0x15dc29383d70dc6 0x1b9c36186930012)) (q (w 0x63649a850a8303 0x33a20d6c5290e7d 0x15ec02d41cb8d5a 0x1bac12d81dd0dd2) (w 0x16e00480f30312 0x1b6c19184531ac1 0x1f8c30885f10156 0x34b453f88fb0436))) (q (q (w 0x18420e7c05b0312 0x2dc05486db00d6 0x73c34986df0d5a 0x15dc54c406b8be2) (w 0x250c42c81cb080e 0x1ab419183c9072a 0x1ac51e821f0dbe 0x262436d405b80b6)) (q (w 0x65c0e7869300b6 0x17c202dc1cf0d26 0x1ae04986110156 0x6ec487801b0631) (w 0x2bec0ee87ab0f26 0x15f403586db10a6 0x1ab404980f30dd6 0x16e02d86e50dbe))))) (q (q (q (q (w 0x34b420e8baf0fc5 0x7bc349405b80b6 0x243c3c9406b80b6 0x184402d80090106) (w 0x353c36d405b80d6 0x160c6b3406b80b6 0x24e37488530fc6 0x142c1e08b371441)) (q (w 0x640278853072a 0x1e4c2be800d003e 0x29c30882310dd6 0x173c36f86ad0be2) (w 0x1e64372806b00b6 0x7e0ed825b0206 0x343c30880a70be1 0x7e02d85cf003e))) (q (q (w 0x2bec0ed81d70125 0xae400f825904ae 0x1d8200fc05b0b9e 0x784542405b8366) (w 0x24e576865a80d7 0x257a055c4570ae9 0x15d2079c75d0b32 0x2c540ff419788c6)) (q (w 0x73e60184988397 0xeaa0f4c387108d 0x91407c41ef8712 0xf1c52280a48437) (w 0x87e23883c9160e 0xbd4119c29d1199 0xdec37b424385e6 0xa3e16e837f0aae)))) (q (q (q (w 0xf2403c82430da2 0xbe438980a5078e 0x8cc1e442918072 0x8ce17982f5078e) (w 0x2943688079051d 0xe414883c7043e 0xb6c1bd428f85f2 0x1b9449f82290523)) (q (w 0xd741bf855706de 0xd642ab82908453 0x1e437b86e50523 0xbe410f80a50da2) (w 0xa4e1ae837f0ab2 0x1aec1cb83950b7d 0x16ba14dc3c70e26 0x8a436842af809e))) (q (q (w 0xf1c3da8293055e 0xbe41e487130d76 0x1a1c10e8bcc8453 0x1aec114807900fe) (w 0xa6c30e85770022 0x2f82114c2f90dee 0x85c10c8a53086e 0x15dc00886bb179a)) (q (w 0x190c39342198b7e 0x1b42149c4750cd2 0x1a1c03f82930522 0xd741bf85590432) (w 0x1ccc37286f70c3a 0xf2411483c70536 0xeac393421985f2 0xf1c37b837f0da2)))))) (q (q (q (q (q (w 0xa6c30e86870526 0x1ccc10c80fd00f2 0x3f638282f90452 0x2f8412b84370f55) (w 0x420f1c01103c6 0x32b439342199102 0x862148c6870453 0x78c529829383ba)) (q (w 0x1aec227829b0022 0x230436841e38e26 0xcc4163837f119e 0xae637b87130d76) (w 0x56415c82290cd1 0x95c10b868711f6 0xf1c0f1801103c2 0x78614d861d0792))) (q (q (w 0x96c10e81590521 0x23dc52981db04ae 0xf3c38f41e38cd2 0xf5c368890b0806) (w 0x1c9c06081231a0a 0xa7433481e3045e 0x1aec1e387b50552 0x263c39783c90e26)) (q (w 0x16fc47b877f0dee 0x4417c80fd03c2 0x55a07ec705051e 0xf644a041e18aee) (w 0x46c54e80ef18be 0x97c1ae897883c7 0x323a114c287079e 0x90c67e428f8376)))) (q (q (q (w 0xae627385748523 0xafe069844910ad 0x77457d843704b5 0x258c08d811c8583) (w 0x36402981d9176e 0xb0e154842c823b 0xb1e6f0850501aa 0x1dca164c35f0771)) (q (w 0x25c10d42cb88c6 0x1cbc03787348437 0xb8a037c57d0af6 0x6dc3dc42cd88b6) (w 0xb5e12c825701fe 0x249216dc35f0c71 0x28bc2ba42dd844e 0xbee42d857485d7))) (q (q (w 0x10b413a82a913b9 0xc260ce81a118d2 0x2dd4187c16f1291 0xc2218bc19d060e) (w 0x217c18b81a10f8e 0xc660e2811b0382 0x318a18ec4550ae9 0x13ac3d2832f086a)) (q (w 0x6842d681c1032a 0xc7e0d088390f26 0x1b0a195cae51355 0x1b4c36786cd168a) (w 0xcb651788390d8a 0x15d419bc4eb012d 0x1c144ac8696867f 0xd0e14389648683))))) (q (q (q (q (w 0x4121aacaa30d25 0x1242082c3930a4e 0x12621b2c46d0372 0x235c00984470636) (w 0xc5a009c10b0556 0x11ac5a7410b8236 0x1be401e86f4862f 0x15cc04f84de8637)) (q (w 0x21c1118936813f 0x31a42138949063e 0x6740e0885f0342 0xaf618a82bc86cf) (w 0xdd64658cd90771 0x44043886b121e 0x21ac1ba437d8342 0x11b458243758022))) (q (q (w 0xda61b483748703 0x42c195836d06f9 0x3cc42f831f038a 0xd740d081c1033a) (w 0x318c32e436786ce 0x2121bac66b0cb6 0x97c2e743a38482 0x20ec1ab43d58bae)) (q (w 0x20fc349435784be 0xcb41ab86e70dd6 0xaec31d83750746 0x28bc002827f06e2) (w 0x6405242bb86ba 0x6541b382ba86af 0x714085832b084a 0x217c634831f16c6)))) (q (q (q (w 0x6840e0819d01e6 0xd9e41d84a48577 0x60461b8c390452 0x60631d8a2f065a) (w 0x1d8c45183a314cd 0x8041be81810453 0xcac0438195165a 0x46414c81c50216)) (q (w 0x31a42138949063e 0x6840ce80f310be 0x70415d8507097e 0xda411485748303) (w 0xe0431d83570302 0x28bc5b18109010e 0x714085832b0022 0x217c634831f0532))) (q (q (w 0x7040d0819d01e6 0x88c019809e8303 0x19415e802a8067 0x21c4278043005e) (w 0x6744a481190212 0xd6c19783b0805f 0x196143831b075a 0x19603283670e41)) (q (w 0x2074373803d0dc5 0x2b1c17c832d00ca 0xbc0c083c3117a 0x15cc26f82790066) (w 0xa6415d8507097e 0xcac51789490022 0x65463480f3084e 0x42c23c819d0342)))))))) (q (q (q (q (q (q (q (w 0x21c0e281c110be 0xe8c2ba402f863e 0x4441c83750067 0x24d46b5863b145e) (w 0x149c100854706ca 0xf52032c35d183e 0x11b408f409f8082 0xe8c09d809f065a)) (q (w 0x21ec51783751936 0x61c032810d07ae 0x14141ae801302b2 0x307c06984271176) (w 0x42c043802f028a 0x7040d0819510be 0x4e18f8005038a 0xbe02784751089))) (q (q (w 0x1972032c8990e09 0x1f6418f409f98ca 0xc243b48b8a81e7 0x7040ce81451292) (w 0xc7c0438013038a 0x87462a84768217 0x1416085270fda 0x42c39e80870026)) (q (w 0x42e0d083d7063e 0x47e3908c630de5 0x4ee1948c630d89 0xf4370418186a2) (w 0x20e40c086e70dc6 0xcbc18d403d945e 0xf20c0c839094a 0x6341ae84bf1ad6)))) (q (q (q (w 0x47a01ec50b0a0a 0x20e4390883b086a 0x51418c411f866e 0x71408d814f0206) (w 0x61e0e0885f063e 0xcdc0ca84bf0301 0x97c196418d8342 0xcdc0c6850706ba)) (q (w 0x6840e080f3023e 0x25343be418d832a 0x1ca436986f90e5e 0x21c487811f031a) (w 0x70418f801301e6 0x19aa08fc1950342 0x63639786a110fa 0x197433789d50c0d))) (q (q (w 0x8a600880330cce 0x8a400880330cd1 0x46453c8201040a 0x15dc23981451292) (w 0xcdc08f8b8b1326 0x21c23e83d71072 0x4c079885f0216 0x6740e081c5063e)) (q (w 0x61c32d410b8342 0xc0c17180390082 0x1b0c36c85cf056e 0xf408586e30dca) (w 0x654079847d121e 0x4c0e281c10342 0x26e2009c31f010e 0x204c382403d86da))))) (q (q (q (q (w 0x84c2e040f388fe 0x47e19b8a0a8217 0x1d420bbc17704b5 0x25842f0418789ca) (w 0x4de09b867a8453 0x13bc0ee80bd1841 0x3dc4b387b08533 0x21ac48c867c8577)) (q (w 0xc2623386a8857b 0x261a18cc4c91a35 0x34340de431b83be 0x1f0c1ca431f81b6) (w 0xcae0ec8a748653 0x67c2678d7715a1 0x3bc2398b8a865b 0x1944043862686a3))) (q (q (w 0xd5e32c89fd001e 0x3c468e83fd11d9 0x35405d80bf00b6 0x120c04080270f56) (w 0x22c433a86770c56 0x3c5cf8afb04b6 0x214c0ee84ef017a 0x1f5c31540278abe)) (q (w 0x874160435b8cee 0x3c1ad82c195f6 0x284013855f10a6 0x9e1ab83a30abe) (w 0x141458383490eb5 0x14c59d811d118a 0x214c0ee885f08ea 0x9441b864c823b)))) (q (q (q (w 0x2cec59c879108ea 0xd26013847500a6 0x4c36a83630275 0x15b40ab85770406) (w 0x18dc36985ef0d86 0x19dc08d8837010e 0x4d431987f9001e 0x1b5209dc349004e)) (q (w 0x318c1ae83630a0e 0x22b43628c930376 0x70c10181fb0aee 0x1b4c09d80e9038a) (w 0x1fe4043811b0c6e 0x19dc36186330bde 0x3c01381350692 0x7740b5825a804f))) (q (q (w 0x375c649413b90a6 0x214c0ee80e9191e 0x2ec57d413b8276 0x77442f87bb0693) (w 0x96c4298c110d52 0x4ee42981dd0276 0xd5e54980e90cc1 0xcb41ab81270fbd)) (q (w 0x11d42da885f07b2 0xd5e42981dd04aa 0x323c29e81bb1bc1 0x16d412a83571b2e) (w 0xd5e3df885303ba 0x774077811d1bc1 0x365c57d411d90a6 0x214c0ee811d06b7)))))) (q (q (q (q (q (w 0x214c0ee835a823b 0x51c26b8a2a86b7 0x217c08e835b191e 0x47623a885303ba) (w 0x323c0a384cf1455 0x5ac08e89ef1822 0x4ec23a835702e2 0x214c0ee885f09de)) (q (w 0x98c13282f6823b 0x32940958afa8277 0x214c0ee885f01ee 0xbde42981dd04b6) (w 0x35442981dd0885 0x35dc19b86da86af 0x7744f6850507f2 0xff417a83b70aea))) (q (q (w 0x2bec0dd805b13da 0x28442981dd10be 0x117409d85790a1e 0xc4c1488b0e86b7) (w 0x3c41ab835b0e0a 0x77442f82f701aa 0x71400580a110a6 0xbde4bf825a8523)) (q (w 0xd5e42981dd08e2 0x110a17bc1dd05ed 0xbde17b81dd01da 0x107412d812b1949) (w 0xa4402482f686b7 0x365a148c85306ae 0x60c0be8afb13de 0x30440ee84ef04b6)))) (q (q (q (w 0x8142dc87028307 0x60c42942f78cfa 0x1494265848c86af 0x65405082f686cb) (w 0x1ae217bc8531822 0xf1c1db86bb087e 0xd9e299853106fe 0xd9c34685b90e59)) (q (w 0x330425f879d05ee 0x8146cb81030a0a 0x2bec12d844311d2 0xa44608819506ae) (w 0x2c42981dd10be 0xbde0958d988523 0xd5e12d80f70885 0xd9e18989e1105d))) (q (q (w 0x96c20e81af05ed 0xbde0ee84ef15f6 0xb440f680790131 0x8ec5378517072a) (w 0xdbc19880730dae 0x40c4748cc106da 0xd5c1028d970256 0x77442f8afb0886)) (q (w 0xa4436386770d52 0x9c08e800b0142 0x329c68e819510a6 0x304204cc11d10a6) (w 0x214c0ee809906ae 0x146c3624099823a 0x7b636986c3066e 0x16c4f683f91aee))))) (q (q (q (q (w 0x4ac5018c930376 0x96c0c1841d05ee 0xa44443809915f6 0x214c0ee811d0016) (w 0xd6c57d4099804e 0x15f436b811d91ee 0xa460ee885f0da2 0x16c23883fd06cd)) (q (w 0x33f41ad8a0306de 0x217c0bb8afb04b6 0x4720bbcc1103ba 0x16cc08ec1dd10be) (w 0x264608829102ee 0x294c2c18b9482ef 0x107447b8d550523 0x5f4554435b8b7e))) (q (q (w 0xbdc0bb417d845e 0xd5a0bbc09906b6 0xbde0ed817701d2 0xbdc3d889db1981) (w 0x1b4217bc1db01aa 0x1f0c14d40e381c6 0x1b04194429b8d76 0xdb4071829b0afa)) (q (w 0xbdc2d988e90f56 0x76c06b80d50132 0x285c31287b081c7 0x1f0c1e385430a92) (w 0x28243d8429b84ae 0x96c07b829b04f2 0x208435f81db01aa 0x82217bc0d70b7e)))) (q (q (q (w 0xca60ed8475131e 0x1ec217bc58305ed 0xd5c228829b13b2 0xbdc35d8329122a) (w 0x38c49488210b7e 0x35406980d703b6 0x302071c1770132 0x263c4548d410782)) (q (w 0xa6e12c87af11ee 0x1edc1e082af043d 0x1ebc117829b0aee 0x23dc38986bb14a6) (w 0x87a157c5bf1042 0x15dc3db83c10722 0x1afc5ca829b0f5e 0xabc2c1871919ba))) (q (q (w 0x24a42df882111ee 0x2ea10fc0e30132 0x294c57d8443051e 0x5dc04c81dd0526) (w 0x110a147c21f01c6 0x87c0ee80e302ee 0x24d41eb80768537 0x323c1b282a90aee)) (q (w 0x2adc64187b319ca 0x30ec64984d70456 0x23dc3d8407783ba 0x11d44c781dd01de) (w 0xbde65287b0855f 0x11d44c782af1126 0x38c14d8c3b00ee 0x1de10f81dd10be))))))) (q (q (q (q (q (q (w 0xa6e0ee82190c9d 0x1ac60882a9137d 0x2fa2035c19f1a2a 0xb1a157c1dd1bae) (w 0xabc60885ab0362 0xa6e0ee829b00d6 0x217c14d88430b69 0x15f403b844303ba)) (q (w 0x38c10f81dd051e 0x366203bc09902ee 0x77460883490432 0x2ec12b409989de) (w 0x15ec32740e383ae 0x38c10fcb9502ef 0x1e3c1e38b2102fe 0x26440f83110612))) (q (q (w 0x366204cc07708da 0x3044071825b02fe 0x26442984ef03ba 0x1064652409980ee) (w 0x2b9c6d3428f933a 0x26f4554828f1b32 0xa3e0ee885f09de 0x217c147817f1949)) (q (w 0x2fc12d428f83ba 0xa3e0ee828f15f6 0x20bc16983fd0921 0x32942cf8b9d0742) (w 0x15ac4f083c712fe 0x207c0bf846d0622 0xbba14dc28f10a6 0x35a424a85c3151e)))) (q (q (q (w 0x214c40f83110536 0x1dc2368099051e 0x1be03787368133 0x26603b87990131) (w 0x1e6441488f712a1 0x307c429828f983e 0x1ed214dc0770132 0x15ac3d783c70e8e)) (q (w 0xc24157c46d0622 0x11b404c829b0622 0x23dc649409980ee 0x26403b87991052) (w 0x214c2bd86d48537 0x2fc0bf8c92858f 0x7743cc8afb04b6 0x1dc14d86d7058e))) (q (q (w 0x5e412d40998132 0x1b5a14dc0770132 0x76c1638a931052 0x328c14d81d703ba) (w 0x1dc04c846f02f2 0x170c07782968537 0x7741888d690b42 0x328c0eb81db1526)) (q (w 0x55214bc46f02f2 0x25ec07783d71342 0x207c4c7822f057e 0x76c4298a93052e) (w 0x5e465181d703ba 0x5e414d825b08de 0x48a03bc0770132 0x214c2df8099843a))))) (q (q (q (q (w 0x304214bc0770247 0xb0414b429b8026 0xb0403b429780ee 0x85c0bb82a6857f) (w 0x6ae10f81ab02ef 0xa3c64980df055d 0x1e6452e81ab11ee 0xafc14b807710a6)) (q (w 0x256c5e3875280ef 0x324133894081bf 0x85e1a981ab818a 0x88c1cc80871335) (w 0x14a403b80d9044a 0x10ac07842978342 0x6ec05d83cb1746 0x8457f42a781aa))) (q (q (w 0x8f404186370356 0x256c153829700ee 0x1b5211ec5290342 0x17bc18d80a9055a) (w 0x1b443488c930c1e 0x9c23984710016 0xa9c06f829700ee 0x89c29481a112b6)) (q (w 0x85a06fc2e9047a 0x14a406f823d92ee 0xa5e00981c681bf 0x57c39381cf0bb1) (w 0x25b20e7c6b902c2 0x20e44bb81b70192 0xd4c0e581e30a1e 0x78e06c88390a1e)))) (q (q (q (w 0x78e0f182210399 0x73411389c50c35 0x3b454e81c90bf6 0x322c10285670aae) (w 0x88634e8839024e 0xb643818bfb08ed 0x152406f800112b6 0x155c0e68af700aa)) (q (w 0x24e425a86b90e1e 0x88441c850f07b2 0x28ca02ac1f703c6 0x151c268861b039e) (w 0x41c0e685fb044e 0xf640768a9d01fe 0x1a7402a87751282 0x81438788390aae))) (q (q (w 0x49c64585670016 0x8740e6405583c6 0x21c2de405580aa 0x20e402a8637039f) (w 0x73c3a6863680ab 0x15635c883900aa 0x143c4bb86b90189 0x15641c805506a6)) (q (w 0x20e462f80c91281 0xf841d381cc839f 0x143c41c823d03ee 0x1dc20e7c0ed039e) (w 0x73c25a8aa507ce 0x49c0fb8a9d01da 0xad42878839047a 0x18da0e7c8390a1e)))))) (q (q (q (q (q (w 0x147c41c81cf0ff6 0x271434a41cf80aa 0x159c2ab861311a6 0x15428f821d044e) (w 0x20e411e82050392 0x1560e681cf0a1e 0x1db20e6c1611a09 0xfc008405580aa)) (q (w 0x73e23781f4807f 0x12ca0f1c52912ed 0x307c01141f58996 0x7de18685968047) (w 0x42110c52705b9 0x9e4504423d86b6 0xab641585e4854f 0x35a215ac58b100d))) (q (q (w 0xe9418f42bf88da 0xb7622d899e858f 0x85a147c28f0021 0x11cc57e41e383c6) (w 0x83e1f0820e842f 0x63a00bc585002d 0x9043c0418f874a 0x60e16081828483)) (q (w 0x236a0bbc21d02ed 0x119c14a42e98ad6 0xbbe64a8026852b 0x104218dc49d004d) (w 0x13ac28d431f801e 0xd26276825e8653 0xb121abc537004d 0x160c27c42c580a6)))) (q (q (q (w 0x92e2c5824a86b7 0xea1b3c0871475 0x11b4065403b88ca 0x11c45838cfc8197) (w 0xc4c02482f105e6 0x1014238898285e3 0x5a1b4c42301da 0x1174120401789de)) (q (w 0x5de0bb80108483 0x60a0c3c583030d 0x764449411d823a 0xdd61d2852086e3) (w 0x283a1b3c04d06cd 0x108c1ec437d899e 0xe4615a800a8703 0x214c018828f1041))) (q (q (w 0x75c0bf821e8063 0x75e2df825704b2 0x95e2ef85830bb5 0xa3e37d857b0df9) (w 0xe9e2f0857b0bbd 0x8c4052801b0111 0x23ec098821f02ee 0xc8c0c48a7f00ce)) (q (w 0x4c6018823d083a 0x1041d388f712e9 0xe4098807700ea 0x21bc00541778f32) (w 0xe9c0eb8041024e 0x1dc3cc81771052 0x5de01c81310abe 0x2c61587d10521))))) (q (q (q (q (w 0x95c2df804111ee 0x1dc2af813102ee 0x2552098c8530072 0x4cc4148827173a) (w 0x1da0bbc17f04b2 0x5dc17c813105c6 0xc642980310ab6 0xc415b857b0e55)) (q (w 0x1dc4148853051e 0xa3c01882b70e5a 0xc6414807710a6 0x87c47d85e701c5) (w 0x1e6409888530abe 0x1dc018807508d2 0x1fc2918c9682ef 0x9640ac831e8313))) (q (q (w 0x322c0888189040a 0x87465f41899262 0x24ec50e818903af 0x1e64098817711ee) (w 0x5de03b803100ea 0x214c18f83b5043d 0x167c03a813100ee 0x1d6018879902ee)) (q (w 0x322a0c4c21f10a5 0x5dc2cf893100ea 0x62203ac0310f32 0x5dc2cf807503ae) (w 0x48c018c7990062 0x1a1c2c1868a80eb 0x56418f892a8247 0x30ac12d81779382)))) (q (q (q (w 0x48c03b813103b6 0x626018807510a6 0x8bc3e8817704b1 0x23dc09181890522) (w 0xc403a88530b7e 0xa4c018c0770262 0xc40ee82ba80eb 0x237c17b812381aa)) (q (w 0x2f4160825b11ee 0xfa401881dd09de 0x6ec5f480e28263 0x4c41608afb0f56) (w 0xc40ee83e900ea 0x2c9400540758116 0x1eac0ac87db01c6 0x2f41608afb04b6))) (q (q (w 0x156c01881dd09de 0x15f4392808b0abe 0x330420b407580ea 0x4c601881dd0846) (w 0x48a0bbc2990061 0x23dc0bb81238262 0x1d4160818984b6 0x77410c803103ba)) (q (w 0x7740c440758062 0xb5413741898062 0x316407d81d780c6 0x323c154836d0886) (w 0x6ec02d89ed191a 0x1b043d580d501c6 0x96c10c81890e16 0x77427780bd15f6))))))))) (q (q (q (q (q (q (q (q (w 0xe42be85890062 0x22c01880750582 0x76e02085da80eb 0x4c41ec8d830c7d) (w 0xc40ee8c3b02ee 0x157c2ad813c843f 0x8c401c81d68463 0x252c005844318b2)) (q (w 0x27b46468c8f06da 0x35407181bb01c2 0x5640c485b30f56 0xb0457d825b0432) (w 0x2f404580750d76 0x157c01881dd09de 0x188c2be861c80eb 0x6240bb859f03af))) (q (q (w 0xb0412d821901ee 0x8c603a803103ba 0x1ec412a8dd3179d 0x34c1178c3b02fa) (w 0xc414d81dd01b2 0x62614d817d8312 0x5f42d9423d8062 0x5f601882310536)) (q (w 0x67c49a84730519 0xb6406a87b306e2 0xc40ee8c1100ee 0xc4118818884ab) (w 0x1bac10a87248313 0x1c7a10ac57d0bc2 0x176c07e86e51556 0x2c2568369042a)))) (q (q (q (w 0x1dc0818c2b0a0a 0x96c1d78c110abe 0x75c2cf87b10306 0xa6c0be80750312) (w 0x3f601881dd0462 0x167c07e821902ed 0x77403a818903ae 0x31643f240758062)) (q (w 0xcfc35680a5183a 0x1d427780bd0072 0xdb41548077104a 0xfe41be8c8f0886) (w 0x27b402d80e317d2 0x96c09581770376 0x4f40188afb03ba 0x2fa41fc837d1a3e))) (q (q (w 0x323c41289ed0a5e 0x38c070805b0376 0x56457d812b02ee 0xc416081dd04b6) (w 0xb5448040fd80ee 0x9bc60e8c590662 0x13bc05e800f0cea 0xdb402d82a90582)) (q (w 0x4ac0bb81bb13da 0xc457d81dd04b6 0x6ec647844301fa 0x96c095817701c6) (w 0x3f60188afb03ba 0xc40ee8a271839 0xd2435b817d94de 0xd740ee84ef017a))))) (q (q (q (q (w 0x62603b803106de 0x2f40c486ad02f9 0x1cc1b787ab09de 0x12b41b4836d01aa) (w 0x129c60881030a0a 0x23a40ee825b01ee 0x3f601882c101fa 0x68a0becca70061)) (q (w 0x48c1b881771876 0x62601881dd11be 0xc407e817d0582 0x75e16080308347) (w 0xc40ee811d0885 0x47607e81d70246 0x30ec077825502ed 0x75c091811d042b))) (q (q (w 0x68c07e803103ba 0x8bc0988176823b 0x4745548c8317da 0xc40ee80fd0346) (w 0x174c39d8b4081fb 0x19e400782fa823b 0x2846e4867d0e02 0x3f403a89c1047a)) (q (w 0x8bc0bb8131077e 0x7745f68c831552 0x87c03b82d90062 0xc40ee8c8317da) (w 0xc40ee82148263 0x48e09881890246 0x3c11e8b490e05 0x270405084690cfa)))) (q (q (q (w 0x3f403a80770246 0x26604c813102b2 0x2642d480a10c79 0x31a091c07501fa) (w 0x3bc2398c0d1096 0x1412098c03103ba 0x18fc0d885ab0586 0x4c404c81dd1bc2)) (q (w 0xc414d8c110246 0x96c0b58bdc8313 0x7740c4806b183a 0x62609181310062) (w 0x5dc116892d0f55 0x26401881dd00d6 0x48c098818901d2 0x1ac6eb874e80d7))) (q (q (w 0x4c40ee8be90132 0x1ae09181890062 0x1c0436d8c4b0691 0x16a422180a10206) (w 0x1dc040825b0b36 0x3f403a803103ba 0x1002091c06b0132 0x5240a380f70376)) (q (w 0x13bc05e8be912fe 0x38c091823a8263 0x96c09581310306 0xc40ee82c115f6) (w 0xc2071c06b0132 0x1cec26041238306 0x16a405087050246 0x3f403a807705b2)))))) (q (q (q (q (q (w 0x48e018829b0132 0x27bc2d589350519 0x11cc263816b0f76 0xb6460881230b6a) (w 0x77427780bd00ee 0x38c03580050062 0x11a4070811c80d7 0x19f4007870500ee)) (q (w 0x1ac07785a90142 0x3f403a809901c6 0xe3424f819a80ef 0x3344446853100f6) (w 0x84428b86430b72 0x36a430a82610e06 0x13bc05e867d00ee 0x1c14076803103ba))) (q (q (w 0x3bc2d480a10e16 0x3f403a80e300d6 0x2bea035c1d70132 0x5fc0c28177017e) (w 0xc6035803102fa 0xbaa035c15f0ba5 0x70425b40778022 0x357c1c285f280f7)) (q (w 0x2661de83bb06c2 0x1a2a050c0ef1435 0x2c5a05ec5e903a6 0x153205fc2170206) (w 0x2a9c34840e395be 0x1a7c34a86a5070a 0x47661786fc81fb 0x48e6898133136d)))) (q (q (q (w 0x1c2a098cd9f0cf5 0xe1436b414798c2 0x5de48586848293 0x20f430482130d19) (w 0x5fe2698c0882fb 0xc3a0a4c1490d89 0x68402a418382ea 0x1c3a0c2c76d1072)) (q (w 0x18b20c4c6f10a3e 0x66e16c87f7001a 0xc4c1788cb519f9 0xc4426d41a3973a) (w 0x2d41de41b188da 0x2bc0cd860a816b 0x10ca057c6970b92 0x220cdc3470e86))) (q (q (w 0x148c34040098062 0xbfc34841d78de2 0x103c1ad41dd8d3e 0x856086890a8423) (w 0xe5c0a988f311a9 0x124429f82e882a7 0x116438642178aee 0xe4c1c787b50aca)) (q (w 0x31541594219906a 0x1f4c005837b00fe 0x14fc64d833b0642 0x15ac3da8a830a96) (w 0xe5c1bf87670622 0x98c2b184550ae2 0x1d1210fc1990562 0xefc3a4821900a6))))) (q (q (q (q (w 0x2a116c21f08aa 0x15c41888c9b119e 0x87e31d822d043e 0xe4c31d83111429) (w 0x2c02116c21f08aa 0xefc3a48219061a 0x1c7210cc21f045a 0x123c216421f863e)) (q (w 0x4c0fe422d854a 0x3c33a8527045f 0x26ec03a80108463 0x1ae422b82310d5a) (w 0x10842b2827f0d7a 0xe3c09280db031e 0x4bc5e783c50726 0x8b41e440758256))) (q (q (w 0x1a1203ac0d300ea 0x63e03c807f0fea 0x33a116c2b70e51 0x1af406d80d3028a) (w 0x8c6095812f179e 0x1a2411dc07f06f5 0x7dc369822d0462 0x1af437c861f0f6a)) (q (w 0x20e41cb837f01b6 0x4ac0978bcf078a 0x20e418e8578845b 0xcdc1e285030a76) (w 0x3c095812f179e 0x8c601880750022 0x197423981810de5 0x15e414585d10e96)))) (q (q (q (w 0x1a5405481fd032a 0x36c358867b0be6 0x140c29d84bf024a 0x4bc5e78337078a) (w 0x72401880110256 0x63a0c0c0750a16 0x9c1bc8377056e 0x442bc84550aea)) (q (w 0x4940c0832f0062 0x140c29d883906fe 0x4bc5e78337078a 0x251a0c0c0750256) (w 0x182430981fd065e 0x20e41cb81250302 0x1d4281853b097e 0x4bc5e78337078a))) (q (q (w 0x60611682310256 0x1a4c008801f0499 0xeac371418f8062 0x1e40e4818f004e) (w 0x2436c82010a16 0xdfc09281590302 0x4ac03a85030a76 0x18343da4075878a)) (q (w 0x271a0c0c3970c2e 0x83c38b418f856e 0x8b621087b4841f 0x1a42118c4cb1279) (w 0x3e211ec60f0416 0x41c204424d8062 0x8ba12ac0ed153a 0x149c11285530252))))))) (q (q (q (q (q (q (w 0x149c07180d91ac6 0x20e4018807684af 0x149c12b8a170432 0xa5a03bc2d9004e) (w 0x98606984ff01e2 0x15e423b8115045d 0x89429380d915d6 0xadc166422f80ee)) (q (w 0x714051814e851b 0x8040fe857908ee 0x149c117812f0252 0x7b2094c077044a) (w 0x1f3c333412f804e 0xdfc19783290746 0x149c2bc84731072 0x4403b847d025e))) (q (q (w 0x7b612b81290062 0x7c34980930dc9 0x108428581c903da 0x41406c84dd0662) (w 0x149c2bc8473071e 0x36c3da80310252 0x514063409384ae 0x34c049878703fa)) (q (w 0x24e06d8527044a 0x20e404980970319 0x4a4293857908e6 0x24e018807708fa) (w 0x1b6432e83370065 0x15e423988390126 0x1dc23e81290a4e 0x47a019c0310022)))) (q (q (q (w 0x1ac435c86ad114a 0x15e42398033000a 0x11f4094812f0a4e 0xce018801100ee) (w 0xe3c3da85a717dd 0x1ab4452832880ef 0x1dc00286b10d7a 0x864072826100ea)) (q (w 0x11042248995069e 0x4406d82570066 0x78c11285270062 0x2e42ef4033844a) (w 0x126c47240758e12 0x2fc4167809c80ef 0x13240d989688127 0x36668987eb0462))) (q (q (w 0x178c2fa80b10bd5 0x41605486148163 0x1a6a08fca6f078d 0x1a4c042801100ba) (w 0x36609180d880bb 0x4a645c841500b9 0x4be18983110b45 0x2d20c6c52508f5)) (q (w 0xc431640b58602 0x1a0c6a487248367 0x7b600489cb09da 0x19f43828d490e15) (w 0x86644f814083fb 0x38e2a880e3046d 0x2342117c0b70559 0x41c658423181aa))))) (q (q (q (q (w 0x63c3954257880a 0xadc0f4418f8d16 0xd9c08d8a8084c3 0x1f0418b428f98aa) (w 0x28942854291994a 0xe143804293884e 0x16bc6a4862c8533 0x112c2e0429b8f52)) (q (w 0x1ec28442a58ba2 0xaa66bf870080f7 0x181c15b838906ed 0x5da156c5150cce) (w 0x13441b810d0236 0xf34013800f0192 0xace257857882ef 0x21c31b810d18dd))) (q (q (w 0x189c01382b70ae2 0x5dc3b5866b0cce 0x19aa0bbc3a3079a 0xaee1d1876b0ea6) (w 0xb0601382d906a1 0xb640bb83510575 0xab40134177804e 0xb041d1865b065e)) (q (w 0xb645c542ad82ee 0xf5c15642c3804e 0xb020bbc1770936 0xa3c06242ad87ae) (w 0x68429486370fe2 0x3bc4258083055a 0x85441b428f88e6 0xb041e680c9009a)))) (q (q (q (w 0xa3c00780270d0a 0x18dc51b82ba842b 0x1dac04180270936 0x196a160c3a30cce) (w 0x9c15b83a31446 0xe8c33382c10cd6 0x8560bb8515042a 0x2bfc51080190c4d)) (q (w 0x1dac32f8083158e 0x18aa00cc3a30abe 0x20431542c18b36 0x6414782c1059b) (w 0x5dc10a837f070a 0x3c1664019801e 0x5dc2cd823e82ef 0x856041859a82ef))) (q (q (w 0x1e4c11fc3430b59 0xa3e29480270ada 0x3243c984e1047d 0x854013856d051e) (w 0x5dc10a85a502ee 0x20ec1a641778032 0x9c37086190e3a 0x85629481770032)) (q (w 0x17743be82fd0075 0x1c5432485ad121e 0x145415b8c6b065e 0x9c10a83890a52) (w 0xcbc42e80268077 0x854294803b0e52 0x8fe1a680268077 0x3842c78289189d)))))) (q (q (q (q (q (w 0x1f426181510b26 0xeac299815902ce 0x15dc2af8515049e 0x18d435586dd0426) (w 0x85429486e7079e 0x9c37180850712 0x1f40b2824e80fb 0x1ab43a682130abe)) (q (w 0x2c9c02d407d810a 0xa5c0ce80e103f6 0x74c66d86e919ee 0x291c1f8807d0392) (w 0xe242bb85710ada 0xccc1e780850152 0x1b9c10a86e3047e 0x17c4356874d0a52))) (q (q (w 0x259430f407d8b9e 0x9c2b682870076 0xee10a852902ee 0x33b401d807d0c21) (w 0xea43c9403b82ee 0xe242de85ad056e 0x14a401d80870f06 0xcbc11f403b804e)) (q (w 0x1e4c27085bd0b5a 0x287a03ec03b0192 0x21c62a8203038a 0x596002804d0236) (w 0x14b40b2807d0b61 0x9a01dc03b02ee 0xb0403c86850756 0x3c01d81771786)))) (q (q (q (w 0x15b41a1865a8077 0xec1d18665004e 0xf6415d407d8032 0xec00c807d02cb) (w 0x15fc45b40198062 0x6a401a8c3e8077 0xf1c4a18be502a6 0x642ba4035872e)) (q (w 0x1be400c873680fb 0x19aa0b3c52702a7 0x54c10e83a30e9a 0x59c35e81ff0406) (w 0x19aa0bbc00f0d12 0x1a2435e83a318aa 0x59c0f88031001e 0x6760bb800f0d12))) (q (q (w 0x17fa0d4c04d0b59 0x2e6c14b87350636 0x1b9c15687210352 0xe8c3dc866b01d2) (w 0x80454b81af044a 0x3c3448167033a 0x16b20a9c15302ee 0x54c0078689010e)) (q (w 0x254a0b3c85502a7 0x59a0bbc153012e 0x12f41e3419d8022 0x118c41c819c8353) (w 0x676018866b0e52 0x59e41c803f02cd 0x16b4043859b0339 0xfc0378706835f))))) (q (q (q (q (w 0x90c1e4403f8aea 0x7c61888232838b 0x7fe0de841b04e1 0x6740d78285142d) (w 0x1ca422b872f034a 0x9c20b3c1670c52 0x6be20d809d057e 0x694397805303e1)) (q (w 0x25c38b857508ae 0x11cc0b3870702a6 0x443948839033a 0x54c10d40538062) (w 0x1ed416b8554834b 0x1ee44d687370456 0x5e40b8816b0e5e 0x1c5c1e981a50d42))) (q (q (w 0x6740a980970d7a 0x1ca441c81670e0e 0x1cd40c3872e82d7 0x8743dc8be11a86) (w 0x14c39081530fa2 0x67412d88fb04b2 0x20e40a98097007e 0x20e404b80f902d6)) (q (w 0x1ed401f40f982a6 0x54c04b86bd0e2e 0xf1c41c81670e0e 0xfe0b3870701f2) (w 0x1c8437c877d0dcd 0x5e4430409780a6 0x1cd42c1872f08de 0x1af438b83c9089e)))) (q (q (q (w 0x1c1c0378011033a 0x25c369406f82ce 0x5dc03782f9061a 0x59c3838729007e) (w 0x2fd201fc0530c52 0x95c0508a9105da 0x14e2da847301de 0x44029889b0ae9)) (q (w 0x194c1eb8839010a 0x2ac3c540538062 0x214008805309de 0xf5c41c869d07d2) (w 0x50c64388010062 0x11cc1eb878501de 0x1a4a029c0310ca6 0x13bc3c584571376))) (q (q (w 0x1a741f480850022 0x1be01883d7007e 0xa403782831961 0x1e140298155111e) (w 0xf5c3c4847301de 0x1a3c62980310ca6 0x2dc2029c0310ca6 0x33c090406f8062)) (q (w 0x30f40148282812f 0x1e243478257012e 0x14c606847300de 0xc432980ef07ae) (w 0x2dcc61e889680df 0x3bc34c81d91752 0xf5c0298c0d0096 0x1bc018865308e6)))))))) (q (q (q (q (q (q (w 0x12c02688368097 0x2dcc06880310ca6 0x5443478cb102de 0xf5c05f847301de) (w 0x14e01886530096 0x11434882dd0b91 0x13bc3c5862d00a2 0x28414083e900a6)) (q (w 0x12c41b803907ae 0x2dfa022c0310ca6 0x12e01886530062 0x30342da819f0305) (w 0x14e14082dc80a3 0x12bc02987bf0d21 0x40c07f8831181a 0x11434f819319aa))) (q (q (w 0x55441b81250b92 0x194c23980ef0096 0x6c408740538062 0x1a4c273836311de) (w 0x10ea037c0290bd6 0x1a445c583cd16f6 0x43434e806f1136 0x67c19586a300aa)) (q (w 0x494029817516e6 0x3bc0258155106e 0xc4329804508e6 0x1a3c0258837018a) (w 0x312025c0310ca6 0x20c2029c0310d1e 0x30345c08103140a 0x3bc0aa8837008a)))) (q (q (q (w 0x25e018865308e6 0xf3421d82df06b1 0x1bc44d86911716 0xd8c04b80ff0326) (w 0x494086869d0bd6 0x14c08d844502aa 0xe441b80ef08e6 0x1a4c27386530096)) (q (w 0xcac0c940538062 0x3032037c03116e6 0x1bc66a80ff0566 0x49402280530d46) (w 0x12c01c8155106e 0xc4329847301de 0x1a8c15c86928097 0x67c606805503b2))) (q (q (w 0x5cc34f8b7308ae 0x214008817b02da 0x114018869d0ca6 0x3bc2398c7d0096) (w 0x182a022c0310ca6 0xe2411d404b80fe 0x15627189ac80a7 0x1be06c822d1029)) (q (w 0x254122895d0161 0x149c61181ca812b 0x460188010812f 0x7d2055c529007d) (w 0x36d2058ccc10702 0x242c49d40bf8936 0x23c435440d19926 0xfa07cc26304ca))))) (q (q (q (q (w 0xa7c10c40ff931e 0x1a02081c42f04ea 0xd9401f410f9066 0x4963c6803e8243) (w 0x2c3c13d827d0741 0x4403e41518346 0x54e0088a0a80fb 0xa420aac3931205)) (q (w 0x17aa0b3c1bd10f2 0x64346416b812a 0x5de3de867082e3 0xda0bcc0110f59) (w 0xde53682d100e6 0x18ca0c1c32f11b9 0x76c368418791ea 0x576008815c8327))) (q (q (w 0xfa0cec19f007d 0x126c1eb419f8972 0x696256803e8347 0xfa0d8c4b1007d) (w 0x12a401f41cb895e 0x7c6008824e83b7 0xee2100c0110779 0x149401f42158022)) (q (w 0x86e265803e8433 0x14d210ec49b0671 0x441dd42258022 0x8b624d852a8457) (w 0xfa0d0c1a1007d 0x441244233899a 0x8fe00887968477 0x1ffa122c49b1001)))) (q (q (q (w 0x126c48642498936 0x95e4a0803e849f 0xfa12cc95b007d 0xa9c01f425b93b2) (w 0xa1600887728507 0xfa144c909007d 0x2abc01f428f934a 0xa9e289803e853f)) (q (w 0x26ba159c01118f1 0x4412342b98022 0xaee4b6803e848f 0xfa15fc353007d) (w 0x2f3c01f42cd953a 0xb563ba803e859f 0xfa16bcd13007d 0x342401f42dd867a))) (q (q (w 0xb8e00883f285bf 0xa82174c0110e95 0x126c51742a18936 0xbb624d88fc85d7) (w 0x36b217bc01112d5 0x360c01f42fb8936 0xbfe24d894485fb 0x72104c49b0411)) (q (w 0x44000401d8022 0xc3e24d87848003 0xca218ec01110e9 0x126c6b543218022) (w 0xcce31b803e8653 0xfa19bcd3f007d 0x7d401f41f983f2 0xce600888fe83eb)))))) (q (q (q (q (q (w 0xfa19dc01113d5 0x4416441ad835a 0x26600880988593 0xfa06fc0df007d) (w 0x126c41c432b8656 0xcfe24d8c68867b 0xfa163c2c7007d 0x78c01f41ab8356)) (q (w 0xd363f8803e83c7 0xfa196c32d007d 0x95401f41238246 0xd4e4b4803e84ab) (w 0xb2a0bfc17f007d 0x2a3401f42cb8022 0xab624d82ac86b7 0xfa1b2c0110b6d))) (q (q (w 0x1ec01f418d831a 0x36606c803e80f7 0x2d20cbc011032d 0x138401f40118022) (w 0x146028803e816b 0x25a037c06f007d 0x2c401f40978936 0xfe0b3803e8163)) (q (w 0x1bdc37a81110481 0x13a412641678cf6 0x1bd400c872c8483 0x5cc0b6800286cf) (w 0x5ce18e869082db 0x9321b8c2f90455 0x13ac0a94377867a 0x15c4231800a86f3)))) (q (q (q (w 0x2c00c865c86f7 0x5c433d437d8cde 0x112c3054171801e 0xcb21c0c69d0d22) (w 0x2702195c32b07b2 0xc4077869502ce 0x13ac004416781c2 0x25605b8094871b)) (q (w 0x90c5228471160d 0x13ac1bb42438146 0x9fc1688a20871f 0xe86275815c8727) (w 0xf1202bc0571959 0xe541db83a796a6 0x1d603a86a28753 0x111433f80b91759))) (q (q (w 0x6060c085548757 0x1bea025c04b0d29 0x8fa1d6c62100fe 0x2dc08243af840a) (w 0x4146578696820b 0x2a430b410582d6 0xb2c38143b18bee 0xccc12283768597)) (q (w 0x845c28469010a 0x1fdc5bf86530c5a 0xed623583748043 0x1c21dbcc411419) (w 0x318a038c27707c6 0x2e431643b9984e 0x1c21ddc0070c7a 0x30c4363407187c2))))) (w 0x26d40db8290877b 0x5d60ba816f12be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354878144609),(1,1026919682631073931),(3,9664806928),(4,1523798),(5,11677450286),(6,10537255051),(7,516155),(8,436897547668365329),(9,16711639219),(11,15436030049),(12,8389353535),(14,136355549855841),(15,704545),(16,105565666795584),(17,1139547611097399374),(19,639039),(22,990878239617589387),(23,932347938948300939),(24,193),(25,139103321940141),(26,626470203840308011042398773393),(27,544757698065592694810002825360),(29,563003285842821152),(30,1139547610023633080),(31,616566985868173859837609050226),(34,15502671918),(37,864776894657552411),(40,8892371100398601494642),(41,4612235507614672707613),(42,4612231017211802509374),(43,32341754312970040819064849),(45,136904768463029),(46,1035933475599663168),(50,131956428636249),(53,8264789916149141086255),(54,2474736252199820223822533220450344),(55,626472924034096136243490865266),(56,130857387729102),(58,9150593972439249518625),(59,9298280541962477576307),(61,75567051303468897700298866),(62,563017031550353499),(66,12885426239),(70,75264524673637914204815560),(72,8781686121363144245387),(73,1121528813870227632),(74,123151812403233),(75,626472622134502461034334617715),(76,1134960438250438688),(77,136351992471672),(78,1121528813870252208),(79,6419984899992422236206),(80,127008761233583),(85,16845856882),(86,85771571175457),(87,8265073695707525283873),(88,9335174013065318703218),(90,137454121607282),(93,12685058214),(94,1116994966531817529),(95,138554438533235),(96,1117023564572786895),(97,13020487818),(98,13020520586),(99,13020586122),(100,1859722),(101,72846267147479043204989104),(102,74962256325246109491937418),(103,13020536970),(104,62266321312731440001859626),(108,1139547609688113266),(111,12550291534),(113,626473226745130338876258680988),(114,16779190447),(115,113812004118673),(117,1121523314097250473),(120,126455515512999),(121,1080987069696835665),(124,132506252238926),(125,13423141001),(126,76171182000724101455937568),(127,16980492402),(129,614091105863399089378906620072),(130,123158188490785),(132,1908873),(133,5756032738067560767504),(135,139103590383674),(137,1085498366039531569),(142,138546787246155),(143,8412728721890346549405),(144,9335174029558261620850),(145,1139547609687761010),(146,9335178538107167719538),(148,126457663193152),(151,8301976199303757439023),(152,56219662807058773520629792),(155,56220363837385567313018912),(157,130855776837774),(160,9150670554527931424966),(162,1139536062601035915),(163,76170591209447962200899616),(164,1135020362305347662),(165,12483272827),(166,5276264236777292029994),(168,1135030815048302737),(169,531483586009358398),(170,626469599488092196013596082383),(174,64878904459323),(177,4169446089253156413457),(178,1035933479089356863),(179,1080990916645544026),(180,13087408144),(181,123158187483160),(182,8412526042863006523531),(184,16912957503),(185,62266763696777452650233873),(186,75264524642111066874454191),(187,9298239982625782726720),(188,4169256928723025199151),(190,1135009371148263485),(191,9335178522162302787698),(192,76473561164706486102229020),(193,309521886523486868736846815319),(194,123),(195,927820697336930319),(196,1876091),(198,9261130278809323151424),(199,74960263545384967711875098),(200,9187577558973267247304),(201,8855364976076176875535),(203,549504032906395695),(204,16108011631),(205,596759038582136555364144447682),(206,12148170866),(207,1099002567986659442),(208,12550824050),(209,1859699),(210,134705409581170),(211,355820107844632593),(212,8892402623948336414896),(213,102815813943410),(214,103366643630194),(215,75264524673637914204971184),(216,124808731189362),(217,1130560),(218,69519876230419213707763783),(220,76473745672688416541237442),(222,1121528813870252205),(223,9187505493130475708561),(226,71939498995799473604124814),(229,138003944464498),(230,8855274860648692310059),(231,132502896582795),(232,9298023757610289201184),(234,644073574545883183),(235,15369453691),(237,138005152817266),(238,8855365002463449587776),(240,1130499725147291790),(241,12617998450),(242,136352462536842),(244,436899196600541213),(245,9335174022963675021457),(246,623994323835348545162029948960),(247,4612167953620597448730),(248,292766964886405152),(249,9150666048179390709904),(250,1139547610090717298),(251,136904298848457),(252,1139547610090733682),(254,623994323613987603633131610144),(255,75264524673637914204815533),(256,53332220182560),(259,75264524628598619060584605),(260,837770697506103411),(263,16980418674),(264,4464643552723061112888),(266,53332488683552),(267,1130536013192208592),(268,16980598898),(269,139104933027954),(270,1728627),(271,69516998119449023671033870),(272,139100771729565),(274,563017030879117372),(276,76167639856523349068546080),(277,53332488618016),(278,138555310948467),(279,698111272918720540),(280,1080969475833340048),(281,136905641074802),(282,995357646566055968),(285,292768064666533920),(286,7600923335263932358715),(287,292766965087731744),(288,549502383840616510),(289,8412710712440176369819),(290,105561103163456),(291,292766964886405167),(292,1116998268691046464),(293,69822623928387930327318560),(294,67078129041470),(295,9298280537014675341427),(296,8781690634858309107850),(297,837755296960430113),(298,8781690619463871045746),(299,124258908332146),(300,15973441650),(301,1139540463198052466),(302,9298244511517264969931),(303,531481386784841807),(304,3948040130970780131357),(309,9150666051479267565736),(311,8412728728488221622417),(312,8781695141208057848014),(313,7711220964601677668431),(321,1139542662221308018),(322,67078129041467),(324,1126024166489366642),(325,9335079445721628819601),(326,4169446095851635728398),(327,1126034062429552754),(328,75264524642111064458494120),(329,9187564047073933918377),(330,8781686121363144261832),(331,136901748523174),(332,8486511148949247336539),(333,76171181937644017308524576),(335,1126024166220931186),(336,16643973235),(337,136903225057464),(338,47153420190272548759887888),(339,1130536011514323058),(340,1035951066443358295),(342,127005338001471),(343,1139543211977072834),(345,436899747497443360),(346,508942496047685664),(348,63229100089406),(349,134155586723954),(350,9298167932728326193248),(351,103366643761266),(352,102266326695994),(353,1071983720075149375),(354,126457730162826),(355,9187564043226246914162),(356,544988887400505376),(357,8264690849054047297583),(358,102816686588018),(359,1139547610761625714),(362,134154512982130),(363,1139547609687883890),(365,4464621025927757422624),(366,139103388999794),(367,137454121533554),(368,481935193277063238),(369,517972786858672175),(370,495439944778039310),(371,4058747614811778531342),(372,292764765259038737),(373,15436013683),(374,85769893863452),(375,56630755123263),(376,123708951314577),(379,549505682375499838),(381,136354877857907),(382,1139547610090504306),(383,1040433780853383283),(386,8744238626131537256495),(387,132502896591017),(388,130855843946574),(391,8781690634856966725747),(395,1121528813870399654),(396,9187491977384999534737),(397,544992185599647769),(398,436899746691678225),(399,3947959048583220944910),(400,517974436394754110),(404,1044962120431878259),(405,136905372377202),(406,136904365744242),(408,9187505493132019597506),(409,102815746965618),(410,1736915),(411,9224398956537406881906),(412,292764765258981393),(413,436896997979717657),(414,1007731),(415,9298280537012527595635),(416,72543814182980978945556527),(417,4353949571983558238287),(420,56630755123279),(422,137454322860146),(423,139104396042427),(424,127008761299119),(425,76473745596093685287944306),(426,105560834506816),(427,481935193411149850),(428,64877092331590),(429,139104396042354),(434,549504033309048879),(435,16912302143),(436,136904701657257),(440,114905475416096),(442,75264524673637914204905678),(443,64878904459326),(444,4243233072146943696958),(445,11677851755),(446,16912859182),(448,62266763962507974419152955),(449,9334926302440758395018),(453,9298023790046486437952),(454,12483223667),(455,63229301284926),(456,6419975880147105972256),(457,564567156656573059497762988186),(458,9187505493131415535773),(460,623997344747949569275357003930),(461,9335079443521531822237),(462,138553834864861),(463,76473782494109624274878620),(464,63229301284923),(465,12885418031),(466,136905372786883),(467,8412728726288862822557),(468,9187505493131348426909),(469,8265006138414580326433),(470,1116978477548396571),(471,851216067660742688),(472,125904550895649),(473,589329282578656980075942346920),(474,9187564043226314383566),(475,71939683476728467378503822),(476,1117015860608458839),(477,1008911879312064545),(478,123159127466062),(479,131956832059503),(488,9150666055327893946506),(492,1884387),(493,8781686126311013736652),(507,8121040985),(509,1080969471201894458),(515,136354543042760),(524,1121528813870096557),(536,1080943082922844193),(540,486447588594638895),(549,4612167953620597694493),(574,16107815023),(577,9335174022963675128002),(579,139103724593327),(612,16711983320),(632,37783396511001936975593504),(635,481918149437284378),(686,76171181937670412097519674),(693,132507124932816),(717,11745312907),(718,833228057832972320),(721,1080969473349263407),(722,15436169318),(723,8892357587952331268290),(727,16107257968),(732,481918149437308975),(733,16644128888),(734,1130602),(741,562985691509096496),(754,1130520),(764,9297780563230612717600),(770,16040878255),(787,11678072878),(789,12483379258),(790,12886032448),(791,1035941176878358592),(793,13825556558),(796,508960090113040416),(797,15436726383),(798,15033516128),(800,806203161198420015),(803,563003285842886688),(806,1071983169044177035),(807,1135006073687965820),(825,1035951073422860384),(831,123157785567328),(929,1026942225639678146),(931,132505715466441),(932,131956831797359),(934,106665178685611),(939,614090803816416130059610947782),(942,1121530463808970936),(945,105564793724952),(946,1080949679992873053),(950,1523835),(951,16644882551),(956,102266258858047),(958,3948067152569081397327),(961,12550627356),(964,127558852821167),(967,132506252411087),(969,1130582),(970,138548062683182),(974,16912957563),(978,1130586),(979,9298239979325233831994),(980,16912564348),(986,9335079445721964413122),(991,16778911919),(992,124806650757288),(993,8412728724089973891266),(997,139105000005852),(998,138555109113975),(1002,136354475204704),(1004,13893066891),(1006,123158188392481),(1008,9187564043226247192749),(1009,98967590600790),(1011,139105000005820),(1012,136351925067834),(1014,16980492475),(1015,12550791307),(1017,137451504287883),(1019,105562713473088),(1021,12550627418),(1022,136351924822074),(1025,8265069192107898028065),(1028,76473745654665222408388792),(1029,4501523518525920698394),(1031,85767947296801),(1032,1035926881885814886),(1036,9187519003930163273897),(1046,8781686120812851085450),(1048,127558852591791),(1051,127005338452110),(1056,8486340029205837258813),(1059,414381198463688733),(1060,927847083804196911),(1062,105560230600737),(1063,8892357563211104788625),(1071,16711983288),(1073,16107552879),(1074,3947959051882494025745),(1075,123152752181295),(1076,123156980162656),(1077,138553498763357),(1078,12483379323),(1080,4611978786491785805853),(1081,43525941669562376266309664),(1083,7084382987553988771984),(1085,132506655146153),(1087,13892968586),(1089,1126002723596443802),(1090,1026923531391565992),(1091,131955220668463),(1092,1139548160516661309),(1093,1008882187195654169),(1094,563012083009683516),(1095,8781487944834846146698),(1096,5050916748227246654317405447618592),(1098,7600923328665922953231),(1102,13825335386),(1104,123155033882652),(1105,1008911881324986431),(1113,563003285842771994),(1118,1085491220020134095),(1119,13892706350),(1121,1080959577744744497),(1123,1080943079768596527),(1124,7084252354570109820987),(1132,1134986277444886544),(1136,7084387452663326171179),(1145,15101296841),(1148,114358941212808),(1157,481939042305957930),(1159,10335953035),(1162,16644841677),(1166,36876480731318336772235290),(1168,11946737721),(1169,123159127646304),(1176,837768498281513018),(1178,14564311239),(1196,549504033309073455),(1199,1121528813870317752),(1201,8597218680074145185934),(1207,13892796561),(1208,1116978477884440669),(1209,1135039612752502985),(1214,138552290541679),(1215,126455716888743),(1218,545000431936913433),(1222,4612122903329330561053),(1238,563014832191529022),(1242,1121530463808970968),(1247,1080992019110232231),(1249,13892821131),(1251,414381198463688730),(1252,4612194978517701885969),(1253,131956831346800),(1257,1135039611141693582),(1259,6419953385241129238587),(1263,941311152100073486),(1273,562999986166915101),(1274,4612231017210325721117),(1275,136905574113449),(1277,4612122903329330561056),(1278,13892796462),(1279,4612194984015663161404),(1280,9224214307853307166858),(1282,109409326530647),(1283,8375384821547146109007),(1288,16779190503),(1290,1071971074416672966),(1291,16779108559),(1292,623997044324460250020454170818),(1296,990908476791406732),(1300,1022375945392742442),(1302,990895282651758619),(1304,95669055742095),(1308,76171514199764864455123152),(1322,138545579434077),(1335,8412728729037172129949),(1336,436899197540114461),(1371,139104932921525),(1375,136904768684201),(1381,4612122903329330552849),(1389,1135039612752437449),(1392,9335174029561080512725),(1395,1121528814004191399),(1403,1777875),(1407,12550643854),(1411,15436816583),(1415,123709823770769),(1421,66498447057536491931697290),(1423,123155772424285),(1431,1126002722589696154),(1432,35667554925223303646330918),(1433,8781487944834846253198),(1434,4612194960923368357905),(1435,1080981022584717456),(1436,1071963375687286922),(1437,13893132463),(1439,67707557569739948162424879),(1441,136349106495504),(1445,1116991675178483831),(1446,106664977285258),(1448,1085493967926673583),(1455,8781523974182225133723),(1457,15638249671),(1463,4612194984015260295197),(1465,864790096045736000),(1473,1085474174569652390),(1474,105565666893888),(1477,1071983720075477158),(1479,1071958978312134825),(1480,34760196392146287500435482),(1481,1810643),(1486,138553566240924),(1488,126454307151900),(1492,1026919682966642856),(1500,11745222672),(1505,837755300987248698),(1507,16175194339),(1514,932353986262057098),(1522,8412728724089973784721),(1529,481935193277063182),(1538,13825335343),(1542,127005942497455),(1543,75868581678501767857897666),(1548,136348703596631),(1550,13020627082),(1554,136354474958935),(1555,16644833369),(1563,123152416579671),(1566,1071953480082833547),(1574,292188609947429303471884066854),(1579,16779108527),(1582,15034163405),(1583,14161338506),(1584,562985691509030944),(1585,63228026224727),(1586,517963990832963654),(1589,4501419935184466886730),(1592,4058576456583313965070),(1597,136904432885932),(1599,113262180917326),(1603,8781717634463827353766),(1613,15435948079),(1617,132507124932784),(1618,1026919682631073959),(1620,9298194954321929101383),(1622,481917598943272974),(1624,74962256325246109491724454),(1628,11745337483),(1639,12483256435),(1654,11745312913),(1656,10537279627),(1658,562985691509096480),(1662,123709555335313),(1665,11745222742),(1666,1080966172666880043),(1680,136353267245134),(1683,15436013674),(1685,4169256928722756698144),(1691,9187564041576979857602),(1700,4612194960923368480800),(1705,37783101309053013278023727),(1711,138546787393625),(1712,132506252443793),(1725,15436013658),(1726,138553901154423),(1728,106664977211547),(1730,16643973210),(1731,136349911801884),(1737,136355548946544),(1738,1080949679992872993),(1743,4612194978517702271008),(1760,8855000158666092044320),(1761,4501487472134567878682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c0ec8c7b0765 0xa0404f41b780e2 0x41c336832906c6 0x1d8c32d81df01da) (w 0x189a04fc0310016 0x27e331809f028a 0x25c059820503e1 0x74c48785c51186)) (q (w 0x21c07682970cda 0x27c3138763028a 0x2c3298663069e 0x93204bc4870062) (w 0x1fbc43f409f88ae 0x74e0d18b8a820f 0x41e0778473020e 0x1de046837500ed))) (q (q (w 0x23604b810706f9 0x25e0be88c90d49 0x31aa0f8cc630de1 0x1c6c29387cb06fe) (w 0x1bc400c832f056e 0x1a0415d87e30e1e 0xf840078567004e 0x36c06e80d707ce)) (q (w 0x1efc0a986ca8653 0x193a1bac70f0a4e 0xbac22f837500fa 0x3743c4870f1022) (w 0x1bc41f180db01ae 0xf841f382bb067a 0x1f4171800a80fb 0x37406d87e30652)))) (q (q (q (w 0xf841f382bb01ae 0x7c43f1407d8e1e 0xd7406b80dd01b6 0x60438d41f18992) (w 0x9dc102820d0416 0x31a0c0c3e507ce 0x1cc01b819f005a 0xf8406e83c7066a)) (q (w 0x1ad413e80db07ce 0x185c1d88870805b 0x36c06e80d716e6 0x223438940378652) (w 0xb41bf83c10ad6 0x8e42bb870f006e 0x7c4107828f0c9e 0xf84264885f0392))) (q (q (w 0x1a040c0827d07ce 0x37406d8b7300fa 0x6d4170402d81ae 0xc4417c86cb00e2) (w 0x1f8c1f283e30922 0xde06b80dd01b6 0x1c3c01b89ad0e25 0x83c147864f0aee)) (q (w 0xca413e83e707c2 0x36c06e80d70de2 0x1c4c22b832080e3 0x1f8c3788329006e) (w 0x35c06d8b4b00e2 0x8da01bc02d01ba 0x3742a787cb072e 0x1ce1f280db07ce))))) (q (q (q (q (w 0x1c4c1e7846b0e19 0x1cc32780550306 0x1bc419480370aee 0x36c5a580710fc6) (w 0xb438c80dd01ae 0x932016c07d03ae 0x1e2438640378652 0xb6016870e80ab)) (q (w 0xda038c45f0e1d 0x2e42ea40378312 0x328c17c817b0076 0xf941f1846f0922) (w 0x193c01686ff16e6 0x1bc406e80db01ae 0x1f61bd870e80e7 0x93c1ae80950c8d))) (q (q (w 0x1f401b84e30e32 0x1bfc5b983e304fa 0x36c06b864f005a 0xaec03986f101ba) (w 0x185a04ac3e707c2 0x263415b89c7145a 0x1bc41ce870f070a 0x193c5b9802d0dfe)) (q (w 0x2e606e80db01ae 0x2dcc10686410699 0x60606d80dd01ae 0xc5402f80b90d95) (w 0x124465181590316 0x1a0411c83e507c6 0x37406d80d7012a 0x604340405f80e6)))) (q (q (q (w 0x2e41e780d08173 0x11b438788110222 0x2c02f857708d6 0x193c04a868100e6) (w 0xca406d80dd01ae 0x1ce27586de80bf 0x2560c48329049a 0x39400585b90e1d)) (q (w 0xd343f38195040a 0x17c19480950432 0x149c113839e812b 0x9ec04a8681021e) (w 0x17e02f802d04fa 0xf84038805500f9 0xda02fc05f07c6 0x17c389845d09d6))) (q (q (w 0x1a0201bc3290016 0x1c3c22b820f02ba 0x152038c05f0e26 0xf8c1f0807109d2) (w 0xdc36f4055841e 0x1bc201bc20f00aa 0x1c4c01686ff13fe 0xdc327820d00be)) (q (w 0x36c06e80d716e6 0xaea016c70f0d02 0xb41f383e100e6 0xca404f870e805b) (w 0xb402f87130312 0x5f4338402d8062 0xbe401d4037812e 0x1c0c656867c80ab)))))) (q (q (q (q (q (w 0x1c663087cc80bf 0x1ce27681ed0d35 0xcd413a83450321 0xf640cf407d95ee) (w 0x25e016827e812b 0x1f0a04fc02d0f69 0xb43ab40b9805a 0x35e01685a681a3)) (q (w 0x28e206dc02d0661 0xb400140dd805a 0x43e0168a188007 0xe6a0aec02d0e85) (w 0xb45f2417d805a 0x62601688848303 0x213a0c8c02d0729 0xb45374195805a))) (q (q (w 0x6d60168336833f 0x9ba0ebc02d0515 0xb40a241ed805a 0x7c60168ba8828b) (w 0x120a107c02d1949 0xb41a94227805a 0x66e016819a846f 0x7120dfc02d037d)) (q (w 0xb414841c5805a 0x47e016811e8473 0x34da01ac02d0069 0xb4037424f805a) (w 0x7ae01681ea80df 0x142081c02d0205 0xb401f4051805a 0x81e0168206807f)))) (q (q (q (w 0x5b20aac02d02a9 0xb4121416d805a 0x9be01683928487 0xea213ac02d074d) (w 0xb41db4277805a 0xb6016817484f7 0xf3414e883113ad 0x140c1a381f9012e)) (q (w 0x3c381821b0d66 0xb5c16782d3087a 0x321c105839082eb 0x3c0188697020a) (w 0xfe41fa86150cfa 0x4840be80970512 0x5d420d84210e0a 0xb4c33e82190d66))) (q (q (w 0x36204bc2d7059e 0x315a090c35d06fe 0x5541e141758432 0x9f6276800882fb) (w 0x2140a9869b03ce 0x79e678862c82a7 0x148c42388891b85 0xadc10c804b0c16)) (q (w 0xc1416c83810d4a 0x3c01883fa84ff 0xa463fe82ee8517 0xa760918b9303e9) (w 0x1de423982ad01fd 0xd5a15dc031010a 0xf6414e867b065e 0xaec16080790d0a))))) (q (q (q (q (w 0x2404287791262 0xbf214ec031001e 0x1a141ec867b123a 0x159c16082bb00f2) (w 0x240428779004e 0xa740ec8031001e 0x20dc1778682853b 0x243fe862b004a)) (q (w 0x3c04287790582 0x1de416080a30062 0xa740078031010a 0x2f410840a382e2) (w 0x2142b6800f0d16 0xa0c0fc40bd8062 0xab40ba81708423 0xa7601880850ef2))) (q (q (w 0x77c10480b102e1 0xc404287790146 0x3c14880088163 0xc1c0e780c482e3) (w 0x1de400780a30cea 0x1a0a0e7c031010a 0x2143bc8473017a 0x28c01881df0ffa)) (q (w 0x28c1458b8f001e 0x2f601880850ef2 0xa7434180b102e1 0x1f40b840b1801e) (w 0x2c40e7800f0d06 0xbfc0d882c2801f 0x2f40078473181a 0x28c07480b1039e)))) (q (q (q (w 0x3e01880850ef2 0x3b4042c14506f9 0xe8c0d082cd181a 0xc40078267183a) (w 0x21431340a3843a 0xc41d1808d01a6 0x83a042c2ad001e 0x21c0dd8b2f0232)) (q (w 0x3034076862703c6 0xb540d082cd0156 0xc41d180a3010a 0x2cc43334085801e) (w 0x196c14385710ada 0x21401883a30cca 0x1d8a051c0e1004e 0x28c14b866d130a))) (q (q (w 0x196c143800f0ada 0x21401883a30cca 0xc40b240a3804e 0x95a051c0a3010a) (w 0x1e4c2d285bd189a 0x9c2b8856d18be 0x21400783d901c2 0x32a459887248163)) (q (w 0x15c42b680190dd6 0x1b6205ec02705b2 0xd9c05e86f3189a 0x2c408d81450666) (w 0x3c01385710ada 0x28c07480e1010a 0xcbc1ab86b88163 0x317c3c98c1d04ae))))))) (q (q (q (q (q (q (w 0x1e404387fb0192 0x1692058c00f0162 0x26c3c985e50636 0x3c14b8085010e) (w 0x318c35840858162 0xa5c06387931832 0x2c40e3800f059a 0x21605180850b36)) (q (w 0x1ea429383430169 0x15b406487fb0032 0x26e0078087004e 0x2340198b911145) (w 0x19941be865d0c0e 0x3c04180790746 0x1692051c09b0062 0x9c16c80c906a2))) (q (q (w 0x26c051800f010e 0x2ac06480b48137 0x1e4c00780870136 0x80a04dc00f010e) (w 0x70c0e0874d03c2 0x196c356809b001e 0x340c01880850746 0x28e01883a30cb6)) (q (w 0x2c6007811b0355 0x16941e7890b0f49 0x41c08680270b7a 0x2c6058800f0236) (w 0x199200cc0190f49 0x9c2b680bd84be 0xc43b183630746 0x28a432e40d38146)))) (q (q (q (w 0xe8c3338027016a 0x34c046800f0062 0x46400181df0cda 0xe8c2bb88830c4e) (w 0x214086809b001e 0x281412a40d38062 0x23405588830006 0x214051809b0ada)) (q (w 0xe8c007811901a6 0xd8c05e80b10062 0x1d8c05180270ada 0x9e05880310746) (w 0x19b40ef81d90005 0xc41d18119004e 0x189c0588085001e 0x9e05880310746))) (q (q (w 0xe8c101852706f9 0x9c0e0800f0062 0x80a051c0850136 0x3c01380850382) (w 0x643ca409b8136 0x55c02680310746 0x28c04d85770a4e 0x2140e1800f004e)) (q (w 0x93200cc379001f 0x21631d8027801e 0x1b204dc2a90dc1 0x3c11f823b01ea) (w 0x28e00782b880db 0x852058c199004d 0xcea05ec7651b2a 0x19405e40d381e6))))) (q (q (q (q (w 0x86409240bd8e0a 0x3d6007813c81e7 0x4fa083c00f0271 0x3c11d4125801e) (w 0x4f600788908273 0x26b2005c00f0015 0x3c17b413f801e 0x5960078d2a82af)) (q (w 0xd920b8c00f0495 0x3c0cb4199801e 0x5e60078178832f 0xdda0d5c00f0481) (w 0x3c1c741bb801e 0x71e23e8026801f 0x5fa0e7c0ab18ad 0x2ac05a417f8432))) (q (q (w 0x6ae22f81aa816b 0x6ba0f0c03103cd 0x81c12741af88d6 0x556238815483cf) (w 0x792103c4e90685 0x11ac0ff41e58062 0x60e273818283ff 0xf420bec47102f9)) (q (w 0x13ac01342098062 0x8ee3b68026843b 0xb92120c469004d 0x4e2125c0f507d6) (w 0x72409c424d840a 0x2ac3f987a884ab 0x7141e3425f8342 0xa1e6028026838b)))) (q (q (q (w 0x1a72145c2eb004d 0x116c2d7429191c2 0x614013429d8c66 0x18ac43682848553) (w 0x16942768792850b 0xb9a15cc027055b 0xcf414342bb88ca 0x71e3b681c68583)) (q (w 0x9a161c887004d 0x90440142cf8756 0x1724053860a85a7 0x9fc34e40a7815a) (w 0x19c080801485ab 0x2cc338401580c6 0x53c00540678b8e 0x53e0bd800a8203))) (q (q (w 0x2a0bdc0311099 0x454005416f82de 0xb8615081ba822b 0x2a171c2a1004d) (w 0x139c01340eb81d6 0x5e60e4817885cb 0x1caa135c30f04d5 0x1b2051c7230146)) (q (w 0x73407a406d82b6 0xdc09c40f5824a 0x11402880ff0392 0x7a092c13508d6) (w 0x524278415b85ca 0xd7c00441498dae 0x9ae135800a839b 0x223a050c0a10015)))))) (q (q (q (q (q (w 0x2a014c8370052 0x11c407f42e788e6 0xbde237800a85df 0xaea072c0e50015) (w 0xb443b42bb856e 0x7fc1da809d12be 0xb620d846b04e2 0xfe2358293007d)) (q (w 0x21ac01b813d0579 0x7fe10e8008827b 0x7d2138c1a30f11 0x116c382429387b2) (w 0x98c06842fd8d8e 0x21a2136c26904da 0x2c20bdc37b02f6 0xc0401d42ff8eda))) (q (q (w 0x18e4090822a8077 0x33606480cc8243 0x62a074c0e90015 0x46c005418b826a) (w 0x3be077800a8237 0x2a115c1350e91 0x11c005404d809a 0x50e0a1800a808f)) (q (w 0x2a180c13508ed 0x45c005430588ea 0xc6e09a8862822f 0x21da078c13501e1) (w 0x18140054321826a 0xcbe59c800a8653 0x2a198cb3b0015 0x2e0c005433596be)))) (q (q (q (w 0xcee5dc800a866f 0x2b9a1a1cc3d0015 0x2d440054345826a 0xd3641b800a868f) (w 0x2a162c2c50015 0x4d4518435392c6 0xc1e183800a86af 0xe0a1b2c59b0015)) (q (w 0x4d44bf4367826a 0xdde09a8a0086eb 0x2a1bcc8190015 0x2f54005437b99da) (w 0x73e0e7800a86fb 0x2a017c02f0015 0xd440054381981a 0xe0e65c800a86a3))) (q (q (w 0x2a028c0510015 0x9ec005438f8e9a 0x5b60b6800a84f7 0x2a1c8cb330015) (w 0x9c4005417582ea 0x4d609a817a84e3 0x2a092c1250015 0x18ec11d400b8052)) (q (w 0x15e02c80568053 0x92a02cc7c11715 0x26c323417b8082 0x1a7c16d86908137) (w 0x1a1a125c6a30d2e 0x3f434b42db8332 0x19c413b825281fb 0x9a1c9c0310cea))))) (q (q (q (q (w 0x4fc34e4395999e 0xc6c013439b8d3e 0x19d40c88252873b 0x81411a82d6873f) (w 0xe5c4794235856a 0x180a0f9c0ad03e6 0x22321cbc5e10166 0xdc3058dc3011e)) (q (w 0x1872047c0310d4a 0x1caa1d1c5fd0152 0x19c2f443a7832e 0xea60258dc280cf) (w 0xbdc191814f0351 0xe7c139867a829f 0x7c34286830cee 0x2cc2fd41a98726))) (q (q (w 0xbe404c42738bb2 0x32406183168133 0x1c040ab8708873f 0xeae1c889fc82af) (w 0xc14162864d06c9 0x3bc45f83aa86cb 0xdf21b2c30506ca 0x8921bec305105a)) (q (w 0x68c13543ab8712 0x71618881c484d7 0x1f72148c0310521 0x61416543b19142) (w 0x17e035805e8597 0x1ae1b28c9b0551 0x6641b243b38ede 0x6141ce8364876b)))) (q (q (q (w 0x186c4e181e4873b 0x1ae40e682b3070e 0x6141b281970dea 0x7360c28365074e) (w 0xd940e68867004d 0xe1e15081cd830a 0xbd21a0c0310681 0x191a1d3c04f140a)) (q (w 0x3fc3e68d85184e 0x11c41c381cd0faa 0x270c06141cd8766 0xf34305830f1962) (w 0x1a54352818313ea 0x11c413681850062 0x55458741838766 0x60c08385a3025e))) (q (q (w 0xd9418d80310522 0xc3c65880e10012 0x4be1d981a308e2 0x6141b189590bf9) (w 0x34418682f482ab 0x55463240d188e2 0x3d401c80d10502 0x3840b382db025e)) (q (w 0xd9418d8cb10012 0x68c1878185039a 0x1a12068c3b308e2 0x319437a40f5832e) (w 0x2854140802708c6 0x1d1c004837304f2 0x15e4116817d06ba 0x11c41b280d10622)))))))) (q (q (q (q (q (q (q (w 0x3461d98185039a 0x21ca097c3a90d39 0x1cb402982b105e2 0x9c23186f50c36) (w 0x47c01b80f5025e 0xe7418880f912e6 0xc40c280d101fe 0xecc238836505b2)) (q (w 0x118c1544053839a 0x14e1b280530e56 0x34602984e70011 0xa840b080ff00e1) (w 0x3182038c4710e62 0x8344b882250226 0x3fc15387cd023e 0x1c418885790542))) (q (q (w 0x34434586a30d7e 0xc40e680530ac2 0x14e1d9847106ca 0x1c605781e10209) (w 0x2be23889c30199 0x8240f283150611 0xb6408289c30776 0x6140ad40cd88e2)) (q (w 0x34602983650636 0x1a8c31080a90c01 0xc413680af01a2 0x2be1d9805308e2) (w 0x3e40e2804f03c9 0x11c402980cd015e 0x14e16c80310766 0x2be1b2822b0475)))) (q (q (q (w 0x2b82066c76d0769 0x362068c219053e 0xa3a06ccaf71726 0x86c10c828307b2) (w 0xad2089c2ef01eb 0x3440fc412f806e 0xe601c82f281a3 0x6f420c81b90aa9)) (q (w 0xbca0aac20f0892 0xe4638415b84ba 0x24c185815904ba 0x1c9a01cc41b08da) (w 0x1db4066871f0356 0x344029409385d6 0xc413e869a819b 0x9f434140d1815e))) (q (q (w 0xa644464167815e 0x35f46bd84ed041a 0x59c00489cb1a4e 0x2bc04983d9019a) (w 0xe341ce40af81a2 0x2bc23880ff019b 0xc414d862a815f 0xdc02584f681a3)) (q (w 0x1a544e485c903c2 0x1a7c34e86970d4a 0xd9405780310ce2 0xe14678855c82cf) (w 0xc4346867b026e 0x188c6788228826f 0x318437e8d5f14e2 0x4de1b28161026e))))) (q (q (q (q (w 0x83438884eb00d9 0x1a1c3998d0513f6 0x241b2876d026e 0x3441ce816703fa) (w 0xf6a036c365015e 0xd7410082f918ba 0x11b402982d90046 0x66c0aa40af80da)) (q (w 0xe9418b8369156e 0x1d1c0d180af0836 0x11b416c802301fe 0x2fa011c05300da) (w 0x2be011806d08da 0x1a5431680550121 0x2b2c2eb40558d4a 0x1a0c2d28091062a))) (q (q (w 0x15403584ed1afa 0x11b42bc82a70062 0x8c057800906ca 0xe941cf405580da) (w 0x2be236815a80d7 0x8c035804f0132 0x1b402a80090836 0xb2c33e402380a6)) (q (w 0x1c0413e83650046 0x2cfc04e404f8046 0x384083405582b2 0x1d7204cc1a3062e) (w 0x91c08781c90466 0x3fc385820d0072 0x44402780550132 0x1acc34b870310ce)))) (q (q (q (w 0x1b423680230cfa 0x8e02983650062 0x44c00480730475 0xd94018822b0126) (w 0x8b201cc02300a6 0x15e416c80f9055e 0x13e011803908da 0x22f41ba85011699)) (q (w 0x24460780cb04ba 0x15e407f82a7052a 0x11b407c8311009e 0x8c1b282d90072) (w 0xdc1d5403980a6 0x1a5413b843f0c16 0x1a3c34f86a50d3a 0x13e029876d0062))) (q (q (w 0x1a3413b8bc30ab9 0x11c407f80310cea 0x14c0118039019a 0xdc0b8804e80ab) (w 0x11c406680ff04ee 0xc402980230072 0xac417888c680db 0x1bdc30e89f318c2)) (q (w 0xd9413b806d0e66 0x11c406680ff009e 0x15401180530072 0x584088814c80db) (w 0x1b435d86b90276 0x15a407f804f00aa 0x8c1b280cd073a 0x3582027c03908e2)))))) (q (q (q (q (q (w 0xda42bc818b042e 0x11c41b280310346 0xc4404e87e10836 0x13c02980390046) (w 0x28440ed831680ab 0xc840c5875d01ee 0x15401f819b1ac2 0xc4420d87e1013a)) (q (w 0x11c40fb804f01f2 0xb6401880230072 0x25ba011c05306ca 0x270c1dd863d045e) (w 0xe608280710116 0xfe13b81510159 0x1a7413b8227011d 0xe41c9868f0d3e))) (q (q (w 0xc4029876d0046 0x2cc2f2404f86ca 0x994178816900ab 0x44c027803f000a) (w 0x14c0188039019a 0x374607403f8046 0x1e3c127857906de 0x11b407c8311055e)) (q (w 0x14c0118039007e 0x9aa011c03105b2 0x11f40ff403f85ce 0x8fa027c76d0046) (w 0x8c0188677047a 0x1a8c09080fc80a7 0x774004820106be 0x13c01180310d22)))) (q (q (q (w 0x1c6098868c80db 0x72039c6391a41 0x9a047c04f02ea 0x23c3ce8c2500e6) (w 0x1ce004802308fa 0x1b32047c0d90525 0x13b46be8d7b1b3e 0x23c004802305fe)) (q (w 0x3aa049c04f00e6 0x7c413d807b126a 0x6740d881a50396 0xd3408b8c7b0702) (w 0x2e2c064804d0686 0x24c03dc2e701de 0x1ce027802300e6 0x1a4434a81530d39))) (q (q (w 0x24e01180310ce2 0x8c36684ed0331 0x8c16140998eda 0x35f46308682813b) (w 0x26411a809d09da 0x743b6809302c2 0x76039804f0012 0x7842d18895063d)) (q (w 0x1a7434a809984fe 0x8c01886710d22 0x5fc4fb8236813b 0x352436b821b0246) (w 0x584011867700a6 0x1a4404c867080a7 0x26634e80310046 0x34840118c7f12b1))))) (q (q (q (q (w 0x309431c40bf8046 0x1cc0368009017e 0xdfc1de8214817f 0x13c00e802300a6) (w 0x7605f807300da 0x357a029c23500e1 0x14c11a86391a92 0x1cc03680bf003a)) (q (w 0x98437b401d809e 0x1c9c0698cf10c3a 0x1b4400485af0bfa 0x76011801d0d0e) (w 0x13b4385813f0e05 0x55c3808009011e 0x8c17e804f0cfe 0x51a029c01d0e0a))) (q (q (w 0x18f41a1815901fe 0x1a5c33e82e701de 0x14c027801d0062 0x7433f834080db) (w 0x1c600e87d500da 0xc434b83af012d 0x13c6a4870b0cfa 0x1b40b080530cfa)) (q (w 0xc400e86970e0a 0xd0c2d7401d80e2 0x1e94103863280a7 0xefc175823a80db) (w 0xe0c0f240718046 0x1a6155806880e7 0xbfa047cb350549 0x3ec08040978ede)))) (q (q (q (w 0x6c0128b9d00c2 0x22030c04d06f6 0x1e9431985a50efa 0xe0c0c882f90b7a) (w 0x95460e40bf8046 0x2fc07a8177006e 0x7404b80710062 0xc43d381768193)) (q (w 0x1860b680608197 0x13b4366808f1395 0x1840048d271afa 0xc40bb83d9065a) (w 0x2fc01180f50196 0x74038809705fe 0x1415640618192 0xad2030c2ff00c2))) (q (q (w 0x272c276869b1082 0x18401881bf0012 0x23e00e809705fe 0x1a0c2e3830302f5) (w 0x87a064c0230cee 0xc42d180c90082 0x23c2eb83bf00c2 0x8c17f827d0d9a)) (q (w 0x23e17f827d0e3e 0x1aec156886d12b1 0x18404780050d1e 0x11c1c840618062) (w 0x23e07782e706f6 0xfc03040c980c2 0x32e01181c6807f 0x784066c2d50d29))))))) (q (q (q (q (q (q (w 0x2d0c59a87cc81a3 0x32401f80ff0fd2 0x18417380cb008a 0x1a5201fc0cb1b26) (w 0xfc01882490132 0xd46c340998196 0xad43e682050416 0xfc04c87e91a92)) (q (w 0x1caa01ac01d0196 0x3262738041063e 0xd40048d211686 0x8c04c81610fd2) (w 0x32c6c9803f0196 0x81416b8036806b 0xc401b809f0062 0x224012834c807f))) (q (q (w 0x592023c37b008e 0x8cc0b085070392 0xc4037831902ee 0x13c01a81bf008e) (w 0x5da044c061003a 0x7b401f809f056a 0x11c044836d06de 0xd40308031037e)) (q (w 0x1a7201fc04f003a 0x19c434885c902c6 0x1ea023c0230062 0x1674151407b8046) (w 0x11c0c883c5033e 0x18401a804f00f6 0x11c097803f003a 0xd403d803100de)))) (q (q (q (w 0x7401f8061009e 0x27dc05d8236807f 0x27c09182d707fe 0x2260fc821b01fe) (w 0x9bc040859d1839 0x224097819f023e 0xfc1b6836f013a 0x74018804f00f6)) (q (w 0x22201fc03500c2 0x10f41bf825b11e6 0x112c21c88470e66 0x94393834d056e) (w 0x16bc2758043121e 0x6fc30e86f70012 0x1a1c01a80cb00c2 0xfc01186d1003a))) (q (q (w 0x2c1c8802a804b 0x16402681f1025a 0x14c11885af06f2 0x8c01882e701de) (w 0xfc00e803500c2 0xc7c393400b804a 0x9400585a30326 0xc401f86870da2)) (q (w 0x139c4ac400b8046 0x1a3c35f86ad10da 0x98c05086bb0062 0x184005800504d2) (w 0x7d410686c0803b 0x244ac84eb056a 0x1aec050801d0eda 0x99c131868f0cea))))) (q (q (q (q (w 0xc4030800b04d2 0x7667881e48017 0x74012c0310209 0x13ac1ca402b8016) (w 0x221c10e801e806b 0x25c3b68023011e 0x344348403f8016 0x23c01180310ce2)) (q (w 0xaac47c81e4809b 0x75c141818106e6 0xeb44b8818e809f 0x9c2738d210f9a) (w 0x134129880f009e 0x23c443876d007e 0x7c011801d0056 0xb3a015c00b012e))) (q (q (w 0x200c03a845b09ce 0x2c00f80230062 0x1cc056403f8056 0xd400f404f808a) (w 0x14e0a58026806b 0x139c5a180b30c01 0x7cc1cb805300b3 0xfc0278887008e)) (q (w 0x7c01180970056 0x741d1402b8016 0xc4015869f0862 0x2dc1d8402b8016) (w 0x5ac082808b03c2 0x1a7a01fc0310fba 0x60403140538746 0x1414283810906da)))) (q (q (q (w 0x6045ce801480c3 0x6c03082330436 0x6fc60e8043121e 0x8cc27f8318802b) (w 0x1f40e080948037 0xfc03880150036 0x5da00dc00b0056 0xdc01a801502f2)) (q (w 0x6c047888703d6 0x8c01881bf00a6 0x56005802b007e 0x67c1688d811441) (w 0x64459b82a3064e 0xd6218869e8037 0x2740d485cb072d 0x6c0e483d90422))) (q (q (w 0x8c03880bf0b46 0x54005802b007e 0xc403340538062 0xe0c06781b680c3) (w 0x61c656406385ce 0x19c0ea800c80cf 0x18c2d1804704e6 0xd4011801b00a6)) (q (w 0xac01f80610062 0x17aa006c00b002a 0x3400dc0ad014e 0x360058031002a) (w 0x2c00f84e70195 0xae200ac00d0d7e 0x354c35c402b800a 0x2841d081f50d82)))))) (q (q (q (q (q (w 0x99c13486b10056 0x543b686a904c6 0x1aec0118005053a 0x34005801f0cea) (w 0x2c20d82708017 0x5631d8394801b 0x52015c0170c79 0xd4200ac2fb0046)) (q (w 0x5600a80230346 0x8c01acc0505c1 0x10402f4015802a 0xaea023c6c70ba6) (w 0x19ec34186850082 0x14e01186770b8e 0xcbc31680550675 0x2c17b80310706))) (q (q (w 0x33c44454025804a 0xd2202ac7dd02d6 0x18cc2f285a506c2 0x8c175802880bf) (w 0x8ea006c015001a 0xe340068023180a 0x6140118084801b 0x10c0ca8068802b)) (q (w 0x75c0f282df013e 0x8640058d610646 0x52014c00d05ba 0xe2c16440638ede) (w 0x25f2033c6a30d2e 0x9c44e89230c8e 0x11ac07f8023184e 0x3403181850016)))) (q (q (q (w 0x1a9401d85c880d3 0xc434886970d2a 0x301415440718046 0x1f3467a87e880f7) (w 0x3fc02880450392 0x2c031846b001a 0x3fc038407d80d2 0x2c031846b001a)) (q (w 0x8340a44071803a 0x8c33b86d50dae 0x1a3401d85c68103 0x21942f0403b8cf6) (w 0x219446c40898e5a 0x2b2c2ef408b94aa 0x224106808b09e2 0x1c402380810076))) (q (q (w 0x3fc011801d00fa 0x2c031846b001a 0x29c46c3404780d2 0x1143ea8d85184e) (w 0x19c4066869080e3 0x3403ec0230062 0x1a2c278868c8113 0x1bf408e81e88117)) (q (w 0xeb40c7408f8c46 0x22c04784f10df6 0x1c404482bd0102 0x1a4023803710d6) (w 0x34011803101fe 0xde005806308d6 0x225413f89df023d 0x13402286950d3a))))) (q (q (q (q (w 0x8c01886710d22 0x11ac01b80ff12e6 0xde00680630016 0x143c011828700e5) (w 0x18c005846b0af2 0x2c031800d024a 0x116011807b0062 0x34843f4815f0191)) (q (w 0x1cc00e8b430012 0xde01b80450046 0x139c03f8389031d 0x1f346c287e91b0e) (w 0x11401b80091a42 0x8c031846b01fe 0xb4a01bc00d0016 0x1d427380310046))) (q (q (w 0x61400f8031003a 0xc40828037004a 0x15c5f94025806e 0x1a5434e85c9112a) (w 0x11601180310d22 0x1840228059004d 0x8c039801d180a 0x11601b8185003e)) (q (w 0x53c02780ad0125 0x1140058037004a 0x2f1c01480ac808f 0x114023807d01fe) (w 0x340058037004a 0x2e7419184068053 0x2c01280450052 0x114023807d015a)))) (q (q (q (w 0x12a012c00d006e 0x5cc2e488b303c2 0x1a94072818d0ce2 0xbdc34a82b701fe) (w 0x1a44005800d0d3a 0xc72014c0310046 0x78450885c9031a 0xa434a807d02a6)) (q (w 0x19c434886970d3a 0x2c00680230062 0x33c402f4029807e 0x3bc19b81b6806f) (w 0xbdc00a804580a2 0x94006800b0046 0x14c678862a802b 0xa1c00a40478012))) (q (q (w 0x7d200ac76d0046 0x33c4035404b81b2 0x7e2026c0250016 0x3fc0718bc70512) (w 0xcac01882190436 0x13e0058025001a 0x9400680230089 0x1c02022c00b05ee)) (q (w 0x1146bd8d7d0136 0xbdc07f800909da 0x54005800d007e 0x3fc026803a808b) (w 0x19f433b804708d6 0x11401f800b001a 0x2f1c025403b8046 0x94006800b01fe))))))))) (q (q (q (q (q (q (q (w 0x69c01b85d6808f 0x13b408886cd0e02 0x5401480091a4e 0xde01180450076) (w 0x6dc62e83250379 0x76c4da875d15b6 0x11ac508804d005a 0x8c0188047006e)) (q (w 0xb6005800d004a 0x13b4366844b0d05 0x35ec6938d7d1742 0x13c00a80230012) (w 0x13c09e802d002b 0xc401f8029005a 0xa600580250046 0x9401481e70029))) (q (q (w 0x76c43d40158016 0x2844163823913ee 0x94014832b002a 0xa12006c00b001a) (w 0x1aa435b84ed08ca 0x3400280090046 0x98c12080a0802b 0x8c134886d0d52)) (q (w 0x541d286bf09ce 0x3400280090016 0x22005c7ed0013 0x20c004400d810e) (w 0x8e2938008802b 0x22012c2030011 0x2ac004402983f6 0xde0d08008805b)))) (q (q (q (w 0x2201dc1150011 0x464004403f8236 0x11e1118008808b 0x22025c7fb0011) (w 0x964004404d84ae 0x14657f8008809f 0x22029cb850011 0xafc00440578312)) (q (w 0x17e166800880b3 0x22030c3670011 0xe6400440638f06 0x1ae1bb800880d3) (w 0x22038c34f0011 0x51400440738666 0x1ee0d6800880eb 0x2203ec0df0011))) (q (q (w 0xbc004407f839e 0x20614b8008805f 0x22009c0130011 0x884004408383c6) (w 0xce0198008810f 0x22044c0b50011 0x39c004408b871e 0x24e3ec8008811f)) (q (w 0x22046c08d0011 0x97c00440218042 0x77c07480808013 0x25e0c280b0812b) (w 0x28a015c02b0b75 0x7bc3194017802e 0x3403c80630096 0xb6400b807c8133))))) (q (q (q (q (w 0x1bb41dc86da802f 0x5e16c807d002e 0x6000800d0055 0x5c00086730551) (w 0x15408240018ede 0xae03685a4802f 0x1e40258b1f1015 0xcfa025c00d002a)) (q (w 0xd4c01481c300b6 0xcbc0458013005e 0x22418288bf0016 0xbac042800107b2) (w 0xbe0c283d90112 0x1e4a02ac63b0515 0xb14042404b8096 0x16e00682eb067a))) (q (q (w 0x6d4194812b0669 0x16c016808900b2 0x3460e808b03b2 0x60008095005e) (w 0xdf45b18143092d 0xc440a08305007e 0x2c1c45e402f8002 0x5bc02b8025042e)) (q (w 0xbc1838103092e 0x418883050282 0xcc02b8024805f 0x1dbc04b403f8046) (w 0x1b600682c480b3 0x61402c802f0109 0xbdc027805b0ede 0xbac04b402f80b2)))) (q (q (q (w 0xba02cc3d90112 0xd4c12e405b8026 0x15445f83470622 0x16c01280590aee) (w 0x61404a808b007e 0xbc00083d90112 0xae01587928003 0xbac000806d0109)) (q (w 0x61ec81850112 0xec1a688bf03a5 0x407782e7011a 0x202000c00100fe) (w 0x26fa017c1df01da 0x77c55f80810852 0xfe22384988077 0xcfa02ac9590001))) (q (q (w 0x2041a280f101aa 0x16e007801e80b3 0x1b601780750f25 0x8c00083010af1) (w 0x1b0a007c00f00da 0x13ac36d86eb1b82 0x1e4a007c1bb001e 0x3419e802709d6)) (q (w 0x2f44ac835480db 0x4c01d808706ba 0x285c175806100ea 0x3c0c280010046) (w 0x7441b085ea8077 0x15203cc6930d2e 0x1943234055830a 0x15438287330dee)))))) (q (q (q (q (q (w 0x23c176405580f2 0x272444685cf0426 0x1b6c37283850dc6 0x13ac12286eb0db2) (w 0x1b4007803b00aa 0x172007c0010636 0x3a01dc6a50a22 0x54082405580b6)) (q (w 0x3c09a805480b7 0xc6c19e82e30002 0xbac154400f8002 0x11ac03b405580e2) (w 0x12541b8869680bb 0x4cc2bb813910d6 0x9410280470256 0xac00180450052))) (q (q (w 0x7240ec81df0026 0x68c000805d00b2 0xe170800f00aa 0x18f43d283610bf1) (w 0x43c985e500c2 0x12a001c0030126 0xe001833d001a 0x1c452a8c370565)) (q (w 0x326c43386e30dea 0x40018463001e 0x79402187dc8007 0x294007807100ba) (w 0x4a2007c1a30006 0x16c001800f002e 0xe00180390006 0xa007c2c10001)))) (q (q (q (w 0x42c2f040038062 0x72400bc2e90272 0x248412680288073 0x31c06280c30c5a) (w 0x35c01f80da8053 0xf4404842701ee 0xbc0ef83010102 0xd4017c0010016)) (q (w 0xf6001800100ea 0x104181828d0db1 0x1b0c37286e30b9e 0x301419e802709d6) (w 0x72400b803a807f 0xfc0f3805d00b2 0x460281a30006 0xa4487803d006a))) (q (q (w 0x43408340178002 0x2042d1802501c2 0x2c0ef846d0026 0x4011806100ea) (w 0x9141cd400b92de 0x2dbc37540138d4a 0xbb437186d90dca 0xcf4009802709d6)) (q (w 0x2bc20d80908027 0xb640d987f713a6 0x21ec0c5402388da 0x162012c1af0fc2) (w 0xc4401180250072 0x2c4b781a30026 0x2e00182770002 0x2c18d80251935))))) (q (q (q (q (w 0xc4b781a30002 0x4e00b82e10017 0x16f418883f7074d 0x118c18d86e30e56) (w 0x2c150801308aa 0x2e0018001002e 0x1ac2bb82510055 0x243c02480c70346)) (q (w 0x3a009c0a50002 0xc4005801f09d6 0x2c6c1a580b8801f 0x9d448a80c102ba) (w 0x4c001801b04ee 0x24c063806b0aee 0x4018800b001e 0x14c05485e48017))) (q (q (w 0x1ea2007c00d00c6 0x7ac009c5bd0132 0x5e005800d0006 0x179400389210671) (w 0xcc02b80530186 0x2c0068003005e 0x4a00bc0170002 0x4e0058017001a)) (q (w 0x30c003892105d1 0x340008053018e 0x1e00580150036 0xc400080130069) (w 0x2c3c1898242801b 0x34005800719fa 0x222001c0310006 0xa3434a4007978e)))) (q (q (q (w 0x7b42e488950606 0xa0c037836f013e 0xc0434f869d0d22 0x4001802d0af2) (w 0xdc06c80f28017 0x281c34a400d8006 0x1a7400680090112 0x2634880030d3e)) (q (w 0x2450883d90111 0xd62004c003005a 0x19c125835b0c5e 0x442e4801d020a) (w 0x1a8c1b5869309ce 0x17ac34886970012 0x14c03440098006 0x2241ff805f03b2))) (q (q (w 0x2c180802100a2 0xb42bc80370002 0xb42bc80070006 0xb9434940078006) (w 0x240c280070d46 0x17a003c0011092 0xf6402783ff04aa 0x1c0448083040a)) (q (w 0x49c1ab40078006 0x4039807b014a 0x6003800f0006 0xc00082d900f9) (w 0xe13480018062 0x2003c2670001 0x640264005800a 0x1ac435486b90d5a))))))) (q (w 0x2600380030002 0xc00384eb0099 0x1600287928007 0x9c00084630d71) (w 0xe0c280050006 0xc00083310011 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h75 h79 h80 h91 h95 h109 h111 h117 h123 h128 h184
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1497 u95 95),Z2636,(R Z3938 u76 76)⟩,⟨(R u79 Z646 79),Z1746,Z2888,Z4058⟩,⟨(R u82 Z1008 82),Z2020,Z3117,Z4135⟩,⟨Z1224,Z2330,(R u63 Z3268 63),Z1224⟩⟩,⟨⟨(R u65 Z232 65),Z1533,Z2681,Z3959⟩,⟨(R Z723 u80 80),(R u98 Z1829 98),(R Z2933 u185 185),Z4076⟩,⟨(R Z1074 u117 117),Z2056,(R u63 Z3139 63),Z4155⟩,⟨(R u91 Z1274 91),(R Z2380 u109 109),Z3553,(R u91 Z1274 91)⟩⟩,⟨⟨Z310,(R u63 Z1562 63),Z2767,Z4005⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2966,Z4102⟩,⟨Z1156,(R u98 Z2145 98),Z3212,Z1156⟩,⟨(R u91 (R u75 Z1370 75) 91),Z2472,Z3896,(R u91 (R u75 Z1370 75) 91)⟩⟩,⟨⟨(R Z400 u80 80),(R u34 (R u1 Z1669 1) 34),(R u63 Z2820 63),Z4026⟩,⟨Z917,(R Z1979 u167 167),Z3017,(R Z4118 u107 107)⟩,⟨Z1191,Z2230,(R u63 Z3237 63),Z1191⟩,⟨Z1433,(R u98 (R u82 Z2577 82) 98),Z3917,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1502,(R Z2645 u123 123),Z3945⟩,⟨(R (R Z669 u73 73) u109 109),Z1765,Z2897,Z4062⟩,⟨(R u82 Z1012 82),Z2039,(R Z3121 u123 123),Z4139⟩,⟨Z1228,Z2339,(R u63 Z3272 63),Z1228⟩⟩,⟨⟨(R u65 Z239 65),Z1538,Z2693,Z3985⟩,⟨Z789,(R u98 Z1839 98),Z2943,Z4080⟩,⟨(R u82 Z1109 82),Z2063,(R u127 Z3163 127),(R Z4159 u117 117)⟩,⟨(R u18 Z1297 18),(R u63 Z2394 63),Z3639,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1629 u160 160),Z2794,Z4011⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z2989,Z4106⟩,⟨Z1162,(R u98 Z2157 98),Z3222,Z1162⟩,⟨Z1394,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3903,Z1394⟩⟩,⟨⟨(R Z404 u80 80),(R u98 (R u65 Z1695 65) 98),(R u63 Z2826 63),Z4030⟩,⟨(R u91 Z948 91),Z1985,(R u63 Z3029 63),(R Z4122 u107 107)⟩,⟨Z1202,Z2241,(R u63 Z3241 63),Z1202⟩,⟨Z1449,Z2594,(R Z3924 u76 76),Z1449⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z1510,Z2653,(R Z3950 u107 107)⟩,⟨Z679,(R (R Z1794 u67 67) u107 107),(R Z2906 u128 128),Z4067⟩,⟨Z1038,Z2045,(R u63 Z3125 63),Z4145⟩,⟨Z1233,Z2368,Z3318,Z1233⟩⟩,⟨⟨Z277,Z1542,Z2699,Z3993⟩,⟨Z793,Z1852,Z2958,(R Z4084 u109 109)⟩,⟨(R u82 Z1119 82),Z2077,(R Z3199 u190 190),Z4163⟩,⟨(R u82 Z1323 82),Z2446,Z3765,(R u82 Z1323 82)⟩⟩,⟨⟨Z342,Z1643,(R Z2802 u117 117),Z4018⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),Z2997,Z4110⟩,⟨(R Z1177 u95 95),(R u98 Z2163 98),(R Z3226 u128 128),(R Z1177 u95 95)⟩,⟨Z1412,Z2512,(R Z3908 u109 109),Z1412⟩⟩,⟨⟨Z471,(R u98 Z1732 98),(R u127 Z2849 127),Z4050⟩,⟨(R Z966 u67 67),(R Z2006 u111 111),Z3075,(R Z4126 u109 109)⟩,⟨Z1213,(R (R Z2271 u76 76) u107 107),(R u63 Z3245 63),Z1213⟩,⟨Z1478,(R Z2619 u179 179),(R (R Z3929 u76 76) u107 107),Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z1528,Z2673,Z3955⟩,⟨(R Z719 u80 80),(R u34 Z1802 34),(R Z2911 u128 128),Z4072⟩,⟨Z1057,Z2052,(R u63 Z3135 63),Z4150⟩,⟨Z1254,Z2374,Z3495,Z1254⟩⟩,⟨⟨Z300,Z1548,(R Z2724 u181 181),(R Z3997 u109 109)⟩,⟨Z797,Z1868,(R Z2962 u123 123),(R Z4094 u117 117)⟩,⟨(R Z1151 u151 151),(R (R (R Z2116 u73 73) u107 107) u109 109),Z3208,Z4167⟩,⟨(R u82 Z1331 82),(R Z2458 u176 176),Z3849,(R u82 Z1331 82)⟩⟩,⟨⟨Z373,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z2811 63),Z4022⟩,⟨(R u82 Z910 82),Z1958,Z3007,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1182,(R (R Z2195 u11 11) u171 171),(R u63 Z3233 63),Z1182⟩,⟨(R u91 Z1424 91),(R u34 (R u18 Z2551 18) 34),(R Z3913 u117 117),(R u91 Z1424 91)⟩⟩,⟨⟨Z618,(R u98 Z1739 98),Z2859,(R Z4054 u107 107)⟩,⟨(R u82 Z998 82),Z2011,(R Z3096 u188 188),(R Z4130 u109 109)⟩,⟨Z1217,(R Z2299 u173 173),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1217⟩,⟨Z1483,Z2624,(R Z3934 u76 76),Z1483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z1499 u95 95),(R Z2641 u123 123),(R Z3939 u76 76)⟩,⟨(R u79 Z647 79),Z1751,Z2891,Z4059⟩,⟨(R u82 Z1009 82),Z2021,(R (R Z3118 u123 123) u128 128),(R Z4136 u117 117)⟩,⟨Z1225,Z2331,(R u63 Z3269 63),Z1225⟩⟩,⟨⟨(R u65 Z233 65),Z1534,Z2682,Z3960⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 Z1836 98),(R Z2934 u185 185),Z4077⟩,⟨Z1076,Z2057,(R u63 Z3140 63),Z4156⟩,⟨(R Z1286 u73 73),(R u63 Z2385 63),Z3561,(R Z1286 u73 73)⟩⟩,⟨⟨(R u79 Z328 79),(R u63 Z1568 63),Z2768,Z4006⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2972,(R Z4103 u107 107)⟩,⟨Z1158,(R u98 Z2148 98),Z3213,Z1158⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z2482 u111 111) u128 128),Z3899,(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 (R u65 Z1689 65) 98),(R u63 Z2821 63),Z4027⟩,⟨Z924,(R Z1982 u167 167),(R u63 Z3019 63),(R (R Z4119 u107 107) u117 117)⟩,⟨Z1192,Z2233,(R u63 Z3238 63),Z1192⟩,⟨Z1438,(R u98 (R u82 Z2583 82) 98),(R Z3918 u76 76),Z1438⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1503,(R Z2646 u123 123),Z3946⟩,⟨Z671,Z1766,Z2898,Z4063⟩,⟨Z1021,Z2040,(R (R Z3122 u123 123) u128 128),Z4140⟩,⟨Z1229,Z2345,(R u63 Z3273 63),Z1229⟩⟩,⟨⟨Z244,Z1539,Z2694,Z3986⟩,⟨Z790,(R u98 Z1840 98),Z2945,(R Z4081 u107 107)⟩,⟨(R u82 Z1113 82),Z2064,(R (R Z3175 u109 109) u117 117),(R Z4160 u117 117)⟩,⟨(R u18 Z1303 18),(R u63 Z2396 63),Z3641,(R u18 Z1303 18)⟩⟩,⟨⟨Z336,(R Z1630 u160 160),Z2795,Z4012⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),Z2992,Z4107⟩,⟨Z1165,(R u98 Z2158 98),Z3223,Z1165⟩,⟨Z1406,(R (R Z2487 u80 80) u128 128),Z3905,Z1406⟩⟩,⟨⟨(R Z405 u80 80),(R u34 (R Z1729 u2 2) 34),(R u127 Z2837 127),Z4031⟩,⟨Z950,Z1988,(R u63 Z3030 63),(R Z4123 u107 107)⟩,⟨Z1210,Z2242,(R u63 Z3242 63),Z1210⟩,⟨(R Z1469 u157 157),Z2614,(R Z3925 u76 76),(R Z1469 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z1516,Z2654,(R Z3951 u109 109)⟩,⟨Z706,(R Z1795 u67 67),(R Z2907 u128 128),(R Z4068 u107 107)⟩,⟨Z1039,Z2046,(R u63 Z3126 63),Z4146⟩,⟨Z1234,Z2369,Z3319,Z1234⟩⟩,⟨⟨Z281,Z1545,Z2710,Z3994⟩,⟨Z794,Z1855,(R Z2959 u123 123),Z4086⟩,⟨(R u82 Z1120 82),Z2083,(R Z3200 u190 190),Z4164⟩,⟨(R u82 Z1325 82),Z2448,Z3774,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1653 u80 80) u95 95),(R Z2804 u117 117),Z4019⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),Z2998,Z4111⟩,⟨(R Z1179 u95 95),Z2178,(R Z3227 u128 128),(R Z1179 u95 95)⟩,⟨Z1413,Z2513,Z3909,Z1413⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u98 Z1735 98),(R u127 Z2850 127),Z4051⟩,⟨Z970,(R Z2008 u111 111),Z3081,(R Z4127 u109 109)⟩,⟨Z1214,(R (R Z2273 u76 76) u107 107),(R u63 Z3246 63),Z1214⟩,⟨Z1479,(R Z2620 u179 179),(R (R Z3930 u76 76) u109 109),Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z1529,Z2678,(R Z3956 u117 117)⟩,⟨(R Z720 u80 80),(R u98 Z1826 98),Z2912,Z4073⟩,⟨Z1063,Z2053,(R u63 Z3136 63),Z4152⟩,⟨(R Z1259 u27 27),Z2375,Z3496,(R Z1259 u27 27)⟩⟩,⟨⟨Z304,Z1551,(R Z2726 u181 181),(R Z3998 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1882,Z2963,Z4096⟩,⟨(R Z1153 u151 151),Z2117,Z3209,(R Z1153 u151 151)⟩,⟨(R u82 Z1332 82),(R Z2459 u176 176),Z3866,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z377 u136 136),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2814 63),(R Z4023 u107 107)⟩,⟨(R u82 Z912 82),Z1959,Z3013,(R Z4115 u107 107)⟩,⟨Z1184,(R (R Z2196 u11 11) u171 171),(R u63 Z3234 63),Z1184⟩,⟨(R u91 Z1425 91),(R u34 (R u18 Z2557 18) 34),Z3914,(R u91 Z1425 91)⟩⟩,⟨⟨Z624,(R u98 Z1740 98),Z2872,(R Z4055 u109 109)⟩,⟨(R u82 Z999 82),Z2015,Z3111,(R Z4131 u109 109)⟩,⟨Z1218,(R Z2300 u173 173),(R u63 Z3265 63),Z1218⟩,⟨(R Z1494 u95 95),Z2627,(R (R Z3935 u76 76) u117 117),(R Z1494 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z1500,(R Z2642 u123 123),Z3942⟩,⟨Z652,Z1752,Z2892,(R Z4060 u117 117)⟩,⟨(R u82 Z1010 82),Z2025,(R (R Z3119 u123 123) u128 128),Z4137⟩,⟨Z1226,Z2332,(R u63 Z3270 63),Z1226⟩⟩,⟨⟨(R u65 Z237 65),Z1535,Z2690,Z3981⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1837 98),(R Z2935 u185 185),Z4078⟩,⟨(R u82 Z1103 82),Z2059,(R u127 Z3151 127),Z4157⟩,⟨Z1288,(R u63 Z2388 63),Z3613,Z1288⟩⟩,⟨⟨Z329,Z1606,Z2779,(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),Z2977,(R Z4104 u109 109)⟩,⟨Z1159,(R u98 Z2151 98),Z3220,Z1159⟩,⟨(R u91 (R u75 Z1381 75) 91),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3900,(R u91 (R u75 Z1381 75) 91)⟩⟩,⟨⟨Z402,(R u98 (R u65 Z1692 65) 98),(R u63 Z2823 63),Z4028⟩,⟨Z936,(R Z1983 u167 167),(R u63 Z3023 63),(R Z4120 u107 107)⟩,⟨Z1196,Z2236,(R u63 Z3239 63),Z1196⟩,⟨(R Z1446 u76 76),(R u98 (R u82 Z2586 82) 98),(R Z3921 u76 76),(R Z1446 u76 76)⟩⟩⟩,⟨⟨⟨Z146,Z1504,Z2647,Z3948⟩,⟨Z674,Z1768,Z2901,Z4064⟩,⟨Z1023,Z2042,(R Z3123 u128 128),Z4142⟩,⟨Z1231,Z2348,(R u63 Z3274 63),Z1231⟩⟩,⟨⟨Z275,Z1540,Z2696,Z3988⟩,⟨Z791,(R u98 Z1841 98),Z2947,(R Z4082 u107 107)⟩,⟨(R u82 Z1114 82),Z2065,Z3177,(R Z4161 u117 117)⟩,⟨(R u82 Z1316 82),(R u63 Z2399 63),Z3642,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1631 u160 160),Z2799,Z4014⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),Z2994,Z4108⟩,⟨Z1168,(R u98 Z2160 98),(R Z3224 u128 128),Z1168⟩,⟨Z1407,Z2488,Z3906,Z1407⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1730 98),(R u127 Z2840 127),Z4032⟩,⟨(R u91 Z952 91),Z1991,(R u63 Z3035 63),(R Z4124 u109 109)⟩,⟨Z1211,Z2261,(R u63 Z3243 63),Z1211⟩,⟨(R Z1470 u157 157),(R Z2615 u179 179),(R Z3927 u76 76),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1519,Z2664,Z3952⟩,⟨Z707,(R (R Z1796 u67 67) u107 107),(R Z2909 u128 128),(R Z4069 u109 109)⟩,⟨Z1051,Z2047,(R u63 Z3127 63),Z4147⟩,⟨Z1235,Z2370,Z3328,Z1235⟩⟩,⟨⟨Z287,Z1546,(R Z2721 u181 181),(R Z3995 u107 107)⟩,⟨Z795,Z1860,(R Z2960 u123 123),Z4090⟩,⟨Z1129,(R (R (R Z2112 u73 73) u107 107) u109 109),(R Z3201 u190 190),Z4165⟩,⟨(R u82 Z1328 82),(R Z2456 u176 176),Z3800,(R u82 Z1328 82)⟩⟩,⟨⟨Z353,(R (R Z1654 u95 95) u128 128),Z2806,Z4020⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),Z3003,Z4112⟩,⟨(R Z1180 u95 95),(R Z2191 u171 171),(R Z3229 u128 128),(R Z1180 u95 95)⟩,⟨Z1414,(R Z2537 u117 117),Z3911,Z1414⟩⟩,⟨⟨(R (R Z588 u11 11) u140 140),(R u98 Z1736 98),(R u127 Z2852 127),Z4052⟩,⟨(R u18 Z981 18),(R Z2009 u111 111),(R Z3092 u188 188),(R (R Z4128 u109 109) u117 117)⟩,⟨Z1215,Z2281,(R (R u63 Z3247 63) u191 191),Z1215⟩,⟨Z1480,Z2621,(R Z3931 u76 76),Z1480⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z1530,Z2679,Z3957⟩,⟨(R Z721 u80 80),(R u98 Z1827 98),Z2920,(R Z4074 u117 117)⟩,⟨(R Z1071 u117 117),Z2054,(R u63 Z3137 63),(R Z4153 u117 117)⟩,⟨(R u91 Z1262 91),(R Z2376 u109 109),Z3498,(R u91 Z1262 91)⟩⟩,⟨⟨Z306,Z1552,Z2753,Z4000⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1899 u109 109) u117 117),(R Z2964 u123 123),Z4098⟩,⟨(R Z1154 u151 151),(R u34 Z2122 34),Z3210,(R Z1154 u151 151)⟩,⟨(R u82 Z1334 82),(R Z2460 u176 176),Z3868,(R u82 Z1334 82)⟩⟩,⟨⟨Z382,(R u34 (R u1 Z1663 1) 34),(R u63 Z2815 63),(R Z4024 u109 109)⟩,⟨(R u82 Z914 82),Z1962,Z3015,(R Z4116 u107 107)⟩,⟨Z1187,Z2223,(R u63 Z3235 63),Z1187⟩,⟨(R u91 Z1427 91),(R u34 (R u18 Z2560 18) 34),Z3915,(R u91 Z1427 91)⟩⟩,⟨⟨Z627,(R u98 Z1742 98),Z2875,Z4056⟩,⟨(R u82 Z1000 82),Z2018,Z3112,(R Z4132 u109 109)⟩,⟨Z1222,(R Z2302 u173 173),(R u63 Z3266 63),Z1222⟩,⟨(R Z1495 u95 95),Z2630,(R Z3936 u76 76),(R Z1495 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z1501,(R Z2644 u123 123),Z3943⟩,⟨(R u79 Z658 79),Z1763,Z2895,Z4061⟩,⟨(R u82 Z1011 82),Z2031,(R (R Z3120 u123 123) u128 128),Z4138⟩,⟨Z1227,Z2333,(R u63 Z3271 63),Z1227⟩⟩,⟨⟨(R u65 Z238 65),Z1536,Z2691,Z3982⟩,⟨Z788,(R u98 Z1838 98),(R Z2938 u185 185),Z4079⟩,⟨(R u82 Z1107 82),Z2060,(R u127 Z3154 127),(R Z4158 u117 117)⟩,⟨(R u18 Z1290 18),(R u63 Z2390 63),Z3632,(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1628 u160 160),Z2793,Z4010⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z2978,Z4105⟩,⟨Z1161,(R u98 Z2154 98),Z3221,Z1161⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3902,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 (R u65 Z1694 65) 98),(R u63 Z2824 63),(R Z4029 u117 117)⟩,⟨(R Z941 u27 27),(R Z1984 u167 167),(R u63 Z3024 63),(R Z4121 u107 107)⟩,⟨Z1199,Z2240,(R u63 Z3240 63),Z1199⟩,⟨Z1447,(R u98 (R u82 Z2587 82) 98),(R Z3922 u76 76),Z1447⟩⟩⟩,⟨⟨⟨Z158,Z1507,Z2652,Z3949⟩,⟨Z675,Z1778,Z2904,Z4066⟩,⟨Z1027,Z2043,Z3124,(R Z4144 u117 117)⟩,⟨Z1232,Z2367,Z3317,Z1232⟩⟩,⟨⟨Z276,Z1541,Z2697,Z3992⟩,⟨Z792,Z1850,Z2956,(R Z4083 u109 109)⟩,⟨(R u82 Z1115 82),Z2076,(R Z3198 u190 190),Z4162⟩,⟨(R u82 Z1319 82),Z2435,Z3756,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1632 u160 160),(R Z2800 u117 117),Z4016⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),Z2995,(R Z4109 u117 117)⟩,⟨(R Z1176 u95 95),(R u98 Z2161 98),(R Z3225 u128 128),(R Z1176 u95 95)⟩,⟨Z1411,Z2499,(R Z3907 u107 107),Z1411⟩⟩,⟨⟨Z460,(R u98 Z1731 98),(R u127 Z2841 127),Z4033⟩,⟨(R u91 Z961 91),(R Z2005 u111 111),Z3071,(R Z4125 u109 109)⟩,⟨Z1212,Z2266,(R u63 Z3244 63),Z1212⟩,⟨(R Z1471 u157 157),(R Z2616 u179 179),(R Z3928 u76 76),(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨Z194,Z1527,Z2665,Z3954⟩,⟨(R Z718 u80 80),(R u34 Z1800 34),(R Z2910 u128 128),Z4070⟩,⟨Z1052,Z2051,(R u63 Z3128 63),Z4148⟩,⟨Z1242,Z2371,Z3488,Z1242⟩⟩,⟨⟨(R Z296 u66 66),Z1547,(R Z2722 u181 181),(R Z3996 u107 107)⟩,⟨Z796,Z1866,(R Z2961 u123 123),Z4092⟩,⟨Z1140,(R (R Z2115 u73 73) u109 109),(R Z3202 u190 190),Z4166⟩,⟨(R u82 Z1329 82),(R Z2457 u176 176),Z3817,(R u82 Z1329 82)⟩⟩,⟨⟨Z362,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z2808 63),Z4021⟩,⟨(R u82 Z909 82),Z1955,Z3004,Z4113⟩,⟨(R Z1181 u95 95),(R (R Z2193 u11 11) u171 171),(R u63 Z3232 63),(R Z1181 u95 95)⟩,⟨(R u91 Z1421 91),(R Z2539 u117 117),Z3912,(R u91 Z1421 91)⟩⟩,⟨⟨(R (R Z590 u11 11) u140 140),(R u98 Z1737 98),(R Z2855 u117 117),Z4053⟩,⟨(R u82 Z997 82),(R Z2010 u111 111),(R Z3094 u188 188),(R Z4129 u109 109)⟩,⟨Z1216,(R Z2297 u173 173),(R u127 Z3254 127),Z1216⟩,⟨Z1481,Z2623,(R Z3933 u76 76),Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z1532,Z2680,Z3958⟩,⟨Z722,(R u98 Z1828 98),Z2921,Z4075⟩,⟨(R Z1072 u117 117),Z2055,(R u63 Z3138 63),Z4154⟩,⟨(R u91 Z1265 91),(R Z2377 u109 109),Z3500,(R u91 Z1265 91)⟩⟩,⟨⟨Z307,(R u63 Z1557 63),Z2755,Z4004⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1903 u109 109) u117 117),Z2965,Z4100⟩,⟨(R Z1155 u151 151),(R u34 Z2125 34),Z3211,(R Z1155 u151 151)⟩,⟨(R u91 Z1369 91),(R Z2461 u176 176),(R Z3895 u76 76),(R u91 Z1369 91)⟩⟩,⟨⟨Z395,(R u34 (R u1 Z1668 1) 34),(R u63 Z2817 63),Z4025⟩,⟨(R u82 (R Z916 u66 66) 82),Z1971,Z3016,(R Z4117 u107 107)⟩,⟨Z1190,Z2229,(R u63 Z3236 63),Z1190⟩,⟨(R u91 Z1429 91),(R u34 (R u18 Z2561 18) 34),Z3916,(R u91 Z1429 91)⟩⟩,⟨⟨Z628,(R u98 (R Z1745 u66 66) 98),Z2886,Z4057⟩,⟨(R u82 Z1007 82),Z2019,Z3113,Z4134⟩,⟨Z1223,Z2329,(R u63 Z3267 63),Z1223⟩,⟨(R Z1496 u95 95),Z2633,(R Z3937 u76 76),(R Z1496 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
