import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1531963) (lf 108807751488355205353373736) (lf 123156980039726)) (node (lf 7674638256168252850312) (lf 8560262142083443769480) (lf 64329148424243) (lf 15435874394)) (node (lf 3468132018089646800910) (lf 132506252353737) (lf 1056891) (lf 3468132018089646800910)) (node (lf 1941645) (lf 123160135106716) (lf 126453501706256) (lf 1941645))) (node (node (lf 22541666230281) (lf 12685107357) (lf 4501501008774590709802) (lf 131953610063926)) (node (lf 1237015) (lf 15906480331) (lf 68727329415253) (lf 128658296356966)) (node (lf 88521223381137) (lf 7852433491) (lf 2048222) (lf 88521223381137)) (node (lf 96768768688270) (lf 1843297) (lf 126454038577176) (lf 96768768688270))) (node (node (lf 13624369291) (lf 1630403) (lf 132507057873101) (lf 704579)) (node (lf 10268893333) (lf 122609573945543) (lf 7986798647) (lf 10268893333)) (node (lf 30239724216359) (lf 1777753) (lf 3195205) (lf 30239724216359)) (node (lf 1466419) (lf 1013431976714764448) (lf 131951865233436) (lf 1466419))) (node (node (lf 113809185431691) (lf 47834057990151) (lf 1974385) (lf 126457662455886)) (node (lf 102814874558611) (lf 62128917192781) (lf 8255332459) (lf 102814874558611)) (node (lf 15772016811) (lf 1117012018828214424) (lf 3211631) (lf 15772016811)) (node (lf 1499191) (lf 4353927054535982596166) (lf 15704342558) (lf 1499191)))) (node (node (node (lf 1204363) (lf 4501284809600976371738) (lf 136905372803273) (lf 131953073193006)) (node (lf 12013707411) (lf 58829979639883) (lf 4501537041969656250418) (lf 16643981402)) (node (lf 3468267126078467915790) (lf 8265082710607389065360) (lf 1056831) (lf 3468267126078467915790)) (node (lf 61026049810471) (lf 6510338139) (lf 136349106503696) (lf 61026049810471))) (node (node (lf 83572548509830) (lf 4228341807) (lf 138004616011947) (lf 13087752250)) (node (lf 47832447000599) (lf 15906611405) (lf 136905641320661) (lf 15436054630)) (node (lf 123705863938193) (lf 14295916693) (lf 8658034801) (lf 123705863938193)) (node (lf 62125695688745) (lf 4722803383716452892704) (lf 136349643374616) (lf 62125695688745))) (node (node (lf 10537279629) (lf 11953940565911115726914) (lf 131957302051020) (lf 15033983072)) (node (lf 14563942553) (lf 122609439694991) (lf 576527280676700264) (lf 14563942553)) (node (lf 127005875364007) (lf 53332287348761) (lf 3162443) (lf 127005875364007)) (node (lf 63225878470707) (lf 1859683) (lf 286750) (lf 63225878470707))) (node (node (lf 113811198697607) (lf 127007486173319) (lf 4722875450107926020144) (lf 136353267253326)) (node (lf 1286173) (lf 101553901283135817486237712) (lf 8255266875) (lf 1286173)) (node (lf 129205167055019) (lf 4501428942933745877018) (lf 3219847) (lf 129205167055019)) (node (lf 531458844581576742) (lf 128108608643271) (lf 1015838) (lf 531458844581576742)))) (node (node (node (lf 9597689991) (lf 1126003273486450858) (lf 136355549880520) (lf 102266795671606)) (node (lf 12013756563) (lf 129206375243915) (lf 133605898215603) (lf 128657893703776)) (node (lf 53328528793629) (lf 50033618231379) (lf 1007679) (lf 53328528793629)) (node (lf 4058562945784431853582) (lf 6376087639) (lf 95667712540696) (lf 4058562945784431853582))) (node (node (lf 5033287691) (lf 4228243487) (lf 1126029664987136202) (lf 123157785346106)) (node (lf 47830836371463) (lf 4058707078566841499718) (lf 8121147507) (lf 15704490090)) (node (lf 15100813465) (lf 16443482325) (lf 3187075) (lf 15100813465)) (node (lf 16174686383) (lf 123710025212065) (lf 100066027552796) (lf 16174686383))) (node (node (lf 17043571204103) (lf 1679561) (lf 7584210991) (lf 16107724912)) (node (lf 32437673631771) (lf 999913480378695822) (lf 16712114393) (lf 32437673631771)) (node (lf 126455515504774) (lf 66526963769369) (lf 3211601) (lf 126455515504774)) (node (lf 133603213631667) (lf 133606435250403) (lf 548894) (lf 133603213631667))) (node (node (lf 927837190414786694) (lf 14564270279) (lf 132507057660081) (lf 827478)) (node (lf 121506572181645) (lf 123709085573321) (lf 16846250171) (lf 121506572181645)) (node (lf 1548459) (lf 68725987057755) (lf 95667175669776) (lf 1548459)) (node (lf 12282388647) (lf 127558852821158) (lf 1015843) (lf 12282388647)))) (node (node (node (lf 11208417415) (lf 1548349) (lf 61030076604459) (lf 12214550582)) (node (lf 86321931657363) (lf 1679437) (lf 1099011914909499570) (lf 15033401440)) (node (lf 18143888220177) (lf 102158438002440724053245970) (lf 909375) (lf 18143888220177)) (node (lf 97318524477583) (lf 6376054815) (lf 113259898847256) (lf 97318524477583))) (node (node (lf 10403045515) (lf 12617908384) (lf 1126029114627145898) (lf 133053390143546)) (node (lf 83573018345606) (lf 4058707078016750108686) (lf 7986896999) (lf 136355683172466)) (node (lf 417827) (lf 4353854988144777773126) (lf 3326245) (lf 417827)) (node (lf 1450129) (lf 123709890961617) (lf 10469720092) (lf 1450129))) (node (node (lf 25840603750411) (lf 1630279) (lf 7449927759) (lf 1597564)) (node (lf 50029859659795) (lf 53331750412361) (lf 8389615731) (lf 50029859659795)) (node (lf 58827831894059) (lf 136904298930377) (lf 3309923) (lf 58827831894059)) (node (lf 133053390700723) (lf 827491) (lf 737310) (lf 133053390700723))) (node (node (lf 114910844559501) (lf 14027399305) (lf 132506990543024) (lf 16241279062)) (node (lf 8117414157133615939724) (lf 132505178595473) (lf 4722929499901061333052) (lf 8117414157133615939724)) (node (lf 1450125) (lf 68725987057693) (lf 113259361976336) (lf 1450125)) (node (lf 2039991) (lf 1908841) (lf 13087653934) (lf 2039991))))) (node (node (node (node (lf 1138823) (lf 4501284810151336230954) (lf 136905372803303) (lf 11677769774)) (node (lf 7674638256168252833928) (lf 1663051) (lf 4501537042520553046098) (lf 15704342618)) (node (lf 3468267126628559306774) (lf 123709085524113) (lf 1056887) (lf 3468267126628559306774)) (node (lf 1062952877965000844) (lf 123160135041180) (lf 128652524994576) (lf 1062952877965000844))) (node (node (lf 40133852274697) (lf 12685107357) (lf 138004616012003) (lf 133053121708086)) (node (lf 47830433718291) (lf 14832771277) (lf 68727597867093) (lf 131956831289446)) (node (lf 10805813401) (lf 14564368595) (lf 8658067577) (lf 10805813401)) (node (lf 96768768655502) (lf 4722803383716721393744) (lf 128653061865496) (lf 96768768655502))) (node (node (lf 13624500363) (lf 1663171) (lf 16175177963) (lf 1597526)) (node (lf 10268893321) (lf 114912858267791) (lf 7986667575) (lf 10268893321)) (node (lf 30239724199943) (lf 53332287348821) (lf 3227973) (lf 30239724199943)) (node (lf 32439284441139) (lf 1013431976714698912) (lf 133051376877596) (lf 32439284441139))) (node (node (lf 96216999387271) (lf 56630687883271) (lf 62129856946257) (lf 128656685744206)) (node (lf 102814874558603) (lf 53331750395921) (lf 8255332443) (lf 102814874558603)) (node (lf 15772115115) (lf 67626206978075) (lf 3342709) (lf 15772115115)) (node (lf 65424633258023) (lf 4353927054535982596134) (lf 16107044894) (lf 65424633258023)))) (node (node (node (lf 1597579) (lf 138001394393267) (lf 1117024664621465800) (lf 133052584837166)) (node (lf 10403111059) (lf 50033081278475) (lf 134706483716275) (lf 1015898)) (node (lf 1318945) (lf 8855378520966094717072) (lf 1007735) (lf 1318945)) (node (lf 61026049777679) (lf 6510338135) (lf 9664692240) (lf 61026049777679))) (node (node (lf 109961364447366) (lf 4228341791) (lf 130307900137643) (lf 113262180548666)) (node (lf 30238650327059) (lf 1695823) (lf 16645005554) (lf 131957099724906)) (node (lf 15100813469) (lf 14832836821) (lf 8658034785) (lf 15100813469)) (node (lf 62125695688721) (lf 4722803382616941264928) (lf 10201563160) (lf 62125695688721))) (node (node (lf 13758603405) (lf 1646787) (lf 7584211051) (lf 15436636262)) (node (lf 14563877001) (lf 999913480378728646) (lf 576527280676700248) (lf 14563877001)) (node (lf 127005338427527) (lf 66526426882073) (lf 3195211) (lf 127005338427527)) (node (lf 63225610002451) (lf 63229100089443) (lf 11677319198) (lf 63225610002451))) (node (node (lf 783705509597364358) (lf 927851487757353094) (lf 4722875450107657584688) (lf 13825441870)) (node (lf 33537319477275) (lf 123709085573325) (lf 8255135803) (lf 33537319477275)) (node (lf 129204361715851) (lf 4501428942933745811482) (lf 83572547584016) (lf 129204361715851)) (node (lf 531458844581576726) (lf 128108608643239) (lf 11677319203) (lf 531458844581576726)))) (node (node (node (lf 10134610055) (lf 1126003273486450842) (lf 1925227) (lf 13087719478)) (node (lf 14161240211) (lf 129206509461643) (lf 1126034063570518226) (lf 131956428636256)) (node (lf 18144022437905) (lf 63228026200147) (lf 974959) (lf 18144022437905)) (node (lf 4058562945784431820814) (lf 6376087631) (lf 100065759117336) (lf 4058562945784431820814))) (node (node (lf 5033385995) (lf 1548465) (lf 1126029664987136170) (lf 126456320278586)) (node (lf 47832447049751) (lf 4058644027621966921742) (lf 8121147495) (lf 133057014022256)) (node (lf 15100813457) (lf 16443416725) (lf 3326211) (lf 15100813457)) (node (lf 11879702673) (lf 123710025179345) (lf 102265050841116) (lf 11879702673))) (node (node (lf 25840603766799) (lf 1745097) (lf 7449960551) (lf 16241942642)) (node (lf 50029859676187) (lf 999912930287337614) (lf 16712016089) (lf 50029859676187)) (node (lf 126456052375686) (lf 136904298930389) (lf 3342675) (lf 126456052375686)) (node (lf 133602945163411) (lf 128658297348290) (lf 1597470) (lf 133602945163411))) (node (node (lf 927837190347636870) (lf 15638012103) (lf 132506789224625) (lf 15435874390)) (node (lf 121508719730837) (lf 132505178595529) (lf 138004951548090) (lf 121508719730837)) (node (lf 1400973) (lf 53332555816989) (lf 100065222246416) (lf 1400973)) (node (lf 12282290327) (lf 1044962122311188646) (lf 100067235512366) (lf 12282290327)))) (node (node (node (lf 13355901063) (lf 68723570860085) (lf 4501501009324950700106) (lf 123157516910646)) (node (lf 117108525703317) (lf 5436448843) (lf 1126033512673722546) (lf 16107044965)) (node (lf 53328528777241) (lf 133604958691475) (lf 778303) (lf 53328528777241)) (node (lf 96218744414351) (lf 6375989279) (lf 10201251864) (lf 96218744414351))) (node (node (lf 11476787339) (lf 614467) (lf 1941613) (lf 136351925076026)) (node (lf 1253401) (lf 114912858300615) (lf 7986896983) (lf 16241361010)) (node (lf 811043) (lf 4353854988144777773078) (lf 3326259) (lf 811043)) (node (lf 1974449) (lf 123709890896033) (lf 123155772080156) (lf 1974449))) (node (node (lf 25840603750407) (lf 47834058006599) (lf 7449927727) (lf 13825130574)) (node (lf 32437673615371) (lf 62128917192783) (lf 8389615723) (lf 32437673615371)) (node (lf 58827026554891) (lf 123709622395033) (lf 3342691) (lf 58827026554891)) (node (lf 133053122240658) (lf 893029) (lf 15033171998) (lf 133053122240658))) (node (node (lf 6493974569610265067656) (lf 15638143177) (lf 132506722107568) (lf 16643981398)) (node (lf 8117414155484147122316) (lf 132506252353741) (lf 4722929499901061201980) (lf 8117414155484147122316)) (node (lf 1941681) (lf 123709890928797) (lf 9664380944) (lf 1941681)) (node (lf 16711606425) (lf 66528037642343) (lf 113261375242286) (lf 16711606425))))) (node (node (node (node (lf 1204359) (lf 4501284810151336230938) (lf 132506789404873) (lf 126455514972206)) (node (lf 5570453523) (lf 50033081294923) (lf 4501537042520553046066) (lf 16107044954)) (node (lf 3468267126628559306766) (lf 132505178546321) (lf 1056879) (lf 3468267126628559306766)) (node (lf 1433647) (lf 121510263619740) (lf 131951059927056) (lf 1433647))) (node (node (lf 84122371432583) (lf 1548445) (lf 130307900334283) (lf 136351656640566)) (node (lf 30238650343447) (lf 15906513101) (lf 68727597867061) (lf 133056342933606)) (node (lf 123705863938201) (lf 14832804051) (lf 8658067569) (lf 123705863938201)) (node (lf 96218677297294) (lf 4722803383716721393696) (lf 131951596797976) (lf 96218677297294))) (node (node (lf 7453250302387237781643) (lf 1728707) (lf 15906726093) (lf 1597530)) (node (lf 14563877013) (lf 122609573945487) (lf 2039929) (lf 14563877013)) (node (lf 56628540203047) (lf 53332287348809) (lf 3293509) (lf 56628540203047)) (node (lf 63225610018867) (lf 1013431976446263456) (lf 136349911810076) (lf 63225610018867))) (node (node (lf 113811198713999) (lf 127007486189767) (lf 4722875450107926216784) (lf 131955220676686)) (node (lf 85772310036618) (lf 62128917192777) (lf 8255332411) (lf 85772310036618)) (node (lf 15771984011) (lf 67626072694859) (lf 3252619) (lf 15771984011)) (node (lf 65424633258007) (lf 4353927054535982366758) (lf 16241279006) (lf 65424633258007)))) (node (node (node (lf 1597587) (lf 138001260044443) (lf 131957033582792) (lf 136351119769646)) (node (lf 12013723795) (lf 99740291179273090748661770) (lf 134706483585203) (lf 15033213024)) (node (lf 18144022470681) (lf 8855446076609772716176) (lf 1007727) (lf 18144022470681)) (node (lf 2287612463763440320526) (lf 6510338127) (lf 85772107743256) (lf 2287612463763440320526))) (node (node (lf 1138699) (lf 4228309039) (lf 138004481728715) (lf 12482953274)) (node (lf 47830836371475) (lf 61028331806795) (lf 16443654356) (lf 133056611369066)) (node (lf 10805780625) (lf 16443449557) (lf 8657969249) (lf 10805780625)) (node (lf 1450159) (lf 123710025212121) (lf 10469228572) (lf 1450159))) (node (node (lf 918820095555379338) (lf 1679555) (lf 7584211047) (lf 15705071722)) (node (lf 7969714099905612644488) (lf 936862535504150670) (lf 576527280676601944) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 66526963769429) (lf 3244363) (lf 127005875298439)) (node (lf 92487031301390908245950482) (lf 106993846205060452603936802) (lf 12214255646) (lf 92487031301390908245950482))) (node (node (lf 927820697673220230) (lf 1035937878814244998) (lf 132507057856721) (lf 737366)) (node (lf 51129505521691) (lf 132505178595533) (lf 16846315755) (lf 51129505521691)) (node (lf 129205167022219) (lf 4501428942383386017818) (lf 85771570872336) (lf 129205167022219)) (node (lf 531458844581478422) (lf 128108608413863) (lf 704547) (lf 531458844581478422)))) (node (node (node (lf 11208351879) (lf 1126003273486385306) (lf 61030211084363) (lf 113261912113206)) (node (lf 14161436819) (lf 927853687049044106) (lf 1126034063570518194) (lf 133055940280416)) (node (lf 53328528793625) (lf 63228026216531) (lf 974911) (lf 53328528793625)) (node (lf 4058562945234340462606) (lf 6376087583) (lf 102264782405656) (lf 4058562945234340462606))) (node (node (lf 10403029131) (lf 1548449) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 100615582834835) (lf 4058707078566841499662) (lf 8121147479) (lf 136355548954736)) (node (lf 1008894837687255184) (lf 9003002018649834406036) (lf 3350935) (lf 1008894837687255184)) (node (lf 16174686383) (lf 123710025179297) (lf 113260167282716) (lf 16174686383))) (node (node (lf 43432789811215) (lf 1745101) (lf 7449960527) (lf 16644595832)) (node (lf 50031738724379) (lf 1712209) (lf 136905574121688) (lf 50031738724379)) (node (lf 7046766631) (lf 123709622493337) (lf 3318163) (lf 7046766631)) (node (lf 133603213598867) (lf 133056343859394) (lf 13825064990) (lf 133603213598867))) (node (node (lf 88520417992841) (lf 14564335817) (lf 132506990739664) (lf 15704342614)) (node (lf 121508719730829) (lf 132506252353743) (lf 68726792364093) (lf 121508719730829)) (node (lf 1941675) (lf 68725718605909) (lf 102264245534736) (lf 1941675)) (node (lf 100617260679318) (lf 127558852591782) (lf 102266258800686) (lf 100617260679318)))) (node (node (node (lf 13356032135) (lf 68723570860061) (lf 4501501009324950700074) (lf 126456051843126)) (node (lf 85772108734610) (lf 14027432139) (lf 2007157) (lf 16643981413)) (node (lf 53328528777233) (lf 116562394103954) (lf 4722915986902753198142) (lf 53328528777233)) (node (lf 96768768688294) (lf 15101321423) (lf 10201284632) (lf 96768768688294))) (node (node (lf 13624270987) (lf 680003) (lf 68727060930667) (lf 12483264570)) (node (lf 396334361072549908) (lf 122609573945547) (lf 7986896951) (lf 16644014200)) (node (lf 1315106070263562274) (lf 4353854988144777674774) (lf 3350935) (lf 1315106070263562274)) (node (lf 16174686353) (lf 123709622460577) (lf 126454307012636) (lf 16174686353))) (node (node (lf 43433863667727) (lf 56630687899719) (lf 7449731119) (lf 13825163342)) (node (lf 50029859659787) (lf 53331750412305) (lf 8389615707) (lf 50029859659787)) (node (lf 12550791339) (lf 136904298930329) (lf 3309929) (lf 12550791339)) (node (lf 133053390676114) (lf 958565) (lf 827422) (lf 133053390676114))) (node (node (lf 7674638247921714299016) (lf 14564270217) (lf 1085497268139327664) (lf 1015894)) (node (lf 8117414157133615890572) (lf 123709085556881) (lf 4722929499900524331068) (lf 8117414157133615890572)) (node (lf 1548429) (lf 123709890863261) (lf 9664413712) (lf 1548429)) (node (lf 2039961) (lf 66528037642313) (lf 11677646894) (lf 2039961))))) (node (node (node (node (lf 1597575) (lf 4501284810151336165402) (lf 136904835915977) (lf 128654538260526)) (node (lf 10403094675) (lf 58829979623499) (lf 4501537042520552914994) (lf 16241279066)) (node (lf 3468267126628559273998) (lf 132506252353681) (lf 1056863) (lf 3468267126628559273998)) (node (lf 61026184060967) (lf 1826911) (lf 133050571571216) (lf 61026184060967))) (node (node (lf 110511187435657) (lf 4228341815) (lf 130307900334251) (lf 12214829110)) (node (lf 47830836387863) (lf 14027432077) (lf 112434528969722038816768052) (lf 136354877866086)) (node (lf 10805813393) (lf 16443416787) (lf 8658067553) (lf 10805813393)) (node (lf 1450033) (lf 4722803383716721328160) (lf 133051108442136) (lf 1450033))) (node (node (lf 10537246859) (lf 1859779) (lf 16175177933) (lf 15033172035)) (node (lf 10805780617) (lf 113813078204559) (lf 4722911483303528562776) (lf 10805780617)) (node (lf 100617059360903) (lf 66526963769431) (lf 3342661) (lf 100617059360903)) (node (lf 32439284424723) (lf 1013430876934635680) (lf 10469998620) (lf 32439284424723))) (node (node (lf 113811198697611) (lf 127007083520135) (lf 4722875450107926216752) (lf 133054732320846)) (node (lf 102264984453258) (lf 62128917192721) (lf 8255266907) (lf 102264984453258)) (node (lf 102816082649227) (lf 4501428942933745877066) (lf 3187075) (lf 102816082649227)) (node (lf 279253416822489110) (lf 4353927053985891008550) (lf 16643981342) (lf 279253416822489110)))) (node (node (node (lf 106662426919046) (lf 846779546229620890) (lf 136355080093896) (lf 11677958190)) (node (lf 14161207443) (lf 129206509478091) (lf 138005018599603) (lf 126458870415456)) (node (lf 18144022470673) (lf 1728595) (lf 1007711) (lf 18144022470673)) (node (lf 4058562945784431853606) (lf 6510338079) (lf 10200793112) (lf 4058562945784431853606))) (node (node (lf 2885804043) (lf 4228309023) (lf 138004481728683) (lf 12482986042)) (node (lf 30238650327047) (lf 61028331806735) (lf 16645005524) (lf 136355146301546)) (node (lf 123705863905425) (lf 14564368533) (lf 3162371) (lf 123705863905425)) (node (lf 11879702673) (lf 123710025212113) (lf 95667980976156) (lf 11879702673))) (node (node (lf 1171471) (lf 1745091) (lf 7584211023) (lf 16107044931)) (node (lf 1269787) (lf 999913480378728590) (lf 16712114409) (lf 1269787)) (node (lf 100067236438150) (lf 66526963769417) (lf 3342667) (lf 100067236438150)) (node (lf 102816619585683) (lf 106994141370980030466244642) (lf 12482723870) (lf 102816619585683))) (node (node (lf 927837190414786698) (lf 14027399367) (lf 132507057856689) (lf 15033172054)) (node (lf 121506572230805) (lf 114912858316945) (lf 16846315707) (lf 121506572230805)) (node (lf 1450155) (lf 1810525) (lf 9663922192) (lf 1450155)) (node (lf 4353710854812276670486) (lf 127558852821190) (lf 16643981347) (lf 4353710854812276670486)))) (node (node (node (lf 13355835527) (lf 1126002723126591642) (lf 59930564976683) (lf 12214517814)) (node (lf 29139004497941) (lf 1053954476615417994) (lf 1126034063570387122) (lf 136354475212896)) (node (lf 53328528793617) (lf 50033618214931) (lf 909407) (lf 53328528793617)) (node (lf 97318524510375) (lf 6376054863) (lf 13087473688) (lf 97318524510375))) (node (node (lf 13624254603) (lf 1450145) (lf 1126029664986939562) (lf 131953878499386)) (node (lf 819738705199775878) (lf 4058707078566841466894) (lf 8121147447) (lf 16107143280)) (node (lf 352291) (lf 65426915254295) (lf 3178789) (lf 352291)) (node (lf 132503030849681) (lf 123710025113761) (lf 10469687324) (lf 132503030849681))) (node (node (lf 43433863553039) (lf 116561924391106) (lf 7449960495) (lf 1015875)) (node (lf 32437673615379) (lf 53331750412365) (lf 2056315) (lf 32437673615379)) (node (lf 1400875) (lf 136903762026649) (lf 3228003) (lf 1400875)) (node (lf 102266796662930) (lf 133056612294850) (lf 704542) (lf 102266796662930))) (node (node (lf 114909770817679) (lf 15638077641) (lf 132506990739632) (lf 16107044950)) (node (lf 6936696433977169445004) (lf 123709085573265) (lf 4722929499901061333084) (lf 6936696433977169445004)) (node (lf 1548465) (lf 68725718605853) (lf 13087408144) (lf 1548465)) (node (lf 1499289) (lf 127008761233574) (lf 11677491246) (lf 1499289)))) (node (node (node (lf 7305658333200028598407) (lf 1548475) (lf 4501501009324950503466) (lf 128655075131446)) (node (lf 116558434312338) (lf 14832738507) (lf 68727597867123) (lf 1015909)) (node (lf 53328528744465) (lf 1744981) (lf 2056415) (lf 53328528744465)) (node (lf 792729753094504590) (lf 15034212558) (lf 123155503644696) (lf 792729753094504590))) (node (node (lf 11476885643) (lf 811075) (lf 13429734148749317144652) (lf 13826023502)) (node (lf 396334361072549896) (lf 114912858300559) (lf 7986798679) (lf 396334361072549896)) (node (lf 1368103) (lf 4353854987594686316566) (lf 3178821) (lf 1368103)) (node (lf 16174686353) (lf 1013431976714764496) (lf 128653330300956) (lf 16174686353))) (node (node (lf 96216999387275) (lf 56630687948871) (lf 110620845065368920025317422) (lf 123159127523406)) (node (lf 50031738740763) (lf 62127843434513) (lf 8389615675) (lf 50031738740763)) (node (lf 11745452171) (lf 1117015867454554312) (lf 3244397) (lf 11745452171)) (node (lf 7852171315) (lf 1892455) (lf 15435874334) (lf 7852171315))) (node (node (lf 7674638256168252850316) (lf 15638012041) (lf 1990771) (lf 15033172058)) (node (lf 18144022454295) (lf 132505178579089) (lf 4612235521360850026556) (lf 18144022454295)) (node (lf 1941693) (lf 123160135106764) (lf 123154966773776) (lf 1941693)) (node (lf 16644489368) (lf 66528037642281) (lf 11677679662) (lf 16644489368))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afe226844f0cc1 0xf82360c27504ad 0x114430246c38966 0x116c30446c58d46) (w 0x642362c6c5089a 0x5141f346c780a6 0xbbe17782ce8d93 0xfba365c0df0c61)) (q (w 0x12cc26346cd87a2 0x37c31946cf87f6 0x13ac28e46d18d02 0x1b56226851c8da7) (w 0x1b5e168829d0d81 0x63a36cc1690349 0xb541d446db828a 0x1b7e1a384ca8dbb))) (q (q (w 0x18ba370c3f9098d 0x19ca371c4e709d2 0x1a8a372c4b3096a 0x19ea373c44b08a6) (w 0x1b9637286a7097e 0x17f2374c0df0209 0x1892375c60d096a 0x185a376c4b50986)) (q (w 0x1bbe376867b096e 0x187236bc6d705a5 0x1a9a378c4b3096e 0x1bc637886250982) (w 0x1bce1c4838f0bb1 0x1bcc33f83950bb5 0x1bd60ea800e8de7 0x1bde13983ed081d)))) (q (q (q (w 0x1be623d82a508ed 0x10da37dc3fb0999 0x110c37ec1a1007a 0x41a37fc1610362) (w 0x8bc08a8701814a 0x1c16110863c8e07 0xf12383c35b0789 0x190c007470985ea)) (q (w 0x1c3618083c48e17 0x1762387c38f0201 0x89c2e747118722 0x18bc26e863c8e27) (w 0x38c322800e8e2b 0x3a38bc62f01c2 0x192400747198cb2 0x1c6e314800e8c93))) (q (q (w 0x14e412485350a8d 0x1c7e0bd82388e3b 0x19b2390c1490339 0x95a391c393072e) (w 0xe6432d472585d6 0x812391c7230baa 0x12d435e47278382 0x130c2eb47298cfa)) (q (w 0x184c007472b8b9a 0x1cbe0af81a08e5b 0x189a398c1ad0471 0x5240fa47338986) (w 0x185c1a386248e6b 0x12d434b47378c36 0x6b430747398cde 0x1cf610f86108e77))))) (q (q (q (q (w 0x92239fc4d909f5 0x114435b47418a7e 0x12d431d473b8e76 0x12d42f347438c5a) (w 0xd7437747458bae 0x178c22785d48e8f 0x4f429a85388e93 0x3c01c81a48a6b)) (q (w 0x854108809103e2 0x5a421b453982ba 0x12dc34b474b89e2 0xf44219474d8c36) (w 0x1d461ce85208e9f 0x1ada3a9c5230bd1 0x19ca3aac66b05ea 0x1a5a3abc6770806))) (q (q (w 0x179a3acc5270a46 0x1a5a3adc5db0a56 0x17623aec5290a5a 0x18223afc5e5062a) (w 0x8e23b0c6050806 0x14942d247638376 0x41c2e547658b56 0x172c1cc85fc8ecf)) (q (w 0x1dae120826c8ed3 0xb2c121829f04ad 0x13ac341476d8786 0x1942371c6e30c6a) (w 0x17d23b7c64b089a 0x173a3b8c5cb0456 0x1dce3b882310452 0x1dd62fd839b0b95)))) (q (q (q (w 0x19b2388c7110bad 0x1c463888399072a 0x1dde2f1844b0bc1 0x6923bcc14907e9) (w 0x11642ea477b8292 0xc54340477d8bbe 0x11542f0477f8d4a 0x136428e47818baa)) (q (w 0x1d7e277875e8f07 0x1e16120824707ed 0x11e43c3c1750339 0xbd43c5c1b10f13) (w 0x196c22c86728f1b 0x17941e585e08f1f 0x19c0b381a08f23 0x1e5622384748f27))) (q (q (w 0x11e423b8277081d 0x114c22686aa8f2f 0x12fc25c86788f33 0x177c06885bc8f37) (w 0x1ad23cfc6330f3b 0x1d763ae86930a56 0x1e8613a827b08f5 0x1e8e35584570c11)) (q (w 0x1e8c228844b0c0d 0x17f41a3860c8f47 0x180422b86908f4b 0x1a641bb867e8f4f) (w 0x101414047a98b76 0x5fc21b47ab85e6 0x2a40f647ad82e2 0x1ec624f84ca8f5f)))))) (q (q (q (q (q (w 0x1ece10e8159040d 0x8123dac34b0995 0x10f420e47b78392 0x1eee21e84f68f73) (w 0x7ba242c1c90909 0x5640ca47bd8392 0x1f062b3852e8f7f 0x1f0e09e80010a6e)) (q (w 0xfe4264415b82b6 0x17a424f85e68f8b 0x1f2610e873e8f8f 0x14c6298852f0001) (w 0x80a3e5c43d09f9 0x55c10347cd8392 0x7040f547cf8342 0x18ec0ac860c8fa3))) (q (q (w 0x1f560a281ec8fa7 0x6523ebc2f304ad 0x10421c47d9828a 0x10ec27e47db807e) (w 0xec01e84388fbb 0x1f860e481e88fbf 0x7aa3f1c1450325 0x5dc0d047e5814a)) (q (w 0xb9c1d547e782e2 0x1fa62b385488757 0x19aa3f5c0a903d5 0xbd41df47ed893e) (w 0x1fc61fc84cc8fdf 0x13223f9c43d08d1 0xcac12b47f587f6 0x1fe620784748fef)))) (q (q (q (w 0x95a3fdc2f508f1 0x127c24147fd86b2 0x200621d84f68fff 0x12b426a480388ea) (w 0x201620684d4895b 0x1c92403c3c90835 0x5fc38f472585e2 0x202e17a82ca9013)) (q (w 0x14fa406c15103e9 0x1f0612480010f82 0x70e0e181c70f85 0xf020e3c30104ad) (w 0xd843e1c3c50546 0x64a407c25104aa 0x74410b48118356 0x205610f82149027))) (q (q (w 0xf0238ec71d0279 0x7ba40bc3c304ea 0xddc27e4819828a 0xe0412a83829037) (w 0xe0e17383a88703 0x20760e88163042d 0x17fa40fc3310925 0x143c081482189d6)) (q (w 0x208e06781028a1f 0xe64412c0a70205 0x13bc0e8849a904f 0x20ae258851c9053) (w 0x20b61c485270a39 0x13ac417c31506d1 0xa1414587c09063 0x20ce06888268517))))) (q (q (q (q (w 0xefc1e081290615 0x106a41ac25504a6 0x20de26d844b087a 0x11ea405c39d1015) (w 0x8ac08148398806 0xdaa41ec0df1077 0x112c174483f81be 0x1544000828d00a2)) (q (w 0x159c2b4852f0a92 0xc4124853f0a82 0x1f02018c2af0536 0x95a028c3170622) (w 0x1ff2157c35b06aa 0xbec0e342e986a6 0xa24069836a838f 0x5ec23a431189ce))) (q (q (w 0x154082431788f6 0x8ac06881028a5f 0x15061a884cc8a7f 0x16322a4c4ef0a41) (w 0xaa2a8c56b021e 0x159e041807f0022 0x1f0626e837106d5 0xa34299853d0a9d)) (q (w 0x12cc28e454f8002 0x210636286050ffb 0x17fa421c1d10929 0x7c40a7484589ba) (w 0x9cc18e83f10936 0xf44276826b04a6 0x12a42218410908f 0x21240f884949093)))) (q (q (q (w 0xc72425c4ed04ae 0x12bc249484d8bf2 0x94c203884d109f 0xfbc1fb814f1096) (w 0x212e1e884ed0bf2 0x21361b884dd09ed 0xa4c14888471095 0x13b42fc84390866)) (q (w 0x75a148c00907a2 0xf44148849b02da 0xcf2423c00909da 0x15415c484b8696) (w 0x1eb438f48518ae2 0x17f412f884a8e3f 0x18141c385cb014a 0x17cc2c884b7108e))) (q (q (w 0x214e06981029097 0x182242ac055020d 0x215e16a82df08f6 0xe7c09884ed0e3d) (w 0x2012425c5fb1096 0xe1c19e48598886 0x21762f984c110b7 0x21741ab80a90b21)) (q (w 0x21641a085fd04be 0x217630285f30952 0xcf242fc5230c1d 0x212c30648618166) (w 0x212e42385fb10ba 0xb3242dc85b0bf9 0x1861c380610dba 0xe9442ec3710c1d))))))) (q (q (q (q (q (q (w 0x1644432c11510c7 0x12a442c834106ae 0xe7430085ff070e 0x14419d48678b96) (w 0x1802028c38705c6 0xea2030c39d00c2 0x98c030857100a2 0x17ac2fb885b04ba)) (q (w 0x130401683870c06 0xe7430085ff0c0a 0xb62fe85cb0166 0xb4028c10b0e3d) (w 0x180427688670f4a 0x149c307402d873a 0x9b4300802d00c3 0x17cc2fc884b073a))) (q (q (w 0x454413402d908e 0x12a442c83570b22 0x2022131c22f04bb 0x2cc08142e38216) (w 0x4542e5471f845e 0x212e26e860e908f 0x172c117885b8a3a 0x5b440948678bfe)) (q (w 0x594148486989da 0x17d43b986d290d7 0x21be1a883a490db 0xe74300825d0b95) (w 0x21c61b883a484bb 0xe74300838710c5 0x7dc2c848638bfe 0x1e94431811510e7)))) (q (q (q (w 0x1dcc30080df04ba 0x17f41ce85ff0b96 0xea212ec8690bea 0x1dcc28e486385ba) (w 0x12fc1c3882110eb 0x17f42fd84590bea 0x21ac302886904ba 0x211c412425d805a)) (q (w 0x7441ab87730b22 0x13b4254849710b2 0x20862e580cf070e 0xe7430083870751) (w 0x20843d282e305aa 0x17f41ce82cd0c02 0x1eb410842e38072 0x21b427681d11043))) (q (q (w 0xfc25f83870bfe 0x18142fe85fb08b2 0x9b412e82e310d6 0xb6016886b0bf2) (w 0xba401fc0610c01 0x217c30684a910b2 0x17e4435802d04bb 0x86427c402d84aa)) (q (w 0x1642171c1d7042a 0x21a443a44f9822a 0x217c25984dd05c6 0x12a422c860d0c1e) (w 0x124c24d8605093a 0x10942fd85ff0522 0xb414980430082 0xe1c21d84ed0012))))) (q (q (q (q (w 0x172c06f8262805b 0x17e412a82e90c02 0x12a424983d110b2 0x17d42ff85fd09da) (w 0x13b425484970dea 0x85a131c5f9005a 0x13b437a849b084e 0x2cc028883c85c7)) (q (w 0x17f41c385ff0b96 0x17e427682e30bea 0x211e1b884f6904b 0xe742ff884d0c01) (w 0x21342ff48698876 0x17ec22c8866909b 0x125c24e860f10d2 0x13b430288250122))) (q (q (w 0x17e4016800f070e 0x98e131860d096e 0x13b4412c1750871 0x9542fc825c90cf) (w 0xe1c171886c84bb 0x2032171c4b30bf2 0x17fc22c82e30116 0x2134300839d0bf6)) (q (w 0x1274254860d0c1e 0x98c2f981d3092e 0x219c1e8860504ba 0xb4007843b09da) (w 0x211c30042638bf2 0xb8e26f839d0bfe 0x1814426c4590a39 0x217c171829490cf)))) (q (q (q (w 0x1bd4306860f0bea 0x124c24d849d0952 0x17e40168263084a 0xb612a843b09da) (w 0xe1c2ff88650b95 0xba41ab86010b22 0x17e425488590682 0x211c307426384aa)) (q (w 0xe92171c84b093a 0x18043d2885d00a2 0xe1c276839d0bfe 0x12cc1c3885a80a3) (w 0x744213882090b3 0x922410c4ed1052 0x137c28e45478a8e 0x12cc410886c90b7))) (q (q (w 0x8bc42c48218bfe 0x17fc2e588210be6 0x183402885fb08b2 0x146302838704c6) (w 0x1802131c22f0be5 0x17fc14a839d05c6 0x109424982550bf2 0xc21d84ed00a2)) (q (w 0x741f84051805a 0x124c42483ef05c7 0x142410c4ed07a2 0xb6016882104ba) (w 0x1482028c6cf0c11 0xfec361425d89da 0x208630486c50d9f 0x1812016c02d04b9)))))) (q (q (q (q (q (w 0x8bc3f248219042 0x212616a83a68fcb 0xe8a42cc46d09a9 0x45c1d4486586e2) (w 0x1472435c57110d3 0x5b437a486d89ba 0x21de117851c82db 0xac2028c0510c09)) (q (w 0x354102487984be 0x97c2fd487b843a 0x5c165487d9042 0xb541d1487f859e) (w 0x220e17a887e9103 0x22162d7837706d5 0x201429682e90c01 0x9b2443c5f90c12))) (q (q (w 0x21da136c2cb10fe 0x12fc28e48778d8a 0x1192444c77310ff 0x29c19e488b87f2) (w 0x22361a0835d0b22 0x1dcc11781d10be5 0x22462228256911f 0xda2016c5f9005a)) (q (w 0xc9c402489381be 0x225e12f8338912b 0x226615482a5077d 0x225612b82e91129) (w 0x17f244dc28306cd 0x17ca44ec605097e 0x13b43b9822f103a 0x1374049851d0b96)))) (q (q (q (w 0x17e42ff831d103b 0x1b1412e8387005a 0x954304852d113a 0x42c11c489f8c1e) (w 0x5ec0bf83a51143 0x1824296838706e2 0x17fc40287a50c1e 0x227c12b8323064e)) (q (w 0x227e12e802d0bf2 0x95418e881d0c1d 0x1b141c3802d0bf2 0x207612e85ff113a) (w 0x215c1e3812f0ae1 0x69c1ce85fb05aa 0xd2c2c8846508ce 0x183420583fb0672))) (q (q (w 0x95c44a8323064a 0xc3c21d85f9103a 0x1b143048387005a 0xe742fd825f113a) (w 0x97444f86010bfa 0x1494307440b8c0a 0x110c304840b08cb 0x20763d283a48817)) (q (w 0xd9c0ba82830871 0x2246193889090af 0x215a2a1c5430491 0x102c1e8830f09da) (w 0xdc426e825d070e 0x125242bc02d0c1e 0xf4427680951122 0xa5400182909123))))) (q (q (q (q (w 0xc7412a81750872 0x215c300839d1122 0xb420583d109da 0xb62ff825d0bf2) (w 0xfbc1f8801d04d5 0x102e20883ee8523 0x135242bc0df040d 0xa0c13648918806)) (q (w 0x13e627c85ca913b 0x227e2fa80df0411 0x9b2451c0a50205 0x95c39288a5851e) (w 0x22a6362851c914f 0x15c2455c605097e 0x12fc43b48ad8252 0x17ca43bc4dd0c0a))) (q (q (w 0x172c43b88af83f2 0xe1c2fe860908ca 0xb7c45683c690ef 0x21dc12e48ad85aa) (w 0x17fa43bc60f0bfe 0xe5428e48b186e2 0x208430648b389ba 0x1b0e12f86c29043)) (q (w 0xfec2598529098d 0x12cc29488b2898f 0x7442578496916b 0x22d43b9822f0be6) (w 0x183430284ed0b96 0x21dc36286090c1e 0x55420048778bfe 0x11e20aac3e107ce)))) (q (q (q (w 0xbb41f3c43702de 0x95c43b84ed051e 0xad2200c02d0bf2 0x6fc2b848b580aa) (w 0x11e41d182dd116f 0x149c1c38881070e 0xb4307860106e2 0x15741e781549173)) (q (w 0x9242a285550ab2 0x97c45c83450686 0x17ec22c85fd097e 0x17ac2fb86010802) (w 0x1814209847f0c06 0x131412e84610532 0x5562fc825710ee 0xbec124c1bb08f1))) (q (q (w 0x17e412b802d02aa 0xdc41d3415590ee 0x45c307860d0a56 0x18042b883870b96) (w 0x1fe416a81c705fe 0x95c016825d02aa 0xada0aac8770bf2 0x17fa14cc57100aa)) (q (w 0x45c45b415582aa 0x1006275883e879f 0x172c44784bf1165 0x13b40aa84a9092e) (w 0x11e22a2c6050bfa 0x1eb40b788a11092 0x9222aac387086e 0x11642fd8555057a)))))))) (q (q (q (q (q (q (q (w 0xb41b885450d8a 0x151612e84ed0c0a 0x11642aac25f07c1 0xe7426a85fb07f2) (w 0x17e42a2860105d2 0x12a424983c904aa 0x12fc12e84ed02aa 0xdaa2a2c6050bfa)) (q (w 0x183a2acc4eb01aa 0x89404e45458a8a 0xedc19a82390112 0x6ec0fe8479075e) (w 0x17e4293860105d2 0x183c254849704aa 0x2762548255110e 0x97404e85450bfd))) (q (q (w 0x2760aa802d09da 0x14602888810ff1 0x172a2a2c4dd1081 0x89c2fa455d911e) (w 0x1b0e1fd86c2907f 0x10cc21880430529 0x98e13185ca9083 0x172c2ae88b30c1d)) (q (w 0x183442f84b30bfe 0x125c2fd860508b2 0x183c25988b29093 0x21de42f86050d8a) (w 0x1fe416a82f910d5 0x157430087a510ee 0x21241ce85ff0b96 0x9741c384ed092e)))) (q (q (q (w 0xb404e860d10be 0x21ae43e86049093 0xa6618382d50531 0x97c1e4886b0ff2) (w 0x17ec42085cb08b2 0x181430685f9073a 0xdc4028486b870e 0x21ac30087a50bfe)) (q (w 0x17f4424849d0c1e 0x9741c3825509da 0x55404e860d10be 0xcac1e24051805a) (w 0xe743f7409d8786 0x15740b1889e82ab 0x17fc30784dd0b96 0xf4424d81c102ae))) (q (q (w 0xb427680510e9e 0x2126201847480a3 0x1472435c5250a39 0x34c1b448778aba) (w 0x13742d7839310fb 0x225441048878c1e 0x2086302825f0bf2 0x208414c81f90ff1)) (q (w 0x172c12f822f0be6 0xf24290839d0bf6 0x13b428c855d092a 0x95c1938605005a) (w 0x213214cc0510bf2 0x208626e8605097e 0x20842fd87ef1151 0x1da430285fd097e))))) (q (q (q (q (w 0x17e412b83250646 0x22ca3f7c5ff09ba 0xe742fd85cb08b2 0x14414c860f0fde) (w 0x17fc30285fd097e 0x91c1ea42998ed2 0xc76122831c87ab 0xa52135c24104d5)) (q (w 0x90c14b42958486 0x1d3e276874e852f 0x129a146c23b0519 0x4e40e643dd87ba) (w 0x7361ed843e8273 0xf3211ec23d0631 0x7dc39e413b8276 0xf361c787028633))) (q (q (w 0x20f21edc2650f55 0xe74441443f872a 0x1c0e1c487c0894f 0x1eca39ec52d0705) (w 0x137441647ab89be 0x1f061bd88348f67 0x7ba2a7c23b0a9d 0x4dc0ad47ef844e)) (q (w 0x56e11781ea826f 0x20ca145c23b0515 0x13741b348218456 0x14be1cd852e905b) (w 0x40a419c38910e1 0xe241b44835871e 0x218626188609107 0x14723b6c39d0ed9)))) (q (q (q (w 0xe64446488f8986 0x1d9e3ba8766911b 0xeaa44fc113087d 0x14cc00043ab8a5a) (w 0x4f629b813c8003 0x152a22fc56108bd 0x15942ab45338ad2 0x150e2b285428a6f)) (q (w 0x229dc53d0a75 0x8fc09d40018a7a 0x91c1e9413b87b2 0xf662e9800e847f) (w 0x3a29ec64b001d 0x1944007454b8ca6 0x158632a800e8aaf 0x3a2b2c64d001d))) (q (q (w 0xe6438f45698aee 0x1eae11487aa8e3f 0x2082200c3950801 0x45c2974821821a) (w 0x22ce29388329153 0x20c2430c39910c1 0x2a419f48318722 0x17ec2c885f304be)) (q (w 0x18240aa81fd03f2 0xa6429185250c1a 0x1da41918325061e 0x183c30285fd097e) (w 0xa662fc805104ae 0xcfa45bc2590595 0x7d445cc5f30166 0x23c04a825f02a2)))))) (q (q (q (q (q (w 0x17ec2e584bf000a 0xe1c1ce85fd063a 0x1814028830f04ba 0x75a0a8c29904aa) (w 0x25418e4299829a 0x22f626784ae9177 0x95418e8095092a 0x9741ce8291052a)) (q (w 0xf443a784310086 0x13b4016805102a2 0xa2443c41518bf2 0x114c3b4851c90f3) (w 0x21e245fc5ff09ce 0x114c28e487988a6 0x54430384e71183 0x230e30285fd097e))) (q (q (w 0xb5417a88790bf5 0x5ec207847a918b 0x114c43a48c78ff2 0x54430385ff09ce) (w 0x18142fe84bf0ed2 0x89e11388ae90eb 0xf4c24984ef10e9 0x17f243ac1510bf2)) (q (w 0x7f42f985910fd6 0x1424291860d03f2 0x70430788750a06 0x5442fc83d30932) (w 0x23262a4877290eb 0x148c30284b3117d 0x12a430688c90c1e 0x181c2fc825710ea)))) (q (q (q (w 0x231444a487582a2 0x2324461885f0c1a 0x181c2ff8605077e 0x17f4191832502a2) (w 0x17e412b88750ed2 0x2256277877290eb 0x17e41e9855d092a 0x37c41348bf82a2)) (q (w 0x172a461c5910b96 0x139c28e48c5872a 0x17f43b4887e9197 0x17fc273860508a6) (w 0x21fe45f81510c0e 0x8dc45fc2a908f1 0x233617d87c3077e 0xbec467c4d3062d))) (q (q (w 0x148c304860d119a 0x21d443f860f0a4a 0x17f43b4888890ff 0x1814229852109de) (w 0x54430385ff09ce 0x14047880c9113 0x85c0b88212811f 0x812049c093101b)) (q (w 0x217c30648cd81be 0xdac20b84fe91a3 0x35410e84e7040e 0x181c1b7837d0b5e) (w 0x183c2848507093a 0x4c446144178bea 0xf0c27fc5fd0216 0xbec2a485f5082e))))) (q (q (q (q (w 0x54430785250c12 0x21fc444850910ea 0x119430444178bfe 0x34c38f450785f6) (w 0x207e192881e90eb 0x21fe24a83270935 0x139c25f845310ee 0x222618885ae90ef)) (q (w 0x17ec1c3836f06fa 0x230e2ff85cb073a 0x1dcc24d80930639 0x21dc28e80938aba) (w 0xe1c22985f907a6 0x18142fe84bf0a3e 0x181c20b85ff09ce 0x2cc0ad487782a2))) (q (q (w 0x18340fc85f311a7 0x95c43f81c110be 0x172c28f85f907a6 0x105c30285fd097e) (w 0x181a42fc87702a2 0x105c0a888d59186 0x131442748d790be 0x4cc42848d984aa)) (q (w 0x214444683c690a3 0x17e41e988d90c1a 0x172c28f838708a6 0x181c2ff8289097e) (w 0xe742fd825f02a2 0x141c30284170bfa 0xf4e46b887710be 0xc7404a808f1171)))) (q (q (q (w 0x217c12a83d3061e 0x17ec2e584bf04be 0x105c1c3839d0bfa 0xa2441b408f8c0a) (w 0x105e22a88ca87a7 0x1472428c7a30a39 0xf414b485f88aa 0x147243bc2d10596)) (q (w 0x232c30348b98dd6 0x222c26a48cb8f46 0x20de1e488369117 0x206a46bc6070c12) (w 0x217c30348d9843a 0xba4375877311b7 0x10f446c85af0f82 0x17fc2fd85f50c12))) (q (q (w 0x148426b84ef0c1e 0x54430385f904ae 0x172c1bb84008f83 0x224246ec12b0b5e) (w 0x232445c88df8952 0x238e112823891c3 0x1bac472c8950a39 0x11543e088e105d2)) (q (w 0x23c0a886070bf6 0x148426b85f904ae 0x8743e586088f83 0x1c9c24c48e18c0e) (w 0x202c18b88c907d2 0xdbc14188e105ea 0x183c10e83250662 0xdac1bd85af01aa))))))) (q (q (q (q (q (q (w 0xdbc1bd85af01aa 0xf0446484fe87d3 0x1e8c47243e987d2 0xc5a27fc4d702a2) (w 0x1bac27f82f50fe2 0xfa41a082e90c1a 0x95c04781510f82 0x13bc2fa84d70bf2)) (q (w 0xfa63b485210bfe 0x13fe1b7837b1111 0xa242ae883710fd 0x1f0637588da8e4f) (w 0x11543e084a91115 0x1f063038609087a 0x16bc188c3770621 0x13fc39387c1115a))) (q (q (w 0xe1c2fc82570c12 0xe742fd85cb0a3e 0x181c1f485ff09ce 0x88444244ff82a2) (w 0x55c10b8211019e 0x1c9e1e484e70842 0x11543b9855d10fe 0x1bac28e86070512)) (q (w 0x95c04784ff11be 0x115428f83870bf2 0x17fc273839d0bf6 0x183c0a8860707d2) (w 0x183c27a836a89ff 0x7442fa80df040a 0x157444785f30836 0x124c24b83c90382)))) (q (q (q (w 0x139c27f8323065a 0x172c2ff84550512 0x147c1ce85fd0bf6 0x17e412b83e9070e) (w 0x172a1f4c1510c0e 0x1dca20dc571116a 0x13d62ae80930e4e 0x15c417e8129078d)) (q (w 0x16bc45682b500aa 0x172c1f488c30622 0xe742fd828908aa 0x13fe0a886070a42) (w 0x181c144845509e9 0x29c42a44f582a2 0x49409485910ae2 0xf1c08583110b5e))) (q (q (w 0x182417d84f511aa 0x17f42fd85cb09fe 0xfa412a8521073a 0x22d227ac1510c0e) (w 0xf241e944ff85be 0x14841ce80930bf6 0x182430383e904aa 0x139c45c409382a2)) (q (w 0x1c9e30387a307a7 0xdf417e81290785 0x134c46b82908f83 0x1c9c30382890bf2) (w 0x23c049839d0bf6 0x24e29084f502a2 0x17cc0fc81f706c1 0x201a393c5cb045e))))) (q (q (q (q (w 0x100c23a82910876 0x201c1e98606900f 0xe742fd84550512 0x24c17d87270a42) (w 0x95404785f909ea 0x54430384e707d2 0x17ec144841a8127 0xbf417d82eb0f46)) (q (w 0xfa40a8860705aa 0x106e069882687a7 0x4c409585910b5e 0x24c30744f58216) (w 0x13f2393c8950127 0xdbc27388b9082a 0xdac1be85af043a 0x16bc06a836f09ce))) (q (q (w 0x54430383e906fa 0x24c27785f50c1e 0x4c41b047278e4e 0xf0c1df83e904aa) (w 0x1c9c049851f07a6 0x201e20183168e4f 0x201c304843d11b1 0x139c1e1837d0b5e)) (q (w 0x172a41bc60f0c0e 0xb3c027810b0dd2 0x181c14182890bf6 0xf4c41b88dd106e) (w 0x183c2fa87270ee6 0x544049851f09de 0x41a049c3e9011e 0x24c2ff41518166)))) (q (q (q (w 0xd4c46f40938ed2 0x148c304860d07a7 0x17e412b860f0a4a 0x18321f4c08f0126) (w 0x183c3048523100e 0xfa4283808f08ca 0x13d42e540938126 0x1482283c5fd09eb)) (q (w 0x138c4174727875e 0x172c18a887c906f 0xdec2d7836f0bfa 0x95c30585ff09c6) (w 0x17fc46280930bf2 0x22261e48482910b 0x1552445c4e306d1 0x106c2c848958796))) (q (q (w 0x22b608581310b96 0x10f430384f10be9 0x22d627d84f7043a 0xda2113c2270be9) (w 0x114c2aa48b981aa 0xc3b582d08aab 0x1472461c297007a 0x110c23c48c589c6)) (q (w 0x8e246ac2371193 0xc2c11080f900f2 0x17d42d7812b078e 0x172c06780df01a6) (w 0x2214290839d1116 0x1e6049860b062a 0xd2c46bc0a70675 0x23862c885cb11bb)))))) (q (q (q (q (q (w 0x6e411c48e5824a 0x20ac3b9822111cf 0xe7418585fb089e 0x16bc47283c1078e) (w 0x2214307807906ee 0x1824271860d0962 0x1e6049860b062a 0x17f246ec8dd0b21)) (q (w 0x113c28e407980f2 0x23ae25885fb11d3 0x172a476c40b0c09 0x4c447048ef91ae) (w 0x23ba470c4b1062a 0x24c30588ef8962 0x5400748f18bfa 0x16441a088f091e7))) (q (q (w 0x95c2fe831506aa 0x23c6049860b0bf2 0x183247ac4e31055 0x237203cc07911e2) (w 0x17f411785f303ee 0x11b414848dd8b96 0x181c44488f19082 0x222622c84550c0a)) (q (w 0x23de1e4849d0905 0x183c24f888911e9 0x17ec2fe831511ba 0x22142fc8155078e) (w 0x182c271860d0962 0x23ba03cc0790126 0x182c2fe83150682 0x1e41aa85910126)))) (q (q (q (w 0x1e630685f904ae 0x16bc02a80d30209 0x1ffc30748898b96 0x42c09588888fff) (w 0x237647085fc9113 0x225a470c0930c16 0x238403c4897862a 0x127c26340798c1a)) (q (w 0x23e6270851c91c3 0x23b612c825f11d9 0x23a2475c8eb0c11 0x44c41348fb8962) (w 0x1da403c85fe91fb 0x23fe069810080f3 0xac622a82890561 0x13c430383110c1d))) (q (q (w 0x15406981050ee6 0x4ac2b885af0b96 0x147c1e0810b0266 0x24062fd888500f2) (w 0x135c24f83771169 0x182409585af0c1e 0x182c306890102aa 0x221428f83c10126)) (q (w 0x1f2203cc5ff00f2 0x28c14547c986ee 0x23ba051c26104b6 0xd0430685fd062a) (w 0x95c03c83550b22 0x1e6049860b0bf2 0x17fa12dc82b0c19 0x22ba03cc76900f2))))) (q (q (q (q (w 0x1822130c5cb045e 0x138c2fd828b91d2 0x87c11c48b58bfe 0x23c2480c1bb11df) (w 0x12ec2fc889111ee 0x17f42ff831509c6 0x17ec1e388b510ce 0x17fc27184bb073a)) (q (w 0x984049860b0bfa 0x1e41a988850782 0x181a45ac5f904ae 0x12ec13088b5082e) (w 0xe742fe85fb0bfe 0x2214049860b0782 0x17e412b807906a6 0xddc069888a916b))) (q (q (w 0x17fc2e5812b0b5e 0x23c418a85fc91e3 0x17fc45a80930c16 0xc5424148b58c1e) (w 0x23de053810691e3 0xa42481c0cf0e3d 0x110c23b49058806 0x242625d85fc920f)) (q (w 0x172c45780d31145 0x4c409585910b5e 0x147c1e082610216 0x95c1a98885116a) (w 0x1da42ff80790bf2 0xdf443e85ae80f3 0xc54271807906de 0xda243ec0930c16)))) (q (q (q (w 0x1ffa442c0d306ee 0x10c41e484b109c6 0xa2447682b28fff 0x17e43ff860707ae) (w 0x182c2fe83150c1a 0x113c2e5857100aa 0xa9417d85fb0c12 0xf1c16a82fd053a)) (q (w 0x147c2fe85cb10fa 0xace04980790f86 0x23a23ffc3b10a41 0x221a43ec4b109c6) (w 0x1832443c5af06ee 0xacc049860b11ba 0x138c1b342b38bfe 0x8bc0fb85f2916b))) (q (q (w 0x3e4043809e91bb 0x23742e5408781fa 0x1e412a8361013f 0x1b8423a48dd8566) (w 0x23d422786090dc3 0xd0425882a90546 0x23ec30448e9893e 0x23a427183c305f6)) (q (w 0x24c30580790bf6 0x12c422086e091d3 0x23ac46d88ed893e 0x17ec03c88e90766) (w 0x182c1a084b109c6 0x2374307860d0126 0xe8a46ec2b30bfe 0x23a628e8367055a))))))))) (q (q (q (q (q (q (q (q (w 0x96a43ec87d0c19 0xf3c2e5425b89c6 0x23d618a88e891d7 0x13da47dc30f06cd) (w 0x73427b490b893e 0x243608583a6839b 0x1d8a487c2250b5d 0x127c39f89118432)) (q (w 0x245618783689227 0xb5c2a1855f0399 0x245e22a85f70c06 0x127c48b890d1225) (w 0xd3c43e86090c1e 0xd36306825b069a 0xd9a1a7c1bf0471 0x7342af85430626))) (q (q (w 0x115415682d905ae 0x180c30783a3093e 0x96c43e860d0bee 0x21020e6c85d069a) (w 0x9dc23b425b84a2 0x6fc23d42ad88f2 0x13b41e8884e85af 0xb4129886705b3)) (q (w 0x23a418781cd0c16 0x1812189c8db0f4a 0x944420884d07a2 0xaac2fc84ed00a2) (w 0x236c474830f0c16 0x1bac3d281cd0626 0xc4e1e88430839b 0x1420e6c85d0399)))) (q (q (q (w 0x1eea1a6c2d904a6 0x7342ff455f893e 0x1eee26b8520839b 0xf44426c8250625) (w 0xfdc13983f090bb 0xc4c14f884090fb 0x76c10b48e987a2 0x244e0718214921b)) (q (w 0x7360e6884b0bfd 0x1642425c1c70785 0x245e1a0835b11ae 0x18042fc81c7078e) (w 0x94c37585fd039a 0xaac46e85cb0516 0x127c3e485af11ca 0x1bac2ff83150c1e))) (q (q (w 0x18340e686010bfa 0x222c06f85ca9233 0x17fc18a891906de 0x222e2fa860b0bfa) (w 0x17e41e884431081 0xaac43384ed04a2 0x180444580930dd6 0x210637588db039a)) (q (w 0x21741a6828311f5 0x2418e434d89da 0x2104145488b852a 0x101440148418dd6) (w 0x23ee27885209007 0x210637588db1082 0xace46e83b50565 0x180430688e5110d))))) (q (q (q (q (w 0x17f418a86eb039a 0x11644018604876b 0xed41e3836f118a 0xc541598301122e) (w 0x127c42085cb0bfe 0x183c30682ab0c16 0x73430086eb0bfa 0xed637588668567)) (q (w 0xed4401c405062d 0x180415980930602 0x2114375828b039a 0x58c21c41cd8c1e) (w 0x87c0b182148567 0x210614482b4876b 0x10c2422c379074d 0xb6c1d34825904a))) (q (q (w 0xfbc00e814e85b7 0x7740fa488787e2 0x11d40de830883bb 0x110421848dd88ee) (w 0x245e204825691cb 0xa4248cc40707dd 0x12b248dc3ef04e2 0x100c448891d8662)) (q (w 0xcac15186c0923f 0x94c20484ac8d83 0x248e22084749243 0x84410a809103b5) (w 0x94c13b84ac924b 0x248422188dc924f 0x113c30286090806 0x12b246ec2ab08b2)))) (q (q (q (w 0x181430482550806 0x147422c844f11ba 0x17fc27184bb039a 0x231430548dd8c16) (w 0x237646e85fc918b 0x954256840310cd 0x2374271892100f2 0x17fc30584bb039a)) (q (w 0x94c12a807890cf 0x138c433828a91bb 0x219e2ff860b0976 0x1d8622c844f0ec1) (w 0x217a433c8670bf9 0x17fc303860b09c6 0x217e305890910ce 0x182c27188f50bf9))) (q (q (w 0x17fc1b8885f0682 0x1804307860b1212 0x1d863b0851c90cf 0x12e444b492989c6) (w 0x17f425d8928912f 0x24a62ff860b039a 0xa2c491c1c71245 0x17e417488dd09c6)) (q (w 0x73443385fd0976 0x24a42ff860b10be 0x138c2fe84bb11b6 0x200a145c60b0bfe) (w 0x37c381485f84ea 0x17cc0fc81cc90cf 0x73246dc5fd0986 0x1d8646d84dd0ec2)))))) (q (q (q (q (q (w 0x236e26e88db0a39 0x181c1e881f9110d 0x236c22c84550c0a 0x183c0e6828b0ec2) (w 0x110c23a41cd8bfe 0x124c45d84948517 0xd9c14188b68ec3 0x236e1a088b78672)) (q (w 0x114c3d184030c09 0x13e430049298c0e 0x24ae18a833889f3 0x24b6165827104d9) (w 0x12ec18a888111b5 0x7342fd84e30bfa 0x17fc1a0860b0c02 0x2426484860a91b7))) (q (q (w 0xf8612c83cb07c1 0x1d063a087e90519 0x96419f80ff0b95 0xd9c1b482830596) (w 0xc5427185fb074e 0x150c250848281ff 0x14dc22f813b05ca 0xcc146854d0a66)) (q (w 0x180c1b383690536 0x73407f84e30bee 0x183c1ef8413062a 0xa360fe859081ff) (w 0xb5430083a30692 0x17f4462860b01fe 0x11e207fc6011212 0x9b20dec443037a)))) (q (q (q (w 0x17ec2fc89211136 0x182c18a84e3039a 0xb962fe88c50d8a 0x15c41d3811f0519) (w 0xb9422fc2d505f2 0x242446280ff0d8a 0x180446d81cd0bf6 0x16441a4833881ff)) (q (w 0xfbc443825903f6 0xf5c49484530c0a 0xc5446280ff0c0e 0x18042fc89090bfa) (w 0x7ec44340ff8c16 0xce627088c085cb 0x181a07fc0ff0bfd 0xc5445b44a19182))) (q (q (w 0x18042fe87a50a67 0x17ec07f860d0962 0x14de30584e3039a 0x14dc16a87a50745) (w 0x3fe2ff80ff0c02 0x239229bc4d91215 0x138c2994543851e 0x1cfe24f873e8a9b)) (q (w 0x13da3f4c8c10c09 0x118e24f83a308c6 0x3fa44dc31b04ad 0x130c45748c584ba) (w 0x181c26d860d10a2 0x22be30788c50bfa 0xd323fbc29f0fed 0x1bac465860f09ba))))) (q (q (q (q (w 0x3fc45784c50bfe 0x23142a285fe918b 0x17ca2a2c8af0c1e 0x164428e84c303f6) (w 0x12a424948af8692 0xbbe14782ee918b 0x13e2465c3a50c01 0x130c2f988cb03f6)) (q (w 0x13b425044f98bfa 0xbe418b44a189ae 0x164408f857111b7 0x23ac37c48e58c02) (w 0x232c472835704ae 0x7342fd85f910be 0xd5e2a284030c02 0x128629084a10c09))) (q (q (w 0x128237cc2ed0fad 0xd5e07f84f906ae 0x95c1798409062d 0x128417687948943) (w 0x12fc302840311be 0x94445244f98bf2 0x137445b85fc8f2b 0x1024028830f0bfe)) (q (w 0x7342fd88810516 0x136c40387e88faf 0x13e43eb885f8c0e 0x183c0e685fb0bfa) (w 0x3fc30083571102 0x97442f43578a8a 0xd042fe84f90c1e 0x117c0e685fb0c1a)))) (q (q (q (w 0x17ec07f860106ae 0x3fe2a2860d039a 0xd5e128825506bd 0x8e21afc0b3087d) (w 0x6ec22fc47902fe 0x1e941d2810b0faf 0x13143d28881098a 0x7560ea821690bf)) (q (w 0x13b443b8273062d 0x1802179c2f304a2 0x3fe07f854510be 0xb843a0803306d1) (w 0xd1426e8603074e 0x104c1d2882d0686 0x17fc2fe83150bee 0x182c3078601039a))) (q (q (w 0x118c28e40338c12 0x12ec26e860d0f4a 0xcc42842e18bfa 0x182c2fe84bb09ba) (w 0xa32019c5ff0c1e 0x18241708033022a 0x183c2ff85cb0c02 0xa6c2a740338c16)) (q (w 0xd9c05880ad01ba 0xc2056c107020a 0x2b41b3836901b2 0x137430183a70063) (w 0xe941a2834310da 0xc5420985f70bd6 0x183c30585fd0976 0x18040e685cb0bfe))))))) (q (q (q (q (q (q (w 0x1fa420182e4815b 0xf5c1d283490b22 0x18042fc80ad0c0e 0x182c25d860f09ba) (w 0x2b601985fd0bfe 0x180405687a51165 0x2282056c5ff0c1e 0x2b41e78111121e)) (q (w 0xce2e586010066 0x101c416830f00a1 0xf4442e82e50506 0xd242c888ab0c1e) (w 0x13742fe851f074a 0xe92056c5ff0c1e 0x17f405687a3115e 0x20742ff860f09ba))) (q (q (w 0xc3c018851c815b 0xb54145840900a2 0xd141a184f9074e 0x180c20983a50682) (w 0x7342fd85eb0bee 0x1282018c60f09ba 0x1814254880705da 0x17e4494845309aa)) (q (w 0xd0427c851d0c0e 0x172c2fe80311196 0x17ec2ff860f09ba 0x3fc01980ad039a) (w 0xc6300881d0c02 0x137428e834d0d89 0x6e445040338c1e 0x16bc11281170ae2)))) (q (q (q (w 0x172c30080310222 0x1804458860e8063 0x99448c40318062 0x2b639e857080a3) (w 0x172a058c3150675 0x14ca06cc5fd11ee 0xc446e8725073a 0x13742fc81cd0bf6)) (q (w 0x374019860a81bb 0x1bac2ff887705ae 0xdbc13d82710bfa 0xf0c1a0807905d2) (w 0x1c941ce83c50f82 0x17e40e685fb11ba 0xce01881290c1e 0xd8206ec259067d))) (q (q (w 0x1c941ce82d104e2 0x17ec2fc803111ba 0x12ec44640ff839a 0x24c30580ff0bfa) (w 0xe74168825904e2 0x17ec01888dd0e4a 0x2c207fc5f9039a 0xa3625d828b814e)) (q (w 0xa6e02788f70bf9 0x4942e5859101fe 0xe741df83c30216 0x17ec01888dd0e4a) (w 0x164207fc5f9039a 0xb4402782af01b2 0xdf403c83c504e2 0x2374392839d01fe))))) (q (q (q (q (w 0x17e40e685fb0062 0xb5c08985ca85af 0xe741e282af0b22 0x7342fd88dd0e4a) (w 0xdf401985710bf2 0x182a019c03101fe 0x17d41b383150a92 0xb3c14185fd0802)) (q (w 0x17ec46e8725073a 0x137401885f9039a 0x172c2c8829b0c1e 0x17fc019810b024a) (w 0xce01880ff06de 0x17f418a84bb116d 0x1c941ce83c50682 0x7342fd803111ba))) (q (q (w 0x17fc1bb84d90bf2 0x3fe01985af0c1e 0x17fc07f88ad0bf9 0x3fe01985af0062) (w 0x1644168804f01b1 0xf0c1ad82710216 0x1c941ce8385077e 0x17e40e685fb11ba)) (q (w 0x182c04982510066 0x21da018c03101fe 0xa0c1b5403384e2 0x3fe198825681b3) (w 0x17f20e6c37306d5 0x182c3028341112e 0x18342048403011e 0xc429286090a46)))) (q (q (q (w 0xa6c28383c48537 0xc401f85fb0bfe 0xc42928609062e 0x354418429b8c1e) (w 0x87c2fe85f505af 0xdbc1bd85af0472 0x17fc23988890782 0x17e40e383530bf6)) (q (w 0xc1c2b885230c1a 0xc0417d83e90c16 0x1494304803f0536 0xf02170c0310c1e) (w 0xd4c26a83311112 0xb8401885230c1a 0xa6c0e383070ae2 0x17e430785250c12))) (q (q (w 0xc401f85fb0bfe 0xb86069852e8537 0xb9612b82a908e9 0x24b2030c0610061) (w 0xf0c14f82a91092 0x17fc2fc82e90a0e 0x182417a85230c1a 0x180414d80310a4a)) (q (w 0x8dc23c434380c2 0x181c1f08876868b 0x182c1a2889911aa 0x100c2048605011e) (w 0x1834282850307f2 0xbd41a183c50a46 0x183c14d85250c12 0x23e03086010062)))))) (q (q (q (q (q (w 0x23c1a2c23708f5 0x182417a8343078a 0xc414d860f0a4a 0xfba030c0610c02) (w 0xbac174408f8806 0x172c05387668537 0x1644145860a8687 0x140c1ac835d0126)) (q (w 0xfc2e585fd0682 0x17fc01888d10062 0x24e2328030807f 0x164402a81130685) (w 0xf1c18381fd0ae2 0xfc27a85cb0bf6 0x17f41ce80930c12 0xc429386010bfe))) (q (q (w 0xec43eb403f80c2 0x149c300803f075e 0x182403080310c1e 0xc601888d10126) (w 0x182a01fc2e71089 0x98401840618aba 0x42c09380ac8127 0x9861e483e2815b)) (q (w 0x1ec2145c0c501f9 0x13321a1c5150a12 0xd3628a850907fe 0x8bc08a88730be5) (w 0xf8628483a4879f 0xe921f4c10b0062 0x172c0188509079e 0x89e10f8226879f)))) (q (q (q (w 0xe9a1e7c8b1079d 0x16442b882e7023e 0xc428481fd0372 0xd4404f859087ff) (w 0x22c41ff44138c1a 0xf3c20982270472 0xfa4113c6090062 0x16ba1e7c60f0c02)) (q (w 0x18241e78379015a 0x2b63078601044e 0x2b41a880930c19 0x1804018809f0b22) (w 0x2b61e8840a8127 0x189a113c4dd0c31 0x115430a43cf86e2 0x21c431343e98c3e))) (q (q (w 0x104e0b4821687ff 0x10e2232c3511165 0x6cc0d144a187a2 0x13e61b8861889eb) (w 0xea2283c44b0fe5 0x1f2a1c5c3490716 0x1940d043a989b6 0xdf41bd82568a8b)) (q (w 0x1e822aec3bf0a9f 0x113c3108571836a 0x132a2f5c45d0be6 0x132a2fac5130a0a) (w 0x127c28985050682 0x45c39e45f78c4a 0x13e431346038ae6 0x1d0617383a28dd7))))) (q (q (q (q (w 0x11442f980650ae6 0x53a3b3c5170a0a 0x18820ccc0150332 0x18540cc847b0ece) (w 0x2023b3c61d07ea 0x11442b985f30366 0xe94310810b022e 0xb3421285cd08ea)) (q (w 0x145c28283410ece 0x17ac30a827d04ea 0x9c413d83ef0dd6 0x6d423d47678c3a) (w 0x115c2b885f28f4b 0x1d9c30f844b0c42 0x18843d285f28ae3 0x9ec2b8844d08b6))) (q (q (w 0x6d42f9457184ea 0x10941f9861d08b6 0xb2c23d84750332 0x188a212c615073a) (w 0x17343668767851a 0x1094310844d0c3a 0x1b5c43b85170c32 0xd6c1ce85930c2e)) (q (w 0x17ac30a85710c36 0x94c13d827104ea 0x10961a0861304a2 0x188423d819907e9) (w 0x187c229861d0896 0x15c615088768333 0x11e22f5c25510ed 0x95c15086d7836a)))) (q (q (q (w 0x109430982cb0bd6 0x112c31084570be6 0x17ae30f84550c2a 0x66423a82a10599) (w 0x112c31083570806 0x17ac1ce84530c3a 0x66630f84550c2a 0xd5e28b850510e1)) (q (w 0x189a3e5c3731105 0x1942b9811706ae 0x1fce0da81a08fd3 0x1fa416682970086) (w 0x173430d86190332 0x188430a85eb073a 0x115c22584550be6 0x11e20ccc3410c3e))) (q (q (w 0x6fc22f42cd82fe 0x117e08581170ae6 0x164a1abc3570b9a 0xc5447682af11ae) (w 0xd5c30d86170b9a 0x14141a086130c4a 0xd5e0cc85170a26 0x248c22c84030c39)) (q (w 0xe741a982e90c2a 0x117c1d245eb8c26 0x17ac30d83710b9a 0x145c282834106ae) (w 0x189c30c86230332 0x23d4299861486af 0x1414423453386e2 0x17322f5c49f0a1a)))))))) (q (q (q (q (q (q (q (w 0xabc2c98617051a 0x110431385eb0c36 0x145c1a086130876 0x1b822f5c6230332) (w 0x14ca2f5c5eb093e 0x144c28685190a0a 0x1852299c6270a2e 0x100c30e879508b2)) (q (w 0x186c1a982e91246 0x6641a086130a66 0xd5e30b83570c46 0x189c1ab85eb0c49) (w 0x188c28985050682 0xc8c24943578c32 0x9741ab432d865a 0xd041ff45338332))) (q (q (w 0x186c22f85170a0a 0x116430a85cd073a 0xffe30c85330c3a 0x18540cb845d0be5) (w 0x11042a184790e9e 0xf441fb832d04ae 0x184c1ab84ed07fe 0x180a1abc199084a)) (q (w 0x11442f9851700ca 0x18541ce861b0b9a 0x32c04043ff889e 0x4542b985930366) (w 0x1bac1d2810b022e 0xe742e6861b07fe 0x11442f985170a0a 0x188422786150682)))) (q (q (q (w 0x21c21ffc52106ae 0x15cc1a9861b022e 0x1942e682570816 0x189c30c828f085a) (w 0xffc28f82cb05a2 0x113c30e85f30c2a 0xd5c310844d08a2 0x145c28283410c26)) (q (w 0x68a0ccc199084a 0x37c454435780c6 0x141443243ff8a32 0x186416a840b8a2e) (w 0x18641ff85cc885b 0x15cc30d874b0c22 0xbfc152829d05f6 0x17cc22786210332))) (q (q (w 0x10b431342ff88ba 0xd041d9861b07ff 0x11da216c5210332 0xc22299c3ef0846) (w 0x100c1a98533036e 0x13b431386230bee 0x18741558199085a 0x17cc227862108b2)) (q (w 0x109417f825708ba 0x1bac1d142ff8c26 0xe8e28b85050682 0x185c2c9825d0ecd) (w 0xd041ce872506aa 0x185430981990a2e 0xe8a17fc5cd05fe 0x186c0cc83a385aa))))) (q (q (q (q (w 0xf4419642ff85fe 0x14ce21f8610885b 0x21a217fc2ff0c31 0xb5428b85050682) (w 0xbe42b982f50c36 0x18540cc844b0c42 0x173417f861f08aa 0xbfe191831c8333)) (q (w 0xc8e17a83a30c35 0x18621d1c1530349 0x185a2f5c6231256 0x145c28983411256) (w 0x188c2fbc19904b2 0x1b5a301c61909da 0x18842f982ed0882 0x1b8630e844d08b6))) (q (q (w 0x185c12c83130bd5 0xa3c28b8513088a 0x66430183410dc2 0x1b8621581a48bd7) (w 0x17de31185f70c31 0x102c1d282d508bd 0xd041b885170a0a 0x187422686210c4e)) (q (w 0x95c30c85f7085a 0x180c2f58613084a 0xb1c00e86e08817 0xbd413687f90ed6) (w 0x18840cc839d05d2 0x187422d85f3089a 0x95c30185f7085a 0x117e30984250bd6)))) (q (q (q (w 0x117c30d840b0b99 0x68c0b781a48817 0x11e41f6878688bf 0x17cc0cc81b508f6) (w 0x1874225862108ae 0x17ae205861f08a6 0x187c22583230c41 0x100c3d243238816)) (q (w 0xc8e19185ea8817 0x17ae1a9892305d1 0x17cc22081b508ed 0x116430e840308ba) (w 0x115430f844f0c42 0x68a2fbc3230c2a 0x692370c309036e 0x743708849084e))) (q (q (w 0x17dc1358291002e 0x109430984030bd6 0x187422a861f0332 0x17cc227862108b2) (w 0x666191861508ba 0x10b4311849f0be9 0x189422c861d0682 0x184c12b86270332)) (q (w 0x185421284550c3e 0x180c30f44278646 0x17d6191861508aa 0x10a42904427884e) (w 0x110423c442988f2 0x115430f844f0c42 0x188422e85f3036a 0x185421383ff089e)))))) (q (q (q (q (q (w 0x1b5a1ffc3410646 0x11742f985210766 0x113c31083ff0c36 0x188a1ffc3230c2a) (w 0x95c313842d0f62 0x18942fa83ff0882 0x187c30e86210332 0x185422a8459089e)) (q (w 0x141428984250646 0xa5a0ccc3410c26 0xa8414a4323853a 0xf0a1ffc4390866) (w 0x6e4471442585ee 0x17d6114851c884f 0x159e041827f0acd 0x17de10a80910421))) (q (q (w 0x1eaa058c4bb0161 0xa241b5460381aa 0x34c1ca81048daf 0x47608e85ac8dc3) (w 0x64a375c7b90bd1 0x247426a4193827e 0x1e960d887968ecf 0xb423f4c1d70935)) (q (w 0x59c48643238646 0x20b62018152903b 0xfda422c17508ed 0x85c3154847829e) (w 0x107a10bc1c10392 0x5c1fb441f887a 0x100c1f84851802a 0x21960e0820290bf)))) (q (q (q (w 0xf14434c37b0e49 0x220614f829690e7 0x11d2444c2730ed5 0xa8421c488d8812) (w 0x149442d48998866 0x2296196876090b7 0x22a602b805d0add 0x22a42ea80530af1)) (q (w 0x1dd63ba80309153 0x22ae118822d0b99 0xcea456c05d020d 0x7ba457c0b30986) (w 0x3442da48b18152 0x170245bc62b0baa 0x232e31b85e301a2 0x178a468c4430865))) (q (q (w 0x235631087570e3e 0x16742ec88270cd9 0x130c33648d78f66 0x235c38188e58c32) (w 0x16ac41385e891af 0x21b246bc8d70cfa 0x19fc33788eb8986 0x235e46b861b0d32)) (q (w 0x235c292852d0d31 0x7f446a88ab08a2 0x39401680fd0216 0xa5442887510342) (w 0x8540678041001e 0x5fc21c8283070e 0xf7c219817b0302 0xca440f88d1100a))))) (q (q (q (q (w 0x75c0b1889904ae 0x13541228495012a 0xb62908493114a 0xb601682530ec1) (w 0x73628d85110399 0x672030c23100c1 0x4c439848a582e2 0x8bc11583190c36)) (q (w 0x1c4c2e648d583ee 0x20fe116883e8e27 0x20fc18c82290be5 0x14441b5422983ee) (w 0x235438943198a36 0xe840fb821f0452 0x121a114c1310472 0x17943e385d70ebe))) (q (q (w 0x85410784ef0382 0x220a41fc5150a22 0x175c2f483770ebe 0xe41ec85f70bb2) (w 0x14440d0819d002a 0x14241d348d7819e 0x235c41f48ed8a36 0x20fe0ae85db0b5a)) (q (w 0x6840ce803911e5 0x8bc309815d11af 0x23d618a888291e7 0x188c1b889098c2e) (w 0x17dc27786190c4e 0x57428880cf11e6 0x34c48448f3845e 0x189c311861906f2)))) (q (q (q (w 0x16c4479821509de 0x48c41f822f11aa 0x144410f815d0472 0x8a611481fd03ee) (w 0x8a40fb88ab013d 0x8bc1158610813f 0x27c41fc7130453 0xa240e6409f83ee)) (q (w 0x27e0d6809e839b 0x76a131c8ab04c5 0x22ae10a820f09de 0x27e0fb809f04c5) (w 0x235610a85f711ad 0x24262e988f382ba 0x177a243c315090d 0xb7c28347f58fea))) (q (q (w 0x13bc3c883e29217 0xf8e28c851509e2 0x235a3c8c7c70991 0x1424485490d8362) (w 0x6740f8820e9217 0x125443f84ae921f 0x146416e88409233 0x21f413542dd8a36)) (q (w 0x24761e883f69083 0x85247ac51111e9 0x171a494c15d0fce 0xada497c37106e6) (w 0x24c612f851b0a32 0x24ce34483510b39 0x218a49ac1c708f5 0x218e315851b0a12))))))) (q (q (q (q (q (w 0x24de31883730b65 0xdf41e182a701f9 0x24ee27883fe9273 0x24bc2dc83790d15) (w 0x1fb63f68666927b 0x161a49fc93d0749 0x132a4a0c58b093e 0xd0a4a1c5150a12)) (q (w 0x1f0c1c2434386a2 0x8b42fe47c38782 0x146c1f049458c2e 0x1cb411783d887c3) (w 0x24ee0b4893a928f 0x10e21f0c34907c1 0x94c1c2494982d2 0x24f43d4494b84a2))) (q (q (w 0x25364a588168f53 0x253e2ed822f0c35 0x2546310822f0bc5 0x254e1a887c71285) (w 0x21ba4aac5e70bca 0x1072437c51b0a12 0xd2c2eb441d8792 0x23ba4acc4cb12af)) (q (w 0x2576131895b835a 0x95a4afc1ad04c5 0x68a4b0c2fd0606 0x17a200cc0130032) (w 0x13b41ea496386e2 0x24224b2c437086a 0x5fc0bd896789e2 0xc40a485de92d3)))) (q (q (q (w 0x145c28c845708a6 0x25b60b088d092d7 0x1b7a4b7c45108d5 0x1b7e26285d70e8a) (w 0x25c60ba817b0339 0x25ce2f484dd0bb1 0x200a4bac0270199 0x25de129824b038e)) (q (w 0x6724bcc40308ed 0x13ac45c497b87d6 0x17624bec3151173 0xcc43e1497f89ce) (w 0x23ea3e1c51f0782 0xdc42ec4981873a 0x9ec13886cc9307 0xf64147889a84f7))) (q (q (w 0x174c0ba81650626 0x2616132826909da 0xa4c12b831b07b1 0x174c4c284391132) (w 0x99413483d109da 0xa3c2228312930b 0x261424984a904ae 0x9941e884ed0ba6)) (q (w 0x9542578760888b 0x21724c2c3d109da 0xf64149898789da 0x21ec2d649898636) (w 0x7040b8817301f6 0x262e38985cf09ba 0xdc44c588010865 0x137429181550bb6))))) (q (q (q (w 0x5fc07d85ac9003 0x137421d88d90302 0x104444348d98bd2 0x23643a781611317) (w 0x74c04885cf1002 0x261c14983d90dea 0xccc2ec85e90a46 0x21fc4c48493093a)) (q (w 0x261412b881f085a 0x9a413284450bce 0xcce1e884ed0ba6 0xa5412a88bb109d) (w 0xf44199804309da 0x9ac002831c888b 0x126c43f825b1003 0x13b42e9842b088a))) (q (q (w 0x213a12dc33307a2 0x226419982531116 0x11161e884ed04b6 0x111414a800304d5) (w 0xf44276825b1132 0x213212dc9870666 0xf4427682511116 0x200412d84a90666)) (q (w 0x111612d84a90666 0x221c00e81d307b1 0x584267884d87e2 0x12a42e982571132) (w 0xf44276849b04b6 0x1177 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(12,96768768532615),(22,75567051303474946289451190),(24,95663820357678),(25,70730351779220016003121353),(31,316950433158321369037293199377),(40,1121523315976560841),(48,806239998461861919),(60,8301953677456122576942),(67,66498742345056558871937164),(71,1121528813870399686),(73,1080987067548942382),(78,1013431976244936864),(79,1253439),(81,16617195862012337906097615151594414103),(86,74962367014719950362837190),(88,4243174525351855054870),(108,7489927584763838423066),(110,7342335617775316910102),(127,1103503418432487618),(142,702614870398582801),(155,2170465435547780508135207559380998),(156,11289920813158069854226),(157,194620672491619),(158,1747451634491129890),(168,28412966773666026682048526),(170,1085491220020134095),(173,531454995955179542),(182,73450914385104509913620614),(201,6161707950666083065870),(204,119309226336310),(222,132506923434129),(225,2028404386284037923460473700827142),(227,1085491219483205826),(230,32342344752912631104512026),(234,9224466514379973804179),(238,8929061901822569136274),(267,619032285594986893483075625011),(275,100063947743286),(276,102266795712543),(286,12470512451469814947858),(287,15705358563),(292,16175169744),(301,9150679564477508673566),(302,16309379294),(304,8375353294700285845542),(305,12215238719),(309,113263121064070),(310,69521425919072440090689730),(317,1094503917571219657),(325,66498926812497295967461516),(326,34760085711682396609568793),(328,8560329705973794537666),(330,113263389532298),(331,128656552321162),(332,8523233530002002821255),(333,9187491977934554128578),(342,132506990485680),(343,1013429226861772953),(344,3948026620171965292614),(345,1126029114627145915),(358,132505111339184),(363,4243165518152532975645),(364,9150679564477508780242),(365,38689795628729639025369120),(366,32342344752912631104413710),(368,27505977261037230997348369),(369,1044962122311196807),(370,72846340916443688849703106),(372,1121520016837673154),(375,8670969627573977489550),(377,9261360032217696952521),(383,14564352146),(392,37782879889577333607358493),(393,9224466541322371391690),(395,16175136976),(396,414381198463721498),(398,14228807826),(401,70730351734181270345859210),(406,1126033512673779925),(409,8966176092742760325150),(412,38689980177242316977455166),(417,4612231017210728407065),(418,132506722107553),(422,544997683224895529),(423,132503768924305),(427,792729752825897095),(431,3357699267022003896351),(448,15034196124),(449,38689795628729638756548625),(453,4722803379867624931353),(465,8486322025257252274310),(468,4722929494952654897212),(469,4169401060405654323217),(474,137454725587098),(486,436879402505281550),(487,819708464737247286),(489,9187573055923462873301),(490,16242229475),(492,80273610948638),(493,8892371093803075444872),(494,13724918087124272185396),(496,3579082729298355027993),(497,75866994731532538408648734),(499,9224457534123116462282),(500,1053955574717079606),(511,9224430507025847632010),(512,414381198463688735),(517,1121528813870252207),(521,9224430485583491883162),(523,38689980141206372327481406),(525,27506272408942410350174233),(526,8375371309099063795754),(527,37783433377478385053810730),(530,8302034753246746378385),(531,10738704529),(532,8892389111500186714283),(534,9224466540772347027669),(543,409860003831472150),(546,74055672627488779979513886),(559,11745411214),(561,174245343525708220499559552772610842132568),(562,4612231007314720849945),(578,36876591452328370553446455),(579,36876591452328370083913778),(592,9224466540772346904746),(595,1085491219147604103),(598,1121529363693240532),(611,544999334170386520),(634,96218408689806),(636,819723858168487990),(639,34156213111191290935238673),(643,4722929494952654798896),(647,4538178282903713300502),(663,2914864804417272758289),(664,14351864145614343323654),(665,56221765636780341953028118),(666,1842027226665910306),(667,4722929499351238410332),(668,75565021909394469290369158),(669,3350835),(670,1035908187906162790),(671,3468253615829677219862),(672,4722911483302723199001),(673,9224457533572756660429),(674,932341891634380945),(675,15052993570294320398402),(676,16309272763),(677,1089951383434608754),(678,36890296136771818839529418221750517847),(679,1013431425616593053),(680,5756068777307792465944),(682,35667259750294327170621519),(683,1080944184179867760),(684,3468402267055859392541),(686,68010268680583500262817949),(687,316950433490470860305430569052),(688,1116972981198831736),(690,1053922586415644778),(691,70427603630808318149271692),(692,657604719695413264),(696,71637488888306755050234054),(757,75264524660127665011499202),(762,38690127764707354199154735),(763,1126003273486385299),(769,4612167953619255418909),(804,1008886590141939808),(863,126457662546031),(864,121510599205058),(865,36574175502955781330493519),(866,131956831797359),(867,33247747651866065744683025),(868,35667370426252419142180911),(869,8264979067335235330075),(870,1094503917638443206),(871,4464621033075656900678),(872,1035930175721955355),(873,38689980154717171209453627),(874,38690127764709004070862910),(875,36876185524866912287842330),(876,1058448728514674830),(877,33249260347934903160397866),(878,7711315536895518900256),(879,576527280542326814),(880,3357586662186302021646),(881,15704998011),(882,16644882551),(883,131956831281259),(884,28413114347620815381717006),(885,36876406957861637647056926),(886,136351656632407),(887,16644489335),(888,136354878374007),(889,1835103),(890,8965991420966902775942),(891,136355079839911),(892,1085484072456282306),(893,4722911483303327227992),(894,75566571647559795528253579),(895,1126032413765787787),(896,28412044404924499361996814),(897,563003285842771994),(898,103914385932346),(899,8302034746649273958553),(900,8892344075504450134176),(901,80273610948694),(902,8892344075504450085024),(903,3578812482531904110606),(904,95),(905,102266795712542),(906,12483256378),(907,707150362641645626),(908,80273610948732),(909,837749804301860922),(910,247613398103517356856889901090),(911,391843406298734618),(912,1040432131049119914),(913,1687647),(914,1013426478418354370),(915,137454054777041),(916,16644014199),(917,12214788126),(918,819735405792378934),(919,96768768458891),(920,12617900192),(921,100063880601687),(922,1040432131183337622),(923,1117015865104736310),(924,136354475204704),(925,131953274617967),(926,4169401061505165950993),(927,4722929499351238279228),(928,38689795628729639025442833),(929,136351925067834),(930,16643973150),(931,1013429225385042039),(932,131955220668446),(933,1062978718233223343),(934,1117015865104982112),(935,1094504467595583658),(936,16779059407),(937,8658034718),(938,1013424823445880910),(939,1121524407836917846),(940,136354475286653),(941,136354475286558),(942,136355549806721),(943,1130506316646342686),(944,1126034063570518228),(945,16174776480),(946,131951596937240),(947,1121529363693281496),(948,11677720622),(949,126457260597382),(950,68009899709672679297040544),(951,131956831969391),(952,102266258841646),(953,12483674175),(954,113261375111214),(955,131957099716638),(956,1044962120432017583),(957,1040432130981970062),(958,126457662529566),(959,1089997560506671187),(960,128656685785118),(961,38690238445174546309562430),(962,15503745190),(963,130303940485286),(964,1085481871218172070),(965,132505111224486),(966,1085491219147382950),(967,126457662529622),(968,74958123727590312293236766),(969,932347939015483531),(970,71032878404546850786484418),(971,1117025214578606256),(972,131957099716711),(973,16241320039),(974,1035913683047768091),(975,1035930179346415643),(976,132505715417264),(977,131957100232815),(978,1117025214578606255),(979,1053965469784858720),(980,15033663581),(981,4612167936026263920666),(982,137454725710013),(983,4353823448651587174425),(984,4722929499351439794264),(985,4612217503663067455550),(986,4722911483303528423449),(987,36876480528639309231087642),(988,37783433377478385054007338),(989,1818747),(990,35667554709024130031992854),(991,33249407921889691792883726),(992,1013431975707648145),(993,9261369030620455633052),(994,1049409090042642548),(995,136347294523422),(996,38690238436167345779466269),(997,4501442453182267760666),(998,36876480528639309231087658),(999,435807789572486786967824457754),(1000,806209208646557718),(1001,9150422825756194070571),(1002,4353895506245625176086),(1003,16174940320),(1004,33249260347934903093248014),(1005,1126029114626760843),(1006,8744333220418295660604),(1007,1126029114626662539),(1008,4353949549441422123046),(1009,33249260347934903160397838),(1010,531454995955179545),(1011,12685009038),(1012,75566829861463123251609746),(1013,4353823448651587272729),(1014,1089984367642452046),(1015,4353697344013394558998),(1016,1049409090042642520),(1017,132502896590990),(1018,69517957539324481074241566),(1019,995414828285231298),(1020,9150670557827942711496),(1021,1085497267669557424),(1022,38690127778218153685532734),(1023,137454054776993),(1024,954879133305340103),(1025,132506654998729),(1026,9187577558973267247304),(1027,136905372786896),(1028,1941664),(1029,1085491219147604166),(1030,137451504287898),(1031,9150598492535645274264),(1032,34156212967058508257304590),(1033,9224466514380846350490),(1034,137451504222362),(1035,1013431976714641568),(1036,35667111987164161644027926),(1037,38690238463185095253000221),(1038,619043166554678857431788961931),(1039,1126033512673812693),(1040,391845605254864921),(1041,5718914035301942026262),(1042,137454725906634),(1043,3210012709596625584153),(1044,1094498968359362743),(1045,38690127778220902934364222),(1046,9187564044322872811654),(1047,36876480672772091640733722),(1048,4243165518152532975642),(1049,4722929486155488100384),(1050,3578947591070816616470),(1051,4243174525901812195354),(1052,1121528813870252208),(1053,3468253615829677195286),(1054,3468397745861227175958),(1055,12483739711),(1056,8523413688832652263558),(1057,9224471048769685119159),(1058,132506721845419),(1059,8523413684433464967302),(1060,1121528814205984976),(1061,72846082666534654858248352),(1062,4929200007689389236847630628241438),(1063,9224489063168194805970),(1064,127008760782983),(1065,28413114347605971907616790),(1066,28412671625748202878320657),(1067,36875595084923771172503583),(1068,9187577559523492823249),(1069,37783285803525794504884283),(1070,1126033513277874378),(1071,1121528813870399654),(1072,396364600662482975),(1073,510087514815253455220433485841),(1074,6604483851631446155306),(1075,4612122917623988445215),(1076,8302030243599805333661),(1077,37783433399998032659595326),(1078,38690238445171796456726590),(1079,4464548965583329427481),(1080,38690238350587407987572768),(1081,557140121215843507535409840285),(1082,3357699264821437128733),(1083,8634076139976448901318),(1084,32342566127358913182040143),(1085,37783433278372801751171101),(1086,127008761258150),(1087,1126033512673747122),(1088,128657693171850),(1089,4501442453732627988506),(1090,37783433291899545095233565),(1091,1044962122311057582),(1092,128108541304966),(1093,954879133305372875),(1094,1121528814205796553),(1095,38690127728669760617431095),(1096,1121530463808970968),(1097,36875705900513246224801823),(1098,292188609947429304022713688143),(1099,34760417766588171598618703),(1100,1126029114627170474),(1101,8966067991507826655379),(1102,69521425919072439956422731),(1103,3357573150837261385745),(1104,12617908257),(1105,28412044404924499362005017),(1106,103915661418662),(1107,581901340000791319228834185410),(1108,113259361722383),(1109,6936818044912077586578),(1110,28412671625756449282711574),(1111,3468384250458863493151),(1112,35666521691353802938302489),(1113,563003285842886688),(1114,4243174525901812154442),(1115,927843788289327131),(1116,3468402267056396263453),(1117,4969792062786667192668081632657438),(1118,16443580628),(1119,1085489020191482032),(1120,38690127764705705535979582),(1121,579425459811477041093015068872),(1122,9224493566767822184658),(1123,1117025214175772872),(1124,132506923434160),(1125,1080966175620202523),(1126,36875595084923771172569119),(1127,136905372672208),(1128,1126032413766205610),(1129,531472588476923935),(1130,75565021909394468820607146),(1131,7158129430352400441490),(1132,586850075223612832729038020638),(1133,132506722099345),(1134,1013427025824710702),(1135,9187573055923462799573),(1136,4612231017211802476632),(1137,11812470941),(1138,12214788186),(1139,12617777297),(1140,619043470594153401883691696322),(1141,316950433047627392150577594423),(1142,436899746759041056),(1143,12550799520),(1144,36876591452328370553708631),(1145,9224245838549129494703),(1146,34760196396652087761952794),(1147,28412966773653382231171086),(1148,38689980177243966513332286),(1149,15772401851),(1150,3210012709046534217745),(1151,28413114212497433196412942),(1152,16174768288),(1153,698105774689484831),(1154,75264524642109966691926210),(1155,132506923630768),(1156,9224218816400871251998),(1157,37783101309046415134425105),(1158,8892204438074390962322),(1159,56826413428426639160983706),(1160,16174547005),(1161,9224218816400468451467),(1162,7785075489943191248922),(1163,9187564044324886380738),(1164,1126036262593773746),(1165,8560329705974532784322),(1166,1094503917571063974),(1167,9187568552323835470040),(1168,1121529364297220297),(1169,72846451646454874102145218),(1170,9224462011331243327658),(1171,1121529362619441353),(1172,1126002722925133966),(1173,35667554853156912508887110),(1174,69521425959605386828398786),(1175,85768417288283),(1176,3800421136337516093454),(1177,1116976276981891161),(1178,8892375602350840627376),(1179,8264979100320718872634),(1180,68010268631032906560807060),(1181,8670987641421523443850),(1182,10469777501),(1183,5755960665082306428960),(1184,1089950282781990928),(1185,66528238829631),(1186,100067235774527),(1187,819735405792378943),(1188,9224430507025579335855),(1189,14832705692),(1190,1013431975439237276),(1191,123157516910655),(1192,131953610063935),(1193,74957865446140134232932377),(1194,9150674985000303312921),(1195,66526426415129),(1196,4722911483303527956505),(1197,12550791328),(1198,102816552321087),(1199,12215263295),(1200,1013426478418247825),(1201,53332555816990),(1202,1062978720112394410),(1203,8670816494189584703518),(1204,1067482316853862430),(1205,824250548479680542),(1206,1126032413766205615),(1207,4722875446807511826479),(1208,15906234534),(1209,1007646),(1210,65289410570967669760229521),(1211,132506655137993),(1212,1121528814205984944),(1213,8597223194668955984042),(1214,34760085716187645504610333),(1215,8255266846),(1216,129207717454011),(1217,68725987057694),(1219,133606435250378),(1221,74962256293718161576345774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577932,get4 s2577932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b42f1874910d5 0xccc1e884ed109a 0x173438984c309be 0xf6437a81d30b9e) (w 0x101c13385d70e46 0x174c222849b1176 0x96c19983d109da 0x95414a44458bd2)) (q (w 0x13b424988251002 0x2541ec826707a2 0x13b42228493092a 0x9aa133c33307a2) (w 0x124c17f84d5080e 0x96c13380090006 0xbfe19983d109da 0x111612b81f110f9))) (q (q (w 0x59444c82ff0952 0x13b412d82670ba6 0x25a444342ff87a2 0x10cc44c8257080e) (w 0x174c25481d702da 0x2400183d109da 0xb417f825b04ce 0x96c1e884ed05fe)) (q (w 0x10e444c888a82db 0x5b443f849b0666 0x99c0b283d109da 0x1104202825682db) (w 0x1b3419388bc84b7 0xa641ec426782da 0x125217fc0950533 0x13b40b282ff04ce)))) (q (q (q (w 0x5b41e883f702c6 0x140e9884684cf 0x126a14cc3f70532 0x5840b1829904ce) (w 0x5b41e884ed02ca 0x5244b481d682cb 0x15bc454881084cf 0x1dcc3ef829300fa)) (q (w 0x5b41fb813f0532 0x13b41e881650872 0x119a17fc5cb08a2 0x214403e856f0356) (w 0x114417f81d1108e 0x12bc24a82670b96 0x1044129827704fe 0x5b436683f707f2))) (q (q (w 0x17a42f185250876 0x594219818102f6 0xb203ec4ed07a2 0x1b3420382570952) (w 0x13b40b2889902da 0x236213fc5d307a2 0x7442e782990082 0x99c19485d904fe)) (q (w 0x12a440f887f0926 0x149403e840704ae 0xfdc36685d30bc6 0x10e444c843302da) (w 0x17a41e884ed02ca 0x13b41e8816511a2 0xf440b288d080fb 0x12a4056426789da))))) (q (q (q (q (w 0x101c12b40ad84a6 0x25424980ad109e 0x22640b686cd0ba6 0x1f41e884ed02ca) (w 0x101c257407d84ce 0x1f424a887f04ae 0x5b436681651132 0x1f627685d307a2)) (q (w 0x8601180210e39 0xe7417b8065059d 0x173c26f85e88047 0x1dac14f8876815b) (w 0x1af20b2c51f04da 0x5b63ac86990a56 0x99e31d834b0b29 0x9fe312834b0b25))) (q (q (w 0x20fa14cc2770821 0x5fc3cb42ff8402 0xd2c0fc85e6864f 0xbfc115858f0bae) (w 0xd1c1a5859e8653 0x16a41a486968667 0xd442cd43338666 0xa0c18c46f58cde)) (q (w 0x94c12a830a8633 0xccc37a867a8e27 0x1bd61b988b88667 0x1c7634883490b45) (w 0xbfa01dc03b0339 0x5243cb472383f2 0x5c40bf819d0eb3 0xca604f83289023)))) (q (q (q (w 0x48c2b7803f0b59 0x1bf201fc10b025a 0xec0d1416b82d6 0x944157870c8077) (w 0xbd418388a88dfb 0x213603e85e48e1b 0x1782016c4ed0059 0x434451488b845e)) (q (w 0x22ee0ae890e9147 0x147245ec2a5086d 0x243e26f88d98dde 0x25a610e80d10409) (w 0xf5a4c2c05d0c29 0x257411443d7848e 0xc4e27683128453 0x10b21dac4f10769))) (q (q (w 0x90c3fb442d89da 0x141e29285068fef 0x1cfa0eac4ef03a9 0x14941d4473f8a46) (w 0x22be1cc88ae8753 0x1fca4c4c3910161 0xe4c43c498d82c2 0x22161ca888490f3)) (q (w 0xc4243dc4dd10f5 0xe5437443118726 0x225e1c988968dd3 0x106a495c4bb1255) (w 0x1bcc049441b821a 0xbce28f82f28127 0xb6a0a8c39902a1 0x144428742db8a5a)))))) (q (q (q (q (q (w 0x20de1c888368a1f 0xaca2afc4e10abd 0x130c3da42b389e2 0x263e291882a8f6b) (w 0x13fa453c39d114d 0x13b447444ff8736 0x26461c483a691d3 0xa32210c4e70841)) (q (w 0xe6447b428d872a 0xe6627585f4872b 0x118a01fc52d007d 0xe6c28e44638a2e) (w 0x264e1c483a48beb 0x1be037800300e1 0x10c421980430529 0x221626e888480e3))) (q (q (w 0x24aa374c22b0dd1 0x8bc0a8492b8722 0xb6e1c682da82a3 0x20721c6c5290abd) (w 0x13644c7455f8012 0x105e1c98416903b 0xce227fc44f09fd 0x141423143398972)) (q (w 0xe461c8854c88c7 0x7722a6c4bb11f1 0x1b3a47cc83f028e 0xb8c13546cf889a) (w 0x54a171c6cd07a2 0x12524c7c01d07da 0x13342f3499585e6 0xca428a850903f2)))) (q (q (q (w 0x11ec11583f905fe 0x1cfa4ccc2d5132f 0xa7414a499b843a 0x23d61b888f4933b) (w 0x6840ba81f90f2d 0x1aa24cfc1a30292 0x24c24d0c66b04be 0x1dcc4cf804f1332)) (q (w 0x11e2498c2ff0402 0x5d4036823900ee 0x5240ce803b02e2 0x267c2ea89310bbe) (w 0xbfc10087730456 0xf5c16183f69263 0x5840ba81d308f2 0x26660a4819d03ea))) (q (q (w 0x1f1c2f2831b0931 0x1be42ed86df093a 0x342f3850905ea 0x8fc3c381f1132e) (w 0xf644cc87970886 0x267c2eb893100ce 0xbfc10087730456 0x5d43f884768dbf)) (q (w 0x1b7c0a38931833a 0x179c19485150a12 0x80417f87730456 0x24c60f989308dbf) (w 0xca428a85090dbe 0x179c100877305fe 0xbd403646df8456 0xbfc0fc86de932f))))) (q (q (q (q (w 0x268e10087728dbf 0x10424d2c42f07ad 0x17821f8c3f110fa 0xfc40b083c90dd6) (w 0x14440ce81570bc6 0x1c8c36f822b0a32 0x179c37d85de8dd7 0x8ac28a85090bc6)) (q (w 0x1bac39186df0652 0x145428486fa8dd7 0x1f242ec43298652 0x1c8c19485e6934f) (w 0x5242ef86df0bc6 0x8ae11582ff0dd6 0x197c34a88970cfd 0x8ac3b942ff8d1e))) (q (q (w 0x5bc3a7422b8402 0x1b7e4c485d88653 0x268a375c5070bd1 0xfda115c22b035a) (w 0x262433747239082 0x19f2420c6950cfe 0x1de244bc679093e 0x265c2ed47798fe2)) (q (w 0xfe423d895500ee 0x4fc0a485df07c6 0x67400a803909de 0x5744cf88bb1212) (w 0x27c11a81f90b1e 0xf8e11585cf036a 0x17da4cbc3b70a41 0x8ac2e789a382ba)))) (q (q (q (w 0x2c0b388d49353 0x173c0da89a907b2 0xb742b743d98456 0x173c3c9805f0baa) (w 0x67202fc04f0456 0xb760ae81ff105a 0x8ac2e784ef12a9 0x17c161806c905b)) (q (w 0x54c0d0807707de 0x57416e819d08f6 0xf6427783d70bb2 0x8d44b385e1013e) (w 0x253c0da822b0b9e 0x57448688aa80bf 0x17c1ecc007000a 0x17e11585cf046a))) (q (q (w 0xfbc4bb82f504d5 0x13bc0a9847b07ae 0xf64484819d05ba 0x8d402f896702ba) (w 0x8ac2e783e3013e 0x8ac2e78901036a 0x6d411a88ba80bf 0x7e4498863a84d7)) (q (w 0xd240da85150a12 0x8ac05a85950c5a 0xf8e0b0819c816b 0x18c4045826b0169) (w 0x2d6115808b04d6 0x267a135c1f30f15 0x4cc0da82f500da 0x6d400c80b504d6))))))) (q (q (q (q (q (q (w 0xb7423d40b58012 0x9ae098883f036a 0x185402a88ff0c31 0x4cc2b9826b05ea) (w 0x28402f822f0a36 0x2d408581b50032 0x186406981cc84d7 0x68430a81690c3e)) (q (w 0x20fc09a807705f2 0x27c117861b0b62 0x2d42d8826b036a 0xb720e6c05f045e) (w 0x640e6847b013e 0x73605a883f036a 0x734110815d041d 0x23404580b5107e))) (q (q (w 0x8a40fc8810816b 0x1c6a0e6c1b50472 0x7cc0ce803b02ba 0x2d40da80190456) (w 0x18620f9c05f039a 0x16c402a870f01a6 0x48c30a85730c36 0x2dc3c9812d0262)) (q (w 0x2d40f9883f0e5a 0x8bc0da80a10032 0x2d602f81cd0216 0x2de28a85090a81) (w 0xf620f9c27f0c2d 0x4d2135c83f043e 0x186213fc2f905ea 0x185411786270622)))) (q (q (q (w 0x8bc2d8805f045e 0x57441f42dd80be 0x185c1b883e087b3 0x4ac30d86270c32) (w 0x27c2c981cd0216 0x7fa1f0c05f045e 0x9fc23d81530806 0x6741f082dd036a)) (q (w 0x8bc0da861f07b2 0x9ac04f805f039a 0x251c10f85f685bb 0xb7427886fe87b3) (w 0x13c40b483d9107e 0x9ae41f826b05ba 0x21da16ec1b50599 0x94422185390a3e))) (q (q (w 0x7e420786f70496 0x51c0da847905ba 0xe403643d98292 0x11b416e83d91176) (w 0x1c6216ec147036a 0x1c2c324854b11ea 0xbd413f871701c2 0xe4108806d09de)) (q (w 0x22ec04f81f1019e 0x51c02f81cd0456 0x7e43ac82dd08f6 0x6d4135819d0342) (w 0x1a5441b867e85bb 0x1ea419983a50cde 0x49c099821109de 0xb7404f81f1019e))))) (q (q (q (q (w 0x6740fc821f1176 0x42c0da851b0a12 0x574135805f039a 0xe7437b887685bb) (w 0x19413f813508f6 0x18ac188862e87b3 0x18f404f85b307b2 0x15d21ecc22b0c6a)) (q (w 0xf861a8822b10c6 0x18e424c89951135 0x3431e849d093e 0xf84033871b0996) (w 0x49c095863106a2 0x110c223823f07b2 0x16544cf87a50c76 0x52404f81f903e2))) (q (q (w 0x8ac28a8509028e 0x17c0e6810b036a 0x1e921ecc2dd04d6 0x1c6c0da899902ea) (w 0x68c0ce822b00d2 0x265a1f0c1b50076 0x23e44288631091e 0x1dc03680b7000a)) (q (w 0x11dc23c879707f2 0x27c2ca817503ea 0x734115863b07c2 0xb7413580b500be) (w 0xf6401d81a3033a 0x17e13581f9036a 0x2d602f81f904c5 0x183430083430c1d)))) (q (q (q (w 0x176a05bc60b0b22 0x17942c785e712a6 0x2d402f80b70462 0x7361bb873e816f) (w 0x9ae02f89010ee5 0x8442fe883700c1 0xddc3d083bf0a3e 0x111c307838500f2)) (q (w 0x71c069847902ea 0x142409588dd0b5e 0xb7611885ff0bf2 0x14241ecc7f108f5) (w 0x13bc10843e18a2a 0xf822a0c0610a73 0xb7430083510dba 0x8d4085851b0a12))) (q (q (w 0x27c11885910c1a 0x6ec05a805f0ee6 0x265c23c42dd84d6 0x17941fc879087c3) (w 0x14241f084ef08ee 0xf862f387730a2a 0x152e2f287c709ed 0x17a4288850909de)) (q (w 0x8440e8854a8bf3 0x5d42f483770bf2 0x4ac2d683e10876 0x98c3b985110a12) (w 0x17c13582350376 0xf8616e85d9016a 0x84c18780cf1105 0x127405b81d1092e)))))) (q (q (q (q (q (w 0x98c3b985111286 0xd442ec896300be 0x163c05a85e70bb6 0x163c1f085db105a) (w 0x2d404f823505ba 0x8c4307405f84d6 0x1ee430340b58bd2 0x24640ab81630792)) (q (w 0x182c03084ef0422 0x132c1a585fc80c3 0x27c2c885150a12 0x9ae1bb8836816f) (w 0xd462ff82dd81a6 0x18321f0c2df0a0d 0x2de13181f9016e 0x5bc24f85410c15))) (q (q (w 0x23bc0fc82330c1a 0x183424f8060892f 0x2dc24b81f9046a 0x98c30480b50b96) (w 0x17c28c85110ee6 0x2d6053810080c3 0x2de224804d0305 0x40610f81ad1175)) (q (w 0x1126005800911ad 0x684036800501c9 0x4ac0ae81010892 0x1840d682390266) (w 0x5941df4497843e 0x9341758361073a 0x148405b825104aa 0xe740ce814911f6)))) (q (q (q (w 0x4ac099849700d2 0x40411c81a10892 0x17c0d6821f02ba 0x18603081f9013e) (w 0x1aca080c14907e1 0x1aaa224c6b7093e 0x1a1433285c10622 0x1a2224bc5e30d6e)) (q (w 0x187a2a0c5c506ee 0x8bc2d8454b9116 0x13e41d345f98b5a 0x2574085851b0a12) (w 0x17c4a8857305ce 0x17e4095894f024e 0x23b227cc83f12ba 0x8bc2b782e70216))) (q (q (w 0x4ac4a7812709f2 0x254441f895d0bf2 0x13e4117898300be 0x25742fc812b129e) (w 0x8bc30c44f9907e 0x18061bb85ff8bb2 0x107c2a546dd89f2 0x39220fc15702d2)) (q (w 0x1bfe2fb82150082 0x98c28c8511083e 0x3a410c805f12a2 0x107e141883f09f2) (w 0xd9c069875f0bad 0x17fc28d851106d6 0x1b7427c8367907e 0x175220fc41f0506))))) (q (q (q (q (w 0x185a387c615045e 0x8bc0698623105e 0x1b7427c851b0a22 0x1c6641f85ff09de) (w 0x146c28a80dd05a5 0x146c28a833e81bb 0x57405b471b8152 0x96416582eb046e)) (q (w 0x2a406e80670e36 0x107c27c80e90ebe 0x86402f84f10a3e 0x4cc098858f04c6) (w 0x20fc38c85cd12ba 0xd9a05bc7190bae 0x1c6405b85d50512 0x13e4278854b0bfe))) (q (q (w 0x2d205bc83f0dba 0x15cc2c9861700aa 0x33c484851b045e 0x42c11b815d102a) (w 0x98c10c80b70262 0x1c3c41f895d0266 0x24b412082ca816b 0xd9e1ce83bd01bb)) (q (w 0x2d605b87510169 0xb6a05bc1ad11a9 0x254441f895d0216 0x2d44a786dd00be) (w 0x4d40ae8544883f 0x98c41f895d013e 0x3a405a841f0e1e 0xfc09a441f89f2)))) (q (q (q (w 0x98c28d841f0366 0x17c4a8883f12ba 0x2d44a784f901d2 0x164c1a48616807f) (w 0xe9c1738573025a 0x142401f822f074a 0x20fc4ae810b0a36 0x253c36e805f12a2)) (q (w 0x2dc41f403f816a 0x1d2c121821f04c6 0x20fc278843b02d2 0x17c4a8843d0a96) (w 0x90c15940b584c6 0x206c2ff42b3848e 0x257c46a82210bf2 0x144428484f10566))) (q (q (w 0x2d401f883f04c6 0x25441bb83a8816b 0x2d42a5803f00be 0xdc41d4441f8bfe) (w 0x107c2fc812b129e 0x254441f895d0bfe 0x2d42a5803f00be 0x17c1d48950816b)) (q (w 0x2d40b4854b007e 0x17fa01fc263107e 0xfa05ac03f06e2 0x253c09585f90c02) (w 0xfe41f895d016a 0x83a05ac1d10a71 0xe9220fc22101c2 0x13c421944f98666)))))))) (q (q (q (q (q (q (q (w 0x146e4ab858e8a23 0x145428487c70996 0x17940fc85e7013e 0x8ac2e7821f016a) (w 0x179424f89588a8b 0x145428484ef0bd2 0x27c2c7822b0b9e 0xa1c210454b8bce)) (q (w 0x210c2a383c90bb2 0x128c25285e50a6a 0x17242e885e90f8e 0x55c2f385190bba) (w 0x8ac2e781630bc2 0x13341a683fd093a 0x178c28a85090996 0x179c2a5851b00be))) (q (q (w 0xa1e2a2809f03f2 0x17a21a6c34b1311 0xa1e14383fd807e 0x1792210c1470349) (w 0x5ec21944a38e7e 0x146e0d5856e894b 0x17622a2c3770719 0xd2c26345479166)) (q (w 0x172639f85e68a97 0x17522e8c44d0bbd 0xd1c1d245dd84be 0x17fe03e85e08bf3) (w 0x100c44346018bca 0x1c6610c873e8dbb 0x81a38dc0550dd1 0x115c350474b8456)))) (q (q (q (w 0x1dc4018478b88b6 0x1e4606885b88ee3 0x15523c9c1050dd2 0x81a1e5c4b90796) (w 0x13943db455589d2 0x1e4606f87908f6f 0x8b426081450fc1 0x2cc052859a8fe3)) (q (w 0x51426083e49037 0x18440ac861e87cb 0x8ac25e87e0905b 0x1f8611587e09087) (w 0x218e06a80df0b59 0x18b2445c0d30b65 0x226e2ca85cf014e 0x206c2c980a70c2d))) (q (q (w 0x44c08a857e9177 0x1da63b4877091bb 0xa32476c0530dc1 0xbe423d48f58696) (w 0x216e115885a91f3 0x812484c0b303d9 0x58c05a490d8456 0x1a4c2928698925b)) (q (w 0x251e11882869263 0x4e41ee853b0ac5 0x130c33c413983be 0x115c33141df897a) (w 0x190c15743dd88ba 0x75a29dc5b706fa 0x18431545638012 0x1c3e4a3870f0456))))) (q (q (q (q (w 0x4cc4a7c1b30471 0x8440f8819c92a3 0x914127884e92a7 0x116415b484f848e) (w 0x22ec08142b784be 0x5244b849558456 0x6040bd807e92af 0x257e029810492b3)) (q (w 0x4ac1e2496381be 0x265602786e892cf 0x19b24ccc8970991 0x5fc46a499f89c6) (w 0x1c2e070870a9353 0x12124d5c2830801 0x19f426f8679112e 0x77c1e88672890b))) (q (q (w 0x37c33649ad8982 0x26c6225885a935f 0x6824d9c1230b6d 0x214439149b580ce) (w 0x215e1158856936f 0x19e206dc0db0a61 0x96c23c45318f9a 0x3442db425b838e)) (q (w 0x26e60ba89788f9b 0xc1c23c49bb8cee 0x26fe115851c937b 0x219c33649c189be) (w 0x1d4433748678506 0x2716388851c9387 0x19b24e3c8b30cd9 0x272611588cd919a)))) (q (q (q (w 0x272e1ce82f70789 0xf141e0837b12c1 0x273e3e082af139b 0xdb42a983750479) (w 0xbc20c800106d6 0x1ba42aa80ab015e 0x37c26f822b087e 0xbe4e485d68003)) (q (w 0x2ae24d887f0639 0x19dc0da89950f9d 0x137c1158673089a 0x245424d40af81be) (w 0x19d21b6c517047b 0xdc41b683d10002 0x11fc26f85ed0c82 0x24d21b6c0df0a2e))) (q (q (w 0xf440da887f04b6 0x115422786750cee 0xdb433787510cb6 0x175c321866d015e) (w 0x19b2057c6170c5a 0x15ec2cd88bb113e 0x227a12dc1270246 0x48c2bd859b1176)) (q (w 0x19dc0da8239024e 0x8f21b6c673089a 0x7fa11ec0df09be 0x8e40d081231376) (w 0x19d42258677036a 0xdc44ca823d07a2 0x148428b839d0cde 0x19dc0da8238847b)))))) (q (q (q (q (q (w 0x196c1cf844f0256 0x1484336836d047a 0x86410e85b70bae 0x812057c62d015e) (w 0x149c436843f03ca 0x79606f84df0456 0x2542102c3d3038d 0x14bc027857b0fce)) (q (w 0x196c06f822b0dd2 0x185c0f2866f0ea2 0x22ec091873083cb 0x86410e85b7087e) (w 0x19b438881e5047b 0xf342cd41e58bae 0xdd609188e286db 0x7921e6c13f0339))) (q (q (w 0x2057c62d015e 0x185c2f68641047a 0x224433940018cea 0x13041a08677093a) (w 0xe941d484fb0dde 0x8ac29383710a3a 0x20e20f2c4df0c2e 0x4ac471441985ea)) (q (w 0xea420c86768937 0x16dc18883770cb6 0x1bbc26086730936 0xbd444e45178c2e) (w 0x196c200841905e6 0x126c2db831106ee 0x148c292867b0cee 0x19bc0d685170a3a)))) (q (q (q (w 0x137c115864303ca 0x13b433680010cea 0x1c4411e847f0a3e 0x175c31680af0cda) (w 0x2be3f382388003 0xdd2017c4df005d 0x16dc4aa81e5835a 0x1c4406f802f043a)) (q (w 0x185c0e485d70cda 0xf32017c62d0cf2 0x8f611c81e902e2 0x196a000c001005d) (w 0x15ec22781171386 0xbe0da81b30cee 0x4542db81e50b35 0x115433a42f38222))) (q (q (w 0x54c32d874f079b 0x15ec0ce806500c6 0x16dc087817102fe 0x42c11c8375015e) (w 0x43411285b680c7 0x8e4031849b8b36 0x7fa017c10b005e 0x19cc0da841900c6)) (q (w 0x112c229865b0cee 0xbc276867508aa 0x8f2017c2f30cde 0x19e40e4862d0456) (w 0x18b430b8513005e 0x408585d7035a 0x1bbc29189c4805f 0x137c11581fd0cf6))))) (q (q (q (q (w 0x8e424d802f0c5a 0x408585d7035a 0xbe17582ae8003 0x18e26f822b12d1) (w 0x20f211ec43f0cd9 0x22ec11e42eb871e 0x8f62eb862d03ca 0x8ac11e89690b6d)) (q (w 0x40e0862d09be 0x864466423d8bae 0x175c11e810b0e62 0x70431684df0456) (w 0xabc1e040018002 0xbce00a8152847b 0x24d21c7c22b0da5 0x433e449b8812))) (q (q (w 0x212c1a983c08003 0x154e11587b68a2f 0xf041e1835512c1 0x11a622784688aab) (w 0x1ede068822b1145 0x63c3e7c1e30405 0x22762768750907b 0x1d444248423110d)) (q (w 0x19cc3ab865b05ea 0x116c22e86770cea 0x108e2fe845108ae 0x24d241ec22b1079) (w 0x190c33b875707a6 0xf4436e48498ce6 0x20f626f883c913f 0x1e84451c2a904ad)))) (q (q (q (w 0x159c23e48cd88f2 0x245611581e88acf 0x24d61e884ed1231 0x18b426f822b10ca) (w 0x19cc22b86750cfa 0x14c400085fd08b6 0x18b426f86170456 0x13b425045318cfa)) (q (w 0x219633e88670943 0x219643287e10cf1 0x14c40ab81890a26 0x19d4337862d0c2e) (w 0x17f422d867308ae 0x2342298c5d70002 0x13b404d80fd02e6 0x219c45d815a90cf))) (q (q (w 0x4fc43e8257103e 0x175c30b8643031a 0x19cc1e885430a26 0x196c228867708b6) (w 0x115c33a84ed08ba 0x256423c415b8382 0x15ec0df82f9031b 0x24d40ad804f00a6)) (q (w 0x19d422886770456 0x196c22d867308ae 0x16dc12d821908ba 0x175c33e8531043a) (w 0x56e31680010bfa 0x14d42ad813b0909 0x115c28985ed0ce2 0x4ee33e821b08b6))))))) (q (q (q (q (q (q (w 0x72409d814103d1 0x18b4115815b0cf2 0x42fe85130c2e 0x219209dc5310cf6) (w 0x18b409d81570312 0x144c33785d70c2e 0x116c33984570cea 0x245209dc0010bfa)) (q (w 0x18b430b89350382 0x19cc22b86750a26 0x56e00085fd08b6 0x19e40c385130fc1) (w 0x185c09d818702b6 0x4ee00085fd0c5a 0x7240adc22b0405 0x14c0fe836c830f))) (q (q (w 0x19bc46d857b0bfa 0x196c09d87570c2e 0x114422d845d0cee 0x4ee2eb80010bfa) (w 0x19f43378527121d 0x4ec316822b0de6 0x149c4e0862c8313 0x1f3c0ca425b8cfa)) (q (w 0xdb633e84df0456 0x121633b875711f1 0x12140d481c30405 0x17b43388641034e) (w 0x20f432d84df0456 0x16c02e80530af6 0x42fe836d00b2 0x96c260862d0cfa)))) (q (q (q (w 0x35c06d42038c2e 0x78c0a0813d0412 0x654115814301af 0x17b4338864101b7) (w 0x185c26f85fd0456 0x70c0f3413d8436 0x12140fe81a91176 0x19c4320818f034e)) (q (w 0x63e30b822b0bda 0x17b4338864101ad 0x63c02d84df0456 0x174029865b0af6) (w 0x86c09e805900b6 0x185c12d84c10406 0x18b433e80010bfa 0x19f429389c080b3))) (q (q (w 0x16e31686f30cde 0x226412b8407110d 0x26b4339802d0952 0x19d4276805b0982) (w 0x190c02c815702b2 0x42fe86170c5a 0x147202cc66f0de6 0x4ec0c4805903be)) (q (w 0x8ac379866f0a4e 0x18b433e84df0c2e 0x200c1b040598bae 0x2741e283c30a76) (w 0x116c33985b70256 0x117432d82f5073a 0x16e2fe84510cee 0x35e10e80d10aa5))))) (q (q (q (q (w 0x19e42eb867d00b6 0x19d432d889d0846 0x17f430b845708ba 0x1bbc00089c100b7) (w 0x18b433e867b0a46 0x270209dc71100b2 0x212209ec7110a46 0x6440ca81a7028a)) (q (w 0x62630b851d0a4a 0xe744e587c105d1 0x174029865b0af6 0x8742db812b0312) (w 0x137c1158643040e 0x36a0c4c5d7135e 0x137c115874b0436 0xf0c14f82e881b7))) (q (q (w 0x4cc17b89cb059e 0x14c32d857b073a 0x62406d804f00ba 0x190c2f686710c82) (w 0x1c442eb89af0c2e 0x4240fe88ba81b7 0x175c0c4c9af0456 0x272a0c7c62d0276)) (q (w 0xe7409982ef05d2 0x174029865b0af6 0x63a0c8c643009e 0x56433a81910e22) (w 0x19f42fe813b01b6 0x402c805b0bae 0x4f433e40db8c5a 0x26bc104413b83be)))) (q (q (q (w 0x175c33e84df0456 0x4f633c86170392 0x6220c7c39d0e11 0x185c09d867b0322) (w 0x16c09e81590cea 0x36c38885fd0bae 0x6000862d00b2 0xdf439282e90789)) (q (w 0xdf4174405986f6 0x141a02dc3c3078a 0x2540eb40db85aa 0x4f645d85d68277) (w 0x23320c4c1330849 0xbd423d41918656 0x70e10c85528353 0x10da0f1c161086d))) (q (q (w 0x245a0f3c16f02f6 0x80e23c847b088e 0x11ea103c4b10cf1 0x1d3a10dc405060a) (w 0xfec4b7425b82e2 0xc1611586d485df 0xf021b6c05d0dd1 0x4bc2aa43fb85d2)) (q (w 0xdec0e3805a8847 0x12161158962884b 0x14c637387990d41 0x14d635684550ccd) (w 0x150e26d84dd0d05 0x1ae22aac4d90d0d 0x1a222adc4b50976 0x18622f6c6bd1166)))))) (q (q (q (q (q (w 0x59c48946419166 0x1ea41d246718a3e 0x179438f86228dcf 0x5fc0ba82148de7) (w 0x153622b854c8e13 0x15f23ccc3390d5d 0x42c38f47cf80a6 0x178c03e85d08fc3)) (q (w 0x1c7c30c45d18eee 0xe9419b8102907b 0xc422b86b0866f 0x22ba424c15d02c6) (w 0x219e18a88658682 0x155243ec3d11131 0x97c364455589ba 0x1e0403e877c8d93))) (q (q (w 0x1234248802c913b 0x124626188d2891b 0x22be49783790b71 0x23360bf817712f1) (w 0x234e34588750b8d 0x23e635d84e30d15 0x692487c053020d 0x21d433f491380d2)) (q (w 0x112c34249158b76 0x24be0278150922f 0x542469c8d30c4d 0x21d42e047cf8f9e) (w 0x544029856c926b 0xe924aac7cf10ea 0xc44aa89598e6e 0x1a224aac7a902da)))) (q (q (q (w 0x17124b4c10b0bf2 0x25a408588750bf2 0x256409187a902da 0x5b4091810b0f52) (w 0x112c332495983fa 0x22bc2fc496988aa 0x5b44ac85e90bce 0x17e6091810b03fa)) (q (w 0xfc1fe822f0c4d 0xff60fb85f8807f 0x19822aac55511f1 0x186a2fcc45d08b6) (w 0x48c1fe85db122a 0x1a421fec1f70216 0x12fc30e48af8a9a 0x6bc0d048f98986))) (q (q (w 0x17324acc15d122b 0x1144342496f930a 0x22ec054858e930b 0x26b60b188d0932b) (w 0x26be345828d0d75 0x14724ddc8710d0d 0x139c35649c3930a 0x116c3f149c989c6)) (q (w 0x178c49a86208fc7 0xcde19b851c926b 0x19924e8c4e70d21 0x1a9a4e9c45d08a2) (w 0x26423ccc6b90f32 0xdc4342499186e2 0xdc42be49d58d6e 0x147c38449d78b16))))) (q (q (q (q (w 0x260e4c185e88e13 0x1a12072c03901c9 0x16c24ecc5c101a6 0x13ac19b49db8dc2) (w 0x11742ea433781be 0x17a41a3854693bb 0xd7c33f45478bce 0x2786201868093bf)) (q (w 0x121e289850d090d 0x11e2300c6010bbd 0x137c34542bd857a 0x2796371851c93c7) (w 0x279e33680b30c31 0x27a62be84dd0b15 0x27ae123824107dd 0xd8e1d283630a1d))) (q (q (w 0x19b4287c4dd0cf9 0x143e287851c93db 0x272434184e10d0d 0x1c2e071870a9393) (w 0x10ca4f7c3471165 0x27c628f870902c6 0x39e001800501cd 0x27ce36283d10f45)) (q (w 0x18424fac71f0c29 0x13ac4f149f781be 0x18bc4f7863a93c7 0xdc419b49f98c7a) (w 0x1aba19bc6890d7a 0x278c38a47d38fa6 0x27ee1a089888e2b 0xffa384c0cf0e11)))) (q (q (q (w 0x147c49243ff8a3e 0x156c103867a93fb 0x1a2c27386b0840f 0x130c36445438a86) (w 0x1adc26e86848ab7 0x143e287866c8d93 0x27fe2e283470b6d 0x185a399c7330cf9)) (q (w 0x280647c86730982 0x280e2f384b30bbd 0x724502c3150911 0xdc403e84a2940f) (w 0x115c2ec85df0bc2 0x5fc23b44a388b6 0x1ac41b886829413 0x124c09d84949417))) (q (q (w 0x44443a413b8a3e 0x1c0e1418702941b 0x173215ec2bd0f59 0x1872507c5e5097a) (w 0x16ca508c4bd0972 0x13843584a138222 0x13a42e74a1589b2 0x45c2b64a178bc2)) (q (w 0x146c2f14a198222 0x286e09682388a37 0x1af42e286030d11 0x1ada50ec63b0d5e) (w 0x1782296c52d0a4e 0x81c28e497f92fe 0x286408e856e943f 0x18ac02e85ce823b))))))))) (q (q (q (q (q (q (q (q (w 0x288602f80929433 0x18ba511c4e50bc9 0x1c5428e4a258dc2 0x28a6088853e944f) (w 0x16ca515c2630a39 0x137c35d4a25944a 0x136431c4a2d89ca 0x2402516ca2d0c7a)) (q (w 0x48c11c4a2f825a 0x13743404a318442 0x23ae29288ea9467 0x19a251ac10f0b75) (w 0x1f343164a37896a 0xb3617c82cc8f9b 0x89408e89550a8d 0x98c166800103fa))) (q (q (w 0x56442b4a39873e 0x1a4431885db0cfe 0xc410c86e31472 0x236242bc23304c6) (w 0x1b8c46cc52d03fa 0x16b443187aa9473 0x17a42ec85e10b9e 0x1a64261886a9477)) (q (w 0x1e8c51c861b0d26 0x1b8c000826310ae 0x28f6091876290af 0xe942a38347066d) (w 0x7f4085816d13f2 0x1ea40dd80010472 0x28a251fca3d13f3 0x18d42df8a298166)))) (q (q (q (w 0x28fc22b85e10c3e 0x1d2a51fc001147a 0x37c51e85bb043a 0x176c33f869902b2) (w 0xc451f86910c62 0x215e42b86e304c6 0x1a4c34c84c31361 0x28e4348861b0c62)) (q (w 0x413188570f46 0x6ec22182bc90af 0xaf61cf88570a3e 0x8742514a39947a) (w 0x173c2d685e90bce 0x42c09689548947 0x7f425181bb0472 0x4131803113f2))) (q (q (w 0x2282251ca39057a 0x19fc059843f0376 0x128c30d86310bb6 0x1f3a15ec001057a) (w 0x128e30c857d022e 0x1d023e7c1111269 0x260c2f3856f068e 0x1bbc51347418bc6)) (q (w 0x1d3c35948a18eba 0x37c0b7817b1062 0x1a4c31b85e306e2 0x1144362873b130a) (w 0x89411c81fd1142 0x413180310246 0x236239dc2bd10ae 0x215e38a82bd04c6))))) (q (q (q (q (w 0x1a4c33f88eb0d31 0x413188570c36 0x28a42f14857857a 0x1a4c31b86210b82) (w 0x98c018885708a2 0xaf639d82bd0002 0x1cee30f8a0d0b7d 0xaf442bc1231201)) (q (w 0x1bbc2a18a2a9143 0x1a0a475c1fd02da 0x115c33a85e10e76 0x98c01888a111d6) (w 0x14b40dc87408e77 0x98c2a188d88e83 0x15ea39dc73b0f46 0x16dc2eb866d11da))) (q (q (w 0x23ae48088a187fa 0x151c46984dd0945 0x47447544a3823a 0x28bc131803110ae) (w 0x98c46c8857857a 0x1c7c113862691a7 0x6e406789e9022e 0x1cec3a088d3076a)) (q (w 0xaf40fe8a3110ae 0x79c06780d8844f 0x19b41b884dd076a 0x147c51882270cfa) (w 0x228206cc73b057a 0x239a113c10b025a 0x234c2518741843e 0x98c018822703fa)))) (q (q (q (w 0x1bbc28782bd01b2 0x215c296826303fa 0x58c3a789fc81b3 0x89e1108a3102f6) (w 0x19dc11387cf0b81 0x114436289850bc6 0xc439d885701b2 0x21aa06cc2bd04c6)) (q (w 0x1374480869308a2 0x19fc34c84c307fa 0xaf406c861b0cde 0x175a06cc2630062) (w 0x45c24242278a8e 0x3660fb80d884c7 0x184215eca210061 0xd8a1fec61909d6))) (q (q (w 0xd8e053851d0692 0x45c08a81b90ad5 0x12d405385a8890b 0x454088858c8947) (w 0x163c08d85ac8a1f 0x1741ca450f8a1e 0x139e27386d68a8f 0x15bc36bc12711cd)) (q (w 0x89c4b1857a8e77 0x1d0a3e7c6d70c5a 0xcde28984b5066e 0x258c41386d70ad5) (w 0x14c2ba485781be 0x215c44d86d7020e 0x61406c87cf044e 0xcca3e7c1f90742)))))) (q (q (q (q (q (w 0xe941d0818501b2 0x7e41d087cf0f52 0x1b5e36b857c8f9f 0x19b442bc0a7121d) (w 0x89c36bc59d0dae 0x7e41d0818501b2 0x22dc41348a18f9e 0xde42e248d38b32)) (q (w 0x24cc450893e91b3 0xe840c280d90f9e 0x1cec2d647cf83f2 0x12142c7811b023e) (w 0x1f3c08dc10b0472 0x12161d0818501b2 0x275239dc3490b1d 0x19f23e7c9d70e7a))) (q (q (w 0x1af2450c5ab0692 0x1b5c3d448d991b2 0x61406c8333074a 0x208c10a46d78742) (w 0x1ca405383631092 0x1b5c1b885ab0cfa 0x7e41138333074a 0xe840c280d90a3e)) (q (w 0x257c2eb4227890a 0x207434344858af6 0x36408d82268daf 0x11e208dc3a1030a) (w 0x894373422784fe 0x29c21f46e78742 0x36419986e69047 0x46c0fc83a1030a)))) (q (q (q (w 0x1b9c112850e8dcf 0x46c1d0818501b2 0x13e63d484f88237 0x47e08b811f0b1d) (w 0x47c2b781150ad5 0x212651b865a8dcf 0x239e33684bf0d01 0x19b2475c3490b41)) (q (w 0x16da49ac689096a 0x19d249fc5c5096a 0x287425a85b70c06 0x180e49a87290e86) (w 0x255633b84b50d69 0x19f433d889709f5 0x46e4a3811a92bf 0x160c4b1c0530729))) (q (q (w 0x251c28e49d5928e 0x4540fc833693f3 0x10fc32e4337928e 0x4544874a1d8c56) (w 0x2886093834e921f 0x29c4a3890f13ae 0x8944e183a10f52 0xcdc1d083710f52)) (q (w 0x1aea487c9470e2a 0x45408d85491376 0xcde19b84bb0692 0x26ee4a388ad1439) (w 0xd8c1d2890f0d15 0x1a0c21f86349387 0x251c4e149d788ae 0x270e1a48337022a))))) (q (q (q (q (w 0x46c4e1825d13ad 0x1a2a4e1c0a7022a 0x243c4d749d7851a 0xd244e18115074a) (w 0x243c08d8548921f 0x1a0441986a8935f 0x1a0c05886ac9067 0x46c28e845711f6)) (q (w 0x2c435949c38aaa 0x26bc4e14a1d8d0a 0xcdc0538349128e 0x49c2134337921e) (w 0xb6e1b882da921f 0x26be31e80df0d15 0x19b433e833310e1 0xcdc08a80bb0742))) (q (q (w 0x37c2ba433783f2 0x41c08180530afa 0x1a924e1c94710e3 0x1482513c4b10966) (w 0x12e435c4a2989e6 0x1af403185c48973 0xccc4e34a2b8c76 0x19cc44b84c6938f)) (q (w 0x131e33d83330cee 0x28be31e81590d61 0x12e651384b90d4d 0x1972518c0df1069) (w 0x18ba51bc62b09d6 0x260c1d24937926e 0x243c2b74a39866e 0x2ec51c850f023e)))) (q (q (q (w 0xd242eb411f866e 0x167208fc337023e 0x1f34242433784c6 0x23641d24485928e) (w 0x236610389f88f9b 0x28e629084d713f1 0x163c48783370ad5 0xcde08f81f70b2a)) (q (w 0x168c12e873f0b4d 0xde410e80d10f56 0x16ac2d483370b1a 0x7dc0fc858f0b2a) (w 0x16e219bc11f0236 0x16a21bcc53f087e 0x28f60fb811f03f2 0x115c2a4882b0b4d))) (q (q (w 0x16ac47d85a309b6 0x28f419b89470236 0x10e208dc1f7023e 0x12d433a411f8dfe) (w 0x16941a48676866f 0x20ae38e86748dff 0x28f62ca83490c59 0xe0e2c583830d6d)) (q (w 0x28fe290848f10a1 0x29060dd8a090471 0x1ec03f82790055 0x18e41a1863a8057) (w 0x1fe11585950c7a 0x1c3a1a1c2250ec5 0xe1c06c470f873a 0xe1e0f0899481b3))))))) (q (q (q (q (q (q (w 0x21ea104c22b0411 0xe5c15b487b8456 0xac61c982b0856f 0x1bd20c4c39d0311) (w 0x9343ca43978712 0x1bf612586fc8deb 0x156a3cac4c31211 0x251c030455b88b2)) (q (w 0x242625b87ae80c3 0x98a3c9c22b0f25 0x94c24d42638712 0x265609089ce8937) (w 0x281a3f1c22d0fc5 0x14ac26549cf89c6 0x1661ce80588a57 0x22b2429c38910a5))) (q (q (w 0xe24058439b8736 0xe2622b87be8163 0x21aa1c8c4bb0721 0x93449147bf89b2) (w 0x1e561178794849b 0x249a1c9c39309cd 0x92c24d427584ea 0x126e11885468497)) (q (w 0x118a273c4c3139d 0x44442944638a1a 0x214e118839a8a8f 0x21ba3e5c0d50f95) (w 0x8ac31d8595126e 0x12d42c4486b8742 0x1f2433f486f8af6 0x22bc33748ad8c62)))) (q (q (q (w 0x167a457c11b0d2a 0x1f242dd8123051a 0x22bc47d86310cfe 0x1a6434a849f0cde) (w 0x23ec45648af8236 0x48c2dd851d0f4e 0x13640c288af0666 0x1a6434a8697093e)) (q (w 0x46c4a382070bb6 0x22be1468684915b 0x16242d488570cf5 0x258c2d348578bce) (w 0x173a491c5e50b0e 0x1f1c2f088fb134e 0x16aa493c5e90b5a 0x168a4d3c49f13ae))) (q (q (w 0x16f24e7c45713aa 0x1e7c34086a904d6 0x16743e485aa84d7 0x270c053889b0b1a) (w 0x249c4d389cf11f6 0x258c2d5479f88ae 0x27e426c85e90b16 0x248c10389470f3e)) (q (w 0x1f242ce479f928e 0x115c2d188fb04ce 0x169c2d5849f0f06 0x251c3cf834b0b1a) (w 0x23ec2424783840e 0x14742eb84570cea 0x1e0c33e867909b2 0x215c3c1c207128e))))) (q (q (q (q (w 0x22b409581330262 0x1e9a3cfc9470216 0x18c242bc18504ba 0x147434c84df0a92) (w 0x1e7c42b8739128e 0x17742ef48ad8236 0x19d44b185e08bbb 0x115c12e85a30b06)) (q (w 0x1e7c4a3810b1472 0x248e45681310266 0x14c4a384a3020d 0x128c2a484848947) (w 0x4c4491874510de 0x1e7c456812b0266 0x10fc31844858216 0x7e424244a38cfe))) (q (q (w 0x1e7e4e08630890b 0x2792456c99f0cf1 0x9142494923928e 0xd8604e8360924f) (w 0x99c3164963878a 0x73610e81cc933f 0x16ca4d3c0d50b8d 0x18ea4e0c62f06ee)) (q (w 0x1af4344854112fa 0x1f242da45418b8a 0x19a4315865d0fda 0x25344b182f50eaa) (w 0x1e841b0475588c2 0x107e0e7841e86c3 0x17642be81130b39 0x1f26089856c8f43)))) (q (q (q (w 0x1a1246cc55511b1 0x19dc35985a511ea 0x236422886b50bc6 0x15442c7494d83ee) (w 0x178c08685c08aa3 0x270e15783c492fb 0x8942d681190f05 0x1f224e7c58f0ade)) (q (w 0x1e0c3e4c551021a 0xd544254783939e 0x12143b149cf8782 0x29c42049d5929a) (w 0x19bc2ed83330b3e 0x6fc1b083c49083 0x23ec3aa4361860e 0xd0c3c186b90d5e))) (q (q (w 0x46c4ea884106c2 0x115c22e894d090a 0xd860fc81f711b2 0x1a623aac16f0169) (w 0x258a3c1c7390f3e 0x36c019c3c50066 0x18d4407890b0c56 0x8ac2ba86370456)) (q (w 0x1e7e115863d04ba 0x279246cc2df056d 0x69c0dc879f04ba 0x8e40fb87550f06) (w 0x1e7e08d8361090a 0x36c019c80f0065 0x97433a872901b7 0x25361f088489217)))))) (q (q (q (q (q (w 0x97439486751216 0x36c357490b90de 0x12d4357894d04ba 0x21bc12e87291216) (w 0x1e0c3cf81b912aa 0x1d540d381f70236 0x36e1b084850472 0x36c3aac25d0f45)) (q (w 0x12143b18361030a 0x1e0e1d4863481b7 0x86431e89c10751 0x87c11286350c6e) (w 0x87c37189bf01b6 0x89430143a981b6 0xea606d821f0752 0x1bee13386fb0c65))) (q (q (w 0x1d541b0825d0751 0x248a1d4c361030a 0xd842a4825d0e86 0x19d41a585a28eab) (w 0x9742a489e48f3f 0x1d563aa822b06c2 0x9743aa83430c05 0xd841d484850a92)) (q (w 0xf0c0bb81908c07 0xf74326818f05ea 0x974301845710ae 0x121408d80db0752) (w 0xbfc33740db86c2 0x8ac435863085ff 0x1941d282fe86c3 0x1ea4085815d0342)))) (q (q (q (w 0xbfc1b0851c85ff 0x14c44e4810b040e 0xbfe0fb81350666 0x250c4a083ab0891) (w 0x238434743618f9e 0xea634c86950d26 0xd841c188b30dad 0x1a5a1b0c5310752)) (q (w 0x49c1b083838bda 0x8dc0fb833305fe 0x40406d80930216 0xbfe06d809307ae) (w 0x28721b0c44d1065 0xd842f185a5014e 0xccc516810b143e 0xd1c3184361898e))) (q (q (w 0x116433243ab8c5a 0x1a9a242c6bf0d46 0xc1631d86b5060a 0x17b60b482b311a9) (w 0x1fa301c8fb0c61 0x7dc115860311f6 0x17b627885ec80ff 0x1a4c347844d1039)) (q (w 0x1fc1b086990d2a 0xbfc11b85ed03ee 0xccc1c180db0126 0x179a03fc10b03ee) (w 0x8dc0ce43619456 0x52429083f1085e 0x24c17f807f0707 0x127c2a5407f81b6))))) (q (q (q (q (w 0x17f4302859105ff 0x182c304860d0c1e 0x19cc1a585a0885f 0x81c030851c8a97) (w 0x164603f85311392 0x18dc319826711c1 0x8ac316863d0c72 0x2724103851d0c07)) (q (w 0x26fc31d46058a62 0x272429885910c0a 0x164603f8131040e 0xc2302c1ad0bd9) (w 0x18ca302c60500c2 0x18f431c863705fe 0xbfe31d85950c5a 0x1b54352826b0ce5))) (q (q (w 0x178a36bca2d04d7 0x16142d288cb11fa 0x1b5e11586d70cee 0x16342d3899b0b55) (w 0xbfc10386d68eab 0x28b4103826a8daf 0x1b5a135c2ff0456 0x4ac06d85910c0a)) (q (w 0xbfe03f81330262 0x182c30783510b5d 0xf5c08085fd0b96 0x23ec1c1877086a3) (w 0x1fc09582ff06a2 0x87c3b8407f81b6 0x1fe11a807e85ff 0x6d44ac807707b1)))) (q (q (q (w 0x81c06d82bd026a 0x1a5a09ac33300fe 0x42c19981350f9a 0x165c14685d2826b) (w 0x235c38b870b0ca6 0x51c0f8841f041e 0x1e5c0ba819d026a 0xccc10082bd036a)) (q (w 0x4d606d807f03ee 0x80635883390d51 0x1a92146c96b0bc1 0x1aa21a8c6ad08a6) (w 0x1ec41c1c6b108a6 0xf66516851d06a2 0x19ec2d488f70bcd 0x684027805f07b2))) (q (q (w 0x6d43cb81750886 0x42c10381350ee2 0x36c03f81f70666 0x6d40ae819c826b) (w 0x4d406d82bd0292 0xb0c39142bd80fe 0x2694428847907ee 0x6d40ce81a302ea)) (q (w 0x148415e87710292 0x4d603f80db026a 0xaf634784590cbd 0x11ea09ac2350269) (w 0xa5c13f880b0dee 0x111c107803900da 0x23ec3ac814703e2 0x4ac0ae819d0342)))))))) (q (q (q (q (q (q (q (w 0x8d40da81330262 0x1e941eb88508073 0x1e340ba816100da 0x51e0ce81a30076) (w 0x81c50f87b106a1 0x80435d43d9945a 0x1e7c460854a8403 0x110c100879907b2)) (q (w 0x81c0a387590292 0x28b40da81330262 0x36c02f80310072 0xe5201cc07f026a) (w 0x256c049407f80aa 0x5241eb83f0826b 0xe409a414791f6 0x28d42ed413581b6))) (q (q (w 0x13e2100c11d0afe 0xea619983a90a1e 0x131c1d485410d71 0x8e40fb81710e42) (w 0x6b447143a9835a 0x24c09a83a907b3 0x10ba09ac03901b6 0xe321d4c1ad01b6)) (q (w 0x183c03c881706de 0x181c30586090c1a 0x203c1d488fb028e 0x7dc09a803901b6) (w 0x1dc203cc03911de 0x51e06d8079035a 0x19dc2d288af0bc5 0x81c28e844d0d66)))) (q (q (q (w 0x99c1a58754871b 0xf041b78a2d12be 0x180c516838d0682 0x9ac35142678432) (w 0x81c112830504ce 0x8e403c8a2d026a 0x4d601c814703ee 0x52429089a50339)) (q (w 0x1dc40a381350202 0x1dc203cc0db00f2 0x6ec48082391022 0xe606d803900f2) (w 0x18da03cc25d0a61 0x8ac31d862d0df6 0x1eec0fb851d0dca 0x1e603c86e50a92))) (q (q (w 0x1ee431a41358072 0x8ac28c863d0c6e 0x42c0838776828f 0x10fc3a24267809e) (w 0x99c28e8743126a 0x123c0fa80a1028e 0x6740ab81010792 0x4d429081490346)) (q (w 0x9743dd810b046e 0xe406d85490ee2 0x5244528238826b 0x4d403c8147835a) (w 0xe406d85490ee2 0x1b9402f851c80f3 0x114c31941358dc6 0x114c34142678c6a))))) (q (q (q (q (w 0x1ba4146426b8d02 0x8e4085826704d6 0x684027813502fe 0x6d43d281750f0e) (w 0x97406d85490ee2 0x7d209ac03900f2 0x5240d18019147e 0x28c439c4019836a)) (q (w 0xa363a189350e8a 0x179a182c4cd0c75 0x133434b868905d6 0xccc050828d060a) (w 0x1b40e9878d03ea 0x1dc02f8019001e 0xfe40b882390216 0xec0d1847708f2))) (q (q (w 0x5243c3819d0f0a 0x4d42a48771036a 0x7dc01c807901b6 0xe64be85a48033) (w 0x162203cc10d0b75 0x5840d040db8226 0xa361b88462826b 0x16cc2ba88ed0c5d)) (q (w 0x169c08685c2860b 0x18bc08688fe871b 0x19fa1d4c5b30b2a 0x1154330441f8dd2) (w 0x90c03582d2885f 0x1ae00382410016 0x123e2f187f50bcd 0x15442d681190add)))) (q (q (q (w 0x113431944c78f92 0x288c2e744cd8c6e 0x19dc1a3869289f3 0xeac31d451d8d6a) (w 0x18c427486908757 0x218c3c885d88a83 0xe4a2a8c90d0a97 0xc142e7459181aa)) (q (w 0x6840b9802a860b 0x18ac369865c8b5f 0x180e27788128b97 0x14f629e84530ac9) (w 0xb2c12882a10ff1 0x110c3d2460590ee 0x18cc22c862a8c0f 0x10be21786a08c1b))) (q (q (w 0x10bc22984590cc5 0x177c22985e0885f 0xafe15f82948cc3 0xb2a36bc1ad0e5d) (w 0x1eaa37dc2410486 0x1c2e2da862b116e 0x8209ec3870279 0x8605e80bf012e)) (q (w 0x25e19283310931 0x91c122800d0fd1 0x1af43d585c4817b 0x148c35b40bf8d5e) (w 0x269c34543258a52 0x25a422786aa8663 0xde63888378870f 0x1ad21c9c8630725)))))) (q (q (q (q (q (w 0x1dc238bc5230a4a 0x1c44027870d0dae 0x41c02a857c8daf 0x1c442e587110da6) (w 0x1cbe38888928e43 0x176a3aac4b30d01 0x1b9e373859f11ba 0x216a2acc7110ab1)) (q (w 0x1c441d247718e22 0x1c44115886c874b 0x1e1e052843e8f0b 0xdfe128825306fd) (w 0x1e6634184550cb9 0x26fa3d8c1490f11 0xa8c45f47b98e22 0x197422c86808f93))) (q (q (w 0x1f3e3c3859e8f9b 0x1fd64b483870cc5 0x1af2407c12b00b5 0x1c441b44813864a) (w 0xc0c09783c486d3 0x197c22a8690902f 0x40e38881029067 0xe3a0dbc1b70435)) (q (w 0x13ac397421b8e22 0x1cbe388883a871f 0x176a41dc26f0d99 0x130430d4851887e) (w 0x19a4294866490af 0x179c29485e290b7 0x42c4a786e690d7 0x22962a189c49127)))) (q (q (q (w 0x13da409c7171025 0x85227bc43d0a4a 0x52c1ab48af82ba 0x416388810486af) (w 0x19aa42bc8570d1d 0xe9a45bc65f0a4e 0x59c00743a78e22 0x14b6296893082cf)) (q (w 0x15d245fc7e50b39 0x1c4438048c180aa 0x1fb63f686688e03 0x12de25b84bd0d71) (w 0x12dc31184b10c49 0x19a422a86ae896f 0x41e388810691bb 0xdaa084c7110211))) (q (q (w 0x1c4419e436b8e22 0xcfe388833e867b 0xad219dc7110675 0x1c4415c42b58e22) (w 0x1cf6388873c8573 0x14fa40ec7111039 0x1c44447453f8e22 0x22d638888b4911f)) (q (w 0xe62018c7110061 0x1c4445c43998e22 0xce638883389173 0x21b23c9c7110f25) (w 0x1c443db486d8e22 0x238638889b08f6f 0x15323dfc7110f7d 0x1c4442a454d8e22))))) (q (q (q (q (w 0xd8e388836290ab 0x46a3fec7110ff9 0x1c4436a411b8e22 0x20be388882e8dab) (w 0x23fa1d4c7110751 0x1c4443848e38e22 0xbfe38882fe90e3 0x26ea476c71113f1)) (q (w 0x1c4400c48f78e22 0x172e38885ca8033 0x1082369c7110da5 0x149c35d40138026) (w 0x9b415088c28843 0xdaa150c2f508f2 0x142441347118506 0x7f445d81029187))) (q (q (w 0x34c2f2850903f2 0x179247ec6870bca 0x7f41c648ff871a 0x23f607488fd0bca) (w 0x170c485c12b0685 0x34408248fd91fa 0x249e12389269247 0xba422384d308e9)) (q (w 0x173223ac927038e 0xcec498c8bb027a 0x16dc44285d68677 0x190c336884b0256) (w 0xef41a249438cfa 0xd04281833a868b 0x147c4a181f906ba 0x6d4018433b88ea)))) (q (q (q (w 0xd14006884a877b 0xc3c24c84d303ae 0x147c11f81f90676 0xc3e23a84ef09da) (w 0xc3c20183451481 0xcee12381c6861f 0xc3a1a2c3770ab1 0x24c4083430f89a2)) (q (w 0x1266144834488eb 0x80a2acc44300e1 0xc5a4a1c1c70376 0x133c520494d899e) (w 0x249c4a68521076e 0x15a429785d2929b 0x42c099812b10c6 0x13bc1e086450c52))) (q (q (w 0x3431f894d0a3e 0x14244a180070016 0x2232187c30f02aa 0xae2446c24b02f6) (w 0xf9a15cc50504be 0xf942e643e78886 0x141408185df0bba 0x1f9430b49438a12)) (q (w 0xc44a1859b0bae 0xc6c45588d5019e 0x1254249813b0382 0x11e40ba8443047e) (w 0x7e411b82351262 0xf1c28f810b03fa 0xf4c2848503077e 0x55425484d507f2))))))) (q (q (q (q (q (w 0xc6e187824f06a6 0xde42ef82b90ba9 0x5ac36b8031060a 0x8fc4b28283052a) (w 0x4ec00084c702e2 0x24c448083430472 0x954284851f076e 0x176215cc30702aa)) (q (w 0x17842ea85dd0562 0xde446083a88563 0x4158c2b111a6 0x24c4290825d09de) (w 0xae41e0810b0256 0xf4c28481fd03f2 0x11cc18382d502aa 0x12a418d885909aa))) (q (q (w 0xae647e830f06a6 0x59413680031101 0x185424885d4861f 0x1424083431b8cb6) (w 0x177c248861c8753 0x177419f44938ce6 0x1c2c33144958a06 0x198e180888c8bbb)) (q (w 0x18442d880d50c31 0xc6c249825f07ca 0x1b40cf80311286 0x75c002800902a6) (w 0x4498830f0382 0xe140fc824f012e 0x6ec23c87c902ea 0x13bc28f85090a0a)))) (q (q (q (w 0xc5c1fc8807047e 0x24c4158419f89da 0x7e44488001098e 0x13b428487c303fa) (w 0x67a127c8fd09de 0x42c09583bb0266 0xae447e81fd0cc6 0xb54183824e833f)) (q (w 0x67c0c783c50686 0x1c9c23c419f8a3e 0xf4c40f823f0886 0xae447e819f0376) (w 0x93c1a18384849f 0x67c0dd87c90ffe 0x1e4c512419f8572 0x67c1dc88ce849f))) (q (q (w 0x141415a419f8572 0xac408385d48563 0xae62ee866a8563 0x16f42ef88210c65) (w 0x415c82b70b42 0xc3e12f833c8573 0x17542cc88210c55 0xf5c148431b8b6a)) (q (w 0x25e420c89eb0886 0x265a19ec24b0806 0x57411c847909e6 0x6841dcc17102ea) (w 0x5619e8153002a 0x5600a83b90339 0x54e17d846d00e1 0xbce0ce82f30341))))) (q (q (q (q (w 0xcf400a83b982c2 0xac200ac19f08fe 0x7f445484c71262 0xb5418382f50506) (w 0x110c23c897912ca 0x242c28480150062 0x2401a88aa8563 0xd610f8183009a)) (q (w 0xb540fe88a90571 0xc1c17a82fb006a 0x242c284803108f2 0x11fc15883d70dba) (w 0x125201ac015033e 0x24c408385d70ebe 0xedc3868a29124a 0x67c23f850905ea))) (q (q (w 0x187a026c10b03fa 0xc5424a42b98512 0x24c408385d70bb2 0x59219ec8a90a12) (w 0xe7429081550df6 0x1424018819f067a 0x129c19e416583fa 0x134c0b28003052e)) (q (w 0x42c099804d08f6 0x111c0bf81fd0472 0xac41eb86dd006a 0xc4125819f08fe) (w 0x222a01ac509002a 0x26aa026c103087e 0x14c083416586ee 0x17343ec85de852f)))) (q (w 0x24c428485050752 0x5d44bc82271152 0x8dc01a810b02ae 0x4cc09585090062) (w 0x5201ac13103f2 0x560fc8035036a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12483739734),(9,824254950485975175),(10,1121528813467213953),(12,136354341511296),(16,136127569980239613001194024633250447802385),(17,1013423729169260689),(21,53198639705774138227523718),(22,9187577560622870315190),(23,8302012229201295851673),(24,11677450286),(25,614088989948030818806362538136),(28,1080949682677350433),(29,96768768655499),(31,1491007),(38,56220806406092907102855190),(40,1121523315976560841),(44,75263934301253165546471581),(45,75263934305757314929655965),(47,1974335),(48,123707608981567),(49,562982392370028573),(53,999912929817378960),(55,113261375783055),(56,9224435015574619799756),(60,8264843959342521901081),(62,133606435250206),(63,26297051441422601822609425),(67,66498742345056558871937164),(71,1121528813870399686),(73,131956429144110),(75,1094498969097773234),(78,1013431976244936864),(79,1253439),(81,16617195862012337906097615151594414103),(85,1126033512673460370),(86,12483256350),(87,96768768606350),(88,4243188036150737166358),(90,1094478076094898346),(91,9224245838549129486506),(94,1126033510593151158),(95,74962034594961021429211162),(107,4612203964823819771933),(108,123160269013145),(109,9150233644879191466009),(110,8486502192334641946826),(114,85772310036623),(115,12483518599),(127,1103503418432487618),(128,9150666051479267631279),(129,279240771163602966),(130,279240771163602958),(131,279240771163570190),(132,279240221072211982),(141,100613904670767),(142,85771571437601),(143,75566534713545849337888924),(154,129204428857486),(155,2170465435547780508135207559380998),(156,36272091640008663909163026),(157,9003105606939492958390),(158,100065759125527),(163,127005875364000),(168,391843406298734606),(169,619042866094341096473919889614),(170,1085491220020134095),(173,549472143847866410),(178,7489941093911238008861),(179,7158178969948368552070),(181,9224435015571264102539),(182,16644833409),(195,4501523500931586908202),(196,123709823770769),(198,8892267489018258792590),(199,1085491219751624864),(200,8892326058356624605360),(201,6161707950666083065870),(204,119309226336310),(207,1121528813466951794),(212,1085495068646301872),(219,1085494517279613073),(222,132506923434129),(225,851243555451494426),(227,1085491219483205826),(230,4612231017210325721117),(234,1094477525197996179),(238,8929061901822569136274),(239,16241319991),(241,1126029664986939567),(242,11745337497),(243,137454725710001),(249,1116992773347287094),(256,123155772473377),(257,9187564032779745771696),(258,75264598474125007858049218),(259,16644980855),(260,549471593488007194),(267,619032285594986893483075625011),(269,576525630872182843),(275,72846488427326089379152024),(276,100066296061983),(277,516155),(286,68010268698595699346112665),(287,15705358563),(292,16175169744),(293,1121528813467541680),(294,8892389116998885998797),(295,6862891391048831197198),(301,1094504467595583677),(302,16309379294),(304,8375353294700285845542),(305,3579078210304491118609),(307,1053968769125048378),(309,128658296397914),(310,69521425919072440090689730),(314,136905439715529),(317,1094503917571219657),(319,8892272009660383592600),(323,516126),(325,66498926812497295967461516),(326,309521584070648515997811302488),(328,8560329705973794537666),(330,113263389532298),(331,2287607951916737413137),(332,136355549880529),(333,9187491977934554128578),(336,4888640139939974792727217346986160),(342,132506990485680),(343,1013429226861772953),(345,15772180667),(346,495439944778072078),(347,463918595744325646),(348,8633895931661332865078),(350,1035951073422860384),(351,941364485930737802),(358,1085481322334781585),(363,4243165518152532975645),(364,9150679564477508780242),(365,4612194978517702271008),(366,4612203982418153299997),(368,27505977261037230997348369),(369,8966176093294126809288),(370,72846340916443688849703106),(372,1121520016837673154),(373,3579078210303484485654),(375,38690090848697359412887599),(377,1035927981665935530),(383,12685000750),(386,56220806644783689098453024),(391,4353895520541424082966),(392,4612167953620597465117),(393,1094504467595583690),(395,16175136976),(396,914281307998511130),(397,7600896313671134404686),(398,14228807826),(401,70730351734181270345859210),(402,16107184249),(403,1117025214175617200),(404,1094504467595583665),(406,1126033512673779925),(408,85770228949019),(409,136354475475033),(411,128650981597290),(412,576523981403512894),(413,1085492319867273425),(415,531472590289027094),(417,16174547101),(418,562999986166915101),(422,4464630029828476837910),(423,132503768924305),(424,1089999768120082543),(427,1040428282691068039),(431,3357699267022003896351),(432,1116994972639232050),(433,21270041529268013315179522645159043097),(435,8486515703133456908449),(436,549489738181656602),(437,549489738181591066),(438,3357663238224448061471),(442,11812446361),(444,702593979610554390),(447,15034196169),(448,15034196124),(449,128658296504431),(451,1080992567254704207),(452,3947882487389488463886),(453,4722803379867624931353),(454,8928926776787827171359),(455,414381199000559647),(456,549708249222798813828840357975),(457,5755866086741151178811),(458,3210012709596625575950),(459,436899197137412125),(460,4722897968104921849903),(461,2914864812663677116438),(465,8486322025257252274310),(466,576514084792107040),(467,576514084792041504),(469,1117015865373171770),(474,15772115098),(476,1058472368484516015),(478,132503029923886),(485,4243233079294843084879),(486,128650310238287),(487,819708464737247286),(489,9187573055923462873301),(490,16242229475),(491,16242262243),(492,11745362077),(493,8892371093803075444872),(494,128656685785135),(496,4612194984014454849553),(497,129204428857510),(499,1126032413766058186),(500,1053955574717079606),(504,1117024664487215270),(509,75263934305763912670789792),(510,102266796204086),(511,8670987650768647307402),(512,414381198463688735),(517,1121528813870252207),(521,9224430485583491883162),(523,4722897966455654572094),(524,9187564043226247192752),(525,3357699268669660700697),(526,8375371309099063795754),(527,8264573723023847448590),(528,133049564938337),(529,8302034753245873905809),(530,616566985646785912103169687709),(531,10738704529),(532,8892389111500186714283),(534,1094503917571219669),(535,128658297176175),(543,409860003831472150),(546,69823804965941435765809331),(548,1090003059340124272),(559,11745411214),(561,309521584070648515997811310680),(562,4612231007314720849945),(564,4722875449006535335984),(570,6715299424060645302286),(578,131956832059503),(579,4280162600086766542898),(582,9187573052623585460403),(583,74962256289160680375746590),(584,47832447205407),(587,1080992567255072880),(588,4612167953620597694493),(589,3210089279036695240729),(592,1094503917571096746),(593,8264979067331275907094),(594,1126029114626941098),(598,1121529363693240532),(603,136355683680375),(604,136355684073591),(611,85772108693537),(614,1080990366889271354),(627,4243192539750297198647),(634,96218408689806),(635,4612235521361185693788),(636,133053390217246),(639,508950193568473105),(643,563012083009585200),(647,85772108308513),(648,1062978719843836074),(651,75264524615086170843922592),(653,1080943078694838302),(654,1117024664016519257),(661,545000433883291736),(662,16107962497),(663,2914864804417272758289),(664,131957100691567),(665,56221765636780341953028118),(666,1089999766509469807),(667,4722929499351238410332),(668,1094478076094857386),(669,8302030247994227081244),(670,8634112134683976319087),(671,265729972281516054),(672,1053965470590263392),(673,1917051),(674,37783396492999086157029405),(675,3579078211952684802070),(676,16309272763),(677,10469466139),(678,4722884455656503885871),(679,1013431425616593053),(680,702628616106106930),(681,517946946456313882),(682,1982587),(683,1080944184179867760),(684,9224457533572756652236),(685,3800470679781707800623),(686,68010268680583500262817949),(687,75566792792319196463841419),(688,1116972981198831736),(689,102266796662923),(690,1053922586415644778),(691,596758433233548811791408177292),(692,657604719695413264),(696,71637488888306755050234054),(712,3948017612972643278877),(727,53199193144128995025076358),(740,9150148073741452017694),(741,62266542475474453322645566),(744,133606769811486),(757,75264524660127665011499202),(758,1058449279075877039),(762,38690127764707353192546335),(763,1126003273486385299),(764,126457662529583),(767,133606165790750),(768,62679277158430),(769,1094477526070542490),(770,614091105900292574227858055366),(771,1117025214511497391),(774,1035941176476033082),(800,6715177846115918069792),(804,1008886590141939808),(816,128658296397854),(817,136905372737737),(824,8228094636420488208523),(863,126457662546031),(864,121510599205058),(865,36574175502955781330493519),(866,131956831797359),(867,33247747651866065744683025),(868,16107135088),(869,8264979067335235330075),(870,1094503917638443206),(871,544997684231815238),(872,1035930175721955355),(873,4722897968104921874491),(874,4722915986902954598462),(876,1058448728514674830),(877,33249260347934903160397866),(878,9187564043226314096814),(879,517962341497946134),(880,3357586662186302021646),(881,15704998011),(882,16644882551),(883,123155504037921),(884,409860003831472142),(885,508965587134054430),(886,136351656632407),(887,16644489335),(888,136354878374007),(889,8929043849485605928986),(890,8671005664617535496397),(891,136355079839911),(892,1085484072456282306),(893,122059751022787),(894,8892344075503443116185),(895,1080947480969617497),(896,2287643980713756401678),(897,914299450343251994),(898,103914385932346),(899,8302034746649273958553),(900,130307094700059),(902,1085491219280551951),(903,123710024040511),(904,914297800740266010),(905,1080981022584717456),(906,1523835),(907,136355549028477),(908,851249057170874460),(909,3357663238223441420305),(910,8634085116382599127127),(911,391843406298734618),(912,280423577814739224431133530020098278154262),(913,1040455772562309254),(914,1013426478418354370),(916,16644014199),(917,12214788126),(918,819735405792378934),(919,265729972281491478),(920,12617900192),(921,12214829175),(922,1040432131183337622),(923,1117015865104736310),(924,136354475204704),(925,684600475647664158),(926,508960090112655377),(927,563016481593065532),(928,12550668433),(929,136351925067834),(930,16643973150),(931,1013429225385042039),(932,131955220668446),(933,549472143847800858),(934,1117015865104982112),(935,1094504467595583658),(936,16779059407),(937,8658034718),(938,126451958341722),(939,1121524407836917846),(940,74962293209700666021634215),(941,136354475286558),(942,136355549806721),(944,1126034063570518228),(945,16174776480),(946,131951596937240),(947,1121529363693281496),(948,12483674158),(949,126457260597382),(950,68009899709672679297040544),(951,131956831969391),(952,563014832191553595),(953,12483674175),(954,113261375111214),(955,131957099716638),(956,571988146730213142436894392408),(957,1040432130981970062),(958,126457662529566),(959,1089997560506671187),(960,128656685785118),(961,70729023199263308676300858),(962,4722929497701635285051),(963,3357573164031870754841),(964,1085481871218172070),(965,128658296397871),(966,1085491219147382950),(967,126457662529622),(968,85765866643483),(970,47832447107103),(971,1117025214578606256),(972,128656685785178),(973,16241320039),(974,1035913683047768091),(975,1053925883809448025),(976,83572548124705),(977,131957100232815),(978,1117025214578606255),(979,1053965469784858720),(980,15033663581),(981,4612167936026263920666),(982,137454725710013),(983,4353823448651587174425),(984,8892371089403418116271),(985,4612217503663067455550),(986,4722911482202070376473),(987,265742616665235481),(988,576527830432464955),(989,1818747),(990,35667554709024130031992854),(991,4612217506412920422462),(992,1013431975707648145),(994,1049409090042642548),(995,136347294523422),(996,132505983885488),(997,4501442453182268006429),(998,126457662529626),(999,554643080323180441221055381535),(1000,806209208646557718),(1001,9150639005139001606187),(1002,4353895506245625176086),(1003,16174940320),(1005,1126029114626760843),(1006,8744333220418295660604),(1007,1126029114626662539),(1008,725127372453699610),(1009,463901001410535438),(1010,531454995955179545),(1011,12685009038),(1012,75566829861463123251609746),(1013,4353823448651587272729),(1014,1117025762320228430),(1015,4353697344013394558998),(1016,517970585956311087),(1017,132502896590990),(1018,131957100494959),(1019,121510599155912),(1020,9150670557827942711496),(1021,1085497267669557424),(1022,4722915988552020713534),(1024,954879133305340103),(1025,132506654998729),(1026,9187577558973267247304),(1027,136905372786896),(1028,1941664),(1029,1085491219147604166),(1030,137451504287898),(1031,9187491980683265982621),(1032,9150670531986265079983),(1033,16644964481),(1034,137451504222362),(1035,8302034751047320412305),(1036,35667111987164161644027926),(1037,83566574952471),(1038,563016481593212990),(1039,1126033512673812693),(1041,3357699267020460384281),(1042,137454725906634),(1043,3210012709596625584153),(1044,1094498968359362743),(1045,1053965468308422745),(1046,8633913996085943459883),(1047,4501523518525920698394),(1048,4243165518152532975642),(1049,1053965471932342368),(1050,3578947591070816616470),(1051,517964540790104090),(1052,1121528813870252208),(1053,8966176093294126833865),(1054,6715020214627643678746),(1055,12483739711),(1056,1117025763528474720),(1057,63225878470694),(1058,132506721845419),(1059,8523413684433464967302),(1060,136353267245134),(1061,72846082666534654858248352),(1062,129208119345182),(1063,137455598461123),(1064,8264573740617845440534),(1065,355810211233259542),(1066,2914864804417272725521),(1067,1035951071812313184),(1069,1117024662808698958),(1070,1126033513277874378),(1071,1121528813870399654),(1072,396364600662482975),(1073,85768014356507),(1074,977328953398583327),(1075,8006404891980710993951),(1076,8302030243599805333661),(1077,136355549028382),(1078,4722929497701635285054),(1079,136349106495504),(1080,56220363553622502542663702),(1081,557140121215843507535409840285),(1082,3357699264821437128733),(1083,8634076139976448901318),(1084,3948067152569081397327),(1085,562999985160208413),(1086,9224466540772346929322),(1087,1126033512673747122),(1089,4501442453732627988506),(1090,562999986703556637),(1091,1044962122311057582),(1092,128108541304966),(1094,1121528813467599049),(1095,4722915982503162921015),(1096,1121530463808970968),(1097,1008909682369298465),(1098,292188609947429304022713688143),(1099,133049028091990),(1100,1126029114627170474),(1101,102264782405655),(1102,133604488110110),(1103,75264598474127207283736750),(1104,83571206004825),(1105,1067474621950394562),(1106,1053912689468620862),(1107,71032878418059848691810498),(1108,113259361722383),(1109,6936818044912077586578),(1110,16241352790),(1111,1126003273486426266),(1112,35666521691353802938302489),(1113,563003285842886688),(1114,517964540790063178),(1115,123159127793742),(1116,414381199000559645),(1117,100065758928919),(1118,9224430497679931949226),(1119,5608341672645448056863),(1121,4759651801778912182297),(1122,9224493566767822184658),(1123,1117025214175772872),(1124,132506923434160),(1125,1080966175620202523),(1126,136905372786877),(1128,1126032413766205610),(1131,7158129430352400441490),(1132,4169428079254035374094),(1133,132506722099345),(1134,1117021364273741935),(1135,9187573055923462799573),(1136,563014832191529019),(1137,3357451553647590817806),(1138,12214788186),(1139,15436013658),(1140,73450951463264434129584322),(1141,8486186877131357364311),(1142,576527830432464943),(1143,12550799520),(1144,36876591452328370553708631),(1145,9224245838549129494703),(1146,4464630029828476887065),(1147,7600896253739697168406),(1148,126456051982423),(1149,15772401851),(1151,1089956881932107809),(1152,16174768288),(1153,698105774689484831),(1154,75264524642109966691926210),(1155,132506923630768),(1156,4464503913093844484121),(1157,16175079581),(1158,549472143847866394),(1159,1286289),(1160,16174547005),(1161,932341341542989959),(1162,96218677125262),(1163,131948845293658),(1164,1126036262593773746),(1165,8560329705974532784322),(1166,1094503917571063974),(1167,9187568552323835470040),(1168,1121529364297220297),(1169,2287661995112265916430),(1170,9224462011331243327658),(1171,137455330025667),(1172,1126002722925133966),(1173,517963990832963654),(1174,1094503914685292727),(1175,644062579161038879),(1176,12215058455),(1177,1116976276981891161),(1178,16643973210),(1179,1008908581582118970),(1180,68010268631032906560807060),(1181,8670987641421523443850),(1182,10469777501),(1183,136349911801884),(1184,1089950282781990928),(1186,100067235774527),(1187,516143),(1188,9224430507025579335855),(1189,14832705692),(1191,103365838373009),(1192,123707676024977),(1193,75564800543959785655361706),(1195,130307631538351),(1196,102816082436238),(1198,102816552321087),(1200,1013426478418247825),(1201,74961702850853658038632600),(1202,1062978720112394410),(1203,1013431976446263453),(1206,1126032413766205615),(1207,927841582420713487),(1208,15906234534),(1209,1007646),(1210,65289410570967669760229521),(1211,132506655137993),(1212,1121528814205984944),(1213,8597223194668955984042),(1215,15704481822),(1216,129207717454011),(1217,6510321694),(1218,131948845154351),(1219,133606435250378),(1220,517963990832963606),(1221,74962256293718161576345774),(1222,132506923163790),(1223,128106460790951),(1224,4722929486155488034848),(1225,4722803382617142657056),(1226,8302034738949739716753),(1228,8928800658956099584086),(1230,114912791191690),(1231,1116994972370542650),(1232,1035941172315086919),(1233,1126003273486426259),(1236,75566608356406405606269098),(1238,1126032413766205627),(1239,102262903136283),(1241,88520954396700),(1242,932341891634380939),(1243,1040455772562309263),(1244,1121528813869990059),(1246,1085497267669303441),(1248,837755300987248698),(1249,68010268644552503817666713),(1250,576527830432464958),(1251,74961665642067900058222624),(1252,16242262139),(1253,1013428677307007121),(1254,68010268680575800996765841),(1255,72846082666534653650010265),(1256,1053965466362183771),(1257,131955220668463),(1259,4575310492621466755097),(1260,1080949679992332315),(1261,450657325764430064882091810830),(1262,113257147129886),(1263,67703388065126992882958367),(1264,1121528814003601498),(1265,1007675),(1267,100061598179351),(1268,9664684048),(1269,15571148995),(1270,1007702),(1271,4612231007314721300512),(1272,1058470172212813978),(1273,1094506666081501295),(1274,62266394716852283456610330),(1275,6863008500583537827867),(1277,977344347165614102),(1278,8929228537758970462378),(1279,1116978476005138460),(1280,15436529783),(1281,136354877857822),(1282,36876591447815424607707186),(1284,132506721951920),(1285,128649974784093),(1286,3579078225698190778397),(1287,133053121749022),(1288,126456051982451),(1289,6862891410292029530143),(1290,15704481907),(1291,128655343706142),(1292,927843781712404495),(1293,103365905424529),(1296,132503768899729),(1299,133056342990967),(1302,16241868923),(1303,1053944575707963435),(1305,126452226809958),(1307,113262180917326),(1309,1053944577855447070),(1310,837753100084912186),(1312,16175136928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19da01ac2dd0ced 0x17042f1862110ea 0x19f211bc5250d0a 0x171c2d585e90836) (w 0x42c11b85090d16 0x8de09880150256 0x1992158c5250d75 0x5a408f433d90aa)) (q (w 0xea60698686823f 0x1541f2c113020d 0x124e14482b488db 0x41a24ac0cf0205) (w 0x5841eb44a7809e 0x6bc1ab819d0e46 0x77c0fc862289a7 0x6441e245dd840e))) (q (q (w 0x1c2e37485e48daf 0x2e600180090171 0x2712393c44312f1 0x17744e2475f88a2) (w 0x1f0e22e89c48f27 0x109c2e147d98cce 0x179408b81110b0e 0x1b0404144278216)) (q (w 0x13c08440cd819a 0x208629489c48fff 0x182a42cc05d0211 0x222e0d988818ebe) (w 0xc1c460c1910785 0x253c44048cf837e 0x3d62ee808301ea 0x3d2440c0cf0211)))) (q (q (q (w 0xf0c13e85551116 0x14a43c940f592c6 0x8a42aa86b90d66 0x1ae435985290032) (w 0xba417b8667089e 0x1a543e0810b139a 0x3d43598653084e 0x1acc29480190452)) (q (w 0x273417486b9119e 0x177432987c10bca 0x3d621386950216 0x3d42c381130bc9) (w 0x179207ac8ff0b4e 0x6fc2c38229821e 0x153c15485c308f2 0x194c1e283c3055e))) (q (q (w 0x109c34a810b0dfa 0x8a42e1427d81ea 0x161c1aa83c10a9e 0x1bf413e8307038e) (w 0x109c34a810b0ca6 0x113c4e2422981ea 0x2712445c66704fb 0x37c34348cf8aaa)) (q (w 0x161c08785c291a7 0x42c11981b91272 0x109c34a8653055e 0x108a46ac0f5018a) (w 0x170c0878587019a 0x235411c817d044a 0x42c32980c50196 0x3d42f284270d2a))))) (q (q (q (q (w 0x161c4e5888a819b 0x89451685c3021e 0x179408585dd043e 0x182c22888ce9117) (w 0x3344458239035a 0x27c0fe86b90a52 0x109c34a810b0bba 0x33611486b301ea)) (q (w 0x14c2e1888101ed 0x5e43058587021e 0x179411981ad0372 0x334060809f0142) (w 0x1ea07bc0f50216 0x34408785870ffe 0x5f411286390b86 0x30c07b8239043e))) (q (q (w 0x179407a810b013e 0xf1a03dc0cd0142 0xafa04fc12f055e 0xc5419f40a1853a) (w 0x33619182d28187 0xfda07ac4f10825 0x7406640f78292 0x8a627189c4819b)) (q (w 0x147c49d8671023d 0xf540a9411f873a 0x147c4bc847708f2 0xc541cb4153873a) (w 0xc8e20d85a4857f 0xe5e20185eb1121 0xa52209c10b0205 0x21143f94427853e)))) (q (q (q (w 0x72424844e38362 0x1ffe0e486368ce3 0x2252422c40313d5 0xa42445c5050a06) (w 0x2356201889593d6 0x41247ec8790c95 0x13431748ff80a6 0x114c348404d86f2)) (q (w 0x10c414e807086f3 0x17e44b685fa9273 0x13944e24943885e 0x6c4479494d8456) (w 0x256e21789c492ab 0x19aa4afca330d51 0x216c424865d10da 0x185242dc39d0e1e))) (q (q (w 0x12144b1c1490f2a 0x9bc1f74969827e 0x1fb424142918522 0x258e09f89628fdb) (w 0x87c33587850c55 0x153c1e3496b8cba 0x12404180270196 0x47c01e87e6804f)) (q (w 0xe741e884a107fe 0x34c084404982d2 0x281444082168107 0x1b6402789b70792) (w 0x147c0b486671092 0x25a432d86150166 0x199c47a859903ee 0x196c32e870f0092)))))) (q (q (q (q (q (w 0x1fd428686690baa 0x216c4e985fb090a 0x26dc0d240cb873a 0x122409f81570792) (w 0xc540e481ef0412 0x2cc32e80df0e1e 0x47e1ce85d50cb6 0xe742ea89630cb5)) (q (w 0x47c33383d107e2 0x1fd428688490c2a 0x216c4e985fb090a 0x32e1ce80cb0c56) (w 0xc541e488490fd9 0x197432d83d10cce 0x32c0a483f1073a 0x274c3fa84850bf6))) (q (q (w 0x32e1ce885b0a1a 0x2e40d2801300d9 0x7d40fd816109a6 0x72430a401387ae) (w 0xf2424481c10026 0x196c33383150976 0x77408f86148027 0xfdc39180050036)) (q (w 0x28dc065865d0026 0x196c33384bb0c56 0x2cc3de4013873a 0x4c09f81490c2a) (w 0x12ec2ea862b0e1e 0x4e1ce865b0cce 0x271400dc5250cd5 0x12ec1ce8a370e1e)))) (q (q (q (w 0xe7433286bf0cb6 0x4e1ce86670026 0x196c33384bb0b95 0x1c3c009877513a6) (w 0x6c3324013873a 0x4a08fc39d0173 0x4e1ce86650036 0x27cc2bc81130e41)) (q (w 0x6e31581ad0372 0x7763fa83d10909 0x175400d823912d6 0x5c421987f48037) (w 0xf920fac96b02fe 0x6e43ba85791152 0x8e210bc5d5035a 0x1f8410b801b03ea))) (q (q (w 0x18542cc813d0986 0x1c3c28f81f903fa 0x18ac06f80cb0cb6 0x47c1ce865d0baa) (w 0x58448a40138026 0x47e28f887c8037 0x4ac11082170471 0x1c3c053841b0b6a)) (q (w 0xe742ea865b0cba 0x7f42cc40138026 0x4e065839d0026 0x2032065c5251389) (w 0x81c4e2413d8a3e 0x2704069831883eb 0x147c11287ad0b66 0x8ac31e862f050e))))) (q (q (q (q (w 0x18bc47185b2842f 0xf6218cc0550456 0x85c3c143f78256 0x270402f86370432) (w 0x8ac31e877307ee 0x15d444d8318842f 0x85c0fb8951098e 0x20fc1fb870f050e)) (q (w 0xfa10bc22b0ee6 0x17d2030c21700c2 0x1fc2c6421789ba 0x42c09981310ada) (w 0x122617c84788633 0x25ea269c6ef1389 0xfac48345cb88e6 0x17d60b481b1033a))) (q (q (w 0x7dc2cd810d0bad 0x17ee000890f0b6e 0x17ea35fc86d0cd9 0x175a2fdc10b0e82) (w 0x17ec2bd866f022e 0x4110828a8db3 0xa9c33b85290032 0x14ec33d83c31096)) (q (w 0x190c1ae8355055e 0x3a607486d90216 0x204c4e986ef10d9 0x7f4178866d0cfa) (w 0xf042a781bb03ee 0x17f44a380e9078a 0x42c32181e506ea 0x1d3c33940e98db2)))) (q (q (q (w 0x19f41f086750fc6 0x24940bd81bb0cee 0x185c000822102de 0xdd42fe81a703ee) (w 0x175c32d805503ca 0x15ec074851f073a 0x175a074c6d90bf6 0x15ec07485b7021e)) (q (w 0x44c2eb40e98bf6 0x17ec2bd80e90b36 0x1bf42a789ce81d3 0xd5602781048517) (w 0xdd633a84c30c3d 0x19f229dc2210429 0xfe43ab8467087a 0x57410f80b688cf))) (q (q (w 0x17ee2778643016f 0xe6e1ae89310735 0x25e449887091069 0x3a429081bb01b2) (w 0x13bc3778a010a2a 0xe84000861703be 0xaac1cd839e8db3 0xe6e377851501d2)) (q (w 0x16dc39e890f0af5 0x1b6449886770a8e 0x196c3a8866f01b2 0xc427780e90736) (w 0x17ec47283410a2a 0x1484000861703be 0x185c0ef800109de 0x122c24a813c8737))))))) (q (q (q (q (q (q (w 0x7f44988549110e 0x17ec074839b09aa 0x2804377861703be 0x119c2eb85150002) (w 0x130437785130a06 0x47c12b413d8c2e 0x190c443840702c6 0x42fd84ef0a42)) (q (w 0x28041e8802d0952 0x185c0ef813d0cea 0x17ec0ef413d8dde 0x25521cdc0010c2e) (w 0x151c3364467919a 0x24c43a081330cde 0x243c2db86ef03fa 0x4f40d5857b0bae))) (q (q (w 0x1454000839b0062 0x19bc36c85d6892b 0x84424588910766 0x25e441c88cd02ea) (w 0x125433b85210dba 0x77c27786ef1402 0x4f40d380010c2e 0x136c4e2413d8736)) (q (w 0x77a1cdc67d03bf 0x17ec00044958896 0x96e0bf825a8a8f 0x19f42fdc4db0195) (w 0x17f4228825b0cea 0x96e09e8547128a 0x11444a2813d0bf5 0x151e33a867d0bfa)))) (q (q (q (w 0xf4401684cf110d 0x4c33745478a8e 0x19f428383e105ce 0x5ec2bd874f0cea) (w 0x57446b81a7035e 0x151c29088af1346 0x4277864304b6 0x4f44e2425b88c2)) (q (w 0xf8611785d685cf 0x4c406c45478c2e 0x14a409e839a8db3 0x151c33a844b0cf6) (w 0x47c14a439b84b6 0x261c0b189f10082 0x3644e3411f87a2 0x19f408f87510cde))) (q (q (w 0x96c12e84ef01d2 0x17b208fc0010736 0x1d3c12dc17f02f6 0x41cd811f02d2) (w 0x113429286be823f 0x47c09e867d0ce6 0x19b208fc61707c2 0x19e44a2813d0452)) (q (w 0x1afe1ad88168737 0x17f4228894505cd 0x1c264f6867d0a4a 0x244a08fc11f0cf1) (w 0x112c173470f8296 0x19f2173c67509c2 0xf8417344e18a4a 0x17ea173c61709c2))))) (q (q (q (q (w 0xb9c08f43e18896 0x190c27880b6823f 0x47e0008709023e 0x20e40ae82c30341) (w 0x19ec20183ef0362 0x190c448891b05cf 0x2412270c67b0806 0x190c268892105ce)) (q (w 0x19dc00084e10cf6 0x26a423b42e7823e 0x148c09e84c889a3 0xb0c14844e18cfa) (w 0x13841fc847b07de 0x47c33b86430342 0x138608f8677036a 0x1382145c1250515))) (q (q (w 0x4173889702ba 0x5740da82f285cf 0x47c33b800109c3 0x17d41ea42e785ce) (w 0xb9c1eb811f0cee 0x58c49242e78002 0x87c00083d709e2 0x22b44e245f58002)) (q (w 0xe6e173839a8bf7 0x19cc2fa82e7110d 0xb9c2fe839b08b6 0x17d622b89c48737) (w 0x19ec1fc813d1331 0x47c33b839b0806 0x1b844d988ba8737 0x17ea384c0e9020e)))) (q (q (q (w 0x4f41cd867308b6 0xb9e17385fd128a 0x19bc1cdc0151201 0x17ee29185270cf6) (w 0x19dc00082e70cfa 0x136c2fa42e7823e 0x1c8610f80008beb 0xdae27e841506d5)) (q (w 0x19b220ac5f50ce9 0x15ec2fe80530e12 0x13bc321812d12aa 0x1c8408f867705ce) (w 0x175c0ff80010a8e 0x26b227ec7210472 0x115c339867507a2 0xb2384c4ef08b6))) (q (q (w 0xa9c0c1472384c2 0x95c0b184430406 0x4f439186430952 0x1c841fc800105ce) (w 0x51422d86770812 0x47c27e87570c2e 0x19f42fd813d082a 0x47c33b85470002)) (q (w 0x60c4aa80308307 0x13bc08f86770c86 0x151c390800105ce 0x77e0ef86748307) (w 0x19da101c45b0db5 0x60c153c11f0376 0x1c2422181de8307 0x433e85fb027a)))))) (q (q (q (q (q (w 0x11dc1738617045a 0xa9c0c1811f0cee 0x60c0ae84d0827b 0x19dc32182e709de) (w 0x4f42fe82a7023e 0x41c2ec40018002 0x4f63a985e6823f 0x60e115895d0c21)) (q (w 0x8e20efc29f0595 0x11644e242a782de 0x9c613887f685cf 0x253a20ac2cf05a2) (w 0x1742c286090fce 0xf12268c04f00aa 0xb3c16883c304e2 0x13c26886650026))) (q (q (w 0x19dc4ec88c284e3 0x4c42d2812b0216 0x13f64ec85e289a3 0xb542f184d104e1) (w 0x194402d881284e3 0x169401c839489a3 0x134433b881306ba 0xe56284839d078a)) (q (w 0x170434285090645 0x11b2191c81303fa 0xe543328509014e 0xb54487858504e2) (w 0x7f42d243238646 0x19dc2f188130646 0xf441ff43238d26 0x42c08285e2872b)))) (q (q (q (w 0x4ac27e850904e2 0xa2138c6930646 0xb4403a8011018e 0x101c13283c50502) (w 0x2712008c39d06b2 0x7e440940298a62 0xa060fc801880eb 0x62191c51f016d)) (q (w 0x1944191846d9026 0x10544e5432383f2 0xf0c1ce82f700ca 0x2712268c39d05ee) (w 0xe741e144fd8eee 0x12d44e2454785ee 0x179403d81508bfb 0x37c31b46098c46))) (q (q (w 0x149436a46178d0a 0x57410f89528db7 0xc2384c51f035a 0x17743e147218f86) (w 0x1cf61a383a48e47 0x2cc33c47538cf2 0x1acc0cf86b88eaf 0xa1a3bac5250a46)) (q (w 0x4844ba4783845e 0x39604880e48f7b 0x362050c03d0141 0x1b040c847e1873a) (w 0x203611881068fdb 0x168240bc181086d 0x21262ef868f022a 0x2714425c4bb0bb9))))) (q (q (q (q (w 0x163c1c585d690fb 0x1b7e36f85d68717 0x1adc2c584ff0cd5 0x1f0409483fa9103) (w 0x97c06143fb8a9e 0x97e14e88bc8187 0x16023e0c4f111a1 0x1bfc349489185ce)) (q (w 0x225e42588ce8dff 0x210244dc9830bb5 0x21060b680d90236 0x24e049805f0061) (w 0x1c240e881f91082 0x5a60b4851083a3 0x1a6426d87391389 0x58c08d87a70d22))) (q (q (w 0x87c28f8211128e 0x5b40e881f90e12 0x5b408d41d183f2 0x1c240e8809289b7) (w 0x179c41186888127 0x42c09185a90cf6 0x746049863b07b2 0x21419084810271)) (q (w 0xdc426f87cb09f6 0x17140f08361043a 0x5b435e868903a2 0x143a042c0930c76) (w 0x1da408583d903ee 0x74604983aa8273 0x7c40b0823f1231 0x147c22f81a10292)))) (q (q (q (w 0x7441d24321835a 0x4e40b6863d06e2 0x1d6401441d18126 0x5d40b08321144e) (w 0x5b422f81a10292 0x6b40498715010a 0xf5437485d08053 0x121429882c90872)) (q (w 0x13c28f81490336 0x58437487768643 0x6b43dc8321033a 0x255c3304321809e) (w 0xb14164847907ce 0x5241f143618a3e 0xd843be878107c7 0xc844e2804f0dd2))) (q (q (w 0x6b4049871502da 0x175a190c22b0052 0x21419086e9096a 0x7441158029009e) (w 0xa604987690272 0x5c411c810b0749 0x5240fb819d1266 0x7460d687550273)) (q (w 0x1a1209cc1ad0271 0x6b44b887970daa 0x246434343218d02 0x181c21d823f0a6e) (w 0x7c436a86850eb2 0x1a0434581ad0a3e 0x8ac09c83210272 0x2140e887150c5e)))))))) (q (q (q (q (q (q (q (w 0x1de209cc09302da 0x243c49e4017802e 0x6b401d801700da 0x1a1200bc14908be) (w 0x18bc505847911c2 0x255c00b82c50d16 0x24cc0ce816108be 0x24d40a481ad03ee)) (q (w 0xee371895a802f 0x1a120e8c7151389 0x271436d826b0c0e 0x1d5438a868b0d02) (w 0xa40b68139002e 0x5e0c28093010a 0x18f42e389230bd1 0x6840ba8758810b))) (q (q (w 0x7e400b413988be 0x24c014862e802f 0x7e400b822b030a 0xa625986d4802f) (w 0x67426f81490d1e 0x8ac0d681710d32 0x1d7434b80930c62 0x7c600b869303f2)) (q (w 0x12cc33f84eb0da9 0x1a5c318822b0d1e 0x13c20f85da8643 0x42c190814908be) (w 0x1d7434981f10472 0x24c00b8631035a 0x6b409c41f183f2 0xaf41f188328273)))) (q (q (q (w 0xaf42498690857b 0xb5416281610cbe 0x6b43ac8479033a 0x7e40f88139009e) (w 0x42c37442bd802e 0x18c415e817f0472 0x19fc09c804f0126 0x6b400b81f903e2)) (q (w 0xd1200bc0170bb6 0x4e628f84310506 0x27120f8c44d0d09 0x129c0d042bd890a) (w 0x10fc053866e8643 0x176c3ad811a868b 0x19fc39c86d286c3 0x1da422886310ee6))) (q (q (w 0xd161a2867e874b 0x1d7408d83a50d25 0x24c00b876903f2 0xd3c11285ba8237) (w 0xd8408586e7021a 0x46c049876903f2 0x46e00b80d90b3e 0x1da40fc834506c1)) (q (w 0x3642cf80930c62 0x7e426d811b002e 0x5e00b80930ed2 0x18fa08dc5270bd1) (w 0x27ac47e43458df6 0xae615c84fe86c3 0x16a102c205100d 0x184c30a80130e4a))))) (q (q (q (q (w 0xf8e14b8574874b 0x107e06f8515104d 0x1b9420f81fb0b41 0x12fc2ef84bf1402) (w 0x107e422865083f7 0x5a22fc7830211 0x14240fc801910b6 0x17e01f805f0a32)) (q (w 0xa020fdc1fb11cd 0x14c042407580ea 0x17140298922810b 0x42c291863b0b12) (w 0x5b409e812b0266 0x1204042858a8903 0x42c099812b027a 0x6ec0c8408582da))) (q (q (w 0xd14042818f0786 0x17c0fc816d05ea 0x17c018828100ea 0x6463ba86ba810b) (w 0x19a2140c16d0031 0x120600c83458a46 0x214249c66b03f2 0x1206240866a810b)) (q (w 0x1bdc0a484430c09 0xbd40d4878d08f2 0x640b681b503f2 0x21424984b383f2) (w 0x7dc18d408580ea 0x21400b839d0cb6 0xc6e04280171216 0x21418d8013002d)))) (q (q (q (w 0xc6e0fc8280810b 0x1d2249c0850126 0x275a03ac4930026 0x1af42d5867d0696) (w 0x1d425984808927 0x23d433e448183f2 0x29c02980828967 0x16242d485c50d12)) (q (w 0x4cc24985230bf6 0x6409e812b0262 0xc6c24080310322 0x6403a808500be) (w 0x1d4042890103f2 0x242c16e85b48107 0x1754333865b00ea 0x24c1ce866b0cba))) (q (q (w 0x11e2041c083010a 0x87c1db80b502ea 0x1d404989010376 0x20c2a480850106) (w 0x1bac2ff4075810a 0x216059830e8107 0x19fa049c3470a55 0xaac1c342dd93a2)) (q (w 0x93612a824c861f 0x2522008c2f10021 0x58c3e0431b89e2 0x80e1168202870f) (w 0x812116c22b1245 0x8ac1c44205908a 0xe2642283968457 0x5a21cbc9430909)))))) (q (q (q (q (q (w 0x2114233416984b6 0x9b637d826c84b7 0x2432233c23110e1 0x8bc081448189ca) (w 0x8a625d8228845f 0xa42118c231052d 0x12fc173429193d6 0xd8e08a836285cf)) (q (w 0xc12177c52905dd 0x115410b4305928e 0xc9619289c4842f 0x10d2010c1190041) (w 0xf44b2847707d6 0x5840ce84430fe6 0x14a4014403d8362 0x10d629185368053))) (q (q (w 0x85a249c1af0b5d 0x48401342178976 0x4861ce82a0804f 0xa9a150c71f0c49) (w 0x4ac1e044db8246 0x5e00b828089cb 0x62140c7631025 0x6d439044ff827a)) (q (w 0x232426e828700ea 0xedc2ec813d0bd2 0x2712288c0170e8a 0x25fc3a28287027a) (w 0x1d428882ab0f02 0x21b42f444ff89fe 0x13fc43587490e8a 0x1d415585d9050e)))) (q (q (q (w 0x4ac18c85b689ff 0x21bc4e2431980c2 0x15f228ac9e90a23 0x1fe336859d00fe) (w 0x18408586e10631 0x1d403f851500aa 0x13fc09981310216 0xc6600b801900c2)) (q (w 0x6740a486070909 0x1d415581ad02c2 0xc3c3d886a08a2b 0x117401881ad0a2a) (w 0xedc18c845508b2 0x5c03a801900c2 0x145602a81088633 0x17142c482e10d11))) (q (q (w 0x111e22384788a57 0x1a2c2e382e10b15 0x42c03a852b0a46 0x13fc00b81330256) (w 0x16aa170c3190a12 0x18ea18cc6bd0966 0x148c2d4867b1046 0x148c34543198632)) (q (w 0x4d401844b38d12 0x162209ac04f00ba 0x63227fc58b0a46 0x5c4098307037e) (w 0x1fcc018418d85c2 0x13fc140805702e2 0x63428482e100ea 0xaf20c6c813009e))))) (q (q (q (q (w 0x6b405742818dca 0xaac4548031015f 0x18402782e100ea 0xaf600b818d0032) (w 0x14ae170804f015d 0xaac3a083991431 0x1d1422e82e1057a 0x14ac018805d0bb2)) (q (w 0x63400c807500c2 0x5fc2b3418d802e 0x6fc1a781f702fa 0xaf61708017060e) (w 0xd3e2e385910d61 0x148c2e284990d5d 0x148c31e434f869e 0x20bc33d43998c76))) (q (q (w 0x19f2295c5c501aa 0x14ac2918331105e 0x12cc38a825d0322 0x240400c836f0732) (w 0xd3c17080170686 0x12cc1a1807506de 0xb8448080190732 0x6ec4088238869f)) (q (w 0x842e3452b85c2 0x14de2f8869f0b56 0x1a742d480210b89 0x8629b85230bde) (w 0x12cc26383190279 0x8ec14280208633 0xcc429185c48043 0x1d206ac4b301aa)))) (q (q (q (w 0x1f5c16a818d056a 0x8ee17080190a0a 0x64449580a30041 0x71c12e867b063e) (w 0x17bc34e85a90d5e 0x1f5c0fb85230caa 0xf041a082bd09fe 0xa241a18017069e)) (q (w 0xb8400c84b30476 0xc640c8402180ea 0xa2401086b104ba 0x1d400c84b30476) (w 0xd0c48081f7057a 0x4f2010c01705c2 0x131c259839906da 0x1abc2fe86748147))) (q (q (w 0x8ee14182890f5a 0xad411d807f0bb1 0x18422e84c70146 0x14ac01082ff0a3e) (w 0x8e40fb87d705aa 0xd0c48081bb0e2a 0xb840c6801700ea 0x81c3904021857a)) (q (w 0x1554409801900c2 0xa9c11c80b5035a 0x8400b8075043e 0x1840fa401985c2) (w 0x1c540108717002e 0x1fe03a845d0032 0x1442051c2ab11ed 0x1c5c05380a30226))))))) (q (q (q (q (q (q (w 0x1dc2051c45d0e2a 0x16a42d28595096a 0x1c6a051c45d0146 0x19b42bd862d01d2) (w 0x2d40fb80a2816b 0x64010801700c2 0x20c2ef40a380ea 0x178c28d82df05de)) (q (w 0x1fc051856f0bce 0x1e1203fc02100ea 0x17643a485cf0e8a 0xb840a340838e2e) (w 0x1c5c03a82ab0502 0xc400c87150042 0x1fe00b806100fe 0x5c40ce81490501))) (q (q (w 0x1d415581b3129e 0x8438b801700c2 0xb8403f80190e2a 0x1fe487807e8147) (w 0x1c5c00b80611389 0x1da422e87150042 0x2d603a80190146 0x4e205fc337017d)) (q (w 0xe4c05f83d10fba 0x24fc3c8821d06ee 0x2d437289350e86 0x1c5c03a82ab0106) (w 0x28c3b487150042 0x11740fa807f0032 0x1c5c38a80a30ed2 0x18400c802100ea)))) (q (q (q (w 0x9f435b407f802e 0x1d440987150e52 0x1fc03080190042 0x5e010846d002e) (w 0x662e385250b81 0x175a010c05711b1 0x5a030c5df097e 0x7ec319401783f2)) (q (w 0x1e42cf4075897e 0x5c01f40798a1e 0x20e28f896c80ff 0x5a41ca85631231) (w 0x20c28f810102c2 0x267421b408387a2 0x58401e81b108f2 0x12940d0403d8886))) (q (q (w 0x1f6c45540a38fbe 0x18aa05ac51f07fe 0x2fe2ea865d01be 0xffa080c1610729) (w 0x8ba051c51f0146 0x240364139814a 0x46c2ed406d800a 0x51e05288528237)) (q (w 0xc220c6c0d90dcd 0x1f942d241f584de 0x87c153821083ef 0x5c41f41fb8a3e) (w 0x184426086328477 0x243c1ec818c8503 0x8ec127418d8216 0x19a422c86a6849f))))) (q (q (q (q (w 0x10c414f8070850b 0x3fc1df4289878e 0x9341c485eb0022 0x3fe201839d05ea) (w 0x93619586c105c9 0x271215ec0170001 0x42c4a742e18f02 0xbfe00b81fe85cb)) (q (w 0xfea18cc77d1389 0xb9202dc05b0606 0xdbc2e442e5843e 0x1afc3fb431f8bca) (w 0xe7401189cb0846 0xcc600a89c48047 0x135c143819f1389 0xcde2ef85cd0982))) (q (q (w 0xd041ae89310dbd 0x13c3f183bc869f 0xa7c3e482cf034e 0x177c28f8287077e) (w 0x198214fc5cd069e 0xcde2f2833709da 0x19844e2429f853e 0xd7626b834f850e)) (q (w 0x13c42e781c910f5 0x15742d685d906ba 0x17a419b847f1242 0xa7c174818f002a) (w 0x147c2e985cd0982 0xa7e40380170bbe 0xa1c1e180610661 0xea198c4d70a3e)))) (q (q (q (w 0xf2c2f2819f09de 0x9342eb806107f2 0x17842e9828706b2 0x271201dc5df0baa) (w 0xf1400a84d700c2 0x147c40383310076 0xee14f8781050e 0x1caa14fc19f0279)) (q (w 0x93448f4331802e 0xec4480424d8806 0x1e1219bc4ef0a42 0x21da1acc39d0f02) (w 0x6d43e48789131e 0xa1c44e84570062 0x271444e82f5062e 0x1cac19b85cf06b2))) (q (q (w 0x17644b98287053e 0x17fc23f80170bd2 0xcc4065407d80fa 0x1f4065c5e30ba2) (w 0x1f62f48973050e 0x283c4b9828709f9 0x178c292801700fa 0x22e42e743318bd2)) (q (w 0x16b42eb8981062a 0x17942a785d906de 0x271219bc5d300fa 0xa1c19883370e92) (w 0x5c03e8a0f12e6 0xcc62f485e30a4a 0xcc403e824d063d 0x175218fc5d30bd2)))))) (q (q (q (q (q (w 0x115c22e85e11302 0x8e40da8031138a 0x1f1423d4337850e 0x163c3da800086b3) (w 0xc7c10c83370262 0x4f43e381cd0b9e 0x283c198824d0bce 0x5c2e6807d0bca)) (q (w 0x16b42f485d912e6 0x1fe203ec5d30a9e 0xeec126c4350876 0x179c03e85e906de) (w 0x1c6411c431f8bca 0x1c343f143318bce 0x69c0da824d0062 0xdbc143831f0662))) (q (q (w 0x179c2f4807d0bbe 0x1e6c24785cd0bca 0x1f1c09e807d0bbe 0x178a126c0170bca) (w 0x17a44b982870db6 0xc7e03e85df0f36 0x177c3cd8973069d 0xf541c3433180fa)) (q (w 0xcc618f833100fa 0x173c10e88630aa5 0x16b42f485d90662 0x17342f285d30a9e) (w 0x24042e74331802e 0x542eb83151172 0x16b42ec836f0662 0x9342f285d30a9e)))) (q (q (q (w 0x63c18c424d863e 0xec412e824c863f 0x133c0dd847c8663 0x207c12b82a90ec2) (w 0xeec198823f0076 0xaa6126807d0ba6 0xee11f803b0ec1 0x95401d88a70631)) (q (w 0x174c14f8973050e 0x1f4030824d08fe 0xec174831e8077 0x174c14f8973050e) (w 0xaa4030824d08fe 0x244427d403b80fa 0xbd418c431f893a 0xaa4030831f0076))) (q (q (w 0x17a44b9836f050e 0x93423f829f00fa 0x25cc14383188077 0x280c126847f053e) (w 0x1fe2030c07d0076 0xe7417a809d1146 0xec03e85d300c2 0x1f401d88c680c3)) (q (w 0x32c01dc0610776 0xa1c4b985e9049a 0x188415c857280c3 0x18dc225863480fb) (w 0x93606983688197 0x39610a80e50421 0x18bc06988630b65 0x43c2df429f8f22))))) (q (q (q (q (w 0x2cc22f42a98b06 0x1a0436186888573 0xc7e1e484e68633 0xc2198c23b0099) (w 0x131c027805d09ea 0xa7c11d804d0212 0x8ee4fb8618809b 0x239219bc7f5112d)) (q (w 0xd3e39584c300fa 0x214c05989db13cd 0x16c21aec05d0002 0x2d21b6c6e102a2) (w 0x2d610885f70916 0xe262f3834b0b1d 0x11dc23c85cb0865 0x1c7c15e43938a3e))) (q (q (w 0xec61de8838872b 0xc5a1ddc2f301b1 0x10243258253038e 0xe3e18a838e877b) (w 0xf2e24f81c9090d 0x9ee216827b04ad 0xfee2c280530bc5 0x27ea1ffc1030bc9)) (q (w 0x116c10d4409814e 0xaf2216c6a90d16 0x13742d5407580ea 0x149c35844318b3a) (w 0x10d625887be8867 0x16d2236c443086d 0x27fc2dd447d80ca 0x121c23189c4890f)))) (q (q (q (w 0x12c429485bb0f52 0x1712231c5c509b2 0xf2c2dc4435886a 0x5c2d843cb8b6e) (w 0x16fc47d85b30796 0x10d4227844b0026 0xf2e2e2846108c6 0xbe1e1802f0781)) (q (w 0x148c2dd819f0b89 0x130c00044358a4e 0xa3c1f3446383c2 0x1a3a176c2ed09da) (w 0x233417943e791d6 0xc22247c171090f 0xf5c13a808f0586 0xbcc3f9825b09de))) (q (q (w 0xb0c0fa408f82ba 0x39427783d707de 0x1dc04781ff0246 0x240410f87f305e6) (w 0x11dc23d82a502ba 0x24c2f34077802e 0x18241b687c70bb6 0x147c27780010dde)) (q (w 0x87c3f980e5009e 0x42c00b807f02ba 0x7fc0fe88ef0246 0x574179408f802e) (w 0x1dc00b808f0806 0x23e059800080ef 0x176c31887cf0c35 0x1d603a89c48127))))))))) (q (q (q (q (q (q (q (q (w 0x27141c582eb04cd 0x24c03f84dd0a4e 0x7f403b8a011262 0xb5424782a70216) (w 0x24e179817508f2 0x2712072c0170806 0x1e0c311412380fe 0x99e3c981f5802e)) (q (w 0x1d5c08342a58aaa 0x14c00b862303ea 0x161c2f2860b0613 0x1084467436d8216) (w 0x1a521c5c1f50bba 0xc2408b807b073a 0x88426d853a8613 0x44c2e1851f0b4e))) (q (q (w 0x188a247c10f00f6 0x208224ec017028e 0xed435c86b31392 0x12742d381fd1202) (w 0xc24333845d091e 0x7d42ee858706da 0xc2604885e50c16 0x1ae44e487a30649)) (q (w 0x17740fe8901076a 0x7aa192c12d03ea 0x169c05281f50bba 0xc2419280170c46) (w 0x76c2f281c10122 0x4b43a04309802e 0xc9608788fe825b 0x7d4192812d0b0d)))) (q (q (q (w 0x1ec47f43258c16 0x136c09689fd0b0e 0x7d419285c30442 0x83a096c0170c16) (w 0x170a192c22109b6 0x4b406783250752 0xa92096c5e50612 0xac430586b308a2)) (q (w 0x88451042b18d66 0x8e409986948613 0x1aec35c821f08ca 0xa9422d86a50806) (w 0x6fc2f28309071a 0xa9634385a711b6 0x1794184c0530e01 0x5c31181f50216))) (q (q (w 0xac415285870b4e 0xac4480860b025a 0x7d42ee85550fb2 0x64434a412d8c16) (w 0x4b609681918842 0x117a152c6f30cf1 0x179406f80530eae 0x161c34380170c46)) (q (w 0xac6305812d0c72 0xc962aa81f50e45 0x1ec20a804f0e15 0xbdc1ce89cb0312) (w 0xac409983250cce 0x1a1c09686390c16 0x110c24442b18322 0x1acc1b6c1bf064b))))) (q (q (q (q (w 0x271422b84510d5a 0x182c33381f50bba 0x161a1c6c1910aaa 0x182c2f2838d04c6) (w 0x1a54343812d0c72 0x64430587c30562 0x4b60fa85550bba 0x63a158c4510ee1)) (q (w 0x1b5c1e1438d9182 0x272c0dc87ec8753 0x4be1ce812f0846 0x1da232c8fb0c71) (w 0x6441334077836a 0x112c0d886b284cf 0x2492247c12d0d5a 0x4c4017449d89e2))) (q (q (w 0x10541e244b1873a 0x5c15244bf873a 0x14ec11082a6854b 0x17740c888ce8443) (w 0x7942e1419183ea 0x4b408a81110b4e 0x170c11186388983 0x18e227ac0d301be)) (q (w 0x5bc0bb821511a6 0xe4a0b7c0cf0a3e 0x1acc35282158886 0x14d4227845902c2) (w 0x18e21c9c12d0cce 0x1a1c06f84f511e6 0x147c096865302de 0x684164843882df)))) (q (q (q (w 0x130415244398a3e 0x1164333839d0d2a 0x13d60b781910d4a 0x1a54260816f0549) (w 0xe4e0c88393073a 0xe4c27dc1b50259 0x188c0b0877a8727 0xffc08280b3009e)) (q (w 0x13040fac12d03ea 0x4c35686950cf2 0xe4c359844f0896 0x17940c8816f09ea) (w 0xe4e027860882df 0x11ec0d1898f05a1 0xa9646982a487ff 0x1a1c35c83710ea5))) (q (q (w 0x5bc03d86bb1372 0x1ab422586b30842 0xfba210c38b06a2 0xb0e41c84030586) (w 0x13c0b786090cf1 0x4b40ce81490342 0x1086210838b06a2 0xa92260c16f11f5)) (q (w 0x18e42f2816f00f6 0xa96210816f11f6 0x7d433c442189f6 0x1ee2f2816f00f6) (w 0x1084359844d0d4a 0x234c23241f58716 0x7d60fa85e502de 0xe2c0fa848f0549)))))) (q (q (q (q (q (w 0x1794469807a83eb 0x1e5203dc4c10c72 0x188c33c85e5027e 0xe4c0d142a5802e) (w 0x5bc33c8017054a 0x272413342a5825a 0x4b40da86b30896 0x1ee03d86ad054a)) (q (w 0xb2a133c1311385 0x1a4179842b1112 0x6d41ff81a908f2 0x7840b7812d054b) (w 0x116433382f506a2 0x113435981f50d2a 0x1ee03d86a50322 0x188a096c46f05e5))) (q (q (w 0x1cfa03dc07b002e 0x16aa075c0ed01d6 0x1ea076c5a90a46 0x247403d416f84ba) (w 0x7d650089c48323 0x185212ec5270b55 0xc6a165c57300aa 0x167a18dc2470486)) (q (w 0x2a4310425d84ba 0x37c42c43518b4a 0x1fbc05480008717 0x1b742d186a1028a) (w 0x11fc0e483d703fa 0x187c0c28503033e 0x1aac2198691002e 0x1f4c2918a2e8727)))) (q (q (q (w 0x10860c286350726 0x1ac4291839b0d5d 0x10cc34886ab0842 0xe6c29286b08737) (w 0x18c42938a2e8737 0x1952210c39b02b2 0x842232c6590a46 0xd14335446f8fa2)) (q (w 0x162c2928584868b 0x72c0e28136891f 0x7b40f581410286 0xd4409bc5090a06) (w 0x5c292869b0c9e 0x16ac05481368283 0x5060a0869f0cae 0x5c31385250c41))) (q (q (w 0x1ec0fe81408287 0x5060a182bd1026 0x142428187eb0b55 0x204c0fe8143057a) (w 0x14941a881ea838b 0x7f410881c1038a 0x50c0a084ef043e 0x140c4808813057a)) (q (w 0xe6c0ab80170a12 0x142428187ae8283 0x7f42ca41c5828a 0x5643198399038a) (w 0x11fc1eb86dd0002 0xe642928637033e 0x5c0a0882d145e 0x5061cd8159030a))))) (q (q (q (q (w 0x50421089010a59 0x196429286508283 0x70429c807a838b 0xfec3804137826e) (w 0x142429285a50bc6 0x846277807a8397 0x72c2f483090b55 0x72e24781430a12)) (q (w 0x178a14bc509052d 0x72a184c5e90a4a 0x14b409981310216 0xf8a1fdc1410397) (w 0x56428484210266 0x5660a0810b0736 0xf8e34785270d51 0x5432b85270c8d))) (q (q (w 0x1a7c293868c8843 0x13d62a4807a8983 0x3b60b6813101d9 0xa5e0a0810b052d) (w 0x7aa27dc5270afd 0x14242818235026e 0x5b421084c10736 0x5041fd815702b2)) (q (w 0x56627d858a826f 0x4dc099801509fd 0x4de1fd8141052e 0x8d631285230c4d) (w 0x189a14bc017002a 0xa5c1cdc61b0a4e 0x23c09b4297802e 0x5c0a083fb052e)))) (q (q (q (w 0xfec00a813c811f 0x46a09bc08f0282 0x1a42047c137011e 0x5c1cd41378866) (w 0x8c405282348283 0x54076813d09fe 0x16aa14bc0170216 0x43401c839b8a4a)) (q (w 0x1b1a01cc0190612 0xc241fdc5090a0a 0x23c0d381b9091e 0x10ec20e44218376) (w 0xfec0d581f6883b 0x3b43f2823483ef 0x3b600b8503027a 0x50c18481f7091d))) (q (q (w 0x4c409980ed002a 0x140c3f240ed8a06 0x7f412e811b0282 0x23c11c80ed02da) (w 0x2032076c4210382 0x5c08581311262 0x43c40641f78612 0x149435143fb891e)) (q (w 0xa7c38f44218d52 0x4cc02d80390867 0xc240e281431026 0xfec11280188073) (w 0xe42478053038b 0x7f418480011176 0x5c40985210416 0x714184403981da))))))) (q (q (q (q (q (q (w 0x7f4039802a838b 0x7dc0e280050012 0x8cc10f817d03ae 0x50c18480b300ba) (w 0xe7400980011026 0x3b40c280170072 0x11fc10f81d88073 0xe40768017033e)) (q (w 0x87c0ad83988073 0x8640e0808f0a02 0x8d201cc03901da 0x6fc1664073802e) (w 0x17402988b702b2 0xe4076815b8236 0x51446683e282fb 0x7160a0816d0456))) (q (q (w 0x76631885270c79 0x7620fbc21f01d9 0x3b40be81f7038a 0xe42968039026e) (w 0x3b628081868073 0x56410781750911 0x8bc45b8053019e 0x7640528147101a)) (q (w 0x42c0fe87f104ba 0x50408d80390472 0x171a0a3c16d00f6 0x3440ac8127086a) (w 0x294406822f00a6 0x8e408581fd04ba 0x46c0ec814102da 0x4e2093c14708fe)))) (q (q (q (w 0x84c085825d019e 0x49c277890103fa 0x46c0b68039028e 0x69c10140398282) (w 0xe60a0808f0072 0x1b740dd841d08ed 0x5c28285010806 0xe40ad8194824f)) (q (w 0x50409383e3028a 0x1424282813702da 0xc9a01cc08f030a 0x1852093c3df03fa) (w 0x16c430c84990ff6 0x3b4313822502fe 0x5c17f819f0726 0x86401c8461011e))) (q (q (w 0x484445862a81db 0x282412583f90002 0x18a431a83df002e 0xe40768399033e) (w 0x24c411840ed824e 0x3b610f80ec8243 0x1b7431981870c39 0x14040cf847f07ae)) (q (w 0x87c10c808f002e 0x3b60c2803901da 0x49e1ce82f50719 0x4de029810f0459) (w 0xe6428080d50e95 0x23c10f80ed044a 0x4cc14b408f8432 0x6ec04780390472))))) (q (q (q (q (w 0x90c405863e8073 0x4c40ff408f8482 0x16c2076c0170472 0x1aaa09bc573026e) (w 0x1a1209cc6b10a4a 0x2a41cd41478a4a 0x5660a1801706a2 0x56e24780530611)) (q (w 0x72a0bec9eb0c95 0x1eac31b41878072 0x18f20cac6b71196 0x65429285ab0f6e) (w 0x8e4112821f0032 0x4e40a1881303fa 0x1d9209cc1870072 0x24c424782310226))) (q (q (w 0x204c00b81fd0372 0xe418480390272 0x18dc292863c8073 0x61e1e884a48273) (w 0x65628485031161 0x90c12388250071 0x5140ca8000838b 0x18a403d864b0392)) (q (w 0x71427884ed108e 0x1c12086130b2e 0xe40c28017048e 0xdbc3ce8368832b) (w 0x1dfc1de85170a9e 0x72440c85010d02 0x147c28485030152 0x401c84ed00f6)))) (q (q (q (w 0xb5c2d841c5802e 0x186428b836f084a 0x13b403d851f038a 0x71600b80010072) (w 0x18ac31980a90185 0x140c0e286110c5e 0x13b403d84f1032a 0x30e00b80010072)) (q (w 0x100c2f5891f0a2d 0x71601c84ed0a3e 0xbd40c786f505d1 0x71428f80390186) (w 0x140c0f540c3832a 0x7160a181c90a12 0x51c34541cb80f6 0x40ac81ca828f))) (q (q (w 0x13c427680c30272 0x712061c039002e 0x37c18441c582b2 0xadc16f82708397) (w 0x15c0bd83290842 0x243c112848f0472 0x41418441f78072 0x1424247811900ae)) (q (w 0x108202bc0190172 0x5c40bf874f0faa 0x7dc02b81b90472 0xe8428485030396) (w 0x1d4405c81590286 0xe40a381c500f6 0xf4420640578186 0x87c153846e8173)))))) (q (q (q (q (q (w 0x40ac80570272 0x5c28485030286 0x110c14440578186 0xeb41d7891f07aa) (w 0x67c23f8521073a 0x6ec22181528233 0x51e0cf847f0072 0x51c08cc1190a2d)) (q (w 0x65401c80c300ae 0x165445c858c80af 0x145c278836f084a 0x42ce83150232) (w 0xe40a3819f002e 0x15c3b28057032a 0x15ac090858e80af 0x15c099810b002e))) (q (q (w 0x56c38083088187 0x54099810b0a12 0x540a180c300ae 0xf442ac405780ae) (w 0x8e2061c51f0072 0x15c17f411982e2 0x48609889ce80af 0x15c09883b30fad)) (q (w 0x24041cc41479026 0x30c1e4807b09ce 0x51c1e382fb1272 0x12c400081210a3e) (w 0x4c42598073002e 0xe4232881300ae 0x48609889008187 0x35403d81c301d9)))) (q (q (q (w 0xab417a854f11d2 0x119406181bb08f2 0x4841cc803900e6 0xe422180571026) (w 0x103c52040c39026 0x204c06181310dfa 0xe2c1cc40c380ae 0x12cc1a2813d0166)) (q (w 0xe7400080730242 0x5c28488130186 0x15e02b81fd00ae 0x30e34585270cfd) (w 0x133c06ac1bb120d 0x140c13041218072 0x210c03d413d8a0a 0x4f41c3802d03b2))) (q (q (w 0x25e41fc83e3028a 0x4840dd844301aa 0x15c01c80170282 0xe402b852c8073) (w 0x14fa01cc05702da 0x24c44c44057814a 0x486299861881ab 0x154209ec71f0001)) (q (w 0x5fc07641458392 0xc440981b502da 0xf02076c5090072 0x1ec43f80970a3e) (w 0x1b448681d70392 0xbec17a81c7055e 0x1f5c4de88630b96 0x5c452087a5015e))))) (q (q (q (q (w 0x86407684b307b2 0x4c447782390732 0x5b400b850105fe 0x204c0da807308ca) (w 0x1ce28480390062 0xe401881b50611 0x121c11c40978a12 0x25c039801701db)) (q (w 0x142401c80310612 0x25c00a811a812f 0x97204bc0730612 0x1cc08581fd0e02) (w 0x6d40d0804f012e 0x50428480390062 0x6d4039801701da 0x51e28480390062))) (q (q (w 0x6d40a3801501d9 0x142401c8031002e 0x1edc09c40ed80e6 0x1d941ec821f0032) (w 0xe4018823903fa 0x50c04b80730a12 0x206c190401981da 0xc400c810b0262)) (q (w 0x14b404b85090072 0x8da00cc0ed0286 0x6b400c4097802e 0x6628480390062) (w 0x25c15340ed82e2 0x1cc29680ed0032 0x6d408c8018812f 0x3b628480390062)))) (q (q (q (w 0x7f412e80a50825 0x3b400a81410a12 0x30a08cc073012e 0x5740ec811901be) (w 0x6428480390062 0x1cc04b80ed002a 0x25c07680150236 0x66269801580e6)) (q (w 0xd5201cc0151389 0x1ce2f382ab00be 0x1403980170745 0x1622039c0cf07be) (w 0x43c2d486970046 0x1954085810d0222 0x179c03980978b8a 0xa8433d407381c2))) (q (q (w 0x25c03986a70e6a 0x22c04880e10bce 0x3344894073819e 0x124433d409180d2) (w 0x25e0e081cf0c4a 0x1cc04b821f041d 0x195405b40978bce 0x24604885608187)) (q (w 0xaac02f83390d4d 0x11cc14c40cd802a 0x1ad2076c3ef05a2 0x69c16a8507036a) (w 0x1abc04b8091136a 0x30c28f86bd09e2 0xc5c24a86b48233 0x524076898f0232)))))))) (q (q (q (q (q (q (w 0x19c4da81a5019a 0x1ec35783d70122 0x147c27784f10d7a 0xaac02f80970186) (w 0x1dec25c4091802a 0x24403386ef0c06 0x1c3c0ea8560812f 0x25c04886f1096e)) (q (w 0x25c3018206812f 0x1c3c37240978122 0x1b940a486ee819b 0x3342b08067034a) (w 0x19e048809700e6 0x48a039c0150245 0x13c406140918a86 0x54227886c812f))) (q (q (w 0x3364b989c48187 0x196a076c01510d9 0x541b54119879a 0x4e607a80308237) (w 0x28a0a0c0150f85 0xf6403c40a382c2 0x63428741438216 0x126430841478742)) (q (w 0xdd447287330b62 0x5404841498986 0x364032839e8123 0x2584123882482a7) (w 0x147c42e88050952 0x7d20acc303060e 0x21e42b2415b802a 0x18fc322893902fa)))) (q (q (q (w 0x1c005800d0c86 0x71c19d847308e2 0x5b616a839d0a3e 0x1fc1ce829103e9) (w 0x223a0bec0150a86 0x13451d4195802a 0x5c41f5819d0062 0x243c3a082390276)) (q (w 0xedc03f89310372 0x201426a801303fa 0x5c1d983070606 0x133c1b0404d8952) (w 0x190c32289270c9a 0xb5428f804d12c2 0xaa026c3070026 0x10c2548805030e))) (q (q (w 0x28401b82570006 0x1340ac8243133a 0x147c183830305fa 0x7f41d983b7073a) (w 0x280448081d08057 0x5c00a85f900fe 0x1c4c1e9803d0062 0xac1db807f073a)) (q (w 0x71c05c40378a3e 0x135413b80370ec2 0xde1d9851f124e 0xa740f387ad0471) (w 0x1d2021c3b70a3e 0x5438a807f098e 0x10402380f8809b 0x5cc40b4041933a))))) (q (q (q (q (w 0x147c0268041010e 0x1061db83af073a 0x5ac01888a90569 0x1eb40bf8283133a) (w 0x1fc28f804102ee 0xe74242801305aa 0x87c49680b48083 0x11e1ce851f02c6)) (q (w 0x102026c16d120d 0x11c026830b1076 0x12a40fe839d0086 0xde0158037099e) (w 0xecc0be848b09a9 0xfe423584968083 0x69c0bc80870082 0x7ec11c87130fea))) (q (q (w 0xb5410f80171202 0xac0fe83b7075e 0x10600a839d006e 0x89411c8179010d) (w 0x150c0a488ec8087 0x13600a87f5057a 0x6542e6807d0c31 0xe740e380130fea)) (q (w 0x2f415e854300fe 0x4ea03ac51f002e 0x1c4c25483d3047e 0xac1ce801700ea) (w 0xf5a015c041006e 0xde46a89790886 0x147c10f82a71249 0x5c41534041802e)))) (q (q (q (w 0x10c12f804c80eb 0xc400987130616 0xe7428f81ad0376 0x5c1db83af00fe) (w 0x18ac3db85b48087 0x1362ea85990c2a 0x2844668437066d 0x50401880af05e6)) (q (w 0x8e40bf8225009a 0x147c02080750086 0x9d42aa807f073a 0x442581fd076e) (w 0x10600a802b002e 0x1eb401880a1015d 0xe7428f87f508ba 0x271400983b700fe))) (q (q (w 0x442581b90472 0x15541db807f002e 0x5402083070056 0x1adc10b86848057) (w 0x5403f85e30d56 0x10e2e981c68083 0x184c02a80df0571 0x18fc32285770c52)) (q (w 0x5c15e839d038e 0x7744e240438086 0x1fc1ce851f0ec2 0x10c00b86ef0e2a) (w 0x13600a802b095e 0x1bbc03ec7150245 0x21e00a802b002e 0x1a1431b831f0c41)))))) (q (q (q (q (q (w 0x21c3fa844f1272 0x5c15e839d0a3e 0xedc02188090026 0x1f2021c04d00f6) (w 0x13600a802b0e8a 0x1e0403ec03d0061 0x147c2ea804d08ba 0xe74021871300fe)) (q (w 0x10c4858712809b 0x2cc28a4087873a 0x7342d8856d0143 0x35c2e240b581be) (w 0x1ec04380b50c4a 0x13415e802b00fe 0x172c0eb80aa816b 0x29040b8806d085e))) (q (q (w 0x6d411c87e7007a 0x10c38983b70a3e 0x117401880b5073a 0x43c43a40b580fe) (w 0x18542bc80870b6a 0xe7402680b5057a 0x1e6422e807c810f 0x1fc28f80870cba)) (q (w 0x1f61ce80430e26 0x19ac2c589af0141 0xaf403f807d0c4e 0x18d2026c04d073a) (w 0x117422a8031007a 0x1c4c03f851f0c56 0x132021c39d0086 0x134a021c043002e)))) (q (q (q (w 0x1fc38a8043002e 0x48a021c0150056 0x544f4802b0dde 0xc401e8582809b) (w 0x113c22e84550b0a 0xe7428f8579009a 0x147c01e404d80fe 0x120a043c39d00fb)) (q (w 0x1241e4807b0892 0x10c04386a302d2 0x286286802b0dde 0x28405ac9010fe9) (w 0x113c1ce8043076e 0x1fc22e803108b2 0x2d61ce80b48143 0x2d402480870909))) (q (q (w 0xedc050831500f6 0xc41ce80010086 0x1aba050c07f08ba 0xc405086b5007a) (w 0x147c227845d08aa 0x286015807f073a 0x27142aa898712bd 0x15405082b70506)) (q (w 0xb5401586ef009a 0xad400a800100fe 0xb5402680550142 0x1bbc03f80a1114a) (w 0x16e2050c0150056 0x117c08780cf0442 0x279c03f851f023e 0x13402a80a10c32))))) (q (q (q (q (w 0xc2026c3b70086 0xe43a4845d010e 0x1bbc4b9807f073a 0x25cc170804d0056) (w 0x1bbc03f839d009a 0x2402026c0150056 0x1340098043076e 0x14ba026c0170087)) (q (w 0x5413e408780fe 0x5403f80cc8143 0x147c4048938816b 0x1fc45283b7073a) (w 0x104414840b9802a 0xc1c015839d0dca 0xc2066c04d0606 0xe7422e87f50146))) (q (q (w 0x134183801300fe 0x28c06680b88147 0x2e618c866c8147 0x19f435e89a10d9d) (w 0x257c28680b909ba 0x15542a186c907a2 0x4c26980b98792 0x1fc015804d060e)) (q (w 0x5c00a80a3073a 0x1ec22488f0819b 0x77433b86850d6a 0x2e40668513089e) (w 0xc1c00980a30792 0xae1ce802b009a 0x2532026c74f00f5 0x13b403d40a3802a)))) (w 0x3361e8807a8173 0x6bc47f07ad 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491030),(8,1121523315909451977),(9,131956496654414),(10,129),(11,183),(12,1116992771334193214),(13,129204361502862),(16,4169428079254035619857),(17,68009715179163952547569809),(19,68009752072652649521160337),(20,549505682576826430),(21,15101321425),(22,9187577560622870315190),(23,68010268698597348613554329),(24,11677450286),(25,614088989948030818806362538136),(26,72540161380871713776197661),(27,75264561580636859163803824),(28,67078129041470),(29,1085491220087111710),(30,1126032413766041775),(31,1491007),(32,8855491060922824974415),(33,1013432525732102288),(35,9039999100034848907451),(36,73450914551758589800177839),(38,1062978720179241074),(40,1121523315976560841),(43,2176963516271499124761),(44,75263934301253165546471581),(45,75263934305749616066535569),(47,639039),(48,123709890822174),(49,562982392370028573),(51,9150517408498885935224),(53,999912929817378960),(54,113259563843727),(55,113261375783055),(56,9224435015574619799756),(57,8188248174),(58,1400992),(59,8892384608998661677147),(60,1008892088638775327),(61,1982578),(62,1085496717779517615),(63,63),(65,74962366992199752665907375),(66,35667112104275346087927839),(67,355801964828901393),(71,132506252238926),(72,15704440942),(73,41377110008945446481850072791950270555),(75,1117021912754937976),(78,1013431976244936864),(79,68010194857576208979402897),(80,549504033309188158),(81,64878904459323),(85,1126033512673460370),(86,12483256350),(87,11745362062),(88,4243188036150737166358),(90,7919747102),(91,137451974123695),(92,16846250098),(94,1126033510593151158),(95,113262180548635),(97,4612217505311932145726),(101,1080992565912526906),(102,129208120270962),(106,6715299453201663328343),(107,15705333875),(108,123160269013145),(109,9150233644879191466009),(110,8486502192334641946826),(114,5050916749138959127952607618768987),(115,12483518599),(116,704545),(117,4612231017206433161243),(118,563014831990071358),(122,1058448728716075162),(123,1040455772025577647),(127,75264524660127115255603394),(128,73450914551757489147601034),(129,279240771163602966),(130,279240771163602958),(131,279240771163570190),(132,279240221072211982),(140,128656685785174),(141,309521886154502435021900972058),(142,85771571437601),(144,6863008480241096318998),(147,8892344067256636276896),(150,72846525437937515333279914),(151,8892344067256636088465),(154,8670762391612776767503),(155,55011880825167410387869727),(156,8670811985640677687342),(158,819685370898931738),(160,549504031027347503),(161,1008902533999239199),(162,5755933653377864917047),(163,122605747839009),(168,391843406298734606),(169,1008928922346332303),(170,1085491220020134095),(173,1035927978041524286),(178,7489941093911238008861),(179,7158178969948368552070),(180,129207784399023),(183,15772401778),(193,100066296062006),(196,123709823770769),(198,123160268873761),(199,1085491219751624864),(200,1058472919313989746),(201,6161707950666083065870),(202,549499633517707319),(204,119309226336310),(212,1085495068646301872),(219,1085494517279613073),(222,132506923434129),(227,1085491219483205826),(230,4612231017210325721117),(239,8191349778607792300230),(241,1126029664986939567),(242,11745337497),(248,131948845260890),(249,1116992773347287094),(256,123155772473377),(258,1121529914053157089),(259,16644980855),(260,549471593488007194),(264,16845856882),(266,72846451641950172546982058),(269,576525630872182843),(272,1126002721918525594),(275,72846488427326089379152024),(276,4722884457306039967806),(285,837769589873172507),(286,68010268698595699346112665),(292,16175169744),(294,4501419935184130924573),(295,837755294745616398),(301,9224493565668645888175),(305,3579078210304491118609),(307,8302034746649475563673),(309,128658296397914),(310,8486502187386772472008),(314,136905439715529),(317,8966176092743431454914),(319,8892272009660383592600),(320,1035930181091385402),(322,1117019165250486383),(323,516126),(325,8892344075502973329561),(326,309521584070648515997811302488),(330,113263389532298),(332,136355549880529),(333,9187491977934554128578),(335,102265050619931),(338,4888642615820053363488317370712239),(340,8633778867209890963487),(343,1013429226861772953),(344,563014832191135791),(345,15772180667),(350,86),(351,4243188036150669828125),(353,75264524642109966758838415),(357,7600878292668978028559),(364,9150679564477508780242),(365,4612194978517702271008),(366,128657893843040),(369,8966176093294126809288),(370,102816082436129),(371,4722915978654872363070),(373,3579078210303484485654),(374,1094507216374456525),(375,4464621029225822289967),(377,1035927981665935530),(383,2031768),(386,6862891436130552897568),(391,131957099716687),(392,4612167953620597465117),(393,1094504467595583690),(395,16175136976),(397,129205704024239),(398,14228807826),(401,1080966727188471920),(402,1085496716705530001),(406,1126033512673779925),(408,837755294745616406),(409,136354475475033),(414,594273482669042598636180127761),(415,531472590289027094),(417,16174547101),(422,4464630029828476837910),(423,72544183072838551557824591),(427,1040428282691068039),(428,72845455270019982232043636),(430,55011880532435083406344223),(431,3357699267022003896351),(433,2596440616365724281638125322887193),(435,8486515703133456908449),(438,132506923425937),(442,128655075237994),(444,1053965465556934752),(447,15034196169),(448,15034196124),(449,128658296504431),(452,1116976276444995614),(455,4243165518152532975647),(456,549708249222798813828840357975),(458,30238717501466),(459,9224407989027710296142),(466,5050914270538022510648064725336118),(467,576514084792041504),(468,72846082666528056580374688),(469,1117015865373171770),(472,9187564043225105154094),(474,15772115098),(476,1058472368484516015),(477,69521499773588983699030169),(485,74959156763271189135605788),(487,819708464737247286),(490,16242229475),(492,11745362077),(493,8892371093803075444872),(494,128656685785135),(496,563014832191529022),(498,2287535890473804767246),(499,8486511163792654278743),(500,1053955574717079606),(504,1117024664487215270),(507,15100928157),(510,102266796204086),(511,596754201993319784273983955086),(512,414381198463688735),(516,8006404891980710797337),(517,1121528813870252207),(522,8191349783555661750414),(523,4722897966455654572094),(524,9187564043226247192752),(525,3357699268669660700697),(527,136904701403248),(529,8302034753245873905809),(530,616566985646785912103169687709),(531,121509860958346),(532,8892389111500186714283),(534,8486078802836337418287),(535,128658297176175),(536,10201554968),(537,6862891404794270056479),(540,71032730835097308901007530),(543,409860003831472150),(546,69823804965941435765809331),(547,132505111470256),(559,247715023680618510),(561,974903),(563,6862837339606965542934),(564,4722875449006535335984),(566,1126032413766009002),(570,6715299424060645302286),(574,6457063067064403083292),(576,517946946456272922),(578,131956832059503),(582,9187573052623585460403),(584,47832447205407),(585,6457081085311338004614),(589,3210089279036695240729),(590,8929282580954498908330),(592,1094503917571096746),(593,8264979067331275907094),(594,1126029114626941098),(595,644048833722179606),(598,1121529363693240532),(600,1013430876330541209),(603,136355683680375),(607,8302030243050049241230),(611,85772108693537),(614,1080990366889271354),(616,1013423727357198481),(621,103365569912985),(624,1085493966584332463),(625,132506721837198),(626,1013431976714764445),(634,14899699826),(635,4612235521361185693788),(636,133053390217246),(647,85772108308513),(651,75264524615086170843922592),(654,1117024664016519257),(664,131957100691567),(670,8634112134683976319087),(671,265729972281516054),(672,1053965470590263392),(673,1917051),(674,37783396492999086157029405),(675,1013430876330262673),(677,10469466139),(678,4722884455656503885871),(679,1013431425616593053),(682,1982587),(683,1080944184179867760),(685,3800470679781707800623),(686,68010268680583500262817949),(687,75566792792319196463841419),(690,1053922586415644778),(692,657604719695413264),(696,71637488888306755050234054),(744,133606769811486),(758,1058449279075877039),(762,4722929497701433720879),(764,126457662529583),(768,62679277158430),(769,1094477526070542490),(774,1035941176476033082),(779,1080966172666748955),(800,6715177846115918069792),(804,1008886590141939808),(816,128658296397854),(817,136905372737737),(824,517961789863288863),(864,121510599205058),(866,131956831797359),(868,16107135088),(869,8264979067335235330075),(870,1094503917638443206),(872,1035930175721955355),(876,122607224758425),(878,9187564043226314096814),(881,15704998011),(883,123155504037921),(884,409860003831472142),(886,136351656632407),(887,16644489335),(888,136354878374007),(890,8671005664617535496397),(892,1085484072456282306),(893,122059751022787),(894,8892344075503443116185),(895,1080987066072694873),(897,914299450343251994),(898,103914385932346),(899,8302034746649273958553),(903,1040445325121503367),(904,914297800740266010),(906,1523835),(910,8634085116382599127127),(911,391843406298734618),(914,1013426478418354370),(915,1121528814138876080),(917,12214788126),(918,819735405792378934),(919,265729972281491478),(920,12617900192),(921,12214829175),(923,1117015865104736310),(925,684600475647664158),(926,4722911471757045719072),(927,563016481593065532),(928,12550668433),(931,1013429225385042039),(932,131955220668446),(934,1117015865104982112),(936,16779059407),(943,4722915986902954262575),(944,1126034063570518228),(947,1121529363693281496),(949,126457260597382),(950,68009899709672679297040544),(951,131956831969391),(955,131957099716638),(958,126457662529566),(960,128656685785118),(961,516151),(962,4722929497701635285051),(963,3357573164031870754841),(964,1085481871218172070),(965,128658296397871),(967,126457662529622),(971,1117025214578606256),(972,128656685785178),(975,1053925883809448025),(976,83572548124705),(977,131957100232815),(979,1053965469784858720),(980,15033663581),(985,4612217503663067455550),(986,4722911482202070376473),(987,265742616665235481),(988,576527830432464955),(989,1818747),(990,65289410557456870878118033),(995,136347294523422),(998,126457662529626),(1000,806209208646557718),(1003,16174940320),(1005,1126029114626760843),(1008,122609439457433),(1010,531454995955179545),(1011,12685009038),(1012,75566829861463123251609746),(1017,132502896590990),(1018,131957100494959),(1022,4722915988552020713534),(1023,8855274888140710928435),(1024,954879133305340103),(1025,132506654998729),(1027,136905372786896),(1029,1085491219147604166),(1031,9187491980683265982621),(1034,137451504222362),(1037,83566574952471),(1038,563016481593212990),(1039,1126033512673812693),(1041,3357699267020460384281),(1042,137454725906634),(1043,3210012709596625584153),(1044,1094498968359362743),(1045,1053965468308422745),(1047,4501523518525920698394),(1048,4243165518152532975642),(1050,3578947591070816616470),(1051,517964540790104090),(1052,1121528813870252208),(1054,6715020214627643678746),(1059,8523413684433464967302),(1060,1035951069798907937),(1062,129208119345182),(1063,137455598461123),(1064,8264573740617845440534),(1065,355810211233259542),(1066,2914864804417272725521),(1067,1035951071812313184),(1071,1121528813870399654),(1072,396364600662482975),(1074,977328953398583327),(1075,8006404891980710993951),(1076,8302030243599805333661),(1081,557140121215843507535409840285),(1083,8634076139976448901318),(1085,562999985160208413),(1086,8928800659505318387774),(1087,1126033512673747122),(1088,8855364976076982403103),(1089,4501442453732627988506),(1090,562999986703556637),(1091,1044962122311057582),(1094,1121528813467599049),(1096,569495944123697040004559126544),(1097,1008909682369298465),(1098,1044962122311254216),(1099,1089941485950525502),(1100,1126029114627170474),(1101,15033147422),(1102,133604488110110),(1103,75264598474127207283736750),(1104,83571206004825),(1109,6936818044912077586578),(1113,563003285842886688),(1114,517964540790063178),(1119,5608341672645448056863),(1122,9224493566767822184658),(1126,136905372786877),(1127,1089941486487584830),(1128,1126032413766205610),(1130,9187564043226314293448),(1133,132506722099345),(1134,1117021364273741935),(1135,9187573055923462799573),(1138,12214788186),(1143,12550799520),(1147,7600896253739697168406),(1148,126456051982423),(1149,15772401851),(1152,16174768288),(1153,698105774689484831),(1156,4464503913093844484121),(1157,16175079581),(1159,1286289),(1163,131948845293658),(1164,1126036262593773746),(1167,9187568552323835470040),(1170,9224462011331243327658),(1172,1126002722925133966),(1175,644062579161038879),(1176,12215058455),(1179,1008908581582118970),(1181,8670987641421523443850),(1184,1089950282781990928),(1189,14832705692),(1191,103365838373009),(1196,102816082436238),(1199,15436046438),(1203,1013431976446263453),(1206,1126032413766205615),(1207,927841582420713487),(1209,1007646),(1211,132506655137993),(1212,1121528814205984944),(1218,131948845154351),(1219,133606435250378),(1220,517963990832963606),(1221,74962256293718161576345774),(1222,132506923163790),(1224,4722929486155488034848),(1225,4722803382617142657056),(1226,8302034738949739716753),(1231,1116994972370542650),(1232,1035941172315086919),(1244,1121528813869990059),(1253,1013428677307007121),(1254,68010268680575800996765841),(1257,131955220668463),(1260,1080949679992332315),(1262,113257147129886),(1263,67703388065126992882958367),(1264,1121528814003601498),(1265,1007675),(1267,100061598179351),(1268,9664684048),(1271,4612231007314721300512),(1273,1094506666081501295),(1274,62266394716852283456610330),(1278,8929228537758970462378),(1280,15436529783),(1285,128649974784093),(1286,3579078225698190778397),(1288,126456051982451),(1289,6862891410292029530143),(1290,15704481907),(1291,128655343706142),(1293,103365905424529),(1296,132503768899729),(1310,837753100084912186),(1312,16175136928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a07cc47f03b5 0x54264411f802a 0x4ee00a83a68247 0x12aa0a4c47f09e5) (w 0x12a403d415988fe 0x5b60e9807a82d7 0x12b20b9c47f07a9 0x20a403d417788fe)) (q (w 0x5f616c807a82f3 0x1ea0c3c8df00f5 0x5420b419f8d9a 0x69e00a87b4834b) (w 0x1ea0e1c0150f71 0x21fc03d41c5903e 0x73e23f891e8397 0x9d20e8c31300f5))) (q (q (w 0x1d8403d41d388fe 0x766196807a83ab 0x1ea0edc0151325 0x261c03d402d805a) (w 0x79e23f855e83bb 0x25020fac47f0ecd 0x246403d41f788fe 0x80e171807a83f7)) (q (w 0x1ea105c84f00f5 0x2ac03d42138fd2 0x85e44f807a8157 0x1ea10dc0150435) (w 0x542a6422b8942 0x8be44e807a845b 0x1ea118c5d100f5 0x11fc103423393e6)))) (q (q (q (w 0x8d600a8362840f 0x1ff211bc47f13f9 0x11fc27c423f802a 0x92e23f84b6848f) (w 0x1e1205ec0bd00f5 0x123403d425d802a 0x8a600a822884bf 0x2492130c60300f5)) (q (w 0x12403d427188fe 0x9d600a82e68093 0x17d213ec01508d1 0x5439e4289802a) (w 0x11fc00a887c8523 0xa7600a8890852f 0x1ea150c47f0aa9 0x231403d4205840a))) (q (q (w 0x406080807a854f 0x225a156c01506b1 0x10b215ac01508fe 0x544c842b7802a) (w 0x9ee13d807a8573 0x1272166c0150ebd 0xbb403d42d788fe 0x5423f88ce85b3)) (q (w 0x20e041807a802b 0xda023c04700f5 0x10c1e3403788fe 0x121401c40438782) (w 0xb7e25e803880f7 0xb863fa8403085d 0x18d2171c8b30b55 0x26e2173c62b08aa))))) (q (q (q (q (w 0xc20cbc85f032e 0xc2174c51908ae 0xdcc14842ed80fe 0xbee48b86828523) (w 0xc0e30f844b0c41 0xc262df81110bc1 0x1862189c7a30071 0x401f81990452)) (q (w 0xc663a38038807f 0xc7e30d81170b99 0x186412e87410c21 0xbf41e381990e8e) (w 0x43408785930ae6 0x16c4313810b0b9a 0xc86076862685fb 0xbf430d81110b99))) (q (q (w 0x3b430c42fd8b62 0x1bbc0cc86270306 0x27c0158422864f 0x43c2c9861b0ae6) (w 0xbf42e6810d0222 0x27e1c085b10c26 0x30c17ec1fd0ddd 0xc1c30a86210c32)) (q (w 0x189c085818305ee 0x4342c9810f0ae6 0xca617e825c8187 0x113c30f81bd0c41) (w 0x1d04308832908aa 0x186431389cb0c2a 0x164c08785730186 0x16c4085809f021a)))) (q (q (q (w 0x66418c40c38b9a 0x164c30c84dd0186 0x27c2d885cd021a 0x27e08581830c4e) (w 0x6e450d40c3921e 0x45c11e861a837b 0x89407e804b0b9a 0x15cc04f810b0c26)) (q (w 0x10f413e404b8186 0x187c40e819e81fb 0x6ac17780fd0c3a 0x7f431281e50be6) (w 0xc2c227827704de 0x189c08581830c42 0xb540618573013e 0xd0c30a804b0546))) (q (q (w 0xc7a07ec09f0216 0xc320cfc10b031e 0x1b040cf82a306fe 0x3f443485730c26) (w 0x12c061809f0c26 0xc7c1be826681fb 0x27c309804b01fa 0x1c42025c0c30ae6)) (q (w 0x1bc308804501be 0x18640f288ab09ba 0x3cc07880ef09b6 0x189c085804306de) (w 0x45c30d804b0132 0x30c2b9809f0b9a 0x7a022c04b018a 0x17cc03781ab0326)))))) (q (q (q (q (q (w 0x9bc13c80c103ca 0x60c02183c50a9e 0x188422782cb0216 0x173408b861b0516) (w 0x30c2b986150c26 0x12c04c80450e5a 0x7e02580c5013e 0x184c392810b0785)) (q (w 0x7c04f804b0136 0x114383854e808b 0x26c08586130e4a 0xc7c00f809f0096) (w 0x1f8200fc0c30ae6 0x7c04f810b07b2 0x11608583d8803f 0x117400c404b813e))) (q (q (w 0x60c02585f303fa 0x137400f86150216 0xc9a00fc6270c32 0x44c2e6406f80b6) (w 0x7c2c980c30ae6 0x26e0db854e803f 0xf62013c613004d 0x126c2c9409f8252)) (q (w 0x27c2f98001004e 0x7c2e6839d0c2a 0x2732013c1b90056 0x4a4037409f8252) (w 0x9e3098027013e 0x1864155805f0641 0x6641ce84e480bf 0x153c178896680df)))) (q (q (q (w 0xe74309819900de 0x1bc377805e80df 0x15602a85cc80bf 0x11d4037c12b0305) (w 0x15cc02a801f0b9a 0x15602f8615004e 0x52060c8730085 0x18740378621089a)) (q (w 0x116401c40c39422 0x4ac0c78615018b 0x187450880c30542 0x52061c03f00de) (w 0x4402f40ef80de 0x30c01f86130aba 0x12ec0004011873a 0x24c442a40c381de))) (q (q (w 0x7c309828b01df 0x1884013857300de 0x17340618615089e 0x188430f85f300fa) (w 0x1854227845508ba 0xbd4008407d8186 0x23ec11d401180fa 0x30409289310206)) (q (w 0x173400f8613004e 0x1f41ce803f00de 0x4606180110606 0x4ac407829b0181) (w 0x9c309807d873a 0xb2c37486188187 0x18442e6801f0186 0xb2a061c05f004e))))) (q (q (q (q (w 0x173400f86e9004e 0x30e30c80c30c22 0x10c0cc87470641 0x3c630c802700de) (w 0x221a079c1a50c3d 0x18742028049019a 0x137437780f3018a 0x223430a86190c4e)) (q (w 0x1bc145818f038e 0xd6c1bd80110186 0x31630980f10a9e 0x17c37780a10c29) (w 0x1374062862103fa 0x28630c806f0c4e 0x152062c2cb08e9 0x5a444340f18142))) (q (q (w 0x184c02c80c481e7 0x31603785cd003e 0xd4c49888550749 0x7c07880c50086) (w 0x9c2b9806f0b9a 0xb2c08340c58142 0x7c3098517073a 0x198c2a740f18b9a)) (q (w 0x9c037893101e2 0x15406280a10c26 0x8443a840558142 0x1852050c0c30022) (w 0x15409280a101de 0x173400f80270ae6 0x1c5401c402780de 0x18c450685ce80ab)))) (q (q (q (w 0x78400085b30c5e 0x2861fc812280df 0x15a2061c0b10d01 0xb7a062c649022e) (w 0x143c2ed40ef8f06 0x3f6320862681e3 0x69a091c44f0c6d 0x113c3104129893e)) (q (w 0x64e45986b68307 0x113c3cc803d0d09 0x35c1f7419f8a3e 0x94c2038176834b) (w 0x23741d887f482ef 0xe20d5c51907ba 0xde434741b788a6 0x71e2a180388373))) (q (q (w 0x8f6342844d0d01 0x9be2e781150b29 0x213bc53d0071 0xbac3084279832a) (w 0x173400f861b0c32 0xa6e0dd844684fb 0xa8e3418a0b03b5 0x18c2165c0770cfd)) (q (w 0x8e42dd821f0f6e 0x7f42cf81ad07b2 0xb7e2ed80170c36 0x112c30d8783038d) (w 0x5c3a686910d26 0x46c01c41c785be 0x346068867f0f52 0x1d340ff81e50b76))))))) (q (q (q (q (q (q (w 0x5c30d87830d22 0x1a6431882190bb6 0x6d411c89010a82 0x25e4179411b838e) (w 0x8e40bf81710236 0x46e00b81c7036a 0x5fe3478857036d 0x5fc4dc84a70fe5)) (q (w 0x1a440fe859f014a 0x176c00b861b0f06 0xb740da811b0216 0x16ec10e80d08237) (w 0xb2c31881ff03ca 0x1e0c348869905ba 0x46c3a685db0c36 0x1e0c1f040d1802e))) (q (q (w 0x1a4434980170c36 0x186c23180d10d32 0x1e0c13c40d1802e 0x116c300411b8c36) (w 0x5fe143803105d2 0x17b20dbc1b50e4d 0x5ac12b41c7843e 0x78e22181e282d7)) (q (w 0x209210ec04703ad 0x8740ea8255052a 0x2e43a885210156 0x140c8814d019a) (w 0x97c04140038006 0x2e406682130156 0x140048100800b 0x211c0b7839d0092)))) (q (q (q (w 0xe00b8003019a 0x33405c88990889 0x140798212800b 0xa5400480ab063a) (w 0x8ac12b826504e6 0x90405c80cd1132 0x5c12f40058006 0x2e400281cb054e)) (q (w 0xa4c1014049819a 0xfc4208801d001e 0x234200ec241019a 0x8ac00e80b9019a) (w 0x12400282530006 0x12940d0898a803b 0x5b414a82c702aa 0x9ec115801d0012))) (q (q (w 0x94c00182411132 0x2e400281c50396 0x95a002c049019a 0x761208265051e) (w 0x2e40ea84cf0405 0x20040be4049819a 0x7403882510092 0x74400180cd0172)) (q (w 0xe7415d83be803b 0x9540ec81c500e2 0x33405c81d1003a 0x10ac0ee40038006) (w 0x35a001c0050006 0xbca002c21109e2 0x760da823902e2 0x1832024c017036e))))) (q (q (q (q (w 0x16842de87b7038e 0xaac22c877d0c3a 0x1c60da81b7002e 0x4b2041c1b5038d) (w 0xbd4113847b0852 0x15c2da40f3873a 0x1df431585990c2a 0x6d4038808301e6)) (q (w 0x4c40858017036e 0x79445f40578256 0x72439780df0a96 0x58421c40718a26) (w 0x1fc0ad4083819a 0x27a401086c881e7 0x8d434c402192be 0xe2080c4dd0862))) (q (q (w 0x186a096c07f099a 0x426187331166 0x9644308000829b 0x5b63e881fa82b7) (w 0x142c28681010bd1 0x19f434580bb0742 0xb4023869902e3 0xa8428584d702da)) (q (w 0x2a40f085430e2a 0x6bc44040478cfa 0xcfc1b283b90362 0x7842a1850b0d16) (w 0x183a0b6c9a10152 0x17a4335816d0ab6 0xf240b88699073a 0x334354867d008e)))) (q (q (q (w 0x11e02382a10a86 0x116c35882170d51 0x150a0b6c18505d2 0x1fc13a41718006) (w 0x646217807282fb 0x1a12076c07f01d9 0x9ac22683b90362 0x5ec02641af8d02)) (q (w 0x19ca026c08302c2 0xb243f9408387ce 0x58428f803d03c6 0x24ec3ed81e682f7) (w 0x117421780310a3e 0xc603f81730556 0x1c7c02780cf1251 0x1fc0f541c582a2))) (q (q (w 0x88c0b182d6838f 0x74622d80728397 0x1ea0eac07f052d 0x1fc189407b80fe) (w 0xc3c22e813883b3 0x14c4039413980fe 0x1e8c00186c483c7 0x7ae1ad854e83cf)) (q (w 0x7ee31081950ced 0x19da101c6c900e5 0x1fd2101c2030986 0x622108c4850006) (w 0x161404f82f7082a 0x1a142d287870226 0x13d431b8211001a 0x12fa0c4c5e30406)))))) (q (q (q (q (q (w 0x8c01780c10d82 0x8440f0800d0312 0xba0c4c20303ce 0x206c1f2402f83d6) (w 0x1614060802f0b4a 0x79c0c4804f00ca 0x340f082030422 0x19da0c4c07f0bc6)) (q (w 0x5c31041e1904e 0x21a41e041898312 0x178a017c02f078a 0x185c2d2807f03c2) (w 0x624092810b0bc6 0x1fc0ca418989ea 0xe7410881fa832b 0x5c03f81890d92))) (q (q (w 0xbe092802e8313 0x153a0f0c07f0569 0x178a0f5c3c70f7a 0xc5400b862110ca) (w 0x18da0fdc6850312 0x22c1c780390272 0xf1c0f5836f011a 0x4c015867703f6)) (q (w 0x12f415085e30d0a 0x2640c480170c42 0x265403f800d024a 0x7ec33b408b801a) (w 0x199400980c0811b 0x22c046800d002e 0x13c41104099824a 0x62407080990082)))) (q (q (q (w 0xdbc4184099824a 0x185c31b86850312 0x5c02185e30132 0x19dc046808b024a) (w 0x1ad402c833c8117 0x206c00686b70252 0x161408980170c42 0x19dc2f1808b0b4a)) (q (w 0x10a02cc07f0312 0x1a1433b80590812 0x178c04585a50312 0x13c40e24059802e) (w 0x1ad40bb8172811b 0x153c2138129104a 0xac02083c70d6e 0x272c04f86650a3e))) (q (q (w 0x624004800d03f6 0x22c2d280170c42 0x71a004c67700b2 0x10625e86370392) (w 0x1ada004c12b0011 0x178c2e08685006a 0x8c0f340358012 0x43c2c280390422)) (q (w 0x188426186c90e3e 0x3433b80170262 0x178c00489d90b82 0x19da011c07f006a) (w 0x178c2e086850836 0x8c03f80090b4a 0x45c0de85848013 0x28342e082250e3e))))) (q (q (q (q (w 0x188434280090d26 0x8e2f18677002e 0x8c2d281150e3d 0x2434985e30cee) (w 0x40a011c0170c42 0x1fc083403580fe 0x16603f81048073 0x7b2045c07f0211)) (q (w 0x1fc0f4409980fe 0x30603f81ee813f 0x1eca081c07f104d 0x1fc41a410580fe) (w 0x42603f8908820f 0x8d2092c07f0459 0x1fc11f413980fe 0xa603f802882ef))) (q (q (w 0xa220c4c07f0451 0x1fc14e41c580fe 0x4d603f8134838f 0xb320f3c07f06b9) (w 0x1fc1e541e980fe 0x5603f801483d7 0x9da0a0c07f0281 0x1fc00c41ed80fe)) (q (w 0x15603f80548033 0x11a080c07f0201 0x1fd4039404780fe 0x1e603c80f080ff) (w 0x145a060c4c30181 0x12d403940f1884a 0x67e0cf865c83df 0x1ca0f6c46303d9)))) (q (q (q (w 0x112c03941fb8f16 0x84e3bb80728407 0x8763bb80b30605 0x1ca110c44b0b7d) (w 0x1b8c03942239422 0x8ae37680728453 0x70a0e2c1c50bc1 0x1ca0e1c5cf142e)) (q (w 0x1164039422d8e92 0x8fe3be8072846b 0x1ca128c60d00e5 0x185c09e425387ba) (w 0x226c39f413d8c42 0x6dc10c85e90bce 0x1d243be87811442 0xe840d18065045e))) (q (q (w 0x89451041a38366 0x52c24942558e92 0x96612a80650176 0x198422683250bc5) (w 0x68c12a82591092 0x42c37380790366 0x68e08a80bb0742 0x20e43e382ad0bcd)) (q (w 0x178c42482f9037e 0x144c0bf86e70baa 0x116c228845d0176 0xe8408a81a305da) (w 0x45608583428177 0x5fe2c281170bc5 0x5fc228804505d9 0x794176417f822a)))))))) (q (q (q (q (q (q (q (w 0x5fe0bf811c8347 0x194212ac45b05d9 0x9662258455011e 0xbb212fc7ff0c41) (w 0x1d2422e803d807a 0x1a12132c5d50f02 0x1f9213ac65d089e 0x4fc04f42778392)) (q (w 0x7241048157033a 0x55e0858730813f 0x5140ceca130b9d 0x42c10c88ef044a) (w 0x3640d680170096 0x51605d80728097 0x52056c0ad00e5 0x12f40514209897a))) (q (q (w 0x9ee104801e84f3 0x7aa143c85700e5 0x36c2f34289839a 0x171c0f585c081b7) (w 0xdc43828a1a83d7 0x19400d42938c5e 0x97612e85d8852b 0x2c00680c50ba5)) (q (w 0xd0408f40c5800e 0xa5e2318072823f 0x1ca0e8c1d105d9 0xbb214ec693089a) (w 0x8940de42a780ca 0x6f40a285a2837b 0x51600b83750a86 0x150c0a2817f00e5)))) (q (q (q (w 0x516184801706ea 0xa8a03bc07705d9 0x7f435741bd828a 0xa8e33a81bd068e) (w 0x6d40cb82c30341 0xe8441581bc855b 0xac18b41bd8546 0x25dc44a42a38026)) (q (w 0xad61ce80d7085e 0x167a15dc8a10b3d 0x166c25d82bb020a 0x7e419941058b3a) (w 0x2dc174871c83f3 0x166c2cb851f0396 0x34c2c6843f147a 0x7e4498859f006a))) (q (q (w 0x51c082858f0b3a 0x6542c940d38b3e 0x416218859b002e 0x163a0e5c04d05d9) (w 0x5c2c9859b06be 0x6c417641f98b3a 0x1bfc10b80828577 0xba4228845b1056)) (q (w 0x165c28f80b705da 0x7e451e80170666 0x20e2cf80d3020a 0x20a069c0b705d9) (w 0xbb2041c59f028e 0x51c2cf410582ba 0x20c1a482bc828f 0xb260f080e883f3))))) (q (q (q (q (w 0x19fa0c6c18d00f1 0x19bc2ed86311046 0x1a62165c1f90106 0x5c30d84c301da) (w 0x3b60fc866f0cfe 0xb3600b8195003d 0x29c33f818d10a1 0x7e433780830bb6)) (q (w 0x5740b187a685af 0x9c610f827085bb 0x18c4076851f05ba 0xb5e00b81f905ae) (w 0x3440d6804d0771 0xb2e0c682ca85bf 0x984177c0cf0205 0x240c40a42618cde))) (q (q (w 0x147c16e82610c36 0x176c33780ed0106 0x63416b82cb03f2 0x5610380148107) (w 0x1672076c43f0d11 0x24c4076834b06be 0xaf41c4801703e6 0x25c17640ed933e)) (q (w 0xd2c46e866908ba 0x2343cf40978002 0x166422e845505da 0x41c480970b52) (w 0x54076801703e6 0xaf200ac083073a 0x18aa04bc2a103aa 0x201c30640ed9046)))) (q (q (q (w 0x113c08180df0c2e 0xe7401580ed03ab 0x1164403868081db 0xac07682750cba) (w 0x147c13240ed873a 0xad20fcc39d03e7 0xbb4191817b05c2 0x5ee1ce844f08ba)) (q (w 0xa8c2018173072d 0x3b40bd82078026 0x20c1ce851f03f2 0x3b615e8097002a) (w 0x37c30b84030c19 0x40e227810302f7 0x116408189e104e9 0x40c05f89f48207))) (q (q (w 0x67c17640bf873a 0x2fc151845d03aa 0x2da05fc39d0056 0x117401882ed083e) (w 0x7cc05f851f089e 0x5404b82bd01da 0x147c1038083073a 0x20c1ce8015012e)) (q (w 0xbb420585a08063 0x113c22e84590b4a 0x5404b80310b32 0x56041839d0056) (w 0x26c17640318592 0x113c22e85c50d6a 0x195406d8669021a 0x26e1a58389050a)))))) (q (q (q (q (q (w 0x20c430681cf0c6d 0x4a05fc36f02f6 0x16e206dc461089e 0x2fa076c2751216) (w 0x5c03a80ed04e2 0x26c0fa81f3021a 0xf1c074839d0a3e 0xd0401580150216)) (q (w 0x1d6041803101b6 0x163c04dc36f071d 0x2fc480899e817f 0x166422c85a1039e) (w 0x36c03a85a50b3a 0x42c07483c70062 0xe740158341002a 0x5c11540158106))) (q (q (w 0xd2c34486bd09ba 0x6543084031857a 0x86c261812080eb 0x1d638a82bd00ea) (w 0x5c03a88e500e5 0x1d638a82bd014e 0x2fe00b872b00e5 0x1d0203ac71500ea)) (q (w 0x201c001834f0266 0xac26188f90c2a 0x3b600b82bd073a 0x11e26e80470c4d) (w 0x5c076810380e6 0x214c04682ec82f7 0x197447280730a86 0xe74053817b0c32)))) (q (q (q (w 0x2d2046c017057a 0x1d400b808d0e56 0xc600a80830062 0x10c42cd81ef0b51) (w 0x5c2c940758062 0x86c018859b0986 0x236018859d0b2a 0x1d404680ed00e5)) (q (w 0x5404180310862 0x237400182848063 0x464001878e80eb 0x17e401e842e811b) (w 0x147c1a58075100e 0xe7404682110056 0x168400185a2807b 0xf42cc845908aa))) (q (q (w 0x5600a8083073a 0x1e8401ec90f0b71 0x3a203ac0150062 0x1d2041c031059a) (w 0x7c261810d0206 0x5401880e9002e 0x5c00f84c3016a 0xc600a803101d2)) (q (w 0x5401884310105 0x62018c989002b 0x5a41764019802e 0x20e18d80b680eb) (w 0x5f2046c0d10f4d 0x185430e80a7808e 0x1ca05ac39d0c32 0xfa403941038f02))))) (q (q (q (q (w 0x167400a82e28233 0x166c00a80d482d3 0x18ba06ac0170b3a 0x25b40f840b18162) (w 0x18c20bdc26b0d02 0x1144176419f8162 0x73e0658637009a 0x146028828f02d5)) (q (w 0x1fd2061c0c30d1d 0x5ae1ce82e1056a 0x177c2ea80a70bb1 0x5c0a640a78002) (w 0x22cc09c85e8829b 0x5c000814d0273 0x774028802c829b 0x1cc2a180cd005b))) (q (q (w 0x7840a6864511ca 0xbfc00b8001073e 0x40408d4051802a 0x186c2ed84c30203) (w 0x5c00080510cfe 0x1c5417783b480a3 0x4e42ec80730a86 0x5c5008001002a)) (q (w 0x4042ed411b80a2 0x2804000811b0cfe 0x16c2028c051002e 0xdd401386150622) (w 0x1cac47284c30e66 0xc0b880730002 0x14404b8017073a 0x40600b80f3012f)))) (q (q (q (w 0x11c4af80850cb9 0x280405a80a70202 0x54028839d012e 0x2023c0170002) (w 0xc600b89310062 0x6ec16087270349 0x2c2028c403100e 0x261417680b700e2)) (q (w 0x191433f861900a2 0x5428f80310bb2 0x24c4023800105fe 0x53a018c39f002e) (w 0xcac19780fb01ce 0x6041fa84e3030e 0xb0416286f904fe 0x23340dd8a4108ee))) (q (q (w 0x2f417f8403100e 0x73a028c0170a3e 0x5c4988051087e 0x6f43484085873e) (w 0x96c1748217012f 0xacc01640b5802e 0x112c0c9402d819a 0xb43d182df037a)) (q (w 0xbfc00a851f016a 0x214118402d802e 0xe7c023802d00a2 0x26140e5402d8062) (w 0x2d4028408585f6 0xe7c018802d010a 0xb602382ff0a3e 0xda018c7f305d9))))))) (q (q (q (q (q (q (w 0xde40381bb03a6 0x116c176898902f5 0x400a851f0186 0x14600b893102e6) (w 0x1b14042c1ad0771 0x14402340b58a62 0x39423b4051805a 0xbcc1dc81750706)) (q (w 0x2f60dd8017035e 0x5b434788b30d01 0x5405e82ed08b6 0xbfc023802d002e) (w 0x5c05a405180a2 0xb6016804700a2 0x274c31080d30081 0xbfc28f841f006e))) (q (q (w 0x24c402380db073a 0x12201bc017005a 0x1062fc82ed00ae 0xbfc0b58037090a) (w 0xde016839d008e 0x10ba024c0030355 0xdc10880490082 0x11c016802b073a)) (q (w 0x634016c2ff098a 0x1764086803c806f 0x544c4802d0f42 0x4016801f0152) (w 0x5c0424015802e 0x1060b88072807b 0x7c26184c50092 0xac00b8001005a)))) (q (q (q (w 0xbfc01b8015073a 0x11e4f481c6802b 0x243c38a817d0b79 0x1f5c00980470e82) (w 0x54053810d0226 0x130c01b802b073a 0x4016810b003e 0x5a42cf4015802e)) (q (w 0xb600a8147002a 0x1ca01bc01501a9 0x5f42d080370092 0x166400b85930986) (w 0xb4015839d0862 0xbfc26280150b36 0xb6365867e802b 0xde0d881610429))) (q (q (w 0x14741a3844b0d5d 0x8744c482fa808f 0xd7c17d4047808e 0x1461e788828093) (w 0x18c4349844d0435 0x1ca02bc67f0d1e 0x114c30f40858372 0x1740a88026814f)) (q (w 0x202ec00103ce 0x2a600b861b057e 0x184405481e50b61 0xcc2054c017002a) (w 0x2a405980b583ca 0x2a600b8001002a 0xcc2041c51f0105 0x2a40f2801713ce))))) (q (q (q (q (w 0x2f600a80830153 0x6a061c1e50029 0x80200dc01502a6 0x6c066c01503ca) (w 0xac3eb401b817a 0x93a05ec0150262 0x4c06181ad026a 0x117a06ac01b017a)) (q (w 0x7c05981ad026a 0x4c041829f01aa 0x400d80c3017a 0x2a400a401b802e) (w 0x87c0ae82368107 0x20e00b80830153 0x55a054c0170151 0x5406880830096))) (q (q (w 0x1fa025c01b142a 0x2854025839d017a 0x5c00084bb0036 0xac36c87d68037) (w 0xae00a801b01b2 0x12ec01581410025 0x36417680170002 0x6e00a801b0542)) (q (w 0x1e5a015c05d0025 0x5c1dd817503fa 0x12e00a80d9036a 0x176310844d0c39) (w 0x20e00a80a901b1 0x7942e782bf0b59 0x5c00085db0bb2 0x20c00a80d90036)))) (q (q (q (w 0xa8405e822c8107 0x12ec00d8083073a 0x184200dc0170002 0x8842e0406f80de) (w 0x170401485c48107 0xa7434740298b7a 0x6c02683028153 0x13600d804c8187)) (q (w 0x1874312805d02ed 0x1adc22586b081ab 0x189c50685c681b7 0xaf41af873681cb) (w 0x20f415e80e51166 0x34414f8017057a 0x3640f2803700de 0xbea01bc017002a))) (q (q (w 0x1cc0618083141a 0x150c00b82bd0dda 0xe7c01b804d01a2 0x3640f2801501b2) (w 0x54c0574037802a 0x5406c810b019a 0x13401b804a809b 0xa450680d48097)) (q (w 0x279c083402989d6 0x13401b82bd0052 0x5c037829f0096 0x5c15e86ed00ae) (w 0x794025804d006e 0x16b2014c01501b2 0x17640f285e70522 0x5406c80290bb6)))))) (q (q (q (q (q (w 0x540fe804d057a 0x2dc0fe820a8053 0xde00d80150a3e 0xa6014801501b2) (w 0xbb2025c4df0469 0x5c17e404d8342 0x2f41084015802a 0x15e014839d0036)) (q (w 0x1c5400ac01500e6 0x6c07686ee80df 0x10205bc06f0052 0x2f401440418036) (w 0xdc176802b017b 0xae0378029002e 0x25cc00b80b700e5 0xe7400d802b045e))) (q (q (w 0x654074401b8052 0x130c02b80408057 0x6c00b801f01d2 0x8400a40418052) (w 0xdc17680e90e82 0x6c08580bd0026 0x4e03780410052 0x69c15e401582de)) (q (w 0x8605982bc8037 0x21da014c0df0729 0x1aa01bc01303be 0x10600986fb05f2) (w 0x22a02bc36f106d 0x5bc3fa406b809e 0x2de009852080df 0xbb205ec1830c29)))) (q (q (q (w 0x112c35a40c381ee 0x29c30e40cd8d5e 0x28605081a8814f 0xaf206ac459011d) (w 0x4c3dd40d993de 0x39e141826c81cb 0x15cc30a823b010d 0x18bc15c863c810f)) (q (w 0x3de140807281db 0x48207dc0d105d9 0x6f42a04101802e 0x1f4095805a820f) (w 0x5c1fe405b8026 0x7f449840198032 0x40400c801700fb 0x18aa00cc715052e))) (q (q (w 0x1cdc07e41018246 0x19c407ec3a1002e 0xa3431e410d857a 0x8ec18a80508237) (w 0x14615e80170c32 0x2cc08683ab0161 0x6428682bd00a2 0x5bc0de40518742)) (q (w 0x4c028801905d2 0xcc40f282fe80a3 0xaf407e80510166 0x185401088f680a3) (w 0x26c25840b188ba 0x194413b85a5057a 0x1a4c31086850c6e 0x11440288513002e))))) (q (q (q (q (w 0xaf207ec01905da 0x186411d815500ae 0x15e00b81990c36 0x4ac2be84bf0a8d) (w 0xe42dc804f00a6 0xd7c33f853f05ea 0x3f402b82ed0166 0x14e15e801900a2)) (q (w 0x1654145812f0609 0xaf4009863d0252 0x15c029863b0c62 0x14400c80fd0082) (w 0xc30f405385da 0x4ac01940578c36 0xce00982f50516 0x15c34180290c69))) (q (q (w 0x14400c82e900a6 0x8425140fd802e 0x14c02b80fd0006 0x14400c801705d2) (w 0x16c40e6862680a7 0x186c30c805f00af 0x17e00b86110c4a 0x17c07ec6710579)) (q (w 0xbc198410d80a2 0x4a431e41218026 0xaf405981210b2a 0x434314863b0c62) (w 0xc0a02fc05100be 0xaf2086c61b0006 0x14402f810d13be 0x122090c0170032)))) (q (q (q (w 0x43415e81210006 0x6402f801700a2 0x32c0018630821b 0x17c0288019021a) (w 0xfb42b8880a821b 0xbd40d4878908f2 0x4340da816f01a2 0x4c028805300be)) (q (w 0x2f4014827480a7 0x64029805f802e 0x2f602980190202 0x79434c81cd0b75) (w 0x117413b82ed0b3e 0x197c30d867f0d2e 0x14400c8513002e 0x4402b410d80a6))) (q (q (w 0x43400b86250c32 0xe4027898c8023 0xd7c47b879905da 0x2f402980190166) (w 0x1652008c2bd0022 0x184405981a7016a 0x18f415e849f002e 0x18ec315845d05da)) (q (w 0x4602980190022 0x15e009816f0119 0x1e64173802907d1 0x14c00880570006) (w 0x4600c801700a2 0xa617684510279 0x189c1b8882f0579 0x143430d86190476))))))))) (q (q (q (q (q (q (q (q (w 0x1c2028c0170032 0xa402882bd0166 0x28f2028c0170032 0xaf4059819f016a) (w 0x14431880170c22 0xa600c80170052 0x5c30c807d087d 0x16c29f85b880a3)) (q (w 0x2cc1af80170c8a 0x4401482bd00a2 0x184402d843280a3 0xa415e80510c52) (w 0x17c014c011002e 0x6401481010032 0x35c15686dc8053 0x24c42334051802e))) (q (q (w 0xbb446d801703fa 0xa42018051036e 0x5c05840538022 0x14840db814880bf) (w 0xa4029805f05da 0xa600980110032 0x5c18180490195 0x4c00c802902de)) (q (w 0x81404b4049857a 0x14e00b82e9042e 0x24c43f9892f04f9 0x6d40fe84191372) (w 0x6400b82bd00a6 0x14e00880490052 0x4c176816f07b9 0x814175805680bf)))) (q (q (q (w 0x7f417387991262 0x124029805f036e 0x5c00c80110052 0x66015801e8023) (w 0x28a014c0170022 0x9ec008402b8986 0x1c540144049802e 0x22c0c580c080a7)) (q (w 0x114412f86170166 0x4400f80e900a6 0x7a02bc2ed002e 0xae07480170056) (w 0x7c0e4849101d1 0x46c318405f802e 0x18ec31783ab0c6e 0x1c6008804900be))) (q (q (w 0x4403881fd0285 0x43c0f5407180ae 0x19143d0857d005e 0x219c074407d8026) (w 0x26c021408b803e 0x5c074810b0116 0x165401785b28087 0x18a42ba8113021e)) (q (w 0x10c03e408d8026 0x42c02b84d1011a 0x131a03ec01100e2 0x1f402280b183fa) (w 0x42c02b807109a2 0x130c04f40578022 0x1f600b801f01d2 0x9d4045809b0781))))) (q (q (q (q (w 0xac00b80e90216 0x4c008805700e2 0x43c1ec85b28057 0x4040f040718216) (w 0x4407480570056 0xba40a287a68057 0x17e02f801080af 0x18ba045c1fd0755)) (q (w 0x18ac17c82930722 0x6fc045804908ba 0x45c022857505da 0x17c318819d04de) (w 0x4c015801101d2 0x18c01785b88117 0x6fc4c4868b0f42 0x42c0c781270682))) (q (q (w 0x7c0e480e90166 0x27a031c013002e 0x6fc093409b836a 0x27e314810b011a) (w 0x1c41d483070ae9 0x18ac22e82ed036a 0x17c3148049013e 0x44085802b0116)) (q (w 0x514348402b8026 0x17e27481068093 0x75c05540298052 0x114405c86170046) (w 0x5c17682330f46 0x57c2ab40718056 0x1940d983570342 0x37c0bf844b0046)))) (q (q (q (w 0x5bc17d80d10092 0xac008805300e2 0x5bc01440238026 0x1bc014c0130056) (w 0x8e009802b0046 0xac008816f00ad 0x1f9a029c0130052 0x804088845508fa)) (q (w 0x8e41ec80d10092 0xa402981b502de 0xac008810b0046 0x243c0ce40238026) (w 0x4431881170aea 0xd044e540238046 0x7c26181d88053 0x5c371801101d2))) (q (q (w 0x5c37180188093 0x112c2c240198022 0x14e04182a9021e 0x14a037c05b05fd) (w 0x42c268801907ee 0x12601180490022 0xc02487f50031 0x1db200cc0230056)) (q (w 0x274401834102b6 0x7c08582f5031e 0xbb41298013002e 0x44074801f0986) (w 0x8c00b86e30032 0xa7c03587e68047 0x8c0da83d90472 0x5c00f80b30216)))))) (q (q (q (q (q (w 0x5bc00c801101d2 0x78c008c0130056 0x44500401980be 0x28a00cc0170032) (w 0x5bc00880171422 0x8f4011c0130032 0x172015c01101be 0x8c0158017072a)) (q (w 0x5c07940238022 0x1f2024c0110057 0x8f406f816f0366 0x64024817f0d8a) (w 0x2a400980230022 0x278c00b80111402 0x37c13582968033 0x8ea011c3950022))) (q (q (w 0x24c3134053802e 0x29c30c80730de2 0x6d400880170046 0xba414b40238032) (w 0x15ca029c05300e3 0xb3a03ec2ed04c6 0x13c4b782f90e06 0x189c03e86e90026)) (q (w 0xbb403880530c32 0x6400b80970046 0x8c008803c8047 0x1c622d86d080a7) (w 0x44231807305da 0x1f6010803500a6 0xbb430e845b0445 0x44029807d02de)))) (q (q (q (w 0x8e0098023002e 0x186c00881b9052d 0xb6011802c80a7 0x186c00888570135) (w 0xb400c8023002e 0x1a3c00b885703a2 0x212016c0110046 0x8c029407d90ae)) (q (w 0x4c016816f002e 0x4400b801c8047 0x15c039401d8216 0x445008019003a) (w 0x12200ec023002e 0x7401e82ed00e2 0x943b5402d8022 0x236c168808104e6))) (q (q (w 0x21242c081bf05f2 0x116c03580130216 0xbb4016802b0bf2 0x4408b801d007a) (w 0x7c07480b30032 0x1f200cc0170046 0x116c143401d802e 0x1a3c00e803d05da)) (q (w 0x1eec00880170032 0xa0409640198026 0x7600c80170022 0x64011c01101ed) (w 0x5c0114025802e 0x16540f2824e8047 0xbb400b8611014a 0x44319802508b6))))) (q (q (q (q (w 0x24dc09d402b8032 0xac02783ff05aa 0x1844052859503ca 0xbb430681b50c62) (w 0x44319802508b6 0x4c00c8017003a 0xffc16a80ec8057 0x6d40158039009e)) (q (w 0x9422d860d05da 0x18c400b80110c66 0x76009801d0032 0x740ce804503a1) (w 0x5c00882810c66 0x4c3dd80190c62 0x5c01086108033 0x13343dd8022803b))) (q (q (w 0x1ca010c0130022 0x3f4010402380ba 0x4400b8a110046 0x8638a801302de) (w 0x4c17a80170549 0x6431981d10047 0x4400b8a110042 0x99c00b8930804b)) (q (w 0x84155808f05ea 0x8ea015c0130032 0xd2016c01701fa 0x96012802d0056) (w 0xbd401284410491 0x1ba012c0210032 0xae155808f002e 0x7600c801d0662)))) (q (q (q (w 0x49c113817505e5 0x23c0088017036a 0xada016c0190556 0x5541e1836702ca) (w 0x100201ac01305ea 0xd41b7894b01ce 0xbb422d86810b7a 0x118c039802b005a)) (q (w 0x9416c8267003a 0xaac04782f50022 0xd600980210032 0x280410d802d04a9) (w 0xd430e80270c32 0x9416c8267003a 0x5c15582f5011e 0x4c01080190022))) (q (q (w 0x5c5088250803b 0x1f32010c01d0022 0xaf4039801106be 0x18540258626804b) (w 0x2844012402d8c3a 0x840168011002e 0x7400880171422 0x7638a801302de)) (q (w 0x18bc04680291311 0x10a010c0e90216 0x3bc362823d09a2 0x42c00c80110042) (w 0x7400f80e90166 0x44500807b002e 0x18c04f401f802e 0xbb200ec01d0032))))))) (q (q (q (q (q (q (w 0x7403985f9007a 0x5c0088a01003e 0x1dba00ec01302de 0x74325804901aa) (w 0x7607280190022 0x1e241ff819b05e5 0xbd40088017036a 0x8a200fc0130032)) (q (w 0xddc27b4021803a 0x5c5008020804b 0x8600e80110a62 0xa600e86e3052d) (w 0x4c09580f10065 0x4401384630322 0x6400b801d0dc6 0xb1c06e402d8042))) (q (q (w 0x63c1e18037097e 0x3ca019c01305ea 0x1b8c0088033085e 0x8400c8017003a) (w 0xa409b86108067 0x4400f82ed0f16 0xb40108017003a 0x7e00c80330266)) (q (w 0x7c2178029010d 0x5c019810b0266 0x6600e80190022 0x2c00681ed0c25) (w 0x743718019000e 0x2ba008c0170022 0x176200cc2ed00ca 0x1cea00ec01101b2)))) (q (q (q (w 0x179c15e81db03fa 0x442f485d9003a 0x7600885db1136 0x7e2d681cd0bb1) (w 0x285c010c66100e5 0x4c16840298022 0xce00983c0805b 0xb4a01ac0130785)) (q (w 0x4c27a40378026 0x10e00986f4807b 0x1bf2022c01311f5 0x4c04e40498026) (w 0x14e00983a88097 0x2b2009c013005d 0x178c2ef844d08c6 0xac1c2402f8022))) (q (q (w 0x12c01a8043055e 0xa2015c2f5031e 0x8c176402988c6 0x173c231825d08b6) (w 0x8fc00885e90bbe 0xa438a84630022 0xa600e802f0047 0x1d24009801b0b1d)) (q (w 0x1f1c2ec80ef0512 0x179c2f185cf0bd2 0x6e008884d048e 0xbb2017c06905d9) (w 0x6b417640438296 0x1760c287a28097 0x1b72031c95905d9 0x224c1764065830a))))) (q (q (q (q (w 0x1ae3c482ec80d3 0xbb2037c94f05d9 0x1c3c176407181ea 0x1f617282ec80f7) (w 0xbb2033c06705d9 0x1384176408182ce 0x2160cb82ec8107 0x15a043c1b705d9)) (q (w 0x6140204057830a 0x22e26882ec8083 0x1df40bf829505d9 0x1c5403985df08b6) (w 0x176c00e80e90986 0x454100408d8022 0x8200cc10b0032 0x442e7808d00be))) (q (q (w 0x8600e80e90986 0x16b42f480eb0901 0x1bc2c782190346 0x42c0ca817f0176) (w 0x1a202fc1c901d2 0x1a60fe8079044a 0x173c2ed805f0bce 0xa8400a801d0022)) (q (w 0x643c04015802a 0x3a40ca80110eee 0x5600a8543003a 0x6607484c30561) (w 0x11740bf836d0ba9 0x17a400c85e304f2 0x176c2e78015003a 0x660088021109a)))) (q (q (q (w 0x4400c80570385 0x5400e80e90986 0x5600880170b9a 0xa400a82090005) (w 0xc2a180be8007 0x130c02a40038022 0x52001c00301d2 0x21ec2f440198036)) (q (w 0x642ec805b0b5a 0x1d2422681c90bbe 0x173c2f182310eee 0xc00a8011002e) (w 0x6e085802a8033 0x69c03080490b1d 0x5c17a8001006a 0x7600c80150022))) (q (q (w 0xc0401d811f0065 0x175422e82bb00a6 0xc2898015003a 0x7a00ec0110032) (w 0x17a43e3801d0256 0x442f385cf002a 0x163c08485d6803b 0x49c0358131027e)) (q (w 0x1e0422b82f50576 0xc00a80110bc2 0x6c014401f8032 0x7c00e884d045e) (w 0xc00a80110bce 0x3fc4ee401b8032 0x1443c0401d810e 0x6c011801d040a)))))) (q (q (q (q (q (w 0xc00a80110032 0x442e680110ba6 0x4c2d14003802e 0x4e12c864c8023) (w 0x56001807d0239 0xa00cc4f10005 0x38c001401b82c6 0x7e1068002803b)) (q (w 0xa010c0e10005 0x4140014023841e 0xae10f80028053 0xa019c1790005) (w 0x24040014035807a 0xf602280028077 0xa022c0630005 0x34c001404980e2))) (q (q (w 0x14e03b800280a3 0xa02ac0750005 0x204001405780ce 0x186041800280bf) (w 0x78a001c0050005 0x6242ec400580aa 0x5cc508800480ab 0x242002c0350542)) (q (w 0x1840024063807a 0xa9c0224005802e 0x7e00f80b6808b 0x124030c24b0121) (w 0x3ec023807280cf 0x124000824b0a86 0xd3400881ea808f 0x112c18a80db110a)))) (q (q (q (w 0x3343bb821d05f6 0x24024800100ce 0xa641f94009808e 0x10c134802f005a) (w 0x1406b800900be 0x182004c0350092 0xd402480090fea 0x4601580228013)) (q (w 0x54418140098012 0xc0c10e80c08047 0x285412581c100e6 0x141f8813f0002) (w 0xd401e80d70012 0xb600c80508013 0x95a008c0290021 0xcd41ed86f90536))) (q (q (w 0x286c064838100da 0x7fc06381310346 0x13404a808902b2 0xec15d80f90056) (w 0x4401480050012 0x1ddc02a4009806a 0x7e00f80088023 0x1ec2b282030aad)) (q (w 0x8400e8a150496 0x189c2a286188057 0x4438f86210c3e 0x15c000802b03d6) (w 0x7c00480cf000a 0x74007402b807a 0xac03f400f8042 0x76125803d142a))))) (q (q (q (q (w 0x17643e380a100a5 0x134027824b00b2 0x7402b803d019e 0x7415d8009003e) (w 0x40a881028043 0x7c026804f0232 0x8401e8a150496 0x162a00ec01d0576)) (q (w 0x7dc1548585004a 0x3ec087808b0afa 0x3c0f580150022 0xf450a80e90216) (w 0x7c002807b00ae 0x285403f8009003a 0x42c01d802d0496 0x2da004c035003a))) (q (q (w 0x5c00440038006 0x3e16d861a8013 0x1ca008c3150499 0x13c10980010046) (w 0x425d82a1009a 0x56014803d0096 0x114034805b0161 0xf450a807f0012)) (q (w 0xd400a80e90976 0x74c16188d4802b 0x21440382bb0062 0x1401e803501ae) (w 0x1600b8009002a 0x2844002803d03f5 0x62c04c40098542 0x285401c84bd01de)))) (q (q (q (w 0x1401e80010166 0x22d4141846c802b 0xf40e2401b8036 0x1425e80150bd2) (w 0x761258140802b 0xc442d88027001d 0x185431386210c32 0x72007c03d0c3e)) (q (w 0xf406b800f00ca 0x173400480050c2a 0x2600a862709b2 0x136400281e90c41) (w 0x5400084bb0c4e 0xdc418a801a801f 0x4313861b0c32 0xdbc00840198032))) (q (q (w 0x9c0aa85b10c32 0x431384d90032 0x49430f4011807e 0x24000800f0022) (w 0x5c00280150b9a 0x2601e805c8003 0x1400482c90001 0xd4000810b0076)) (q (w 0x2002c0070003 0x9040004007848a 0x2e00580008013 0x2006c00d0001) (w 0xcc309400f8486 0x1c00084c30976 0xaf403980078006 0x193422a801181ca)))))))) (q (q (q (w 0x56000863f007a 0x5e00a80410001 0x5c2ab845100c5 0x3400282bd000e) (w 0xdc00a40178016 0x2007c00f0012 0x13c00740198ba6 0x5400b82a68037)) (q (w 0x544309400f801e 0x190c008853d0186 0x400d8019018a 0x2c00180170012) (w 0x3c006803d000a 0xf400980008007 0x1c15e40018006 0xc00080628007))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h79 h86 h92 h95 h96 h107 h109 h119 h123 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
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
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1447,Z2673,Z4025⟩,⟨Z404,Z1850,Z2922,(R Z4127 u109 109)⟩,⟨(R Z746 u143 143),Z2054,(R u63 Z3232 63),(R Z746 u143 143)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2378 u109 109) u126 126),Z3912,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z158,(R u96 Z1529 96),(R Z2726 u181 181),Z4046⟩,⟨Z512,(R u98 Z1937 98),Z2971,Z4153⟩,⟨Z814,(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z814⟩,⟨(R (R Z1179 u95 95) u119 119),Z2435,Z3934,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1689 65) 98),Z2782,(R Z4081 u107 107)⟩,⟨(R u92 Z594 92),Z1989,(R u63 Z3036 63),(R u92 Z594 92)⟩,⟨Z922,Z2223,Z3633,Z922⟩,⟨Z1235,(R Z2484 u128 128),Z3957,Z1235⟩⟩,⟨⟨Z330,Z1764,Z2859,Z4108⟩,⟨Z650,Z2025,(R u63 Z3135 63),Z650⟩,⟨(R u86 Z1053 86),(R Z2273 u107 107),Z3820,(R u86 Z1053 86)⟩,⟨Z1341,(R Z2615 u179 179),(R Z3976 u79 79),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1473 u157 157),Z2690,Z4030⟩,⟨(R u65 Z440 65),Z1866,(R Z2938 u185 185),(R Z4131 u109 109)⟩,⟨(R Z750 u143 143),Z2059,(R u63 Z3236 63),(R Z750 u143 143)⟩,⟨Z1142,(R u63 Z2385 63),Z3916,Z1142⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u63 Z1568 63),Z2735,Z4052⟩,⟨Z522,(R u98 Z1948 98),Z2994,(R Z4157 u126 126)⟩,⟨Z818,(R u98 Z2152 98),(R u63 Z3269 63),Z818⟩,⟨Z1189,(R Z2460 u176 176),Z3938,Z1189⟩⟩,⟨⟨(R u86 Z287 86),(R u34 (R Z1729 u2 2) 34),(R (R Z2800 u114 114) u126 126),Z4086⟩,⟨(R u92 Z610 92),Z1999,(R (R Z3093 u28 28) u188 188),(R u92 Z610 92)⟩,⟨Z961,Z2230,Z3661,Z961⟩,⟨Z1248,Z2488,(R Z3961 u79 79),Z1248⟩⟩,⟨⟨Z345,Z1791,(R Z2883 u184 184),Z4112⟩,⟨Z671,Z2034,(R u63 Z3139 63),Z671⟩,⟨Z1064,(R Z2299 u173 173),Z3868,Z1064⟩,⟨(R (R Z1363 u28 28) u155 155),Z2623,(R (R Z3980 u79 79) u126 126),(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1495 u95 95),(R (R Z2699 u84 84) u114 114),Z4034⟩,⟨(R u65 Z449 65),Z1888,Z2958,Z4136⟩,⟨Z781,Z2065,(R u63 Z3240 63),Z781⟩,⟨(R Z1153 u151 151),(R u63 Z2394 63),Z3922,(R Z1153 u151 151)⟩⟩,⟨⟨(R u1 Z207 1),(R u63 Z1573 63),(R Z2747 u119 119),Z4056⟩,⟨Z530,(R Z1979 u167 167),(R u63 Z3019 63),(R Z4161 u126 126)⟩,⟨(R u96 Z822 96),(R u98 Z2160 98),Z3318,(R u96 Z822 96)⟩,⟨(R u86 Z1212 86),Z2465,Z3944,(R u86 Z1212 86)⟩⟩,⟨⟨Z305,(R u98 Z1735 98),(R u63 Z2815 63),Z4096⟩,⟨Z621,(R Z2009 u119 119),(R u92 Z3113 92),Z621⟩,⟨(R (R Z966 u81 81) u84 84),Z2242,Z3690,(R (R Z966 u81 81) u84 84)⟩,⟨Z1274,Z2525,(R Z3967 u79 79),Z1274⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1827 98),Z2901,(R Z4116 u107 107)⟩,⟨Z715,Z2042,(R u127 Z3165 127),Z715⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2332,Z3900,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u92 Z1369 92),(R (R Z2642 u119 119) u123 123),(R Z4015 u126 126),(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1500,Z2716,(R Z4040 u109 109)⟩,⟨Z486,Z1905,(R Z2962 u123 123),(R Z4140 u126 126)⟩,⟨Z788,Z2088,(R u63 Z3245 63),Z788⟩,⟨Z1161,(R u63 Z2401 63),Z3928,Z1161⟩⟩,⟨⟨(R u65 Z231 65),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z2752 u119 119),Z4062⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1984 u167 167),(R u63 Z3029 63),Z4165⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2191 u171 171),Z3496,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2472,(R Z3951 u109 109),(R u96 (R u86 Z1222 86) 96)⟩⟩,⟨⟨Z314,Z1746,(R u63 Z2823 63),(R Z4102 u126 126)⟩,⟨Z631,Z2016,(R u63 Z3125 63),Z631⟩,⟨Z1038,Z2266,Z3773,Z1038⟩,⟨(R (R Z1283 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),(R (R Z3971 u79 79) u109 109),(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z395,(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),(R Z4121 u107 107)⟩,⟨Z721,Z2047,(R Z3199 u190 190),Z721⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2345,Z3906,(R u86 (R u82 Z1114 82) 86)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2647,Z4021,(R u96 (R u92 Z1427 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1469 u157 157),Z2678,Z4026⟩,⟨Z405,Z1852,(R Z2933 u185 185),(R Z4128 u109 109)⟩,⟨(R Z747 u143 143),Z2055,(R u63 Z3233 63),(R Z747 u143 143)⟩,⟨(R u86 Z1126 86),(R (R Z2379 u109 109) u126 126),Z3913,(R u86 Z1126 86)⟩⟩,⟨⟨Z159,(R u86 Z1534 86),Z2731,Z4047⟩,⟨Z516,(R u98 Z1942 98),Z2977,Z4154⟩,⟨(R u96 Z815 96),(R u98 Z2145 98),(R u63 Z3265 63),(R u96 Z815 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2456 u176 176),Z3935,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1692 65) 98),(R u86 Z2783 86),(R Z4082 u107 107)⟩,⟨(R u92 Z599 92),Z1991,(R u63 Z3037 63),(R u92 Z599 92)⟩,⟨Z934,Z2224,Z3635,Z934⟩,⟨Z1236,(R Z2485 u128 128),Z3958,Z1236⟩⟩,⟨⟨Z332,Z1766,Z2862,Z4109⟩,⟨Z652,Z2026,(R u63 Z3136 63),Z652⟩,⟨(R u86 Z1058 86),Z2286,Z3849,(R u86 Z1058 86)⟩,⟨Z1356,(R Z2616 u179 179),(R Z3977 u79 79),Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1480,(R Z2694 u114 114),Z4031⟩,⟨(R u65 Z443 65),Z1867,Z2947,(R (R Z4132 u109 109) u126 126)⟩,⟨Z777,Z2060,(R u63 Z3237 63),Z777⟩,⟨Z1148,(R u63 Z2388 63),(R Z3917 u126 126),Z1148⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u63 Z1569 63),Z2736,Z4053⟩,⟨Z524,Z1958,(R (R (R Z3013 u90 90) u114 114) u126 126),Z4158⟩,⟨(R u96 Z819 96),(R u98 Z2154 98),(R u63 Z3270 63),(R u96 Z819 96)⟩,⟨Z1192,(R Z2461 u176 176),(R Z3939 u126 126),Z1192⟩⟩,⟨⟨(R u86 Z293 86),(R u98 Z1730 98),(R u63 Z2808 63),Z4092⟩,⟨(R u92 Z611 92),(R Z2005 u119 119),(R (R Z3094 u28 28) u188 188),(R u92 Z611 92)⟩,⟨Z962,Z2233,Z3663,Z962⟩,⟨Z1251,Z2499,(R Z3963 u79 79),Z1251⟩⟩,⟨⟨(R Z347 u79 79),(R Z1794 u107 107),(R Z2884 u184 184),(R Z4113 u126 126)⟩,⟨Z674,Z2039,(R u63 Z3140 63),Z674⟩,⟨Z1065,(R Z2300 u173 173),Z3895,Z1065⟩,⟨(R (R Z1364 u28 28) u155 155),Z2624,Z3981,(R (R Z1364 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1496 u95 95),Z2700,Z4037⟩,⟨(R u65 Z450 65),Z1894,(R Z2959 u123 123),Z4137⟩,⟨Z782,Z2070,(R u63 Z3241 63),Z782⟩,⟨(R Z1154 u151 151),(R u63 Z2396 63),Z3923,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u92 Z1643 92) 96),(R Z2748 u119 119),Z4059⟩,⟨Z531,(R Z1981 u167 167),(R u63 Z3023 63),Z4162⟩,⟨(R u96 Z823 96),(R u98 Z2163 98),Z3327,(R u96 Z823 96)⟩,⟨(R u96 Z1216 96),Z2466,Z3945,(R u96 Z1216 96)⟩⟩,⟨⟨Z308,(R u98 Z1736 98),(R u63 Z2817 63),Z4098⟩,⟨Z622,(R Z2010 u119 119),(R u92 Z3117 92),Z622⟩,⟨(R (R Z967 u81 81) u84 84),Z2261,Z3706,(R (R Z967 u81 81) u84 84)⟩,⟨Z1277,(R (R Z2537 u81 81) u114 114),(R Z3968 u79 79),Z1277⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1828 98),Z2904,(R Z4118 u107 107)⟩,⟨Z716,Z2043,(R (R Z3175 u109 109) u126 126),Z716⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2333,Z3901,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u92 Z1375 92),(R Z2643 u119 119),Z4017,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1507,(R Z2721 u181 181),Z4041⟩,⟨Z498,(R u34 Z1906 34),(R Z2964 u123 123),Z4145⟩,⟨Z790,Z2100,(R u63 Z3246 63),Z790⟩,⟨Z1167,(R u63 Z2402 63),(R Z3929 u107 107),Z1167⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1666 1) 34),Z2753,Z4063⟩,⟨Z565,Z1985,(R u63 Z3030 63),(R Z4166 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2193 u171 171),Z3561,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2476,Z3952,(R u96 (R u86 Z1223 86) 96)⟩⟩,⟨⟨Z317,Z1751,(R u63 Z2824 63),(R Z4103 u107 107)⟩,⟨Z632,Z2019,(R u63 Z3126 63),Z632⟩,⟨Z1039,Z2267,Z3774,Z1039⟩,⟨(R (R Z1285 u81 81) u90 90),(R u34 (R u18 Z2560 18) 34),(R Z3972 u79 79),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z400,(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),(R Z4122 u107 107)⟩,⟨Z722,Z2051,(R Z3200 u190 190),Z722⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2368,(R Z3907 u107 107),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R u92 Z1430 92),Z2652,Z4022,(R u92 Z1430 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1470 u157 157),Z2679,Z4028⟩,⟨(R u1 Z426 1),Z1854,(R Z2934 u185 185),(R Z4129 u109 109)⟩,⟨(R Z748 u143 143),Z2056,(R u63 Z3234 63),(R Z748 u143 143)⟩,⟨Z1129,(R (R Z2380 u109 109) u126 126),Z3914,Z1129⟩⟩,⟨⟨Z172,(R u96 (R u86 Z1540 86) 96),Z2732,Z4048⟩,⟨Z518,(R u98 Z1943 98),Z2978,Z4155⟩,⟨Z816,(R u98 Z2148 98),(R u63 Z3266 63),Z816⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2458 u176 176),Z3936,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z244,(R u98 (R u65 Z1694 65) 98),(R u86 Z2789 86),(R Z4084 u109 109)⟩,⟨(R u92 Z607 92),Z1993,Z3071,(R u92 Z607 92)⟩,⟨Z935,Z2228,Z3639,Z935⟩,⟨Z1239,(R Z2486 u128 128),Z3959,Z1239⟩⟩,⟨⟨Z336,Z1778,(R Z2880 u184 184),Z4110⟩,⟨(R (R Z666 u79 79) u109 109),Z2028,(R u63 Z3137 63),(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 Z1059 86),Z2293,Z3854,(R u86 Z1059 86)⟩,⟨Z1357,(R Z2619 u179 179),(R Z3978 u79 79),Z1357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1493,(R (R Z2696 u84 84) u114 114),Z4032⟩,⟨(R u65 Z446 65),Z1875,Z2948,Z4133⟩,⟨Z778,Z2063,(R u63 Z3238 63),Z778⟩,⟨(R Z1150 u151 151),(R u63 Z2390 63),Z3918,(R Z1150 u151 151)⟩⟩,⟨⟨Z194,(R u63 Z1571 63),Z2743,(R Z4054 u107 107)⟩,⟨Z525,Z1961,(R (R (R Z3016 u90 90) u114 114) u126 126),Z4159⟩,⟨(R u96 Z820 96),(R u98 Z2157 98),(R u63 Z3272 63),(R u96 Z820 96)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2462,(R Z3940 u79 79),(R u96 (R u86 Z1210 86) 96)⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1731 98),(R u63 Z2811 63),Z4094⟩,⟨Z613,(R Z2007 u119 119),(R (R Z3096 u28 28) u188 188),Z613⟩,⟨Z963,Z2235,Z3665,Z963⟩,⟨Z1259,Z2511,(R Z3964 u79 79),Z1259⟩⟩,⟨⟨(R Z348 u79 79),(R Z1796 u107 107),Z2897,(R (R Z4114 u107 107) u109 109)⟩,⟨Z675,Z2040,(R u127 Z3161 127),Z675⟩,⟨Z1069,(R Z2302 u173 173),Z3896,Z1069⟩,⟨(R (R Z1366 u28 28) u155 155),Z2630,(R Z3995 u107 107),(R (R Z1366 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1497 u95 95),Z2703,Z4038⟩,⟨(R u65 Z452 65),(R Z1900 u109 109),(R Z2960 u123 123),Z4138⟩,⟨Z784,Z2076,(R u63 Z3243 63),Z784⟩,⟨(R Z1155 u151 151),(R u63 Z2398 63),Z3924,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R u92 Z1644 92) 96),(R Z2749 u119 119),Z4060⟩,⟨Z541,(R Z1982 u167 167),(R u63 Z3024 63),Z4163⟩,⟨(R Z825 u79 79),Z2166,Z3328,(R Z825 u79 79)⟩,⟨(R u96 Z1217 96),Z2468,Z3949,(R u96 Z1217 96)⟩⟩,⟨⟨Z309,(R u98 Z1739 98),(R u63 Z2820 63),Z4100⟩,⟨Z628,Z2011,(R (R Z3118 u123 123) u128 128),Z628⟩,⟨(R u18 Z974 18),Z2262,Z3756,(R u18 Z974 18)⟩,⟨Z1280,(R (R Z2538 u81 81) u114 114),(R Z3969 u79 79),Z1280⟩⟩,⟨⟨Z384,(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),(R Z4119 u107 107)⟩,⟨Z717,Z2045,Z3197,Z717⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2335,Z3902,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z4018,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1510,(R Z2722 u181 181),Z4044⟩,⟨(R (R Z506 u66 66) u90 90),(R u98 Z1932 98),Z2965,Z4149⟩,⟨Z792,(R (R Z2112 u107 107) u109 109),(R (R u63 Z3247 63) u191 191),Z792⟩,⟨(R (R Z1177 u95 95) u119 119),(R u127 Z2416 127),(R Z3930 u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1668 1) 34),Z2755,(R Z4064 u126 126)⟩,⟨(R (R Z588 u28 28) u140 140),Z1986,(R u63 Z3031 63),(R Z4167 u126 126)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z2195 u171 171),Z3613,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R u86 Z1224 86),Z2479,Z3955,(R u86 Z1224 86)⟩⟩,⟨⟨Z320,Z1754,(R u63 Z2826 63),(R Z4104 u109 109)⟩,⟨Z633,Z2020,(R u63 Z3127 63),Z633⟩,⟨(R u86 Z1051 86),Z2268,Z3799,(R u86 Z1051 86)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2561 18) 34),(R Z3973 u79 79),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z402,(R u98 Z1840 98),(R Z2911 u128 128),(R (R Z4123 u107 107) u126 126)⟩,⟨Z723,Z2052,(R Z3201 u190 190),Z723⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2370,(R Z3908 u109 109),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z2664,(R Z4023 u107 107),(R u96 (R u92 Z1439 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1471 u157 157),Z2681,Z4029⟩,⟨(R u65 Z437 65),Z1860,(R Z2935 u185 185),(R Z4130 u109 109)⟩,⟨(R Z749 u143 143),Z2057,(R u63 Z3235 63),(R Z749 u143 143)⟩,⟨Z1136,Z2382,Z3915,Z1136⟩⟩,⟨⟨Z185,(R u63 Z1566 63),Z2733,(R Z4049 u126 126)⟩,⟨Z519,(R u98 Z1944 98),Z2989,Z4156⟩,⟨(R u96 Z817 96),(R u98 Z2151 98),(R u63 Z3267 63),(R u96 Z817 96)⟩,⟨Z1182,(R Z2459 u176 176),Z3937,Z1182⟩⟩,⟨⟨(R u86 Z281 86),(R u98 (R u65 Z1695 65) 98),(R u86 Z2795 86),Z4085⟩,⟨(R u92 Z608 92),Z1997,(R Z3092 u188 188),(R u92 Z608 92)⟩,⟨Z960,Z2229,Z3641,Z960⟩,⟨Z1247,(R Z2487 u128 128),(R Z3960 u126 126),Z1247⟩⟩,⟨⟨Z342,Z1782,(R Z2881 u184 184),Z4111⟩,⟨(R (R Z670 u79 79) u109 109),Z2031,(R u63 Z3138 63),(R (R Z670 u79 79) u109 109)⟩,⟨Z1063,(R Z2297 u173 173),Z3866,Z1063⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z2620 u179 179),(R Z3979 u79 79),(R (R Z1362 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z1494 u95 95),(R (R Z2697 u84 84) u114 114),(R Z4033 u126 126)⟩,⟨(R u65 Z447 65),Z1881,Z2956,Z4135⟩,⟨Z779,Z2064,(R u63 Z3239 63),Z779⟩,⟨(R Z1151 u151 151),(R u63 Z2392 63),(R Z3919 u79 79),(R Z1151 u151 151)⟩⟩,⟨⟨(R u1 Z206 1),(R u63 Z1572 63),Z2744,(R Z4055 u109 109)⟩,⟨Z529,Z1968,(R (R (R Z3017 u90 90) u114 114) u126 126),Z4160⟩,⟨Z821,(R u98 Z2158 98),Z3317,Z821⟩,⟨(R u86 Z1211 86),Z2463,Z3943,(R u86 Z1211 86)⟩⟩,⟨⟨Z300,(R u98 Z1732 98),(R u63 Z2814 63),Z4095⟩,⟨Z618,(R Z2008 u119 119),(R u92 Z3112 92),Z618⟩,⟨(R (R Z964 u81 81) u84 84),Z2240,Z3670,(R (R Z964 u81 81) u84 84)⟩,⟨Z1273,Z2513,(R Z3965 u79 79),Z1273⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1826 98),Z2898,(R Z4115 u107 107)⟩,⟨Z704,Z2041,(R u127 Z3163 127),Z704⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2329,(R Z3897 u79 79),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R Z1367 u155 155),(R (R Z2641 u119 119) u123 123),Z4013,(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1499 u95 95),Z2710,(R Z4039 u107 107)⟩,⟨Z471,(R Z1903 u109 109),(R Z2961 u123 123),Z4139⟩,⟨Z786,Z2077,(R u63 Z3244 63),Z786⟩,⟨Z1156,(R u63 Z2399 63),Z3927,Z1156⟩⟩,⟨⟨(R u65 Z227 65),(R u96 (R u92 Z1649 92) 96),(R Z2750 u119 119),Z4061⟩,⟨(R Z559 u79 79),(R Z1983 u167 167),(R u63 Z3025 63),(R Z4164 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2180,Z3488,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1218,Z2470,(R Z3950 u107 107),Z1218⟩⟩,⟨⟨Z310,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z2821 63),(R Z4101 u126 126)⟩,⟨Z630,Z2013,Z3124,Z630⟩,⟨Z1023,Z2265,Z3769,Z1023⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2539 u81 81) u114 114),(R (R Z3970 u79 79) u107 107),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z388,(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),(R Z4120 u107 107)⟩,⟨Z718,Z2046,(R Z3198 u190 190),Z718⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2339,Z3905,(R u86 (R u82 Z1113 82) 86)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R Z2646 u119 119) u123 123),Z4020,(R u96 (R u92 Z1426 92) 96)⟩⟩⟩,⟨⟨⟨Z139,(R u96 (R u86 Z1528 86) 96),(R Z2724 u181 181),Z4045⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1936 98),Z2966,(R Z4151 u126 126)⟩,⟨Z795,Z2117,(R u127 Z3255 127),Z795⟩,⟨(R Z1178 u119 119),(R (R (R Z2430 u79 79) u107 107) u109 109),Z3931,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1669 1) 34),(R Z2776 u22 22),Z4080⟩,⟨(R (R Z590 u28 28) u140 140),Z1988,(R u63 Z3035 63),(R (R Z590 u28 28) u140 140)⟩,⟨Z917,(R Z2196 u171 171),Z3632,Z917⟩,⟨(R u96 Z1228 96),(R Z2482 u128 128),Z3956,(R u96 Z1228 96)⟩⟩,⟨⟨Z329,Z1763,Z2829,Z4105⟩,⟨Z634,Z2021,(R u63 Z3128 63),Z634⟩,⟨(R u86 Z1052 86),(R Z2270 u107 107),Z3813,(R u86 Z1052 86)⟩,⟨(R u18 Z1297 18),Z2594,(R Z3975 u79 79),(R u18 Z1297 18)⟩⟩,⟨⟨Z403,(R u98 Z1841 98),Z2912,(R Z4124 u109 109)⟩,⟨Z725,Z2053,(R Z3202 u190 190),Z725⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2376 u109 109) u126 126),Z3909,(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u92 (R (R Z1444 u84 84) u90 90) 92),Z2665,(R Z4024 u109 109),(R u92 (R (R Z1444 u84 84) u90 90) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
