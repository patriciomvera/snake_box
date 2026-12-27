import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7046897705) (lf 1646745) (lf 10604134430)) (node (lf 96216999387271) (lf 8855234388183685070992) (lf 68727060930605) (lf 12885639232)) (node (lf 12282159251) (lf 68723570860061) (lf 3178789) (lf 12282159251)) (node (lf 35736342749201) (lf 14832738507) (lf 3416479) (lf 35736342749201))) (node (node (lf 13355786375) (lf 7315234829) (lf 68725718605853) (lf 16107462768)) (node (lf 82209907429036952849072136) (lf 12685090997) (lf 64329148424243) (lf 933955)) (node (lf 12416393353) (lf 106115490054304) (lf 3522875) (lf 12416393353)) (node (lf 123705863954589) (lf 1712209) (lf 15369109520) (lf 123705863954589))) (node (node (lf 1812062219) (lf 97318524477583) (lf 123709823778976) (lf 131953073193006)) (node (lf 1812127763) (lf 101167352037526) (lf 1693419988130267192) (lf 16643981402)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 3162451) (lf 85837127663781805736280076)) (node (lf 8264866511433774596240) (lf 132505178579089) (lf 15369175064) (lf 8264866511433774596240))) (node (node (lf 112711552966797) (lf 106114751783085) (lf 13282196222757233557544) (lf 12214829110)) (node (lf 99516339658901) (lf 136902151184565) (lf 3547567) (lf 1015922)) (node (lf 1288046537603203086) (lf 12101532530700077023240) (lf 3285391) (lf 1288046537603203086)) (node (lf 1876137) (lf 7852433429) (lf 131951865233436) (lf 1876137)))) (node (node (node (lf 1597575) (lf 15637749927) (lf 16711852185) (lf 11678277678)) (node (lf 96217938911371) (lf 92487031301390908245950482) (lf 132507057627309) (lf 12885835840)) (node (lf 12282159239) (lf 103915929829532) (lf 3244331) (lf 12282159239)) (node (lf 35736342732825) (lf 14027432077) (lf 85771570872336) (lf 35736342732825))) (node (node (lf 13355901063) (lf 12685025453) (lf 123709890928797) (lf 16644333688)) (node (lf 97316510998665) (lf 9002857885867424759956) (lf 68727597867093) (lf 1597564)) (node (lf 50029859676187) (lf 581699) (lf 3473729) (lf 50029859676187)) (node (lf 106113677910161) (lf 62127843434513) (lf 9664692240) (lf 106113677910161))) (node (node (lf 10403045515) (lf 96218677297294) (lf 1908965) (lf 12214288438)) (node (lf 10403111059) (lf 35737953542169) (lf 1711436585663037500) (lf 15033319520)) (node (lf 121508719730829) (lf 1026937276964864194) (lf 3391835) (lf 121508719730829)) (node (lf 352291) (lf 132506252353681) (lf 10201563160) (lf 352291))) (node (node (lf 43431850270727) (lf 97318524493969) (lf 16712016041) (lf 13825065018)) (node (lf 17044108140563) (lf 9150449853405433594024) (lf 3522833) (lf 17044108140563)) (node (lf 87971601793174) (lf 1712329) (lf 3506545) (lf 87971601793174)) (node (lf 1026919682631073954) (lf 2007253) (lf 10940039198) (lf 1026919682631073954)))) (node (node (node (lf 1335443) (lf 15637881001) (lf 50033349713947) (lf 1335354)) (node (lf 113810124955783) (lf 1482805) (lf 1657386792259289136) (lf 13826023502)) (node (lf 10330428900450345598996) (lf 1441187618913386528) (lf 3457327) (lf 10330428900450345598996)) (node (lf 53330676293661) (lf 1504246261309063238) (lf 100065222246416) (lf 53330676293661))) (node (node (lf 40133852274697) (lf 15906349229) (lf 123160135041180) (lf 105564793733166)) (node (lf 7674566190327676371080) (lf 3825655831) (lf 134705476960436) (lf 131955220676686)) (node (lf 50029859659787) (lf 1663171) (lf 3178821) (lf 50029859659787)) (node (lf 106113677893785) (lf 132505178595533) (lf 95667712540696) (lf 106113677893785))) (node (node (lf 9887797121270329483274) (lf 35737416622121) (lf 15638225063) (lf 113261912113206)) (node (lf 14161240211) (lf 136901614297269) (lf 3187075) (lf 933989)) (node (lf 8117414155484147122316) (lf 13893181639) (lf 3408225) (lf 8117414155484147122316)) (node (lf 1466531) (lf 8855446076609772716176) (lf 100066027552796) (lf 1466531))) (node (node (lf 43432789794827) (lf 132503030849681) (lf 1941731) (lf 1876026)) (node (lf 10268893331) (lf 1414163272302936090) (lf 3391773) (lf 10268893331)) (node (lf 1318945) (lf 1646729) (lf 3252619) (lf 1318945)) (node (lf 12282306727) (lf 14094483606) (lf 105563719991326) (lf 12282306727)))) (node (node (node (lf 4764852231) (lf 11745468587) (lf 1558295504352788506) (lf 1597603)) (node (lf 7600770206283894702214) (lf 12416622771) (lf 132506722107568) (lf 15033983072)) (node (lf 12416393367) (lf 106115557105825) (lf 3326259) (lf 12416393367)) (node (lf 53330676293649) (lf 114363102478534) (lf 13087408144) (lf 53330676293649))) (node (node (lf 900812294652502150) (lf 26941189349391) (lf 193520556802080) (lf 11677679662)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 205616728391734) (lf 15033172058)) (node (lf 86871821664394) (lf 11953940565911115726914) (lf 3424585) (lf 86871821664394)) (node (lf 106113677861009) (lf 132506252353743) (lf 13087473688) (lf 106113677861009))) (node (node (lf 112709673787531) (lf 62125695688721) (lf 15570878630) (lf 15369420854)) (node (lf 46731190542357) (lf 101717107875993) (lf 3326211) (lf 16107061360)) (node (lf 17044242358287) (lf 1630343) (lf 3514795) (lf 17044242358287)) (node (lf 1417379) (lf 12470512450370236071954) (lf 13087506460) (lf 1417379))) (node (node (lf 87420906365067) (lf 106114751733905) (lf 1859755) (lf 1015866)) (node (lf 10268893319) (lf 35738222026797) (lf 3440927) (lf 10268893319)) (node (lf 53328528793629) (lf 927853687049044106) (lf 3187075) (lf 53328528793629)) (node (lf 12282290311) (lf 1843401) (lf 10603937822) (lf 12282290311))))) (node (node (node (node (lf 1138823) (lf 11879653543) (lf 2039961) (lf 136350046027806)) (node (lf 96217938927759) (lf 8855301943827363070096) (lf 16175177933) (lf 123158187999296)) (node (lf 100615985488007) (lf 68723839311901) (lf 3227941) (lf 100615985488007)) (node (lf 53328528793617) (lf 15906480331) (lf 3506557) (lf 53328528793617))) (node (node (lf 10134610055) (lf 11879686315) (lf 68725987057749) (lf 933923)) (node (lf 97316511015049) (lf 12416622741) (lf 7718199347) (lf 1597554)) (node (lf 6789122479188201341064) (lf 106115489988768) (lf 3350935) (lf 6789122479188201341064)) (node (lf 88521357598865) (lf 53331750412361) (lf 131951059927056) (lf 88521357598865))) (node (node (lf 2885902347) (lf 96768768688294) (lf 860261) (lf 11677876270)) (node (lf 5570453523) (lf 100617260679318) (lf 16712016057) (lf 1015898)) (node (lf 86322065875085) (lf 1745101) (lf 3293523) (lf 86322065875085)) (node (lf 8265006124671624741008) (lf 132506252353737) (lf 131951596797976) (lf 8265006124671624741008))) (node (node (lf 918828891648401546) (lf 97318524526737) (lf 16712081641) (lf 12885426234)) (node (lf 954862087250813074) (lf 106115288604825) (lf 3195149) (lf 16644014200)) (node (lf 88521357582479) (lf 1646791) (lf 3375473) (lf 88521357582479)) (node (lf 1482925) (lf 1745107) (lf 10469916700) (lf 1482925)))) (node (node (node (lf 1204363) (lf 12416589993) (lf 16711950537) (lf 12214255651)) (node (lf 113810124955787) (lf 100617462112403) (lf 1974385) (lf 136352327729216)) (node (lf 1253401) (lf 1581121) (lf 3309867) (lf 1253401)) (node (lf 53328528777241) (lf 14832738445) (lf 86871082516496) (lf 53328528777241))) (node (node (lf 13356032135) (lf 11879686285) (lf 123709890863261) (lf 1335420)) (node (lf 114910844559501) (lf 1499191) (lf 68727597867061) (lf 13825163342)) (node (lf 50029725442067) (lf 614467) (lf 3506497) (lf 50029725442067)) (node (lf 123705863954577) (lf 53331750363153) (lf 85772107743256) (lf 123705863954577))) (node (node (lf 11476787339) (lf 1450033) (lf 1941733) (lf 105565330604086)) (node (lf 12013723795) (lf 66524816023577) (lf 1711436585662906428) (lf 136354475212896)) (node (lf 6936696433977169445004) (lf 1630279) (lf 3490139) (lf 6936696433977169445004)) (node (lf 417827) (lf 8265082710607389065360) (lf 86871887822876) (lf 417827))) (node (node (lf 25840603766799) (lf 132503030849705) (lf 136905372803273) (lf 737338)) (node (lf 17044108140551) (lf 9150449853405299277976) (lf 3277077) (lf 17044108140551)) (node (lf 87971601793166) (lf 15638077641) (lf 3539313) (lf 87971601793166)) (node (lf 1368103) (lf 1745045) (lf 95668115193886) (lf 1368103)))) (node (node (node (lf 1597587) (lf 1400875) (lf 1558296054712647754) (lf 12886237248)) (node (lf 113811198697607) (lf 7852171315) (lf 132506990739664) (lf 737347)) (node (lf 10330428900450345598984) (lf 1441187618644951072) (lf 3506479) (lf 10330428900450345598984)) (node (lf 35736342700049) (lf 1504246261309063182) (lf 9664151568) (lf 35736342700049))) (node (node (lf 84122371432583) (lf 15906218125) (lf 121510263619740) (lf 11677491246)) (node (lf 7674638247921714299016) (lf 3691405335) (lf 991347) (lf 13825359950)) (node (lf 50031738740763) (lf 1728707) (lf 3227973) (lf 50031738740763)) (node (lf 106113677893777) (lf 114912858316945) (lf 100065759117336) (lf 106113677893777))) (node (node (lf 9887797121271134789642) (lf 26941189333009) (lf 15637995687) (lf 12214550582)) (node (lf 14161436819) (lf 106115288719529) (lf 3227907) (lf 1876082)) (node (lf 8117414157133615890572) (lf 1695943) (lf 3440993) (lf 8117414157133615890572)) (node (lf 1859747) (lf 1728595) (lf 10469457948) (lf 1859747))) (node (node (lf 43432789794823) (lf 106114751766673) (lf 15906660523) (lf 16107044922)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 3522845) (lf 87421443301511)) (node (lf 18144022470681) (lf 50033081278475) (lf 3309943) (lf 18144022470681)) (node (lf 100617059360903) (lf 1843413) (lf 10603749406) (lf 100617059360903)))) (node (node (node (lf 2617434119) (lf 11611234443) (lf 1810525) (lf 13825064995)) (node (lf 7600842263877932630150) (lf 12685058227) (lf 1085497268139327664) (lf 1876163)) (node (lf 101715094446217) (lf 106115288670369) (lf 3359035) (lf 101715094446217)) (node (lf 88521357631641) (lf 114363102478478) (lf 113259361976336) (lf 88521357631641))) (node (node (lf 1138699) (lf 1360113478899417102) (lf 1585320401323032608) (lf 123156980039726)) (node (lf 1204243) (lf 100617327796375) (lf 2039929) (lf 1876058)) (node (lf 1286173) (lf 1646787) (lf 3359055) (lf 1286173)) (node (lf 123705863905425) (lf 123709085573265) (lf 113259898847256) (lf 123705863905425))) (node (node (lf 112710479093899) (lf 62126769446957) (lf 15168225446) (lf 131953610063926)) (node (lf 10182981059645553156114) (lf 136901614297257) (lf 3350935) (lf 136355548954736)) (node (lf 1288047087694594070) (lf 7047028807) (lf 3539297) (lf 1288047087694594070)) (node (lf 1482915) (lf 14295916691) (lf 113260167282716) (lf 1482915))) (node (node (lf 96216999387275) (lf 132504104607913) (lf 129757540335786) (lf 12885450816)) (node (lf 12282175639) (lf 35738222026781) (lf 3473695) (lf 12282175639)) (node (lf 18144022437905) (lf 1679437) (lf 3219847) (lf 18144022437905)) (node (lf 6715398561535624495238) (lf 2040033) (lf 123155906297886) (lf 6715398561535624495238))))) (node (node (node (node (lf 1204359) (lf 12416524455) (lf 16711950549) (lf 10604216350)) (node (lf 113810124972175) (lf 1466419) (lf 16175177901) (lf 15369502784)) (node (lf 10671546503) (lf 106115557138589) (lf 3309861) (lf 10671546503)) (node (lf 53330676293663) (lf 14832771277) (lf 3383707) (lf 53330676293663))) (node (node (lf 11208351879) (lf 12684992683) (lf 68725987057741) (lf 1335410)) (node (lf 97317584773263) (lf 12685058197) (lf 2007157) (lf 16643981379)) (node (lf 1269787) (lf 106115221553312) (lf 3375425) (lf 1269787)) (node (lf 106113677910169) (lf 62128917192783) (lf 9664610320) (lf 106113677910169))) (node (node (lf 9597722763) (lf 96768768688270) (lf 958565) (lf 136351119769646)) (node (lf 10134659219) (lf 1515577) (lf 136905574121656) (lf 15369764960)) (node (lf 103914386186389) (lf 1876173) (lf 3342675) (lf 103914386186389)) (node (lf 8265006124671490523280) (lf 123709085524113) (lf 10201481240) (lf 8265006124671490523280))) (node (node (lf 1171471) (lf 132503030849709) (lf 16175145161) (lf 548922)) (node (lf 954862087519248530) (lf 136902151184553) (lf 3244301) (lf 954862087519248530)) (node (lf 720663361889681550) (lf 15638012103) (lf 3457393) (lf 720663361889681550)) (node (lf 1876141) (lf 14832804051) (lf 136349911810076) (lf 1876141)))) (node (node (node (lf 1335435) (lf 11879653513) (lf 15101141145) (lf 12215148598)) (node (lf 113811198697611) (lf 819754100241744018) (lf 1657386792527921232) (lf 12885917760)) (node (lf 31337759301641) (lf 1441187618913452080) (lf 3359023) (lf 31337759301641)) (node (lf 35736342732817) (lf 8707854109071898132620) (lf 10939924496) (lf 35736342732817))) (node (node (lf 13745036271623) (lf 15906250925) (lf 123160135106764) (lf 100067235512366)) (node (lf 114910844690577) (lf 3825655859) (lf 112434528969722038816768052) (lf 123159127523406)) (node (lf 50031738724379) (lf 680003) (lf 3522881) (lf 50031738724379)) (node (lf 123708011454623) (lf 62128917192721) (lf 86871619387416) (lf 123708011454623))) (node (node (lf 13624270987) (lf 35737416622125) (lf 2007269) (lf 12214362166)) (node (lf 14161207443) (lf 106115288719541) (lf 1711436585126035516) (lf 15033401440)) (node (lf 8117288054694580748428) (lf 43435608825863) (lf 3318163) (lf 8117288054694580748428)) (node (lf 1368227) (lf 8855446076609906966672) (lf 10940022812) (lf 1368227))) (node (node (lf 43432789811215) (lf 106114751783057) (lf 136905372803241) (lf 15033172026)) (node (lf 30238650343447) (lf 1414163272303001642) (lf 3424537) (lf 30238650343447)) (node (lf 87971601760398) (lf 14027399305) (lf 3178869) (lf 87971601760398)) (node (lf 100617059377319) (lf 14832803989) (lf 100066161770526) (lf 100617059377319)))) (node (node (node (lf 873787397950750854) (lf 10994466657705893576714) (lf 1558296054712647706) (lf 548899)) (node (lf 113811198828687) (lf 4094107701) (lf 132506990739632) (lf 1597530)) (node (lf 84122774184073) (lf 106115557171377) (lf 3522863) (lf 84122774184073)) (node (lf 53328528744465) (lf 1504246261309030414) (lf 105562780467216) (lf 53328528744465))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 1843297) (lf 13087653934)) (node (lf 7674638256168252850316) (lf 3691307031) (lf 991287) (lf 136353267253326)) (node (lf 87421711769747) (lf 1859779) (lf 3293509) (lf 87421711769747)) (node (lf 123705863938193) (lf 132505178595529) (lf 10201022488) (lf 123705863938193))) (node (node (lf 86321394720907) (lf 35737416622097) (lf 15571108038) (lf 123157516910646)) (node (lf 1220629) (lf 106115288719513) (lf 3260675) (lf 16644874360)) (node (lf 1302559) (lf 13893165191) (lf 3473761) (lf 1302559)) (node (lf 10773348927599370633250) (lf 63228026200147) (lf 105563585773596) (lf 10773348927599370633250))) (node (node (lf 43433863536647) (lf 132504104607917) (lf 1941675) (lf 933946)) (node (lf 100615985504407) (lf 1548349) (lf 3359007) (lf 100615985504407)) (node (lf 18144022470673) (lf 13893214411) (lf 3424633) (lf 18144022470673)) (node (lf 12282355879) (lf 2040021) (lf 13087522846) (lf 12282355879)))) (node (node (node (lf 9597689991) (lf 11745452171) (lf 68725987057755) (lf 1335386)) (node (lf 1187857) (lf 12148170901) (lf 7852679251) (lf 16107044931)) (node (lf 12416393365) (lf 869298094524989600) (lf 3391803) (lf 12416393365)) (node (lf 88521357631633) (lf 114363102445710) (lf 9664413712) (lf 88521357631633))) (node (node (lf 2885787659) (lf 1360113478899384334) (lf 193520556703776) (lf 11677769774)) (node (lf 1812111379) (lf 101167352135846) (lf 8121131113) (lf 16107044954)) (node (lf 33537051025429) (lf 1679555) (lf 3457359) (lf 33537051025429)) (node (lf 123708011454617) (lf 132506252353741) (lf 10201284632) (lf 123708011454617))) (node (node (lf 95118293082253) (lf 62126769446953) (lf 1908841) (lf 12214747190)) (node (lf 86321931657363) (lf 136901614297241) (lf 3482023) (lf 16107143280)) (node (lf 1288047087694594062) (lf 4899528713) (lf 3211625) (lf 1288047087694594062)) (node (lf 1417385) (lf 116562394103954) (lf 10469720092) (lf 1417385))) (node (node (lf 113809185431691) (lf 132504104607889) (lf 1941613) (lf 13087801408)) (node (lf 100615985488019) (lf 68723839311931) (lf 3490079) (lf 100615985488019)) (node (lf 35736342749209) (lf 7315496973) (lf 3375485) (lf 35736342749209)) (node (lf 3825541159) (lf 1843353) (lf 15369224222) (lf 3825541159))))) (node (node (node (node (lf 1335431) (lf 11342766217) (lf 15101239449) (lf 11677319203)) (node (lf 113811198713999) (lf 32439284441139) (lf 15906480301) (lf 131954281152576)) (node (lf 12282224791) (lf 106115557073053) (lf 3326245) (lf 12282224791)) (node (lf 18143888220177) (lf 15906513101) (lf 83572547584016) (lf 18143888220177))) (node (node (lf 11208417415) (lf 11611234445) (lf 68725987057693) (lf 16643981347)) (node (lf 114910844559503) (lf 16443220149) (lf 68727597867123) (lf 16644595832)) (node (lf 32437673631771) (lf 1597507) (lf 3408193) (lf 32437673631771)) (node (lf 123705863954585) (lf 53331750412305) (lf 136349106503696) (lf 123705863954585))) (node (node (lf 10403029131) (lf 96768768655502) (lf 1876195) (lf 11677958190)) (node (lf 10403094675) (lf 35737953558553) (lf 1711436585663037532) (lf 131956428636256)) (node (lf 103914386137229) (lf 1876181) (lf 3359067) (lf 103914386137229)) (node (lf 319523) (lf 132505178546321) (lf 136349643374616) (lf 319523))) (node (node (lf 43431850270731) (lf 106114751783081) (lf 16175145129) (lf 1597498)) (node (lf 1237015) (lf 136902151184537) (lf 3457297) (lf 1237015)) (node (lf 720663361889681550) (lf 13490512009) (lf 3482023) (lf 720663361889681550)) (node (lf 1876149) (lf 1810645) (lf 10469998620) (lf 1876149)))) (node (node (node (lf 1597579) (lf 15637815465) (lf 1117015867118911640) (lf 475171)) (node (lf 96217938911367) (lf 98968060313746) (lf 1657386792527724592) (lf 13825065027)) (node (lf 10330320810210796666888) (lf 1441187618913452064) (lf 3408175) (lf 10330320810210796666888)) (node (lf 53328528777233) (lf 1695823) (lf 95667175669776) (lf 53328528777233))) (node (node (lf 40133852209159) (lf 12684992653) (lf 123160135106716) (lf 11677417518)) (node (lf 6493974569610265067656) (lf 3825655847) (lf 136905641074869) (lf 15369617486)) (node (lf 50029859659795) (lf 1630403) (lf 3547567) (lf 50029859659795)) (node (lf 88521223381137) (lf 123709085573325) (lf 10939990040) (lf 88521223381137))) (node (node (lf 7453250302387237781643) (lf 26941189365777) (lf 15638225095) (lf 13087719478)) (node (lf 12013756563) (lf 101717107974297) (lf 3162371) (lf 16108003440)) (node (lf 8117414157133615939724) (lf 1468213065706651654) (lf 3375457) (lf 8117414157133615939724)) (node (lf 1400995) (lf 8855446076609906933904) (lf 95667980976156) (lf 1400995))) (node (node (lf 43433863553039) (lf 132504104607919) (lf 9150666052578913616040) (lf 827450)) (node (lf 87421443301523) (lf 1414163272303001626) (lf 3522841) (lf 87421443301523)) (node (lf 87421510402190) (lf 1908937) (lf 3342709) (lf 87421510402190)) (node (lf 11745435815) (lf 1630359) (lf 10603675678) (lf 11745435815)))) (node (node (node (lf 1105927) (lf 96218878664843) (lf 1558296054712582170) (lf 1335363)) (node (lf 6420178585566483398790) (lf 4094074901) (lf 132506990543024) (lf 15033172035)) (node (lf 10805780631) (lf 106115557171361) (lf 3309875) (lf 10805780631)) (node (lf 53330676293657) (lf 1504245711217672206) (lf 9664225296) (lf 53330676293657))) (node (node (lf 900812294115631238) (lf 1433647) (lf 193520556802128) (lf 113261375242286)) (node (lf 7674638256168252850312) (lf 101717107957911) (lf 942135) (lf 13825441870)) (node (lf 87421711769739) (lf 598083) (lf 3342663) (lf 87421711769739)) (node (lf 123708011454621) (lf 114912858284177) (lf 105563317338136) (lf 123708011454621))) (node (node (lf 95117487743115) (lf 62126769446959) (lf 15571108006) (lf 12214640694)) (node (lf 15944596496403) (lf 136902151184567) (lf 3293443) (lf 1876092)) (node (lf 18144022454287) (lf 13893165191) (lf 3490145) (lf 18144022454287)) (node (lf 1384611) (lf 63228026183699) (lf 10469531676) (lf 1384611))) (node (node (lf 43433863667727) (lf 132503030833297) (lf 1859787) (lf 16643981370)) (node (lf 10671562903) (lf 35738222026805) (lf 3408159) (lf 10671562903)) (node (lf 35736342749213) (lf 13893197963) (lf 3449251) (lf 35736342749213)) (node (lf 11745419399) (lf 1745049) (lf 113260301500446) (lf 11745419399)))) (node (node (node (lf 11208302727) (lf 4094009387) (lf 53332555816989) (lf 15033720928)) (node (lf 82209907429036952849072140) (lf 16443154611) (lf 7852679219) (lf 16107724912)) (node (lf 12416458905) (lf 106115490054320) (lf 3506491) (lf 12416458905)) (node (lf 106113677910173) (lf 113813011087502) (lf 123154966773776) (lf 106113677910173))) (node (node (lf 5033271307) (lf 1360112928808026126) (lf 15101206689) (lf 15369355310)) (node (lf 3422724115) (lf 101167352135830) (lf 8121131065) (lf 933978)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 3539279) (lf 85837127663781805736280084)) (node (lf 123708011454609) (lf 123709085556881) (lf 123155503644696) (lf 123708011454609))) (node (node (lf 112710479126669) (lf 62126769446929) (lf 62129453998121) (lf 136351656640566)) (node (lf 99516339626131) (lf 106115288703129) (lf 3514795) (lf 16643981426)) (node (lf 1288047087694561294) (lf 7047028745) (lf 3342697) (lf 1288047087694561294)) (node (lf 1482921) (lf 5704933397) (lf 123155772080156) (lf 1482921))) (node (node (lf 87420906365063) (lf 8855301943827497320616) (lf 68727060930637) (lf 113262583201856)) (node (lf 10671546515) (lf 68723570860085) (lf 3522847) (lf 10671546515)) (node (lf 53328528793625) (lf 14027432139) (lf 3391869) (lf 53328528793625)) (node (lf 7046766631) (lf 2040009) (lf 131951999451166) (lf 7046766631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b962cf82590c75 0x1b9e12c825f0c61 0x1b9c2c782570b29 0x1bae1d283908dd3) (w 0x13d2376c3690691 0x1bbe29284f58b0a 0x4cc0ad46f18622 0x14b6270852c8de7)) (q (w 0x13f418984df0a55 0x15d62bb85748deb 0x103a37bc1330cd9 0x10041a446f986d2) (w 0x14362c2850c8803 0x153a37dc1850879 0x1bfe0af86fd89ea 0xafa28dc5850a35))) (q (q (w 0x8242374701858a 0x1bb61bf86ec8413 0xedc1a44703873a 0x138427f43b78766) (w 0x1c1612b831289ff 0x1c1e35e841f0bc1 0x1c26288856709f5 0x10f2385c2fb0bc1)) (q (w 0x572386c3ad032a 0x1c0c1cf470f8266 0x1c461dd839c8e07 0x1afa389c1ab02d9) (w 0x41c0b747158966 0x12641c384948e2f 0x7e00f80388e33 0x57a38dc3b10691)))) (q (q (q (w 0xa3238ec17f01da 0x146c292428d8532 0x1c860d6816c8e3f 0x57a391c1f508ad) (w 0x1542392c3110dde 0x5a2393c57f0b02 0x3dc0b6472981ee 0x1cb639485ea8e57)) (q (w 0x155a397c1a70e51 0x1cce29587318ab2 0x159c29e47358876 0x1cde37e843a8a7b) (w 0x1ce62bf85810a4d 0x147a2a3c5850a8d 0x160428e473b89be 0x152a39ec4f70a3b))) (q (q (w 0x187400a473b8e76 0x151c2be461d8d2a 0x18ac35480148e7f 0x19f430980148e83) (w 0x187c34c80148c27 0x199c30880148c3f 0xc9411483088c23 0xd4c1cc47438642)) (q (w 0x10061fb84008e8b 0x1aaa3a3c7330621 0x14423a4c639012a 0x14a411e851189ba) (w 0x1ab404a863a8e97 0x1244270856a8e9b 0x193c30680148e9f 0xb5407a81228c1b))))) (q (q (q (q (w 0x1d4e27085148ea3 0xb0a3aac2610645 0x16042bf475783ea 0x1d6626f84fc8aff) (w 0x1d6e26f85570875 0x144a3aec26103d1 0x137e27e823d09be 0x7a227ec5310671)) (q (w 0x141a315c6d70c56 0x5a226dc1d509b6 0x99c3ae450781de 0x1d7e0d287508ebb) (w 0x8f43b0c50d0a9d 0x7340e882c28ec7 0xcbc19983f08ecb 0x1da604a816e8ecf))) (q (q (w 0x1dae34584b30d11 0x14ea3b6c74b0621 0x16162a7853b8b0a 0x16042a4476f872a) (w 0x1dce1a9839c8ee3 0x1dd61ca853d09f5 0xaf23bbc2750645 0x25a3bcc1cd03a2)) (q (w 0x1dee1ce8399009a 0xe6419883810691 0xa6c15e477d8882 0x1df61d7877c8eff) (w 0x1de40fa877f0eb9 0x31c0a280e48ebb 0x1d440b483eb054a 0xb540de832101ea)))) (q (q (q (w 0x1d460fa845881cb 0x179a3bcc1f50491 0x19d23bfc2fd05f6 0x116a3c0c5e305f6) (w 0x57a3c1c32f066a 0x18d400a47858dea 0x1d9400a47878c12 0x1c240af47658ece)) (q (w 0x99438c4789847a 0x1e3614f828e8f17 0x1e3e224844d0989 0x1e461b4836f0931) (w 0xe7c1b4837f07a1 0x13742b24793873a 0x1b3421086b889bb 0xd0c1e845658bbe))) (q (q (w 0xd5c1ce47958682 0x1d2e3a583128f2f 0x1e6607b819b02d1 0xba60ee81e305d1) (w 0x523cdc2a10611 0xbba3cec10501fe 0x133a38fc30f0e3e 0x4280879f8af2)) (q (w 0x28c091450183aa 0x134426780008f43 0x13461da8348899f 0x132a270c4e10a41) (w 0x146c2be45218602 0x125c1b583ca8afb 0x15e42a047a3892a 0x15e61b880b88a83)))))) (q (q (q (q (q (w 0x1e9632082550b45 0x1e923d3c23704ae 0xd4c1cf47a58dd2 0x1eae18085d48f53) (w 0x1eb6013802b07e1 0xda43d7c3e70691 0xd441cc47b1870a 0xfcc1fc834886a3)) (q (w 0xd561aa83f08f67 0xbaa205c40b0691 0x87412447b583ba 0x14563a785148f6f) (w 0x16be2dc85af0029 0x1d3e19282a10645 0xce4000879f0a61 0x36406b8031005a))) (q (q (w 0xb60c381110226 0xd22018c1d70029 0x1e40b541d78786 0x14c61b484408787) (w 0x10c23a3c7470871 0x10f2217c42f0686 0x15642b44431875a 0x1e7e37e84388ad3)) (q (w 0x160427b47b982b6 0x6fc1df84408f77 0x1efe181830e8f7b 0x10da3e0c27b0929) (w 0x1f0e1d283930b0a 0x8601083670071 0xc821b3c4630931 0x1eec2a447c58362)))) (q (q (q (w 0x103420383488a93 0x102e202840a8f77 0x10f20ebc3bd03ad 0x1bf60ae83bd8dfa) (w 0x56a3e3c06d074e 0x5d42d547c9824e 0x7401c47cb8b0e 0xfc200ec0b9016a)) (q (w 0x107420b47cd86a6 0xe74012877a8f9f 0x1f4e0d1816c8fa3 0x5922abc5690aad) (w 0xe420b2c0790346 0x56a2b4c43d0b0a 0x119c22b4585877a 0x5fc2d847d583e2))) (q (q (w 0x1ce639c84cc8faf 0x16123ecc30105dd 0x33415f47db8266 0x1f760f88456819b) (w 0x116a299c5330671 0x82422d435786ae 0xb5c160420988aa 0x1f5e3eb85ea8fbf)) (q (w 0x182400a879d01e2 0x14d419c46098c6a 0x14d63b7843c8673 0xf422a5c5590a95) (w 0x15f42654559810a 0x1e7623184928afb 0xe523f0c06d02b9 0x1dd40ae47e38696))))) (q (q (q (q (w 0x81c00f47e580da 0x81e0e8828e803f 0x12c20fdc1cd03f5 0xccc1ee428f889a) (w 0xde619883788667 0x11ba1eec3310dd9 0x744146444d8892 0x11be0e8878c851b)) (q (w 0x852258c30b0f49 0xca41a742158392 0x11862218460869f 0xa22256c4450959) (w 0xcb41ec41cb8396 0xf6604487b68513 0x1df2376c3150eb9 0x5ec379475d867e))) (q (q (w 0x135e26b80008efb 0x226cc4d90001 0x135400044d389a6 0x135628181d48003) (w 0xd820eac50503a9 0x15cc25c43618a72 0x13c62c084f08973 0xd82276c57709d9)) (q (w 0x159c27343618aee 0x13a629784e889cf 0x13ca277c52f09dd 0x15ec27144f38a5e) (w 0x134e2b884d289c7 0x14ca26ac57109a9 0x158400045038ae2 0x14162a685428003)))) (q (q (q (w 0xce226bc54d09ad 0x148c28c43398a9a 0x136629184d88a33 0x520e6c1cd0029) (w 0x74c00a41db83b6 0x73e0e7801483a7 0x520e8c1d10029 0x185c00a41d983b2)) (q (w 0x14be2f480148a47 0x52299c6250029 0x173400a45398c42 0x153631480148a87) (w 0x7a200ac58d0029 0x340f44007800e 0x4600881e8801b 0x74a0f4c61903d1))) (q (q (w 0xc9c29141d3866a 0x7a634d81e88a47 0x14ca297c5f50a5d 0x1a7c29c45338d46) (w 0x150e2ec85428a73 0x522a6c6a70a99 0x60c3e340158b32 0x159e1a2875c8ac3)) (q (w 0x1df22b8c12d0fb1 0xa322b5c56b09fe 0x1c0e8428d856e 0xbec1874573801a) (w 0xa2428285168aef 0x1bcc2f545058396 0x10662a484188a2f 0x4dc0b580450299))))))) (q (q (q (q (q (q (w 0x15ee18383228a93 0x38a2c0c7390621 0x5340a780c5054a 0x6d422040c582d2) (w 0x1e1a152c42b077e 0x16360068011000e 0x173622e81eb08b1 0x1c022ecc06502d9)) (q (w 0x92c2c045e9850a 0x118c249849908fa 0x185e1ac83f08b03 0x105230cc73f0829) (w 0x1864265454b8a96 0x191230cc301025a 0x189632186218966 0x132c2b884a10829))) (q (q (w 0x1a6e0ad85ea8c53 0x1862380c07f02d9 0x8a414046198842 0x15c239cc3250642) (w 0x1084251849d0afa 0x108409686288afb 0x4a421084148c53 0x53c06380e28e7f)) (q (w 0x1df60bf85ea8ebb 0x1d1a2c6c63f0b19 0x641a747878322 0xd3e1d283930dd6) (w 0x10400c84d90a6d 0x1bac1c9834f07ae 0xd3e1d28413082e 0xc3a20bc52d0a7d)))) (q (q (q (w 0x9f41914537832e 0x125c1b584948f1b 0x1e9613e849886d7 0xfc207bc0f702cd) (w 0x9f419247c781f2 0x1f5a3f3c1b30fb3 0x3e6304810501f2 0x10e226dc4db0abd)) (q (w 0x10e22afc4cb0e4e 0x115a304c30f0e66 0x56a1b2c45b06ca 0x1e1a3ebc0e709fe) (w 0x1cdc0ad47e985f6 0x1fb606782be8fd7 0xfcc3f7c1d70881 0x1fce3b8873e8fe3))) (q (q (w 0x132c16284a50989 0x1544296857f061e 0x16041d0843b0ab6 0x6542c7458188c6) (w 0x5ac07c85b100f2 0x5c42f581690e5a 0x1cb616b831e81f3 0x115c22a802b03f5)) (q (w 0xb0414c82068057 0x40c0fc87f58586 0xf761f183dc8fef 0xd22235c46b0691) (w 0xc923fcc3ff07ea 0x120c24947fb85ce 0xb9e17383208ffb 0xb023ffc2fd061d))))) (q (q (q (q (w 0xbf4188480188a6 0x201631886e91007 0x1d6a39dc73b0829 0xa5406d475b8742) (w 0x4a40ab8113021e 0x36e07381070bd6 0x132c00084eb07e2 0xf541eb834b06ba)) (q (w 0x6402083d3093a 0x1f3c2098391069e 0x18b430386330f86 0x14ec2ad84ef096e) (w 0x15442bf854f0a8e 0x43e20e83a5086e 0x44e07381070d35 0x44a0abc80107e1))) (q (q (w 0x10440ab81070efa 0x34c199411387a6 0x41c15f8157069f 0x105431781330bd6) (w 0x114416041138226 0x151c089810e82af 0x10dc2ad854f09fe 0x130c2318641074a)) (q (w 0x12dc3168639083a 0x190c20185b107ea 0xd7406d410f8c4a 0xfc426584eb09fa) (w 0xf541eb8001099e 0x6402083d3093a 0xe4c3e784130696 0x14ec2a3857f0722)))) (q (q (q (w 0x156c2a7855109de 0x181c319863d086e 0x625b862d083a 0x18d431f87fd0ff1) (w 0x661d083a50c82 0xd82000c0010c85 0x1354017834d08be 0x85428484d30a06)) (q (w 0x132c179848105fe 0xf5c2518411098e 0x18cc31e849d07aa 0x1d1a017c3730c0e) (w 0x18c4374804185fa 0x5a407c819f033a 0x4cc2e785eb020e 0xbc20a8125025a))) (q (q (w 0x1fe41bd84b70c5a 0x100c2d886350c7e 0x13842a986250c86 0x15fc2a785470ab6) (w 0x18e420e84370aa2 0x39c0838516805f 0x13142c6829f057e 0x18c416b87c104ea)) (q (w 0xf042c781951006 0x120c24a84930496 0x14b4317802f0c82 0x421b855b09fe) (w 0x107425b862d0032 0xdec20185b1021e 0x18d431f86430ff2 0x18ec32386390c4a)))))) (q (q (q (q (q (w 0x6626181568003 0x2017c1d70ff9 0x1602000c62507f6 0x1ccc21e40db85fa) (w 0x43e29f839481f3 0x17aa0abc1590829 0xc942e782ff833e 0x92c373812d0266)) (q (w 0x137408984910f9e 0x153c2aa84ff0a8e 0xecc21b858f0ab6 0xe64320862f0742) (w 0xd4c23183750b62 0x18b43fc840307ea 0x190c31f8635096e 0x431b84c308ba))) (q (q (w 0xd3618086288227 0x18ec32381130c71 0xd761ba87448227 0xd8631a863f0ff2) (w 0x173c16b82ff0e71 0x1941a688050e1e 0x11641cf81f10c5e 0x15fc25b862d06a6)) (q (w 0x14b427f84e10a8e 0x156c2a78551032a 0xecc21b86410b1e 0x16c41b083a10762) (w 0x18d43fc840306ea 0x190c00086370c7e 0xbfe24183488003 0x1152000c0010c71)))) (q (q (q (w 0x4323436186a6 0x10ea000c63b0226 0x155c24741138dfe 0x6000862487ab) (w 0xc821ebc4a70995 0xb5c19044118366 0x1d141c184928827 0xe6222fc3b108c6)) (q (w 0xec4268449d86ea 0xd461da83508763 0x10f21dac19f0645 0xd82246c48d0aae) (w 0x107431c44cf88c6 0x631d80010c8e 0xcca1abc1f906ad 0x3243e644d187c6))) (q (q (w 0xdbc10444d581a2 0x80c0fd44eb88aa 0x140e2ab849089fb 0x1882284c3ad0862) (w 0x6321800107f6 0xc7a28bc0fd02d1 0xfa414745578496 0x10c22c6c4c50b03)) (q (w 0x10f21eac3ad07aa 0x3d40b6458f8a06 0x173e042816c8b63 0x1022f5c12d0829) (w 0x4d43064041883a 0x10de3b784368c0f 0x188620e87351005 0x181a312c3010999))))) (q (q (q (q (w 0x4c426b4607826e 0x10a41a4412f825e 0x107c3f441318856 0xbdc164830e8c53) (w 0x93412881d48593 0x44006860c849b 0x90427e42518cb2 0x1c12844fd804a)) (q (w 0x18be040824684a3 0x102a31ac2710489 0x942017c405005e 0xeec22042518cb2) (w 0x18de17183248777 0xc822bdc2730af5 0x8340104639860a 0x942010c0b1016a))) (q (q (w 0xc9231dc307060a 0xb8c128463d8352 0x4a40ae463f85be 0x191e0f5823c8c83) (w 0x1c6a28ac5150479 0x7421a8c39906a2 0xf741ce469b8196 0x1b9e10f850087bb)) (q (w 0xd5238dc1f50581 0x3fc0b4473387c6 0x1df607f85ae8edf 0x1c0a3e0c35308b5) (w 0x1e3c36a47c387ea 0x111c22483608f9f 0x1ea41ee87cc8fd3 0xd4c22c43dd86a6)))) (q (q (q (w 0x134c27280508ffb 0xaf4081869a80a3 0x118c22b44d38582 0xbfe3c882fe89cb) (w 0x35e09580d7027d 0x4ae03780770b15 0x4ac2fb806b0b35 0x1e461d484908257)) (q (w 0x176a246c3a50919 0x200633485f7024e 0x17c2402c4270871 0x1a22403c67f00ee) (w 0x14ca404c5a504da 0x202e369800d000e 0x203613382610ae5 0x19c400680070c21))) (q (q (w 0x2046047816c901f 0x734121481381e6 0x7a40068007039e 0x203e008880e902b) (w 0xcca40ac0111029 0x34297481787ca 0x17f400885fd000e 0x3400886128a5f)) (q (w 0x184a40cc685000e 0x90a40dc089011e 0x1c0240ec20b040a 0x33c161481f8346) (w 0xe9c1d686b09043 0x107420f85e69047 0x69e0d3816c904b 0x26a413c3b30ff1)))))))) (q (q (q (q (q (q (q (w 0x75c24c482983ea 0x1dbe09a876e9057 0x10ac220838902a5 0x20be0838764905b) (w 0x1d92418c1f30585 0x20ce083807900fe 0x5ba41ac42f0719 0x20e634d88378136)) (q (w 0x20ee19f8343081d 0x20942ee84270d85 0xf9e1f38432907b 0x10ce19f83410865) (w 0x14c22b2c83d0ac9 0xb9419244338866 0xefc1e283488a63 0x8c0138246878b))) (q (q (w 0xf3419f83ce907b 0xf3e1a183ca879b 0x125241fc3a50875 0x4b439d484188c6) (w 0x180425b85ec8e77 0x21161e383489087 0x130c108836f0899 0x211e20e85f886df)) (q (w 0xc92424c2d70579 0x41c160484b85a6 0x3f44108516909b 0x214614f82bc909f) (w 0x81a025c04b0485 0x214e16082bd0196 0x215618383050a5d 0x4aa025c04b048d)))) (q (q (q (w 0x180242bc3b90792 0xfa417f48598966 0x9e412842ff898a 0xff42d9485b84e6) (w 0x217e03b865090bb 0x35414284a50551 0x15fc09f82ef0996 0xaa618084f10a3a)) (q (w 0x1832430c3a50879 0x205a431c0ef01e6 0xb5431f481781a2 0x218e07a88628c7f) (w 0x207a2b9c0110ae5 0x424418481f81e6 0x159e1a185669063 0x20a23fbc0050fed))) (q (q (w 0x7a42b94829804a 0x15f6180857c8ae7 0x1fd2407c671101d 0x1cc421c486583e6) (w 0x1adc1d385a890cf 0x21ae166831e90d3 0x1252436c29b057d 0xb02437c4490896)) (q (w 0x4d428b48718046 0x340f481cc90e7 0x21de0c585d490eb 0xd9622b83650899) (w 0x21e622e834b0ea1 0x162a43dc101039d 0x145a43ec5fb037e 0x5aa43fc0fd0fda))))) (q (q (q (q (w 0x220e0448881826e 0x1182442c0f502d1 0x67c31c44db89b6 0x222623184c4910f) (w 0x222e2cf83a90d59 0xaf2389c0830e25 0xa7c15f488d8516 0x442a6488f898a)) (q (w 0x224636a8007001a 0x1fb2410c82102dd 0x41c38d47ed81fa 0x225608387669127) (w 0xafa44bc2190485 0x10ac3d9489981f6 0x1b4c25386d69137 0x129c40546d78daa))) (q (q (w 0x34008854d0e82 0x74a36bc6d7000e 0x111c003800d0022 0x227e00881cc913b) (w 0x1aca450c1e9001a 0xc8a451c5a50752 0x40415f48a58366 0x1d9c1b187ae914f)) (q (w 0x9443847af87e2 0x7ce0f98248804b 0xaf2438c2590b15 0x1c9c1eb48a983ea) (w 0x11a42c643d78872 0x22ae25581d48e4f 0x1312393c2e50e4d 0xb8444e48ad85ca)))) (q (q (q (w 0x16ba456c4c5115a 0x1c2e0800d0022 0x1c0e748af8b82 0x49c2ee48b18022) (w 0x22d60ae870f1167 0xaa459c1331165 0xda41e5402b88c6 0x22e603786b2916f)) (q (w 0x161a45dc4b30a99 0x197a45ec18f0316 0x197245fc6df096e 0x22fe45f84b3096a) (w 0x1b2a460c4b30b89 0x231636488c38966 0x231e09681330b95 0x1afc464c4b30d81))) (q (q (w 0x233609485d29197 0x233e0bd817f0b3d 0x5b2468c00d0029 0x12cc36448d3820e) (w 0x202e008880a91ab 0xafa46bc4b30ced 0x236e14288d9820e 0x23762f284b30bc5)) (q (w 0x237e41f80770dfd 0xc42470c1a90645 0x5f418748e384ae 0x7fc23048e5858e) (w 0x118603b878883ff 0x239e12a806b0f09 0x72c25685190add 0x1ba434341cb8526)))))) (q (q (q (q (q (w 0x82c13f42938f4e 0x1466041863484ff 0x5722b7c1e30f69 0xce231ac13300d6) (w 0xb2c29b43398846 0xce621283388847 0x5aa212c0550295 0x107421d45378106)) (q (w 0x21e643c83948f6b 0x18221e1c1370785 0x126225fc55f097e 0xa943dd455f8792) (w 0x23a612f87908c13 0x23ae18282df0f89 0x1ed2476c73d02c1 0x219c28f47b5875a))) (q (q (w 0xc04093842705de 0x4cc20e87ea90cf 0x17ae20f85ea8fd7 0x54a3f7c4050fdd) (w 0x101c1e243eb87d6 0x69431b44078882 0x23be20e84ca8c6f 0x23c6220842b0815)) (q (w 0x8ea1ddc1bf0775 0x122423547098e12 0x2112235c4970932 0x20f434d44898782) (w 0x7d438d82bd0096 0x1f7610887dc907b 0x1262422c3a50921 0xaf21e3c465078e)))) (q (q (q (w 0x1c3a232c29b0542 0x151414448f380ee 0x23d60f688528a8b 0x18d20ddc1bb080d) (w 0x1252203c41d0f3e 0x88402842ff85fe 0x3a4075837d007a 0x1f240a082f1099a)) (q (w 0x13fc27984e10afe 0x49c180855b0aa2 0x178c25385e6807b 0x50637f843c80a3) (w 0x1e221bec34b08b1 0x91c00044a780d6 0x179e0358724899b 0x23de11882291081))) (q (q (w 0x196a2f3c2550bcd 0xe942d148f988c6 0x1ee2411c8230b36 0xe9c35547b98252) (w 0x23ee21c843d083a 0x17b247ec20b048d 0x7ac1be485f90be 0x240603b815e91ff)) (q (w 0x9a613481ed048d 0x22c60f4800d1161 0x202a3dcc41f0f71 0x73415e480b8da6) (w 0x19fc03785949207 0xe94281883e920b 0x16a420e859c8a07 0x24261c283ca920f))))) (q (q (q (q (w 0x8f2423c8470c09 0xad6292850d056a 0xd32485c4b30dc1 0x214a486c5470afe) (w 0xb14160490f83e2 0x244611e831303d6 0x147c188823905e1 0xcbc22a42398a56)) (q (w 0x444684913866a 0x74448148d1800e 0xabc15884609207 0xac615a8784855f) (w 0x8fa15ac4b30d65 0x180a0e3c1c9038e 0x442a141c990b2 0x5922a1c00d000e))) (q (q (w 0x5e42ea4165826e 0x8c61188494922b 0x14ca111c2231161 0x1c0068011096e) (w 0x49c0ae425184a2 0x17dc31a859a922f 0x1dc0bc88b49233 0x19ac35585f90bba)) (q (w 0x5e40c185889237 0x21c643885fe923b 0x181248fc6411235 0xa02490c6790e1e) (w 0x1f62491c1df03c6 0x1dc2f747d98372 0x9642cd49258cd2 0x247c2e9459b8d62)))) (q (q (q (w 0x101a45ac8b5123f 0xf7c0e544078306 0x1cfc1a684cb017e 0x1dc42bf813f0ae2) (w 0x190427b84f10a3a 0x2fe180806b02ea 0x72e0c2817f0b6d 0xf7e0c281970b59)) (q (w 0x16f42da88f30b59 0xb3444845bb8b76 0xc8c190827304f2 0x34003861c924f) (w 0x5e42d549298022 0x62c2e5492b82fe 0x1672495c92b0b5a 0x1af2496c59311e6))) (q (q (w 0x24a2497c67311e6 0x9cc47046bb8d76 0x16ac0ca858891c3 0x249448f48bd917a) (w 0x1074434491f8bde 0xf2492c43d0872 0x23cc2ed86b70c36 0x14ba01ec55b09fe)) (q (w 0xf430285cb0552 0x247c4638415065a 0x13fc2a888250b76 0x16ee2a785470ab6) (w 0x202a15ac2b50d69 0x6cc29845db8966 0x6cc192453184f2 0x19dc09788aa8c37))))))) (q (q (q (q (q (q (w 0x1c3c075860f0cca 0x3ae222815f02ba 0x4be0c181950b59 0x4bc2c5817f0b0d) (w 0x1aac037859c888b 0x170c0c585e0904b 0x24a623288529157 0x52c0a783ed01c5)) (q (w 0x10743cf86f287db 0x24ce3e785729263 0x24d60d982730639 0x24de18383050d75) (w 0x24c633489310d55 0x57c0ad80771001 0xc7c13c81c09003 0x7740ef83090642))) (q (q (w 0x247c379891a83bb 0x54249cc55b09fe 0x24ee183831f0456 0x10d42b289390871) (w 0x24b412c892e9273 0x22d40ab891a925f 0x156c2a784ff0a8e 0x10d42b289390872)) (q (w 0x247c01e891a82af 0x10e4196855b09fe 0x167201ec56502ae 0x10f4492886911f6) (w 0x21a649086c282af 0x1bfe09586ff02ad 0x24d2490c9310d6d 0xc1c2ab4925860e)))) (q (q (q (w 0x1ce409581c10f12 0x114c1f84557846e 0x9d4118831e9263 0x9e430d81dc8463) (w 0x8f4497859a83bb 0x55c2ad875309fe 0x4cc361459b8256 0x1fac407492f8cf2)) (q (w 0xc841828874901f 0x1aea43ac9250366 0x15ea407c62b101e 0xdc401c457b8366) (w 0x1674099859286e3 0x24960af815b00d6 0x74e080810903a5 0x1cb412584611241))) (q (q (w 0x118c444858d054e 0xc14435493585ae 0x78c39c82810382 0x24f60bf89208503) (w 0x219c2bf849f11dd 0x19cc2f084f70602 0x22d436e86bd0db2 0x159449e807711be)) (q (w 0x203a46fc17f086a 0x21d441185570502 0x10d411b893511be 0xb5c3c7817f0216) (w 0xcd43fc455783d6 0x1d12407c4cf08be 0x187419887eb0742 0x184630881cd0e82))))) (q (q (q (q (w 0x3407183851275 0xa041e887950382 0x1ea403e80490e72 0x203c30883770e8a) (w 0x10d4453855707fe 0x21243c7817f0216 0x1ea20e0c2d7046e 0x9c0e0438580fa)) (q (w 0x20d20e0c0e71092 0xa0402c80ad0366 0x76c3fc847708e2 0x1e3c3c1845b1112) (w 0x8dc08483ef05ae 0x13fc48d4557886a 0x159421c855b0b76 0x1cb42ab84128b77))) (q (q (w 0xaec103829b053e 0x70608581c10196 0x1dc2b2879f02bd 0x10d437f89210fce) (w 0xe840a0455782fe 0x5063d4874500ca 0x186a308c61106ee 0x248423089390496)) (q (w 0xaf40f586110dfe 0x5fc07381090202 0x1b5c17a88ee8c23 0x15ec3c6862b0d76) (w 0x159421c461b8366 0x13d42bf854f0c36 0x248403b815f09ee 0x186e0bf84350dfe)))) (q (q (q (w 0x5063e084770281 0x15ec30ec5db1121 0xae40a089390dfe 0x39c0bf8611059a) (w 0x1fa427541c18382 0x12cc2d3461186a6 0x155a36bc5a50d77 0x506073817f0282)) (q (w 0x7422abc17f1271 0x155c1cd833106ee 0xa0405680a50366 0x10d411b81090282) (w 0xc8443580e70216 0x32c10382bb08ca 0x22220a0c1c1056e 0x34c1f841c1853e))) (q (q (w 0x163410382b788a6 0xfd419983f08737 0xb04145888f08a6 0xb041cd82d7057e) (w 0x155e16b839b857e 0x1bfe16b888f0b19 0x1d0635983a70b49 0x1e5633489190d55)) (q (w 0xbd449b80eb11dd 0x92c129824f063e 0x21a43ca892d047a 0x1d4c27f857f116a) (w 0x4ac0ab855b0aa2 0x13443e640eb82fe 0x94e15f828b049f 0x94c10380d30f99)))))) (q (q (q (q (q (w 0x7ac2ab80eb057e 0x8c2075c1410582 0xa6c2b98207056e 0x3ac13e831f10de) (w 0x3ae0a082bf0582 0x22d448f815905e5 0x156c10984ff09c2 0xde421e857b08f6)) (q (w 0xe841e5844f0c36 0x121424b84950f9a 0xd1c1a1857304ea 0xa141f88363081e) (w 0x1fd4161800b01a6 0x155c07582cd086a 0x566085817f0282 0x125c11a83890795))) (q (q (w 0x1214183821306d6 0x22d430e823f04ea 0x4ac2ad875309fe 0xec2118c43502ae) (w 0xd4c3f487d107c6 0x8c411fc7670f9a 0x11ea118c1eb046e 0xc5c22880af009a)) (q (w 0x86c2428235092a 0x9f4437800d00ae 0xd241ed83f0809b 0x125c24a83c108a6) (w 0x1340e68011090a 0xb340fc83c706e2 0x13613e886f0ece 0x5042ab81590462)))) (q (q (q (w 0x3ac166810b02fe 0x14ec1ca879480af 0x55c2ad854f09fe 0xf2075c12b1046) (w 0x3ac04e803d8af6 0x22741f887cd0696 0x3ae0bf843506ca 0x1b8c36084070b4d)) (q (w 0x34c07541598cee 0x155c3fa82c30516 0x16ea075c0570282 0xb3443683210366) (w 0x86e04e843503c6 0x27410d803d0c39 0x15c0f584350b36 0x42c0bf81410aae))) (q (q (w 0x11dc37c8744807b 0xd4c3f484eb07c6 0x155c21a803d0f9a 0x3ac02b810b0282) (w 0x15e25986d8807b 0x3ae3fa81f90ec9 0xb4c0a0c1df121d 0x1b6a01ec03d0437)) (q (w 0xad41d2805780ae 0x8d625986da8463 0x340f48007113d 0xfc41b1840e84a7) (w 0x1ea41988702856f 0x23ea1a3c353062f 0x162c095823d0ec2 0x1164125827d03d6))))) (q (q (q (q (w 0x118c37f83ef05fe 0xb5c30285f50bfa 0xd8e01e81c9007a 0xa041b5c45d0b19) (w 0x104c12581b30922 0xd342e588550e5a 0xb5c30081410bf2 0x17bc0858435046e)) (q (w 0x17dc2ff83a50c0a 0x13742bf81c9007a 0x15542a884e10a8e 0xe9421e855b0a9e) (w 0xf42fb83630bfe 0x104c298885486c7 0xc840ee885486f3 0xf6e01e810b086a))) (q (q (w 0xb34169857b0a5d 0x4bc2c5803d07b6 0x42c1b181711256 0x6cc1bc4363807a) (w 0x24ac097858b06f3 0xf42fe880e825f 0xdac284436386c6 0x8dc438858b0502)) (q (w 0x17fc16b810b086a 0xd342fc4281807a 0x154427085470afe 0x109c21c855b0a9e) (w 0x50414083790b96 0xb5c30285ef0c02 0x42c097803d06c6 0xf601e81c9007a)))) (q (q (q (w 0x2122085c4b30c05 0x15cc0038011039a 0x23ac183800d03d2 0x22bc182892a800f) (w 0x7a620385bc825f 0x10d42c381dd025d 0x5c419083250452 0x168447588d0825f)) (q (w 0x1d8a0eec183123a 0xa06035843104b2 0x1b7433988670bc1 0x16d40f485c886c7) (w 0x104c13e81170b0e 0x163437f82a70e5a 0x156a0f4c4631112 0x4bc21c85570fae))) (q (q (w 0x16f420e84070266 0xdae01e85b50b92 0x16a42c988670b11 0xa140f583630502) (w 0x249407382bf0582 0x159421c855b09fe 0x10d411b87390362 0x200403283168363)) (q (w 0x39c204845302be 0x156c15f84c509fe 0x10e414d82a708ca 0x1c11485650612) (w 0x6c40dc8413064a 0x7a41b5878f086a 0x22620f4c141007a 0x8a42a182818536))))))))) (q (q (q (q (q (q (q (q (w 0x5e42098325000e 0x1e3c1b581e902e2 0x138448640078282 0x156c2a785510b56) (w 0x4bc2c384390fce 0x17142de841d080e 0xf5a097c5b50b92 0x18ac40582f5083a)) (q (w 0x23ac3e28307126e 0x8fc09588b483d3 0x13fc49280e70582 0x7a42b284390ab6) (w 0x50421a823702b2 0x56601e812f000e 0x24740ee83070641 0x4bc3ec815902e2))) (q (q (w 0x171a097c141007a 0x7a444841599182 0xa0418441dd91d6 0xc84192822903ba) (w 0xf40ac81b10372 0x2374475861c8363 0x5e419083250452 0x4bc0ac81b102e2)) (q (w 0x1e0a0803d000e 0x17943608127017d 0x2fe37186770b4e 0x4be49182a70e59) (w 0x16b430084030215 0x562003c007007a 0xf400382d505ae 0xf612c8508800f)))) (q (q (q (w 0x42e3e486f30bb9 0x21cc443820711b1 0x41c37f41b1833e 0xddc48141dd88c6) (w 0x15c42c441e98662 0x1bc41285930b52 0x2c3f68838847f 0x92c18f886d040e)) (q (w 0x1d4c270823f047a 0x8dc21c82b50ab6 0x159445e80070fee 0x7ac15f8285086a) (w 0xf8c1a7423f8582 0xafc3b3823f0f9a 0x7740d8823f820e 0x7c442641b1800e))) (q (q (w 0x67c11b81b10e72 0x41c1cd41b1800e 0x8fc00341dd800e 0x1c020d8c1dd0362) (w 0x20cc46941dd8206 0x1c0d4887f047f 0x943b241b18362 0x50401b875e8503)) (q (w 0x240c103829d0676 0x12443f82bf004a 0x69407a816902da 0x12443f8764806f) (w 0xdc40f816902da 0x1c0d881a501ea 0x6c604583dc806f 0x12404d84d50ec9))))) (q (q (q (q (w 0x2d41b68038862f 0xd34360434f815e 0x1b8c2f286df06c7 0x14142b8436b8cee) (w 0x19d425484ab0bd6 0x12cc02888cb1216 0xdac2a985750982 0x153c2a385510afe)) (q (w 0x159421d855b09c2 0x12541d0845d086a 0x2ec0088485092e 0x12143d1405190de) (w 0x73441d800d0362 0x41c3b380510fea 0xb1421a82ab10de 0xb4c16b82d5059a))) (q (q (w 0x67c01b831b02e2 0x178a006c0070fee 0x12cc26586750602 0x15fc1b584bd1216) (w 0x154401e84e10a8e 0x15c36b855b0a9e 0x3421a85650872 0xb5c0b88007033e)) (q (w 0xc1c3bb400d806e 0x3ac09b816880a3 0x5b205dc873020e 0xc5e0838169062e) (w 0x1c11b836d8fee 0x1e0c0ec400d801a 0x213a0ecc0fd0572 0x76411f804d809a)))) (q (q (q (w 0x1e6c117834f00f2 0xdc16982d50176 0x1c0d4878d03ba 0x8fa0ecc00d04fa) (w 0xe6e0d4837990e6 0xd2c15a8231086d 0x159406884d507e2 0x8fc0b4816d00ca)) (q (w 0x6a40ec839b020e 0x10d401b82d7001a 0x1bc35a4007800e 0x22e42d2400d8b4e) (w 0x76611b8292806f 0x223a118c19d0785 0x77c393429385a2 0xa86150886c8737))) (q (q (w 0x179a1e1c44309b5 0x60447343d78302 0x101e0f2846a87b7 0x1caa17fc86f05fd) (w 0x5e43dc4409834a 0x10d61d38392881f 0x212a1a0c341079d 0x1384177427984f2)) (q (w 0x12443f8280879f 0xa06083816902da 0x1ce2017c463005d 0x28c19241418282) (w 0x3d416a80e5034e 0x69e21483ea81cb 0x19021f5c17b0b11 0x1afc2f1806b02ea)))))) (q (q (q (q (q (w 0x16b221bc6010b4a 0x5cc3e444438f96 0x15ec1828890889f 0x110c0b983ea88a3) (w 0x110e153888887d7 0x15e400e446b85ae 0x12160fa836488f7 0x13060fa87831079)) (q (w 0x227437682cd0641 0x9841338485088e 0x1356183875484c3 0xbc6122821305e1) (w 0x1ac30181070e41 0x77c47a44db80ca 0x10ac3ae882c89d7 0x1ed4360442b8f66))) (q (q (w 0x6dc0d986cb0b4e 0x1c46a452f82e2 0x11dc21f83988a87 0x1e422a9c3530c22) (w 0x15fc26e84cb097a 0xc0427b84fb0842 0x178c21b86bf04b2 0x12cc36b82b50cea)) (q (w 0x154c4858001086f 0x1c46281ad037e 0x10dc48544bd8002 0x4b415484f6886f) (w 0x19d42f187c90842 0x242c25988590e2a 0x224c38d885301ce 0x11e412186ed0636)))) (q (q (q (w 0x12f40fa8485088e 0xaa602b821b02e2 0x12f6180812705dd 0x178a230c4610569) (w 0x118425985c502e6 0xe140e9446190b2 0x39c230861103d2 0xa6c1508899114e)) (q (w 0x24a418481eb03f2 0x92c11481410002 0xaa41408321064a 0xefc3b387b283d3) (w 0xe16117801c8613 0x79413988e10612 0xc5c46a84330c3a 0xb3415487f7020e))) (q (q (w 0x1c0f482d305aa 0xcd43d944618002 0xd4c3f486110ace 0x154c21b80568aa7) (w 0x1dd4227443791aa 0x17142f186b30cea 0xd3c1a580650966 0x39c15c810908b2)) (q (w 0x8bc23d83a10612 0x176c0f282730646 0x154c16982d5059a 0x216421b8433089a) (w 0x4003846111aa 0x7a615481e905a6 0xd4c1dd856707cd 0x90c112879a8573))))) (q (q (q (q (w 0x7d413083250646 0x20f4c2a903d2 0x6dc46a42258a86 0x400381e90553) (w 0x12cc12c85a48777 0x154c41d83d087cf 0x184423b839906d2 0x23ca1e8c2d506a6)) (q (w 0x171433a86bf02f6 0x1d6425986d7056a 0x69c21544378a26 0x227418383230456) (w 0x69e1b28783088e 0x69c0f583e70479 0x50416682d511aa 0x15c00080070436))) (q (q (w 0x4ac16a8859086e 0x2ec000814107a2 0x176a191c1e90776 0x18721e8c321060a) (w 0xeec10d83d1059a 0xc8e0f483230af6 0x99e16982671079 0x153c281853b10f1)) (q (w 0x23540ab88231242 0xb4e41187da82af 0x55c33986c70d7a 0x1140a8841b10b2) (w 0x74c14e808d0092 0x1c6c15e885301ce 0x9b40b881b7033e 0x92c130831b0632)))) (q (q (q (w 0x11e43bc824300ca 0x1e0c133848503d2 0xdaa0abc32303ea 0x13dc28e87710afe) (w 0x49c26d81e982ba 0x6fc2f286030b4e 0x19dc0b881b7035a 0x55c32280070d96)) (q (w 0x8f40f581a6853b 0x1dc42bf851106d6 0x57427b84fb0a3a 0xdb4301813302f6) (w 0xb5412c84db0b8e 0x1b6c0a085a7059a 0xa7436086770436 0x55c32280070d96))) (q (q (w 0x10cc1c2879a8283 0x2ec0728309062a 0x2ee10d81070502 0x57427b857d0fe5) (w 0xff42e340e58266 0x1ad403b80e502e6 0x1b7c37185e50572 0x2ec30186c10cee)) (q (w 0x1b5400386cb124e 0x504493845102ae 0x55c322821b053a 0x153c297836a8177) (w 0x13d428e87710afe 0x224c301870f09ee 0x194130831b02e2 0x1de412186770d82))))))) (q (q (q (q (q (q (w 0xd9436d86e308f2 0x55c353826703ea 0xb3431c40bb8176 0x1c0d688d481cb) (w 0x215c3b9812a8283 0x504000412b80ca 0x12a425585048283 0x108406b873f0996)) (q (w 0x1dc42bf84bd0d7e 0x57427b84f10a3a 0x19d43008301024e 0x12cc37085c50bc6) (w 0x6f40df812b02af 0x2ec1558141044a 0x1c154800102e2 0x49c0f441418002))) (q (q (w 0x1794301812b0cee 0x1b2c0db81ad037e 0x5c40a08645000e 0x13407541418176) (w 0x5b416a804906da 0x86c083828102d2 0x4ac1f58156809b 0x4ae42c83fd0556)) (q (w 0x7424b82330f35 0x9f41e383c9064a 0xff4095801d8f1a 0x504026821b044a) (w 0x3942ed412b8176 0x50410d812b00a2 0x7405f412b8176 0x1fc420d82ab07fa)))) (q (q (q (w 0x1c36586d50d4e 0x394448401d8176 0x4ac301801d00a2 0x86c0a0804d0002) (w 0x86440a401d8176 0x1e0c133883d059a 0x9bc43781f50486 0xada00ec0bb003a)) (q (w 0x89c1a7404d8682 0xf7c2f84051848a 0x6542ca40bb8396 0x4ae0ce8516817f) (w 0x1f4a0a0c73110c1 0x34c3fa41578106 0x20c0e241a78586 0x6f60d78424836f))) (q (q (w 0x48a05fc0bf0b6d 0x17c20d7c0dd035e 0x6142e541e9922a 0xbc20f4c1e90322) (w 0x3f43b4421b89c2 0x89e0cd8884844b 0x8ce20e82fd097d 0x7b613581ed0485)) (q (w 0x161a066c0d30199 0xbba122c199032e 0x14ac28f830f0bd2 0x1ccc199835484c3) (w 0x92c0254267800a 0x38e07181508503 0xa7619783310731 0x240c16180f505d5))))) (q (q (q (q (w 0x76c01881cd03a2 0x73611f83168063 0xaa619883750f65 0xfe436a86a70691) (w 0x6342c342b787f6 0xae60828700831b 0xb560c481930b11 0x170a0c6c18d0b55)) (q (w 0x52178c5a30326 0x23a432d43098326 0x218ac6510b22 0xb540c643198ef2) (w 0xb560998414831b 0x11142df88cf0bf5 0x16dc0b985f08637 0x5f42d543238baa))) (q (q (w 0xd561708886869f 0xdae1ca88ff0479 0x167a1b6c17d0cf9 0x91612285bf0326) (w 0x429284f511e5 0xa36065828c870b 0x15721a7c177069d 0xe9435e439989c6)) (q (w 0x23cc2fd43bb8d56 0x5dc2fd43d18d72 0x5de0f486830bbe 0x20f4c271048d) (w 0x2fc34143e7843a 0x1cc413040bf848a 0x1c2c34343eb8872 0x10ae41e8000884b)))) (q (q (q (w 0xd3c2d681890b95 0x7dc31743238646 0xd3e10e81d283ef 0x10ce036825f0f09) (w 0x10de36581850c05 0x111632a81850bd9 0x6de0b481b702dd 0x113625a84b70dbd)) (q (w 0x21ea227c4b30cbd 0x1c7a228c2c31062 0x1c6c16182c5050a 0x8c0f9446183ea) (w 0x11b4172858c83e7 0xe1c205446d83be 0x118c42089130932 0xb8440a440b90de))) (q (q (w 0x1bcc46642e585ca 0x1b40af415b82b6 0x3b420786be890b 0x178c2e282ab1086) (w 0x6a40d981b90d92 0x1c6445b440f837e 0x118c137840b0932 0x129429085e28817)) (q (w 0x9d412888ad06aa 0x11b436984711082 0xaac33a86e108c6 0x146420544a9889a) (w 0x9bc4208475099e 0x1b22015c46d0056 0x75c1d8817111f6 0xb8415384af0642)))))) (q (q (q (q (q (w 0x1cc42d28251115a 0x124c2c1827d04ea 0xac23884a91082 0x1b4c23684630dc2) (w 0xae22682ab0d46 0x1fe2153c8270e89 0x113435186d306ea 0x163c2e6823c85c3)) (q (w 0x180404a864304b2 0x156c3a984ff0e3a 0x1b642d281950e1a 0x1b241a885c50766) (w 0xfec1fa84030ff2 0xd4c22686a30da6 0x1ea403287450742 0xac438242e185c2))) (q (q (w 0x1dc12b82af04ae 0xac6201844c855f 0x5a406880490a65 0x1b4c44d435182da) (w 0xfec22643b38d46 0x12641c387f88817 0x118c12584759082 0xabc03b86d90f0a)) (q (w 0x1acc22686a30da6 0x5f416380ed05c2 0x11d2157c2b10b8a 0x1a8c369846304e2) (w 0x210c1578001089a 0x5442f142af8556 0x44417a80d5027a 0x156c29684ef11ca)))) (q (q (q (w 0x161421e8389024a 0x1a8c36987f90f62 0x5f416380ed089a 0x1bea06ac2b10b8a) (w 0xe9409ec52b0e62 0xa5c05e850088eb 0x1c74088807100e6 0x10f42ad84ff09de)) (q (w 0x11d447280ed0b0a 0x1a84368825b04ba 0x17140be82c70c46 0x102c36483a50562) (w 0xc4a05ec2e10d66 0x5f416380bd027a 0x1b241d282b10b8a 0x1b6417086b30816))) (q (q (w 0x2f61558843055e 0x92c23180d50931 0x1b421987850db2 0x1b2405e85a50e82) (w 0x1134163817d0816 0x210c07682e10d66 0x2f615885c50556 0xb8435983a70879)) (q (w 0x96e1fd86c881ab 0x57c27a854f01aa 0x1acc226806d02f6 0xac42e280ed05c2) (w 0x1e941e087f881ab 0x1b4c23180d50b4a 0xb9206ac44d0d46 0x202419281f700a2))))) (q (q (q (q (w 0x1b4c03280770002 0x7bc20785a50d12 0x1940008809048e 0x156c27f871d1202) (w 0x1b240bf83a5087a 0x1acc22685a507f6 0xac42e280ed05c2 0x2f434480d50db2)) (q (w 0x1b220f7c2ab1086 0x11341fd83a9087a 0x5ec0af84f50a9e 0x1b415885c501da) (w 0x1a2406a86d903de 0x1acc1558843017a 0x156c21e40bd85c2 0x35617086b3074a))) (q (q (w 0xb1c076c7ff0ce9 0x14ca0f7c2b10b8a 0x22040b6810501fe 0xf842a2425d833e) (w 0x30c265813f09b2 0x19d420a83010ae2 0x494299803b0d7e 0x5b40b5810501fe)) (q (w 0xee05e86230d42 0x15c423f82ad0059 0x15c415984270c4a 0x19c35f802d8cea) (w 0x15fc01d840f0b4a 0x10ec2a785510a8e 0x1a2412e85e3084e 0x13bc27984e103de)))) (q (q (q (w 0x1a8436880d50a5a 0x2f415885c50c46 0xb8435983a500ca 0x19e20e86be8077) (w 0x6a43a7805104a1 0x7bc34488090736 0x19c21d855b0a5a 0x1a403a85a50002)) (q (w 0x1134369803b002e 0x19405e82b10556 0x5e17086b3074a 0x1b8201dc7310879) (w 0x5e226825b002e 0x113435f841f04b5 0xa242a0856c80a3 0x35c14380d9095a))) (q (q (w 0x15c42f5813f0996 0x1b8433a8301025a 0x13cc27085470afe 0x20fc2ad854f0aa2) (w 0x12d435f840b0d92 0xac42e282e10d66 0x1f8c22c405180a2 0x153c22e853b00cf)) (q (w 0x1b2420e87b50a06 0x96427e86bf0816 0x190c2d288a3076a 0x94426a857b060e) (w 0xaac36986e10736 0x97400b82e10d66 0x2f402885e306aa 0xb43704051889a)))))))) (q (q (q (q (q (q (q (w 0x14ec2bf839306e6 0x153c2a884ef09c2 0x1b4420f883f0ab6 0x171435986230d42) (w 0x67c2f180170562 0xb840d488a30b4a 0x2f402881ad0d92 0xe9412d40178d7e)) (q (w 0x113417080f90d66 0x1b82016c40b0d92 0xb400b868903de 0xb60cb825a802f) (w 0xd54298857b04a1 0x6540c585a50bc6 0xb4344840b0d92 0xaac22686d3002e))) (q (q (w 0x5e05e82b10b8a 0x1b8435f841d0055 0xae00b86d9017a 0x1b6420e80db0ce9) (w 0x1a240cb844d002e 0x1b8415885c50056 0xae3a0843c802f 0x113412d80170d7d)) (q (w 0xb14125842a802f 0xb618888e3061e 0x7d432180370479 0x14600b865d03d6) (w 0x144359803700cd 0x14ec26e88e908ba 0x1acc29285290a1a 0xde2d2825f1146)))) (q (q (q (w 0x19d4177812d0d7d 0x1db40f582c3050a 0x19404a81630c86 0x149428d80170cba) (w 0x178c3c081710622 0x190c36b81a104aa 0x254042809106a2 0x1a2436983dd0f9a)) (q (w 0x5c32e8107003a 0x11c424a406987f6 0x11e4391407588ae 0x1b6401b8001103a) (w 0x1a24108820b00ea 0x41c1608069003a 0xde00b865d07f6 0x190c0d585d90ed9))) (q (q (w 0x1a240f581f500a2 0x5c32e8107003a 0x8fa028c06907f6 0xbaa034c1ab109e) (w 0x1a41608299006e 0x149428680510586 0xff42e282cb0626 0x197400e8689020e)) (q (w 0xde1fd86df002e 0x16942f181351065 0x64c0c4816d02d2 0xff42e2803702e2) (w 0x1974083801d0d12 0x205201bc3fb002e 0x1d42b7829908ce 0x7d444983fd0586))))) (q (q (q (q (w 0x97c12a86d90002 0x41c00e86890da6 0x92c1fd80170cba 0x114c41586d880a3) (w 0x190c1f8825707e6 0x774389806906a2 0x92c02885a50356 0x7434486a30da6)) (q (w 0xfec00b865d020e 0x8fc439878080a3 0x7d418b40698356 0x3ac03ac005109e) (w 0x41c0b681690092 0x1a24028803700d2 0x5c32e83fb003a 0x1a40d0878080d3))) (q (q (w 0x743448051006e 0xde00b865d07f6 0x13d429287ff0dc1 0x19d401b86010302) (w 0x7434485c50596 0xfec36f80170cba 0xbac04c88fc80a3 0xa64002800b0f9a)) (q (w 0x1c6c16187f5034e 0x18d435f406983ea 0x18040c080690c86 0x743448675006e) (w 0x1b5c02880170cba 0x1bcc35f406987f6 0xff4028806901ce 0x1a2436b81810cea)))) (q (q (q (w 0x5c32e83fb003a 0x1b62028c0370c02 0x1d2c12582570abe 0xd4c22986b300ee) (w 0xdc300817d00a2 0x1b7c00e86890596 0xfec0fa864303d6 0x125a034c0170cba)) (q (w 0x92c12b86d90906 0x7d4321801d0d12 0xf143d980170cba 0x1b4c02886a307e6) (w 0xf7435940bd87f6 0x2f43a5806500ee 0xdc300817d0da6 0x1a241fe85c50596))) (q (q (w 0x190c0f586df003a 0x5c32e83fb03ea 0x1dc38886b2817b 0x6d43c040c380ca) (w 0x11ea05bc0b701ab 0x7c05b804501aa 0x14941e383c9061e 0x92c12b84f50db2)) (q (w 0x14cc061874b02be 0x1a405e80e70202 0x7d40fc81f10c86 0x18040be805103d6) (w 0xff42e282cb006e 0x5c32e801d0d12 0xc3a034c3fb0dbe 0x190435f40b78f02)))))) (q (q (q (q (q (w 0x178c05b852509ea 0xb2c01b860102fa 0x5c32e801d0d12 0x110205bc3fb0dbe) (w 0x2dc02881b50766 0xf1205bc3fd0b8a 0x19405bc0b707e6 0x2f602886a30da6)) (q (w 0x14435186d3016d 0x30c1a986b2816f 0xa2c22840c380ee 0x202c10e81d301d6) (w 0x91c138826306ca 0x30c00082690ef2 0x1a8c03480bd016e 0x18041fd80170cba))) (q (q (w 0x1a2201bc051006e 0x5c32e800704ae 0x1422028c0370d92 0xa7c0b884c508ba) (w 0x202437688530826 0x7d441e82bd0496 0x1c00086a30da6 0x1a2416b80370d92)) (q (w 0x1a22034c0170cba 0x2de00b865d003a 0xb5c41e406980d2 0x1a436c826f016e) (w 0x1a8c34480070002 0xdc36480170cba 0x2de080853280d3 0x2340af87410779)))) (q (q (q (w 0xdc364806500f6 0x5c38d865c817b 0x30e00b865d020e 0x197405bc109016d) (w 0x8743bc40d5802e 0x1a43008185017a 0x39c06a80370d92 0x1c6c00b865d0186)) (q (w 0xb0a05ec0170cba 0x7d400b865d016e 0x5c3bc865c8187 0x202c10b877881ab) (w 0x197405e82db05a2 0xbd41f640d7802e 0x65c3df830f0bc6 0x1a401b86c90b8a))) (q (q (w 0x2240e1874101f2 0x1ec0468049008a 0xb14185800b01ae 0xb742e2819705a2) (w 0x1b2400b865d017a 0x35e3708069006e 0x65c04980810055 0x1cc403480370d92)) (q (w 0xfd420340818a56 0x10c41d086d904ca 0x202c35186010df6 0x17140cb82db05a2) (w 0x5c32e80bd05ba 0x1cc403480370d92 0xaa049c5a50a56 0x17140cb8093044a))))) (q (q (q (q (w 0x5c32e80bd05ba 0x1cc403480370d92 0x12e2015c5330a56 0x1bec21c83a30672) (w 0x21c04186b30c02 0x65c25d86a10da2 0x1cc403480370d92 0xb742e286e10a56)) (q (w 0x21e00b865d017a 0x4d43a085650875 0x21c049802b012a 0x14ac39880810a66) (w 0x2f416e85c5032e 0xdc36480170cba 0xb1407680d700d2 0x2f416e85c5032e))) (q (q (w 0xdc36480170cba 0xae06a86e100d2 0x146c17682850185 0x19d417e87ff0a4a) (w 0x1b8406b802b0426 0xb742e28197058a 0x1b2400b865d017a 0x13aa015c069006e)) (q (w 0xb2c3c240818416 0x3ec30080bb0b8a 0x1b2438d889301ce 0x1b7c034830b006e) (w 0x90c125877900ca 0x5c32e802b03ea 0x180405d87848057 0x1974073810701f6)))) (q (q (q (w 0xc2c01b86c9002e 0x3e4189408780d2 0x1b642d28199075a 0xa64405826504c6) (w 0xb1404382c30416 0x90c032824b0056 0x1a401b86c90ef2 0xae00b865d03ea)) (q (w 0xb0401584790fb9 0x24e00b865d03ea 0xac04982191015 0x7d416082c30532) (w 0x2da049c0170cba 0x19740158093043a 0x1c240af402b802e 0x2144444409380d6))) (q (q (w 0x3d42e240bd85a2 0x19740c281970c02 0x1a401b86c9002e 0x197408386008187) (w 0xe941de40d5802e 0x3661bb87a881af 0x19400b865d016e 0x190c06a80770d66)) (q (w 0xe8421e40eb8056 0x1b2403e8353073a 0x5c32e80b7006e 0x3ac0af84f50a9e) (w 0x2de06a80c301ce 0x21c08882970499 0x188c25c82cb0846 0x13b4015864300d2))))))) (q (q (q (q (q (q (w 0x57c27a852509f2 0x30c07580d501ce 0x1b2432e80fb0b8a 0x21e3688017006e) (w 0x21c076c3390dc1 0x1acc21e83a30872 0x1b2435086d1016e 0x57c27a854f006e)) (q (w 0x35406180e701d6 0x10e41d580ec810f 0xdc36486a1087a 0x1e240fe829503aa) (w 0x24c10f862307b6 0x1b4403483d704aa 0x1ac0af84f50a9e 0xac32180870b4a))) (q (q (w 0x21e06a80c301ce 0x10c00d81fd0dcd 0x57411e823b0182 0xa5427f875302be) (w 0x1e7411683668037 0x14ac1d1803a8087 0x1b8406d88030672 0x1c6422f824b0d66)) (q (w 0x12ec23187f90972 0x1a8436886a30da6 0x5c03480370d92 0x1b2411986be8077) (w 0xec36f8069006e 0xf0a01dc6e10cea 0x1941ee40938402 0x1b8402086be816f)))) (q (q (q (w 0x14403480370d92 0xac321803b0db2 0x7ac3a5402b8cea 0xc4c00d83108077) (w 0x1d4c488401b8a5a 0x207c29940518a5a 0x16940b28227026a 0x66430085c50bc6)) (q (w 0xac0c281970322 0xdc3648069010e 0x53200bc0170cba 0x1ec405c402b8f62) (w 0x1a60558152806f 0x21e02a81370299 0x5a2055c3a50a69 0x2340e840c1834a))) (q (q (w 0x35608486128187 0x3ae114822f0171 0x244a076c23d0001 0xf1422040f588c6) (w 0x32430940f98356 0x4cc20c870e81f7 0x42c0ad866a8223 0x4fe12f848e8217)) (q (w 0x10ea0adc41d0871 0xc543254165875a 0x10f4273855482d7 0x248c18f41a5813e) (w 0x7d43ef801c8357 0x92403d8282836b 0x72c341404b8096 0x74639e84bc8397))))) (q (q (q (q (w 0x75625e812711d9 0x2e2034c0ad00d1 0x1bc43f041b98372 0x9942b941ef84be) (w 0xfec003861e83fb 0x17ec0be81ca8403 0x1e4a05dc0bb0b7e 0x17ea0e5c39d087e)) (q (w 0x222c3634211908e 0x208c08942139046 0x44e3db808d00ca 0x167c372831b094d) (w 0xea41ca421782aa 0x8b607a869e844b 0x1ab2119c3ef0395 0x58c1fd85f705a6))) (q (q (w 0x116c23c87790d56 0x119420983ef02e2 0xb5c3c7826d101a 0x2124065869101ce) (w 0x19a40fa84c1003a 0x8ee0da801d05ae 0x74126c2d70981 0x96e1a981ca84a3)) (q (w 0x1e0c12d80230185 0x212449480cb0826 0x9b400e82d703ea 0x30e0da823b04a2) (w 0x6d61978331073d 0x8ee1cf837f0739 0xb5c26284530395 0xfa41a341cb803a)))) (q (q (q (w 0x9cc20982518396 0x1e3c10188a10452 0x96e013801d05ae 0xc9431e81ad0dc9) (w 0xc940df8232835b 0x8ce00e82d704b6 0x17ec10b88270165 0x6d40f580070466)) (q (w 0x45c1b8831f045e 0xc94073878f1142 0x7c400e82d704b6 0x94210bc001004e) (w 0x1e3c19282170c7a 0x85e12d801d05ae 0x6fc202828f0395 0x400382170d8e))) (q (q (w 0x7416b825b064a 0x4bc0e58738842f 0x72e0ef801d05ae 0x1e3c26284530f85) (w 0x1dca0efc1b505ae 0x1e3c0ef84af076e 0x72c0da801d05ae 0x1e242fd41cb842e)) (q (w 0x58c1fd86c70dca 0xb5c0f8873902e2 0x1c03281eb01ce 0x29420941638002) (w 0x40430f41df8e5a 0x76a0dfc007037e 0x1d3c053829d0202 0x1f40138001037e)))))) (q (w 0x76e00e81cb02c6 0x9e419282291141 0x1f40ef81db037e 0x1e3c01381cb02c6) (w 0x58e000801d05ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,106115153797167),(6,9150512881256066572303),(8,1026919682631073939),(10,657604719695413264),(11,114),(12,1121524415555100822),(13,71946493676246668789299004826024402958),(14,16644579511),(15,109962371203209),(16,62871485144761566481203340),(18,101167351849095),(21,564563831446265632590063108236),(22,96721223730091791860858912),(23,1121528813669064898),(24,614076899472173896322188918918),(27,564567458223796535720288551048),(29,50475051297868320851886094),(30,4169432588349073522705),(32,37782510941170765541015584),(33,136905372598445),(37,594269253753459172555980325003),(38,614085967080020912123780710544),(40,1072111387911702669827462397966),(43,16644964464),(51,12323469967616364896270),(52,66498631664601462463430801),(58,824246703410536592),(64,100617193644201),(67,66496823753066854013345931),(73,36271648728984866989113378),(85,4169401053257620783118),(91,125358218330127),(93,1008911880251703329),(94,1121528810648805542),(95,1008911879848984609),(96,869282149592932502),(97,1080970025723355214),(98,544757696257681158551681302668),(102,116010826260627),(106,7084373966059203543104),(107,1292595221972508704),(108,13892698251),(109,616566981956874076480680189984),(113,4462655056206179551408873255616652),(114,869295345544462493),(117,7674696810111240904840),(118,1360182748199043086),(122,16712081603),(123,720663361889706126),(124,68917073743775511530954897),(125,7084247865269100265536),(133,1288115257482666006),(135,1945599024791339022),(136,27506087995559712257204238),(137,39880389706267734730322532728976957462),(149,6752224489640446550161),(151,616568195125877223662843969680),(152,8412728729037172129949),(158,1445708812069117983),(159,13577312604387119996945),(160,1932106369059119136),(171,788217356233130129),(172,16644243480),(173,1585335794821455904),(177,72543186998219611311497367),(178,12987016787981905428497),(181,911196412064140109638250856502),(187,1008911880251736097),(198,702645114417717281),(210,29319402820896926455676940),(211,116010759012502),(213,72542670466868099532832912),(214,477900472245896686752781566001),(215,55616380669045303061651592),(216,1026934525165486219),(218,13893132430),(219,554655172496268449266531500182),(220,62871263855890825760309384),(221,8412728728487013326993),(222,56825306493165181198278795),(224,1121528810715914419),(227,166029410197518),(228,16644292638),(230,6752292045284460085382),(231,873792345753075846),(232,10588994080701652656157),(233,124806851911818),(234,37781108803954885181751310),(235,8892357587952331268290),(236,1080969473349263407),(238,824246703410520199),(244,1085463728604979342),(246,1085468127255675049),(247,279798327561780294207553093649),(249,824254950485975175),(251,96768768483463),(253,819750800968704134),(254,72846193157825370428661928),(255,1621361843598065703),(256,75262753538462123432132655),(259,12081062034),(260,9150666049830000328902),(264,123155906273310),(265,1080987069696835665),(266,1342097980676988938),(269,130872714015405558066536474),(273,1026919682966642856),(274,12322933991431280402446),(275,824246153520562329),(278,16711704688),(280,87421711687819),(282,136355548913776),(284,1059696320886729280101571313679),(285,113813212414094),(287,824246703410528401),(290,1008889889078911009),(294,1121502422369697967),(295,13892763794),(297,1026919682631073959),(304,1059731987518848873676346228762),(307,13892763783),(316,869295344739156113),(319,8855301948225745174700),(320,96218408640561),(326,12416606359),(329,1121523862846480534),(334,13960339651),(336,103916131229846),(338,123708816728209),(339,9187505483235408232593),(340,125359426756811),(346,16644685902),(347,123709286875256),(348,87971601719431),(356,11806208973589042167833),(362,12765561280206010277919),(371,1121502422705111193),(372,1116998273120780461),(376,8855121781696299016225),(383,9187564043773922443440),(388,44131105699797613446176793),(396,100616723611694),(401,864778000343957537),(409,14228807826),(416,1008923428546789520),(419,125358554341518),(422,940939013525403965817992208413),(423,1022417732472496279),(427,124258706972807),(430,13960339661),(432,15571108047),(433,7708172398804647232075067671666717),(435,136905372598448),(437,827035228701664509740657795086),(438,878307482668359705),(439,16108036281),(444,824246703410618513),(446,15570616391),(450,97022716900882642953830431),(460,2957581),(461,16711688361),(472,8892357580805304344770),(474,869298093987979421),(475,8412670175645416308881),(477,1080977166776877137),(486,1080987069898670224),(487,1950091627960090650),(488,708169408146739452767197585440),(490,4169450602747650113553),(492,96218408804491),(494,125358218330254),(495,711652310518341665),(499,11476754478),(501,3712052368799886920996101854330906),(512,125358017364121),(516,106113543643278),(520,869298094524833937),(521,1121502422705299616),(523,2744641),(524,1292583126337929242),(530,8855301932278463569979),(535,15034196124),(536,1585329197751205905),(538,12322861933837510909966),(539,9150593953745940783137),(545,1121528811051483317),(546,8264961087019841667105),(551,136351656599606),(552,58639654561377445085495434),(559,136905372590285),(560,453138950417373309717425946650),(562,103916131229862),(565,9187564022333110149301),(566,136905372475561),(567,16443138194),(578,10551893412126692392977),(580,8892357580805304238225),(582,4169450606599229530144),(590,114363102503110),(600,1080959577744744497),(606,11585118260681968443421),(608,101167352119471),(614,96768164479022),(616,1728658),(617,7158165463547197513866),(619,14942159955973048975366),(622,3481969),(623,1292559484488826894),(624,3547451),(626,136905372745894),(628,3547409),(629,101167352111273),(634,3383583),(638,100067437764751),(639,3547423),(641,34155991763780352463994912),(643,720663361889706131),(646,3383599),(650,34155991687194967395319822),(651,824246703410593939),(652,1085463728873529489),(653,3383611),(654,3416379),(657,80273610948675),(662,3547457),(667,788217906391629969),(668,1080944184179867760),(669,3383631),(670,3481935),(675,3383643),(676,8117288055794293702795),(677,1932094823784398874),(678,1116972981198831736),(684,594278926414552331282430550159),(688,436892596644823057),(690,15033663581),(692,3579028681705518579744),(693,111526764432600378628030481),(695,1116998273120706712),(696,11585118278274758623261),(697,1026919683100868776),(699,11806208973589243494429),(702,4612203982417885093917),(703,3416445),(704,2007220),(706,3579028655864109285398),(710,136904768422068),(711,4169432588351288246304),(727,684627416971264024),(728,824246703410585742),(743,932333094467453073),(771,6715331001493094449206),(772,8412728714190879137937),(774,819735405792378934),(776,136355549823183),(777,864771402066083904),(779,14094090375),(780,4612208486017445355549),(783,1008886590141939808),(784,309514329630138468605683433504),(788,3579078213603831447581),(789,98967590600828),(794,86441553675605619815735313),(795,869291496448450713),(797,7121294492848293650486),(798,869295894964723857),(799,869296444452053046),(803,1360178899908419598),(845,873796744135131270),(861,136349106462736),(882,8264925050529462878257),(884,864786795631353905),(885,12322934001327489499206),(886,8412584596255769239727),(887,2629919),(888,1292568831210160160),(889,10551947470165694996502),(890,1292568830941724704),(891,1008859099196284955),(893,1585320400517603359),(894,3579028655864109285390),(895,1121523863517585558),(899,1080949679992873053),(903,10551947470165694996494),(907,100615985512590),(909,101167352111254),(913,127558516924591),(914,19647258394216945615552526),(916,87971601793177),(918,1121502422705299632),(919,123705729695897),(920,3514721),(922,1445708812874547232),(923,1292586425543950368),(924,72542670448848202592682128),(925,11621863147636018077725),(929,869295895233167516),(930,13960339658),(931,3579082717203525926944),(932,716150961873731630),(933,19647110820272602746191886),(934,8264857495984155508782),(936,127556637876399),(937,3547439),(939,100617260753046),(940,3514655),(941,1932159145617358880),(945,1589797059895279630),(947,1597590),(948,932341340804694166),(949,16644571200),(951,87971601817747),(952,3416411),(956,100617059385486),(957,62871780463815627174445190),(958,5866749245605387747352),(959,85766269542459),(961,1597606),(963,3579082717203525926941),(965,1085495067303862445),(967,16711983288),(968,13577312602188029493265),(971,114363101986951),(972,87421711761561),(974,136905372827856),(976,455615435328185125307208048783),(979,1080943079768596527),(981,7084252354570109820987),(982,14094229639),(983,1026942225169875094),(984,125359158337730),(985,125359426732226),(986,106390084321065885076029457),(987,96218408665227),(989,1026944423790395545),(990,1013430876196315281),(992,15168299174),(995,115462009725063),(996,10551803340134145040406),(998,14094557334),(999,15369437304),(1002,132506319249577),(1010,24181431293125797785845777),(1012,1876175),(1015,75264524628598618993475744),(1016,8892357587952868016288),(1018,100616455241874),(1019,12282224775),(1020,136904500150466),(1021,1121502421899804825),(1022,15570952358),(1023,11806479192865622130720),(1025,11806479192865622065184),(1026,1585335794820972573),(1027,7600923336362504347663),(1032,788217906391597191),(1033,788217906391621767),(1035,14832787611),(1036,864790096045736000),(1037,7084337941660231131200),(1038,101716571013289),(1039,87421443252359),(1040,6752256015937081335950),(1041,1080977169931051089),(1044,7600882808919029833866),(1047,824246152782233734),(1048,100617260753031),(1049,824246152782291087),(1051,510083890325488161882828259462),(1053,136354475909272),(1055,12987016787981905813536),(1056,136905372827824),(1058,13577312602189237706800),(1060,1121502422369714342),(1065,101167352152230),(1069,7121262966551994310710),(1070,123707272380440),(1071,7600878300365559554063),(1072,1585329197751590944),(1073,716156463526002742),(1074,824254949143756935),(1079,16175112368),(1081,824246703410618515),(1082,4624867290104531573915252033724550),(1083,7084252339176946802713),(1086,7121168378859754864656),(1087,828762947488833683),(1089,788217906391654539),(1092,136905574195384),(1093,8265069165717538734161),(1094,828762948898177171),(1097,101167352111263),(1098,13087727775),(1099,96768768712870),(1101,1026944424931246237),(1102,124806650757288),(1104,8412526040113757872262),(1106,869298093987963025),(1107,101167352135827),(1108,101167352135855),(1109,8855139800492855271457),(1112,1026919682631098536),(1113,85765866643483),(1117,1116972981198831731),(1119,2031798),(1121,136354475171936),(1122,16644833376),(1123,711654509138894875),(1124,16643940442),(1125,2031706),(1131,16643940410),(1133,101167351980083),(1136,869298093786652817),(1140,13577312602188029632529),(1143,14020088509750865256508),(1144,75264044999732556069077149),(1145,86441553765684210439553055),(1147,136905372442797),(1148,1121524412534620214),(1153,7158165463545855164550),(1154,7600923328665922953231),(1155,79171347521552),(1156,8265136755452319170704),(1163,10551803340134145040398),(1169,1080963428250927248),(1172,103916198355110),(1175,8321753115),(1176,128107198865558),(1177,6789212565475876470904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400953,get4 s2400953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c011807d0401 0x72e0658200837f 0x3c3fc8343068d 0x6fc16b878f0396) (w 0x24a420941cb9092 0x77e16b81a903b7 0x1e5a0edc2d703b5 0x76c494872d015a)) (q (w 0x212416b81bf0396 0x7443e441bf803a 0x74649188528397 0x6fc00e82d70e5a) (w 0x720dfc00102c6 0x24a40df420187f6 0x58e0b1801d05ae 0x1ce20dfc2291265))) (q (q (w 0x152a10bc3250406 0x4b42b8851f0afa 0x1b342b286b90d92 0x85c0cf80070bbe) (w 0x58c15f82850582 0x804336801d05ae 0x173a114c001000e 0x8a60b182290352)) (q (w 0xc9413c829b037d 0x6fe16b84bb0826 0x147c3ac80b702b9 0xafc14286cd097a) (w 0x19b42fd85df024e 0x6cc0b882290f1e 0xb5c0b182bf037e 0x40038201003a)))) (q (q (q (w 0x1d6431a86b8816f 0x5c4035823d0a26 0x2dc10b859f0dca 0x19b436382290bf6) (w 0x58c16081eb0402 0x4003801d05ae 0x2dc1fd86ac816f 0x740618001000e)) (q (w 0x32c2378888816f 0xb5c061c8490582 0x702065c0b7003a 0xfbc3bd416385ae) (w 0xb5c3c783b1020e 0x9c1168889095e 0x122c13e8163057e 0x110c396416385ae))) (q (q (w 0x22820b1c2d702c6 0x9e15f802711ee 0x1cb401388f71265 0x9e16b878f0976) (w 0x1e3c013827504a5 0x32c00e816305ae 0x11b400e4027816e 0x72013c0b7004e)) (q (w 0x1abc34880b7005e 0x1c356402f804e 0x9e0008027005e 0xbe16a84a111dd) (w 0x14743b8857f05de 0x1074387813309ee 0x9c137824c8197 0x6aa013c0b7003a))))) (q (q (q (q (w 0xb3418280e50366 0x3961f982b6816f 0x21a095c1350255 0x92c0d64087833a) (w 0x954378815c82c7 0x1dc000406b80d6 0x6b623182fe8357 0xaf20dfc4df02c1)) (q (w 0x12ec3e7893304a6 0x168a0e0c01d05ae 0x11e422d421780de 0x2dc42941f383e6) (w 0x17ec03b81d50bbe 0x134c142866d01ce 0xb5c01388490582 0x1c3668699003a))) (q (q (w 0x1bfa05bc2010002 0xb5c06682bb1262 0x7e430f88a7003a 0xb5c0008007016e) (w 0x7ca05bc201003a 0x1c6c3c1869b0052 0x7416b81f51152 0x72c2ef4029816e)) (q (w 0xa1407381b310fa 0x212416081db03be 0x19b404e801d05ae 0x27600e81db02e2) (w 0x27400e82d703a1 0x80400080070d9a 0x274494872c813b 0x1e4204ec01d05ae)))) (q (q (q (w 0x16fc2fd86b90ad6 0x2de363866d0b3e 0x2dc28181130bfd 0x1fe4022838d0836) (w 0x11c423b83d90f6e 0x45c1f7845d08b6 0x104c1e684c502e2 0x92c376826d08de)) (q (w 0xb04073809d0982 0x1f3c013838f1092 0x80400e82d70976 0x276014800b001e) (w 0x1174262812f0b01 0x167c445806f0a2a 0x7416b838f0dca 0x1c363802703d6))) (q (q (w 0x80404e81f50002 0x1dc26f8916816f 0x44e0b881a90bf6 0x45e03b8127037d) (w 0x39c08b823f0bf5 0x177c08984130542 0x2c00181f110ea 0xb5c25d87cf0052)) (q (w 0x4003866d016e 0x80404e81eb03ea 0x44c3a1801d004e 0x177c33681eb004e) (w 0xc0f880b710ea 0x12ec3e780290016 0x4003801d05ae 0x44e100809d03ea)))))) (q (q (q (q (q (w 0x15fc364834d0d71 0x245c27b851d0ee2 0xc942fd817100ee 0x9c089824b02c6) (w 0x177c33686cd0d8e 0xc0f880b710ea 0x12ec3e780290016 0x4003801d05ae)) (q (w 0xa6100809d03ea 0x7401482d70359 0x15c204ec0070d32 0xf440cf85df11b6) (w 0x5c416b80270d72 0x1d64336801d0d9a 0x8f428785130a3a 0x7ac013859f00de))) (q (q (w 0x11ac209827d0496 0xa413a827b0382 0x30c003801d013a 0x1e014801d05ae) (w 0x4014826f0981 0x80400e82d7000e 0x16a4310859c800f 0x4e200ec5930b2a)) (q (w 0x10dc34540278092 0x2761d080428053 0x762cf88230039 0x1ada05bc0f1035d) (w 0xc0c33c40c3883a 0x542078c77f0ba6 0x1aaa013c045004e 0x9ac0fe40c38186)))) (q (q (q (w 0x45e0ce81dc8227 0x49e34383a50cfd 0x1eca025c21d0095 0x231c2e9412f854a) (w 0x4a6459866b0252 0x4fa09cc18103dd 0xe1c1b3413f8752 0x60403541639082)) (q (w 0x16fc0c885b680d7 0x6242ef41a98b56 0x6be259868a835b 0x3ce03f80f302cd) (w 0xd5c00181d304cd 0x1ffc37786f28007 0x7060028864837f 0x1a0c2ca84310d0d))) (q (q (w 0x74612b858e8397 0x5de0bb83fd0645 0xf720eac4b30bc9 0x12dc00b41db810a) (w 0x12440ff823c83bf 0x1fa43fc41ef84b2 0x1fe20f9c0f508be 0x13920fcc86f02c6)) (q (w 0xd220fec253113a 0x97c2d441ff8476 0x8063ff83130dba 0x8a63f48095068d) (w 0x7fe1a987e903fd 0x19a116c1a110e5 0x1dba033c0650482 0x1d8c0b2422f833e))))) (q (q (q (q (w 0xa643ab416584b2 0x83c10184588467 0x83e1d7849c8407 0x70a07dc04901f5) (w 0xa8c0a580271136 0x1a1433e82cf08ca 0x1c40d88a903ea 0x19a013c04500f6)) (q (w 0x1a1c1d4879108ba 0x1754013881904ca 0x15fc26e853d069a 0x13dc27d851d0ee2) (w 0x1a34340813302c2 0x1ec33f8595002e 0x206c30985f1011a 0x22a440e80e70cc6))) (q (q (w 0x7d4121824b00ca 0x1c3ab877901f6 0x1142013c7570202 0x7d433e8027043a) (w 0x1daa013c831000e 0x9434d804b017a 0x15cc14582990fea 0x9c0fa86850cfa)) (q (w 0x2ac3414025800e 0xd2c0b8876b07f6 0x26433f875100ea 0x2c06987cd06de) (w 0x81c343828d000a 0x78c132826310a6 0x7d43bc8065004a 0x960408007004e)))) (q (q (q (w 0x88c14580d50fe9 0x1a140408025043a 0x9601381f5000e 0x8642b982db0ed5) (w 0x9426082430532 0x18c40fa8685004e 0x12cc00b4025800e 0x12e1fd8158804f)) (q (w 0x73a03ac2851151 0x16ba03dc137026a 0x6a411882b90ede 0x9142df83df0616) (w 0x1b4328409982e2 0x1b435a40d58b22 0x156c21840fb8b4e 0x10a40eb88f08297))) (q (q (w 0x26604c85b682b3 0x5862c5817d0b0d 0x5840c981810b59 0x4cc17e82ee82c3) (w 0x606132889682fb 0x1ac20d4c2fd0195 0x1ba407641cf842e 0x75e212867281db)) (q (w 0x3f404a88290581 0x22604780890c3e 0x23e0fa80fd1041 0x1b1c10084170449) (w 0x130c3fc834b0f16 0x4c3ab80d307e2 0x8dc3a6806501fa 0x1a0c12282c50b3e))))))) (q (q (q (q (q (q (w 0xb44008866d000e 0x22416e86c505b6 0x1fe2044c08f0106 0x2541ee408f8026) (w 0x85e417860c8403 0x156a11dc73b0ae1 0x1d1c21c824b0436 0x37e06f81508437)) (q (w 0x18320a8c403117d 0x16443b782310572 0x6560bf81950bda 0x181a120c3fb089d) (w 0x205c120842f0c2e 0x16443de864a8483 0x22fa122c1870312 0x1fe445f424d87f6))) (q (q (w 0x194a128c64f0cb2 0x13842a3857f069a 0x20142ad854f0aa2 0x19242e8818b0cc2) (w 0x16ca12dc24d0caa 0xfc20a8c25b02a2 0x35407383d30042 0x1c3c37982d500ca)) (q (w 0xe041c586530e8a 0x13fc2a384030ff2 0x195421c855b0a9e 0x106c32485ed049a) (w 0x96e32c864f0f62 0x6142d982e70c95 0xd40dc425d82fe 0x524182863b10b6)))) (q (q (q (w 0x9742d9864b0b22 0x96c0bf81850306 0x17b4126865502a2 0x22fc32c864f0f62) (w 0x5fe0b887fa8293 0xae411782310c19 0x8be40f86068373 0x217212dc3fd0ca9)) (q (w 0x1d0a122c5d1048a 0x78c47080eb0242 0x16440c585b302e2 0x17440bc85ed031e) (w 0x18fc3d0863c81d7 0x3040b680c701d6 0x5c440f88630c1a 0x63c2c8818b0b66))) (q (q (w 0x174432a81790bda 0x31c03c8408818f 0x63c2c881790bda 0x91432a818b0b66) (w 0x29c20440c78ba2 0x3ac0bf88be81d7 0x63c2c881790bda 0x31c2e8818b0b66)) (q (w 0x1002063c2450caa 0x31c075c64f0cb2 0x19541f980f88243 0x196409085b30316) (w 0x195207cc5d10c9e 0x63c2d981218f76 0x196407c8591030e 0x31e06385d10c9e))))) (q (q (q (q (w 0x16cc32a81bb0b21 0x17b40b9817902ea 0x17443278659018e 0x197a063c24d085e) (w 0x62442e40f9804e 0x31c32581910caa 0x17c07540c78ba2 0x5ce06381710162)) (q (w 0x183432580f30889 0x51c0a180dd063a 0x3ce063805502e2 0x216a075c38901d5) (w 0x21c4314143860a 0x1a40a1864b088a 0x193c32c81230f62 0x3da034c0c702e2))) (q (q (w 0x192c222822f02e2 0x182403480e110b6 0x19640b980eb015e 0x1a606381710c9e) (w 0x1fe03c807f0c19 0x1fc22283250c95 0x182403480a701ba 0x19643278171018e)) (q (w 0x324011860c810f 0x21c01581230092 0x5c4327865901d6 0x1832015c069018e) (w 0x48c01180c7016e 0x5a011c06902e2 0x154024814d0292 0x31c0b8802300f2)))) (q (q (q (w 0xff4222402380d2 0x3ca02ac85b0c96 0x196405c805f0f76 0xac06381710c9e) (w 0x37403f80550046 0x31c034802301c2 0x18ec01b81528047 0x196416f82e310b6)) (q (w 0x47406381710c9e 0x2c4244827e8057 0x1dbc03f4037815e 0xba42228157006e) (w 0x100402f802b0c96 0x19641fe83f70806 0x46406381710c9e 0x181c28340238046))) (q (q (w 0x5fc325844500fe 0xcc063817101f2 0x196430480230146 0x1822015c0c70c9e) (w 0xde32c80c70c9e 0x192c222860701ed 0xcc06381710c76 0xdc0158023006a)) (q (w 0x4540de8862806b 0x31c0b8860702ce 0xd401580230066 0x5c0b881490057) (w 0x46c42d831c8067 0x156063817101c2 0x174054863f0639 0x192c02a803302a6)))))) (q (q (q (q (q (w 0xdc01a802b088a 0x8e06381710046 0x152410688630245 0x60c12d402b8c6e) (w 0x18ec01580338bda 0x164406381710642 0x60c090402b8046 0x8ac03083b50bda)) (q (w 0xac31f830702a6 0x31c0b8864f0cb2 0x96a015c0230b22 0xac01ac64b0332) (w 0x4c2015c0230b22 0x4dc3944037881a 0x60c2f6817100ab 0x31c01580370caa))) (q (q (w 0x8c2c886590c9e 0x5a4120801680bb 0x60c2f6805d10c6 0x196401580370caa) (w 0x164406381710c9e 0x474190402b8046 0x5c40b4802b028a 0x164401a80c710c6)) (q (w 0x31c0b880550046 0x8e01185910066 0x1952015c1710881 0x31c0b8824d032a) (w 0x59a011c0230b66 0x118c0b540338c0e 0x4b4360403588ba 0x65c0d640378bca)))) (q (q (q (w 0x17443b868280bb 0x117422c405d8132 0xd0c1db835c80c3 0x1d4c29d836a80d3) (w 0x16442ad854f00de 0x1e741d083c1087a 0x58c24186510496 0x8c32d88f908be)) (q (w 0x18b4128824d0caa 0xae442f407f917e 0x11640f581fb047a 0x2b4101858f08ba) (w 0xe941c7862d0496 0x8c430855b0ea6 0x7c03081d0810f 0x6740dc80af0c96))) (q (q (w 0xe3c011806510be 0x18ec2084061874a 0xdbc23481d10c96 0x266245802308ba) (w 0x192c1cd863b1149 0x11640f5823d04ae 0x18b419f808700c2 0x8c430855b0ea6)) (q (w 0x67401940618712 0xd641ca806510be 0x264030834b07de 0x18b41288151079a) (w 0xe3c24588bf0806 0x21842a7853b074a 0x8c03f824d0caa 0x2c400f84588067))))) (q (q (q (q (w 0x7c05c40218042 0x2ac1a5845909fa 0x6a010c02100ca 0x192c2f6885f04ae) (w 0x26401081b3033a 0x1934305865700be 0x156c1d2838f067e 0x7ba010c02310c2)) (q (w 0x120401f80530732 0x27c050843506be 0xf412c83d500de 0x137401980210b22) (w 0x15543a984e90a76 0xe94430855b0a9e 0x19540a8813b0046 0x18b4128837b049a))) (q (q (w 0x22fc20184bb0cc2 0x191c3fe402180fe 0x9642ad845d0ea6 0x1942c88431007a) (w 0x193c011834700d2 0xd0c12686550cb2 0xce03f862d04a2 0x8601980210ca1)) (q (w 0x1982019c27102c5 0x87c10a403d883a 0xb5425182ef05e6 0x151c26b850b007a) (w 0x156c2a780e909c2 0x196c1d288610b0a 0x35403980710066 0x182c03283470ca2)))) (q (q (q (w 0xd0c32c80230c9a 0x192420185b30266 0x195412882370bda 0x1982019c021049a) (w 0x1c3c27a854f02b6 0x93432a80230066 0x22fc32986490bda 0x66c40986068067)) (q (w 0x185a01ec83b0f32 0xfe002810509a2 0x11dc02740538066 0x85c22a805b08f2) (w 0x13e0b780ff07de 0xc4c0d282210125 0x5ac12f813f06b6 0x19c1ca81630cb6))) (q (q (w 0xb2401a804f00ca 0x1554296853b09ba 0xe9c21e855b0a9e 0x8c30582290ca2) (w 0x192425d83430caa 0x8401e84030b66 0x14c303824d04a2 0x67c325819d0b22)) (q (w 0x85a01ac03302a2 0x14c01a88830ede 0x86010803302a2 0x5430f81990c25) (w 0x3c43d5868c802b 0xd617e86808067 0xf61fd80270da9 0x10f2027c4b30da9)))))))) (q (q (q (q (q (q (q (w 0xb7439885c1032e 0xc3425b82510a56 0xd14027878f058a 0x206417e803d0d8a) (w 0x79c0f281e10c56 0x21bc1d0824b002e 0x19c422584490926 0x14e08481c0809f)) (q (w 0x111c25b87230cb1 0x65c0a0405f8892 0xc342e086af0a56 0x1f3c16282dd06c2) (w 0x12dc25986590daa 0x111c0008257002e 0x1b3c01e86c50892 0x206431582fd009e))) (q (q (w 0x19c40f281e703c2 0xf402f8016807b 0x1c0ef8658807b 0x4cc20c403d807a) (w 0x3c4331404f8de6 0x241c21d40338066 0xf4097405f8b3e 0x19e01e87f880c3)) (q (w 0x822034c03d0f65 0xf40084071807a 0x1ce01e87f08023 0xf7203fc03d0f61) (w 0xf42b94087807a 0x27e01e83b08133 0x22c2051c03d0f5d 0xf40d840a7807a)))) (q (q (q (w 0x2b601e83468153 0x226a057c03d0551 0xf424440b7807a 0x31e01e82a68173) (w 0x94a064c03d0445 0xf408940d5807a 0x38601e81fc81bb 0x1fba074c03d03b5)) (q (w 0xf40ac40eb807a 0x23e01e808e81e3 0x1a9201ec03d0401 0x83c03440f38966) (w 0x165c1d3856881ef 0xca40b48171033a 0x77c32681070656 0x148c26887ac81f3))) (q (q (w 0x41c09b81350fea 0x3e4082c1df0c9a 0x117c218869c81f3 0x156c25986a5011e) (w 0x18cc291825500a2 0x1a3c04a808b0122 0x5c003867b01f2 0x165c0b8871700ca)) (q (w 0x41c0828169033a 0x22e34b81df0c9a 0x19c04d80a502c5 0x33c38b8169036e) (w 0x100c14982070016 0x22c003832708c6 0x77c32687f7020e 0x1bac20b802c811f))))) (q (q (q (q (w 0x199417d808f0d3a 0xc9c19583290d1e 0x175c0c884b30d4a 0x1934003867b0116) (w 0x23e00b869703be 0x1f3405480d30a45 0x1934083808f0006 0x9543a5408f83be)) (q (w 0x3a431980650b2e 0x1c33d8757010e 0xb0c0f582bf058a 0x2460ef864d020e) (w 0x1bac1c8809d0d39 0x19942bb85250a76 0x12cc35282d101aa 0xb1410280910d1e))) (q (q (w 0x41c04782bf0586 0x64400b832b0652 0x1c33d808b0bae 0x22e34b81df0c9a) (w 0x4440738065010d 0x614196832b009e 0x1c33d808b0be6 0x1a4c34b81df0c9a)) (q (w 0x444349404f8cca 0x1994027868f00ee 0x17cc0c2832d0656 0x1a5c003867b0116) (w 0x1d12027c1df0c9a 0x74c00c407f80fe 0x2341cb868e8033 0xca410e877900ca)))) (q (q (q (w 0x23e0ef864d0656 0x663e080190ff9 0x7a42cb409183ea 0x1b404ec0650d3a) (w 0x24434783970dd6 0x14fc25986a5011e 0x1a5c00b832b0652 0x19340fa808b0be6)) (q (w 0x23e027863303be 0xe5c37583a70139 0x24619583290722 0xa4434e80931089) (w 0x7a418882f90626 0x1994040824b0192 0x1b43bc82470b2e 0x61419b861500ca))) (q (q (w 0x23c296867b0be6 0x244259853b0ac6 0x1a5c027863303ea 0x77c32680070116) (w 0x92c44b4081802e 0xa6416d83130132 0x39c3ab871b058a 0x12cc352808102be)) (q (w 0x22c2f98185002e 0x7d434b80070cf6 0x13c31981df0c9a 0x20604784ff0a5a) (w 0x18cc0fa81a70f99 0x1a3c0ef864d009e 0x3640e940918102 0x57c03287c1013b)))))) (q (q (q (q (q (w 0x204347809101ce 0x18cc0fa808f09fe 0x22c2f98185009e 0x77c32680070cf6) (w 0xfec079404f8d2e 0x1d12027c04f002e 0x8c43094081815e 0x1632045c12b022e)) (q (w 0x19a047c46905b6 0x19f40478819090e 0x21cc0ee81cc8123 0x5c402e80bb017e) (w 0x132420e8034814b 0x13142bf84a5098e 0x123421e845d0aa2 0x1d1433f8127014a))) (q (q (w 0x120c1c183870d0e 0xfec03384030d06 0x19f4331809105a2 0x1a34012823708fa) (w 0x24637a815c806b 0x28a052c19d06f1 0x17c2051c42d07ca 0x5842db859502f6)) (q (w 0x17d41b685b8815f 0x140958836819f 0x34e07e81350016 0x206ac88d10a5) (w 0x77c32d40d98eae 0x1a1c0eb878681e7 0x12c436387070bc2 0x3bc06086870ed2)))) (q (q (q (w 0x1cbc11385170346 0xa141e740f981e6 0x1d5c2ad81d7025a 0x84c04d843b0ce6) (w 0x1b1c2f0870701f2 0x89c0b881a302de 0x30407985170e5e 0x3bc35e800b000a)) (q (w 0x1c1c0c883ea8183 0x75c34385e10ce6 0xff436340f9800e 0x304092813501f2) (w 0x10e2060c0f301de 0x14da077c7071156 0xa8406f40f9833a 0x107439a87fe81bf))) (q (q (w 0x44625b865a820b 0x12c403282c50075 0x21c06681a705e2 0xf400087cd01d2) (w 0x30408880070d0e 0xf60b8876e8077 0xee07f803b002d 0x224c16281050db9)) (q (w 0x1c34386bd01a6 0x1b1c0b881df0cb6 0xec0ce81a10426 0x3bc363403b8ede) (w 0x3bc1fd805681df 0x4b40eb82610e62 0x178400386870312 0xec07e86bd0b86))))) (q (q (q (q (w 0xee33980f30182 0x6a060c4610001 0x554094401b809e 0x22e003808a809f) (w 0xc2075c0f101d5 0x1ac0004031800e 0x3c625986e281df 0x1c205ec1f50179)) (q (w 0x17ba038c33b065e 0x1c3a079c663030a 0x17d207fc41d0e6e 0x8cc38d4105912a) (w 0xc4c08680a08223 0x1a0409986628143 0x44e0ef8022821b 0xfd40564115800e))) (q (q (w 0x45e1df8068815b 0x3161f980b70189 0xfc2011c4b50045 0x61c2ea411989a2) (w 0x2ba08dc18d0b2a 0xff4057c069054a 0xfc08a81770012 0x3ce079866c8013)) (q (w 0x322057c0af0645 0x47612382490416 0xfc00487c70175 0xfdc1994121822a) (w 0x2ec1ac8121000a 0x1608a803f0012 0x12cc0d781910bc9 0x5c08a805d0806)))) (q (q (q (w 0x2420188c48013 0xe2004c11500ba 0xe605880b5041a 0xfe00480a50225) (w 0x454002803d0029 0x45405f817100aa 0x1df2004c009007e 0x16643b383fd0326)) (q (w 0x1408a800f0cfa 0xf608d804a802b 0xff409b805b0189 0xfc1848612807f) (w 0x5c43b783fd0096 0xf201fc005022a 0x1a201ec3fd022a 0x2400a803d007e))) (q (q (w 0xf628c8000802b 0x2dc0d7818903a9 0xfec08a80130056 0x141fd80171176) (w 0x8a015c3fd0096 0x1a40728013047e 0x240b8802b077e 0x3c08b4013802a)) (q (w 0x8e00480150026 0xfe403480590071 0x1e4007800507fa 0x54009802302e2) (w 0x9c01440058012 0x33c05740098806 0xff4004400f8176 0x2004c005022a))))))) (q (q (q (q (q (q (w 0x24007401384e2 0x1832002c115000a 0xae43b7823103be 0x1ae2004c0a5033a) (w 0x47438d400f8dee 0x3ea00ac1f50222 0x1b8a011c06503d2 0x7d401180278352)) (q (w 0x1dc013402b871e 0xa433b802b0002 0x6bc45f86c10d96 0x9e00b81550966) (w 0x40439282810a99 0x118401180e70212 0xd342f2402383ea 0x14743b8857f00c2))) (q (q (w 0x23cc03584f70d76 0x1b8c17e80230002 0x12cc0d788bf0d4e 0x9c46b8133071e) (w 0x39c2304023800a 0x8e0118016804f 0xa602780270215 0x1d2011c0231195)) (q (w 0x14740df817d058a 0xbf401386f309ee 0x8c15a40278266 0x56c39882388047) (w 0x9c17e80010196 0x1b2c33b86e30266 0x202015c4b3035e 0x8c01580398772)))) (q (q (q (w 0x144658017117e 0x541a787788047 0x12e01380f0807f 0x8d437183a501fd) (w 0x2027c0770966 0x8c15a804f0096 0x22fc46b88c91186 0x23a41ad80928097)) (q (w 0x24417c82f709ba 0xea43f2813909f6 0x3ec2d3870f04be 0x2027c6270266) (w 0x149427a88f30052 0x1a9c2f282fb005a 0x1a9c36d804f00c2 0x8c46b82b50966))) (q (q (w 0x8e46488bf0096 0x1b02014c09d010d 0x1842015c4b30056 0x83c07240298052) (w 0x8c01584b306a6 0xae1a980f68047 0x6bc0028023117d 0x540004023802e)) (q (w 0x19407380148097 0x7d406a8902802b 0x1dc12b801a809f 0xbc0be40558002) (w 0x149c28d85470afe 0x19a017c2fd0a4a 0x16607a879d0906 0x1adc2d4892f0ac1))))) (q (q (q (q (w 0x284242405b8d9a 0x200c2c985b500da 0x17629684ff09d2 0x3c01382fd01dd) (w 0x17c37d866d0d72 0x1744018668801f 0x16c007855b0a5a 0x58c12584030042)) (q (w 0x1641d083690796 0x2e2007c023096e 0x8c07a805907ea 0x82007c017001e) (w 0x71c00d4059896e 0x864053401b8ea6 0x9c0d580ca80b7 0xe9436e867305fa))) (q (q (w 0xbf4017802c80bb 0x1a4433486b70186 0xeec02e802f8d62 0x9c1c2802c80bb) (w 0x1ae436686c705fa 0x17e33686990d5a 0x130412182d100b5 0x117423484910496)) (q (w 0x194055405b83ea 0x1c8c3a8834b007e 0x155426e805500b6 0x19cc20e843b0ab6) (w 0x19bc307866b0cf2 0x3fc01381aa807f 0x1bf2013c6bd0dba 0x560998585002a)))) (q (q (q (w 0x5400080d711e5 0xbf409e802c802b 0x9c00a86950d86 0xbc3554015807e) (w 0x16402f805d002a 0x3e00b800f0046 0x8ea00ac2db09d5 0x9e30c8421093e)) (q (w 0x1c017c059002d 0x6d41fa81fe800f 0x15619a8070807f 0x8940f5845d06f9) (w 0x19ca02dc23d0f22 0x19ac2c986790f6a 0xa742ac81b480bb 0x1b8a02fc33d0676))) (q (q (w 0x1ca030c67706c6 0x8640004069816e 0x1b611b809a80d7 0x2038c237012d) (w 0x7d400040738486 0x1de041800080eb 0x203cc08d0001 0xf640004081812a)) (q (w 0x21e39180008107 0x732046c1ed0001 0x7dc0004091846e 0x25606e80008127) (w 0x204bc1e90001 0x604000409b9106 0x28611b80ec813b 0x2053c21b0001)))))) (q (q (q (q (q (w 0x8dc06940898112 0x2c607c8000815f 0x205ac0bd0001 0x44400040b79022) (w 0x5600a80008173 0x2027c04f0001 0x15f4013400180a6 0x14e0d08068804f)) (q (w 0x17ba034c0650159 0x2ee0038663001e 0x3aa05ec00701e6 0x8c0e440bf8342) (w 0x41c02540c5800e 0x5c062808100b2 0x324168804e8103 0x5418c84cd07ce))) (q (q (w 0x62064c0750f06 0xc064807900ea 0xfa00cc08100b2 0x5a01fc067067e) (w 0x6a434a40198032 0x1e633e86a90bea 0x214028814b0b4d 0x1b2c014810700ca)) (q (w 0x6bc11a84b304ae 0x64003802f002e 0x18c06f4029818a 0x28c0e2856f05d6) (w 0x7c40b4849d023e 0x69c06680d1013e 0xf8c05480e9049e 0xd4c08387670f9a)))) (q (q (q (w 0xa401780c5000e 0xa402a802a8053 0xa600280290072 0x1f400d855b00b9) (w 0x19cc12b866f00ca 0x6e00c80070cc6 0x19424e83a101fd 0x1a0403380ad06a6)) (q (w 0x19f42f886830d1a 0xae01480070cc6 0xdd400d80c700e1 0x17bc3368067015a) (w 0xbc00180190cce 0x1e434c401b8052 0xbd40a780328073 0x12412780e70e4a))) (q (q (w 0xe2403881c30016 0xdd424e80c700fe 0xd4c032803900ce 0x1c12b8403015a) (w 0xa401780030032 0x32a001c01b0056 0x1b7435e82fd00d2 0xac01480030d8e)) (q (w 0x95c02040038036 0x17fc2fd85f90c0a 0x64015801b0006 0xfec0144003802e) (w 0x72a001c0050006 0x7cc014401b8e62 0x6c28940038006 0x7ac16280a10e96))))) (q (q (q (q (w 0x7640d380cd0076 0x3a43e6811900ca 0x1c1a98107007e 0xbc001805f0032) (w 0xfec01481f30052 0x17b2001c0050052 0x77c003864b001e 0x6e01280198006)) (q (w 0x14ac3988211107d 0x17ec30282fd005a 0x3c2fa85f70bfe 0x6400180070176) (w 0x43437e40198036 0x49c40380070d06 0x6400385f10d06 0x18842fc401b8006))) (q (q (w 0x17ec1d282570c0a 0x6c00785f70bfe 0xc00c8007017a 0x1c012864a8033) (w 0x2ac15a401b83be 0x1941f8803b0696 0x1d402581a70fea 0x6445f8003020e)) (q (w 0x1adc31087488053 0x1cc055824b0cd2 0x2641f8806b0696 0x36405c81a700ca) (w 0x6c00180750192 0x41c0008029002a 0x322015c0590032 0xc015821300ee)))) (q (q (q (w 0x16400080290032 0x41c03a87f48003 0x164000803b0053 0x22446140018032) (w 0x40ef86550052 0x241432340018032 0x22c3a987f503b2 0x20fc2ea855b015e)) (q (w 0x19fc331841d004e 0x1a3434080070006 0x640838001000e 0x144087402980b2) (w 0x159401987468057 0x30a016c257000e 0x1c5c03281650056 0x740f581370696))) (q (q (w 0x1fd410b81190426 0x1fdc01680af014a 0x1c083802904ae 0x164001800103be) (w 0xa611a801d8032 0x11c130875b0165 0x1c5c2128707024a 0x92c3d38833014a)) (q (w 0xb6083803b0d0e 0x1ac410981cf0055 0x29431485e0805f 0x100c00f802d005e) (w 0x14e435e81190696 0x41c3fa87f707fe 0x19cc00386870002 0x7400180190076))))))))) (q (q (q (q (q (w 0xaa00ec0590052 0x1ab4109859f00de 0x1b3200fc6c704ae 0xa635c85df004e) (w 0x29408c834b003d 0x19b40838029015e 0x640ef86550006 0x400e80070d06)) (q (w 0x40c05b4001802e 0x684116809b0062 0xbec01b80c08033 0x12cc33b85e5020e) (w 0x40628019004a 0x1daa00cc8bf002e 0x1842f2401d800e 0x3402d401f814a))) (q (q (w 0x15fc26e801f0d76 0x143428d853b0a8e 0x200c29285270a52 0xad412b88bf0dc6) (w 0x5c25986770006 0x15c00c80c5003a 0x41200cc00107f6 0x193c003801d8046)) (q (w 0x41fd81df0032 0x4ac11880308003 0x21fc02489028033 0x7e16e87290b62) (w 0x2272000c0050001 0x2d403a8015013a 0x118c0ef8021010e 0x3fc34040158002)))) (q (q (q (w 0x192c01a879d0742 0x4003868d03be 0x2f40038683100e 0x8600180c5002a) (w 0x840018007001d 0x3e06283fb002e 0x18142fd821101b5 0x17bc062800107f6)) (q (w 0x1400780070be2 0x8603d80b0801f 0xbec20f812d014d 0x192432a86530ba2) (w 0x24c010809700ea 0x77c01e80770026 0x4e00d800f0002 0x1f54239804d0935))) (q (q (w 0x254046846705b2 0x2e406c81a70022 0x20c027803101fa 0x1fdc0008003013a) (w 0x4c45f8075001e 0x4e00381ae8023 0x6e2f280270dc5 0x8625986770d82)) (q (w 0x3c45f87f70032 0x4641a5802a8033 0x41c12a83a7015e 0xad435d8021001a) (w 0x4400180130966 0x230c00c800f117e 0x3c0298000801b 0x19dc360801b001a))))) (q (q (q (w 0x7a002c0050966 0x54002400d8336 0xd0448480e28023 0x114070804311ee) (w 0xffc0f8816f0526 0x20bc3fa813708c6 0x2bc0008009020e 0x405f800d0006)) (q (w 0x440078059000a 0x2600780590fee 0x2440b6800b00d9 0x41c0018007038a) (w 0x23c13b80e08007 0x118c083829303f2 0x3c00280590002 0x2c1fd80028017))) (q (w 0x3c02c87f70806 0x5c0088009000a 0x193c07a801c8007 0x1c0ef80010006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h95 h107 h108 h111 h115 h117 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u117 (R u115 Z2843 115) 117) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z985 18),(R u108 (R u107 Z2258 107) 108),(R Z3978 u121 121)⟩,⟨Z332,Z1231,Z2768,(R Z4069 u109 109)⟩,⟨(R u107 Z554 107),Z1510,Z3488,(R u107 Z554 107)⟩,⟨Z785,(R u98 Z1936 98),Z3875,Z785⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1095 18),Z2339,Z4010⟩,⟨Z378,(R u82 Z1325 82),Z2922,(R Z4097 u121 121)⟩,⟨(R u108 Z611 108),(R (R Z1655 u95 95) u128 128),Z3596,(R u108 Z611 108)⟩,⟨Z807,Z2011,Z3911,Z807⟩⟩,⟨⟨(R u1 Z205 1),Z1161,(R (R Z2485 u111 111) u128 128),Z4030⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R (R Z3097 u44 44) u64 64),(R Z4131 u109 109)⟩,⟨Z695,(R u98 Z1736 98),Z3697,Z695⟩,⟨Z825,Z2053,Z3933,Z825⟩⟩,⟨⟨Z293,Z1210,(R Z2671 u51 51),(R Z4049 u126 126)⟩,⟨Z497,Z1433,Z3339,(R (R Z4166 u121 121) u126 126)⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1824 u44 44),Z3823,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z909 82),(R u34 Z2137 34),Z3957,(R u82 Z909 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1000 82),(R u108 Z2265 108),Z3982⟩,⟨Z340,Z1259,Z2795,(R Z4076 u121 121)⟩,⟨(R u107 Z558 107),(R (R Z1551 u93 93) u126 126),Z3521,(R u107 Z558 107)⟩,⟨Z789,(R u98 Z1944 98),Z3896,Z789⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1113 82),Z2368,Z4014⟩,⟨Z391,Z1337,Z2977,(R Z4102 u126 126)⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),Z3617,Z622⟩,⟨Z811,Z2021,(R Z3917 u126 126),Z811⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z4034 u93 93)⟩,⟨(R u65 Z443 65),Z1406,(R (R Z3199 u61 61) u64 64),(R Z4138 u121 121)⟩,⟨Z717,(R u98 (R Z1745 u66 66) 98),Z3735,Z717⟩,⟨(R u18 (R u1 Z836 1) 18),Z2057,(R Z3939 u126 126),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z307,Z1214,(R u115 Z2682 115),(R Z4053 u93 93)⟩,⟨Z513,Z1442,Z3399,Z513⟩,⟨(R (R Z773 u95 95) u111 111),(R u108 (R u98 Z1836 98) 108),Z3831,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u108 (R u98 Z2157 98) 108),Z3962,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1011 82),Z2294,(R Z3986 u93 93)⟩,⟨Z344,Z1288,(R (R Z2884 u55 55) u64 64),Z4080⟩,⟨(R Z588 u44 44),(R (R Z1630 u31 31) u64 64),Z3540,(R Z588 u44 44)⟩,⟨Z793,(R (R Z1979 u47 47) u55 55),Z3901,Z793⟩⟩,⟨⟨Z159,(R u82 Z1120 82),(R (R Z2379 u109 109) u126 126),Z4019⟩,⟨Z401,(R u59 Z1351 59),(R (R Z3016 u121 121) u126 126),Z4110⟩,⟨Z633,(R u98 (R u65 Z1692 65) 98),Z3632,Z633⟩,⟨Z815,Z2040,Z3922,Z815⟩⟩,⟨⟨(R Z270 u2 2),Z1187,(R u115 Z2624 115),Z4038⟩,⟨(R u65 Z450 65),Z1424,Z3318,(R Z4147 u121 121)⟩,⟨Z722,(R u107 Z1777 107),Z3759,Z722⟩,⟨(R u82 (R u65 Z864 65) 82),Z2063,Z3944,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z315,Z1218,(R u125 (R u117 Z2731 117) 125),(R Z4058 u93 93)⟩,⟨(R u107 Z542 107),(R (R Z1471 u31 31) u61 61),Z3452,(R u107 Z542 107)⟩,⟨Z777,(R u108 (R u98 Z1840 98) 108),Z3854,Z777⟩,⟨(R u115 Z952 115),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3966,(R u115 Z952 115)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u117 Z1053 117),(R (R Z2302 u47 47) u61 61),Z3992⟩,⟨Z348,(R u82 Z1316 82),(R (R Z2910 u119 119) u128 128),Z4086⟩,⟨(R u108 Z601 108),Z1646,Z3561,(R u108 Z601 108)⟩,⟨Z797,(R (R Z2005 u111 111) u119 119),Z3905,Z797⟩⟩,⟨⟨(R Z191 u66 66),Z1132,(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z4024 u109 109)⟩,⟨Z405,Z1375,(R u59 (R (R Z3042 u43 43) u51 51) 59),(R Z4124 u109 109)⟩,⟨(R (R Z670 u93 93) u109 109),(R u34 (R Z1729 u2 2) 34),Z3654,(R (R Z670 u93 93) u109 109)⟩,⟨Z820,Z2045,Z3927,Z820⟩⟩,⟨⟨Z277,Z1192,(R (R (R u115 Z2645 115) u119 119) u123 123),Z4043⟩,⟨Z472,Z1428,Z3327,(R Z4162 u121 121)⟩,⟨Z735,(R u115 (R u107 Z1792 107) 115),Z3763,Z735⟩,⟨(R u82 Z902 82),(R Z2088 u43 43),Z3948,(R u82 Z902 82)⟩⟩,⟨⟨Z328,Z1225,(R u125 (R u117 Z2744 117) 125),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u107 Z547 107),Z1502,Z3463,(R u107 Z547 107)⟩,⟨Z781,(R Z1900 u109 109),Z3866,Z781⟩,⟨(R u115 Z963 115),(R u108 (R u107 Z2254 107) 108),(R Z3971 u109 109),(R u115 Z963 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z997 82),(R u108 (R u107 Z2259 107) 108),Z3979⟩,⟨Z334,Z1234,(R u117 Z2782 117),Z4070⟩,⟨Z555,Z1516,Z3491,Z555⟩,⟨Z786,(R u98 Z1937 98),Z3878,Z786⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1103 82),Z2341,(R Z4011 u121 121)⟩,⟨Z385,(R u82 Z1328 82),(R u59 Z2928 59),(R Z4098 u121 121)⟩,⟨Z612,(R (R Z1656 u95 95) u128 128),Z3613,Z612⟩,⟨Z808,Z2016,Z3914,Z808⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),(R Z4031 u121 121)⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R u108 Z3117 108),(R (R Z4132 u109 109) u126 126)⟩,⟨Z702,(R u98 Z1739 98),Z3704,Z702⟩,⟨Z828,Z2054,Z3936,Z828⟩⟩,⟨⟨(R Z296 u66 66),Z1211,(R u115 Z2678 115),(R Z4050 u93 93)⟩,⟨(R Z509 u66 66),Z1437,Z3373,(R Z4167 u126 126)⟩,⟨Z755,(R u108 (R u98 Z1827 98) 108),Z3826,Z755⟩,⟨(R u82 Z910 82),(R u108 (R u98 Z2145 98) 108),(R Z3958 u121 121),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1007 82),(R u108 Z2266 108),Z3983⟩,⟨Z341,Z1264,Z2859,Z4077⟩,⟨Z565,Z1606,Z3524,Z565⟩,⟨Z790,(R u98 Z1949 98),Z3897,Z790⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1114 82),Z2370,(R Z4016 u126 126)⟩,⟨Z395,Z1341,Z2978,(R Z4104 u109 109)⟩,⟨Z625,(R u34 (R u1 Z1666 1) 34),Z3618,Z625⟩,⟨Z812,Z2029,Z3918,Z812⟩⟩,⟨⟨(R u65 Z232 65),Z1182,(R u98 (R u82 Z2586 82) 98),Z4035⟩,⟨(R u65 Z446 65),Z1413,(R (R Z3200 u61 61) u64 64),Z4139⟩,⟨Z718,Z1746,Z3739,Z718⟩,⟨(R u18 (R u1 Z838 1) 18),Z2059,Z3940,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z308,Z1215,Z2690,(R (R Z4055 u93 93) u109 109)⟩,⟨Z517,Z1446,Z3417,Z517⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1837 98),Z3832,(R (R Z774 u95 95) u111 111)⟩,⟨Z917,(R u108 (R u98 Z2158 98) 108),Z3963,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1023,(R (R Z2297 u47 47) u61 61),Z3988⟩,⟨Z345,(R u18 Z1297 18),(R (R Z2906 u119 119) u128 128),(R Z4083 u109 109)⟩,⟨(R Z590 u44 44),(R (R Z1631 u31 31) u64 64),Z3542,(R Z590 u44 44)⟩,⟨Z794,(R (R Z1982 u47 47) u55 55),(R Z3902 u93 93),Z794⟩⟩,⟨⟨Z172,(R u82 Z1121 82),(R (R Z2380 u109 109) u126 126),Z4020⟩,⟨Z402,(R u59 Z1357 59),(R u63 (R u59 Z3019 59) 63),(R Z4111 u121 121)⟩,⟨Z634,(R u98 (R u65 Z1694 65) 98),Z3635,Z634⟩,⟨Z817,Z2041,Z3923,Z817⟩⟩,⟨⟨(R Z272 u2 2),Z1188,(R u115 Z2630 115),(R Z4040 u109 109)⟩,⟨(R u65 Z452 65),Z1425,Z3321,(R Z4148 u121 121)⟩,⟨Z723,(R u115 (R u107 Z1789 107) 115),Z3760,Z723⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,(R Z3945 u93 93),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z318,Z1222,(R u117 Z2733 117),(R Z4061 u93 93)⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),Z3458,Z543⟩,⟨Z778,Z1867,Z3856,Z778⟩,⟨Z960,(R u108 (R u107 Z2250 107) 108),Z3967,Z960⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u117 Z1059 117),Z2329,Z3993⟩,⟨Z349,(R u82 Z1319 82),(R Z2911 u128 128),Z4090⟩,⟨Z605,Z1649,Z3589,Z605⟩,⟨Z804,(R (R Z2008 u111 111) u119 119),Z3906,Z804⟩⟩,⟨⟨Z194,(R (R Z1153 u31 31) u55 55),(R (R Z2459 u47 47) u64 64),Z4025⟩,⟨Z406,Z1381,Z3071,(R Z4126 u109 109)⟩,⟨Z671,(R u98 Z1730 98),Z3680,Z671⟩,⟨Z821,Z2046,Z3928,Z821⟩⟩,⟨⟨Z282,Z1197,(R (R (R u115 Z2646 115) u119 119) u123 123),Z4046⟩,⟨(R Z484 u2 2),Z1429,Z3328,Z4163⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1802 34),Z3764,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z903 82),(R u107 Z2094 107),Z3949,(R u82 Z903 82)⟩⟩,⟨⟨Z329,Z1226,(R (R u117 Z2749 117) u119 119),Z4065⟩,⟨(R u107 Z548 107),Z1503,Z3464,(R u107 Z548 107)⟩,⟨Z782,Z1905,Z3868,Z782⟩,⟨Z964,(R u108 (R u107 Z2255 107) 108),Z3972,Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z998 82),(R u108 Z2261 108),(R Z3980 u126 126)⟩,⟨Z335,Z1235,(R u117 Z2783 117),Z4072⟩,⟨(R u107 Z556 107),Z1538,Z3495,(R u107 Z556 107)⟩,⟨Z787,(R u98 Z1942 98),Z3881,Z787⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1107 82),Z2343,(R Z4012 u121 121)⟩,⟨Z387,(R u82 Z1331 82),Z2965,Z4099⟩,⟨Z618,(R (R Z1657 u95 95) u128 128),Z3614,Z618⟩,⟨Z809,Z2019,(R Z3915 u121 121),Z809⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z4032⟩,⟨(R u65 Z434 65),Z1394,(R (R Z3119 u123 123) u128 128),Z4134⟩,⟨Z703,(R u98 Z1740 98),Z3706,Z703⟩,⟨Z829,Z2055,(R Z3937 u121 121),Z829⟩⟩,⟨⟨Z300,Z1212,(R u115 Z2679 115),(R Z4051 u93 93)⟩,⟨(R Z510 u66 66),Z1438,Z3375,(R Z510 u66 66)⟩,⟨(R Z771 u95 95),(R u98 Z1828 98),Z3829,(R Z771 u95 95)⟩,⟨(R u82 Z912 82),(R u98 Z2148 98),Z3959,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1008 82),(R u108 Z2267 108),Z3984⟩,⟨Z342,(R Z1282 u93 93),(R (R Z2880 u55 55) u64 64),(R Z4078 u126 126)⟩,⟨Z573,(R (R Z1628 u31 31) u64 64),Z3536,Z573⟩,⟨Z791,Z1955,Z3899,Z791⟩⟩,⟨⟨Z146,(R u82 Z1115 82),(R (R Z2376 u109 109) u126 126),Z4017⟩,⟨Z399,(R u59 Z1345 59),Z2989,Z4105⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z3619,Z628⟩,⟨Z813,Z2031,Z3919,Z813⟩⟩,⟨⟨(R u65 Z233 65),Z1184,(R u98 (R u82 Z2587 82) 98),Z4036⟩,⟨(R u65 Z447 65),Z1421,(R (R Z3201 u61 61) u64 64),(R Z4140 u126 126)⟩,⟨Z719,Z1753,Z3756,Z719⟩,⟨(R u82 (R u65 Z859 65) 82),Z2061,Z3942,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z309,Z1216,Z2691,(R Z4056 u93 93)⟩,⟨Z518,(R (R Z1469 u31 31) u61 61),Z3434,Z518⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1838 98),Z3842,(R (R Z775 u95 95) u111 111)⟩,⟨Z948,(R u98 Z2161 98),Z3964,Z948⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1046 u53 53),(R (R Z2299 u47 47) u61 61),Z3989⟩,⟨Z346,(R u18 Z1299 18),(R (R Z2907 u119 119) u128 128),(R Z4084 u109 109)⟩,⟨Z593,Z1643,Z3543,Z593⟩,⟨Z795,(R (R Z1983 u47 47) u55 55),Z3903,Z795⟩⟩,⟨⟨Z184,Z1126,Z2435,Z4021⟩,⟨Z403,(R u59 Z1361 59),(R u63 (R u59 Z3025 59) 63),Z4112⟩,⟨Z645,(R u98 (R u65 Z1695 65) 98),Z3639,Z645⟩,⟨Z818,Z2043,(R Z3924 u93 93),Z818⟩⟩,⟨⟨Z275,Z1190,(R (R (R u115 Z2641 115) u119 119) u123 123),Z4041⟩,⟨Z459,Z1426,Z3323,Z4150⟩,⟨Z724,(R u107 Z1790 107),Z3761,Z724⟩,⟨(R u18 (R Z900 u2 2) 18),Z2070,Z3946,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z319,Z1223,(R u125 (R u117 Z2735 117) 125),(R (R Z4062 u93 93) u121 121)⟩,⟨Z544,Z1500,Z3460,Z544⟩,⟨Z779,(R u117 Z1881 117),Z3860,Z779⟩,⟨(R u115 Z961 115),(R u108 (R u107 Z2252 107) 108),Z3968,(R u115 Z961 115)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u117 Z1065 117),Z2332,(R Z3998 u109 109)⟩,⟨Z353,(R u82 Z1322 82),(R u59 Z2915 59),Z4095⟩,⟨(R u108 Z607 108),(R Z1653 u95 95),Z3591,(R u108 Z607 108)⟩,⟨Z805,(R (R Z2009 u111 111) u119 119),(R Z3908 u109 109),Z805⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1154 u31 31) u55 55),(R (R (R Z2460 u44 44) u47 47) u64 64),Z4026⟩,⟨(R u1 Z411 1),(R (R Z1389 u95 95) u123 123),(R u59 Z3073 59),(R Z4129 u109 109)⟩,⟨Z677,(R u98 Z1731 98),Z3684,Z677⟩,⟨Z822,Z2051,(R Z3930 u109 109),Z822⟩⟩,⟨⟨Z287,Z1200,Z2647,(R Z4047 u121 121)⟩,⟨Z486,Z1430,Z3335,(R Z4164 u126 126)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1803 34),Z3794,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z906 82),(R (R Z2115 u109 109) u121 121),(R Z3951 u109 109),(R u82 Z906 82)⟩⟩,⟨⟨Z330,Z1228,Z2753,Z4066⟩,⟨Z550,Z1504,Z3465,Z550⟩,⟨Z783,(R u34 Z1924 34),Z3873,Z783⟩,⟨(R u18 Z972 18),(R u108 (R u107 Z2256 107) 108),Z3974,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z999 82),(R u108 Z2262 108),Z3981⟩,⟨Z336,Z1236,(R u117 Z2789 117),Z4075⟩,⟨(R u107 Z557 107),Z1540,Z3496,(R u107 Z557 107)⟩,⟨Z788,(R u98 Z1943 98),Z3895,Z788⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),Z2345,Z4013⟩,⟨Z389,(R u82 Z1332 82),Z2966,Z4100⟩,⟨Z621,Z1659,Z3615,Z621⟩,⟨Z810,Z2020,Z3916,Z810⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R Z4033 u126 126)⟩,⟨(R u65 Z437 65),Z1400,(R (R Z3198 u61 61) u64 64),Z4137⟩,⟨Z714,(R u98 Z1742 98),Z3733,Z714⟩,⟨(R u18 (R u1 Z833 1) 18),Z2056,Z3938,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z304,Z1213,(R u115 Z2680 115),(R Z4052 u93 93)⟩,⟨Z512,Z1439,Z3395,Z512⟩,⟨(R Z772 u111 111),(R u98 Z1829 98),Z3830,(R Z772 u111 111)⟩,⟨(R u82 Z914 82),(R u108 (R u98 Z2154 98) 108),(R Z3960 u126 126),(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1009 82),(R u108 Z2275 108),(R Z3985 u93 93)⟩,⟨Z343,(R (R Z1286 u93 93) u121 121),(R (R Z2883 u55 55) u64 64),Z4079⟩,⟨(R Z587 u44 44),(R (R Z1629 u31 31) u64 64),Z3538,(R Z587 u44 44)⟩,⟨Z792,Z1958,Z3900,Z792⟩⟩,⟨⟨Z150,(R u82 Z1119 82),(R (R Z2378 u109 109) u126 126),(R Z4018 u93 93)⟩,⟨Z400,(R u59 Z1350 59),Z3007,Z4107⟩,⟨Z631,(R u98 (R u65 Z1689 65) 98),Z3620,Z631⟩,⟨Z814,Z2039,Z3921,Z814⟩⟩,⟨⟨Z244,Z1185,(R u115 Z2623 115),Z4037⟩,⟨(R u65 Z449 65),Z1423,Z3317,Z4146⟩,⟨Z721,(R (R Z1770 u43 43) u51 51),Z3758,Z721⟩,⟨(R u82 (R u65 Z862 65) 82),Z2062,Z3943,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z310,Z1217,Z2699,(R Z4057 u93 93)⟩,⟨Z539,(R (R Z1470 u31 31) u61 61),Z3439,Z539⟩,⟨(R (R Z776 u95 95) u111 111),(R u108 (R u98 Z1839 98) 108),Z3849,(R (R Z776 u95 95) u111 111)⟩,⟨(R u115 Z950 115),(R u108 (R u107 Z2205 107) 108),(R Z3965 u93 93),(R u115 Z950 115)⟩⟩⟩,⟨⟨⟨Z88,Z1052,(R (R Z2300 u47 47) u61 61),Z3991⟩,⟨Z347,(R u18 Z1305 18),(R (R Z2909 u119 119) u128 128),Z4085⟩,⟨(R u108 Z598 108),Z1644,Z3560,(R u108 Z598 108)⟩,⟨Z796,(R (R Z1984 u47 47) u55 55),Z3904,Z796⟩⟩,⟨⟨(R Z190 u66 66),Z1129,(R (R (R Z2456 u44 44) u47 47) u64 64),Z4022⟩,⟨Z404,Z1370,(R u63 (R u59 Z3031 59) 63),(R Z4113 u126 126)⟩,⟨Z646,(R u34 Z1714 34),Z3651,Z646⟩,⟨Z819,Z2044,Z3925,Z819⟩⟩,⟨⟨Z276,Z1191,(R (R (R u115 Z2642 115) u119 119) u123 123),Z4042⟩,⟨Z460,Z1427,Z3325,(R Z4152 u126 126)⟩,⟨Z726,(R u115 Z1791 115),Z3762,Z726⟩,⟨(R u82 Z901 82),Z2083,Z3947,(R u82 Z901 82)⟩⟩,⟨⟨Z320,Z1224,(R u125 (R u117 Z2743 117) 125),(R Z4063 u93 93)⟩,⟨(R u107 Z545 107),Z1501,Z3462,(R u107 Z545 107)⟩,⟨Z780,(R u117 Z1894 117),Z3861,Z780⟩,⟨(R u115 Z962 115),(R u108 (R u107 Z2253 107) 108),Z3969,(R u115 Z962 115)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1081 18),Z2333,Z4000⟩,⟨Z377,(R u82 Z1323 82),(R u59 Z2916 59),Z4096⟩,⟨(R u108 Z610 108),(R (R Z1654 u95 95) u128 128),Z3595,(R u108 Z610 108)⟩,⟨Z806,(R (R Z2010 u111 111) u119 119),Z3909,Z806⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1155 u31 31) u55 55),(R u108 Z2479 108),Z4027⟩,⟨(R u1 Z414 1),(R (R Z1390 u95 95) u123 123),(R u59 Z3075 59),(R (R Z4130 u109 109) u121 121)⟩,⟨Z694,(R u98 Z1735 98),Z3688,Z694⟩,⟨Z823,Z2052,Z3931,Z823⟩⟩,⟨⟨Z288,Z1202,Z2666,Z4048⟩,⟨Z491,Z1432,Z3337,(R Z4165 u121 121)⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1815 34),Z3800,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z907 82),(R u34 Z2126 34),Z3952,(R u82 Z907 82)⟩⟩,⟨⟨Z331,Z1230,Z2767,Z4067⟩,⟨(R u107 Z551 107),Z1507,Z3467,(R u107 Z551 107)⟩,⟨Z784,(R u98 Z1932 98),Z3874,Z784⟩,⟨(R u18 Z974 18),(R u108 (R u107 Z2257 107) 108),Z3977,(R u18 Z974 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
