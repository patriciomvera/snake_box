import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (lf 155655) (lf 63225878470707) (lf 123709622395033) (lf 3547567)) (node (lf 10035389090457605750796) (lf 35738222026797) (lf 193520556802128) (lf 3187075)) (node (lf 10330573028832560988180) (lf 13490512009) (lf 843855) (lf 13087522846)) (node (lf 12953264273) (lf 133604958691475) (lf 3227907) (lf 14362894422))) (node (node (lf 2617434119) (lf 1466517) (lf 14698569931) (lf 3342675)) (node (lf 10403111059) (lf 16980091037) (lf 860261) (lf 9664225296)) (node (lf 50031738707979) (lf 1053954476615417994) (lf 134156727894226) (lf 14630469667)) (node (lf 1368103) (lf 16443416787) (lf 3277077) (lf 14630469710))) (node (node (lf 5033271307) (lf 101167352135830) (lf 68725987057693) (lf 3408225)) (node (lf 14295474325) (lf 1663171) (lf 127008761233574) (lf 10201096216)) (node (lf 51131384569883) (lf 15906513101) (lf 139104933028053) (lf 126456051843126)) (node (lf 1400875) (lf 14564384919) (lf 3178789) (lf 123159932829786))) (node (node (lf 112159850864778) (lf 12953526425) (lf 8265136760400524181660) (lf 3482023)) (node (lf 100615582834835) (lf 56630687883271) (lf 130307900137643) (lf 10469531676)) (node (lf 10671579279) (lf 12396576851988690042896) (lf 136904768684216) (lf 136351925076026)) (node (lf 11879669927) (lf 53332287332377) (lf 3408183) (lf 16643981413)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 8265118743802991411352) (lf 3260741)) (node (lf 14026940559) (lf 68723839311917) (lf 1843421) (lf 3416479)) (node (lf 7969822186296669536392) (lf 15638143177) (lf 15638077617) (lf 123155906297886)) (node (lf 864778000343957648) (lf 8043744303020015894674) (lf 3350935) (lf 15033983072))) (node (node (lf 10134610055) (lf 1548437) (lf 1810525) (lf 3490135)) (node (lf 14161240211) (lf 175926223011896) (lf 7047274595) (lf 123154966773776)) (node (lf 120407060603027) (lf 7315497035) (lf 2007157) (lf 16241279011)) (node (lf 15503515783) (lf 16443482325) (lf 3522841) (lf 15704342606))) (node (node (lf 2885902347) (lf 35737953558569) (lf 139103322218715) (lf 3539297)) (node (lf 30238650343447) (lf 11953940565911115726914) (lf 15638257865) (lf 119856968712216)) (node (lf 14832607389) (lf 44535523106831) (lf 1135043461982863572) (lf 138550679928886)) (node (lf 15771984011) (lf 972895731106496662) (lf 3309861) (lf 133055537627226))) (node (node (lf 43432789811215) (lf 33539064487963) (lf 1843419) (lf 3506547)) (node (lf 100615582834823) (lf 127008023044231) (lf 1062978719843958954) (lf 119857237147676)) (node (lf 15100797085) (lf 14027399313) (lf 1711436585663037532) (lf 12885540928)) (node (lf 11812520078) (lf 103972048106303450790821912) (lf 3359035) (lf 136354877866086)))) (node (node (node (lf 106662426919046) (lf 16308986035) (lf 51133398278171) (lf 3342663)) (node (lf 1812111379) (lf 106115557187741) (lf 15101272273) (lf 3383707)) (node (lf 50029725442067) (lf 58829979623499) (lf 15570960560) (lf 133051511095326)) (node (lf 1008911880251703440) (lf 7852433491) (lf 3383707) (lf 15705071722))) (node (node (lf 13355901063) (lf 31339772796951) (lf 53332555816989) (lf 3359067)) (node (lf 15944596496403) (lf 12953526449) (lf 6913024039) (lf 133050571571216)) (node (lf 102815008776339) (lf 5436448781) (lf 13724936101522781798484) (lf 105565330604086)) (node (lf 2751782921) (lf 47834326425623) (lf 3490077) (lf 119861129461846))) (node (node (lf 10403045515) (lf 35737953443865) (lf 121510733389981) (lf 3211625)) (node (lf 30238650327059) (lf 1679561) (lf 7315742819) (lf 133051108442136)) (node (lf 1288046537603203086) (lf 5302181903) (lf 1693419988130136120) (lf 12482887738)) (node (lf 4094009387) (lf 48934106603545) (lf 3244331) (lf 126458870415456))) (node (node (lf 9731956871) (lf 1414162721943142426) (lf 1794207) (lf 3342709)) (node (lf 118209782145171) (lf 5973352521) (lf 13429720636300764741676) (lf 128653330300956)) (node (lf 12953313425) (lf 63228026216531) (lf 139104664527069) (lf 126456722931776)) (node (lf 35737416572945) (lf 136904298930391) (lf 3522875) (lf 138554169589866)))) (node (node (node (lf 4764803079) (lf 133602945163411) (lf 1558295504352788506) (lf 3457359)) (node (lf 3422773267) (lf 139100906021021) (lf 128658297348290) (lf 9663963152)) (node (lf 32437673615371) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 12482723875)) (node (lf 417827) (lf 6241820693) (lf 3244303) (lf 16644595832))) (node (node (lf 109960827576454) (lf 1396146674501730326) (lf 68725987057749) (lf 3539291)) (node (lf 10268876947) (lf 614467) (lf 128108608413863) (lf 86871619387416)) (node (lf 8043492070650799079562) (lf 14027432139) (lf 16712114419) (lf 117659958689846)) (node (lf 7046832169) (lf 1540278906820018198) (lf 3440927) (lf 128657222615126))) (node (node (lf 13624369291) (lf 12416639129) (lf 139103322218653) (lf 3342701)) (node (lf 47830836371463) (lf 1630279) (lf 7181459499) (lf 10469269532)) (node (lf 1288046537603203086) (lf 53331750412361) (lf 136905574121688) (lf 12483076154)) (node (lf 3288702989) (lf 66526426882121) (lf 3309873) (lf 138553498501216))) (node (node (lf 711647915559436422) (lf 103366643826842) (lf 53332555800657) (lf 3424633)) (node (lf 7895918115861830975622) (lf 5973286921) (lf 16980484301) (lf 100066161770526)) (node (lf 15100780697) (lf 133605092925651) (lf 139104597278908) (lf 138551351017536)) (node (lf 1450129) (lf 136904298930389) (lf 3440961) (lf 1450129))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225610002451) (lf 136904298930329) (lf 3178821)) (node (lf 10035389090457605750792) (lf 35738222026781) (lf 193520556769360) (lf 3219847)) (node (lf 10330573028832560988168) (lf 14564335817) (lf 201217742258254) (lf 10603839518)) (node (lf 15100747921) (lf 133605361377491) (lf 3260675) (lf 14630469699))) (node (node (lf 4764917767) (lf 2007219) (lf 14698569883) (lf 3359063)) (node (lf 12013723795) (lf 35738222010417) (lf 893029) (lf 9664315408)) (node (lf 85232590957988797898440714) (lf 1679437) (lf 134156727894194) (lf 15033172003)) (node (lf 10847144904496058220550) (lf 14832836821) (lf 3293461) (lf 15033172046))) (node (node (lf 1812062219) (lf 101167352037526) (lf 68725718556701) (lf 3440993)) (node (lf 1237015) (lf 1728707) (lf 1908841) (lf 13087473688)) (node (lf 10478164998020038606868) (lf 15906611405) (lf 16980582645) (lf 128655075131446)) (node (lf 10994736873683535806474) (lf 14430134471) (lf 3195173) (lf 14630559834))) (node (node (lf 1171471) (lf 16711688377) (lf 9298167940976811344028) (lf 3359091)) (node (lf 118207768879251) (lf 98531217785703672605851654) (lf 129207851638955) (lf 13087506460)) (node (lf 10671595673) (lf 15101206733) (lf 1121530463204868280) (lf 138550948364346)) (node (lf 11879669903) (lf 66526963769417) (lf 3424567) (lf 16912449637)))) (node (node (node (lf 1204363) (lf 12282388627) (lf 9150593986187843240088) (lf 3293509)) (node (lf 14026940553) (lf 68723839311901) (lf 15101272273) (lf 3441021)) (node (lf 1269787) (lf 15638012041) (lf 15839592656) (lf 10604027934)) (node (lf 1008893188419813520) (lf 1744981) (lf 3449251) (lf 15435874371))) (node (node (lf 11208351879) (lf 2007229) (lf 53332555817045) (lf 3539287)) (node (lf 14161436819) (lf 175926223011888) (lf 7047274567) (lf 9664503824)) (node (lf 102814874558603) (lf 5167996941) (lf 68727597867123) (lf 16643981347)) (node (lf 127005875298439) (lf 14832803989) (lf 3244315) (lf 16241279054))) (node (node (lf 5033385995) (lf 35737953558553) (lf 139103053766869) (lf 3162467)) (node (lf 47830836387863) (lf 1646787) (lf 16712016073) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 5436465167) (lf 2039929) (lf 105565599039546)) (node (lf 129205167022219) (lf 1777753) (lf 3326245) (lf 136354072559706))) (node (node (lf 43432789794827) (lf 1414163272303001642) (lf 1843415) (lf 3539315)) (node (lf 118207768879239) (lf 963880284776317062) (lf 129758144315562) (lf 123155772080156)) (node (lf 10671562897) (lf 1008921229187940496) (lf 1711436585663037500) (lf 117660629778496)) (node (lf 11409866894) (lf 136903762043093) (lf 3391803) (lf 138553901154406)))) (node (node (node (lf 1105927) (lf 16308920467) (lf 1558296054712647754) (lf 3162443)) (node (lf 5570207763) (lf 139101174472891) (lf 1859683) (lf 83572547584016)) (node (lf 50029725442059) (lf 58829979639883) (lf 1990771) (lf 136350046027806)) (node (lf 1008911880117485712) (lf 6241853525) (lf 3178761) (lf 16241279043))) (node (node (lf 13356032135) (lf 11437233557518980268054) (lf 68725718605909) (lf 3391835)) (node (lf 46731190542357) (lf 106115490054320) (lf 6912794663) (lf 136349106503696)) (node (lf 102815008776331) (lf 7315628109) (lf 13724936103172250566740) (lf 12214362166)) (node (lf 7046766631) (lf 1540279456911474758) (lf 3522845) (lf 123159664394326))) (node (node (lf 11476787339) (lf 66524816023593) (lf 139103053766813) (lf 3309929)) (node (lf 47830836371475) (lf 1745097) (lf 7315742795) (lf 136349643374616)) (node (lf 157232243359766) (lf 12322785372643846045710) (lf 1693419987324829752) (lf 117660227125306)) (node (lf 3020251149) (lf 53332287348809) (lf 3309867) (lf 128657893703776))) (node (node (lf 10671497359) (lf 103916399648923) (lf 1761439) (lf 3252619)) (node (lf 100615985488007) (lf 7047094345) (lf 16980484331) (lf 133051376877596)) (node (lf 15101075615) (lf 102157552558725185994768402) (lf 139104127525053) (lf 128655746220096)) (node (lf 1369121227708629008) (lf 136903762043081) (lf 3350935) (lf 136355683172466)))) (node (node (node (lf 1543626759) (lf 133603213598867) (lf 14832853203) (lf 3211601)) (node (lf 5570256915) (lf 12953559197) (lf 133056343859394) (lf 100065222246416)) (node (lf 50029859659787) (lf 129207314784459) (lf 1666395641519685682) (lf 1597475)) (node (lf 811043) (lf 7852433429) (lf 3457297) (lf 16912449603))) (node (node (lf 1138699) (lf 1396146124410372118) (lf 53332555767837) (lf 3244381)) (node (lf 14295408787) (lf 680003) (lf 127558852821190) (lf 100065759117336)) (node (lf 1286173) (lf 14832738507) (lf 139104664576213) (lf 119858981978166)) (node (lf 3825541129) (lf 14564384979) (lf 3473695) (lf 133055269191766))) (node (node (lf 13624500363) (lf 16711622839) (lf 139103053717661) (lf 3162479)) (node (lf 47832447049751) (lf 47834058006599) (lf 7181262891) (lf 100066027552796)) (node (lf 1302683) (lf 53331750412305) (lf 136905574121656) (lf 126456320278586)) (node (lf 7315267629) (lf 48934106505241) (lf 3162419) (lf 15435874405))) (node (node (lf 1187857) (lf 103366643761306) (lf 1585320401323098192) (lf 3449251)) (node (lf 1253401) (lf 14027399367) (lf 138554371817676) (lf 102265185058846)) (node (lf 12953297041) (lf 118211795902611) (lf 139104060407996) (lf 639043)) (node (lf 12953460881) (lf 123709622493337) (lf 3473729) (lf 12953460881))))) (node (node (node (node (lf 1138823) (lf 11289668611578869858322) (lf 136903761928345) (lf 3195205)) (node (lf 9731956873) (lf 68723839311931) (lf 1585320401323098192) (lf 3375485)) (node (lf 14563877015) (lf 15638077641) (lf 15906709713) (lf 117658348077086)) (node (lf 15101075609) (lf 133605092909203) (lf 3293443) (lf 14631329882))) (node (node (lf 4765048839) (lf 1548473) (lf 14698504347) (lf 3408215)) (node (lf 14161207443) (lf 1441187618913452080) (lf 958565) (lf 117657408552976)) (node (lf 102815008792731) (lf 5436448843) (lf 134156727763122) (lf 15435874339)) (node (lf 12282290311) (lf 16443449557) (lf 3375385) (lf 827470))) (node (node (lf 2885804043) (lf 100617260679318) (lf 68725718491165) (lf 3490145)) (node (lf 17044108140563) (lf 1859779) (lf 13282128667113555558440) (lf 10201186328)) (node (lf 10478164998020038606860) (lf 5436465227) (lf 16712114389) (lf 133053121708086)) (node (lf 12550758539) (lf 14430134423) (lf 3227941) (lf 126458467762266))) (node (node (lf 17043571204107) (lf 16711622809) (lf 9298167940976811278492) (lf 3391859)) (node (lf 87421443301511) (lf 127008023060679) (lf 129758144512202) (lf 10469621788)) (node (lf 10671595665) (lf 14027432081) (lf 2072701) (lf 12885450816)) (node (lf 11812552870) (lf 53332287234073) (lf 3506487) (lf 128658296356966)))) (node (node (node (lf 1597579) (lf 16308953267) (lf 9150593986187843141784) (lf 3342661)) (node (lf 1204243) (lf 68723570745373) (lf 1843417) (lf 3506557)) (node (lf 32437673631771) (lf 1663051) (lf 15839592624) (lf 126454441230366)) (node (lf 1008911880251736216) (lf 5973385299) (lf 3514795) (lf 15436636262))) (node (node (lf 13355835527) (lf 1098981675520901268) (lf 53332555817037) (lf 3211609)) (node (lf 7748434236364146507923) (lf 175926222979120) (lf 7047274535) (lf 126453501706256)) (node (lf 120407060603019) (lf 6241787981) (lf 68727329415253) (lf 16912449571)) (node (lf 126456052375686) (lf 9003002018649834406036) (lf 3375389) (lf 16643981390))) (node (node (lf 5033517067) (lf 66524816023607) (lf 121510733455517) (lf 3309923)) (node (lf 47830433718279) (lf 1679555) (lf 136355080093896) (lf 126454038577176)) (node (lf 1302559) (lf 5302214727) (lf 1693419988130267224) (lf 12482797626)) (node (lf 128655344099466) (lf 53332287348821) (lf 3162407) (lf 138553095848026))) (node (node (lf 9961593089371192508422) (lf 1414163272303001626) (lf 1843359) (lf 3277173)) (node (lf 118209782161559) (lf 1646665) (lf 129207784521898) (lf 10469810204)) (node (lf 12953313433) (lf 1728595) (lf 1711436585662906428) (lf 119859653066816)) (node (lf 1450033) (lf 119311441764505) (lf 3440955) (lf 133056611369066)))) (node (node (node (lf 1006706695) (lf 102816619585683) (lf 1558296054712647706) (lf 3342667)) (node (lf 1812127763) (lf 12685107357) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 50031738724379) (lf 50033081278475) (lf 64329148424243) (lf 138549069316126)) (node (lf 319523) (lf 7852466261) (lf 3260681) (lf 16241942642))) (node (node (lf 9740205152083120300038) (lf 1396146674501828646) (lf 68725718605901) (lf 3440987)) (node (lf 1243039678253408274) (lf 1597507) (lf 128108608643271) (lf 138548129792016)) (node (lf 120409073868947) (lf 6241755149) (lf 139104933028083) (lf 13087719478)) (node (lf 3825606697) (lf 1540279456911474710) (lf 3359007) (lf 14362124374))) (node (node (lf 13624270987) (lf 66524816023577) (lf 139103322218709) (lf 3244397)) (node (lf 47832446984211) (lf 1745101) (lf 7315742763) (lf 138548666662936)) (node (lf 157232243359758) (lf 1712209) (lf 136905641238745) (lf 119859250413626)) (node (lf 7315234859) (lf 66526963769431) (lf 3326251) (lf 133055940280416))) (node (node (lf 10671480971) (lf 102816351084699) (lf 123159933796510) (lf 3375481)) (node (lf 118209782210711) (lf 5436416009) (lf 15906726093) (lf 136349911810076)) (node (lf 10537345169) (lf 102158438002440724053245970) (lf 139104597410012) (lf 133053792796736)) (node (lf 12953460881) (lf 119311441666201) (lf 3375425) (lf 138554706460786)))) (node (node (node (lf 2617368583) (lf 1515699) (lf 14832853147) (lf 3162451)) (node (lf 5570453523) (lf 16980123837) (lf 133056612294850) (lf 102264245534736)) (node (lf 50031738740763) (lf 129207314768011) (lf 1666395090623021106) (lf 639011)) (node (lf 368681) (lf 14564368595) (lf 3522833) (lf 16913031292))) (node (node (lf 1006739467) (lf 100617327796375) (lf 68725987057741) (lf 3318163)) (node (lf 10537345173) (lf 811075) (lf 127558852821158) (lf 102264782405656)) (node (lf 51129237069845) (lf 15906480331) (lf 16980549875) (lf 123157516910646)) (node (lf 7046897705) (lf 119311441748119) (lf 3490079) (lf 136353804124246))) (node (node (lf 42333143965709) (lf 136902151184567) (lf 139103053652125) (lf 3285391)) (node (lf 47832446984199) (lf 56630687899719) (lf 130307900334283) (lf 102265050841116)) (node (lf 1302679) (lf 53331750395921) (lf 136905573990584) (lf 128655343566906)) (node (lf 4094009357) (lf 66526426882073) (lf 3277107) (lf 15704342629))) (node (node (lf 44533509398543) (lf 102816283967642) (lf 1585320401323098192) (lf 3506553)) (node (lf 48932092846103) (lf 14564270279) (lf 876647) (lf 105563719991326)) (node (lf 15100780689) (lf 133605361361107) (lf 3162371) (lf 1597518)) (node (lf 1466419) (lf 136903762026649) (lf 3506497) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 11289920813158002606098) (lf 9150593986187843240136) (lf 3227973)) (node (lf 11879456911) (lf 68723570860061) (lf 15101305049) (lf 3391869)) (node (lf 14564139161) (lf 14027399305) (lf 15906709681) (lf 119857371365406)) (node (lf 15101075601) (lf 133605361344659) (lf 3326211) (lf 15033172035))) (node (node (lf 9597689991) (lf 2007225) (lf 990912328639266970) (lf 3424599)) (node (lf 12013756563) (lf 1441187618913452080) (lf 1892455) (lf 119856431841296)) (node (lf 102814874558611) (lf 6241755211) (lf 133605831098546) (lf 15704342563)) (node (lf 15503646887) (lf 14564368533) (lf 3490073) (lf 15435874382))) (node (node (lf 5033287691) (lf 1515577) (lf 105181121531399715324264476) (lf 3514795)) (node (lf 47830433718291) (lf 630857) (lf 16712016103) (lf 117657945423896)) (node (lf 14832345243) (lf 5436465223) (lf 16980549845) (lf 136351656640566)) (node (lf 15772115115) (lf 14430036119) (lf 3260709) (lf 128657491050586))) (node (node (lf 17043571204103) (lf 1531963) (lf 9298167940976408625308) (lf 3424627)) (node (lf 100615985504407) (lf 127007083520135) (lf 129758144512170) (lf 117658213859356)) (node (lf 12953313437) (lf 15101206729) (lf 68727329235005) (lf 13087801408)) (node (lf 11812552846) (lf 66526963769369) (lf 3522871) (lf 133056342933606)))) (node (node (node (lf 1597587) (lf 12550824083) (lf 1794139) (lf 3211591)) (node (lf 1543675923) (lf 12953559227) (lf 1843409) (lf 3539325)) (node (lf 50029859676187) (lf 50033081294923) (lf 15839396016) (lf 128653464518686)) (node (lf 1008911880251736208) (lf 6241820755) (lf 3547567) (lf 15704342595))) (node (node (lf 11208417415) (lf 1499191) (lf 68725987057755) (lf 3293529)) (node (lf 1220629) (lf 12953559225) (lf 6913024071) (lf 128652524994576)) (node (lf 120409073885339) (lf 7315529805) (lf 13724918087124272316500) (lf 102266795671606)) (node (lf 3288670247) (lf 1761367) (lf 3391773) (lf 16912449614))) (node (node (lf 13624254603) (lf 66524279136281) (lf 139103053766861) (lf 3342691)) (node (lf 47832447000599) (lf 1745091) (lf 1925227) (lf 128653061865496)) (node (lf 17044242358287) (lf 5302214671) (lf 1693419988130267192) (lf 13087752250)) (node (lf 3288703019) (lf 66526426882133) (lf 3309863) (lf 15033213024))) (node (node (lf 9731956875) (lf 1414163272302936090) (lf 1794263) (lf 3309941)) (node (lf 100615985488019) (lf 5436416071) (lf 1941613) (lf 126454307012636)) (node (lf 15100797081) (lf 63228026200147) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 35737416605713) (lf 123709622509769) (lf 3506491) (lf 136355146301546)))) (node (node (node (lf 2617319431) (lf 133603213631667) (lf 1558296054712582170) (lf 3359055)) (node (lf 5570224147) (lf 16980091067) (lf 133606435250403) (lf 86871082516496)) (node (lf 32437673615379) (lf 58829979607051) (lf 1666395641519816786) (lf 12214255651)) (node (lf 352291) (lf 5973385237) (lf 3326221) (lf 16643981379))) (node (node (lf 9740205152083657170950) (lf 1396146674501828630) (lf 68725718605853) (lf 3490139)) (node (lf 1243039678521843730) (lf 581699) (lf 128108608643239) (lf 85772107743256)) (node (lf 120409073868939) (lf 7315496973) (lf 136905641320661) (lf 12214452278)) (node (lf 3288670217) (lf 1540279456911376406) (lf 3408159) (lf 126458199326806))) (node (node (lf 11476885643) (lf 12953526455) (lf 139103322218701) (lf 3309933)) (node (lf 30238650327047) (lf 116561924391106) (lf 7181459531) (lf 86871887822876)) (node (lf 157232243326990) (lf 53331750412365) (lf 136905641107641) (lf 123157785346106)) (node (lf 4094042157) (lf 53332287348761) (lf 3211569) (lf 136354475212896))) (node (node (lf 10671480967) (lf 103366643826858) (lf 1843297) (lf 3408249)) (node (lf 118209782145159) (lf 7047159881) (lf 139104127639757) (lf 138548935098396)) (node (lf 12953297049) (lf 102158438020455122562727954) (lf 139104597409980) (lf 136352327729216)) (node (lf 1581233) (lf 136903762043033) (lf 3408193) (lf 138555109113976)))) (node (node (node (lf 4764852231) (lf 1548467) (lf 121510733439131) (lf 3277139)) (node (lf 14161191059) (lf 139101174472861) (lf 827491) (lf 105562780467216)) (node (lf 50031738707987) (lf 981896882577490058) (lf 133605898215603) (lf 14362001443)) (node (lf 1315106069726691362) (lf 14832804051) (lf 3178773) (lf 14362001486))) (node (node (lf 2885787659) (lf 101167352135846) (lf 53332555702301) (lf 3375457)) (node (lf 14295441557) (lf 1630403) (lf 127558852591782) (lf 105563317338136)) (node (lf 33537051025421) (lf 14832771277) (lf 16443662549) (lf 12214640694)) (node (lf 7046766601) (lf 14564384967) (lf 3522847) (lf 138552827412566))) (node (node (lf 9887797121270329483274) (lf 136901614297241) (lf 9298167940976811344076) (lf 3309935)) (node (lf 87421443301523) (lf 56630687948871) (lf 130307900334251) (lf 105563585773596)) (node (lf 1302671) (lf 53331750363153) (lf 1121530463204868280) (lf 133053390143546)) (node (lf 7315234829) (lf 66526963769429) (lf 3359031) (lf 16241279077))) (node (node (lf 44533509398537) (lf 1548349) (lf 193520556802136) (lf 3539321)) (node (lf 48932092846101) (lf 15638012103) (lf 876623) (lf 10603749406)) (node (lf 15101075613) (lf 120410819158163) (lf 3187075) (lf 14362001475)) (node (lf 32439284424723) (lf 136904298930377) (lf 3522881) (lf 32439284424723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d23fcc30305ad 0x1fee2fa85b58d22 0x1a442fa47fd82a6 0x20063fd82aa8fff) (w 0x1d84401c11d02a5 0x9e2402c7cb0e26 0x163c2ff48078142 0x17f2404c2ad0bff)) (q (w 0x202e2de82ad0b1a 0x19e2406c10b04f1 0x20462fc880f8cf6 0x12ea409c2ad0a9e) (w 0xfd416b4815892e 0x205e33d864287eb 0x206e24188198cf2 0x16d431f481d8aa2))) (q (q (w 0x19d2410c157103f 0x9542a848238d22 0x209e348863e904b 0x17a2414c81f0905) (w 0x20ae31f85e98d22 0x67c305863d0b91 0x2044156482d8592 0x20a40a9482f8aa2)) (q (w 0x208e41185de9063 0x20ce16082c509c9 0x19f241ac2470481 0x163c2df48378b1a) (w 0x20e608e81550b7f 0x90a41dc1c703d5 0x9da41ec0e9034a 0x36c401483f842e)))) (q (q (q (w 0xaa414186e89083 0x21160e386fa9087 0x91c423c0c30481 0x212e08e81549093) (w 0x1b1c21881630dcd 0x12041ea83e70f62 0x86c008484d8906 0x170434085da909f)) (q (w 0x8d2103c19f040e 0x12e426645db849a 0xa14153485185fe 0x79c02a84ea90a7) (w 0x203613f880c90ab 0x17d242bc0c902ad 0x216e13588598bd2 0x55a42ec2850552))) (q (q (w 0x13cc285485f8b72 0x218e0bf86b690c3 0x1492432c1a70979 0x13cc27248678a6a) (w 0xaac3fd815690d3 0x168432e860890d7 0x1a1c344864090db 0x1562438c48110df)) (q (w 0xa6413c48738996 0x21de0bc870890eb 0x1a1243cc7810021 0x191c322487b8b22) (w 0x120443fc5fd10fb 0x186633086189103 0x1202441c58b0bc5 0x1a242fb4885903e))))) (q (q (q (q (w 0x222615588878d0e 0x18fc318c6910c61 0x22362c685ee9117 0x16dc2f5c6890bd5) (w 0x22364468636911f 0x1a12448c7850021 0x220415548938c62 0x225e3ce8010912b)) (q (w 0x4244cc7670021 0x1d3c008489b8f12 0x168432e85c6913b 0x2d22e3c0b5033e) (w 0x1bf2436c2c910da 0x115416b489f830a 0xfb41fa445588ae 0xfd60d381e487db))) (q (q (w 0x177a22bc87f0555 0x208c11c48a18d22 0x20de41b85509147 0x17d2452c8110aa1) (w 0x22a611c88a79142 0x1792455c1fd04d9 0x16f411c88ad8b1a 0x22c633d8626915f)) (q (w 0x22d61db88b38b72 0x19d445bc6910c45 0x22ee44185b89173 0x18a245ec7350021) (w 0x9343de4837906e 0x91245fc76b0e72 0x113c16b48c1834e 0x1ce41ea87469187)))) (q (q (q (w 0x22dc31f48c58e7a 0x23263448686918f 0x188a2dec58d0b79 0x9343eb46238ffe) (w 0x12023ffc73d0ede 0x1d4a2c6c58d0c8a 0x180c16448cb851e 0x67c2c485ca919b)) (q (w 0x172e02881ea8b13 0x1572467c5350ab9 0x15c13b48d18a72 0x71444d48d384f2) (w 0x235e0e381e491ab 0xaca46cc1c709d5 0x17ac2f048db83ee 0x237e29a852291bb))) (q (q (w 0x139a470c1fd04f1 0x1a4430b48e3892e 0x239634486328c2f 0x125c29348e78c4a) (w 0x23ae45d815091d3 0x542476c4c70fd5 0x10520a8c62b0b7e 0x18642dd48ef86e2)) (q (w 0x23c626387b68c33 0x178e2f1867b10bd 0x12fa42fc8b502ad 0x69c0f548f3834e) (w 0x1c34280870291eb 0x23e627f870e91ef 0xa0c37b48fb8e06 0xa0c3af48fd850a)))))) (q (q (q (q (q (w 0xa2c3f848ff8de6 0xb1426049018de2 0x202c0ab4903857e 0x241e26388f6920b) (w 0x172e0e285cb04f5 0x24263cf85010f6d 0x1f02485c77d0021 0x79a486c6eb021e)) (q (w 0xc14266490f838a 0x1bba488c50f0a1a 0x244e3ad870d021a 0x245618183090a21) (w 0x1bac3ec84370f81 0x199e33d8666922f 0x1a44331467b8bda 0x143248cc5f50d23))) (q (q (w 0x221c154491b89de 0x21ee43d8662923b 0x2064242491f8ada 0x15b42c5868a890b) (w 0x89413c458b8cf2 0x232433b4679843a 0x1a2e2fa82a88cef 0xaa4490c85904d9)) (q (w 0x2496340857c9247 0x249e0cf80030b82 0x1542494c4c30a9d 0x14ac389492b87ce) (w 0x19963448664925b 0x1462497c1ed0a1d 0x17d40fe85910cc6 0x1fbc12687728b23)))) (q (q (q (w 0x24b649687148cc7 0x15f62bf857d0005 0x8ea2bfc52b0a35 0x154a498c26b11ba) (w 0x119a411c2391046 0x59435244678292 0x92c12686d29267 0x24de42c826e926b)) (q (w 0x163c2f849398552 0x17c6277856e8b1f 0x1214495c24f1255 0x17a4342448587ce) (w 0x15c02c84ec9277 0x143c182836a927b 0x154276493f8a1a 0x934156494180a6))) (q (q (w 0x251640c85529287 0x7aa4a3c4f309cd 0x7a24a4c1a10382 0x71c0f3494b8066) (w 0x14a413f8578929b 0x25462798574929f 0x1e624a9c24d0df9 0x230a4aac767049a)) (q (w 0x229c11b48c38896 0x23ac11b49578552 0x15e2475c24f0192 0x8ac2ba49598446) (w 0x804136495b8af6 0x257e264850a92bb 0x18724b0c4ef0a15 0x258e301861d8d02))))) (q (q (q (q (w 0x184a4b2c2c906e6 0x14ac3d746138d02 0x25a60d0823892cf 0x1b7a4b5c24f0eed) (w 0x228c2a7496d850e 0x25be266850a9147 0x24ba4b8c3ff05ad 0x89c2b0497389de)) (q (w 0xf742a849758ab2 0x9f24bcc52b12ef 0x247c28d497b83fa 0x25f6294854e923f) (w 0x180a4bfc1c903d5 0x180e1648003124a 0x9121b3c36705ad 0x85c13e4925842e))) (q (q (w 0x260e1d285749303 0x26163d881150dcd 0x11fa4c3c2fd05d5 0xb54232445788ae) (w 0xea4290446388c6 0x262645983b488cb 0xe6c19b81df1059 0x5142b6856f04a6)) (q (w 0x16b434282a90286 0x207c23f41df8bea 0x54a4c6c1531317 0x85c293498f8196) (w 0x264e10582409323 0x5524cac6890b6d 0x265e142826d111e 0x266618783150c05)))) (q (q (q (w 0x77e145810f03bd 0x266e18282fb097d 0x9ba4cec4970a41 0x4344c7899f911e) (w 0x178e2f182369343 0xaa24d1c28b0551 0xd0c27d48a5914a 0x1cec1b88738934b)) (q (w 0x14424d3c47108e6 0x231c24149a9898e 0x18ca4d6c3b71357 0x105c4018633932a) (w 0xfec16b4995823a 0x130c28843fb8802 0x954156855303da 0x25c61fc8970935f))) (q (q (w 0x142a1b3c36306cd 0x8ac13b49a5934a 0x20a40aa49b18446 0x26ce034835b1053) (w 0x22d24dac10d02a5 0x26de4c780cb07ae 0x11fa4dcc42f082d 0x26f620a89bb9116)) (q (w 0x18dc28b86470cd1 0x161c2f98614937f 0x18a24e0c0030632 0x9fc13d48ad915a) (w 0x27160fe82369387 0x54c45dc8bb046d 0x189c40b847e938f 0xed445981568c4f))))))) (q (q (q (q (q (q (w 0x22d645a8152902f 0x72c4c049c981b6 0x27361ac84829397 0x1a1c344864108fd) (w 0x273e21785690d0f 0x12f2306c60d0591 0x209c2ef49d18066 0x209e443856e8bbf)) (q (w 0x12024e9c06302ad 0x21bc2b449d586aa 0x191c31449d788f6 0x19242ff89a28c53) (w 0x179e30085e693b3 0x11fa4edc5fd1345 0xa1c13649d993b2 0x277e22a857893bb))) (q (q (w 0x1914323868d0add 0x120440f81548c8b 0x21c6438856e93c3 0x19ba4f1c0db02a5) (w 0xb24298860b0c7a 0x279e45883b493cb 0x9124f4c0a50481 0xb224f5c4c10062)) (q (w 0x26ec20946078c0e 0x12f401982ea9377 0x131c2ac49ed8976 0x27c629a857493df) (w 0x27ce29c820d0a49 0x105a4fac0c302ad 0x182c16449f7823a 0x148411185268c17)))) (q (q (q (w 0x27ee12a82a893f3 0x143a4fec8190a99 0x12342ae49ff86ca 0x258e4b182c89403) (w 0x8da31bc6470c6d 0x112c2ba4a0381b6 0x20ae415826c940b 0x139c272805b063d)) (q (w 0x282640882a8940f 0xaca505c30d09c9 0xa4413c4a0d84fe 0x2846261850c941f) (w 0x1532509c4550ae9 0x131c2854a158986 0x28660348154942f 0x286e120802f047d))) (q (q (w 0x126a50ec25d0ab9 0xb0c1c4449b858a 0xbae15f82ea8713 0xc8218fc2c1063d) (w 0xafc4c343218582 0x70e0cb81c2930f 0x14c2262c4a10989 0xae418c4531894a)) (q (w 0x14ce25285328633 0x812297c4a50a5d 0x128c27842058332 0xdde15d837689e3) (w 0xdd21b9c2bb06e5 0x6540d143758576 0xb8e15b82e28347 0x25fa24ac19b0929))))) (q (q (q (q (w 0x664103497f80ea 0x270615c89c0840f 0xa4ccc2b91331 0x161c00145858b0a) (w 0x16062c080028b0f 0x67a001c5830005 0x170c0cf45838b82 0x170e2e2819e8b83)) (q (w 0xb220cfc5c9033d 0x182416445c58c0a 0x172632f85028593 0x16ba281c65b0a05) (w 0x19842cd45af8d12 0x169e32385a68b37 0x16722d8c6470b61 0x18042d4459d8c02))) (q (q (w 0x16ce30085b28b53 0x1732300c6810c95 0x1a0428145cd8d02 0x170634185c08a07) (w 0x16022e2c6830b89 0x19cc2e145818ce6 0x181633986068b87 0xa2cac65d0b29)) (q (w 0x197416440038cba 0x168e31e85a28593 0x1612303c63d0c5d 0x18f430545858c7a) (w 0x165e2f985968c13 0x161a2eac5f30ba9 0xaf424a45878be6 0xb1424c4495893e)))) (q (q (q (w 0x17ce16280108933 0x42305c71b0021 0x1c04008462f856a 0x191e3c680108c7b) (w 0x42325c7950021 0x1e64008465b8dc6 0x197e3c880108cbb 0xf3e1ec83cf0c11)) (q (w 0x2ac00882e90711 0x19862f5826c87b3 0x263a339c11513b9 0xa0c1544681823a) (w 0xe2405585228d07 0x1c6e1a1850e8d13 0x20b24eec4f91425 0x18cc0aa4a1385e2))) (q (q (w 0x154445c83b4943f 0x198633085b69443 0x288e2dc880f0aa5 0x25ba512c10f13c5) (w 0xe7c2324a2789f2 0x148c1d0852688cb 0x28ae27d850a9453 0x9e2516c6330831)) (q (w 0x34c2c34a2f824a 0x1622518c15701b2 0x224c20b4a338512 0x10dc08a8a358ade) (w 0x14dc4f74a37850e 0x3cc07785f28a6f 0x28ee41382aa9473 0x193a51ec0a50711)))))) (q (q (q (q (q (w 0x20442a94a3f8b0e 0x142c0f684c3055a 0xdb429248118a1e 0x12fa521c1fd1483) (w 0x43c4c74a458342 0x8640778240948f 0x269626389a49493 0x28ea41ac1fd1069)) (q (w 0x142c28884ef03da 0xf744f34a3b898e 0x91c50649e78b72 0x14de1fc8536941b) (w 0x1052525c4ef0ad1 0x239c1da4a4d9126 0xdc41ee80cb082a 0x28860678a20949f))) (q (q (w 0x15b2528c6330829 0xa1c08a8a4d949a 0x19cc28a841494a7 0x1fec1544a558ada) (w 0x188e31182ac94af 0xa2c444c8890ad9 0x15e252cc52b086e 0x32c4f34a5b8532)) (q (w 0x297606783b493cf 0x211a52fc02b0021 0x93c510484783fa 0x162e2c585509443) (w 0x29861ee80cb102d 0xeca531c6650a2d 0xed2532c419069a 0x253c2a84a678196)))) (q (q (q (w 0x22dc2ff86750552 0x182432b494f8c56 0x1a40ab465789e2 0x170432884c494d3) (w 0x28fe51f849494d7 0x29b611b85150aa1 0x16d440785f5135d 0x10dc5294a6f8b72)) (q (w 0x29c614288a494a7 0x27b2539c5410ae9 0x14a42ae4a75898e 0x45452a4a77848e) (w 0x10dc20a4a55886e 0x8ac2bd4a79821e 0x29f6333863494f7 0x142a4dfc9bf0825))) (q (q (w 0x18d4407854d0986 0x1934219860894ff 0xd3416d84950826 0x22dc34883b30a2e) (w 0x130c253854d0cea 0x13d453f850b12de 0xdc42958323099e 0x2a0619d84e494ff)) (q (w 0xdd2541c87d0905 0xd1c23d4a8592c6 0x22c432083b3150f 0xeca544c63511ca) (w 0xd141a6847b118e 0x1312544ca890826 0xdc454444c5837a 0x116c22e82d69513))))) (q (q (q (q (w 0x2a2e150857688b7 0x13c24c1c3a31305 0x132425d46558caa 0x130c4b04a8d85ca) (w 0x10524b0c54d0ad2 0x125c5464a8f86da 0x143c182850c9523 0x2a560fd85109527)) (q (w 0x139254bc49713f1 0xde42904a99892e 0x14f42914a9b8a76 0xedc04b8376953b) (w 0xcf419040978766 0x153426285508643 0x1714328881b098b 0x145c04e83728ca3))) (q (q (w 0xc6c272409d8a32 0x1a1c2b6437389ea 0xaa443f847e953f 0x16362c686689543) (w 0x12ea04ec9630139 0xbfc25e496389be 0x42c4184aa38982 0xa0c22b4aa5884e)) (q (w 0x2aa6220847e954f 0x125c54c833b140d 0x9f410f827a9557 0x2abe4428152955b) (w 0x2ac6181830910c1 0x72c559c12b04f5 0xc7c0058388956b 0x77e21b81de956f)))) (q (q (q (w 0x28ae16884c91455 0x2586464880f12c1 0x2ae62db88e514f1 0x8fa55dc4f912b5) (w 0x13244304abd842e 0x2b062208480957f 0xaac2b781ed1235 0x192432085ff1192)) (q (w 0x246e51d83550902 0x1136228844d05ad 0x11462e185d10385 0xaca2e8c4c71235) (w 0xa1c438491b84ba 0x13e42ba48718882 0x91410e82429477 0x3cc562c1ab1587))) (q (q (w 0x2b261e58482958f 0x156a565c3cb0ab9 0xfac16b4acd848e 0xbf44f643eb87e6) (w 0xff416b4acf8976 0x26ac1da4ad1880a 0x25d24d5caa506da 0xcfc3fc4aa5898e)) (q (w 0x132c4ba47f98746 0x2b5627a850a95a7 0xa142b68a770551 0x2b5e14282a894ef) (w 0x156a56cc2850555 0x15e256dc54304b6 0x2b7e2a18add852e 0x25d2570c0cb1359)))))))) (q (q (q (q (q (q (q (w 0x130c25d4305860a 0x2b9612d855c95c7 0x82413c4ae78a8a 0x261a575c29515d3) (w 0xd9c56a4aed8062 0x2bc6318841295df 0x2b92579c3550a1d 0x24742b64ae58a72)) (q (w 0x2bd61c38526923b 0x17424f8c8c313e1 0x3240a94af7850a 0x2bee12f855c95f3) (w 0x149257ec21704f1 0x2c0629c8aff8422 0x2952344c6890a41 0x13d416b4a55850e))) (q (q (w 0x2c1627c8ad09607 0x270430882c705c5 0x8c02580950b0e 0xed41d98413082a) (w 0x6be0d7882c8047 0x17060f985c10bad 0x29721d0c3a105ad 0x29cc16b45d787ae)) (q (w 0x13dc4ad46119186 0x8a539c2d714bb 0x2584321402386e2 0x2c1e23f89618c82) (w 0x13cc5588983080d 0x2c2e437856c9613 0x11fa586c52b0ad9 0xb4c2304b0f9032)))) (q (q (q (w 0x2c4e587892a9623 0x55a58ac515046d 0x4dc4e54b1781b6 0x2ac44c182d69397) (w 0x20243244b1989e6 0xb4416a84069637 0x15bc26a826a963b 0x86c13e4b1f850a)) (q (w 0x2c8e58785529643 0x18fc45b86310045 0x287c20a402388fe 0x8162ee8204943f) (w 0x120a2eec1fd0a39 0x27f42414b2587aa 0x2c9e314866893fb 0xed2594c8ab0a49))) (q (q (w 0xdc41d94b2b86e2 0x2cbe29588a4965b 0x205a598c84f04f1 0xee240bc0cb06e2) (w 0x20ba599c41311ce 0x2234137482f84aa 0x29ce22a8a72966b 0x265259bc5430af1)) (q (w 0x150c2ad4b398192 0x2cf606485e29677 0x15da59fc53d0af1 0xd0c2854b418a7a) (w 0x15542ba4b4385ae 0x14425a2c4f90a16 0x110454f4b47891e 0x2d2e08a84149693))))) (q (q (q (q (w 0x2d3601780a50021 0x1cda444c52b1111 0x120a5a7c74309fe 0x171a5a8c2551636) (w 0x76407f83970126 0x5140a18415036a 0x16cc31882a90556 0xa0c324863f0bfe)) (q (w 0x171e22089d881ff 0x9f24ecc2550e8d 0xa0c1554b53838e 0x10bc4408ad896ab) (w 0x2d6624b84ec96af 0x79a5adc2870add 0x14043a04b5d8382 0x2b625b0c73716bf))) (q (q (w 0x72c13e4827904e 0x2d8e27f87428397 0x2d961f382551541 0x161a5b3c1f90d35) (w 0x2b625b4c1170232 0x2a9a5b5c285126e 0x87c13e4b6d8862 0x14ac2178b0696df)) (q (w 0xfbc3a3873d160f 0xb441e5873507d6 0x14043a088150e8a 0x1d0c430874905fa) (w 0xfbe184830309fe 0x12545b8c52b0a2d 0x18244b8864d0e8e 0x10bc21a84330e7a)))) (q (q (q (w 0xdc4596834d0826 0x18c434883ef0e72 0x1cfc3998735116e 0x1d1417682d10796) (w 0xbf42808741102a 0x13fc3a188610e92 0x13121f7c3090606 0x25c432987470a56)) (q (w 0x10d4219873d0c12 0x1cfc3998735085e 0x1d1417682d10796 0xbf42808741102a) (w 0x13fc3a188610e92 0xfbc33a83090606 0x142c2958a4a96e7 0x2a2439e89710e8e))) (q (q (w 0x1cd41f7868516e6 0x20543a282d10796 0x1d2417e85010e82 0xc0c27f874310c2) (w 0x202434743ef8612 0x13bc398856904aa 0x142c29581ed03ee 0x10043a386bb122a)) (q (w 0x1d14168873512e2 0xbf42808741102a 0x13fc3a188610e92 0x1a6a525c3090606) (w 0x25840fc847b06b6 0x292c39e83cb122a 0xc0c43087490a56 0x13fc3a188150e8a)))))) (q (q (q (q (q (w 0xc2417e85010e82 0x1b6c097827a92c3 0x2bdc13f828b0e5e 0x78439d87310ba2) (w 0x1ce448a83ef03ee 0x25843a383f3097e 0x1d0417e8a4b0e7a 0x1d0c43087490a02)) (q (w 0xfbe184830309fe 0x120c06580691041 0x11c41ad86f912c3 0x1ce448a81f90d36) (w 0xffc1f986bb0e7a 0xb441e5873515a2 0x292e1f78b730e76 0x10f421c835b0ca1))) (q (q (w 0x20bc35d46518a02 0x1a6c328873d0802 0x7b40fb81f90e62 0xbb41e5873f0e66) (w 0x292c3a3852b07de 0x1d1418188610e92 0x1d0427f8743102a 0x144418482fd0a02)) (q (w 0xfbe39b83030612 0x2b8a200c4311379 0x194628b854d0926 0x189445b86650cea) (w 0xfec35d80cb076a 0xdc42808a7f0e82 0x11b439c87370df2 0x14ac583873d08d6)))) (q (q (q (w 0x1cfc39987350e8e 0x20be5a783ef0796 0x1404525c4c70e81 0xfe44b8873715de) (w 0x2b541f54a7f8e6a 0x2a243a08739098e 0x1cdc1e587350a02 0x20bc53f873d085e)) (q (w 0x109a417c745169e 0xb5c08583a3073a 0x1a6c27a84dd1366 0x131c0fc850b0976) (w 0xfbc1e587351352 0x1be4234873d169e 0x1cdc280874108e2 0x109c08589b294ff))) (q (q (w 0x12ec0fc84dd0d36 0x11a439e85110a16 0x14043a084710df2 0x13844bd44dd8e6e) (w 0x109c28785190e5e 0x42c0fc84950232 0x55434d86011462 0xd2c1ad88cd0c1a)) (q (w 0x11fc241843d06b2 0x19f42df869110fa 0x130c2a6867f0cea 0xe2c1d1839d09ba) (w 0x29fc3a384070a56 0x1cf439c86f90a02 0x11a423784710e6e 0x1c5c399882f0e76))))) (q (q (q (q (w 0x133c1f783cb0e7e 0x2c2226ec745169e 0x2d3c234846f14fe 0x25ee4d98b66905f) (w 0x11cc39b86f9021e 0x117439e8b090db6 0xfbc1e58abb14e6 0x13cc4c187351632)) (q (w 0x126c54089509307 0x1cec4c184c70aaa 0x13cc58c850f105e 0x1cd426e874910c2) (w 0xe7429044dd969e 0xdcc16b882f874a 0x7844714983892e 0x20bc16b84f50a1e))) (q (q (w 0x13745b084970982 0x13765a783ef0e6a 0x26ca539c07103d1 0x7842864a7f823a) (w 0x29fc37c4ad5897e 0x101c23784730e76 0x1cbc2758ad5098e 0xd8c34d873d11b2)) (q (w 0xb541b283410672 0x1d0426e83ef0796 0x2240f44a7f8a02 0x1d04272850d096e) (w 0x258a56ac1f90a02 0x14043a08ad50a0a 0x1b6c094842692c7 0x2b5621784410e76)))) (q (q (q (w 0x1d1445e852b13ae 0x13bc24b806f00e2 0x258c27584ed03ce 0x7e4280874106aa) (w 0x1cbc56a8af692c7 0x1bc3988277117a 0x79c1318225043a 0x12fc28681a909be)) (q (w 0x1d1c263855b0976 0xdac3a481f912c6 0xf2c24589510e7a 0x14043a084dd0ff2) (w 0x29fc16b839d074a 0x2a224b1c73507de 0x7e41b549d7885e 0x14342958a1495ab))) (q (q (w 0x79c1fe84e10e8e 0x5544c780630d76 0x53c4d64a158796 0x14ac328414f86a2) (w 0xec435d83fd0e8e 0x53c0ab83530196 0x185c348880f142a 0x192431f86430b7e)) (q (w 0x1ce40fc830d0906 0xdac23886f908de 0xe944a887490e7a 0x14043a089830e8a) (w 0xfbc53f82d712c6 0x13741aa87350ff2 0x53e26e84910796 0x1540f3849115a9))))))) (q (q (q (q (q (q (w 0x258c0a7831f0392 0x53e26e83ef14fe 0x1cda1d8c1c704f5 0x125c417414f829e) (w 0xdc44c488028923 0x12dc28481e889bb 0x53e0a78b4e8c2f 0x13aa328c39d0711)) (q (w 0x6b40f549638682 0x10bc23d49838392 0x28561428b6488f7 0xaaa53fc42f08fd) (w 0x2c2a4b9c56f12e6 0xa842bc4ad58a56 0x217e065885e95c7 0xfe61fc8aef12e1))) (q (q (w 0x2b6413f857b0e91 0x120c32485ff0556 0x7dc46c87310e5e 0xd543fc833903da) (w 0xf2c27a8a170a1a 0x1d0426383f90e7a 0x1cdc27f87430a02 0x7e40f44b078e6a)) (q (w 0x7aa585c36b1613 0xcc5858a1709be 0xfac17589ed005a 0x1cd426383f9160e) (w 0x13fc3a1814f07de 0x2c1e39b85010e82 0x42c09289b30df1 0x1cbc36d81c704f6)))) (q (q (q (w 0xaac56c827f0516 0xd6c24186490bfe 0x7dc0fc87310d36 0x1d242888b0b83da) (w 0x13fc3a183cb10c2 0xb44a54b678e6e 0x95435d83ed05d6 0x12443a2852b0aa2)) (q (w 0x13fc3a1814f0796 0x2c1c3a385010e82 0x7e439a83ef05ae 0xf2c24188190e6e) (w 0xe8c1d289510e92 0x13fc3a1873505ae 0xfbc1b583550e6e 0x21bc2b5481988ee))) (q (q (w 0x91c159827f0906 0x1434277881b0aa2 0x1d1429588190e62 0x14043a083cb0922) (w 0x25443a48b070e8e 0x1cd416b83a3074a 0x7e41aa84ff0e86 0x11dc1f78b6706d6)) (q (w 0xefc4c348198e6e 0x2c2c25c81e9005a 0xe944a887491032 0xf2c39a82d70746) (w 0x13fc3a1814f07de 0xfbe39b85010e82 0x11dc1f783bf1639 0x1cf20a7cb07029e))))) (q (q (q (q (w 0x28f20a7c14f091a 0x239c1d943ef873a 0xcf418f48198832 0x103240dc4ed09ce) (w 0x9e2205c40b05a6 0xc2416b440d8436 0x125c2488acf10df 0x22f44278af48923)) (q (w 0x14e429148e78e6a 0x29c13b494b8422 0x43c0aa498784f6 0x2c2e1008518960f) (w 0x130426181a11045 0x92c4ab4b1d8976 0x22a645482ac92af 0x64a5b3c0a30021))) (q (q (w 0xe0c2934b738562 0x2dd60e28aac8707 0x2dca5bbc1a70485 0x7dc0c94107820e) (w 0x22a612588a896e7 0x11825bcc4530dcd 0x2dee2bc85770686 0x8d25bec2010a35)) (q (w 0x127c4934b7f8402 0x58c3724b81857a 0xac01684c09707 0x2e16295854e805b) (w 0x199428e4b87901e 0x3cc07788789713 0x20961ee88249717 0x90c11f80f316cd)))) (q (q (q (w 0x19de33b856a971b 0x162a5c7c0a50a49 0x2c0a2c5c52b07ce 0x2c40a14b03922a) (w 0x21bc2ad40b18222 0x87c2bb4111843a 0xb0c0884b9189ee 0x14d429185211722)) (q (w 0x8742ae4b91905e 0x14d42918b911727 0x139c19e84ec9723 0x2e5606d83b4867b) (w 0x1d44381810d0dc9 0x1a241b98110972f 0x1484161882f0776 0x36c2f141118a46))) (q (q (w 0x148c0888b929733 0x2e4e43e86688223 0x79c0f2805114bd 0x2e6e13d898714bf) (w 0x91233bc6770a9d 0x148a5cec1a501d2 0x1dc44c4b9f844e 0x14441a084fa9743)) (q (w 0x1dc0084ba38a1a 0x14ac5294ba580ea 0x2e8603a8ba094a7 0x15425d3c35b0901) (w 0x2a8c1754b0f961e 0x2eae24b84c09753 0x9da5d6c4970979 0xb642604baf844a)))))) (q (q (q (q (q (w 0x2ece1cf83889763 0x1bda5d7c21d175d 0x1b225dac42f0862 0x14425dbc7cb07ce) (w 0x8741224bb986ce 0x1d5c21886dc9777 0x2efe279850c977b 0x11041ad852b0909)) (q (w 0x2f0e0d282449783 0x2ed437484410f99 0x1eb41ad86b2978b 0x259e4b387aa978f) (w 0x2caa5e4c5350aed 0x23242f846278c4e 0x2f2e0e3881a8be3 0x29025e6c1c709d9))) (q (q (w 0x2f1448b4bcf8a52 0x10340548524922f 0x107e20f8bb2881b 0x2f4601681a903d1) (w 0x2f4e014802f03d1 0x90c11f8bd596ce 0x1154461846097af 0x2f661d4845b067e)) (q (w 0xde17c8017006d 0x9e21b5c2d506d5 0x88c11589b100ae 0x7a402981cc97b7) (w 0xb2c1b38a2a97bb 0x29ec4a84a2b85a6 0x2f642bd4a7b89e6 0x131c2864bd98aee)))) (q (q (q (w 0x2f8625b81e497bf 0x2f8e2a182970aed 0x2f964f784fd0e19 0x1c3c20784610746) (w 0x1c225f3c13b08ee 0x1c1c36b8be708aa 0x144426588c308b6 0x2b7c1a185430e02)) (q (w 0x2f925f3cbe309e6 0x11fa5f2c7010ff2 0x91c13186fd1636 0x150c2ac855b0796) (w 0x7e40c44b1b8852 0x11642b1826304ca 0x2c6c384845507fe 0x2f945f381ed0a0e))) (q (q (w 0x2b7c5f184f30e1e 0x1c3a0c4c7010a86 0x150c2ac43ff89fa 0xbc41eb8a8488ab) (w 0x11fc10083310166 0x2c40a281430902 0x16bc43e826d1696 0x17dc2fe85e90c62)) (q (w 0xa0c08a82a90bea 0x230c22d87070dae 0x277c38485790852 0x96c37e86b90df2) (w 0x91c112826304ca 0x150c38586ff0e02 0x13cc2bb40b38996 0xffe4a883fe8e17))))) (q (q (q (q (w 0x150c22a80b30ab9 0x25c2059c1890df6 0xffa22ac70113ba 0xffe263870d0aaa) (w 0xa7437e892f16d9 0x1b5c16b84f90aee 0x116c3fc83a30e0e 0x115438483ff1186)) (q (w 0x1bec38084cb0aaa 0x62605983cb0312 0x2c6a1ffc5730a15 0x25c4384851103da) (w 0x15dc38087f909f2 0x1c043fc854307fe 0x156a059c1890166 0xffe2a18579044a))) (q (q (w 0x105a059c1890166 0xda416b41898626 0x15560f6880888ab 0x1c1a2b9c3eb0ca1) (w 0xf644fc4809885e 0x1c0402d831f05aa 0x14fc29043d9892e 0x277616b837d125f)) (q (w 0x18f417383d90636 0x16c24b87010426 0xbac003838887b3 0xba41c2863c93bf) (w 0xb5c18d89de95bf 0x281c1c3863c9637 0x2b7c58d82d105ce 0x16c1ec85271452)))) (q (q (q (w 0xf6624b870109c2 0x281e1c3831d0c79 0xb9417389f9156e 0x125c1ec833d05a6) (w 0x2c6e23782ea956f 0xf6419e8ab713b9 0x24ba4eec4970e02 0xc7c00282eb06f2)) (q (w 0xcf455b82d713ba 0xf6624b870107b2 0xf64497c1c909d9 0x2b7c4fc49dd892e) (w 0x141c0f44ab7892e 0x125c0168a9915bf 0x2adc4f682eb0972 0xf6424b870113ba))) (q (q (w 0x2ade1c389f887b3 0x1be25f1c3dd1441 0x1ae41ee8a210482 0x2ac5a6809f0212) (w 0x14a44fc822706da 0x277431e8ab70d12 0xb9c1808aa30e0a 0xf6416982fd05ca)) (q (w 0xb9e24b87010e26 0xb9c24b81110a72 0x13d426482d685cf 0x2ac0d4863c87b3) (w 0x14e44eec5210a46 0x277429f83d89443 0x205424b84c10e02 0x1b5a55bc1c905ce))))))))) (q (q (q (q (q (q (q (q (w 0x104c08a842f10ee 0x227c38448778832 0x15342a783d5049a 0x1ae443b8635101e) (w 0xe14383870517c6 0x6a4422863d140e 0xdb45a682410df2 0x89c29e89f90e2a)) (q (w 0x277438985290446 0x125c26087011442 0x72417388150986 0x21de55b8a99061a) (w 0x52a44fc497128e 0x6a431e804f00b2 0xdf43838a370dae 0x87c11085210df6))) (q (q (w 0x1194514853f0422 0x1c0444f871507b2 0xc3417388150982 0x21dc27384ef09da) (w 0x84c514404f892e 0xb9c40a870107b2 0x13c24b887709ce 0xb9e0c08696809f)) (q (w 0x21de3b083dd0d79 0x227e3a383dd0d75 0x27761ea83dd0d95 0x277436983d70fad) (w 0x1ecc1f386c6940f 0x2ade1f386b89443 0x2f965038a210f79 0x1e7a5f3c3130fe1)))) (q (q (q (w 0x8fa5f4c6c507ae 0x21ec2b54beb8446 0x1b441eb87d490f7 0x14e02981e497db) (w 0x2fbe1b686371695 0x7a242ac1c910a9 0xe94581405380a6 0x2c0e2b08ba30ab6)) (q (w 0xdc45958b270a39 0x2fce2df815697e3 0x9e25fac075121d 0x2fe60988bf7841e) (w 0x26c230ac5d50c29 0x14a41164bfb838e 0x9b42b680af03fa 0x16bc2f588c90286))) (q (q (w 0x151c16b40af850e 0x2256141889497fb 0x2ffe16882d50811 0x2d3224ec2c50939) (w 0xef41f74b4d8586 0x3d607a8b8a877b 0xda1f7c9dd1441 0x14ec50240378362)) (q (w 0x277607b8bc28363 0x15ca502c19b1701 0xaec54245738586 0x2a161eb8ae09443) (w 0x1394273805b063d 0x86e10d840c95c3 0x1b207fc11501fd 0xaca206c5810b32))))) (q (q (q (q (w 0x6945614b81844e 0x2cb429588369717 0x125c4e882ea906f 0xd6c35a49d1902a) (w 0xd6c3724bc38f5e 0x2f740f24c018d2a 0x300e12b82b297bb 0x264a602c2d109f5)) (q (w 0xce418f4c0781de 0x1ebc16f87ea9813 0x303624187089817 0x90a607c1a71221) (w 0x30142664c118052 0x3bc10c8244899b 0x304e02b8a5e980b 0x2d2260ac8931619))) (q (q (w 0x156a60bc2870a56 0x6940084c19898e 0x30766038c1b971a 0x90260fc22b0ab5) (w 0x2c32610c55b0446 0x2ea42604c23850e 0x1f0459587b29753 0xc4c20c4c258faa)) (q (w 0x1eec29587be984f 0x30ae53d87789853 0x224e53c88930ad9 0x902616c37f084d) (w 0x137c2864c2f81da 0x30ce1b885169863 0x30d60878437149d 0x30de37a84370f95)))) (q (q (q (w 0x30e637984370f91 0x4e261dc52b0e8d 0x1664c3827b00b2 0x1ce209cc0cb1655) (w 0x71c5cd489f913e 0x30f60fc81e6930f 0x90261fc0a104f9 0x310610b8abd005e)) (q (w 0x7f4621c27f04ed 0x311e1ee8b2a988b 0x12fa624c5070aed 0x3042625c49905d2) (w 0x13345d14c118056 0x31360788240899b 0x902627c1a7047d 0x2f3c2b64c518412))) (q (q (w 0x2b5423f4bcf882a 0x314e09a8a5e95ab 0x208a62ac04f0e1d 0x208e12783dd019e) (w 0x146262bc201046d 0xa5c13c487b90f6 0x316e4438b0c98b3 0x1e8262ec3cd1059)) (q (w 0x4343744c5f88de 0x318e0aa884b18c3 0x16e2632c29d11b5 0x31a628c8c678cce) (w 0x31ae3d183130f81 0x3182636c4ff0f4d 0x98c6324c61823a 0x31be149827698cb)))))) (q (q (q (q (q (w 0x684638c1c103c9 0x1b1c59e873898e7 0x36c06486c698eb 0xac0e681e698ef) (w 0x47436b4c79800a 0x43c36e4c7b822a 0x1bec065875298fb 0x32c39c4c7f8d7a)) (q (w 0x8e263bcc770d76 0x43457c4c8181b6 0x321612582a89907 0x9ac13680490385) (w 0x8645c78240990f 0x38c0758010971f 0x2f6c403801081d7 0x8fc120802f0456))) (q (q (w 0x238a5edc223044e 0xdc45be4c8989de 0x146c208856c96fb 0x17ac33288c904da) (w 0x1b9c22985788823 0x2b2a645c7bf0f62 0x2b2e2b6847f0a52 0x323616282c313f1)) (q (w 0x224e14584371125 0x105a647c2170a49 0x53423a4c91966a 0x1ef45f28b509927) (w 0x1e7a5a8c6c70f66 0x325e3dc8c9589fe 0x120264cc4a71211 0x67c43e860906ba)))) (q (q (q (w 0xf8c1ef856d0d1a 0x327621c86089937 0x327e21e84390c19 0x2732650c31d09d9) (w 0x10f464e49cd87c6 0x6ac0748242993b 0x329645f82a89947 0x68a653c1750d49)) (q (w 0x2dfc0108c87033a 0x17a44508c570402 0x321e0508b52833b 0x2b2643e8ac90211) (w 0x2c2e3dd8c291615 0x68a443c887054d 0x842c181a38b9a 0x32a60e481e68b9b))) (q (q (w 0x1bc4874cab9282 0x32b60168ba8921f 0x2422657c4410dcd 0x13f43db4cb1892e) (w 0x6940f44cb38f72 0x19ec1354cb59822 0x10f4348809c996f 0x17d41ef83e3085e)) (q (w 0x2761548b2f123a 0x1eca65cccb10a45 0x32e43dc4cbb82f2 0x32f608c857c9973) (w 0x32fe3d8811d1271 0x120c1aa84f50a1d 0x7b42ae83cb15a2 0x1e0442e82ab117e))))) (q (q (q (q (w 0x321436385ef10fa 0xa1413585e90bea 0x1572660c7390ed6 0x330465d4cc38806) (w 0x17a42fa8c850d8e 0xa143dd820104d6 0x32ee3dc87390ed6 0x35c11c801d02ad)) (q (w 0x22842f4826f16d2 0xf8c2fa8c9f0b6a 0x22fc45282a9123a 0x1c7c3da877f0f7a) (w 0x14e43b582850e72 0x33160e08cb90a52 0x10f42e1c5c30ca9 0x14a42b5856d03b6))) (q (q (w 0x17d43428cc10556 0x21742f482470492 0x33143dd820104d6 0xa1439c871f0f6a) (w 0x19563dc81c10ed6 0x32fe1428469197d 0xd9c662c3d90a1d 0x22fc0e08cbe998f)) (q (w 0x32e4382876b0a72 0x32e638286550f66 0x330a652cca50ed5 0x32143638ca504ca) (w 0x80413585e90bea 0x1ce43b582850f76 0xb544788548994b 0x1e0423489ed15c2)))) (q (q (q (w 0x193430482ed094e 0x12541c784ef0666 0x146c2b5856d0926 0x129c65285290a32) (w 0x17a433386851212 0x1eec100826b0bda 0x1dfc32a87b31972 0xa142b287390f6a)) (q (w 0x1ee40e087050ed6 0x12f22a4c753192a 0x7b4429465583c2 0x1a3c17d85ff0a22) (w 0xb5c1ec856b102a 0x13d42918a290a52 0xa14471849709de 0x1dac45f87811212))) (q (q (w 0x44629c8110994b 0x32944848cb9892e 0x2da43274ca58f72 0x9b45858021092a) (w 0x17a434885db18ae 0x159438f877f1142 0x2c2e3dd8201050a 0xe4c17b83330cad)) (q (w 0x153c586856b03b6 0x19d434288530aa2 0x22fc6148b0b0bea 0x15943da877f0f7a) (w 0x1ce43dd876b050a 0x173c2e9819c8667 0x3440cec0490b0a 0x315c135826d0042))))))) (q (q (q (q (q (q (w 0x80445085e9046a 0xa1438f877f0d16 0xe4e48484a70f76 0x173e27a831b09d5) (w 0x15842178ad10f62 0xa143c084c70ba2 0x100c47885608caf 0x92c36386570f66)) (q (w 0x129c1998393048e 0x1ce43dc876b1212 0x325465287050667 0xdd21c9c7530a92) (w 0x105c20c86210866 0x35c02284db0b0e 0x200c425826f01a2 0x4742da85e90c62))) (q (q (w 0x10ce0b4898486eb 0x14a43d9842f1239 0x11c4291846d0f62 0x15261428909092e) (w 0x125c4788acf0ac1 0x22fc3cf89090a02 0x1dac3c08549048e 0x254010819c8a93)) (q (w 0x315c5bf826d04d6 0xaa42fa88a10bd2 0x10bc2e840218402 0x11c423687b10f66) (w 0x1c7c3bf8021117e 0x129c3b582850e72 0x1ee42a487bb1212 0x28a41c4419d992a)))) (q (q (q (w 0x6743a945498a4e 0x1404010419d8726 0x1744484402189fe 0xe4e14287b1085e) (w 0x2ee232bc2f11441 0x238c0fb8a2907b2 0x11d427f87b9092e 0x17ac13781c10f3e)) (q (w 0x1e04031884b0b6e 0x1c143d88909023a 0xdb42948a4c90a7 0x1442526c5270a46) (w 0x12040f48355096e 0x1ee41ba863f03ee 0x1dfc2178a4d092e 0xdd608e85130e3e))) (q (q (w 0x7dc5148cc71771 0x1e7c27f87b9092e 0x242442983750f66 0xdd638287810f62) (w 0x214e210892f10f1 0x7dc2938bd1070e 0x242427f87b9092e 0x1ce43a983750f3e)) (q (w 0x2e7c46d4375833a 0x242427f87b9092e 0x6741ba827f0f3e 0x23244728bce86eb) (w 0x2c2e0bf86e6925f 0x2d725e7c18518ed 0x5541378b5d80c6 0x32fe03181e8994b))))) (q (q (q (q (w 0x1a92585c10d1615 0x3292663c06902f6 0x2702664c5bf0b1e 0xd3c023832509a6) (w 0x12042b780d101ae 0x1a14401884b1372 0x17a42de863710fa 0x10bc08e826d0bde)) (q (w 0xcbc047886c9997 0x50c0a982f10a5a 0x120423f856d0ade 0x192434785b10b7a) (w 0x11041368cc90bde 0x3ec0bb86e7021a 0x1b9a197c7b50efe 0x14b64da8857198e))) (q (q (w 0x220c1358c730475 0x14b42db85b90bd6 0xcbc3638c770f3e 0x54a197c7390402) (w 0x9b42f785bd179e 0x7dc19787b31616 0x1eec3a987390402 0x14b6034879e865f)) (q (w 0x5ec12386a518ea 0x1eec10082b302ee 0x1b9c0fb87530e72 0x1d4c197827f050e) (w 0x684498432f8e0a 0x21b60f381e90382 0xcbe0ce8375065d 0x5621bac4ff0f71)))) (q (q (q (w 0x1572498c26f111e 0x2f3e29c8b0b84c6 0x1ec263ac1f70339 0x26145264cc7886e) (w 0x1ee423884970f62 0xa1c3cf890909fe 0x59c3d986e70882 0x674197875302e6)) (q (w 0x333627e88f0949b 0x220c23f80fd16fd 0x9ac2f785ed10fa 0x7a443681c10342) (w 0x1104143815f03ce 0x5b43d986e70d8e 0x1eec100817302ce 0x67439c8753149a))) (q (q (w 0x183207ecc75065e 0x10f421c82f916d2 0x1204241808301ae 0x1e7c034835b10d6) (w 0x5e40ba87b30d4a 0x1ce438f87b50efe 0x17f443e85fb0b36 0x1b9c3b582850556)) (q (w 0x17d42f4826d021a 0x1dac14281ed0556 0x92c11b419d83fa 0x6743638c7705f3) (w 0x1ce415585f51142 0x7b43b5828503fa 0x676382875301fa 0x2f44109885313f1)))))) (q (q (q (q (q (w 0x242427f87b9092e 0x1c7c66587b10f3e 0xa1407e81fd0e72 0x178a197c7530ed6) (w 0x31dc125886d00c6 0x265a429c7390d8e 0x1b9c352810d0a5a 0x214c3b581790306)) (q (w 0x3f40fe832f0f66 0xcbe3a9876b050a 0x1ce43638c7712ad 0x9240f7892690a7) (w 0x54c15482ab01a2 0x19c03285bd0bea 0x9b44cb85ef0bd2 0x674197486d850a))) (q (q (w 0x33043dc419d8e0a 0xcbc0c187b2865f 0x1b9c086886d0d4a 0x87419981c11976) (w 0x214c0ce8c950446 0x1ce438f87b50efe 0x1dac14280fd03fa 0x15f20cec7050ea6)) (q (w 0x32243dc432f81ae 0x9ac58f856f0382 0x17d42fb85e91192 0xe4c48488bf0552) (w 0x1ec4217876b050a 0x10cc136433388e2 0x92c15485f50bd2 0xccc3d9816f0d8e)))) (q (q (q (w 0x1dac14281fd0e72 0x67407e875308e2 0x306445f8020833b 0x88c10e879f1212) (w 0x1c7c3bf819d0f76 0x1dac14280fd0e72 0xbc4301419d8ea6 0xf41cd808f0036)) (q (w 0x11fc240856d0662 0x5140a1815502a6 0x16c42de887d0d0a 0x110413685ef0bd2) (w 0x236a199c287021a 0x3f41c9c21f043a 0x288420a40fd833a 0x1ef41ef835d023a))) (q (q (w 0x115c24087b105da 0x10a4229845b04ca 0x14f405e8579045a 0x1a9428987810f6a) (w 0x21f42fa863102ea 0x5e43d982ab0bfa 0x32920cec1ed0542 0x2f221cdc5b50bd2)) (q (w 0x22fc29a855d160a 0x1dac3c082a9048e 0x1ec42298b3e8867 0x10cc2fa839b023a) (w 0x7fc49044338542 0x7b40ce82ab022e 0x6763b587390866 0x15dc219c4f3192d))))) (q (q (q (q (w 0x2204156486d8a7a 0x3f421987be9103 0x1efc29e857712af 0x1d4c0ce827f01fa) (w 0x24a20cec0fd0f7e 0x67438249298a52 0x18c45478524833b 0xc2c1838510932f)) (q (w 0x7e429686a4860f 0x17d42da81550e0a 0x4343b582830556 0x6740f687050dce) (w 0x10a45a2430b8ea6 0x1ecc241847f06aa 0x157424683cb15a2 0xaa412388bf0a6a))) (q (q (w 0x1e041cd85f50c7e 0x2a4c461452d8ed6 0x6b601581ac949b 0xa0c07e852d0f7d) (w 0x674373810d0ed6 0x67618587530e0a 0x2902185c41b0a49 0xa843df452d8a6a)) (q (w 0x2c7e1508b3e9483 0x16d457c4bc988b2 0x3f45204c758bea 0x7fc1f08a209483) (w 0x18fc20a823708fe 0x16d419288e51106 0x265455785b70b72 0x1ec4176811d1006)))) (q (q (q (w 0x15e4214845308b6 0x1d4c3c087b50a7a 0x1efc3d98a410a26 0x1b1c1258c7701fa) (w 0x2cfa644c7390ed6 0x1efc64484591482 0x290607e819d0e0a 0xa0c1258a571905)) (q (w 0x16d42fa8c8494af 0x295c3734c8995f2 0x1d4c0ce86c71482 0x676382876b0e72) (w 0x1462520c4311695 0x29ec29487b909b2 0x1a4413582a10af2 0x1dac15585f50bd2))) (q (q (w 0x7b439c87bb0402 0x14ce1c8853289b3 0x295e13f85790f7d 0x315c25681b30b99) (w 0x1ef445f854f0bb6 0x1eec100871f0f6a 0x6ce3b582810e72 0x12c43db88f10979)) (q (w 0x552258c4930342 0x281408c8271008a 0x8ec12480d101ae 0x14640d984b116fe) (w 0x1a444078a570a52 0x17e42da88a10bd2 0x1ce43dd82010bea 0x22fa0d9c76b0502)))))))) (q (q (q (q (q (q (q (w 0x1efc0d982ad166e 0x1c143b5827f03da 0x322a0d9c7bf09b2 0x2dfc15088bf0a86) (w 0x4740e081e50342 0x22842f4839b04d6 0x1ce43dd82010f7e 0x150c571439b8276)) (q (w 0x17d415488bf0963 0x3f43df87530736 0x13cc5ef439b8ed6 0x255c2bd44d98f72) (w 0x9fc07e87bf0b9b 0x158252bc39b12af 0x6cc52b4c8b95a2 0x67438280fd0ea6))) (q (q (w 0x15d4582855c94af 0x3f43df8b058f02 0x22fc07e87bf0a86 0x17a42fa82a9048e) (w 0x1ce43dd820104da 0x1dac3738283021a 0x1c1452b8ca58ea6 0x2c7c0d94a57833a)) (q (w 0x17a4136810d0dce 0x1efc0f682ab0bea 0x9aa0d9c7050ed6 0x17a42ed8cbb98e6) (w 0x22fc15485f51142 0x1dac39c87530f7a 0x14d45714cc183fa 0x3f43df839b1982)))) (q (q (q (w 0x22fc29a8b048737 0x17a42fa82a9048e 0x1b9c652810d04da 0x1efc3a981b30736) (w 0x7f4382876b01fa 0x87c4ac41b394ae 0x6cc13f89588737 0x6ce07e87bf14ae)) (q (w 0x7f4100819d0f75 0x1c120cec7390ea6 0x1984641485390a6 0x9fc2e64661821a) (w 0x3f43df81b310a6 0x180a0d9c19d0ed6 0x11c2e6c38d064a 0x11fc24080d101ae))) (q (q (w 0x200c42589f7082a 0x17bc2de863710fa 0xbb43d9811d04da 0x114c22d84590f62) (w 0x1e0438f87b50efe 0x2482429c4290e0a 0xf42be4921821a 0x26d40aa80d101ae)) (q (w 0x5140ec8583021a 0x9b42f785b10b7a 0x1dfc15582a90492 0x1dac39c871f0f6a) (w 0x1b9c490810d0852 0x214e382873910a6 0x34406b80450b99 0x27dc20a847f0902))))) (q (q (q (q (w 0x21f40a9815504e2 0x17f42da85e90c62 0x27da2e6c11d0bea 0x1140238271111a) (w 0x55406880d70afa 0xfa2490c11d02a6 0x18fc20a847f06de 0x24842db85b511ca)) (q (w 0x67c30388cf0f76 0x93412484050b06 0x1ed43bf8247117e 0xbb407d87390e3e) (w 0x329a303c76b023a 0x1dfc490858303e2 0xd82490c71f0f6a 0x186c0e181f10626))) (q (q (w 0x18242e285d3033e 0x1204026838d064a 0x9c44fb841508fe 0x16d42f588e50c7e) (w 0x181c15689210b6e 0xbb43d9811d0b9a 0x114c22d84590f62 0x214c14082830dce)) (q (w 0x1e0438f87b50efe 0x10a4382876b0e72 0xa041c681ae8ba7 0xc9420a823308fe) (w 0x220c31f8c85055a 0x16d42e68aaf11ca 0x200c4ca85b70b72 0x1ec417687b3023a)))) (q (q (q (w 0x1dfc229845b08b2 0x10a43c0871f0f6a 0xa0c33041af8496 0x1b1c63b81af0dce) (w 0x1d4c0ce81b30ba6 0x1dac07e87bf0e72 0x10cc2bd419d8e0a 0x6ce0b1819c835f)) (q (w 0x1c7c3bf80210f3d 0x3f43df8b1f0f76 0x1ce40d986c70496 0x2542010c7530ed6) (w 0x255c01041b38a52 0xd6c21888948043 0x1a94238879f0f62 0x1d4c0b7816b0f66))) (q (q (w 0x84373819d0ed6 0xc3c510423383da 0x105c1f083e505db 0x2db4520895d0162) (w 0x1ec44c287b30862 0x16bc238846d0f3e 0x17d42fb85e90c62 0x8cc363824b054a)) (q (w 0x67439c87b503da 0x1d4c01086e70506 0x32ec5bf40b18ed6 0x8ce10088a10bd2) (w 0xbb2152c5350af1 0x11fc4e681ff071a 0x21f41368a41082e 0x17f42f486310466)))))) (q (q (q (q (q (w 0x1ef445f82a90bea 0x10c414187390f6a 0x13fc26c41ff8ed6 0x3f43df81ff1212) (w 0x26143cf80b10dce 0x1d4c23887b10042 0x860ce846d0f66 0x2c62fa85e912b9)) (q (w 0x24cc119c35b1101 0xdd2176c7b303da 0x116c1768a9309e6 0x1a92176c4290f02) (w 0x7fc0f681f90466 0x22fc17686e7130a 0x10a43b580fd0f7e 0x11b43d9879f0042))) (q (q (w 0x1d4c0ce84710f62 0x150c566823283ff 0x7b426581f90d4a 0x8ce214878108b6) (w 0x22541ad81f90d49 0x10a40f682330dce 0x2a4c2b885588467 0x1e0422d84cb122a)) (q (w 0x1eec0fe852c85db 0x18c44ae826d1482 0x76450943758bd2 0x11fc12483970662) (w 0xaac0a181450902 0x17d42d6863f0552 0x1b9c4c2828306ea 0x1ecc0ff823305da)))) (q (q (q (w 0x11c4236879f0f62 0x1dac0ce80210852 0x1d4c38f87b50efe 0x8607e87bf0e72) (w 0xa7415982270af1 0x7fe4ea850e833b 0x8407e819d0f7d 0x320c5bc87b0833b)) (q (w 0x11fc32485bf1006 0x1ce43638c7717ca 0x672119c7b30852 0xaca0cec02103ee) (w 0x7dc119829d04c2 0x3f43df8021033a 0x14a438542338ea6 0x13fc24287b905db))) (q (q (w 0x5b435286c706b6 0x1c143cf829d02e2 0x1ef439c87b30466 0x1efc010819d0852) (w 0x31940ce848901fa 0x8601080fd0f7e 0x120c2778355142d 0x158429483cb0ad6)) (q (w 0x3f63db88f11832 0x120c29483cb13dd 0x144427783550ad6 0x6763db88f117be) (w 0x1e044788b0317bd 0xd0c16b42338f6e 0x32f2198c50f122a 0x3441974375822e))))) (q (q (q (q (w 0xe36217856c865f 0xf8628c85330a39 0x16243008671092a 0x125c5c843e58b06) (w 0x148c49484bc8867 0x266c4af4485892e 0x14b6279850e89b3 0xcc2299cc770e09)) (q (w 0x47449743318746 0x69c24245ad885e 0x23d2242c0211212 0x24240d38497195a) (w 0x12140fe885d0382 0xa1415485f9101e 0x121664b80210ea6 0x17360f681c116d5))) (q (q (w 0x12163df84850f79 0x193426884a90929 0x203c64e856b0a9e 0x17dc2fc83e31192) (w 0xaa448e8b2f013a 0x12a6142891c813b 0x1eea268c163195d 0x1d4c3d98285013a)) (q (w 0x1214614877f0f6a 0x7a204ec7bd0f7e 0x125c5d444858b9a 0x2ddc3dc80e90b9b) (w 0x1e7c48484ff034e 0x95436382470042 0x33222e9c09d0f7a 0x2c34444868f03da)))) (q (q (q (w 0x1806142842f023a 0x124c27584ef10f5 0x2d9c18e8ba90392 0x313c3dc80e903fa) (w 0x242427f81a716ee 0x1e0430087b10f3e 0x1d4c14287b30042 0x326a300c7bd0f76)) (q (w 0x22243528b4903de 0x58c37384d102d6 0x1ecc38f87b50efe 0x18043828753050a) (w 0x1b1c2e987bb1852 0x274123825504a6 0x16b204ec7bf0f7a 0xfa2268c11d1156))) (q (q (w 0x11521f4c5c50c5a 0x264103436586ca 0x3f204cc26f04d6 0x17f4464887d1932) (w 0x7b4155825b0bee 0x1d4c3df82850f66 0x67207ec021013a 0x17f4464887d1932)) (q (w 0x67614287b30bee 0xaa41238c990465 0x1efc14280fd033a 0x23d204ec09d0ea6) (w 0x2f5207ec0630382 0x69c5bb823f00a6 0x27604e876a833b 0x47442580fd04dd))))))) (q (q (q (q (q (q (w 0x7b4526857481fb 0xd5440e8b510a52 0x9645f28c931022 0x843d9878109e6) (w 0x1c1464b82470f7a 0x200c423826c8467 0xaac2fa85b50bd2 0x9fc5a04455823a)) (q (w 0x21545eb457589e6 0xc2c3d845ad981e 0x15d422a820d0a7a 0xc2e53d80210ea6) (w 0x17f443e8ba70f3d 0x251a2bac7b30556 0x313c11f849b03c2 0x15d413f85770446))) (q (q (w 0x1a9453d84290616 0x13cc2d681ed03f2 0x2192185c0210f02 0x88c10f849d1892) (w 0x69c0ce823f041a 0xc2c3dc84fd0f6e 0x1c1401087810466 0x89c11285768467)) (q (w 0x28f22bac4f30617 0x1494120841b073e 0x325a2d6c20d0a7a 0x126c4a345d38aea) (w 0x16b44bf81c9034e 0x1e046038a7b1836 0x8cc2e98021192e 0x82119c09d0ed6)))) (q (q (q (w 0x2a9c37345ad84b6 0x1574214845b0796 0x2b6c2a18a7b0996 0x843a9878103da) (w 0x18061b986108ba7 0x10c446787b10936 0x30c4188aaf0796 0x1b9c105810d0482)) (q (w 0x2f640d282a110f2 0x2154549835517ae 0x13cc2e9819d0a5a 0x16b401087530f02) (w 0x846668ada8c0f 0x181e30386118f72 0x13cc2e988551839 0x184401087b30f02))) (q (q (w 0x8cc2d686070e0a 0x27604e876b0f66 0x2542119c0e110f1 0xe5429845ad8852) (w 0x14421cac54f0aa6 0x8fa298c4c906d2 0x313a2e9c21f044a 0x181e24b820d173e)) (q (w 0x1c14122897f01e9 0x1d4c20880fd03fa 0x16d42fb8021034e 0x67207ac5f50bd2) (w 0x2b6415481ed048e 0x3d43d840fd850a 0x181c23487bb1852 0x325c01087bd0f7e))))) (q (q (q (q (w 0x2743c0890901fa 0x1dac3a987bf050a 0x96c2b040f58042 0x1e0448484c707f2) (w 0x325c01080f5013a 0x3f610c8af481eb 0x8660d38bbb16ed 0x16d440180c31212)) (q (w 0x10463a987b10042 0x843c0819d1211 0xaac15481ed048e 0x1c143b584110bea) (w 0x104604e846908da 0xa0c3738459035d 0x3d404e876b0ea6 0x212a04ec41104fe))) (q (q (w 0x2c0c28640f5911e 0x1fbc27f87ac835f 0x116612682a88823 0x181e3f684ff0f55) (w 0x18463b484ff0ee5 0x18b63fb842f0f95 0x19d415485670aa1 0x19862618a228acf)) (q (w 0x146a338c35b0f59 0x1a43d646a586e2 0x211e5e184828e3f 0x19c2429c1c51565) (w 0x19c623f848107aa 0x48a440c4ff0fdd 0x323a091c5810b56 0x69c5d445ab86da)))) (q (q (q (w 0x23c63fd81549113 0x18fc2db88c91595 0xaec1dc49218b6a 0x7c41564929856e) (w 0x278a124c2491267 0x1b924abc0db1176 0x2a432849598516 0x1fac24b87f092bf)) (q (w 0x1fc24cac50109fe 0x23da4cdc4ff038e 0x2ab2027c8fb009e 0xd2c24149d5838e) (w 0x1b5c23886e89427 0x288e5da84411443 0xb6c1e983591359 0x28f60fc89a885b7))) (q (q (w 0x71c28880891879 0x29361ea847e8113 0x19c423f83d50d65 0x1bd46008b248ce3) (w 0x1fdc5e18b2494af 0x19c63388a570882 0x29e252bcbc30901 0x43c4c64aa786e2)) (q (w 0x2abe28087a2931b 0x51e0a4814704f1 0x120c217835b0f41 0xc24204414988fe) (w 0x2ace2ae855b0746 0x1aea565c42f0c4d 0x1afa4ecc93513b2 0x1b3a49ac93512d6)))))) (q (q (q (q (q (w 0x10bc591496b89fe 0x31dc06786b8959b 0x131c2b04adb875e 0x2bd627f865e95c7) (w 0x2c0e2a182650ab9 0x262e51284311315 0x9021b0c61b06c1 0x10c44c6461b84b2)) (q (w 0x2c164598b16931b 0x1a6a591c3550a59 0xc825a8c6b3049a 0x13aa190c05b09c2) (w 0x10bc3534b6d863a 0x202438a4b798d6a 0x10fc21d860c9013 0x2e46104861a887f))) (q (q (w 0x2a861ea824d1541 0x1b925dac4c70f89 0x15325eac7a1022a 0x1cea5ebc4a50942) (w 0x12ea60ec7b101b6 0x3202624c2c5057e 0x1522649c2ad114e 0x326610b8c410be6)) (q (w 0x4a609681290021 0x1e82096c2170c35 0x1cea64dc70308e2 0x18f2652c6f908e2) (w 0x9944684ca781c2 0x27fe27a89fe9977 0x32f612683d50aa5 0x1eb2660c2950dc9)))) (q (q (q (w 0x1472664c737049a 0x1f1a665c20106e2 0x148a666c7f1085e 0x4842c24ccf843a) (w 0x6845d8411f823e 0x2ec627c8a168243 0x1c42668c16d08e9 0x4340aa4cd382da)) (q (w 0x10c44428b0699ab 0x87c115852299af 0x17c62f8850e99b3 0x62a66dcab30af1) (w 0x1eb266ec2b303f6 0x1d8266fc6c507ce 0xf9c3494ce187ce 0x120466f835b0d66))) (q (q (w 0x10bc3d74ce388fe 0x1b541f387f699cb 0x338667086bc99cf 0x2eda674cc5f0f3d) (w 0x33ae23b8be508de 0x245c2378caf0f7d 0x2e5c4c74caf88ee 0x32c4da4ced8d8a)) (q (w 0x33c622086f499df 0x33ce37284410f5d 0x120c23f842f1785 0x338c2178ce699eb) (w 0x33c667887f699ef 0x3e267accf719e9 0x1b3267bc2411436 0x5741204cf987ae))))) (q (q (q (q (w 0x33f632889f299f7 0x1efc3de8c290ad9 0x3406459880299ff 0x522681c0291249) (w 0x33d45bc87cd176e 0x4743e6414999c6 0xcfc22f4b798ec6 0x1eac1ad86b0976f)) (q (w 0x2ef65de87549a0b 0x341e349817b0d6d 0x342636e810f0ea9 0x1ba24c9c0e11325) (w 0x3002685c9b51006 0x522686cbc30882 0x8bc56d4d0f8c7e 0x288e2b28a2295b7))) (q (q (w 0x201a610c25b1841 0x128c2e148078146 0x170e1668aee8947 0xdaa181c3030609) (w 0x3bc008430585a6 0x454200436b81e6 0x15e455d8bfc95df 0x1482688c8c317fb)) (q (w 0x21dc3a94d138586 0x1d5421b86dc9a2b 0x3466494877e9a2f 0x346e3dc83dd0d9d) (w 0x347637781150f89 0x347e3a983d50ead 0x3e2001c0030409 0x240c0ce40a38146)))) (q (q (w 0x13344884205834e 0x34864648b5a899b 0x1eba557caaf0fa1 0xc1c01c4d238a02) (w 0x349628086ac860f 0x348c3f54d2780d2 0x1f641ea87be9a53 0x21f40ab8c0c9a57)) (w 0x303633f867d0b7e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425616602532670644250820614),(16,117660227911766),(17,156547503123621811077211596800599509188642),(22,127008760782983),(27,1188999232510689289),(39,16308748318),(41,11812520075),(44,65893947393870761792094364),(68,1058473468331688081),(75,846853145309220565352855535686),(76,6368958896100940945218756199923752),(78,117660630597718),(81,7896012694752607789190),(87,1032498819066493856497111638042),(88,11843327642267988451354),(89,139104932315166),(117,968380582781444234),(122,1418683914360446990),(126,1094498968963309715),(127,7159938205905548295122350609023005),(131,8265118727857723637904),(136,136905507037410),(143,122407096840672632358789126),(144,127008760193063),(145,1825580289944514897476308764278790),(148,986394981559394438),(150,1094477526070403222),(156,103367400738063698075312153),(163,121508585685149),(164,106394770402113081545195617),(167,14564114486),(168,1544751716363321358),(196,12765628834750780792858),(206,1040438178900009136),(207,1819509227992186914),(209,1751956332824813574),(214,126456052375695),(215,9298280537013198717104),(216,1139544312226996437),(217,139103993299061),(225,1342130966025822218),(229,1058448728715903115),(239,560806112327559904653583697038207839625245),(255,1585396823018446940),(258,127005942538416),(259,34458075451054093767082002),(268,15503646870),(269,1099011912359174291),(281,64684283546847403920375894),(292,1441187618577784849),(338,1139547611231649980),(356,14794739153262386675778),(365,436896997912944662),(369,12027736546106405347334),(371,869281599769002000),(373,117661167575174),(374,139103993036917),(380,11437274089915626496022),(385,16711819465),(386,123159598211216),(387,96766688043142),(389,16980476089),(396,12175328513094859710474),(399,119860459298954),(400,15906463915),(407,117570471175457090184601610),(408,995414828620726448),(409,2535548817783202240660741470543901),(414,129207784546474),(432,14462612188244159823888),(434,116562259886225),(435,123709286916290),(437,873798943695364234),(441,129207784661197),(442,117570471193471488694116358),(443,12470512453668838203410),(449,1094498968963571890),(452,981902380739747986),(454,14020088509750865256508),(457,1581235),(458,113652751979878864227467320),(461,16980345011),(464,1103497920874348738),(472,129205234262170),(478,119861331779735),(487,122408203798455938494070850),(492,8744815164959368052930),(496,112443752373287390525800498),(498,503638508511097502809358322311511610294306),(500,2434136767347830231678982132613144),(501,1121515618656944322),(502,977399330331181209),(503,1008923974476701785),(506,127005875372202),(508,9187537022178238865602),(509,1013429226861772953),(511,139104932921564),(512,3579078226249758515226),(517,1117015867454570648),(518,193138594659002634868287946758),(520,16644915320),(527,995413179554291858),(537,1139547611231772903),(543,123314123386407213708361757),(550,995415927595483293),(552,32040223766784440828968970),(554,455617246170867498827846647839),(555,3579082729848245289008),(556,1441218405574606903),(557,1139532215182966941),(561,1135030266232520860),(562,133605831188693),(563,9298167940976408625341),(573,12987070831177367224400),(578,51687703747137739715731482),(584,73450914551754191149826242),(586,194620672491619),(588,15705358563),(589,16242229475),(590,16242262243),(593,4021867631413578498082),(596,4612208486566060318776),(600,139104932823197),(610,113652309244507546731610184),(614,1135043461244567728),(616,8458542304514273450104985848602655),(620,129757875871910),(622,34759975017706603835285526),(632,1639370194860736556),(641,213862125977678),(662,139103993200816),(663,1675405039932162132),(664,127007083331729),(665,7896026205551489368087),(667,1121529913382019285),(676,8966135553199758000274),(682,238056146214968),(691,1020159311048953521966351392824),(697,9187460452737296728210),(698,16980467897),(702,14351864145614343323654),(703,13651153631026661179442),(704,14647012050793696149510),(705,1747451633954258978),(706,14942159955973048975366),(707,15089733908562725388294),(708,1842027226129039394),(709,309521584070576447955929595929),(710,203965917266000),(711,3547451),(712,1445753894462185570),(714,3285257),(715,3350797),(717,3481873),(718,3547409),(721,3318037),(723,3514649),(724,3547417),(725,1099011912292032595),(726,139104597401693),(727,3416349),(728,3514653),(729,3547421),(730,3383583),(734,3514655),(735,3547423),(736,3689569515315591921680),(737,1058473470882119885),(738,14499591248083033849922),(739,4612122915974116999197),(740,222108463185998),(741,103366643728523),(742,8966176092743229816966),(743,129207314784426),(744,75264155229776005848113212),(745,12685074598),(746,3350827),(747,12618009843415447429145),(749,11437526296992653131814),(750,1666430276136091730),(751,2892087),(753,2066283061724846407694),(755,3547447),(756,3383611),(757,3416379),(760,15385521402961671716924),(761,124804368777350),(767,3547457),(768,626472924218595102727935164610),(769,2028448957264014187361744988487686),(770,14647165200672710262850),(771,16242262130),(772,14942313105852063088706),(773,80273610948643),(774,15052993570294320398402),(776,15705047104),(777,3187019),(778,2711851),(779,1049465722005758094),(780,2744607),(781,100617260572822),(782,3187027),(785,188570606698544),(787,34760196396652087829258262),(788,3514711),(790,9298276025712023183453),(791,80273610948675),(792,3383643),(793,2842911),(795,3514715),(798,711649014735487006),(802,1589839395187032124),(803,1035908187906162790),(805,1089951383434608754),(808,981904030141407378),(810,1044962122311016619),(811,2312442309725920209139147519655954),(813,702641815480746012),(814,1116972981198831736),(815,1053922586415644778),(816,1292661194280861752),(817,9150639008432972570679),(818,3416435),(819,3449203),(824,106394770402078996147478615),(825,11585118278274758623261),(827,37783396497499936803749944),(828,12550873242),(829,3039547),(832,10551947485560669724697),(833,1441187618846343197),(835,209463475404888),(836,9003105606939157643476),(837,226503757889592),(840,3383667),(850,13651113095329869389874),(901,139104597401788),(909,121509995192496),(911,1116958680366063631),(1020,121510599205058),(1021,2629919),(1022,176473696845846),(1023,9150593972441799458873),(1024,157784281153584),(1025,1288079525166702614),(1026,86447346669393529881427990),(1027,103366643605651),(1028,9298140884736309698590),(1029,157784281120816),(1030,102816283074587),(1031,3449209),(1032,8707800018039761018936),(1033,4464634540573453647920),(1034,1094503917638443206),(1035,34759975017706601956188174),(1036,27506309415048039130251290),(1037,1058470171877130378),(1038,4464634536726706651192),(1039,2892063),(1040,194065882857486),(1041,4464580488031405129753),(1042,13872496542762008059929),(1043,37782916774043986845720624),(1044,3579064711049407315982),(1045,1589803657770450970),(1046,247613398103517356856353030178),(1047,133605831155925),(1048,3579064711049407315990),(1049,15839617219),(1050,100615380738099),(1051,309521584070549424160954171448),(1052,1950108670390165518),(1053,129205166981262),(1054,101167351931015),(1055,1094478076094898346),(1056,10551947485560669921311),(1057,96722109052197495596605496),(1058,1058439931279917086),(1059,12987642814170781196376),(1060,100617259786263),(1061,1288079525166702606),(1062,106393515870361244291309648),(1063,8965991420966902775942),(1064,136355079839911),(1065,103366643654795),(1066,129758144102539),(1067,1288059732078305294),(1068,2629947),(1069,1445688469694595114),(1070,4611978784842518511658),(1071,3247018808625449869326),(1072,139103993397456),(1073,1013416029231218712),(1074,127558852821175),(1075,1139547611231568050),(1076,139103993348298),(1077,2398346971950243561486),(1078,1139544310750347350),(1079,1049458024417689794),(1080,4612172460518827057181),(1081,136905573990601),(1082,1139513522008596634),(1083,9150422813659485626426),(1084,963850593868234838),(1085,37783212025555599678210098),(1086,3514721),(1087,2892097),(1088,136355146301519),(1089,3449143),(1090,157786428899408),(1091,1715907196183052336),(1092,1040455773099319430),(1093,2892123),(1094,2842939),(1095,2580767),(1096,981864992377716826),(1097,37783211917454912755327005),(1098,29319845686888028321480733),(1099,1134987379708313724),(1100,864771402066083904),(1101,1008886590141939808),(1102,837749804301860922),(1103,9150548930945954291766),(1104,3383607),(1105,36574286156372784414244886),(1106,4464634531777360658488),(1107,2629943),(1108,2398324453952576495638),(1109,1414228693312036890),(1110,2810167),(1111,1292563883072208918),(1112,3449175),(1113,2810143),(1114,3247018808625449877526),(1115,3383639),(1116,3088727),(1117,1292563883072307222),(1118,819735405792378934),(1119,9150548936445525671993),(1120,127005875388566),(1121,1139532216458084546),(1122,9150593984536427307062),(1123,2892119),(1124,3416445),(1125,963876435813646394),(1126,14315123807345938333762),(1127,1139547611231617208),(1128,136905506881720),(1129,103366643826827),(1130,8264983612170240573536),(1131,129205167063206),(1132,129758144315579),(1133,12953551032),(1134,2580791),(1135,1139547611231699122),(1136,103366643630131),(1137,1094504467595583658),(1138,3416411),(1139,601707171482019217629267410998),(1140,1094503917571162290),(1141,36572035410387666129330190),(1142,1135044010932404326),(1143,12765664863547799822362),(1144,176473696845838),(1145,127558852591799),(1146,127005875323022),(1147,15436333086),(1148,128653464297502),(1149,15704768542),(1150,1134992872366907451),(1151,8929061886975671803965),(1152,9298212941231439749181),(1153,15503745190),(1154,2398328957551734079502),(1155,136904835317790),(1156,15436791894),(1157,80273610948686),(1158,8265123215508995563547),(1159,102816149545099),(1160,136355281420464),(1161,8486340030308973068315),(1162,14564270256),(1163,1135030266030686301),(1164,3039553),(1165,1121502422705299632),(1166,4612208486566060326968),(1167,37783212025546802511446066),(1168,86749614864629408065093692),(1169,2398346977999235465242),(1170,1094477526070509718),(1171,247607956756593337525648572422),(1172,188022327369750),(1173,13872496542762679066649),(1174,9298275992726473170974),(1175,1032515441575152628765896966170),(1176,18136064199188363872485390),(1177,1441187618644893713),(1178,1116998270905163831),(1179,1445688469694529562),(1180,2398346977999235399706),(1181,3121467),(1182,129207784136843),(1183,1062972671053398160),(1184,129207784038539),(1185,1441218405574565936),(1186,1589837195895308344),(1187,139103993348266),(1188,9529810983),(1189,136905506963643),(1190,129205167063182),(1191,103674724075314193145274424),(1192,139104597401820),(1193,7084261359569871495198),(1194,1116999922856960055),(1195,3209985700644520189978),(1196,702630266581557309),(1197,16980476124),(1198,11585073225236054728730),(1199,981904030141407387),(1200,240186967199489095400715132945),(1201,1058460825156141226),(1202,2028463815567242959403672777801746),(1203,1135040155125456974),(1204,1396207697464320022),(1205,128653061644312),(1206,7084252354570109820987),(1207,1117022465396703432),(1208,1121520016837673154),(1209,114859759716414393854468156),(1210,16712007896),(1211,13872496542762007986201),(1212,113643639274792352479641625),(1213,450663672846461077905457012762),(1214,1693488158186733624),(1215,129203757637771),(1216,1094477526070542490),(1217,8671005642622873198726),(1218,8043744272225300602907),(1219,1058452577677959344),(1220,1292581477406097430),(1221,29319808829440772280672285),(1222,3579078226246335963158),(1223,1288077324264357913),(1224,1094498968359362743),(1225,101167351931027),(1226,1135040711994867791),(1227,124830593980791004710264858),(1228,2028466290842674116885172300431366),(1229,1135009921911193679),(1230,1099011915513651410),(1231,1292566082363932698),(1232,26296350451642499535708185),(1233,1441220604597829661),(1234,9298280538115193675984),(1235,819742551074037814),(1236,136904701509808),(1237,4462672391594907445082475408384022),(1238,3579064714900986707990),(1239,113650833896797565388070937),(1240,16443203754),(1241,3579064710499651502097),(1242,1288061931101593622),(1243,3579060201952221806617),(1244,12765709902292852490266),(1245,3579082731499056414794),(1246,3579082731499056414746),(1247,35063091961364546388115530),(1248,262466865186225991416331452422),(1249,102815746965565),(1250,1396214294534086678),(1251,2066283061724846440470),(1252,3247018808627060531226),(1253,8966176086144348250251),(1254,1585333595798102089),(1255,4612208495364301086808),(1256,8966176093294126874824),(1257,157239759593494),(1258,15772115098),(1259,37783175050993312446734415),(1260,1116992773347090489),(1261,1927609364353843229),(1262,118209782366343),(1263,8043744303020015943879),(1264,3579082725447916797966),(1265,1288077325875011610),(1266,307044495029306091031447011394),(1267,10588976081698453446681),(1268,950360688727310483),(1269,8523413676186859257991),(1270,8560329705974331408578),(1271,136905574113496),(1272,76473745663678469178458306),(1273,136905506832567),(1274,157240296464398),(1275,12765561280205473407007),(1276,16309305554),(1277,1441218405574606873),(1278,4464634540575601393744),(1279,129206375022737),(1280,136905574064312),(1281,11437373169657520209951),(1282,3652653506969536118790),(1283,1117015863091470423),(1284,207262304403512),(1285,129758144512075),(1286,106114683740217),(1287,869297544366366874),(1288,15839133801),(1289,1585320401054588943),(1290,37783396411922745173434393),(1291,136905037242576),(1292,1288072926217846801),(1293,101167352135815),(1294,1121530462130938039),(1295,3394610782210705539086),(1296,85767947010076),(1297,702630267856855070),(1298,10551947485560401289245),(1299,9335169520462418518216),(1300,133605831123122),(1301,1135035764461805769),(1302,1292583126337929242),(1303,846779546229530781),(1304,1012721393541574235948121702410),(1305,123617277192009961460531234),(1306,37782916774058281436413978),(1307,4612172457219889520669),(1308,1022417731398590602),(1309,139104597278925),(1310,136904701509777),(1311,262474119589653374185372729350),(1312,12765583798204147130397),(1313,134156726722611),(1314,127558852591655),(1315,10551947485558790660121),(1316,1094475876803010707),(1317,1121524412534538294),(1318,1585333595798208599),(1319,299616249518986732073845473305),(1320,1292583676697788442),(1321,37783396492986989851140125),(1322,940939013525403965817992208413),(1323,12987642814170781196380),(1324,37783396492986988710199325),(1325,1139544860908806301),(1326,139103993299149),(1327,873795096142897298),(1328,4464503924087350042638),(1329,1878064824006230098),(1330,856757873700763987041237721114),(1331,12617969311018800898073),(1332,1288072926217814033),(1333,31738066351074600693334050),(1334,7626953570371634206016490371997718),(1335,10589367913558135283737),(1336,37783396497488939070218296),(1337,96768164503687),(1338,9187519004480456163522),(1339,940931153109909574209830920251),(1340,12765709898993713274909),(1341,16980467932),(1342,3039579),(1343,1585335794821455960),(1344,1062978719844114637),(1345,235851754438736),(1346,3579060207452397232153),(1347,12986944727638820380743),(1348,34760196396652087829258319),(1349,139104597409949),(1350,127008761372873),(1351,1558361475721682970),(1352,1094503917571203273),(1353,15839338672),(1354,127557309046929),(1355,133606435250386),(1356,1094504467595583690),(1357,1139544311555875029),(1358,139104530219186),(1359,4612208489316651565116),(1360,36573585126071831024336951),(1361,127008761258150),(1362,16711999704),(1363,104576695600647841765384221),(1364,1585335794821431325),(1365,73450951463264434129682626),(1366,12550750362),(1367,15436873824),(1368,139103993274569),(1369,75264635291046463315312792),(1370,1058449279075721355),(1371,5829855740962542395422),(1372,10588994098295986184221),(1373,16980345037),(1374,1094477526137757862),(1375,1139539913844850889),(1376,1585335794821365789),(1377,12282282134),(1378,127005875159175),(1379,127005875232903),(1380,1062208169939937856677701492816),(1381,37783175050993312446734358),(1382,37783396443450693089165368),(1383,8560329705974532849858),(1384,1121515617918664857),(1385,16711876809),(1386,37783396492990289057349692),(1387,1441220604597854264),(1388,1441220604597854256),(1389,711652309847171095),(1390,139104597278907),(1391,130307765616782),(1392,1062978719844090060),(1393,136904701575352),(1394,136905506881719),(1395,136903694917815),(1396,103366643867802),(1397,102816619405466),(1398,119311374540951),(1399,3579078226249758760989),(1400,1860037229746470986),(1401,15839133777),(1402,1053922586415644751),(1403,75264155229776005848113211),(1404,1288059732078313497),(1405,1121530462130856089),(1406,1094478076094898330),(1407,134156727763131),(1408,136905506832571),(1409,139104932790425),(1410,1544782504635129870),(1411,1288079523287638030),(1412,11141259406),(1413,136905573990593),(1414,14020088512500852293692),(1415,4464634536726975152184),(1416,8265136760399987286172),(1417,36574286124867380446683161),(1418,93696068076206599713513494),(1419,1288077325875011598),(1420,1139539912905294018),(1421,120409946644614),(1422,571996609764109550677930729494),(1423,139104530170013),(1424,1094477525197996179),(1425,139103992938577),(1426,1585333595798167632),(1427,3039575),(1428,94909679945346522674585626),(1429,12618090910408166268950),(1430,12618090910408166268998),(1431,37783396492985339442855992),(1432,73449401725068866288173190),(1433,27808651550416138681237526),(1434,1562782060006162458),(1435,139104932823228),(1436,27808651491856697866313753),(1437,139104932921528),(1438,2066283061724846432270),(1439,139104530170044),(1440,139104530301116),(1441,8560284662281073656002),(1442,9335174018565091754189),(1443,15571099824),(1444,4612208489316382900253),(1445,12765561280206010277917),(1446,116009685147786),(1447,15704965174),(1448,9150404794861318774800),(1449,129205167079578),(1450,1441187618846277661),(1451,37782510941179012280967216),(1452,1094503917571096746),(1453,14020088505352482938909),(1454,11811512335),(1455,126456051654710),(1456,15436529718),(1457,128655074910262),(1458,4464548965583463874585),(1459,873796744135131270),(1460,123615100291544634567647238),(1461,4611978784841981575194),(1462,1062978719373934731),(1463,103916399575194),(1464,13651153631026661310546),(1465,1008903633780277392),(1466,12550619275),(1467,127005942538390),(1468,9298140900131283918875),(1469,76473561110659443088392348),(1470,111829918476942290041921591),(1471,11437499272096421175334),(1472,134703127953584),(1473,87421442703388),(1474,13872514559911175979064),(1475,15532721526545035624504),(1476,1878064273109434418),(1477,12282151047),(1478,7158165463547197513866),(1479,1099011912090706067),(1480,102816619372694),(1481,3039585),(1482,12617969311018801094687),(1483,837756402579128347),(1484,3209985700644520189966),(1485,873801694353686698),(1486,100617260572807),(1487,133605830893746),(1488,864778549428609088),(1489,138554170474672),(1490,106663299399823),(1491,1585320401323024401),(1492,1040455773099180166),(1493,1094503917571063974),(1494,1094503917638443174),(1495,12550873258),(1496,1139547610426245325),(1497,995415378779332754),(1498,1121524414950457434),(1499,9298167940976811344081),(1500,1044958822836748464),(1501,101717107851414),(1502,8265123232005697019962),(1503,139103993397424),(1504,2535600816706162203105429503025169),(1505,1134986279256858705),(1506,1135026963334570077),(1507,1116971880478941265),(1508,139104530210973),(1509,1058470171877269642),(1510,129207784521915),(1511,136905506881729),(1512,127008761053319),(1513,11812397191),(1514,981870485908709403),(1515,206716307021912),(1516,9335115465721481019580),(1517,134703195054263),(1518,128655344140454),(1519,136905037242544),(1520,1049465722005487786),(1521,4464634531228745654297),(1522,1117015867252736089),(1523,9298212923638247186507),(1524,963853889651286094),(1525,134702523932838),(1526,8929233021562488823895),(1527,15828256725347812728861),(1528,34760233285634986286137366),(1529,238046347968526),(1530,102816149659787),(1531,103366643630227),(1532,103366643671187),(1533,16443596987),(1534,1139531665427153084),(1535,1008925627905581208),(1536,702640713217220636),(1537,106115490046128),(1538,1094475325906346131),(1539,101167351980179),(1540,119860794843274),(1541,1135033558256771143),(1542,113949523351640946600230926),(1543,1117022462242324647),(1544,101167351849095),(1545,873795095136190603),(1546,12802603403636021887036),(1547,37783396492990288788676637),(1548,136905574113464),(1549,7158165463546727645322),(1550,8043744286519219970071),(1551,136904768463032),(1552,136904768413846),(1553,114852565094406981989916701),(1554,846824135148410040490903928854),(1555,12765628834200420999194),(1556,9298249001915302977622),(1557,1058466871597039680),(1558,8117553797862142460051),(1559,968375087236792473),(1560,1058473471016042667),(1561,13651113095330339184727),(1562,309521584070549423607439925273),(1563,9150566931049000927325),(1564,8929206002164486258781),(1565,9150404784419448447030),(1566,11409694862),(1567,842270998262898835),(1568,1094477526137757831),(1569,102816283967549),(1570,102815746203699),(1571,103367622207080622914215958),(1572,15571148995),(1573,8634121186418619629703),(1574,968375087236792467),(1575,127005942538418),(1576,102816686727318),(1577,8080547705428643233947),(1578,1094501713648107550),(1579,11437499272096421175318),(1580,139100771729562),(1581,11843372711803125203004),(1582,16617317561422626556932412917332377634),(1583,14429143118),(1584,981870484633411611),(1585,10552519480646496935950),(1586,16980582593),(1587,3039519),(1588,1292596872448065586),(1589,1008926170479853643),(1590,15435915366),(1591,1139516821147631786),(1592,11812519979),(1593,11811512359),(1594,1445685719036280857),(1595,963870386016215063),(1596,1053944579198607495),(1597,711654509138894875),(1598,6862891406993494630427),(1599,7896044219949998620695),(1600,11437373169657520111647),(1601,10551803352778528759833),(1602,1441187618913443865),(1603,1058448728715878547),(1604,2398346975798534291481),(1605,9187523495984113320089),(1606,1990851),(1607,1099011913835569335),(1608,27808651491857247890653210),(1609,26296534905579585715617823),(1610,14362173526),(1611,15705227350),(1612,601704753445912548736354107530),(1613,6040436766),(1614,122408351372412926619615298),(1615,123315045737123898500644930),(1616,1058470171944239243),(1617,1040432681274515591),(1618,100061598367774),(1619,55314186107630342338822174),(1620,129204428587147),(1621,129207784308875),(1622,1040455773099180175),(1623,1134992874514653270),(1624,1094503917302759510),(1625,128658297241686),(1626,101167352119431),(1627,1670868451063119914),(1628,136905507037415),(1629,136905506881689),(1630,113643491624268673533354039),(1631,11812519951),(1632,103916398821404),(1633,1121530462734844057),(1634,71032989125545888780402864),(1635,8043744255183340355613),(1636,1116992768381034553),(1637,111829881506892948957519927),(1638,9298212975316300472413),(1639,134156727894201),(1640,1008926177661296793),(1641,1089977222964330526),(1642,1288061931101593614),(1643,3579078221848289452046),(1644,16309305533),(1645,626472924513693461712236642456),(1646,67706967188409581290356888),(1647,1116976276981882958),(1648,9150422813660022513722),(1649,12987624804171660402780),(1650,1134960438653182030),(1651,9298275989428407902297),(1652,6040502350),(1653,1116976276981891161),(1654,708157923351723369901733822495),(1655,10551929455767118389273),(1656,9298275991627162722397),(1657,1134992874514653262),(1658,106394770402076797124223067),(1659,64684320575458384909893778),(1660,8486186877131357364311),(1661,101167352135839),(1662,75264598370534519108722834),(1663,940910601334199779885021052988),(1664,1544784703926820886),(1665,8965959893569615552647),(1666,1089950282312065105),(1667,869278292845461520),(1668,8043618171433854951451),(1669,10552519480646496935958),(1670,9297861653862831333457),(1671,124528657696332519165788257),(1672,1139531115671339196),(1673,134156727894211),(1674,9150548933144977547322),(1675,8043618171438351753274),(1676,188030850195478),(1677,8634040080387332194393),(1678,8486484144393913065499),(1679,8265105217604838694970),(1680,15385147566806989758493),(1681,16912449639),(1682,126453501517840),(1683,1035907084434268175),(1684,16913318012),(1685,9298167937122211668057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d2a696c42f0f89 0x17a4318826d1486 0x34c6086826c9a5f 0x13fc3d14d33850e) (w 0x10dc6114d358fa6 0x34de14e8c029847 0x34e621f80650b0d 0x1d8269dcced0e05)) (q (w 0x31843834d1f9a3e 0x26d43774d3d98f6 0x78413b4d3f8e1a 0x350e104823f1a83) (w 0xe32654c06f1951 0x189a343c42f0d0e 0x3b41194d458862 0x329e0738ca68467))) (q (q (w 0x351e09881250cb5 0x1492650c1c91941 0x4cc32e4d4986f2 0x66c28e4d4b8262) (w 0x14043d0419b8332 0x13f428087a89a9b 0x13f463687e489fb 0x1be0378c3c89fb)) (q (w 0xaa2636cd4d0f89 0x94c4994d4f83ae 0x24ce51382d684a7 0x289e3ad85010ea1) (w 0x1eaa6a8c5010d89 0xc7a6a9c7e70a02 0x14043b44d558676 0x28b44254d578ee2)))) (q (q (q (w 0x247e295891e9ab3 0x422055c0ab13d1 0x9ba17ec2fd0602 0x7b456c43018506) (w 0x343e2da8d0e93d3 0x356e3bc84410dbd 0x357637785010dc9 0x1eb26afc46508bd)) (q (w 0x13426b0c7e90a02 0x9b26b1c5eb050a 0x17f42f782a9106a 0x24de49b8b54906b) (w 0x35226b2c1c504f9 0xe14293453b8a76 0x359e2c7826e9a93 0x14ca33dc67b12b9))) (q (q (w 0x164276453395b6 0xa2c295891c80b3 0x35a62638ace95b7 0x1d726b5c4f315c1) (w 0x1cc26b6c75109fe 0x1a434a4d6f926a 0x35ce08e84149ae3 0x35ca6bac0690d69)) (q (w 0x2eda6bbc8030c66 0x2ce43844bb7860a 0x1cf43e986cb18d6 0x31ae27f87c69673) (w 0x32426bcc5ff15b1 0x215a648c115050e 0x93c58e485780d2 0x35f628087c49af7))))) (q (q (q (q (w 0x1faa455c8ab125d 0xb4c22f4d7f8a02 0x14e44f74d8185a2 0x1f1c27f87a09b07) (w 0x17fc46489729b0b 0xd6c24086490c82 0x1f043b686a7050a 0x17dc56b497398be)) (q (w 0x33246c3cd6318bf 0x16dc50c4d898f46 0x13fc3e986af1ac6 0x27a45ee4d8b823a) (w 0x36246b181a70bee 0x18444d28d8b0f46 0x2edc4b9804f09fa 0x11ac23982670852))) (q (q (w 0x26962638ba292e7 0x1fbc6b1824d18bd 0x362427f87d30e86 0x7940e0893893d3) (w 0x27a40ce81a7048e 0x13c08e828509fa 0x26946c281f90c22 0x11ac4b984fd03f2)) (q (w 0xd0c6af493988e6 0x19024b9caab092e 0x2d5c24081ed0be2 0x1c24381869706b6) (w 0x163c59445f1850a 0x117c347839f0752 0x10a427783430ade 0x17dc2f488aa934b)))) (q (q (q (w 0x143c0f68ad90bea 0x2edc2f8811d134a 0x28622f8c2850852 0x1c6a455c35b110a) (w 0x19040ff471b867e 0x10a41428d63134a 0x31b42f881f9023a 0x25cc47b8aaf1aae)) (q (w 0x7fe23584731272 0x17c608e8b351ae5 0x25ba49cc17b0d35 0x14924d2c33f0686) (w 0xe7c1d489e98726 0x7fc0fb871b08be 0x13fc3f841ff88d6 0x25cc6bf4b298f5e))) (q (q (w 0x7fc3d7846b1652 0x2cd66b988fa83ff 0x13425dbcd670d1d 0x317e2db84d18bd6) (w 0x195a3e9c4ff0fa5 0x120423f808f072e 0x16f443e81431a16 0xc4413785ef0b62)) (q (w 0x31ec59a841709b6 0x9bc0f68b5c811f 0x16fc2c782ab18c6 0xa0c04786390bfe) (w 0x31ec3d286e50f52 0x9340ce8742811f 0x34bc2fa82a9048e 0x14c438d82d70752)))))) (q (q (q (q (q (w 0x1fbc357828303f2 0x23c27f88ab0de2 0x10a4308804f1a6a 0x11ac1d78c7b0a26) (w 0x54a047c4fd08e6 0x1f40364311915e 0xab442584810b32 0x17fc2df863f0b02)) (q (w 0x242c31c86310076 0xf241b683851ae6 0xc4406180d101ae 0x1dec66487370352) (w 0x684381811d0e3a 0xb9426484bf11e6 0x13f423587a308e6 0x7fc214876908b6))) (q (q (w 0x7e4298406d811e 0x22ac357845b072f 0x7fc02784ff023a 0x11cc69a806d011e) (w 0x1b627e842908d6 0x3612298c1f91525 0x13cc549406d80da 0xd0c54d84608b03)) (q (w 0x2abc2cccaab092e 0x2a44557465783fe 0x7fc235865708b6 0xb44588465780da) (w 0x9fc0fe882a915f 0xd545ec853b0902 0x13cc4d2896f08c2 0x31ec23b88af0852)))) (q (q (q (w 0x31b40ff84770b32 0x11dc0ff859908e6 0x13cc29e8a8a9057 0x7fc03686571056) (w 0x14c6279853080db 0x195e1e2821d10cd 0xf241cf822516f5 0x15642358ccf096a)) (q (w 0x195e46786570a6a 0x233c32b8499199d 0x132c22d46578a6a 0x1b429a85590cae) (w 0x15d4467465783fe 0x7fc03686571517 0x195e447827080db 0x1c6c23083930a75))) (q (q (w 0x1c6a54dc46b03ee 0x1b2555c46103ee 0x2cd254dc1ff1536 0x149431f836d0c62) (w 0x14f41c98b3919c6 0x11ac214817b02ee 0x7fc0368a9b08e6 0x13cc5a04b119b0a)) (q (w 0x2a6c14f8b11166b 0x34da54dc06d03fe 0x2ce60ff8b1183ee 0x1b25aecc7b04d9) (w 0x2cd254dca9b1672 0x14d4585429f853e 0x1b60ff806d1536 0x2a6e45785991349))))) (q (q (q (q (w 0xe8c23081ff011e 0x31aa047c06d090e 0x23c3d087c11056 0x34d2047c06d090e) (w 0x2764156482b9562 0x15c4292820d0c22 0x1fe4198850b03da 0x11fc32485ff0612)) (q (w 0x11741f6882b0796 0x121c1dd808f08b6 0x2ac421481ff00da 0x1b40ff808f08b6) (w 0xe8c2438aaa811f 0x2452243c08f00da 0x7fc047845b03ee 0x237a047c06d090e))) (q (q (w 0x2dec50b8499043e 0xd0c19f81ff0a6a 0x23c1f883a308c2 0x290c20a448780da) (w 0x19242c78c7b16ba 0x34ba415c63f0c62 0x116c24348df822a 0x1b404783f303fe)) (q (w 0x14945f785ee890f 0x13ac0e0821f04de 0x1bac08a827f0a6a 0x11cc4154a4387e2) (w 0x14d41e58a4308fe 0xd0c19d8c6d04fe 0x10a42cc846116f6 0x7fc29a83f10746)))) (q (q (q (w 0x116c243806d011e 0x7fc036808f07e6 0xb3c235845e80db 0x3234036408f859a) (w 0x7fe235846280db 0x51a166c9590f5d 0x2cc21f8cd6d0422 0x1b41f8446390a6)) (q (w 0x84413c41ff83fe 0x121e0d48a7287e3 0x4ac415c1270021 0x2bf402b882a92b3) (w 0x1b46b64a43907e 0x2aae09385f294e7 0x2c2e17481a90981 0x118e429882b08c5))) (q (q (w 0x242a415c12b1555 0x42095c12b024e 0x25cc5134aab838a 0x25ce03681ff08d6) (w 0xaa40f6827f1735 0xd0c19d88d89663 0xe7c1d48afe8677 0x7fc235833b08be)) (q (w 0xea464741ff92e6 0x2a6c0ff445f873e 0x14ec10f870a92e7 0x7fc4b984610752) (w 0x1a721d4ca7308d6 0x21f4240835b0a62 0x16040f682ad0bfa 0x9341d4845b0eae))))))) (q (q (q (q (q (q (w 0x1d440ff84290e96 0x11ac3b0872f14e6 0x1664513453180da 0x1b42358a7303fe) (w 0x29cc0ff8531053e 0xa7c2198a26853f 0xa7e0ff806d14e6 0x17e4336880f0729)) (q (w 0xf7c1f182ad0592 0x142c40881ed0986 0xc8c19f83430e36 0x10ce3bd87a5072b) (w 0x14c623082110a75 0x1da43d68cc90866 0x7fc2b285130f46 0x1ba219c46b053e))) (q (q (w 0x118429d884f038a 0x1abc0fc84870e36 0x13fc378810f1156 0x11cc214804f1a6a) (w 0x10cc235829f03fe 0x1f0c3c183948867 0x1db43e0824d0a62 0x159428984330f96)) (q (w 0x2d3c235829f03fe 0x11ac2cc439589fa 0x7e4654443383fe 0x25bc46c8305063e) (w 0x22bc54d846109e6 0x2cc4156453b83fe 0x10cc29d829e8b33 0x312a1cac46b072a)))) (q (q (q (w 0x118c0d48b0b0992 0x10ce22d84fd0532 0x14ee0ff8395053e 0x2ad418f84f311b1) (w 0xa7c14c845d0a76 0x14c21cac1ff072a 0xa4c66e82b10e36 0xa7c1ca847308d6)) (q (w 0x98446d42b183fe 0xe5415882930a63 0xa7c21981ff053e 0x84463742b183fe) (w 0x7fc14f8395038e 0x11cc0c6429f8562 0xfdc581418d88d6 0x31940ff829f031a))) (q (q (w 0x21ca0c6c1ff053e 0x116c22e853507d6 0x6360ff829f031a 0x15e57e8057107d) (w 0x85c499830b189d 0x11841a1833f08be 0x117c0ff846b115e 0x290a14fc18d14e6)) (q (w 0x85c14f829913ba 0xa7e0c681ff14e6 0xea422d8a91144d 0xac614f81ff00da) (w 0x63422f833b08c1 0x85c14f814708d6 0x2b9214fc18d0562 0x2a2a158c45d07d6))))) (q (q (q (q (w 0xa7c0fc852d0ff2 0x43c455869d03fe 0x11ac23987570df6 0x1d4453982b10dba) (w 0x63403684290eaa 0x902036c1ff053e 0x323c12d88cf077a 0xa7c0368535042e)) (q (w 0x1e42036c1ff031a 0xb1416084ff09ca 0x1df404785210ae2 0x1b603682c50586) (w 0x19ca047c9670f59 0x2c320c6cc231276 0x27820ffc26d1276 0x120214fc34f068a))) (q (q (w 0x16fc31f81550696 0xa7c20b86390c62 0x27740788010853f 0x7f449142b1848a) (w 0x69c5bb8245048e 0x4401481ea867f 0x25c21a1c215047a 0xb146894395968a)) (q (w 0x31dc29986f88753 0x117621b8c908867 0xee222fc5390d11 0x2e6438145339166) (w 0x2b8229dc79f0e6e 0x2d2a2b8c3630a0a 0x6b40f3466d911a 0x200c63e41ad83ca)))) (q (q (q (w 0x14043f3471b82a6 0x248e53185b6907f 0x29a202cc1c700b1 0xd8c5d849338b7e) (w 0x96c5f5855c86c7 0x4344788b5492cf 0x441058c4c91e3 0x157426583a092df)) (q (w 0x10b424043a18ac2 0x7e4358435786ae 0x96c5f58c1892e7 0x1400580f893c3) (w 0xe3c04d860294c7 0xe6404886028137 0x15062a089ee8733 0x54a2e8c5d10fe5))) (q (q (w 0x24606281010122 0x1d120e5c1330395 0x2c6094603849a 0x2a2e0e7858894e7) (w 0x30fa548cb2b0ed9 0x3dc44c4215842a 0x14ac45c897681ef 0x14a42d548b9988e)) (q (w 0x2a6e0d384c08b57 0x2ad6098813508e9 0x11b45e5885300b1 0x6ac4f5405988d2) (w 0x8ec09083b893d7 0x1f42090c8831162 0x2bfe16c82df097e 0x255e100810d12ad)))))) (q (q (q (q (q (w 0x10621cac48b0729 0x8942bc448b86e2 0x2cd62a1855d1663 0x2df2593cb270771) (w 0x2cc389467b8cf6 0xc26184855a9673 0x1cc25ccc4c71891 0x35ba5d8c6bf019e)) (q (w 0xd9c50b4bef93b2 0x308e62489ec9827 0x132c2884c3f898e 0x18062798600989b) (w 0x304a635c11d1ab1 0x150c4f745418a82 0x1d5c34186ea9827 0x1c6c3aa4c6f8ede))) (q (q (w 0x20cc5ec471b9a16 0xce4570483389e6 0xc2c4674c7789ca 0x304c27e84f30936) (w 0xc2c265856298fb 0x1df44a88d550c02 0x7242a184f309ca 0x304c27e8c7d128e)) (q (w 0x18065d7855c8ac7 0x12ea609c1c70b31 0x1cda4f6c9ed05f6 0x32c06d86c5025a) (w 0x33243b4412d8186 0x299e1ee8a6698fb 0x162648c1790dc9 0x70a02cc49719b2)))) (q (q (q (w 0x13419383190c2a 0x9b46b9841903a2 0x19a42c7863704e2 0x74608e851d0cd6) (w 0x280230ac2010e6d 0x20344c74ccf8a6a 0x20362ff85bf0552 0x149266ec1c7175d)) (q (w 0xaca671c22b043e 0x2be2689c28f1a86 0x313c4844d2f821e 0x355612b820d1a87) (w 0x95c244839b1a85 0x63450087bc9ab3 0x7f410482230ea6 0x350c0bf86e704ae))) (q (q (w 0x35543dd8d590f7e 0x103c0a6847504ae 0x22fc4438cfe9a87 0x126c0d384b70ab6) (w 0xc3451a48878ed6 0x221c27384ed09de 0x9f43df810b086e 0x2ebc4d8821f052e)) (q (w 0x232c0f681c704fe 0x4c45b7427d84ce 0x1c144bf807710f2 0xaac2fa85b5160e) (w 0x9fc13e81eb00c6 0x232c3b581ed038e 0x2bb42b0427d84ce 0x14245f048878486))))) (q (q (q (q (w 0xbdc10189648a13 0x146428b8443088a 0x9f467f8b2f0a9e 0x1dfc3da87bb1852) (w 0x17d434887bf0f7a 0x17e440785f71192 0x32c40f6827f054e 0x9dc14a82970dce)) (q (w 0x7dc3b58493038e 0x9f61128c1e8407 0x28a405484230711 0x84466c82790a4e) (w 0x13dc18d88d8854f 0x110e218841685ef 0x15da222c5070979 0x251a465c2971362))) (q (q (w 0x6e45354965838e 0x844b28c968373 0x1e0456789ee92cb 0x29d251ac7bd098e) (w 0x1ef43c0855715a6 0x88c6a081ae8aaf 0x8451a85570456 0x131c25e89650f02)) (q (w 0x31142b545578f7a 0x17dc45088c9046a 0x1dac45f82ad0bea 0x14440d081ed03ee) (w 0x139c2778739097a 0x19da51ac021038e 0x2e6c13f828f117e 0x1e0401084c30a0e)))) (q (q (q (w 0x28d233bc4ef0a96 0x139c33b878113da 0x325c2a58021038e 0x25942ab8c290f7e) (w 0x19de0e381ac8aaf 0x24224b2c1c71965 0x164410145578aae 0x7dc3b588bf055a)) (q (w 0x84249873903da 0x24746298cc68b23 0x1dac45f86e716a6 0x9fc1478295043e) (w 0x1efc61485911736 0x30643de87bb0f02 0x71c24d8baf1362 0x16460108557093a))) (q (q (w 0x71c2c884f31195 0x155e0108557093a 0x142c0f684c31025 0x4bc21345918a1e) (w 0xfc420f85249027 0x325a20fc21b0422 0x21b42ab48cb838e 0x82436c021052e)) (q (w 0x134c20b4a35851e 0x2aa43d94a6b8ade 0x157436383cb0806 0x1efc39c88bf0496) (w 0x1ec245fc76b10da 0x1494212836d0832 0x2d4c085830d0aae 0x23642fa86310042)))))))) (q (q (q (q (q (q (q (w 0x7b4283821f0556 0x28d43b5827f035a 0x8464a87b9038e 0x236424b8cd891b3) (w 0x8ac64a87b90aae 0x25164a28aa891b3 0x236410888cb04ed 0x325a465c0210aae)) (q (w 0x155c1538557092e 0x9f410148d98042 0x844465873919b2 0x22fc2ab8c950f72) (w 0x9fc15585fd10fa 0x1b9c115876b03da 0x7dc1128021052a 0x80c4b282768407))) (q (q (w 0x842ab821111b2 0x232c0448ba28407 0x226010820310da 0x29cc52f813100f1) (w 0x232c5a3413183ce 0x119c21347398406 0x147c39c830508ea 0x213c4a08bf500aa)) (q (w 0x14441a0813116a6 0xac044850d130e 0x2e8c0e381e503ce 0x1e042ab886d1196) (w 0x309a010c0210406 0x1cec39b874306e2 0x210c3b640898e8a 0xf341e9860c8263)))) (q (q (q (w 0x17d433a89ae8407 0x120c4638b2a88cf 0xa0c49b451f87ae 0x110e08a84428aaf) (w 0x249a242c48503d5 0x2440db801503ae 0x75e0ab8103055a 0xaac0f781f10b05)) (q (w 0xd741af88cc8e73 0x21b624b881a9087 0xaa20ebc1d70551 0x1441a147fd8ffa) (w 0x264211ec23d03d6 0x2af40d38b4d0932 0x279a1a1c1c5038e 0x10dc37848bf86e2))) (q (q (w 0x9343a548cb8fe2 0x43c37848d98ec2 0x4c60988754926f 0x259612382b30ffd) (w 0x34ca4d7cab91a5d 0x80464189e7911e 0xd60db8034946b 0x315a0dbc2571a25)) (q (w 0x33c456c3b7115a 0x29d658c856294e7 0x229e62b88a715ad 0x1fd255cc36d0831) (w 0xd441db4acf9676 0x1fcc5688ae295db 0x91c125824d0da2 0x36c1dc4b3b8f2a))))) (q (q (q (q (w 0x92c0648904968f 0x8ce074823296df 0x2cf25f0c1710e21 0x2140844c1f8496) (w 0x302602a8c08810b 0x28ba613c24d0e75 0x22dc2eb4a2f8532 0x36c2998b169853)) (q (w 0xcc63fc8330988b 0x1daa64ac5870405 0x32c63ba8a919522 0x130219cc33912c5) (w 0x1c224b1cba9078e 0x11bc0364cb39012 0x148420d868880db 0x207c554446588ca))) (q (q (w 0x1ef43698ceb19de 0x1f2c238871308de 0x43445586b30302 0x1eb423887130882) (w 0xd6c4b045218f96 0x5dc35986d319d6 0x1ef429086f502f6 0x11c423787130f5a)) (q (w 0x22ac3d645218f96 0x1acc389811d103f 0x1484217817b02ce 0x2c443fb81b70ec2) (w 0x454217881e92c3 0x1fdc29089610dea 0x1acc0db87611622 0x14a446f87f2903f)))) (q (q (q (w 0x2bbc5a4863f06e2 0x5b43de8be519ea 0x10bc40f871308e6 0x258437a82870a42) (w 0x2c443fb81b70ec2 0x1c4c14f87ac903f 0x454217881f02e2 0x1fdc29089610dea)) (q (w 0x14860db87611622 0x30ba40fcd430e09 0x1bca4b0c2570726 0x2d260fe820d0ce6) (w 0x1b5c3888287125d 0x2d2412080c302a6 0x19041b885bf0b1e 0xf5423f89bd0c92))) (q (q (w 0x207e63d8257103e 0x1fd430dc20d0c35 0x26f44c683710186 0x34ac38a86f70f7e) (w 0x25840b68c7b103e 0x207e588852102ee 0x1ebc10689950a91 0x1c541b88c070fea)) (q (w 0xebc2078cef15de 0x59c3408714985f 0x16fc12b8c2f0dee 0xa7a340c47f0c92) (w 0x1c543d78c2f823a 0x339c34087bf08e6 0xe4c12046818daa 0x95c40180c3198f)))))) (q (q (q (q (q (w 0x33fe23f86490b7e 0x23dc689c393189d 0x337a6a0ccff04ae 0xf9c35c811d053e) (w 0x350640f85211a82 0x2b540578ce30f75 0x26f4143864106da 0xfbc4c286e708fe)) (q (w 0x14846a0847302ce 0xfbe40f8257081e 0x7f45a4852b0d49 0x1b9e12b816719f6) (w 0x29541b68ce30e21 0x31ec36b89bd015e 0x18fc31886490b1e 0x2be23f86411192))) (q (q (w 0x2bc4c2c29b11b5 0x18fc2c786910dce 0xf5423f8cff0c92 0x95c40f868107de) (w 0x1eba057cb110a42 0x1c5435a811d1366 0x5dc0b3817b19ce 0x103c057842f122e)) (q (w 0x95c4c240af9622 0x904061871a87df 0x1a0612b81b7041a 0x6f419481890945) (w 0x15342b4828d0ea2 0x1d7c2958ad5161e 0x1b7408784170d02 0x16fc38c840f07de)))) (q (q (q (w 0x232431f86310c92 0x11fc321880f0c82 0x14840578763085e 0x28120c4c1b71622) (w 0x145c04a80cd037a 0x25e42a6828d137a 0x14ac56a83711656 0x203c31f8691116e)) (q (w 0x256217847f0c86 0x2543af820d19f5 0x1d4c36e86bd0076 0x59c603816d1836) (w 0x95c0c486fb08e6 0x2bc3b1874f0a42 0x347a01dc1b71622 0x2bc01d8ce112c2))) (q (q (w 0x335438a403b836e 0x2aba04ac7630dee 0xc3422e40af833a 0x62627384e50382) (w 0x28741e0815d08e9 0x1e240fb80ae833b 0x95c66340af84ae 0xa361ea8aa8837b)) (q (w 0x16d4490863f0a42 0x1bbc69f87b70882 0x2bc0db875b0fd6 0xfbe5cb8152861b) (w 0x16d431f8aa90dc9 0xf542808c9b07de 0x148401d89091a46 0xa6c18680af036e))))) (q (q (q (q (w 0x7dc69b82b304fe 0x95c0de80c302ba 0x1ebc679892087df 0x24242808c9b19da) (w 0x2874082819d081e 0x2bc0db830d07de 0x34dc0de815d0186 0xacc115829b04fe)) (q (w 0x2b52082c25703ee 0xec3e687c919d6 0x32bc6718a1d0a42 0x11bc1e283c101da) (w 0xa6c1158105075e 0x7dc69b82b304fe 0x344c0de8257015e 0x2e3c67e403b84ae))) (q (q (w 0x96c25b85390abe 0x96c29c8c18815f 0x24541b38408820b 0x306457189a9074a) (w 0x67606783b682bb 0x279c4da41bd87ae 0x16dc49787aa861b 0x1eb43628ced149e)) (q (w 0x28040c2827f086e 0x87c11587af0dca 0x95c69b817f1806 0x1e8408e846b0f3e) (w 0x11b4381875108d2 0xf1669085b6874b 0x29ea1d2c3a50075 0x117601d83ef8912)))) (q (q (q (w 0x6de0db81f70749 0x340a1d2c92f0bed 0xb0c4c845218056 0x201c2afc0110be6) (w 0x9041128afc8d03 0x113c55d46e7842e 0x1d4e0fc8510889f 0x170a02bc0570d01)) (q (w 0x3a465345c385aa 0x201e0998d468d03 0x264a232c06d08c9 0x2e642a0481f84b2) (w 0x258616889a48a83 0x11424c2cc4913d9 0xb0c1d04197832e 0x6e625081b88743))) (q (q (w 0x26a11ec2750479 0x2e646b4409b8576 0x1146400815484eb 0x12860918043162d) (w 0xed2400c4c7035d 0xf545874993929e 0x279e09b8d64934b 0x32fa4a9c9530df1)) (q (w 0x45437549ed83da 0x2876234803a940b 0x30c45b834d076d 0x1bec1208685146e) (w 0x9fc147821f0ade 0x10dc0db82571806 0x1c540fb850f09de 0x1b5c50e870708ba))))))) (q (q (q (q (q (q (w 0x1c141ee848f02fe 0x61435c871308d6 0x5cc47c803b02e6 0x236a22ec1b70076) (w 0x8fc5318b4d19c6 0x61412b820d0482 0x23e601d846b02e6 0x1fa43668c350fcd)) (q (w 0x24243f586ef0f8a 0x95c2e988da946f 0x287447c8a37034e 0x11ac22e817f030a) (w 0x6de01d81b70a02 0x6da12bc29d167d 0x35d438a41b79622 0x23e60f6820488bb))) (q (q (w 0x2802400cb991001 0x7dc48d803b0456 0x24da01dc1b704ba 0x6de6c2829f09fe) (w 0x238a12ec10f053d 0x205400881c907b2 0xf0c1bc8b0b11c7 0xea44ce8497070a)) (q (w 0x8446178a269237 0x2d4c5134937809e 0xa7c50ec10b023a 0x25443f5842f126e) (w 0x11bc48d87c50fa2 0x11cc027806d08d6 0xa7c027491b8a02 0x29ea49bc5010fa2)))) (q (q (q (w 0x88c50e4a3780da 0x28dc3f5842f126e 0x11ac23787c50fa2 0x246c2808473009e) (w 0xe141e188e2926f 0x2c2c29f8a97191a 0x14fe48d8937092e 0x1bc4471c43104b9)) (q (w 0x13fc29e85790542 0x1d7414a83f09237 0xa7c0db810b023a 0x246c66684ff1b0a) (w 0x13fc29f8d851a6a 0x13c036846b08de 0x31c42f841b788e6 0x33643a8836d096e))) (q (q (w 0x7dc13f828f19c6 0x337c1238acc8a7f 0x104429f85310566 0x7dc5d184c3098e) (w 0x14fe594842f09fa 0x18c33c810b143d 0x79402981e9039a 0x1494291836d096e)) (q (w 0xfc248dc227043a 0x24de085810f1982 0xdb4407897d0a49 0x25f60aa8a1f0b72) (w 0x12dc0d48d490021 0x18c0f381e9038a 0x13c108893712fa 0x6dc3be846f0f42))))) (q (q (q (q (w 0x131c20884c308e6 0x13442fb497d89fa 0x25f46c38750943b 0x131c48d82051992) (w 0x1da4594842f1746 0x11ac3d184fd0a7e 0x11cc027846f0f42 0x287456c491b836e)) (q (w 0xe94155497d850a 0x17d42948996874b 0x104466482ad0b22 0x312c30b84c70a0e) (w 0x7840f182b11616 0xb3413b88d308c6 0x84449b83a504fe 0x246c0f6897d0ea2))) (q (q (w 0x2ca4217853f0ed2 0x1e8c23787a1009e 0x11ac0db877d09fa 0x332434541e388e6) (w 0x233c627843111be 0xeec37287510ed2 0xa8414b829d044a 0xe6c2bc852504fe)) (q (w 0x1e8403681e30a7a 0x13f423587a308de 0x336429841e3836e 0x143c64184df0d8a) (w 0xec0fb873703ce 0x8c412087368777 0xeec3b482a9048e 0x120403180c306aa)))) (q (q (q (w 0x16dc320884b1006 0xa1c0fe84d10bee 0x1c743d2877b0666 0x29ec3d742318862) (w 0x8c63d082310777 0x9fc0e080f504dd 0x474279857b09d6 0xa1462f884a81eb)) (q (w 0x212c217888488c7 0xd5460480f50f5e 0x3d603187a30f42 0x27a229fc84b0f41) (w 0x35cc2b4836d0a52 0x14fc2db88e51192 0x1da40fb850f09de 0x1e8c3d0842f08c6))) (q (q (w 0x3d603180f50776 0xdb43b48b810a49 0x35cc13f828503fa 0x163c31884d104e2) (w 0x474324863f0c82 0x2f3c66f43bb885e 0x15ba231c3cb02ee 0x118c3b48285176e)) (q (w 0x29fc1aa850f09de 0x79c0e083bb0902 0x1da21ddc42f023a 0xeec0f681f712fa) (w 0x1b9407a8a7b0f5e 0x13c03687510462 0x1e8c23787a108e6 0x3d60f1846b036e)))))) (q (q (q (q (q (w 0x1da452f81ed0749 0x10bc13f828f070a 0x1ebc5a982770a4a 0x29ec10889b1126e) (w 0x1df4239804f00da 0x11ac0db87a30f42 0x78c07a81c708de 0x1b24064873a80db)) (q (w 0x1b54495874881eb 0x1d820dbc7d90fee 0xe20f1c6bd04aa 0x1d42118c1090302) (w 0xe9638187a1023a 0xeee6318d0902a9 0x118e003800b00f1 0x1c4a268cbe70f99))) (q (q (w 0x2364397453f92a6 0x23661268ad68d17 0x237e28784df0359 0x246e29c853d0fed) (w 0x1d8a495c10b151d 0x23f647e86dd0516 0x209a49bcce50f41 0x22341384827850a)) (q (w 0x254e1b882010832 0x10a421789510ef1 0x14740fe88c092a3 0x25f628984930936) (w 0x96440f883d0021 0x27a661c87f4932f 0x28761d187f91685 0x27604e803b0041)))) (q (q (q (w 0x160a51bc9710ac1 0xaa40da856f03b6 0x73c0cb45838556 0x126136826b0092) (w 0x65e35c82550e25 0x2f8a0c6c2010319 0xa1437d4a4f86e2 0x18cc5234a558dfa)) (q (w 0x1d0c4a187ee8c67 0xa0c37849438ee6 0xdc41a787aa948f 0x43c20a8417160e) (w 0x1bc2547c6310b6a 0x31ec36e4ad589fe 0x2c466308755021e 0x1afa528ca5102a5))) (q (q (w 0x1b925a1c6c31826 0x2340084b4995aa 0x298c0fe82071436 0x20d41558b5d039e) (w 0x1f2c37a82831342 0x2fbc0f187e10f32 0x17d42db85eb0b7a 0x2c4404e898f0b6a)) (q (w 0x954128824b048e 0x219c3ef82069703 0x8fc07c8b4d011a 0x73c53181fd1436) (w 0x268441a82ab16ba 0x16dc2f585bd0506 0x2744c785b50bea 0xe561ca88ce90cf))))) (q (q (q (q (w 0x286e244874f0ebe 0x219c37183950de5 0x92c58884891436 0x11ac2348b8104a2) (w 0x1d121cac24708da 0xef44f94867999e 0x1f2414188cf106a 0x219c50d83950dd2)) (q (w 0x16f4123824b1702 0x2c44235809d131e 0x1d821cac46d08d2 0x14a44bb86f50d06) (w 0x9fc47f8579054a 0x203c24483950552 0x263c2da85f50b72 0x11a4588846b013a))) (q (q (w 0x158c3d642a588da 0x10641dc83cb069a 0xe561b88b2b188e 0x1f1415588f90e75) (w 0x140414182470496 0x1e8437487550262 0x239406582a5072a 0x17d42dc88b10b6e)) (q (w 0x11ac04e898f0b6a 0x4c623684691622 0x4c4152ca7b0c21 0x29ec36741318912) (w 0x4c41dec6c509fe 0x313c39b41318912 0x1eac53d867b09fa 0x12241cd84690f42)))) (q (q (q (w 0x19ec627874290cf 0x13cc3e387ed09fa 0xe6c113886709fe 0x14a4235809d08d2) (w 0x219e244857b0af2 0x13fc53d8a470c21 0x1b94141876891ff 0x2c4443388ff1437)) (q (w 0x219e236848908d2 0x1d4427f84f30eb9 0x219e244857b10ce 0x34c02284db1381) (w 0x9bc20c832701b2 0x18c4547871b0776 0x1b9438e85b50bd2 0x1163d087ab06e2))) (q (q (w 0x2b8a26dca7b09f9 0x81466488ff8806 0x136c155824703da 0x1b9402285f50d06) (w 0x2c44235809d0912 0x17b2022c46d08d2 0x36c4ae82010242 0xcfc0748ba89383)) (q (w 0xdc44e08743034e 0x29ec24e8d850c0e 0x13fc13f809d09b6 0x2c442358489008a) (w 0x9fc098846d08d2 0x29ec3ae404590ce 0x1224022875109fe 0x79a022c489054a))))))))) (q (q (q (q (q (q (q (q (w 0xd3c39b42a580c6 0x18dc1dd89e30832 0x9345b143bb8b7a 0xeec2fe82a918fa) (w 0x313c6c284110c22 0x8941fd836d0742 0xea4292849904fe 0xe6c29e8a9d0af2)) (q (w 0x27424484f309f2 0x11b42348b1108d6 0x12244ad80450262 0x4c653d88fa808b) (w 0x1141d0c48908da 0xeee1ee8466808b 0xfee24482570089 0x31944ab824f0f59))) (q (q (w 0x1d443d587370d8a 0xec235809d0dca 0x13e61fd83a1008a 0x17ac62b8a0d12b9) (w 0x219e2dc88830b6e 0x13e24abc1850089 0x1f924e0c95709fe 0x22c409083b905be)) (q (w 0x2be410083710b72 0x270436787ed0f8e 0x27423483a11622 0x11b4022803b0866) (w 0x12744ab84f908d6 0x18cc044412187f6 0x48435d873b0db6 0x11401d846b013a)))) (q (q (q (w 0x11b423483a11622 0x15ea044c95707f6 0x1224044829d09e6 0xf2c59a4089808a) (w 0x1d7c6238b2b0ec2 0x22c404486bd0eaa 0x274244871b0b72 0x10cc23483fb0742)) (q (w 0x11ac23680450076 0xe546c2404592ae 0x11ac04e84690c0e 0x16e445885b711ca) (w 0x29ec6c2408987de 0x11a42448089023a 0x29a40be86a68113 0x11b423483a5023a))) (q (q (w 0x2260448153008a 0xee2090c8030d91 0x23944588419069a 0xdc409085b70b72) (w 0x1b1436486d1023a 0x11ac04e84690112 0x22406583bc8113 0x4c4235809d0912)) (q (w 0x122458f846d0912 0x2f240224089808a 0x1b24125876c8243 0x13cc58c85408263) (w 0x289c27f875d06c6 0xd8e04487510e9e 0x253c59581210ebd 0xd8c43b876103c6))))) (q (q (q (q (w 0x1d5404e84890e96 0x11ac0448c7f08d2 0x5e4022817f08da 0x7842884045808a) (w 0xd9c16b8aa30992 0x15e413b80898a8e 0x13cc24e839b052e 0x136c55d877d008a)) (q (w 0x486244895b0912 0x9dc24e87910111 0xe6c14b8a7b0af2 0x1142448abb09b6) (w 0x1b22044c12109fe 0x1ec43b687cb104a 0x11614b80448243 0x31543788a250e85))) (q (q (w 0x2c1c58b86da86c7 0x2240228b3e86cf 0xf7435c40458912 0x97c65140898e26) (w 0xe861138b30872b 0x22c41db83470905 0xef62da863f0b72 0x1434287850909cd)) (q (w 0x43419f8d6087df 0x1d8401d87770506 0x4340a980c30dea 0xa7a1fdc6f50ec2) (w 0x1eb43eb87cb0862 0x278c04e846b08de 0x1d8408683fb0e8e 0xb0427643fb8dea)))) (q (q (q (w 0x304c244c1c7058a 0x14260fb89a889f3 0x22dc4508b150769 0x2f7c1a089a88a83) (w 0x1dbc47887568683 0xe622a3c6eb0e12 0x7242e7463385ea 0x1ec651882028e37)) (q (w 0x1fb62798a811ad5 0x2182412c52b16f9 0x303c0f4494f9066 0x270608e841892af) (w 0x28c6214842f1855 0x1ee4387898f0d9d 0x1fac14586ee8f73 0x1f7c61987b4948f))) (q (q (w 0x1ed6252849f0f86 0x304a540c3d50765 0x2c943e84a8f8bfe 0x1c4a54ec7b70fd2) (w 0x1fcc3e586d30272 0x1fec40141398f7a 0x2c561238abb95ae 0x1b5438a8b79131d)) (q (w 0x2a405286e69663 0x264610b89910a92 0x1b6a59ac0ed16ed 0x17fc2b34b3f9902) (w 0x2e2a2b3c62b116e 0x21fc56b4b5d81d2 0x2d8e43e8a7e90ff 0x1f425c0c0c91005)))))) (q (q (q (q (q (w 0x95445c4b8f99f2 0x2f261068548976f 0x5ac3ab8ba70d39 0xa3c298416f82de) (w 0x6a457a812a974f 0x42c0aa806303d2 0x33d469a4127824e 0x23ec09385b50c7e)) (q (w 0xe4c5078853099a 0x49e2b28291174e 0x181a148c3e71599 0x190c4078411170a) (w 0x62a566c56519ea 0xfc2093cba7024e 0x236c1238acd02b6 0x130c0938d35051e))) (q (q (w 0x49e5d385651746 0x49c147826311b5 0x16e45c387d4824f 0x243446a8af90436) (w 0x1c2439e86cb0fae 0x251427f8cde8437 0x104414886cf0d6e 0x7940d0831091ab)) (q (w 0x1b2c486821b0192 0x121c46a87090e7a 0xec13184cd044e 0x6040b8817b0986) (w 0x2e8c1578247024e 0x236a093c565081e 0x1f5a093c127051e 0x86e39e86cb1046)))) (q (q (q (w 0xdd2157c4c709f9 0xdd60ab815300ce 0x13362148a7b0c59 0x235603b80750c95) (w 0x32457c824f1175 0x24360978a0e9177 0x6f411c82d91489 0x2624a2c0cf049e)) (q (w 0x32f43a240998546 0x7a45848b72941f 0x49e0fb8126948b 0x2b3601780291075) (w 0x1e543258b67190d 0x93c11c4af5959a 0x6e42fa8d4e95f3 0x8e445488231142))) (q (q (w 0x1ca40d081a70e8a 0xce2454c2550fce 0x13d41a08a1703c2 0x2dce1328c8a8673) (w 0x8e43fa8b630bc9 0x2fb44ba80cf1632 0xce459d8b730da2 0x1e5426381a70e8a)) (q (w 0x2c660d087750faa 0x30c0678c210e89 0x2ebc4d8855a96c7 0x2b043ea49b1838e) (w 0xd2c03486b10306 0x335464186d10f56 0x1d142f785bd10fa 0x7a40e081a704de))))) (q (q (q (q (w 0x354c086828703ce 0x1c44379875f0fea 0x1eac50c89729583 0xa1c15585f50b6a) (w 0x1dd24b9c1ed021a 0x1fd4560897303ee 0x25ce3af86f30e22 0x70c27885d50cb1)) (q (w 0xfc02e84d50387 0x1760a2856f03a6 0x27a422084690fa9 0x196226ac6f30fea) (w 0xcdc02f84f10b2e 0x15bc02e81d3007e 0x1eac27f84d5028a 0x17ac13788c90b5e))) (q (q (w 0x1fd4143810d0b6e 0x1bcc388806319aa 0x17201fc75f12e6 0xaac2fb85af1192) (w 0x17e0e081e703da 0x5c43f98b650ee9 0x74e1aa8d05142e 0x1dd42a981f71421)) (q (w 0xcde1278b6507ce 0x30644f781f9020d 0x203c19b87f317be 0x13bc0e984810c86) (w 0x11042b6856f0a52 0x1fca083c6f30faa 0x34141f381f91352 0x21f42408aa906aa)))) (q (q (q (w 0x69c3a281070d1a 0x1eac52285010fce 0x1b4437987d50882 0x276c126809883a7) (w 0x70457b87f30bd2 0x18fc43e81e70fce 0x7b40f781f10a02 0x1ac468288950902)) (q (w 0x74c0b6816b0eea 0xa1c3ef87d50882 0xfa04cc7ab0de6 0xf740ce41d388da) (w 0x1b4219bc351033b 0xec0b68745020e 0x9341038048820f 0x17440f787df04a6))) (q (q (w 0x41c3ba88950552 0x1f9c2ff858f1192 0x120428086490c82 0x23543588d05011a) (w 0x1f5404c844100e6 0x1eac30384cf03a6 0x1d7c3798287007e 0x2660bf803f8fea)) (q (w 0x249a083c56504ce 0x7bc00d8065018a 0x1b44358815502a6 0x5a40bc817d0e22) (w 0x1f7c3c98729007e 0x17d415481b504ce 0x9bc2f785e90b7a 0x41c3ba8b6b050a))))))) (q (q (q (q (q (q (w 0x180c3f9401b8aca 0x3162c08832807f 0x91c59d8c4f0e89 0x2a4c5ec850e820f) (w 0xf9e12f824083a7 0x47437982950ebd 0x1d7c30383b1021e 0x2d4a26ac10b023a)) (q (w 0xd2c54144f1843e 0xef415481570bfa 0x1fcc06d83d5049a 0x81440087750e8a) (w 0x1f9c11282a10536 0x434379827f0a02 0x181c08584f10ebe 0x11a43ea846f0f76))) (q (q (w 0x13c626a87c90f56 0xacc1028a0f0ee9 0x190c4078553048e 0x130c3f983d50906) (w 0x143c2868bdf06aa 0xf642268c2c8b2f 0x261428845d18992 0x137c5e8864b0ba2)) (q (w 0x11bc3ca81c90642 0x2cec15987748643 0x16e44418239048e 0x69c3a280db162e) (w 0xc840f282a50342 0x434379859709ea 0x1f9c27889870ebe 0x181c3ea87bb0a02)))) (q (q (q (w 0x1f24234846f0f56 0xc86085879509aa 0x1d14278c25916ed 0x30c06580db0da2) (w 0x9ec24e86548b2f 0x165c53445d18762 0x175623787ab0f76 0x6ec19a81dd18b9)) (q (w 0xb6c43589050902 0x18fc04180810906 0x1a41ad85970b36 0x1f543dd85bb0b6a) (w 0x11a423785d50f56 0x1ac43ba84d50f92 0x1e4c39481f903ee 0x6ee19081ed0fbe))) (q (q (w 0x354a0eec2950761 0x99457141bb8376 0x2fb41ea87f30643 0x20c219ac4770796) (w 0xcd445a84d5868e 0x1eac6a981bb0b2e 0x10bc53d87f48b77 0x11bc3e4829f0852)) (q (w 0x16ee0dd85bb0f76 0x1d7a2eac7ab0c0e 0x6e0e081c70036 0x1dd4159828f0131) (w 0xc440fe8247020e 0x69c27a87450476 0x6c0f283ef0342 0x6ec0a985b91106))))) (q (q (q (q (w 0x165c30380450fea 0x17543ea846b0f76 0x306401f401b9aa6 0x214c5fd8af518a2) (w 0xa2c14286f30ebe 0x2414435824704fe 0x1eac3dd80690b2e 0x354c022846b0fea)) (q (w 0x1ac40fb877503da 0x1f5200dc01b03f2 0x181c3d5801b0b76 0x1eec19a883e8037) (w 0x11b43ea87ab08e6 0x1dd201fc01b0e22 0x236c3af81ed16ae 0x99413e89b1035e))) (q (q (w 0x131c30387c90f2a 0xd6c23885010fce 0x1c443d5846d0faa 0x99456785650036) (w 0x1eac28087e7098e 0x59c59d87748133 0xce43a286f30472 0x12fc47984430342)) (q (w 0x2d8c4d682d9069a 0x26c43af80990da2 0x179c3dd87c9098e 0x120c31f86310c92) (w 0xfc30385010fce 0x1f543d5835b08e2 0x6c388847308da 0x28e410e88c08133)))) (q (q (q (w 0x69c432897f171a 0x1eec3ca89450e8a 0x1c4423687d508e6 0xec3ba41078036) (w 0x154c12782550e8a 0x2dda083c1070986 0xa143fa41bb81ce 0x13e413f875f0e16)) (q (w 0x6c66943358552 0x207429483348887 0x120c32485ff0c0e 0x6c388846d0faa) (w 0x9340dd8744866b 0x110c3ba8335048e 0x2643f981070da2 0x1f9c2f388b7101e))) (q (q (w 0x1404324863f0c86 0xd6c01f84830c0e 0x1c4423687d50f56 0x6c5f0403f8036) (w 0x22a204cc03f0d62 0x1d143f980cf05b6 0x14043f381a71632 0x2c2404c87750c0e)) (q (w 0x11c43e487ab0da2 0x11b43ea84730f76 0x1c4401f86b100e6 0xfc358816b0036) (w 0x14b200dc01b0e22 0x26613f803f818a 0x21f421c88430905 0x2b6414285fd08ae)))))) (q (q (q (q (q (w 0x13419481c2818b 0x18c4413841703aa 0x23ca026cad90bea 0x313a083c48705d6) (w 0x71c10481c3975e 0x23cc1e38a6283ab 0x2304275850704b2 0x15462781a703ca)) (q (w 0x23d45d0889911ea 0x4740a842db8076 0x1e20a8c76d1962 0xb6c00580ef010e) (w 0x23040d388f503ca 0x1dbc4108a4c810f 0x1ddc213842908d2 0x313c5d4825b09c6))) (q (q (w 0x69c158876b0186 0x1bf444c80a1014a 0x21c3b381c906d6 0x1dda050c03b1182) (w 0xec3b583dd04b6 0x3bc474815081df 0x313c0ea874b0142 0x2940d382b10186)) (q (w 0x1afc3b3836b0dfa 0x21c0e4889901c2 0x3be031803b1182 0x1bf43b68d011961) (w 0x5463b586bf07ba 0x1da403481f90d3d 0x1ddc4ce81510142 0x3bc0f4825b044e)))) (q (q (q (w 0xdac05280e10dfa 0x21c0e482b11132 0x7543a581a70ece 0x313c46080c30076) (w 0xedc1a88156810f 0x19fc33a85bf116e 0x1da43bb83dd0aa6 0x1afc3b584c304b6)) (q (w 0x3a44ee84bf0dfa 0x91c043803101e6 0xec4608c4f0186 0xd1c6064087834e) (w 0x14ac234885f0a9a 0x1c2c34f877900d2 0x32c0a6803b03f2 0x124c5f8876d0986))) (q (q (w 0xc43b484bf0982 0x2b0c44c821f17a6 0x21c0fe81a70446 0xec3b580cb0036) (w 0x29610580868143 0x2945618a630141 0x28607d81a7029a 0x1bf44bf821d1719)) (q (w 0x21c0d387670142 0x27843bb40a18076 0x28601d81a70142 0xf2c1ee89670eed) (w 0xec3b581a70142 0x1464499866a8143 0x1ddc3bc84930a56 0x1c2c3b48ba90d3e))))) (q (q (q (q (w 0x39c37e81f913c2 0x88c561821f0186 0x6c04381fd034e 0xec05086bf16ba) (w 0x29610e82048143 0x21a050c0870142 0x141c27440ef841a 0x2c2c105801100aa)) (q (w 0x21c01d876710ca 0x14ac634405591ea 0x1c2c3bb877902ae 0x2b0c37e80c313c2) (w 0x82c111821f174a 0x21c0fe81a70ece 0x18c01d80ef0036 0x15647a80550926))) (q (q (w 0x72410580f71585 0x21c0d3803b00aa 0x21c07780a1014a 0x21e01d861100ab) (w 0x1b7a050c20d189d 0x12840a940a5822a 0x3ce0fb8ba281df 0x124207bcd510d99)) (q (w 0x2b820a8c49706e6 0x308a10fc5050c2e 0x281a10fc21f1862 0x6a16dc3cb12ea) (w 0x10b446643299756 0xe0c00d43358856 0x1a6c03487368707 0x124638f86b28887)))) (q (q (q (w 0xe840ad841d08e9 0x7dc15980450cf2 0x91c64042938526 0x1b241ee87ca8943) (w 0x138e1db83b906e2 0x13a636580cf1849 0x54a275c5270035 0x246c00d450590ce)) (q (w 0x165e624878c8a4f 0x4746658c6702b1 0x76c2e0415981b6 0xa5c3fb84370ade) (w 0x17d42cc82ab036a 0x9fc2db85b51192 0x314c4c381550f96 0x1ddc61e81f900c6))) (q (q (w 0x1ec3cc872b0fc2 0x42c38986f5038e 0x16ee14789868b33 0x7d63cc859903ea) (w 0xa2c3eb81790de9 0x17d41e582ab1366 0x55436985b50212 0x1c2c3bb87f7183e)) (q (w 0x88c5d782210726 0x71c3d682090e8e 0x1e644c381ed03fa 0x9c3598713159a) (w 0x29c32e807700e2 0x144085806304e6 0x11443bb402793aa 0x9ce03b8d4a814f)))))))) (q (q (q (q (q (q (w 0x1e64038895903e9 0x29a038c9d504e6 0x118c52f81ed03ee 0x42c3cc806300e2) (w 0x71c013827704fe 0x9e4ea82730e26 0x2c8400d40718822 0x7d6036801a814f)) (q (w 0x16630880591aad 0x1cc442084ef0789 0x125c02a874b15c2 0x1b43b58d5700b2) (w 0x1de4234876d086e 0x9ce37e8611008a 0x1dac1ea81110eed 0x2c5a1e2c49700da))) (q (q (w 0x18fc2df88b715da 0x356a228c0db0c92 0x114423f842914f6 0xf146ab44638ed2) (w 0x1dbc3b5873108c6 0x1546ab43c580da 0x9cc02ac611078a 0x1bf2139c6df0dfa)) (q (w 0xf640c4405580aa 0x355c3a5849713a2 0x1db43b3806d00b2 0x1844022877908d2) (w 0x9cc16882d500aa 0x2c2435740558dbe 0xd8c50c8063034e 0x166378810f160e)))) (q (q (q (w 0xaac0ec81b50945 0x17d40a2856f1346 0x16dc2da85af1192 0x2404465810f00b2) (w 0x62627f87270de2 0x76647288c914d5 0x1cdc139c0c316ed 0x268c5128153048e)) (q (w 0x43c0ec85f70b6e 0xb3437287a9086e 0x2ca46c28c970312 0x154036832309fa) (w 0x33221b1c04508d2 0x268c0a9824704e6 0x43c0ec85f70b6e 0xb3437287a9086e))) (q (q (w 0x77a0eccb2909fa 0x1bc402c82c70b6a 0x6243ee87270f1e 0x14dc20881d909fe) (w 0x325c6468a2b05ae 0xd8c27e8b291b0a 0x114234805500da 0x13bc4884059809e)) (q (w 0x1a14155856f03da 0x1d420c4c28b0bea 0x1034096805f04de 0xaec1a780470e3a) (w 0x105c03180d901a6 0x18c4583815314f2 0xa2c0c485b50bd2 0x1b44848437021e))))) (q (q (q (q (w 0x4b62348d4c80bf 0x1f120c4c1c71301 0x11a402a805f025a 0x265a02fcd5d009e) (w 0x21240a9412d8392 0x24bc2fb85b71346 0x31b41458437041a 0x13c23480551aba)) (q (w 0x77e2018cba83b3 0x1d040878c890d9a 0x140437787c5148e 0x11a4022805500be) (w 0x9ce0228d29009e 0x43c64481df0d89 0x1e84372873700be 0x15413982cd0f5e))) (q (q (w 0x17e0278469008a 0x11a408581891621 0x62602f804f00b2 0x17c02281d91a51) (w 0x141c570405f8312 0x27e45d6838905aa 0x1b40038bd10352 0x141c0f34007892e)) (q (w 0xb540e4894115c2 0x88c10986890022 0x1a220c4c06d092e 0x6244e882d30446) (w 0x33120ecc06d092e 0x21b40f08bb90ae2 0x76451485490016 0x1b464680070b9a)))) (q (q (q (w 0x16402f849708d2 0x1d4451a86e480bf 0x1c0c3d786c50e6e 0x299c2d5897680db) (w 0x85c406862b0cfe 0x21c6ab41d98036 0x6d4100804883bf 0xd441a589ac84e7)) (q (w 0xf5c163c3bd02ae 0x1e344cb43638196 0x242455783630d9a 0x234454e43c58a02) (w 0x16d41de863f0796 0x126c30d80c302ae 0x349c0a684751942 0x24241b186cd04b2))) (q (q (w 0x72403786ad06b6 0x14041e284ff0fca 0x2214534406f955e 0x24dc58743c586b6) (w 0x237413843d9811e 0x23c6798b0e88c7 0x15c655b87128a6f 0x6a106c20d0035)) (q (w 0x84c00d42118422 0x14e629c801a8427 0x6a29ec53d0035 0x149400d45238a46) (w 0x125e24b801a8a4b 0x12722ccc84f0035 0x14d400d449d8a26 0xde61bc801a8a6b)))))) (q (q (q (q (q (w 0x6a1bec37d0035 0xe1c00d43818702 0xe161c2801a870f 0x126a10bc2170035) (w 0x27e400d449b8a26 0x16be492801a8b57 0x6a2e0c9f30035 0x205400d45d5952e)) (q (w 0x181e524801a8c07 0x6a325ca290035 0x2a6400d41b18362 0x1966344801a8cab) (w 0x6a344cae50035 0x252c00d46af905e 0x1b46473801a8d63 0x6a379cb9f0035))) (q (q (w 0x310400d471193a2 0x1c9e55e801a8e3f 0x6a394cc8d0035 0x2c0400d4745991e) (w 0x1d9e4f8801a8ebf 0x6a3b5c8cf0035 0x24bc00d45498a92 0x1e4e5ac801a8eeb)) (q (w 0x6a027c04f0035 0x265400d47959932 0x1eee66c801a8f57 0x6a3e4c99d0035) (w 0x290c00d40fd81fa 0xfc61f8801a8fab 0x23a3eecd830035 0x260400d408f8a26)))) (q (q (q (w 0x117e22f801a8fbf 0x6a1d4c3a90035 0xa9c00d47e7979e 0xd0e1a1801a854f) (w 0x6a20fc41f0035 0x338c00d47f395fa 0x416082801a8feb 0x6a057c0af0035)) (q (w 0x157c00d446588ca 0x1b9e373801a8abf 0x6a02bc0570035 0x95c00d45218a42) (w 0x203658f801a84af 0x6a088c1110035 0x144c3da48159792 0x4e628981388f6b))) (q (q (w 0x6a410c9cb0035 0x301400d482f9322 0x174628985d09067 0x6a050c0a10035) (w 0x54400d45cd8b9a 0x13a628984e882a3 0x6a41fcb410035 0x186c00d48499976)) (q (w 0x15602a801a8c37 0x6a02cc0590035 0x62400d4007800e 0x17e02f801a8313) (w 0xf6200dccb90035 0x144c29b43d98a26 0x14de5a8869e8a27 0x2002427c22717d5))))) (q (q (q (q (w 0x2ca2429cc6503ee 0x1f62432cd85024e 0x13fc485486d99ce 0x93456d465f8cbe) (w 0x3324047854e910b 0x2fbc2c548958ed2 0x25d22c5c6bf0eee 0x19b433948999496)) (q (w 0x1403a89828cdb 0x22a624e8ba88ce7 0x23d40d388cf8392 0x2d3a03ac075000a) (w 0x9fc17648d18392 0x163c333826f0a2e 0x45452086390c6a 0x126c26c845b0db6))) (q (q (w 0x11439e87ed0926 0x71c2798a7b0e5e 0xbb620781c10e6a 0x120226cc80f12f1) (w 0x1bd42188aef01fe 0x1f8439587d70eee 0x231c59640ff8ec2 0x10c41ea8a4d118f)) (q (w 0x1f5c52086f491ab 0x22fe45f898e91bb 0x3132473c2930e91 0x22643a348e983f2) (w 0x5e439886bb0776 0x123c253814f02fe 0x2266235802116c2 0x212c08589d50e5d)))) (q (q (q (w 0x1cec44c85b51432 0x5f434d844308d2 0x1be439b84ff0e86 0x10c45a4416982d2) (w 0x154c208417d9b0a 0x23743e548998cfe 0x1a0c14180b091bb 0x1bc43b9875d022a)) (q (w 0x1ffc63747c78f8e 0x296052876c91e7 0x120448dca050f81 0x17f42f4887d12ba) (w 0x28242a749258bea 0x31f43d68769124f 0x249e1268926925f 0x19bc18c84d707c1))) (q (w 0x2d42cf85a30c26 0x24c1b7824d0496 0x105c341832b0082 0x17d40a281431696) (w 0x17a42d886370cce 0xa0c13685ef0bda 0x20c201022a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163425616602532670644250820614),(3,1058472920655913074),(13,136904970133618),(16,14362787926),(17,156547503123621811077211596800599509188642),(19,1117021912754675832),(22,127008760782983),(26,9740205157030922625030),(27,1188999232510689289),(29,1581239),(31,139103993036976),(32,2515303544870494279907081137348637),(34,2072801),(36,777458384895057663468281143336),(38,2535563671553438754935985775403034),(39,10604134430),(41,11812520075),(42,864778000343646272),(43,6936818045460558168178),(44,8634089641975949262962),(46,7708018837112275191202441546907665),(47,1013415479879106674),(54,623978001565770236149292228686),(55,8486511197882950475807),(56,136351992373368),(58,8523359632990055522419),(66,65288783350142316842197135),(67,15503646784),(68,9150296712869919252510),(71,1135043453391888462),(72,86448526675474818955157523),(74,86447494099215538185011214),(75,846853145309220565352855535686),(76,139103992938557),(77,2028471242300489109506482273075206),(78,14362820694),(80,127005942538354),(81,7896012694752607789190),(82,8043645193032022056987),(83,842266599142613106),(85,116010826260627),(87,616563963406005833577532809330),(88,11843327642267988451354),(89,139104932315166),(98,64470093344386203849763575853694189585),(117,968380582781444234),(119,3189129079498663883898924197566310465832894470),(121,138554170474689),(122,8043600154838469697559),(123,15436283928),(126,1017933924591100018),(127,5030592236878516348427212140724304),(130,136904701304946),(131,70126220897290829648232593),(136,136904970092658),(143,122407096840672632358789126),(144,931005870987166365753912754266),(145,1825580289944514897476308764278790),(147,8634085138928023609435),(148,986394981559394438),(149,842259452384034894),(150,1058452577342283929),(152,8043645190834743615543),(156,6937198168602709920719459677266008),(163,121508585685149),(164,106394770402113081545195617),(167,14564114486),(168,71032915284529147595473010),(172,284755831075917288663582760974),(174,75264155630649705172959384),(180,123707273224246),(183,106392335031039246893441082),(190,1053962170041901149),(196,581902246916498934789236113522),(198,37783396492986988307603485),(203,9150296712868308394014),(205,203417369329699),(206,12618117929805699014681),(207,1819509227992186914),(209,1751956332824813574),(214,126456052449450),(215,9298280537013198717104),(216,1139540462795399282),(217,139103993299061),(219,931007081019835655304376189044),(220,3874275662226704924706),(221,1040432681274564761),(222,12618009843414642122777),(225,1040434330542162090),(229,1058448728715944075),(232,2332739577330310856690096788619295),(233,1139540461117472944),(234,129208119943351),(235,29233222134314316329596799643072931737703702249482),(236,3793263718511453111298992850067481),(238,129205166907546),(239,12886401088),(241,9150422813657874776121),(250,1761394),(255,309521584070553912365539541018),(257,123314123386405015691821122),(258,127005942538416),(259,34458075451054093767082002),(262,12282388594),(264,12550824050),(265,12013690994),(266,842273747041968275),(267,102816619585650),(268,15503646870),(269,614085966046746482738434072614),(271,39050758152606889673850313825198629006),(280,534850550383536969121187135622),(281,824242854582894678),(286,7158178974346952007831),(292,1441187618577784849),(297,1441218405574451217),(299,139102986444914),(302,3579082731498452017181),(313,6368961373795883989433495803322417),(314,1121523315976642774),(318,16712007869),(326,12987070844371909402653),(328,37783396443450693088903193),(329,139102583791803),(335,3579082731498452017178),(338,11812552719),(339,124259176767602),(343,16712024297),(344,7932973750640077750410),(355,3579064714900919279638),(356,14794739153262386675778),(358,1134992873239355453),(365,1044958269053542487),(369,12027736546106405347334),(371,869281599769002000),(373,117661167575174),(374,5132031516554771072587459449208886),(379,1139539913039519931),(380,11437274089915626496022),(382,7416487435122425118868),(384,11584848044703789326362),(385,16711819465),(386,123159598211216),(387,96766688043142),(388,1121530462198112440),(389,16980476089),(390,4611951758295274070038),(392,2066283055127776673814),(399,119860459298954),(400,136904701575321),(404,1058472919313989746),(407,117570471175457090184601610),(408,121510599082160),(409,2535548817783202240660741470543901),(410,117269494288334069109948482),(411,103367622080973234130591759),(412,1121525515335344295),(413,129207449002171),(414,129207784546474),(415,69822218266651494795665434),(416,136904701485232),(417,6899911046515599270002),(427,1585320401255915597),(432,14462612188244159823888),(433,436896997912600601),(434,116562259886225),(435,86444911419900391755866126),(437,873798943695364234),(441,129207784661197),(442,963203791195364248658964037649),(443,12470512453668838203410),(444,118211795902578),(446,120410819158130),(448,117112149532786),(449,1017933926738837618),(450,118211661160562),(451,120410684416114),(452,981902380739747986),(454,14020088509750865256508),(457,1581235),(458,1121523313090437255),(459,15503794321),(460,16617236399593237087901235419493253126),(461,16980345011),(464,16980345017),(466,981886983951990811),(468,16376160370),(472,129205234262170),(477,15201053931985456078873),(478,10588867995857488306198),(482,3579082724898160951313),(487,122408203798455938494070850),(492,5111781304270628294481474390442040),(498,503638508511097502809358322311511610294306),(499,1121496924475826326),(500,2434136767347830231678982132613144),(501,1121515618656944322),(502,977399330331181209),(503,1062978720179290282),(504,103366643630194),(506,127005875372202),(508,9187537022178238865602),(509,10552654605134502756383),(511,139104932921564),(512,3579078226249758515226),(517,1117015867454570648),(518,193138594659002634868287946758),(520,16644915320),(527,9003006521148272238706),(537,963870386419859479),(543,123314123386407213708361757),(545,819734300642762767),(546,1067480120447869094),(550,995415927595483293),(551,16980336845),(552,13023797680640209903647),(554,455617246170867498827846647839),(555,3579082729848245289008),(556,1441218405574606903),(557,1139532215182966941),(558,9297870661063897899023),(559,9187496482084272898162),(561,1400651923061030938),(562,134155587002482),(563,15201053931985523187737),(573,12987070831177367224400),(578,6124958612342497042458),(579,127005405356167),(580,15772180667),(581,12765664862997775466522),(584,1116971880478400527),(586,194620672491619),(587,129208120270962),(588,15705358563),(589,15436898419),(590,15705333875),(592,11437814539463432650783),(593,4021867631413578498082),(596,4612208486566060318776),(600,139104932823197),(610,113652309244507546731610184),(614,9150643526327190954077),(616,9298212975317508284491),(618,29319698108435135673352214),(620,127244054745456930695086105),(621,16980426972),(622,34759975017706603835285526),(625,846825948315481241548315213846),(628,56829040619362911808916063675453464631),(629,124258908258418),(632,127005875183766),(636,1441281085924712504),(638,1917158),(641,213862125977678),(642,477898052143236709364611104790),(644,136904701509825),(649,5111781285532278090454722182496312),(655,34760196392146288641253398),(656,842273745229897842),(657,134155586650226),(658,134154512908402),(659,134698496884850),(662,139103993200816),(663,1675405039932162132),(664,12953551001),(665,1292580927314640918),(666,139104933027954),(667,9150449851753615007760),(668,16712114290),(669,64684246675837116960096270),(670,16980549746),(671,9150449851754554531870),(672,1022573837773095336522956595222),(675,554655172902092315284621099022),(676,8338910223695174844530),(682,238056146214968),(683,2398342468351354445850),(687,6899906522572792053874),(689,139104932790350),(691,103670001262959567227592760),(696,9150296712870456139806),(697,9187460452737296728210),(698,16980467897),(702,14351864145614343323654),(703,13651153631026661179442),(704,139103993143472),(705,7870515857365382719099762832277538),(706,14942159955973048975366),(707,15089733908562725388294),(708,1842027226129039394),(709,41209962542632411273967178429881647164),(710,203965917266000),(711,3547451),(712,8707800018041640067128),(714,3285257),(715,15570853990),(716,7158178972145177116786),(717,3481873),(718,3547409),(723,3514649),(724,3547417),(725,15168323698),(726,139104597401693),(727,842273746773524594),(729,3547421),(730,3383583),(733,1058452578013503664),(734,3514655),(735,3547423),(736,136903292018802),(737,129208187363533),(738,14499591248083033849922),(739,4612122915974116999197),(740,222108463185998),(741,103366643728523),(742,8671010163816297185394),(743,129207314784426),(744,70126220780190092108185715),(745,12685074598),(746,129208120131698),(747,12618009843415447429145),(749,11437526296992653131814),(750,1666430276136091730),(751,2892087),(753,2066283061724846407694),(755,3547447),(756,3383611),(757,3416379),(760,27808651527886044909617183),(761,124804368777350),(767,3547457),(768,1121530462130888874),(769,1058473471284658290),(770,14647165200672710262850),(771,828762947421626482),(772,14942313105852063088706),(773,80273610948643),(774,15052993570294320398402),(776,15705047104),(778,819718359335002163),(779,1049465722005758094),(780,2744607),(781,100615582826610),(782,3187027),(785,188570606698544),(787,34760196396652087829258262),(788,3514711),(790,9298276025712023183453),(791,80273610948675),(792,3383643),(793,136128400686889749762659555718424179056646),(795,3514715),(798,711649014735487006),(802,1589839395187032124),(803,1035908187906162790),(805,124259109585010),(808,981904030141407378),(810,1062978720179503218),(811,1292565532004139034),(812,9003029041347177382002),(813,702641815480746012),(814,1116972981198831736),(815,128652659474566),(816,1292661194280861752),(817,9150639008432972570679),(818,3416435),(819,3449203),(822,37782326473739374294351901),(824,106394770402078996147478615),(825,1058472368484376715),(827,1058472368820109488),(828,12550873242),(829,287236849089221411937397956634),(832,824242854582894622),(833,1441187618846343197),(835,4612208489316584456252),(836,136903694671986),(837,9150449853955188408377),(840,3383667),(850,13651113095329869389874),(855,124259378307186),(856,136904365793394),(872,559615093345517799776568885302),(883,842273745968218226),(889,124257230536818),(901,139104597401788),(904,8671014676764995158130),(909,129207314784395),(911,842274297670066290),(915,842274297670320242),(916,1597554),(924,117277610869221904951296017),(930,1098993770350174322),(937,15570960529),(943,136903292051570),(947,76473745632143924662911090),(949,1139547609419415666),(954,1032495794575179479632694444058),(969,1058472919582457970),(970,539806541559686229030786383986),(981,1135031908989550671),(984,389299645075115024828657456275669343387658),(986,1666451723256750181),(988,86446830142529673938944026),(989,15168151666),(995,4746623647146921537925904060579895),(996,1099007517198532722),(1001,128657893621839),(1002,58639839069354975934070898),(1006,136904701575282),(1007,842273747041992818),(1011,136903694753906),(1014,1139539913509413082),(1017,846779546565034098),(1018,14094409842),(1020,121510599205058),(1021,2629919),(1022,2398346976348290105366),(1023,9150593972441799458873),(1024,1135044010798678192),(1025,1288079525166702614),(1026,86447346669393529881427990),(1027,842260551895662620),(1028,9298140884736309698590),(1029,157784281120816),(1030,139102986150002),(1031,3449209),(1032,8707800018039761018936),(1033,8117553796212875288733),(1034,8338910223695510388850),(1035,34759975017706601956188174),(1036,27506309415048039130251290),(1037,1058470171877130378),(1038,4464634536726706651192),(1039,12282175635),(1040,8670956105778502656114),(1041,4464580488031405129753),(1042,916113412467674390415538610231),(1043,4612172457769041354800),(1044,3579064711049407315982),(1045,1022419930287661190),(1046,247613398103517356856353030178),(1047,8338910223695779127410),(1048,3579064711049407315990),(1049,824250001945419890),(1050,129361814882671981649944602),(1051,309521584070549424160954171448),(1052,1950108670390165518),(1053,129205166981262),(1054,101167351931015),(1055,139104060145778),(1056,10551947485560669921311),(1057,117269494288329120636485649),(1058,1058439931279917086),(1059,12987642814170781196376),(1060,136903694426226),(1061,1288079525166702606),(1062,106393515870361244291309648),(1063,16443170982),(1064,136355079839911),(1065,136904701386936),(1066,129758144102539),(1067,10551893424771076136977),(1068,2629947),(1069,1445688469694595114),(1070,4611978784842518511658),(1071,3247018808625449869326),(1072,139103993397456),(1073,1013416029231218712),(1074,9298212978622352335035),(1075,710635919714376543991970873366),(1076,139103993348298),(1077,2398346971950243561486),(1078,9298276029012705771609),(1079,1049458024417689794),(1080,4612172460518827057181),(1081,136905573990601),(1082,1139513522008596634),(1083,9150422813659485626426),(1084,963850593868234838),(1085,37783212025555599678210098),(1086,3514721),(1087,1589839392301080632),(1088,136355146301519),(1089,3449143),(1090,37783396492987538466070557),(1091,75264192524140601371189414),(1092,1040455773099319430),(1093,2892123),(1094,2842939),(1095,2580767),(1096,981864992377716826),(1097,37783211917454912755327005),(1098,7626810007713313096615689295036494),(1099,1134987379708313724),(1100,15939103901042480971832),(1101,1008886590141939808),(1102,837749804301860922),(1103,9150548930945954291766),(1104,3383607),(1105,36574286156372784414244886),(1106,4464634531777360658488),(1107,37783174906860530037088278),(1108,8634116675668878082163),(1109,3579082724898160984081),(1110,284752808613717738307371589654),(1111,1008927827197239452),(1112,3449175),(1113,2810143),(1114,3247018808625449877526),(1115,3383639),(1116,309521584070549423609117614102),(1117,4464359791307088150553),(1118,819735405792378934),(1119,36574249204354882658844697),(1120,127005875388566),(1121,1139532216458084546),(1122,9150593984536427307062),(1123,13023919280029776404550),(1124,3416445),(1125,9298212941231439978587),(1126,14315123807345938333762),(1127,69823362059415187602063475),(1128,100067034882102),(1129,103366643826827),(1130,36574249231378683204780061),(1131,129205167063206),(1132,11806479223652350386231),(1133,12953551032),(1134,856729468851422472749632340027),(1135,8671005667366314361008),(1136,103366643630131),(1137,436899196935856157),(1138,3416411),(1139,7896075761092322623542),(1140,136903157948561),(1141,36572035410387666129330190),(1142,1135044010932404326),(1143,12765664863547799822362),(1144,2398342468350616248334),(1145,792356586808465621361402019936),(1146,127005875323022),(1147,15436333086),(1148,127005942538289),(1149,15704768542),(1150,1135009371148263485),(1151,1121523315909263513),(1152,9298212941231439749181),(1153,15503745190),(1154,2398328957551734079502),(1155,136904835317790),(1156,15436791894),(1157,80273610948686),(1158,986394433817034909),(1159,102816149545099),(1160,136355281420464),(1161,8486340030308973068315),(1162,14564270256),(1163,1135030266030686301),(1164,3039553),(1165,8265123215508995792923),(1166,4612208486566060326968),(1167,37783396492987539606962226),(1168,86749614864629408065093692),(1169,1292596872448065618),(1170,53339817130409976852996504975275679799),(1171,4464634540573453680695),(1172,188022327369750),(1173,1558361479949549659),(1174,9298275992726473170974),(1175,74960485185550224135405628),(1176,18136064199188363872485390),(1178,1116998270905163831),(1179,1135026959375114318),(1180,869294794177167376),(1181,3121467),(1182,129207784136843),(1183,1062972671053398160),(1185,96723216208178772049739824),(1187,139103993348266),(1188,9529810983),(1190,129205167063182),(1191,1139539913911894204),(1192,73753145830951484157288512),(1193,284753715308100463677694885914),(1194,1116999922856960055),(1195,1117022462242324622),(1196,873801142584434822),(1197,16980476124),(1198,11585073225236054728730),(1199,981904030141407387),(1200,136354878693581),(1201,1040455769877831814),(1202,74961665804228828026634297),(1203,136903694672038),(1204,1396207697464320022),(1205,128653061644312),(1206,7084252354570109820987),(1207,7932973751190168879238),(1208,1121520016837673154),(1210,16712007896),(1211,13872496542762007986201),(1212,113643639274792352479641625),(1213,450663672846461077905457012762),(1214,13651613032275862511698),(1219,1058452577677959344),(1220,1292581477406097430),(1221,29319808829440772280672285),(1222,3579078226246335963158),(1223,1288077324264357913),(1225,5131994359914411246737367526473750),(1227,106664910069898),(1228,2028466290842674116885172300431366),(1229,1135009921911193679),(1231,1292566082363932698),(1232,26296350451642499535708185),(1234,4464634536726975143992),(1235,819742551074037814),(1236,136904701509808),(1237,4462672391594907445082475408384022),(1238,3579064714900986707990),(1239,37782289539703984942719001),(1240,136904970141883),(1241,3579064710499651502097),(1242,1288061931101593622),(1243,3579060201952221806617),(1244,12765709902292852490266),(1245,3579082731499056414794),(1246,3579082731499056414746),(1247,35063091961364546388115530),(1248,12765556771658043711519),(1249,102815746965565),(1250,1396214294534086678),(1251,2066283061724846440470),(1252,3247018808627060531226),(1254,1585333595798102089),(1255,4612208495364301086808),(1257,157239759593494),(1258,15772115098),(1259,37783175050993312446734415),(1260,1116992773347090489),(1262,118209782366343),(1263,8043744303020015943879),(1264,136904701304998),(1265,1288077325875011610),(1266,307044495029306091031447011394),(1267,120409074057355),(1269,1040455771018903687),(1270,11140472847),(1271,136905574113496),(1274,157240296464398),(1275,12765561280205473407007),(1277,1441218405574606873),(1278,4464634540575601393744),(1279,129206375022737),(1280,136905574064312),(1281,11437373169657520209951),(1285,129758144512075),(1286,106114683740217),(1289,1585320401054588943),(1290,37783396411922745173434393),(1291,136905037242576),(1292,1288072926217846801),(1293,864776895597092923),(1294,1044956624149086402),(1295,3394610782210705539086),(1296,85767947010076),(1297,702630267856855070),(1299,15436562490),(1301,1135035764461805769),(1302,1292583126337929242),(1303,1139513522008613021),(1304,8670834459104500211776),(1305,123617277192009961460531234),(1307,9187523507529656582328),(1308,1022417731398590602),(1309,139104597278925),(1310,136904701509777),(1311,262474119589653374185372729350),(1312,12765583798204147130397),(1314,1008897586466324622),(1317,1121524412534538294),(1318,1585333595798208599),(1319,36574286205931623916429337),(1320,3394610782210705539094),(1321,37783396492986989851140125),(1322,7084387480704966434846),(1323,12987642814170781196380),(1324,37783396492986988710199325),(1325,1139544860908806301),(1326,139103993299149),(1328,4464503924087350042638),(1329,963857191877664907),(1330,856757873700763987041237721114),(1331,12618117929806504124441),(1332,1288072926217814033),(1334,7626953570371634206016490371997718),(1335,10589367913558135283737),(1336,37783396497488939070218296),(1337,284752808613717738307371589657),(1338,9335174026810556432462),(1339,940931153109909574209830920251),(1340,12765709898993713274909),(1341,16980467932),(1342,3039579),(1343,1585335794821455960),(1344,12618117935304398225478),(1345,235851754438736),(1346,3579060207452397232153),(1347,12986944727638820380743),(1348,34760196396652087829258319),(1349,15089887039198071160866),(1350,127008761372873),(1351,15975938820410081550392),(1352,846816881224440323224990384150),(1354,127557309046929),(1357,127008761233591),(1359,4612208489316651565116),(1360,36573585126071831024336951),(1361,127008761258150),(1362,16711999704),(1363,104576695600647841765384221),(1364,1585335794821431325),(1365,873801143523885190),(1366,12550750362),(1367,15436873824),(1368,139103993274569),(1369,75264635291046463315312792),(1370,1008923976825790611),(1372,1558361475654434842),(1373,37782289463144991978414102),(1375,1139539913844850889),(1377,12282282134),(1378,127005875159175),(1379,127005875232903),(1380,1062208169939937856677701492816),(1381,37783175050993312446734358),(1382,129205166858375),(1384,1121515617918664857),(1385,16711876809),(1386,128653330079772),(1387,1441220604597854264),(1388,1441220604597854256),(1390,139104597278907),(1391,130307765616782),(1392,1062978719844090060),(1393,136904701575352),(1395,136903694917815),(1396,103366643867802),(1397,102816619405466),(1398,12617969311018599497743),(1399,3579078226249758760989),(1400,1860037229746470986),(1401,15839133777),(1403,75264155229776005848113211),(1404,11437526291493953937430),(1405,1121530462130856089),(1407,70125962426643834552836167),(1409,139104932790425),(1410,1544782504635129870),(1412,11141259406),(1413,127008761372807),(1414,14020088512500852293692),(1415,4464634536726975152184),(1416,8043618172539943247899),(1417,36574286124867380446683161),(1418,55917431253058330896359446),(1419,1288077325875011598),(1421,120409946644614),(1422,571996609764109550677930729494),(1425,139103992938577),(1426,1585333595798167632),(1427,1670883296013762582),(1428,16913350780),(1429,12618090910408166268950),(1430,12618090910408166268998),(1431,37783396492985339442855992),(1432,708177872841491411419981119575),(1433,27808651550416138681237526),(1434,1040449723772100761),(1435,139104932823228),(1436,139098825097246),(1438,2066283061724846432270),(1439,767577836237504231018743455772),(1441,96722736403678920459091992),(1442,9335174018565091754189),(1443,12617964804669589348383),(1445,12765561280206010277917),(1446,116009685147786),(1447,15704965174),(1449,129205167079578),(1450,1441187618846277661),(1451,37782510941179012280967216),(1453,14020088505352482938909),(1454,12282175623),(1455,126456051654710),(1456,15436529718),(1458,4464548965583463874585),(1459,873796744135131270),(1460,123615100291544634567647238),(1461,4611978784841981575194),(1462,1062978719373934731),(1463,2398324453952106733582),(1464,13651153631026661310546),(1466,12550619275),(1467,127005942538390),(1468,9298140900131283918875),(1469,76473561110659443088392348),(1470,111829918476942290041921591),(1471,11437499272096421175334),(1472,10551947470167238500377),(1473,87421442703388),(1476,1878064273109434418),(1477,12282151047),(1478,7158165463547197513866),(1479,8486511163792654278743),(1480,102816619372694),(1481,3039585),(1482,12617969311018801094687),(1483,837756402579128347),(1484,16711999683),(1485,873801694353686698),(1486,100617260572807),(1489,138554170474672),(1491,12953542809),(1492,1040455773099180166),(1495,12550873258),(1496,7084369463005371957271),(1497,995415378779332754),(1498,1121524414950457434),(1499,309521584070549423609721593878),(1500,1044958822836748464),(1501,101717107851414),(1502,8265123232005697019962),(1503,139103993397424),(1504,2535600816706162203105429503025169),(1505,1134986279256858705),(1506,1135026963334570077),(1507,1116971880478941265),(1509,1058470171877269642),(1510,129207784521915),(1512,127008761053319),(1513,11812397191),(1514,981870485908709403),(1515,206716307021912),(1517,134703195054263),(1518,128655344140454),(1519,136905037242544),(1521,4464634531228745654297),(1522,1117015867252736089),(1524,963853889651286094),(1527,1116998272919207993),(1529,238046347968526),(1530,102816149659787),(1531,103366643630227),(1532,103366643671187),(1533,16443596987),(1534,1139531665427153084),(1535,1008925627905581208),(1536,702640713217220636),(1539,101167351980179),(1541,1135033558256771143),(1543,1117022462242324647),(1544,101167351849095),(1545,11806974659751722885176),(1546,12802603403636021887036),(1547,37783396492990288788676637),(1548,136905574113464),(1550,8043744286519219970071),(1552,136904768413846),(1553,1044962122311319752),(1555,8043600137796039745593),(1556,15237447501882203758617),(1559,3579082731498452246559),(1562,309521584070549423607439925273),(1563,9150566931049000927325),(1565,9150404784419448447030),(1567,1121523315976618184),(1569,102816283967549),(1570,3210102802481504575502),(1575,127005942538418),(1576,102816686727318),(1577,8080547705428643233947),(1579,11437499272096421175318),(1580,139100771729562),(1581,11843372711803125203004),(1584,981870484633411611),(1586,16980582593),(1587,3039519),(1589,3357676757270472679438),(1590,15436824666),(1591,96722330575308749361905720),(1593,11811512359),(1594,1445685719036280857),(1595,1062978719844090065),(1596,1053944579198607495),(1598,1116998272918601785),(1599,7896044219949998620695),(1602,1441187618913443865),(1604,2398346975798534291481),(1608,123705326419996),(1609,26296534905579585715617823),(1610,16617317561422626556905373725637033990),(1611,15705227350),(1613,6040436766),(1614,122408351372412926619615298),(1615,123315045737123898500644930),(1616,129207784661131),(1618,100061598367774),(1620,129204428611723),(1621,129207784308875),(1622,1040455773099180175),(1625,9298167939323516395550),(1626,101167352119431),(1627,1670868451063119914),(1632,103916398821404),(1633,1121530462734844057),(1634,71032989125545888780402864),(1636,1116992768381034553),(1637,111829881506892948957519927),(1638,9298212975316300472413),(1640,1008926177661296793),(1642,1288061931101593614),(1643,3579078221848289452046),(1645,626472924513693461712236642456),(1646,15772115129),(1647,1116976276981882958),(1648,9150422813660022513722),(1652,6040502350),(1653,1116976276981891161),(1655,10551929455767118389273),(1656,9298275991627162722397),(1657,1134992874514653262),(1659,64684320575458384909893778),(1667,869278292845461520),(1669,10552519480646496935958),(1670,9297861653862831333457),(1671,86749725833375357456220257),(1672,1139531115671339196),(1674,9150548933144977547322),(1675,8043618171438351753274),(1676,188030850195478),(1677,8634040080387332194393),(1678,8486484144393913065499),(1679,9150593984536695742522),(1682,126453501517840),(1683,1035907084434268175),(1684,16913318012),(1685,9298167937122211668057),(1686,8486484127351483146333),(1687,10551947467966604615705),(1688,11584825526706189361181),(1689,11585118260681968443421),(1690,15705309280),(1692,1115169304938632429110081844723050369817632774),(1693,86445059002895919177457742),(1694,981871590654828571),(1698,34760196392146838866862102),(1707,15436611648),(1712,16644882552),(1718,15704997946),(1720,5756032712776511356943),(1721,12765561280206010277919),(1723,3394610782212584628246),(1724,1950127362490720304),(1725,571996609764109550677863374870),(1726,126458467663951),(1728,1135030266232520905),(1730,15705260122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7a05ac1f7007d 0x22cc0aa4143892e 0x161c30e806b012e 0x36430688cd16d2) (w 0x2afc3a4409781a6 0x25c1c5843905ae 0x2734241832d06aa 0x1ccc38b873f149a)) (q (w 0x7d4010840f0e6a 0x1c4204bc49706e6 0xdb42d5431985a6 0x25c31f88b70766) (w 0x5443ee8747118a 0x7d40108735092e 0x25e3978b5f08ee 0x1d9c29a8ab110e5))) (q (q (w 0x112453d415189e6 0x1d241038d328657 0x7bc0f885eb0656 0x1cc450c88f10b6e) (w 0x60c0c2869b0886 0x34c0a684330e7e 0x1b6c08681f50042 0x25c39e872f02d2)) (q (w 0x192c11187c8812f 0xdcc26482d706fa 0xb7c3a084970c06 0x8439a809705b2) (w 0x21846c0409783ea 0x7be3fc8a1d07f2 0x214a103c1f90681 0xa7466d42df84c6)))) (q (q (q (w 0x177c526432b8a86 0x35b469a817d16fe 0x2d412381a10822 0x2d45a788db148a) (w 0x11c40af803b0042 0x11cc236829302ce 0xe2e632829d02da 0x1d5c34e8bc10d79)) (q (w 0x1d843b186dd0ea2 0x21f433884e887c3 0x283413544498c52 0x11242f285ef16fe) (w 0xec01083e10402 0x1cf457786da87c3 0x1cbc224cca5134e 0x79c0d081c107c2))) (q (q (w 0x11c40a681f7148a 0x59c239803b08da 0x5c60af816d02e2 0x5c40fb894d10c9) (w 0xe2c0af846d08e2 0xb7c5f2417185be 0x11b40b6847302e2 0xe2e2958be282e3)) (q (w 0x1f621f0c5130f59 0x17434d451394ae 0x144c143895d04de 0x16cc2c7863f0d0a) (w 0x2d2c08a86390c62 0x33c62b405d86e2 0x1d72137c73d0eae 0x89411384ff0e16))))) (q (q (q (q (w 0x2bc433a459f8ea2 0x14ac41b8551069a 0x2741b887611a3e 0x1d8c1328757085e) (w 0x1d543a886bd0b3e 0x11cc123847108da 0x18fc5438b2c8b3f 0x168e31a86311162)) (q (w 0xd141a688c708f5 0x11ee1b885a30826 0x104c06a80dd1331 0xdc4450863118ae) (w 0x1cac56b87e10bea 0xf541e983cd118a 0x16ae236847308f6 0x16ac3bb83d508f5))) (q (q (w 0xa1448f45ab82e2 0x1cf43b787d70402 0x11b412c82650b56 0x2741b8824702e2) (w 0x231c23e45ab88e6 0x168c2098345069a 0xdc413287f707aa 0x16ac0b18916868b)) (q (w 0x2f1223ec46d08e2 0x11b43ec834502c6 0x11cc04e847d08e2 0x1f2c1ea8b2e868b) (w 0x1db43e6828504ca 0x5c423883450f82 0x11b4239809d048e 0x8043368b82868b)))) (q (q (q (w 0x1cdc3d7893706e2 0x9641a287a10f46 0x11cc04e846d08e2 0x11ec57b8be4868b) (w 0x1b2c36286c9085e 0x11b41a286bf0daa 0x11cc04e817108e2 0x15d436743458b3e)) (q (w 0x58c457447d89fe 0x1c2c283849d1846 0x8941d082270616 0x15d6236847108e6) (w 0x58c46884ff0f8d 0x168e0b88471039a 0xfc2d1815f03cd 0x91c2ba8259044a))) (q (q (w 0x147223ec34508fa 0x17fc34882a904d2 0x26ec324863f09ae 0xdc452689bd0046) (w 0x129c214802387aa 0x1c7423887a1048e 0x5c43b487a30ef6 0x2743d683a108da)) (q (w 0x10c4020457588e6 0x97c39b81630dca 0x1e8c3b486c50aea 0xd142b2847d0f42) (w 0x5c4238846d0b3e 0xd140ad8678868b 0xf2c5718be4868b 0x1b2436586d513ae)))))) (q (q (q (q (q (w 0x150c66d447d8d8e 0x42c20086b68aeb 0x2d0a200c279145e 0x31442ff86cf17de) (w 0x26ec06186490626 0xc4e1b8862708fe 0x100418984290735 0xdc4365857517ca)) (q (w 0x1b1423e86c70d92 0x11cc236834502e2 0x1b1423e829708e2 0xd14238846d08e6) (w 0x2f0c47687528627 0x26c424e440186aa 0x2b8c263827508fb 0x1a442ee457588e6))) (q (q (w 0x42c31f84d718b2 0x1ea44de847f1376 0xa5c2bc870b0852 0x2c3c517817c89af) (w 0x135c294822317f6 0x1eb41b883d507b2 0x11b43d087a318fa 0x11cc010817108e2)) (q (w 0x88c0ad8c5889af 0x8b41d58b7a8b3f 0x15e42368471145e 0x2f4432e43ab852e) (w 0x130c283855317ea 0xbf406183b68b57 0x16ac25d8c2305b2 0x18fc32188b7101e)))) (q (q (q (w 0x11cc0dd802108fe 0xbf41ea888085fb 0x15d426b84730042 0x8843e9849d0376) (w 0x15dc21483ab041e 0x135c14b859f0af2 0x88623681bb0aea 0x226c44b83d513ad)) (q (w 0x2dd217ec8910cba 0x22143f741338266 0x1fc437887730e86 0x11c40b1891709fe) (w 0x135c23681bb02e2 0x22f22d5c1bb0aea 0x2f422d8c01112aa 0x83c2d881a9088a))) (q (q (w 0x167c11085770756 0x4cc0b885ab052e 0x88624e85750376 0x441d5c1a91075) (w 0x71c5568161156a 0x4cc23982210912 0x4ce1a2831308da 0x332c06e80d5147d)) (q (w 0xd3431486670772 0x254c2f785ed062a 0x356100837104e2 0x1cf406a81631235) (w 0x1e1c3e087a30eae 0x11cc04e84710e46 0x88623684cf0382 0xb045cc886905f9))))) (q (q (q (q (w 0x3942f980111216 0x11b40e4847101be 0x196c08a80d481bf 0x182c448862f1216) (w 0x1bda072c8bd113a 0xf2c19889d714f6 0x163218ac3070212 0x124c53d8ccb0852)) (q (w 0x7845ab8ba90dee 0x294600831503da 0x37464a40a5822a 0xc3c1a683b9165a) (w 0x18fc45b86310826 0x1b745de811302de 0x2943ac874d0e32 0x5c406f822106e2))) (q (q (w 0x39405c808d001e 0x70426781c902c6 0x2741a2846d0376 0x129c238813308e6) (w 0xf2c57187ca814b 0x17bc43e8483109a 0x8041ad828304d6 0x1db43aa86a70dd2)) (q (w 0x7040b88471014a 0x4cc0dd84730442 0x2960b184a7068a 0x329439781150db5) (w 0x6ec099814d014a 0xe2052c163068a 0xf2c53d8109115e 0xdc42188aef00ba)))) (q (q (q (w 0x1b8406a86da8073 0x37626780390db2 0x2ef420a888b02dd 0x274238837101ba) (w 0x3760b1846d08e6 0x7b42f783071591 0x8041ad855704e2 0x1db43aa86a70dd2)) (q (w 0x88405280dd0e76 0x39405c817101be 0x70426781c902c6 0x11cc04e83450376) (w 0x29625384710266 0x1e843a880390dc9 0x58c07280b9014a 0x72426781c108e2))) (q (q (w 0x6ec06f84a70442 0x4cc04e834508da 0x155c372403988e6 0x35206ec76917aa) (w 0xbb4571872b0f2e 0x2bbc02e83cb07aa 0x8842678431022a 0xd140dd8005039a)) (q (w 0x58c06e8371094e 0x6a40f481ed02d6 0x2740e0846d00ee 0x11c40b884730266) (w 0x12045c98cca80bb 0x29ec3268429092a 0x2d5c06a86f7023e 0x1b6437086db1802))))))) (q (q (q (q (q (q (w 0x11c406e805d0dbe 0x4c0e08473013a 0x8840b181ed099e 0x7a40b58005039a) (w 0x6ec0b880770352 0x4e25383450266 0x105409f834f0101 0x167431882ab0826)) (q (w 0xd6c324863f0bfe 0x1b745de869d02de 0xdc4009874b0ea2 0x7b4239809d08e2) (w 0x140e6822102c6 0x1dc0d481e902d6 0x4cc23681bb02e2 0x2d52009c4a7068a))) (q (q (w 0x1ba4100828310b6 0x4c39d876d0eaa 0x4cc0b8847102c6 0x7b40e083450376) (w 0x4e03b81a903d2 0x3ec23880391b09 0xf5414083e48073 0x120c12482ab15b2)) (q (w 0x228443e86650bea 0x17610085e50bc2 0x1f2c571833915a1 0x6840f6805d0bb6) (w 0x1c8425381eb03ce 0x8043b687850f86 0x1a9c1ad873b0eaa 0x1f040b58d8509fe)))) (q (q (q (w 0xd140dd8133013a 0x53464d817101f6 0x206238847308da 0x57c04080130071) (w 0x198a01cc0fb02d6 0x29424e87c704ea 0x6ec0b88471029e 0x58c2398133068a)) (q (w 0x168a040c0fb0026 0x29457187430cc6 0x4cc0b883450376 0x13fc04080fb0026) (w 0x10c433680408027 0x1d4439b86e50402 0x6ec0b880130ed2 0x27401c8371068a))) (q (q (w 0x58c23980fb0266 0x246c27f80d48027 0x1e1c3d187570e7a 0x129c0e080130e46) (w 0xd1423681bb08e2 0x3ec099809d0072 0x1582009c16308e6 0x176c25b86f503de)) (q (w 0x1bc402e894714f6 0x8045ab86f709fe 0x1b8c36d86951802 0x1b7437686df0db2) (w 0x68404e84a70dca 0xd343a8404183da 0x23541ea8aef1376 0x3fa02ec43106e2))))) (q (q (q (q (w 0x2a243a84081978e 0x20457183cb15de 0x104218837100ba 0x5c41a281bb08e2) (w 0x11cc07d8133013a 0x79c0f581630072 0xe6236815f0026 0x246c14180b116a9)) (q (w 0x1dbc3ab873d0dd6 0x4c0f381ed0072 0x5c4238815f02c6 0xd1423681bb0266) (w 0x233c008401381f6 0xf5420840399206 0x5ac00940419a6a 0x1d5c5de8a888027))) (q (q (w 0xd0416b405d8ea2 0xb6a040c4071732 0x2960108be5098e 0x34d41258a8f0c55) (w 0x1dbc3c4873d09d2 0x5c40c940b18042 0x1e8a06ec46d0026 0xdac12240df97d2)) (q (w 0x69c1028053043a 0x32b2072c1a71206 0x7940f481c7093a 0x44e2ef848281ff) (w 0x13fc36782a1007d 0x8436489d70daa 0x1d0c04c82a8823f 0x147c2eb87491762)))) (q (q (q (w 0x17fc27f837113ae 0x120c31f88b70c92 0x33c2a0413386b6 0x2fbc010873b0242) (w 0x4cc321880f0c7e 0x845f7835b0906 0x4ce21489928243 0x275c06786b50c4e)) (q (w 0x1acc34d869f06e2 0x8408f81210d4e 0x4cc1ec411f97de 0x1d441b880cf0046) (w 0x1b1439b84d70f5a 0x1e8438e877b0ed2 0x2945528bef023e 0x11b40098471094e))) (q (q (w 0x394239802101ba 0x179c137402382e2 0x92c274862b0162 0x1b2c010873d0ede) (w 0x11c401180a50163 0x39423681710026 0xd544d4402388e6 0x315c6098754814b)) (q (w 0x2a443c281311b0a 0x179c2ff80cf0a3e 0x120c31f88b70c92 0xd14361815c81bb) (w 0x840a780b101ba 0x2941e5817108e2 0x4c23980230816 0xc14040402388da)))))) (q (q (q (q (q (w 0x8a052c9151352 0x2a945f2402381ca 0x4c239846d0796 0x1c2c56388a881bb) (w 0x213c3d6825507b2 0x11cc0d389e10ba6 0x1da423687a308e2 0x39600986c502e2)) (q (w 0x1cdc12586230bad 0x1da4362837101ca 0x4c23887a10f46 0x3740f6846d02e2) (w 0x2cb435340e58046 0x21f4241835b068e 0xab42fa85fd116e 0x92c4eb86d4823f))) (q (q (w 0x30640a781310a86 0x47c1238bef15c6 0x2ec41ad851e8243 0x4843b686bf0d3e) (w 0x1d45c640b18162 0x1d60d3890308e6 0x1c2c3eb89790fb1 0x27842e9884f101e)) (q (w 0xab408f85f91a6a 0x69c03a8247068a 0x11cc07280b1010e 0x11b40b8801308e2) (w 0x8e01180dd03da 0x174c46088d306d5 0x8404e81a70412 0x8e23980230f02)))) (q (q (q (w 0x11fc274407583f2 0x1d52058c62910fa 0x2c8c0be405d80ba 0x2c42748483122e) (w 0x2dfc2f2862910fa 0x845f28bef00ba 0xe8450e897481bb 0x574263821f09f6)) (q (w 0x79c10389a917be 0x112402e40e5872e 0x11c40a68be501ba 0x1cc0f481a10042) (w 0x8c03a816508da 0x1760b884730026 0x1de206ecb9901c9 0x9fc48b82a90b16))) (q (q (w 0x2fbc1078bf918b2 0x22440678d4481cb 0x17fc072865b117a 0x308c261821b1132) (w 0x243c4a6849d02b6 0x2f945f7805d0626 0x6840b2839701ba 0x11b403a848703d2)) (q (w 0x84009817108e2 0x4e011807308e6 0x2c2202ec62d0fad 0x4c01181a700e6) (w 0x1ce24489868047 0x1d648084ff0599 0x37661f827515a5 0x39647e896d0ef1))))) (q (q (q (q (w 0x3e208fc5090821 0x28b207cc009001e 0x1fda090c803023a 0x23f43a541319a56) (w 0x92c45340e581ca 0x257444684188267 0x4843b1413f823a 0x23743b041658f9a)) (q (w 0x5c60678af882df 0x280c0fe829504f1 0x40431981028327 0xaf45b841bb865a) (w 0x13fc3bd41cd8576 0x215c30c835283df 0xae415b806906b6 0x86c0bd86a08437))) (q (q (w 0x5ee3bd81770d82 0x346210fc29500e5 0x17d43c188b708de 0x3246448c85023a) (w 0xa1401f879a8443 0x87c3a6822104fe 0x1e3c10d86a103f2 0x5ec3b2877b03de)) (q (w 0x114c4df87828437 0x14a42bd883f0852 0xaf415c870b09e6 0x11bc3bf42218576) (w 0xadc6358c450f06 0x1a82137c2bb0572 0x1dec137806902ea 0x1e0a10dc21b0d82)))) (q (q (q (w 0x4bc35088ab085e 0x1cc1d881f90216 0x8843cd821b0e9a 0x86e3bd81ef0f1e) (w 0x7d414a813f0e99 0xaec15c840f08ea 0x1e1c10d827f029a 0x11644008796827f)) (q (w 0x17fc150822503f2 0x24a4034862b0d42 0x11bc3bf80db188a 0x86c13f813f0f06) (w 0xaec15b817b0eca 0x1d3209fc7870ef6 0x16fc0fc89b5129a 0x18c034862b0d42))) (q (q (w 0xadc06d8c451252 0x238c3c1417b8576 0x1b840bd877f08de 0x1dec0f7878f027e) (w 0x7743a6413f8f0e 0x1b8420c810b023a 0x2ccc312843711ca 0x1dfc3c180db1252)) (q (w 0x11423584690f36 0xaec15c82b7027e 0x26209fc1ef0f1e 0x934156845903da) (w 0x116c0d989268133 0xfc2c084c304fe 0x27020bdc4f30a1a 0xa9a0d9c2bb0572)))))))) (q (q (q (q (q (q (q (w 0x11cc0f7878f092e 0x1bfa0eec13f0dfe 0x1e6a10dc13f08e6 0x104c214842f101a) (w 0x189408a88e50dc2 0x1e5c1ea83b31032 0xaec15c82b70222 0x11b423887870f06)) (q (w 0x7743a6821b0efe 0x1bfc0f7878f092e 0x8c37f4115827e 0x1dea08ac115027e) (w 0x45409fc78b0a02 0x77645b83ba822b 0x86e15d82b71501 0x125c050820d0de5))) (q (q (w 0x1ccc27f878f0443 0x1962137c77b022a 0x9bc09f42b98d5e 0x1404011878a84df) (w 0x2dda16dc77b04de 0x1e5c36082ed84be 0xecc10d80c307ae 0xaec15b877f1a32)) (q (w 0x34c210dc1150e66 0x29a435042b78506 0x2ddc10280c303f2 0x45439982db0dfe) (w 0x16fc3bd821d027e 0xaf40fe851d0cd6 0x55a15ec26f0576 0x17fc2df82ad13da)))) (q (q (q (w 0x7b40318904860b 0x18bc0e4805311ea 0x18ac10d89dd01e2 0x313c0618247060a) (w 0xb6c37f82bd1182 0x69c3c3803b0eca 0x1e3c09f81150e66 0xa5413b40f183de)) (q (w 0x224c0e386e10412 0x1e6c27f852b0f1e 0x11a402287830ef6 0x1d9415d82db0dfe) (w 0x9bc3cb80f10076 0x73208ac1150e66 0x1e0c3cd81b314fa 0x8c23480450dfe))) (q (q (w 0x4543a6826f01e2 0x2a9208ac797027e 0xfe4552413f8796 0x1e2c3c781b3898e) (w 0x3c415a850109fe 0x1dba078c77b022a 0xca208ac7d90526 0x6242a441cd8352)) (q (w 0x33120f7c729092e 0x206c0f082130c96 0x123c39481ef0016 0xca4301849703ea) (w 0xe242ea41cd839a 0xb5c172831f0016 0xafc24b833d0f26 0x1417541ef839a))))) (q (q (q (q (w 0xcf43c98379063e 0x125c0f782d3039a 0xaac3a541ef8baa 0x16d42f585f504d6) (w 0xe1400842138b6e 0xb442ea89df05d2 0x73415f849715c2 0x16e0f7865500b6)) (q (w 0x125c02d82d515c1 0xb40198ade80b7 0x7340fa82eb0e22 0xb624b805b05a6) (w 0x7342ea81f513bd 0x7845dc4033805a 0xafc24b8aa305fe 0xcc01681ef039a))) (q (q (w 0x1ac08d8154805b 0x16e14a8bf68067 0x143a035c29507e1 0x7d423a41cd86ca) (w 0x86e405815483df 0x90c155823d1385 0x16d412385f5047e 0x18c0f681550436)) (q (w 0x21c0e3883b03ca 0xfa11ec1a71206 0x151416b4243852e 0x24c40e081ac84df) (w 0xb7c01d810d050e 0x1ca15ac0c903ee 0xad451382bb851e 0x1ab436686ef00d2)))) (q (q (q (w 0x140469488f70e82 0x7dc16f8c650076 0xaee0fb82ba856b 0x237c0fe864b08bd) (w 0xc342358469091e 0x1b1439b86e50192 0x1b469488f70ea2 0xb7c0fb82b50576)) (q (w 0x61c0b9803b18ca 0x54a0b9c17f030a 0xe0416b4187933e 0x1fd42ae84cb0ca2) (w 0xad629c822504fa 0x1dc0b080a70021 0x1de244894d038e 0x1262053c1f50571))) (q (q (w 0x20bc10b87950396 0x1f420b0c60703ea 0x10ac4f242b98a02 0xa9a15dc0f1085a) (w 0xbcc15d42a783ea 0x6dc23f84830aa6 0x3ec3f187d910da 0x16c55540fb8a96)) (q (w 0x1fb453d405b84f6 0xd5c140882c836f 0x163c43e824904d6 0x146c33586690bfe) (w 0x15740b585290d5a 0x7043ad82650402 0x1fa4339881b1796 0x1b343ed87250fca)))))) (q (q (q (q (q (w 0x8c24d83710ee2 0x3c4239802108e2 0xf4c1ea83cb0a02 0x8427f83cd07ae) (w 0x9260118b5f08e6 0x5ac43e81630ce1 0x149c142838d0d1a 0xc62135c5290a7a)) (q (w 0x9ac29186590312 0x125c1538d1f000e 0x1b4c3cc846d08e2 0x11cc01083d707aa) (w 0xf543f487770822 0x140412484730042 0x9ee27e813f04d7 0x9ec00d88490d99))) (q (q (w 0xf5c124850104d6 0x92623980210796 0x34d4236801b155d 0x14a4291426b88da) (w 0xaf6236804084f7 0x11cc236816b17c9 0x141c18c838882d7 0x11c440d81e70016)) (q (w 0x89c32c400b88e6 0xc1c1c0809f0212 0x7240f0889b169a 0x1c2e685d50016) (w 0x5ac5f283cb155e 0x8423682bd08e2 0x784287400b88e6 0x31dc55780070b9a)))) (q (q (q (w 0x11c40af800b09ce 0x11cc010846d057a 0x2c24b8aae8017 0x11b4124826b057a) (w 0x2aba005c4730042 0x924005809f8046 0x21243d6400b88da 0x1eb413280de82bf)) (q (w 0x8423687a307aa 0xa1465b416b88e6 0x1d440e0820116fa 0x13f43398bcb1036) (w 0x11cc01087370f5e 0x2c0c23880230936 0x57c0b5855d0a52 0x1da43d183d50f5a))) (q (q (w 0x11b41e5800b01be 0x35f2005c4730042 0x212423887a10046 0xf541eb87cb0d92) (w 0x11cc010800b0f82 0x2e1e5847108da 0x1ee20afc2950fa9 0x134c14586f1024a)) (q (w 0x7d408589b90eea 0x19242df8641085e 0x1d120b5c63f0c62 0x14a46b687f31256) (w 0x15bc2b4827f050a 0x1904464863f0c62 0xaa41238c4e8493 0x85c0b587f304fe))))) (q (q (q (q (w 0x21c12486490bfe 0x91c47c416b885e 0x5ac6b68ad715b2 0x5ae32485ff010e) (w 0x11fc1e587dd17c9 0x10bc23b81f502d6 0x9265c787b682d7 0x7b412380a50ac1)) (q (w 0xb7c263854718de 0x17d4034846f155e 0x1d5c0868a190b6a 0x1aa423887090dd6) (w 0x1eea135c4690f46 0x236c433828b892e 0x81439e88f301b6 0x1bac3ab810d013a))) (q (q (w 0x16d42fa84710e12 0x11a469a846f155e 0x91c1308c6e857b 0x7dc2a3426188d2) (w 0x1a413082bd03da 0x43450c85b50bea 0x11c438486eb0eae 0x1aa413584690f46)) (q (w 0xf54414426188d2 0x9ae28087e91226 0xaf62348a7b0081 0x22ac4d9842919e2) (w 0x1c4c37a86b3021a 0x11c4237809d0ec2 0x2d5437e42d184c2 0xb560f681f705a7)))) (q (q (q (w 0x130c227892d13f9 0x11a4238850d127e 0x13cc438871485b7 0x13c16a82db09de) (w 0x17fc37d86d70e1e 0xf5423884830c92 0xb6e130846f013a 0x1cba172c4f10db5)) (q (w 0x30c1728cd509e2 0x11c40348a6904d6 0xcfa135c46f013a 0xb9604380c30506) (w 0x1ab434d89b5021a 0x1144135869d0d2a 0x16fc27f850105b6 0x9841ea84830c92))) (q (q (w 0x9ae237809d05a2 0x272445a82e50d35 0x43428083470d5a 0x30041ad869d0d2e) (w 0xb441ea826b05b7 0x984238846f013a 0x335469c8a4c84d7 0x286c41a85bd10fa)) (q (w 0x34c39b803b0ed2 0x27406180db01b2 0x326c38e87a508de 0x2e5c3728751081e) (w 0x9b2069c0f108e2 0xddc2bc851504fe 0xb8c26280010a52 0x187c30784db094e))))))) (q (q (q (q (q (q (w 0x182416485c50ca6 0x19c452684290876 0x203c458863f076a 0x16dc2dc85b50bd6) (w 0xd7c0698153116a 0x103c64d87a506ba 0x11c45cb86e50ea2 0x9ac3d683d50d46)) (q (w 0x3c4237809d04c2 0x1da450d88348003 0x30c06d87370076 0x4241883110fa) (w 0x1d445cb87ad07aa 0x274207826b1936 0x6130847108de 0xec0fe82b70ed1))) (q (q (w 0x278c061873707ce 0x34e2df858f136a 0x12041e5856319e5 0x1854297426b8906) (w 0x15b4199852915f6 0x1824289866f050e 0xf2c1e684790ac6 0xd7438e87a50a96)) (q (w 0x9b607886a306be 0x10a42b18b4515a1 0x9b4554847f0f5e 0x1df4372826b06aa) (w 0x2e5c06986490d1e 0x103c64d87510dca 0x11a4238846f013a 0x288a069c00104c2)))) (q (q (q (w 0x9ae22e84411ae2 0x1bba136c3211a51 0xf2c13684410642 0xb2668685010906) (w 0x2c0c1e582db0905 0xb46238846f013a 0xb24069800104c2 0xb26130800101a6)) (q (w 0x2d6c2778a171a49 0xd6c34e8b030a26 0x12041e583551802 0x11a434782c908fe) (w 0xb26069800104c2 0x278c06183e70885 0x4344da8cd503fa 0x1a5c34c86ab0666))) (q (q (w 0x30041ad8bc30d3a 0x1ec424142db81e2 0x1b7436c81550232 0x1104511843d0dda) (w 0xb6c240826b012a 0x984238846f013a 0xb242df80d30002 0x413082d101e2)) (q (w 0x7f415b409581a6 0x110c01d83e70d3e 0x26d466a89e30186 0x1a7434b8695021a) (w 0x1cbc176891284c3 0x2c5c66a85010186 0x9ae0348a1914d2 0x241c16a80a512e9))))) (q (q (q (q (w 0x23dc234846f08e2 0x17fc069826b0df6 0x19242df858f04c2 0x11bc04e8001012a) (w 0xbb436d40a588e2 0x2c5c28089130186 0x28840348a1914d2 0x16fc2c78261014a)) (q (w 0x406980950c92 0x11c4237809d081e 0x11c4234818b0003 0x2961eb8482812b) (w 0x2a2a069c4c707fd 0x1a0c4d082ab04a2 0x1f6c3b8843f0506 0x10a463280d30e4a))) (q (q (w 0xaac3bc418b81e2 0x26a454a81ed01ca 0x14040c587eb11da 0x17d41ac8355012a) (w 0x16d431f8aa908fe 0x1c520c5c46f013a 0x1d8a130c4710166 0x62c280875b01a6)) (q (w 0x11fc554842904c2 0x244a069c5b50c7e 0x1bec4c78501147a 0x115c37e418b813a) (w 0x13bc57981ed03f6 0xa1c32088c916b6 0x33bc13084411552 0x27423880d30316)))) (q (q (q (w 0x34e1aa809508de 0x34c2808a3d0ddd 0x1b32069c355012a 0x7e44d482618a02) (w 0x34e04a835501a6 0xec0e083010d7d 0x33540fc8433054a 0x1adc35c810d136a)) (q (w 0x25423784710d7a 0x1bf4632871484d7 0x91c277868310e2 0xa1e380815d17be) (w 0xa1c0f681fb05a5 0x16fc2ff8cef11ee 0x1cba0fdc4830c92 0x41c0ae81a10942))) (q (q (w 0x18c26381f91612 0x14040ab83691226 0x1d3c63f818b1062 0x11bc04e84710df6) (w 0x163c13585e7012a 0x34c24186490b7e 0x69c1238b3e820f 0x7e4584815d0342)) (q (w 0x14040ab891300c6 0x288437180cb1062 0x103c135810703f6 0x254237809d08e2) (w 0x19242c785e70b7e 0x2dd2069c0d30906 0x13f4083cbcb127a 0x5dc005415d8936)))))) (q (q (q (q (q (w 0x35468e847b0492 0x19cc3db881b0382 0x11dc3a0872508e6 0x10bc0ae875b09fe) (w 0x126c27e81b71a52 0x1c3206ac0f10f8a 0x34a421780d5185e 0x13f40ae875b036e)) (q (w 0x21e206ac7c50936 0x1664368838301fa 0x57608589d481fb 0x604000418b93c6) (w 0x3c41ba88428303 0x9ae0bb818083f7 0xa1e12580c9114d 0xb2611f82470ff9))) (q (q (w 0xade4da888f056d 0xd1c1a58b05076d 0xb4e0d3883285a3 0xb5622c87fb162d) (w 0x17fc2df85a903ad 0x2cac40b862b00ca 0x1274260406581e2 0xb8e07883ce85b7)) (q (w 0x161a172c0f10b09 0x3c430242ed81e2 0xbfe078860885e7 0x1832180c0f11199) (w 0x3c42e2430781e2 0xc3e078857c861b 0x3272189c0f116d1 0x3c464f431581e2)))) (q (q (q (w 0xc7e07883328633 0x48a190c0f1065d 0x3c41cc412381e2 0x75e07881d68653) (w 0x80a197c0f107d1 0x3c4206420381e2 0xe07880028667 0x3ba062c0f10189)) (q (w 0x3c419a40ef81e2 0x3c607881ba866b 0x192429285e71389 0x99c04e41bb8a52) (w 0xd3e0a68b10868b 0x24e202fc46d00bd 0x31e45ee43538076 0xd7e46f849886b3))) (q (q (w 0x2c21b4c4e90f65 0x14cc4f140b1875e 0xd241db436b81b6 0x29bc1dd8157116e) (w 0xd261aa80cb0fee 0x313c07080390419 0x23d40d3839516ee 0x1d2201cc46f04be)) (q (w 0x27d21bac7bf08a2 0x97c01c8b7700c6 0x19242df83751a52 0x1c5423787af0906) (w 0xf2c23487d908e2 0x10041b186d504da 0x11c438a846f0f7e 0x129c23487d90f5e))))) (q (q (q (q (w 0x69c18240399a52 0x2a140528c0b0c92 0xd24065803b0ef2 0x1ebc3df86d504aa) (w 0x9b601d87790fee 0x225c35a81f900a5 0x30c07080e914d2 0x18fc0fc88468693)) (q (w 0xd2444b85b500a6 0x8643d780e101d2 0x1c541368d29034e 0xe409887d908e2) (w 0x2c5a136c46908de 0xdd424183bd0696 0x1ebc3a487bf01b6 0x11a401c81310fb2))) (q (q (w 0x11bc238871504da 0x4c612780f08073 0x1942136c30f0601 0x1a242e0825b0156) (w 0xde60d389e086eb 0x33743b143819a52 0x15c12043839652 0x13aa02bc2170e3e)) (q (w 0x253424c84d11572 0x23942fa82ab03da 0x1442db85b50f9a 0x42c44b815313ce) (w 0xd0c13f87df042a 0x90402b8c4f0186 0xec3bc82170e3e 0x1463d782670706)))) (q (q (q (w 0x245c0578b650fed 0x39c13f815f0daa 0x1c7c120805702c2 0x1de410b879d0e4e) (w 0xe40fa882f0076 0x99c1c1846d0fb2 0x29b2028c0510e2a 0xb45944057849a)) (q (w 0xa45dd8c10815f 0x5e402f40298056 0x1b5422e8a608057 0x2b141b880e91612) (w 0x1ebc38a87f7015e 0x2742368469008a 0x2be0d5802908d6 0x4740d58485010d))) (q (q (w 0x65c45240e98052 0x14ac56286810112 0x1bf4389804f050a 0x1401d80af01d2) (w 0x2be235809d08da 0x78c43b80650d79 0x2c245ae80c30d3a 0x11a46b6802d158a)) (q (w 0x6ac014846b013a 0xec3a587190eb2 0x19623680af0df6 0x1a456280c310d5) (w 0x2c240f486a703da 0x1db438387a1050a 0x6ac03287cd0eaa 0x11b423480450076))))))))) (q (q (q (q (q (q (q (q (w 0x2dac69440658052 0x7a40e081ed1aae 0x31b408e81a503d6 0xa402284690076) (w 0x19423688f700ca 0x2802014c065144e 0xbc014884f04b6 0x2b3416d40299716)) (q (w 0x912017c1ab0062 0x6ac014802f0412 0x16d40a988fa805f 0x2bac08582ad0bea) (w 0x21c2368bd303da 0x91c2d780c3005a 0xa423481ab0e4e 0xbe01d802f00be))) (q (q (w 0x126c290403189fa 0x6940188bcb1076 0x142348029005e 0x289c4138d28800b) (w 0x6407740299aae 0x18a40818091076e 0x280c2f285a70b7a 0x54091402f8192)) (q (w 0xc602181030122 0xbd400a842d0651 0x40c080847f0906 0x10c2f285a710fa) (w 0x32459e8237138e 0xbd403f8034802b 0x10e24b86f2806b 0x125c6658371164d)))) (q (q (q (w 0xd440ac40658926 0x125c24980db00ca 0x1fe394801080cb 0x15a2048c2bf0981) (w 0x2a9444b87990a56 0x109c040842908a6 0x4343c2865b08d2 0x2324138810b023a)) (q (w 0x13bc11d85e10bd6 0x197c31e84e501b6 0x2440d081e10026 0xb0c16585f30382) (w 0x80400882c1059e 0xebc44e88bd00fe 0x24ec1384013845e 0x13bc217811d0ad2))) (q (q (w 0x1394448889b0c7a 0x14ac237846b08e6 0x2e644348799112e 0x804009809d0cbe) (w 0x227416085f30382 0x2a6c39a40138022 0x4415f85f30026 0x71c32f401380fe)) (q (w 0x1404485407f8026 0x2db203fc07f0c8e 0x3c03f40918392 0x32ca057c2b113ba) (w 0x65a064c4290af6 0x69c5bb89e101da 0x1bf4156824711ee 0x3a60f684730076))))) (q (q (q (q (w 0x14fc35c83f715c5 0x1bf415682470496 0x3a437c88f703ee 0x7b423986490bfe) (w 0x3be0fc869681d3 0x1c0c074848106b6 0x3a623584730e12 0x324091c4f311f5)) (q (w 0x11ac23780e91966 0x10c436b82a108e6 0x11bc38380e91966 0x32623584730e12) (w 0x23ec074c29d007d 0x10a449241598dfa 0x29ec579827f0df6 0xfc04c817b0486))) (q (q (w 0x2ce438088fb0246 0x5660ac86f903de 0x48c60785d303a5 0x11ac23780b302b2) (w 0x2ce06484730e02 0x8140e4821d015d 0x23ec0acc3f5034e 0x27ba0b0c47311ee)) (q (w 0x1bf20d5c34107d6 0x1b5c2b881770952 0x1c4c496818d161e 0x89c03986fb0356) (w 0x1c1c3808247044a 0x1c5438488090192 0x11bc0f786f90166 0xb9a0e9c47308d6)))) (q (q (q (w 0x116424086fd06b6 0x1a342b885ff10fa 0x1c4c1c686870d1e 0xacc0398a5483c7) (w 0x24b40f141f584fe 0x241c0d741e38e2a 0x74c37c81f503c6 0x1c5447b88fb02c2)) (q (w 0x1c2406480b31012 0x7bc38087070e06 0x2ce235847308de 0xcba064c5651001) (w 0x11fc1b7832505e2 0x2e044fb8d730902 0x17bc2de863710fa 0x1cdc0e0820104e2))) (q (q (w 0x5863d2811d035a 0x1df40b08cb512dd 0x2f2c513811d053e 0x32427e849b1956) (w 0x11cc23781ef075e 0x3262a580b308d6 0x1e8428088010f89 0x32623785650192)) (q (w 0x2e641a083eb15c5 0x126c0db8d2882c3 0x7bc064816109fa 0x326235847308de) (w 0x217428a85f118d9 0x7045138285123a 0x98c40d8bcb1aae 0x126c0db8d291956)))))) (q (q (q (q (q (w 0x6aa0e9c24709fa 0x74c0d5cb99044e 0x11cc0f780b30192 0x34b2064c46f08d6) (w 0x74e49b8d290a02 0x74a0b0c1ab02c1 0x5840d5c4fd14f6 0x326064842908de)) (q (w 0xab41258c51029d 0x11fc36286490bfe 0x5861e583c107ee 0x2a942ae8bfb09f9) (w 0x7dc3b481ed02c2 0x31d436241618192 0x96c13282ad0e6e 0x7dc3b48161048e))) (q (q (w 0xa7c06481ed0166 0x19e40b041e38166 0x13f414a85d082c3 0x2ab40e38ad5055e) (w 0x78c085810f02c2 0x11ac239846f03de 0x12fa0b0c0c90166 0x78e1df83eb0672)) (q (w 0x2e6408e8d6d154a 0x2cdc3d741f5898e 0xfcc50e827d15ee 0x3240fb8aa50ed2) (w 0xa7c3a884c71732 0x7d60b080b303ea 0xa7c3b4804d16d5 0x6dc08e8d2903ee)))) (q (q (q (w 0x13f424d8a27099e 0x11bc0f7816103ea 0x7b4059846b08e6 0x131c0f1404d8192) (w 0x1e8428087c5154a 0x32623787851b0a 0x12fc25d83390939 0x7bc55283bf07d6)) (q (w 0x2e64235847308de 0x10a40d58161898e 0x13623780c9009a 0x11ac0268161155d) (w 0xa9441c866a809b 0x32624984df0a32 0x17b44b2888316fd 0x7041d682710456))) (q (q (w 0x68444d881b0176 0x32ac58582d70786 0x32454684bb097a 0x1f6429587890a1a) (w 0x1f0408e804d0fae 0x87c3ab82010166 0x7bc2148a7b122e 0x11bc0ac873d08e6)) (q (w 0x2ee2358d35155e 0x18c04288eb0d95 0x32ac0f4822700f2 0x12d425c82e9075a) (w 0x2cc23983c70786 0x58623581590e7a 0x38c2828935138d 0x2cc1bd83c90186))))) (q (q (q (q (w 0x11bc0f78201009a 0x24fa071c46b08e6 0x7bc58584870192 0x2cc235847308de) (w 0x14c25b8caa8193 0x58407180c90022 0x2ec26482d70182 0x1f5c3ec852b0f12)) (q (w 0x2cc3e0811d009a 0x245c10f87570402 0x11cc0f7842914f6 0x2abc23781590e7a) (w 0x195a05dc46b1a6a 0x1aa41f78a190382 0x1b2a060c9ff09ea 0x30405d83ed1176))) (q (q (w 0x87c3ab811d0402 0x7bc2148a7b122e 0x1f5c3c480b308e6 0x56439e87c1009a) (w 0x34d43d18aaf08de 0x5dc3b740bb88d6 0x6340ff86eb050a 0x3ac04240c98402)) (q (w 0x215449f86170452 0x2efc01f852d0616 0x3243ec84f3036e 0x30445d86cb07da) (w 0x11cc0f7811d0402 0x1f043d187890166 0x11ac0ac873d08de 0x1bac442876e810b)))) (q (q (q (w 0x90c10f828f0fb2 0x2ec042875700e6 0x11cc0f781590e7a 0x34d4557804d0fae) (w 0x1ffa042c46b08de 0x2ab4085821b047a 0x1b2a05dc76f038e 0x91c12a87ff166a)) (q (w 0x2ec3ab811d0436 0x7e43b786a900d2 0x2abc04281ed03ee 0x34d43eb87a30f82) (w 0x134059846b08de 0x3b46878152810b 0x134059846f0186 0x35e432440bb810a))) (q (q (w 0x3b405d814916f2 0x174c427870b0432 0x2cc2378087034e 0x2ee1338085009a) (w 0x176c04180370905 0x164c450859b10fa 0xc842fa85fb0bfa 0x2dbc10085e3055a)) (q (w 0x1cec1ad8069049a 0x1c843e5876d0d4e 0x99c08e83a50232 0x176c4a48270806f) (w 0x18c24884430402 0x16d445085e902aa 0x30612687488107 0x22ac21484cd14f6))))))) (q (q (q (q (q (q (w 0x2b641568cc90a6e 0xa7a064c0830bea 0x3243b4876d1462 0xa1462d4037806e) (w 0x6dc0e98d2915b2 0x2ec24d8d611aae 0x11cc23781ef006e 0x21402680b308d6)) (q (w 0x69c4b18218806f 0x250c27f8cc88177 0x2ec04185f5055a 0x13f43088b0b023a) (w 0x7e401b849d1b0a 0x11cc23781ef03ee 0x7b402680b308d6 0x20e10088ba806f))) (q (q (w 0x20a4425835514dd 0x69c27984fc8193 0x32403181e912ae 0x1b1466f825507b2) (w 0x32601d87690f5a 0x79c0d3812d09f9 0x86427e40e383d2 0x9fc14287af007e)) (q (w 0x18c42585bd106a 0x1da406480ed01c6 0xdc0f7877d19d2 0x11ac059804d010a) (w 0xec1d7847308de 0x13f40d38bdc8193 0x10bc53d8d2881c7 0x5643e2829f0852)))) (q (q (q (w 0x21406480e30a02 0x11bc0598267006e 0x14040ac87c48193 0x32408e83a51b0a) (w 0x11bc059803704ce 0xd2c08940c988e6 0x33ac1278b3d046e 0x1cec3e580f50d92)) (q (w 0xf7c21e830081c7 0x2cbc48e832107c6 0x2de42958285114e 0x5dc3b6824d02f6) (w 0x1f2c39d820101c6 0x1e146c287c30e42 0x47463083a50232 0x216422c40ed84ce))) (q (q (w 0xfc3e640f592ba 0x44e07a827f050a 0xa74374831f0f99 0x44c3b6853102ee) (w 0x1f2c39d820101c6 0x38e6c287c30e42 0x1bdc36a81770ef1 0x5dc367411394f6)) (q (w 0x10a408986110de2 0x4b65468bfc8227 0x7bc24e8b290f22 0x13fc235847308de) (w 0x273419083348293 0x1f8c2de887d0066 0x9c2019c42f0e5a 0x17942f785db18e6))))) (q (q (q (q (w 0x58401f803282c3 0x3d44e3827f0292 0x8040418113049a 0x10a428080d509fe) (w 0x38c14f8431085e 0x13401b80c901da 0x11ac23981ef0166 0x1d0a019c08508de)) (q (w 0x104201fc74914f6 0x10bc01f8033099a 0x13fc071829f0852 0x21401b80c901da) (w 0x11ac0f780b3009a 0x2dfa019c47308de 0x79c0d081c108c6 0x16f40aa806303d2))) (q (q (w 0x1eb463e876902c2 0x9b201fc7370402 0x11c071c36f07c6 0x44e23f8481064a) (w 0x21f40aa89f71482 0x52621885bd0c6e 0x79412381a10469 0x9c413f81c10566)) (q (w 0x8042f285ef12ba 0x5240bb86e482c3 0x141406b80d102c2 0x1cdc04186c5007e) (w 0x33a43d2871d0f5a 0xdc06480ed0066 0x11cc23781ef075e 0x21402680b308d6)))) (q (q (q (w 0x1b9409582788067 0x44c20a40379982 0x83c01b8431082e 0x13f40e28b0b1216) (w 0x3444a681e7093a 0x5540a9806301ae 0x7bc2de863710fa 0x2cc235847308de)) (q (w 0x1c743d28ce9010a 0xcc3a8804d0f5a 0x2e9c0c7403f875e 0x2a442883c88193) (w 0xf2c1aa82790a22 0x51423f848104fe 0x18e431885b30c7e 0xccc01e8047082e))) (q (q (w 0x30c36280c900f6 0x11cc0aa81531a5e 0x1c7402680b308d6 0x21467484310276) (w 0xcc3a8820f011a 0xc5c071403d875e 0x105423f8481064a 0x16d4472863f082e)) (q (w 0x11bc0f7803d0b6e 0x1c743d2846b08e6 0x33a4218804d0f5a 0xf60468085075e) (w 0x31f407580b90461 0xc441e58cdf048e 0x2aac01e80d7131a 0x21402680b3038a)))))) (q (q (q (q (q (w 0xcc3a88ce90efa 0xf60d0822f075e 0x9fc14784590c21 0xf8c1868360808f) (w 0x18fc20b847f064a 0x16dc2da836f11ca 0x55466b8a1f00f6 0xf40f4806300f2)) (q (w 0x2a340238b9b038a 0x7bc58581070f52 0x1df4059846b08e6 0x1d4402687ad0f4a) (w 0x10c401f85fd0066 0x11bc04283af19d2 0xa3c22c8768807b 0xf424e807304fe))) (q (q (w 0x11ac239846f03de 0xcc3a8804d0f5a 0x13f201ec03f0bfa 0x1d44117803d0cee) (w 0x83c01b403d8066 0x127427e8b0b1556 0xf466080731736 0x7bc01987510efa)) (q (w 0xf6237846b08e6 0x9e4585820f1555 0xa5424e84fd1736 0x42c08786e5043e) (w 0x7bc1d78ce90efa 0xfe237846b08e6 0x69c0e28209015d 0x32ac5e5404787ea)))) (q (q (q (w 0x11c046c4fd0936 0x7bc01f803d0e6e 0x2cc235847308de 0xa7a01ec0330ea2) (w 0x22143e6403f82ba 0xfc39d86e90eda 0x87c1478297122e 0xfe039894d004e)) (q (w 0xa5c465825d0de1 0xa7a054c4ff052a 0x9e4085895902fa 0x2a45cd8aab041e) (w 0x12746c287911616 0x1340598047007e 0x7bc01e84ff010a 0x234237846b08e6))) (q (q (w 0x11ac239846f03de 0x338458986bc807f 0xc840ab40478ec2 0xd5c24083010696) (w 0x153a046c5bd10fa 0x17f433e82ad0372 0xf7c48e8289011a 0x5ec587876307c6)) (q (w 0x11c0bb874b0d16 0x1d3c3ac87190a02 0xa7c08d872f0ec2 0x2de4150870a808f) (w 0xa7c02385290a56 0x1d8a023c7610eaa 0x236214842f14f6 0x23414f8047069d))))) (q (q (q (q (w 0x1d545138d6d02b2 0x11bc0f7803d007e 0x134059846b08e6 0xab201ec033010a) (w 0x192410c85ff0d16 0xd6c1e284810186 0x7e43a5869d011a 0x1d445138d6d03ee)) (q (w 0x16a01fc1ed0eaa 0x1e4456a80a91616 0x7bc55681c7093a 0x97427f846b08e6) (w 0xcc01f829f0216 0x11bc059804d010a 0x7bc06a8047807a 0x1404237846b08e6))) (q (q (w 0x2bac377408d810a 0x974085808d008e 0xf401f8501053e 0x2cc02680850066) (w 0x784057404788de 0x1ebc14b827711a6 0x8244ee803714b2 0x7b4235847303de)) (q (w 0x214019803d007e 0x1343d6846f0166 0x236023803b0ed2 0x41c2e484a70935) (w 0x4ac0c740af899e 0x15ec44a40b9955a 0x130c283818f028e 0x78455584bd041e)))) (q (q (q (w 0x11cc23781ef0172 0x7dc3d6877d08d6 0x1eba05cc1f91616 0x2e413f8297161a) (w 0xbfc057849d09fa 0x12041f183df06ba 0x2324407887d08fe 0xab42fb85f90bfa)) (q (w 0x7dc3518c7d0ed2 0x11ac23981ef03f2 0xcc01e803f03da 0x1e9423780b3010a) (w 0x23402680470f5a 0x2ab408588aa808f 0x1e840fc81c70d4e 0xf401f80471b0a))) (q (q (w 0x2cc02680850066 0x309c10d404788de 0x2ab4034810b047a 0x7dc0e386a70eda) (w 0x1f2c28087c503f2 0x2360f68d850f42 0x42c11e80c10435 0x2ab44a88d2908ba)) (q (w 0x71c2668bfb14f6 0x3332057c42f0852 0x13f43c880a9025a 0x7e40fb80af093a) (w 0x7b4235847303de 0xfc04680470852 0x13401e80850066 0x2a627f846f0166)))))))) (q (q (w 0x127427e8b0b006d 0xa642bd84f30736 0x10c405489370dca 0xfc0238429011a) (w 0x1340428033007a 0x11ac239846f03de 0x2bac3b040338166 0x1d2a01bc10b023a)) (w 0x149201ec76d023a 0x120a01fc227043a 0xc6410183b705de 0x47887a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,986390583445758096),(1,17531416862474357566423046),(2,15100993671),(3,1058472920655913074),(5,105565331382361),(9,8523233525602546958470),(10,16617317566374688207582504735411003417),(13,136904970133618),(16,14362787926),(17,15503450227),(19,1117021912754675832),(20,76170813002788934685261872),(21,123707944280178),(22,1058472921126355058),(23,122516275364204734410660073199990443573273),(24,26127463994133958726140578879988668452342176333839),(25,215),(26,1188994835135143942),(27,74960153031569104829669403),(28,16913227900),(29,1581239),(30,8043645209524696244251),(31,14094377074),(32,1117021365481447511),(33,1058472918441672818),(34,2072801),(35,8276094731445308154166524626264086),(36,777458384895057663468281143336),(39,10604134430),(40,1135009922716500082),(41,11812520075),(42,864778000343646272),(43,7626953570371634206016490975977494),(44,8634089641975949262962),(45,7158183480144126230662),(46,9298276029017134923869),(47,123707944304754),(50,4766938253766190357722830500978719),(53,102814874550386),(54,623978001565770236149292228686),(55,8486511197882950475807),(56,136351992373368),(57,129205234262192),(58,1135035759427330109),(59,8670811984541502226546),(63,94018043199622),(64,69823731201488637830693040),(65,36574249060222102396944409),(67,15503646784),(68,9150296712869919252510),(71,1135043453391888462),(72,129758144454795),(74,120409006768272),(75,4766908530817115286564888622915607),(76,11807055747080574738487),(77,2028471242300489109506482273075206),(78,14362820694),(79,123155973562464),(80,127005942538354),(81,7896012694752607789190),(82,1585320400987488281),(83,1099002568523849842),(85,116010826260627),(88,8701708382996231959396763923308599),(90,139103993077948),(93,127008761110662),(98,7869884441453394024628792597020689),(105,616560335115634718378296016975),(106,69521278227975675856035919),(110,136904701657302),(111,1008923974476439630),(114,1135012671697158205),(116,139103993077936),(119,97317382504464),(120,3122240456195116118808366857724225041658363910),(121,138554170474689),(122,36574249087246450819522586),(123,15436283928),(124,963877533245440151),(125,511843170992627857615844104280034456829977),(126,4584366846802286467535990459908150),(127,8523359635190219849843),(130,136904701304946),(131,129207784652987),(136,136904970092658),(138,8265105218154795892800),(143,1053969320357929080),(144,3357676757270472679446),(145,139104127008798),(147,8634085138928023609435),(148,986394981559394438),(152,25577627984503713000143540547558546620623458746374),(153,37783174906860529969733654),(156,6937198168602709920719459677266008),(159,16711999577),(161,8670992131822111547446),(167,14564114486),(168,9335174026811563065458),(174,15772114971),(175,7158178974345475440754),(176,129362183934674533876162586),(178,623987673119747942697870286870),(180,123707273224246),(181,579425760603833660335813566555),(183,856729468851422489244722987090),(184,11437526309087280939033),(185,136904970084545),(190,1053962170041901149),(192,986394433749745817),(195,2213875024314985824278),(196,581902246916498934789236113522),(197,10552596058884471709727),(201,767579347431973995671303151647),(203,9150296712868308394014),(205,203417369329699),(206,12618117929805699014681),(207,1819509227992186914),(209,1751956332824813574),(214,126456052449450),(215,9298280537013198717104),(216,1139540462795399282),(217,1121525515335508162),(219,139103993348314),(221,106695451740485815003176982),(222,12618009843414642122777),(225,1040434330542162090),(229,1058448728715944075),(230,1062966073312542865),(232,2332739577330310856690096788619295),(233,1135033564565086301),(234,129208119943351),(235,3568508561317665567577431767834423411974782986),(236,3793263718511453111298992850067481),(238,12655403249813537955865),(239,12886401088),(247,123159933337714),(253,47521929330456865675567448685990297617),(258,127005942538416),(259,136904701485201),(262,12282388594),(264,12550824050),(265,86747511944776467148570666),(267,102816619585650),(268,15503646870),(272,129208119910514),(281,824242854582894678),(292,8486511197880870289497),(297,1441218405574451217),(299,139102986444914),(304,126454038388760),(309,120409476776089),(311,1121531011081502914),(313,6368961373795883989433495803322417),(314,1121523315976642774),(317,124256760275058),(318,16712007869),(323,37783174906860529969782809),(325,129208119959666),(326,12987070844371909402653),(328,37783396443450693088903193),(329,139102583791803),(339,15168135282),(343,16712024297),(346,75263676015309286953951346),(347,2398342469450127876118),(348,126458870366287),(349,307044495029306098179413598280),(350,9335169514965597626455),(355,3579064714900919279638),(356,453139857702033831046133530646),(358,1134992873239355453),(360,26599578129825671523065878),(361,1040432129908039794),(362,36573216069578322816000014),(367,16711999681),(369,14942407690241203429452),(370,1823976541990764550),(373,117661167575174),(374,1841990940500246534),(377,1787984033285242952),(379,1139539913039519931),(380,11437274089915626496022),(382,41875712459469585054825261708742418511),(385,16711819465),(386,15975628001108501454870),(387,1837523629186318408),(388,1121530462198112440),(389,16980476089),(391,1751918947952836614),(393,15089702383366206349318),(394,14942425704640249831496),(405,76473745578097979885551768),(408,121510599082160),(409,23575307942155871548686342),(410,14315123814493904920648),(411,103367622080973234130591759),(412,1121525515335344295),(413,129207449002171),(414,129207784546474),(415,69822218266651494795665434),(418,14362001467),(420,5801393123738658828442983778082847),(423,981886983817388059),(425,106113408614416),(428,128655344140423),(431,1035952722825101488),(433,436896997912600601),(434,116562259886225),(435,86444911419900391755866126),(436,6937138747480824195424324179132471),(437,3210102802481504575514),(441,129207784661197),(442,1121516168345477234),(443,12470512453668838203410),(444,16711999671),(446,120410819158130),(448,138555176706172),(451,120410684416114),(453,37783396492984790827851801),(457,1581235),(459,15503794321),(461,16980345011),(464,16980345017),(466,981886983951990811),(468,16376160370),(469,1058472918575595655),(477,15201053931985456078873),(478,10588867995857488306198),(482,3579082724898160951313),(492,5111781304270628294481474390442040),(496,623996738956549883844738269240),(504,103366643630194),(508,9187537022178238865602),(509,10552654605134502756383),(520,16644915320),(527,9003006521148272238706),(537,963870386419859479),(545,819734300642762767),(550,995415927595483293),(552,13023797680640209903647),(554,455617246170867498827846647839),(555,3579082729848245289008),(557,1139532215182966941),(562,134155587002482),(563,15201053931985523187737),(574,1121523865799319667),(579,127005405356167),(580,15772180667),(581,12765664862997775466522),(584,1116971880478400527),(586,194620672491619),(587,129208120270962),(588,15705358563),(589,15436898419),(590,15705333875),(593,4021867631413578498082),(600,139104932823197),(618,29319698108435135673352214),(620,127244054745456930695086105),(622,34759975017706603835285526),(625,846825948315481241548315213846),(636,1441281085924712504),(638,1917158),(641,213862125977678),(658,134154512908402),(662,139103993200816),(666,139104933027954),(668,16712114290),(669,64684246675837116960096270),(670,16980549746),(671,9150449851754554531870),(672,1022573837773095336522956595222),(682,238056146214968),(687,6899906522572792053874),(691,103670001262959567227592760),(697,9187460452737296728210),(703,13651153631026661179442),(705,7870515857365382719099762832277538),(708,1842027226129039394),(711,3547451),(712,8707800018041640067128),(714,3285257),(715,15570853990),(723,3514649),(724,3547417),(726,139104597401693),(727,842273746773524594),(730,3383583),(733,1058452578013503664),(734,3514655),(735,3547423),(736,136903292018802),(737,129208187363533),(739,4612122915974116999197),(741,103366643728523),(742,8671010163816297185394),(743,129207314784426),(745,12685074598),(746,129208120131698),(747,12618009843415447429145),(751,2892087),(753,2066283061724846407694),(755,3547447),(757,3416379),(767,3547457),(768,1121530462130888874),(769,1058473471284658290),(776,15705047104),(781,100615582826610),(787,34760196396652087829258262),(788,3514711),(792,3383643),(795,3514715),(802,1589839395187032124),(816,1292661194280861752),(818,3416435),(825,1058472368484376715),(828,12550873242),(829,287236849089221411937397956634),(833,1441187618846343197),(836,136903694671986),(837,9150449853955188408377),(840,3383667),(850,13651113095329869389874),(856,136904365793394),(883,842273745968218226),(901,139104597401788),(909,129207314784395),(916,1597554),(924,117277610869221904951296017),(943,136903292051570),(947,76473745632143924662911090),(949,1139547609419415666),(969,1058472919582457970),(981,1135031908989550671),(986,1666451723256750181),(989,15168151666),(1006,136904701575282),(1011,136903694753906),(1018,14094409842),(1021,2629919),(1022,2398346976348290105366),(1023,9150593972441799458873),(1025,1288079525166702614),(1026,86447346669393529881427990),(1027,842260551895662620),(1030,139102986150002),(1031,3449209),(1032,8707800018039761018936),(1033,8117553796212875288733),(1034,8338910223695510388850),(1038,4464634536726706651192),(1039,12282175635),(1040,8670956105778502656114),(1041,4464580488031405129753),(1042,916113412467674390415538610231),(1045,1022419930287661190),(1047,8338910223695779127410),(1048,3579064711049407315990),(1051,309521584070549424160954171448),(1053,129205166981262),(1054,101167351931015),(1056,10551947485560669921311),(1058,1058439931279917086),(1060,136903694426226),(1063,16443170982),(1064,136355079839911),(1071,3247018808625449869326),(1073,1013416029231218712),(1077,2398346971950243561486),(1079,1049458024417689794),(1082,1139513522008596634),(1085,37783212025555599678210098),(1086,3514721),(1087,1589839392301080632),(1089,3449143),(1091,75264192524140601371189414),(1092,1040455773099319430),(1097,37783211917454912755327005),(1100,15939103901042480971832),(1103,9150548930945954291766),(1104,3383607),(1105,36574286156372784414244886),(1106,4464634531777360658488),(1107,37783174906860530037088278),(1110,284752808613717738307371589654),(1112,3449175),(1115,3383639),(1116,309521584070549423609117614102),(1118,819735405792378934),(1119,36574249204354882658844697),(1121,1139532216458084546),(1122,9150593984536427307062),(1124,3416445),(1131,129205167063206),(1132,11806479223652350386231),(1133,12953551032),(1136,103366643630131),(1138,3416411),(1139,7896075761092322623542),(1140,136903157948561),(1142,1135044010932404326),(1143,12765664863547799822362),(1145,792356586808465621361402019936),(1146,127005875323022),(1147,15436333086),(1149,15704768542),(1151,1121523315909263513),(1153,15503745190),(1154,2398328957551734079502),(1155,136904835317790),(1156,15436791894),(1157,80273610948686),(1158,986394433817034909),(1160,136355281420464),(1162,14564270256),(1163,1135030266030686301),(1164,3039553),(1165,8265123215508995792923),(1168,86749614864629408065093692),(1169,1292596872448065618),(1174,9298275992726473170974),(1175,74960485185550224135405628),(1179,1135026959375114318),(1182,129207784136843),(1183,1062972671053398160),(1191,1139539913911894204),(1197,16980476124),(1199,981904030141407387),(1200,136354878693581),(1203,136903694672038),(1204,1396207697464320022),(1205,128653061644312),(1208,1121520016837673154),(1210,16712007896),(1211,13872496542762007986201),(1212,113643639274792352479641625),(1213,450663672846461077905457012762),(1214,13651613032275862511698),(1220,1292581477406097430),(1221,29319808829440772280672285),(1223,1288077324264357913),(1227,106664910069898),(1229,1135009921911193679),(1234,4464634536726975143992),(1236,136904701509808),(1237,4462672391594907445082475408384022),(1238,3579064714900986707990),(1239,37782289539703984942719001),(1241,3579064710499651502097),(1243,3579060201952221806617),(1244,12765709902292852490266),(1245,3579082731499056414794),(1251,2066283061724846440470),(1252,3247018808627060531226),(1255,4612208495364301086808),(1257,157239759593494),(1258,15772115098),(1259,37783175050993312446734415),(1260,1116992773347090489),(1265,1288077325875011610),(1267,120409074057355),(1269,1040455771018903687),(1277,1441218405574606873),(1279,129206375022737),(1285,129758144512075),(1289,1585320401054588943),(1290,37783396411922745173434393),(1293,864776895597092923),(1294,1044956624149086402),(1299,15436562490),(1301,1135035764461805769),(1305,123617277192009961460531234),(1307,9187523507529656582328),(1308,1022417731398590602),(1309,139104597278925),(1317,1121524412534538294),(1318,1585333595798208599),(1319,36574286205931623916429337),(1320,3394610782210705539094),(1321,37783396492986989851140125),(1325,1139544860908806301),(1326,139103993299149),(1329,963857191877664907),(1330,856757873700763987041237721114),(1331,12618117929806504124441),(1332,1288072926217814033),(1335,10589367913558135283737),(1336,37783396497488939070218296),(1337,284752808613717738307371589657),(1338,9335174026810556432462),(1339,940931153109909574209830920251),(1340,12765709898993713274909),(1341,16980467932),(1343,1585335794821455960),(1345,235851754438736),(1346,3579060207452397232153),(1351,15975938820410081550392),(1357,127008761233591),(1359,4612208489316651565116),(1360,36573585126071831024336951),(1362,16711999704),(1363,104576695600647841765384221),(1364,1585335794821431325),(1366,12550750362),(1367,15436873824),(1368,139103993274569),(1369,75264635291046463315312792),(1370,1008923976825790611),(1373,37782289463144991978414102),(1377,12282282134),(1381,37783175050993312446734358),(1384,1121515617918664857),(1386,128653330079772),(1387,1441220604597854264),(1388,1441220604597854256),(1390,139104597278907),(1393,136904701575352),(1395,136903694917815),(1396,103366643867802),(1398,12617969311018599497743),(1405,1121530462130856089),(1407,70125962426643834552836167),(1412,11141259406),(1415,4464634536726975152184),(1418,55917431253058330896359446),(1419,1288077325875011598),(1421,120409946644614),(1422,571996609764109550677930729494),(1426,1585333595798167632),(1428,16913350780),(1429,12618090910408166268950),(1430,12618090910408166268998),(1431,37783396492985339442855992),(1432,708177872841491411419981119575),(1435,139104932823228),(1443,12617964804669589348383),(1447,15704965174),(1449,129205167079578),(1454,12282175623),(1456,15436529718),(1459,873796744135131270),(1463,2398324453952106733582),(1467,127005942538390),(1469,76473561110659443088392348),(1476,1878064273109434418),(1480,102816619372694),(1482,12617969311018801094687),(1486,100617260572807),(1489,138554170474672),(1491,12953542809),(1492,1040455773099180166),(1495,12550873258),(1497,995415378779332754),(1498,1121524414950457434),(1499,309521584070549423609721593878),(1509,1058470171877269642),(1510,129207784521915),(1512,127008761053319),(1515,206716307021912),(1517,134703195054263),(1518,128655344140454),(1522,1117015867252736089),(1527,1116998272919207993),(1529,238046347968526),(1533,16443596987),(1535,1008925627905581208),(1539,101167351980179),(1545,11806974659751722885176),(1546,12802603403636021887036),(1547,37783396492990288788676637),(1548,136905574113464),(1550,8043744286519219970071),(1552,136904768413846),(1553,1044962122311319752),(1556,15237447501882203758617),(1562,309521584070549423607439925273),(1563,9150566931049000927325),(1565,9150404784419448447030),(1567,1121523315976618184),(1569,102816283967549),(1570,3210102802481504575502),(1575,127005942538418),(1577,8080547705428643233947),(1579,11437499272096421175318),(1586,16980582593),(1587,3039519),(1590,15436824666),(1598,1116998272918601785),(1602,1441187618913443865),(1604,2398346975798534291481),(1608,123705326419996),(1609,26296534905579585715617823),(1611,15705227350),(1613,6040436766),(1616,129207784661131),(1620,129204428611723),(1621,129207784308875),(1626,101167352119431),(1633,1121530462734844057),(1640,1008926177661296793),(1657,1134992874514653262),(1659,64684320575458384909893778),(1667,869278292845461520),(1669,10552519480646496935958),(1672,1139531115671339196),(1674,9150548933144977547322),(1675,8043618171438351753274),(1677,8634040080387332194393),(1679,9150593984536695742522),(1683,1035907084434268175),(1684,16913318012),(1690,15705309280),(1693,86445059002895919177457742),(1694,981871590654828571),(1698,34760196392146838866862102),(1707,15436611648),(1712,16644882552),(1718,15704997946),(1723,3394610782212584628246),(1724,1950127362490720304),(1725,571996609764109550677863374870),(1726,126458467663951),(1730,15705260122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd54026c87d0149 0x11fc0dd89a4810b 0xd1c1a5885e811b 0x5c2054c451014a) (w 0x5f40d0847f0bbe 0x7dc149816717ba 0xcd425681a2815f 0x154c17a8017037e)) (q (w 0x19d40818171149a 0x22dc2d485e70c7e 0x33c0ce89ad0c56 0x4bc47040b3849e) (w 0x171c3a886e5005e 0x103c38e824b114e 0x1e7c06584690f46 0x28ac61140b98066))) (q (q (w 0x114019849d09fa 0x1b140658bb68183 0x7dc3b488931922 0x1c0c3d7848f0a22) (w 0x11a43d0837108da 0x23c3d680330f3e 0x89c2ac40c9808a 0x170c0648971146e)) (q (w 0x642064c77d0182 0x1e8423888e903ee 0x3243d187af139e 0x142c27789750796) (w 0x2f6c2ae40d18606 0x2743c080d784b6 0x1572071c0330042 0x1d7c29c84230cf2)))) (q (q (q (w 0x2b5c341844681d7 0xbcc2c4863b04a2 0x16d419385f5060e 0x32c09088031aee) (w 0x1404552824881db 0xcc5f283cb01be 0x1f2c01b83fa81bf 0xcc04e83dd131e)) (q (w 0x4841a684e2806f 0x1f2c3d688b106e2 0xdc1ee80cb0b72 0x2740448d1508d2) (w 0xde06f846d0066 0x30c5318b670591 0xa14366833f034e 0x1b1435f811d0a02))) (q (q (w 0xdc36186c90daa 0x11a4022803b000a 0xcc04e80891a2a 0xdaa01bc0df08da) (w 0xdc408e8121069a 0x2092089c7cb0f5a 0x1b2436a884118ce 0x227c219811307ba)) (q (w 0x345404e8089006e 0x37c236804508d2 0x71c0e140378066 0xcc64b89090243) (w 0x4846b0412b8412 0x346a096c2090822 0x140427f86cd0242 0x4ac09683dd0d8a))))) (q (q (q (q (w 0x20aa090c0330412 0x41c4ea80270756 0x35841b889af0dea 0xf743e587f70822) (w 0x248a013c0330042 0x346c083818b0926 0x1b141b8852b09fe 0x9c36986c90daa)) (q (w 0x48444f80210112 0x11a42368045006e 0x38a013c03301be 0x61a01bc0270796) (w 0x474044c455039e 0x289c392828501da 0x23b40d387710fb6 0xec02284770a02))) (q (q (w 0x22407640e38196 0x1ebc3a88769050a 0x38c1d287a50e3a 0x11b4022847706e2) (w 0x226065803b08d2 0x2243d08ae31af9 0x11a44ba825b12ce 0x38e48389748113)) (q (w 0x3e412040ed88da 0xcc12d80d70412 0x35e06f846d0796 0x22207cc2af0181) (w 0x37c1e580ed01ae 0xdc1e883db004e 0x4742638a268113 0x3b6472848a81af)))) (q (q (q (w 0x263c1b585b7069a 0x292c5da837101ae 0x12bc0e840d78a02 0xdc410087a706d6) (w 0x1e843a88737098e 0xabc26780d7074a 0x35e4ba846908da 0x4860e38bfb0c01)) (q (w 0x38c06b8975055e 0x9c01b808908da 0x1b3201bc3cb01be 0xdc3628501154a) (w 0x3582013c3cb004e 0x242201bc411005a 0xe92044cc97005a 0x7e46448b6f1a4e))) (q (q (w 0xd7c0b4828503da 0x44402f8d57144e 0x13f43f386890242 0xf7401b87dd1a52) (w 0x13c022848f0796 0xcc234808908da 0x1b3401686ce8113 0x224362850109fe)) (q (w 0x9e01380df08d2 0x11d2044c15d131d 0x75448440d78066 0xcc06fc09d192e) (w 0x4ae0118d608223 0x296c0fe85290d49 0x10a402e86f510ea 0x189c6a288050216)))))) (q (q (q (q (q (w 0x32c2df898f0cca 0x4e4389862b0c4a 0xcc3eb87cb0256 0x75a096c0270222) (w 0x5162ff85bf0b52 0x29441886490232 0x74c50a8d28828f 0x289c6ab81b70293)) (q (w 0x35c011849b09fa 0x72a0aac12d0076 0x126c27e8bcb0412 0x5560aa80d70046) (w 0xed408d81450c55 0xdc406588bf04aa 0x1f0404f87090ede 0x4b40aa87230f9e))) (q (q (w 0x4b601381110076 0x5163d683630e25 0x127427e82d91535 0x204445b84f3076e) (w 0x2520aac2550776 0x165c225845306ca 0x9fc26184ab0af2 0x17fc40789fb0aa6)) (q (w 0x207432486430a52 0x5541aa80a5135a 0xd8c3a8415984aa 0xe459782850df6) (w 0x56612a847102b2 0x9fc2bc841d15d1 0x192429485ff13f6 0x5541aa80a5103a)))) (q (q (q (w 0x11c40a2815904aa 0xd42ca85a082ab 0xedc04980b70032 0xab40808103076a) (w 0x17fc2d488b70872 0x19fc33a8b0f103a 0xe44bc852b0b8e 0x11c40a2825502aa)) (q (w 0x32c10c88f68033 0x4b423880190186 0x77a00cc0270222 0x130c57f40358076) (w 0x18ac33f83b70aa6 0x32c12a81a7060a 0x1c243eb87a3155e 0x4b423880350032))) (q (q (w 0x5200cc0270222 0x21d414981fd17de 0x278c401810b0ec2 0x189c2df86f500ba) (w 0x1c4c067862b1316 0x1cac3a3812b0272 0x8401387cb0fc2 0xeea00ac0330032)) (q (w 0x315c0a388a106aa 0x1db401e88be80bb 0x24e28080d4807b 0x2d840db824f07b2) (w 0x35c011849b09fa 0x5600c8027002a 0x16942df81d70229 0x150431587570bea))))) (q (q (q (q (w 0xda41c5811d0236 0x22fc5278433049e 0x1c243eb873d06e2 0x1c8c3e787c1013e) (w 0x640108027002a 0x2a43d640158066 0x26da05bc7470e26 0x1b6c397810d09aa)) (q (w 0x1be446d829b051e 0x91c1278bef0e6e 0x5423880b70866 0x9c01980190042) (w 0x1cdc02e875081ab 0x9c1b187a50e3a 0x17601984330042 0x43639780a90ea1))) (q (q (w 0x207436d835b06a5 0x3a401c8c3b182e 0x1cc427f874303ee 0x3c423f40e98e6e) (w 0x169c43e801f014a 0x1c742f285e30232 0x315c10080830f4a 0x43407480a914e6)) (q (w 0x11c405b843300ba 0xcc00c8021002a 0x17f202ec0d5004e 0x13cc04c8811010a) (w 0xbec0ee81bc8107 0x35ec27e408585b2 0x127414b8d11010a 0x2e2074c77d0106)))) (q (q (q (w 0x3a401c8b2f04fe 0x2dc21983630e6e 0x64010801508e2 0x17406a80270066) (w 0x3c60fb85ba81d3 0x1cd439884ff0e86 0x7f401741118e6e 0xa4c1f0813b121a)) (q (w 0x444054871d0ed2 0x9c02e826701d2 0x103c01980190042 0x1792017c0d5002a) (w 0x29cc62b8347009a 0xe426c85f8809b 0x1bf202ec0831826 0x13437d805d01e2))) (q (q (w 0x1be4380870311f6 0x9c05b80d5005e 0x5423884330042 0x178a017c0190066) (w 0x176539820106a2 0x17d44bc84f90229 0x62c2dc85b5101e 0x1e8c127805d0eae)) (q (w 0x1c243eb873d1a6a 0x542388433005e 0xcc01380190042 0x6643f8a7e802b) (w 0x125c017c2d31029 0xcc0f78d610822 0x35600a81ee80bb 0x2442074c25503b1))))))) (q (q (q (q (q (q (w 0xd5405286490aaa 0x6dc27984971022 0x2ecc1d040a584aa 0x13f416980a1007e) (w 0x2860138033014a 0xbe24b8033005d 0x1d443d789371429 0x3c60a48a26814b)) (q (w 0xbc6c2816b1651 0xcc04e80a101e2 0x325c01789088223 0x69440341158066) (w 0x72c51c85af0dce 0x5ac6c2412b842e 0x1442e3812b09fa 0x44441781150142))) (q (q (w 0x17406a803504aa 0x14600a80270066 0x8bc24b89eb01f9 0x27441082170f02) (w 0x5143de405d8066 0x325c02e89088143 0xe444d2405d8066 0xbb43108377071e)) (q (w 0x45c53383b7003e 0x263c0ab88b70232 0x51c1aa8a6f0776 0x3a43d2871d0ea2) (w 0x95402e80cb06c6 0x11c401a804f0142 0x9c0198051081e 0x8845574035802a)))) (q (q (q (w 0xd600a80351a6a 0x6da028c4971639 0x10446b0805d892e 0x1f2c3b080190fee) (w 0xd44ec8015004e 0x35ec16c80b28143 0x289c06784970167 0xcc010872f0eb2)) (q (w 0x1cdc0a181b681fb 0x9c01980210106 0x1f8c06780b28107 0x1d2405280f10f56) (w 0x9c07e80190106 0xbaa052c0330042 0x1c24b8d7b010a 0x1cec28080cf0f8a))) (q (q (w 0x5401380a50f42 0xd44ec80330042 0xdb461440858142 0x23623f808d0c7e) (w 0x296214880d02f9 0x2d3c05280cf0119 0x36146b680191652 0x9c4ec80a1010a)) (q (w 0xcc01a8021002a 0x1eec02182b2810b 0x10e24b81f70726 0x208a050c7771ac2) (w 0x4c2052c4ab0966 0x40c11c847f002e 0x4642d485e70c7e 0x2724542862b116e))))) (q (q (q (q (w 0xa2c46d4017837a 0x2fbc39b85010e82 0xd400a8247049e 0x140402187408167) (w 0xaea078c7310e6e 0x29fc5eb897705ea 0x18fc33a810308fe 0x26b431588b70b52)) (q (w 0x2d2081c0cf037a 0x9a44dc40b5853a 0x13bc1a682370ade 0x1e9c2f386311192) (w 0x192431f86410a1a 0xa4453f84c30956 0x7dc05a8d2903a6 0x40c16c80511aae))) (q (q (w 0xcc01080cf01fa 0x140402187c481fb 0x3c407e87a10eda 0x5401380a10166) (w 0x2ca2050c085006a 0x93c04680af085e 0x10445a78611019e 0x21405080d51b0a)) (q (w 0xd40108015004e 0x29fc07d40858066 0x17e42fe880f10fa 0x2be24b82a68143) (w 0x28460940b39ac2 0x276401380830e52 0xd400a80850166 0x140405787c48107)))) (q (q (q (w 0x5404180a18f42 0xa5c1f84083810a 0x5f421781251652 0x10445a780cf011a) (w 0x276404180d51b0a 0xd40108015004e 0x1cc2041c0850066 0x5407840d591ce)) (q (w 0x1da078c083006a 0x7bc6ab81f70ce6 0x93c08182d900a2 0x9c05980f1019e) (w 0xcc01a8021002a 0x35203bc083010a 0x1fda059c731024e 0x3563bb8293024e))) (q (q (w 0x10bc30882931651 0x33c06a824f011a 0x5401380770166 0x21401980350042) (w 0x5405040778106 0x1de04280771b0a 0x5c400381a10b99 0xb640ce862b0bce)) (q (w 0x840678aaf00a2 0x34d439e824f0066 0x5401380770fae 0x220c0b84077806a) (w 0x62c0f285b90342 0x1cda041c1c703ee 0x13c019802106c6 0x2943d3408588e2)))))) (q (q (q (q (q (w 0x28612782d900a2 0x404018813d08fd 0x22dc2df85a90c7e 0x272442f80170c56) (w 0x175a00bc24f037a 0x22dc08c801f0136 0x29bc23389e3162e 0x51c1aa82ef065a)) (q (w 0x12dc5ee4031849e 0x18440fb825701e6 0x13f458e810d0062 0x284046842905b2) (w 0x103c3d2871d002e 0x2dc127804f0152 0x1dc2388433010a 0x5401980350042))) (q (q (w 0x14f456e4017804e 0x33cc097806a8063 0x23421480170062 0x2dc04280a9049e) (w 0x8400a8027009e 0xcc03b84710866 0xe5c16b4017806a 0x1a42ea86a906fa)) (q (w 0x14416c837310be 0x93c69a8aaf092e 0x1f5c39e87a30e12 0x11c421980170f12) (w 0x8400a802700ee 0x8200ac033006a 0x1d8200bc03301be 0x32c2df88030112)))) (q (q (q (w 0x1f2c09c87130c56 0xd601e86fc8063 0x1b6a01ec1df17dd 0x1cec37c8749186a) (w 0x95401e405182d2 0x2cac4bc87cc807b 0x1d5203bc62b0cfe 0x2cc414280859172)) (q (w 0x77a01ac0350552 0x16fc01a84891826 0x11401e80770bfe 0x11a423680170062) (w 0xec0198027002a 0x23660986fa8113 0x2cbc33f82850bfe 0x1c0437e819712f2))) (q (q (w 0xec04480cb0e2a 0x11a4019803100a2 0x5400b846d008a 0x2bb41d24089804e) (w 0x3a44c78157116e 0x355c0278a6f08ce 0x123c0138b610076 0x286234802d08da)) (q (w 0x358405080cb009d 0x11b42348089005a 0x1bf2044c015002e 0x33c01a84f90316) (w 0x2145984035849e 0x2140fb88d6810b 0x315c0b881a1006a 0x1dc2ff85bf0bce))))) (q (q (q (q (w 0x11a40198031049e 0x224067846d008a 0xc60138015002e 0x22dc0c583370749) (w 0x29bc233898f02ae 0x11b42478027009e 0x342a01ac469019e 0x289c0bf85110cc2)) (q (w 0x355c027808303ee 0xb46b0824f006a 0x5c04480cf0062 0x11b42478469004e) (w 0xf445c4031802a 0x1a444be8a9a806b 0x325a03bc67505b2 0xd459440838066))) (q (q (w 0x23ea01ac4111b0a 0xd601a80858196 0x3614594824f1171 0xd401d843300a2) (w 0x11423480330822 0x54018808308da 0x542348036806b 0x2aec6b64037806a)) (q (w 0x23ec594861102be 0x11a402280051b0a 0x64a028c46d00b2 0x263c4508d6d0216) (w 0x184453783bb1576 0x5a46c28b29009e 0x11a4247803d00a2 0x20c01b80450e52)))) (q (q (q (w 0x11b401a8059004e 0x20c0428031002a 0xd600a846d0062 0x6842df89d303d1) (w 0x3cc26188231132 0x1145a7824f03ee 0x9c0188083006e 0xcc01a803b0866)) (q (w 0xc447d801508da 0x276200ac01508da 0x15440fe8247189e 0x22dc33286750afe) (w 0xdc4595852b0c4a 0x1b4c28086cd005a 0x1dc2a840318d92 0x1b345bb8247106e))) (q (q (w 0x9c1b885010a56 0x1b5401986c70da6 0xb41304035802a 0xc40618433006a) (w 0x35c02286d50d8a 0xcc36380270d92 0x1a4a018c0150d7e 0x29a40d380631612)) (q (w 0x9c03783bd02ae 0x5436580330d8e 0x11445098156806b 0x15c1da4037877a) (w 0xf640788831162 0x9c01b80350d75 0x1b1435c80330d8e 0x5401884690d96)))))))) (q (q (q (q (q (q (q (w 0x1ae45bb806e806b 0xcc23484330186 0x13cc18580150d8a 0x2dda028c0350062) (w 0x15e019806f048e 0x19fc02cca8f0d79 0x15c5978551050a 0x1b4c36180270a56)) (q (w 0x8840374057802a 0x14401c80570066 0x1b1401a80c30866 0xcc35c803108d2) (w 0x1b32018c0150d7e 0xd636285010046 0x11c40db849704c1 0x5401880350d8a))) (q (q (w 0x140401786cc80a3 0xc401a84710d8a 0xd54541402f802a 0x15e04c88110bfa) (w 0x29fc00c80590c91 0xbc5f780510daa 0x11b423886cb0d92 0x1b0c01386bf0062)) (q (w 0xbe05a8019802a 0x18944728a7910c5 0x1b3401683711656 0x1ae421984750a02) (w 0xec01986c7004e 0xbc36486d50032 0x10c3664031802a 0x6401880350a02)))) (q (q (q (w 0xd6c6834031802a 0x1b4c2288483051a 0x1b5435c803b0d76 0xc423484710d96) (w 0x6401986c7004e 0x543628015005e 0x54362801512d6 0x2ffc0558572802b)) (q (w 0xcc34485c104b6 0x125c69a4019802a 0x156c1be886e805f 0x14e42e0825b17fe) (w 0xcc082878d0d12 0x17a018c469002a 0xcc1ba404382d2 0x102433c830880a3))) (q (q (w 0x3ac3af839d0846 0x11a400a80330a72 0x1d54565876280b3 0x8640518c4e80bf) (w 0x11c170831280ef 0x2484458863f076e 0x5401385b90b6a 0x2160a680d68107)) (q (w 0x1dc51384dd18d9 0x9c042800504b6 0x274065814d002a 0x2ac44a740778066) (w 0x5403b80508113 0x263c08d81d680ef 0x17fc2df85a90496 0x1cbc3a587190eb2))))) (q (q (q (q (w 0x32c59584dd0c56 0x16f42fa81d68143 0x179445081190b4e 0x92c1008c57138e) (w 0x1f0c3b6873b0eaa 0x28606580a10e42 0x53a051c9690609 0x14942ae81fd05f2)) (q (w 0x22c41da836d007e 0x5429c80271106 0x2ca458a8d84814b 0xb460c86111ada) (w 0xa142fc82a88157 0x34a451380a50496 0x11402180ab1aae 0x32c00a8539010a))) (q (q (w 0xcc04e80770142 0x2ebc60c4043804e 0x10c07c81c717f6 0x41a03bc015010a) (w 0x21407c80770936 0x48203bc043002a 0x1ac424c8b5312be 0x28601982110ebe)) (q (w 0x214050848d0fb9 0x10e00a804300ee 0x1da203bc3790029 0x4cc3ab40ab8172) (w 0xe405580a90ede 0x9f44ba8089029e 0x11a400a8027098e 0xcc04e80cb0086)))) (q (q (q (w 0x25d424e82748113 0x5403b84c70112 0x11f406e40898066 0x54054c033098e) (w 0x7e465a40898112 0x8b40c8820b0022 0x2b9c1d3854504b6 0xb8419940ab802a)) (q (w 0x24fc1aa807b150a 0x2ac2e981e10a1e 0x45c213815709c2 0x61c08580830232) (w 0x1e94065814d0382 0xa1465087a70e3a 0x126c1b98a750072 0x2abc1b1877d09fa))) (q (q (w 0x355c019890908d2 0xe8c12d80430112 0x2ae00a8ae7073a 0x17640e7825103e5) (w 0x248418a81870ffa 0x21ac03d82dd0106 0x18c03c885f02ae 0x139c2838cb503ce)) (q (w 0x9c26582d70156 0x1c743d280cb029a 0xe41428ca10f4e 0x13f424d837314ea) (w 0x11a455783630efa 0x2246ab80331212 0x1e600a825b0086 0x14a42a280d10811)))))) (q (q (q (q (q (w 0x1e44ba81af0ab6 0x126c1b98a7504b6 0xd8c3be84fd002a 0xcc4848469155e) (w 0xa1c39b80430112 0xdcc53a8039144e 0x1df427e80150936 0x24242348aaf06c6)) (q (w 0x10c0448d570066 0x27542128bcc80f3 0x126c27e807900f7 0xe203cc0430112) (w 0x106c56b8d3b101a 0x92c01f85f90b72 0x2d3c2ad80a506c6 0xabc3088d6d1a6a))) (q (q (w 0x5429c801b0062 0x1e40218469029a 0xcc04e80cb094e 0xc603c804300b2) (w 0x83412d838719ed 0x20e00a80330b82 0x1cdc05285f91909 0xa14065814d0106)) (q (w 0xd8c3be81510072 0xcc4848469155e 0x1d42041c4fd002a 0x355c1b1808300b2) (w 0x1e40188909155e 0xc6019804308d2 0x1be4219824b0099 0x2a41bc87090df6)))) (q (q (q (w 0x23ec483897507f2 0xcc3828015004e 0x1bf401187030e02 0x1f12021c0310046) (w 0x160a026c50113ae 0x1474187800304d2 0x31c06684af0096 0x2cb44dd88ef0bae)) (q (w 0x326c3d383711656 0x23243da804d0e3a 0x17fc45b86310d22 0x11fc324863f0c82) (w 0x27c0db81d31a52 0x13f46ab846d08e2 0xc401388f71212 0xe01980430936))) (q (q (w 0x5401981050041 0x12e08280148087 0x102415681ed1229 0xfc052839d0bf2) (w 0x25d42ad80cf0496 0x6c1578611169e 0x11b402180330a72 0xc0258015009e)) (q (w 0x28ec15a403f8062 0x2cdc29c83a90066 0x1c2c1128ab28087 0x5429c80330086) (w 0x29dc067814e8087 0x190c2ff88c9014a 0x74c23f86490c82 0x28451380431a52))))) (q (q (q (q (w 0x11b42388aaf0032 0x23dc48484fd1aae 0x540138033007e 0xfe2001c0030062) (w 0x3e423680e3120e 0xcc131832a8033 0x17c3ab4031802a 0xc16f8014807f)) (q (w 0x53c05881608087 0x245c01f855d1a7a 0x7dc14d828f0456 0x98c010802711b6) (w 0xcc2198031002a 0x189c3d0403f8076 0x34a402681d3019e 0xc401f809f16c2))) (q (q (w 0xc01d8021004e 0x1b2018c0430066 0x71c46d829b01a6 0x31940fb81ad04c6) (w 0xc423884fd155e 0xc01d8015004e 0xad446d40318086 0x14e41318bff0752)) (q (w 0xc00a80330fce 0xdf4292403b8062 0xe4c48a8409007f 0xec0fb87e70a72) (w 0xc00a80330062 0x540b980f88063 0x47a01dc0310006 0x5cc27e402d805a)))) (q (q (q (w 0x11a4247803b005a 0xc00a854b0062 0x30c61084328007 0x1aea016c0150066) (w 0x131c016803700ee 0xcc3638015004e 0xc36280350d72 0xc07b80030d96)) (q (w 0x9c00d896a804f 0x3dc00186c5002a 0x6cc00a401b8006 0x1b3427f86cf0d86) (w 0xc00d86c50a02 0x4dc0d480108007 0x1c44ea883b026a 0x42c55640118912))) (q (q (w 0x9ca00ac1c702a6 0x3bc4d4401b8546 0x9e381835506b6 0xef40fc8a690d39) (w 0x8644cb80c300a6 0xcc04e8d1f0ea2 0xb600181a71206 0x4602083d50021)) (q (w 0xc1048259189d 0x21aa016c02d0063 0x7ac01c8063050a 0x14c0e4870b03da) (w 0x265c42785d30186 0x69c48180030432 0xcc5ae8ba9093a 0x1d5a01ac1a70006))))))) (q (q (q (q (q (q (w 0xd40168d3503aa 0x8c0198475010e 0x42c4bd8c52805b 0x1cdc0e389d50e6a) (w 0x67c14087388077 0x55c06c82e5061e 0x19242ff85bf04a6 0x26cc24181170232)) (q (w 0x1cfc221869b06b6 0x2b2021c7370e2e 0x89c10e83ad083a 0x12e1bf8003017e) (w 0x1b6c2968c170071 0x12c08481750116 0x27fc16b88bd017e 0x7e41cb84871952))) (q (q (w 0xcc01080030086 0xb1c0618735029e 0x1cc439b803b0e5e 0x1d1c39e88c5169e) (w 0xb4010802308ea 0xdc3a8403b8066 0x1b92025c0db1a3e 0x42c0a08bd100b6)) (q (w 0x293424e81ed04fe 0x13e415682a902a6 0xf42fc85b90c86 0xdc3be87ad18fa) (w 0x166019802101b6 0x2c944588347076d 0x184400a84510b72 0x4402c87770ed2)))) (q (q (q (w 0xec06d802308ea 0x166019802d0042 0x6c02dcad90071 0x10a42f585f5057a) (w 0x178c1e285b70b6a 0x36c24886b3162e 0xf543d687e10402 0x1ddc15b86f502ea)) (q (w 0xc02083d5099e 0x80406d802308ea 0xb401080590096 0xcca00dc03b0066) (w 0x4641568b2500fa 0x17e4321801f022e 0x14ec01e88ad138e 0xdc38e87ad18fa))) (q (q (w 0x7e100802101b6 0x1da422882d11649 0x12c00d801f0eee 0xec06d802300b2) (w 0x6e019802d0042 0x5401ec7fb09f1 0x22842fa8098802b 0x1d5c4538c570072)) (q (w 0x1dbc3ff8d35002a 0xec06d801b0fae 0xcc23a802d0042 0x4fc16340158046) (w 0x84397875101b6 0xdb4409401b8066 0x18fc55483b50dca 0x16e42da80391162))))) (q (q (q (q (w 0x62c17b833b0636 0xee24e8c3e805b 0xdc3be8ad1005a 0x2a941e58405029e) (w 0xb601980210006 0xb2025c14f1549 0x8400d804b01b6 0x21a00dc03306f2)) (q (w 0x8c0198475006a 0x12c06d8036805b 0xcc00d8345027e 0x256c0628038806b) (w 0x13d428181ed0d46 0xcc2538081040e 0x133c1fe84050f4a 0x4fc001877d15a2))) (q (q (w 0xadc3728405089a 0x2a941a280db0402 0x1df4011803308ea 0x2a94202803b0006) (w 0xb401a87690e6e 0xcc23a80030036 0x84a00dc0150046 0x1cf458b82850402)) (q (w 0x221c03487570072 0x7040e3895b04ca 0x13d40f684bf0d52 0x20419c82070b9e) (w 0x10141fe8ad1143a 0x1e8c69a84c7154a 0x6c3d9876f0f12 0xcc23a8003002a)))) (q (q (q (w 0x16b449640158046 0x21f42a88a4d0a52 0x13e42fc85fd101e 0xf5437e80310a7e) (w 0x8c01987050e26 0xe4142887a8037 0x1c2c27781fd125a 0x213c2e98091189e)) (q (w 0x2ea4249899704b2 0x1c0400181a716ba 0xb601186fb0066 0xf5447d812300ad) (w 0xe2018c0330e0a 0x1be4018892d14e2 0x6c37d802d0a7e 0x23ec37e871307aa))) (q (q (w 0x6e01980230e0a 0x21142ff8a7b00b5 0x2042e7864903da 0xff45688483143a) (w 0x241c55283cb080a 0x23ec384801b004e 0x11d400a87010dfa 0x5601180030066)) (q (w 0xcc04e82331721 0x43c528401b8006 0x9e01e818a8047 0x82016c45b0961) (w 0xa00dc0330036 0x1ec5134031932e 0x1fc27640358936 0xc4007c00f0582)))))) (q (q (q (q (q (w 0x3284001803b96ba 0xf5400f8b60807b 0xd401e8d571ac2 0x53423a8ca10036) (w 0x2abc00a849b0066 0x132c137401b802a 0x99456885610aba 0xd6001877d003f)) (q (w 0x3a00fc01f0005 0xdcc00f40098012 0x11d465080090036 0x5424d8033029a) (w 0x58c48b8028801f 0x32ac27381ed09de 0xcc23a80030392 0x6c17e890a8037))) (q (q (w 0x5424d81b7103e 0xc5ae8033013a 0x6e00a849b007a 0x24c3d68c7d07b1) (w 0xcc23a800b036e 0x2abc00a849b0036 0x11c447b401b802a 0x3c00a801b0053)) (q (w 0x242c0e4833c8037 0x13415c403d806a 0x88c57d83cb007a 0x39c1c08241180e) (w 0x274001825f16ba 0x126c0db803308ea 0x13d450589ba807b 0x1e8401a893706e2)))) (q (q (q (w 0x27424d81b70126 0xf40058aaf0066 0x6c019801508ea 0x3e00a800f0052) (w 0x126c007807b020d 0x36c26e400f802a 0x3c00a84fc8037 0x560c18002801f)) (q (w 0x2f2c104893d16a5 0x23fc29f402988d2 0x21043b14035848e 0x1d240c587cd0e92) (w 0x1cec55386da807b 0x2e242db404b82d2 0x8fc1a4849303fa 0x69c12c82190176))) (q (q (w 0x1143d78003000a 0x266c556404d801e 0xd3424581650216 0x16e447288b10772) (w 0x1d2401e80db0b6e 0x11a402287af009a 0xf600b8371001e 0x14740318bf30cd5)) (q (w 0x8fc0e481fd11ea 0x9644cb84930186 0x69c4818ba91586 0x3c00280030066) (w 0x8a026c01706e2 0x1d1c37a8c3701b6 0x12c1a88b468047 0x16fc314863706ce))))) (q (q (q (q (w 0x14ac28b866b0cd2 0x3b2025c3710046 0x27542db834d0216 0x12443b08a69188a) (w 0x15e06d83710d66 0x18a458b83510771 0x16633586690b7e 0x19402b852b0a2e)) (q (w 0x12c00a816901b6 0xdc400784690926 0x15e026803d002e 0x345c171801b0db5) (w 0x23ba00dc435086e 0x1254326801b182a 0x12c1a780e5093e 0x1d8200dc3710046))) (q (q (w 0x162011c0db0226 0x7c4519404b81b6 0x1a7403482d5120a 0x1d2c345864f002a) (w 0x66c28b8825092a 0x8c295804b0f6a 0x41c00d816901b6 0x11a4022803300ae)) (q (w 0x129c00b8371001e 0x56026803d099e 0xc00a84031549 0x5e41664015801e) (w 0x130c263808f125e 0xc00a87690192 0x56026800f008a 0x1601980051111)))) (q (q (q (w 0x35b428381a101fd 0x93445385911146 0x130c0028b4f01b6 0x184420880c10a56) (w 0x5424e80f91652 0x3c022848f0066 0x32ac01d4015802e 0xa1412c845503da)) (q (w 0x126c0018029144e 0x13f46ab80451a52 0x1b6a00dc00f002a 0x294c07a802382d2) (w 0x19ec0114029850a 0x99466185291126 0x47414280291ac2 0x355c00d8107144e))) (q (q (w 0x5424d84fd1a52 0x114234800306e2 0x2b6200ac017001e 0x14ac3aa85191232) (w 0x1f2c2e581fd03da 0x313c10285d30926 0x69c0028379132e 0x1e143b6800304b2)) (q (w 0x14043e280450f9a 0x6e00784690f42 0x8e45380270ea9 0x91c12688ff0f95) (w 0x6c39d8c1d0046 0x1e843e685010f8a 0xcc00a876d1b0a 0x3c02284690006))))))))) (q (q (q (q (q (q (w 0x35e437d4015802e 0x7b428b85cb0cd6 0x69c02984930ba6 0x1bf40018997000a) (w 0x5c38383710e2a 0x1143808019125a 0x11b400a88f708d2 0x23640464005801e)) (q (w 0x2114621401b8e02 0x20942b581fd0df6 0x17dc34888c90afe 0x1644277801b0bea) (w 0xc00286f9006a 0x23ec37e88f7091e 0x5c38383710e2a 0x1c0400c892d0e26))) (q (q (w 0x11b400a804508d2 0x6040014005801e 0x560bb8002801f 0x3a00bc1850005) (w 0xc5d38005002a 0xc0c28085000a 0x33440014019800a 0x9ac00dc033000a)) (q (w 0x23ea011c003000a 0x11c414781f700e6 0x6400280230036 0x160018005030a) (w 0x69c12c820d047d 0x306200cc0050006 0x1400182650a72 0x8e2f380a28037)))) (q (q (q (w 0x120c17780250135 0x21f41db8b950472 0x159c21e81191142 0x2a843fe85f50bfa) (w 0x96126828511b2 0x2b52013c00500b9 0x5f45508a1b0506 0x18445a78d6d0822)) (q (w 0xcc04e80270053 0x9ec2a640278032 0xb6430184c30312 0x1c1b6816f0766) (w 0x18c440784970baa 0x18fc3218029116e 0x1ca4013891708fe 0x2c019809d000a))) (q (q (w 0x1752003c0d70032 0x18c45328d3506da 0x1d5c2fa891b116e 0x1c47987a30f82) (w 0x2c019809d000a 0xa003c0d70032 0x58c003402782c6 0x15e2003c0d70006)) (q (w 0x143dd853d08ca 0xc073861a8053 0xe7c3fa4035800a 0x29ec385896108c2) (w 0x2d8201dc0050a7a 0x2746ab8d611542 0x35c01a8033000e 0x1c01d891701ca))))) (q (q (q (q (w 0xd401380d6806b 0x13f2013c007155e 0xc0b68027000e 0x9e00d800781ae) (w 0xcc40f684571aad 0x2dec52e827f0852 0xff45688499005a 0x2124014800b080a)) (q (w 0x9c06b800300a2 0x1400385350752 0x1240cc84a28053 0xaa42b781b503b6) (w 0x17fc2c788c9094a 0x19243208457153e 0x11fc6ab8a271a52 0x2c014891701ca))) (q (q (w 0x1ca4568832301ae 0x29c24c84cf00a2 0x1c00188490a72 0x732003c027000a) (w 0x58c003400b83f2 0x9c55780d70006 0x1e00180d702da 0xa5c29e841f15b9)) (q (w 0x2a82013c0050066 0x18442088b4f00ea 0xa9c0138497122e 0xcc0108007000a) (w 0x1403540278032 0x35c01381250053 0x2d4a013c01b000e 0xa9c108849902b6)))) (q (q (q (w 0x1c01380d7000a 0x1401782a6804f 0x2aba003c027000e 0x35a003c007004e) (w 0x1e001800702da 0x1e4c00981f917a1 0x17546508421070e 0x4e0038005092e)) (q (w 0x14f41b2839b007d 0x145d185111186 0xb61268b1c804f 0x1042088b4f01b6) (w 0x2c6c01384b7009e 0xe5c0fc8bdd06b2 0x11c402a8033013a 0x4c00280190e52))) (q (q (w 0x6c00380030002 0x2e0d8800a804f 0x106c0a5837300c1 0x4c3dd8ca10846) (w 0x1c00284970baa 0x2032009c003017a 0xd6002802f88a6 0x1cbc46280430e8d)) (q (w 0x11a01dc09d0e62 0x74189862b0c92 0x8c22b84a5032a 0x22944828c930ffa) (w 0x35b412680db050a 0x1043088411169e 0xcc04e8005009e 0x7600384710072)))))) (q (q (q (q (q (w 0x104308802d0821 0xcc04e803b01b6 0x214425b804f0032 0x740f68bdd1746) (w 0xd400c8471000a 0x9c0ba8007004e 0x6c01380130006 0x9c0098d348033)) (q (w 0x7e448840138032 0x1c001800109e6 0x1c002802f0026 0x7e465480308033) (w 0x1ca400380030002 0x19145264001800a 0xdb44c481fa803b 0x10a421c84271356))) (q (q (w 0x1c7435183d5003a 0x1bc6b082850f4a 0xcc04e8007144e 0x11c4002804e803b) (w 0x355a016c007004f 0xe4009802d003a 0x2442778aaf000e 0x20f409480c3063a)) (q (w 0xc12c861b132e 0x1400c87290026 0x40ba8001000e 0xbc04a40018006) (w 0x1cda00cc007000a 0x2a00ec0db012e 0x64003800509e6 0x92005c0050e52)))) (q (q (q (w 0x1c743a887ad07aa 0xf5416340198f4a 0x64019809d1ac2 0x1c01c8033013a) (w 0x1400e8b611aae 0x40098033013a 0x1402780070016 0x4c557800708e2)) (q (w 0x2b4427b87668003 0x14d43b583a9080a 0x1ba005c0050006 0x1c6c56840198066) (w 0x643be8689132e 0x4c0038003000a 0x3400440198002 0x640134009858a))) (q (q (w 0x994005400d800e 0xc3a005c0070006 0x7b443580c500ce 0x61c28781170232) (w 0x1c7435181c106aa 0x173c4d582850f4a 0x289c0a7803709ea 0x2b44226831b1aae)) (q (w 0x2400183cb080a 0x4c000800b0072 0xcc04e800d003a 0x2e0038095000a) (w 0x2c00180051091 0x27fc00f400b8002 0x4005800903f2 0x1c2388005009e))))) (q (q (q (w 0x4c27e8013155e 0x26002855e8003 0x240708ab50dcd 0xcc10b89e7173a) (w 0x260038003000a 0x1402a812f0051 0x2e000800708e2 0x1492006c005015d)) (q (w 0x15441b685290422 0x8c315867f076a 0x2d3c20880db049a 0x1c00280110016) (w 0x3400480330042 0x34d400380270002 0x2600d8001001a 0x2fec55684230a49))) (q (q (w 0x71c00380050422 0x600484fd0002 0x2e9c000800f000d 0x60008003002a) (w 0x4002802b0005 0xc00b80008007 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h80 h87 h90 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1248,Z2267,Z3620⟩,⟨(R Z377 u16 16),Z1502,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3866⟩,⟨(R Z588 u16 16),(R u98 Z1829 98),(R u63 (R u55 Z2823 55) 63),Z3968⟩,⟨(R u80 Z820 80),Z2100,Z3321,Z4082⟩⟩,⟨⟨(R u1 Z102 1),(R u90 (R u82 Z1322 82) 90),(R u111 Z2313 111),Z3706⟩,⟨(R u65 Z443 65),(R u90 Z1545 90),(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z638,(R Z1901 u103 103),(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨Z917,(R u98 Z2151 98),Z3417,(R Z4104 u103 103)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1390 u95 95) u123 123),Z2345,Z3759⟩,⟨(R u90 Z504 90),(R u98 (R u65 Z1692 65) 98),(R (R Z2646 u119 119) u123 123),Z3926⟩,⟨Z681,(R u98 Z1943 98),Z3003,Z4044⟩,⟨Z1023,(R u111 Z2203 111),Z3488,Z4124⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1432 90),Z2377,Z3830⟩,⟨Z541,Z1766,Z2736,Z3947⟩,⟨(R u111 Z765 111),(R Z2034 u56 56),(R (R Z3122 u123 123) u128 128),Z4063⟩,⟨(R u87 Z1156 87),Z2236,Z3574,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 Z1262 90),Z2271,Z3637⟩,⟨(R u80 Z388 80),Z1515,(R u111 (R u80 Z2465 80) 111),Z3875⟩,⟨Z615,(R u98 Z1839 98),(R u120 Z2904 120),Z3972⟩,⟨(R u80 Z824 80),Z2112,Z3328,Z4086⟩⟩,⟨⟨(R u65 Z125 65),(R u90 (R u82 Z1331 82) 90),Z2329,Z3722⟩,⟨(R u65 Z450 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u55 Z2595 55),Z3909⟩,⟨Z651,(R u34 Z1911 34),Z2965,Z4011⟩,⟨(R u87 Z962 87),(R u98 Z2160 98),Z3439,(R Z4109 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),Z1399,Z2358,Z3764⟩,⟨Z518,(R u34 (R Z1729 u2 2) 34),(R u120 Z2679 120),Z3930⟩,⟨(R u80 Z713 80),Z1965,(R Z3012 u114 114),Z4049⟩,⟨(R u87 Z1065 87),(R Z2220 u123 123),Z3495,Z4130⟩⟩,⟨⟨Z309,Z1453,(R u127 (R u111 Z2411 111) 127),Z3840⟩,⟨Z546,Z1792,(R Z2749 u119 119),Z3951⟩,⟨(R u80 Z807 80),(R u120 Z2056 120),(R (R Z3198 u61 61) u64 64),(R Z4067 u103 103)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2247,Z3589,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1268 90),Z2283,Z3651⟩,⟨(R u1 Z411 1),Z1529,(R u80 Z2479 80),Z3881⟩,⟨Z625,Z1860,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3978⟩,⟨(R u80 Z828 80),(R u34 Z2125 34),Z3341,Z4094⟩⟩,⟨⟨(R u65 Z129 65),Z1344,Z2333,Z3733⟩,⟨Z460,(R u80 Z1649 80),(R u55 Z2607 55),Z3915⟩,⟨Z656,(R u34 Z1918 34),(R Z2990 u26 26),Z4035⟩,⟨(R u18 Z973 18),Z2185,Z3456,Z4114⟩⟩,⟨⟨(R u65 Z231 65),Z1411,Z2364,Z3794⟩,⟨Z524,(R u98 Z1735 98),(R u55 Z2701 55),Z3937⟩,⟨(R (R Z745 u16 16) u31 31),(R u55 Z1977 55),(R (R Z3094 u59 59) u64 64),(R Z4053 u103 103)⟩,⟨(R u18 Z1081 18),Z2227,Z3521,Z4135⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1473 u31 31) u61 61),(R u127 (R u111 Z2424 111) 127),Z3849⟩,⟨Z554,(R u34 Z1810 34),(R Z2776 u56 56),Z3956⟩,⟨(R u80 Z811 80),Z2076,Z3220,Z4073⟩,⟨Z1199,Z2255,Z3596,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1277,(R (R Z2302 u47 47) u61 61),Z3684⟩,⟨(R u1 Z423 1),Z1536,(R (R Z2537 u81 81) u114 114),Z3898⟩,⟨Z632,Z1875,(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2135 34),Z3385,Z4100⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1366 u31 31) u59 59),Z2341,Z3741⟩,⟨(R u90 Z488 90),(R u34 (R u1 Z1666 1) 34),Z2630,Z3919⟩,⟨Z666,(R u98 Z1932 98),(R u90 Z2995 90),Z4039⟩,⟨(R u18 Z983 18),(R (R Z2196 u47 47) u59 59),Z3463,Z4119⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1423 90),Z2371,Z3817⟩,⟨Z530,Z1746,(R u55 Z2713 55),Z3941⟩,⟨(R (R Z750 u31 31) u47 47),Z2016,(R (R Z3118 u123 123) u128 128),Z4057⟩,⟨(R u18 Z1088 18),Z2231,Z3550,Z4140⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z1496 u95 95) u125 125),Z2446,Z3860⟩,⟨Z560,(R u34 Z1814 34),(R u120 Z2793 120),Z3964⟩,⟨(R u80 Z816 80),Z2093,(R (R Z3226 u125 125) u128 128),Z4078⟩,⟨(R u120 (R u87 Z1218 87) 120),Z2261,Z3616,(R u120 (R u87 Z1218 87) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1251,Z2268,Z3632⟩,⟨(R Z378 u16 16),Z1503,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3868⟩,⟨(R Z590 u16 16),(R u98 Z1836 98),(R (R u55 (R Z2829 u23 23) 55) u56 56),(R Z3969 u103 103)⟩,⟨(R u80 Z821 80),Z2102,Z3323,Z4083⟩⟩,⟨⟨(R u1 Z103 1),(R u90 (R u82 Z1323 82) 90),(R u111 Z2315 111),Z3716⟩,⟨(R u65 Z446 65),Z1617,(R u34 (R u18 Z2560 18) 34),(R Z3906 u103 103)⟩,⟨Z643,Z1905,(R (R Z2960 u123 123) u125 125),Z3999⟩,⟨(R Z940 u23 23),(R u98 Z2154 98),Z3418,(R Z4105 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1392 u95 95) u123 123),Z2348,Z3760⟩,⟨Z512,(R u98 (R u65 Z1694 65) 98),Z2647,Z3927⟩,⟨(R Z694 u16 16),(R u98 Z1948 98),(R u90 Z3004 90),Z4045⟩,⟨(R Z1046 u23 23),(R u111 Z2207 111),Z3489,Z4125⟩⟩,⟨⟨Z300,(R u90 Z1433 90),Z2378,Z3833⟩,⟨Z542,Z1769,Z2745,Z3948⟩,⟨(R u80 Z804 80),(R u120 Z2051 120),(R Z3123 u128 128),Z4064⟩,⟨(R u87 Z1158 87),Z2240,Z3575,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1264 90),Z2272,Z3639⟩,⟨(R u80 Z397 80),Z1516,(R u111 Z2466 111),Z3876⟩,⟨Z618,(R u98 Z1841 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3973⟩,⟨(R u80 Z825 80),Z2117,Z3333,Z4091⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u82 Z1332 82) 90),Z2330,Z3724⟩,⟨(R u65 Z452 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u55 Z2600 55),Z3910⟩,⟨Z652,(R u34 Z1912 34),Z2966,Z4013⟩,⟨Z963,(R u98 Z2161 98),Z3445,(R Z4111 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),Z1400,Z2361,Z3765⟩,⟨Z519,(R u98 Z1730 98),(R u120 Z2690 120),Z3931⟩,⟨Z722,(R u55 Z1968 55),Z3071,Z4050⟩,⟨Z1069,Z2223,Z3496,Z4131⟩⟩,⟨⟨Z315,(R (R Z1469 u31 31) u61 61),(R u127 (R u111 Z2414 111) 127),Z3841⟩,⟨Z547,(R Z1794 u103 103),(R (R Z2750 u119 119) u125 125),Z3952⟩,⟨(R u80 Z808 80),(R Z2059 u103 103),(R (R Z3199 u61 61) u64 64),Z4068⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2252,Z3591,Z4157⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1271 90),(R (R Z2297 u47 47) u61 61),Z3661⟩,⟨(R u1 Z415 1),Z1530,Z2488,Z3895⟩,⟨Z627,Z1866,Z2912,Z3979⟩,⟨(R u80 Z829 80),(R u34 Z2128 34),Z3351,Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R Z1362 u31 31),Z2335,Z3735⟩,⟨Z472,(R (R Z1654 u95 95) u128 128),(R u55 Z2613 55),Z3916⟩,⟨Z658,(R u34 Z1922 34),(R Z2991 u26 26),Z4036⟩,⟨(R u18 Z974 18),(R (R Z2191 u47 47) u59 59),Z3458,Z4115⟩⟩,⟨⟨(R u65 Z232 65),Z1412,Z2365,Z3799⟩,⟨Z525,(R u98 Z1736 98),(R u55 Z2703 55),Z3938⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z1980 u47 47),(R (R Z3096 u59 59) u64 64),Z4054⟩,⟨(R u18 Z1082 18),Z2228,Z3524,Z4136⟩⟩,⟨⟨(R u87 Z334 87),Z1479,(R u127 (R u111 Z2427 111) 127),Z3854⟩,⟨Z555,(R u34 Z1811 34),(R u120 Z2781 120),Z3958⟩,⟨(R u80 Z813 80),Z2086,Z3223,Z4074⟩,⟨(R (R Z1205 u23 23) u56 56),Z2257,Z3613,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1280,(R u111 Z2303 111),Z3690⟩,⟨(R u1 Z424 1),(R u90 Z1538 90),(R (R Z2538 u81 81) u114 114),Z3901⟩,⟨Z633,Z1886,(R (R Z2935 u59 59) u61 61),Z3990⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2137 34),Z3395,Z4101⟩⟩,⟨⟨Z194,(R (R Z1367 u31 31) u59 59),Z2342,Z3745⟩,⟨(R u90 Z495 90),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨Z671,(R u98 Z1936 98),Z2997,Z4040⟩,⟨(R u18 Z984 18),(R u111 Z2197 111),Z3464,Z4121⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1424 90),Z2374,Z3818⟩,⟨Z531,Z1751,(R u55 Z2716 55),Z3944⟩,⟨(R u111 (R u80 Z754 80) 111),Z2020,(R (R Z3119 u123 123) u128 128),Z4059⟩,⟨(R u18 Z1089 18),Z2232,Z3553,Z4141⟩⟩,⟨⟨Z353,(R (R Z1497 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z565,(R u98 Z1826 98),(R (R Z2804 u86 86) u114 114),Z3965⟩,⟨(R u80 Z817 80),Z2094,(R (R Z3227 u125 125) u128 128),(R Z4079 u103 103)⟩,⟨(R u120 Z1228 120),Z2262,Z3617,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1256 u26 26),Z2269,Z3633⟩,⟨(R u80 Z384 80),Z1504,(R (R Z2461 u16 16) u64 64),Z3873⟩,⟨(R u80 Z598 80),(R u98 Z1837 98),(R u120 Z2897 120),Z3970⟩,⟨(R u80 Z822 80),Z2106,Z3325,Z4084⟩⟩,⟨⟨(R u1 Z104 1),(R u90 (R u82 Z1325 82) 90),(R u111 Z2317 111),Z3718⟩,⟨(R u65 Z447 65),(R (R Z1627 u16 16) u31 31),(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨Z647,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨(R u87 Z960 87),(R u98 Z2157 98),Z3432,(R Z4106 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1393 u95 95) u123 123),Z2349,Z3762⟩,⟨Z513,(R u98 (R u65 Z1695 65) 98),(R Z2670 u56 56),(R Z3928 u103 103)⟩,⟨(R Z695 u16 16),(R u55 Z1961 55),(R u90 Z3007 90),Z4047⟩,⟨(R u87 Z1063 87),(R u111 Z2209 111),Z3491,Z4127⟩⟩,⟨⟨Z302,(R u90 Z1436 90),Z2379,Z3835⟩,⟨Z543,Z1780,(R (R Z2747 u119 119) u125 125),(R Z3949 u103 103)⟩,⟨(R u80 Z805 80),(R u120 Z2053 120),Z3177,Z4065⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2241,Z3578,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1265 90),Z2274,Z3641⟩,⟨Z406,Z1520,(R u111 (R u80 Z2468 80) 111),Z3878⟩,⟨Z621,Z1852,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3975⟩,⟨(R u80 Z826 80),(R u34 Z2119 34),Z3337,Z4092⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1337 90),Z2331,Z3726⟩,⟨Z455,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u55 Z2601 55),Z3912⟩,⟨Z653,(R u34 Z1916 34),Z2971,Z4015⟩,⟨(R (R Z967 u81 81) u84 84),Z2166,Z3451,(R Z4112 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),Z1401,Z2362,Z3773⟩,⟨Z521,(R u98 Z1731 98),(R (R Z2697 u84 84) u114 114),Z3934⟩,⟨Z724,(R u55 Z1970 55),(R (R Z3092 u59 59) u64 64),Z4051⟩,⟨(R (R Z1074 u81 81) u86 86),Z2224,Z3498,Z4132⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1470 u31 31) u61 61),(R u127 (R u111 Z2418 111) 127),Z3847⟩,⟨Z548,Z1799,(R (R Z2752 u119 119) u125 125),Z3953⟩,⟨(R u80 Z809 80),Z2064,(R (R Z3200 u61 61) u64 64),Z4069⟩,⟨Z1182,Z2253,Z3593,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1273,(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨(R u1 Z417 1),(R u90 Z1532 90),Z2511,Z3896⟩,⟨Z628,Z1867,Z2922,Z3980⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2131 34),Z3355,Z4098⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1363 u31 31) u59 59),Z2337,Z3737⟩,⟨(R (R Z483 u2 2) u26 26),Z1659,Z2623,Z3917⟩,⟨Z663,(R u34 Z1923 34),Z2992,Z4037⟩,⟨(R u18 Z981 18),(R (R Z2193 u47 47) u59 59),Z3460,Z4116⟩⟩,⟨⟨(R u65 Z233 65),Z1413,Z2367,Z3813⟩,⟨Z528,(R u98 Z1739 98),(R u55 Z2704 55),Z3939⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2011,Z3111,Z4055⟩,⟨(R u18 Z1083 18),Z2229,Z3525,Z4138⟩⟩,⟨⟨(R u87 Z340 87),Z1490,(R u111 (R Z2430 u103 103) 111),Z3858⟩,⟨Z557,(R u34 Z1812 34),(R u120 Z2782 120),Z3959⟩,⟨(R u80 Z814 80),Z2088,(R (R Z3224 u125 125) u128 128),Z4076⟩,⟨(R u87 Z1216 87),Z2258,Z3614,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u90 (R u82 Z1316 82) 90),(R u111 Z2306 111),Z3697⟩,⟨(R u1 Z426 1),(R u90 Z1539 90),(R (R Z2539 u81 81) u114 114),Z3902⟩,⟨Z634,Z1898,(R (R Z2938 u59 59) u61 61),(R Z3993 u103 103)⟩,⟨(R u18 Z890 18),(R u98 Z2145 98),Z3399,Z4102⟩⟩,⟨⟨(R u1 Z195 1),Z1381,Z2343,Z3756⟩,⟨(R u90 Z497 90),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z678,(R u98 Z1937 98),(R u90 Z2998 90),Z4041⟩,⟨(R u18 Z985 18),Z2200,Z3465,Z4122⟩⟩,⟨⟨Z262,Z1427,Z2375,Z3823⟩,⟨Z532,Z1754,Z2732,Z3945⟩,⟨(R u111 (R u80 Z757 80) 111),Z2026,(R (R Z3120 u123 123) u128 128),Z4060⟩,⟨(R u18 Z1093 18),Z2233,Z3559,Z4143⟩⟩,⟨⟨Z363,(R (R Z1499 u95 95) u125 125),(R (R Z2457 u16 16) u47 47),Z3863⟩,⟨Z575,(R u98 Z1827 98),(R u63 (R u55 Z2817 55) 63),Z3966⟩,⟨(R u80 Z818 80),Z2096,Z3317,(R Z4080 u103 103)⟩,⟨Z1235,Z2265,Z3618,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1259 u26 26),Z2270,Z3635⟩,⟨(R u80 Z387 80),Z1510,(R u111 Z2462 111),Z3874⟩,⟨(R u80 Z610 80),(R u98 Z1838 98),(R u120 Z2898 120),Z3971⟩,⟨(R u80 Z823 80),Z2109,Z3327,Z4085⟩⟩,⟨⟨(R u65 Z115 65),(R u90 (R u82 Z1329 82) 90),(R Z2327 u125 125),Z3719⟩,⟨(R u65 Z449 65),(R (R Z1628 u31 31) u64 64),Z2594,Z3908⟩,⟨Z650,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨(R u87 Z961 87),(R u98 Z2158 98),Z3437,(R Z4108 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),Z1394,Z2355,Z3763⟩,⟨Z516,(R u34 Z1719 34),(R u120 Z2678 120),Z3929⟩,⟨(R u80 Z701 80),(R u55 Z1964 55),(R u90 Z3010 90),Z4048⟩,⟨(R u87 Z1064 87),(R u111 Z2214 111),Z3493,Z4128⟩⟩,⟨⟨Z305,Z1447,Z2381,Z3837⟩,⟨Z544,Z1782,(R (R Z2748 u119 119) u125 125),Z3950⟩,⟨(R u80 Z806 80),(R u120 Z2054 120),Z3196,Z4066⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2242,Z3579,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1267 90),Z2276,Z3644⟩,⟨(R u1 Z408 1),(R u90 Z1527 90),(R u111 (R u80 Z2470 80) 111),Z3879⟩,⟨Z622,Z1854,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3976⟩,⟨(R u80 Z827 80),(R u34 Z2122 34),Z3339,Z4093⟩⟩,⟨⟨(R u65 Z128 65),Z1341,Z2332,Z3730⟩,⟨Z459,(R u80 Z1644 80),(R u55 Z2606 55),Z3913⟩,⟨Z654,(R u34 Z1917 34),(R Z2989 u26 26),Z4034⟩,⟨(R u18 Z971 18),Z2170,Z3452,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z1404,Z2363,Z3774⟩,⟨Z522,(R u98 Z1732 98),Z2700,Z3935⟩,⟨Z735,(R u55 Z1974 55),(R (R Z3093 u59 59) u64 64),Z4052⟩,⟨(R u18 Z1077 18),Z2226,Z3505,Z4133⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1471 u31 31) u61 61),(R u127 (R u111 Z2420 111) 127),Z3848⟩,⟨Z550,(R u34 Z1800 34),Z2753,Z3955⟩,⟨(R u80 Z810 80),Z2070,(R (R Z3201 u61 61) u64 64),Z4070⟩,⟨Z1196,Z2254,Z3595,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1274,(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨(R u1 Z421 1),(R u90 Z1533 90),Z2525,Z3897⟩,⟨Z630,Z1872,(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2132 34),Z3380,Z4099⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1364 u31 31) u59 59),Z2339,Z3739⟩,⟨(R (R Z484 u2 2) u26 26),(R u34 (R u1 Z1663 1) 34),Z2624,Z3918⟩,⟨Z664,(R u34 Z1924 34),Z2994,(R Z4038 u103 103)⟩,⟨(R u18 Z982 18),(R (R Z2195 u47 47) u59 59),Z3462,Z4118⟩⟩,⟨⟨(R u65 Z237 65),(R u90 Z1421 90),Z2369,Z3816⟩,⟨Z529,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u55 Z2712 55),Z3940⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2013,Z3113,Z4056⟩,⟨(R u18 Z1087 18),Z2230,Z3546,Z4139⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z1495 u95 95) u125 125),Z2435,Z3859⟩,⟨Z558,(R u34 Z1813 34),Z2787,Z3960⟩,⟨(R u80 Z815 80),Z2089,(R (R Z3225 u125 125) u128 128),Z4077⟩,⟨(R u120 (R u87 Z1217 87) 120),Z2259,Z3615,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u90 (R u82 Z1319 82) 90),Z2309,Z3703⟩,⟨(R u65 Z441 65),Z1542,(R u34 (R u18 Z2551 18) 34),Z3903⟩,⟨Z637,(R Z1900 u103 103),Z2958,Z3995⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z2148 98),Z3412,(R Z4103 u103 103)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1389 u95 95) u123 123),Z2344,Z3758⟩,⟨(R u90 Z501 90),(R u98 (R u65 Z1689 65) 98),(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨Z679,(R u98 Z1942 98),(R u90 Z3001 90),Z4042⟩,⟨(R u18 Z986 18),(R u111 Z2201 111),Z3467,Z4123⟩⟩,⟨⟨(R Z270 u2 2),Z1430,Z2376,Z3824⟩,⟨Z539,Z1763,Z2733,Z3946⟩,⟨(R u111 (R u80 Z759 80) 111),Z2029,(R Z3121 u123 123),Z4062⟩,⟨(R u18 Z1095 18),Z2235,Z3572,Z4147⟩⟩,⟨⟨Z372,Z1500,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3864⟩,⟨Z581,(R u98 Z1828 98),(R u63 (R u55 Z2820 55) 63),Z3967⟩,⟨(R u80 Z819 80),Z2097,Z3318,Z4081⟩,⟨Z1247,Z2266,Z3619,Z1247⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
