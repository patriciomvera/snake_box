import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 101717107875993) (lf 1630361895557480490) (lf 17314234378)) (node (lf 47832447049751) (lf 1468220762757857351) (lf 68727329366109) (lf 47832447049751)) (node (lf 88521357631641) (lf 62127843434513) (lf 3178821) (lf 88521357631641)) (node (lf 7583703085) (lf 119311374647496) (lf 3506559) (lf 7583703085))) (node (node (lf 5033287691) (lf 103916399648923) (lf 13429788191944845393964) (lf 5033287691)) (node (lf 7969714099905612644488) (lf 14564335817) (lf 3285391) (lf 7969714099905612644488)) (node (lf 12282306727) (lf 50033618214931) (lf 3490135) (lf 12282306727)) (node (lf 63225878470707) (lf 68725718605853) (lf 126454038577176) (lf 63225878470707))) (node (node (lf 10671497359) (lf 8389107741) (lf 16174948529) (lf 10671497359)) (node (lf 120409073885339) (lf 129207314784459) (lf 3490079) (lf 120409073885339)) (node (lf 12416524425) (lf 7852499029) (lf 3359083) (lf 12416524425)) (node (lf 12685058227) (lf 1859683) (lf 113261912113206) (lf 12685058227))) (node (node (lf 7674638256168252850312) (lf 3825606689) (lf 7852679253) (lf 7674638256168252850312)) (node (lf 86441664369572614550798350) (lf 15906513101) (lf 3359031) (lf 86441664369572614550798350)) (node (lf 7315267629) (lf 12617996333166656798742) (lf 3277173) (lf 7315267629)) (node (lf 828762948696850582) (lf 127008761233574) (lf 1753174) (lf 828762948696850582)))) (node (node (node (lf 1368207) (lf 101717040758936) (lf 129758144512170) (lf 1368207)) (node (lf 12282175639) (lf 15503794375) (lf 16980549821) (lf 12282175639)) (node (lf 88521290481808) (lf 114912858316945) (lf 3342661) (lf 88521290481808)) (node (lf 11216124826914660876304) (lf 12765570287955625001034) (lf 100065222246416) (lf 11216124826914660876304))) (node (node (lf 95118293082253) (lf 103366643826842) (lf 139104127639725) (lf 95118293082253)) (node (lf 1269787) (lf 15638012041) (lf 3449251) (lf 1269787)) (node (lf 15503646887) (lf 120410953392339) (lf 3539291) (lf 15503646887)) (node (lf 102816619602099) (lf 121510733455517) (lf 102265050841116) (lf 102816619602099))) (node (node (lf 13892837519) (lf 139100906021037) (lf 1666395641519816754) (lf 13892837519)) (node (lf 119859250970779) (lf 128657491853515) (lf 3227941) (lf 119859250970779)) (node (lf 1400875) (lf 14295916693) (lf 3178861) (lf 1400875)) (node (lf 12416622741) (lf 133606435250403) (lf 128655075131446) (lf 12416622741))) (node (node (lf 5570224147) (lf 1441185969377509408) (lf 13724936101522781667380) (lf 5570224147)) (node (lf 87971601793174) (lf 12322848423588720623686) (lf 3522871) (lf 87971601793174)) (node (lf 15906218155) (lf 119311441649815) (lf 3424633) (lf 15906218155)) (node (lf 100617260679318) (lf 7047274537) (lf 1884262) (lf 100617260679318)))) (node (node (node (lf 1630375) (lf 33539064487963) (lf 1941613) (lf 1630375)) (node (lf 14429708439) (lf 15503909063) (lf 25636356158) (lf 14429708439)) (node (lf 1482925) (lf 132505178579089) (lf 3457359) (lf 1482925)) (node (lf 16174686377) (lf 120410684874907) (lf 128652524994576) (lf 16174686377))) (node (node (lf 1171471) (lf 4094124085) (lf 1974385) (lf 1171471)) (node (lf 32437673615379) (lf 58829979623499) (lf 3383707) (lf 32437673615379)) (node (lf 3288670247) (lf 133055269994707) (lf 3318163) (lf 3288670247)) (node (lf 102266796671155) (lf 139103053717661) (lf 138548935098396) (lf 102266796671155))) (node (node (lf 44533509398543) (lf 1135011022027194524) (lf 134706483585203) (lf 44533509398543)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 3162407) (lf 8117414157133615939724)) (node (lf 1342130966025822218) (lf 9003002018649834406036) (lf 3375473) (lf 1342130966025822218)) (node (lf 1499191) (lf 1892455) (lf 119859250413626) (lf 1499191))) (node (node (lf 99516339658901) (lf 1745097) (lf 138554908508340) (lf 99516339658901)) (node (lf 1318945) (lf 114363102478534) (lf 3522875) (lf 1318945)) (node (lf 11879669903) (lf 118761685827734) (lf 3375485) (lf 11879669903)) (node (lf 3825655833) (lf 132506789404841) (lf 2064508) (lf 3825655833)))) (node (node (node (lf 13490135177) (lf 11584834534455804051482) (lf 68726792478765) (lf 13490135177)) (node (lf 84628054252200188107210772) (lf 7047159881) (lf 3187075) (lf 84628054252200188107210772)) (node (lf 161635054714919) (lf 50033618231379) (lf 3342673) (lf 161635054714919)) (node (lf 1080961228892078224) (lf 120410617757850) (lf 100065759117336) (lf 1080961228892078224))) (node (node (lf 1216014781417381898) (lf 68723570860077) (lf 1657386792259289136) (lf 1216014781417381898)) (node (lf 50031738740763) (lf 58829979607051) (lf 3244315) (lf 50031738740763)) (node (lf 12416524455) (lf 5973385299) (lf 3342691) (lf 12416524455)) (node (lf 7852204085) (lf 6376087583) (lf 1294366) (lf 7852204085))) (node (node (lf 6493974569610265067656) (lf 4228341791) (lf 134156727763122) (lf 6493974569610265067656)) (node (lf 18144022454287) (lf 14832738507) (lf 3211569) (lf 18144022454287)) (node (lf 128655344107691) (lf 47834326425623) (lf 3391859) (lf 128655344107691)) (node (lf 11437260579666835947542) (lf 1612345298024710182) (lf 117661569302606) (lf 11437260579666835947542))) (node (node (lf 47830836387863) (lf 47834058006599) (lf 206715971502136) (lf 47830836387863)) (node (lf 2214846481) (lf 113813011087502) (lf 3440961) (lf 2214846481)) (node (lf 11812520078) (lf 5973401673) (lf 3383707) (lf 11812520078)) (node (lf 466997) (lf 58830516477995) (lf 133057014022256) (lf 466997))))) (node (node (node (node (lf 1171593) (lf 833265998702641304) (lf 130307900137643) (lf 1171593)) (node (lf 10256777044238889312274) (lf 118211393167559) (lf 1711436585663037500) (lf 10256777044238889312274)) (node (lf 88521357631633) (lf 12396576851988690042896) (lf 3195205) (lf 88521357631633)) (node (lf 3288670225) (lf 119311240331416) (lf 3539327) (lf 3288670225))) (node (node (lf 2885902347) (lf 103916399583387) (lf 13429788193594314162220) (lf 2885902347)) (node (lf 7969822186296669536392) (lf 15638077641) (lf 3293443) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 63227757748243) (lf 3391835) (lf 127005875314855)) (node (lf 63225878437907) (lf 12839352759550854397980) (lf 131951596797976) (lf 63225878437907))) (node (node (lf 113810124972175) (lf 103916399665309) (lf 1990771) (lf 113810124972175)) (node (lf 120409073901723) (lf 129207314800843) (lf 3522847) (lf 120409073901723)) (node (lf 15637881001) (lf 14564368595) (lf 3391851) (lf 15637881001)) (node (lf 12148170901) (lf 63229100089443) (lf 117659958689846) (lf 12148170901))) (node (node (lf 1812111379) (lf 1441185969646010416) (lf 7852679221) (lf 1812111379)) (node (lf 86441664369572614550765582) (lf 14027432077) (lf 3408183) (lf 86441664369572614550765582)) (node (lf 11879686315) (lf 12617996332616565440534) (lf 3342709) (lf 11879686315)) (node (lf 101167352135846) (lf 1908841) (lf 131955757547606) (lf 101167352135846)))) (node (node (node (lf 1630351) (lf 101716906541208) (lf 1062978719843958954) (lf 1630351)) (node (lf 14429659287) (lf 127008023109831) (lf 16980484285) (lf 14429659287)) (node (lf 88521156264080) (lf 132505178595529) (lf 3211591) (lf 88521156264080)) (node (lf 11879686289) (lf 12765570287955625000986) (lf 113259361976336) (lf 11879686289))) (node (node (lf 112710479126669) (lf 103366643761306) (lf 1135039063399416012) (lf 112710479126669)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 3482023) (lf 32437673631771)) (node (lf 1892519) (lf 133605361361107) (lf 3178845) (lf 1892519)) (node (lf 133602945179827) (lf 139103053766861) (lf 119857237147676) (lf 133602945179827))) (node (node (lf 1695887) (lf 139100906021021) (lf 1666395641519685682) (lf 1695887)) (node (lf 1286173) (lf 5436448843) (lf 3260709) (lf 1286173)) (node (lf 58827831877675) (lf 14832836821) (lf 3244397) (lf 58827831877675)) (node (lf 16443187381) (lf 15705358563) (lf 131953610063926) (lf 16443187381))) (node (node (lf 3422773267) (lf 630857) (lf 139104664576213) (lf 3422773267)) (node (lf 87971601793166) (lf 12322848423588720590862) (lf 3359035) (lf 87971601793166)) (node (lf 12685025453) (lf 118211661586583) (lf 3449251) (lf 12685025453)) (node (lf 1515577) (lf 7584161865) (lf 1917034) (lf 1515577)))) (node (node (node (lf 891803995751956616) (lf 33539064422427) (lf 68727060930667) (lf 891803995751956616)) (node (lf 118209782210711) (lf 1646665) (lf 2072817) (lf 118209782210711)) (node (lf 12081004712) (lf 132505178546321) (lf 3490127) (lf 12081004712)) (node (lf 16174686353) (lf 120960977617098) (lf 131951059927056) (lf 16174686353))) (node (node (lf 17043571204107) (lf 4094124077) (lf 1657386792527921232) (lf 17043571204107)) (node (lf 50029859659795) (lf 58829979639883) (lf 3244303) (lf 50029859659795)) (node (lf 3825606697) (lf 133055538430163) (lf 3514795) (lf 3825606697)) (node (lf 133053122248883) (lf 139103053652125) (lf 100066161770526) (lf 133053122248883))) (node (node (lf 114910844559503) (lf 516155) (lf 133605898215603) (lf 114910844559503)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 3211559) (lf 8117414157133615890572)) (node (lf 12550774955) (lf 1761367) (lf 3441009) (lf 12550774955)) (node (lf 31339772796951) (lf 1612345848116297798) (lf 1523770) (lf 31339772796951))) (node (node (lf 117108525703317) (lf 1745101) (lf 7852466233) (lf 117108525703317)) (node (lf 2214846493) (lf 936862535504150670) (lf 3350935) (lf 2214846493)) (node (lf 96768433111182) (lf 118211594469526) (lf 3391869) (lf 96768433111182)) (node (lf 466999) (lf 131957033337000) (lf 128658296356966) (lf 466999)))) (node (node (node (lf 92919001391241) (lf 11584834534455803985946) (lf 68727060930637) (lf 92919001391241)) (node (lf 84628054252200188107210760) (lf 14027399367) (lf 3195139) (lf 84628054252200188107210760)) (node (lf 12282306727) (lf 63227757764691) (lf 3342675) (lf 12282306727)) (node (lf 1466419) (lf 1810525) (lf 113259898847256) (lf 1466419))) (node (node (lf 10671497359) (lf 4094074909) (lf 16175177905) (lf 10671497359)) (node (lf 85232590957988797898440714) (lf 12175328513094859710474) (lf 3359007) (lf 85232590957988797898440714)) (node (lf 15637749927) (lf 6241820755) (lf 3408231) (lf 15637749927)) (node (lf 4094074901) (lf 6376054863) (lf 126454441230366) (lf 4094074901))) (node (node (lf 7674566190327676371080) (lf 4228309023) (lf 133605831098546) (lf 7674566190327676371080)) (node (lf 18144022421519) (lf 15906480331) (lf 3162419) (lf 18144022421519)) (node (lf 3288703019) (lf 52232641372183) (lf 3424627) (lf 3288703019)) (node (lf 11437260579666835849238) (lf 127558852821190) (lf 1687630) (lf 11437260579666835849238))) (node (node (lf 47832447000599) (lf 56630151028807) (lf 206715971371064) (lf 47832447000599)) (node (lf 2214830105) (lf 1712209) (lf 3473729) (lf 2214830105)) (node (lf 11409866894) (lf 5973401625) (lf 3408255) (lf 11409866894)) (node (lf 466985) (lf 1630362445917470794) (lf 138554572243056) (lf 466985))))) (node (node (node (node (lf 1630345) (lf 101717040857256) (lf 129207851638955) (lf 1630345)) (node (lf 10671562903) (lf 13893181639) (lf 1711436585662906428) (lf 10671562903)) (node (lf 88521357598865) (lf 12396716465226405969936) (lf 3227973) (lf 88521357598865)) (node (lf 7583703081) (lf 1794139) (lf 85771570872336) (lf 7583703081))) (node (node (lf 5033385995) (lf 102816351084699) (lf 132507057873101) (lf 5033385995)) (node (lf 7969822190145161576584) (lf 15638143177) (lf 3326211) (lf 7969822190145161576584)) (node (lf 15503532199) (lf 12470512451469814947858) (lf 3440987) (lf 15503532199)) (node (lf 11289920813158069854226) (lf 12839492372788570325020) (lf 86871887822876) (lf 11289920813158069854226))) (node (node (lf 13892722831) (lf 139100906021045) (lf 64329148555347) (lf 13892722831)) (node (lf 119857371906203) (lf 119860593524939) (lf 3178789) (lf 119857371906203)) (node (lf 15637749897) (lf 14832804051) (lf 3457387) (lf 15637749897)) (node (lf 16443154611) (lf 194621209362531) (lf 119858981978166) (lf 16443154611))) (node (node (lf 1812127763) (lf 1441185969646010400) (lf 8389566549) (lf 1812127763)) (node (lf 86441664369572064459407374) (lf 1695823) (lf 3424567) (lf 86441664369572064459407374)) (node (lf 12684992683) (lf 119311441748167) (lf 3252619) (lf 12684992683)) (node (lf 101167352135830) (lf 7584161895) (lf 1785946) (lf 101167352135830)))) (node (node (node (lf 1368215) (lf 1531963) (lf 129758144315562) (lf 1368215)) (node (lf 118209782161559) (lf 14430101703) (lf 1139544861982818492) (lf 118209782161559)) (node (lf 160532187676712) (lf 114912858284177) (lf 3162443) (lf 160532187676712)) (node (lf 16174686381) (lf 12765570287955624935450) (lf 119856431841296) (lf 16174686381))) (node (node (lf 112161729937549) (lf 102816283967642) (lf 1080994218401956012) (lf 112161729937549)) (node (lf 50029859676187) (lf 1663051) (lf 3514795) (lf 50029859676187)) (node (lf 15503646887) (lf 133605361377491) (lf 3244381) (lf 15503646887)) (node (lf 133603213615283) (lf 121510733389981) (lf 1277980) (lf 133603213615283))) (node (node (lf 13892837519) (lf 139100905971869) (lf 1666395090623021106) (lf 13892837519)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 3309861) (lf 8117288054694580748428)) (node (lf 58827831861259) (lf 16443449557) (lf 3342701) (lf 58827831861259)) (node (lf 16443220149) (lf 16242229475) (lf 138550679928886) (lf 16443220149))) (node (node (lf 5570256915) (lf 178126521466952) (lf 139104664576181) (lf 5570256915)) (node (lf 87971601760398) (lf 12322848423038629232654) (lf 3391803) (lf 87971601760398)) (node (lf 15906250925) (lf 118761685926086) (lf 3187075) (lf 15906250925)) (node (lf 3825655861) (lf 7584161833) (lf 1966192) (lf 3825655861)))) (node (node (node (lf 10268844169) (lf 32439015923739) (lf 62129722712141) (lf 10268844169)) (node (lf 14429905047) (lf 5973286983) (lf 2064624) (lf 14429905047)) (node (lf 1368103) (lf 1080978823225868432) (lf 3211601) (lf 1368103)) (node (lf 132503030833297) (lf 120960977617050) (lf 138548129792016) (lf 132503030833297))) (node (node (lf 43432789811215) (lf 4094124061) (lf 1657386792527921200) (lf 43432789811215)) (node (lf 32437673615371) (lf 50033081278475) (lf 3211543) (lf 32437673615371)) (node (lf 3288670217) (lf 133055538446547) (lf 3260771) (lf 3288670217)) (node (lf 133053390684339) (lf 6376087639) (lf 117658348077086) (lf 133053390684339))) (node (node (lf 114910844559501) (lf 516151) (lf 134156727894226) (lf 114910844559501)) (node (lf 1302559) (lf 7315628109) (lf 3244331) (lf 1302559)) (node (lf 15772000427) (lf 48934106587159) (lf 3457393) (lf 15772000427)) (node (lf 30239992635415) (lf 1612345848116297766) (lf 131953878499386) (lf 30239992635415))) (node (node (lf 1237015) (lf 14228750536) (lf 7047159865) (lf 1237015)) (node (lf 18144022437905) (lf 114363102478478) (lf 3375425) (lf 18144022437905)) (node (lf 11812552870) (lf 1777753) (lf 3416479) (lf 11812552870)) (node (lf 3825655849) (lf 1925227) (lf 131956831289446) (lf 3825655849)))) (node (node (node (lf 1812062219) (lf 11584834533905444192282) (lf 68727060930605) (lf 1812062219)) (node (lf 119309428007061) (lf 14564270279) (lf 3227907) (lf 119309428007061)) (node (lf 1384615) (lf 63228026200147) (lf 3359063) (lf 1384615)) (node (lf 32439284441139) (lf 68725718605909) (lf 119856968712216) (lf 32439284441139))) (node (node (lf 1187983) (lf 8389107765) (lf 16175145169) (lf 1187983)) (node (lf 102815008792731) (lf 12175328519691929477130) (lf 3408159) (lf 102815008792731)) (node (lf 12416589993) (lf 6241853525) (lf 3424615) (lf 12416589993)) (node (lf 7852236853) (lf 6376054815) (lf 131951999451166) (lf 7852236853))) (node (node (lf 7674638247921714299016) (lf 4094107697) (lf 2007157) (lf 7674638247921714299016)) (node (lf 17044242358287) (lf 13758980237) (lf 3277107) (lf 17044242358287)) (node (lf 7315234859) (lf 12617996333166656897094) (lf 3539315) (lf 7315234859)) (node (lf 11437260579116744491030) (lf 127558852821158) (lf 131955220676686) (lf 11437260579116744491030))) (node (node (lf 30238650327059) (lf 56630687899719) (lf 206715166064696) (lf 30238650327059)) (node (lf 2214830097) (lf 62127843434573) (lf 3522881) (lf 2214830097)) (node (lf 1450033) (lf 119311441764505) (lf 3441023) (lf 1450033)) (node (lf 466969) (lf 1630362445917470762) (lf 466969) (lf 466969))))) (node (node (node (node (lf 1237135) (lf 101717040857240) (lf 129758144512202) (lf 1237135)) (node (lf 100615985504407) (lf 14430052551) (lf 1711436585126035516) (lf 100615985504407)) (node (lf 88521290514584) (lf 132505178595533) (lf 3293509) (lf 88521290514584)) (node (lf 7583703057) (lf 51133398278219) (lf 86871082516496) (lf 7583703057))) (node (node (lf 5033517067) (lf 103366643826858) (lf 139104127639757) (lf 5033517067)) (node (lf 7969822190145161560200) (lf 14564270217) (lf 3350935) (lf 7969822190145161560200)) (node (lf 1499303) (lf 12470512453668838203410) (lf 3490139) (lf 1499303)) (node (lf 11289920815357093109778) (lf 139103053766869) (lf 100066027552796) (lf 11289920815357093109778))) (node (node (lf 1302671) (lf 103916399599773) (lf 1666395641519816786) (lf 1302671)) (node (lf 119859250954395) (lf 128656686547147) (lf 3195173) (lf 119859250954395)) (node (lf 8560118009301034123400) (lf 16443416787) (lf 3539307) (lf 8560118009301034123400)) (node (lf 12685090997) (lf 194621209395299) (lf 1490998) (lf 12685090997))) (node (node (lf 3422740499) (lf 1441185969645944864) (lf 8389566517) (lf 3422740499)) (node (lf 88521357615255) (lf 43435743043599) (lf 3506487) (lf 88521357615255)) (node (lf 11611234445) (lf 119311441748119) (lf 3375481) (lf 11611234445)) (node (lf 101167352037526) (lf 7047274569) (lf 131956025983066) (lf 101167352037526)))) (node (node (node (lf 1630359) (lf 33539064487979) (lf 129207784521898) (lf 1630359)) (node (lf 12282224791) (lf 15503843527) (lf 778303) (lf 12282224791)) (node (lf 1482921) (lf 132505178595473) (lf 3342667) (lf 1482921)) (node (lf 11879653521) (lf 12765570287405265141786) (lf 1179664) (lf 11879653521))) (node (node (lf 112161730035853) (lf 1548349) (lf 1135039063399170220) (lf 112161730035853)) (node (lf 50031738724379) (lf 50033081294923) (lf 3547567) (lf 50031738724379)) (node (lf 1384489) (lf 119861130461395) (lf 3342685) (lf 1384489)) (node (lf 133603213631667) (lf 139103053766813) (lf 131951865233436) (lf 133603213631667))) (node (node (lf 44532435656719) (lf 139100905906333) (lf 134706483716307) (lf 44532435656719)) (node (lf 8117414157133615939732) (lf 7315497035) (lf 3326245) (lf 8117414157133615939732)) (node (lf 1342104577746755594) (lf 14564368533) (lf 3285391) (lf 1342104577746755594)) (node (lf 9002857885867424759956) (lf 16242262243) (lf 113262180548666) (lf 9002857885867424759956))) (node (node (lf 5570453523) (lf 1679561) (lf 134706416484532) (lf 5570453523)) (node (lf 87421510402190) (lf 114912858300615) (lf 3440955) (lf 87421510402190)) (node (lf 11879669927) (lf 118761685926038) (lf 3219847) (lf 11879669927)) (node (lf 3825655849) (lf 132506789404873) (lf 1982578) (lf 3825655849)))) (node (node (node (lf 11342651529) (lf 11584834534455804051498) (lf 62129722712109) (lf 11342651529)) (node (lf 48932092911641) (lf 7047094345) (lf 3162371) (lf 48932092911641)) (node (lf 56628540153895) (lf 1728595) (lf 3244369) (lf 56628540153895)) (node (lf 132503030800529) (lf 120960977551514) (lf 86871619387416) (lf 132503030800529))) (node (node (lf 43432789794827) (lf 8389107771) (lf 1657386792527724592) (lf 43432789794827)) (node (lf 50029859659787) (lf 58829174300683) (lf 3490073) (lf 50029859659787)) (node (lf 11879653543) (lf 1744981) (lf 3309923) (lf 11879653543)) (node (lf 4094074931) (lf 6376087631) (lf 119857371365406) (lf 4094074931))) (node (node (lf 114910844690577) (lf 516127) (lf 134156727894194) (lf 114910844690577)) (node (lf 18144022454295) (lf 14027432139) (lf 3309867) (lf 18144022454295)) (node (lf 15772115115) (lf 52232641470487) (lf 3482023) (lf 15772115115)) (node (lf 11437260579666835947558) (lf 1612345848116068390) (lf 138550948364346) (lf 11437260579666835947558))) (node (node (lf 17044108140563) (lf 1630279) (lf 206715971502168) (lf 17044108140563)) (node (lf 2214846489) (lf 114363102445710) (lf 3408193) (lf 2214846489)) (node (lf 11812552846) (lf 5973401685) (lf 3359103) (lf 11812552846)) (node (lf 3825655833) (lf 59930564976683) (lf 131957099724906) (lf 3825655833)))) (node (node (node (lf 2885804043) (lf 103916399648939) (lf 13429734148749316948012) (lf 2885804043)) (node (lf 6789122479188201341064) (lf 15638012103) (lf 3260675) (lf 6789122479188201341064)) (node (lf 15503532199) (lf 63228026216531) (lf 3424599) (lf 15503532199)) (node (lf 32439284424723) (lf 68725718605901) (lf 1245208) (lf 32439284424723))) (node (node (lf 13892722831) (lf 4094009373) (lf 16175145137) (lf 13892722831)) (node (lf 120407194837147) (lf 120410416455883) (lf 3440927) (lf 120407194837147)) (node (lf 15637815465) (lf 7852466261) (lf 3457383) (lf 15637815465)) (node (lf 12416622771) (lf 6375989279) (lf 102266795671606) (lf 12416622771))) (node (node (lf 7674638256168252850316) (lf 4094107681) (lf 8389566579) (lf 7674638256168252850316)) (node (lf 86441664369572614550798358) (lf 14832771277) (lf 3309875) (lf 86441664369572614550798358)) (node (lf 4094042157) (lf 12617996333166656897046) (lf 3228021) (lf 4094042157)) (node (lf 100617327796375) (lf 127558852591782) (lf 119861129461846) (lf 100617327796375))) (node (node (lf 47830836371475) (lf 56630687948871) (lf 2072701) (lf 47830836371475)) (node (lf 2214797329) (lf 62127843434569) (lf 3547567) (lf 2214797329)) (node (lf 3288702993) (lf 119311441666201) (lf 3473791) (lf 3288702993)) (node (lf 101717107974297) (lf 1630362445917274154) (lf 101717107974297) (lf 101717107974297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbd2150c2a104e9 0xdc22fec2f90536 0x15e425d45ff8116 0x17a2300c4f50977) (w 0x15e427a460387ca 0x95c05c80de8c0b 0x13f625784fc8c0f 0x13e627c856b0ad1)) (q (w 0x10e42b4856b0aa5 0x15a605c85d28aa7 0xbdc304c00706e1 0xdfe1bf82748c17) (w 0x1242306c3e508ed 0x1304256860f8b02 0x1242309c0e30c23 0x159c258c4b10aee))) (q (q (w 0x185e2bc85668c2b 0x1332275c57909d5 0x9b408685070a62 0x186e30a847a8c33) (w 0xf6429fc4ab0a7d 0x187e00482f68c3b 0x138230ac6150c19 0x1c17c46178c2e)) (q (w 0x188e16183928c43 0xa82312c13b07e5 0x18a617b862785ae 0x18ae2bb85790aa1) (w 0x18b6184830d04e9 0x130a317c00f01d9 0x15942a544c3895e 0x18c613684210a0a)))) (q (q (q (w 0x49c319c15702f5 0x154e2a9860c8c6b 0x18d231bc12703cd 0x2a411546358096) (w 0x18ee0d782268c73 0x16fa31ec27705f1 0x179231fc25304aa 0x382320c5e1076a)) (q (w 0x18a417c46438172 0xf7c0a181e28c53 0xee42dc46458246 0x3e42c746478bca) (w 0x11d623a84388c93 0x136a325c12b07bd 0x4340d284c50ada 0x19360f981d689b7))) (q (q (w 0x11c2327c23704c5 0x6fc0d846518396 0x13ae27584f48ca7 0x1412313c3430c4d) (w 0x9b429686558aca 0xf721d1c3a30caf 0x92c11446598252 0x197602680ea8cb7)) (q (w 0x99a32fc201013d 0x155c288466184a6 0x144e29985128a23 0x13da254c4a909c9) (w 0x13b2272c5730aea 0x92c2f846638aea 0x15f424846658ba6 0xeac15f83968afb))))) (q (q (q (q (w 0xdfe1be837e8ccf 0x1382334c3bb0bc1 0x13e423d44e18af2 0x19b627084f48cd7) (w 0x12fc28fc56b0a3d 0x14762bc851c897f 0x9d2337c12903d1 0x15d42b946718756)) (q (w 0x12b625684c08ce7 0x5da260c1f30b8d 0x128426e4675809a 0x9b2250c4cb034e) (w 0x129c26744cb8a02 0xef42dc44a7821a 0x19de0ab8174899f 0x138a33cc04d01dd))) (q (q (w 0x15d429144e38cc6 0x47c1f883de8cc7 0x19f609483de8cf7 0x16c233fc12902f5) (w 0x15da2d8c237046a 0x15de24882670c0a 0xf941eb46058482 0x133e26785e087af)) (q (w 0x17bc340c3c30bd5 0x160629985808d07 0x1792342c4ab0aa9 0x1a1e2d685f10742) (w 0xc52344c3ef0555 0x1502345c27104e6 0x15e62b385418af2 0x81a346c28f05ed)))) (q (q (q (w 0x156a103c209021e 0xb5c16442098ad6 0xe6416c82c68ab7 0x1394132468f872a) (w 0x50c15544e5890a 0x1a4e2b3847c8d23 0x1a560df81c70451 0x179234bc4eb0431)) (q (w 0x125a34cc5db076e 0x4262869b8ada 0x15d42ac469d821a 0x15642ba853a8d3f) (w 0xd5c1ad844d07b2 0xd6e0cd81e086af 0xf6624c84970001 0x77224bc00f05ed))) (q (q (w 0x185c23e41dd89c6 0x58c0ac449983b6 0x14ee275821a89c7 0x9d22acc4130bd9) (w 0x68410e46178616 0x12bc27846a1891e 0x13c602480ec895f 0x176a351c2c305f1)) (q (w 0x1a9633486410586 0x11f2353c1f304d1 0x12ac27d46a987ca 0x176c1df85b88957) (w 0x1aae32382c309f7 0x5e2356c14902f5 0x55c0bb46af8022 0x12ae25585548d63)))))) (q (q (q (q (q (w 0xe9e1c983a70ce1 0x7622aac6690bb5 0x1512334c2650cda 0x5ac0bb45458aae) (w 0x4dc0bb416582ca 0x19c60d082188aaf 0xbda2a1c5750a85 0x12bc10b430b8616)) (q (w 0x14362b6850c8d67 0x121a35ac3e308f9 0x12417c46b78826 0x12400680ee8d73) (w 0x14f62b5853c8d77 0xdca2b5c28b05f1 0xbd235ec00d0022 0xb641ca46bf809a))) (q (q (w 0x1b06088819885b3 0xdca313c62706e1 0x15141ff46c3851a 0x434d85008d8b) (w 0x67c34e450184da 0x6bc0f4469b833a 0x1b260d7822c8d8f 0x19822ffc37f0bfd)) (q (w 0xbc234bc2350d2e 0x19b413446cb8586 0x1284086466d83b2 0xb6616c83988943) (w 0x12f2366c1af08b5 0x198c2bd44bd8aea 0xabc15a85008d9f 0xa8c14d83de8da3)))) (q (q (q (w 0x1b4e16383928537 0x11ba36ac24104c9 0x99236bc1c508a2 0x30c114466b8cd6) (w 0x100410a844c8db3 0x1b6e20983fa842b 0x145a25ec4bd0a45 0xc0e181826d0caa)) (q (w 0x145e19083190a01 0x148e12c80ab01bd 0x5ea32ac28b06e5 0x13cc28745578aae) (w 0x1b7600082bb094a 0x101a36fc1fd08f9 0x10c17b4427884e 0x1b860d784568087))) (q (q (w 0x1482371c08f01dd 0x181a2c0c4910b02 0x15ec24846118c22 0x15cc2ba857a8dcb) (w 0x142413645738922 0xf6c00883dc8a13 0x15fe2bf84908af7 0x160a290c5330a41)) (q (w 0x876248821d095e 0x160c274c4ff09d1 0x7dc27fc49103b2 0x3c1b746e780f6) (w 0x2c17846e986da 0xa3431042f185ea 0x3c0f346eb8d86 0x71423846ed8022))))) (q (q (q (q (w 0x1bc600681e48ddf 0x1bbe22a86ef08b5 0x1242379c08101bd 0xec076462b8c56) (w 0x1bde1f283d28deb 0x7a237cc13d03cd 0x48c1ee46fb801e 0x1416282826c8dfb)) (q (w 0xf8237fc28f07c1 0x1b92312c3db0c4a 0x86c276c4ed0aea 0x15d60e682288437) (w 0x18c2283c50704d9 0x14cc293463182c2 0x1c0604081d88a4f 0x3aa1a8c07306a1))) (q (q (w 0x2f4381c0e9000e 0x13b627682188e0b 0xe2a27cc4f904c9 0xdb21c5c4910d9e) (w 0xd407046cf8516 0x181e1dc86068e0f 0x1932327c2530c9d 0x96c379470984aa)) (q (w 0x128e25180008de7 0x2252c4a50001 0x1274000449b8936 0x624f8000893b) (w 0x43224fc4c50219 0x132408644c5898e 0x436266810c898f 0x1242136c50304d9)))) (q (q (q (w 0x14cc25b44918b06 0x13262b684d0896f 0x131224dc56f0935 0x15bc13644c58ade) (w 0x13362b2855e84db 0x131a24ec5650939 0x159428244c78aca 0x140e2a7853489a3)) (q (w 0x128a000c54f0001 0x14c428344a38a62 0x129627984a48a0b 0x1bca279c3470dad) (w 0xddc2824507877a 0x97423c450586f2 0x19cc2b384350906 0x15fc37284b10d0a))) (q (q (w 0x14c611a826484bb 0xbda299c4b109e9 0x128c26f45358092 0x153e15f82f089bf) (w 0x157e22b834708b5 0x9a213cc2790a01 0x50c1f945658a66 0x15be252851a8adb)) (q (w 0x160e30784ad01bd 0x1b6a36bc4fd04c9 0x117c1e1860d0af2 0x1bce04880ec8af3) (w 0x1862385c08f01d9 0x10ca20ec41d0836 0x12ac21c462b8c56 0x82429244ab84d2))))))) (q (q (q (q (q (q (w 0x1c3e00583728e1b 0xec61d883b304e9 0x107a1d9c4a70a99 0x7fc0f2441f8a96) (w 0x11f40dc84688a97 0x11b422b454d88ee 0xb4416682e88e23 0x1c5616d82c68e27)) (q (w 0x101a01dc03b01d5 0x16a212c4250582 0xa441b842dd85ba 0x10e416a86308e2f) (w 0xfea318c3e50866 0x51a38cc2d5059a 0x71423741478036 0xf8414f83dc8e37))) (q (q (w 0x1c760608228853f 0x6ca0e6c1cd08e1 0x1c7e116822b0382 0x115a390c1f703b1) (w 0x1982391c46d035a 0xd72392c2370a66 0x614131472784fe 0x119c232841d03f6)) (q (w 0x10ca232c487090a 0xe5a20dc2fd0836 0xb1c1cb4467855a 0x1ca60d781e2858f) (w 0x9d2395c4a70ac5 0x5421d4c3ad0752 0x6d21d6c4c709aa 0x1cb60f481e7037e)))) (q (q (q (w 0xd8a397c08f025a 0xa82398c32300fe 0xe4a150c34b05be 0x8dc13242df8662) (w 0x1cd611b86608e67 0x462213c2c1084d 0x6cc11344d389a6 0x15f410484468e6f)) (q (w 0x1ce600d80a4888f 0x16062c0831f0e4d 0x162393c1af0451 0xafc16f473b8052) (w 0x62426284d88e7b 0x1316146860a8313 0xaee265850d0575 0x28a26cc2730e79))) (q (q (w 0x1232002c00f000a 0xb0c17840a389e6 0x182e22f84848a1b 0xa06136850b0501) (w 0x142e0c08185094d 0xfa61f4811707a9 0x1a3239ec08101c5 0xc1c30b473f807e)) (q (w 0x134e09884d2860f 0x100230bc08703c9 0x4b437f414d829a 0x4b414783de8e83) (w 0xcce1a183328e87 0x18961ed82a50c49 0xd723a2c00d06e1 0xf9421c4747863e))))) (q (q (q (q (w 0x19ae22f866a8e93 0x154a3a5c57108c9 0x4fc1f9455387ca 0x130423c474d854a) (w 0x5e409583ca8e9f 0x244077475182ae 0x1d5614683708ea7 0x30c07580570215)) (q (w 0x55c1164757810a 0x1d6e00681788eb3 0xc2617c83090591 0x18a23aec14902ed) (w 0x1b0c14683710686 0xfac1f6841c8ebf 0x2c405a84a48ec3 0x7e411e82648ec7))) (q (q (w 0x9940dc84848ecb 0x14ec39a41b9847a 0x7041164735846e 0x30411541c18456) (w 0xd341a184548ecf 0x1dae01e81788ed3 0x8aa3b6c19302ed 0xf243b4476f82ae)) (q (w 0x1b7601086dc8ee3 0x138e0bc84e302f5 0xb123b9c19302f1 0xb16207840905b6) (w 0x1dc42bd82a504e9 0x47c0ba42a58792 0x1dc602582f88af7 0x1dc23bac22f04cd)))) (q (q (q (w 0x1dc627d84cf051a 0xbce146803f05e5 0x133a3bbc095099d 0xdb2375c4fb0dd6) (w 0x188e31186cb0542 0x1262365c0070c51 0xf6c1f083e3022a 0xf7c2b386b487b7)) (q (w 0x66c0ec86bd09c2 0x7dc1ed83cf08b2 0x123c1be834d0b3e 0x171c1ba80750c46) (w 0x191c14586cf0eee 0x1b2c27d84cf0caa 0x133c32a828b0d9e 0x15e42f843db89f6))) (q (q (w 0x1104216848d0bda 0x5ec0bc81530446 0x174c1ca800705ee 0x17a424781d90342) (w 0xdd431185eb07b6 0x171c0fb82ad00ea 0xdfc2cf83730eee 0x191c27d86eb057e)) (q (w 0x133c1b6834d0696 0x117c24985f0869b 0x159c354847b0bda 0xd3223dc37509c2) (w 0x123c23d81db022a 0x1ddc2e381f700ea 0xafc1bf859f06e6 0x191c2f7836d0dd6)))))) (q (q (q (q (q (w 0xf6c2f484cf09f6 0xdb427d83730d96 0x1da436541f7899e 0xdb41b983cb03ee) (w 0x191c27d84cf0c46 0x133c27d828d07b6 0xd361a5839483ef 0x5e4114817d0ee9)) (q (w 0x12c314436d891e 0xd94323832909f6 0x1c821edc1f7099e 0x123c226855d09d2) (w 0x17fc2cf85ef062e 0xdc43bb85c700ea 0x1d1414d85e90d06 0xca415f82750506))) (q (q (w 0x7dc19683db09f6 0x1dc435584cf0c8e 0x151c27e836c88f7 0x174c11681490802) (w 0x1a0c23d819b0342 0xa6c2c785e901ea 0xab419685ef061a 0x1d1435585eb0722)) (q (w 0x171c00385ff0b3e 0x9d414183710eee 0x16e40fb8329057e 0x191c3b883db099e) (w 0x1b6c2f841f789f6 0xf6c0fb84c48507 0x9d20fbc4cf09f6 0xdbc14e82d9069a)))) (q (q (q (w 0x11c0fb429d86e6 0x138c1c886bc85b3 0xb0404880ef0186 0xb060fb86990aaa) (w 0x5ec0be81490e69 0xe9c35e85f102f2 0x30c2e980a9091e 0x1a6404880ed01e2)) (q (w 0xd3616c81f70aaa 0x52411a853b0cc1 0x123c0bc817b02fa 0x5f434b436d81e2) (w 0x19321b7c0f1091e 0x52435084ef0952 0x171c0d0836f02ee 0xdb41d3c115024e))) (q (q (w 0x3b41a6832d0bde 0x2fc2e985ad0122 0x155424780a90186 0xd360fb82d90d32) (w 0xf6e24781f10cd1 0x1554160834d0ea5 0x1d4a160c1f705b2 0xd360fb855505b2)) (q (w 0x24435e836d01d9 0x30c05f85d30b5a 0x9d4194834d0152 0xb6434c85550582) (w 0xe9c00942c183ee 0xdc419682a70bde 0x24414380ed06e6 0x30c05f85d30b5a))))) (q (q (q (q (w 0x1a642aa848f0152 0xa9e16081f705b2 0x6841b7875d0d41 0x155415387528583) (w 0x1992153c2d903ee 0x1d5c22083ff0ab2 0x3c35c82f7055a 0x17ac0ed811502f2)) (q (w 0x1d6427085410292 0x66c27a822d0452 0x123c0f883db04ca 0x2142cf807501e2) (w 0xa9c2e980c301de 0x171a194c1f705b2 0x30c0778329011e 0xca60fb85d305b2))) (q (q (w 0x19043af809103ed 0xca615382d90652 0xa9c16c80910ebd 0x7c4336434d83ee) (w 0x23c0bc85c702fa 0x2140cd859f0d76 0x30c077822900ea 0xca4117834d0c82)) (q (w 0xa9c16c81f7091e 0x1902194c0f10ba6 0x3b407580c30122 0xb6419485d303ee) (w 0x1ae435284e281d7 0x7dc048800f001a 0x83415382d90653 0xd5c0ee434d81d6)))) (q (q (q (w 0x123c0d083c30582 0x11540e281b083bb 0x774160c5ef08b6 0x17ac1e586bd0bc2) (w 0x171c35c82c30722 0x4ac09380110bd2 0x2fc2d6836d022a 0xd3407780ed0152)) (q (w 0x83415382d903ee 0x156c17b41dd81d6 0xbda1abc6b9069b 0x1b0c35c836d8c4e) (w 0xa9c16c81f7051a 0x120a0eec1dd0c82 0xca40ee41f78832 0xb6415380eb041a))) (q (q (w 0x776196845a81d7 0xcb422a81c508b5 0x7140d8845a838b 0x4a40f341c5865a) (w 0x1b0c1a18370854f 0xa2c1f042d9851a 0xdbe0d0844a8653 0xe9e15684110819)) (q (w 0x19521edc1a103ad 0xdb6145856b06da 0xffe1a183650c51 0x1036004800b07c1) (w 0xcc2225c08f03cd 0xa14185447b868a 0x123e11281e88617 0xf0c224449982f6)))))))) (q (q (q (q (q (q (q (w 0x102416d840e898b 0xbae13f82ea85b7 0xd7a267c3010871 0x1acc24844e18102) (w 0x128c26b44ef846e 0x11c076414f829e 0x5d227dc08509af 0x44a29dc1770012)) (q (w 0x2240f4454182a6 0x157c3284547824e 0x5ac29d455588ae 0x156e12b85b88ab3) (w 0x3ba2aec04702f1 0xf241f0456b808e 0x188e1e483dc8af3 0x5d2313c1c7044d))) (q (q (w 0x1bd2320c13d0272 0x9dc1f04105820a 0x193612487368c8f 0x138a328c345065d) (w 0x1022330c17b02aa 0x8aa214c1550852 0x171a0b2c15302ca 0x6fc313466584aa)) (q (w 0x4f409c81728c4f 0x19a6093817a82e7 0x19b62ad80470cca 0x1572334c0470cd1) (w 0x8040898163024e 0x19b42ad866503fe 0x49c0df81e88cdb 0x1572341c66d0416)))) (q (q (q (w 0x1a0a09cc13d0272 0xba209cc1390126 0x4e431f455d8566 0x18fe02386f28273) (w 0x15aa341c1270931 0x49c0f446978122 0x39c33682070d33 0x39e09c8697044a)) (q (w 0x18fa103c0bd0d2d 0x189c10140e781ce 0x4e4073804702e6 0x39e07386690cda) (w 0x145a09cc0c30455 0xb120b9c2b5055e 0x1904089420382ae 0x18fe0958178858b))) (q (q (w 0x1d6a334c11d0ed5 0x63408946a1800e 0x10d2354c1910d4b 0x92c3b3443587ca) (w 0x1ace159838c8d57 0xe52189c31304e9 0x104c31546b58182 0x1ae609583e08c57)) (q (w 0x18761e1861d0afd 0xfca35dc37b0b31 0xdec2cf42a38546 0x78a365c5e10d87) (w 0x4ec0bc41b5836a 0xb242fe413b827e 0x19242dc45fd84de 0x1bae03880a68c93))))) (q (q (q (q (w 0xd3e1a780710705 0x4121c1c3bd09c1 0x25434c44e1810a 0xefe1df87068de7) (w 0x1cc21dcc3b90c85 0xef439e4643877a 0x16061db8580877b 0x13ba37ac2530e49)) (q (w 0x9641dc44ef84a6 0xed61da874684b3 0xd5a1dcc25b0779 0x5a42164357809a) (w 0x1274259803882d3 0x157c23884568073 0x11c6003870e877b 0xf52259c1270e59))) (q (q (w 0x4540bc47078786 0x14e41e3470f8062 0x1c8609381788a73 0xfca392c00703cd) (w 0x3a2398c3dd053e 0x49c22540e9810e 0x163c18085da8897 0x125e02584968603)) (q (w 0xb6e20482db085d 0x782217c3e50be5 0x10022f9c127011e 0x2340f247358566) (w 0x15560d78554811b 0x17e239bc1a90225 0x170a2fdc5fb08be 0xcb422a45c38d76)))) (q (q (q (w 0x1cf606083968d77 0x8b411582470e6d 0x6bc37887288e8f 0x48439b81e48de3) (w 0x12c0bd41e5801a 0x1d5e35081e88ea7 0x1c92105c1a90415 0x1c0bd47258012)) (q (w 0xb6c0b684088eb7 0x1d76156839885b7 0x182a3b3c12903c5 0xde423b45738ae6) (w 0x76220ec41d0ec2 0x189c16247618342 0x1dc61228228858b 0xbb22bac5750dc1))) (q (q (w 0x1792370c60f0a26 0xf6a3bac5db0566 0x2b42d443db84a6 0x3d607a858e8eef) (w 0x76a14ec32d0539 0x94c27647798102 0x102421d82da89db 0x7960f281e685b7)) (q (w 0x85c10c802302a1 0xc7c1b7415184a6 0x168407b85ba86df 0x15960f985648b77) (w 0x14ea3bdc11d02f1 0xbda16dc15705b6 0x49c0ba46af8d5e 0x1dfe2aa86f08efb)))))) (q (q (q (q (q (w 0x12c2299c0eb0a65 0x4ac37f478181d6 0x1e0e35082a68dff 0x4a4398813f0286) (w 0x14cc13446598cb2 0x1e1626481188a67 0x4ee1ee813b0e61 0x127a3c3c2d10865)) (q (w 0x15141fe47858f0a 0x1e2e02584e28f13 0x1c823c6c04b0e41 0x6443be478f8e4a) (w 0x1e4602386e28efb 0x107a3c9c0b507b1 0x61c267441f898e 0x116c2af832e898f))) (q (q (w 0x133e018817888b7 0x12c23c9c0b10f25 0x132424f479584a6 0x19c612986708993) (w 0xf623cbc793093d 0x13d4131479980fa 0xc46188831284c7 0x1bf2189c3c30899)) (q (w 0xcfc23446fd8286 0x108a19fc47908fa 0x150c20043b38766 0x1baa211c3c30dca) (w 0x137c0d3446983fe 0x127425c80ba834f 0x11f602581788177 0x69a25cc17d0e1d)))) (q (q (q (w 0x12c31f406b80d6 0x137e0c18268834f 0x5da387c1ed093d 0x1e6e0a981778316) (w 0x16660f981fd0b31 0x1e760c7811b02f1 0x6560ca81970225 0x1c523cfc1f30b11)) (q (w 0x48c0da44038806 0x177c04085c4836b 0x34601480d08bbf 0x34238ac0b90b7d) (w 0x1c404f40d1849e 0x1c412680ce8f43 0x1ce61008738849b 0x13b2041c4b50105))) (q (q (w 0x81405244b58342 0x1e9618d85008f47 0x1b1a0b1c1630225 0x1da437747a7800e) (w 0xa8e15182f68ddf 0xdc20dac10f0369 0x12c4349428b8516 0x1312349c3e50963)) (q (w 0x13162fc85f70bf6 0x148e29186070b55 0x85a10cc2530431 0xeec175421784a6) (w 0xeee1db855c85d7 0x8722aec1a90ae9 0x9542b2421d84a6 0x86e129821a8acb))))) (q (q (q (q (w 0x1de22bac3b70dc1 0x94c3b045ab84b6 0x1b8612d87008bf7 0xb1a1dbc3b70d65) (w 0x1a3c198834504e6 0xd1620985ea858f 0x19da278c08f09e1 0x4a439846778236)) (q (w 0x39e073844a8d67 0xe52380c1af08b5 0x4040744731875e 0xc4e18f831281d3) (w 0x136a26fc1fb09bd 0xf0c39a44db82b6 0x1da6022876c8ec3 0x1912191c3230f49))) (q (q (w 0x49c3c54779835e 0x5ec09e85408f17 0x1bf40da47a582f2 0x1bf60f985ca836b) (w 0x1612304c00b0c11 0x9922c2c0f901e6 0x3d42dc47a983e6 0x94c39940f58b3e)) (q (w 0x167c07f858e8e67 0x1c0e078870281ff 0x76a3d5c1fd0e65 0x17b20fac1f5022e) (w 0xa1c2ff4345868a 0x16b407985b88f5b 0x1ec60fc849e8f5f 0x6c60d886530dd5)))) (q (q (q (w 0x1e0a329c59904d1 0x1502375c17d03d6 0x1a8438b4541835a 0x8ac2a082288f67) (w 0x1dae095876a8a83 0xa4432547b58326 0x1ae614886b88f6f 0x14ea1a2c3450be1)) (q (w 0x3f42c347b982fa 0x1ee413445a58b4a 0xe2e075838a8f73 0x37a2c2c5850b49) (w 0x3ac07140df81d6 0xd76075835c81c7 0x392070c0eb01c1 0x3ac1c640e581d6))) (q (q (w 0xe260758388871b 0xd8a1b0c0eb06c1 0x3ac1af436381d6 0xe3e075838e86bf) (w 0xbb2174c0eb05d1 0x3ac30942ed81d6 0x181607586048b4b 0x1b9a27fc0eb09fd)) (q (w 0x3ac30d461381d6 0x976075825c8c37 0x15f2248c0eb0921 0x3ac372457d81d6) (w 0x183e075860e8dcb 0x8722bfc0eb0afd 0x3ac2c1421d81d6 0x1b9e07587128b07))))))) (q (q (q (q (q (q (w 0x1bd2389c0eb0f29 0x3ac27746f581d6 0x18ae075862a89df 0x111a30ec0eb0c39) (w 0x3ac30a444781d6 0x15ce07585728c2b 0x1592276c0eb09d9 0x3ac2bb456581d6)) (q (w 0x108e07584228aef 0x12d210dc0eb0435 0x3ac34944b581d6 0x148e07585228d27) (w 0x1842258c0eb0961 0x77c3ad40eb81d6 0x1846293860e83bf 0xd8a3adc52106c1))) (q (q (w 0x181c3bb4795897e 0x1bac132477781be 0x62c3b546eb84ce 0x1d5604a87548f77) (w 0x1d1a3dec39b0d6d 0x8040a347478182 0x37a091c12307e2 0x18e03b809900c6)) (q (w 0x39403bc4ad0c1d 0x15602a80d281bf 0x12443c084fd0e95 0x1b920a3c253046e) (w 0x1e0413142018ce6 0xfc638d848c84c7 0xd7a38dc1570aad 0xd3417c451d8a3a)))) (q (q (q (w 0x1134386838e869b 0x1d2e11787bc8e1b 0xe2a3dec12907c1 0x12f41c747bf863e) (w 0x17560d085d4897b 0x1f062e985310b59 0x148e29187770ba1 0x15fa3bbc1570f71)) (q (w 0x1e41af47c38d0a 0x1a1423a47c586f6 0x5da23ac57f0a66 0xd64176417782aa) (w 0xd8a1acc51301ca 0xb9e1c780e505ce 0xe62342c6d70921 0x1b142bf46d78586))) (q (q (w 0x5c044865e8d8b 0x197e2a2857e802f 0x76c0db80670941 0x13f4274826503ae) (w 0x14cc24881850302 0x6de0db84a08f8f 0x183a250c12b0ea5 0xacc36247c98a26)) (q (w 0x1f2e159838e8d8b 0x17142e085c9063e 0x17ec239836e8f9b 0x14a427480810706) (w 0xc7c29282090a3e 0xbfc17e850886df 0x11ce3ad860e8707 0x6ec34e452584fe))))) (q (q (q (q (w 0x18c04c813502be 0x1ec2031c09b04d2 0x99c132817f0306 0x19040b581128133) (w 0x49c04dc1c702ea 0x4d410f81e8826b 0x1c3209ac637024e 0x2a42fb82b30786)) (q (w 0x3bc31985dd0bea 0x66c02387530cfe 0x4d409c85e7063e 0x1b1c2fc80e70bc6) (w 0x39e09381e9024e 0x39c0f482250ad5 0xefa073c1270ab6 0x9a427a84bb0c72))) (q (q (w 0x39c0ba809b02fa 0x3e402585dd03d6 0xf42c980470b7a 0x18dc0d481270f4a) (w 0x6f416783b28137 0xff4200847f0892 0x5fc26283c304ca 0x17d410484fd0a8a)) (q (w 0x15f4248857f0a66 0xf3c39b840d025e 0x5240ab81530bee 0x164c2de80f90136) (w 0x17e43d2803d008e 0x7ac0d4819b01ce 0x7a409386c70c6e 0x18c132409b824e)))) (q (q (q (w 0x7425b84ad09ea 0x169430787810b06 0x7f42de855b01ee 0x2542d185e306f6) (w 0x26c04780750112 0x26e2ad86e480c7 0x183a073c0f30c09 0x197c200412f8a42)) (q (w 0xd842ef85b6826b 0x156c299417f876a 0x6ee16a841e8307 0xc9a10ec1a10439) (w 0xed61b083630672 0x38220fc2310219 0x7b40f782330f2e 0x124429985770986))) (q (q (w 0x864118849e83db 0x1c3a25bc0dd0f32 0x12dc2c184ff0f26 0x12de24884af0d36) (w 0x12da0ddc1610375 0x7b411981ef006e 0x1e0427a826704d2 0x75c107826483db)) (q (w 0x16e2107c1310266 0xb5c16e425b84b6 0xfc41a3848c85bb 0xd1e12583af0d6a) (w 0x5e202ac05700a9 0x1e541dc43f182fa 0x1a940ba44bb8102 0x16e2262c1a90efa)))))) (q (q (q (q (q (w 0x17a207bc59f01ee 0xc042f645298d02 0x10260ab84088603 0x37a03bc07704b1) (w 0xd8206fc0d504b6 0x124371425980f6 0x199404785b884b7 0x4f40df81128b47)) (q (w 0x49c0bc866103d2 0x17ca2dbc04d0896 0x49c3a9866d044a 0x3b42db80bd0216) (w 0x13433285a30cf2 0xb0c063410b8b72 0x49c0bd848f02b2 0x15c35f804d0cf2))) (q (q (w 0x13407681030316 0x1340858721011e 0x173a063c6650b72 0x31c33282530d06) (w 0x16e402385b901de 0x31e2dc8665011e 0x31e06380d50ab5 0x40e17c82d705ed)) (q (w 0x1a32085c0110c3d 0x1b1c1ef8007087a 0x1b1a0acc12d051e 0x18ca16bc011001e) (w 0x49c36385a3800e 0x176c0ac877f0796 0xa6c1f941598926 0x1c9a2dbc64507be)))) (q (q (q (w 0x115c2aa83910912 0x6bc16483cb0d9a 0x92c24a44898de2 0x101431d822d018a) (w 0x16dc24486a308b6 0x1c17b810305f2 0x6bc0068095011e 0x6bc34c448985ae)) (q (w 0x243d344898912 0x155423687a48013 0x12c2236c1af08ae 0xf2c1ef83e306f6) (w 0x17640f580c708da 0x22404a86330b36 0x2437882d70d8e 0x5660ac8489024e))) (q (q (w 0x14ea1d5c3ab09b1 0x444326446d8446 0x1e42088c169085a 0x54083442d8186) (w 0xc2a02ec05f00ba 0x147427a405f807e 0x11ac1958458820f 0x122639887ae8617)) (q (w 0x48a26cc24b0e39 0x9bc3d64123832e 0x1476129853084df 0x39a075c25301d5) (w 0x8940ef40e784ae 0x446088842a83bf 0x12ea0bfc35302fd 0x1dea01ac27f006a))))) (q (q (q (q (w 0x2142b542578096 0x92412281128857 0x4fc02582a2848b 0x926147864b034e) (w 0x1aa151c1f30b65 0x141c370823b003a 0x130c27482650772 0x12e42d544bb89fa)) (q (w 0x133e0be84ce8a63 0x16b20fbc23903ed 0x2e43e540af815e 0x5560aa853a8473) (w 0x11d22aac1370df1 0x180c3a74475830e 0x7cc2df456b8bda 0x173e0f987328b6f))) (q (q (w 0x161e2de81870b0d 0x46c33b813d0e51 0x16a412085d68237 0x9fc1ae45a98b62) (w 0xe5c23d83988b63 0x11340cd866e8733 0x11ee22183c1079a 0x163a2ebc0110c65)) (q (w 0x148a07ec5ad01fa 0x127a25fc35f097e 0x4cc24381b902c2 0xeb20b0c26704ca) (w 0x86410b802302b6 0x6e60c781128047 0x1ada10bc2d50745 0x4ac0bd42018402)))) (q (q (q (w 0x148e03a84fe84cf 0xeda2ecc6a70b91 0xf0c37b45dd8c22 0x72405045e384fe) (w 0x12b41ac41c9814a 0x17041df858886b3 0x160c3078081095a 0x162638a85c4877f)) (q (w 0xfea2cbc37b0b2d 0x16b2169c2cb05a6 0x441a645f381f6 0x1816026817b0bf3) (w 0x11c2308c51305d9 0x4bc1b1461f865a 0x164c07c85bc8c73 0x3c427880f68b27))) (q (q (w 0xc7c05c838e8b7b 0x18f631e83628c83 0x1a5406085850a65 0x5e40be81eb0f4a) (w 0x17a421185ea8b0b 0x78400782f9055a 0x1d4c0a480c70352 0x18d41e787410096)) (q (w 0x191609382e502b2 0xbe4112800f03c1 0x12c17281590732 0x14ca326c1270ea6) (w 0x108c2d085bb03fa 0x125c17d8439085e 0x1e042a881e50112 0x1914089819100c6))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c0a98149018e 0x1d04025817902fa 0xb940ac8635079e 0x193415685ef024e) (w 0x49c21680c70b0a 0x79617281590096 0x1c9212dc0c304b5 0xa6c351843d0ada)) (q (w 0xbc4096828f0e86 0x123c207412d8586 0xe641e68011001e 0x564161812d0d46) (w 0x1e92096c03f05ca 0x3c0f481e70352 0x82a178c2f90022 0x7a40f380150282))) (q (q (w 0x7f434941418026 0x1b0c2f685e90b3e 0x502105c2e5018e 0x17841058089024e) (w 0xf3c3a0830f007e 0x50609682e502b2 0xfc0a082ef05e1 0x82e1a180a08283)) (q (w 0x17b42f585290505 0x5242a28747032e 0x5421180610afe 0xab42de85eb0bd2) (w 0xfc06380c10732 0x3c409683cf0e82 0x1ebc17281590bde 0x65e0f2814104b6)))) (q (q (q (w 0x50417b81eb0dd9 0x1c82141c1e5007e 0x31c0cb853302fa 0x65e1728283007e) (w 0x17401781670ea5 0x96c3d7853302fa 0xeac0a08283007e 0xb940ac80c7032e)) (q (w 0x1aac0b48346805f 0xeac096802f09b2 0x1dcc1728159032e 0x7940a0810b007e) (w 0xbe431a82c8805f 0xbc39286ed0206 0xd340d486fa80bb 0x12c09386350f4a))) (q (q (w 0x3c427886488217 0xbc085805c825b 0x7a40a18736805f 0xb74179405d83ce) (w 0xfc14685ff0c5a 0x22416c80f1002a 0x5060ff87a08217 0x1cc050834b00a9)) (q (w 0xa40b5805b0c5a 0xa141c040558e76 0x5c39c801300e6 0x50402a81130242) (w 0x5408584f10f5e 0x224078812d007e 0x1561a4820a802f 0x6614280190555))))) (q (q (q (q (w 0x1b0200bc0170b79 0x10fc1ee410b821e 0x486095840d02f2 0x4ea096c6ef0dd1) (w 0xfca09dc40d0256 0xee20a0c2a9028a 0x130c27482690a62 0xc3c24b414589fa)) (q (w 0x65e1f8853282cf 0x11c093849901dd 0x156c0f2c08f0353 0x96e04484b28417) (w 0x1cba141c1870b21 0xa163de800f0352 0x7a42aa81bf02c5 0x82c2e342a98896))) (q (q (w 0x5bc154420b84aa 0x82c12985d28553 0x17ac2ee85da8417 0xaae1d7873c84a7) (w 0x2cc2c18069071d 0x168a034c60f0a4e 0xdec12c42d9801a 0xc8403f82e684b3)) (q (w 0xbbe0df866e85cf 0xf7a178c1f30d09 0xb1209fc13f026e 0x84427f42f382d6) (w 0xed217bc5830d0a 0xbcc11343438a36 0xbce09481750ece 0x8521a3c6ed0cf9)))) (q (q (q (w 0xebc18b8397055a 0x1d2c11542158e62 0xff41568149072e 0xeea1a5c4130db6) (w 0x24c0d443818f92 0x11e413084388127 0xf2421282a48353 0xed62bc85ee8757)) (q (w 0xe620eec1dd0bdd 0xdec2ce43998186 0xd861b08363063e 0xa8c0c1c5870305) (w 0xfcc0a180a68547 0x98425840a78282 0x15441f582ff0872 0x1ec2cf42ff8f02))) (q (q (w 0xdee3e1843880f7 0xeee18f845f088d 0xfae05b82b5071d 0x17ba173c0b305cd) (w 0x6ac2f7432d865a 0x6b60d685ee8357 0x17ba216c4570bdd 0x11642f7442f88aa)) (q (w 0xf261e485ee887b 0xf3a22ac44308dd 0x114c2f743cf8886 0x113e22785ee88a7) (w 0x17ba0d9c4430365 0xcac2f7445788d6 0xcc622183308657 0x17ba19ac4430669)))))) (q (q (q (q (q (w 0x6bc2f7445188a2 0xf3622183cc835f 0x17ba22cc6cd0bdd 0x157c2f7446b8d8e) (w 0x123e221872e88df 0x17ba16fc44305bd 0x110c39641c5838a 0xa9615285ee8933)) (q (w 0x17ba1dec3bd0bdd 0x1bc42f744f18d76 0x14c631d85ee8a37 0x17ba2aac7290bdd) (w 0x15742f7455b8e22 0xa7614e85ee8abb 0x17ba2afc7230bdd 0x110c0da445b88b6))) (q (q (w 0x15062a085ee836b 0xb1a2b6c6c90bdd 0x188c2f742c78886 0x44622181108af3) (w 0x1c7a0acc1590bdd 0x110c19945858886 0xc2e18585ee8667 0x17ba004c0090bdd)) (q (w 0x1de42f742d785ae 0x46e08d85ee8b0f 0xa12259c4430965 0x110c12d42858886) (w 0x4b609685ee84b7 0x17ba2cec7010bdd 0xeac2f745a18c3e 0xe6622183988757)))) (q (q (q (w 0x1792221c603098d 0x157c08944c78716 0x1ac429d83cb02a6 0x168e12282268abf) (w 0x2a418b8255098d 0x30c35e80930b8e 0x5b424644c78d2e 0x8840d684f30226)) (q (w 0x1a1c2af816f0b46 0x1af419984c70736 0x4ac008811d0e8a 0x11c34b80c3040e) (w 0x5e40be8564823b 0x3b407885c7023a 0x24e04980470122 0x47610583a10bb9))) (q (q (w 0xbc20b7c32d0d1d 0x1664299420784aa 0x9560d084fe8443 0xbc62bf83c30f11) (w 0x120a199c3e50e0d 0x85e22f860b042e 0x10ba1d0c19b0879 0xc3c35744c7862e)) (q (w 0x13043e0455f808a 0x2be05785e48b47 0x11e60f984f908f1 0x167a08cc11903ad) (w 0x11741d041d78be6 0xc6c1a084468743 0xa5c13e83d28637 0x33c0e181b2852f))))) (q (q (q (q (w 0x55c1e740cf8452 0x16ee31983ce89f3 0x55c133c04704cd 0x128427c86fe8b7b) (w 0x5f426082628943 0x13e6332822f0c7e 0xd82239c64708e5 0x13fc0cd86d90c8e)) (q (w 0x147c2cc84730b86 0x199404285e10afa 0x1f321b0c5bd079e 0x2a406180f10aca) (w 0x1b9433180ef01da 0x11cc03a836088e7 0x5f42de86650bc2 0x128427c812b02f2))) (q (q (w 0x16ec1424361808e 0xa1602383610252 0x165a239c0950965 0x4bc1af44a18112) (w 0xb9406384a1025f 0x12862da831700ea 0x12841b3c3670ea9 0x181c05c84bc8943)) (q (w 0x1c351878a8967 0x12fa25ec367005e 0x178408486cb019a 0xb617280c7005a) (w 0x7ac13486cb020d 0x1e7408981ab03c6 0x5e4330817d005a 0xbc00380c90bc2)))) (q (q (q (w 0xc5c03a82e5018e 0x9cc328800d0942 0x12f419a832f0692 0x9d2016c08906ce) (w 0x40c1e7829b0656 0x1c1f086a3092e 0xb404480f68193 0x179425985d2805b)) (q (w 0xb940638638819b 0x9dc03a85e1062e 0x163a016c02d06d6 0x14841af85ed08ea) (w 0xc1c32485e10c1e 0x1d417280c70656 0x41e24b82fb062e 0x42624b84410d41))) (q (q (w 0x125c08383310d16 0x6842c285d2820f 0x108c1e18149089a 0x8242e385eb0bd2) (w 0x41c316832b0afa 0x1a8c18b82e5018e 0xbe41c882ad092e 0x3240168007001e)) (q (w 0x1d22016c00f001a 0x125a083c7810aa2 0xcbc1398271062a 0x41a084c109005a) (w 0xed42f485ed07e2 0x125c17c82fb0592 0x3c00682e5018e 0xcbc1398335000e))))))) (q (q (q (q (q (q (w 0xb6016810902ce 0xb6406641078116 0x426202817a819b 0xbe415680cd0b71) (w 0xdac18b8075000e 0x41c07b40cd805a 0x1c35140cd819a 0x336016836b019a)) (q (w 0x41e016836b0c41 0x150c2f586ad0801 0xf3c19485290dca 0xab400382e5018e) (w 0xcb40668107001a 0x1c1a64107805a 0x334016810706d6 0x65a066c08f005b))) (q (q (w 0xb94063800d0092 0x3342e381f1005a 0x41e01680850b3e 0xf8419a83c90591) (w 0xbe4048800d0192 0xb4024800f0206 0xbe408483ca8193 0x66c04b85228207)) (q (w 0xb94063846f0b3e 0x21406681070b8e 0xb94063812f005a 0xcd42f0831700ea) (w 0x2160168091065e 0x197204bc19b08b5 0x32408180850722 0x34024800f05f2)))) (q (q (q (w 0xb608380f1005a 0x1261b4837d0c51 0x2161fe83c10859 0xfea063c45d085d) (w 0x15bc19340c9868a 0x149431c833900da 0x16942c1801d04fe 0x1b3c016828a80db)) (q (w 0x69c220868c819b 0xcb409641038096 0x426025875e820f 0x1962096c19102f1) (w 0x133c071412f8792 0x38e27e84c304d2 0x59e01b80b701c1 0x44a08fc11f0259))) (q (q (w 0xb1428d412d83fe 0x14ca0cbc531048e 0x14720d3c18701f2 0xf2435c40fb81f6) (w 0x1894229837283c7 0xdb20f8c7170522 0xa5423b41ff80ea 0x9a2123c3e707a6)) (q (w 0xe04176804f00a2 0x13f42bf85110566 0x1402027c20b0922 0xe241c7801d0dce) (w 0xde41bb86d10aea 0x1dda00ec20b063e 0x7541b140518416 0x17da0eac20b0c3a))))) (q (q (q (q (w 0x82c3df42738786 0x1ea430083b88517 0x82c30d429b8416 0x9a610582688593) (w 0x392070c20b01c1 0x82c0ec40e58416 0x76e10581da83b3 0x1692132c20b04c9)) (q (w 0x82c36a42ed8416 0xc5610584fe860f 0x1e02193c20b0c25 0x82c12e43298416) (w 0xcc6105849084bb 0x183a19ac20b0af9 0x82c2bf43398416 0xd261058582868b))) (q (q (w 0x13921b3c20b08c9 0x82c2c043698416 0xe06105876486d7 0x18aa1c4c20b0cd5) (w 0x82c22343918416 0xf9e1058614876b 0x15da1fec20b0ae5 0x82c21144018416)) (q (w 0x108e1058692880b 0x12aa220c20b0961 0x82c32944478416 0x119610587b888a7) (w 0x7d21c5c20b0715 0x82c37541f58416 0x11d6105853288df 0x1f1a23bc20b0f81)))) (q (q (q (w 0x82c25b44918416 0x128610584de892f 0x149204cc20b0131 0x82c0f644ab8416) (w 0x83e105820e83db 0x1b1209ac20b0269 0x82c25d44b18416 0xefe10583be8967)) (q (w 0x1da25bc20b0d09 0x82c1ac40778416 0x586105816086b3 0x94a25dc20b0bb1) (w 0x82c0a242538416 0x1a61058068828b 0xbda1bdc20b06f5 0x82c1dd42f78416))) (q (q (w 0xb9e10582e68777 0x88217fc20b05fd 0x82c23c42218416 0x12f610587a888f3) (w 0x95225fc20b0c71 0x82c10042558416 0xbc610582f08403 0x462131c20b04c5)) (q (w 0x82c18d41198416 0x1b6105806c8637 0x59a071c20b01c5 0x82c0d341678416) (w 0x82e10585a2834f 0xb2616483a10629 0x12fa1b0c09306c1 0x61c3cf43a1862e)))))) (q (q (q (q (q (w 0xcc427e840104ca 0xfec0ae814e899f 0x1dca0aec2b30e6a 0x7ac1ad43fb807a) (w 0x44a10cc2650432 0x11742634265827a 0x5321adc60d0b62 0x74c1a4414d856e)) (q (w 0x7c1d641d389da 0xb061e482c0898f 0x137e014824f01a5 0xc12209c4130961) (w 0xce2136c26d0a2a 0x172a272c27f0c22 0xbbc15344f98baa 0x13fe00f803885df))) (q (q (w 0x13ae33884eb0979 0x1922041c49b0105 0x540e445018316 0x1cc13a45118116) (w 0x72c0df843c8a2b 0xdb402480cc837f 0x18417180588093 0x11c07880ec80b3)) (q (w 0x16a048c09100c3 0x3c41bf802b007a 0x3dc32480150f5e 0xa1c34841cb8122) (w 0xac01482750226 0xa4304805a8053 0x144405080a500e6 0x192404580150396)))) (q (q (q (w 0x24407880f70f5e 0xae04886488053 0x244015801501ed 0x5ec09e81628057) (w 0x4f4334405b82f2 0x4f4280811282c7 0x9d402c8511014a 0x284039860904de)) (q (w 0x1ebc07b802b0116 0x1ce04880f10c92 0x34c0e381630225 0x1ebc078809d09be) (w 0x12541bf82e30542 0xa4324837d0622 0x27604880f700e6 0x4a050c6690c91))) (q (q (w 0x44c0508053026e 0x19241888495049e 0x1ebc078809f00e2 0xf9c2f6405381ee) (w 0x115422786250bd2 0x1c4029848d08ba 0x3c41b2809d013e 0xdd404587af0056)) (q (w 0x12541bf82e10542 0xa4324837d0622 0x14e04880f700e6 0x123422e85530bd9) (w 0x1254170837505f6 0x11c402c817d0542 0x17a4078837f0056 0x22c02983730522))))) (q (q (q (q (w 0x3dc039837d0622 0x27601480910c92 0x3c404f80710371 0x28632487af01ee) (w 0x93c05081c704c9 0x14c2388059013a 0x1ebc01580f1092a 0x19241be83110116)) (q (w 0x24407b807306fe 0x97c12a40298052 0x61424f402b896a 0x1660a4876880a7) (w 0x1ce1b883ff06e5 0xc22048c02f0f15 0x16b204ec73f051e 0x14e414b40a1875e))) (q (q (w 0x11ba069c173094a 0x4540ed4137846e 0x58e2b485e4827b 0x141a0b9c1b50d65) (w 0xce425685c702c6 0x16c15341b58bc2 0x5560c581548373 0x6e208cc4c90231)) (q (w 0x3ea0dcc12905de 0xc40dc40fb83fa 0x12b41a480e100ea 0x71e0b181b98672) (w 0x174c2e385cf0be1 0x72e19884fd0926 0xf24090424f838e 0x98c26981da84bf)))) (q (q (q (w 0xdc260849b046e 0x2e42e3808101be 0x198c173833109d2 0xce429084ad0136) (w 0x99601485e101aa 0x5d411b81490435 0xf440c982650252 0x17c406a80b90c92)) (q (w 0x179412785d30926 0xa1e098811884df 0x4b2150c23709d5 0x64c09187830f76) (w 0x2040f185e0825b 0x1dc01881fe83c7 0x8cc20f41ff81d6 0xf6425180990942))) (q (q (w 0x1e2c1e487408133 0xb8611b84b6854f 0x176c171c1930abd 0x93c06a864904de) (w 0x9be0948498849f 0xbbe01b8185092d 0x13ac11980770aca 0x2e42ed85c70bda)) (q (w 0x17940e3824f0ba6 0x6d40ff85d28613 0x6d62f281c70612 0xc6c03a8279097d) (w 0x17840b983c108f6 0x20401541ff8052 0xfac15781ff0b8e 0x149c34f82e7071e)))))))) (q (q (q (q (q (q (q (w 0x26c14584c30a42 0x58c18f83310672 0x3542ed85d30bca 0x6d401485e1049e) (w 0x14ac01083d88057 0x1d41d281a301ca 0x11ec1dd831b089a 0xcc426181730782)) (q (w 0xce4293838f059a 0x1a7c05c828b063e 0x178407980d50136 0x18f2010c5d30052) (w 0x139c1568521008a 0x2041b785fb071e 0xc7c01085c70982 0x174c2f2864902c6))) (q (q (w 0xa42f0824f01aa 0x122010c02b036a 0x17b2015c0770062 0x8c40294049849e) (w 0x12dc23a87990466 0x3ac01b84c10b8e 0x1240e385d300ee 0xa9a029c5e50bb6)) (q (w 0x11404e41a38042 0xf2437f8052813b 0xac2cc41b58042 0x2740d3858e8057) (w 0x204075402b8056 0x12401585e10b8e 0x174c0da81c700a6 0x1634022836c8057)))) (q (q (q (w 0xbdc0d380750bbe 0x17442f385c503e6 0x93c02981c70056 0x12601884e28057) (w 0xacc11c83590252 0xa42f085db0bd6 0x14e19c85270172 0x27601e812909c5)) (q (w 0x842e9812f00a5 0x14e2f2824f0056 0xf2426080970629 0x17842e380810042) (w 0x1c6204bc02b0052 0x14dc29783a5078a 0xdc25184a50676 0xb9c06f823904ca))) (q (q (w 0x174c0b185eb04a6 0x2043d780cb0bb6 0xcc426185e10b8e 0x150c19c85270a42) (w 0x32e01480d50136 0x32a0dac3c108b5 0x14c04b802107a2 0x29a029c5e50056)) (q (w 0xf242bc829f0a2a 0x68c0294097854a 0x841e486fe814f 0x454024402180a6) (w 0xcc427485ab0093 0x2040b184c101be 0x8401485e10b8e 0xd1a010c02b014e))))) (q (q (q (q (w 0xc40f58179087e 0x9bc03a82ed01c6 0x85a015c3310252 0x13dc19e82990ce6) (w 0xe2423c83690156 0x8dc22f82a10b9e 0x124c2f885c70982 0x841c2802b0ba6)) (q (w 0x11341e081728057 0x17c42d68731062e 0x8dc11a80a90422 0x1c4c27a846f0372) (w 0x8c40c2811880a7 0x12f40f680a78466 0x14c2e384c10342 0x26c27a84e90d3e))) (q (q (w 0x17b42ed87130662 0xf4406a802b0ba6 0x32e12f80538042 0xbb4071c18105dd) (w 0x171c0f1811983da 0x174c06585ed025e 0x40c029c5db00a6 0x11d2029c0530492)) (q (w 0xcac16040cb83d6 0x71e0f982f68347 0xebc14981470be1 0x78e3d7839b0752) (w 0x14c06a825b01ed 0x1304040825483ff 0x17840ff824f8b8e 0x7fe02980290ba6)))) (q (q (q (w 0x1cea12ac01500a9 0x48c2348113032a 0x48e1e4840d002a 0x9d418882890d11) (w 0xeac21281230346 0x1e8a091c0150792 0x6c400681250ab6 0xf2421382a5012e)) (q (w 0x540918495025e 0x1ebc07b80f10042 0x7fc02980d50c92 0x341e78172801b) (w 0x8c414340538056 0x12f404bc3db0466 0x172c37e84f90aca 0xcd4254832909ea))) (q (q (w 0x68405384bc8247 0x48c2e384c10aca 0xcd427a84a90ba6 0xf4401580530652) (w 0x174c12785e08057 0x4b40b940538052 0xac07b864900a6 0xae00683cf01aa)) (q (w 0x13d424981370be1 0x4d2053c5d30652 0x16b410983af08ce 0x13d405480ab08de) (w 0x19641e083290372 0x174c05384950bd6 0x1922053c00d0042 0x3406a80a7013a)))))) (q (q (q (q (q (w 0x29e04081c6813b 0x532091c09d0395 0x4340e284a30782 0x1f42f085430462) (w 0x26c25b8181030a 0x17b40f68119014e 0x174c2ed85c70982 0x8406a81230bd6)) (q (w 0x1f604e802b001a 0x7dc20c845d0109 0x193c09881890296 0x3e421884930be2) (w 0x150c194857109ea 0xc540ce819b0136 0xcd425485ab0102 0xa42f080d50ba6))) (q (q (w 0xfb419f40858b8e 0xdc252869b0ac6 0x159c119821101be 0xc540ce819f0652) (w 0x6040c2878481bf 0x8dc06f410d84c6 0x16ac04285ed021a 0xcd418a84a9033a)) (q (w 0x176c2e380810982 0xa42f085d30bd6 0x341e8809d00fa 0x1d4164407d8056) (w 0xcb41ba81f30caa 0x1782042c0cd0b8e 0x174c2e38085014e 0x84015809d00fa)))) (q (q (q (w 0x3541718648810b 0xc2c15680c8814f 0xf8431682f90782 0xa3c39f803f022a) (w 0x66c254854303b6 0x29c18a83350136 0x17ac2e380810982 0x21401485e10c92)) (q (w 0xac006807d013a 0x1792010c0d50042 0x8542d6402b84a6 0x7201fc0a90156) (w 0x1fc18f85b104fe 0x56c10783ac80fb 0x15ac10e856508c6 0x1f42f084730b8e))) (q (q (w 0x17a42ed80eb02ce 0x13d424985e502c6 0x144c25683290ace 0x12a419c85270a42) (w 0x79a03ec021066a 0xf5c08a84b90196 0xcd429e807304ee 0xb3436e40738062)) (q (w 0x216145864100fe 0x118c0c08185098d 0x171c2b58565043a 0x1d404285e100e6) (w 0x17a42f6807701d6 0x1f417285e502c6 0xca419c85670a4e 0x174c1fa84930042))))) (q (q (q (q (w 0x10cc17d850c80fb 0x12fc06e84e4810b 0x1cc41cb8317055a 0x2a405585ad075e) (w 0xbf4210409d84fe 0xdec21a82330a92 0xdc25c821907b2 0x2741a480e100ea)) (q (w 0x9fc32183d7022a 0xfd423f84730bc2 0x154427a85e907ca 0x148425685d30e26) (w 0x12bc19a853d0672 0x10ca053c5db0662 0x123428584110706 0x11742318461045e))) (q (q (w 0x15ac2b284bd075e 0x176c05385c70416 0x17b403e85e907ca 0x159c2a884f50926) (w 0x29e01085d30e26 0xb0c20384110109 0x1c4c1f28551014e 0xf342e985e90bda)) (q (w 0x1f603e84930042 0x1a41ec831d0995 0x53411c827b0e32 0x149c2ed802b0eea) (w 0xd342f585e50672 0x1bdc03b82770062 0x58c2e985e90bda 0xcd429e85290bca)))) (q (q (q (w 0x1f406a809b0a86 0x178203bc0210926 0x141c03a80310ebe 0x124070408581c2) (w 0x17a42f6803f0666 0x1dc29485eb0ba6 0x12b429e82090a86 0x1f419c83350136)) (q (w 0xfe01080d50926 0x121424181fb0375 0x8dc39986f50702 0x15c42e985f108be) (w 0xfd401f832909ea 0x2342f040498862 0x8c20e859f0336 0xcf40f581f903fa))) (q (q (w 0x171c2b384af030a 0xcc437a83fd096e 0x8dc12e84790652 0x17c422f83e707ca) (w 0x1242e985e90bda 0x8e01f802107ea 0x12dc0be81eb0f1d 0x1c6419d86188093)) (q (w 0xe0412381f70266 0x14f42a184b707fa 0xed427a85670ae2 0xcd404d82370dea) (w 0x17a42f8845f0e26 0x8c29485eb0ba6 0x8e01080d5007e 0xfe16984150865))))))) (q (q (q (q (q (q (w 0x8441fe833b042d 0x1c2203bc0b90156 0x1cc42d6407d822e 0x171c04082f6811b) (w 0xb0c048409b8982 0xe5c2f4809d0bb6 0x8405480ab0142 0x234011832d0bc2)) (q (w 0x178404d80a90156 0x174c055808d065a 0x23601181630152 0x29e27280dd00d9) (w 0xa72046c08d0be1 0x2242cd40ab812a 0x2260f581fd0c6e 0x2e62538563067d))) (q (q (w 0x422064c1ab00b5 0x38c0f640cb812a 0xce0198098819b 0x26631b812700b5) (w 0x49c04c81ab03d1 0x384018834900ea 0x8c04cc339095a 0x3342f640dd811a)) (q (w 0x176c19c84ad01c2 0x174c24980dd0b8e 0x1cc2f440cd811a 0x152a039c5ed00ea) (w 0x1e7408940dd8356 0xcc2c780dd02ee 0xc419484f50b3e 0x178403f807900ea)))) (q (q (q (w 0xce425680e100e6 0x8c010878b0692 0x33404685d30926 0x384018875e8067) (w 0xd2403a8339095a 0x1e604d85e080e7 0x234066803300e6 0x15bc19240338ba6)) (q (w 0xce01985f080e7 0x171a046c3750845 0x58c04c409b8a0e 0x7c04140998046) (w 0x13b410d81fd00ce 0x174c11b87330b9e 0x12b40b1834901c2 0xd4c194833909ea))) (q (q (w 0x2dc03540838066 0x16fc2db85070dc2 0x1ca066c0230ba2 0xedc034838f073a) (w 0x38429380370566 0x762039c339095a 0x127a06ec1f5036e 0x3743cc806b00fa)) (q (w 0x1622035c0b70166 0xe04066407d8b9e 0x2cc03e809a8167 0x12b425480830bc2) (w 0xca419c833509ea 0x58203ec0330132 0xf6405d839b0482 0xab40128065072e))))) (q (q (q (q (w 0x13d41c280a700da 0x9605483290ae2 0x17a2032c0a90155 0x56c0a8406d80da) (w 0x135426e81a509de 0x12bc37a849d0002 0x8dc25b81f90662 0x2c405a83f503a2)) (q (w 0x1b403a86368003 0x22411b84b703d6 0x40488237096e 0x8403285e1070a) (w 0xcc2e9807d0046 0x7e403384da8003 0xd24276821b0266 0x8dc0e886f5096e))) (q (q (w 0xcc01185d30002 0x2a4045829c8003 0x8dc25b85c703a6 0x8dc25b859900f2) (w 0xcc03e80010ba6 0xb9c00e40018046 0x144c256836b04fe 0x7619c85270a42)) (q (w 0x74011c0170bb5 0x178401085e900a6 0xce2f280010052 0x1961c683a7090d) (w 0x12ac033c3790a2d 0xe3c27280db006e 0x1b42036c0290bc2 0x1b41c385b106f2)))) (q (q (q (w 0x1484173839f073a 0x178419c8527095a 0x19401540798052 0x8dc10d814900f2) (w 0x15c42f284930be2 0x176c19c85270652 0xabc282854c80fb 0x159c1c5838d0632)) (q (w 0x14dc19c85270652 0x16c2041c5030ac2 0x1b9c0368505070e 0x148428985370106) (w 0x178413f83390a4e 0x1b9c03640838052 0x178413f83b70566 0x141417f406d8052))) (q (q (w 0x8dc03c841b06ce 0x1b41e385370106 0x1f42f683e50dee 0xa42f085db04fe) (w 0x15c42a884f50bca 0xce429385130652 0xf6203ec3350a7a 0xde407284cb003e)) (q (w 0x16410d408386aa 0x192424985f1046e 0x16606a85e900fa 0x22613582d10c61) (w 0x133426883790a99 0x224045c3a50a5a 0xf941c7838d0676 0x24602282f48113)))))) (q (q (q (q (q (w 0x115c130808d06a1 0xc3431684390762 0xf9418b809105f6 0x18c41bc8422811b) (w 0x18b421c833704c2 0x2341c5809105f6 0x17841fa8089055a 0x159c2a880f30052)) (q (w 0xf9419c85270652 0x23632b83a48113 0x22c048c4150f0d 0x15441c7838d0676) (w 0xce429383290ace 0x19c063860c8117 0xddc0464099862e 0x9f4046409b86f2))) (q (q (w 0x26c306835d0682 0xac415c80990716 0x2241e585eb0116 0x1ebc07985e10be2) (w 0xca42b3864901ee 0xf9401483390a42 0x35400080210bd2 0x120413084348113)) (q (w 0x20c046c60d0846 0xe3419d8321073e 0x154401485e1071e 0x149c25683290ace) (w 0x1942f540838672 0xe4415d40658402 0xe7404683790606 0x20c0138065073e)))) (q (q (q (w 0x22411b821b0292 0xb9402c85ed07ca 0x159c2b8852700fa 0x178419483390aa2) (w 0x179401980f90052 0x58c2e980210bd2 0xde417f40338002 0xbaa02cc0290bc2)) (q (w 0x12ac15a80db01a6 0xce4293851300da 0x178419083350a7a 0x106c15a80670052) (w 0xca42a880290bc2 0x149c1c6838b07ca 0xcf404640658672 0x16420d81470746))) (q (q (w 0xf9419485670aa2 0x18b400c827480cf 0xdd405280550286 0xafc1af801b005a) (w 0xe5c18b81130bb6 0x122412680d1013a 0xa42f080f10142 0x1ebc07b83390a42)) (q (w 0x35c05480d50c92 0xddc165826c8033 0x12ac17584e506f2 0x144c01485e100ce) (w 0x91c03b401b8672 0x143429483b50892 0xca42b8856708be 0xc3c19a82090a7a))))) (q (q (q (q (w 0x17c400d85db0c92 0x17a406b80d90032 0x35407c80f3070a 0x1b5c1e5842e805b) (w 0xcac02f827480ab 0x117402a405f8c92 0x8dc1948571090a 0xb402f83950736)) (q (w 0x2a4324830f0a9e 0x642f8801b0bb6 0xe142f480d701b2 0xb606a80f901e6) (w 0xddc35b80910a11 0xd7c2f5876306f2 0xe541cb83170586 0xb42f681e307ca))) (q (q (w 0x17c411b801b0bb6 0x2a406b80d90032 0xe1407980f90bc2 0x148419485710aa2) (w 0x3542f480290672 0x111417e81a88033 0x3941b180370646 0x159c2a880290bc2)) (q (w 0xce429084ad0652 0x9541c9401b80b2 0x36c27282ad05be 0x3dc078801b00ea) (w 0xf9407980a10c92 0x9fc19a853d0dee 0xa42f080d50bd2 0x14dc1fa83c68037)))) (q (q (q (w 0xbf416e85050da6 0xe4c15682e9002a 0x12ac1b18031062e 0x144c25680f101ca) (w 0x192407b83390a42 0x9fc19a853d0dee 0xb606a80290bc2 0x14dc25282b7078d)) (q (w 0xd6c1bb85050706 0x1fc17584e505fa 0xf0400d802d01b6 0x9fc24985ed0dee) (w 0xca42b385e10bb6 0x14f419c85210a26 0x642f48029066a 0x3cc05080210ba6))) (q (q (w 0x1caa00dc0330002 0xf9410d833f0466 0x124c01c85ed003e 0x764072819d033e) (w 0x171c260808103ea 0x6c172801700a6 0x159c07c85e10be2 0x12a419c84ad0652)) (q (w 0x642f48029066a 0x8400080330ba6 0xdc1bc83228037 0x9fc07284ab06c6) (w 0xfdc20585ea803f 0x7c06d84e5055a 0xff424182d50822 0xa42f083cd08be)))))))))) (w 0x148425683290ae2 0x7e0a485e90672 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12482510879),(2,972886933268275348),(4,102816619290738),(6,129208119935007),(11,13893034017),(12,8486488594662595747867),(13,12483264543),(14,4243215057748434214943),(15,4665263728609237712300446815871002),(16,15503671327),(17,12281561121),(18,36390151968093990486555776143843385371),(20,1761313),(21,1053962173397303322),(23,117661637238967),(25,14631256095),(26,255041945254986797511415685137),(29,87971601793169),(31,111234531356220838533414989),(33,936862535235395729),(36,100609340874784),(39,3948013102775342137361),(40,1441281085924638752),(45,101716906524814),(46,8597025012095827361942),(48,10671538209),(49,131953946189936),(50,20771499908639708917512114693550104602),(51,309519165776183828584266473500),(52,409868250168680467),(53,3456770691647218830928316080210448506664771611),(54,7018540699152286714550895165825050),(57,2535583483127539239161829783756826),(60,309516143092704414135021199386),(61,83568722632727),(66,86445833302208075517870103),(69,20605346409167803801940615610016956442),(73,14429937823),(75,6287831734170912637580079249375281),(81,9335115471769533120691),(87,119857236893723),(92,930968390449340074185397207080),(100,6826119564421774819442),(101,14430101687),(103,544750443698991235197847158899),(110,51509897286394392717062857665607286802),(112,1288047087694594062),(114,1288046537603203086),(115,68722698215453),(116,824246153520562329),(122,86871620321313),(123,10604445729),(125,175925820104729),(126,10470162465),(127,10201727009),(129,16175128783),(130,87421443293329),(131,1135031365609906290),(133,131953543487632),(136,72544293987523164351414387),(141,1058448729051570290),(142,4612167953620597448730),(143,132506654679182),(144,16175128802),(154,58830449360938),(156,986391685037899935),(157,16108019938),(158,1396207697464320022),(159,127006882013353),(160,16108036233),(162,15975272211790069760031),(167,261232970529128458),(170,15772000401),(172,102816619053134),(174,896300930824261719805153918986),(178,102815948292238),(179,10551947481160811274251),(180,1080994218401956011),(183,8634062633025789968498),(191,846816880043695580120248672326),(193,8855148803290304872478),(203,842273747042017394),(211,62126165319697),(214,102816485367922),(215,102816619585650),(217,100067639189619),(218,981902378457251939),(223,115461137539186),(224,102816485294234),(228,7969808679346279465096),(230,138554908508349),(234,6936868843000473018281953585455155),(235,10470228001),(238,1017933926738837618),(239,842273747645980823),(242,12550856863),(248,8855477605104021061746),(257,1058470171877425339),(259,4026982432),(260,3449203),(269,32989308600346),(272,100065759068192),(290,139100906021032),(292,16108019919),(299,13892976809),(300,1540278906014588953),(303,132506923622514),(305,4026990640),(307,15503540383),(308,175925618933792),(313,8855491060922825105507),(320,3173218325932796346439),(321,1053921485226065969),(322,1040449174217416819),(331,13208332681419567013961),(333,3210003715041821712398),(337,8855256897383848738846),(340,824256050064777366),(341,1139531115805499549),(354,102816753746090),(355,8634062632476034154611),(363,109413957820530),(364,15772115095),(365,138554237534395),(368,68723436617760),(369,16174932113),(373,12322888959833724805134),(376,517973337956999210),(377,1040434330542162090),(384,131955220938833),(387,1441220603993653277),(393,111829881547431942942285874),(394,30790016974870),(403,47832447205401),(404,413),(405,120410819158130),(408,432),(410,420),(412,428),(417,1010262439420710375717817466898),(418,424),(420,17594266632214),(421,7708211984171665776226566818062434),(422,1053962173465280654),(423,977391082450165909),(427,1053962173465280671),(432,1040434330474897523),(433,1540278906820018198),(460,8080637785668265959539),(464,116004315774998),(472,139103053611165),(473,37480832969660159670714408),(474,63779392733266),(476,10551929453568162258958),(478,1135031362992357490),(479,62266394973562410019053594),(484,129208120270962),(486,15436898419),(487,15705333875),(493,11437499272096421175334),(500,1612345298024587305),(504,11141234737),(509,16174596241),(512,4026925088),(513,130305953980587),(514,517972787932512298),(516,129758144512187),(521,4612194984015260409898),(529,62129319903288),(532,139103993348269),(533,10671571097),(534,134155586650226),(544,6980042808),(545,1657451114293485585),(547,4169432579003828797472),(549,12349530271),(551,134705409843314),(552,134704335839346),(553,1441251946517626912),(556,1017928977057505394),(557,1017933376915914866),(562,175933269409824),(565,842273746773524594),(566,103916399624347),(568,14430126223),(569,118209983733875),(570,3758489632),(571,1441254145809383456),(574,13892976806),(583,1040433780786192499),(584,34458555084417158242156576),(594,27447672842),(597,463919145969901590),(598,3514655),(600,486447589735653418),(601,8782565635006407011434389515264029),(603,4026990624),(605,11806970149549589790752),(606,175925887426592),(607,47834259308566),(608,1491001),(609,3547423),(610,8892172917275649982630),(615,819734304602423328),(619,10738720918),(620,1139531114798792861),(624,10671562897),(625,128655344058510),(626,463918595677175822),(628,3547447),(630,32989308665882),(632,1099002568590942322),(633,16443400371),(637,10738720921),(638,3547457),(639,351304411642986511),(643,10551929453568162258970),(649,3514703),(655,3449175),(656,3514711),(659,3514715),(660,128658296430691),(664,846779546565165170),(666,114363102445727),(669,1441962),(670,3449191),(671,3481959),(672,846779545558401138),(674,3481963),(675,12282380441),(682,842274297670320242),(683,11409891470),(684,12684992682),(686,8338770595064497520754),(690,3691380768),(693,1693485416723169396),(694,842273747041992818),(701,127005405561001),(706,842273197286178931),(707,8523287577596651708530),(713,1080950781652107297),(718,8338910223695779127410),(720,120410952818802),(724,138550948626493),(728,12618036865563303231567),(743,1441220604195168288),(747,129205972459662),(753,108203104115611853010952271),(764,1053962173465026702),(766,1053962173465305230),(769,15435964521),(770,1053962173465051295),(779,828762948696793241),(780,3099395317540793450536),(787,102816753819818),(791,109412145684622),(793,129205166981262),(804,10604380193),(805,15571148998),(812,131956899332279),(813,1139513522008596634),(814,113810192195738),(819,1139531116141191322),(820,11812544657),(826,113811266027679),(828,113810125045910),(829,132506654916777),(835,138553096110173),(839,1053962723422486682),(842,102816753819802),(846,234211372563578890),(848,1441943),(852,16174710961),(853,1139531114798727325),(865,10201276503),(869,14362542169),(879,206715166064665),(889,14429905074),(891,1612350795918622790),(897,10671570977),(898,102815075917981),(901,100616052662414),(909,129205167005838),(914,12349530255),(920,1139531116342124698),(922,13355924648408021327914),(923,842273747646120104),(931,8080516178031825715357),(934,131957033476273),(936,1022419931562860686),(937,13892927654),(939,100617260761254),(940,129205167079578),(942,120410617364555),(944,109412029908202684592807978),(947,127005942538418),(949,15503589521),(950,132502560841870),(951,129205234262170),(952,1139513522210095258),(954,119860592730187),(958,132503433461929),(966,13893034160),(973,102815948218510),(981,1441220604194979865),(983,10604478497),(985,127008090284208),(986,16175128721),(987,15571149015),(990,127008761233591),(994,1540278906819698713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xdc03784a50685 0x148425680e506c6 0xc141fc8296805b 0x12942878519057a) (w 0xbac27282cb004e 0x7c01680db00fe 0xa42f0827f00ce 0xce428980f301f2)) (q (w 0x13b42f483350a7a 0x39200fc2370436 0x171c040819f09fe 0x86c00f85db002e) (w 0x6400d823709da 0xe1407c85e10ba6 0xa419c84ad0066 0x9a2000c0210002))) (q (q (w 0x1daa00bc1ef030a 0x1d7409a401982fa 0xcd4104844d062e 0x7e14a86188037) (w 0x16e2010c0290bc1 0x4541f840278002 0xcc427483db08ea 0xb2019c1f3005b)) (q (w 0x1d403081f3008e 0x174c0d081f3062a 0x8c405c402d804e 0x12dc2b381850302) (w 0x180c0f983290aca 0x174c016847f0bda 0x17a421185ec805b 0x3c401484fb0d96)))) (q (q (q (w 0xb60f98027005a 0xb201bc4fb0b3d 0x14e24a80398926 0x7cc2e982e10be1) (w 0x3c427d40398072 0xc3c008804280ab 0x64c02085db02f2 0x1ec07f86cb0956)) (q (w 0x17a4010802900aa 0x4602980270072 0x16e201cc10109f5 0x11d2021c011001a) (w 0x13042f6858f030e 0x104019405383a2 0x342e985b900a6 0x25c23a400d8022))) (q (q (w 0x68419884e9096e 0xc9c01b403383e6 0x174c0d0802101e2 0x174a006c00d0086) (w 0xce00883d10066 0xcc02a87b501fd 0x36021800d0022 0xce1e4825f0275)) (q (w 0x17d2006c00d0022 0x4f4271401184e6 0x1dac267403780ea 0x4ac271404182fa) (w 0x3401685b9008e 0xdc076402d8002 0xb424a4037808e 0x3c40068036805b))))) (q (q (q (q (w 0x17c4249802c801b 0x174c19484f50b9e 0x16e40f9800c805b 0x4016833109d2) (w 0x1e3415487528003 0x171a006c08f024e 0x11c385402d8002 0xb40068026806f)) (q (w 0x10e0438104801b 0x14e00084730b8d 0x10c36186df0b3d 0x123c22186030b1e) (w 0x15442ed80010b8e 0x14c2f083290ace 0x3600680270bda 0x11c22580c903d1))) (q (q (w 0xb40138127011e 0x167a006c493001a 0x10e2e985f10f56 0xdc2e3405389ea) (w 0x607880270002 0x13d405f80e90085 0x34013802d0652 0xb40248400806f)) (q (w 0xde01b800d0b52 0xca4006803900a5 0x66c30b400d804e 0x3ec0f584ed0b3e) (w 0x16b423b80af046a 0xca427a85d3001a 0x401b8027005a 0x142006c20d0003)))) (q (q (q (w 0xca427a80278982 0x1ebc013402d8002 0xca427a81570d56 0x1ebc20040278002) (w 0x8bc23680c102fa 0x40ab8227045a 0x9e0138494806f 0x1cdc21b818f0601)) (q (w 0x18c19480370aa2 0x5d4161800102fa 0xb6c20784290822 0x55c1e68409024e) (w 0x125201bc001004e 0xdc298811b048a 0x9e0008157004e 0x4d4167823b0765))) (q (q (w 0xbc425e8037847e 0x16bc2fb801107d2 0xca427a85cb0bea 0x1232008c3450a7e) (w 0x1cc433384f30222 0x30412584d9075e 0x5f411040398002 0x118414a82808087)) (q (w 0x108c0a2803f0dee 0x130430185290ad6 0x171c2dc85e90bd6 0x154417280390022) (w 0x151429f83290ace 0x9c198847f068a 0x100c05140498292 0xaac26c83af0e62)))))) (q (q (q (q (q (w 0x14600080c10496 0x118c230823f003d 0x12f4211803f07a6 0x180c294856b002e) (w 0x442e385e90982 0x1242f580510b5a 0xca42b3855109ea 0x11fc1a285450a7e)) (q (w 0x142008c149004e 0x9c00887af0072 0x7e26084648023 0x1ebc01cc32909ea) (w 0x1aac3d7801e807f 0x419484f50022 0x16140004011892a 0x1260d68000803f))) (q (q (w 0x2029c2430001 0x304000405582ae 0x17e061800080b3 0x2030c2250001) (w 0x89c0004067817a 0x1de115800080df 0x203dc2290001 0x8b4000407d8496)) (q (w 0x20e0d7800080ff 0x2043c1530001 0x88c0004089843e 0x23e22c8000811b) (w 0x2048c46b0001 0x340a740978ea2 0x26e09c80008133 0x204ec2030001)))) (q (q (q (w 0x59400040a18c66 0x29e35580008147 0x2055c6950001 0x1cdc00040af8c4e) (w 0x2ce2aa80008163 0x205ac7710001 0xb1400040b78aba 0x2ee3cd80008173)) (q (w 0x205ec5410001 0x1dbc00040bf8ada 0x30e3ac80008183 0x1242063c7470001) (w 0x18c00040c9801a 0x336204800080c7 0x2068c71b0001 0x56400040d383be))) (q (q (w 0x35e26c800081ab 0x12ca06dc2450001 0x131400040df801a 0x26004800081c7) (w 0x2072c2d70001 0x175c00040e98b0e 0x17602e800081d7 0x207cc1e50001)) (q (w 0xbc00040fb8b3a 0x3fe16c8000805f 0x2080c34b0001 0x704000410585e6) (w 0x4361cc80008213 0x2088c7050001 0x24c00040cf819e 0x45e1b080008127))))) (q (q (q (q (w 0x208cc2850001 0x340ae411b832e 0x632d80008247 0x372012c00d0049) (w 0x3403540dd801a 0x28c2ab8112801b 0x2a4018806b8212 0x1232051c5070772)) (q (w 0x199c398816908a2 0x16403e80d7075e 0x45402283f0824b 0x37c27885e0825b) (w 0x13042b585ad08ba 0x4941e580df8b8e 0x16e419485670662 0x4be24a80270022))) (q (q (w 0x4c60ee806102dd 0xcc42dc856701bd 0x63c33440df8652 0x4bc02880de8267) (w 0x14601383cb0022 0x176c2f880250a0d 0x171c26185b90bd2 0xf2c09885e10662)) (q (w 0x9c008812f00a2 0xf2c05380de804b 0x1460128011004e 0x17842e380a30b71) (w 0xf2c19884c3020e 0x1440128011004e 0x14628385b8804b 0x12543d78125014d)))) (q (q (q (w 0x4601380250022 0x9fc34780810741 0x17a42ed80590b72 0x9c2e380210f5e) (w 0xba008c011004a 0x18400d40258196 0x178c2f086f30336 0x17ac2f481490a52)) (q (w 0x167a017c3450a7e 0x151c18b85e10f8a 0xbc041808f0262 0x16e42ed83390a42) (w 0x18c01383cb004a 0x7ac25b402f8022 0xb1c117809503ce 0x3840c1409580ee))) (q (q (w 0xcc42618031007a 0x1c940bd40a382f6 0x25405480a303d6 0x151c3614095824e) (w 0x14842f485e10b62 0x23c0ee83170672 0x9404a80d50106 0x9c00883cb005e)) (q (w 0x1ebc06b8494805f 0x20c2f18022811f 0x14fc2f58063011e 0xbc2f48021068a) (w 0x95a008c0270022 0x130425b40238322 0x1ec017c22f004f 0x2562498010811f))))))) (q (q (q (q (q (q (w 0xbc418383e9006d 0x130429480270b5a 0x14fc2e385e90bd6 0x164194834509ea) (w 0x5240088431011e 0x1442e3403780aa 0x2a4028c3310986 0xdc0ee85e1011e)) (q (w 0x6a01bc0550796 0x1540a485eb0a52 0x6e01b80610336 0x17a42ed80350b1d) (w 0xc5c2f085c70b72 0x4cc011868f0262 0x184044801b017a 0x4402a83cb006e))) (q (q (w 0xf43b6401b8072 0x4402a80238c92 0x1a3c13f83a0806b 0x16e404082e30bb6) (w 0x1ebc32485e900b2 0x6c01085c7006a 0x49c0f0401b8022 0x36c12880af01fe)) (q (w 0x14ec0c680b100de 0xd602a877d018e 0xef201bc0250035 0xe62498083016e) (w 0xc5c2f8845f0769 0x17a41e1868f0926 0xf2c01b80390bd6 0x4600d8011006a)))) (q (q (q (w 0x14ec03081270ead 0x16b200dc01b0022 0x2542f885b901ce 0x4402c801b02fa) (w 0x30424580cc8023 0x17e423e401b879a 0x4400d80358096 0x5fc1ba8004806f)) (q (w 0xa340d985e10386 0x10040f5822f00f6 0x148427e822104d2 0x9dc0be83310672) (w 0x6c01b8171069a 0xec406740058022 0x1407887af00fa 0x6c01b81710bfa))) (q (q (w 0x1f401f40058022 0x16002801b80ee 0x176c2f487610bc9 0xd142a281490bd6) (w 0x441e68005013a 0x12f42e54005803e 0x160028494806f 0x192403e81330179)) (q (w 0x4b42c740398f5e 0x13040d380c908ea 0xe42e385ed0b72 0x6f434e403f800a) (w 0x9c0b38069002e 0xcc426184fd0b8e 0x159c2b58039002f 0x1dd42588329082e))))) (q (q (q (q (w 0x16e42ed85eb0bca 0x440a480550bda 0x125400d803f000a 0x15940be8034800b) (w 0xd62b285b28037 0xcc41a484c30109 0x142dc85c70152 0x3fc057809e8073)) (q (w 0xdd40e4403f80aa 0xfc1a68423001e 0x54099811300e2 0x192426080450176) (w 0xe407880f70f5e 0x5600885e90bda 0x9a42b58181002d 0xca426084fd0ace))) (q (q (w 0x17b42f587750662 0x28200bc5db0bca 0x3841ea8031022a 0xcc41a284c30a7e) (w 0x2a400b809d0782 0x5e2f686030bd2 0x1bc1e680490225 0x15404e815501a2)) (q (w 0x1dd400e808a8073 0x1f401e80390bd6 0x11fc3d7864901e6 0x17942f485b90152) (w 0x19201cc0210bb6 0xe42f88079003a 0x542ed80170042 0x16e42f486030bca)))) (q (q (q (w 0x4400280a90bda 0x5602a801e800b 0xb200bc3cd0139 0x8e00280550046) (w 0x4400dc01b0b8d 0x1417186490046 0x8f400680728073 0x37404084930be2)) (q (w 0x59c0af80990ec2 0x130c27485450aca 0xcc41a284c100d2 0x176c2f580270eea) (w 0x171c2dc85e90bca 0x8c01c80050022 0x149c06c806c800b 0xacc19c84e50a26))) (q (q (w 0x17a42f285db0b72 0xe400280210bd6 0x94002c0110046 0x441e6809d001b) (w 0x2fc08d80c48047 0x1400880550046 0x1a40b381228047 0x1dd42ed801d0042)) (q (w 0x17a42f285eb0a52 0xd1426185450b72 0x44011800d0662 0x20c37980fa801b) (w 0x4401183cb001a 0x17c00a4005800a 0xab40a48404801b 0x9c117810d0136)))))) (q (q (q (q (q (w 0x24c00685e90bd6 0x19741634011800a 0x17c006801101e2 0x3b2006c0050126) (w 0x14d407f819900ae 0x5b421d80eb01a2 0x33400b8675009a 0x6c008c3cd00aa)) (q (w 0x75200ac005001a 0x176c13f8313063e 0x17a42f285eb002f 0xcd428f82090b8e) (w 0x3400885e1002a 0xd5a00ac0050126 0x179200dc04d0c5e 0x147c10485e9002e))) (q (q (w 0x3c42e3801b066a 0x3400880150bd6 0x3600280930bc2 0x19e4350842b0085) (w 0x167a008c00500be 0xcd428f82590856 0x171c00280930bc2 0x442f485db04fe)) (q (w 0x1402f80930bc2 0x46002805f0e06 0x19e41e5806108b5 0x18141ab8093001e) (w 0x140068011005a 0x964270859e801b 0xce402785210b1e 0x17ac2ed84c104fe)))) (q (q (q (w 0x17842e385e90bca 0x3400880050126 0x13ec0eb400d805a 0x34008c0f10222) (w 0x3e4002400d800a 0x7342164005801a 0x5602480b4801b 0x1eba006c0890019)) (q (w 0x4cc089401780b2 0x62c058401b810e 0x924002401d831e 0xf3c09d80048043) (w 0x1632012c0c30047 0x1654141858b0826 0xdc0208400804f 0x1ec117833109fa))) (q (q (w 0x404013402d800a 0x61c00d85950b22 0x8bc0a481f304c6 0x151419485710b8e) (w 0xef41e080c3068a 0x1ec3d780530002 0x400d85928003 0x1ec01687af00a6)) (q (w 0x603f8021004a 0x1a82011c0550045 0x960f88291027e 0xcc42e384c10289) (w 0x9432485e10546 0x8c02480bd0036 0x9600080050112 0x4ac0ba4027803e))))) (q (q (q (q (w 0x942ac8076805b 0x15ec005813e806f 0x12401b811300d6 0x9400280270002) (w 0x169c056811c8003 0x17242e685c10b8a 0xf3c09040258b66 0x1540028001004f)) (q (w 0x40c002401f803e 0x9dc25f40378002 0xc404b843f0c96 0x16e42e380810536) (w 0xe62f0807b045e 0xfe08f800b0cf5 0xc5c19580390019 0x14249868f02de))) (q (q (w 0x1ec02a80370002 0xfc089400d803e 0x9610380248073 0x3401280530071) (w 0x14249807b045e 0xdc04380550002 0x22401f80bc801b 0x14c00d4025800a)) (q (w 0x1ec00687af0c92 0x36000801f004a 0x3408486a90059 0xd2000c0050002) (w 0x9a006c2a30032 0x66002802300aa 0x6e00281030041 0x1d407080310025)))) (q (q (q (w 0x3419c8349095a 0x4ac3db82910282 0x3600280010152 0x2a400680510bc1) (w 0x10fc04b400d8002 0x4e09085a10f6e 0x178400fc3bf0b71 0x2a409583fb0026)) (q (w 0x64006801b0002 0x7ac2204013800a 0xd3c238844f039e 0x10fc3d9809706ea) (w 0x1edc08983e307de 0x2340438121007e 0x64006800100c2 0x4c00080c5000a))) (q (q (w 0x4ac1fd801e8027 0x3400d80010152 0x4e00985e1000a 0x17942ed81b50e69) (w 0xd142a280290bd6 0x5c03081490042 0x15400c80130002 0x41fd86488003)) (q (w 0x600280130256 0x2c009c43f0c95 0x6629d812b02f6 0xf7c102874d0149) (w 0xc07a810b027e 0x5ec01e80070016 0x34078853b0256 0x12001c001000a)))))))) (q (q (q (q (w 0x600080030032 0x1dc0b580b90e49 0xf3c050805502ea 0x1400081290cb2) (w 0xf7c1f184468007 0x2c0f586490602 0x1d4c00180d303ce 0x5d4082817d003a)) (q (w 0x4a41e780550142 0x14000865900c6 0x2ac004805a8007 0x11d2003c1290166) (w 0xfcc138832f002e 0xfc407483df037e 0x1c00480e500b6 0x20c05981eb0de6))) (q (q (w 0x1400081290006 0x1ef4007805c8007 0x15404383cf07ba 0x1e00280010252) (w 0x38c0c680b90ecd 0xc094800702ea 0x1a82003c0050002 0x1c04880e50026)) (q (w 0x1400081290006 0x25c007813e8003 0x44c023813b01de 0x99c0008005010e) (w 0x1252001c001000a 0x140018117002a 0x21c13340038002 0x4d2003c001000a)))) (q (q (q (w 0x135c07884bb0eea 0x17c089813f001e 0x25c0be83c10292 0xca427a813b008e) (w 0x45c01982670492 0x40028003000e 0x5f400884528007 0x42c270832909ea)) (q (w 0x99c09d8047012e 0xe00080050006 0x1e078803b01f9 0x404981190009) (w 0x1404380388013 0x1400082670006 0x43c01780bc8017 0x14c00380090016))) (q (w 0x43c0008009017a 0x40c01540078016 0x2a402f80670d0e 0x242498033000e) (w 0x3e400080050006 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h32 h48 h55 h59 h60 h61 h67 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z1428,(R (R Z2726 u55 55) u61 61),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z531,(R (R Z1768 u3 3) u33 33),Z3194,Z531⟩,⟨Z804,Z2021,Z3632,Z804⟩,⟨(R u32 Z1197 32),(R (R Z2270 u112 112) u124 124),Z3885,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z207 1),Z1479,(R Z2778 u50 50),(R u1 Z207 1)⟩,⟨Z613,(R u98 Z1836 98),Z3324,Z613⟩,⟨(R u67 Z951 67),Z2077,Z3722,(R u67 Z951 67)⟩,⟨Z1248,Z2339,Z3934,Z1248⟩⟩,⟨⟨(R u87 Z334 87),(R u32 Z1516 32),(R u128 Z2905 128),(R u87 Z334 87)⟩,⟨Z654,Z1886,Z3465,Z654⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),Z3801,(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),Z2488,Z4038,(R u82 Z1319 82)⟩⟩,⟨⟨Z404,(R u32 Z1623 32),(R u60 Z2968 60),Z404⟩,⟨Z748,(R u98 Z1943 98),Z3572,Z748⟩,⟨(R u18 Z1089 18),(R Z2195 u59 59),Z3847,(R u18 Z1089 18)⟩,⟨(R Z1388 u95 95),(R (R Z2646 u119 119) u123 123),(R (R Z4115 u48 48) u112 112),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1445 u96 96) u124 124),(R (R Z2748 u119 119) u125 125),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u67 Z546 67),(R u67 Z1782 67),(R u128 Z3216 128),(R u67 Z546 67)⟩,⟨(R (R Z828 u96 96) u112 112),Z2041,Z3641,(R (R Z828 u96 96) u112 112)⟩,⟨(R Z1205 u23 23),(R Z2297 u61 61),Z3901,(R Z1205 u23 23)⟩⟩,⟨⟨Z287,(R (R Z1496 u95 95) u125 125),Z2788,Z287⟩,⟨Z618,(R u98 Z1841 98),Z3333,Z618⟩,⟨(R u87 Z961 87),Z2091,Z3741,(R u87 Z961 87)⟩,⟨Z1262,Z2362,Z3945,Z1262⟩⟩,⟨⟨(R u67 Z344 67),Z1535,(R (R Z2934 u59 59) u61 61),(R u67 Z344 67)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1903 u69 69) u97 97),Z3491,(R (R Z670 u69 69) u73 73)⟩,⟨Z1023,(R u98 Z2152 98),Z3810,Z1023⟩,⟨(R u82 Z1328 82),Z2525,Z4045,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u32 Z1631 32) u64 64),(R Z2990 u50 50),(R u1 Z421 1)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1979 u55 55),Z3579,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2205,Z3860,(R u82 Z1109 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u60 Z2656 60),(R (R Z4135 u48 48) u112 112),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1453,Z2753,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u67 Z556 67),(R u67 Z1792 67),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u67 Z556 67)⟩,⟨(R u82 Z910 82),Z2053,Z3684,(R u82 Z910 82)⟩,⟨(R u87 Z1215 87),Z2320,Z3913,(R u87 Z1215 87)⟩⟩,⟨⟨Z300,(R u32 Z1501 32),Z2859,Z300⟩,⟨Z630,Z1860,Z3341,Z630⟩,⟨(R u18 Z971 18),(R (R Z2114 u73 73) u97 97),Z3756,(R u18 Z971 18)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2374,Z3960,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z363,(R Z1552 u96 96),Z2948,Z363⟩,⟨Z721,(R u34 Z1916 34),Z3498,Z721⟩,⟨(R (R Z1046 u17 17) u23 23),Z2166,Z3826,(R (R Z1046 u17 17) u23 23)⟩,⟨Z1341,Z2594,Z4055,Z1341⟩⟩,⟨⟨Z497,(R u98 Z1736 98),(R (R Z3017 u114 114) u124 124),Z497⟩,⟨Z777,(R (R Z2005 u111 111) u119 119),Z3596,Z777⟩,⟨(R u87 Z1158 87),(R (R Z2221 u111 111) u123 123),Z3873,(R u87 Z1158 87)⟩,⟨(R u32 Z1400 32),Z2680,(R (R Z4140 u48 48) u112 112),(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z1470 u61 61),Z2762,(R u67 Z176 67)⟩,⟨Z588,(R u34 Z1813 34),Z3318,Z588⟩,⟨(R (R (R Z940 u3 3) u17 17) u23 23),Z2065,Z3696,(R (R (R Z940 u3 3) u17 17) u23 23)⟩,⟨(R Z1234 u96 96),(R (R Z2328 u111 111) u125 125),Z3923,(R Z1234 u96 96)⟩⟩,⟨⟨(R (R Z323 u3 3) u23 23),Z1509,(R (R Z2884 u55 55) u64 64),(R (R Z323 u3 3) u23 23)⟩,⟨Z634,Z1872,Z3445,Z634⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3774,(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),(R u63 Z2398 63),(R (R Z3972 u48 48) u112 112),(R u18 Z1303 18)⟩⟩,⟨⟨Z400,(R u63 Z1569 63),(R (R Z2961 u123 123) u125 125),Z400⟩,⟨Z726,(R u98 Z1936 98),Z3546,Z726⟩,⟨(R (R Z1074 u69 69) u81 81),Z2185,Z3835,(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z1364 u59 59),(R (R Z2620 u55 55) u59 59),Z4103,(R Z1364 u59 59)⟩⟩,⟨⟨Z519,Z1751,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z519⟩,⟨(R u32 Z785 32),(R (R Z2010 u111 111) u119 119),Z3616,(R u32 Z785 32)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u60 Z2231 60),Z3881,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z2719,Z4162,(R u60 (R u32 Z1407 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z1441 u96 96),Z2736,(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z536 u3 3),Z1777,(R (R Z3199 u61 61) u64 64),(R Z536 u3 3)⟩,⟨Z805,(R Z2033 u48 48),Z3633,Z805⟩,⟨(R u32 Z1199 32),(R (R Z2275 u112 112) u124 124),Z3886,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z211 1),Z1481,(R Z2779 u50 50),(R u1 Z211 1)⟩,⟨Z615,(R u98 Z1837 98),Z3325,Z615⟩,⟨Z952,Z2080,Z3735,Z952⟩,⟨Z1254,(R Z2351 u48 48),Z3936,Z1254⟩⟩,⟨⟨Z335,Z1532,Z2912,Z335⟩,⟨Z660,Z1892,Z3467,Z660⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3803,(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),Z2499,Z4039,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z411 1),(R (R u32 Z1628 32) u64 64),(R u60 Z2969 60),(R u1 Z411 1)⟩,⟨Z749,(R u98 Z1944 98),Z3574,Z749⟩,⟨(R u82 Z1103 82),(R Z2196 u59 59),Z3849,(R u82 Z1103 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2647,Z4120,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1446 u96 96) u124 124),(R Z2749 u119 119),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u67 Z547 67),Z1789,(R u128 Z3218 128),(R u67 Z547 67)⟩,⟨(R (R Z829 u96 96) u112 112),Z2043,Z3644,(R (R Z829 u96 96) u112 112)⟩,⟨(R u87 Z1211 87),(R Z2299 u61 61),Z3906,(R u87 Z1211 87)⟩⟩,⟨⟨Z288,(R (R Z1497 u95 95) u125 125),(R Z2800 u114 114),Z288⟩,⟨Z621,Z1850,Z3335,Z621⟩,⟨(R u87 (R u67 Z962 67) 87),Z2096,Z3742,(R u87 (R u67 Z962 67) 87)⟩,⟨Z1265,Z2363,Z3951,Z1265⟩⟩,⟨⟨(R u87 (R u67 Z345 67) 87),Z1536,(R (R Z2935 u59 59) u61 61),(R u87 (R u67 Z345 67) 87)⟩,⟨Z671,(R u34 Z1906 34),Z3493,Z671⟩,⟨Z1032,(R u98 Z2154 98),Z3813,Z1032⟩,⟨(R u82 Z1329 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4046,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1719 34),Z2997,(R u1 Z423 1)⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1983 u55 55),Z3589,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2211,Z3861,(R u82 Z1113 82)⟩,⟨Z1394,(R u60 Z2664 60),(R (R Z4136 u48 48) u112 112),Z1394⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1455,Z2755,(R u67 Z139 67)⟩,⟨Z557,Z1799,(R u128 (R u127 Z3292 127) 128),Z557⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2056,Z3686,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u87 Z1218 87),(R (R Z2323 u111 111) u125 125),Z3914,(R u87 Z1218 87)⟩⟩,⟨⟨Z302,(R u32 Z1502 32),(R (R Z2880 u55 55) u64 64),Z302⟩,⟨Z631,Z1866,Z3385,Z631⟩,⟨(R u18 Z981 18),(R (R Z2115 u73 73) u97 97),Z3763,(R u18 Z981 18)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2375,Z3964,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z389,(R u63 (R u32 Z1557 32) 63),Z2958,Z389⟩,⟨Z723,(R u34 Z1917 34),Z3500,Z723⟩,⟨(R u87 Z1051 87),Z2170,Z3828,(R u87 Z1051 87)⟩,⟨Z1344,(R (R Z2615 u55 55) u59 59),(R (R Z4056 u48 48) u112 112),Z1344⟩⟩,⟨⟨Z498,(R u98 Z1739 98),(R u60 Z3087 60),Z498⟩,⟨(R u32 Z780 32),(R Z2006 u111 111),Z3613,(R u32 Z780 32)⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z2222 u111 111) u123 123),Z3874,(R (R u87 Z1176 87) u95 95)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z2699 u114 114) u124 124),Z4153,(R u60 (R u32 Z1401 32) 60)⟩⟩⟩,⟨⟨⟨Z184,(R Z1471 u61 61),Z2767,Z184⟩,⟨Z590,(R u98 Z1826 98),Z3319,Z590⟩,⟨(R u87 Z948 87),Z2067,Z3706,(R u87 Z948 87)⟩,⟨Z1235,Z2329,Z3928,Z1235⟩⟩,⟨⟨(R u67 Z331 67),(R u32 Z1512 32),(R u128 Z2900 128),(R u67 Z331 67)⟩,⟨Z643,(R Z1875 u33 33),Z3460,Z643⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3786,(R u82 Z1000 82)⟩,⟨(R u18 Z1305 18),(R u63 Z2399 63),Z3975,(R u18 Z1305 18)⟩⟩,⟨⟨Z401,(R u63 Z1572 63),(R (R Z2964 u123 123) u125 125),Z401⟩,⟨Z729,(R u98 Z1937 98),Z3553,Z729⟩,⟨(R u18 Z1077 18),Z2188,Z3837,(R u18 Z1077 18)⟩,⟨(R Z1366 u59 59),(R (R Z2641 u119 119) u123 123),(R (R Z4105 u48 48) u112 112),(R Z1366 u59 59)⟩⟩,⟨⟨Z522,Z1752,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z522⟩,⟨(R u32 Z789 32),Z2011,Z3617,(R u32 Z789 32)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u60 Z2233 60),Z3882,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z2721 u55 55) u61 61),Z4164,(R u60 (R u32 Z1412 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1442 u96 96) u124 124),Z2745,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u67 Z543 67),(R u67 Z1779 67),(R (R Z3200 u61 61) u64 64),(R u67 Z543 67)⟩,⟨Z808,(R Z2037 u48 48),Z3635,Z808⟩,⟨(R u32 Z1200 32),Z2276,Z3896,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z212 1),Z1490,Z2782,(R u1 Z212 1)⟩,⟨Z616,(R u98 Z1839 98),Z3327,Z616⟩,⟨(R u67 Z953 67),(R Z2088 u33 33),Z3737,(R u67 Z953 67)⟩,⟨(R Z1259 u17 17),(R Z2355 u48 48),Z3940,(R Z1259 u17 17)⟩⟩,⟨⟨(R u87 Z336 87),Z1533,Z2920,(R u87 Z336 87)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1900 u69 69) u97 97),Z3488,(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),Z3806,(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4040,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z417 1),(R (R u32 Z1629 32) u64 64),(R u60 Z2977 60),(R u1 Z417 1)⟩,⟨Z750,Z1958,Z3575,Z750⟩,⟨(R u82 Z1107 82),Z2198,Z3854,(R u82 Z1107 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u60 Z2652 60),(R (R Z4124 u48 48) u112 112),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1447,(R (R Z2750 u119 119) u125 125),(R u67 (R u65 Z128 65) 67)⟩,⟨Z548,(R u67 Z1790 67),(R Z3228 u125 125),Z548⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2044,Z3661,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1212 87),(R Z2300 u61 61),Z3908,(R u87 Z1212 87)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1499 u95 95) u125 125),(R Z2802 u114 114),(R (R Z296 u66 66) u69 69)⟩,⟨Z622,Z1852,Z3337,Z622⟩,⟨(R u67 Z963 67),Z2102,Z3745,(R u67 Z963 67)⟩,⟨Z1268,Z2364,(R (R Z3952 u48 48) u112 112),Z1268⟩⟩,⟨⟨(R u87 Z346 87),Z1545,(R (R Z2938 u59 59) u61 61),(R u87 Z346 87)⟩,⟨Z719,(R u34 Z1910 34),Z3495,Z719⟩,⟨Z1043,(R u98 Z2157 98),Z3817,Z1043⟩,⟨(R u82 Z1332 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4049,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z424 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2998,(R u1 Z424 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1984 u55 55),Z3591,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3866,(R u82 Z1115 82)⟩,⟨(R u32 Z1395 32),(R u60 Z2665 60),(R (R Z4137 u48 48) u112 112),(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1464,Z2756,(R u67 Z172 67)⟩,⟨(R u67 Z558 67),(R u34 Z1801 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128),(R u67 Z558 67)⟩,⟨Z917,(R Z2063 u112 112),Z3690,Z917⟩,⟨Z1224,(R (R Z2325 u111 111) u125 125),Z3917,Z1224⟩⟩,⟨⟨Z309,(R u32 Z1503 32),(R (R Z2881 u55 55) u64 64),Z309⟩,⟨Z632,Z1867,Z3424,Z632⟩,⟨(R u18 Z982 18),(R (R Z2116 u73 73) u97 97),Z3771,(R u18 Z982 18)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z2394 63),Z3970,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z395,(R u63 (R u32 Z1560 32) 63),(R (R Z2959 u123 123) u125 125),Z395⟩,⟨Z724,(R u34 Z1922 34),Z3521,Z724⟩,⟨(R u87 Z1053 87),Z2174,Z3829,(R u87 Z1053 87)⟩,⟨Z1355,(R (R Z2616 u55 55) u59 59),Z4061,Z1355⟩⟩,⟨⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u60 Z3091 60),Z512⟩,⟨Z782,(R (R Z2008 u111 111) u119 119),Z3614,Z782⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2223,Z3875,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R u60 Z1403 60),Z2700,Z4154,(R u60 Z1403 60)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1473 u61 61),Z2768,(R u1 Z205 1)⟩,⟨Z607,(R u98 Z1827 98),Z3321,Z607⟩,⟨(R u87 (R u67 Z949 67) 87),Z2070,Z3716,(R u87 (R u67 Z949 67) 87)⟩,⟨Z1236,Z2335,Z3930,Z1236⟩⟩,⟨⟨(R u87 (R u67 Z332 67) 87),(R u32 Z1513 32),(R u128 Z2902 128),(R u87 (R u67 Z332 67) 87)⟩,⟨Z647,(R Z1877 u33 33),Z3462,Z647⟩,⟨(R u82 Z1007 82),(R u34 Z2128 34),Z3787,(R u82 Z1007 82)⟩,⟨(R u18 Z1306 18),(R u63 Z2401 63),Z3977,(R u18 Z1306 18)⟩⟩,⟨⟨Z402,(R u32 Z1617 32),Z2965,Z402⟩,⟨Z735,(R u98 Z1938 98),Z3559,Z735⟩,⟨(R u18 Z1083 18),(R Z2191 u59 59),Z3841,(R u18 Z1083 18)⟩,⟨(R Z1367 u59 59),(R (R Z2642 u119 119) u123 123),Z4110,(R Z1367 u59 59)⟩⟩,⟨⟨Z524,Z1754,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z524⟩,⟨(R u32 Z791 32),Z2014,Z3619,(R u32 Z791 32)⟩,⟨Z1182,Z2253,Z3883,Z1182⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z2722 u55 55) u61 61),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1443 u96 96) u124 124),(R (R Z2747 u119 119) u125 125),(R u67 (R u65 Z125 65) 67)⟩,⟨Z544,(R u67 Z1781 67),(R (R Z3201 u61 61) u64 64),Z544⟩,⟨(R (R Z826 u96 96) u112 112),Z2040,Z3639,(R (R Z826 u96 96) u112 112)⟩,⟨(R u32 Z1202 32),Z2281,Z3897,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1495 u95 95) u125 125),Z2787,(R u1 Z213 1)⟩,⟨Z617,(R u98 Z1840 98),Z3328,Z617⟩,⟨(R u87 (R u67 Z960 67) 87),(R Z2089 u33 33),Z3739,(R u87 (R u67 Z960 67) 87)⟩,⟨(R Z1260 u17 17),Z2361,Z3944,(R Z1260 u17 17)⟩⟩,⟨⟨(R u87 (R u67 Z343 67) 87),Z1534,(R (R Z2933 u59 59) u61 61),(R u87 (R u67 Z343 67) 87)⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1901 u69 69) u97 97),Z3489,(R (R Z669 u69 69) u73 73)⟩,⟨Z1021,(R u98 Z2151 98),Z3809,Z1021⟩,⟨(R u82 Z1325 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4041 u48 48) u112 112),(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z420 1),(R (R u32 Z1630 32) u64 64),(R u60 Z2978 60),(R u1 Z420 1)⟩,⟨Z751,Z1971,Z3578,Z751⟩,⟨(R u82 Z1108 82),Z2200,Z3858,(R u82 Z1108 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u60 Z2655 60),Z4129,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1452,(R (R Z2752 u119 119) u125 125),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u67 Z555 67),(R u67 Z1791 67),(R u63 Z3246 63),(R u67 Z555 67)⟩,⟨(R u82 Z907 82),Z2047,Z3670,(R u82 Z907 82)⟩,⟨(R u87 Z1214 87),(R Z2302 u61 61),(R (R Z3909 u48 48) u112 112),(R u87 Z1214 87)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1500,(R Z2805 u114 114),(R (R Z298 u66 66) u69 69)⟩,⟨Z628,Z1854,Z3339,Z628⟩,⟨Z970,(R (R Z2112 u73 73) u97 97),Z3749,Z970⟩,⟨Z1274,Z2365,Z3957,Z1274⟩⟩,⟨⟨Z362,Z1546,Z2946,Z362⟩,⟨Z720,(R u34 Z1911 34),Z3496,Z720⟩,⟨(R (R Z1044 u17 17) u23 23),(R u98 Z2158 98),Z3823,(R (R Z1044 u17 17) u23 23)⟩,⟨Z1337,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4053,Z1337⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1735 98),(R (R Z3015 u114 114) u124 124),(R u1 Z426 1)⟩,⟨(R (R Z776 u95 95) u111 111),Z1985,Z3593,(R (R Z776 u95 95) u111 111)⟩,⟨(R u87 Z1156 87),(R (R Z2219 u111 111) u123 123),Z3868,(R u87 Z1156 87)⟩,⟨(R u32 Z1399 32),Z2679,(R (R Z4138 u48 48) u112 112),(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R Z1469 u61 61),Z2757,(R u67 Z175 67)⟩,⟨Z584,(R u34 Z1811 34),Z3317,Z584⟩,⟨Z926,Z2064,Z3691,Z926⟩,⟨Z1227,(R (R Z2326 u111 111) u125 125),Z3919,Z1227⟩⟩,⟨⟨Z315,(R u32 Z1504 32),(R (R Z2883 u55 55) u64 64),Z315⟩,⟨Z633,Z1868,Z3437,Z633⟩,⟨(R u82 Z997 82),Z2117,Z3773,(R u82 Z997 82)⟩,⟨(R u18 Z1293 18),(R u63 Z2396 63),Z3971,(R u18 Z1293 18)⟩⟩,⟨⟨Z399,(R u63 (R u32 Z1563 32) 63),(R (R Z2960 u123 123) u125 125),Z399⟩,⟨Z725,(R u98 Z1932 98),Z3524,Z725⟩,⟨(R u87 Z1064 87),Z2183,Z3830,(R u87 Z1064 87)⟩,⟨(R Z1363 u59 59),(R (R Z2619 u55 55) u59 59),Z4064,(R Z1363 u59 59)⟩⟩,⟨⟨Z513,Z1746,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z513⟩,⟨(R u32 Z783 32),(R (R Z2009 u111 111) u119 119),Z3615,(R u32 Z783 32)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u60 Z2226 60),Z3880,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨(R u60 Z1404 60),Z2710,Z4158,(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1478,(R Z2776 u50 50),(R u1 Z206 1)⟩,⟨Z612,(R u98 Z1828 98),Z3323,Z612⟩,⟨(R u87 Z950 87),Z2076,Z3719,(R u87 Z950 87)⟩,⟨Z1247,Z2337,(R (R Z3931 u48 48) u112 112),Z1247⟩⟩,⟨⟨(R u67 Z333 67),(R u32 Z1514 32),(R u128 Z2903 128),(R u67 Z333 67)⟩,⟨Z648,Z1880,Z3463,Z648⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z3789,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R u63 Z2402 63),Z4034,(R u82 Z1316 82)⟩⟩,⟨⟨Z403,(R u32 Z1618 32),(R u60 Z2966 60),Z403⟩,⟨Z747,(R u98 Z1942 98),Z3560,Z747⟩,⟨(R u18 Z1087 18),(R Z2193 u59 59),Z3845,(R u18 Z1087 18)⟩,⟨Z1381,(R (R Z2645 u119 119) u123 123),Z4114,Z1381⟩⟩,⟨⟨Z525,Z1763,Z3177,Z525⟩,⟨(R u32 Z794 32),Z2017,Z3620,(R u32 Z794 32)⟩,⟨(R u32 Z1196 32),Z2258,Z3884,(R u32 Z1196 32)⟩,⟨Z1423,(R (R Z2724 u55 55) u61 61),Z1423,Z1423⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
