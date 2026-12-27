import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2521674 : Store4 := (node (node (node (node (node (lf 548875) (lf 1482901) (lf 68725718605909) (lf 3359063)) (node (lf 10035389081661512728584) (lf 56630151012359) (lf 1044962122311188646) (lf 3391869)) (node (lf 12550643867) (lf 114912858267791) (lf 16175177937) (lf 12215148598)) (node (lf 32438747488267) (lf 52232641470535) (lf 3326211) (lf 15033172035))) (node (node (lf 13355786375) (lf 1482905) (lf 1135030266232471708) (lf 3375457)) (node (lf 12013756563) (lf 7047094345) (lf 59930565173323) (lf 102264245534736)) (node (lf 120956816408716) (lf 53331750363153) (lf 68727597867093) (lf 15704342563)) (node (lf 7315365933) (lf 66526426882133) (lf 3178789) (lf 138552290541646))) (node (node (lf 2885902347) (lf 12550815914) (lf 106390194929471083827036192) (lf 3228009)) (node (lf 47832446984211) (lf 58829979639883) (lf 68727060930605) (lf 102264782405656)) (node (lf 417827) (lf 1728595) (lf 16712114409) (lf 128654538260526)) (node (lf 1433771) (lf 136903762043093) (lf 3424567) (lf 16643981402))) (node (node (lf 1171471) (lf 680003) (lf 958565) (lf 3424627)) (node (lf 7896026202252887867526) (lf 15906513101) (lf 1974447) (lf 102265050841116)) (node (lf 56628540153895) (lf 7852433491) (lf 16980541660) (lf 138550679928886)) (node (lf 3959857203) (lf 9150593986187843240088) (lf 3260741) (lf 16912449637)))) (node (node (node (lf 1335431) (lf 30239992635415) (lf 68725987057749) (lf 3490135)) (node (lf 936828446616682632) (lf 118211393167559) (lf 62129454243881) (lf 3359103)) (node (lf 12550627467) (lf 13893165199) (lf 7852548179) (lf 13825761358)) (node (lf 90067113590792198824411146) (lf 12617996332616565440534) (lf 3482023) (lf 15704342595))) (node (node (lf 11208417415) (lf 136351657132184) (lf 6510338135) (lf 3490145)) (node (lf 86321931657363) (lf 15638012103) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 10335993998) (lf 123709085573321) (lf 139104933028021) (lf 16644333688)) (node (lf 1941677) (lf 53332287348761) (lf 3162407) (lf 15369683030))) (node (node (lf 9597722763) (lf 33539064504349) (lf 15101296856) (lf 3244397)) (node (lf 10268893331) (lf 99740291179273090748661770) (lf 139104396091627) (lf 123155503644696)) (node (lf 1466531) (lf 6107619411) (lf 70926889558125) (lf 102266795671606)) (node (lf 11745452175) (lf 123709622509721) (lf 3359035) (lf 126458870415456))) (node (node (lf 113809185431691) (lf 1745097) (lf 2007269) (lf 3342709)) (node (lf 10330573015638421454856) (lf 15906480269) (lf 1892559) (lf 10469720092)) (node (lf 56628540137479) (lf 14832804051) (lf 1056831) (lf 12482986042)) (node (lf 3959840787) (lf 52233044189267) (lf 3342663) (lf 136354877866086)))) (node (node (node (lf 89070240874630) (lf 11437260579116744491030) (lf 139103322218709) (lf 3359067)) (node (lf 5570224147) (lf 127008023044231) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 51131384602653) (lf 53331750412361) (lf 203417436438578) (lf 1335386)) (node (lf 129205167055019) (lf 118761685926086) (lf 3490059) (lf 13825163342))) (node (node (lf 13745036271623) (lf 33539064422427) (lf 6376054863) (lf 3309923)) (node (lf 954862087250813074) (lf 14027399305) (lf 15906726059) (lf 131951059927056)) (node (lf 10335993998) (lf 132506252353741) (lf 1135041811574325428) (lf 11677491246)) (node (lf 25841409253391) (lf 66526426865689) (lf 3408175) (lf 136353804124246))) (node (node (lf 11476885643) (lf 68723570860061) (lf 7181492323) (lf 3408241)) (node (lf 14429659287) (lf 5436448843) (lf 139104396091597) (lf 128653061865496)) (node (lf 1482915) (lf 102157552558725185994768402) (lf 68726792364093) (lf 12214550582)) (node (lf 1974447) (lf 136904298930389) (lf 3506491) (lf 138553498501216))) (node (node (lf 11745222795) (lf 1876181) (lf 57731273252903) (lf 3424633)) (node (lf 972861642219094152) (lf 44535523139599) (lf 1974385) (lf 126454307012636)) (node (lf 819750800901554310) (lf 16443449557) (lf 8658067569) (lf 126456320278586)) (node (lf 819754100241744018) (lf 12765570287955625000986) (lf 3359055) (lf 138554169589866)))) (node (node (node (lf 4764852231) (lf 1499317) (lf 139103322218653) (lf 3490139)) (node (lf 10403094675) (lf 5436416071) (lf 136905372803273) (lf 85771570872336)) (node (lf 121506572230797) (lf 53331750412305) (lf 8121131093) (lf 1335397)) (node (lf 1417261) (lf 118761685827734) (lf 3162391) (lf 126457662455886))) (node (node (lf 109961364447366) (lf 11584834534455804051482) (lf 53332287299617) (lf 3457383)) (node (lf 47830433718291) (lf 1663051) (lf 62129722712109) (lf 10200834072)) (node (lf 53328528744465) (lf 132506252353681) (lf 13872528070710125199448) (lf 123156980039726)) (node (lf 1360121175480811534) (lf 66526426767385) (lf 3522863) (lf 1876058))) (node (node (lf 9887797121271134814221) (lf 4228309039) (lf 1876069) (lf 3506545)) (node (lf 12282159239) (lf 7315628109) (lf 9298240007367613317292) (lf 10469269532)) (node (lf 125356406571170) (lf 14228807826) (lf 14020102025498287898684) (lf 126456051843126)) (node (lf 131953073684624) (lf 123709622395033) (lf 3547567) (lf 15705350250))) (node (node (lf 13892968591) (lf 56630151028807) (lf 1612345298024710182) (lf 3539321)) (node (lf 50031738707987) (lf 12322848423588720590862) (lf 13577380161132188991568) (lf 138548935098396)) (node (lf 1400875) (lf 16443416725) (lf 8657969249) (lf 138550948364346)) (node (lf 7852171315) (lf 53332555817045) (lf 3490127) (lf 7852171315))))) (node (node (node (node (lf 9518817198302440800262) (lf 2007221) (lf 51133398294557) (lf 3408215)) (node (lf 9731956877) (lf 56630687883271) (lf 1908841) (lf 3416479)) (node (lf 102814874558611) (lf 14027448463) (lf 16175145169) (lf 12482723875)) (node (lf 58827831894059) (lf 12617996333166656897094) (lf 3350935) (lf 827459))) (node (node (lf 10134610055) (lf 2039989) (lf 1135030266232406172) (lf 3408225)) (node (lf 14161240211) (lf 99135754527527676485877768) (lf 59930565173291) (lf 113259361976336)) (node (lf 120956816359564) (lf 62128917192721) (lf 68727597867061) (lf 15704809578)) (node (lf 1417387) (lf 48934106603545) (lf 3195173) (lf 14362034262))) (node (node (lf 5033385995) (lf 12550815898) (lf 106390194929469984315408416) (lf 3359083)) (node (lf 47832446984199) (lf 50033081278475) (lf 110016382146554406048989228) (lf 113259898847256)) (node (lf 811043) (lf 50033618231379) (lf 16712114393) (lf 131953073193006)) (node (lf 11745419407) (lf 119311441764505) (lf 3473719) (lf 16912449626))) (node (node (lf 43433863553039) (lf 811075) (lf 1876195) (lf 3506547)) (node (lf 1253401) (lf 14027432077) (lf 1925351) (lf 10469531676)) (node (lf 30239724199943) (lf 6241853525) (lf 16980476124) (lf 12482797626)) (node (lf 32439284424723) (lf 9150562459341049888920) (lf 3293509) (lf 16913309820)))) (node (node (node (lf 1204363) (lf 1396149973036711974) (lf 68725987057741) (lf 3539287)) (node (lf 1204243) (lf 113812943986823) (lf 66527500755017) (lf 3383707)) (node (lf 837755303000948874) (lf 936862535504150670) (lf 7852417075) (lf 14362001443)) (node (lf 102816082665643) (lf 119311441748119) (lf 3514795) (lf 16107044931))) (node (node (lf 13355901063) (lf 1531963) (lf 6510338127) (lf 3514795)) (node (lf 99516339626131) (lf 13490512009) (lf 1630362445917470762) (lf 15369109520)) (node (lf 1261718) (lf 114912858284177) (lf 1135043461982748884) (lf 16912769148)) (node (lf 15906218125) (lf 66526426882073) (lf 3522857) (lf 126458199326806))) (node (node (lf 10403029131) (lf 68723570860085) (lf 15101296848) (lf 3309933)) (node (lf 118207768879251) (lf 113263389532298) (lf 139104127639757) (lf 10201374744)) (node (lf 1859747) (lf 50033618214931) (lf 70926889492573) (lf 12214362166)) (node (lf 11745419407) (lf 136903762043081) (lf 3391803) (lf 128657893703776))) (node (node (lf 9731956871) (lf 1876169) (lf 1892455) (lf 3252619)) (node (lf 10268893333) (lf 8707854109071898132620) (lf 1892527) (lf 123155772080156)) (node (lf 88859811120682653817520134) (lf 16443416787) (lf 778303) (lf 123157785346106)) (node (lf 92484965266054652776169490) (lf 51133398278219) (lf 3375433) (lf 138553901154406)))) (node (node (node (lf 1105927) (lf 12282388631) (lf 123709890928797) (lf 3391835)) (node (lf 3422773267) (lf 1035941177416278150) (lf 108807751488355205353373736) (lf 3506559)) (node (lf 33537050976269) (lf 62127843434569) (lf 203416228479026) (lf 15033172003)) (node (lf 129205167022219) (lf 972895731106496662) (lf 3326221) (lf 123159127523406))) (node (node (lf 40133852274697) (lf 34638576115739) (lf 1843297) (lf 3342691)) (node (lf 954862087519248530) (lf 15638143177) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 18143888220177) (lf 123709085556881) (lf 2039929) (lf 113261375242286)) (node (lf 11142112669538808283150) (lf 66526963769417) (lf 3440943) (lf 138552827412566))) (node (node (lf 13624369291) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3441009)) (node (lf 12282159251) (lf 6241755211) (lf 139104396091565) (lf 131951596797976)) (node (lf 1482925) (lf 118211795902611) (lf 14020102025498824900700) (lf 123157516910646)) (node (lf 1417361) (lf 123709622493337) (lf 3522875) (lf 15435874405))) (node (node (lf 13892706443) (lf 125358554317000) (lf 1612345848116297798) (lf 3449251)) (node (lf 1269787) (lf 44535523106831) (lf 70926084186217) (lf 128653330300956)) (node (lf 1035923583015338118) (lf 14564368533) (lf 8658067553) (lf 128655343566906)) (node (lf 837768498751226002) (lf 12765570287955624935450) (lf 3408207) (lf 136355548954736)))) (node (node (node (lf 4764917767) (lf 16711606453) (lf 139103053717661) (lf 3539291)) (node (lf 10403111059) (lf 5973286983) (lf 1080992019110461640) (lf 10939924496)) (node (lf 86321998758028) (lf 62127843434513) (lf 8121131061) (lf 1876131)) (node (lf 4094009387) (lf 118211594469526) (lf 3277079) (lf 128656685744206))) (node (node (lf 1138699) (lf 11584834534455803985946) (lf 106390194929471084095537232) (lf 3506535)) (node (lf 30238247673863) (lf 50033081294923) (lf 68726792478797) (lf 10939990040)) (node (lf 1335331) (lf 8855378520966094717072) (lf 1693423836756607080) (lf 11677769774)) (node (lf 1360121175480778766) (lf 103972048106303450790821912) (lf 3309875) (lf 15435874394))) (node (node (lf 86321394720907) (lf 1432179320012849198) (lf 827491) (lf 3539313)) (node (lf 14429642887) (lf 14832738507) (lf 1974507) (lf 10940022812)) (node (lf 1368103) (lf 14363025554) (lf 139104664527069) (lf 128655075131446)) (node (lf 1466419) (lf 136904298930329) (lf 3178821) (lf 16107044965))) (node (node (lf 7600842263877932630150) (lf 56630687899719) (lf 128108608643271) (lf 3187075)) (node (lf 50031738707979) (lf 12322848423038629232654) (lf 1657395039200706664) (lf 11677319203)) (node (lf 32438747504683) (lf 9003002018649834406036) (lf 3162371) (lf 13825065027)) (node (lf 7852236853) (lf 53332555817037) (lf 3539279) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 51133398229021) (lf 3424599)) (node (lf 114908697059465) (lf 98530627489893313900199942) (lf 66528037642343) (lf 3441021)) (node (lf 102814874558603) (lf 113813078204559) (lf 16175177937) (lf 12483584058)) (node (lf 58827026554891) (lf 12617996333166656897046) (lf 3416479) (lf 1876035))) (node (node (lf 11208351879) (lf 16711590041) (lf 1135028616360984732) (lf 3440993)) (node (lf 15944596496403) (lf 14027399367) (lf 59930564976683) (lf 117657408552976)) (node (lf 10403111055) (lf 123709085573325) (lf 112434676557187076642734132) (lf 16107044899)) (node (lf 15906218155) (lf 53332287348809) (lf 3309861) (lf 123159664394326))) (node (node (lf 5033517067) (lf 12550750362) (lf 123709890961617) (lf 3391851)) (node (lf 10256632912558071889926) (lf 58829174300683) (lf 110016824868412175078228012) (lf 117657945423896)) (node (lf 1368227) (lf 5839167571) (lf 136905574121688) (lf 136351119769646)) (node (lf 1433767) (lf 123709622509769) (lf 3506487) (lf 15033213024))) (node (node (lf 43433863536647) (lf 11953940565911115726914) (lf 1908965) (lf 3277173)) (node (lf 48930482233367) (lf 15906611405) (lf 1925327) (lf 113260167282716)) (node (lf 56628540203047) (lf 7852499029) (lf 139104597410012) (lf 113262180548666)) (node (lf 3959873587) (lf 9150593986187843141784) (lf 3342661) (lf 128658296356966)))) (node (node (node (lf 1335435) (lf 1396149973036711958) (lf 68725987057693) (lf 3178841)) (node (lf 1812127763) (lf 127008023060679) (lf 66528037642313) (lf 3408255)) (node (lf 1286173) (lf 1712209) (lf 203417436569682) (lf 14362632278)) (node (lf 129205167038635) (lf 119311441649815) (lf 3547567) (lf 16912449603))) (node (node (lf 7305658333200028598407) (lf 34638710399027) (lf 6376087639) (lf 3539297)) (node (lf 99516339658901) (lf 14564335817) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 1261710) (lf 132506252353743) (lf 1135043461982748852) (lf 100067235512366)) (node (lf 1433647) (lf 66526963769429) (lf 3162411) (lf 128657222615126))) (node (node (lf 10403045515) (lf 33539064438813) (lf 15101264080) (lf 3285391)) (node (lf 10268893319) (lf 128656552321162) (lf 139104127639725) (lf 15369175064)) (node (lf 10773348927599370633250) (lf 5839151123) (lf 68727329366077) (lf 113261912113206)) (node (lf 1433773) (lf 119311441666201) (lf 3440955) (lf 131956428636256))) (node (node (lf 11745239183) (lf 1745101) (lf 57731273482311) (lf 3375481)) (node (lf 119307280507029) (lf 1695823) (lf 1695919) (lf 10469810204)) (node (lf 100617059360903) (lf 14295916693) (lf 210015311609918) (lf 12483076154)) (node (lf 102816619602099) (lf 50033349713947) (lf 3162443) (lf 131957099724906)))) (node (node (node (lf 1543626759) (lf 12282290327) (lf 139103322218701) (lf 3440987)) (node (lf 5570256915) (lf 1035945575462789254) (lf 136905372803303) (lf 3539327)) (node (lf 51131384569869) (lf 44535523123217) (lf 2007157) (lf 15033720928)) (node (lf 6862972516324592599178) (lf 118761685926038) (lf 3375377) (lf 13825253454))) (node (node (lf 110511187435657) (lf 32439015923739) (lf 53332555800657) (lf 3359079)) (node (lf 1237015) (lf 14564270217) (lf 1941613) (lf 138548129792016)) (node (lf 53328528777241) (lf 132506252353737) (lf 70926621122665) (lf 117659421818926)) (node (lf 1360121175480811558) (lf 53332287234073) (lf 3457327) (lf 15033172058))) (node (node (lf 15944059559947) (lf 4228341815) (lf 126459139874978) (lf 3457393)) (node (lf 14429642899) (lf 6241787981) (lf 139104127393965) (lf 136349643374616)) (node (lf 1876141) (lf 117661972979858) (lf 14020102025498824900668) (lf 12214640694)) (node (lf 1974445) (lf 136903762026649) (lf 3211583) (lf 15436914790))) (node (node (lf 11745222791) (lf 1630279) (lf 1612345848116297766) (lf 3473785)) (node (lf 50029725442067) (lf 12322848423588720623686) (lf 62129722695761) (lf 131951865233436)) (node (lf 7046766631) (lf 16443482325) (lf 8658034801) (lf 131953878499386)) (node (lf 1482805) (lf 12765570287405265141786) (lf 3440975) (lf 138554572243056)))) (node (node (node (lf 4765048839) (lf 1499289) (lf 139103053652125) (lf 3244381)) (node (lf 12013723795) (lf 7047028807) (lf 1117024664621449416) (lf 95667175669776)) (node (lf 990878240020267148) (lf 62128917192781) (lf 8389566549) (lf 15435874339)) (node (lf 7315234859) (lf 1777753) (lf 3375385) (lf 131955220676686))) (node (node (lf 1812062219) (lf 11584834533905444192282) (lf 106390194929471084095537184) (lf 3178857)) (node (lf 47830433718279) (lf 58829174317131) (lf 68726792478765) (lf 95667712540696)) (node (lf 319523) (lf 8855446076609906966672) (lf 1693423836756607064) (lf 15369355310)) (node (lf 11142112669538808283150) (lf 103972048137830297449857048) (lf 3359031) (lf 15704342618))) (node (node (lf 918828891648401546) (lf 581699) (lf 860261) (lf 3359091)) (node (lf 14429905047) (lf 13758980237) (lf 1974503) (lf 95667980976156)) (node (lf 30239724216359) (lf 1744981) (lf 139104597410012) (lf 131953610063926)) (node (lf 32439284441139) (lf 136903761928345) (lf 3195205) (lf 16108003440))) (node (node (lf 1187857) (lf 56630687948871) (lf 15638257863) (lf 3219847)) (node (lf 10537361555) (lf 14027448523) (lf 1657395039200706640) (lf 11678277678)) (node (lf 58827026571307) (lf 1761367) (lf 3187075) (lf 14362001475)) (node (lf 1482931) (lf 68725987057755) (lf 3162451) (lf 1482931))))) (node (node (node (node (lf 1204359) (lf 34638307680279) (lf 68725718605853) (lf 3473751)) (node (lf 14026940559) (lf 98531217821732469624815622) (lf 62129454243913) (lf 3539325)) (node (lf 12550627475) (lf 13893197967) (lf 16175145169) (lf 13825064995)) (node (lf 58827831861259) (lf 12617996333166656798742) (lf 3449251) (lf 15435874371))) (node (node (lf 13355835527) (lf 2039961) (lf 6510338139) (lf 3473761)) (node (lf 46731190542357) (lf 14564270279) (lf 58830516477995) (lf 9664413712)) (node (lf 10335993998) (lf 114912858316945) (lf 139104933028053) (lf 16107462768)) (node (lf 1417357) (lf 66526963769431) (lf 3326245) (lf 14362124374))) (node (node (lf 80396297311661228071944203) (lf 102816283967642) (lf 123709823844560) (lf 3457387)) (node (lf 10256777027746147745798) (lf 58829979607051) (lf 110016824881924623227781164) (lf 10201284632)) (node (lf 1400995) (lf 6107603027) (lf 2072701) (lf 138550143057966)) (node (lf 1433743) (lf 136904298930391) (lf 3522871) (lf 15369764960))) (node (node (lf 9731956875) (lf 1679561) (lf 1941733) (lf 3309941)) (node (lf 10330573015638421454868) (lf 14832738445) (lf 1925295) (lf 117658213859356)) (node (lf 56628003266567) (lf 14564368595) (lf 1056863) (lf 117660227125306)) (node (lf 3691405331) (lf 9150593986187708924056) (lf 3211591) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 1396149973036613654) (lf 105181121517887267174711324) (lf 3211609)) (node (lf 3422740499) (lf 127008023109831) (lf 66528037642281) (lf 3441023)) (node (lf 15944730714125) (lf 53331750412365) (lf 203417436569650) (lf 737315)) (node (lf 102816082649227) (lf 118211661586583) (lf 3383707) (lf 117661569302606))) (node (node (lf 1122313) (lf 33539064487963) (lf 6376087631) (lf 3162467)) (node (lf 810733705035423890) (lf 15638077641) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 1228942) (lf 123709085573265) (lf 1117027413064843444) (lf 102266258800686)) (node (lf 34637770743847) (lf 53332287332377) (lf 3359023) (lf 131955757547606))) (node (node (lf 11476787339) (lf 68723570860077) (lf 123709823844560) (lf 3375473)) (node (lf 12282175639) (lf 1679437) (lf 130307900154029) (lf 126454038577176)) (node (lf 1417379) (lf 6107586579) (lf 68727329235005) (lf 117659958689846)) (node (lf 1433745) (lf 136903762043033) (lf 3473723) (lf 136354475212896))) (node (node (lf 13892722831) (lf 1876173) (lf 57731273482279) (lf 3408249)) (node (lf 14563877013) (lf 44535523139655) (lf 1080992568866095278) (lf 15369207836)) (node (lf 127005875298439) (lf 14832836821) (lf 8658067577) (lf 15369453626)) (node (lf 6863008549520194945170) (lf 12765570287955625001034) (lf 3342667) (lf 136355146301546)))) (node (node (node (lf 2617368583) (lf 100617260679318) (lf 123709890863261) (lf 3473755)) (node (lf 5570453523) (lf 1646665) (lf 136904835915977) (lf 83572547584016)) (node (lf 121506572230805) (lf 62128917192783) (lf 8389599349) (lf 1876003)) (node (lf 8633859947400709554314) (lf 972895731106496662) (lf 3522833) (lf 15369617486))) (node (node (lf 109960827576454) (lf 11584834534455804051498) (lf 53332555800609) (lf 3424615)) (node (lf 30238247673875) (lf 8560262142083443769480) (lf 68727060930667) (lf 85772107743256)) (node (lf 53328528777233) (lf 123709085524113) (lf 66528306077785) (lf 11677679662)) (node (lf 1360112928808026126) (lf 66526963769369) (lf 3506479) (lf 827482))) (node (node (lf 24740957921293) (lf 4228341807) (lf 128658163130530) (lf 3482023)) (node (lf 118209782145171) (lf 7315529805) (lf 8855504637150434525356) (lf 138548666662936)) (node (lf 1876149) (lf 117661972979858) (lf 14020102025498824769596) (lf 15369420854)) (node (lf 1974417) (lf 136904298930377) (lf 3350935) (lf 15704342629))) (node (node (lf 13892706439) (lf 47834058006599) (lf 1612345848116068390) (lf 3506553)) (node (lf 50031738724379) (lf 12322848423588720623630) (lf 70926084186193) (lf 136349911810076)) (node (lf 1333122667058085896) (lf 14832803989) (lf 8658034785) (lf 136351925076026)) (node (lf 4094074931) (lf 1810525) (lf 3457359) (lf 138555109113976)))) (node (node (node (lf 9597689991) (lf 2039991) (lf 1008927826794610844) (lf 3318163)) (node (lf 14161207443) (lf 5973352521) (lf 1925227) (lf 100065222246416)) (node (lf 120956816408724) (lf 62128917192777) (lf 8389566517) (lf 15436374118)) (node (lf 4094009357) (lf 53332287348821) (lf 3490073) (lf 136353267253326))) (node (node (lf 5033287691) (lf 102816283967642) (lf 106390194929471084095471648) (lf 3211625)) (node (lf 47832447000599) (lf 58829979623499) (lf 68727060930637) (lf 100065759117336)) (node (lf 352291) (lf 8855446076609906933904) (lf 1693423836756508760) (lf 126455514972206)) (node (lf 11745452175) (lf 123709622509781) (lf 3408183) (lf 16107044954))) (node (node (lf 918828892453707914) (lf 614467) (lf 893029) (lf 3391859)) (node (lf 118209782145159) (lf 14832771277) (lf 1974479) (lf 100066027552796)) (node (lf 56628003282983) (lf 5973385299) (lf 16980541676) (lf 136351656640566)) (node (lf 3691421747) (lf 9150593986187843240136) (lf 3227973) (lf 16644874360))) (node (node (lf 10035389081661512728588) (lf 47834057990151) (lf 15503777959) (lf 3375485)) (node (lf 10537361547) (lf 14027448519) (lf 1657395039200673872) (lf 12214255651)) (node (lf 58827831877675) (lf 48934106488855) (lf 3293443) (lf 737347)) (node (lf 12148170901) (lf 53332555816989) (lf 3293523) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe618b842b05e9 0x18d23fdc2ad04e5 0x19cc2d946358d16 0x1f3a3ffc6370ffb) (w 0x1b4a400c7c9090a 0x200e3f987cd076e 0x19c2402c0f30485 0x19cc32948078ce6)) (q (w 0x202e27f88098ce2 0x1cfa406c68b0b5d 0x19cc312480f890a 0x1104409c6711023) (w 0x205e2428538902b 0x20662c786890ad9 0x188240dc68b0cd9 0x1a2c344481d8d16))) (q (q (w 0x20862b68621103f 0x1a2c2e448238882 0x1f9c19186ac904b 0x20a62c48638904f) (w 0x207c336482b88f2 0x16f2416c56d103f 0x1a2c327481b9036 0x13fc418c689105f)) (q (w 0xcac13948338ada 0x19ac3244327864e 0x131613284c50bbe 0x1bd241ac1650369) (w 0x15b241bc7bf07fe 0x4e422048398d26 0x10a43d1483b8646 0x10b43da483d884e)))) (q (q (q (w 0x6e241ec83d0f4a 0xab41cc483f8306 0x202427d4841854a 0x15bc25b84850a7e) (w 0x60c12087689087 0x7f40f7484582f2 0x211e0d2855e83df 0x1132424c22102b1)) (q (w 0xcb4226484b87b2 0x213e068812a909b 0x1cd2428c0d1025d 0x3443a74853909e) (w 0x4b242ac12b019e 0x1c34008485780f2 0xf2406880f090b3 0x2176038801090b7))) (q (q (w 0x19fa42fc72d0e02 0x18ac31448618b1e 0x17de32b85f690c7 0x1132432c2270fbd) (w 0x18ac2fc4867866a 0x1702434c5b70bf3 0x1a2c308486b8b0e 0x1742436c6210c23)) (q (w 0x1a0c2e545d18b16 0x17462e8861890df 0x19fa438c7110021 0x10b43d948738c22) (w 0x1cac00848758f86 0x21e638a801090ef 0x3fc43dc7050021 0x160c2f2487d81fa))))) (q (q (q (q (w 0x9ca43fc5a704ca 0x113420a84110652 0x1a3c2b648818892 0x220e192844a8d1f) (w 0xf641e98273082a 0x104413948859102 0x6a42b14887882a 0x10bc21887a29113)) (q (w 0x21c403987909117 0x223e2c485b4911b 0x224643c80730f25 0x9ca406c80d0cfd) (w 0x10b43a84893864a 0x10b43dc48958e9e 0x1c6c00848978f52 0x16f244dc2731133))) (q (q (w 0x162c2e2489d8d16 0x119c234855c913f 0x228e33986049143 0x19b4300c68b0c01) (w 0x14bc170855c914b 0x1c0400848a784e6 0x22ae32b86909153 0x6ec2dac56d0b6a)) (q (w 0x16e62c685b8915b 0x22c630588af8376 0x1a02459c8a30be9 0x1cc09648b58d06) (w 0x1d8245cc109116f 0x22ee3ab874d110a 0x1d1c45ec1cd02b1 0x1cba45fc7e30e56)))) (q (q (q (w 0x1d244248259039a 0x42382c7050ede 0x1c06380874d1172 0x23063d4870d02b1) (w 0x902461c5db04c9 0x157a462c1470292 0x232623388c788d2 0x562424c8c51092)) (q (w 0x2124395c7e30e56 0x160c2d348c58442 0x197c2884583829a 0x32409545a78b0a) (w 0x1cca466c1071197 0x85a467c07300e2 0x21c2468c1450292 0x42469c109020e))) (q (q (w 0x16fa46ac109020e 0x84411c88d790de 0x236e0f2823891b3 0x217246ec8610be1) (w 0x2176095812d01aa 0x188446fc68b0be1 0x1a0c30948e185f2 0xfc4472c60311c7)) (q (w 0xcd43cb888691cf 0x15bc3e748e9865a 0x15e43e748eb8ae6 0x15dc3af48ed8aea) (w 0x22f439c48ef8ea6 0x170238ac7150f8e 0x22f60dd87fd8ffa 0x1eea478c2db0895)))))) (q (q (q (q (q (w 0x121423b48f38692 0x23de37e801091eb 0x2ca468c8d10021 0x23e604c8377022e) (w 0x1f2a384c7090021 0x15dc3f448fb88a2 0xd4c1ca48fd8f92 0x5140b943538786)) (q (w 0xf0e315869282e7 0x23b43e685770fe5 0x23b60f682408d27 0x1d1232ac5890ca9) (w 0x1ed247fc735074e 0x240637587d1080e 0x240e23382e109b1 0x190a482c5170a79))) (q (q (w 0x202429f49078d16 0x8ea485c4f91213 0x8a2486c2510306 0x19cc330490f82a6) (w 0x1a2e345865c8cc3 0x42a488c5170aad 0x5943dd4913800e 0x1a0c2df49158ea2)) (q (w 0x197248cc65f122f 0x109c446465d90c2 0x223607e812a90c3 0x1a1248dc66d0a7d) (w 0x247633885570b0e 0x247e21584270f21 0x248606d80d50021 0x159c25b84851215)))) (q (q (q (w 0x248e0fe82429217 0x82a492c89d0cfd 0xe0423c49278ffa 0x10bc3da43818a26) (w 0x19ec2bd49298f26 0x53400185a11257 0x5f60be8185125b 0x14f20c2c4270ed1)) (q (w 0x1a0c32f492f876e 0x24ce345866c9263 0x143c48cc9190419 0x8c09549358ad6) (w 0x15f42bd8002926f 0x15f61db84428af7 0x144249cc8b50ca1 0x24f60f2893b8a2e))) (q (q (w 0x206e107881b0a7d 0x172c49fc6830b61 0x250e0f2820c9283 0x25163bb81830e89) (w 0x8f248fc91f1251 0x6f2494c56b03ca 0x16342e9494782ca 0x174e34389290b1b)) (q (w 0x4c2343c0db025d 0x59423c4949816a 0x52c23184549297 0x2536412867e88ab) (w 0x14fa4a7c077025d 0x20bc2f84951890a 0x20be2e589288be3 0x13fa4a9c5150ac1))))) (q (q (q (q (w 0x235c10549099212 0x255e0f2851292ab 0x2566028804f0259 0x14ba4a3c56b128d) (w 0x120c15b495b86e2 0x257649f865e856f 0x12b232bc6570c8d 0x1a0c322495f8306)) (q (w 0x135a4b1c5bf12c3 0x12d42b145058a0a 0x259e2c6823692cb 0x1eea322c93f0c89) (w 0x4aa49fc7c9084e 0x2184448496981aa 0x218648f82ed00ee 0x61608381850ed5))) (q (q (w 0x20be2d88585105d 0x249a4b5c3750ac5 0x19ec2fe496d82ca 0x197c31b83808bfb) (w 0x16c42d985850b0e 0x17b21c0c56b037a 0x145c3d045ed8cf6 0x25be2b389508cbf)) (q (w 0xa4a4b8c4b70ab1 0xe6c1ca8973854e 0x25de25b84fc92eb 0x9ca31bc6730c6d) (w 0xda4224467386de 0x11d425184fa92f3 0xdc413944a3836a 0x25f602982cc92f7)))) (q (q (q (w 0x25fe1df83c504e5 0x184a4c0c3d704e5 0x25fc2264613922e 0x24ce4998510922f) (w 0x260e25984e308a9 0x14c24c2c36904e5 0x12aa298c5450406 0x191c27d81b508de)) (q (w 0x16142c4864f0b62 0x17242e585cf0b1e 0x159c12884b70476 0x19e22e4c1830ad6) (w 0x28c0954647915e 0x4aa4c3c395115f 0x262e10b89898142 0x8324c6c3ab0a79))) (q (q (w 0x14542a248d791ae 0x18e4251498f8906 0x161c2c4864f0b66 0x16f42e085c30b1e) (w 0x15ac2b38485041e 0xda41ac44a382ca 0x170624d85448b13 0x26462a283750891)) (q (w 0x1562449c3291125 0x60c25b81b9101a 0x240a406c56b0ace 0x191c4b749038352) (w 0x2162323c56b02ca 0x85a4c9c871085a 0x265e050899582e6 0x424ccc0d30256))))))) (q (q (q (q (q (q (w 0x54411446bb8d76 0xda41c8499b8a66 0x113422482ff1126 0x1c6c4cd8729078e) (w 0x21c421787090022 0x1c6e06a80d101ba 0x266e1c585890891 0x267622682ff0721)) (q (w 0x1f543ee84a30fbd 0x224c3ec873d0eae 0xf1c1c683bf0616 0x4b4029899b133a) (w 0x13b426f84e500e6 0x35406e80b509d2 0x1e5c21787b8933f 0x39c089823a9343))) (q (q (w 0x16542ce85cb00fe 0x16bc2d8858f0b0a 0x138c3de81830372 0x15ac03186470f76) (w 0x1f0a089c133085e 0x1eec3de890b0ac6 0x44c39b84eb09ce 0x1da437486a70f82)) (q (w 0x10bc3df87510d8e 0x44e13982e1061a 0x1e6c48585630f41 0xc3427584e70f32) (w 0x16163cf827305c2 0x15ac49481e511ad 0x235e0a981d88b97 0x94428b89250aad)))) (q (q (q (w 0x7943d0820d080e 0x1e742c288d7114e 0x1d943a6879f0dca 0x235407f81130f22) (w 0x342b5856701e6 0x60c2e545859342 0x1d343b280f7114f 0x1e64271879b048a)) (q (w 0x1e7c372879d0c8e 0x1843c888cf0e9a 0x43c07348cf809e 0x163c2ca859d00fe) (w 0x1da40c181b90b5e 0x138c3de82450226 0x1cdc09986470f76 0x1b1c37486a70f82))) (q (q (w 0x233c21787bf0ea2 0x13c46b80b1023a 0xb8c096885d00c2 0x111419983310b0a) (w 0x37405a856b061a 0xe7400680d501a2 0x267c4d08273078e 0x43e1e2871b077e)) (q (w 0x20343dd84e30f79 0x44e21780630c8e 0x139c3dd890b0f79 0xc6c089873709d6) (w 0xe40444113885e 0x83a2d7c0670b0b 0x5944a387fd8ffa 0x1ef43dd80630306))))) (q (q (q (q (w 0x138426d84dd0e6e 0x15ac12881130f7e 0x24ac2ed4113885e 0xc42edc2650006) (w 0x3a405380a50066 0x163c2ce803181ce 0x91c0ed820d0b7a 0x1da4469812d009e)) (q (w 0x1f0c35381330226 0x1d4436386e90f82 0x10bc3bf87b70e1e 0xc2052c03b0ad6) (w 0x19dc48240318266 0x1e84018859f0b16 0x1b0c351879f0dca 0x294383877b0f2a))) (q (q (w 0x221c20b82e70b5e 0xb3c087844b07ee 0xf1c1df83c504e6 0x37405a8567073a) (w 0x267c4d0803b01a2 0x229c3b240318e36 0xee3a6879b0e66 0x1ef439b88a70ed1)) (q (w 0x235401d842f0ea2 0xcec033812d01e6 0xa4c27184eb09ba 0x11241c882a505be) (w 0x37405a8031089a 0xc638d899f001a 0xee0ee81e31259 0x2963cf842f0f81)))) (q (q (q (w 0xc606a899b0061 0x25fc13989790729 0xccc0e3807a814f 0xc0c42089a1014e) (w 0x28c1ac40e7809a 0x4ac27582930736 0x21c4217870881d3 0x155c4a68236821f)) (q (w 0x145c0f2818304a2 0x1da43de87c30dd2 0x15ac2b387510e6e 0x9442e985568227) (w 0x1b943b285170306 0x1d34399879b0f42 0xa4c2718113085e 0x43c05181070736))) (q (q (w 0x29c443841701d2 0x3cc2b389a1014a 0x112c1b783f7009a 0x4ac073844d078a) (w 0x1c9a052c031025e 0x23dc394871f0c8e 0xe6c05180111152 0x13a427684df0612)) (q (w 0x39c226839d014a 0x4bc095804d00c2 0x72c0b940a58062 0x2841cd821708fe) (w 0x4ac02688d10146 0x28c08740a7825e 0xf1c1cc83950612 0x4ac02680a7014a)))))) (q (q (q (q (q (w 0x9ca018c031025e 0x11a429840a5866a 0x19c09640e78a8a 0x43e1b3835881d3) (w 0x72e1cd81138732 0x36c09781e3804e 0xc42c5c00708ff 0x113416f84488063)) (q (w 0x99c13683e30b3b 0x1e44216878e8b3f 0x1dc4c945bd9116 0xc2a2e9c5bd00e6) (w 0x191e194844d054e 0x9cc1b884d70ab9 0x220444483250e0f 0xc2c2e48875110e))) (q (q (w 0x1d9c3738647052a 0x4446a805301fe 0x174c09680f3112e 0x1cd427287ad0e1a) (w 0x1ebc27487ab09da 0x1c3601885bd09be 0x224c25183d10f61 0x1c3e2de88970616)) (q (w 0x139416682fd11e1 0x1514323849a8e37 0x112425183750f62 0x1c6c185870f1126) (w 0x1401580d9112a 0x1cd43d587af0e1a 0x13b427488970f5a 0x2d42de84e509be)))) (q (q (q (w 0x128e01885d3025e 0x36425581f11089 0x1da42c788d30c86 0x13f42e484510c9e) (w 0x104c46b84b70dd2 0xc34449832f10ea 0x159c22684491102 0x174c09680f3025e)) (q (w 0x137c3df84ed0e6e 0x10b438887bb0f7a 0x16f427284e90946 0x25ba2c7c031112e) (w 0x13fc32985870ce2 0x224c1e887c1090a 0x137c3df8567061a 0x13a4251842d0f76))) (q (q (w 0xe7401888970b7a 0xa5418545678b1e 0x161e43880530c8e 0xac2c7c71b0615) (w 0x10b42b38587000a 0x174c096812f0946 0x128e01885bd09d2 0x60c22881e50701)) (q (w 0x41c097876900c2 0x13943de87a30136 0x225439b87bb02ca 0x128c27480071332) (w 0xe0601885bd09da 0x2d403087fd0375 0xe042b3c12b025a 0x15ac39b87bb02ca))))) (q (q (q (q (w 0x13a40038999112a 0xc42de84ed0946 0x5942b585668703 0xe0421687350f56) (w 0x13a40038999112a 0xc42de84ed0946 0x60c41781bc8acf 0x41c097876700c2)) (q (w 0x5942b380f30136 0x10b43d687350f56 0x2254272856b0702 0x128c27480071332) (w 0xc601885bd09da 0x4b41c0c09b025d 0x159e43f814c8947 0x161e22582ad0891))) (q (q (w 0x140413983710ab9 0xd9c1ab45018662 0x1ccc21887348b93 0x1e8c07b86e68ba7) (w 0x1cd421687368c87 0x1ccc21587388c8f 0x108413684228ce3 0x108e19184408843)) (q (w 0xe52386c62b0cb1 0x1d1a387c39b054e 0xccc22547118ac2 0x15b440f853c8e37) (w 0x10f2406c5170ffb 0x238c346481f9042 0x21162b683ef105f 0x7941f886130419)))) (q (q (q (w 0x176a309c2550692 0xe5242ec2bb0586 0x12dc2544875878e 0x84155803890ff) (w 0xd2c1a185da8043 0xf641e982728073 0xd2e1e889808557 0x14fa052c3310149)) (q (w 0x205624283b7102a 0xfca44ac28f0735 0x21b421e489787fa 0x18ac33148a787e2) (w 0x17ba331c6190a1a 0xc16485810bae 0x233e037812e8bdf 0x49a314c70d0c51))) (q (q (w 0x227c304470d80ce 0x90c397489f841a 0x1814408843c91ab 0x204618b84f88c0b) (w 0x23c609a80ff0db9 0x1822485c3110881 0x15b21e1c56d0786 0xff440f49258d1a)) (q (w 0x1a04341868c9253 0x1a0e2a986818ada 0x18e22f2c5e504c9 0x1214239856d1156) (w 0x207421d46398e86 0x18ac30446898d12 0x1a3618682f48c13 0x8f440ec58d0d29)))))))) (q (q (q (q (q (q (q (w 0x202427c48ab8ada 0x1cfc3a18485102e 0x171e2ec85c69013 0x24ae2b6820d0d2a) (w 0xe524a3c2510db9 0x8e24b7c3910056 0x904397498184a2 0xc34225499384a2)) (q (w 0x267e2e382109337 0x26864b782930721 0x111a4d1c3c70b81 0x20b440b49a5878e) (w 0x20c6418856c905b 0x9924d3c48508e5 0x24e42a945df8bbe 0x12542a249a989f2))) (q (q (w 0x1bf637e89209357 0x992227c30d089d 0x5d424945e38bc6 0x2682249c47308f2) (w 0x1a242b64921878e 0x186631586188d13 0x1d0a40ec81d0ad9 0x18e439f49ad905a)) (q (w 0x26b64d6873e8c73 0x26824d7c2550e5d 0x174e33885d3077e 0xfc2338c81d0471) (w 0x1132417c56d105e 0x26ce22589b186de 0xbd24dac1010485 0x9f43fc49b784fa)))) (q (q (q (w 0x26ee14783909373 0x26f6095804d025d 0x7ca4dfc8a50705 0x5140b841f38292) (w 0x14ae234852a82e3 0x115a297c4690a5d 0x5240f8414b8296 0x6560a3819483e3)) (q (w 0x14b20cbc147032d 0x119c26b445788d2 0x126e232849a89af 0x136224ec4650939) (w 0x5240f744d988ce 0x14b6234895a83df 0x124240bc575102d 0x974143449188ba))) (q (q (w 0xb2612f82c8850f 0x7aa292c4610a49 0x117c26341eb8282 0x130e22f84c2898f) (w 0x6221a8c26106a1 0x4f40b54189827e 0xa1612e828482d7 0xd4a229c14308a5)) (q (w 0x15dc49740cb8196 0x1416233850486a7 0x20ea44bc427112d 0x874382483b8af2) (w 0x108e2bc84228e0b 0x23622f7c25f0bdd 0x4fc0be48d984aa 0x217612f885c82fb))))) (q (q (q (q (w 0x24a2280c4450a01 0x98401c4929884e 0x229e21388a68073 0xa40ac5771029) (w 0x1604001457f8afe 0x11e2c880468007 0x5322c0c5a10299 0x16940a645918b46)) (q (w 0x5de2d58176829b 0x99212dc5d504b5 0x178413245a18bba 0xa8e2f582a284cb) (w 0x15b22d1c6950ad9 0x18ac023456d8d22 0x165e2ec8596808f 0x18ba0bbc5d902ed))) (q (q (w 0x19ec2cc45a58cf6 0x16a633d85a88b33 0x16422d5c67b0b59 0x19f42d045918cfa) (w 0x16b633586408b43 0x9922eac66b0bbd 0x187c2ff42658c9a 0x15fe30f857e8bb3)) (q (w 0x164a2eec61f0bc5 0x175c00145938bae 0x5160a280108007 0x420a8c1510021) (w 0x51c008413b8276 0x5260a48010828f 0x420a7c14f0021 0x1c7c00845d78e32)))) (q (q (q (w 0x178639380108bbf 0x422f1c6db0021 0x1c8c00845eb8e52 0x4634d80108bff) (w 0x562004c00902b1 0x3c0ac400d801a 0x116c1318452801f 0x52e231814a82b3)) (q (w 0x2432229c2e10a09 0xcd4280450584ae 0x14062b98928866b 0x205a309c42d0c25) (w 0xb044db461f937e 0x18be47185f28c57 0xc34196862b0e65 0x95410f872c8c83))) (q (q (w 0x19ae07b89808c9b 0x19ee12a80dd0e59 0x52233ec21303dd 0x112a348c00d0012) (w 0x251c2ab469587ee 0x65a34dc3f7082e 0x20141f846db80a2 0x1c7e41884fc8e33)) (q (w 0xe122ddc57f0b75 0x47a391c53d114a 0x171c10647278202 0x201645982fa8e53) (w 0x184452c0f30259 0x24a64dd8732921b 0x15b2383c8890e0d 0x1d043a1887f0cae)))))) (q (q (q (q (q (w 0x251e4718924925f 0x1c6a4adc09f06a9 0x24e42aa4981882e 0x2447b493989fa) (w 0x25224dbc00d001e 0x12dc3a149bf81e6 0x1c7e25b871e9383 0x270e1cd829111ed)) (q (w 0x14424e2c2910735 0x18043458389040e 0x87429d872d0cda 0x9f430f83ab0d7a) (w 0x81e3a184850e66 0x12dc286865d0aa5 0x14ea32ec51708a2 0x81c4e3c8190cda))) (q (q (w 0x1cfc3a1848509ca 0x145c1a4865d0e82 0x2682103c7430e7e 0xfdc1038735133a) (w 0x10443a3836906de 0x81e39e82730e6e 0x81c2e9899d0c8d 0x1cf4139836906de)) (q (w 0x143433085f4840f 0x1d0422886410ba7 0x268439a834909b6 0xcb4399842f0e7e) (w 0x26761a7885c8cbb 0x145c1b4836f0cb9 0x1d1410384110e8e 0x81e39e82730e6e)))) (q (q (q (w 0x197639e89b104e5 0xe124d8c87307e1 0x19724e4c3f111ca 0x21cc1f74207840e) (w 0x1ccc25b82c10aa6 0x197627184e90e82 0xb042a988dd05e9 0x138c3a04873896e)) (q (w 0xe44399827510e6 0x19741a487351376 0xdbc186874707ee 0x1d1428b873706d2) (w 0x1cf413984110e8e 0xdbc2268743040e 0x24a2439c73d04e6 0x237639b8647085e))) (q (q (w 0x21ca391c0bf0e45 0xdbc10388dd09ba 0x81e39e827306d2 0x914120810703e1) (w 0xdd41b785c090e7 0x24a6103873d04e6 0x13e41f786190cb1 0x1d0439984b70582)) (q (w 0xc341fb84e309d2 0xe4232cc7470692 0x120c32c873508fa 0xdbc4948545089a) (w 0x1cdc1ba83690822 0x1d0c103873d04e6 0x191c46e89a288fb 0xdd41b4836f08fa))))) (q (q (q (q (w 0x11f6103873d04e6 0x11cc1f786190c75 0x114431dc2c104fa 0x136c26f87410e66) (w 0x137c49046598692 0x120c32c873511bb 0x1cdc1b483f70a8a 0xdbc23e89ab0e7e)) (q (w 0x81c39e827306ea 0x1cf411189b68cb3 0x196446e86469243 0xdbc103847d1356) (w 0x1cf4139837506d2 0x3dc4d88556840f 0x12842a9447d84a2 0x128645a83ef0a1a))) (q (q (w 0xbea32cc67b0e5d 0x1934397467b8bee 0x19ac28583f08c9b 0xc3422648dd8aae) (w 0x26ae28585569253 0x11224d8c1010e5d 0x12d427c49cb840e 0x181c3a386550aba)) (q (w 0x9f430f83830a2e 0x101c32e49cd890a 0x193c27e49cf8a2e 0xfd4119851093a3) (w 0x1cbc4e886110d16 0x12dc4e786dd0e4e 0xb0438387470a2e 0x273439f84e30e82)))) (q (q (q (w 0xdcc1ce87430e66 0xd2439e827306e2 0x12dc4044233861a 0x1d0438387470a2e) (w 0xc3411984e509d2 0xe743a182070896 0x1cf413983bf0e6a 0x138c40784f88467)) (q (w 0x1d1c2ae8707096a 0x1d0c40c880d0c9e 0x1cf41398371073a 0x8cc103844b061a) (w 0x4ba119c9cb0e8a 0x247429e4707816a 0x202613b885c8e4f 0x1454286480f84fe))) (q (q (w 0x114428b85d2923b 0x1d0439f87470c82 0x112c26d84dd066a 0xefc39a83490e7a) (w 0x81c39e82731396 0x192a119c2330e8a 0x1242261c4c30bba 0x181a2c8c5910c7e)) (q (w 0x11441c184a90cae 0x174e1a482c104fa 0x23da303c06b025d 0x18fe1ca896f0136) (w 0x191a119c2330e6d 0x9cc1198449077e 0x11f2103c2070e7a 0x2e442e4233880e))))))) (q (q (q (q (q (q (w 0x184383447d84ee 0x17dc45182f7070a 0x159a320c6170c2a 0x4aa2b3c4c1097e) (w 0x192e0798647816a 0x20c427c4707870a 0x81c1e889ca9063 0xe52103c73d04e6)) (q (w 0x3dc46e49cb8682 0x167410348dd880e 0x1cfc13e861e939f 0x187e28b83490cba) (w 0x22412181250735 0x11dc01781fd04ea 0x8140b081770452 0x16842ee825b029a))) (q (q (w 0x1cc439d8341068e 0x90a017c72f0df6 0xfc428880f303b6 0x13fc0ec8313005e) (w 0x1cbc2608253031a 0x195434d85530aae 0x184431a868b116a 0x19e4336866f0cea)) (q (w 0x115424288170966 0x145c16784e30e7e 0xb9c16f82db05ca 0x187c39a84170dba) (w 0xbe3a283f70e86 0x154c34288070a79 0xbc0bbc741096e 0x1d0c30f87350792)))) (q (q (q (w 0x1d1428b839d0e66 0x198430a402f87ee 0x96e33183ee84a7 0x155c0bc81db1325) (w 0x198433f84af0a1e 0x185c30a86110cae 0x197602782448627 0x1cbc06d80d511ee)) (q (w 0x3cc07b812b025a 0xd2439a831307e6 0x1d0422882c104b6 0xbc26e84db0e7e) (w 0x1ccc1fb84170dba 0x472017c7450a2e 0xfd4079812b01da 0x138c3a082c10c82))) (q (q (w 0x2734203873f0dba 0x1cd42cf83490c3e 0xb8c186839d0e8a 0x3b622583310e86) (w 0x476242880b102d 0x5da189c30d0a2e 0x101c189873f09c6 0x5de19887430a2e)) (q (w 0xc34271811d0e7d 0x270a08ec3310e86 0x40407f83590cb2 0x474277812101fa) (w 0xcc407681770dba 0x1ccc017844b05c6 0x1d1428b839d0e6e 0x81c13685470a56))))) (q (q (q (q (w 0xb842b1402f939e 0x1d1c20a844b01db 0xe6a017c207005e 0xe74406411d804e) (w 0xb0442241778e8a 0x1054170844a8627 0x81c20a8563040e 0x273c01781770e8e)) (q (w 0x10ec1fb8560805f 0x1d0c18b883910c6 0x12a40ce84c682ef 0x1cf44db452b895e) (w 0x19061fb85628c3f 0xe0c1f782ef0875 0x20e445188e310c6 0xa1a32cc68f124a))) (q (q (w 0xbdc3fc82878032 0xfac2864663862e 0x1a1618b84fc8cf3 0x259434dc8190c9e) (w 0x137439f484587ee 0xb0425a84a908a2 0x19044c9c4c90e82 0x1d0c4dbc92512c2)) (q (w 0x270e3998739108a 0x1ff24e6c3170d11 0x1754324852b0a12 0x25841608313068e) (w 0x136c3a0452b924a 0x10ec188830f0a56 0x1cc439d883910c6 0x1d144e6874313a3)))) (q (q (q (w 0x1d1c39987391386 0x19661a486589387 0xa1a4e1c9c30e6d 0x12a417b82f508a2) (w 0x1d0c26487410582 0x17e432084b50d36 0x179c492883912c2 0x1cec1fd84350b42)) (q (w 0xeb41d383b30e62 0xc2f442878e8a 0x198c1a7803d0032 0xfbc1f987f905ee) (w 0x3441ca45e9862e 0x9ca4e9c3410cc7 0x4a24eac41b083a 0xbe407989d780c2))) (q (q (w 0xe641a0827507e2 0x1af418b80d10cc6 0x17e449288e3076e 0x274c18949d99072) (w 0x1d041a0831293a7 0x1d0c26e84db1342 0x1ccc143873313b2 0x270c3a288ff0e6e)) (q (w 0x1a22143c7470e72 0x1ce43a18317073a 0x1d0c34d87389387 0x270c1fb89650e66) (w 0x274234dc7470e66 0x3dc46a49c389e2 0x270c39c48d581e6 0x1a6c399839d0e8a)))))) (q (q (q (q (q (w 0x1a6c4db8737050e 0x1d1c39b8733050e 0x1a6e38383f4850f 0x10ec188830f0a55) (w 0x1c1e24784fe8a57 0x143c29d848502b1 0x18c4383814d03ee 0x155c26084bf0bba)) (q (w 0x19541d983ad0aa6 0x27343308807116a 0x145c34789250ada 0x12dc2a94707862e) (w 0xff428b8707136f 0xa1a383c925116a 0x1d14383843305da 0xa1e39d87310df6))) (q (q (w 0x14344e1c3410721 0x14dc39f8159051a 0x177431884ff090a 0xe7414b87310e76) (w 0x276613a89c293a3 0xaec4edc7f907de 0xeb41ce831713a2 0x17e44e9874511fe)) (q (w 0xa1c34786610c32 0xedc35e839d1072 0x15b432a89cd11fe 0x12d427e42878e8a) (w 0x211414349d18ac6 0x1bec3a287070e8e 0xd62143c73b0e62 0xe641c88707813e)))) (q (q (q (w 0x277626d8742908b 0xedc35e89d30e82 0x1d14143839d11fe 0x1d04406852a93a7) (w 0x20e443189d309b6 0x1d0c3a287310e76 0x75c34e452b850e 0x264c3a349d38272)) (q (w 0x24944b087470ac6 0x1d0c29583fd07ee 0x3441cc4287850e 0xb5416982f48a57) (w 0xfc00a80029327 0x103a00ac2f905ea 0xd42207c5d50c3a 0x25e287850d012e))) (q (q (w 0x2712143c2870e6d 0x9d41cc40df81be 0xb6416984a88bab 0x16b62d686488c3b) (w 0xe62324c517136d 0xbb401749b78522 0x112a4e2c2870e72 0x161c4e249df814a)) (q (w 0x155a4f0c2870e72 0x22d428883f1045e 0x1a3c492866111c6 0x1cdc1a489e107ee) (w 0x1d143a385170e6a 0x9f41c149e18e5e 0x161c1fb871893c7 0x1cdc1a4851103b6))))) (q (q (q (q (w 0x1cd41438739138a 0x238c347866113c2 0x1d143a38517124a 0x90c0d186da8e33) (w 0x27960c6824493c3 0x279e4ef83bf0891 0x27a613482a51089 0xa36134828d1089)) (q (w 0xf144f5c9e90899 0x1ce438c89c513db 0x161c0174719850e 0xe8413f885c805f) (w 0x4ac05a83850712 0xfc41f780f301ea 0x1a3c49288a311c6 0x1d1437d873b0692))) (q (q (w 0x27b439a40f5852e 0x106436e873701ea 0x1cf401783f7110e 0xa1c39c871905da) (w 0x3d606d89b6805f 0x1a72143c821087d 0x1bf435e80670272 0x1cd40958853025a)) (q (w 0x1c6603082f88743 0x7ca410c0610259 0x5bc0f9c21703fa 0x9f438c49c581b2) (w 0x1af238cc3a1025a 0xf0413949ed844e 0xf5413943c18796 0xb7c3fd43cb87ba)))) (q (q (q (w 0x126429843d586de 0x14a430f43dd84d2 0x1d0c18b89768933 0x1fee3a088190c9e) (w 0x1204014821502e1 0x13342b140298732 0x9a4157853082e3 0x16042d5818893df)) (q (w 0x1a3c330850c8313 0x9f432383888b57 0xfc407984e30e7e 0xd2441c86090c32) (w 0x1ce43a3873707fa 0x18fc47886bc8c8f 0x3cc1f883410cc6 0x1d0c18b843f0e32))) (q (q (w 0x1864271873f09b6 0x206441c86210bf2 0x1d1c39c873707fa 0x13e2323c6470e6a) (w 0x189c32a8553131e 0x18fa311c623116a 0x158231fc3f10682 0xbc1fb81710932)) (q (w 0xc5c4ee47198c8e 0xaec2f28015131f 0xe241d2839f011a 0x9f432c83f107de) (w 0x1bec398873b0692 0x20e430c86090bf2 0x133449046598e6e 0x126624c802e93e3))))))))) (q (q (q (q (q (q (q (q (w 0x27ce24d82a91089 0x1fe415c81a30965 0x149c24c884504ea 0x1d0c4f888390bf2) (w 0x196439a845509b6 0x191c271873f0e32 0x27ca24cc02f0e72 0x12642a285c104d2)) (q (w 0x1c6432c873509b6 0x1cf439c84e30e7e 0x9b41034499805e 0x113c27f464784d2) (w 0x275c17c465987ee 0xe2405a80f31252 0xfc4271873f04fa 0x17e430486190cb2))) (q (q (w 0x120c40c88390c9e 0x1cf426d85310e86 0xd2424c8647005e 0xaa44e746598e6e) (w 0x191c422873d0a62 0x126401786590e6a 0x1af405f872c8cb3 0x187a10dc2250436)) (q (w 0xae42594225899a 0xfdc30f83ef108e 0x86c11285410aba 0x235436e42258692) (w 0x5c41fb841907e2 0x145428881db0c3e 0x8941a4821b0a8a 0x182430c86610712)))) (q (q (q (w 0x115413e88390d1e 0x1cdc1a484e30e7e 0x86e32c802f0932 0x86c39a89eb139d) (w 0x14244d4421b8932 0x1d0c4978317096e 0x1cdc1fe83130582 0x12ec2ed42258e82)) (q (w 0x12a414082790082 0x1cfc2288473095e 0x258444b8225092a 0xd1c1a786190c6e) (w 0xc4c41c868f124a 0xbc37d87310e76 0x1cdc1fe87410582 0x13744d042258906))) (q (q (w 0x14542a984b70e86 0x1cd4298854504d2 0x20641a083490cfe 0xbc176873d0626) (w 0x89439b83fd0e82 0x89610d87390e8e 0x27341a4829b0bd1 0x13e425a86410626)) (q (w 0x12543a183170ff2 0xbc37d873108d6 0x120c11287390582 0x18642fc88190c9e) (w 0x1cdc10d87411072 0x12a425a864084f3 0xa6c4e183128537 0x11cc13a827d0e6a))))) (q (q (q (q (w 0x258413c873f08a2 0xb0434789250c6e 0x89439b821b0e82 0x1a143a142798906) (w 0x11ae32084b509ba 0x11ac39f84510535 0x2064492864f12c2 0x1cdc10d87410582)) (q (w 0x1d0a112c2250e72 0x1cd44ed846b89ba 0xc4c2fc86190692 0x86c3a082c11072) (w 0x126611287390e6e 0x76c11a82470e5d 0x5e42a285150a1e 0x25841f984af01e6))) (q (q (w 0x1a3c49286190cc2 0x126439f84511072 0xb040178279044a 0x89639b821b0e82) (w 0x154a11ac3f7089d 0x13e411a83130a12 0x2064497864f0cfe 0x12dc11287370582)) (q (w 0x125410d87410e86 0xbc39e85310906 0x8d63a382250c8e 0x9d413e88450e69) (w 0x11cc24180e684f3 0x1144347863704f2 0x86c3a082350e7e 0x8d61128647005e)))) (q (q (q (w 0x8d4227c8870891 0xbc24b82250e7a 0xc4c1fb8448892b 0x1d0439b82250692) (w 0x1a344d244998436 0xa34014888704ea 0x20e42fc84990e6a 0x1d04160814b0e7a)) (q (w 0x125411a87370436 0x131a014c02f044a 0x13d40ce84930b5a 0x12a425782a105ae) (w 0x18dc4b082f508e6 0x20e434789250bf2 0xa439f845104f2 0x89432382350a8e))) (q (q (w 0x1cec10d87410582 0xa639b802f0a66 0x11aa10dc3471339 0xff4014839d139a) (w 0x3cc09542258e6e 0x13742a18176846b 0x8943a38029073a 0x1844df4177805e)) (q (w 0x9dc060885c844b 0x5de0bb8738851b 0xe741fe89cd13b9 0xa8639b87390052) (w 0x10f44e689d30e85 0x124e1a489e288d7 0x132c4c786410875 0x188439c82a10e8e)))))) (q (q (q (q (q (w 0x1cd439e83c11032 0x1cfc41c86090926 0xbc39b839d02ee 0x274c28042a18052) (w 0xf3c35e87390ff6 0x20e430484930e6a 0x1cfc014802f073a 0x125639b82a102ee)) (q (w 0x2064310846b0e71 0x124c39a83cf0d7a 0x5dc39f88390c12 0xbc0148737073a) (w 0x114424a87470536 0x258415087410582 0x1cdc0bb873f124a 0xa6e1e1849282ef))) (q (q (w 0x1cfa150c6610d1d 0xf1c39a829b09c6 0x1cdc014839d02ee 0x186434d43c3805e) (w 0x1d0416088390c12 0xf1c39a83490786 0x1cdc014839d02ee 0x134c2af4029805e)) (q (w 0x5de12888dc805f 0xfc21e1c06f0259 0x182430c83850c96 0x1bc37e812e88d7) (w 0x4e41d0869d11e2 0x125640f83a186fa 0x1af224cc0290e66 0xa439983cf092a)))) (q (q (q (w 0x20e224ac39d0e72 0x1cd4235c34908d6 0x125639b839d092a 0x13ea25dc0d51119) (w 0x137c3a08743096e 0x1ccc40c864f09ca 0x131e3a384830052 0x139426f89c10e81)) (q (w 0x1ccc40c867f0aa6 0x151428a87470052 0x149c2e044c7898e 0x12644f6453184d2) (w 0xc0b4872c8933 0x13d425482c7043e 0x12641dd83a1087e 0xd3c2f285a10c1e))) (q (q (w 0xb3c28a850d068e 0x11e413985c1090e 0x211413a828908e6 0x1cfc3a184510a62) (w 0x139427484df0e82 0x188431b866112c2 0x1cf440c868f124a 0x1ccc37d87310e76)) (q (w 0x131c1be85330052 0xb220b4c739092a 0x11ca144c8c30bda 0x15142bd84830506) (w 0x143428985150126 0x7e429242c988a2 0x230a1d0c50d0a26 0x1d0439f82bf0592))))) (q (q (q (q (w 0xfc402184e509d2 0x186431b866107de 0x20e434783a5073e 0x1bec398873b08d6) (w 0xb261a480290e66 0x1cd21ddc4cd0abd 0x125439c81690592 0xc8c09b843e82d3)) (q (w 0x5a60b487368593 0x1cca24ac62909f9 0x131e014849989ca 0x9cc265c4cb0ac5) (w 0x16b627487328a83 0x11ac39b45e98052 0x10f2235c8ff0e6a 0x179c14245ed9026))) (q (q (w 0x146423a85a1003a 0x26b4242831f063a 0x1cc439d87430c72 0x1a3c31b873f0052) (w 0xa4399843b09be 0x1cfc40c862108a2 0x14aa307c37d0e8a 0x1cfc228863904ea)) (q (w 0x137c1db86bd073a 0x1d1401487330c1e 0x179a235c74108d6 0x17a4235452b8b42) (w 0x5a60b48739098e 0x19ca235c269083d 0x74c46244c785b6 0x20e430c83f28b43)))) (q (q (q (w 0x99c13683de8bcf 0x17a6029812c87bf 0x12ba2f7c2d10bdd 0xff439b460f830e) (w 0x1ce40b487470c73 0x28c04d88948c83 0x1a1633685388cb3 0x135a268c4d10ac5)) (q (w 0x18a427f468d84da 0xe1234dc3230846 0x3f409446fd8692 0x1fee1a483828e33) (w 0x22242b082030c3d 0x5a60b483f70c82 0x1c8a320c0d30255 0xe22391c5170692))) (q (q (w 0x8ea409c3ef11ca 0x2fc10745d18ba2 0x147405c85da911b 0x14341c2801b04f6) (w 0x1cd435e83490ff6 0x1cec1ce83c707b6 0x13ea13dc6fb0e62 0xafc13d80e70906)) (q (w 0x18243308655058e 0x20e4347856d125e 0x1cfc0b4864708a2 0x13943a084b709d2) (w 0xa439984df0e86 0x24ba13dc7370e8e 0x114428b86490cf2 0x198439b84df0e86))))))) (q (q (q (q (q (q (w 0x1d1449288b50d1e 0x1d04274873f04f6 0x1d1c014873309ca 0xf5c443844a84f7) (w 0x1ccc3238893057f 0x5a413d873d0052 0x1506443854084f7 0x1a3c39f880712a1)) (q (w 0x1d0c13d874509d2 0x137c1ce80290e66 0x224c22680290e66 0x1cf401487330c8e) (w 0x754490402982d2 0x15741ea854482d3 0x1d140b4874284f7 0x5a639c85770af2))) (q (q (w 0x221a33cc3d11321 0xafc226473b87ae 0x112244ac73d057f 0x1cf444bc0a50822) (w 0x15242a5825a91ab 0x1cd41a485d308a2 0x15bc3a2839d078e 0x1cfc3a0844d0582)) (q (w 0x15c43a184dd09b6 0x22543a345498052 0x14d412d454b8a92 0xb0422883490c76) (w 0xfdc44383c50e6a 0x136c39f87410896 0x1d142ba874309ba 0x15243a3873d0a96)))) (q (q (q (w 0x1cdc399802902d2 0x96e0148169089a 0x1d1405285030cf1 0x1cf42b8856f0e86) (w 0x163411d45038052 0x1d14076834a8a6b 0xf5419a87430aea 0x140c3a380290e7a)) (q (w 0x5a412d8449066b 0xae440945498052 0x1cfc22a82790966 0x9e639b834909c6) (w 0x186c2a5c5c7041d 0xb0424083ef02b6 0x9e43a0814b09de 0xd2439681a3017e))) (q (q (w 0x156c10f89210d7a 0x27a42a282270e6a 0x104444382a5055e 0x1cf446a854907ee) (w 0x96c19a85030e8e 0x1cdc399802902d2 0x15d444b874284f3 0x1d1c19a82790e8a)) (q (w 0x1cf40b4825b0a06 0x2fc30941698052 0x9e626f874284b7 0xcd60b480290af2) (w 0x5a4014857104f1 0x221c44145038e8e 0x1cf42a4c3d70696 0x140c19a873902d2))))) (q (q (q (q (w 0x1d142ba82788ab7 0x22040b480290ab6 0x1ce40b485030e7a 0xc941a54029866a) (w 0x9e60f2872882d3 0x157a19ac1a90abd 0x125421145038406 0x15a449c44238646)) (q (w 0x88c0c68872892b 0x1d0410f864d1242 0x1a7409c8423096e 0x248411386bd03a6) (w 0x1d0c2adc0290ad2 0x174e1ce87390e8e 0x1cb412a89b50e5d 0x48a309c21903fa))) (q (q (w 0x10ec35e83f701de 0x69c34e83231076 0x15a4309861f03a6 0x1262309c029073a) (w 0x1b74206843b062e 0xe7401485690c26 0x22d431c86488933 0x15a428b853d0cde)) (q (w 0x12643a046138052 0x14f433b88630c26 0xa41ce85690a2e 0x15a428b87268933) (w 0x1d1424c87428c27 0x126639c87470ba6 0x148629185210acd 0x189440385691209)))) (q (q (q (w 0xfc231dc0290ba7 0x26c436e467981ee 0x1af4396813504aa 0x4b430f82210432) (w 0x1ccc34e806f03a6 0x10f421d83170646 0x15a42ad87450c76 0x156e3a186390052)) (q (w 0x3cc084863f0e6d 0x184425b874113ca 0x1cd421f86210c46 0x1a741d483230272) (w 0x248411381d30d7a 0x188e01485690c9a 0xe4c078836d0165 0x42447b8027003e))) (q (q (w 0x214c466812f0202 0x1cb412a872f01a2 0xe9c35e8221043a 0x18ee3a288ff076e) (w 0x156c31d86390c45 0x1ce43a387430052 0x3f445444998932 0x188e1e483988ab7)) (q (w 0x156231cc8e10875 0x123c2b3463b84a2 0x3fc2ad4567891a 0x18fe28b875e8ab7) (w 0x1c9e20b841304e5 0x1d5c007800d1151 0x204e20885628e53 0x1ca241dc3ff114d)))))) (q (q (q (q (q (w 0xd2447347298012 0x40409648538ff6 0xa9c01582949107 0x225e1b3895a912b) (w 0x1d8246ac6011235 0x201424948dd8ac2 0x101c46e480584fa 0x41c45448dd87ee)) (q (w 0x9a41f248e18212 0x1d5c39443e187c2 0x1ca6197844a87cb 0x48a010c0210111) (w 0x154a04cc1210132 0x9c1cc45378a6e 0x141607b85048aa7 0x23c63ae831b0d3d))) (q (q (w 0x143a47fc22107c9 0x8c0a4490583ca 0x16e40dc492f813a 0x254606d88789273) (w 0x4b40c28109107a 0x5220c2c76b025e 0x13b448f495b813a 0x36c06a8870931f)) (q (w 0x2676274891e9323 0x265a4d2c1e50415 0x4bc095886100ee 0x20f448f898f01ba) (w 0xc241cd4997933a 0x264409583098146 0x20f448f807310c2 0x26b60c181b49353)))) (q (q (q (w 0x223c2b584e50f7a 0x5942b5820f0b86 0x1da409780b50e6e 0x26fe4a0823a9363) (w 0x4b406d88d31361 0x265c3a889a9025e 0x247c4c7899d127e 0x26b43e549a9907a)) (q (w 0x83c2e1888f09ca 0x36c06a8891030a 0x247c176883d0ad6 0x26a4213873902ca) (w 0x60c3e54185931e 0x4ac18488609123 0x247c0c28309825e 0x2d41844185907a))) (q (q (w 0x1d4c41e891f030a 0x109c4ce893f132e 0x22443b541859352 0x20f60c0857e8613) (w 0x8da430c9550471 0x12b2448c1b91282 0x35435d491f8c8a 0x5cc0f9493f8d8a)) (q (w 0x59c0af892c82e7 0x25dc31484429283 0x18a60f285108887 0xa1612e852b0509) (w 0x1f52295c5b90369 0x116c496495589d2 0x18c0dd498f84c6 0xe540138972932f))))) (q (q (q (q (w 0x940f949738736 0xe742ea417382e6 0x22462b588908bab 0x267606c80d310b1) (w 0x26a6002800b01c1 0x8da4d8c1650f91 0x77612a81dd0496 0x112422684131125)) (q (w 0x270e030812e9383 0x12aa263c4c70895 0x22024e7c18308a2 0xc40c245498a92) (w 0x274e0f882408063 0x11244ebc1690895 0xa9c14a49db830a 0x278e03985e893bb))) (q (q (w 0x24b24f2c0ff0259 0x143a02ac05500ae 0x9f417c405788a2 0x27b618d84fe93d7) (w 0x4aa4d8c9b10ea5 0x103421e49f18202 0x27d618b82f693e7 0x1e743f3827d05f5)) (q (w 0x20462bc881093ef 0x224b3c9670b45 0x2443d49f9839a 0x21c24fdc76f001a) (w 0x21ea4fec00d0012 0x1d409749ff84aa 0x22a2501c0cd1403 0x9543a849ff93fe)))) (q (q (q (w 0x9644d74a058ed2 0x281e31782f6935f 0x229a504c56b07e6 0xffc3a84a0b874e) (w 0x283e00789fa941b 0x95c47f81cd0e59 0x8fa508c21d04aa 0x4b40df80710292)) (q (w 0x9020dfc8cd1406 0x284e08481470292 0x1c1446681bf1406 0x7c411f41bf9422) (w 0x68c46689d2942b 0x1d8250cc61f142f 0x286e1fb84070ac6 0x286412c8a1711fd))) (q (q (w 0x8745088705037e 0x63c0a341bf8442 0x157c1ba852e8e0b 0x4ba50bc5631423) (w 0x1d40a84a19804a 0x28410b4a1d80e2 0x287e03a8146842f 0x5c22f6c5ed0a79)) (q (w 0x282a0b8c4cd1422 0x14ba505c5690692 0x211c0d2896b92d6 0x1204271814a908f) (w 0xd62510c4831423 0x288e1cc829304d2 0x115a512c1fd0481 0xc8c3ce496b92d6)))))))) (q (q (q (q (q (q (q (w 0xffc37c4a278632 0x41c43c4a2987fa 0x25ca515c76b0212 0x37409740df81be) (w 0x1b7409a86bc945b 0x1b0409a86e0945f 0x20ee2b4883a9463 0x1ada511c10f1445)) (q (w 0x2052519c6f7076e 0x3740534a358646 0x28d609c8a34814f 0x374053800703e5) (w 0x29e05380dd1432 0x27fe03a807113fd 0x27ee4fd825507c9 0x28660538223039a))) (q (q (w 0x28c27584ed12e9 0x28de06a80070262 0x28e63b583ff0dc1 0x3c1f282550edd) (w 0x13ac45789729477 0x286406a8a3700f2 0x28660e683e4915f 0x26bc32682570e91)) (q (w 0x286a457c0a7115e 0x241c1f984a9096a 0xc6c27f864f0c22 0x1d341608451090a) (w 0x13ac276875b0eb2 0x73c3ae869f09ce 0x156c36f8a0503a2 0x4bc09680db01e6)))) (q (q (q (w 0x22bc3af856b0ad2 0x95405382570e5a 0x28c2758974946f 0x217c03c80d50256) (w 0x95c3968a3700ea 0xbd242fc255014e 0xb0417b4a378582 0x112c1718122947b)) (q (w 0x3542c44a3f882e 0xcec15288410722 0x2906224859d089a 0x26bc27684e100fa) (w 0x290e053885f0e92 0x12dc3bc88870ac5 0x19d432a84f9096a 0x290c1ce83c50a7e))) (q (q (w 0x139c3b9876f0ad2 0x1ddc2758771090a 0x13b43b2831b115e 0x1d244d784e10eea) (w 0x1daa521c85f014e 0x1dc43ba8a43146a 0x1b042b584eb09c2 0x26bc4578777037e)) (q (w 0x22be053885f0e92 0x26bc45781cf0d41 0x217e053885f0e92 0x42457c10712d1) (w 0x25a603a806d00e2 0x185a521c0750261 0x374468467b8cf6 0x291e1118008948b))))) (q (q (q (q (w 0x287e0c788af143d 0x287c09780db028d 0x63e42f818f115e 0x36c084895b0481) (w 0x217c0c7812f025a 0x1ac468418f838e 0x37a50fc0dd00ce 0x234403b80270226)) (q (w 0x22bc23f41138212 0x1cdc12c875088ff 0x23dc12c88a89493 0x1ce412c87529497) (w 0x1ba420687c2949b 0x145c35a4a4f9452 0x15ac2b485ec94a3 0x29165228a4a8bdb))) (q (q (w 0x1976084865d0259 0x109223fc47f10bd 0x2852525c4490b3a 0x374096804f1246) (w 0x11fc52281090256 0x63e42f88af031e 0x1c8a23fc1fd047d 0x1c8e1d5856b0ad2)) (q (w 0x1cd24e4c56b1391 0xd24522c74f04b2 0x101c3884a539492 0xeac52989c907ee) (w 0x291435e86dd0e8a 0xd244e447119492 0x1b7c3af83ab11ba 0x291438882590d7e)))) (q (q (q (w 0x292408080f3016a 0x6fc10182231246 0x24bc11f4711831e 0x24bc1214a53825a) (w 0x68c30f492f825a 0x24bc04d81f10482 0x6fc388818f1352 0x90404d81f094ab)) (q (w 0x9641f281a314a6 0x6fc4d4871114aa 0x27450a4711831e 0x181437e4a53847e) (w 0x295622887588c0b 0x2041f880330071 0x17ec2f9859711c6 0x282417c82c30576))) (q (q (w 0x6a43ae8a1b0636 0x1d5437f856b03aa 0x237c15140818266 0xc54019848b05f2) (w 0x19ec1f940338ad6 0x239c1c142a38ad6 0xa8c16182bb0072 0x1d7c46e83ab0066)) (q (w 0x2040048a470406 0x6fc35f856b04fa 0x4c3aa86ff0eae 0x88c0d189d28067) (w 0x16a431e4081948e 0x14fc0ba849102d6 0x18542dc8807036e 0x13c41f882770c36)))))) (q (q (q (q (q (w 0x76446e817910a6 0x243c1018a250756 0xd2404082290ebe 0x29142b585690066) (w 0x1cb40df86bf031e 0x4c08380f30eae 0x1d4408086df11c2 0x184035874d0d3e)) (q (w 0x2384388812f129e 0x5d6388812a8067 0xd2441d40338066 0xeac0408744836f) (w 0x2fc39e83491392 0x63c52281bf0d7a 0x96408488f701e6 0x2060198a49020e))) (q (q (w 0x112449082030a59 0x1d1c52688890ac2 0x2041fb840707fe 0x9640808a490dba) (w 0x24ba019c1750066 0x4cc34f40818cba 0xb0c15d803882eb 0x27e40e08a248073)) (q (w 0xa8e0198a030d9a 0x644172c2e509ad 0x80c51285610abe 0xc56084812c8323) (w 0x91e08381c9048d 0x41c123895b0255 0x6fc01980710d76 0x41c09644918546)))) (q (q (q (w 0x6fc18a86ba8bf7 0x12442fd84910546 0x47c173805c8547 0x28944fc42e78236) (w 0x12440ab89d28923 0x3820e0c0330382 0xcc0e3812f031e 0x7060e082a301c6)) (q (w 0x91c0e042a38bf6 0x1092019c0330546 0x4aa123c26704d2 0x7040838033013a) (w 0x70652789008067 0x1582151c2470b0d 0x1122172c55f05ca 0x9ca248c3f7073a))) (q (q (w 0xcfa2fdc333066e 0x10fa19ec33d04ce 0x121427d433f862e 0x18f601a80f08c37) (w 0xb0441c85f905ed 0x1984289467b885e 0x20ee16083f28e23 0xd6442280070525)) (q (w 0x15c425b88308527 0xace159849c9063 0x6ea46ec1830955 0x125c13948e790d2) (w 0x1f442bb87f6892f 0x27542b248eb91d6 0x1144415856c91ef 0x95c07b85e69057))))) (q (q (q (q (w 0x1ddc1d586c08bcf 0x1d7c1d586be9203 0x24be1118a189243 0x1cb242fc85f0e9d) (w 0x24be12a8257125e 0xcea24ec2af0939 0x248442f49c989da 0x217e12a822b125e)) (q (w 0x24be35d83ab0bd5 0x11340e881cf1391 0xb24e4c39d0b3a 0xb603a80d902da) (w 0x5b613581cd001d 0x21624e9c1cd0019 0xb40b689d3125e 0xac4053821f0432))) (q (q (w 0x11344e4826b054a 0xb642f822b073a 0x5b61d383ab0d91 0x5b436a83a90f9d) (w 0x282605387b09393 0x28663d283b70d89 0x87c4e48a09014e 0xb642f822b005a)) (q (w 0xcea053c0d31315 0x1ec24c5c26904da 0x1fc24e4c9c91432 0xaa44d04a098582) (w 0xea436842a98722 0xdac1ac4a1b8f96 0x1cd406e88409493 0x9cc10f87450756)))) (q (q (q (w 0xe74323859d089a 0x19343a24a4d8e7a 0x293439c83b70c9b 0x8ac42f802d0d7a) (w 0xb60df82570ad2 0x217e13382ab10cd 0x291c006800f0bfd 0x23ca526c2230fb2)) (q (w 0x295e1c2838704fa 0x193c4e8c3f713a1 0x296618b8819139a 0x1d3252dc1d507c9) (w 0xf9252ec75d062e 0xefc4494a5f83a6 0x17ec0ec4a618896 0x22a2532c0a514c7))) (q (q (w 0x114a533c0c9019a 0xe2c44b44538352 0x29a60518588912f 0x23fa4cec0dd1339) (w 0x5b450c48ff843a 0x28660678a6682db 0x1a424bbc57112ed 0x15bc4884691801e)) (q (w 0x25c62b889709223 0x181a37ec42d0df9 0x28ec4fd4a67819a 0x18ae217862a93f7) (w 0x124a4f4c2ad13d1 0x9ac1ee4493885e 0x12660c2849887bb 0x15f24c7c143131d))))))) (q (q (q (q (q (q (w 0x15e419f457d8aee 0x5c60a98170867f 0x2712298c2710a61 0x97c14449c5800e) (w 0xa6e217829a8513 0x23da0c8c1530321 0x8c06f48f782aa 0x20b62ba882c81bf)) (q (w 0x20322d7c0050b5d 0x15e44e6480d8ade 0x108e2bc8422939b 0x14822b3c45d0acd) (w 0x4f44a0452188be 0x110e2b884429283 0x296251dc5751235 0x10b43fd4a598856))) (q (q (w 0x27d621589f48ff7 0x192219fc42b067d 0x10ac4e646498aea 0xc4e2178312939b) (w 0x2012429c42d10a5 0x15e452c48058862 0xc6403182f894b3 0x16ea214c42904fa)) (q (w 0x2f40fc81eb0086 0x14341f883ef011a 0x11441a486fd0a26 0x1dbc50740438ad6) (w 0x476011811c817b 0x14f42af85170ec1 0x95401685690406 0x88c3af41eb896a)))) (q (q (q (w 0x27ec27e866d03d6 0x1cb4270875d039a 0x15a412a822b04ae 0x71c39641eb8c9e) (w 0xb9a0fcc25504ae 0x2ae00580ab01fa 0x1d3a0fcc1f90945 0x156c3a880db0dfa)) (q (w 0x2d40968255005a 0x26a408542e7825e 0x4bc096818f0b77 0x1cb411589ff05ce) (w 0x18040fc825504ae 0x25220f5c1bf03d6 0x114423a41f980c2 0x244e002891285cf))) (q (q (w 0x1d340e781d111e1 0x95412b872d09da 0xc6435a41eb83d6 0xc6437242558f42) (w 0xd2c22648f18d32 0x11de13e84769293 0x1d12402c2c11009 0x187a4ffc21f0a7e)) (q (w 0x9f43f54a0f8432 0x3f43204a6b8f42 0x26f403a85e094db 0x23541c34a6f825e) (w 0x15ac2b4827d090a 0x1fac24287f691ab 0x29ce03889e494e3 0x4ac097804d0289))))) (q (q (q (q (w 0x29de036812e94eb 0x9b41b4833b088d 0x157c3a34a7984d2 0x123429e85150a42) (w 0x95c39886fb091e 0x13f425a8625100e 0x15ac21d86270caa 0x8ac3268569005a)) (q (w 0x74c507452184ae 0x7aa326c3230d3a 0x29ee12b86fb941e 0x2640df83790161) (w 0x1cdc1ff86dd0246 0x6a424c83f70aca 0x148453d8153034e 0x95c0f584330c9a))) (q (q (w 0x22d4324409989e2 0x24ca1bcc9770ca2 0x1cdc29e822d0692 0x1d1401685170c26) (w 0x81c2c383f70e6a 0x87c0df818f0b3e 0x8b612b856903d6 0x8b43a3852f0abd)) (q (w 0x7ac0a981a9043e 0x15a404c87390c8e 0x7ac12b8a0f04ae 0x8b60ea86fa8133) (w 0x26612b80990e86 0x7ac016856913fd 0x27b42d6452184ae 0x19d434e87430caa)))) (q (q (q (w 0x283c29081d303aa 0x95c04c81eb0ad2 0x8b612b822c8133 0x1d0425b8a170e8d) (w 0x13ec4f6873309ca 0x1a7429086750caa 0x1d140e981a9090a 0x15a410c821f141e)) (q (w 0x1d0c04c873f03d6 0x4204cc257045a 0x8b609784a301b2 0x8b44b481c3014d) (w 0x70c0538708845b 0x1c22053c07500f2 0x13b409784a301b2 0x7ac116831b014e))) (q (q (w 0x29e04c81cf0132 0x274c3cb831b0d55 0x73c0f584ed0432 0x1e4a053c099014e) (w 0x24420e1c6a90636 0x3c2ef422d84a2 0x95e0e689f9001a 0x29c01685691211)) (q (w 0x1f5410c8256805b 0x3400785ea814f 0x87c290c7df0012 0x4c22d6c1cd0432) (w 0x34c0e381c5042e 0x2642d681ea838b 0x108e25b8422842f 0xb424284eb014d)))))) (q (q (q (w 0xb604c821703d6 0x12ba10bc5170f65 0x86400646138582 0x1f740e280d90bc2) (w 0x138401681cd03d6 0x13840e28a6f0132 0xb6016809903d6 0x17a04cc3b70bd9)) (q (w 0x1b6c12141c585d2 0x14320f5c15311da 0x25ac01746478692 0x10342f6402f89a6) (w 0x105c4bf45ed876e 0x1f7c28b87e28c9b 0x17ac28b88768d3b 0x1a74004800d001e))) (q (w 0x1bee0f686908dbb 0x1d3a399c5170fe9 0x11444d347379242 0x2426242853a91db) (w 0x24862f2851f0b05 0xb262b585690591 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(10,67963555842068352477073370509482319890),(16,7674741834561635860620),(20,95663820357678),(22,516155),(23,1139547061341290669),(24,95),(25,12550848575),(28,2028466291749516073564784185065478),(29,16616688732438838669006218255830958086),(33,2268352339660362682511913623595129562200166366323748913177),(35,129660024460957366941220875),(42,16616688715103144019930474951534026758),(43,1666395640982986802),(64,12550619287),(75,111838108835818465202454612),(76,36574286124867378768773145),(82,1085492869623087313),(83,126456119550054),(85,815246101091344528),(94,102266662387770),(101,118211795427475),(111,7933045820878834753671),(115,1135044010866049236),(116,10335953035),(118,139102986576077),(122,127008090284167),(135,14564352146),(137,64986662710813839540240527),(142,118211594018951),(157,80273610948643),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,1917155),(166,14905419600110310195234),(167,95117554827398),(168,99515601338502),(172,194620672491619),(180,9187505493132019638479),(181,10847144912192706764806),(182,1008923974476701785),(184,139104865837229),(185,69520097640890996886749327),(186,6715263390865646919705),(187,63145348290971402350453408706802966557),(190,2170465435547780508135207559380998),(194,1835103),(196,2028384577127457100133599765872650),(199,1761343),(200,1139542659670909103),(202,837765199746654346),(203,1053937981860438154),(219,240187873930778810921380978714),(223,1253439),(224,138553498763357),(225,8265069165717538734161),(226,1067447680156934282),(229,118210788769938),(238,11585118260682304167978),(241,968356393055805575),(245,8633918500243850543278),(247,102266796662930),(248,100067639189650),(249,837770147146154130),(252,10334953487),(259,8301953677456122576942),(267,1135024761962668118),(269,247615513981987629636415406086),(274,1812127759),(278,14020088512499308519453),(281,316950433268988321034756644893),(282,1228827),(291,138553297805468),(297,3039579),(298,9298086833846011830353),(299,1035953270701809766),(301,27808651550403493022089241),(306,14794739153262386675778),(316,1950092727471759382),(317,76473745668182069678473425),(322,247614002861602096447494873094),(323,38689205319407381120532512),(324,262473514573395310948597170186),(326,136128068501605072126751663333406916403206),(329,69521204589671502350762184),(333,38689426666823268199686206),(336,203967997657150),(337,138553566240924),(340,8597218685024632193230),(341,1026944424662892697),(345,136355549880537),(347,7969930299079226622057),(351,1139547610225058000),(356,106389641527147771350720529),(370,1139544862251368620),(371,1612347497450889254),(388,8634085135073625366571),(393,38689574245281106435366974),(394,12550520971),(403,1026937277300465809),(410,16980541613),(414,1080987069898670224),(415,12987016787981905813536),(421,1121521666642092236),(424,12470404365078758055954),(425,1693419988130209817),(444,4612231016111888105552),(448,10403078286),(464,112443752373287389384835154),(477,139104597401773),(480,1121521666105204940),(481,13892796561),(485,1121521666105114777),(490,125359158403281),(494,1135044011470029001),(495,1117015867454570701),(496,1117015867454570648),(498,100067639132214),(519,2515266406971510306941989988876316),(528,138553499295900),(529,309519165923789314619617837073),(532,100949106403997718168330257),(545,309519165923789313520106602528),(551,1139536065151566024),(553,15906717905),(554,1884387),(555,138555110105268),(565,1008927826257715356),(571,13208337187767973437478),(574,136128068501605072126751663321861440331782),(575,102816485294234),(584,15100256345),(585,12618036867212637823055),(586,37783212016548399215534140),(587,9187528014429429596364),(588,1135039062526509102),(589,131957033582792),(590,136355549880529),(592,567652471836961082712777659827956138860626),(593,1204366),(605,14429692051),(609,2271899778577775247328590166507564),(610,2515288693821595292415957181939756),(611,8412728726838685819080),(613,139103993299149),(616,139104395952333),(619,1080994218401956012),(620,1135039063399170220),(640,4612122917624927993888),(641,16980476085),(642,94905289007702009469853725),(656,136351522848888),(658,13724936103172250435636),(661,1950092726666346534),(662,136355885293748),(663,136355885252788),(664,9335174029561080512725),(666,15975159623998677270554),(667,940873120095347690419899826265),(672,9335110972568891982024),(676,1139547610225057999),(677,1950092727203184662),(681,972895727079514247),(685,819741454247182390),(691,2535600816102142132265419658395682),(694,233105055793214),(701,14351864145614343323654),(702,106389936675052951844421657),(703,14942159955973048975366),(704,14315123789751604543522),(705,15089887040847405711394),(706,62871522002217068389302406),(707,15101296841),(708,14832787602),(709,1761415),(710,3547451),(711,8301971695704533483658),(712,2271889873848535090615370251567138),(713,3350797),(715,3547409),(716,3186967),(718,15101264077),(719,1117016417008984216),(720,102814606041212),(721,237503102304318),(722,3187043),(723,229255959691314),(724,3186983),(725,4722888954308798857278),(726,12282355832),(727,7674746338161263214731),(730,166584602312766),(732,3547439),(733,529894558580072327507948527762),(734,14362984543),(736,75264635363109006095352008),(739,3547447),(740,119311374639250),(741,3505147116622218215446),(744,12802319643320634392602),(745,1589839396059414591),(746,118207567044679),(747,80273610948709),(748,3318099),(749,2028448957264014187361744988487686),(750,14942313105852063088706),(751,1035908187906162790),(752,1080944184179867760),(753,702641815480746012),(754,15052993570294320398402),(755,316941063208429071974319644701),(756,13624262795),(757,1116972981198831736),(758,309521584107469920158550827033),(759,262467771954377678683050688518),(760,3023183),(763,3481935),(764,3514703),(765,1026944424327389329),(766,3187027),(767,1053922586415644778),(768,3383639),(770,2596388618048186549767877198872598),(771,10067517575),(772,3514711),(775,13355924648406880313355),(776,3383643),(777,13355924648408021327914),(780,3514715),(781,13577380165530571079783),(782,1630361895557636173),(783,98967724851246),(785,1013428126947156118),(788,1666395639304904759),(789,100949254004974105169363023),(791,2842959),(794,3383655),(795,3449191),(796,2596388618048186536252679733690382),(797,114852675792881974466011165),(798,7969898747490334834833),(799,1116992771535577142),(800,12282183827),(801,963856087936098331),(802,2973999),(803,1666395640378908759),(804,14020088512500718198876),(805,221207),(806,8412728729038313152669),(810,3481969),(811,3481963),(812,1040449725315375251),(814,1532043),(815,1135020363916157006),(816,3449203),(817,118761685926041),(821,94905288935628472513347613),(824,38689094494810157191938074),(825,1026942225639637192),(828,104575551798932480008347677),(829,38689574240771459292577806),(830,102266595106962),(832,209465555796030),(833,38690238436163497690366014),(834,15200693644017212915800),(835,14429569159),(836,38689205319407381657550910),(837,3383667),(838,1080994218402029740),(839,230906032537662),(840,125356406628524),(841,136355549806721),(842,15101198429),(845,316946806048821131826755272721),(846,138555109974133),(861,684627416971264024),(877,1053937981860438171),(878,1135043457620213877),(893,1026923531660058796),(894,1540281106246066198),(896,6899902018972895789110),(898,842269349062525062),(899,14228807831),(900,927821796849270862),(902,84672462856331),(903,118211594494102),(904,231453774987314),(906,123157382692910),(908,86321730314382),(909,123709823754385),(911,38690238422652149052342334),(913,37783396384898398495891481),(915,1026944424931295389),(916,123709823770769),(917,138550546104444),(921,1135039055613829232),(923,9150548930945954291766),(925,9335174022963675242713),(1020,12322934001327489499206),(1021,1540281106246066246),(1022,4722911482202540408894),(1023,2941231),(1024,9150621011627119288416),(1025,9150666047626010296409),(1026,32342566113846465032478734),(1027,3449209),(1028,16617195862012337906097615151594356742),(1029,1697927435847008336),(1030,563016480183746622),(1031,2028466291749552967052931537059858),(1032,13577312604388730871887),(1033,139104060448981),(1034,299615645461932319830211559449),(1035,13872496542763753201752),(1036,227057741840446),(1037,316949223900419811094057762838),(1038,173181672079422),(1039,38689205319407381657403424),(1040,1261583),(1041,38689205319405182097276960),(1042,3383611),(1043,8855473062466563088465),(1044,3481959),(1045,38689574294822350798438438),(1046,36574286196931022201487422),(1047,38689094629935189986885658),(1048,37783101309060161110409278),(1049,4722875446808451612734),(1050,11142297325370740170794),(1051,1080949679992873053),(1052,235304079048766),(1053,104576031423286146071388186),(1054,1002751381274109157571668623366),(1055,11142315339769518088206),(1056,118211527385238),(1057,4612231016111888195672),(1058,118761685942470),(1059,1139547057247592619),(1060,139100771680409),(1061,123709018415257),(1062,132506252411087),(1063,14429667481),(1064,14429659278),(1065,3394610785512998879258),(1066,84672663699510),(1067,13892968602),(1068,963850593868234838),(1069,1013428123927216264),(1070,2028466290842674116885172300431366),(1071,1085492869622997145),(1072,18740564079058215294517274),(1073,3514721),(1074,15369183352),(1075,132506252411081),(1076,2744623),(1077,3449143),(1078,2892123),(1079,3416379),(1080,80273610948698),(1081,102816552485034),(1082,1121520016703504534),(1083,1134987379708313724),(1084,1008886590141939808),(1085,837749804301860922),(1086,837755852756664378),(1087,13356005721448725102666),(1088,1139536065151566031),(1089,12550643854),(1090,1139536065151492249),(1091,1139536065151606984),(1092,16980345005),(1093,14362075215),(1094,11437373172956054994969),(1095,3481903),(1096,28714202090876157005479950),(1097,1026944424327389391),(1098,1035947225669755031),(1099,14564352151),(1100,125903880405126),(1101,7822338331537795268742),(1102,3383607),(1103,1544768760739938326),(1104,16980418780),(1105,3449175),(1106,1163291),(1107,316941969902793790644325449754),(1108,819735405792378934),(1109,38689094494809606832078874),(1110,4722789855322632929294),(1111,14429937811),(1112,1544768760202969102),(1113,2810191),(1114,3416445),(1115,13892796555),(1116,13893066891),(1117,8301854572422441320502),(1118,1400653572127113230),(1119,138550545711150),(1120,117659825176662),(1121,14315123807345938333762),(1122,102815881175164),(1123,16980476133),(1124,2072805),(1125,10336018579),(1126,12550611091),(1127,13892763793),(1128,824241204979908742),(1129,102814740168794),(1130,299615645461891783585207672854),(1131,131953543463056),(1132,18136064257745605194104854),(1133,11584834534455804092442),(1134,13355929156955920621615),(1135,3383631),(1136,842273196279382070),(1137,3416411),(1138,2842967),(1139,1508739963184005134),(1140,9335137992517120303182),(1141,138555109933185),(1142,13208413754460539248710),(1143,1117015865105063990),(1144,7600761199081552486428),(1145,126450683011155),(1146,13208413754460270542886),(1147,9335151509361906786461),(1148,121508115734677),(1149,1053965465020031072),(1150,1117019166458519654),(1151,11543978038),(1152,9150422813659485626426),(1153,138554573168849),(1154,1666395640378646583),(1155,3383659),(1156,13872528070710125273191),(1157,871548476862227118711013711904),(1158,221199),(1159,136351657074840),(1160,1711436585998450748),(1161,102265051635847),(1162,1035927975893524519),(1163,1026944424528707788),(1164,1670869550306312214),(1165,1855553423341846616),(1166,203426093613138),(1167,1364650067902414890),(1168,20771560723676335863078944001633878050),(1169,12550840474),(1170,228707009282110),(1171,1364624775645118502),(1172,15101263953),(1173,4722789855323169898518),(1174,2028404384168011861222355525255174),(1175,74959009283906837427200087),(1176,3416435),(1178,4280086030094592000022),(1179,10335936647),(1180,1950092726666346510),(1181,1666400589724663858),(1182,13651153631024446398519),(1183,5608490317826732245016),(1184,2089335797133173826439968242941962),(1185,1396149973305188374),(1186,9150422825756194070571),(1187,190773858123838),(1188,1121521666642018508),(1189,13208332681418425950255),(1190,3121467),(1191,13892763783),(1192,8265109701964690702432),(1193,16980344949),(1194,15369625702),(1195,1666385743700254775),(1196,1400971),(1197,98416425255046),(1198,3039535),(1199,13355929156954310008879),(1200,3416427),(1201,2974007),(1202,16980344941),(1203,38689094494810157191938090),(1205,136355885449396),(1206,11179190813518159298607),(1207,118761685926023),(1208,14020088508102268911676),(1209,8486470663288824971407),(1210,8486470663288824971398),(1211,1657393389933256784),(1212,123709555384531),(1213,1103507267595632840),(1214,128656552321179),(1215,1026944424662982860),(1216,123708816728209),(1217,129758144315562),(1218,1026942225236984008),(1219,118761685434515),(1220,12013715603),(1221,1080981022584717456),(1222,13872528070710125060121),(1223,29922832695026112912244742),(1224,118207634554970),(1225,12322848430735546228806),(1226,8486326530506415587462),(1227,11142189238979146334225),(1228,1035928531287302278),(1229,15101296721),(1230,100615448510550),(1231,15975159621249294188566),(1232,8486475169637500305608),(1233,616567892894588977933727752392),(1234,1396149973305188390),(1235,13208413754460270772294),(1236,963870386017198219),(1237,114852675792873177769017395),(1238,11142315339769518088230),(1239,102266258841655),(1240,8486511180284925698087),(1241,15101239504),(1242,12550815901),(1243,1040450275608019079),(1244,100949475365906288218857546),(1245,1040450275608510671),(1246,1228939),(1247,11179006164834193850394),(1248,1026944424595808413),(1249,1228815),(1250,127006076756103),(1251,4722911482203211546686),(1252,1117015867252736089),(1253,118761685434451),(1254,4169401060405654708286),(1255,13355929156956256165935),(1256,13577943119332282966096),(1258,1139536064882999453),(1259,9187505493132221030607),(1260,118761684885575),(1261,1121521666306465887),(1262,1035947225669755014),(1263,1085492869623152852),(1264,1053945129088696491),(1265,13893197963),(1266,10537255051),(1267,1085492869623152855),(1268,14430118089),(1269,100949106390486919353589774),(1270,13577380161131920351249),(1271,9298280534815652061385),(1272,12550643862),(1273,871548477895258300936769241117),(1274,12322934001327489499150),(1275,6774919088359350094984720541106190),(1277,837769598330044479),(1278,1026919682630893658),(1280,11745280135),(1281,11745304711),(1282,102266795933759),(1283,12802463769505168965646),(1284,9298212923638247186507),(1285,299610809352798466244706828314),(1286,819708464736944157),(1287,100616992292910),(1288,127558852591782),(1289,102814740267142),(1290,6899902037667010003090),(1291,139104865845428),(1292,84122774093878),(1293,8634085116382599127127),(1294,99517547561103),(1295,968374534997680271),(1296,127006881923177),(1297,69521167678165653793161350),(1298,12550840490),(1299,1080977166776803345),(1300,1134992874514653275),(1301,1008891537675518010),(1302,14429905038),(1303,6420169582762187407393),(1304,6862891440531216744481),(1305,9150287705671201398812),(1306,36574175471427285135073297),(1307,100949253964441708053258310),(1308,8264979100320718872634),(1309,1855549574514278488),(1310,100949253964441708053258254),(1311,123708816728212),(1312,8855450584058429030544),(1313,96217603424391),(1314,963870387493060671),(1315,136904499888263),(1316,16443400338),(1317,1135030815652741276),(1318,136904902541418),(1319,138548934877277),(1320,1134986279055695888),(1321,6899902037667010003095),(1322,1035927977034801206),(1323,103371643502711450154688534),(1324,9334561461387146158142),(1325,132503366434870),(1326,8855364996965891448886),(1327,100067638911030),(1328,8412728728488557338831),(1329,72543961905601840455991468),(1330,8412728724089973620908),(1331,10268844167),(1332,14832787611),(1333,9298194954321929101383),(1334,12282208403),(1336,9298276032309361516649),(1337,11745337483),(1338,91819288445062),(1339,11745280145),(1340,72543851184605551442641040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521674,get4 s2521674 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521674 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ca499c2b91305 0x19ce1ca839b054e 0x21ca4b4c3ab0df9 0x1a3429749d3944a) (w 0x285a346c2e5142e 0x2442346c68d0352 0x206a340c56f0d02 0x1b0240dc3ab017e)) (q (w 0x11324fcc02d0066 0x36c49f49ff878e 0x36435d493f86fa 0x3c35d4a6f81a6) (w 0x1b3400486cd001a 0x3400485fe94f7 0x51a53ec7d9001e 0x1c2253fc00f0012))) (q (q (w 0x1e5c007800d0012 0x1e640b2874c9503 0xa4016872e9507 0x60c48f883e950b) (w 0x25740da491f805a 0x20143b3495d8a1e 0x20163b987710ed2 0x1ed2543c4510f75)) (q (w 0x1d22544c7930582 0x82a545c02d04b2 0x23760b288dd12c6 0x134c4b1c4e10c3d) (w 0x114446e4a8d8446 0x2f246ec1e504b2 0x13742ef88dd0482 0x2453e8147151a)))) (q (q (q (w 0xf940068691001e 0x119c25a84c909a6 0x26b246ec21f0446 0x79410585c3111e) (w 0x29324d6c25902ca 0x90405e89ad09b6 0xf940a481470bbe 0x22546c223043e)) (q (w 0x23741118a8d118e 0x2a34463800c951b 0x3a546c22311ba 0x88c46e8a8d118e) (w 0x231e111896309ba 0x231a46ec98512dd 0x60c3ad48c783aa 0x2d41ca49638e92))) (q (q (w 0x26162bb828692df 0x178c43c83ff10e1 0x3c0048878951b 0x4dc0084a8f801a) (w 0x3c0048a918bc6 0x4d434b4a93801a 0x12c02e4a95826e 0x208a02ec123023e)) (q (w 0xb44d24a978aee 0x1d6c51e874c934b 0x2a660068010947b 0x177a547c7c7151d) (w 0x1f54006800f0012 0x6e443482f69537 0x14ae29585a290d3 0x2a763af81650fd1))))) (q (q (q (q (w 0x15b254fc0950a25 0x19c2550c02d0ae2 0xd243144671805a 0x14ec23789a48c53) (w 0x20642d1866d0b8e 0x21401b446f805a 0x11942a240858562 0xb043f242b188d2)) (q (w 0x11a617c82f704fa 0x1d6c551c1650fc9 0x1d92552c1bb107e 0xf8a553c02d0066) (w 0xa2c2c7437186e2 0x1c7a145c89300ee 0xfca2c7c5710636 0x7943a745d18ba2))) (q (q (w 0x2aae20485dc9553 0x404040c0810255 0x242e1d9890a955b 0x5aa555c40b1555) (w 0x5ae0da81b9002e 0x216229bc5370875 0x3f446541038206 0x16042d4816a955f)) (q (w 0x16a610b890482d7 0x154627e8551087d 0x1312482c06d0259 0xffc4c244c585b2) (w 0x2ace32b84aa9563 0x3a255ac3fd087d 0x2acc5504ab781fe 0x14d42d14ab9896e)))) (q (q (q (w 0x2aee1fe87a28a6b 0x17ea55ec32f0899 0x113455fc4490826 0x15602a807e9583) (w 0xfca38cc0c90e31 0x25da252c559094a 0x734460499b9336 0x218c2a84ac38442)) (q (w 0x2a8441c83230caa 0x15c401681850f4a 0x1ec44e48a968aa3 0x16f254bc7a5030a) (w 0x19545504ac589da 0x15c41918ab4958f 0x2b260188670956b 0x1e941918223152d))) (q (q (w 0x9cc14585bc952f 0x3844d484131256 0x167c097805d016a 0x2ac1118201143a) (w 0x2b2e460874f0f52 0x7942b886430ce1 0x2b2c56286e704a2 0x1a940168221152e)) (q (w 0x15c40e688c1039e 0x1d3c0f281d10f5e 0x192c4954a978ece 0x2b2c3d24ac58ce2) (w 0x1b1409981390dce 0x15c40f282210d4a 0x73c0e687af1182 0x1d9c3a7802d03a2)))))) (q (q (q (q (q (w 0xc941554a97952e 0x2b2e0d3811a864b 0x2062566c2ab0891 0x8bc4954acf805a) (w 0xffc33c4ad1805a 0xd861b0852495a7 0x14963a781e50ecd 0xf464ef83d10891)) (q (w 0x2b560c289c90ff9 0x236a56bc0fb1155 0xf4c2fd48db805a 0x1eba56cc4490896) (w 0x7943384adb89c2 0x2ac655887a295bb 0x159402e82e90245 0x2ac202ec2030402))) (q (q (w 0x1ec402e86e7026e 0x1a943d28323030a 0x18b405a827880bb 0x287409c857d025e) (w 0xb456180ab0d8a 0x9e61fb86a50646 0x1b9c09b802d1309 0x1a94191818507ee)) (q (w 0x17413c87a50f5e 0x734460802d0f4a 0x1ec40e887af039e 0x157c27384d680bb) (w 0x174110859f0406 0x1d9c0e881cd1182 0x17654b87b30e9e 0x230213cc5751211)))) (q (q (q (w 0x1740e682e98446 0x15f626e87ae80bb 0x23431981810005 0x236c0ac823702c6) (w 0x16a40f289a51286 0x18b6016870b0efa 0x82a0d9c9270365 0x57401d492782ba)) (q (w 0x26160bd818102c6 0x6d44958163018d 0x8dc12785810b32 0x16e4492886f03ba) (w 0x1a02063c02d0b46 0x25406382311576 0x171c493870b0f4e 0x1e942b981850b46))) (q (q (w 0x56204ac02d03ca 0x92c2c085a508de 0x22ac46d818302f6 0x14444938353012a) (w 0x24c42e3866d0b52 0x24942d1881910de 0x1e9c3d8821703ca 0x1cd43a7802d0e16)) (q (w 0x15cc0c2876700ba 0xba204ac7b30f4a 0x25c42be40c783aa 0x60c4b341dd8f56) (w 0x7e410842e9805a 0x57449641f98376 0x155c28f81f902c6 0x168c44788b50b8e))))) (q (q (q (q (w 0x31c3d78aa1124a 0x3e440e823702f6 0x1df43d183fd01f6 0x15cc016870b0f4e) (w 0x6143d280f303ca 0x1e942b981850ce2 0x4e42a841f983ca 0x230436281d30d4a)) (q (w 0x31c3d78223044e 0x1d9c3d2809503f2 0x1ecc02e87350e9e 0x4b403081ba812b) (w 0xd4e016886083f3 0x8bc09680610365 0x6ce01680f30462 0x3f42de894f10b1))) (q (q (w 0x8be095812f009a 0x21ac2b6820f016a 0x2522237c5b3111e 0x276c20984171126) (w 0x1eba2bec5bd0aa3 0xd2c186833112ee 0x7741fb84490896 0x173c41286550cfe)) (q (w 0x105c1a541dd8f52 0x7e22ccc44b089a 0xb433881f981e6 0x8422e7c03102ca) (w 0x21bc43588db0c96 0x173c338c5b10b66 0x1d3c0f2802d02ca 0xb40fc8352903b)))) (q (q (q (w 0x171c31641f983ca 0x24942d1886f1262 0x15bc0f2802d05d2 0x3e43d143538f66) (w 0x18c40ac89348c5b 0x22440c0862d0afe 0x4b40958061016a 0x794385877d01e6)) (q (w 0x24441f487a28c5b 0x2094330867f0a22 0x79431688db0b9a 0x11241ce853c87d3) (w 0x201c33f891107ee 0x60c11b85cd104a 0x18b62b781e5005a 0x794016867103f1))) (q (q (w 0x58c1f4835283f3 0x1d3c40e862d03f2 0x1ec410b87b30ade 0x121442687ae83f3) (w 0x14f429d85bd073a 0x22742e3866d0b46 0xd4e0168165134a 0x104c24780a50f5d)) (q (w 0x18cc224844d0b06 0x14ec0c18159073a 0x19b411e85a90a7a 0x16fc44e886f1262) (w 0x1ea43d389a50366 0x93c0f2802d0e16 0x94437383530496 0x6ce3d9856f042e))))))) (q (q (q (q (q (q (w 0x60c495864b1155 0xb415085a902b2 0xa863d9856f03ca 0x60c41f890d0b95) (w 0x24d42e18159111e 0xa8411780b5041a 0x6cc0ae85830c66 0x93c12586e706a6)) (q (w 0x15bc10b81f904a2 0xb438587a70f62 0x6ce3a781e50f66 0x7e60f2802d0ce1) (w 0x173c2b880c70f5d 0x7943d9816503f2 0x1d9c39a81b30e9e 0x2b120fcc05d012a))) (q (q (w 0x128c085422f805a 0x138c3d642a1825a 0xfa60fc87ab06a7 0xfa40c181dd046d) (w 0x1d3c0f287b3005a 0x1cd404a81b303f2 0x1e3a0eec76700ba 0x6ec2d180630aa2)) (q (w 0x1ea44d2846f0b8e 0x153427e41f9805a 0x2064330864f0a1e 0x5642be85710d1e) (w 0xfa63d48599061a 0x16941f480310e3d 0x7e40b2815d0b02 0xc340e985710d4a)))) (q (q (q (w 0x31c2cc88c10f5e 0x93c12586e70446 0x7940d981dd04a2 0x1ea43d387b3012a) (w 0x1d3c3b3802d0e16 0x144a04ac05d0e6a 0x19a40ac850f06c2 0x6ce2c085830b4a)) (q (w 0xd442bf818115ad 0x143c28985190122 0x176401689251262 0x594016820a83bb) (w 0x168c2e381f983ca 0x146c2874351805a 0xd86318814d02b2 0xd842bf808d1255))) (q (q (w 0x6040bd89a502c6 0x236c1748237124e 0x21bc49885c703ca 0x1df41a889250b46) (w 0x1d9c016870b0f4e 0x61402e87350e9e 0x2363d287b10aee 0x236c10882250375)) (q (w 0x21bc2dc85c703ca 0xb40b289250b46 0x231c3d785790e9e 0x794174835286a3) (w 0x1d3c3b383510f56 0x15e402e8735030a 0x25404688c70f5e 0x171c4d2408d8f4a))))) (q (q (q (q (w 0x15dc1a9c5a306a3 0xd4a1f4c02d0f62 0xfa446387af0af2 0x1d3c3b3802d02ca) (w 0x61404a805d0e6a 0xfa43d243538f4a 0xfa63b3874f030a 0x16e4112c2250371)) (q (w 0xb40f288ab0b46 0x7944558ad10aee 0x160a237c577005a 0x56428886330a36) (w 0x24c41b081dd0122 0x24ac0eec02d124a 0x6040bd83610afe 0x5740f2846f0306))) (q (q (w 0x249449883e902c6 0x1e9c3be87b10aee 0x1d3c3b3802d0e16 0x1e940c2805d0e6a) (w 0x82a1f4c353011a 0x15e401685a30b8e 0x2b44016822488df 0x168c2dc874f1156)) (q (w 0x250a112c02d1552 0x56431980030122 0x6cc0fd850f0a22 0x8940c1818102f6) (w 0x2aa4237816302ba 0x24942d189310b8e 0xb438587a70efa 0x6142a3874f0ece)))) (q (q (q (w 0x1cd41a98533011a 0x231c3d7857900ba 0x2363d2809507d2 0xd820c2c3390895) (w 0x7543d741b38afe 0x60c26d87ac844b 0xd4e016886f047a 0x171c1f4c0310b45)) (q (w 0x11be3a7802d0416 0x6040bd81dd0365 0x18407988ab107e 0x16e405a812f0256) (w 0x24942d1892b1262 0x1df4442878f1116 0xb438587a90f4e 0x5740b181650f62))) (q (q (w 0x1d3c018822e8367 0x22ac05b883c83bb 0x534018802d1256 0x10643738643049a) (w 0x23040fa82030ac2 0x6cc36281dd121e 0x1df4237816302ba 0x1cd43a7870b0f4e)) (q (w 0x77626e87aa8367 0x16c441f80630f1d 0x136c1a987ad09be 0x80c2b084190c86) (w 0x7540eb88c10d4a 0xb40d985750f5e 0x1d9c29287b10e6a 0x6ce046809500ba)))))) (q (q (q (q (q (w 0x1584117c5430891 0xb445e89a4849b 0x59450887aa86a7 0x1e3c031835302b6) (w 0xca415782a50d4a 0x934460888703a6 0x1d3c3d482bf0446 0x17439a87670366)) (q (w 0x5aa02ec08d012a 0x60c11b408d8306 0x5ae2288ab8812b 0xc2a0d9c4510a25) (w 0x121441942378572 0xd4e160895e849b 0x26042cc834b157d 0xccc1a5844888df))) (q (q (w 0xcdc443434b8896 0x104c05285988947 0x60c4df883e8a4b 0x154619b884a8a9b) (w 0x15f610c81d31181 0x14043a8458380ba 0x1fdc1fe87c08b47 0x97413083888b4b)) (q (w 0x16f619187f48b53 0x1ac22dfc27d1295 0x172e51386a3062e 0xb2620685d30591) (w 0x1f322e7c3a70f81 0x3453f45d98ae2 0x18ce45186fc8c5b 0x190e4ea84d104e5)))) (q (q (q (w 0x20aa334c1651159 0x208a338c16504fa 0x54c0f846a3862e 0x1ad41fe86a6903b) (w 0x59447389ea904b 0x20f616086ae9067 0xa1c47182d107e5 0x40a425c3fb124a)) (q (w 0x3c54c4103820a 0x25143f741058012 0x16d62da81bc90c3 0xfc2445c56709fd) (w 0x11da10dc3f30436 0xddc078447782ca 0x9f423c489186de 0x3340358126913b))) (q (q (w 0x2400785e2824f 0x3fc38648ad801a 0x2400785e08e1b 0xd2428948bd801a) (w 0x5742c848db83ca 0x1fc41fe87bc8b23 0x3e407d857e91cf 0x3ee1a285da81f3)) (q (w 0xb9a488c1a30c59 0x2324348492782ca 0x1fb446387ee925b 0xe9c3fe49358fe2) (w 0x25260a982e4928b 0x1fdc37b85050f81 0x1fd2282c7770fde 0x1fb24afc5790ae6))))) (q (q (q (q (w 0x2a124b3c7750306 0x208a4dfc0331516 0x86429049db8646 0x3c4fe4a1d83a6) (w 0x22f63ee88bc93fb 0x289e36183b70f3d 0x1dda4fec7b913f9 0xedc34b4a7f876e)) (q (w 0x10fc51383190d66 0x18b41204a8b887a 0x2a6646486fb152f 0x1a62082c6ab0209) (w 0x2a5654a86b70272 0x2aa653d81351159 0x2ac636b83b70fed 0x1bd253fca7f0d81))) (q (q (w 0x22f255cc7f5081a 0x200a55dc1d303ae 0x10f421f8a27062e 0x110c3f748038866) (w 0x18c35344438fe6 0x4d43724a278f22 0x20342904ac38d86 0xff436b4ac58e56)) (q (w 0x2b4641281390d8e 0x10cc4e485cb0d12 0x1b4c09a86f48d13 0x2b0e56189cd15af) (w 0x2aa453d81350ddd 0x1e4451382f69553 0x6dc3c84adf87e6 0x1f0a0dbc78f0dca)))) (q (q (q (w 0x2c22e9c7c10ba6 0x2b8608d812106ee 0x2b8e0e981d50b95 0x209447384230f7d) (w 0x20942de854707fa 0xf9a211c441087a 0x20343fa45bd84da 0x2b9640687a091cf)) (q (w 0x2b9e3bc81830fe1 0x1fbc430816b0fe5 0x5ae3bb87f70fd2 0x5be0f9816f11a1) (w 0x1e7a0f5c1ed03d5 0x1a8c54041ed95ca 0x239c3f941f3917a 0x1ac4528881695cb))) (q (q (w 0x2b9240bc6b3104e 0xe62413c1ed062e 0x244ca4ae9851e 0x206448d4aeb8d22) (w 0xcd619a82e49237 0xe541cd82a707cd 0x2bb6242891a87cf 0x1dc43ba8a350d41)) (q (w 0x28e43b44a358eee 0x2bc60d481d895df 0x1a0a445c88b09f9 0x1bbc4564af3896e) (w 0x205c1918ab8915b 0x2064336881f1046 0x95420688f09573 0x28ca12ac81f1046)))))))) (q (q (q (q (q (q (q (w 0x9545458ab1081a 0x95640c8621152a 0x23c636983a90f5d 0x1a6634c83230de9) (w 0x208a50dca1b0f59 0x22da344c5cb0d12 0xea43b34a8b81fe 0x276c3fa4ab18d82)) (q (w 0x25640ca49db8d6a 0x1ad434d87f4832b 0x208c20686988d37 0x29c434d440d903e) (w 0x10344ed46998fea 0x17a603385e88d37 0x28b24acc0d90c0d 0x2b0c40f49db943e))) (q (q (w 0x28d651a86c0945b 0x2a5421989c91571 0x1ec32c88d09573 0x1c4cc4ac3809a) (w 0x2bde026810a95eb 0x121457cc02d1235 0x17ac43d85e115f7 0xb44064afd8bbe)) (q (w 0x2bfe2f5887b10ee 0x1ddc37085170bd9 0x17b601686c10ef2 0x3740958ac3025d) (w 0x2c0e0248ae09603 0x2bfc07f8b05825a 0x17b434d4aff94da 0x272426e8aff152a)))) (q (q (q (w 0x10cc0d689c51602 0x2c1e10f821d0432 0x1b7401683b70ff9 0x75453d80bd0a42) (w 0x2c2610f821d0432 0x37457a8173025d 0x3644a7868882e7 0x28d40168ab915fe)) (q (w 0x2c1c0b989c91612 0x87410c8433035a 0x28c42f64689843e 0x75c34445ed805a) (w 0x2bfc4ed89c89463 0x2b1251ac95914da 0x17b44e48ab983a6 0x10cc10c8689146a))) (q (q (w 0x18e2583c21d043e 0x9d41ce81ed104e 0x28c32c839b072a 0x4bc03081c102e6) (w 0x2c1c06e89db0256 0x1a245188a350bda 0x6b410c821d043e 0x181443841ed8866)) (q (w 0x34e06980b5133a 0x29ec29086dd0131 0x17b616d897c8133 0x2120d5c1ab0389) (w 0x34449f4085803e 0x18160678a6e838b 0x8ea11cc02d0471 0xb411e423b805a))))) (q (q (q (q (w 0x18e6016866a847b 0x95a335c02d107d 0x10c44f542578faa 0x209e2178a368d13) (w 0x2aa41fc42715a5 0x10ac48540ab82a6 0x186e2ba861a8857 0x1532213c4271569)) (q (w 0x9ac4f7454d805a 0xbe0a9802e9217 0x62249fc36714f1 0x117c2614189827e) (w 0x174601685d08987 0x2612262c45f0989 0x964334497d8282 0x22ae01688aa8cd3))) (q (q (w 0x11a24c2c02d1549 0x50401d442d885a 0x11a601685348077 0x5da218c4310ce1) (w 0x9a41454177805a 0x14d62bb85368517 0x10a29bc56f1115 0x15ac4df4043805a)) (q (w 0x19c6135885e8ad7 0x10aa42fc02d1285 0x10bc41d442b8aee 0x25601680949077) (w 0x1c7a156c2ad1215 0x964218471f8ae2 0xa2e002828a8863 0x86a419c2591065)))) (q (q (q (w 0x2aa44f9421b885e 0x51c11f442f915a 0x2b8401182130092 0x404536812d0256) (w 0x14f433b8863085e 0x1cac29086dd1392 0x87c102821911fe 0x10be0f681d50866)) (q (w 0x22bc0958113025d 0x7b421780dd0227 0x1acc1918442885f 0x19de19188168887) (w 0x25dc27f84850fc9 0x1fb2221c4430cee 0x1c943d787e70086 0x189c32a84428087))) (q (q (w 0x110e34c8625100e 0x1a6c22180430da5 0x184430084331392 0x1fc2021c6210d16) (w 0x1fb43f786f30592 0x13a40db883b0d5e 0x184445382610086 0x70421186210ba6)) (q (w 0x272434d820501e6 0x1ccc4c640438866 0x6de36987f30f5e 0x33c4e4865d01a5) (w 0x704096812b0046 0x272406942c98866 0x4b40958067019e 0x1a0a067c9590866)))))) (q (q (q (q (q (w 0x21dc25b85171416 0x17ac2ff85e110b2 0x3cc084810711a6 0x178a069c959019e) (w 0x19040338605026a 0x108e4ac812d0256 0x216443b8a0b0819 0x42407988d30bd6)) (q (w 0x17ac42c83a7020e 0x207a206c1070212 0x17ac42c83a71416 0x3cc084810711a6) (w 0xb22067c959019e 0x762021ca950086 0x4045368ae1034e 0x10c221c21d0432))) (q (q (w 0x87410f842f035a 0x4d435d404383da 0x108c08481070bc6 0x256421981c101a6) (w 0x174e0418ae081a7 0x34c0808a6d025a 0x86421781ed0086 0x9ca021c21d043e)) (q (w 0x12d426784f9056e 0xae40aa818d1306 0x7c0138adf0132 0x172c19e8255036e) (w 0x1954403837b025e 0x3644a788df0c22 0x189c312835b015e 0x3cc083840d0c42)))) (q (q (q (w 0x70421082c9087a 0x10bc0d68443152a 0x10cc10e89c907c2 0x10c10f821908ae) (w 0x41c0a7404383da 0x33c2118aa90212 0x87c10c84330382 0x10c4ac81ed043a)) (q (w 0x26d4109812a8087 0x10e0f680430202 0x10c06e811303d9 0x65c49682408087) (w 0x2660f58a170352 0x2a5a057c1a50c59 0x8640b880cf8d22 0x232432e821f0132))) (q (q (w 0x1a3204cc043035a 0xb405e40d391ae 0x4e4360411383e6 0x145417241a58d42) (w 0x2f4290802d128a 0x864069858303a6 0x34e04c8043035a 0x2bf2089c4e50225)) (q (w 0x256455b8a8109d2 0x2aa453681d914b2 0x2f44e4802d0226 0x5c410c821d117a) (w 0x10c21981ad01a6 0x273c2ef40d38132 0x3c0068009096a 0xfdc26e88a10aba))))) (q (q (q (q (w 0x249440f851512c2 0x230453e802d128a 0x272410c80bd0a42 0x26406984db043a) (w 0x273a089c4330086 0x157c0eb86ad096a 0x14544b0813909ba 0xb44a289250226)) (q (w 0x14844608a7d14f6 0x86410e81d5017a 0x26402180d309b6 0x23245754099843e) (w 0x136c0f584dd005e 0x6a450f81d881a7 0x44e10c8a17115e 0x8741f38271001d))) (q (q (w 0x5bc56180a303a6 0x8640898173138a 0x374095812f009a 0x34c26e81728227) (w 0x26410f80dd0226 0x10e0d684330086 0x1f2a04cc4b70f95 0x27b425b879309ca)) (q (w 0x14e433a86550c36 0x34e3e788010f92 0x22d403f81150c91 0x125432d86510b2e) (w 0x70c2c7806309fa 0x12dc28b86a90f26 0x34c27187cb09d2 0x1f4428b86a90dd6)))) (q (q (q (w 0x24c4250407f8f9e 0x11b428640d391c6 0x185440386610a72 0x44e1a483f110a6) (w 0x114425581af08e9 0x193c31a89071032 0x1fa08ac4b70c36 0x110c35486eb0266)) (q (w 0x1b2402187cd035a 0x1fe10e80431392 0x1f3c3e8851715a9 0x10c03f876b005a) (w 0x19c43c407f843a 0x5be4ac812d0c82 0x29b40d7cab710f1 0x1ed41a482330dd6))) (q (q (w 0x5be4ac816f1456 0x1fc0ea8219151d 0x1e943e8851702de 0x45203fc0430f9e) (w 0x210c2f5416f890a 0x17fc2f085df125e 0x9042778213129e 0x2bd40ec81a30cba)) (q (w 0x197416541eb835a 0x2bc40f584e51306 0x1fc2cf81d90346 0xc3440541eb835a) (w 0x9cc1d589b30a7e 0x1fdc36b87f514e2 0x110c15181eb0fc6 0x7ae03f859f035a))))))) (q (q (q (q (q (q (w 0x9cc272833b1365 0x4543d684430546 0x1ec43d587af090a 0x167c0f587b30f52) (w 0xf8a0f5c1ad00fe 0xcea0f6c44d1366 0x110c15181ed09d2 0x6b410e859f03d6)) (q (w 0x5bc2ff41eb80fe 0xcec0f641f38bbe 0x5bc3d642138b3e 0x5be3d987ab0f5e) (w 0x1b443de83ab0225 0x44e28b83790fca 0xb432989770ee5 0xe74406853d100e))) (q (q (w 0x145c08983f70892 0x259c12884688227 0x3cc08987750dea 0x6b40b58303025a) (w 0x7b4186859f0676 0x20143b242338546 0x1841ce880d005a 0xc34097894f089a)) (q (w 0x3660f9811301b2 0x1dd40db8acf0cd9 0x3cc07f80d88227 0x1cc27740d994da) (w 0x4b4095802303e6 0x5bc1198a6d01b2 0x5ac03f821d0226 0x2be206cc1eb035a)))) (q (q (q (w 0x1b5c3bc8a710756 0x44c0b580d90f66 0x3660d6821d03d6 0xa8c0f684e50675) (w 0xb2a089c21d0b3e 0x3fc0b7c98309ca 0x2bc40d381a315c2 0x3640898a6d03b2)) (q (w 0x6b403f821d0b3e 0x24043b340d98432 0x120410a8a748227 0xe7422682a5055e) (w 0x84c1518a6d15fe 0x271410e814b09d2 0xb44a341b78432 0x36427181b6842b))) (q (q (w 0x7ca06cc07f03d6 0x210c3ea800d001e 0x14844608a7d0756 0x74c55d872b14f6) (w 0x5bc0838146836f 0x6dc26c865d0102 0xfdc4cd416f83a6 0x19d453e80d30caa)) (q (w 0x26341a484e30cde 0x14844fe88c102de 0x1cac53d88bd0dba 0x74c4ac859f0432) (w 0x19e203fc07f01b2 0x195429b40d3842a 0xb41d587fc82df 0x29ec36e85211182))))) (q (q (q (q (w 0x8640e981b7817a 0x1fe06c821d00fe 0x4041f884071159 0x25a405a812b01e6) (w 0xd2433686010c22 0x14844fe88c1131a 0x8643958a7b0dba 0x6da06cc21d03aa)) (q (w 0x36410e821903aa 0x13403d407f80fe 0x246c4068a7081b3 0x7ce155844c83d7) (w 0x112410ac3d313bd 0x1fe10f807e8467 0x36609780d90255 0xfdc09780870895))) (q (q (w 0xd244b48679016a 0x2bc37d8240856f 0x232450b868d099a 0x123c242808c815f) (w 0x246c3e5851b111e 0x6640b88ad50ada 0x1dac54789c9005a 0x1f3c38987c50f9a)) (q (w 0x158420c88ac811b 0x182430c8515056e 0xeac01688390ffa 0x230453d80bd13fa) (w 0x158215bc52103b2 0xcd2164c4490a5a 0x5c419ec4110a5e 0x23416481ad056e)))) (q (q (q (w 0x86405782050086 0x2f2046c21d00fe 0x22b41a48a9901a6 0xb241fb841913fa) (w 0x8640ea8043151e 0x86404681d51182 0x186a03fc21f00fe 0xc6c344408d896e)) (q (w 0xade2d4877c81a7 0xde637880f70f75 0x1daa0f5c1eb11cd 0x1b3a1bdc767074e) (w 0x29f21f0c7ab0756 0x22fc27388bd1086 0x16b40e680a71392 0x1264275821d0432))) (q (q (w 0x8640db43e380fe 0xa8c10341b7839a 0xf8c2cf807f040f 0x23041d5884287cf) (w 0x29f445f8a7b117a 0x139c10c85ad014e 0x1fc1f380a7839a 0xf9c275820687cf)) (q (w 0x8741f1807f0b3e 0x187c0e98442840f 0x13ac05343e38432 0x1fc103821d07c6) (w 0x29c0db8a84814f 0x283a053c21d00fe 0x29c0ea81b789c2 0x200408a40a780fe)))))) (q (q (q (q (q (w 0x1f243e787d10f96 0x237422441158f9a 0x554151814f0b3a 0x7ac0ec8109073a) (w 0x3740c789db0256 0x10c08a80a715ea 0x1e7c03b814e822b 0x4bc095858f0212)) (q (w 0x1acc57a80dd031e 0x1fcc3f78521143a 0x29c10c81150fee 0x194c403853a822b) (w 0x121425b851709f6 0x1d143a3873f0e82 0x287c44142078e86 0x81c08a844315ea))) (q (q (w 0x741424115814e 0x24fc1ac401d88ea 0x145c40089c6840f 0xf8e3e687cf0fa2) (w 0x22bc50f820712e5 0x3740c783e3025e 0x139402183e3814e 0x10cc1f14043822a)) (q (w 0x45427280430932 0x40412a83e28087 0x4bc09589db00f2 0x29c06e818f115e) (w 0x23445e40438086 0x2360e6825714fa 0x232021c21d0085 0x2f445f88bd158e)))) (q (q (q (w 0x29c0b981cd035a 0x5aa046c2190086 0x236021808d0b5a 0x155430e83651241) (w 0x5ca08ac2510c76 0x23402180a709ce 0x37c08789b68087 0x4ac09789db1586)) (q (w 0x10c27480dd115e 0xe7455c408d814e 0x2c0450f80a3072a 0x271406e812b025e) (w 0x10c046818f0432 0x10e02184eb014e 0x154a046c39d1395 0x42456288d1073a))) (q (q (w 0x4ac0978219031e 0x29c0ea80dd115e 0x29e05381730086 0x29a06fc4070459) (w 0x10c270804309ba 0x10c10c80ae8087 0xbc10c8a98814f 0x1a32017c043014e)) (q (w 0x5cc03f40a78432 0x2bea03fc02f150a 0x22f42908a9b0756 0x73453d88c1017a) (w 0x1fc0178219043a 0x14841d38a8e815f 0xdec3bb410f9182 0x5ce1ff87c082d7))))) (q (q (q (q (w 0x2a6c2908afb1179 0xbc10c81cd017a 0x21b441d422d80fe 0x95607b83ff067e) (w 0x14841db821d14f5 0x8b410c81cd0e2a 0xd62116c07f035a 0xe4422480d70822)) (q (w 0x246c13a839d0732 0x121453e8451134e 0x2f4016868f0c6e 0xdee07b883a81af) (w 0x73454d80d70a41 0x2bc273802f0432 0xbe116804300fe 0xbc10c81cd1179))) (q (q (w 0x138403f402f80fe 0x1064164402f805e 0x29e27180a680ff 0x158a021c043005e) (w 0x2be20c844b08a6 0xbe01784dd0085 0xc52021c3170d11 0x4042f140d780e2)) (q (w 0x1782116c109020e 0x25ba164c109020e 0x4242f54315873a 0x2adc2f543e3820e) (w 0x5040a1851287cf 0x6ce1a481b28283 0x184a206ca2312e9 0xd3407d442388a2)))) (q (q (q (w 0x78e00381e281f7 0xcea217c3c70561 0x3b44bf4443855a 0x11d605a885e88af) (w 0xf1c1e287df04e5 0x126606d8606892b 0x4aa250c0d114ed 0xeac36144cf94d2)) (q (w 0x13ee066894e89b3 0x17e04481a700bd 0x268a286c7270891 0xac41b483751376) (w 0x424074451b878e 0x155606d894e8aa7 0x20622aec2b10fbd 0x15bc3fa45978062))) (q (q (w 0x20ec3e145a98aea 0xe622d6c7f10f42 0x1fca1ccc0270046 0x1742300c56f0ae2) (w 0xb0401880f704a2 0x20ec11889708ba3 0x195c30c867f095a 0xb455088391032)) (q (w 0x8c601884b70ae2 0x16d2302c8670e4d 0x8c22dac03102ca 0x259c2e842318582) (w 0x181e11587ed0dea 0x19f2308cab70bfd 0xac42e0409d813a 0x186e2d487f68b83))))))))) (q (q (q (q (q (q (q (q (w 0x276a04cc0990f99 0x12dc1a9461f94da 0x1e4418b87be86a7 0x88c0e98a9a8c4b) (w 0x18d6160887e8c4f 0x11aa19bc3370899 0x15d43ce446b84ce 0x15d43f646418f3e)) (q (w 0x15d43df46518fde 0x15dc3cf46538f82 0x15dc290465b8f26 0x15dc3e5466f951e) (w 0x8ac542818310c2 0xf1444346758062 0x1806300861a8cef 0x186e35681650d3d))) (q (q (w 0x1e8233ec101109d 0x1f42345c7930ae6 0xdbc4d040998132 0x5943ae468d86d2) (w 0x17643e846998fce 0xdd42e045d992be 0x1bee018882e8d37 0xc41608a0707dd)) (q (w 0x268434682928e83 0x37c4a686388527 0xe0e018838281bf 0x10f2220c0310881) (w 0xc41f9443d8062 0xfc601883f087e7 0x10fa1f7c03107dd 0xc421d443f8062)))) (q (q (q (w 0xe1e01883868877 0xe121c4c0310711 0xc41fa43858062 0xbde01882f687eb) (w 0xbd217cc03105f1 0xc417d42f58062 0x1d16018881e85f7 0x20523a3c0311019)) (q (w 0xc449547678062 0x1ff601887fc8fc7 0x2492347c0310d1d 0xc441c48018062) (w 0x15b6018856c900b 0x22aa00ac0310029 0xc40bb48078062 0x202e018899282ef))) (q (q (w 0xa2406c031159d 0xc44fb40298062 0x205e0188822902b 0x19e22f3c0310bcd) (w 0xc441846798062 0x207e018882a9033 0xa1a2d5c0310b55 0xc441642878062)) (q (w 0x20ae0188a3c9047 0x1a0a416c03110d1 0xc454246838062 0x1a060188680905f) (w 0x12922c7c0310b1d 0xc417444a58062 0x1c7e018871e85d3 0x14aa29ac0310a69))))) (q (q (q (q (w 0xc4334452b8062 0x20c601888328cd3 0x11a2419c0311095 0xc440144698062) (w 0x20e60188adc9007 0x2bb20f5c03103d5 0xc457248438062 0x21a60188af29097)) (q (w 0x27ca436c03114ad 0xc448d488b8062 0x22ae0188a2c914f 0xba15bc031056d) (w 0xc4351402f8062 0xc6018824c8d47 0xfca126c6191009 0x18241c348bf91c6))) (q (q (w 0x15a444f838491a3 0x5944588386913f 0x1532458c569017e 0x10b43d6454d84a2) (w 0x1a243d1442d8582 0x15c439548dd8f76 0x78a46fc223117a 0xed42f241e38046)) (q (w 0x9d417c43af875e 0xb040c1882c876b 0xca428d889291cf 0x10fc16c84fc8a37) (w 0xb6618e86210c9e 0xc7618783fb087d 0xe9c40288630875 0x20c08d49078aee)))) (q (q (q (w 0x46608c80888107 0x3c622488f901e1 0xe4a47cc183100d 0x18bc17b43b5876a) (w 0x17c62f882f68c5f 0x17b618584e50bd9 0x1852485c3490df5 0xd241fa46338c66)) (q (w 0x248629485609237 0x19e2165c2db0595 0x1dd2492c62904a6 0x186441d492b83ca) (w 0x5940f2895c925b 0x22cc4b4492f8ad2 0x6840ce823a927f 0x250e20a844a833b))) (q (q (w 0x227a4a2c3f707dd 0xd243a0489f83ca 0x25362fd844a928f 0x11224acc4e70051) (w 0xd241c4495d8832 0x25ce19b844e92df 0x113a154c2a90a89 0xf42bd444f90ce)) (q (w 0x1dc43348748807b 0xd241f84985930a 0x264e07b8838931b 0x13fc4cdc5970c9d) (w 0x268e2b887a0933b 0xbda4dac6090711 0x169c400442d885a 0x86e1dc821a8b4f)))))) (q (q (q (q (q (w 0x1b121dcc5f70ad9 0xba4dfc1330442 0xd740b749c5843e 0x7b4139856d061a) (w 0x1ea43be870b0546 0x1ecc2cf87b10aea 0x2164035808882df 0x221c08381ab056a)) (q (w 0x1584121865d07aa 0x1ea40b7855f12e6 0x7d401981d70f5e 0x88c10181fd0442) (w 0x20a0b7c5830afa 0x8040b788830202 0x40449140838b06 0x20c3d281350dce))) (q (q (w 0x23042c182210d8a 0x2444439408383a6 0x1743d4822102df 0x220a2bec21d0357) (w 0x8922c1c101126e 0x1ec401788c10aea 0x174112c219043e 0x1b1409986e70b06)) (q (w 0x15f604186a50afa 0x40432eca530255 0x1b1448881330dce 0x1a943d482270446) (w 0x1e96112805d0106 0x233442c81091429 0x8a4488805d0afa 0x1e963d282250f52)))) (q (q (q (w 0x40c09580ab01c1 0x1e9411089bf0dce 0x1742be80830d4a 0x1c9c1194083844a) (w 0xff421e40ab8ce2 0x2ce1bb80b28207 0x15b2112c2750901 0x74c35243778cae)) (q (w 0x15f6274878f0b1e 0xcfa3d2c5970c41 0xc8c21f493787fa 0x2b642a88886937f) (w 0x211e42389d28aa3 0x13f401f82f10bdd 0x16e432a834f0372 0x18642b686fb07e6))) (q (q (w 0x1e8c009880507d2 0x41c1fb849f10b2 0x15844a480f30212 0x140c1018923096a) (w 0x15d44e981791222 0x13c43d4870b0f62 0xfe39a805d148a 0x23042f7c1a313a5)) (q (w 0xfe02e803f0446 0x15c439a8a450a55 0x17242cc03f0f66 0x24a429b494993a6) (w 0x5b41d8822903ea 0x1c2c2998747073a 0x19540d586c50efa 0x1ecc2b88a450ada))))) (q (q (q (q (w 0x15f43d6416d807e 0x1ec4111862d031a 0x5943d589d302da 0x1cd452287a90e9e) (w 0x216402e803f0f66 0xfc0bc8948807f 0x5b618b8440807f 0xfca0d5c4e7007d)) (q (w 0x2d453b43b187fe 0xc8c4e889be8afb 0x1b16019805c8cab 0x1c2e0e681911181) (w 0x1a943d9858f0f1d 0x13c40e7870b09da 0x1740d586c50f5a 0x14a4172403f807e))) (q (q (w 0xfc56d41ab82a6 0x18c33481dc8a53 0x1ebc3a781d70d4a 0x7762948735007e) (w 0x1e3a352c5970cd9 0xfc3d784df03ba 0x15bc06387b083bb 0x248c26486da818f)) (q (w 0x14a4264c503144a 0x17406387b303aa 0x23040ee803f0f5e 0xfe01f87af03aa) (w 0x17612186db0481 0x1d6c1a482c107e9 0x1d22063c7510e9a 0x17920eec02d0066)))) (q (q (q (w 0x18aa1cfc39f074a 0x1bf43a845298772 0xec607b83b08c57 0x1b1613e88d11009) (w 0x4aa36dc2510d01 0x1d4343470b9432 0x1a0e28b86828e6b 0x1d3e22585ed0259)) (q (w 0x13a4097844d112a 0x1df41c6874e8efb 0xe1a3a7c44d025e 0xfcc3d786151146) (w 0x221c30087bf078e 0x1df61ce83f70fba 0xe1c30188bf0ca5 0x1df41e283d70f5e))) (q (q (w 0x2d407982f305e2 0x1d3c097812d0f3a 0x112c22683f7073a 0xfca178c30d00c2) (w 0x214c177c2ef0c66 0xf5c3d786530c07 0x18ce1ce83f7078a 0x1efc1e386030f5d)) (q (w 0x3cc31988870c02 0x4bc096879d016a 0xfdc18687dd0e9e 0x1664300477d873a) (w 0x1eae22587dd0832 0x1f741e386770c01 0x17844cc82288f63 0x13a4145807311ae))))))) (q (q (q (q (q (q (w 0xa2e3ee806f09da 0x1efc3d9c27d10a5 0x29c3f348538f3a 0x18cc05f875d10a6) (w 0xe741fb828b0f3a 0xafc3be87b10f5e 0x112c44383d90da6 0x29e186844d0fba)) (q (w 0x3cc07b80810ee9 0x1efc3d586f5014e 0x15343f640a7861a 0x153627684e50e86) (w 0x3dc2a686030f39 0x4ac05a80810eea 0x1bd41ce83f705e2 0x1fd43d887af0f7e))) (q (q (w 0x1134053844b0f56 0x22c43ae4603861a 0x1f9c4ca874304fa 0x1ebc1ce84e309ce) (w 0xf6c369844b0f62 0x2052319c79d089a 0x1d0c30b84eb0bee 0x1fb430382c11076)) (q (w 0x1eac1fb879d0c66 0x11343d887af0f7e 0x244c050854d0896 0x1eac37a87750216) (w 0xbea2a6c04d01e6 0x1d742fb80bf05de 0xb0441d821f0c2e 0xbbe3ce82f10fda)))) (q (q (q (w 0xbbc27187b30fcd 0x153416480770f3a 0xbc430180f3024a 0x1ebc3df839d07ee) (w 0x112c3fa877d0f62 0x29c30083db0da6 0x29e3e6830d089a 0x912177c377095d)) (q (w 0x267c1f441938326 0xdde0f2880685e3 0x97c13184a90f11 0x17c62f884fc8a9b) (w 0x40412289231221 0x181e2088a628c07 0x18ce1e983d90a81 0x1ab23a1c3170ecd))) (q (q (w 0x1f943f587e70b1e 0x1e640d9878e8ecf 0x1f223bec7910f36 0x9f44b747ab91f6) (w 0x15e02b87bc8f63 0x6223d9c8f10f99 0xd2402b41898972 0x21b43c840578a22)) (q (w 0x201e30485118dfa 0x1f3240ac7b30df9 0x1ce2429c5cb0386 0xd7c1444859945e) (w 0x19d42bb876a8513 0x231c345467590c2 0xc6c17c465b8cb6 0xa6414e84f88d17))))) (q (q (q (q (w 0x2256102803289f3 0xe0603c838110ad 0x22c610284ed154d 0x96445880330e5d) (w 0x2712397c02d040a 0x1cbe39781dd0ad2 0x14821c6c38d13b9 0x74c458c8bd0aea)) (q (w 0x268c3ce48bf8432 0x221c145874e91a3 0x22144408889088a 0x1a4c10c87dd117a) (w 0x14b419a428b8c02 0xa2c2ba87df1102 0x180434984e50432 0xa2e10f89c50c82))) (q (q (w 0x14b6290856f0e55 0xba320c4df0515 0x15dc35948f191d6 0x86433748fb8d52) (w 0x19be01788c703aa 0xa2c0ea82191501 0x15bc3cf428b8c82 0x248e10c852c8c83)) (q (w 0x1fb43f381b30f7d 0x25260a988729253 0x10f240ec81d032d 0xefc24a496f874e) (w 0x222e2b9888a892b 0x20d24cac4190895 0x15e44df483584b2 0x40e2b981029333)))) (q (q (q (w 0x17420b6c57902d9 0x15e416c45d1880e 0x235646a872e85b3 0x239a346c2690d19) (w 0x54c26448e7805a 0x21a62b888688993 0x3ea018c5750061 0x16a40f540fb84c2)) (q (w 0xac1c68abc83d7 0x1bc185812f09d2 0xac1c645a9865e 0x237e46f8600871b) (w 0x16d2421c5751085 0x15bc34145b584b2 0x1a8e2bc86a28d07 0x211a22bc44508ad))) (q (q (w 0x14cc0f5484782a6 0x26110800883d7 0xa24cfc0cd1485 0x88448849a389da) (w 0x271607b86ea937f 0xbc349866f11e1 0x1acc2ba86b08cdf 0x1f042b787c291e3)) (q (w 0x10b621688dc938f 0x22fa46ec66b0f79 0x86408248bf83ae 0x22fc14581b700c6) (w 0x73445849cb83aa 0x23c403182190052 0xa2c2b488bf1396 0x15bc3bc48bf805e)))))) (q (q (q (q (q (w 0x18bc1f948f18eee 0x754491802e87e7 0x238c34a883a8c5f 0x239c335830d0b62) (w 0x136c07b8a7d0d2b 0x23240674923817a 0x27f44568923019f 0x22fc337862f0432)) (q (w 0x18be14581d5036e 0x6dc45f86950515 0x754337821913fa 0x8c581807a8cdf) (w 0x874536812d0256 0x136c53e866f01e6 0x75c14582ed017a 0x18bc10c81b7035a))) (q (q (w 0x14b401741b783aa 0x75410c81b7019e 0x6dc458802e836f 0x285c300802e843b) (w 0x87410c81b70352 0xcf4444402f8432 0x1bdc2ba86f4836f 0x1dd42ba87768433)) (q (w 0x87e10f802e843b 0x34a145c9970d51 0x15c479433d8772 0x1f0a02bc5a71262) (w 0x1e94401452d9412 0xbdc4fa81c28c5f 0x1e441fe87a08387 0x1a5613e83828cdf)))) (q (q (q (w 0xcbc2d484c71579 0x87c01f432f8546 0x1d6405f86ce898f 0x1a6a3d2c695070a) (w 0xc6c418469b86de 0x22fe18b87749007 0x7fe11f81ff0235 0x260448b897f157d)) (q (w 0x37e0f280de9247 0x26061e3884d0525 0x1592418c0631061 0x24cc1f9422f845e) (w 0x10643dd83f706f2 0x8bc3dd88e70fca 0x1cfc4a480630ee2 0x87c0e681a90346))) (q (q (w 0xafc18685490f32 0x141c24d43798faa 0x55424b43f3855e 0x125e44484150822) (w 0xfce24b83f30899 0x1b943a683491249 0x20aa24bc7910eca 0x1a7c18d806309c6)) (q (w 0x18542fb86610c52 0x20bc1a486790c2e 0x138c46e449b8456 0x2fc10685c3111e) (w 0x1d4451386c703ca 0x96c3694507805a 0x141c07b849b0eba 0x18a224dc22b105e))))) (q (q (q (q (w 0x1b7c05f81e51232 0x141e01686b70dd2 0x1d7434f806301a5 0x17dc33086290eb2) (w 0xd2433c86170c2a 0x289c40186a68c2b 0x18543df87bb0ea2 0x152424b849b05da)) (q (w 0x20bc2a285150a0e 0xfdc0aa82270456 0x87c1f988890832 0xfce0e681d3118e) (w 0x1d041bc84e30ee5 0x125c18680631062 0x14540aa8549089a 0x1a8441787490692))) (q (q (w 0x157c1fb81d3039a 0x222420c81a90bde 0x25243b44379843e 0x68c1f9821f06f2) (w 0xa942264379898e 0x5541bc8845110e 0x20ea1bcc8890822 0xb0417b424d849a)) (q (w 0x125e13e88ec87e7 0x126e20c86ef110d 0x87c0a983790451 0x1f0413e89a68a0f) (w 0x254c31445ef8f76 0x5642d546159262 0x1cfe10f82288c2f 0x1ef23a0c09f06b5)))) (q (q (q (w 0x17be3d185ef150e 0x1132401c9290f5d 0xca159c2b3093a 0x74239449d843e) (w 0x223e1018560803b 0xd2437e88e50cf1 0xb4416b84a891bb 0x1dcc228877085a3)) (q (w 0x12a652a875a85af 0x20d2472c3a7102d 0x1c9c22548e78306 0x129c31b85be91db) (w 0xee417d85b50d1e 0xa042ed44a784fa 0xd3c1a386130082 0x20ec17d82d10532))) (q (q (w 0xb041f9831308a2 0x18642b686570bee 0x1844284041900a 0x87c11386be8503) (w 0x2b244be84688533 0xd1e28b862885a3 0x205a1a7c3fd120d 0x1e9a2edc3190272)) (q (w 0x118422d87b70c8e 0x15e02b880088b7 0x24d2314c6090709 0x1a0a323c5770ae6) (w 0x165c310843b09ea 0x1ede3a386f68f4f 0x198404b871f02b1 0x165c33689090d1e)))))))) (q (q (q (q (q (q (q (w 0x2aac46186310bfa 0x1edc1d383b3086a 0x1bb451484090816 0x145c2a385750dc6) (w 0xd82204c6eb0dee 0x2424247856703ee 0x130428b85750a76 0x1a0c33084bf0bba)) (q (w 0x1b64376868f0d02 0x145c43485750dc6 0xecc2cb866d03ef 0x1bac37b8575075a) (w 0x1e9c34243618812 0x1bac20483610b2e 0xd8637b85170aea 0x1a9428b85750a79))) (q (q (w 0x102e37b84098aea 0x10d62ba848d0a75 0x10d40fb835d1495 0x102c1ce85970cda) (w 0x1bdc28b85470aea 0xe743a341f786c2 0xd841fb84490817 0x28420fbc6f703ee)) (q (w 0xc942244361851e 0xd2444f43258896 0x12fe03183f2886b 0x36c0e281390021) (w 0x147430b44c181aa 0xb042bf885d0c62 0x26bc0ee451d8586 0x1a1610f856a8c2f)))) (q (q (q (w 0x27ea352c7230d81 0x1a1411186d9839a 0x1a943a44685843e 0xb43bb818f007e) (w 0x1a16342821f037e 0x1f3a352c21f0066 0x1c7e3a986c91036 0x9363e5824d0f25)) (q (w 0x8fa29bc99b0a6d 0x88c4884723937e 0x806100811a8f4f 0x6e40dd897d0fc5) (w 0x17923dbc3e90b72 0x1d1440b83f90622 0x2014431831d075e 0x9f41d38386863b))) (q (q (w 0xfae1f582f4875f 0x269c443896509f1 0x193c41486d7003a 0x165c2b685170a32) (w 0x1b2c2ba84851046 0xb3c1e2839d06fa 0x1b54366872f12fe 0x114426f86d3078e)) (q (w 0x13a436886c30d9e 0x13e636184e50d86 0x145c41186a50d8d 0x1b5436685410dae) (w 0x1b3c1df83c5073a 0x136c3694519878e 0x146627185191037 0x1af412c821f0d7d))))) (q (q (q (q (w 0xb04363489f89d6 0x1a5c18d80630be2 0x221c2b1871b096a 0x1b4436684090dae) (w 0x1b5436985750d7a 0xf141ce84eb09ba 0x13e4366897f078e 0x1b02204c89f0a32)) (q (w 0x112a27cc02d093a 0x145c36b888708ae 0xf141ce84f91046 0xf1c36a86d30d9a) (w 0x1342204c4090d9e 0x1d1c36b44d1910e 0xb436a86cd09a2 0x25fc1e2839d0d82))) (q (q (w 0x14663668409078e 0x13464bf83c509a1 0x1ff2204c6cd0812 0x15bc28c839d093a) (w 0xf1c36a84090dae 0x1b5420486d70a2e 0x243c02e4409878e 0x1af40b2820b03b6)) (q (w 0x13e41f485c709c2 0x1b542b7821f0d7e 0x1ada105c6d70d9e 0x136c10545198c0a) (w 0x155c12885188417 0x112420486cd07ee 0x15bc20485970cfe 0x1b0401686d50dae)))) (q (q (q (w 0x1b5436b85170416 0x146620484488417 0x102428c83dd0525 0x82e204884d0416) (w 0x209a1eec4090899 0x137410543b98772 0x155e33383a08417 0x1024366844f0415)) (q (w 0x17c622886348417 0x1b4427180310d9d 0x1b5c369851710d2 0x11241fb84f90416) (w 0x102436a844d061a 0x8a40c886068c0b 0x112422686050a0e 0x87c10584090d9a))) (q (q (w 0x181e51280ce8c0b 0x1b34333c7a70a0e 0x29ea35ec6050812 0x146c221822303a6) (w 0x1024366844d0b3a 0x112435e86050416 0x27a419d46058812 0x9444c946bd85be)) (q (w 0x1adc36386d70ae2 0x1af419b8923110e 0x1afc20486cd0a32 0x1b4c30286c1043e) (w 0x102422685198416 0xf7428d8448913f 0x82c20486cd113e 0x1b1c06f86b68417)))))) (q (q (q (q (q (w 0xca444087270dae 0x1b0410f86bf0d9a 0x112410586d50c0a 0x27a4149420b8812) (w 0x1134105851887bb 0xfac21d420b8812 0x2adc25d86ba87d7 0x231c36944098932)) (q (w 0x14662bb85790daa 0x10dc1d685670a69 0x145c3a3853b0872 0x165c33f866d0c42) (w 0x146436b44398ae6 0x7943f145198ae6 0x1b0410f89f90d7e 0x4b40978109016a))) (q (q (w 0x1b2428c86bb00ce 0xe741da45358932 0xc5c40288ab0bf2 0x28c36181d70da6) (w 0x4bc095806100de 0x1adc1ff853501aa 0x1b2428c821f13f2 0x188432a43b58d8e)) (q (w 0x64406745198c9e 0x62c4a4419183a2 0x1d4a0c5c21f0322 0x25220c8c75d0af2) (w 0x54c464821f1222 0x23243d382408a6b 0x232410f816e8acf 0x1e4a0b7c56703fa)))) (q (q (q (w 0x1f243a986a91062 0x8a22b3c8530e72 0x62c302c21f11ae 0x1324114465582de) (w 0x5bc0c5821f0caa 0x289425882e48993 0x75c11482030a06 0x5bc29a821f0992)) (q (w 0x1f34242871e82df 0x1a4c3e789b10f92 0x1b4c05f875c8963 0x1b1c1d587c08993) (w 0x19561c383890692 0x5be29a884902dd 0x231c4b385790611 0x191a184c82f0cea))) (q (q (w 0x2fc01f45358af2 0x3dc128898111b2 0xf4429286f30546 0x137436887e502ca) (w 0x24d40f282270f7a 0x87c3ad8533118e 0x1fb429a87cb0fb2 0x1346268844e8c8f)) (q (w 0x134401f80bf0869 0x1f2c3ec844f073a 0x1ef410f875b0a6a 0x113c4438214886b) (w 0x2b9c21a86d10ce2 0x1dcc32388610ade 0x14d43e587d9035a 0x75452642158fda))))) (q (q (q (q (w 0x5bc3f8856f0fde 0x21ca10ac7ed042a 0x111411744358356 0x29340e9850715e2) (w 0x19443ec82bf035a 0x8542b887f109e2 0x194411385350f96 0x2b9a10ac21509e2)) (q (w 0x6b4184876b0ae6 0xfca184c2150306 0x1b0403180bf127e 0xc3419c83d30d42) (w 0x1d94227844b13be 0x87c268803f09be 0x1ea1e9c76f0ed2 0x4ac09689a90046))) (q (q (w 0x26c0704647843e 0x87c323891301b2 0x106415581d701c3 0x134422783d3082a) (w 0x6b4430821d09be 0x60c3b7821f12c6 0x251c01f43d3842a 0xa94350884500c6)) (q (w 0x221c22287690bf6 0xc343b783f70822 0xfcc45986fc888b 0xfc36080bf0ed2) (w 0xe741e383db00c6 0x11141a584490d42 0x152415f8765061a 0x87c4b1876f07a6)))) (q (q (q (w 0x87c4e982150306 0x87c4e943d382f2 0x275c468444582f2 0x190632087a08ca3) (w 0xa4a338c2231501 0x74c46f467589ba 0x1124158851b0886 0x87c01f844d0b3a)) (q (w 0x15c435844438c02 0x15c43ae471f8d6a 0x213239cc21f0ec2 0x16fc37e8765073a) (w 0x170c2e288290c12 0x60c2b480bf041e 0x89c36045bf82ca 0x1dc447887690b7e))) (q (q (w 0x137c33a45bf8306 0xfc1e389e710ce 0x1dd426e82d70b7e 0x1dbc57388f10ae2) (w 0x87c1e9844512c6 0x1caa10ac2150306 0x231c1118a8f0ae6 0x181c47543d383aa)) (q (w 0x1a4a1e9c1d507a6 0xc241e985d9086a 0x8560bc821f042a 0xc263ed85710fc1) (w 0x87c3ae85750ebd 0x10d629a87ca87a7 0x111641a87ff124d 0x137454d896d1069))))))) (q (q (q (q (q (w 0x87c2b481fd14b6 0x14d60ea81db042a 0x15ce3b0856f0ebd 0x110a2dfc5710dad) (w 0x18042ec837d078e 0x170e274869a8887 0x87c04e898903dd 0x7be10f865c813b)) (q (w 0x1dc2e188930e9d 0x284084814902aa 0x15c4264407783de 0x238c43585ad041a) (w 0x18c0dc85b10b66 0x15a41fb807711a2 0x3cc10f8443007e 0x7f40f781010546))) (q (q (w 0x74c38f81a3013a 0x1ce4300822711be 0x14d42ec821503b6 0x21ac264820c80ef) (w 0x6e429685b30ae2 0x19441868063105a 0xfc03b84490896 0x5540e9871f0886)) (q (w 0x76c10f856911be 0x176410a82270e72 0x27203bc5350c02 0x1f9a03bc07702de) (w 0x15ca04ec7eb0ae2 0x15dc3bb41ef843e 0x15bc3f444438ed6 0x88c54d452d8fd6)))) (q (q (q (w 0x15ce26e81d50a6b 0x15cc0b2822314b5 0x184c4fe4573843e 0x137c11185779502) (w 0x6d42d8896108a2 0x15cc52685350ad2 0x14d610a81d509ba 0x15be3f8856f0fdd)) (q (w 0x137c3208423138d 0x14b441a85b112c2 0x14d42b781ef042a 0x23743b241ef89ba) (w 0x19dc01f816f017e 0x1b94361844f073a 0x7cc26f874d0f22 0x106420a83f7043e))) (q (q (w 0x1e5a0f9c1ef11d2 0x3820f9c1f309be 0x1344227816f0556 0x112c1988339015e) (w 0x7cc45081ad09be 0x75402e40af83de 0x2bc26f865a83e7 0x6f432284aa815f)) (q (w 0x6f62b4816508a2 0x23bc21a821511fa 0x13740f788c7043e 0x18c0eb88fa8847) (w 0x17449784428a5b 0x23f4228855f0a2a 0x10d403b81ad09ba 0x75410a821f11de))))) (q (q (q (w 0x2bc2968423096a 0x27f2211c1ef118e 0x2f4031891f0582 0x382221ca7d020a) (w 0xbb44ca822109a2 0x1dc02e844308a6 0x119c25a84d3035a 0x7bc057842303ae)) (q (w 0x157c281852e80bb 0x1740f788c71026 0x2784120405d8846 0x1dd42bc876a815f) (w 0x16cc435820c81c3 0x6e410f805d0322 0x8f432582150ad2 0x87c0c880e103ca))) (w 0x6e42d8886f00ba 0x1dc05782150ad2 0xe1835a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,125355869544583),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(10,8296332496021207130562548075782162),(14,59485062437019639940397353020015870024),(16,7674741834561635860620),(20,11677450286),(22,516155),(23,2031799),(24,544997684231667774),(25,12550848575),(28,2028466291749516073564784185065478),(29,2028404386284037923462673126735878),(30,117570471080877648846643206),(31,14362787926),(32,174242352377299921535678531524588044828686),(33,100949475365906288218857486),(35,129660024460957366941220875),(42,24846642980786600741069597676401655965239625236486),(43,70730646526254242930868274),(46,132506855677999),(47,62871669594184056575180936),(59,128654873993263),(63,1139547060267548829),(64,1532058),(65,14362001441),(66,14026924169),(70,118207567044691),(74,11585037196439035723823),(75,111838108835818465202454612),(76,9298240005718076661856),(78,1135039062928793702),(82,1085492869623087313),(83,1080934836585889873),(85,1085492869622636697),(87,128655411265710),(89,995394484165582994),(94,102266662387770),(99,104580717400733504317603866),(101,118211795427475),(103,139100771745964),(105,100949475365900790123339790),(107,12550791307),(108,927837190817448070),(111,4612231004014038671389),(112,1053965466764435470),(115,1135044010866049236),(116,10335953035),(118,139102986576077),(120,68010047157495888950247560),(122,127008090284167),(124,122407096840672632358789126),(125,247614305056154502556540813318),(129,12987070831177367224352),(130,98967590404112),(135,9150593984536293769305),(137,9150548933144977547322),(138,2329664114369027565817053497378587411927668030907139506205),(140,66800826086393288456257672),(142,118211594018951),(147,84672664182919),(157,80273610948643),(160,24830951459),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,1917155),(166,14905419600110310195234),(167,95117554827398),(168,99515601338502),(172,194620672491619),(180,9187505493132019638479),(181,9150593984536695742522),(182,12987016787981637378080),(183,2072763),(184,139104865837229),(185,1116958684795871261),(186,6715263390865646919705),(187,940939013525417482114432458781),(190,2170465435547780508135207559380998),(194,132506252443793),(196,18777556488058128429460754557214982154),(197,16980074671),(199,1761343),(200,1080987068086100022),(201,129205166882955),(202,102266259734699),(203,1053937981860438154),(206,1414190210337841178),(210,6862873421734660751393),(213,1139547611030438069),(215,8264848490437457002592),(217,13651072556336153288754),(219,76473708756678423768105133),(222,319421175080824838686878547982),(223,1253439),(224,138553498763357),(225,827011653689239581708784320526),(226,118207634554904),(229,118210788769938),(238,12214329398),(241,14429577351),(245,9298240003512141021246),(246,9150598488137800417432),(248,100067639189650),(249,1085496165607555246),(251,9150287690828867944476),(252,1396172513293557807),(255,6899897528568952078476),(256,99516339667084),(259,8855450581309045489808),(261,123709487775768),(265,614090803336724210853124178064),(266,128651517878315),(267,1135024761962668118),(268,1117024659453255708),(269,470970902420483849124629951613658542055430),(270,1117024661466521658),(271,183),(274,1044962122310926407),(278,102814740168732),(279,1139547610761928924),(280,37783101309053563839307835),(281,1085492869623152793),(282,1228827),(283,936862535235256395),(284,1414163272303001626),(285,1414163272302936090),(286,1414162721943142426),(291,138553297805468),(294,4746638506656493238599231621021722),(297,3039579),(298,279806791223248854758038175773),(299,126455918223462),(301,27808651550403493022089241),(306,14794739153262386675778),(316,1693419988130340967),(317,76473745668182069678473425),(320,14429659151),(322,247614002861602096447494873094),(323,4722803382616404246560),(324,2150183032896596138257680794451978),(325,747783488887362787500303441958),(326,136128068501605072126751663333406916403206),(329,8486497688185728516296),(332,16710549528),(333,38689426666823268199686206),(336,102265051529354),(337,138553566240924),(340,75264635318065312367788238),(341,1026944424662892697),(342,138555176919241),(344,16711983320),(345,136355549880545),(347,188030850195478),(351,1139547610225058000),(356,1080966725309087856),(357,121509860958346),(360,2596396037224760788993072257359898),(363,1053968769124950074),(364,1855545175393804320),(370,1139544862251368620),(371,1612347497450889254),(372,4722848401019082522671),(375,4722848421910810181674),(376,4722645736286467702806),(378,1504246261309063238),(379,1504246261309063182),(380,1504246261309030414),(381,1504245711217672206),(388,138554572284005),(393,38689574245281106435366974),(394,118211593576471),(398,67793224181077304597773377133519044633),(402,1026944424864243865),(403,1026937277300465809),(407,9298185957573605425297),(410,139104597442794),(411,123709555286161),(414,316946806011882599434980302862),(415,12987016787981905813536),(419,111830250545357214578073655),(421,1121521666642116753),(423,37783396411922196894187582),(424,238048227287078),(425,896306371543924372040243961903),(432,1044962121573064870),(440,9150688561780017922200),(443,576493191587774490),(444,1139547610023657645),(445,104576031414278396255363101),(448,13892968595),(449,1540279456911474758),(450,1540279456911474710),(451,1540279456911376406),(452,1540278906820018198),(454,126458401448087),(460,118761685377159),(463,123314123386405015691821122),(464,112443752373287389384835154),(471,103367622153040725921095702),(472,12765583798203610259485),(474,8265109704713872482328),(476,38689574240771459292643390),(477,139104597401773),(480,1121521666105204940),(481,13892796561),(485,1121521666105114777),(488,1121528813669064924),(489,136355549028406),(490,125359158403281),(494,8486497688185728540878),(495,1117015867454570701),(496,8486466127797655748697),(497,1116995522328051832),(498,100067639132214),(499,9150292205975515480184),(500,28992077886),(501,58492806456285887931575897983376023622),(503,1558296054712647754),(504,1558296054712647706),(505,12322906976431257542670),(506,1558295504352788506),(516,968360241749172248),(517,119305401212990),(518,8486470661086043586694),(519,2515266406971510306941989988876316),(528,138553499295900),(531,106390084321065885076029457),(532,100949106403997718168330257),(533,12987052816778052313120),(534,100953940049993599566864398),(535,136904567431383),(536,38689574294818503111663663),(538,128657893892202),(540,2535600816101699234755169594130465),(541,12987084341976316444752),(542,12987084341976316444704),(543,12987084341976316379168),(544,12987084341976047943712),(546,3948071662763630780458),(551,1139543212178546904),(554,1884387),(555,9335079445721696100561),(557,24832032869),(564,576493741612023834),(565,123160135016604),(567,1121521666641600657),(570,170434436227127),(571,108202698242195238399959087),(574,136128068501605072126751663321861440331782),(575,102816485294234),(584,15100256345),(585,12618036867212637823055),(586,1013429227600052344),(587,108203325476540737525571663),(588,14429593735),(589,1139534415615557660),(590,1531967),(592,118209245290641),(593,9335079445721964486801),(594,63145347830456800377835441619514777626),(595,2596413379568870830008062401961998),(596,1053968768856514614),(600,41210936217157393093392554652414230575),(605,14429692051),(607,100949253950924861789822993),(608,7932780074412939157537),(609,277331515939597768003812868140),(610,307042076882487431396084695084),(611,1753174),(612,8855256894083166822423),(613,139103993299149),(615,14832787606),(616,1139543212178546903),(619,1080994218401956012),(620,7600743172038122463310),(636,10201063448),(637,13892788359),(640,4612122917624927993888),(642,777502516148493539412450148399),(643,1139534415279792280),(646,1026944424595751069),(648,12618608887587232473110),(652,124528694049330983248068625),(653,616566683526024983688425119951),(654,95792390423133834519907116346470615777146394304987142),(656,136351522848888),(658,9187564041576979865757),(660,316944992623171196288982704190),(661,576494840318345254),(663,136355885252788),(664,9335174029561080512725),(667,21270183533374755186143374812108980258),(672,9335110972568891982024),(676,1139547610225057999),(677,1950092727203184662),(678,199027308986435),(680,1139536065151049873),(681,12550545547),(682,14430101639),(683,122115158930204422782484562),(685,819741454247182390),(686,15369699448),(691,4868347825001918953402195382108247),(693,12215238719),(694,28455206974),(699,109415387544424806754304042),(701,14351864145614343323654),(702,11745239063),(703,14942159955973048975366),(704,14315123789751604543522),(705,12550643847),(706,62871522002217068389302406),(707,15101296841),(708,14832787602),(709,1761415),(710,3547451),(711,4612194984014454964241),(712,152463948567078497995445275019153089290274),(713,3350797),(715,27717009470),(716,1121521666642018461),(718,15101264077),(719,1117016417008984216),(720,102814606041212),(721,55010736915381601364787232),(722,1135043453593067613),(723,576524529481269298),(724,123708951314577),(725,576524530555174974),(727,7674746338161263214731),(730,4722830383870988599310),(732,3547439),(733,529894558580072327507948527762),(734,9150593986187239162008),(735,1134990677639045144),(736,9187577558973267247304),(739,3547447),(740,119311374639250),(741,1080977169931051089),(743,1116946039942357079),(744,37782879876059936313393181),(745,54407454853935372958834831),(746,118207567044679),(747,80273610948709),(748,138554573062273),(749,38689205292378635322466321),(750,14942313105852063088706),(751,1035908187906162790),(752,1080944184179867760),(753,702641815480746012),(754,15052993570294320398402),(755,38689020838445948128845853),(756,13624287371),(757,1116972981198831736),(758,8154397743114857177230),(759,886440030163260555902298308687),(760,109412398870107956376723535),(763,3481935),(764,3514703),(765,1026944424327389329),(766,3187027),(767,1053922586415644778),(768,138555110064257),(769,15302353053),(770,1117024660661403792),(772,3514711),(775,13355924648406880313355),(776,8633783371911648034922),(778,126039851738168340135764023),(779,102266796621887),(780,3514715),(781,8486322008206566809616),(782,1630361895557636173),(783,118209782194321),(785,1013428126947156118),(786,1080977166776877137),(787,136904633884774),(788,1932092624492707862),(789,12618392649933865271318),(790,125356406571179),(791,5030631855189759344536764891512864),(793,9335110972568892022937),(794,109412398870107956041179215),(795,3449191),(796,11585118278274758623261),(797,114852675792881974466011165),(798,7969898747490334834833),(799,1116992771535577142),(801,9335137994165783691421),(803,7896134300738774040720),(804,14020088512500718198876),(805,221207),(806,8412728729038313152669),(809,136355549028442),(810,12618689922693643943958),(811,3481963),(812,1040449725315375251),(815,1135020363916157006),(816,3449203),(817,118761685926041),(819,76473745596118427252514968),(820,576517380843626510),(821,1360145915297783822),(823,1135020362305347662),(824,136903023493198),(825,8412710711340798935190),(826,8892326057807338651848),(827,9335079445721964552407),(828,12765561280206010277917),(829,38689574240771459292577806),(830,118210050629785),(832,563016480049315900),(833,563016481123303486),(834,102262970736703),(835,14429569159),(836,12322888959833724805134),(837,12322933991431280402446),(838,1035949424760234190),(839,28186771518),(840,125356406628524),(841,136355549806721),(842,12618036865563303231567),(844,8855473083357954695207),(845,9187559539076595622088),(846,138555109974133),(849,4169401058206027333664),(850,8389353535),(861,684627416971264024),(862,8855432569109761081488),(866,38689426653311919024750614),(876,837769598330069055),(877,4612231004563995844637),(878,1135043457620213877),(893,4722780864068645797914),(894,1540281106246066198),(896,6899902018972895789110),(898,842269349062525062),(899,14228807831),(900,927821796849270862),(901,84672664125494),(902,86321730297995),(903,118211594494102),(904,231453774987314),(906,123157382692910),(908,86321931640974),(909,123709823754385),(911,1135039057157431312),(913,1026923531324309657),(915,1026944424931295389),(916,123709823770769),(917,138550546104444),(919,639039),(921,1135039055613829232),(922,14429839495),(923,9150548930945954291766),(924,138554572283958),(925,9335174022963675242713),(927,16644472984),(928,14363025559),(929,36574175471427284128497689),(930,4722803382616941117472),(931,68727597629502),(935,123709018464398),(947,623994323983120669881689301054),(958,111834272426525270594928690),(978,846820506821127387566534443087),(979,16711975083),(981,1053968771675086944),(984,12618036867212570648598),(985,8855446079355061403737),(987,2596396037224834575969367095427086),(1009,576494840855281686),(1020,12322934001327489499206),(1021,1540281106246066246),(1022,576527280542253118),(1024,27918336062),(1025,111834493805477350249201714),(1026,28723642430),(1027,15828342356412694454294),(1028,16617195862012337906097615151594356742),(1029,1504253408134668358),(1030,27717009467),(1031,2028466291749552967052931537059858),(1032,13577312604388730871887),(1034,6937178363375470057013415110172694),(1035,4722803380417380991008),(1036,4612194984016132833342),(1037,129202817728536),(1038,70728875868538639284846730),(1039,4722848424659320815654),(1040,1261583),(1041,4464634545523806371902),(1042,1134986277444886544),(1043,12322906976431257542726),(1044,3481959),(1045,827014676003959742973000204302),(1047,12483674158),(1048,31133049948876931300974609),(1049,38689205305888334693007386),(1050,1360143716006092842),(1051,1080949679992873053),(1052,576493741612130330),(1053,12765628834750780792858),(1054,8633724794875492786192),(1055,12765583798204147130397),(1056,118211527385238),(1057,544997684231733310),(1058,118761685942470),(1059,1139547057717428397),(1061,9298276037806114144318),(1063,14429667481),(1064,14429659278),(1065,1080987069696835665),(1066,84672663699510),(1067,13892968602),(1068,8264925057129149480993),(1069,1013428123927216264),(1070,2028466290842674116885172300431366),(1071,170428262178838),(1073,3514721),(1074,15369183352),(1075,132506252411081),(1076,4612208498113751253054),(1077,3449143),(1078,12618608822715979259926),(1079,3416379),(1080,80273610948698),(1081,102816552485034),(1082,1121520016703504534),(1083,1134987379708313724),(1084,1008886590141939808),(1085,837749804301860922),(1086,837755852756664378),(1087,13356005721448725102666),(1088,1139536065151566031),(1089,12550643854),(1090,1139536065151492249),(1091,1139536065151606984),(1092,16980345005),(1093,12987070831177165439005),(1094,11437373172956054994969),(1095,16980345013),(1096,995412625906122888),(1097,1026944424327389391),(1098,12549873719),(1099,14564352151),(1100,125903880405126),(1101,7822338331537795268742),(1102,13208332681419566997542),(1105,3449175),(1106,1163291),(1107,576527279736946750),(1108,819735405792378934),(1109,4868288383326301830103629057163326),(1110,98967590502428),(1111,14429937811),(1112,1117024661064220801),(1114,3416445),(1115,13892796555),(1116,13893066891),(1117,8301854572422441320502),(1118,131953476337776),(1119,8855274878243026100282),(1120,117659825176662),(1121,14315123807345938333762),(1122,102815881175164),(1123,16980582641),(1124,2072805),(1125,10336018579),(1126,12550611091),(1127,13892763793),(1128,1135039061318180942),(1129,102814740168794),(1130,36574175471422336863297558),(1131,131953543463056),(1133,13651032017342168522807),(1134,27808651554922486080708630),(1135,138554572636289),(1136,842273196279382070),(1137,3416411),(1138,38690090776630969282052128),(1139,11142315362309506523183),(1142,1026944424058880157),(1145,126450683011155),(1146,13208413754460270542886),(1147,9335151509361906786461),(1148,4722848400468722704410),(1151,11543978038),(1152,9150422813659485626426),(1153,138554573168849),(1154,11745312913),(1155,4464548965584940433470),(1157,4722780864068981342234),(1158,221199),(1160,15302295723),(1161,102265051635847),(1162,1035927975893524519),(1163,1026944424528707788),(1165,1558295504688332826),(1166,203426093613138),(1168,139104932823221),(1169,1026944424528289937),(1171,13208350699117684908079),(1173,1080966172666945587),(1174,15827788350986566361114),(1175,319423592784867599556974862378),(1176,3416435),(1179,106390084321065885076414496),(1180,1950092726666346510),(1181,1666400589724663858),(1182,13651153631024446398519),(1184,2089335797133173826439968242941962),(1185,139103322112205),(1186,1558366973212639306),(1189,13208332681418425950255),(1190,1026944424864284817),(1191,13892763783),(1192,8265109701964690702432),(1193,16980344949),(1194,15369625702),(1195,1666385743700254775),(1196,15771090990),(1197,98416425255046),(1198,139103322177693),(1199,138554572284001),(1200,3416427),(1201,8633913996085943459883),(1204,12618117932005862875158),(1205,136355885449396),(1207,106390195037559124419862560),(1208,14020088508102268911676),(1209,1139536065151565969),(1210,8486470663288824971398),(1211,1657393389933256784),(1212,123709555384531),(1213,1103507267595632840),(1215,1026944424662982860),(1216,75264524637605818315497672),(1217,129758144315562),(1218,747786514375157185347024445454),(1219,118761685434515),(1221,1080981022584717456),(1222,1558296054712688666),(1223,29922832695026112912244742),(1224,118207634554970),(1228,12987016787981905428497),(1230,576522881690370110),(1231,96217603448967),(1232,8486475169637500305608),(1233,13892042798),(1234,170428262178854),(1235,13208413754460270772294),(1236,963870386017198219),(1237,114852675792873177769017395),(1238,481941788937347119),(1240,8486511180284925698087),(1241,15101239504),(1242,1932092074401251350),(1243,1040450275608019079),(1244,100949475365906288218857546),(1245,1040450275608510671),(1246,1228939),(1248,1026944424595808413),(1249,1228815),(1250,8264843959346414444571),(1252,1117015867252736089),(1254,4169401060405654708286),(1258,1139536064882999453),(1260,118761684885575),(1263,1085492869623152852),(1265,13893197963),(1266,10537255051),(1267,1085492869623152855),(1268,14430118089),(1270,13577380161131920351249),(1272,12550643862),(1276,100065759191064),(1277,837769598330044479),(1278,12081004634),(1279,136904298914000),(1280,11745280135),(1281,11745304711),(1282,102266795933759),(1286,819708464736944157),(1289,102814740267142),(1290,6899902037667010003090),(1292,84122774093878),(1293,8634085150470546735193),(1296,127006881923177),(1301,1008891537675518010),(1305,9150287705671201398812),(1308,8264979100320718872634),(1309,1855549574514278488),(1311,123708816728212),(1312,8855450584058429030544),(1315,136904499888263),(1316,16443400338),(1317,1135030815652741276),(1318,136904902541418),(1319,138548934877277),(1320,1134986279055695888),(1321,6899902037667010003095),(1324,9334561461387146158142),(1325,132503366434870),(1326,8855364996965891448886),(1327,100067638911030),(1328,8412728728488557338831),(1330,8412728724089973620908),(1331,10268844167),(1332,14832787611),(1333,9298194954321929101383),(1334,12282208403),(1337,11745337483),(1339,11745280145),(1341,98967590469656),(1342,128654941454442),(1343,9150422813660022513722),(1344,113261778665550),(1345,8486430115490425069607),(1348,1008919573410086987),(1349,13892821131),(1350,8264843986837359870045),(1351,123157383315552),(1352,47153494062834282639663137),(1353,68915413320605305875996705),(1354,702645114417979425),(1357,126455918198886),(1358,9150620988537844391975),(1359,1666385741552508947),(1361,8634112112688173015079),(1364,6641602571443454615585),(1365,122408351372412926619615298),(1366,1532061),(1367,10537345171),(1368,7896044216647773003834),(1369,1914089222441812010),(1371,10537279627),(1373,12080783472),(1376,1026944424595398801),(1380,576493741612089370),(1381,95118293155988),(1382,1026944424864219289),(1384,9297843639464321851425),(1387,8855139800492855271457),(1388,1026944424863801489),(1393,113261308289105),(1396,1040450275608486038),(1399,1008908581582118970),(1400,131957301559440),(1402,126456119541907),(1403,837755303000948879),(1410,6641535016349532831883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521674 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6de02e81b71161 0x150c226837914c9 0x38410181b70a4e 0x1740d688c9066a) (w 0x6de02e88de81c3 0x7be3f885710fd9 0x83c106815d0075 0x15a4264803b84fe)) (q (w 0x1af4224420d843e 0x110e1e38a408847 0x29c17c820d007e 0x836176821f0eea) (w 0x114e2ec84430c01 0x114c01f80bf0075 0x15c434586d70ef2 0x87c2b4825f041a))) (q (q (w 0x176418487390c02 0xbb402e871f12be 0x12b427b80a68077 0xb1401d40a785ee) (w 0x7bc4af8215014e 0x13cc3ba403b80ba 0x59417389a5037a 0xec46884e9013a)) (q (w 0x6640d181d30482 0x21ac31b85f9036e 0x16c42d985b712c2 0x1dc10a85690372) (w 0x7bc30082270e72 0x1efa01dc05d01c2 0x2fc2df40a78ae2 0x38639c821f0992)))) (q (q (q (w 0x6de45e8579151d 0xcd40e98af112d5 0x17430081ad02a6 0xb9410188b0837b) (w 0x6f602e8601037a 0x8f42e6886b10bd 0x33c05e83e503ca 0x3cc05a88df0356)) (q (w 0x85410f812d025e 0x6f401d806100ba 0x141c2a1833483df 0x1a6c224420d844e) (w 0x1d3c194889302d2 0x74c38f42e589d2 0x83417288d100c6 0x6f401d806100ba))) (q (q (w 0x6da0f7c1ef02aa 0x13cc255420d83a6 0x16c43d5844512c2 0x1e4c27487c9106a) (w 0x8542bc86a900c6 0x87c0c884350076 0x7bc2ec81ab041a 0x1dd2172c05d037a)) (q (w 0x9ec28a892f015e 0xae425a82750616 0x18dc25784ab08f2 0x16c42d9848312c2) (w 0x1f9c22881b5088a 0x18c3ce84e90d32 0x83417287dd0d62 0x10d40c885d90356))))) (q (q (q (q (w 0xec03081bd03de 0x8540d6821f0ad2 0xde201dc05d00ee 0x76411781550e76) (w 0x128c1a5405d95e2 0x5544584077857e 0x29c3e140af82ae 0xa4c15780e6814f)) (q (w 0x112422684e50d1a 0x182a0c8c3c709c6 0x234413e83890a96 0x64401f856909ca) (w 0x1ce40b2821f0076 0xfc1a480e1013a 0x138c10f803b0322 0x17204ec0a70076))) (q (q (w 0x232404e8077035a 0x17601d84db013a 0x8e204ec4db0075 0x1802053c24903c2) (w 0x38601d805d09b6 0x17436a85751035 0x237410e41918076 0xe7401f816f017e)) (q (w 0x299410c8337122e 0x104420c88870ca6 0x54c10f83f7082a 0x1741e9819102ae) (w 0x3840d6809d11ae 0x15844bf83708323 0x644224871b0b0e 0x27446b815700ba)))) (q (q (q (w 0x87c11480e1035a 0x5c40ec405d80ba 0x1740578551035a 0xec26d803b0c02) (w 0x6da02ec05d044e 0xec26680af8446 0x38602e809d0bb2 0x64602e809d015d)) (q (w 0x107c11380b11595 0xb2c16d800b00a6 0x68c2b185271306 0x3840c881530776) (w 0x17401d85d909ca 0x274349403b813a 0xcd201dc05d0076 0x73445884e70406))) (q (q (w 0x15a401d802903a2 0xf1c37e803e80bb 0x231c0d5409d873a 0x2c44ae88ac8163) (w 0x73401440e180ba 0x2bc0c8c5690076 0x126a057c05d118e 0x2fc4fe83f711ba)) (q (w 0xf5c2a1803f0ac2 0x68e1f2839d078e 0xfc4f482b1110d 0xfdc4fe80f704b6) (w 0x68c0708449089a 0x29ec06783e5017a 0x2bc11381910446 0x256202ec05d043e)))))) (q (q (q (q (q (w 0x17602e85690076 0xa40e881cd11bd 0xee02e85690076 0x109202ec31b1061) (w 0xcbc394826f04e2 0x38603a83e2815f 0x38607081c90489 0x2b2437d867f1355)) (q (w 0x1aea0c8c03b0b2e 0x1a143bc41a38272 0x20120d5c02d140a 0xec4ce41b58076) (w 0x6f640782f6836f 0xbc20e4c0630d41 0x9641bb81e50362 0x18c54141b18076))) (q (q (w 0x2d40d841d98c36 0x184096812f01e6 0x83601d844083df 0x14f210ac03b0879) (w 0xec29f42198076 0x8be01d8538843b 0x13f211cc03b0a75 0xec2ac42498076)) (q (w 0xb6e01d843e8597 0x13fa172c03b0875 0xec3a242f18076 0xcbe01d87e28613) (w 0x1ff21b8c03b0b2d 0xec1f443798076 0xf4e01d868e8777 0x15b21ebc03b1001)))) (q (q (q (w 0xec18943e38076 0x5de01d81768627 0x203214dc03b0535 0xec40b43e98076) (w 0x10d601d85e6883f 0x207a21dc03b0cf5 0xec2d5443d8076 0x110601d89ec887f)) (q (w 0x2b22143c03b050d 0xec25244458076 0xba601d82e888a7 0x19a2233c03b0a55) (w 0xec41944798076 0x11a601d84688947 0x20e2218c03b0861 0xec08a44a58076))) (q (q (w 0x12b601d88a6822b 0x22aa25ac03b0c75 0xec2da44cd8076 0x13ce01d86fa89a7) (w 0x261227bc03b1215 0xec1bb44fd8076 0x13fe01d86c486ef 0x14a2177c03b05dd)) (q (w 0xec4b745038076 0x14a601d85a68a4f 0x18ba19ec03b0679 0xec47c452b8076) (w 0xb4601d82d08a5b 0x102126c03b0499 0xec25340418076 0x14d601d8536894f))))) (q (q (q (q (w 0xc7202bc03b00ad 0xec28e431d8076 0x14de01d87b68a3b 0x239229cc03b0bb5) (w 0xec1dc453b8076 0xfae01d83ea8773 0x1f3a01dc03b0a31 0x1a943b0417382e6)) (q (w 0xfcc43845198ea2 0x17840da831b0bf2 0x22bc00885ff0e12 0x18403880790066) (w 0x87c39a812d120a 0xa1a29ec4e109ce 0x24b40da453f87fa 0x284a2a5c6a5080e))) (q (q (w 0x14f629e81070e6a 0x101c12884530475 0x944252445381ee 0x157e0f2832e8ab3) (w 0x158e1f184511565 0x1dc22b4c5cf0f69 0xf8a2b6c773087a 0x7ec294456f8cae)) (q (w 0xeec2c681e1012a 0x1f3c41f86f6812b 0xb9e24282e683f7 0x1dcc3b889270e91) (w 0x15ce1fb83088ae3 0xf9436f84d511ed 0x6be24c81ae89ab 0x1dd43b586a30ec9)))) (q (q (q (w 0x15e60f2852c8aeb 0x1a7a2cbca69072d 0x11ac29c855b0932 0xc22235c75303ba) (w 0x11ac35f45a7826a 0xf161ce83c5079a 0x1d7441d84db0eb5 0x1d4c0da89cd0c32)) (q (w 0xe741fb874d01e6 0x1d1c3b0446b8ea2 0x10542d6c75f0b57 0x11ac1ce81dd078e) (w 0xdbc3ab81dd04e6 0xe541e28a69072a 0x1d421e2ca690e9a 0x7741e2803f09ee))) (q (q (w 0x1a7a1e2c3f701e6 0x273409b875d03ae 0x11ae1ce81dd0612 0x105433b82ab0b75) (w 0xf1404d846b0ea6 0xfdc3ab86df0e9a 0x17b4274838c8137 0x1424411438d824a)) (q (w 0x1d443ae84f3134e 0xe741fb827509be 0x1d641e986370ebe 0x13dc1cd84c688d7) (w 0x3cc1fb81dd0ea2 0x1d5c1ea838d14d2 0x221c14783de871b 0xe34153846b04e6))))))) (q (q (q (q (q (q (w 0xdbc3ab80f30136 0x1b7c3a486db0ec2 0x26e0ee83f70ebe 0x1afa147c0f709ed) (w 0x1d4c184813510aa 0x26c36d87610cee 0xe741fb87570ebe 0x1d2436f81dd06fa)) (q (w 0x1afc2d387528137 0x26c153c3cf078e 0x1b7c0ee839d07ee 0xe741fb82a68137) (w 0xe742b942a78dbe 0xdbe3ab86770ea6 0x4dc35f85a10d3d 0x19dc3a9836f026a))) (q (q (w 0x1d7c2d587570a8e 0xa9e36f839d054e 0xdbe1ce8a0d0611 0xdba1c6c1dd0dbe) (w 0xdbe3a9813503ba 0x1a7c24c88e1109d 0xe3409a81370d7e 0x10ec3ad438d8dbe)) (q (w 0xc3445487010326 0x112c45780610ea2 0x1d4c2c588e1025a 0x64e0ee82a7071a) (w 0x26a153ca0d0dbd 0x774205409b8326 0x115c3b0438d8ebe 0x26c1e3844b071a)))) (q (q (q (w 0x99c2de409b8eae 0x1b7c04d836e871b 0xf3e0e988fe86df 0x283410a81370d3e) (w 0xdbc35f83e90c42 0x64c3a4809b0ea6 0x1d2204dc6df073a 0x64e3a8828f02de)) (q (w 0xfc0ee86df054e 0x5d435f42a78136 0x9dc3a688bb0e52 0x7a402280030bca) (w 0x444222823b1236 0x3dc1fb84050806 0x1d540b78749051e 0x18642a3874b0dfe))) (q (q (w 0xfc1dd858d036a 0x5d6274874c8223 0x1ca435f847d0e99 0x1d5c37f875515b2) (w 0x123c02a423b8036 0x137c3af875d095a 0xc34404874d0a92 0x2e4097844b00c2)) (q (w 0x1d2c37f87550d7e 0xdc42ca839d0eae 0x8ec34f801b016a 0x18cc0634055807e) (w 0x29c48d8055110a 0xa3c07b83f70806 0x6c088816f0e92 0x18642c686fd0ff6))))) (q (q (q (q (w 0x1d440da83bb0c12 0x77436f839d0eae 0xa9c3a9809b007e 0x18241ce862a80ab) (w 0x77404d803f036a 0x101c11a84f6814f 0x1b7c05380b50ea2 0x26c01f80550ec2)) (q (w 0x3b4476409b83ba 0x1d5c1ec87270556 0x100413240a78136 0x31428e859b07de) (w 0x1fec49d801b011e 0x1bfc3aa83490dfa 0xf2401f80e30e96 0x186430482ab059e))) (q (q (w 0x1d341e98661036a 0x208c1ec8727064a 0x1d8431f822f091a 0x7741b8866d014e) (w 0x26c055875d073a 0x1d441ed875f0eae 0x9cc1718120811f 0x20244a7874c814f)) (q (w 0x47c079855b1236 0xe1400d80b50172 0xd2430486190706 0xefc1b9803f036a) (w 0xe7437f875506ba 0x23c3a886bf03ba 0x228c1e9401b8136 0x36c01f808f8dfa)))) (q (q (q (w 0x28843ac40c5816a 0x78c01f829b036e 0xc340978025004e 0x224c3a689df0eba) (w 0x156c062844b0036 0x26c0ee87570ea2 0x112c00d80a7073a 0x6e04d87570b0e)) (q (w 0xf5420c85990b59 0x7741ce87570036 0x254c1bc401b8136 0x165c42a40a7873a) (w 0x1d5c1ea837d054a 0x21442840c581a2 0x34406282731122 0x1d4a063c2df0eae))) (q (q (w 0x275444386df026a 0x27340ba40e38eae 0x1d7c1db88430eb2 0x75c52f875d0446) (w 0xfdc0ee81390d3e 0x1a7c02a833681db 0x1d4c20c86df0266 0x38e35f80e301da)) (q (w 0xfc1fb81dd0325 0x1d4c20a891681db 0xf3c34f80c7026e 0x31e071875701da) (w 0x3441e689b70ab5 0xc401f88550eb2 0x7543ae8323120e 0x77411388ff0ebe)))))) (q (q (q (q (q (w 0x1d5c4ea80e307ee 0x31c36f84190ea6 0x18f405488a881db 0x2adc50c41118e1a) (w 0x4463ab89d50222 0x49c06681170c79 0x4463ab89d50222 0x466093806b0231)) (q (w 0x4a4044805b1431 0x16c033870a80b7 0x4441ea81190ab6 0x1a7c3ab89d5006a) (w 0x38c06386df01da 0xd44478a5e806b 0x80c077873e80b7 0x11242b08a3f0a86))) (q (q (w 0x88429784d4818f 0x99c08686bf0532 0x31c3a940e384da 0x1a7c01a80e30272) (w 0x25ec2b040c780b6 0x23fa071c5870892 0x1d4c09c86bf1112 0xd43ab80c701c6)) (q (w 0x1122063c05b0d3e 0x1b7c09b875300aa 0xd402d869f018e 0x15600d859c806b) (w 0x1d4c09a88ff0d7d 0x4dc34f805b83a6 0x15636f80550ea6 0x1d5c56c805b0dbd)))) (q (q (q (w 0x297c0fa853480b7 0xd743ae830d0ebe 0x25340c2844b0696 0x16c35f81350ea6) (w 0x7743ab874b0dfe 0x16e36f80350ec2 0x4dc35f8acd0ea5 0x1d5c02d869f0266)) (q (w 0x108202dc0550dbe 0x297a063c05b006a 0xc3429a40e38442 0x1bfc212835d1366) (w 0xd43b081dd0e96 0x1d7402a80c700b6 0x1d7c52f81f503ae 0x13da02aca5f0446))) (q (q (w 0x1d44079803f03ba 0x4cc35f885107ee 0x16c09680550d3e 0x6c22640ed8dbe) (w 0x7544c54111818e 0x292c4488a1900e6 0x3b404288ff006a 0x1afc3ab811107aa)) (q (w 0x31c02a869f0266 0x48a02ac6df00b6 0x16e02a88ff034e 0x13ec2ad88b71151) (w 0x31e02a8aaf010b 0x3fc4f280490235 0xf1409540ed80aa 0x16c06380ed1432))))) (q (q (q (q (w 0xd3c4db803e80b7 0x214c01887530eb2 0x296c3af84490eba 0x38c0ee822701de) (w 0x45c05488a9015a 0xd43b0812b00b6 0xc602a8a190ea2 0xc407f80eb0255)) (q (w 0x2a4042805b00aa 0x1432018c05500b6 0x1d5c226805b855a 0x8a401a80550036) (w 0x1cdc04740858062 0x297c34f40a9807e 0x1afc04287530272 0x6c56040858062))) (q (q (w 0x27a439b8746815b 0x1d5c224844d0e4e 0xc401a876103ba 0x21402a82230ebe) (w 0xedc3a340558036 0x88c3af80550ea6 0x1afc01a876103ba 0x2b2018c0850062)) (q (w 0x298422440558eae 0x105c1948916810b 0x2a2042c0850e4e 0x4b405a855b01b6) (w 0x1d440ee8061025e 0xe1405c851c8153 0x1cdc13f833d0072 0x1d2c37f8755007e)))) (q (q (q (w 0xbe417b86090d7e 0x27a40ee81b50bf2 0xa5c18680550d3e 0x1d744ae87610ea2) (w 0xca43a68413014a 0x11343ab84490e4e 0x1c6445440398152 0x18c3968a0314e6)) (q (w 0x24c28e40a980c2 0x9fc1a484f71276 0x2a417b82f9067a 0x17e433080c5007e) (w 0x1d340da83d30072 0xa5c19487510eba 0x1c9c209830d014a 0x1124226876107ee))) (q (q (w 0x1d2c37f875512ba 0x15434f81dd0eae 0x16a01cc01b0ebe 0xe42cc801b12ba) (w 0x5a44e040398eae 0x2bbc14340558b32 0x18c23c405b8ed6 0x2a603084788127)) (q (w 0x14a2056c8e70f91 0x7ec3e040b98692 0x14ec0b986f6818b 0x27143da40c7850e) (w 0xb40c5877081c7 0x36110800c81d7 0x1b1c27b864b065d 0x1b040f2821f13f2)))))))) (q (q (q (q (q (q (q (w 0x1b34301821f006a 0x23c0f2876881db 0x6943b540ef865e 0xb42b581cf0223) (w 0xea43b54117843e 0xeec2e380ef10be 0x5bc01a80bf022e 0x106404180ed043e)) (q (w 0xad41c840ed87ee 0x19ca010c0890042 0x21ec0f2832f016a 0x2adc24c88990c06) (w 0x106c25d8359083a 0x130443c4089831e 0x466343812f022f 0x464339811d022d))) (q (q (w 0x12ec1ac841d0832 0x87c01a80890836 0x4e4355411781da 0x2c1208dc7c70d9a) (w 0x3fc4f280490402 0x12ec044811b022e 0x87c01a80ed0832 0x3b606a89508113)) (q (w 0x29dc03689a900bd 0x13dc325808e80bf 0x25fc02f80830ad6 0x25cc2fd82b5073a) (w 0x87c04483f7110e 0x96a08bc4150822 0x232408b412381ee 0x15ac05f80ee822f)))) (q (q (q (w 0x25fc02f808302de 0x25cc2fd82b5073a 0x45c3dc86c7110e 0x104410f80350112) (w 0x4cc363405f882a 0x1a82077c6a70dd2 0xd4041816f0246 0x245a08bc133043e)) (q (w 0x221c08b812393d2 0x10541fb81330d56 0x48a08bc08901de 0x126c04486ef082a) (w 0x2fc1974123822e 0x4a601681e5024f 0x5a6041816f0dc2 0x87c01a81170246))) (q (q (w 0x1b0208bc08900be 0x1adc041816f051e 0x3bc08b84f90416 0x17e04483f700be) (w 0x45e10f832f0069 0x14dc07281d70999 0xb4030806d10b2 0x35437088cf025e)) (q (w 0x4d437186ed115e 0xb40f281168247 0x4bc08480b50dc2 0x48c2f18067025a) (w 0x4d410f80350932 0xd41fb813502d2 0x45e044805f043e 0x1dac091c02d0abd))))) (q (q (q (q (w 0x20c0b780bf02d3 0x17c08b821f006a 0x616271897482e7 0x28c515802d049a) (w 0x21e4467812b01e6 0x64e3da849901da 0xd442c81b10a6d 0xb43c087c5043e)) (q (w 0x28ac05a81cf034b 0x19c096812f01e6 0x45c0b984990326 0x45e044805f07ee) (w 0x1b1c10f89f9051d 0xed4041816f0d82 0x17c1fb81170d6e 0x4cc37541178112))) (q (q (w 0x45c54a86a90d92 0x1ed202fc08900be 0x5bc3b5802d051e 0x22637583f70106) (w 0x4ac428811d1455 0x15e43e5411781a2 0x884547871502e2 0x3cc5348117044e)) (q (w 0x17c04480d10256 0x22b2044c21f006a 0x5f208bc105026e 0x1db43b9815d02c6) (w 0xadc0dc81df03ce 0x184197885f041e 0x4ac09680b501a2 0x18241dd85c70b72)))) (q (q (q (w 0x4dc350411d836a 0x4dc35741738dc2 0x5cc0f2852d0de6 0x211c417811d01e6) (w 0x6fc08b81cd02e2 0xd404482270442 0xcd201ac05f043e 0x198a044c1d502e2)) (q (w 0x20c1a0811d8792 0x27ec07b828f09e6 0xfdc4fe88ad017a 0x1044110852f0112) (w 0x17c01a8227043e 0x8842978089118a 0x104402f8547044e 0x52c2404035806a))) (q (q (w 0x64e2a385a08113 0x1d4c1ce80310b45 0xd1420741b18036 0x1d543ac87a50926) (w 0xc443ae84dd0e96 0x26c086839d062e 0xf2c16a801b0ea6 0x6de3ab83c1007e)) (q (w 0xf4c45181b102ea 0x6c3a98309083e 0x1d320bac031073a 0x228c0d881b709ca) (w 0x1d4c184841f07a6 0x7ee018839d0036 0x8061a28365087d 0x103c2ee83490aad)))))) (q (q (q (q (q (w 0xc7c0fd84a90402 0x26c086874b0eaa 0xc420f830905aa 0x198400d8753073a) (w 0xf0401f853307a6 0x5d60ba81b10eae 0x1d340ba84df0eb9 0x107c18481b1036e)) (q (w 0x6c3a9839d0062 0x29a0bac3d31146 0x5d43af830907ee 0x1d4c0ee85010ec2) (w 0xc41ce87510036 0x6c1e7838c814f 0x150c2b04175814e 0x29c04d8761083a))) (q (q (w 0xc8c0ba869e836f 0x1d740db81dd083e 0xc41ce87610c86 0x6c3a9809b0eae) (w 0x6e053826d04ce 0x6c2a385190362 0x1f0c3a387c08037 0xf4a053c0bf011e)) (q (w 0x185436f41758cc2 0xfdc51c83ff149e 0x15d20d8c3d709ee 0x1f3a0dbc76b1562) (w 0x26d40da41dd8b4a 0x80e203898c83f7 0x129427b854f0a51 0xf5a117c1e50692)))) (q (q (q (w 0x27ea11ac971116a 0x8ee0aa8157093a 0x158a12dc6a50f71 0x96c3954277896e) (w 0x1f7c24a80e684b7 0x39e232827104de 0x15fa14cc3fd0f71 0x61c289814d0122)) (q (w 0x9dc228851f049e 0x1c5c22c8869046a 0x87c3ab81e50f0a 0x2aa2048c3d30cc2) (w 0x61e0aa8157155a 0x299c46685531135 0x9de138826f04d6 0xc241ce83b70ab9))) (q (q (w 0xff413b86cd030e 0x55c0aa88c90e56 0x139432487d8830f 0xe743cb82b10fbe) (w 0x23243958309067e 0x19fc310815702aa 0x19f408742a786e2 0x45c191822705ca)) (q (w 0xa9c0c386ab0236 0x2324395843307fa 0xdc4310815702aa 0x96a08bc7dd0f72) (w 0x45c0ab81551192 0x2ec0b08090822f 0x1b344aa885f134a 0x21a43cb86dd044e))))) (q (q (q (q (w 0x1cac3ab83fd0462 0x23241dd85c70ede 0x55408b89fb0fba 0x2463dc8157043e) (w 0x1f7439582991399 0x23240ab815513f6 0xac41ce8117043e 0x46c27287968237)) (q (w 0x1f5208dc0910fb2 0xfa4336827909c6 0x1f6408d87df0d3a 0x1f7408b876f0122) (w 0x24c35540919192 0x137454d821f0eae 0x138439e815702aa 0x45e04881d70122))) (q (q (w 0x45c3cb84df0121 0x45e23a812e8123 0x33c3b7875700f2 0xeec2e3815702aa) (w 0x2a6a08dc21f0476 0x13a40c181ef09a6 0x1dbc3ec811b0052 0x5540ab80cf09ca)) (q (w 0x46e10f823b0eae 0x2194460888d0d99 0x13943ec82e701ce 0x2a6c2e3863702ca) (w 0x55c27483bb07a6 0x87c11d875702aa 0x2443e384df0fba 0x87c11d89a30236)))) (q (q (q (w 0x10bc05f88c081cf 0x5540ab8229041e 0x2443e3823b0eae 0x1ea208dc6cd043e) (w 0x23d423b82750c46 0x83c43280b5090a 0xf4c2e386370236 0x59407387970776)) (q (w 0x1f1c11d80290eae 0xde20c3c21f0122 0x1dbc1ce80cf0dba 0x15dc13a8183108a) (w 0x10c4228843d0f52 0x5540ab84db0fb2 0xf5c4b0816504e2 0xa43ab81870fba))) (q (q (w 0x39c3cb821f0476 0x219408d41878a66 0x5941dd85c7030e 0x87c11d80290eae) (w 0x56c1128386830f 0x46c460839d017e 0x219421782b10d9a 0x55423181570fbe)) (q (w 0x1f1c10f875708ca 0x163c355411b8122 0x55c06782770e56 0x1e5c10f823b02aa) (w 0x7bc33540cf81ce 0xeec2dc87570ede 0x8a2112c21f0476 0x46c2998225019e))))))) (q (q (q (q (q (q (w 0xeec1e985c71146 0x1f7411d802902ae 0x1f5427187d909ba 0x13ac067c21f030e) (w 0xe741b88a3a8237 0x9bc135833b089a 0x10bc3ef821f0476 0x13c407380910f8e)) (q (w 0x1f7c0678485039e 0x2a6c04887c7085e 0x61e0ab81550236 0x1f72112c4e1019d) (w 0xe1a0c3c225030e 0x414226839d0afa 0x33c11287dd01a6 0xc3413e83d31146))) (q (q (w 0x230408d8a9b0d12 0x17dc3cb815702aa 0x2443e3823b07c6 0x34e0738187043e) (w 0x113405a839d09fd 0x9bc135833b025e 0x87c04887c70476 0x61c46080e70f2e)) (q (w 0x55c0aa811b1536 0x2460698061044a 0x29dc05a87b10f71 0xf4c45188c10f2e) (w 0x87c11d80e7030e 0x55c0aa811b1536 0x1544048c0cf0122 0x1a4193830a819f)))) (q (q (q (w 0xe3c3a040698122 0x91440e824281a7 0x4161b4811e81cf 0x11441e981e50e21) (w 0x46e2ff85df10f6 0x1624223411f9152 0x224c1b3897882ab 0x172422641578122)) (q (w 0xe2c0aa4187813e 0x55c0c38157013e 0x37606e874082ab 0xd520abc36b0b81) (w 0x3143bb418784da 0x1b7c1ff8998818b 0x1d4c3ae869f0ea2 0x9b44f182cc844b))) (q (q (w 0x702118c4e50e0e 0xbb4397828713ca 0x264124423b80e6 0xdc4327823b0f9a) (w 0x21da04cc2ed0e5e 0x26407689910a7e 0x36c0aa82ed0e5e 0x137c272856106b6)) (q (w 0x27c1ac83691492 0x1cc073811e8133 0x264186830b024a 0xbb439784e909ca) (w 0x34c27680dd0682 0x27c1ad80db0462 0xd5c1b681048133 0x1bc09284c11526))))) (q (q (q (q (w 0x53c0aa88790132 0x34e048809f02a2 0x36c07685850981 0x99c16e818701a2) (w 0xc1c0968053059a 0x139404c8155013e 0xa54134835480a7 0xae04f838f0056)) (q (w 0xc2c039802301a5 0x8e27480530056 0x2441958157064d 0x1f244738a2a8057) (w 0x14e1dd85b90f96 0xedc0f583690ac1 0x42c034836b018a 0x1cbc0da86190682))) (q (q (w 0xed409a822d05da 0x1cbc0298a950056 0x27c06880db05da 0x13a406e803102aa) (w 0x13b401484df09ca 0xbfc17e82ed0e5e 0x2640118303025a 0x40408d402b912e)) (q (w 0xd6c06d802b01fe 0x13940118303025a 0x37404c803109d2 0xbb43978341013e) (w 0xae0b2843c8047 0x14e45485df0bfe 0x248a034c21f14a5 0x76449c40738122)))) (q (q (q (w 0x9ca04cc4670776 0x244442409f8122 0x34e0488880818b 0x224a06ec091110d) (w 0x2444bf40e78122 0x29604880a4820b 0x279a007c091001d 0x2444ef411b8122)) (q (w 0x53e04883d4823f 0x9ea0aac0910a81 0x24415f41578122 0x7660488690830f) (w 0x291a118c0910bf5 0x244339423b8122 0x9a6048859884b7 0x115a135c0910c59))) (q (q (w 0x24433b426f8122 0x9ce048864c84e3 0x25ca13bc0910e4d 0x24422742798122) (w 0x2ae04880aa84f7 0x244214ac091122d 0x2442a442998122 0x260488008854f)) (q (w 0x1c8a155c09108dd 0x24419242b18122 0xade04887a6856b 0x8ca15fc09107a1) (w 0x24426842338122 0x1de0488076859b 0x146a167c0910ccd 0x24429242d58122)))))) (q (q (q (q (q (w 0x216048808485bb 0x3202ac09100a9 0x9dc08f400d8122 0x15e2048c26d04ce) (w 0x16e40dc8061114a 0x74401481830776 0x87c3a9802d0f96 0x2a240e1411f8ed6)) (q (w 0x17e4030806d0387 0x1dac01687cb036a 0x45c3a942678f26 0xf4c435876b043e) (w 0x93208bc76b005a 0x4043da81c109da 0x3cc10f80330316 0x1f3403c826684db))) (q (q (w 0x45e136811f022e 0x215c08f82670f99 0x17e40e14267822e 0xcc27081b50f9a) (w 0x1f2c030806d04ce 0x45c42b8793043e 0xbe208bc117025a 0x15bc43f41bd837a)) (q (w 0x26ec0118ae88387 0x98413189568047 0x99e016817582ea 0xaa136c1750ec5) (w 0x1e24270873104b2 0x97426e878709b6 0x98c12e894a8057 0xb7c271878685bf)))) (q (q (q (w 0x258431b887f0f12 0x98c12f85f30bea 0x1e2216fc02b0f16 0x98c12f84e50386) (w 0x70e015878b04b2 0x3cc1fb84f30efd 0x1e04186812d0896 0xbec3fc82f500c2)) (q (w 0x97416f81c30ef6 0x1e2c12c826104be 0x5bc3c641c38056 0x5d20e1c7310386) (w 0x70c3b1873104b2 0x15340c482ee82eb 0x12240ef84e50f12 0x198432b84730a26))) (q (q (w 0x8ac1e983e30c6e 0x1e0c131825f04ba 0x5d40d682610002 0xbb4397802b0f16) (w 0x1e1c176872f04da 0x62613387628003 0xbd427a84e70a99 0x18dc2fb865708e6)) (q (w 0x97c12e83d307c6 0x1e2c3c3817504c6 0x2254000877b0056 0x60ba84eb0312) (w 0x6000821f0e95 0xd8454584990289 0x273424184bb0cbe 0x1ccc52884ad03d6))))) (q (q (q (q (w 0xedc1bc80a7042e 0xac10f80308057 0x92c21c402b8272 0x1b5c35c86d30d02) (w 0xae000802b0d82 0x51625d849907cd 0xc40f28127098e 0x1b5409c86b3043e)) (q (w 0x412015c02b0eee 0xffc31241278e36 0x8da0bac309083e 0x13842b54189861a) (w 0x1b6430b41c3843e 0x13ac0754217843e 0x85a075c0bf11aa 0x3ac360421782de))) (q (q (w 0x44c01f87770e92 0x5bc3ba821f0c2e 0x88c0e1802d031e 0x6aa016c217037e) (w 0x87c019802d043e 0xce558876a805b 0x1832075c4850439 0xef417d83f5007a)) (q (w 0x1c7201ec00110ba 0x50e09e8143113a 0xeea0c7c02d0369 0xb41b841ab805a) (w 0x70e016841e837f 0xe2210bc02d065d 0x826016843d0412 0x14e210ec02d07ad)))) (q (q (q (w 0x8de36987cd0f66 0x1ea12cc2211179 0x2c00380c5019e 0x47414787ae84bb) (w 0x17e40de425f8f7e 0x270c0dec02d036a 0x112c1e4830d0f5e 0x1f34062879d0892)) (q (w 0x101c41b84030fea 0x1f6c392808b07ee 0x3f437a80c90f7e 0x28c12f42619196) (w 0x1bd400382c90eea 0xb413088cb01fa 0x4dc46786b084bf 0xa22131c7cd0dea))) (q (q (w 0xc2402281830642 0x134c27982870946 0x18403c8029086a 0x1f6c46788510d62) (w 0x11601687e705da 0x1efa03cc02d0611 0xb243ba80f3008a 0x1f3413086f5000e)) (q (w 0x32407e825f04c6 0x1d743d788cb0cb2 0x3cc3df84f7043e 0x11601682611196) (w 0x962131c02d09ed 0xae43f689830352 0x18640bc83b11076 0x1efc01681b506ee))))))))) (q (q (q (q (q (q (q (q (w 0x1c164877501e6 0x1d7446580fd0dea 0x97c3e68261043e 0x852022c0450f3a) (w 0x26920bcc83715ae 0x171c01484e90d32 0x13b4016875d0776 0xe042748af484b3)) (q (w 0x1ecc0bc425984b2 0x182440a425f8f9a 0x8143d784c9036a 0x25a43f94261805a) (w 0x182436982610556 0x1ebc26487bf036a 0xb410280450976 0x8de016823684c3))) (q (q (w 0x99e016808f0f7d 0x1fcc0de830d04d1 0x18413383ab0746 0x9843588237025a) (w 0x22c25d87af0992 0x11436987db0e4a 0x3f412c879d0f7e 0x29b43ae4205840a)) (q (w 0x23441f4205840a 0x1efc3e6825f02f2 0x1054425408d8dea 0x9d417c830d0896) (w 0xe6c43a839d020a 0x184016879d072a 0x17e409582a10146 0x8ac00580d5036a)))) (q (q (q (w 0x5e6016820504b2 0xe8c226830d0379 0xa840308267073a 0x2c0bc87af0992) (w 0x1b4c3ed87250116 0x9643ce822b008a 0x5e610f87bf040a 0xb43e687b302e9)) (q (w 0x188430c808c82eb 0x3540168371036a 0x5e43e68ad702ea 0x11412c82050dea) (w 0xb40b2888c811b 0x88c15b806882eb 0x6d430489690fe6 0x4ac45780b50f5e))) (q (q (w 0x41c02286d30f7e 0x116016808d0eea 0x6ea034c9430529 0xb40dc408d805a) (w 0x6d6016820e82f3 0x5f20dcc02d0421 0xb43a3417d8002 0x6f601683788377)) (q (w 0xf4a102c02d1399 0xb41f1420f805a 0x8de01683128423 0x992001c0010005) (w 0x446142598002 0x98600085e484bf 0x52132c0010af5 0xb414d40158002))))) (q (q (q (q (w 0xa6016802884cf 0x2062136c0011281 0xb421e4289805a 0xa6e016843e852b) (w 0xa1a15cc02d14b1 0x42614287805a 0xb7e0008aaa8593 0x1312171c02d0d01)) (q (w 0xb423342ef8002 0x3e600080f885fb 0x210a0f5c02d03d5 0x408a42ff805a) (w 0xc0e01684ac822b 0x13ca183c02d0d45 0xb43414309805a 0xc4601684fe8617))) (q (q (w 0x140a189c001073d 0xb43b34321805a 0xa2e016828a864b 0x14aa193c02d0679) (w 0x41684329805a 0x936016824c85a3 0x10601680010081 0x15a195c02d094d)) (q (w 0xb418e4057805a 0xb41a7431d8002 0x7de01681f6865f 0x6000802d0a6d) (w 0x64219ac02d0a71 0xb42584191805a 0xd2e01683b8867b 0x31a029c02d00a5)))) (q (q (q (w 0xb404c40c7805a 0x6de01681b68133 0x6c21a7c02d0db5 0xb40fd41b1805a) (w 0x23e016808e83f7 0x14fa1aac02d0ae9 0xb41474357805a 0x8d60168234851f)) (q (w 0x15b21acc02d0ac5 0xb404a435b805a 0x29e01680a6812b 0x8ba02dc02d00b5) (w 0xb4100422f805a 0xd86016888c8403 0x2e2015c02d0055 0x36c095402d805a))) (q (q (w 0xb5619682d48173 0x2c1216ec2dd057d 0x7a4296400b8016 0x544058312865b) (w 0x18a2189c0c106fe 0x6f410b818f0a16 0x18240c74365817e 0xda6162860e86cf)) (q (w 0x676127819d0595 0x93e35681390d9d 0x1a5a0d1c1a30021 0x218c172831903ae) (w 0xff410286d3031e 0x1d72165c6d70d8e 0xb4c143436b9256 0x63c2fc830f05ee)))))) (q (q (q (q (q (w 0x926177824885a7 0xc2a177c4eb0051 0x8142f042f787fa 0x172c55b84990e12) (w 0x21c2102c4bb05ca 0x2adc24c887707fa 0x1cfa187c4bb104a 0x6f21b6c05f111e)) (q (w 0xdbe3598a51076e 0x51443b83b70375 0xdb41b78499156e 0x15820a2c1390976) (w 0x6f437c851500be 0x51451986f70376 0x13044a74145826a 0x2d4091436f8022))) (q (q (w 0xdba1b9c8cf06e3 0xdbe54a84bb1516 0x4b4116887d0dc1 0xdbc037849906e6) (w 0x4d409c821f0062 0x74c1118aa880df 0x2f40808a1486df 0x88c25d81d304d6)) (q (w 0x9ae0a2821f06de 0x48c07281d70409 0x6fc310821f0062 0x231c15c88bc81cb) (w 0x2a040728437061e 0x1bc09c822303a6 0x22b2037c14504d6 0x4d40a2822303a6)))) (q (q (q (w 0x2794260406f80de 0x13400540e5825e 0x68e11181e30346 0x1bc54a80e50976) (w 0xed454a406f828a 0x2ab401541458866 0x11e42c8402b89e2 0x8e401483b3011a)) (q (w 0x1cfc0e881f50376 0xbdc0d0802b0da6 0x1b5c568851705c6 0x1ae436586d506da) (w 0x16e40df866d0d8e 0x68c10f80310356 0x102407280610976 0x1b22015c06f028a))) (q (q (w 0x12ec0d7406f8416 0x21e40f1811881cb 0xac07284bb01fe 0x87c0b480308233) (w 0xac08c812b016a 0x5140ff8a14828b 0x4b4076804f0092 0x87c25d81190256)) (q (w 0x3a443c41198056 0x126411588af1456 0x38c2ac86ea828b 0x6943e841698ed6) (w 0x38c10f803102d2 0x1aa40e7802b0ed6 0xac03786eb0266 0x19c09780b5028a))))) (q (q (q (q (w 0x46437581330d52 0x1f2a0b4c02b00de 0x28c0148579030a 0x4bc09588cf00da) (w 0x38c0b480ed10f2 0x1aa424c81450ed6 0xc408c86eb0266 0x38e015806f043e)) (q (w 0x3b613c8271024d 0x143c13284610b01 0x4fc0f2817b0302 0x1ddc0dd87788233) (w 0x6044c78118827f 0x58c0ae813f02f6 0x16e43308179011a 0x6ac10781f5073a))) (q (q (w 0x74c043800f089a 0x22c051887501da 0xa840858061024a 0x38c10f803100e6) (w 0x354091887a810f 0xc4043812b016a 0x902043c499043e 0x46624c88af028e)) (q (w 0x74c08c81fd03b1 0x19410d4087810e 0x151417c813f0eee 0xe44346847b04ea) (w 0x18644bb87730966 0x1db4381864f0bf2 0x1dd43bc87690eca 0xdd409181bf031e)))) (q (q (q (w 0x41422483f714d2 0xce419989030462 0xa8c05a85af061a 0x3cc08480510096) (w 0x3a407685a9025e 0x21c2f48067156e 0xac037821f0062 0x4cc370405181c6)) (q (w 0x21e09180658d42 0x3fc026812f016a 0xac037821f0062 0x21c018411980a2) (w 0x9cc0904087843e 0x11344f482768243 0x21c090813f8892 0x2d4028802b00de))) (q (q (w 0x4b402480e30256 0x4cc37a40498232 0xbfc35640878d62 0xe741e384e90d66) (w 0x2a43564119889a 0x39c1df80230542 0x2a437841198232 0x39c1df80230542)) (q (w 0x1bdc17f86f08047 0x11341ce83c709d2 0x21c08c81330046 0x1bc10f803109be) (w 0x12402880e30056 0x1ec48980b88047 0x1440d680230542 0x24430240238092))))))) (q (q (q (q (q (q (w 0x1260d683c7020a 0x113420980a50d79 0x8c04280490892 0x1be2011c05101c6) (w 0x1812024c6b50266 0x24602881ad0a66 0x13c10b81db047d 0x42406c812d016a)) (q (w 0xc40d680051172 0x1ec09640a5843e 0xe740dd40a98172 0x49401383930173) (w 0x8b206cc1ad00f6 0x4bc06d80110266 0x404534804901b2 0x46c45781ad0152))) (q (q (w 0x24405284df059a 0x8c028802b00de 0x4cc359401181c6 0x19d419d40918dee) (w 0x113416782d5048e 0x2441e384490b3a 0x8c028802b00de 0x2a008c01101c6)) (q (w 0x21403d804f08fe 0x4444181010b06 0x8c02881ad01c6 0x8e0a882288023) (w 0x12ec10f83c70e6a 0x1af2027c13f14e6 0x7da028c2ad0cea 0x2440e88087069e)))) (q (q (q (w 0x19402f804900a2 0x44014853d009e 0xfdc226802b00de 0xa427680e30892) (w 0x37c0fb40518022 0x124043805f81de 0x14f4032806909c2 0xc402783c70122)) (q (w 0x144015806f043e 0x29607180110052 0x2a60de85150ac9 0x2a206cc4750255) (w 0x17c02440a9873a 0x53c17080870152 0x41404880a50662 0x13c0328051078e))) (q (q (w 0xac037821f0062 0x44014853d01c6 0x460088029039e 0xae22483370525) (w 0x1bd2024c1270891 0x217a028c6f903ee 0x53202fc1bb062a 0x11e42ef406585be)) (q (w 0x13ec01484e900df 0x213c428804d00c2 0x21c004807a810f 0x213c428804d001e) (w 0x107412d40879112 0xc40438a69006a 0x884068884f043e 0x4442881c70022))))) (q (q (q (q (w 0x17fc271806e806b 0x3c43d81e50a5a 0x12640c981d30052 0xc4110803514ee) (w 0x13403080d1043e 0x4442780f310a2 0x1be1108010806b 0x1ec182830105d5)) (q (w 0x74c0d481a7039a 0x1c3c1cd809f0842 0x3c05180cb023a 0x213c428804d155e) (w 0x44068803500de 0x51c439810a80f7 0x21405582068123 0x24ea039c073023a))) (q (q (w 0xe52042c3f104a6 0xff404283410172 0x21ec0f2807310f2 0x3cc048867d10e2) (w 0x1bc11385eb10ee 0x1ec10f8031006a 0x3444278851009a 0x78c42840358022)) (q (w 0x472008c011006a 0x4ac026810b0146 0xe5201ac0d110a2 0x1142f0406f899e) (w 0x1a2c41e82fa80e7 0x51c23f85d280f7 0x40406d8ab7025a 0x2164f888af0cfa)))) (q (q (q (w 0x2d443d81231151 0x2adc24c84bb0c3e 0x11a40cf80588123 0xc0c082c3008e) (w 0xc7405d80b70b26 0x922001c18f05a6 0xb440cd83ad06ae 0x5e41838317067e)) (q (w 0x193c55d808d0cd6 0x10ac0d585b9037e 0x8842f5818f10c6 0x40018409044e) (w 0x22a403e810d0022 0x2adc09d85d70c3e 0x21c401484990976 0x3cc030806d0e12))) (q (q (w 0x244095812f119e 0x126425d8ab710f6 0x72a001c08501ca 0x175417c40478522) (w 0x86010858480b3 0x1842036c3a70605 0x17fa03ec12b0192 0x299c03e80ff01fa)) (q (w 0x2160e98a7c80fb 0x23c3de40918442 0x20c10f875b017e 0x1b4421980111436) (w 0x148c03240918122 0x734578856480cb 0xb941fb80650fe2 0x1fb4191848d091e)))))) (q (q (q (q (q (w 0xc0c0cc81d50a2a 0x1fbc53e83a70432 0x218c33682270442 0x4e40c781bf0da2) (w 0x1f5c39080910d5e 0x32032c0110106 0x194143400d83a6 0x17fa048c7bd07fe)) (q (w 0x29653388cd0aa6 0x433180c30f59 0x1e6c030802910ba 0x324467812f14ee) (w 0xd7c00685ff0116 0x18641d8883f0682 0x1c84048829f031e 0x299c10f875b0fae))) (q (q (w 0x1ef40528773073a 0xffc03c807d0de6 0x1943de807d0de6 0x1f60ea8a7c801b) (w 0xc8c3f6808b8442 0x3435780650386 0x13405185fe801b 0x2144331884f0732)) (q (w 0x89c3f783a70f5a 0xa2006c00d073a 0x13b43cd404d839e 0xc1c27087ec814b) (w 0x29f2052c065014a 0xd5c3f880b1039a 0x1ef4032879b062e 0xedc27087ed0fde)))) (q (q (q (w 0x13b4052800d0da2 0x233c05a81b4814b 0x1fb403284270d5e 0xa43f2816509be) (w 0x6fc310875b014a 0x87c27481ab0b8e 0x21401d86ae8153 0x19405487f10162)) (q (w 0x1ef40df84df0fda 0x1f9426e87ec8077 0x286c05f8311060e 0x1d6c03284330f5a) (w 0x1e6c00686d1043e 0x3fc00540858076 0x1bcc57180908017 0x293401d800d0016))) (q (q (w 0xcfc03e87ec8123 0x1ef40df862107fe 0x88c032803b0f36 0xcd406d805880fb) (w 0x1abc2ff80630632 0x1f437980030976 0x63c2fc82230122 0x10cc01d879b010a)) (q (w 0x294014800d0da2 0x87c091875a8077 0x1dcc55686f280b3 0xcd43cd405980b2) (w 0x1abc07f85ff0aaa 0x1eb425d80030256 0x1bcc02c80b5017e 0xedc10f875b0866))))) (q (q (q (q (w 0x34368803b0fde 0x1ef41ff80788007 0xec3f783b700ca 0xe00686d10006) (w 0x3600b80190529 0x1d343a882670eb1 0x662738028802f 0x83c05f88a30a21)) (q (w 0xc1c3f34017802e 0x7943be403b8f32 0x24c41b5880280b3 0xc7c0e1407d843a) (w 0x2461338768810b 0xaf400a848704c1 0xc5c239834d068a 0x9f434a886d1372))) (q (q (w 0x63c30485f90286 0x56228820f0c6e 0x7ea052c16b06a9 0x121403640a981f6) (w 0x1fbc18b832080db 0x1e7c3e087f30fd2 0x1a5413e83ea816f 0x1f043f987e9062e)) (q (w 0x8dc3cf40b98f3e 0xcfc293879e8177 0x37e4ec88268197 0x32e29380cb0fe5) (w 0x38e22e845f1021 0x12aa072c24d0f69 0x1b3a073c17f097a 0xa2077c6f10156)))) (q (q (q (w 0x3bc3e440fb89c2 0xebc0b687e681ff 0xd2c5404105874e 0x1de2085ca7d13fa) (w 0x1d92086c76906ae 0xd0448e4119917e 0x1b9208ec9a10b82 0x1892090c79b08a6)) (q (w 0xa2081c20d0206 0x13643cf4125822e 0x1f0c28b87c0824f 0x21bc09041338a1e) (w 0x1b02090c8b511c6 0x161c19d413986ca 0x1943e5413b8896 0xe00187ca80cb))) (q (q (w 0x21209fc22104ad 0x41454140858766 0x1b40414105953a 0x92c174406d8022) (w 0xa0c0be414583c2 0x12240f381df05fa 0x5942b881b906b6 0x1dcc3a487710eda)) (q (w 0x53e107863710d6 0x1e643cf812701d5 0x1ec43b240eb8f3a 0xd9c0aec7710ed2) (w 0x5941b086c082d3 0x1d9402e86a082db 0xbfc3bb405d8ee2 0x1e820bcc7710eea)))))))) (q (q (q (q (q (q (w 0xf0a090c7910242 0x13b4014417b81e6 0x594274877082fb 0x5f40d585c7036a) (w 0x5f42bc88cf016a 0x5ee272800302f6 0x362056c0ad0ed5 0x1faa06cc57901e6)) (q (w 0x59430d8699084e 0x60626f877482ff 0x6163b8877705ce 0x4bc14280b5029d) (w 0xb64030800d07f2 0x231c3ba808d1332 0x252c238829d030a 0x87c16b85710ee2))) (q (q (w 0x63c43181bf05da 0x1db410786370b72 0xa406c86a10ed2 0x1dac27481ab0b8e) (w 0x13b4014800301b2 0x6020c2c1ab0b8e 0x1a840c2810d0646 0x139400180d90ed6)) (q (w 0x6ac2e384ed0052 0x2b4001417b82f6 0x6060c182fc815b 0x78404a83ed0479) (w 0xcb204ac1ab0b1a 0x2540a6826d01f2 0xd6425784b9058e 0x258437f87550952)))) (q (q (q (w 0x1d640b3815f043a 0x13b401489630302 0x1d443a484e50006 0x137c274821f0eba) (w 0x1284429409582f6 0x21ea0a6c329050e 0x25d20afc5df03f2 0x57c06a812b0146)) (q (w 0x28e0d585c70b16 0x59e14c81530329 0x217c0bdca7f06a9 0x2a0c2c1ab0b8e) (w 0xcfc1fb8aef1242 0x61409187650eea 0x28c4de80b501a2 0x63c43184e70052))) (q (q (w 0x21dc1ab88708017 0x293c18784bb0632 0x28c01441858cde 0x64e04a84e70147) (w 0xdc40cac1190219 0x2540058193137a 0x31c0d886248017 0x1cfc004815e818f)) (q (w 0x3cc06380fd111e 0xfdc0d585c7043e 0x31e0c788630196 0x2d40ae81051349) (w 0x87c0b880c70256 0x171c0c788630c12 0x24544d240c78356 0x6ac2e3821f0ed2))))) (q (q (q (q (w 0x222411d815e820b 0x26340d883f701fa 0x63c30c821f01e6 0x3f608281ab0b8e) (w 0x57e05a812302b9 0xa406380fd0256 0x131c0c7860909ce 0x31c0af89bc818f)) (q (w 0x31e263818f0c12 0x2a0c34c89370fd5 0x218c4d2810502ca 0x6540d585c7031e) (w 0x2c0638019043e 0x26c400c400b812a 0x6ac2e3821f134a 0x136c00580c78ed6))) (q (q (w 0x40c18387f48017 0x32c33781dd074e 0xd0402f84c68197 0x79428b893b005a) (w 0x83c33081ab0b8e 0x79446d8132805b 0x2e271800a80bf 0x4640bd828107e5)) (q (w 0x7207ec7690eca 0x12141fd83f9010a 0x1e443ce879f08a2 0x83c31b87990f2a) (w 0x17ac3a181c4803b 0x261a042c40d0bbe 0xc1c1ce808501aa 0x1ce39a80730e6a)))) (q (q (q (w 0x1cc042c3711379 0x364014814d003a 0x63c2fc837d01fa 0x7600181ab0b8e) (w 0xe9c3be80150075 0x29422d80b703ca 0x87c00e84c700fa 0x25410786610006)) (q (w 0x36401440158016 0xd041b88974803b 0x114401485130e6a 0x1d943cc81e501b2) (w 0x83c33081ab0b8e 0x120c14483a08077 0x14cc15485450682 0xa6c06f809680e7))) (q (q (w 0x17f433280730a2a 0x47414b825f04b2 0xcfc1ce83630c3a 0x1dd416b83550232) (w 0x63c43185f90eda 0x8744b0820f0cc2 0x9d4085407386fa 0x14c405881cd108a)) (q (w 0x293c5398184812f 0xc5c19f839d012e 0x1cd40c78863060e 0x11404285e0812f) (w 0x3640148735012e 0x6ac2e3803b00e6 0x2540058003002a 0x198402c8764802b)))))) (q (q (q (q (w 0x34054403b841e 0xe94189880b058a 0x9f44dc8043067e 0x1dc43ba83550232) (w 0x63c43185f90eda 0x3610786370286 0x38c19f831310bd 0x218c2fc8307062e)) (q (w 0x193c0d585c7031e 0x50c006807d037e 0x87c00a84c70076 0x25410786370006) (w 0x26c40c0400d8016 0x87c3b581170052 0x36005800d0006 0xbba00ac0fd0149))) (q (q (w 0x6ac2e3804381b2 0x17e4006801500b3 0x2540058003031e 0xfcc43e8820802b) (w 0x17e407a876900b6 0x6da02dc765031e 0x4641ce805b044e 0xa02dc00306aa)) (q (w 0x16c0d585c70086 0x340058095002a 0x1dac08b801c801b 0xc0d585c7001a) (w 0x884043400d8016 0x43453f83f703ae 0x5608f81c3050e 0x252c00a82f309f9)))) (q (q (q (w 0x16e410f84e10052 0x1d9410786370356 0x24200ac2d70ee2 0x1dc400a84c702d6) (w 0x36407d40158eca 0x6ac2e38003002a 0xff41798040802b 0x1de44a58769021a)) (q (w 0x1c0c3b2877105ae 0xa446386370eda 0xa406c820f09c2 0x171c00a811f09c2) (w 0x25426e80030356 0x2a02005c00d0016 0x26b4014400d8442 0x88427080bd1536))) (q (w 0x2a0c0c0401583aa 0x1d9200ec21f0eca 0x2bdc42840418242 0x223c1f2405b909e) (w 0x297414383f71112 0x87c00580950ea6 0xe7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3689614557359649243150),(1,15705309290),(4,11543978119),(5,123157785010208),(6,113261241638990),(7,12081004691),(8,1761313),(10,8892366573707149008951),(11,8486430115491096485913),(12,1925166),(13,14564114486),(14,8486430117691394736175),(16,532377693172773447768952897670),(17,9150404799264801767558),(20,1425454),(21,8486515702584237998225),(22,563016479982182455),(23,2031799),(24,12214255649),(25,8265105217606919069754),(26,1013428126141874329),(28,123707273224246),(29,70730646913613295551889463),(30,17377065107396725235215872413134773559489896203139951542550534),(31,14362787926),(32,126039814907793816063017038),(33,1396242885258993719),(34,16107331696),(35,1040449721490096263),(36,123709823836305),(38,1187886),(39,1013428125403685016),(40,1135043461646614556),(41,579425458335458254081504100399),(42,136904298848413),(43,1053968764427231282),(44,127000774139959),(45,968376184936276114),(46,4665464296356433557509201751105583),(47,111834936590312937770934327),(50,128657893703713),(52,139103322169552),(54,544997684231807009),(55,121510532145302),(57,1139542662153977888),(59,139104932864145),(60,53332488683552),(61,827014673716252729458660261902),(62,72544183289049821075652720),(63,1139547060267548829),(64,1532058),(65,14362001441),(68,1053969871657287846),(69,132506855874666),(70,166029410222094),(71,50033685356566),(73,463914196019830801),(74,123159195369504),(76,8486430115494854254634),(77,119309226704950),(78,103372345069028727178616854),(79,14228750536),(81,69521167655636662150578231),(83,9298275954241552441369),(85,132506251927705),(86,747786514375328324329740361775),(87,1135030815048302737),(88,139104932937909),(89,995394484165582994),(91,614090803668837661768564875351),(92,479174403896440060133177162189645843988567),(93,74961001415156162498355282),(94,102266662387770),(98,139103322103961),(99,8671005665715569819703),(101,7140032177227444083069943766769696),(103,139103321661585),(105,139103322177743),(107,12550791307),(108,1396174712316813359),(110,139103322218696),(112,1116995523670302840),(114,8634085146068742012954),(115,13356005718149585920045),(116,10335953035),(117,931005871798895170287752110158),(118,139103322169489),(119,8892366595144202551320),(120,68010047157495888950247560),(124,14942272559708702466054),(125,1974318),(127,8892366527523834789912),(130,1035930174916845615),(133,8634004066986898358342),(135,9150593984536293769305),(136,8264979098125117898785),(137,9150548933144977547322),(138,34714700491649008559003906057915565040393494216733),(141,132506252443863),(145,3959873558),(146,128657893621806),(147,9150512885652033036366),(148,47832715681817),(156,56220658967262603589926967),(157,8855450586256848289936),(159,126455582498918),(160,24830951459),(162,563008781253255215),(163,94018043199622),(164,98416089710726),(165,1917155),(167,4746653355894327890007787840069654),(168,99515601338502),(170,1139539913442230472),(171,9335174031760506552529),(172,194620672491619),(174,103371644007168484489773078),(179,12483674283),(180,8486430117690052395030),(181,9150593984536695742522),(182,767579045015821967696052281391),(183,2072763),(184,139104865837229),(185,6862891436133170233377),(186,11437445244293988343833),(187,114860719424487787185266717),(188,9150666050926826684474),(190,1695790),(191,3925274199448751257291472777364877342654390304),(192,58827831894054),(195,139104932864208),(196,932353984046964811),(197,16980074671),(199,428),(200,4612100399624912068634),(203,1053937981860438154),(206,114859537981668596111482906),(213,432),(217,13651072556336153288754),(218,170427993604118),(221,8389599320),(223,413),(224,138553498763357),(228,6862837357200896548879),(236,12081062060),(245,1135039062928728152),(246,9150598488137800417432),(247,32439284391951),(248,100067639189650),(249,1085496165607555246),(252,1396172513293557807),(253,47834259308566),(256,53882311598165),(257,12765709898994048802842),(259,8855450581309045489808),(260,846783329437295936797848035379),(263,420),(264,424),(265,614090803336724210853124178064),(266,1585320401323098144),(267,3691397142),(270,416),(271,183),(274,871582331471045677205097463840),(278,102814740168732),(279,4612095893826194300954),(281,132506252443801),(282,563012083009683516),(283,481935743771099215),(291,138553297805468),(295,8486186900221437157409),(298,279806791223248854758038175773),(299,126455918223462),(302,9335065906880971956367),(305,50583642497050),(307,463920795304517711),(308,136904298856605),(310,255045873156951779398740230154),(311,1139534415347245265),(313,1013431426757615773),(315,123709890822301),(316,139103322177681),(317,139104395993304),(323,53332488618016),(324,563012083009781840),(325,91282164170820652770910246),(326,136128068501605072126751663333406916403206),(327,414381199336103965),(337,138553566240924),(339,139104932864207),(341,136904298438801),(344,102816283836569),(345,136355549880545),(346,123709823770777),(347,2039979),(348,1139472834641985615),(351,136905372737756),(356,33853944816845430664527916),(357,9297843613625194504216),(358,139104395993303),(363,1053968769124950074),(365,1585320401323032608),(366,136905372737693),(375,1892398),(376,202317723664464),(378,1504246261309063238),(383,66528037625944),(388,50583642456090),(389,68727597793372),(392,463919145969901590),(400,3948067152569081397327),(402,76171182126845784897667151),(403,4169428079254035374094),(405,32342566095827116572925966),(407,4612231007314721300560),(410,436897547668365329),(414,5030631862445970836595770831593519),(419,111830250545357214578073655),(421,481935193277063238),(423,563016480049291293),(424,238048227287078),(425,896306371543924372040243961903),(427,563003285842821152),(429,8634112156669644849190),(434,544983939262373913),(436,13355924648407215857675),(445,104576031414278396255363101),(450,1540279456911474710),(481,13892796561),(494,8486497688185728540878),(496,8486466127797655748697),(498,100067639132214),(500,3383355),(529,72543851184606650820051088),(532,100949106403997718168330257),(534,100953940049993599566864398),(538,3394610777814538248221),(544,1657386792259280913),(545,9187559536327413842064),(553,940939013525403961419945697309),(554,1884387),(557,24832032869),(571,108202698242195238399959087),(572,56628540203022),(584,15100256345),(587,108203325476540737525571663),(588,14429593735),(596,1053968768856514614),(602,14020088505352482938909),(607,100949253950924861789822993),(611,1753174),(613,139103993299149),(619,1080994218401956012),(637,13892788359),(638,91282533493061179851268110),(642,777502516148493539412450148399),(643,1139534415279792280),(656,136351522848888),(662,481917599077490714),(670,14429937839),(677,4612167953620597448730),(682,14430101639),(685,819741454247182390),(691,4868347825001918953402195382108247),(692,1117015858930720855),(696,886435798775119776134115835951),(709,1761415),(710,3547451),(715,8154433776309922652310),(718,15101264077),(719,1117016417008984216),(732,3547439),(739,3547447),(744,37782879876059936313393181),(751,1035908187906162790),(756,13624287371),(759,886440030163260555902298308687),(760,109412398870107956376723535),(764,3514703),(767,1053922586415644778),(770,1117024660661403792),(772,3514711),(778,126039851738168340135764023),(780,3514715),(781,8486322008206566809616),(787,136904633884774),(794,109412398870107956041179215),(795,3449191),(796,11585118278274758623261),(803,7896134300738774040720),(810,12618689922693643943958),(811,3481963),(816,3449203),(817,118761685926041),(824,136903023493198),(828,12765561280206010277917),(894,1540281106246066198),(898,842269349062525062),(900,927821796849270862),(917,138550546104444),(978,846820506821127387566534443087),(981,1053968771675086944),(984,12618036867212570648598),(1021,1540281106246066246),(1027,15828342356412694454294),(1028,16617195862012337906097615151594356742),(1044,3481959),(1045,827014676003959742973000204302),(1053,12765628834750780792858),(1056,118211527385238),(1063,14429667481),(1064,14429659278),(1065,1080987069696835665),(1069,1013428123927216264),(1071,170428262178838),(1073,3514721),(1075,132506252411081),(1078,12618608822715979259926),(1081,102816552485034),(1083,1134987379708313724),(1085,837749804301860922),(1086,837755852756664378),(1087,13356005721448725102666),(1093,12987070831177165439005),(1105,3449175),(1116,13893066891),(1118,131953476337776),(1123,16980582641),(1126,12550611091),(1127,13892763793),(1129,102814740168794),(1133,13651032017342168522807),(1137,3416411),(1145,126450683011155),(1151,11543978038),(1152,9150422813659485626426),(1153,138554573168849),(1158,221199),(1162,1035927975893524519),(1165,1558295504688332826),(1182,13651153631024446398519),(1186,1558366973212639306),(1191,13892763783),(1197,98416425255046),(1198,139103322177693),(1200,3416427),(1204,12618117932005862875158),(1211,1657393389933256784),(1216,75264524637605818315497672),(1221,1080981022584717456),(1222,1558296054712688666),(1231,96217603448967),(1234,170428262178854),(1238,481941788937347119),(1240,8486511180284925698087),(1246,1228939),(1252,1117015867252736089),(1268,14430118089),(1278,12081004634),(1279,136904298914000),(1280,11745280135),(1281,11745304711),(1301,1008891537675518010),(1326,8855364996965891448886),(1331,10268844167),(1332,14832787611),(1333,9298194954321929101383),(1339,11745280145),(1342,128654941454442),(1344,113261778665550),(1349,13892821131),(1350,8264843986837359870045),(1352,47153494062834282639663137),(1357,126455918198886),(1359,1666385741552508947),(1361,8634112112688173015079),(1366,1532061),(1367,10537345171),(1399,1008908581582118970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521674 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1cc3b083570ea1 0x2c10f875314ba 0x21626d8073812a 0x156c48d80db098d) (w 0x184096812f01e6 0x954160882b0dbe 0x63c2fc86190ea2 0x1d74001874d0e92)) (q (w 0x21e10f875314ba 0x1afc34f83b70669 0x7543af88ff03ae 0x1d343a98087118e) (w 0x87c04a800b010a 0x7a454f852c810f 0xda40c0814504da 0x1d64254802901ce))) (q (q (w 0x87c3aa84dd09c2 0x8744b0820f0cc2 0x1d24043876100e6 0x2c04280030e9a) (w 0x3ea005c21f012a 0x3c02d40738306 0x1dd4067805c801f 0x26940b28a9a810b)) (q (w 0x139c2728029010a 0x6ac2e3800f098e 0x21e0b8822100fe 0xe7422683dd0891) (w 0xa941cb409185fe 0x262c13780b502aa 0x3b4034820710be 0x139404880450eea)))) (q (q (q (w 0x1122022c1ab0b8e 0x48c13780b500de 0x552037c77700d2 0x1a405a898b1082) (w 0x1143b8885f01da 0x13940d585c700de 0x269448087a4808b 0x5940df866d01d6)) (q (w 0x18240828349043e 0x1be0d585c7031e 0x1fa4048c3ab06c9 0x1394014806f0d9e) (w 0x21c02284c709ce 0x2692037c00b008b 0x6ac2e380d91546 0x5e41ce80d2810f))) (q (q (w 0x2562768029010e 0x16c00781cd04b9 0x1482007c22110a2 0x7340068a7d092e) (w 0x16e043805c801b 0x212006c00d027d 0x1f40068029010e 0x88403f800f098e)) (q (w 0x25410f820f0c6e 0x1a44f480dc801b 0x1a41378448801f 0x12142b8400f801e) (w 0x21c3ba87710eee 0x1a61078637043e 0xfdc14782370de5 0xe74089844912ba))))) (q (q (q (q (w 0x3ac2f783490f4a 0x3400784c700fa 0x6fc336818f0c12 0x25410f820f0c6e) (w 0x3e005806f001b 0x27fc1e380ed0845 0x1fe265813a80df 0x414042c0f304c5)) (q (w 0xfdc27380290c8e 0xa9c03784c700fe 0x1b1a03fc077044e 0xe7400b86c10c2a) (w 0x57204ac21f0892 0x55a04bc6c1017e 0x105406e84d7055e 0xa40e6821d012a))) (q (q (w 0x145410f807d00b6 0x131c04b81e500ae 0x1bc3048077044e 0x1fc0c78187054e) (w 0x3e005800f00af 0x1ddc3b2848508ed 0x1b4a02dc7750ee2 0xcea03fc175090a)) (q (w 0x16742268597054a 0x3441e4884f0892 0x1fdc0bb87c0812b 0x240c25940a58eee) (w 0x17a4534804b0042 0x1402480e900ce 0x34430289bd01a2 0x139c0518167137a)))) (q (q (q (w 0x24f43f5400588aa 0x863b887e911e6 0x139c01481f900b5 0x171c00284c70042) (w 0x83c33086370356 0x3c005800589ca 0x13b403480288097 0x19e18d828880b7)) (q (w 0x213c0248a690cc5 0x1ef2024c0950792 0x1dcc3f787f1068e 0x125c02f8776812b) (w 0x1f404a803b08a2 0x1a8202fc4c7043e 0x19e3bc876500ce 0x29ac3e1831b0695))) (q (q (w 0x17a04ac6b50f42 0x12410786610c6e 0x4fc014404980b6 0x1f943f583530147) (w 0x1dc43f387bb0f32 0x16c10e89610092 0x167419d844c8093 0x14405281eb073a)) (q (w 0x18640e7804f0546 0x19fc0d5858d031e 0x17c010404f837e 0x1a4014804f098e) (w 0x16c10786610c6e 0x2c02580498092 0x24c350404b801e 0x18c000404f8eca)))))) (q (q (q (q (q (w 0x62638029017e 0x25c26383c70055 0xae0c78609044e 0xac221805d098d) (w 0xa40b289a50eea 0x13940d585c709ce 0x191c079822e80b7 0xaac1138443098e)) (q (w 0x186427381770de2 0x19fc0d5858d031e 0x1eec3b884e5037e 0x25da02dc05b0fd6) (w 0x9d4030887f0312 0x1dd43bc877305ae 0x16e44d2835b011a 0x6fc32781ab0b8e))) (q (q (w 0x13b4014821d12c2 0x1fac22986f080bb 0x59448a87710fca 0x154276802900ba) (w 0x16340c78619043e 0x16c0df867f0356 0xa2015c02b00ab 0x16c01581cf010e)) (q (w 0x11b418d82f48057 0x19c35082c10c6a 0x1de43b487650ee6 0xc34085405d8eea) (w 0x17e1118269039a 0x1fc437986390f79 0x12dc243811480cf 0x25407384730dd2)))) (q (q (q (w 0x17c03384510366 0xa409e816104fa 0x131c03e845b0076 0x110c04381e5134a) (w 0x6ac2c685c7043e 0x198431b81bf0cfe 0x154015805d041e 0x63c2fc821d12c2)) (q (w 0x88c12b402b80b6 0x1f943f583530052 0x1dc43f387bb0f32 0x8744b080550056) (w 0x3c025802b80b6 0x2fc360400f8016 0x1d943b98311002a 0x1560ba86d08097))) (q (q (w 0x171c02589ad0116 0x12e27080290356 0xa402580870ee1 0x137c1ce84c709c2) (w 0x2c26d827b059a 0x136c007405d801e 0x20ec486832a80bf 0xb22045c7690ee6)) (q (w 0x12d40ce82bb0686 0x1ef407b84350cf2 0x22c0c087f10de6 0xd426384770916) (w 0x104014850502ca 0x8cc05583f709c2 0x63c30c821d09e2 0x6fc33f81ab0b1a))))) (q (q (q (q (w 0xd626f820f0c6e 0x46c139886704ed 0x21c0e484fc8127 0x1040e881d70052) (w 0x6ac2dc821d0126 0x15204ac21f09be 0x171c0b2816d0302 0x131c07d80558356)) (q (w 0x201ac035012a 0x75c04986ad09c2 0x1eec22980ef0de2 0x1f4c3cc87e50fd6) (w 0x163433f80350ee2 0x63c0d581bf0c32 0x3c005805f09be 0x22c3b8400180ba))) (q (q (w 0xa42638041010e 0x13844c0821d0c32 0x137c1fb8247031e 0x231c26d82dd057e) (w 0x2c00780010083 0x3e09c87768003 0xa202ec4c70226 0x6b40cb405f80ea)) (q (w 0x1c6038802880eb 0xa2043c1ad09dd 0x280c0144093839a 0x25e53b8028812b) (w 0x1812052c99f0051 0x6b40f940a9835a 0x3460d685668157 0xa206ac0e10051)))) (q (q (q (w 0x14f401440dd8e0a 0x35e06b802881bf 0xa2070c18b0051 0x4404140299402) (w 0x2abc545887a8107 0x26940b2802081c7 0x1ddc03687748043 0x28c127406d8ed6)) (q (w 0x6ac1a8804e8147 0x4a4367404f82ca 0x22f2073c7710106 0x884087852105fe) (w 0x3a60e9800b0022 0x2e4075807f08ed 0x171c45186370bf2 0x83c0c786210cda))) (q (q (w 0x272419e81bf0356 0x1fc074804e80ff 0x2c0418011043e 0x1e641d382b880ff) (w 0x1fc3e487e90fce 0x139400580830032 0x6ac2e3802080ff 0x1b400c820f0cc2)) (q (w 0x86005808300fe 0x1fac3cc8317065d 0x1f243f487e70f76 0x2c041807f0042) (w 0x2f2010c4db09ca 0x6ac2e389a50446 0x74c313802102ca 0x93a036c0210032))))))) (q (q (q (q (q (q (w 0x1b4068804f044e 0x87c46384e50032 0x86010800b0106 0x1fac31880f9045d) (w 0x236c0b2816302b2 0x214095404f934a 0x5a43bc80b507fa 0x4141a48141009e)) (q (w 0x83c33081ab0b8e 0x8400c84e5018e 0x860058083093e 0x87c03e84970075) (w 0x134051820f0c6e 0xc0418011016e 0x2c07d817d024a 0x48c0b4403b8042))) (q (q (w 0x10b4030812f016a 0xec338807d062e 0x494008809301f6 0x5f4041818f0bf2) (w 0xee010821f0016 0x13601d802100d1 0x13400a805501cd 0xc01d800b0106)) (q (w 0x26b4350404d8042 0x13e0c785f90852 0x364034801500b9 0x22a00ac1ab0b8e) (w 0x26b43b4877907fa 0x23202ac21d11c6 0x53c05a812f00c2 0x3643b8877502ca)))) (q (q (q (w 0x171c2dc821f118e 0x5940da40698356 0x1b601d81ab0b8e 0x2d402a88cf0ec9) (w 0x189c4d6806d0ed6 0xc01d804d00d2 0x13600580830042 0x13c3b881830131)) (q (w 0x76041821f003a 0x4440b984fb01c5 0x2abc54585de809f 0x93c09b84fb0de2) (w 0x13c0c089ad0c36 0x16e402680ad003a 0xec005821f0356 0x1b0a00ec0210006))) (q (q (w 0xbbc00e40218596 0x76271801c8077 0x1d92026c3a9014d 0x2bbc160887d129e) (w 0x4ac07982631236 0x20c3b4808f016a 0x238c06c816b009f 0x440d5821d0b8e)) (q (w 0x2c01d801d0006 0x13c113803280ab 0x171c001801101b2 0x15410e88e30356) (w 0xe005803b003a 0x2a00ec0f70321 0xe10f80030062 0x2005c365007d))))) (q (q (q (q (w 0xd94368403389d2 0xe7400780d90fde 0xa9c06280d302fa 0xc27281ab0b8e) (w 0x122007c0330106 0x13a400184df0056 0xa007c4e5001e 0x140014033808a)) (q (w 0x1627184db0066 0xc020805700b5 0x88c0e980bc8067 0x251201dc0030886) (w 0xe8c0f384491012 0xe1410b809d04fe 0xfc1a480bf03f6 0x1da43b286c10076))) (q (q (w 0x3c10f87030eda 0x63c30c86090006 0x1427180328077 0x36001800d000b) (w 0x12c07d80150fc9 0x3c006827b073a 0x20c0088003000a 0xeac0dd400d8002)) (q (w 0x1eec3f5845301fe 0xd43b887e90fca 0x6fc33f84330092 0x6ac2c6818f0c32) (w 0x40418003000a 0x361778001801a 0x172008c31b097d 0x4435080cf01da)))) (q (q (q (w 0xc0c785f9001a 0x3c3b280050ee6 0x22200ac7750ed2 0x1ec22082750906) (w 0x2c36840338d5e 0x9e406780ed073a 0x1fbc3f687bd0066 0x340f780d90f36)) (q (w 0x193c00789a502b6 0x171c0c785f9037e 0x14000821f0356 0x426e80150006) (w 0xc2c24881ba8017 0x1dcc3bb8775096e 0xc002800b0ef2 0x1fc401687bc801b))) (q (q (w 0x171c17780d90fde 0x14000800b0356 0x600084dd001a 0x1a843b4801105dd) (w 0x3c3b987750eca 0x1dc02b818f0bf2 0x2e00180050002 0x10c36880bf042d)) (q (w 0xfc2e3800b03ca 0x15c11384430356 0x87c002800f00ee 0xea005c0010006) (w 0xca006c001044e 0x2694033815b0556 0x17e42e3858d03de 0x63c0d582ef0c9e)))))) (q (q (q (q (q (w 0x2c01583e903ca 0x1e6c00680030002 0x143de87ed001e 0x2c02c802a800b) (w 0x1400680030002 0x1426e8040800b 0xbc2000c0010006 0xfa4226864f061a)) (q (w 0x121410f80390136 0x1d6400187490eba 0x1610f80010ebe 0x11243b083f7069d) (w 0x1b7c3a4809b04f6 0x87c00080030072 0x87c000875f000a 0x1d441bd874c800b))) (q (q (w 0xfdc1a7876101a6 0xe436f809b0892 0x63c30c821f0eb6 0xfc03183268017) (w 0x643a6806f0d3e 0x1d6400182a700ee 0x410f875d000a 0x16340bb8750801b)) (q (w 0x63c0d5867f0c32 0xe436f874907d2 0x400687610006 0x94400e400d843e) (w 0xafc3b083f70ea2 0x1b7c3a4800d118e 0x87c00080030072 0xc843a8400d800a)))) (q (q (q (w 0x1d34037830d007e 0x1d6400182a7030e 0x87c006875b000a 0xfdc11a400f8002) (w 0x87c01c809b0892 0xe436f874904a2 0x1d6c3ae800f0ec2 0xc10f8001001a)) (q (w 0x1cc2e88750801f 0x137c463874d0ec2 0x14006875b001e 0x401c86df0e92) (w 0x138c002c003043e 0xc0058748801b 0x87c000800d0ebe 0x2c428383e48017))) (q (q (w 0x8d2007c21f044e 0xfdc007876104a2 0xe436f809b0892 0x87c3ad84dd0eba) (w 0x1d24002800b001a 0x610f80030002 0x1bf2001c3f70109 0x4ba002c791024e)) (q (w 0x9f41f0400b80e2 0x16002865510da 0x1b0c36387b10d9d 0x3e403818e801b) (w 0x2008c22b0001 0x4240004015831a 0xae0808000803b 0x2016c1070001))))) (q (q (q (q (w 0x234c0004033919a 0xe60408000806b 0x2008c0111455 0x8b4000403b8482) (w 0x10e55680008083 0x2022c2430001 0x914000404990e6 0x13e15880008097)) (q (w 0x202ac16f0001 0x35400040578156 0x16e06e800080b3 0x202ec0df0001) (w 0x22e4000406381ae 0x6070800080cf 0x1a63c885ef0f7d 0x32a036c3ff04c5))) (q (q (w 0x188401f800101f6 0x822037c05d037e 0x1e4c13e81b30692 0x1f243da87cb00e3) (w 0x228c330806f0ea6 0x6401f817d041e 0xac548406f80ba 0x254019800b0256)) (q (w 0x3c01080b5012e 0x5f401f8031009a 0xd2405d400b80ba 0x2c2b483a7086e) (w 0x5f4032803f0002 0x2e02e801900de 0x2c3e480710f69 0x5f410788a30cc2)))) (q (q (q (w 0x6403780650062 0x20ea005c05d007e 0x152c384400f87fe 0x740798041006a) (w 0x3c3734021805a 0x3e3d687a30f1e 0xc63c8806d0dc9 0x5a005c02f0015)) (q (w 0x16c02540178752 0x4ac05a800d0192 0x63c304803f002e 0x32017c17d00ba) (w 0x4c405a800d802e 0xbc304805f014a 0x17401f817d031e 0xd4546898c805f))) (q (q (w 0xb400e802b01e6 0x2d4066800c8067 0x186401986090052 0xfc017817d031e) (w 0x299c353400d80ba 0xf2017c3190d8e 0x2fc060829f0402 0x8dc2fc86190186)) (q (w 0x63c3d581fb0696 0x641a482670f96 0x1ed438987c50ea6 0x5f43e4879304fa) (w 0xfc0058533001a 0x762005c21f00ba 0x14049804f0442 0x4ac09680b500b2)))))))) (q (q (q (q (q (w 0xe224800300ba 0xa4010802d0bfd 0x1fec05a8a6b0256 0xd24001839d070a) (w 0x4031817d00d2 0x20a40c78609007e 0x2c02e80190422 0x17c4395400381f6)) (q (w 0x2a6c53e88bd1502 0x84432b809313fa 0x411180fb02fa 0xd2000c0030032) (w 0x87c000400384c6 0x5fc4d8400185de 0x7f40f84005922a 0x1b5a005c0570142))) (q (q (w 0x363e187f712d2 0x12c0f8815300e9 0x11a003c007008a 0xba00cc0db005a) (w 0x3c13180310752 0x186407282db042a 0x1e4a007c18f10c6 0x89414380050516)) (q (w 0x16e40c788630382 0xea014c8530356 0xb400e8149028e 0x136c014402f8072) (w 0x64000802b00aa 0xbc24c821f0072 0x87c00580868053 0xe400080190052)))) (q (q (q (w 0xa1c3da400b805e 0x2200cc85304c6 0x66533801903aa 0x98c3da80170d8d) (w 0x5c271800e802f 0x15401f81c10032 0x3cc015802f0016 0x1394005c21f0072)) (q (w 0x894002808c801f 0x6ac2dc818f10c6 0xd041ce8390800b 0x14c184807904ea) (w 0x3cc01a8011151a 0x13a4016802b003a 0x401c800f0aaa 0x2a008c00b043e))) (q (q (w 0x137c002401789d2 0x1144ad813100c2 0x19c1e180550086 0x5c10f80010016) (w 0x40078067000e 0xfa002c00b043e 0x704079821f0006 0x4402a80050056)) (q (w 0x1b1c1d4888a8007 0x18843da87c30dd2 0xc27d81bf04c6 0x14079802b0382) (w 0x2c0088055007e 0x4dc3534003843e 0x1604182630dd2 0x1409a8a670d8d))))) (q (q (q (q (w 0x98c01a87b50dd2 0xe4079802b0382 0xe001808300aa 0x1d4436380910f81) (w 0x17fc0108876800b 0x122003c02d003a 0x2e10f8223056e 0x182430c82030019)) (q (w 0xce4028818f000a 0x4bc01f81ed016a 0x3cc017806b0932 0xc02a82a3043e) (w 0x3600580390056 0xe4016801d0045 0x84a007c00b043e 0xa3436140118b16))) (q (q (w 0x6c053808f0ff6 0x5041fb8449073a 0x141a4891b04c6 0x182430c866108b6) (w 0x87c01f818f041e 0x162cf809f06ba 0x3400784db0021 0xac00180550546)) (q (w 0x12006c00b0072 0xac00182a301e6 0x3400380130016 0x1c2c5803900aa) (w 0x1601c8055001a 0xb400e81470091 0x14110821f0072 0x2400a8048801b)))) (q (q (q (w 0x14110821f001a 0x12041928798801b 0x240ea82b308f2 0x7c01280f10036) (w 0x4bc1138061004e 0x52c00380cd14ce 0x141108055001a 0xe40018001043e)) (q (w 0x2bc05484df000b 0xc00080550016 0x600280390056 0x2cc42d8263007d) (w 0x2bc15a82a3006e 0x54443b8407043e 0x31427d80350082 0xac01680050002))) (w 0xc01c80f3003a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h79 h80 h94 h95 h96 h97 h109 h119 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2521674 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u92 (R u82 Z1328 82) 92),Z2335,Z3716⟩,⟨(R Z378 u24 24),Z1765,(R Z2644 u123 123),Z3874⟩,⟨(R u79 Z647 79),Z1991,(R u119 Z2888 119),Z3984⟩,⟨Z1037,Z2181,Z3327,Z4085⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1432 92) 96),(R Z2378 u109 109),Z3758⟩,⟨(R u65 Z449 65),(R u34 Z1811 34),Z2706,Z3902⟩,⟨(R (R Z721 u80 80) u94 94),Z2029,Z2977,Z4007⟩,⟨(R u18 Z1094 18),Z2226,Z3488,Z4113⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2460,Z3795⟩,⟨Z528,Z1866,Z2768,Z3924⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,(R u92 Z3112 92),Z4029⟩,⟨(R u119 (R u88 Z1159 88) 119),Z2252,Z3575,(R Z4131 u109 109)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z562,(R u98 Z1943 98),(R u127 (R u119 Z2841 119) 127),Z3945⟩,⟨Z926,(R u34 Z2125 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4049⟩,⟨(R u57 Z1242 57),Z2272,Z3637,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1355,Z2341,Z3722⟩,⟨(R Z401 u80 80),Z1777,Z2654,Z3880⟩,⟨(R u79 Z658 79),(R u119 Z2003 119),(R u57 Z2920 57),Z3994⟩,⟨Z1044,(R Z2196 u59 59),Z3335,Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R Z1444 u84 84) 92),(R u63 Z2388 63),Z3762⟩,⟨Z486,(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2042,Z3004,Z4014⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2230,Z3498,Z4117⟩⟩,⟨⟨(R u65 Z221 65),Z1506,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3813⟩,⟨(R u79 Z539 79),Z1875,Z2781,Z3931⟩,⟨(R u82 (R u65 Z864 65) 82),(R u57 Z2076 57),Z3188,Z4034⟩,⟨(R u119 Z1171 119),Z2256,Z3589,Z4135⟩⟩,⟨⟨Z330,(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R Z590 u28 28),(R u98 Z1950 98),(R u127 (R u119 Z2849 119) 127),(R Z3951 u109 109)⟩,⟨Z937,(R u98 Z2148 98),(R u63 Z3236 63),(R Z4055 u109 109)⟩,⟨(R u57 Z1254 57),Z2277,Z3651,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1367 u59 59),Z2367,Z3733⟩,⟨(R u1 Z421 1),Z1792,Z2670,Z3884⟩,⟨Z687,Z2016,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3998 u109 109)⟩,⟨Z1064,(R (R Z2217 u111 111) u123 123),Z3368,(R Z4104 u109 109)⟩⟩,⟨⟨Z146,Z1455,(R u63 Z2399 63),Z3773⟩,⟨(R Z509 u66 66),(R u98 Z1838 98),(R u119 Z2730 119),Z3914⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2051,(R Z3016 u121 121),Z4020⟩,⟨Z1141,Z2239,Z3538,Z4122⟩⟩,⟨⟨(R u65 Z237 65),Z1510,(R u57 Z2499 57),Z3827⟩,⟨(R u79 Z545 79),(R u34 Z1906 34),Z2793,Z3935⟩,⟨(R u82 Z903 82),Z2086,Z3197,(R Z4040 u109 109)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2261,Z3595,Z4140⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1742 98),Z2604,Z3860⟩,⟨(R Z613 u80 80),Z1962,Z2859,Z3955⟩,⟨(R Z964 u84 84),(R u98 Z2157 98),(R u63 Z3266 63),Z4059⟩,⟨(R Z1285 u121 121),(R Z2299 u61 61),Z3680,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u92 Z1421 92) 96),Z2371,Z3739⟩,⟨(R u65 Z437 65),(R u34 Z1800 34),Z2690,Z3896⟩,⟨Z706,Z2020,(R u57 Z2968 57),Z4003⟩,⟨Z1076,(R (R Z2221 u111 111) u123 123),Z3422,Z4108⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1470 u61 61),Z2453,Z3789⟩,⟨Z516,Z1852,Z2757,Z3920⟩,⟨Z795,Z2057,(R Z3092 u59 59),Z4025⟩,⟨(R (R Z1153 u24 24) u55 55),Z2243,Z3543,(R Z4126 u109 109)⟩⟩,⟨⟨(R Z273 u2 2),(R u63 Z1571 63),Z2541,Z3831⟩,⟨(R u79 Z555 79),(R u34 Z1922 34),Z2805,Z3941⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3201 u61 61),Z4044⟩,⟨(R u88 (R Z1231 u84 84) 88),Z2267,Z3620,Z4144⟩⟩,⟨⟨(R u79 Z346 79),Z1752,(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨Z637,(R Z1983 u55 55),(R Z2880 u55 55),Z3960⟩,⟨Z1023,(R u98 Z2163 98),(R u63 Z3272 63),Z4064⟩,⟨(R u18 Z1297 18),Z2330,Z3686,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 (R u82 Z1329 82) 92),Z2336,Z3718⟩,⟨(R u88 Z382 88),Z1766,Z2647,Z3875⟩,⟨Z650,(R u119 Z1994 119),(R u119 Z2891 119),Z3985⟩,⟨Z1038,(R Z2191 u59 59),Z3328,Z4087⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u92 Z1433 92) 96),(R Z2379 u109 109),Z3759⟩,⟨(R u65 Z450 65),Z1824,Z2707,Z3906⟩,⟨(R (R Z723 u80 80) u94 94),Z2031,Z2978,Z4008⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2227,Z3489,(R Z4114 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2461,Z3801⟩,⟨Z532,Z1867,Z2776,Z3928⟩,⟨(R u18 (R u1 Z840 1) 18),Z2065,(R u92 Z3113 92),Z4030⟩,⟨(R u88 Z1161 88),Z2253,Z3577,(R Z4132 u109 109)⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3840⟩,⟨Z565,(R u98 Z1944 98),(R u127 (R u119 Z2843 119) 127),Z3947⟩,⟨Z934,(R u34 Z2128 34),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4051⟩,⟨Z1247,Z2273,Z3639,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u28 28) u59 59),Z2343,Z3724⟩,⟨Z406,Z1779,Z2655,Z3881⟩,⟨(R Z669 u109 109),(R Z2006 u111 111),(R u57 Z2922 57),Z3995⟩,⟨Z1051,Z2200,Z3337,Z4095⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R u63 Z2390 63),Z3763⟩,⟨Z491,(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2044,(R Z3012 u121 121),Z4016⟩,⟨(R u82 Z1121 82),Z2233,Z3515,Z4118⟩⟩,⟨⟨(R u65 Z225 65),Z1507,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3816⟩,⟨Z542,(R (R Z1900 u97 97) u109 109),Z2787,Z3932⟩,⟨(R u82 (R u65 Z866 65) 82),Z2077,Z3191,Z4036⟩,⟨(R u119 Z1174 119),Z2257,Z3591,Z4136⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1737 98),Z2594,Z3854⟩,⟨(R u92 Z594 92),Z1955,(R u127 (R u119 Z2850 119) 127),Z3952⟩,⟨Z941,(R u98 Z2151 98),(R u63 Z3246 63),Z4056⟩,⟨Z1256,Z2281,Z3652,Z4157⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1370 92),Z2368,Z3735⟩,⟨(R u1 Z423 1),(R Z1795 u97 97),Z2673,Z3885⟩,⟨Z688,Z2017,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3999⟩,⟨Z1069,(R Z2218 u111 111),Z3380,Z4105⟩⟩,⟨⟨Z159,Z1459,Z2435,Z3774⟩,⟨(R Z510 u66 66),(R u98 Z1839 98),(R Z2751 u125 125),Z3916⟩,⟨Z788,Z2052,Z3071,Z4022⟩,⟨(R Z1150 u24 24),Z2240,Z3539,Z4123⟩⟩,⟨⟨(R u65 Z238 65),Z1519,Z2511,Z3828⟩,⟨(R u79 Z550 79),(R u34 Z1910 34),Z2794,Z3936⟩,⟨(R u82 Z910 82),Z2094,(R Z3198 u61 61),Z4041⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2262,Z3596,Z4141⟩⟩,⟨⟨(R u79 Z341 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z618,Z1965,Z2870,Z3956⟩,⟨(R Z966 u84 84),(R u98 Z2158 98),(R u63 Z3267 63),Z4060⟩,⟨(R Z1286 u121 121),(R Z2300 u61 61),Z3682,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 Z1424 92),Z2374,Z3741⟩,⟨(R u65 Z443 65),(R u34 Z1801 34),(R Z2696 u84 84),Z3899⟩,⟨(R (R Z718 u80 80) u94 94),Z2021,(R u57 Z2969 57),Z4004⟩,⟨(R u18 Z1081 18),(R (R Z2222 u111 111) u123 123),Z3427,Z4109⟩⟩,⟨⟨Z194,(R Z1471 u61 61),Z2456,Z3791⟩,⟨Z520,Z1854,Z2761,Z3921⟩,⟨Z830,Z2060,(R (R Z3093 u28 28) u59 59),Z4026⟩,⟨(R (R Z1154 u24 24) u55 55),Z2247,Z3560,(R Z4127 u109 109)⟩⟩,⟨⟨Z275,(R (R Z1574 u15 15) u32 32),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨(R u79 Z556 79),(R u98 Z1936 98),(R u127 (R u119 Z2834 119) 127),Z3942⟩,⟨Z917,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3220,Z4045⟩,⟨Z1235,Z2268,Z3632,Z4145⟩⟩,⟨⟨Z349,Z1754,Z2623,Z3866⟩,⟨Z638,(R Z1984 u55 55),(R (R Z2881 u24 24) u55 55),Z3981⟩,⟨Z1025,Z2166,Z3317,Z4079⟩,⟨(R u18 Z1306 18),Z2331,Z3688,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,Z2338,Z3719⟩,⟨Z386,Z1768,Z2652,Z3876⟩,⟨Z652,Z1997,(R u88 Z2901 88),Z3986⟩,⟨Z1039,(R Z2193 u59 59),Z3331,Z4088⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1436 92),(R Z2380 u109 109),Z3760⟩,⟨Z460,(R u98 Z1826 98),Z2710,Z3907⟩,⟨(R u79 Z761 79),Z2039,Z2991,Z4009⟩,⟨(R u82 Z1109 82),Z2228,Z3495,Z4115⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2472,Z3803⟩,⟨(R Z533 u15 15),Z1868,Z2778,Z3929⟩,⟨(R u82 (R u65 Z859 65) 82),(R u57 Z2067 57),(R (R Z3118 u123 123) u128 128),Z4032⟩,⟨(R u119 (R u88 Z1162 88) 119),Z2254,Z3578,Z4133⟩⟩,⟨⟨Z319,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨Z572,(R u98 Z1948 98),(R u127 (R u119 Z2846 119) 127),Z3949⟩,⟨Z935,(R u34 Z2134 34),(R (R Z3229 u94 94) u128 128),Z4053⟩,⟨(R u57 Z1248 57),Z2274,Z3641,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u28 28) u59 59),Z2345,Z3725⟩,⟨(R u1 Z417 1),Z1780,Z2664,Z3882⟩,⟨Z671,Z2011,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3996⟩,⟨Z1058,Z2205,Z3339,Z4101⟩⟩,⟨⟨Z139,Z1448,(R u63 Z2394 63),Z3764⟩,⟨Z497,(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2045,(R Z3013 u121 121),Z4017⟩,⟨Z1129,Z2235,Z3517,Z4119⟩⟩,⟨⟨(R u65 Z231 65),Z1508,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3823⟩,⟨(R u79 Z543 79),(R (R Z1903 u97 97) u109 109),Z2788,Z3933⟩,⟨(R u18 (R Z900 u2 2) 18),(R u57 Z2080 57),Z3195,Z4038⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2258,Z3593,Z4137⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1739 98),Z2597,Z3858⟩,⟨Z595,Z1958,(R u127 (R u119 Z2852 119) 127),Z3953⟩,⟨Z960,(R u98 Z2152 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4057⟩,⟨Z1262,Z2294,Z3661,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 Z1375 92),Z2369,Z3737⟩,⟨(R u1 Z424 1),(R Z1796 u97 97),Z2678,Z3886⟩,⟨Z691,Z2018,Z2965,Z4000⟩,⟨Z1070,(R (R Z2219 u111 111) u123 123),Z3392,Z4106⟩⟩,⟨⟨Z185,Z1464,Z2446,Z3784⟩,⟨Z512,(R u98 Z1840 98),Z2753,Z3917⟩,⟨Z790,Z2054,Z3082,Z4023⟩,⟨(R (R Z1151 u24 24) u55 55),Z2241,Z3540,(R Z4124 u109 109)⟩⟩,⟨⟨Z249,(R u63 Z1566 63),(R (R Z2538 u97 97) u121 121),Z3829⟩,⟨(R u79 Z551 79),(R u34 Z1916 34),Z2799,Z3938⟩,⟨(R u82 Z912 82),(R (R Z2112 u97 97) u109 109),(R Z3199 u61 61),Z4042⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2265,Z3608,Z4142⟩⟩,⟨⟨(R u79 Z343 79),Z1746,(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨Z625,(R Z1979 u55 55),Z2871,Z3957⟩,⟨(R u18 Z974 18),(R u98 Z2160 98),(R u63 Z3269 63),Z4061⟩,⟨Z1288,(R Z2302 u61 61),Z3683,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 (R u92 Z1426 92) 96),Z2375,Z3745⟩,⟨(R u65 Z446 65),(R u34 Z1802 34),(R Z2699 u84 84),Z3900⟩,⟨(R Z719 u80 80),Z2025,(R u57 Z2971 57),Z4005⟩,⟨(R u18 Z1083 18),Z2223,Z3432,Z4110⟩⟩,⟨⟨(R u1 Z205 1),(R Z1473 u61 61),Z2458,Z3793⟩,⟨Z521,Z1855,Z2762,Z3922⟩,⟨(R u18 (R u1 Z833 1) 18),Z2061,(R (R Z3094 u28 28) u59 59),Z4027⟩,⟨(R Z1155 u55 55),Z2249,Z3572,(R Z4128 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨(R u79 Z557 79),(R u98 Z1938 98),(R u127 (R u119 Z2837 119) 127),Z3943⟩,⟨Z922,Z2117,(R (R Z3224 u125 125) u128 128),Z4046⟩,⟨Z1236,Z2269,Z3633,Z4146⟩⟩,⟨⟨Z353,Z1763,(R u119 Z2626 119),Z3868⟩,⟨(R u79 Z645 79),(R u119 Z1987 119),(R (R Z2883 u24 24) u55 55),Z3982⟩,⟨Z1027,Z2170,Z3318,Z4081⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2332,Z3697,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1353,Z2339,Z3721⟩,⟨(R u88 Z389 88),Z1770,Z2653,Z3879⟩,⟨(R u79 Z656 79),(R u119 Z2000 119),(R u88 Z2904 88),Z3993⟩,⟨Z1043,(R Z2195 u59 59),Z3333,Z4091⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u92 Z1439 92) 96),(R u63 Z2385 63),Z3761⟩,⟨Z472,(R u98 Z1827 98),Z2719,(R Z3908 u109 109)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2041,Z3003,Z4010⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2229,Z3496,Z4116⟩⟩,⟨⟨Z218,(R (R Z1499 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3806⟩,⟨(R Z534 u15 15),Z1872,Z2779,(R Z3930 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u57 Z2070 57),Z3177,Z4033⟩,⟨(R u119 (R u88 Z1165 88) 119),Z2255,Z3579,Z4134⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R Z588 u28 28),(R u98 Z1949 98),(R u127 (R u119 Z2847 119) 127),Z3950⟩,⟨Z936,(R u98 Z2145 98),(R u63 Z3235 63),Z4054⟩,⟨(R u57 Z1251 57),Z2275,Z3644,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u28 28) u59 59),Z2354,Z3726⟩,⟨(R u1 Z420 1),Z1789,Z2665,Z3883⟩,⟨Z676,Z2013,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3997 u109 109)⟩,⟨Z1063,Z2211,Z3341,Z4103⟩⟩,⟨⟨Z141,Z1453,(R u63 Z2396 63),Z3765⟩,⟨(R Z506 u66 66),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2046,(R Z3015 u121 121),Z4018⟩,⟨Z1140,Z2236,Z3536,Z4120⟩⟩,⟨⟨(R u65 Z232 65),Z1509,(R (R Z2487 u80 80) u128 128),Z3826⟩,⟨(R u79 Z544 79),Z1905,Z2789,Z3934⟩,⟨(R u82 Z902 82),(R u57 Z2083 57),Z3196,Z4039⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2259,Z3594,Z4139⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1740 98),Z2598,Z3859⟩,⟨(R u92 Z607 92),Z1959,(R u119 Z2855 119),Z3954⟩,⟨Z963,(R u98 Z2154 98),(R u63 Z3265 63),Z4058⟩,⟨Z1282,(R Z2297 u61 61),Z3670,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1393 u95 95) u123 123),Z2370,Z3738⟩,⟨(R u1 Z426 1),Z1799,Z2681,Z3895⟩,⟨Z704,Z2019,(R u57 Z2966 57),Z4002⟩,⟨Z1072,(R Z2220 u123 123),Z3399,Z4107⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1469 u61 61),Z2448,Z3787⟩,⟨Z515,Z1850,Z2755,Z3918⟩,⟨Z792,Z2055,Z3085,(R Z4024 u109 109)⟩,⟨(R (R Z1152 u24 24) u55 55),Z2242,Z3542,(R Z4125 u109 109)⟩⟩,⟨⟨Z261,(R u63 Z1568 63),(R (R Z2539 u97 97) u121 121),Z3830⟩,⟨Z554,(R u34 Z1917 34),Z2802,Z3939⟩,⟨(R u82 Z914 82),(R (R Z2114 u97 97) u121 121),(R Z3200 u61 61),Z4043⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2266,Z3613,Z4143⟩⟩,⟨⟨(R u79 Z344 79),Z1751,(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨Z628,(R Z1982 u55 55),Z2873,Z3959⟩,⟨(R (R Z995 u24 24) u28 28),(R u98 Z2161 98),(R u63 Z3270 63),Z4063⟩,⟨(R u18 Z1293 18),Z2329,Z3684,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 (R u92 Z1427 92) 96),(R Z2377 u109 109),Z3756⟩,⟨(R u65 Z447 65),(R u34 Z1810 34),Z2700,Z3901⟩,⟨(R (R Z720 u80 80) u94 94),Z2028,(R u57 Z2972 57),Z4006⟩,⟨(R u18 Z1093 18),Z2224,Z3437,Z4112⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1494 u94 94) u95 95),Z2459,Z3794⟩,⟨Z522,Z1860,Z2767,Z3923⟩,⟨(R u18 (R u1 Z836 1) 18),Z2062,(R (R Z3096 u28 28) u59 59),Z4028⟩,⟨(R u88 Z1158 88),Z2250,Z3574,(R Z4129 u109 109)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z558,(R u98 Z1942 98),(R u127 (R u119 Z2840 119) 127),Z3944⟩,⟨Z924,(R u34 Z2119 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4048⟩,⟨(R u57 Z1239 57),Z2270,Z3635,Z4150⟩⟩,⟨⟨(R Z377 u24 24),Z1764,(R u119 Z2639 119),Z3873⟩,⟨(R u79 Z646 79),(R u119 Z1990 119),(R (R Z2884 u24 24) u55 55),Z3983⟩,⟨Z1032,Z2179,Z3325,(R Z4083 u109 109)⟩,⟨(R u82 Z1322 82),Z2333,Z3704,(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
