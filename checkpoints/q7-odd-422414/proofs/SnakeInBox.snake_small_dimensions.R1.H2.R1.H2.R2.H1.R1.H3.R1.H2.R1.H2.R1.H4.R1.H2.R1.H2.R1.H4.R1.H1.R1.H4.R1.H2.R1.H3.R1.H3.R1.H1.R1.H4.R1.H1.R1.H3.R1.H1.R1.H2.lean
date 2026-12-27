import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 58827026571307) (lf 999917328870719638) (lf 3252619)) (node (lf 25840603750411) (lf 1080961228892078224) (lf 136904835915945) (lf 10603724830)) (node (lf 30238650327047) (lf 101717107875993) (lf 1693419988130267224) (lf 12483035194)) (node (lf 999886538786652302) (lf 1777873) (lf 3277107) (lf 999886538786652302))) (node (node (lf 2617434119) (lf 11879686315) (lf 1663131) (lf 95667175669776)) (node (lf 113811198697611) (lf 7852171315) (lf 13429720636300764741676) (lf 12483584058)) (node (lf 100615985488007) (lf 103916399583387) (lf 1941693) (lf 16643981376)) (node (lf 1417379) (lf 1504246261309063182) (lf 3506497) (lf 1417379))) (node (node (lf 9731907719) (lf 1360112928808026126) (lf 106994141370980030466244642) (lf 95667712540696)) (node (lf 6493974569610265067656) (lf 1499191) (lf 132507191877809) (lf 16241680498)) (node (lf 101715631349911) (lf 35738222010417) (lf 3547567) (lf 136353267253326)) (node (lf 127005338443943) (lf 53331750412305) (lf 3424599) (lf 127005338443943))) (node (node (lf 11476770955) (lf 62126769446959) (lf 131407143526567) (lf 12214255644)) (node (lf 14161191059) (lf 1515577) (lf 134706483585203) (lf 102266795671606)) (node (lf 102815008776331) (lf 12027736550504384708614) (lf 3490079) (lf 16241279077)) (node (lf 3825606697) (lf 133055269986450) (lf 3457383) (lf 3825606697)))) (node (node (node (lf 1204359) (lf 96218878664843) (lf 53332287348761) (lf 3473785)) (node (lf 43432789794823) (lf 133602945179827) (lf 16175145129) (lf 10603986974)) (node (lf 87421443301523) (lf 136901614182553) (lf 136905641238713) (lf 131953878499386)) (node (lf 10805772432) (lf 1777801) (lf 3424567) (lf 10805772432))) (node (node (lf 11208302727) (lf 12685025453) (lf 1827031) (lf 9664225296)) (node (lf 113811198828687) (lf 7852236853) (lf 16175194319) (lf 13825761358)) (node (lf 6715326495144419672198) (lf 103366643761306) (lf 3162371) (lf 15435874371)) (node (lf 1482925) (lf 113813078204559) (lf 3342661) (lf 1482925))) (node (node (lf 10268844169) (lf 97318524477583) (lf 860261) (lf 10201096216)) (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 1085498367919587504) (lf 102266258800686)) (node (lf 7969714099905612644488) (lf 175926222979120) (lf 3293449) (lf 14362165334)) (node (lf 100617059360903) (lf 62128917192721) (lf 3318163) (lf 100617059360903))) (node (node (lf 13624270987) (lf 35737416572945) (lf 1044962122311188646) (lf 14362001436)) (node (lf 12013756563) (lf 35737953558553) (lf 134156727763122) (lf 117659958689846)) (node (lf 12550627467) (lf 15503909063) (lf 3260709) (lf 133056342933606)) (node (lf 7046897705) (lf 1761367) (lf 3342697) (lf 7046897705)))) (node (node (node (lf 1335443) (lf 783720904639398026) (lf 16711885015) (lf 3219847)) (node (lf 113809185431691) (lf 133602945163411) (lf 7315742795) (lf 131951999451166)) (node (lf 100615985504407) (lf 1531963) (lf 136904768684216) (lf 13825065024)) (node (lf 417827) (lf 58829174317131) (lf 3178809) (lf 417827))) (node (node (lf 11208417415) (lf 15906218125) (lf 14967038111) (lf 9664503824)) (node (lf 7600842271574581174406) (lf 16443154611) (lf 16040714415) (lf 1335392)) (node (lf 7896026205551489900678) (lf 35738222026805) (lf 3260675) (lf 16643981379)) (node (lf 56628003282983) (lf 8781587041621250719886) (lf 3342667) (lf 56628003282983))) (node (node (lf 1812045835) (lf 1071953480082866342) (lf 57731273482311) (lf 126454038577176)) (node (lf 1812127763) (lf 101717107859607) (lf 1990771) (lf 117659421818926)) (node (lf 7969822190145161560200) (lf 811075) (lf 3424537) (lf 827488)) (node (lf 6715398561535624495238) (lf 16174948497) (lf 3490145) (lf 6715398561535624495238))) (node (node (lf 9664831626) (lf 132503030849709) (lf 66528037642343) (lf 16107044892)) (node (lf 1237015) (lf 35737953542169) (lf 13724904574675183108148) (lf 12214681654)) (node (lf 1302559) (lf 118211393151111) (lf 3211559) (lf 16643981418)) (node (lf 15637749927) (lf 1540279456911376406) (lf 3375473) (lf 15637749927)))) (node (node (node (lf 4764803079) (lf 4094009387) (lf 1827027) (lf 9663905808)) (node (lf 96217938927759) (lf 8929061900174174208146) (lf 7181459499) (lf 11678277678)) (node (lf 118209782161559) (lf 3959840795) (lf 876603) (lf 15435874368)) (node (lf 1466531) (lf 13826089098) (lf 3350935) (lf 1466531))) (node (node (lf 1122313) (lf 11142049619144025096206) (lf 23623114832) (lf 133050571571216)) (node (lf 44533509398537) (lf 12685058197) (lf 1657386792527921232) (lf 1335402)) (node (lf 10330573028832560988168) (lf 35738221912093) (lf 3350935) (lf 126457662455886)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3490127) (lf 88859811084653856798556166))) (node (node (lf 2885902347) (lf 1450033) (lf 1612345848116068390) (lf 136349643374616)) (node (lf 5570453523) (lf 101167352135830) (lf 7718330451) (lf 11677810734)) (node (lf 32437673631771) (lf 56630687948871) (lf 3359007) (lf 16241279072)) (node (lf 8486322024707295297670) (lf 16309215443) (lf 3309923) (lf 8486322024707295297670))) (node (node (lf 17043571204103) (lf 132503030833297) (lf 136905372803303) (lf 10940039198)) (node (lf 47832447000599) (lf 66524816023577) (lf 16712114357) (lf 12482773050)) (node (lf 8191075032088930599054) (lf 1712327) (lf 3457327) (lf 8191075032088930599054)) (node (lf 12416524425) (lf 999917878962176198) (lf 3539313) (lf 12416524425))))) (node (node (node (node (lf 155655) (lf 58827831894059) (lf 1777753) (lf 3375481)) (node (lf 43432789794827) (lf 1466419) (lf 15638257833) (lf 10603749406)) (node (lf 47830836371463) (lf 136901614297257) (lf 1693419988130267192) (lf 12483076154)) (node (lf 88521357598865) (lf 1908945) (lf 3309875) (lf 88521357598865))) (node (node (lf 4764917767) (lf 12684992683) (lf 14967005339) (lf 100065222246416)) (node (lf 96217938911367) (lf 4094107701) (lf 16175177901) (lf 524323)) (node (lf 118208171532423) (lf 102816351084699) (lf 16376496316) (lf 13825065027)) (node (lf 1482915) (lf 1504246261309030414) (lf 3522881) (lf 1482915))) (node (node (lf 92919001325703) (lf 97318524510375) (lf 15436898466) (lf 100065759117336)) (node (lf 7674638247921714299016) (lf 31339772698647) (lf 132507057856721) (lf 16643981347)) (node (lf 119307817394327) (lf 1441187618913452080) (lf 3383707) (lf 14362083414)) (node (lf 100616656707719) (lf 62127843434513) (lf 3473751) (lf 100616656707719))) (node (node (lf 13624254603) (lf 62125695688721) (lf 127008828350631) (lf 12482723868)) (node (lf 10403111059) (lf 35737953558581) (lf 133605898215603) (lf 12214337590)) (node (lf 10671579275) (lf 14430101703) (lf 3522847) (lf 16643981413)) (node (lf 3288670217) (lf 7852433491) (lf 3506535) (lf 3288670217)))) (node (node (node (lf 1335431) (lf 102815948431499) (lf 66526426882073) (lf 3506553)) (node (lf 43433863667727) (lf 133603213615283) (lf 16712016041) (lf 10604027934)) (node (lf 100615582834835) (lf 833265998702641304) (lf 136905574121688) (lf 133053390143546)) (node (lf 1335331) (lf 1908873) (lf 3473719) (lf 1335331))) (node (node (lf 10134610055) (lf 11879686285) (lf 1827023) (lf 113259361976336)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 16175194287) (lf 14362001443)) (node (lf 7895918115861830975622) (lf 846779546229620890) (lf 3187075) (lf 868419)) (node (lf 98967590600866) (lf 131405532717199) (lf 3211591) (lf 98967590600866))) (node (node (lf 11342585993) (lf 96218744414351) (lf 893029) (lf 113259898847256)) (node (lf 1204243) (lf 1396146124410372118) (lf 1085498367919390896) (lf 11677466670)) (node (lf 7969822190145161576596) (lf 581699) (lf 3490065) (lf 131955757547606)) (node (lf 127005875364007) (lf 16174948559) (lf 3375457) (lf 127005875364007))) (node (node (lf 11476885643) (lf 62126769446953) (lf 1071984270166769830) (lf 786460)) (node (lf 14161240211) (lf 66524816023607) (lf 133605831098546) (lf 12214599734)) (node (lf 837756402512576650) (lf 14430036103) (lf 3309861) (lf 136354877866086)) (node (lf 11879653543) (lf 48934106488855) (lf 3391851) (lf 11879653543)))) (node (node (node (lf 89070240874630) (lf 837764100167843978) (lf 14564384921) (lf 3416479)) (node (lf 87420906365063) (lf 133603213598867) (lf 7315742763) (lf 133051511095326)) (node (lf 118208171548823) (lf 4094124083) (lf 1121530463204868280) (lf 14362001472)) (node (lf 811043) (lf 58829174300683) (lf 3211577) (lf 811043))) (node (node (lf 13355901063) (lf 8707709976289488486540) (lf 14966972575) (lf 126453501706256)) (node (lf 7600842271574514024582) (lf 12685090997) (lf 1080995317645164718) (lf 1335397)) (node (lf 7896026205551422750854) (lf 35738222026797) (lf 3285391) (lf 117661569302606)) (node (lf 56628540203047) (lf 8781650092566125297806) (lf 3359055) (lf 56628540203047))) (node (node (lf 1812062219) (lf 1071953480082866318) (lf 57731273252903) (lf 10201415704)) (node (lf 5570224147) (lf 100617327796375) (lf 7852679267) (lf 11677728814)) (node (lf 1269787) (lf 696397) (lf 3490073) (lf 15435874400)) (node (lf 8486322024707362447522) (lf 1728595) (lf 3514795) (lf 8486322024707362447522))) (node (node (lf 11543879818) (lf 97318524493969) (lf 66528037642281) (lf 16241279004)) (node (lf 17044108140563) (lf 66524816023605) (lf 16712114419) (lf 131953610063926)) (node (lf 157232243359766) (lf 127007486173319) (lf 3309863) (lf 133057014022256)) (node (lf 12416589993) (lf 1540278906820018198) (lf 3457393) (lf 12416589993)))) (node (node (node (lf 1543626759) (lf 4094042157) (lf 1826971) (lf 86871082516496)) (node (lf 113810124972175) (lf 1482805) (lf 7181262891) (lf 12214255651)) (node (lf 100615985488019) (lf 3959775259) (lf 2007277) (lf 868416)) (node (lf 1859747) (lf 1695823) (lf 3375425) (lf 1859747))) (node (node (lf 1188972292932182022) (lf 1360113478899417126) (lf 193520556769360) (lf 136349106503696)) (node (lf 10035244958226898321416) (lf 16443220149) (lf 1657386792527921200) (lf 16107044899)) (node (lf 10330573028832560971784) (lf 11658617006051033448476) (lf 3449251) (lf 13825294414)) (node (lf 88859811120682653817520134) (lf 53331750412365) (lf 3539279) (lf 88859811120682653817520134))) (node (node (lf 5033385995) (lf 35737416622125) (lf 1612345298024710182) (lf 10603446300)) (node (lf 10134659219) (lf 828762948696850582) (lf 7718199347) (lf 131953073193006)) (node (lf 10404224881745549475850) (lf 47834057990151) (lf 3408159) (lf 16643981408)) (node (lf 1384489) (lf 14430134419) (lf 3342691) (lf 1384489))) (node (node (lf 25840603766799) (lf 132503030800529) (lf 16175145191) (lf 95668115193886)) (node (lf 30238650327059) (lf 94300641405253634983526424) (lf 136355885498548) (lf 12482797626)) (node (lf 999887088878043286) (lf 1777863) (lf 3506479) (lf 999887088878043286)) (node (lf 15637881001) (lf 8191327264458147414166) (lf 3277173) (lf 15637881001))))) (node (node (node (node (lf 9518817198302440800262) (lf 58827026554891) (lf 53332287348821) (lf 3424633)) (node (lf 43433863536651) (lf 92487031319405306755432466) (lf 16712081641) (lf 113260301500446)) (node (lf 47832447049751) (lf 136901614297241) (lf 1693419988130136120) (lf 126456320278586)) (node (lf 10805821592) (lf 1712265) (lf 3326259) (lf 10805821592))) (node (node (lf 9597689991) (lf 11611234445) (lf 14161633435) (lf 102264245534736)) (node (lf 113810124955783) (lf 7852204085) (lf 16108069036) (lf 1335360)) (node (lf 118209782210711) (lf 103366643826858) (lf 1958111) (lf 14362001475)) (node (lf 1417385) (lf 1504245711217672206) (lf 3547567) (lf 1417385))) (node (node (lf 10268778631) (lf 97318524510351) (lf 16242204834) (lf 102264782405656)) (node (lf 7674638256168252850316) (lf 1396146674501828646) (lf 132507057856689) (lf 16644333688)) (node (lf 119309428072601) (lf 175926223011896) (lf 3211529) (lf 14362124374)) (node (lf 127005875314855) (lf 62128917192781) (lf 3490135) (lf 127005875314855))) (node (node (lf 10403045515) (lf 35737416605713) (lf 1071984270166999238) (lf 524316)) (node (lf 12013723795) (lf 66524279136309) (lf 134156727894226) (lf 12214362166)) (node (lf 12550660251) (lf 15503843527) (lf 3178789) (lf 15435907174)) (node (lf 7046832169) (lf 7852466261) (lf 3539303) (lf 7046832169)))) (node (node (node (lf 1204363) (lf 102816082649227) (lf 66526963769429) (lf 3539321)) (node (lf 87420906365067) (lf 102816619585683) (lf 1117024664621465768) (lf 126454441230366)) (node (lf 118207768879251) (lf 1116994424628740264) (lf 136905574121656) (lf 136351925076026)) (node (lf 319523) (lf 1044953874766020744) (lf 3506487) (lf 319523))) (node (node (lf 11208351879) (lf 15906250925) (lf 1826975) (lf 117657408552976)) (node (lf 7600770206283894702214) (lf 12685058227) (lf 16040911055) (lf 14362632278)) (node (lf 7896026205551489900690) (lf 102816283967642) (lf 3195139) (lf 16107044931)) (node (lf 1368103) (lf 8781650092566125297862) (lf 3293511) (lf 1368103))) (node (node (lf 11342651529) (lf 131403384971407) (lf 958565) (lf 117657945423896)) (node (lf 1812111379) (lf 101717107957927) (lf 1085498367650955440) (lf 11677491246)) (node (lf 7969822186296669536392) (lf 614467) (lf 3522833) (lf 133055269191766)) (node (lf 127005338427527) (lf 14027448465) (lf 3440993) (lf 127005338427527))) (node (node (lf 13624369291) (lf 62126769446929) (lf 1071983720075411622) (lf 15435874332)) (node (lf 14161436819) (lf 66524279136297) (lf 2007157) (lf 12214640694)) (node (lf 33537051025429) (lf 15503777927) (lf 3326245) (lf 16107044970)) (node (lf 12416524455) (lf 1540279456911474758) (lf 3342701) (lf 12416524455)))) (node (node (node (lf 1105927) (lf 837765199679471754) (lf 136903762043033) (lf 3383707)) (node (lf 96216999387271) (lf 6863008549520194945170) (lf 59930564976683) (lf 136350046027806)) (node (lf 100615582834823) (lf 4094124075) (lf 942187) (lf 786496)) (node (lf 1368227) (lf 12175328511995280900106) (lf 3277113) (lf 1368227))) (node (node (lf 13356032135) (lf 1433647) (lf 193520556769360) (lf 9664544784)) (node (lf 1187857) (lf 12416622741) (lf 1974385) (lf 15436374118)) (node (lf 1253401) (lf 35738222026781) (lf 3293443) (lf 13825212494)) (node (lf 56628003266567) (lf 8781650092566125265038) (lf 3440975) (lf 56628003266567))) (node (node (lf 2885804043) (lf 1071953480082833550) (lf 1612345848116297798) (lf 131951596797976)) (node (lf 3422773267) (lf 828762948696850582) (lf 7852679251) (lf 11677769774)) (node (lf 17044376608787) (lf 1459221260487196738) (lf 3522841) (lf 868448)) (node (lf 8486285992611741450374) (lf 47834460741651) (lf 3539297) (lf 8486285992611741450374))) (node (node (lf 1171471) (lf 132503030849705) (lf 13282160193960349040680) (lf 16643981340)) (node (lf 30238650343447) (lf 35737953443865) (lf 136905641320629) (lf 133053121708086)) (node (lf 157232243359758) (lf 127008023044231) (lf 3359023) (lf 136355548954736)) (node (lf 11879653513) (lf 119311441748119) (lf 3482023) (lf 11879653513)))) (node (node (node (lf 2617368583) (lf 7315267629) (lf 1728715) (lf 9663963152)) (node (lf 96217938911371) (lf 3825639475) (lf 13355929156955920744490) (lf 12215148598)) (node (lf 118208171532435) (lf 103916399648939) (lf 16443613373) (lf 16107044928)) (node (lf 10773348927599370633250) (lf 44535523106831) (lf 3440961) (lf 10773348927599370633250))) (node (node (lf 1188972293469052934) (lf 1360113478899417102) (lf 1859683) (lf 86871619387416)) (node (lf 10035389090457605750796) (lf 16443154581) (lf 1657386792527724592) (lf 16107462768)) (node (lf 88520954929301) (lf 12685107381) (lf 3482023) (lf 131955220676686)) (node (lf 100617059377319) (lf 62127843434573) (lf 3342675) (lf 100617059377319))) (node (node (lf 9597722763) (lf 35737416622121) (lf 131407277777123) (lf 1335324)) (node (lf 10403094675) (lf 101167352037526) (lf 134706483716307) (lf 133052584837166)) (node (lf 102815008776339) (lf 12027664488512300269574) (lf 3440927) (lf 868453)) (node (lf 3288670247) (lf 133605092909203) (lf 3359079) (lf 3288670247))) (node (node (lf 43432789811215) (lf 1080961229026328720) (lf 132506789404841) (lf 100066161770526)) (node (lf 47830836371475) (lf 101717107974297) (lf 2039929) (lf 113262180548666)) (node (lf 999887088878043278) (lf 1908935) (lf 3522863) (lf 999887088878043278)) (node (lf 8560118009301034123400) (lf 999917878962176150) (lf 3309941) (lf 8560118009301034123400))))) (node (node (node (node (lf 1138823) (lf 102816082665643) (lf 66526963769431) (lf 3449251)) (node (lf 25840603750407) (lf 102816619602099) (lf 136905372803241) (lf 117658348077086)) (node (lf 47832446984199) (lf 136901614280857) (lf 1693419987324829752) (lf 12483117114)) (node (lf 10805821584) (lf 1908953) (lf 3359031) (lf 10805821584))) (node (node (lf 10134560903) (lf 15906218155) (lf 122059885199514) (lf 9664200720)) (node (lf 113811198697607) (lf 4094074901) (lf 16175194343) (lf 13825064995)) (node (lf 118209782145159) (lf 103366643826842) (lf 1949918) (lf 786499)) (node (lf 1482921) (lf 131405666967755) (lf 3293509) (lf 1482921))) (node (node (lf 92919001391241) (lf 131403519221931) (lf 827491) (lf 10201071640)) (node (lf 7674638256168252850312) (lf 1396146674501828630) (lf 1085498367919587536) (lf 100067235512366)) (node (lf 6789122479188201341064) (lf 175926223011888) (lf 3260681) (lf 126458199326806)) (node (lf 127004935774343) (lf 53331750395921) (lf 3539287) (lf 127004935774343))) (node (node (lf 11476787339) (lf 62126769446957) (lf 1071984270166999206) (lf 13825064988)) (node (lf 14161207443) (lf 35737953558569) (lf 134156727894194) (lf 113261912113206)) (node (lf 12550627475) (lf 13893165191) (lf 3195173) (lf 131956831289446)) (node (lf 3825541129) (lf 7852433429) (lf 3211625) (lf 3825541129)))) (node (node (node (lf 1335435) (lf 837765199746654370) (lf 66526963769369) (lf 3187075)) (node (lf 96216999387275) (lf 133603213631667) (lf 7315742819) (lf 10604068894)) (node (lf 87421443301511) (lf 1116994424494424216) (lf 136905573990584) (lf 548928)) (node (lf 352291) (lf 1663051) (lf 3522871) (lf 352291))) (node (node (lf 13355835527) (lf 15906349229) (lf 14967038159) (lf 9664462864)) (node (lf 7600842271574581174410) (lf 12148170901) (lf 16040911023) (lf 786467)) (node (lf 7896026202252887867526) (lf 1548349) (lf 3227907) (lf 16241279043)) (node (lf 30239724216359) (lf 8191291231262545068174) (lf 3342663) (lf 30239724216359))) (node (node (lf 1138699) (lf 792729753094504590) (lf 1892455) (lf 10201333784)) (node (lf 3422724115) (lf 101717107957911) (lf 1085497268139327664) (lf 113261375242286)) (node (lf 7969822190145161576584) (lf 680003) (lf 3375385) (lf 136353804124246)) (node (lf 127005875298439) (lf 132505178595473) (lf 3473761) (lf 127005875298439))) (node (node (lf 13624500363) (lf 97318524526737) (lf 1908841) (lf 868380)) (node (lf 12080816274) (lf 66524279136281) (lf 66528306159669) (lf 126456051843126)) (node (lf 33537051025421) (lf 127008023109831) (lf 3162407) (lf 16241279082)) (node (lf 11342766217) (lf 1540279456911474710) (lf 3285391) (lf 11342766217)))) (node (node (node (lf 1006706695) (lf 1417261) (lf 16711884953) (lf 83572547584016)) (node (lf 113809185431687) (lf 8929043885775664726162) (lf 7181459531) (lf 11677319203)) (node (lf 118207768879239) (lf 4094124059) (lf 942139) (lf 827456)) (node (lf 1400995) (lf 13893197963) (lf 3277117) (lf 1400995))) (node (node (lf 7305658333200028598407) (lf 26941189316623) (lf 23623114840) (lf 131951059927056)) (node (lf 44533509398543) (lf 16443187381) (lf 62129454063665) (lf 868387)) (node (lf 10330573028832560988180) (lf 35738221977629) (lf 3326211) (lf 13825253454)) (node (lf 88858040197222780681601030) (lf 8781650092016033906830) (lf 3457359) (lf 88858040197222780681601030))) (node (node (lf 5033287691) (lf 1071952929991475342) (lf 1612345848116297766) (lf 133051108442136)) (node (lf 5570256915) (lf 101167352135846) (lf 7852679219) (lf 126455514972206)) (node (lf 17044376608779) (lf 1630279) (lf 3244315) (lf 16107044960)) (node (lf 8486322021408760414342) (lf 12470512450370236071954) (lf 3162467) (lf 8486322021408760414342))) (node (node (lf 17043571204107) (lf 132503030849681) (lf 13282196222757368004648) (lf 10603487262)) (node (lf 47830836387863) (lf 66524816023593) (lf 16443662517) (lf 136351656640566)) (node (lf 157232243326990) (lf 1035945575865442438) (lf 3440943) (lf 136355683172466)) (node (lf 15637815465) (lf 118211661586583) (lf 3506545) (lf 15637815465)))) (node (node (node (lf 4764852231) (lf 7315365933) (lf 1728667) (lf 10939924496)) (node (lf 113810124955787) (lf 4094074931) (lf 1941613) (lf 12482723875)) (node (lf 118209782145171) (lf 103916399648923) (lf 2007229) (lf 16241279040)) (node (lf 1384611) (lf 1504246261309063238) (lf 3473729) (lf 1384611))) (node (node (lf 84122371432583) (lf 1360113478899384334) (lf 106994141352965631956762658) (lf 10939990040)) (node (lf 10035389090457605750792) (lf 9002857885867424759956) (lf 1657386792259289136) (lf 16241279011)) (node (lf 88520954929289) (lf 12685107373) (lf 3514795) (lf 133054732320846)) (node (lf 96218610196615) (lf 62128917192783) (lf 3359063) (lf 96218610196615))) (node (node (lf 10403029131) (lf 35737416622097) (lf 128108608643239) (lf 11677319196)) (node (lf 12013707411) (lf 100617260679318) (lf 134706483716275) (lf 136351119769646)) (node (lf 10671579283) (lf 12027736546106338197510) (lf 3473695) (lf 16107044965)) (node (lf 3825541159) (lf 16309182611) (lf 3424615) (lf 3825541159))) (node (node (lf 43433863553039) (lf 1080961229026295952) (lf 16712016103) (lf 102265185058846)) (node (lf 47832446984211) (lf 136901614297269) (lf 66527500640313) (lf 117660227125306)) (node (lf 999887088878010510) (lf 1630345) (lf 3162419) (lf 999887088878010510)) (node (lf 1400875) (lf 999917878962077846) (lf 3342709) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b4a3bcc3d907f1 0x12823bdc62f04c6 0x9b4365444b8896 0x98431344a184c6) (w 0xe7a3bec4a10c42 0xd4422a477f877e 0x64c22b47818696 0xde41d94783831a)) (q (w 0x9b431d4785876e 0x1e2603d823c8f0f 0x15622eec6150bb9 0x1e362cd878b8c2a) (w 0x181c2bb478f82e6 0x1d4c238875a8f23 0x1e5630a859a8f27 0x1dd43ab840f0ca9))) (q (q (w 0x1e6607183268f2f 0x1784281853d0c11 0x168e2a085a28c13 0x14fc2d0479b8692) (w 0xc9a3cec5610692 0x181c302479f82a6 0x140c3d1c59d0f43 0x15d23d3c3490f4b)) (q (w 0x181c2e647a98c2a 0x1eb621d87ab8c0a 0x11c428047af8a0a 0x1ece3c585ca8f63) (w 0x185430147b582ee 0x14ec30285048f6f 0x1ee630a85ca8c0b 0x18ca3ddc5dd0c05)))) (q (q (q (w 0x186a3dec7670792 0xd223dfc6910792 0x17823e0c5050f46 0x1e542ba45e18a7a) (w 0x1ede3db85868f2b 0xed2304c60908ad 0x18542f847c38702 0x1f1e14882d88f8b)) (q (w 0x158a3e4c53f0c15 0x174c2a547cb8a82 0x1f360d9823a8a97 0x54c3e7c1ff0651) (w 0x15642ba8175047a 0x72416e45438a86 0x9841a44559822a 0x15e42fa855e8aeb))) (q (q (w 0x1f4e08b83fe8fa3 0x12fa3eac2030479 0x17c41a4843b09fe 0x4a27fc59b0b96) (w 0x15fa3ebc1990526 0x4940c0457f8c1e 0x1f6e17582c48fb3 0x1f761bc838107fd)) (q (w 0x1e7a3efc7d102e9 0x3d40bb479f865e 0x1f8e15582948fc3 0x1f9611182270a45) (w 0x14423f3c1cb08cd 0x13cc2744415882a 0xd1c3c681768fd3 0x1fb6054817c8fd7))))) (q (q (q (q (w 0x17423f7c6ad0025 0x1fce2d087f18ba6 0x17d42db47f58872 0x16e62e985b88fef) (w 0x14ec2c447f98af6 0x1fee3d984388a77 0x4a352c6a50025 0x1a8400946b18d62)) (q (w 0x1ff61b783ac8d43 0x15e23ffc1cb04a1 0x167c11f85798a7a 0x1c4425886ca9003) (w 0x201630a85869007 0x1412403c7b70591 0x1e8c28247c98f92 0x202e402859a9013))) (q (q (w 0x14fc2c6480d8592 0x20462b082c9101f 0x15742e0c6070b81 0x16fa40ac3f11027) (w 0x206630188178c2a 0xb2a40dc53b0ab9 0x4a40ec561101e 0x15042be469d8d3a)) (q (w 0x15f63e485c48a83 0x1d3a3e4c5c10b69 0x207e38986e905d6 0x1bda410c1cb05bd) (w 0x208e37586e9080e 0x1582412c8170b95 0xbac3ad453f8a7e 0x209e37585618e2a)))) (q (q (q (w 0x6742c986110acd 0x20a605482528b27 0x1602415c1610025 0x14ce2b482850a66) (w 0x15b2416c6ad0355 0xfc229cc19d0a72 0x2740be456d8b7e 0x20be084817a8b7f)) (q (w 0x13cc287483182ba 0x1ab6356882a9067 0xc92415c1690651 0x172a41ac32700d6) (w 0x1fcc1a348378f52 0x20ee0b281809073 0x1a9241ec3db07f9 0x66416f483f813e))) (q (q (w 0x2740c04841832a 0x20fc388484382c2 0x2a42198180907f 0x211e2588526908b) (w 0xd1a424c4f309cd 0x18542d9484b9002 0x142a427c5cb109b 0x1fdc2af485189e6)) (q (w 0x70423e846a90a7 0x215e2f085c290ab 0x3ba2c4c7910b11 0x20540bb42b98572) (w 0x216630385b48f23 0x216e0e584af08d5 0x19b242ec1cb04ad 0x1c2a42fc705066a)))))) (q (q (q (q (q (w 0x1162430c673066a 0x1e740bb486388e2 0x164e2c982fa90cb 0x4a34cc6990025) (w 0x1aa400948419082 0xabe15780ee8d53 0x5da433c20d04a5 0x752434c23f0fa2)) (q (w 0xe0c26441d5832a 0x564336486b8996 0xb62336c7050d1a 0x1332436c10b051a) (w 0x17ca437c381070e 0x101c36f48718a7a 0xdcc1da48738da2 0x21de12f834890eb))) (q (q (w 0x21e603080670181 0x21ee0d281a90619 0x2a443ec399084d 0x22060f681d290ff) (w 0xfea441c371006d 0xa0c19248858826 0x22261dc83b4910f 0x222e15582b3064d)) (q (w 0x14a2446c59b0689 0x67400285650c1e 0x8161008205111f 0x1c6a448c40f0a09) (w 0xd1a449c77105d6 0x1244ac23d0f2a 0xed2294c52b0a52 0x1edc283452b8066)))) (q (q (q (w 0x88410948978592 0x226e19783449133 0x227617482eb0cb1 0x1b2a0e9c19503a5) (w 0x1f3a44fc6c705d6 0xbbc28247cf865e 0x1eb417788909143 0x6cc22d4891881e)) (q (w 0x2296052817e9147 0x229e1a4880b0fb5 0x1c42454c2eb0691 0x9b438848ab866a) (w 0x22be2388506915b 0x12fc2d9c7c50b65 0x14f629e859e8f8b 0x220e0f581f51105))) (q (q (w 0x53a29ec53d0be5 0xf2425f45f38826 0x22ce17586809163 0xd1445ac80b058d) (w 0x104c08683fa916f 0x22ee20f83289173 0x22f6111822904a5 0x17aa45fc1eb04a5)) (q (w 0xf2c1da45eb8c26 0x23061e681888c27 0xcb2461c47b098d 0x13b428248c582ca) (w 0x2940548698918f 0x232e23785069193 0x18da44dc89b064d 0x984466c6db04be))))) (q (q (q (q (w 0x1df446648cf846a 0x23461778720919b 0x294469c0310301 0x10041bd83fc91ab) (w 0x23661ec842691af 0xeda46dc6070bbd 0x1ff246ec4ad06de 0x201c28147fd895a)) (q (w 0xc401a8400900f 0xb401a83ae91bf 0x238e1b183ac91c3 0x20fe38880a5107d) (w 0xc3a472c3710801 0x102c28248e7834a 0x9fc0d2827c91d3 0x9fe141832c84fb))) (q (q (w 0x8f2475c46f0a21 0x7b40ea48ed8af2 0x23c616f88ef85b2 0xb1a31fc63f0025) (w 0x13a439f48f38a76 0x23de257844291eb 0x139a0cfc19f0025 0xa3c16f48f9887a)) (q (w 0x23f6237850c91f7 0xa3c19648ff85c2 0x240e245850a9203 0x10ea41cc839086d) (w 0x174c2fb49058792 0x1f4e20987d2920f 0xd22484c409086d 0x227c485c2c71016)))) (q (q (q (w 0x243636386cb0dbe 0x672487c07b0c45 0xa8426b85338a66 0x5cc40983ee9223) (w 0x24563d984369227 0x23640a9891782e6 0x3dc0b949198852 0x247614784ea9237)) (q (w 0x247e1c1837908d5 0x2486163881b02ed 0xc9a404c8090689 0x11e4266492382ca) (w 0x209421d49258a4a 0x1332494c3f1124f 0xd24283825908de 0xaec192492b85f2))) (q (q (w 0x1ecc21d492d8562 0xf04498c175125f 0x1eb4283493380fa 0x20523d6c471081e) (w 0x24d648d80f70812 0x24de217836f0801 0x12c445fc8bf04ad 0x1b403283b29273)) (q (w 0x24f60c1817e9277 0x139a2e8c9070ba1 0xa0c2744907851e 0x10ec427839e927f) (w 0xb1c40785c49283 0xb1c276893e901f 0x214c0bb493f8a0a 0x251614182c69287))))))) (q (q (q (q (q (q (w 0x5cc4a3c81b058d 0xfbc40981769293 0x253649781729297 0x5ca4a7c3bf0971) (w 0x25460828815902a 0x254e0e2847d08cd 0x15b24aac1eb03a9 0xb84404456d8c2a)) (q (w 0x255e18082dc8c2b 0x16a41aa49598386 0x161a4adc3bb0b53 0x24a22c3c4370f72) (w 0x174c2e247b981f2 0x163e2d2858e8b8b 0x25761fc803307f9 0x257e1d9802f0759))) (q (q (w 0x10d24b0c1050cf5 0x259625c89638ba2 0x243636588cd1219 0x12f24b3c58f0595) (w 0x100c21b4969877e 0xb6401881d492d7 0x4140b9496d85ae 0x25c6238845492df)) (q (w 0xfba4b9c1f305b9 0x142a4bac5cd0b82 0x16841a2497788f2 0xd562d3835492f3) (w 0x19022d3c7ab0a01 0x100c20783fd021a 0x3c42b1817692f7 0x213c21c45638b4a)))) (q (q (q (w 0x1f44bfc3a112fb 0x157c0ba49818782 0xe8c2dbc5b70bea 0x5a421345f580fa) (w 0x261607b89289307 0x1b6a4c3c105058d 0xd124c4c6d712e2 0x177a4c5c5070f46)) (q (w 0x1b6c4c4877f10b2 0x96423784c88bbf 0x26261ac877e90b3 0x20224c6c36f07f1) (w 0x1f40ba498f85f2 0x264e1ab83a29323 0xb5a4cac2e90691 0xaba4cbc2d90062))) (q (q (w 0x66c22142af81be 0xa660cc82988887 0x7620e8c19503a1 0x66c22241d9832a) (w 0xa5e0cc8296888b 0x84a107c197041d 0x65c1084213832e 0x75e0ca81d68423)) (q (w 0x85214ac1990529 0x6643f14215832e 0x236621488d88fc7 0x23223fec42f0ff9) (w 0x65444048c9813e 0x22660cb88989103 0x11d247bc19b11ed 0x113427844758892))))) (q (q (q (q (w 0xd861a5836089e3 0x11da1cac34d0729 0x64414244778892 0x6de0c681b6850b) (w 0x6ea1ebc34f07ad 0x6340dc41bb831a 0xd7e1a5835e8373 0x10fa1aec34b06b9)) (q (w 0x64c220443f8326 0x110621788e48327 0x256246ac43311a9 0x113448848e5822a) (w 0x8160c782049223 0x123dcc4090f71 0x14dc00245358a6a 0x14b629680048a6f))) (q (q (w 0x12297c52f0009 0x15940ce40058a62 0x15962b3819c8a63 0x6722b3c5690339) (w 0x181c2a8419d8ad6 0x154e2e985528aa3 0x15522a6c5a50a99 0x183c2eb45558b4a)) (q (w 0x15ae307856e8ad3 0x1592296c6110a59 0x180429745658c22 0x151e2f785468a5f) (w 0x159a002c5ef0009 0x17242a445678bde 0x15be2e485ac8a93 0xd5229ac5c90a69)))) (q (q (q (w 0x16642c243558b92 0x14de2cc85368b0b 0x4a0cac1950025 0x66c00941a38346) (w 0x62e0c580128337 0x4a0cbc1970025 0x68400941998332 0x166635980128343)) (q (w 0x4a2d2c6790025 0x1b0400945ad8d6a 0x174e35e80128b93 0x4a2ebc65d0025) (w 0x1ae400945ef8d8a 0x4e30f80128c03 0x6aa005c00b0355 0x440d5400f801e))) (q (q (w 0x6ae1a8843e8023 0x6aa0c9c3510325 0x111c0c941ab888e 0x10fe0c889108327) (w 0x752303c2cf0fc5 0xb416f460f8052 0x3c00581988c23 0x197619a83448c3f)) (q (w 0x23c233cc06b0421 0x842359c00901ce 0xcb435ac3270446 0x1af600680eb0d73) (w 0x12f2360c5a3068d 0x160a362c3470a7a 0x163c16345838a6a 0x16de2db83a48fc7)))))) (q (q (q (q (q (w 0x19ea488c4a70a4d 0x12b4293495982ea 0x14da4cdc6cf1333 0x26760bb810301fa) (w 0x8424cfc8710979 0x1e8c28349a180ce 0x2c34c49a38692 0x11aa4d2c00f0022)) (q (w 0x23e24d3c46f035a 0x117c16b48f98506 0x26a60e7869888bf 0x1a624d5c4910979) (w 0x131a4d6c11f024e 0x1ad448049af894e 0x3dc48946b5851e 0x26ce3c683449363))) (q (q (w 0x16ce25c85b3073d 0x6524dac0f907dd 0x179c23a49b7805a 0x102c30249b98aca) (w 0x26f6049817e9377 0x18124dfc5150db1 0x246c4d8855d09aa 0x1e842cd892a8c0b)) (q (w 0x1a624e0c55d0f16 0x1b724e1c16302be 0x14f425f49bf937e 0x3b435949c58692) (w 0x271e01784008d67 0xd824e4c82507d9 0x7a423a49cb803e 0x10c408983fc939b)))) (q (q (q (w 0x27462d185ba939f 0x11cc25f81e10a05 0x129c23d846488e7 0x44c1ff49d386d2) (w 0x275e15e814c93ab 0x272e1d089cb073d 0xd6c1f8801b0749 0x141c15284f093b3)) (q (w 0x13dc27349db8a02 0x15c00d853693bb 0xf5a00dc3a3073e 0x277e1f683f101a6) (w 0x34c1eb801b0b79 0x1412069c3ed07e2 0xe524e6c501139a 0x15e1d1839f00ae))) (q (q (w 0x10da4f0c5390bd1 0x27961a289e38fe6 0x26a24f3c04f0a51 0xb84237846b10da) (w 0x10ea4d4c5050a02 0x6c2d849e98fe2 0xabc0a6405780ae 0x27b62b981b893d7)) (q (w 0x119a4f7c4d507dd 0x5ca4f8c46d06fa 0x24324f9c0f10f96 0x4bc0c184a70506) (w 0x5f4293832d01e2 0xb843d7490d8302 0x1b6c27682d7077e 0x247448884e908c2))))) (q (q (q (q (w 0x25ba4fac527051e 0x54c0b2867b122a 0x6e414282ca93ef 0x2734282847305ca) (w 0x16042b983d707c6 0x1429a85bd0bd2 0xfc40aa839d0a6e 0x5cc0bb83ef13b2)) (q (w 0x213440b88710f42 0x173c2e687cb0b1e 0x41421b85d50b96 0x13c034890d0cf6) (w 0xe640378007001a 0x1b1c4fb8427071e 0xe6c34b86cd13ea 0x134443986d10dbe))) (q (q (w 0x146436489bf089e 0xc9a002c6d90cbe 0x27b21cec4e90a3e 0x55417680890a6a) (w 0xb1c0bb82cb02ae 0xa3c363810512de 0x1f2c2c7839d0506 0x106c33d84370baa)) (q (w 0x1a5c3668005085a 0x113c43986d10dbe 0x197c28c86c9137e 0xb844bc40058db2) (w 0x11841df82d713d2 0x244427386cb0db6 0xc9c197851f0a4e 0x25d421b43d7851e)))) (q (q (q (w 0x227c466834888e7 0x19ec0bd81830d96 0x3c407c81050c82 0x172c2d1881707de) (w 0x1b6c1df84350baa 0x107c1eb89110d8e 0x1b2400283d30832 0x1b4436f86d90a32)) (q (w 0x1b62002c9bf10e6 0x15ce36483d78a32 0x15ce2b984431239 0x13922c0c3351071) (w 0xe6403783290a3e 0x1b244fb84270886 0xe6c2b986c707ae 0x1b4443989bf000a))) (q (q (w 0x1b1c08283f08ae7 0xe742e5828f102e 0x19ec1eb86c9086e 0x21cc2b9842d0836) (w 0x1436b8359137e 0x173421b45738da2 0xf4c1f6890d8b82 0x1436b83590ae6)) (q (w 0xa5a002c8730da2 0xcb41948573855a 0x27361b583fe92f3 0x17fc225835313b5) (w 0x78415285390bda 0x12fc3d88507043a 0x173c2e688710f42 0x876238843512ca)))))))) (q (q (q (q (q (q (q (w 0x149a152c7fb02e5 0xbbc163444b8852 0x17b6141828f0d8e 0x13ac28d89af0885) (w 0x17542c785ed09d2 0xe1c0788641086e 0xfe420084130702 0x23640378328935f)) (q (w 0x13943eb851f02d2 0xdac1b4844309d6 0x100c4d749d987b2 0x10a436f89d907f2) (w 0x27d436349af87b2 0x13b43d888910dae 0x163c3d085ed09d2 0x10d432085d50b9a))) (q (q (w 0x1004201841301e2 0x177a2f6c3bf07f2 0x8744b28491091e 0x11c41df86970daa) (w 0x1b6210ec6db0dae 0xe3c2ef85b3091e 0x25ec34c816911b2 0xda436b8471043a)) (q (w 0xefc2f6835706d6 0x13441ec89af0db6 0x10a41eb86c9137e 0x139a002c0050dbe) (w 0xb6210ec4f70516 0xd641f643d781d2 0x177e1e983ec8b67 0xf842f6c0ed0d79)))) (q (q (q (w 0x1af614782d68d2f 0x53c0a880db01dd 0x54619f89a481b7 0x17fa36ac89f0691) (w 0x1436948918a72 0xb741558298800b 0x11fc232497b85be 0x27661bd8464935f)) (q (w 0x276e27c82ff0a19 0x27a619480e9052d 0xa3416f49ed864a 0x27de1dc892493eb) (w 0x12044fcc3030a21 0x190407c86c693f7 0x13aa4fec3030612 0x1fcc21d49ff87be))) (q (q (w 0x280e2e884389403 0xc9a502c4790885 0x5941944a07851e 0x19ec3f2833f1413) (w 0xb1c4fe8105134a 0xa0c155828f0d8e 0x149a4fec2e109e6 0x28362168a0b88c2)) (q (w 0x3dc363867b11f6 0x3c420b864101f2 0x139c27483d307de 0x172c2c7881713fa) (w 0x1b4427984030baa 0x146436484370822 0x100c36983870a1a 0x1b6400289bf09e6))))) (q (q (q (q (w 0x27f41c3850c941f 0x171c2c785190d92 0x139427383d307da 0x283c36b844306b2) (w 0x13cc36c84110da2 0x27f600289bf0806 0xd12507c42d02f9 0x2846170832f0fea)) (q (w 0x148c24f8a030971 0x1b4c1df86cb1422 0x13cc285846f0a1e 0x280e00289bf13fa) (w 0x542508c4a30a45 0x121436d41518566 0x27f4279850b1406 0x4a2002c005137e))) (q (q (w 0xdbc23249fd800e 0x23244ac4a03895a 0x270c4ac4a1380ea 0xfb41e9842702a6) (w 0xecc4af835700ea 0x24434c4959875a 0x144cd495f812e 0x26d620489b49337)) (q (w 0x26760ba81571339 0xfbc1f6802306bd 0x1eae3d584368047 0x270e133826b0a71) (w 0x139250ac10502ed 0x26642218a1787b2 0x1b7c27980050d9e 0x232441d4a19937e)))) (q (q (q (w 0xa3c36381050cf6 0x14641f786c901e2 0x139427383d301da 0x172c40b899b0886) (w 0x1b6427980050d9e 0x1b7c50c86d1086e 0x19ea464c9bf0da6 0x26b409283971232)) (q (w 0x246607880050d9e 0x24fa21ac3b90869 0x17342c787a1113e 0x10dc49fc6c70baa) (w 0xf6449b80f11232 0x1b3c4df88c90da6 0x59c5094919800a 0x258449f499b82a6))) (q (q (w 0x1f5c14780a50d8e 0x1b241ce80050d9e 0x11bc458493f8a32 0xb4310877d08d6) (w 0x24fc1ef869912be 0x25641da83971336 0x21c440b85d50f96 0x146436484ad0b9e)) (q (w 0x1436786d90b96 0xedc4cd84269163 0x1f6c4d38506927f 0xa0c14786c7113e) (w 0x26a432049598d96 0x13b4282889f05f2 0x12b449f839709d2 0x190636580050d9e)))))) (q (q (q (q (q (w 0x2f441c816f0cbd 0x257c50986210efa 0x188636583b700ea 0xf340e7877d0da9) (w 0x18841cb8699123e 0xee44ac864107be 0x15343e585a31162 0x17343d085d50b1e)) (q (w 0x146436484ad0d96 0xd9400286cf0db2 0x1b4421b80050d9e 0x232436d86d31232) (w 0xa3c44f4621937e 0x141c36484ed09ce 0x17343d085190f62 0x1b64221843708e2))) (q (q (w 0x1b4c46486210dae 0xff2310c6db137e 0x109a1eec3dd023e 0x142a320c3df02ce) (w 0x1884201865f88fe 0x1a6636f89bf09e6 0x146436481511175 0x139c15589a50fca)) (q (w 0x1b6434c844309ca 0x1b7c279850f1206 0x5463108403137e 0x21cc34cc3630ef1) (w 0x1884201815109fa 0x26fc36980050d9e 0x18861e588e282a3 0x1332364c79b0ba9)))) (q (q (q (w 0xcb2369c50d03e6 0x12a429346d58526 0x5460a880050d9e 0x54236bc35707e1) (w 0x1600286cf0856 0x22220a8c4070875 0xdcc23546cf86ae 0xe1c23246d9839e)) (q (w 0x169e2d3843a8db7 0x1204439c3090a21 0x12b41b289ae9113 0x22c62158526913f) (w 0x174425f48bb895a 0x27522e8c3c9120a 0x46c0bd48c98826 0x246607c82c891c7))) (q (q (w 0x142a49fc4f90a1d 0x3d449049598702 0x2586116852292bf 0x266e01880e70329) (w 0x269612a81cd0885 0xffa4d4c1230301 0x123c0c949ad86e2 0x834194448f89a6)) (q (w 0x10041d48426935f 0xbe437b43a987b6 0x27562ea8438937f 0xdc4509c7c307fd) (w 0x28661cb83b286e3 0x286e20782f913c9 0xd1250ec7950479 0x672178c33105e2))))) (q (q (q (q (w 0x109a198c25b04ba 0xab41964a1f82ca 0x1a72511c3291443 0x28960058011001e) (w 0xeda513c09504a9 0x75c12b4a298142 0xd412b4a2b9272 0x95444c8256945b)) (q (w 0x1e4607b87909133 0x13c2517c0a90769 0x213c1d048919122 0x28ce14983269463) (w 0x268e13084711345 0x1eee28387bb08b1 0x24434e4a3588e2 0x1f5c4ff4a37812e))) (q (q (w 0x139a51dc69d1473 0xc9251ec28b09ea 0x10da51fc32901d2 0x17f42784a418b96) (w 0x6b411f45fd8542 0x29161e583ac9487 0xa5a523c5411485 0x6b444b4a498562)) (q (w 0x292e232846d08de 0x2936072802b0331 0x602527c27110d5 0xcb2528c11d02be) (w 0x20341a44a5385a6 0x29560728198901b 0x13ac27282b10529 0x29661ec84ea94af)))) (q (q (q (w 0xf6427282b109d5 0x297610c888e94b7 0xf6452d829509d5 0x2986106897894bf) (w 0x95a531c1cb05b9 0x2032532c197032a 0x7c40e8480d85d2 0x21d2533c46508da)) (q (w 0xdbc5334875895a 0x7b414c82d894d3 0x29ae4bd81d5034e 0x6d60da81b1111d) (w 0x9fa536c2630c49 0x8ec13fc2cb03fe 0x2656130899494df 0xffa3cac7950475))) (q (q (w 0xb12538c38706fa 0x11b2539c59b100a 0x11a253ac02d005e 0xbc016844514e2) (w 0x29e6197889494ef 0x29ee090811b0fdd 0xe5c53ec3e11305 0x1c006812e94ff)) (q (w 0x2a0e27687b09503 0xb7416b812114a9 0x147c22184e6950b 0x1e1425683e1150f) (w 0x84400683971306 0x2a260b2832d0446 0x184a545c1b30ea5 0x8ea309c4a906ce))))))) (q (q (q (q (q (q (w 0x29443a4a8d835a 0x2a462798906951f 0x186a549c485098d 0x18aa54ac07f0116) (w 0x2a5654a868500f6 0x12fa54bc3590745 0xefc4b24a998786 0x2a2e54586ea92cb)) (q (w 0x1e42518ca310875 0x4141f74a9b86b2 0x1a140ac8666953b 0x5643384a9f8dfa) (w 0x2192338c7090d22 0x4144904aa181ea 0x2a961df83a09547 0x12ec1df82610e21))) (q (q (w 0x22c34044b98972 0x136422a4aa78e22 0x205c2ee84d987da 0x2c2e44aa986b2) (w 0x2c3504aab801e 0x28c0bf4aad801e 0x57c4174aaf821e 0x65c0ca8250905f)) (q (w 0x26da558c00f0016 0x2ace129825100ca 0x2292556c0111559 0x28fc55948a58866) (w 0x2ac60088ab0956b 0x81c55acab50651 0x2c00785a4956f 0x443524ab98022)))) (q (q (q (w 0x81c106800b1577 0x2c0078aba957b 0x72408a82de9577 0x2b0605186a4957f) (w 0x602561c4ab04a1 0x2b02562c10902ba 0x5140bf4ac1813a 0x14124e7c431139e)) (q (w 0x2a40ea4ac78f56 0x22960bf88a51593 0x1a92564c02d1591 0xc9a565c15d02c2) (w 0x109a566c32d0446 0xdcc01b4acf81da 0x1c641ac871295a3 0x2b56159832495a7))) (q (q (w 0x2b5e0f981ed04a1 0x11b24dec1831379 0xcfc4f64ad986ae 0x84425584a495b7) (w 0x293a56ec7e50a46 0xca2527c4a30956 0x11a256fc207117a 0xaac56a4ae1888a)) (q (w 0x7cc0f6824e95ab 0xf041e4873c95c7 0xf6408889ce95cb 0x2455f80a30532) (w 0x23dc27349cf85fa 0x2ba61e487ac95cf 0xe82575c4a710dd 0x2740094aed909a))))) (q (q (q (q (w 0x187a577c0a30132 0x602578c63504de 0x2bd60918af38146 0x21fc5284af78862) (w 0x59457b819707b6 0xb7a43fc20d0862 0xf0421d4a518392 0x234049884095ef)) (q (w 0xa5c1934af9824a 0x19c1944afb9116 0x110a57ec16102fa 0xa5c1964aff894e) (w 0x5f452683269603 0x2c0e2798522949b 0x2932582c3590dcd 0x1a446c4a4d95fa))) (q (q (w 0x2c260778146960f 0xc92585c10f0086 0x3ac2744b0d867a 0x12942914b0f9466) (w 0xff44ae81289623 0x29d40e682549627 0x2c560df8a2694eb 0x6fc58bc095049d)) (q (w 0xc412a4b1984e6 0x29542928b1b8056 0x143a58ec2dd05ae 0xc9a58fc50d070e) (w 0xac415d892d00d6 0x2c8e1df84389643 0x2c9612a80670425 0x7cc0f681a515ae)))) (q (q (q (w 0x2ca623884ba964f 0x9ec55c4b2b84c2 0x6401e4b2d84f2 0x2cbe1e080bf0746) (w 0x1322461c4a71185 0x1a1a598c479094e 0x14541ac86930ef2 0x10e42e5884d0746)) (q (w 0x19ec347868d152a 0x21ac29284ab094e 0x1a3a599c6890d0a 0x213411e83a10936) (w 0x10e42ea85cb0a82 0x964138867b152a 0xe041dc84a31666 0xf2c342868906f2))) (q (q (w 0x145c3494b3387a2 0x2cde28c868e966b 0xcf42914b398cfe 0x19e44454b3b89f2) (w 0x1334255850d15aa 0x1a4a33cc4f9090a 0x130c4ac4b3d8a2a 0x1b2636484368987)) (q (w 0x143420182e10d02 0x131434484f90a16 0x2cec261867904b2 0x13cc59e467989f2) (w 0x2d06481868f167f 0x1a1c0d9858f1231 0x104433d868d0baa 0x133425584a7086e)))))) (q (q (q (q (q (w 0xc0c0f9863d0cfa 0x1a2424382e10612 0x143233dc3810806 0x2d04347867b167e) (w 0x1454347467b890e 0x19ec55c49198d26 0x13e428546798cf2 0x19e633c8b388cf7)) (q (w 0x119a59fc2590f35 0x1fe411f4b418902 0x2d0e14489dc8ff3 0xec2599cb330995) (w 0x1a521d7c3af0a4a 0xec620184070a22 0x19125a2c4a90999 0x190a5a3c70d0816))) (q (q (w 0x193a5a4c6f70816 0x1d6a5a5c4070816 0x2d2e5a586590812 0x2d363a1840f0c99) (w 0x6525a7c40f0c79 0x1d3a5a8c15f02c6 0x1cca5a6cb4b169a 0xfe25a9c64b0812)) (q (w 0x10243294b5586fa 0x10243ac4b578eaa 0x110c2754b598cae 0x2d76033825096b7) (w 0xb7416b80e50531 0x2d7e20387208533 0x24a25aecb5d04a9 0x83452a4b6186b2)))) (q (q (q (w 0x149a5b1c3270652 0xefc3734b65895e 0x18c0394b678de6 0x2dae04586e696d3) (w 0x1de25b6c3bf0875 0x49453d47798852 0x1f6621887d894f7 0x2a3a46ec42f11b9)) (q (w 0x10bc4c64a8f8866 0x21562538854931b 0x187a310c42f0c41 0x135c2fe461f8022) (w 0x17f608789bc89af 0x2942417c42d105d 0x10bc34c49bd824e 0x294629288d68d33))) (q (q (w 0x28aa5b7c4091309 0x10c44644a2b8962 0x29a62568a689193 0x2c2a452c4331149) (w 0x23dc4d24b0b834e 0xea621583a8934b 0x6d25b8c42b0f09 0xac53b41b5831a)) (q (w 0x2a262158a8894ef 0x2be05780070161 0x2c609680090261 0x2c3a096c4a90c41) (w 0x3453041318526 0x29860048b0a8c43 0x29da1b8c42f06e1 0x89c2524a778852))))) (q (q (q (q (w 0xf0403f83a29617 0xac4e34b0f86b2 0x2176257885c938f 0x2dce30c83c10ccd) (w 0x9525bac35908b1 0xa4416f4b77835a 0x238a5bccac10236 0x149a1ebc11b07ae)) (q (w 0x4440bd48e3885a 0x27864f0847696f7 0x184a5bec46109cd 0x7240ca4b7f814a) (w 0xf0c39a4b81950a 0x29c2954b838c5e 0x11c43bb4b858962 0x11c43b84b878ed2))) (q (q (w 0x445324b898eca 0x3c00885ee9717 0x138c2134b8d8016 0x128c5994b8f888a) (w 0x2e4608c82d89667 0xc925c9c4fb1421 0x1c41194b95844e 0x3c008819a80e3)) (q (w 0xa1c30f4b978016 0x2e6e00881949733 0x2e7631c83c30e7d 0x1ba22cbc5670b2d) (w 0x11c42814b499692 0x59c5678326973f 0x2e862158426959f 0x14da4aec3d912b9)))) (q (q (q (w 0xfca5d1c15702aa 0x9dc1294ba58b8a 0xa3c1924ba78956 0x1af401882d89753) (w 0x2e6416c4bab851e 0xc3a5d6c0310386 0xadc2734baf826a 0x2ece27d85229763)) (q (w 0x11aa5dac4fb1621 0x2ede22188f706ea 0xb725dcc35907e5 0x14425ddc02d0056) (w 0x95a5dec3830702 0x8b45d94bbf8392 0x98c30d4bc1976a 0x2f160e582d69787))) (q (q (w 0xb6416e81c51731 0x2f260e289f0978f 0x2aca5e5c3b90745 0xd643424bcd82ce) (w 0x34e1ac80d2979f 0x14425e8c42f0a4d 0x3e444b4bd392d6 0xc9a44bc2ef0816)) (q (w 0x1bc46c4bd5867a 0x20041a14bd780d6 0x2f6e2f684e897b3 0x264253ac52514e9) (w 0x18025eec3c10ff6 0x2f7e008800f0016 0x2f8618081bd05b9 0x65a5f1c207147d))))))))) (q (q (q (q (q (q (q (q (w 0x1aa25f2c0110016 0x2f9e008800f0016 0x2fa639c81b30dcd 0x2fae28a84370eb1) (w 0x24d25f6c4f30a19 0x3b443e4bef86b2 0x1c610a807097e3 0x1c1a10ac07f0e7d)) (q (w 0x2fd628b8bf38a2a 0x2fde08280f50c99 0x3c008800b0d61 0x19fc07b86fe97f3) (w 0x3dc3744bfb8c8a 0x4a5fbcbf70c86 0x20dc11e4bfd801e 0x2aae0088aaa906f))) (q (q (w 0x1daa5ffc1b310d1 0x235a600c6f70366 0x30162148c0387b2 0x301e1be83870ef1) (w 0x30261bc83810ef1 0x302e591808b0f69 0xb22606c08b0749 0x15452e4c0f820a)) (q (w 0x115a02ac23f0476 0x13b447c44d389a6 0x236c28187db08ae 0xd1a47cc7a10a76) (w 0xba41a24c1184c2 0x2eb65d682dc9827 0x30560868117032d 0x305e28b84f70eb1)))) (q (q (q (w 0xaec59087990329 0xadc16b82d90062 0x22c4344c198562 0x307628b87589837) (w 0x6a459082111259 0x2192590cc170e02 0x1d0a60bc25f00f6 0x10b42148689020a)) (q (w 0x16162c285fe983f 0x1df6467877d0e39 0x233e183830917cd 0x2652610c28f09d1) (w 0x842611c2e9116a 0x6a44734c2591ee 0x309e0df825491cf 0xd12614c97d073d))) (q (q (w 0x29340bd4c2b85f2 0x2eb608a8bac949b 0x20b2616c9c30bfd 0xb72617c26f04e6) (w 0x6ea618c1cf022a 0x30ce11d823d003a 0x1d3261ac0210371 0x3c447d4c378a2a)) (q (w 0x14c42b58c329873 0x3c19f88349867 0x30f603a83b49877 0x5f261fc09710e9) (w 0x2543f74c418132 0x311628b874c9887 0x94a433c08f10cd 0x22c0ba4c478142))))) (q (q (q (q (w 0x72412a4c498d0e 0xe5c4cd4c4b814e 0x28660488a18989b 0x2d02627c4790a19) (w 0x9c44164b418382 0x9b454c4c5184ea 0x314e0d682ca9533 0x94262ac07504a9)) (q (w 0x4042944c57835a 0x24961e8892498b3 0x143a62dc7f10871 0x317e2798c5d882e) (w 0x318637f85190e91 0x21aa631c40d0b51 0x10642744c658a42 0x2fb4502884898cf))) (q (q (w 0x31a63c58174940b 0xc663c5831902e5 0x5cc2ae831311e5 0xc642cd48f3862e) (w 0x31b62b5853098d7 0x121c637c4170a21 0x12ac2934c718612 0x31d628d850a98e7)) (q (w 0x31de242886f10d6 0x2fb263cc3bf0f59 0xb0c0bb4c7b8902 0x316607d8c5898fb) (w 0x230a63fc2590479 0x14d2640c4a7123e 0x1a1a641c0870102 0xf7c14a4c8597ee)))) (q (q (q (w 0x1f4411e4c8789ca 0xf4424284cc9913 0x1ea452182dc9917 0xd1c3f5859b01e2) (w 0x9ec13c882c9487 0x2d7458d8a54991b 0x323e0e58a6305ae 0x324615b82b30a45)) (q (w 0x20b258ecb5d1639 0x1fba649c2fd0602 0xe1c5f64c958216 0x100c4754c979066) (w 0x32661e888c291d7 0x13c264dc0f10299 0xf96281850707ca 0x11ec64ec3d10999))) (q (q (w 0x20cc201883888f7 0xc1423f8c6e993f 0x328e20188329943 0x329615682b305ad) (w 0x27fa653cc830661 0x3c416e49ff8522 0x32ae17583449953 0x61a656c25f1071)) (q (w 0x160c1424caf885a 0x32c621587408b07 0x8f2659c25f1151 0x1a123e7c3470f9e) (w 0x1fc450a843b0782 0x32d62cd85a10f16 0xca42ea832f0d81 0x1ed421d46c18876)))))) (q (q (q (q (q (w 0x7fc0d68238996f 0x54c078832905ba 0xd1c0ba8177065e 0x8e62d185410f96) (w 0x303a65cc1c91639 0x65416f4cbb9036 0x2e64008800b001e 0x101c1e08740997b)) (q (w 0x1a7265fc4370872 0x1fc421b4cc1811e 0x331621586e69987 0x40c07e81570a69) (w 0x56a663c17702ea 0x32c20adc52f0aae 0xcb2297ca150116 0x1f44120455782d2))) (q (q (w 0x32c60ff87d182ee 0xb6419681ad01e2 0xf4c6104cc985ae 0x8bc11383289997) (w 0x33361dc80c2845f 0x21a2667c5150ee1 0x1e340ba4cd180f6 0x289424386f299a7)) (q (w 0x188c1e08cc499ab 0xd2c1a783f2998b 0x8dc12a800499af 0x8de12c8075035a) (w 0x3560c880d50b05 0x160e3c584031481 0xb9c520c2690691 0x4144a3896e99b3)))) (q (q (q (w 0xcee2cb833a928f 0x1faa2cbc0a11271 0x1240614cdb80f6 0x337e0828c0a99bb) (w 0x322c39d86f10eda 0x33861038221000a 0x532671c3591145 0xb8c2984ce5808e)) (q (w 0x175411b896699cf 0x143c20184371072 0x12674c2830562 0xd044764ceb95be) (w 0x2240ad4ced8abe 0x205c54e4cef8106 0x33ce216867c99e3 0x22c4908ced1429))) (q (q (w 0x160c50a4ced820a 0x4141588ce90a1e 0x6b402c824099d3 0x33de053825699eb) (w 0x314a66dc25f19b5 0x314e19682510506 0x18ea67cc407086d 0x33ee65f8437080e)) (q (w 0x2dce33a8b7302a1 0x2b9431583bf0c6d 0x33f61f583a295cb 0x10dc1e484070ee9) (w 0x12045fc4cff8872 0x340e240846a9a03 0x32fa682c2371429 0x3e445b4cbf8856))))) (q (q (q (q (w 0x9bc1294d0785d2 0x2dac33e4d09840e 0x342e0458aa296d7 0x26fe44e89bf0c85) (w 0x234644e88d10c8d 0xfa45fb80f90c79 0x343e04581769a1b 0x6f412a4d1181ee)) (q (w 0x25cc12a4d1384e6 0x3c5f24973837a 0x13e4183850e97cb 0xabc072814c9a2b) (w 0x11c1848833052e 0x345430f8d179a2a 0x21244818b969a33 0x98441c4d1b89e6))) (q (q (w 0xc9441a81969a3b 0xcf45fc4d1f932e 0x14f425d4d21867e 0x348e19c819c8a7b) (w 0x15d41a382f705e6 0x9ec30f4d2584c2 0xb8443b4d2784f2 0x34a612f85a30472)) (q (w 0xd22695c2a101a9 0x14942d187cb1a0a 0xc0417e8cbc9a0b 0x2e5619f8b949a5b) (w 0x306619e8c190a45 0x20e2696cd2d05b1 0x34c61308d2f865e 0x148c699c4ed158d)))) (q (q (q (w 0x34de13087569a6b 0x89c69cc41b0651 0x204c50a4d3b867e 0x129269fca9d1a7b) (w 0x187c0a2850d090e 0x13cc1458d3b1a32 0x6a411389e89a83 0x341088a3e93d3)) (q (w 0x27a458884f9052e 0x105c68c4d438a42 0x35046a184a31a8b 0x2c0c19f8d449a8f) (w 0x163c6828c0e9a93 0x10e428a85d50dea 0x30c0a683b905c2 0x89467084170092))) (q (q (w 0x149419f83290442 0x1cec28a873e99c3 0x2cc6708d449a97 0x340b380df01ca) (w 0x2cec6a482970012 0x2ce21581871a8e 0x2e5c0a28c7b0885 0x13a42118bd51a36)) (q (w 0x5165ca84f31092 0x31ee19288350421 0x1db4670c5150ee5 0x2f7c28a85c89a37) (w 0xc2461d80110016 0x31ec19e851d18ba 0x2cc0a28c3b972a 0x351620d832698bb))))))) (q (q (q (q (q (q (w 0x1bc2633c4f318cd 0x285455284bd0922 0x21c46a5808b077e 0x166c2cf878b109a) (w 0x13226a3c261068e 0x3536292848704f6 0x2f7c6a7c5151555 0x351c68d8d4d1aa3)) (q (w 0x11ac20186d69a8f 0x6cc39c88890902 0xcb40ff823b035a 0x2f9c082896f02a6) (w 0x10ea36bc5250dce 0xefc0bb83a307d6 0x205c3f886d70116 0x16843c587a9109a))) (q (q (w 0x1b5e13083470b36 0x354e5f38d4d0e79 0xcbc19f8c671a8d 0x2cc62e8b3b1a8a) (w 0x2ce2158005030e 0x2fb469d84811575 0x145438d4c5d8516 0x31746aac71f1a8f)) (q (w 0xb2c17081b30e32 0x14ec08282831546 0x31763718a150aba 0x2a9c62e81451aa9) (w 0x355e6a48d5498bb 0x31746ab8c671aa9 0x10ac00281870166 0x2fb469d8d008167)))) (q (q (q (w 0x14543aa4c5d8516 0x317662e8d018eb2 0x1d4c62e8d491a01 0x2a8c16582e10366) (w 0x157429d8c1f0506 0x1cd404586eb142a 0x31740a28d0098bb 0xd1c6a68d36828b)) (q (w 0x5146a2832f1a42 0x28543c5859b18ba 0x1c5439a86eb0116 0x10ac00281870166) (w 0x51619f89e88167 0x35040a286791a85 0x5146a48918828b 0x27a63f88b22828b))) (q (q (w 0x9841df84bd0bee 0x2e5433c86910bef 0x11bc1d84b95893e 0x1fc41d8c4bf0876) (w 0xd1c2cf85a110e2 0x1a441848261077e 0xcbc19f86791572 0x5145ca8b3b1a8a)) (q (w 0x2cc34486810d0a 0x2ce002842b030e 0xca40ff88370871 0x97c03f8894828b) (w 0x2ce21680b2906f 0x8bc194822110d5 0x2e5620d8525067e 0x32b262ec4171a29))))) (q (q (q (q (w 0xbac3114cad865e 0x1fcc6594d378c76 0xd1412f8d368fe7 0x13b447a4d41868e) (w 0x2a7428283d309b6 0x341414185c70c1a 0x101c2c382c9058e 0x1b9c3a0810505d6)) (q (w 0x14bc34a44db8d0a 0x267c2af452f8dee 0x1dd42978261077e 0xefc3fa857491eb) (w 0x267c6858690933f 0x1ea411e4d0585d6 0x22c13083bf09fe 0xa0c682867d0de6))) (q (q (w 0x3416194832703fe 0x3412685c08b1429 0x10b447a841b0a42 0x11f40fe48f5893e) (w 0x6b4600804704f6 0xb1c1658b8d05c2 0x350e37b82830516 0x139c12c847b0885)) (q (w 0x31ec197851d0fd6 0x14ec28a87771a86 0x14bc04581050aba 0x149437b86950ee2) (w 0x350e251842d000a 0xf442ea8b3f0185 0x18403384370092 0xbac20d83290422)))) (q (q (q (w 0x150463f4b3f880e 0x1241e885d50186 0x8440308067086e 0x22c20d832903fe) (w 0x10b40028b3f0cfa 0x342c5964b3f880e 0x10ec23783b9099a 0x1e2c3d087f10a0e)) (q (w 0xd142cd859d0b42 0x2cb6203852505d6 0x2cfa63fc5150de9 0x23d42518d430a42) (w 0x23d6216800509b6 0x1bdc34a8cdf0ee9 0x101c17589e499bf 0x350e68e86f29a17))) (q (q (w 0x106c682832f1a16 0x10b426d8cdf080e 0xb2c64c8c0099bf 0x341637b8d450506) (w 0xee423e8a970ed5 0x2e3412c84cb0992 0xcbc19f833d0fd6 0x157c29d87f71a0a)) (q (w 0x14bc04581050aba 0x10b429286f70d2a 0xcbc19e8b2c8a5f 0x341620382eb1a6a) (w 0x1e8411e88590a01 0x17542e681ff0a82 0x106c27684370652 0x2a5a42cc5250a46)))))) (q (q (q (q (q (w 0x10ec37785cb109a 0x132c26483b908fa 0xcf4512827b1a6b 0x19f40458859067e) (w 0x136c29784071a0a 0x1429288f519be 0x101c48a4d57885a 0x1b8c6adca151ab3)) (q (w 0x355c3408aa70e42 0x35126abc42d000a 0x1e2c2cd8345065e 0x4144908a150506) (w 0x1cd437588270116 0x61c6ab86890e2a 0x1421580b3085a 0x355e62f8d4a8167))) (q (q (w 0x2e6463d4d5d860a 0x346a6afcc71172a 0x5d42af88710972 0x11bc63744b98116) (w 0x54c5d489190972 0x127c182822f044e 0x25a613089688973 0x187a25cc4b90949)) (q (w 0x12e2637c28718e2 0x35760028d5d1abe 0x50c16e81f11979 0xcf428e850f0a1a) (w 0x35761828d5d067e 0x2e6408a820b14a9 0x1444024848b029a 0xca40778305082e)))) (q (q (q (w 0x21b46afcd450836 0x352a6b0cb3b060a 0xc146a98261193e 0x23ac21d4c9f9676) (w 0x168443887f1097e 0x9841df83470b3e 0xc7c4cb85d291d7 0xa3c68d4d5382d2)) (q (w 0x22c6a98cc91ac7 0x354e182886d0d22 0x3c6b2c19505ad 0x354c6a68b990016) (w 0xcbc19f8c9f11d6 0x21b46ae8b3b1ac2 0x1c7a64fc005060a 0x89c38d8ba90a2a))) (q (q (w 0x359e1478d549abb 0xc145d64d69906a 0x2eb46b486a4975b 0x35ae182886d1aba) (w 0x100c23789650e39 0x2aec287850d18e2 0x35ac19f833d0a3a 0x332228ec305093e)) (q (w 0x2eb435281691ace 0x2a9c28e8d61067e 0x21b464f86810e22 0x340228ec005060a) (w 0x1ac441a8c9f851e 0x2eb6182886d175a 0x21b45d681a91abd 0x9845214bad860a))))) (q (q (q (q (w 0xcbc6908c710eae 0x1c5439a808b175a 0xc140c3851d0d12 0x147621580050166) (w 0x2eb6388807f0c4d 0x2eca28ec42d0a39 0xc9c30f828f045e 0x18026b5c33f1abf)) (q (w 0x24746b6c5c90a2a 0xf440614d6f8336 0x9ec03080671ae3 0x8bc0238bb50422) (w 0xa3c1438bb31abe 0x35ce20d8329064e 0x5a418f89971add 0xf4c4ba4d758846))) (q (q (w 0x110c1dc891d0876 0x71403080670186 0x2f9c354840703d6 0x22c66449758e82) (w 0x1a341dc8b609aef 0x19c0f581c50186 0x169455c840700c2 0x4fc4ba8d770d2a)) (q (w 0x2eac16c832d01e2 0x25d6436828f0d7a 0x1d925b0cccf0eed 0xd64667c7690a2a) (w 0x8e42ea843a9af3 0x101c68d8261077e 0x22c29084c916c2 0x7c421685251232)))) (q (q (q (w 0xcfc16e8cbd03d6 0x13543b44d7b867a 0x14041f883ef06b2 0x7f42378b61080e) (w 0x157412c87a10b82 0x246404581770fd6 0x35f629284451792 0x3c409f82d31732)) (q (w 0xcbc2168d4b1af6 0x35dc48c4d7f867e 0x35d44ba8d7f1a96 0x146b9833f067a) (w 0x2eca6bfc86d085a 0x2eac1438b991aba 0x35a435288e5132e 0x25d46aa4d5d90da))) (q (q (w 0x357419f833d1aea 0x61c002842b1afe 0x2cc436842d0a3a 0x357620d8d5e92eb) (w 0x35c26bfc1a9034a 0x1840338bb504f6 0x20d40b4828f0652 0x2fe402388e50d62)) (q (w 0xb6409e82be8d63 0x35fc35882871642 0x327c6bb413d90da 0x1cd409e82bf9aea) (w 0x10ac43689750d12 0x14740c380b3000a 0xcfc65e413d885a 0x50418082fd1aba)))))))) (q (q (q (q (q (q (q (w 0x2ce059851d027a 0x3ba09ec1a51ad5 0x10a43a140dd81ba 0x187c5f2832c8a3b) (w 0x21dc63e823e8d63 0x97c2d185410f96 0x2c861e089d512eb 0x31f663884a317f1)) (q (w 0x20b22a1c5430b35 0x35ae62e8c71172a 0x404161854100a9 0x10e460585d501f6) (w 0xb8c1738347077e 0x9841df899f0fea 0x1a1c6b5874b00ab 0x1aac38987330dd2))) (q (q (w 0x10a4161c7250e8a 0x21aa28ec51d0306 0x35c629284a304f2 0x6aa2a1c5430691) (w 0x134424e83e508a2 0x157414b85eb0f42 0x5d42db8a3f0ab6 0x13c0ab83930422)) (q (w 0x14e42b48c590bfe 0x40407d82050a62 0x22c63d82831242 0xeec63141ab800a) (w 0x10e421b8ba308a3 0x1e2c3f88175093b 0xd142adc59b0b42 0x248408081ab066e)))) (q (q (q (w 0x127c3a48c7b0506 0x1d1439286ab0dd2 0x14045854304b6 0x21aa0d5c82d03b6) (w 0x32340d585698a4a 0x1ba402a874b1ae2 0x143a287250d56 0x17ae10883288357)) (q (w 0x248462c841b009e 0xa6c2988c7b0506 0x150c12d81ab04ba 0x1c9402a874b1ae2) (w 0x22c37486ab0e8a 0x114421b41ab800a 0x40424e44518872 0x1e2c3f8817702ea))) (q (q (w 0xcbc1a2859b0b42 0x1a1c334808b0356 0x1ccc374874f103e 0x1d1435587430e26) (w 0xd120d5c0050e4a 0x16243ed449d866e 0x10a40d545898482 0x1465781830a3a)) (q (w 0x51228ec0b30856 0x23ac130832f0836 0x22c6b5874b077e 0x1d0c38987330d0e) (w 0xc1405980050856 0x10a465781830a3a 0x175452382dc98c7 0x14e42ea8450948f))))) (q (q (q (q (w 0x150c17082f70472 0x22c19783370672 0x1ea4010823e991b 0xd1c3f5859b0ab6) (w 0x30da2adc08b191a 0x30de3a48c7b051e 0x1d34646c5150e91 0x33246bfc28f1ad7)) (q (w 0x239443687ef02d2 0x30dc19e882d0602 0x156c130874b1ae2 0x19a435587450e4a) (w 0x140c186870116 0x1c4c399874f195e 0x2cc28e842b0e86 0x2e6469640b398c6))) (q (q (w 0x2ce21480b28a3b 0x23b261bc10519b5 0x19fa476c55f062a 0xf043fd4c63885a) (w 0x1c0437e8625142a 0x34b60b88a950dc2 0x97c66d83150479 0x157c28c85790c6a)) (q (w 0x5c454a8105142a 0x360e28c86f09b03 0x34b66308d2d1b02 0x318c6c2c42d166d) (w 0x2cc002842b1a5a 0x361e21686889a5b 0x1fe60d987f9152d 0xb84382847917a5)))) (q (q (q (w 0x2f4e43488650366 0x6cc21c89f70e09 0x2f4c12c8341181e 0x1bec34f80550e12) (w 0x157429d81050e06 0x22c50a878b0b96 0x10e4202895a80ab 0x9741718539086e)) (q (w 0x1543f5834504b6 0x28543c5859b0b96 0x1bec381808b020a 0x1b8437e867f0d3e) (w 0x27de28c873a80ab 0x2f4e18a831319d9 0xd644a88ca30edd 0x1db449287649947))) (q (q (w 0xb8433781591946 0x1fac1a2825904c2 0x145c3c5859b17a6 0x27dc0458a150a32) (w 0x2ccc33c4925820a 0x149412c82610d22 0x24964928b369947 0x1402a8d899b06)) (q (w 0x24943804d8b8306 0x60c0028d8b0dd6 0x2cc630842b1a5a 0x101c65a8cb29b17) (w 0x2a5434a861b0d12 0x2a7406c843e996b 0x9743d085c10a0a 0x2194551855d04b6)))))) (q (q (q (q (q (w 0x22c20382eb142a 0x363608286fd0e1a 0x166c1a282eb0ee1 0x28545e985190f16) (w 0x2f4e6c684db0116 0x2a8c47983191119 0x1cd441387010116 0x5d218cc10517a6)) (q (w 0x22c0ac888d922a 0x1b9c37088230cc2 0x2ce463083190dd6 0x362c69681830856) (w 0x1c6a18cc0b3000a 0xc645e9c6f90a32 0x291c21d43198166 0x1c2a523c4030286))) (q (q (w 0x291c28784f317e6 0x1fc1e0825f060a 0x189418c842b0dfa 0x256a523c0b3000a) (w 0x14fc2dc83a3133a 0x8fc60d857b07d6 0x1c224adc4050116 0x256c12c82611916)) (q (w 0x20cc68a8299035a 0xc1400285250806 0x256e38186fb0d3e 0xcdc19c81df0b25) (w 0x16841a38349047e 0x6b45ba45938af6 0x11bc23c82990e0a 0xc1428888331a2a)))) (q (q (q (w 0x164c1308709082e 0xa664ad8cc30bc6 0x1a7c27e82c1026a 0x19fc04586630e06) (w 0x10ac37e80050306 0xc640598c61148e 0x145c62f873e92b7 0x317c430499d860a)) (q (w 0x26740458a430a2e 0x22c4fb4861860a 0x5d42c18832933b 0x20ca2c1c6710ee6) (w 0x172c3b7830512d6 0x564337496b8f16 0x14644b58a4782ea 0x14215899d0a2e))) (q (q (w 0x256c6c2895b0632 0x25ae28c875492b7 0x2cc4ad8bf38e02 0x166c18d8c6892b7) (w 0x331a634c347112a 0x1ed421b4cc78f96 0xb840d682dd01e2 0x2f2a3dac349047e)) (q (w 0x172c2668359109a 0x10dc2f3846f08ea 0xcdc1a085650a0e 0x22c661860b0a4a) (w 0x96c1308259080e 0x331c2ea434184ba 0xd141798331086e 0x1ed413087090682))))) (q (q (q (q (w 0x198c66185a10af6 0x1c0c37e84070116 0x1ed6386869f0df6 0xc5c0ba4bcb98c2) (w 0x146431a48ed91da 0x34b628c866e998f 0x14643b84d85866a 0x113422485009b17)) (q (w 0x14646ac8a469b1f 0x145e5899d1b16 0x256c18c80b318c2 0xc660598bf30856) (w 0x2cda4adc42d0d09 0xc646318caf0306 0x2ce0598bd30166 0xd240d682e105b9))) (q (q (w 0x10a40594319847e 0x1ec12f8a428167 0xd542028436948f 0xb9c3fd819d078e) (w 0x305c2ea83370672 0x2854082897519b6 0x2a5431586670dce 0x1ccc39186a70e6e)) (q (w 0x14215897582e2 0x15140f3803c9797 0x55c081852d0176 0x5dc2a1815502de) (w 0x152c29f832f02ea 0x13f41828593148e 0x1c8c39982c1026a 0x1412f87370d4e)))) (q (q (q (w 0x199c69485d5197e 0x10ac3998a950c56 0xf600281711796 0x14c205dc80b181d) (w 0x2ec1a441e78672 0x1e8e3d185748a8b 0x352a405c42b1aad 0x106c11783271a92)) (q (w 0x10ac40588cf067e 0x106c3e7480b807a 0x1ccc40584da919f 0xca226dc1710856) (w 0x2b42405c33f0416 0xfc08a8097039e 0x2f2e157814695a3 0x32be01f8115132e))) (q (q (w 0x32fe0078b9917a9 0xc1417e833f1ab9 0x4544728caf0a3a 0x5a40b386a88a3b) (w 0x352c1478c66995f 0x21e2633c42b09b6 0xa3c35e832d03d6 0x2f9c0238d4b10f3)) (q (w 0x319c6b9880b067a 0x1474657886d0d52 0x10ac059803d09b6 0xbf409e8be698cf) (w 0x32bc63383050602 0xf426d842b0a3a 0x30dc31d403d8166 0xbac55144db8dee))))))) (q (q (q (q (q (q (w 0x120424387668a3b 0x30de0d681b303fa 0x98461b827f0481 0x15e42cd87cf04b2) (w 0x15742af878b0a76 0x4a13fc105142a 0x40c314861d13ce 0x5d40bb8b2f01a2)) (q (w 0x16542a5853f0a8e 0xa8c17d857b0b22 0x150c44a823d0b76 0x8e6160808b0472) (w 0x10e217dc08b1485 0x15ec67687f1198a 0x151e045823d112a 0x151c12c8c771199))) (q (q (w 0xc9c194828303fe 0x28922a5c0050a4a 0x41419682ad067e 0xcbc44a87eb03fe) (w 0x2c0088bfc8b23 0x164412f833d067e 0x14045841b0a96 0x9fc1c485108023)) (q (w 0x97c4668623090e 0xa0c0ff85468a97 0x330a2a3c3270652 0x4144268cc519fa) (w 0xd1c3f5859b0b42 0x106c2a58547065e 0x46002808b0022 0xa0c12f8aa30c45)))) (q (q (q (w 0x28522a5c3270a86 0x97c2cd86230f16 0x152c1978591068a 0x4417083090836) (w 0x1ba2008c0050116 0x22c008862d1642 0x346a008c03d000a 0x187c1178b031916)) (q (w 0x98467483270a4a 0x41467687eb04b2 0xc9c141808b0a4a 0x1bc22a5c32903fe) (w 0x28941178b0318fe 0x152e2a58c5d0b23 0x9840d68cd503f9 0x15ec2c9824104b2))) (q (q (w 0x198468b84031986 0x11c13f86ed0d36 0x22c09a81a7034a 0xca40ff832709fa) (w 0xcfc358454b8a96 0x2fb414b4595867a 0x51c13080e519aa 0x100c66182af0b26)) (q (w 0x13f404581351a32 0x1ac6330869b0dda 0x33546a68bed1875 0x9fc35886d70de6) (w 0xcf419f8595008e 0x2cc20d854b065e 0xf41cd80050116 0x2a8c2c840118022))))) (q (q (q (q (w 0x165404583270506 0xb8418383090836 0xb0c01e80050022 0x1401e839b02e2) (w 0x9fe65584da8023 0x1e2c2e5839b19f5 0x14045815302ea 0x337c682852e8587)) (q (w 0xe6c002817111ea 0x136c411843689b7 0x5d43c585cb0586 0xf4002808b02a6) (w 0xd0431d42c38022 0x97c466861d0c62 0x172c3e7827f16e6 0x157c3c585790b36))) (q (q (w 0x14045839b142a 0x97c656854684ff 0x1413f86231046 0x96469a859484ff) (w 0x23d43e78cdf10b2 0x1bdc66185a10af6 0xb0c13f84db1046 0xe6c002808b0a4a)) (q (w 0x18b213fc011007a 0x9fc37481ab1642 0x22c1cd81710022 0x164a008c005007a) (w 0x4c0c5859904be 0xa45e5418b8bae 0x6ae08a899705ba 0x5a40ba853f0315)))) (q (q (q (w 0x202c6b6418b82a6 0xb0e63888cc84ff 0x1409a81db0472 0x8e6182886d09fa) (w 0x8e213fc86d04fd 0x9fc5cc832903fe 0xc140028d77051e 0xcbc16182fa8473)) (q (w 0xa3c13f8b990472 0x22c09a818b1aee 0x13f4160803d000a 0x4418281ab10da) (w 0x5a46b7418b8166 0x31ba11cc86d0846 0x5c46b084b9045e 0x141828d770736))) (q (q (w 0x23ac6388d52845f 0x8e4117832f0b2a 0x2cc18281ab0316 0x440b8803d000a) (w 0x17542b181468317 0x357c67d82af009a 0x35dc143808b0736 0x145431a422f800a)) (q (w 0xcbc52382398c72 0x146bb828f045e 0x2e640238d7c845f 0xcbc6bd80f105a6) (w 0xa1c09e822f1ae6 0x140b88d77051e 0xbf42ca8d5e845f 0x62c20d822f0602)))))) (q (q (q (q (q (w 0x62e008803d0166 0x984475832f0289 0x20b4638874b077e 0x5a46bb82871016) (w 0xc1443681ab0fde 0x35fc6bb41458116 0x35c464941ab8836 0x97c3a5862d0356)) (q (w 0x5143a7855b04c2 0x1c943a286ab0cd2 0x2cc01e80110316 0xcbc1194011800a) (w 0x172428b86a0807b 0x122c30f896c828b 0x345428883051942 0x35920c5c305082e))) (q (q (w 0x7bc16e41ab8332 0x1b9c4928974845f 0x17d2119c1710dfa 0x56466d893307d6) (w 0x19843118cc5066a 0x8cc02a8d891b02 0x318400281710856 0x316c2c940558022)) (q (w 0x1894331825f0782 0xb0434f87030dfa 0x21aa119c171152a 0x62e0c585250946) (w 0x8cc4308259119a 0x8ce27e8005026a 0x1bf4331808b0531 0x13f409a869f0e06)))) (q (q (q (w 0x8ce00282330582 0x62c13081710b05 0x218412c899d0a2e 0x154182842b0466) (w 0x1560088c61000a 0x22da0c5cd8d0dc1 0xbac479834518d6 0x360c08285190ee2)) (q (w 0x3184002842b0316 0x8ce2ea84368317 0x3f416e8cf50a69 0x5d40bb80f10206) (w 0xcc411985410f96 0x22c20382e105e6 0x146c587b484ff 0x22c4768c688533))) (q (q (w 0xbee00289f70587 0x1d74203827f13c9 0x361428c86b70e56 0x1ed414c82fb13ee) (w 0x318402a818b0856 0x4621480050022 0x69c14382fd12d9 0x62e14f80d480ab)) (q (w 0x15a213fc3011991 0x964130875718fa 0x84214ccc5d119e 0x1d5c41a83251ae2) (w 0x14742ba862f0506 0xa643ad88271966 0x166c2af8579000a 0x443758a150f16))))) (q (q (q (q (w 0x347a14cc0050116 0x18ba17dc86d193e 0x98412f87571ae2 0xc0417e854317f2) (w 0x4414c82fb05c2 0x348214cc0050116 0x1d5c1a2882718e2 0x1fac3c582610b36)) (q (w 0x22c3758105142a 0x21b415f42fb865e 0xa6417d8d210602 0x1d0c002842b0e6a) (w 0x460088bf30022 0x14940fd81ed08cd 0x4621480108533 0x27c215fc42b12b5))) (q (q (w 0x3c10842fb8a4a 0x2c0c69d8b1118e2 0xd0669c8c5d09e6 0x1a5420382eb0d91) (w 0x1a3c1a08b3c87d7 0xd06679868707d6 0xd021f5c49b0741 0x148a1a0c011085a)) (q (w 0x318a25ccbb30562 0x2cf21a0c0110682 0xa3c6a244db851e 0x66a28ec68f167a) (w 0x1472297c443039e 0xd046318011085a 0xafa1a0c4290022 0x328c5998695167e)))) (q (q (q (w 0x98434882590a4a 0x1476343825f0c36 0x34e426881701a5 0x141a0851d0cfd) (w 0x6cc5ba451d8022 0xbac20385068a87 0x1476216851c8a8f 0x2ccc34784db18f5)) (q (w 0x964292867f0d22 0xd0428e842d04c2 0xd062148011000a 0x136e37382eb0e81) (w 0x21c43f883090761 0x342c2cf85a10d2a 0x1a4434283bf068e 0x10b4343867d1572))) (q (q (w 0xcfc19e832f0856 0xcfc21686788763 0x1a545968cb48a3b 0x152e343867d0d0a) (w 0xec4215851d085a 0xcf41978011000a 0x147620389e48763 0x156e130842d0d21)) (q (w 0x152a2b1c42d1945 0x174039454b8856 0x152a02ec0c9018e 0xec42ad8563085a) (w 0xcbc0088005067a 0x10a41a0801118c6 0x1a4447586848763 0x2ae418086790856)))))))))) (q (q (q (w 0x176023805c8a97 0xefc30d869104f6 0xafc21d83b90782 0x156e1a385a10fe2) (w 0x11c6ba88791231 0x101c2ad825f0c36 0x21b42d2854b0d2a 0x1a1c55c830111ca)) (q (w 0x10b419f833d065e 0xd040598011000a 0x10a40088c630762 0x2cc0088b368167) (w 0x7bc30740b3885a 0x2cc0088d868683 0x2ce117814e8023 0xf4c117cba50b19))) (w 0x13cc14184e50596 0x3b19092 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,98967590600839),(7,98967590600843),(8,122607224692801),(9,657604719695413264),(13,8296332496021207130562548075782162),(17,103375185313602399407587406),(30,8707655931444491026493),(42,8486344547654174097561),(43,55497418957532510145617503549334413330),(46,62870636648586718225834129),(56,584364524919202901947090862218),(87,927837191354318991),(88,963870386419859607),(89,65288783485260751829147798),(93,11843201539279130247199),(105,68623707732133345900019043124610875426),(106,282270278373146871828672757766),(109,7969822201140747640968),(110,12080865429),(150,132505581248714),(152,1099011912359174291),(158,9150427334307650838682),(162,1089973374204067974),(168,1585333595798167632),(173,163425615864559321056148537350),(197,282270278483854357868694290438),(201,194621209395299),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(213,828762946549137542),(218,2089335797133173826439968242941962),(219,10846928735012546469894),(220,10847144907794660253702),(221,10847144912192706764806),(232,819750800968704134),(233,1035927981531660455),(234,1035923583082487942),(235,1035927981128999046),(236,1035927981531652230),(243,960671696029296936800586317853),(258,2170465435547780508135207559380998),(263,102266259734699),(264,95669055742090),(265,102266125508746),(266,8929151935873978343439),(270,133605830910133),(279,1400667318371532822),(281,28991823960),(283,130845172359183),(284,16241524752),(318,131953275027600),(319,3793263735740675484445119581773838),(322,11289920815357093109778),(330,837769598330101906),(331,1089971177462849682),(332,1040455773703315625),(338,436893146400636950),(343,1466517),(348,12684796050),(351,14965915678),(353,2914878330060702867487),(376,1441187618846318617),(381,127008761438374),(396,792372905794208187097280798734),(408,122105197422654854925770786),(413,247606446115881701997610811420),(416,126455515504777),(426,1824012830304206914),(430,1468220762757849094),(431,1468229558850871302),(432,1468229559387742214),(440,8781618566815152193671),(458,1486246156249423882),(462,1094490170722762906),(468,7933032281490435760271),(471,936862535504150670),(472,616567590145981138593024098326),(491,8191183131674529751187),(494,8966117537701804040339),(498,113652751966364216383176756),(501,12322906970383876186126),(522,1121523864993988761),(538,193528073035864),(543,4316799350066922192914),(544,968389382498336903),(545,1884387),(546,1982691),(549,1949911),(552,123323420653510604347793474),(559,8597223194669492920498),(569,436897548205703190),(570,1621357445551800360),(571,1621361843598311464),(573,1085498367583584401),(583,194621410746467),(590,1441187618644992029),(592,95665095319569),(604,1117025764334076083),(609,1121530463809020113),(617,13208395741161340067878),(619,222109201236019),(620,886468435529128895567408848966),(621,9150512902143969075257),(632,1675403390463148084),(639,124523824041332732282282032),(654,4464548962834684805176),(660,14351864145614343323654),(661,71939277558301695017074823),(662,14499438098204019736582),(663,1022417731935420554),(664,14315123789751604543522),(665,2312442300355490579888528234397714),(666,14942159955973048975366),(667,15089733908562725388294),(668,15089887040847405711394),(669,3449143),(670,1445717610041507888),(671,3514655),(672,3547439),(673,108202698242195238399959087),(674,26296534905579585715617823),(675,113643491624268673533354039),(676,3318025),(678,3547409),(680,3449113),(681,3514649),(682,3547417),(683,102816283967627),(684,828762948495417479),(688,136345884762167),(690,14499591230488700059682),(691,14794739135668052885538),(692,132506990665904),(693,3186983),(694,1860035030454681622),(695,3318087),(697,1089975025887764626),(698,1441214007528063023),(700,3481903),(702,1544801200426909752),(703,3186995),(704,3579064702804949336093),(706,3055923),(707,20871651416),(708,299601136580997818180438376462),(711,3547447),(714,103916399558810),(715,932341341543014539),(721,3547457),(722,711649014735487006),(723,4464634540575601393744),(724,1837523629186318402),(726,1035908187906162790),(729,12618036865563303231567),(731,2914918868503522131982),(732,3514703),(735,8191142586633432547467),(736,3449175),(738,3514711),(740,1089951383434608754),(744,4169432588351825117201),(745,1080944184179867760),(750,3383655),(751,1540347076943732806),(752,3481959),(757,6936818040514165293194),(758,116011027513491),(759,1116972981198831736),(761,7932928701997742473352),(763,4169450602749730758703),(766,999886538719502471),(768,80273610948714),(770,299616249371394748043229347865),(771,837771247530205330),(772,36574286156398625823326246),(776,824256598411174023),(777,1085489569879670919),(778,6825840306605026451516),(783,98968060395688),(784,8929066404873044705419),(799,684627416971264024),(800,1094496768799236243),(814,1441187618846343197),(815,136905574113496),(822,1035930179480633371),(824,1080966175754420251),(828,1121528809910419486),(829,136904768684213),(843,1089988771729334446),(844,133605160050895),(846,819735405792378934),(848,837749804301860922),(850,80273610948672),(852,927821796849270862),(854,64684431147823790921138262),(857,1035943925054292115),(858,8965959893570152513674),(860,842270998531358858),(862,1094477526137757862),(864,463040959722099916802475171888),(866,4169450593402942357552),(871,8781650092012006416455),(873,75264635367617004037603497),(874,1094477525197996179),(876,8781695141206782566535),(877,1071983720075567302),(956,133605160050886),(957,783705507583754289),(958,1080959577744613423),(959,12322934001327489499206),(960,196819561537603),(961,196819561537571),(962,1071978770998050958),(963,9150233644884560453681),(964,11142049619144025038865),(965,3383583),(966,2629919),(967,176473696845846),(968,3247018808625449869326),(969,1117019159009239136),(970,1445681871819456550),(971,1117024659184681049),(972,846779546229465235),(973,238048629948464),(974,157784281120816),(975,102816283074587),(976,3449209),(977,1697919186288181295),(978,1445722008624889912),(979,4464634540573453647920),(980,3383599),(981,25300836440),(982,36574175471427284195803161),(983,4464634536726706651192),(984,13872496542763753201752),(985,2892063),(987,3088695),(988,3579060207452397428761),(989,36573843430029008950460454),(990,8855473062466563088465),(991,8855148803293056737310),(992,4464634531777360625712),(993,8781650097513927590030),(994,1508768004556062768),(995,1094475876802936979),(996,2810191),(997,3547423),(998,11142297321521979711530),(1000,1734183115005848895502),(1001,999917328065044615),(1002,11142315338119512449038),(1003,1094477525801844870),(1004,968374535870169230),(1005,11437526296992653131814),(1006,122060220801174),(1007,166578092195854),(1008,1288059732078305294),(1009,1950089428668399638),(1010,16375980203),(1011,8781695141208057634991),(1012,136905506832562),(1013,2398346971950243561486),(1014,8191286710067912761498),(1015,963850593868234838),(1016,3514721),(1017,13023946287331674546193),(1018,21542740048),(1019,3481935),(1020,255041945181199821217651351566),(1021,19261038672),(1022,1040449725382910154),(1023,8781690611216795689130),(1024,1445681871819423758),(1025,131396874534958),(1026,3383607),(1027,36574286156372784414244886),(1028,4464634531777360658488),(1030,2398324453952576495638),(1031,1544765462205054998),(1032,1292563883072208918),(1033,2810143),(1034,3247018808625449877526),(1035,3383639),(1036,3088727),(1037,2547999),(1038,1292563332980850710),(1039,1117010367546572857),(1040,1040432131183337622),(1041,1117010367546597430),(1042,2892119),(1043,136351656443961),(1044,8781582520977380950175),(1045,103366643761291),(1046,963869287847886934),(1047,87971601784979),(1048,8191196629828960985235),(1049,136905506881720),(1051,2914878330610391531537),(1052,436897546729127984),(1053,999901932284985486),(1054,999917878961684627),(1055,716152614697943104),(1056,824241204979908742),(1057,8191196638075298168971),(1058,932341340804694166),(1059,14899863727),(1060,136905506963634),(1061,2398346971951317434382),(1062,3383631),(1063,2892111),(1064,136905507012824),(1065,2744607),(1066,1085494517078286505),(1067,2941271),(1069,1044962120432017583),(1070,1040432130981970062),(1071,1035930175722233917),(1073,13208413754460270542886),(1074,2398328957551734079502),(1075,8781492448984833335435),(1076,1771099121151404851214),(1077,132507124990128),(1078,842274297670213779),(1079,132507124834480),(1080,3481969),(1081,1121523865060974745),(1082,8523395675534191083655),(1083,1441187618644942865),(1085,136351858475181),(1086,999914579822854282),(1087,968376735967305887),(1088,1035929631336022183),(1089,64987400553562886739443847),(1090,8191322758108935299222),(1091,103366643761203),(1092,1121523315305160857),(1093,102816753819802),(1094,436897544447148046),(1095,2028404384168011861222355525255174),(1096,289712427268365146958739079202),(1097,136346555850807),(1098,2398346971951317467150),(1099,4464580488031405129753),(1100,8781487944834846146698),(1101,11806758478171301486648),(1102,1116976274834137143),(1103,136904701657295),(1104,13872496542762075086873),(1105,13208332681418425950255),(1106,69520872336584250657857686),(1107,36572404372303933834919974),(1108,1441218405574565936),(1109,927784408285929501),(1110,927803650880184337),(1111,13872496541113814548536),(1112,1949903),(1113,711635265403674654),(1114,1445686270402904086),(1115,2398346976349900914710),(1116,8191322758108935299219),(1117,1892559),(1118,1071960626908471438),(1119,1071952929991499918),(1120,114912857956504),(1121,132506990731472),(1122,102816283967647),(1123,1693488158186602552),(1124,118210788843673),(1125,1693481561116835896),(1126,1080959577744744497),(1128,136349642858551),(1129,8191106557286322126983),(1130,932336942758183047),(1131,122060220809366),(1132,133605092835482),(1133,3449191),(1134,1040449725315760270),(1135,999917328870465671),(1136,8191291231262544814215),(1137,1949855),(1138,100616656593031),(1139,136351858401432),(1140,13872496542762007986201),(1143,69519986937908557633470598),(1144,8486326530506415587462),(1147,16040878255),(1148,8539496118570289373311757392994342),(1149,1094477526070509718),(1150,136905573728361),(1151,136905573081145),(1152,1094477526070542490),(1153,136905573990569),(1154,1585329197751664657),(1155,1099011914909311159),(1156,193520556761113),(1157,2398328961401300058134),(1158,23019135064),(1159,6715263390866586460175),(1160,16175128798),(1161,3247018815222519644182),(1162,19261038680),(1163,436897544447148054),(1164,16241639454),(1165,1288077324264357913),(1166,1094498968359362743),(1167,130857387565222),(1168,2066283061724846407694),(1169,103366643826847),(1171,188572754444368),(1172,3579064714900986707990),(1173,7626978365444732941555844298317849),(1174,134702725243050),(1175,157786428866640),(1176,3579064711049407315982),(1177,3579064710499651502097),(1178,3579060201952221806617),(1179,1040449725517127830),(1180,932341341543014542),(1181,8781650092566124912779),(1182,8191070525190499868814),(1183,136903694680245),(1184,3579064711052628934726),(1185,184170278207502),(1186,1396214294534086678),(1187,3209985700644520189978),(1188,2066283061724846440470),(1189,3247018815222519611406),(1190,3579064711049407315990),(1191,13577312604388730871887),(1192,3247018808627060531226),(1193,8892402627248079167657),(1194,1035925232752582790),(1195,824251651682672790),(1196,136905574121681),(1198,1094496769738989703),(1199,2066283061724846432270),(1200,134153036505261),(1201,202866405605456),(1202,4169450606599229603919),(1203,1950088878576943126),(1204,111225344855148633803726895),(1205,786491),(1206,8486331036855090659496),(1207,1288077325875011610),(1208,13208413754460270772294),(1209,8781474434036165427342),(1211,1121530463808970968),(1212,8929066404872709161106),(1213,8929061901822569136274),(1214,22482264144),(1215,436893149622255630),(1216,436892599530545169),(1217,999914579554689163),(1218,29319698144468883111927833),(1219,11437373169657520209951),(1220,100949475365906288218857546),(1221,4464580488581832212536),(1222,1040450275608510671),(1223,4464634531777360658457),(1224,1288072926217846801),(1225,1504311682318065678),(1226,11806425149669825175577),(1227,101167352135815),(1228,15503966415),(1229,116009685147786),(1231,4169401053257285435439),(1232,95669055742095),(1233,36574175471422335386845231),(1234,1022413884181561479),(1235,1071983718195601447),(1236,8191322730068435910791),(1237,13577312603837364265008),(1238,8191327264457945694343),(1239,846779546028163211),(1240,3247018815222519644185),(1241,157784281153592),(1242,12618009843415447429145),(1243,91819019985034),(1244,277330306866276245182980882466),(1245,15532703509395867631641),(1246,968374537145409671),(1247,1116992773347090489),(1248,710650429112027053534472577049),(1249,123616834470152191827386402),(1250,4169432579004432842800),(1251,999917328870269063),(1252,1589819052812550214),(1253,100957333674372041076760650),(1254,999917878961684615),(1255,532370438769445160685529145479),(1256,2744641),(1257,132506655146199),(1258,28991823952),(1259,74054676273597726984421512),(1260,1071984270166999257),(1261,136904768413877),(1262,133605830860978),(1263,103375628089503363965288518),(1264,297137347494842329581366870050),(1265,21542740056),(1266,436897546729127992),(1267,14352192925980401221638),(1268,235852828254287),(1269,7969822200590522040456),(1270,8929070911221921120426),(1271,12618099930801560543254),(1272,130857387704486),(1273,238054401105946),(1274,842273746773524627),(1275,13825065019),(1276,1121523865061089449),(1277,1121523315305275561),(1278,6715326495144419672203),(1279,133605830877331),(1280,176478126538832),(1281,1044962122311327951),(1282,1121529914052772018),(1283,1094478076094898330),(1284,103366643761311),(1285,127008828539047),(1286,127008828088479),(1287,87971601793166),(1288,134156593365165),(1289,71939277589826895562850446),(1290,1288077325875011598),(1291,134156727894231),(1292,8781650092566124830859),(1293,544988885588344857),(1294,1445681871819456526),(1295,999914579554689183),(1296,851283146058317978),(1297,102816485294234),(1298,819754099772031030),(1299,8781442908838572466311),(1300,71939277553795349765021835),(1301,69520872399639044158505094),(1302,8781546491630270398599),(1303,71939277558301698171461791),(1304,3579064711052628934670),(1305,1094478076094660755),(1306,36574175471422335722389542),(1307,7637771781922016583734),(1308,8966135536152831148166),(1309,73450582312183234219262006),(1310,1121529913046163637),(1311,103366643761299),(1312,1441187618644893713),(1314,8892402622299001929926),(1316,1103514961828012178),(1317,4827785482278861670450123736801302),(1318,8191201148272062488730),(1319,16174669997),(1320,131406069645462),(1321,6899906535768877908119),(1322,98416425255046),(1323,8966135548799832473746),(1324,133605831139506),(1325,133605831139509),(1326,16616688737389691836617105506075492358),(1327,8966135551548611543186),(1328,6789163015433742393479),(1329,1040432681274695830),(1330,8781438389294415822982),(1331,71939609680754869359984774),(1332,69823804979453883109982342),(1333,599232499111764944048062873734),(1334,6862837375892594237487),(1335,6288294749438710112992674367979542),(1336,128108004565142),(1337,1445686270402904102),(1338,8523413698176957669511),(1339,1089998117846245511),(1340,6973162020229423120398),(1341,824246153117778006),(1342,73148203404935175592886411),(1343,73148203404937924371955851),(1344,963870386017198219),(1345,13873054991866326212696),(1346,828762947891486858),(1347,133606099361970),(1348,529900905699019345577358123150),(1349,1035927976296177703),(1350,1360178899908419626),(1351,1040445877024710791),(1352,1121529913046163639),(1353,1121528814340243664),(1354,927828394320977935),(1355,12322888959833724805134),(1356,13577312602188029632529),(1357,31133086873890274500878350),(1358,12617969311018801094687),(1359,927843788423544859),(1360,19647110851798349423779854),(1361,3209985700644520189966),(1362,12322934001327489499150),(1363,927828388952268815),(1364,124825834094778407486939215),(1365,1089970077414260850),(1366,837768498281513018),(1367,8191142586633432539271),(1368,8781460923787441963176),(1369,8781442908838840983698),(1370,8781496958631842013354),(1371,8781496958631842013357),(1372,810742502202261534),(1373,98967590600768),(1374,6899893027719043416128),(1375,824256600088977543),(1376,788217355763310656),(1377,1085464278964977830),(1378,8191196629278802469006),(1379,544999333096521784),(1380,8486434611399444652175),(1381,842260551895662656),(1382,102816283992218),(1383,999910180568653971),(1384,8523328107792261324935),(1385,1035945567341568064),(1386,102816753819818),(1387,1071958427885191337),(1388,1071983720075149383),(1389,8929066404873380405418),(1390,1099009713335787658),(1391,8781492448434943377550),(1392,1089998668676251814),(1393,833262149740863630),(1394,1080977169931051089),(1395,1099011915781652655),(1396,36574175471427282584936465),(1397,132506655072432),(1398,1860030631871332366),(1399,788217355763310608),(1400,445712520104100278015999426576),(1401,8191142586083341156487),(1402,8191322738864864575623),(1403,1585320401054588945),(1404,7932924197847889485967),(1405,73146948904731627220058258),(1406,8191201148272062488715),(1407,16175194339),(1408,73146911988722732079726738),(1409,136905507045564),(1410,7600878270131204579382),(1411,1094492917286953099),(1412,55617229250799540561395848),(1413,16108069035),(1414,102816485359786),(1415,100949106403997718168330257),(1416,134156526256300),(1417,549710667370013839713662861458),(1418,8781442908838773792903),(1419,6494042137350181625991),(1420,788223404620783751),(1421,1071953480082710663),(1422,71939314343690258917744806),(1423,16712106168),(1425,193521630584911),(1426,71937949248595609076981926),(1427,1071958978312134825),(1428,13577348635934797389872),(1429,111225640025577860217970735),(1432,1121528814205984944),(1434,133051510644766),(1436,12483543070),(1437,136905036882101),(1440,9187550532427431927977),(1441,133605830877365),(1442,1085495067505451184),(1443,9150422813659485626426),(1444,9150548930945954291766),(1445,136349643120727),(1446,136353804386393),(1447,5829855740962542395422),(1448,91819892498566),(1449,7896134288640320413774),(1450,1049460773465284818),(1451,83569997979735),(1452,1089954680358510679),(1453,133606099534002),(1454,1071953480082833547),(1455,1116946039875231808),(1456,16644980856),(1457,6936818041062713122950),(1458,15503966383),(1459,8855364996965891448886),(1460,13624508557),(1461,7600878300365559554063),(1462,1585329197751664719),(1463,3579060207452397232153),(1464,130855776895118),(1467,1071953480082636839),(1468,73448995838140904985714752),(1469,8191178615430451511449),(1470,9003105614086855344295),(1471,1085489569879810183),(1472,6789226074074862731402),(1473,927820695659610193),(1474,8191291231260732743815),(1475,9150675058121249792105),(1476,1117019159009247337),(1477,589313866818858806467603021958),(1478,1116991675178483832),(1479,1022439174761242778),(1480,968375087236792473),(1481,9150675064173530349741),(1482,132506117955757),(1483,124806650757288),(1484,842273747646120104),(1485,6641602578041531351174),(1486,8929151952371149840465),(1487,13872496542763753201720),(1488,115462614106266),(1489,123615100178952994481725446),(1491,1085463728873414798),(1492,1094478076094898346),(1493,1094477526137757831),(1494,927820692370874383),(1495,1116994424494424089),(1496,1094498966681591986),(1497,1117025764334076084),(1498,9150675063623774535852),(1499,8560311685525890449543),(1500,12618036865013211848726),(1501,101167351849095),(1502,16711819448),(1503,8781474434036232470663),(1504,9150675063623774535857),(1505,5829819707764255350814),(1506,1040432681274720431),(1507,8523238036351483216022),(1508,1071983720075288745),(1510,8781492448984833540251),(1511,7600770183740147687454),(1512,15973671119),(1513,1523776),(1514,102816485359770),(1515,133605092581515),(1516,19647258430254539801411598),(1517,9003105585495996219539),(1518,436892596644823057),(1519,98967590600810),(1520,824254950418882710),(1521,846779546028318867),(1522,98967590625448),(1523,927840490828922958),(1524,8486430115490425069607),(1525,193530287710296),(1526,136905507012792),(1527,31133418915283601272815641),(1528,8191282208666905895050),(1529,1523808),(1530,1523827),(1531,963870386016215063),(1533,7896044219949998620695),(1535,31131869213123432016953358),(1536,9150620988537844391975),(1537,133605562704022),(1538,16309215382),(1539,16309362903),(1540,16309215441),(1541,4169401053256077271062),(1542,12322780866295170981919),(1543,11437373169657520111647),(1544,1441214007528095791),(1545,1441187618913443865),(1546,968367938397724810),(1547,2398328957001978265617),(1548,129754922934453),(1549,2914801762269296582678),(1550,16241131579),(1551,122601989398551),(1552,1099011913835569335),(1553,34154552728568326877552662),(1554,1076485117055426698),(1555,8781442908838773768327),(1556,436893149622255686),(1557,1441218405574606873),(1558,112736502093620529255030818),(1559,7896017208799139078230),(1560,1040432681274515591),(1561,411078048925814595148352666896638757109794),(1562,10847144907794660253719),(1564,1094477526070509591),(1566,8781650092566125264911),(1567,8523395675534191108231),(1568,8191142586633432547473),(1569,64683988367413728976650326),(1570,133055268962363),(1571,8781582520977380950155),(1572,86446092020525559106101274),(1573,8781582524825738797191),(1574,950373334453117079),(1575,1121530463808970936),(1576,8892294512816187367510),(1577,6288136293114493781555763174891542),(1578,1071953480082833423),(1579,1071953480082866215),(1580,117570471175457090184601610),(1582,16711590041),(1583,136905506619545),(1584,14362820694),(1586,132507124605104),(1590,10884029392041627942946),(1592,136905372278937),(1593,16175055023),(1594,136905104359640),(1596,36574175471427284128694297),(1597,846779546229653676),(1600,132506990731430),(1601,122406174417886809864421391),(1602,7896026205551489368087),(1603,73753441132027985081565363),(1604,1292559484488859662),(1606,14362239062),(1607,8781690611767021273263),(1608,15839207605),(1610,64684283546847403920375894),(1611,16712097976),(1612,132506990731409),(1613,7969822186296535220247),(1614,1085498367650693265),(1615,102816619585632),(1616,136904701304985),(1618,103916131229862),(1619,16616688747293212372292601788047179791),(1620,101167352037399),(1621,1441218405574606903),(1624,6308998163283954548750),(1625,11806461178466844139537),(1627,3579064711049407283214),(1628,71939314343690258917744775),(1629,10588822942266880737311),(1630,6899906541266771706006),(1631,6899906536868456644747),(1632,55012581810496695578968118),(1633,28790497368),(1635,9664159760),(1637,1099011912292032595),(1638,6493907013966452818001),(1639,16242229350),(1640,1771099121151404851217),(1641,176473696845838),(1643,188022327369750),(1644,1441187618577784849),(1645,2398346971400487747601),(1646,7674638252319962153100),(1648,133057014005867),(1649,108202661326189092844003375),(1650,65288783422201560281809041),(1651,960671696029278924051612762146),(1653,8781492447334156582958),(1655,1602473784304346536324238242103311),(1656,15237406969485557424159),(1657,122607760752670),(1659,8781582520427289559175),(1660,193522167455831),(1663,12987624852547017826321),(1664,1982560),(1665,9187550532425552830630),(1667,3210026235790281293849),(1668,8781492448434943303822),(1669,4464548962834684805175),(1670,6715326495140123959319),(1671,1288072927291629590),(1672,10551929466763308425241),(1673,8781474434036165386382),(1674,136903694655641),(1677,16242311280),(1678,4169401058205087793199),(1680,103916399558752),(1681,1000285777286429105597358293021),(1682,8194885798074592952549515871928349),(1683,1085466478256726161),(1685,289712426013869455805281026054),(1686,483356),(1687,851233661793083440),(1688,6973378219952323436591),(1689,1103448435669532728),(1691,9150404794861318774800),(1692,122608164495530),(1693,130307094700205),(1694,1544782504635129870),(1695,3247018815224130297870),(1696,96723215973965195295293487),(1697,594266228560839700384045252655),(1698,122608164495538),(1699,942144),(1701,16242032718),(1703,1089970077414260843),(1704,133052987965608),(1706,1982528),(1709,4464548962834013478926),(1713,1080966727188504688),(1715,102816619585600),(1716,846779546564911168),(1717,16242098262),(1718,133050705985670),(1720,132506117841041),(1724,1089997559499972679),(1729,12214296630),(1733,16643981371),(1735,206716307021912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c842038d3d07e1 0x2a9c0828ad30762 0x10a421587130e22 0x1c6c22185150e3e) (w 0x1b2c38c81b30d02 0x44371842d0e2a 0x152e20c84e48763 0x145438f855b89e6)) (q (w 0xc2455d45638022 0x160e62e8c4f172a 0x16462148a150e25 0xd5c12089a7129d) (w 0x2a941d1849b0922 0x157c43885790fee 0x160c38e83bf0b22 0x111427985190df2))) (q (q (w 0x1b8c38a85250ac6 0x1c4438d83b10d02 0x44365842d154e 0x10a46ad87128763) (w 0x1b8c38a83b10e42 0x1b2c2168aa70d02 0xa0c16543b18022 0xec621583b08ac7)) (q (w 0x2a9a2c1c1ad15b1 0x1be22c8c6cb085a 0x145438f85191522 0x44221871b0762) (w 0x4f413f8aba8b27 0x154147891d0846 0x10b434085190df2 0x110c28a871f0b22)))) (q (q (q (w 0x1b2c38d85930762 0x355202ac42b0022 0x7142ca413d8022 0x1be435e8d6902d2) (w 0x30c408586a50a32 0xa3c28c86f884ff 0xec409e827f05b2 0x156008871b00aa)) (q (w 0x1be4147833f1a89 0xbf455d8d550a32 0x1c6c1d880550602 0x8845f240118022) (w 0x4f628c8bde80ab 0x14643b7427f955a 0x18d21d8cbf50e16 0x18922c8c765161e))) (q (q (w 0x164428c8705161e 0x164e4fb86fc8b23 0x8f22cacd8b0e19 0x172c2a0884d07d6) (w 0x2f0c34843eb8baa 0x175e15d84e68b33 0x360c37045f5855a 0x1c24101876c8c1f)) (q (w 0x4644f58b908d63 0x1bf4045867e8d93 0x1c2e53687088daf 0xb5c4cb810b0329) (w 0x13dc58847b585b2 0xefc49747cf8352 0x192c20787409017 0x216617f893e906b))))) (q (q (q (q (w 0x1c62430cae50875 0xefc3cb487988e2 0x1e5e21b8439106a 0x1c22467c61f1091) (w 0x23ea475c76d0a32 0x12b422148ed8056 0x23d60458a9a91e7 0x249638285190ec9)) (q (w 0x54c0b987b30f2d 0x22c54f47b3884e 0x100249fc17702e6 0x1b6c1ff446388c6) (w 0x24dc1b784e3129f 0x25d6230844292b7 0x265e08f81270335 0x267639f83c10c71))) (q (q (w 0x1ff24a7c36f129d 0x1b6c1c1898d189a 0xdbe4f8836f1406 0x1acc4bd803514d5) (w 0x1ff61df8cb68db7 0x26362e583c115d9 0x269e007800b1735 0x172a4b0c9611621)) (q (w 0x27ae1df843b1552 0x119a4fbc2630ba1 0x8f2233c1c503ee 0xe5c0d547df8fbe) (w 0x1954204874a9407 0x291e5ab87489487 0x5f2535cb7d11c5 0x2a12536c08d02c6)))) (q (q (q (w 0x1d02542c1ab039e 0x18e2554c63b00fe 0x27c0c04215842a 0x8c6118807295b3) (w 0x257206ec2bd01b9 0x10cc5bf42bd8852 0x1df611a877c92bb 0x34324a9c4a712a5)) (q (w 0x10cc5174aed8582 0x1f9e25787e6945f 0x33da23dc4a708f5 0x14944b94b218962) (w 0x2cb62928cb892e7 0x1e62536c42d14d9 0x12bc647479981ca 0x2c762928b1c965f))) (q (q (w 0x2e4a4f0c44913c1 0xa4c5ed4b338352 0x253e217894e966f 0x28ba59ec4210651) (w 0x10bc4ad4a2f8962 0x2cfe1e083a092b7 0x29f25b9c3c1152d 0x46c0cb4b7580d2)) (q (w 0xf8443e4b7f8242 0x2e4e1138be49723 0x2e5613184710ba1 0x1c24382870d0c4a) (w 0x2e9611082109737 0x1a325e1c41f11ad 0x13b45084bcb979e 0x2f6e28b8624979f)))))) (q (q (q (q (q (w 0x2fd632985190c89 0x18d25fcc7f7152d 0x80e10186b104c6 0x1c92358cb470dfd) (w 0x102c3294b4799ae 0xa340cc4bfd8e92 0x72c25789f0986f 0x1bfc20387009877)) (q (w 0x1d1c20586508dff 0x103c1e48616989b 0x12b41b7894e989f 0x253e592825086df) (w 0x2aaa592cb350cfd 0x1c0259acaad0a2e 0x101c3ab4c1d983a 0x1c3262dc7750e96))) (q (q (w 0x1bfa62ec7770a2e 0x307462e8407188a 0xd641df8928983b 0x317638086fd188b) (w 0x146439d8c450ea9 0x1bfc3864c4598ba 0x165428c8bfc98bb 0x8340d546b18d62)) (q (w 0x4ac0718b6298c7 0x31a61038be498cf 0x2c1a635c1bd16b9 0x2c1e5eb82531566) (w 0x268a41ec11f1079 0x174c31f8c6f85f2 0x75263bc5ad0d4a 0x21e428341ef83de)))) (q (q (q (w 0x17342d187a10aea 0x23ea43cc43b0baa 0x12ca477c28f11de 0x47c4784c7d872e) (w 0x60c4184c7f851a 0x323e08c88409917 0x241a649c0991279 0xc9c483c4430a3e)) (q (w 0xca419f8cbe9947 0x155e1068556995b 0x3554651c28f1945 0xeba565cacb195f) (w 0x2e841fb8cb5879a 0xcb265bc091072e 0x351c38f828f17ae 0x32e6352812b02d2))) (q (q (w 0x331614680e30d71 0x2b2e5658cb9001a 0x2b2c65cc8ef1aa9 0xa340b386b89597) (w 0x32ba66ac00d1993 0x32e408586a502d2 0x32e61808ce4995f 0x32b6656820b197d)) (q (w 0x185a565ccaf1595 0x11c44d189f705f2 0x1ef417c8878995f 0x192a3deccaf0ca2) (w 0x3432b89eb14fe 0x11c44d182f90c9a 0x29f41cb873893d7 0xbe443c83bf14ff))))) (q (q (q (q (w 0x49465189eb0ca2 0x2343de4879801a 0x2b2c00288790302 0x1a3417c8c168f7b) (w 0x21e665786510c66 0x13fc4f5c78b02ed 0x32be13083bf0116 0x18f46578cb70c95)) (q (w 0x32fe07889a305f2 0x1a346578cb70e71 0x4ac43cc879197e 0x194a65fc00d01e2) (w 0xbe466fc6570a2a 0x32fc4778ccf1346 0x1ef656580050f7a 0x1ef463b828d0d71))) (q (q (w 0x59c63b47bd800a 0x1ef600287bd02d2 0x185c27f807b13d5 0x27ae2078261189e) (w 0x27ac6578cb71069 0x2d3409289eb8c7a 0x313e0b480f1081e 0x6040bd808d0311)) (q (w 0xe8c42684fe98ef 0xd8c41a83bf0116 0x103c1308c770c7a 0x100c5a683ff06ae) (w 0x31fc31f8c4f02d2 0x143de840f169a 0x2b9436047bd9596 0x29e2360c09f00ce)))) (q (q (q (w 0x29e6196832703fe 0xa342d68b950025 0x60c03a86c114f2 0x9840888b7b0302) (w 0xd644a046c1800a 0xe5c6b58d4b077e 0x328c0068a7d071e 0x29fa5bdc7bd0232)) (q (w 0x328c5bd868d195e 0x1b0400280f10232 0x1b060068acb0f7a 0x7fc11d8cc30af5) (w 0x29fc697832894ff 0x268c17082dd035a 0x2b2c360800504c2 0x1b0636088ef199e))) (q (q (w 0xca4193828d032d 0x9843608d2f14ff 0x5a4360c0051596 0x245c078884096f7) (w 0x2dec0b381650b4a 0x1cca360c6c102a6 0x1a1c53e8caf072e 0x3c408c81111946)) (q (w 0x12cc2934b7b801a 0x1b225cac181013e 0x32b4627c301009a 0x31fe006806f14fa) (w 0xc040598cb9030d 0xcb41578cad0167 0x2dec4778b9518fe 0x100c3de8acb000a))))))) (q (q (q (q (q (q (w 0x32525bdc6c1080e 0x1ea45464b958232 0xd1c180859b05aa 0xcbc19f81ff17ca) (w 0xa3453f832d17aa 0x9845bd8b951082 0x101c3de80051596 0x59c4204a8d8d82)) (q (w 0x101c5468169172a 0x346a360c7bd0d82 0xd1a3dec6c11946 0x59c2e947958f2a) (w 0x1b043de8a8d82d2 0x1ef628b87688d83 0x24944d182f917e9 0x140928b4d17a6))) (q (q (w 0x2a9c3fe4acb8d82 0x27dc3138cb70e22 0x191c3408471081e 0x27aa3fec0f10e32) (w 0x1ff443c80f1081e 0x340028acb0256 0x160430c47fd81e2 0xf4c23945818c4a)) (q (w 0x101c6224879884e 0x101c43c8397124a 0x3c43fe811918c2 0x258c25f47fd8d82) (w 0x10dc4e48c6092c7 0xec41e9835711b2 0xe5c0488ba1075e 0xee41df85810b26)))) (q (q (q (w 0x11c413089f712c6 0xffc1ec86da8b03 0x101c63086db87fa 0x160600285810806) (w 0x9844e4c85f1071 0xff41ec87bc93d7 0x27ac201840718c2 0x1ff45e985810e0a)) (q (w 0x2f4a2c0c6c1000a 0x68c09e47bd8d82 0x4f6350819f0342 0x65416d47fd8216) (w 0x1f1c1d842db8332 0xbe45fa87fd05b6 0x1f1e00289a305c2 0x68c5ca8c051669))) (q (q (w 0x20f431f819f0342 0x100c203840f18c2 0xf7463047c78f8e 0x1da44e48403080e) (w 0x1f1c38285ad0a2e 0x1ef413085810d82 0xff463043dd800a 0x2ce22c0c403080e)) (q (w 0x1ef607885ad922e 0x30a3e3ccc71735 0xb740f7c95503de 0xb841dc87bd0f8e) (w 0x11c44d189f712c6 0x58c02f826102a6 0x143608bd300ca 0x17e360892507ba))))) (q (q (q (q (w 0x318436d811917e9 0x17c2018407081e 0x38c09e405f8d82 0xb6e0af82da8db7) (w 0x3a40758b5b0761 0xb8436d82db02d6 0x5ae00289251346 0xb6e0af8a7b1081)) (q (w 0x1b6e0718b950c7d 0x160407583d90289 0x101c2078c610db6 0xf745e9805f02d6) (w 0x1b04475405f8d82 0xb8416c405f80be 0x9cc6a78af0828b 0xb4c0c4824f016a))) (q (q (w 0x2d8c196833d067e 0x2d6006820d1946 0x21e41cb8c451249 0x4445a680b518c2) (w 0x6043ec817d01e2 0xcb205ac05f013a 0x185a0b5c20d1ace 0x23c5ba82dd0232)) (q (w 0xb8412c826d049e 0x346158345068e 0xcb41478329065e 0x27a42d043dd841a) (w 0x165c6a583dd0d83 0xa3c0b58cad037a 0xf920b5c20d065a 0xd141a482a9185a)))) (q (q (q (w 0x134417083dd8a06 0x6b4223897b05ba 0x11c43c1886312e2 0x21e41cb8c44888f) (w 0x115c2478b288db7 0x15c42ed81b704ce 0x14dc17b82f30a62 0x1ec428385290a5a)) (q (w 0x1e843c087831b1e 0x173c2e685dd10e2 0x3f40dbc4710b96 0x10dc02786db0206) (w 0x123e1ec83b088af 0x46422383570802 0xbe422b8c6117ea 0x8d416084710a0e))) (q (q (w 0x17742ea85a3001a 0x10dc2e687a10b96 0x111e5e98b39124a 0x2fd408c848f0b01) (w 0x111c203840f18c2 0x2d602f80b502d6 0x2f4a0b5c4b1076d 0x12c4622444782d2)) (q (w 0x10ec1df859288af 0x2ce408180fd036e 0x115e11a84b108ae 0x9fc0db826f10c1) (w 0x31145a1810301fa 0xb042218b390762 0x95c3c281bd046a 0xb0463084571566)))))) (q (q (q (q (q (w 0x3c408c87b2836f 0x2ce41d883d914a2 0x58c03685270962 0x115e05a805f02d2) (w 0x115c6308407036d 0x13c006844702c6 0x5a4035806500da 0x5a4492805f016a)) (q (w 0x47c4fa40b5816a 0x111e647863e836f 0x115e0cc81970659 0x6ac0cf81a3175d) (w 0x115c09e41a3888e 0x123e0de8be4888f 0x176e48e80e713ea 0x18fe0858a1b19bd))) (q (q (w 0x18fc16a82e11315 0x6f46aa8407051a 0xcfc2ed8d6b17ca 0xcb45ea8443065e) (w 0xec231fc28d14fe 0x1bf236dc44313fe 0x18fc36d47818a2e 0xcfc247463f88e2)) (q (w 0x29fc4fa832d17aa 0x123e36d811f051a 0xcfc28a85db0ed1 0xcb45ea84430eca) (w 0x18fc492828d14fe 0x2d402f8447091e 0x65461c8912888f 0x123e0cd891d07a6)))) (q (q (q (w 0x101c0b285a51ada 0x68c09e81530fde 0xb8421e86088c7f 0xb6427584ed035a) (w 0x11c41d884e905be 0xb6427686148c13 0x145c3b4885f09d2 0x160430487190e0a)) (q (w 0x3a407180eb02ce 0x2d605a84470c7e 0x23ac1068d630659 0x1db42ed8ce0888f) (w 0xcf419f832d0886 0x23ac2e98a7f051a 0x17e05a805f088e 0x2d402f8a8d11d5))) (q (q (w 0x16546518b6080bf 0x5842f740b580be 0x5a42f7415d82ba 0x2d402f8167088f) (w 0x290202fc05f0b2a 0x9d463540b585ee 0xa4435984ea8b03 0x9d40de82508bb7)) (q (w 0x3453e46098956 0x29fc31fc06f0c2b 0x26bc53f46b39412 0x29fc31f83288f07) (w 0x1ef60cc86b88f67 0x1f1e1bd837f0299 0x8e23fecad30e21 0x96412f84cf07a2))))) (q (q (q (q (w 0x122419785211072 0x20f60378cad0652 0x115e35c828d08ad 0x35ac1fe811919bd) (w 0x20f42018407081e 0x109c0028d5508ae 0x104c05943fd80be 0x20f628a86388167)) (q (w 0x2cc0c280c50471 0x3c412c825f0fba 0x24640458d0f047a 0x7fc03080670fb2) (w 0x2ce3e585411aaa 0xf441c286c90c2d 0x97c17084cf0702 0x286c41c834504b2))) (q (q (w 0x2cc194832f0a42 0x355421b85d50b46 0x337a059ccad0912 0x2cc201840f189e) (w 0x4b40d38d4b01de 0x115c2f68a7d195a 0xff420e800500be 0x2ce02f8c730762)) (q (w 0xf440f78ca907e1 0x1414170859106b2 0x173442688170f42 0x1420384370b96) (w 0x103c48a41ef924a 0x46459c8bf5127e 0x318460287d901e2 0x18c1cb859303de)))) (q (q (q (w 0x13940cc84ed00d2 0x14221842709d6 0x29120f7cca30db6 0xd642c983fd8952) (w 0x172c40b83ed06ae 0x12c1c64457886e 0x107422b404b8912 0x24941e983d918c2)) (q (w 0x3184203805f1946 0x17c65181ef07b2 0x2ce02f8c730166 0x35b20d1c1a30fdd) (w 0x7be059816702d2 0x1b603680650f09 0xb6e1f4816305b5 0x13aa0f7c1ef0761))) (q (q (w 0x123a074c0e901d6 0x5a40d185a5080e 0x7bc059815302ca 0x2ce4045888c8347) (w 0x4f422bc15302c6 0x2cc02f84a90b26 0x115c2c9448f880e 0x101c247813d00da)) (q (w 0x2cc0d1800518c2 0x16b42078bf480db 0x247446b80f10232 0x54c03683d905b6) (w 0x2cc0f7844301d2 0x2862036c05f18e6 0x2262059c4a9079e 0x68e0e480a70962)))))))) (q (q (q (q (q (q (q (w 0x95412b81f318d1 0xb6e0b18ad883df 0x115e25880a914c9 0x123e2ba82611001) (w 0x27122c8c3970c29 0x2bb464245ad84da 0x1b6e0b28a4c8d93 0x66a430ca810301)) (q (w 0x27c2431c443151e 0x66c547888d832a 0xda43bc4915951e 0x24fe1068a2a922f) (w 0x5240a782b501dd 0xad646886e2829f 0x2a9c38c8bff0dc5 0xac1ff49558d02))) (q (q (w 0x48c52a497b805e 0x1fc4c68438935f 0x121c4fc498d8782 0x181e07286069393) (w 0x5ca4f4c36b0fa5 0x9dc23d49eb9022 0x2866179853093ff 0xd0a4e6c1271399)) (q (w 0x26fc1a44a4184c2 0x29460ff87de948b 0x188a53dc31d09cd 0x187a53ec6330366) (w 0xca4193828b040e 0x289e0e68a2694ff 0xcaa565c7d70d71 0x340a569c32f03fe)))) (q (q (q (w 0x11b256cc4af0382 0x2bc62578375039a 0x2652594c4af1681 0x1cf4373864b13c6) (w 0x343a4cac7350e22 0x8340cb4b3581ea 0x9641978ab49683 0xbac47c4b5b868a)) (q (w 0x1d9c0d986f291f3 0x20464088d0e8ecf 0x2dee03e826d10c9 0x24f25cac0f51021) (w 0x2d6c1a4493d8226 0x2e560d98b9496b7 0x2e6e34787650ca6 0x233a5d7c1f3192d))) (q (q (w 0xcfc50848cf972e 0x281c0358ba89857 0x1e363c68c109873 0xb7c4de811f032d) (w 0x2e6456a82d8823f 0x2b5c16e4c45997a 0x31162928c45037a 0x2aaa5dfc02b177d)) (q (w 0x7bc0024c4f83e6 0x2fdc364867c98d3 0x2fde04587908d93 0x1bba635c81307e5) (w 0x31fe3a3868d1546 0x1d1a642c02d03ad 0x2ffe34386e917fe 0x2e7403e8943152d))))) (q (q (q (q (w 0x1d343b9873f0ed2 0x5da4a1c6930c72 0x1ec0bb4b9d80fa 0x32560d68868991f) (w 0x1c7a654c5251279 0x324c0024caf84c2 0x1f413687ea996f 0x3ac03285c8997b)) (q (w 0x12075c17f02f6 0xd141708259165e 0xe5265fc3471822 0xef423b84bb092a) (w 0x41ad83a3074a 0x16c42f4856b0376 0x8f410c85390a62 0xa8c43885790fee))) (q (q (w 0x1fac432855f03be 0x22c07b8d111836 0xdec234400184c2 0x21920ddc48113f6) (w 0xe2c288435b80ea 0x21d41cb85c8872b 0xece21584ad0766 0xef621781271359)) (q (w 0x1442060c1850181 0x22c1d1442f890a 0x5a4529824e88ef 0x5a46564495841a) (w 0x16c63fa83488ad7 0x5da2f4c221189d 0x27ee03d89ad9912 0x294e003800d0255)))) (q (q (q (w 0x30ca000c0010ee5 0xd1c15182f5043e 0x87e2d185410692 0xed217ac80b1a1d) (w 0x77c11d480b8856 0x840ef8a5c989f 0x8fc11e80d100b2 0x1f2c2a0817702ea)) (q (w 0x61406340218546 0x77e0b08c7680b3 0x30ca0f4c1e913c1 0x841a349e1989e) (w 0x5ca010c5a30692 0x3360798137019a 0x3ce2d185410631 0xc66049808d0b91))) (q (q (w 0x172252ec46f0a8d 0x5fa619c10f0212 0xefc5004c4f8632 0x24ec0af85c89403) (w 0x1fc421d83b910ea 0x15d43b485a1095a 0x60c32b82f918de 0x24ee04d818102fe)) (q (w 0x322617c89e30ae9 0x195c0c18a6d1865 0x24ee36e893b1912 0x60c08883d7189d) (w 0xbac17c86f50cae 0x17542d1857505c2 0x24ec39f83bf0876 0xfea1ebc6dd0eee)))))) (q (q (q (q (q (w 0x5fc07580751326 0x213408981830bfa 0x3ae13083bf09fe 0x3ac39f809b02fd) (w 0x1d3432b81130306 0xf5c2018407081e 0xa12075c6dd0eee 0x112a0bfc4f10b0a)) (q (w 0x103c21b43d78952 0x1616131878889ff 0x1e265558b991619 0x2f2458e82731285) (w 0x3c40de8ad70c12 0x11142928c450f12 0x182621684290856 0x1826304833f1a71))) (q (q (w 0x329418e85e905ad 0x3c44a1493b9a8a 0x25cc13a827308ce 0x914121893b1732) (w 0x182410384450a4a 0x90e21684290856 0x2d644ce83591309 0x239404a87690cae)) (q (w 0x6f40cb825514ea 0x8342928b99051a 0x1d64349873f040e 0x195c5ac87909277) (w 0x17243b4810b06b2 0xb7c03a802b05f6 0x10ac39f852504aa 0x10b434984290e9a)))) (q (q (q (w 0x17240b38bd49287 0x250c0de81c91556 0x10b43a682431276 0x834103842b0852) (w 0x90e1d88609088a 0x2e4c304c33d18f5 0x11144a987891732 0x1dcc1ac84a30ed2)) (q (w 0x2d6407b82f50f22 0x1d64008808b0cae 0x10b439f874d0d26 0x90c36e842b0852) (w 0x153405f493b8762 0x184447840bf8b76 0xf4c40b83ee8c23 0x23c68449438c06))) (q (q (w 0xa34071832c92e7 0xa341918b90930b 0x59c073887c9327 0x724146819494db) (w 0x3a53ac2dd05b2 0x2c361068adf117e 0xfbc622c4ed1995 0x332e18182d8989f)) (q (w 0x21f2670c421075d 0xbf416c4ce5908a 0x13240f98bbc99d3 0x31a2676c525090e) (w 0x31a629280750116 0x1b4e29284870da5 0x2e2e007800b1715 0x33d624381f31689))))) (q (q (q (q (w 0x842183c3070a25 0x3e4371463f8c7e 0x26fc15a4cf78c8e 0x33ee3f38004856b) (w 0xe325aacb550a15 0x1bc43e45098a12 0x594213833f1412 0x340378b0099fb)) (q (w 0x32b44e681989603 0x147c57d83271392 0x142c28885ed0d2e 0x133a57dc8510956) (w 0x18fc1074c7598ea 0x33d427c8d50841f 0x131c288850b0946 0x32b231fc4a910a2))) (q (q (w 0x121431f4cf582c2 0x1c0432e866a8c7f 0xf2c31f4d038e2a 0x3416242850a8c7f) (w 0x34362558271156d 0x18fc68284f31a95 0x345e07a880c9a0b 0x2c7268cc40910f1)) (q (w 0xde42324d1f837a 0x136e26d87109a53 0x34be20580f707dd 0x246a69ac26d0979) (w 0x168c3e583450f3e 0x27c416685108f3f 0x132a69cc52508fe 0xca21e7c3cf0952)))) (q (q (q (w 0x5d269ec347065e 0x129c266479d8f3a 0x12dc21d447d88fa 0x166c2e585070692) (w 0x12de2ae878b0f42 0x351e24f833f1605 0xb846a3853d0691 0x142c287882d08de)) (q (w 0x2684430453d9206 0x105c18548618422 0x6a425a8b109a8f 0x13d6630833d09ea) (w 0x21426a4c33f1059 0x35242408ad906f6 0x35226a6c4f518c2 0x12044284d49834a))) (q (q (w 0x98441c87428903 0x20b424084030e26 0xcbc6a686d11a92 0x2c42240c4f518c2) (w 0x12040d284b509e6 0x325c6a3853c9a93 0x1b44389826109e6 0x14f627a8d4918c2)) (q (w 0x2acc116c22d1605 0x12bc53f8be3040e 0x12046a4882d0a7a 0x1612240cc6109ea) (w 0x18b227ac4bd0926 0x59c13687ef144e 0x137c1df83270b62 0x8340e082fb0e86))))))) (q (q (q (q (q (q (w 0xbee39984af16ca 0x9842ba808b1439 0xbec12c85b08a7b 0x1d0c3e7882d077e) (w 0x14f400282071622 0xbee39984b503fe 0x166c316878b1321 0x12bc55a8b5b185e)) (q (w 0x15d40458cd28a7b 0x54c145853d0da2 0x1ccc17d8329064a 0x14f6591874285f7) (w 0xcbc1a285a10fe2 0x318445d873305f6 0x1a1c240881f0e26 0x161625788e285f7))) (q (q (w 0x1d445b828314f1 0x29340be80f1065e 0x124459f4a1d82f6 0x1d0c316896900fe) (w 0x2a943a14a4d8306 0x1ae25f1c23d0936 0x3c45408c230506 0x19345f180750302)) (q (w 0x10b43998a1d149a 0x213443888bb02ca 0x15d42cd859f0f52 0xbec2c286d104c2) (w 0x1ba43a48713103e 0x13aa17dc48118c2 0xa2c2fa83270846 0x27141e487428903)))) (q (q (q (w 0x1c4c3a7881f08e2 0x7cc3168c970b0b 0x17d63a38259185e 0x54c3168a331885) (w 0x1f2c1a4817504da 0x834281860d0b46 0x12d45888ab509da 0x29ec1284a1d80ea)) (q (w 0x23e428181ad09da 0xcbc1a2859d0f42 0x1d3c40f8471143a 0x17d438985250dd2) (w 0x1d1c6308481034a 0x2b5c64b4a1d85f6 0x13cc4248b11063a 0x9b42c24a4d834a))) (q (q (w 0x28e453245858e26 0x28741298c27041a 0x17d4526842d0d0e 0x12d417d85250902) (w 0x315c47c45f598c2 0x2d6c316859d185e 0x1d3c40f858508e2 0x81c17d87470dd2)) (q (w 0x12042fa882d0e26 0x9422c2cc610a4a 0x8b250ec253190a 0x81c2c28a1d0452) (w 0x318424085f5105a 0xbec221852505f6 0x16161308d16845b 0x1a1c008864d0e26))))) (q (q (q (q (w 0x1b4437481b3085a 0x2034078883a8beb 0x203613080750c9a 0x60c2fe86ad02f9) (w 0x207c2ba46ad958a 0x10e42ea88330b46 0x43c0a187ef0b22 0x1ccc0b2818102fa)) (q (w 0x1ab431683c900fe 0x1ba40d9880d158a 0x31842fa80750da2 0x15042c78a6e8beb) (w 0x17d62fa8712901b 0x12641aec35d08b5 0x3ec29685ab0e92 0x20142ee823b0592))) (q (q (w 0x1aac2ba859b0f52 0x21c04081b30e4a 0xd7251cc2610116 0x166c10085dd0326) (w 0x16ac19c8c110f2a 0x320c29685d9033a 0x98404380810116 0xa0c22188488327)) (q (w 0x5cc2ae853b0596 0x1d340c9815501f6 0x207c17382e3191a 0x1d1438986691472) (w 0x6cc22787250d56 0x1b442fa86870dd2 0x55c62c41938e86 0x1aac3438bff02ea)))) (q (q (q (w 0x1fba1aec6e90e4a 0x4441885fd15fa 0xce4298835d0306 0xcbc326853f0cd2) (w 0xba417382e30af6 0x984247823f1096 0x1aac3a28c610e26 0x1b4437481b3089e)) (q (w 0x10e2296c19306bb 0x17663a185ab8792 0x98c11f857b0fe2 0x1fc42d545f58c5a) (w 0x98c11f857b0cd3 0x64c29685f49063 0x64e36886e90366 0x14b63a382fb1ad5))) (q (q (w 0x317c32641938326 0x1c4c374881f05d2 0xf341b283b48beb 0x1fc42ec862c949b) (w 0x64c17085750b42 0xa0c46245d98da2 0x6cc11d82c503fe 0x1ea413086e90a5a)) (q (w 0xb842ba859b100a 0x299663086d10326 0xb843748a3906b9 0x1a1c29686d10326) (w 0x64e38985d914ca 0x2c821aec46f1531 0x13e4588452d839a 0x14f439945d98352)))))) (q (q (q (q (q (w 0x64c6b5822d108e 0x168c3d083dc9473 0x11c451c85d50b9a 0x145438986ab0e8a) (w 0xf766b582fb0e8e 0xcbc58881a514fd 0x107c2ea85a3068a 0x139425887330a7a)) (q (w 0xf743a784f30a4e 0x110c1168713096a 0x31840c98d6b05f6 0x64c17085f48327) (w 0x28c34341939ad6 0x64e0c98748845b 0xbee19e892d0a45 0x26e21eecc911765))) (q (q (w 0x11bc3d345f583ca 0x132e26584c704b2 0x8b2028c05102b5 0x4c43e587ef0fc2) (w 0x1ebc21d84ed0baa 0x19343a78743169a 0x107c274422d80ea 0x1aae0d3828b14fe)) (q (w 0x21bc1e081490459 0x1ccc3a180ef030e 0x9405180a70c5a 0x1fbc58d8c27012a) (w 0x20b46288ab5041a 0x4c625581310d56 0x13dc628851b10d5 0x35ac374881f0262)))) (q (q (q (w 0x64c3a584ab18c2 0x240c1c086d28263 0x8b420d8a7e845b 0x1d2c09884f318e6) (w 0x4c66308d6b0326 0x5d40bb81011745 0x31442558c648da7 0x64c3a58c61067a)) (q (w 0x1fd465941318262 0xee41e8862d0e86 0x445a644cb8996 0x1e8428287458a4e) (w 0x13cc3a784ed0b3a 0x18b412c8c9c8e93 0x1d243d3ccb30692 0x13cc3a7881f0912))) (q (q (w 0x35ac0c9874b0dd2 0x1d2609886d10e26 0x1fc43a18745086d 0x1b4424487a70b42) (w 0x8b4293474589fa 0xbac3a247a78e9e 0x1ba40c9874b0f4e 0x121c5f647458e26)) (q (w 0x1d123d3c2e1103e 0x1d16098882d0e92 0x35ac3a2828b0c11 0x1d2a304c13118c2) (w 0x1d166b581930f4e 0x22c34386ad10c1 0x7fc4d083230482 0x3122356c6d118c2))))) (q (q (q (q (w 0x1ab41948a0902a6 0x14fc2cd88770c5a 0x162c2c688050af2 0x1ba463d8283058a) (w 0x1ab6368871318c2 0xa0c3a4c51f09cd 0xd142cd8805058a 0x20b43a286ad065e)) (q (w 0x1d1c399821d0366 0x149425384a915fe 0x1ba409886d10c12 0x31846b581930e96) (w 0x107c27541318e26 0xf442674609864e 0x140c12c862d08de 0x166c301834910ee))) (q (q (w 0x182414182c5100a 0x129c57f87470366 0x1b443a7881f0996 0x28446868b0309da) (w 0x1ba4098833f0946 0x31846b581930e96 0x175c63d41318e26 0x64e14581a915fe)) (q (w 0x150411f81ad123d 0x1bac13184390baa 0x1b1c31183cb0de6 0xeb41dc80a10122) (w 0x10ac25683b700ea 0x247c1ef89b68997 0xf3405545d7884e 0x175c533819b02be)))) (q (q (q (w 0x10ac25683ad076e 0x2ac016891e8157 0x12b421583ad076e 0x212c43486808157) (w 0xae40a6877d15da 0x2ce215cc32b065e 0x175e2bd853f142a 0x8fc12082030e15)) (q (w 0x7440f682b90bae 0xf2c1c2891f035a 0x2e3c00281310266 0x132c533838111b2) (w 0x19c04f809100ca 0xeb40558007001a 0x10ac25683b700ea 0x74620285a88157))) (q (q (w 0x80e37b88af0ddd 0xae62cd86031255 0xfb41f184d513bd 0xf6414b44058b7a) (w 0x102421d44cb87b6 0x145e28b86e08b7b 0xfb41a983d500ad 0x1464426881701a6)) (q (w 0x15e1ac843b0b96 0x5c10d82a7111d 0xd24066813703c6 0x2862069c1770272) (w 0xd1c1a2826504d2 0xa9e1bd83b484cb 0xb4c52a8065049d 0x34c1a24353822a))))))))) (q (q (q (q (q (q (q (q (w 0x5dc19789b281a7 0x175e3c7834487ab 0x18b638682eb0df1 0x1ab637a8a150d25) (w 0x1c7c3bb82eb0ae9 0x261c34446d18dea 0x1c2e130823a8dd3 0x1f2c11e81770b31)) (q (w 0x78c01d47458a82 0x6f435e82388077 0x2c6c47d883c83c7 0xf5430d478f8c6a) (w 0x27d4078811b18ce 0x1d43c78013036e 0x2b5c0f981ef041a 0x78c31382e10602))) (q (q (w 0x4e0de81a70a4a 0x6de3ef83171129 0x6120f1ccd3068d 0x1cc06280c30092) (w 0xb0e13082c287ab 0x340b385ed10f9 0x1e9e49383ee8f1f 0x10ea3f7c0450299)) (q (w 0x842ea481f909e 0x20b604582611646 0x229a41ec2e91541 0x2e1c25f484f85d6) (w 0x3ae0758692912b 0x257a453c1651881 0xe240a548af85d2 0x54c528414b828e)))) (q (q (q (w 0x5d2493ca79064a 0x249c0a9832f0f1a 0x1fd23c6c26114f2 0x205c4da47f58782) (w 0x24ae07a8c22924f 0x3d4496c2e90591 0x1ec400887692bf 0x17e425f480184be)) (q (w 0x98404583bf0042 0x210665688409367 0x26de0828c6b1429 0x2a6a4dcc2710c3d) (w 0x35ac6a58cdf00fa 0x100c2158919199e 0x344c0fb80130a22 0x2efc222805508ce))) (q (q (w 0x484143828f165a 0x30dc09381151776 0x23d2009c2cf0a4a 0x195c3a686dd16b2) (w 0x23d2233c7690d26 0x333c6b58cdf16ae 0x119c00285151232 0x49c09081150026)) (q (w 0x352a009c28f186e 0x4c14786dd8856 0x195c000874c8027 0x1afc3b0873f0d26) (w 0x4c222846c8003 0xcc169828f0a4a 0x2fbc6a54013986e 0x24646678d6b19be))))) (q (q (q (q (w 0x12a44888b9102a6 0x172c484473f8a4e 0x6d23a6c1730f16 0x20431880d70546) (w 0xfbc41c83490476 0x1df43a28c8f168e 0x168c2a087cb102e 0x17542e580c7042e)) (q (w 0x10dc0ff8ba50422 0x2c7c28f8b3d074e 0x10243a681531742 0x333c6b58cdf1aaa) (w 0xf8411a84b3030a 0x111423f8468818f 0x18c406389188c63 0xa3414785270e7e))) (q (q (w 0xb3c5dd82d301e2 0xcc0138127022a 0x327c61b81210026 0xd6449a8d00818f) (w 0x333c6b58cdf1a96 0x12bc5c8891902a6 0xa3414785270962 0x140098127022a)) (q (w 0x4e61b80c70242 0x31e06182250421 0x15aa318c1531721 0x4c33c873f834a) (w 0x166c0b48d3c8e8b 0x26b43c58d5503fe 0x1ec11c474d82ee 0x8e612c827b0e9a)))) (q (q (q (w 0x123a6c38903f9 0x27243a682750472 0xa3c39f861f090e 0x4c16980f1050e) (w 0x4aa11cc745059e 0xca2095c411082e 0x10b4359473f8a3e 0x143439f831d0d67)) (q (w 0x4940b08cf5090e 0x1c167828f0472 0x290c3ab42398026 0x1d3613981888e8b) (w 0x149c63e81bb19e9 0x1854222823905a6 0x4c1478125085a 0x8a43a6861e8473))) (q (q (w 0x2dd40be8239092a 0x4440b086b3085a 0xa1c146828f024a 0x4aa11cc013000e) (w 0x20ac0094495800e 0xc8c2458cac8d67 0xa3424a85110d66 0x125611c82cf0026)) (q (w 0x1c28f812b0a1d 0xa340098239092a 0x214c6064013859e 0x2e0c3ab412b9a1e) (w 0xa24674423995ca 0x4ee2aa813a892b 0x1ace18181c50d79 0x1f2c2ba81730d21)))))) (q (q (q (q (q (w 0xf0c1d1474d8b46 0x1da607e81728787 0x20ae0f6888b17c9 0x1024429c0f907e1) (w 0x1dec434868893bf 0x4c16e477b8eae 0xa3c19f860893eb 0x1d0250cc52715fe)) (q (w 0x29645a98a91131e 0x13b43888735026a 0x286463d832f09ce 0x149c2548aff18e6) (w 0x5a4651498f851e 0x192c18088e50356 0x176c50c8be7131e 0x24442548aff0326))) (q (q (w 0x23b20d5c52718e6 0x88c3cc45db805a 0x102c40448ed930a 0x28665eb8a52931f) (w 0x20ae48082231055 0x28e65d48799032d 0xd1439088e90c8d 0x15743c587a10b36)) (q (w 0x23b4612891c9487 0x23b6006898501ce 0xb6416f882b140d 0x1184477482b851e) (w 0xb7c41580e911ee 0x3a6147800911da 0xb7c476c9750a4d 0x107c48e48ef851e)))) (q (q (q (w 0x23be477882b12eb 0x32945738b7d03a9 0x1cd20d3c1a70576 0x1acc3a0840b1912) (w 0x1c445f387330c96 0x12bc25680050e7a 0x44409281ab067e 0x149c4778121034e)) (q (w 0x59465141d5851e 0x286448041d583aa 0x166c3c5817302a6 0x1af417083010686) (w 0x1a143548261038a 0x1439e871117ce 0x69c48384af095a 0xcbc07880e9051e))) (q (q (w 0x6ac29388ef067e 0x311469740e983aa 0x102c40b8809034f 0xc0c1a187410b36) (w 0x1a14325873304c2 0xb8439e871117ce 0x171c1f7874e8577 0x1c4a1a1c74d1012)) (q (w 0xd0c34086471362 0x13b40058303169a 0x2474273815307a6 0xaec25684430d6a) (w 0xb84003828f000a 0x263c3a042bb9756 0x192c39984ed0606 0x12c4573880317ce))))) (q (q (q (q (w 0xb8415982bb046a 0x3a45d58115024e 0xa3c197833f03aa 0x23bc07885270356) (w 0xa3c47b860881d3 0x31ea0d5c0e90a4e 0x2ec20eac28f034a 0xaee473830f184a)) (q (w 0xaec63d82271605 0x2eac08a81ab03aa 0x3a461c8ba91472 0x3a6147852711de) (w 0x38e47880e31ad9 0x1f2c3a681730d01 0x24241e6862e8357 0x35ac60b81d599c2))) (q (q (w 0x175448c8cdf1aaa 0xcc090802b0356 0x89e254815301e2 0x337c6b5880103a9) (w 0x1d2a0eac5d51232 0x15d434886551236 0x54c0ea85a30f96 0xd40b28d550952)) (q (w 0x89c16f8611035a 0x25b4170830501c6 0xc940358d4b095a 0x69400280e9064e) (w 0x38e052883a80d7 0x1e2c2cd85751a35 0x246466f8d6b1236 0xe9c06241d582a6)))) (q (q (q (w 0x2e840c286350756 0x145407b83e1182e 0x162062c91919be 0x1d431c83cd0082) (w 0x98407b886513f6 0x3143b986570d26 0x89411081ff0952 0x12a40ea83291ad6)) (q (w 0xb8418280e31aaa 0x166074828d0026 0x246431a807b1061 0x6b401488d50186) (w 0x8945de82dd1776 0x1ecc1078ba500b2 0x12c4002876d0b22 0x1d541438bb30026))) (q (q (w 0x1cec25483291616 0xffa062c525051e 0x4c06283630822 0x1cec2548b0b1766) (w 0xa3c2928329050e 0x27344fc8840818b 0x4c292841114e2 0x1b468040e3851a)) (q (w 0x2c2c00384a716c2 0xca427d8bb315ba 0x281c2928327050e 0x15ec3348638844f) (w 0x1dcc3ac870b0186 0xb7428a81ad0052 0x355402c8225018a 0x12c4002820f174a))))))) (q (q (q (q (q (q (w 0xeac1d3839b0952 0xf8400384271326 0x89c00980e30f66 0x281c19381ff051a) (w 0x338202cc5250652 0x3161b38bbd1776 0x314170830503a9 0x5946a584b1000a)) (q (w 0x3160b481670332 0x24d453a83050cad 0x38e1cd83590966 0x54c07180c51aa9) (w 0x4c6b581651232 0x316667805902d2 0x328400280011aa9 0x31422784af095a))) (q (q (w 0x13f402c81650582 0x105c3f740c58eb2 0x34c406240e3860a 0x149c25481d58ee6) (w 0x119c6a586dd1aaa 0xec46b5875916b2 0xd040a64227800a 0xc1420b82dd055e)) (q (w 0xeac0c042bb8026 0x5940ef85270732 0xaec113842d143e 0xec414683e10026) (w 0x2c7c5ba8ae283bf 0xcfc28f8b911732 0x314258831f063a 0xa341218c730a4e)))) (q (q (q (w 0x24440ea40c58762 0x35ac5ac83b10a4e 0x146aa81df1942 0x34e20eac759018a) (w 0x11fc0ea852513b2 0x31622280c503be 0x10b46948a930001 0xb0427e85251276)) (q (w 0x1f9c0028ca1089e 0x124c10f400188fe 0x98459185f70baa 0x355400089110ee6) (w 0x1f9c6a58cdf000a 0x113c45d847f1942 0x1dbc3b086bf088a 0x2a000c2c10eb2))) (q (q (w 0xc0c5368197040e 0x6b416b82df049e 0x185425e845b04b2 0x1d41c78491092e) (w 0x17744388a971312 0x2c8c2e585cf109a 0x1dbc3b984b3077e 0x352c1ac83b10a4e)) (q (w 0x14320eacd6b199e 0x2aac0efc51f0606 0x24d466f421f98f6 0x16448c830502a6) (w 0x69419f8cfd12da 0x7542558697043e 0xd641d8852713b6 0x87e6b58ccf1a96))))) (q (q (q (q (w 0x12141c3885903a9 0x40628759043e 0x18e41e68ce083ab 0xd9c3c6807b00ea) (w 0x59c0b285c91232 0x1435c87731aaa 0x75425885910952 0x31606283b10a4e)) (q (w 0x75666f8b5917ed 0x441ac8919000a 0x31436e842d0486 0x66b58001199e) (w 0x441ac81d51231 0x31600286dd085a 0x157429d895f0e3d 0x1e942ba41d582ee))) (q (q (w 0x89e13a8aaa843f 0x147c28d8d0d10d6 0x128c113431f8956 0x12142558a93099a) (w 0x130a113c48512b2 0xd061d88b3b09f2 0x1e6a1a1c4850cf5 0x2fac66f85d505d2)) (q (w 0x9641a18403082e 0x276c37a8341099a 0x355424284ab0ede 0xd0418f82268683) (w 0x27fc66742278762 0x2e741f8863906b2 0x17542e587cb102e 0x1bd42038105086e)))) (q (q (q (w 0x10b41218d6b1232 0x89c3bb86dd0852 0x2eca113cc730eb2 0xec449d8c1918ca) (w 0x333a18fc52709fa 0x24ec6b58b31018a 0xd0611385270852 0xc7e1a0831f0eed)) (q (w 0xd821a0c1a915b5 0x90408085af0366 0x343c35686d30746 0x15043e5884d0936) (w 0x18e42ea85cb131a 0x1afc1dc83d10872 0x22c0b886f50e5e 0x333c2c187908687))) (q (q (w 0x1b24062808b03aa 0x35ac48c8b5919be 0x1b74214842d0022 0x111418f86f50a4e) (w 0x306a18fc227000a 0x3dc66787910b06 0x2d6466f80c50116 0x10b40088d6b1232)) (q (w 0x1422286dd0852 0xc7c12c8527018b 0x105c682431f844e 0x1e2c2e58bea86c3) (w 0xe9e3ac86ad080e 0xf865f584070eb1 0x1e3c1cc806f12f1 0x12142088afa8733)))))) (q (q (q (q (q (w 0xc6465444678a4a 0x10e4207899d0cae 0xb22261c75917d6 0x60449e80f111a2) (w 0x163c1208075042a 0x1ddc26185d50a82 0xe6450f869708ce 0x1bd44bc81b303fe)) (q (w 0x129c66780050ede 0x149411384a90f1e 0x119e1d88165063e 0x126c2dd8b3f0eb1) (w 0x18e412f883701e6 0x4943ec807515f2 0x1c03687588987 0x1dbc3bb84c31722))) (q (q (w 0x1e3c6a584a7000a 0xcbc29282270952 0xc7c23380591aaa 0x1432261c3b102ca) (w 0x121c0ef44fb8a3e 0xcf419f8aab0986 0xec40b2846700b2 0x5a42e441df863e)) (q (w 0x1e3c02c89cd08cf 0xec429282270952 0x17a426744c3863e 0x146c261834313da) (w 0x142c28884f90a3e 0x104424287590ce6 0x89c002876f0762 0x246418f84a91a96)))) (q (q (q (w 0x414408434383be 0x144437a82e10366 0x77c48c84850002 0xd0c6b58227000a) (w 0x129c66784a91a96 0x105c32b44c3863e 0x35ac261840311ea 0x24642538ccf0686)) (q (w 0xc7c2548d4b03be 0x5d21a1c227000a 0x1b43e580070c62 0x1d641f083a70baa) (w 0xec4292878f0ede 0x140ef89190116 0x35ac1a18777044e 0xc7c25384a91a96))) (q (q (w 0x2bc0c280c8874f 0xb740fc8073006e 0x1c0d288e50386 0x128c1088788815f) (w 0x1c25480af099e 0x17542018bea815f 0xe1c05782590042 0x49c1b589cd0fba)) (q (w 0x1d8439786bf0762 0x77c48c808b0ede 0xe9c11380051a96 0xc7c2928d550952) (w 0x1d643bb84a700da 0x2be18f85250686 0x3ec3f8853708a1 0x9043e8857b0202))))) (q (q (q (q (w 0x13c0b4897903fe 0x22c3b0872f0d7e 0x3d40ea40c98dea 0x17241b587d319be) (w 0x2bc37a81b30192 0xd0c3bb83a70eb2 0x1e3c0ef89190116 0x129c2548ccf1a96)) (q (w 0x89c002831f0a4a 0x32bc43440af8762 0x195c4f481308193 0x3ee16080f5020a) (w 0x1114234847f0da1 0xdb416080af0ee6 0x6b40d9859b199e 0x1dcc0bb80c90f16))) (q (q (w 0x1ec2064c0af01f6 0x108435c4101880e 0xec429d82cb0506 0x7560d98235000e) (w 0x2c2c14b8b3b0eed 0xec44bc86b907c2 0x2400380af0ede 0x15742e6896f02a6)) (q (w 0x8d407d82c103aa 0x241d98ccf075e 0xd9c03d8639079a 0x32403a808b1a96) (w 0x756112807281f7 0x27a466f85850e3d 0x333c0d980fb0262 0x352c31c83cd0766)))) (q (q (q (w 0x32403a808b00f6 0xb0400480af0ee6 0x2aac25282fa8193 0x30207dcb190682) (w 0x77e123820700e6 0x1f431c804101f6 0x2bc29384b11a96 0x141608171000e)) (q (w 0x3ee03a83b10192 0xc9404a804103bd 0x2dec141832f0c72 0x355445782e91826) (w 0x5c400380af0ee6 0x5dc3c5859b0762 0x12c46a58cdf01ea 0x144f480fb0a4e))) (q (q (w 0xd0425240fb8192 0x275c29141df9616 0x4c2112c3dd1766 0xa9207dc2c101f6) (w 0x2e440a98759077e 0x2bc3b984b11a96 0x4140648005000e 0x149c00480fb07d2)) (q (w 0x2e440a982a48193 0x24003839b077e 0x333c24b897081f7 0xdc1ab836d1282) (w 0x195c0e48075008a 0x3c407b800502ea 0xefc07d882d02a6 0x1cbc35f8d4b1722)))))))) (q (q (q (q (q (q (w 0x1c05787730ec2 0x1d642038d550012 0x172c2ee85d50f96 0x43bb8d6b07c2) (w 0x3ee3b780c90dea 0x11b412c83b91129 0x29c2588255076a 0x5543b442278392)) (q (w 0x98469280211906 0x3ec1b38227000a 0x173c2d187cb10e2 0x11141f086730baa) (w 0x1dbc3b0872f0d7e 0x1ddc6b580af0ee6 0x32437a80011aaa 0x25457486388003))) (q (q (w 0x7245788037199e 0x49c0578773088a 0x333c0e7846881f7 0xbe407d800518de) (w 0xe243bb87591aaa 0x29c466f84030822 0xdac09389e9139a 0x111406486f50002)) (q (w 0x622000c0af0ee6 0xc640178b911192 0x4840bd8181014a 0x3260b28009000e) (w 0x1ae410881a9052d 0x2e1207dc009000e 0x5f45c88c331182 0x3ec051887f0302)))) (q (q (q (w 0x1a4c0b280c912f2 0x2400383b10002 0x59407d89788003 0x22c3c640c98012) (w 0x89e249823a81f7 0x352a11dccc90b91 0x1d6402f84ad1646 0xcbc60885a10fe2)) (q (w 0x2bc3b9852700b2 0x411a823b02d2 0x7140dd42fb8762 0xc6628f89028377) (w 0x6ec25985910822 0x32b417d852700b2 0xec4222823b02d2 0x6ee11a8001015e))) (q (q (w 0xa5c555831918f5 0x83c0ef84111676 0x83e00689790416 0xb8420b83950299) (w 0x246449585450cae 0xeac0d98d6b0302 0x12b42138ccf11ae 0x37c07285ed0506)) (q (w 0x83c2e486b90f1e 0x98411a80010762 0x6ec37a80af0ee6 0x83e0b3846681bf) (w 0x149a11dca730ae9 0x41d8820f01be 0xa5c0d48b1081bf 0x1f3217dc5731492))))) (q (q (q (q (w 0xc7e1308b2b0926 0x1d621a0c36f0b21 0x29e4045821501d6 0xbec11a8001041e) (w 0xd046a58261001a 0x167c438831f199e 0x1ddc368859b0f52 0x1dbc3b981bb0dea)) (q (w 0x11141d880af01be 0x856256878e81d7 0x85453383650f1d 0xc7c66780eb0b92) (w 0x166c2cf87a910e2 0x1bd406f87770da2 0x1dcc3b784450376 0x8d41d88001015e))) (q (q (w 0x2c7c02f40df8e3e 0x168c1a28cbf05c2 0x147c3ac8b230baa 0x83c3c1832f0ee6) (w 0x32b42cb8d551a96 0x83c0578621041a 0xec406f80050002 0xe4400d81d081d7)) (q (w 0x205c1cf83ed07e6 0x2c8c1e985cb109a 0x352c43e8359077e 0x1afc25784b1199e) (w 0x1dcc3b787610e5e 0x141d8820f015e 0x3ac2e480cb01be 0x35ac29387590002)))) (q (q (q (w 0xf6c423887c8037 0x37c002820f0036 0x407585c90762 0x1413080c48003) (w 0x429280af0ee6 0xb8c06a401b9aaa 0x22411b8c0f0596 0x1f2c2c78a150106)) (q (w 0xefc4ea40c5820a 0x1d6436e80af0ee6 0x3144b740df8002 0xec418880df0f96) (w 0x35ac36e85250e5e 0x10b448c8d550852 0x400d82430dea 0xb2c1398b76818b))) (q (q (w 0x2b7c06a85d91556 0x2240a986390eee 0xb8c19780750106 0x28544b78b9d05d6) (w 0x1f2c2c78349068e 0x1cbc1d883110b46 0x355436e8525015e 0x6c12186f5020a)) (q (w 0x10a46b5842d1232 0xefc4ea80c50002 0x1dcc00086dd0eb2 0x2c8c3aa4001815e) (w 0x175400085150eda 0x18d413d8c748037 0x10dc1dc83c10806 0x1332057c4870872)))))) (q (q (q (q (w 0x145405740c58956 0x6c3aa85d50002 0x6e000851517be 0x2be5088b230ed9) (w 0x121426782790c69 0x10e43b683b90782 0x1d54057851b1646 0x428a83b1067e)) (q (w 0x100c18340af8baa 0x1d5448484370ca6 0xcf427c85d9090a 0x14541d880af0036) (w 0x1d5200dc5d50002 0x428a80af99f2 0x3ae13b84cc81bf 0x1dc40ddc5d519f1))) (q (q (w 0x14543aa80010a2a 0x1754057420f8002 0x428a801b0ee2 0x2be41680048037) (w 0x11bc2388ccf0fce 0x1adc3ae8445097e 0x8de00085150e56 0x333a121c08b0041)) (q (w 0x5dc54b80f1178e 0x2e643da427b8762 0x18d45d38d13041a 0x12ac13d807500fa) (w 0x1f2c11b876d1666 0x90c002832f05c2 0x194c3ae86b70e56 0xbac37883b105f2)))) (q (q (q (w 0xd2400085150ee2 0x213400d85a3068e 0x8de2e788710b96 0x333c237835909b1) (w 0x12ac13b8b2f099a 0xefc1e0876d0c6a 0x205c2ee82370772 0x90c00282e10b96)) (q (w 0x101c3ae86b70e56 0x14543b882eb0de2 0x6c2d183490002 0x2ad44368c62846f) (w 0x18d425582770ab2 0x10ec1df83c10eda 0xcbc1708407046e 0x1cac1218005068e))) (q (w 0xbe4329875d0d6e 0xd243b882eb0de2 0x428a801b0b46 0x428a87550762) (w 0x46f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(2,1425454),(5,98967590600839),(7,98967590600843),(8,14966702233),(9,1121499123834839191),(13,237510752657487),(16,8782530966338704686193726175043598),(17,103375185313602399407587406),(29,1188977240734507014),(30,8707655931444491026493),(37,8892303535410014134417),(40,163425615864559321056148561926),(42,98967926169768),(43,155185875094005305429377127046689518272535),(44,1076463677585416346),(46,62870636648586718225834129),(47,74962256289212361784475745),(53,338960952642853611145122515539652230094926),(54,74961887318280646809296993),(56,584364524919202901947090862218),(85,73450766869706963005391022),(87,3529419075710993664245636754849823),(88,963870386419859607),(89,1085489569879695499),(90,1441218405574451217),(93,11843201539279130247199),(95,12359678843745009254408),(96,53198565918797843389317256),(98,1085495067505197231),(99,515036255499018370953050669192),(100,8929066404872977637511),(102,86448526675474818955157523),(105,29233222134314316329596799643072931737703702249482),(106,282270278373146871828672757766),(109,7969822201140747640968),(110,16442941589),(111,193530287824983),(113,9187302791561872572551),(116,1094496767792570446),(117,8892402627796626956433),(121,130872972157190267312922638),(125,56523849616824347482513439),(128,113643491678320666228826199),(143,64986515114354248252702858),(149,2914918868504595914774),(150,132505581248714),(152,14362787926),(157,15975276715387683766280),(158,102264380407942),(162,100617260548153),(165,828750302635278484),(167,7969714099905612628104),(168,1585333595798167632),(173,163425615864559321056148537350),(174,9150427321111833264248),(181,8191286724913870004366),(191,35365286459710967164330002),(197,282270278483854357868694290438),(201,8966203118737228734638),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,7637789816663504404615),(211,6937185779831998100118334708375577),(213,130875075122038519351164950),(218,2089335797133173826439968242941962),(219,19647221500737045271928846),(220,10847144907794660253702),(221,237502632566871),(232,123314123386405015691821122),(233,1035927981531660455),(234,11476770954),(235,1035927981128999046),(236,1035927981531652230),(239,1090003067125326006),(241,2398346971950243594254),(243,960671696029296936800586317853),(244,36271648864092855810228258),(247,71937986182618902122774670),(257,931005871429744064899861381174),(258,2170465435547780508135207559380998),(263,237511156580439),(264,95669055742090),(265,102266125508746),(266,8818584120805429723283),(270,133605830910133),(271,36574286196931570010882095),(274,614091408205471385089817624712),(275,11142324371707046256678),(278,1121530463808905385),(279,1400667318371532822),(280,15905955978),(281,28991823960),(283,74962329432095286907764767),(284,131955220938833),(285,34154552733074675485499430),(289,8782530970267750569991162705494047),(306,960738189015586725194300145681),(318,131953275027600),(319,102266662387880),(322,11289920815357093109778),(330,837769598330101906),(331,1089971177462849682),(332,1040455773703315625),(338,436893146400636950),(339,8781650097513994772622),(343,1466517),(346,136351656902713),(348,1020135438933372122259253633049),(349,75264118615558320165339289),(350,133605160050823),(351,14965915678),(353,4169319980767008645151),(365,999912927401263243),(376,1441187618846318617),(378,34155733468823774910734358),(396,136903694721193),(408,122105197422654854925770786),(413,247606446115881701997610811420),(425,453140160302919072618091061399),(426,1824012830304206914),(429,5276061569846257901590),(430,13577853039091116417041),(431,1468229558850871302),(432,136905372147790),(440,8781618566815152193671),(460,599230081998085556879616229530),(462,1094490170722762906),(468,7933032281490435760271),(471,936862535504150670),(472,1982650),(478,972895730905047175),(481,12322933991431280402446),(487,1085497266461343889),(490,62870636648580669905158282),(491,16174997711),(498,113652751966364216383176756),(501,106691651544554202632413198),(510,1085489569880162502),(514,15054083459546891345990),(522,1121523864993988761),(535,136905372663992),(538,193528073035864),(543,4316799350066922192914),(544,968389382498336903),(545,1884387),(546,1982691),(547,9150427318912206028920),(549,1949911),(555,7637740263871517638790),(559,8597223194669492920498),(561,69823841904471627846181014),(569,436897548205703190),(570,1621357445551800360),(571,12322785372643577421855),(573,132506654736529),(574,1085494517749383337),(576,1094498969231777973),(583,4169256925423617753102),(586,1094475326912929942),(590,1441187618644992029),(592,95665095319569),(603,86744892178375571109584952),(604,1117025764334076083),(613,968389930576674995),(617,13208395741161340067878),(619,222109201236019),(621,1117005969499996217),(632,1675403390463148084),(634,7464674484083645453358037196857361),(637,136904768463032),(639,193522167455769),(644,75264672148498665816137864),(651,102266796138550),(654,4464548962834684805176),(660,14351864145614343323654),(661,71939277558301695017074823),(662,1040445325121503367),(663,1022417731935420554),(664,14315123789751604543522),(665,2312442300355490579888528234397714),(666,14942159955973048975366),(668,15089887040847405711394),(669,3449143),(670,1585384724162592847),(671,3514655),(672,3547439),(673,108202698242195238399959087),(674,26296534905579585715617823),(675,113643491624268673533354039),(676,3318025),(677,134156727894239),(678,3547409),(680,3449113),(681,3514649),(682,3547417),(683,102816284008587),(685,136905506963679),(688,136345884762167),(689,1396214294466838550),(690,14499591230488700059682),(691,14794739135668052885538),(692,132506990665904),(693,102816619495563),(694,1860035030454681622),(695,3318087),(698,1441214007528063023),(700,3481903),(702,1544801200426909752),(703,3186995),(704,8892402600856377434251),(706,34154552728566677006180377),(707,20871651416),(708,299601136580997818180438376462),(711,3547447),(712,8929224048454336471179),(713,13825949774),(714,16644522104),(715,932341341543014539),(716,8855148803289835233310),(721,3547457),(722,711649014735487006),(723,4464634540575601393744),(724,1837523629186318402),(725,193521630584849),(726,4169432579004432842769),(728,436893148682584112),(729,12618036865563303231567),(731,2914918868503522131982),(732,3514703),(734,1585320400987488281),(735,8191142586633432547467),(736,3449175),(738,3514711),(744,4169432588351825117201),(745,1080944184179867760),(747,2398346976348290105366),(748,136905305325749),(749,1094477526070321287),(750,3383655),(751,1540347076943732806),(752,3481959),(757,6936818040514165293194),(758,116011027513491),(759,1116972981198831736),(761,7932928701997742473352),(762,277330306866276245183316459554),(763,4169450602749730758703),(766,999886538719502471),(768,80273610948714),(770,299616249371394748043229347865),(771,102266997989527),(775,12483739702),(777,1085489569879670919),(778,8929224048454000926859),(783,98968060395688),(784,8929066404873044705419),(790,1116994966062047287),(799,136905372664015),(800,1094496768799236243),(814,1441187618846343197),(815,136905574113496),(822,1035930179480633371),(824,1080966175754420251),(828,1121528809910419486),(844,133605160050895),(846,819735405792378934),(848,837749804301860922),(850,80273610948672),(853,9003105586046356070575),(856,1117010367815549017),(860,842270998531358858),(862,1094477526137757862),(864,176479200354383),(866,4169450593402942357552),(868,963870386419859479),(871,8781650092012006416455),(873,1012721392766761445256419581966),(874,1094477525197996179),(875,7600896314764337471503),(876,8781695141206782566535),(877,999902483919929503),(878,16242171982),(884,93697580623654449999962162),(895,963872582959571002),(901,11142342363015744405542),(927,134702725152922),(930,1080981568514555993),(932,133605830926514),(947,8855473083357954695207),(956,133605160050886),(957,4868209155767955183525491256770574),(958,131951059410991),(959,12322934001327489499206),(960,113262180851790),(961,6936818045462168944774),(962,1071978770998050958),(963,9150233644884560453681),(965,3383583),(966,56523849616816649693028366),(967,999912379524694163),(968,3247018808625449869326),(969,1117019159009239136),(970,2398346971951317467174),(971,12987624852554333225057),(972,103366643605651),(974,2398328957551734112270),(975,1072112597870639041122626953241),(976,3449209),(977,1697919186288181295),(979,3579064714901121007638),(980,3383599),(981,25300836440),(982,36574175471427284195803161),(983,4464634536726706651192),(984,13872496542763753201752),(987,3088695),(988,3579060207452397428761),(989,36573843430029008950460454),(990,6899865994574729134214),(991,8855148803293056737310),(992,4464634531777360625712),(993,8781650097513927590030),(994,1508768004556062768),(995,896317491185369236),(996,2810191),(997,3547423),(998,11142297321521979711530),(999,133606770442421),(1002,11142315338119512449038),(1003,1094477525801844870),(1005,11437526296992653131814),(1006,122060220801174),(1007,1771099123350428139534),(1008,1288059732078305294),(1009,1950089428668399638),(1010,16375980203),(1011,1044962122311065775),(1012,136905506832562),(1013,2398346971950243561486),(1014,8191286710067912761498),(1015,7969822186296669536391),(1016,3514721),(1017,13023946287331674546193),(1018,176478126465041),(1019,3481935),(1020,255041945181199821217651351566),(1021,19261038672),(1022,1035945575864393792),(1023,8781690611216795689130),(1024,2398328957002448101393),(1026,3383607),(1027,36574286156372784414244886),(1028,4464634531777360658488),(1029,1071971074416623758),(1030,1072112596985051201050039861270),(1031,1544765462205054998),(1032,23878351220449002249248790),(1033,2810143),(1034,3247018808625449877526),(1035,3383639),(1036,3088727),(1037,2547999),(1038,1292563332980850710),(1039,184174707933264),(1040,1040432131183337622),(1041,1117010367546597430),(1042,2892119),(1043,136351656443961),(1044,8781582520977380950175),(1045,1094477526070411414),(1046,2292159902539861842452735504695327),(1047,87971601784979),(1048,4169401035663287132174),(1049,136905506881720),(1050,9150512885652569923662),(1051,2914878330610391531537),(1052,436897546729127984),(1053,999901932284985486),(1054,2398324453952106733582),(1055,716152614697943104),(1057,8191196638075298168971),(1058,932341340804694166),(1059,14899863727),(1060,136905506963634),(1061,2398346971951317434382),(1062,3383631),(1063,4464404830053416173606),(1064,136905507012824),(1065,12617969311017995788313),(1066,1085494517078286505),(1067,2941271),(1069,1044962120432017583),(1070,1040432130981970062),(1071,1035930175722233917),(1072,4503224825360030010990379807228056),(1073,8375758671996754477194),(1074,2398328957551734079502),(1075,8781492448984833335435),(1076,1771099121151404851214),(1077,132507124990128),(1078,842274297670213779),(1079,132507124834480),(1080,3481969),(1081,1121523865060974745),(1082,8523395675534191083655),(1083,1441187618644942865),(1084,67102836166825372690341910),(1085,136351858475181),(1086,999914579822854282),(1087,968376735967305887),(1088,1035929631336022183),(1089,64987400553562886739443847),(1090,8191322758108935299222),(1091,103366643761203),(1092,1121523315305160857),(1093,102816753819802),(1094,8781690634854282117254),(1095,2028404384168011861222355525255174),(1096,289712427268365146958739079202),(1097,136346555850807),(1099,4464580488031405129753),(1100,8781487944834846146698),(1101,11806758478171301486648),(1102,1116976274834137143),(1103,136904701657295),(1104,13872496542762075086873),(1105,13208332681418425950255),(1106,69520872336584250657857686),(1107,8191196638075365351569),(1108,1441218405574565936),(1109,927784408285929501),(1110,927803650880184337),(1112,1949903),(1113,711635265403674654),(1114,1445686270402904086),(1115,2398346976349900914710),(1116,8191322758108935299219),(1117,1892559),(1118,1071960626908471438),(1119,1071952929991499918),(1121,132506990731472),(1122,102816283967647),(1123,1693488158186602552),(1125,1693481561116835896),(1126,1080959577744744497),(1127,1121529909959033000),(1129,8191106557286322126983),(1131,122060220809366),(1132,133605092835482),(1133,3449191),(1134,1040449725315760270),(1135,999917328870465671),(1136,8191291231262544814215),(1137,1949855),(1138,100616656593031),(1139,136351858401432),(1140,13872496542762007986201),(1141,16107651184),(1142,15235530919),(1145,16040878287),(1146,31133086873890275574669337),(1147,16040878255),(1148,1042418959786412277015595376678),(1149,1094477526070509718),(1150,136905573728361),(1151,136905573081145),(1152,1094477526070542490),(1153,136905573990569),(1154,1585329197751664657),(1156,193520556761113),(1157,2398328961401300058134),(1158,23019135064),(1159,6715263390866586460175),(1160,16175128798),(1161,3247018815222519644182),(1162,71939609599695022325907594),(1163,133606166692055),(1164,16241639454),(1165,1288077324264357913),(1166,1094498968359362743),(1167,130857387565222),(1168,2066283061724846407694),(1169,103366643826847),(1170,15436562534),(1171,15237447501882203758617),(1172,3579064714900986707990),(1174,11437274089914821189654),(1175,157786428866640),(1176,3579064711049407315982),(1177,3579064710499651502097),(1179,1040449725517127830),(1180,932341341543014542),(1183,569514986882342018429739950214),(1184,3579064711052628934726),(1185,1697973063901700118),(1186,1396214294534086678),(1187,3209985700644520189978),(1188,2066283061724846440470),(1189,3247018815222519611406),(1190,3579064711049407315990),(1191,8781487945385206186150),(1192,3247018808627060531226),(1193,1085494518957400233),(1194,569514684466311526615089537046),(1195,824251651682672790),(1196,136905574121681),(1197,73451025232217533425541270),(1198,132505043984519),(1200,134156526256305),(1201,4169432588351825379376),(1202,4169450606599229603919),(1203,1950088878576943126),(1204,111225344855148633803726895),(1205,786491),(1207,1288077325875011610),(1208,13208413754460270772294),(1209,8781492448434943303819),(1210,1094498966815826075),(1211,1121530463808970968),(1212,8929066404872709161106),(1213,999917878961627271),(1214,22482264144),(1215,436893149622255630),(1216,436892599530545169),(1217,999914579554689163),(1218,842273747041968275),(1219,11437373169657520209951),(1220,100949475365906288218857546),(1221,4464580488581832212536),(1224,1288072926217846801),(1226,72543150055174819788996655),(1227,1022435325195247754),(1228,15503966415),(1229,116009685147786),(1231,4169401053257285435439),(1232,95669055742095),(1233,36574175471422335386845231),(1234,1022413884181561479),(1235,98967590600871),(1236,8191322730068435910791),(1237,13577312603837364265008),(1238,1771099123350428106766),(1239,968372336846889098),(1241,18777455058678043701574911936702988319),(1242,12618009843415447429145),(1243,3210102802481504575502),(1244,8892141389879100956840),(1245,15532703509395867631641),(1246,968374537145409671),(1247,1116992773347090489),(1248,710650429112027053534472577049),(1249,123616834470152191827386402),(1250,4169432579004432842800),(1251,999917328870269063),(1252,1121528812863414441),(1253,100957333674372041076760650),(1255,532370438769445160685529145479),(1256,2744641),(1257,132506655146199),(1258,28991823952),(1262,133605830860978),(1263,12618009843414642122777),(1264,411078048925822023393198867443441444667426),(1265,21542740056),(1266,436897546729127992),(1267,14352192925980401221638),(1268,122060220342407),(1269,2066283055127776673814),(1270,8929070911221921120426),(1271,12618099930801560543254),(1272,130857387704486),(1273,238054401105946),(1274,9187320823005027131558),(1275,4169432588351825109009),(1278,6715326495144419672203),(1279,132506654728337),(1280,1445717609303179343),(1281,7637866378407462453382),(1282,1121529914052772018),(1283,1094478076094898330),(1284,103366643761311),(1285,127008828539047),(1286,127008828088479),(1287,87971601793166),(1288,134156593365165),(1289,71939277589826895562850446),(1290,1288077325875011598),(1291,134156727894231),(1292,8965887822230742818955),(1293,544988885588344857),(1294,71939572589096243238879400),(1295,999914579554689183),(1296,851283146058317978),(1297,102816485294234),(1298,819754099772031030),(1299,8781690607368437637255),(1300,71939277553795349765021835),(1301,69520872399639044158505094),(1302,8781546491630270398599),(1303,936862535235526815),(1304,3579064711052628934670),(1305,1094478076094660755),(1306,36574175471422335722389542),(1307,7637771781922016583734),(1308,73449180359634182921601158),(1309,73450582312183234219262006),(1310,1121529913046163637),(1311,103366643761299),(1312,11806425149670160793647),(1313,86749577827021124096458808),(1314,11807033199947460124720),(1315,117657945587801),(1316,1103514961828012178),(1317,4827785482278861670450123736801302),(1318,8781690632659352559758),(1319,16174669997),(1321,963857191877664907),(1322,98416425255046),(1323,8966135548799832473746),(1324,133605831139506),(1325,133605831139509),(1326,113647623771502378138214455),(1327,8966135551548611543186),(1328,6789163015433742393479),(1329,1040432681274695830),(1331,71939609680754869359984774),(1332,69823804979453883109982342),(1333,9003105609685251973279),(1334,8191282213064751079562),(1336,128108004565142),(1338,6899911046515867697290),(1339,1089998117846245511),(1342,8486322008206566809616),(1343,8965964399368870363290),(1344,963870386017198219),(1345,13873054991866326212696),(1346,8523224525001234464906),(1347,133606099361970),(1348,529900905699019345577358123150),(1349,1035927976296177703),(1350,1080966725309087856),(1351,1040445877024710791),(1353,1121528814340243664),(1354,927828394320977935),(1355,12322888959833724805134),(1357,31133086873890274500878350),(1358,12617969311018801094687),(1359,927843788423544859),(1361,3209985700644520189966),(1362,12322934001327489499150),(1363,927828388952268815),(1364,9150512881256066572303),(1366,837768498281513018),(1367,8191142586633432539271),(1368,8781460923787441963176),(1369,8781442908838840983698),(1371,8781496958631842013357),(1372,810742502202261534),(1373,98967590600768),(1374,6899893027719043416128),(1375,824256600088977543),(1376,788217355763310656),(1377,1085464278964977830),(1378,8191196629278802469006),(1379,544999333096521784),(1380,8486434611399444652175),(1381,8965959888621007880326),(1382,102816283992218),(1383,999910180568653971),(1384,8523328107792261324935),(1385,842270997188419627),(1386,102816753819818),(1388,1121523314097250473),(1390,1099009713335787658),(1392,1089998668676251814),(1393,833262149740863630),(1394,1080977169931051089),(1395,1099011915781652655),(1397,132506655072432),(1399,788217355763310608),(1401,8191142586083341156487),(1402,8191322738864864575623),(1403,1585320401054588945),(1407,16175194339),(1408,73147502307052189104947339),(1409,136905507045564),(1410,7600878270131204579382),(1411,73451025160138496763117707),(1412,55617229250799540561395848),(1413,16108069035),(1414,71937986160098153797369995),(1415,100949106403997718168330257),(1416,134156526256300),(1417,549710667370013839713662861458),(1418,8781442908838773792903),(1419,6494042137350181625991),(1420,788223404620783751),(1421,1071953480082710663),(1422,8228076619823022727334),(1424,932341341542989959),(1425,193521630584911),(1426,133053390503966),(1427,1071958978312134825),(1428,1121523315976298665),(1431,1040432681274704047),(1433,1117025764669620397),(1434,10551893424772149927961),(1435,1099011912291958931),(1436,12483543070),(1438,111613048217770),(1440,842269349062525062),(1441,133605830877365),(1442,1085495067505451184),(1443,188030850195478),(1444,9150548930945954291766),(1445,136349643120727),(1446,136353804386393),(1447,5829855740962542395422),(1448,91819892498566),(1449,7896134288640320413774),(1450,9187577549076723065042),(1453,96722847061618768717815864),(1454,1071953480082833547),(1455,1116946039875231808),(1457,6936818041062713122950),(1458,15503966383),(1459,8855364996965891448886),(1460,13624508557),(1461,7600878300365559554063),(1462,1585329197751664719),(1463,3579060207452397232153),(1464,130855776895118),(1465,100949106403997718168084494),(1468,73448995838140904985714752),(1469,34155069282441684479819793),(1471,824252750724522122),(1472,6789226074074862731402),(1473,927820695659610193),(1476,1117019159009247337),(1477,8781460923237484789902),(1478,1116991675178483832),(1479,1022439174761242778),(1480,73148203404937372401549450),(1481,130304208887976),(1482,31132754692872166214721561),(1483,124806650757288),(1485,569500176249437327708670844975),(1486,1288072926217814033),(1487,13872496542763753201720),(1489,123615100178952994481725446),(1490,97318457401482),(1492,1094478076094898346),(1493,1094477526137757831),(1494,927820692370874383),(1495,136905506562217),(1497,1117025764334076084),(1498,9150675063623774535852),(1499,8560311685525890449543),(1500,12618036865013211848726),(1504,9150675063623774535857),(1505,122060220358806),(1506,1040432681274720431),(1507,8523238036351483216022),(1508,1071983720075288745),(1509,8486430102296889712670),(1510,8781492448984833540251),(1511,132503769030773),(1512,15973671119),(1513,1523776),(1514,102816485359770),(1515,133605092581515),(1516,19647258430254539801411598),(1517,102264246001680),(1518,436892596644823057),(1519,98967590600810),(1520,824254950418882710),(1522,98967590625448),(1524,8486430115490425069607),(1526,136905507012792),(1528,8191282208666905895050),(1529,1523808),(1530,12483493912),(1532,15680196381248863199246),(1533,7896044219949998620695),(1534,963853891262038105),(1536,9150620988537844391975),(1537,133605562704022),(1538,16309215382),(1539,16309362903),(1540,16309215441),(1541,4169401053256077271062),(1542,12322780866295170981919),(1543,11437373169657520111647),(1544,1441214007528095791),(1546,968367938397724810),(1547,2398328957001978265617),(1550,1117025762857664601),(1551,122601989398551),(1552,1099011913835569335),(1553,34154552728568326877552662),(1554,1076485117055426698),(1555,8781442908838773768327),(1556,436893149622255686),(1557,134156593356973),(1558,112736502093620529255030818),(1560,1040432681274515591),(1562,10847144907794660253719),(1563,842273747645841542),(1564,1094478076094898315),(1565,127008761110703),(1566,8781650092566125264911),(1567,8523395675534191108231),(1570,1094477526070108243),(1571,8781582520977380950155),(1573,8781582524825738797191),(1574,8486466127797655748697),(1575,846824436014648203379881992214),(1577,6288136293114493781555763174891542),(1578,1071953480082833423),(1581,1117024663345430617),(1582,1117010367815032890),(1583,136905506619545),(1584,14362820694),(1586,132507124605104),(1588,552177781629452632989154664463),(1590,10884029392041627942946),(1591,36574175471422335386771481),(1592,136905372278937),(1593,16175055023),(1595,8191070525740389941387),(1596,36574175471427284128694297),(1597,846779546229653676),(1599,569517102317950776764696772622),(1600,132506990731430),(1601,122406174417886809864421391),(1603,73753441132027985081565363),(1604,36574175444400737622548505),(1605,8191196629278802469009),(1608,15839207605),(1609,8191142586083274047633),(1610,6161428719241707831310),(1611,16712097976),(1612,132506990731409),(1613,7969822186296535220247),(1614,1085498367650693265),(1619,16616688747293212372292601788047179791),(1621,1441218405574606903),(1622,842273746907775115),(1624,6308998163283954548750),(1625,11806461178466844139537),(1626,932356186828841102),(1627,8191070525190499868718),(1628,65288746528713412862705809),(1629,10588822942266880737311),(1630,34155069282443883503075345),(1631,11806956639300933394492),(1632,55012581810496695578968118),(1633,28790497368),(1634,6899906537966827364490),(1635,9664159760),(1637,1121496924475957398),(1638,6493907013966452818001),(1639,16242229350),(1640,1771099121151404851217),(1642,102816619544723),(1643,188022327369750),(1644,1441187618577784849),(1645,2398346971400487747601),(1646,7674638252319962153100),(1647,16241590296),(1648,936862535235362958),(1649,108202661326189092844003375),(1650,67103131409340233508110474),(1651,960671696029278924051612762146),(1653,8781492447334156582958),(1654,9187564045974892060841),(1655,1602473784304346536324238242103311),(1656,15237406969485557424159),(1657,122607760752670),(1659,819738700904136727),(1660,193522167455831),(1661,1044962122311065646),(1663,12987624852547017826321),(1665,175934343479352),(1667,3210026235790281293849),(1668,8781492448434943303822),(1669,4464548962834684805175),(1671,1288072927291629590),(1672,10551929466763308425241),(1673,8781474434036165386382),(1674,136903694655641),(1675,2398324453952576544793),(1676,67102836166825372622725142),(1678,4169401058205087793199),(1679,8228076619823022727337),(1680,103916399558752),(1681,1000285777286429105597358293021),(1682,8194885798074592952549515871928349),(1683,1085466478256726161),(1685,289712426013869455805281026054),(1686,483356),(1687,12618117929806504124441),(1689,1103448435669532728),(1690,13577312604387119996945),(1691,9150404794861318774800),(1693,130307094700205),(1695,3247018815224130297870),(1696,96723215973965195295293487),(1697,594266228560839700384045252655),(1698,122608164495538),(1699,9187455931543536959656),(1701,16242032718),(1706,1982528),(1717,16242098262),(1720,132506117841041),(1724,1089997559499972679),(1735,206716307021912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344081816f00a1 0x264403e8b9d017a 0xca41068a7480a3 0x28540a980f10de2) (w 0x428a817502ee 0x16468940bd8762 0x33bc29481e681a3 0x76c06882970196)) (q (w 0xca4193820717be 0x1adc3ae831102a6 0xcbc00085150e56 0x22404180750762) (w 0x29d40de856a81a3 0x1bc4078816f85ba 0x2f4068896f02e6 0xa8c2ec80510c6a))) (q (q (w 0xd1c00282e1065e 0x1f2c2a682430692 0xec4188801b0b46 0x145439586b70eba) (w 0x428a871b0002 0x100c4448a4680a3 0x172c54b843b199e 0x28542af878b0fee)) (q (w 0x428a875507d2 0x1e2c2e58b22817b 0x428a87550eda 0xb8c19b88b681a3) (w 0x32c67785290a62 0x54c1938283052e 0x20c04480d112de 0x9ac1338bdf017a)))) (q (q (q (w 0xc444f68d55040e 0x1cac35b875d0762 0x4142ec80510eda 0x22600085150de2) (w 0x22400282610e35 0x428a80510eda 0xc941a9814c8113 0x2adc103804900b2)) (q (w 0xec4000851517be 0x32e400982d681a3 0xec42ec80d1037a 0x24a420180ef060a) (w 0x2cbc4368ccf06b2 0x14543aa85d9060a 0x1e0a068c3b10002 0x54c6678059144e))) (q (q (w 0x291c5b7894d06b2 0xfa43aa80d119be 0x18d413080050762 0x9640448d5504da) (w 0x428a80510eda 0x194c182816e81a3 0x1406880f101ee 0xec40448d5504c2)) (q (w 0x14400085150eda 0x2264fa82d680a3 0xc0c04481f109f5 0x428a833f17be) (w 0x333a068c3b1067a 0x337c5fe816f91ea 0x446b58bc91232 0x11142928429085a))))) (q (q (q (q (w 0xec419e833f17be 0x428a80d10ee2 0x32fa0edcd4b000a 0x1b4488876d1402) (w 0xcbc6b58755080e 0x352c00380d10ee2 0x9ae6aa80010a2a 0x49423789b31231)) (q (w 0x2f1c0e2876d15c2 0x1d74036891106d2 0xcfc5ef872b0d6e 0x1c0688771067a) (w 0xec46aa80010a2a 0x352c0ed826b0eaa 0x76e00280010a2a 0x4b43aa899900bd))) (q (q (w 0x76c2158a030b22 0x3440008515000e 0x27ba096c3b119aa 0x2ff42cd8809102e) (w 0x3c409383451ad6 0x70c66f82dd05f2 0xcbc096819f11ca 0xcf419f8bdf1aaa)) (q (w 0x428a80d10ee2 0x602096c3b119aa 0x164413541db814a 0x286c3aa426b8762) (w 0xbee1d5852684f7 0x4b4180827b19bd 0xcfc5ef8d55065e 0x3443b883b1067a)))) (q (q (q (w 0x9ea096c0010a2a 0x1dc413dcd55065e 0xc1e000851501a2 0xc1c329811912ad) (w 0xcfc5ef812d037a 0xec419e80010a2a 0x2394436819e8233 0x2f7c180811904d6)) (q (w 0xcf40008515067e 0x35e46a5426b8762 0x11bc0b288450fce 0x34bc28380f11232) (w 0x205c3d083ed07de 0xd1426a859b0b3a 0x337c5fe82f91012 0x111408c8d6b04d6))) (q (q (w 0x1dc41d88d55065e 0x4b4000851501a2 0x337c54d8cce8233 0x2c74180829918d2) (w 0x1d5411b840704b2 0x10a42168d6b1232 0x4b40de81190dba 0x355422280d10ee2)) (q (w 0x428a833f17be 0x9ea068c3b1067a 0x1dc208cc0010a2a 0x2f7c20181190632) (w 0x14541d8833d067e 0x10dc3aa41198002 0x4b61a285a10fe2 0xcbc06886f105d2)))))) (q (q (q (q (q (w 0x46400085151aaa 0x3554197812c8233 0x1dc417580010a2a 0x145406886f11aaa) (w 0x122c20a412d8002 0xcf419f8bdf0612 0x24641e98a1e84d7 0x205c082838f07da)) (q (w 0xefc2e589291282 0x12c46a5835916da 0x31cc2938ccf0eda 0xcfc5ef84451652) (w 0x35ac06886f1067a 0x464329812d04d6 0x9ee1d880010a2a 0x1db214cc3590bbd))) (q (q (w 0xd6449483bf18e2 0x2ca448c8ccf020a 0x35ac13d86dd085a 0xcfc5ef844504d6) (w 0x194c06886f1067a 0x428a812d0232 0x31c45ef427b8762 0x194c1d8833d067e)) (q (w 0x4b400085150232 0x4b468e876c825b 0x3554197827b000a 0x14543aa80010a2a) (w 0xf1c21c412d8002 0x1e2c3f886d30b52 0x10341a2859b0b42 0xf0405e427b85d6)))) (q (q (q (w 0x1fac136876d06c2 0x1dc41358d6b020a 0x1d7431a875504f6 0x3554197872b0d6e) (w 0x19bc19e833f17be 0x194c06886f10762 0x4b400085150232 0x31624380c4817b)) (q (w 0x1db44e183c503a1 0x1adc3ae83b9018a 0xd1417184390e56 0x1fac3c5859b0b96) (w 0x9ac6b58105142a 0xcfc5ef8d55065e 0x34437883b1067a 0x1d5409681190ca6))) (q (q (w 0x12a062c0010a2a 0xee439d876d06c6 0x16a421c83bb078a 0x16843c587f10da6) (w 0x10341a281310b36 0x3143b882eb080e 0x1cac35b875d0eaa 0x1bc43378d55065e)) (q (w 0x9cc096840301a2 0x428a833f17be 0x12e05e83b1067a 0x211a05ec41d07f5) (w 0x428a873b0dba 0x2f7c2458872818b 0x464329833d067e 0x14541d8812d0806))))) (q (q (q (q (w 0x305453841d18002 0x9ae0f8824f041a 0x2c8c3b684ab1939 0x168421487f104d6) (w 0xbac20383450262 0x355419781d10ee2 0x46432980d10de2 0x1f431a8273025a)) (q (w 0x2f7c0258075018a 0xcf40008515067e 0x428a87550762 0x2b14087819e8097) (w 0x9b405f40c58302 0x3194667876d152e 0xcfc5ef8d551112 0x46432983b1067a))) (q (q (w 0x4b420180010a2a 0x53401c8d6b1a96 0x91420387710612 0xcb46b583c1049a) (w 0x38407683db0eaa 0x352c43e863514da 0x28c05480990c02 0x59431080c500ea)) (q (w 0x2f7c0258919085a 0x194c068833d067e 0x100c00085150232 0x9ea01cc3b1025a) (w 0x6cc667404b80f6 0xee43b68bd91186 0x60421c85ab00ea 0x24640b281130a42)))) (q (q (q (w 0x1adc3ae825f0096 0x44002866f0e56 0x1d5420381310072 0xbac1a285a10fe2) (w 0x194c09680d10de2 0xcbc00085150232 0x5ea025c3b11aaa 0x2660b281130306)) (q (w 0x3bc157800d0d71 0x17b41b188b8817f 0xfdc1c640c58f1e 0x30c0f981f7029a) (w 0x2c044c184390772 0x25e435c89a100c2 0x4405f80c5052e 0x1d5420381310072))) (q (q (w 0xbac1a285a10fe2 0x4b420180d10de2 0x18d40238d55065e 0xcf419f8bdf0096) (w 0x145408c86530762 0x333421c40618002 0x3c439d888300e6 0x5cc30080750116)) (q (w 0x54c0b3816902ea 0x2f7c0238039000a 0x194c1d8833d067e 0x18400085150232) (w 0x12c31a80991232 0x166c2d0878b0fe2 0xbac20383450262 0x1d5406886f1065e))))))) (q (q (q (q (q (q (w 0x194c09680390022 0x14541d88d550232 0x147c28940398002 0xe43b883090916) (w 0x464329812d0806 0xec419e833f17be 0x343a01cc0010a2a 0x4840c0404781e2)) (q (w 0x26ea025c1650146 0x5cc66f855d05f2 0xadc16a80f1022a 0x1764588877109da) (w 0x7240b2891902a6 0x6a463d89bd1ad6 0xc9c0b481670c02 0x428a83b10072))) (q (q (w 0x2ff417c860480c3 0x54c000851519be 0x35ac1d881651232 0x31ec639806080e7) (w 0x1861d880390352 0x4540e1830105a9 0x2ecc06e80e2817f 0x2fc5ef8b930fca)) (q (w 0x59c3008325022a 0x5ba05fc32702d2 0x35ac0358a47039e 0x107c46b852705be) (w 0x2e4c1038bb3000a 0x59c300832517be 0xc9c0b2891902d2 0x145401c80bf19be)))) (q (q (q (w 0x1dc2035c3b10002 0x332c63d811f00e6 0xc9403581a50386 0xc9c0b481670c02) (w 0x145401c8061017e 0x1d52035c3b10002 0x3163c585cb1212 0x3c409381731ad6)) (q (w 0x18405f8cdf00d6 0x5940b486011232 0x1454193815302ce 0x1861d880390002) (w 0x1dc4293807300b1 0x14541d881270026 0x1ae03080390002 0xec4039c0590a4d))) (q (q (w 0xc0c04440bf8072 0x31448d40d18386 0x59448c8bc31ad6 0x1ac293805902a6) (w 0xe4000851519be 0x73c15d40598762 0x454003808914ea 0x1ec423884d280d7)) (q (w 0x73c5998ccf0eda 0x239416e8bdf035a 0x14543b881150072 0x1ac46d87a10002) (w 0x184143805905c2 0x173406f40c58762 0xb840358771018a 0x16403080010a2a))))) (q (q (q (q (w 0x30a062c3b11ad6 0x1d41dc8635007e 0x5d421d8259016e 0x16742ae85cd0692) (w 0x320c0e48004816f 0x79403a819d006e 0xd241a281750436 0x3f402285a30f96)) (q (w 0xfb448985d506ae 0x141c26a84ef01be 0x2dc3d085c10a0a 0x1d743b88bb30462) (w 0x428a872b0d6e 0x2de08a80070072 0x2dc035c30500d5 0x428a8755018a))) (q (q (w 0x2fc0a98059050e 0x2de1d88d6b00c2 0x1d54203806b0ee1 0x428a83b1016e) (w 0x2f0c6b5805900c2 0x45405f81651232 0x1ca02cc3b100b2 0xa3402c860102d2)) (q (w 0x428a83b100c2 0x1202ccd550072 0x10406040619736 0x77a035c97b13d2) (w 0x1ce1d88059096a 0xe3205bc0970c25 0x10dc098840306d6 0x1412185d50036)))) (q (q (q (w 0x1d7412c84c504ee 0x428a872b0d6e 0x150c6b540bf8082 0x100c1c683fb08de) (w 0x1e2c46d85cb086e 0x333c0ba80050aba 0x1d404a802f0056 0x352c05f83d508f6)) (q (w 0x1db450883d1016e 0x1bc401c804100e6 0x5a4300815300b2 0xec40b2891902ce) (w 0x428a8755083e 0xff40ef40418a36 0x18d45ee873b06ce 0x18040a980590082))) (q (q (w 0x59448c816702d2 0x14543aa84210762 0xdac44240418002 0x3d408286530262) (w 0x532039c6f101e2 0x291c02282250a12 0x2fe201852307f6 0x12143b882eb0a05)) (q (w 0x11bc6a583bf0eda 0x9c015838d19c2 0x37427686f1017e 0xee401c80410a46) (w 0x100c2ae87a1054a 0x5cc3c585cb086e 0x5a4300841f00e6 0x24640a9805902ce)))))) (q (q (q (q (q (w 0x14543aa83b102ca 0x6c6a540418002 0x1041b583671ad6 0x107c03981730f96) (w 0x5940b489190c02 0x14541d8815302ce 0x2e4200dc0590002 0x24003836b06ce)) (q (w 0x3245cd404187fe 0x104c15a8c73000a 0x1db44e980410822 0x1bc41d88445077e) (w 0x428a875500b2 0x6c0048b911a96 0x21fc5044073800e 0x31cc58840bf8192))) (q (q (w 0xca419382071492 0xe402c801b0012 0x104c02040c18762 0x1468780f50ca6) (w 0x10e42ea87cb0182 0x14543aa86f100e6 0x2fc48c8d4b0002 0x6c00380091722)) (q (w 0x1061d8803900b2 0x11144e98c7300c1 0x428a80590de2 0x1ac0ea832880c3) (w 0x2dec2d8863504b2 0xba4030876d077e 0x3c41fa811719be 0x21f405f89190082)))) (q (q (q (w 0xe41d88d4b1722 0x1d5400d80590de2 0x2400380010a2a 0x77c52485228083) (w 0x1ae3098061864e 0x17cc32940738012 0x97c400883d05c2 0x18d40c38ccf0366)) (q (w 0xac04b8a77000a 0x1cc03a8025014e 0x1bc41d880bf1232 0x145401c801b00b2) (w 0x52a012c0410002 0xb84329832b055e 0x26b460b883d03fe 0x18d40c3810504be))) (q (q (w 0x29404b80051232 0xec403a80a70056 0x1ac00085150072 0x2402080251ad6) (w 0x6c02c86f10762 0x9600085150072 0x320c0ce82170bd5 0x41413081b310d2)) (q (w 0x227c48c876d199e 0x1dc456284170c7e 0xb9c17182eb0ca6 0x1adc3ae844505d2) (w 0x6c02c86f10e56 0x18040658d6b0072 0x145401283b10b22 0x149a020c0050002))))) (q (q (q (q (w 0x15140d98ccf042a 0x145402c86f10762 0xf3a035c0050002 0x9841ea876d0946) (w 0x18d41e6806b04b2 0x1bc448c8105182e 0x16443008d6b00b2 0x428a80250762)) (q (w 0x602020c041000a 0x211c020406b8f32 0xec42c8860100d6 0x428a801b0072) (w 0x1f0c05e4041804a 0x1ae2588b6302d6 0x182039c3631425 0x1cc25488d70bda))) (q (q (w 0x12a43cc806080e7 0xe5c3cc860080c3 0x1ac03980610f0a 0x1641d8804106c6) (w 0x428a80390036 0x32c448c4041804a 0xec4072811d0656 0x2462030c0f10072)) (q (w 0x27c1fe88cd10d2 0x18430083970122 0x145348ccf0366 0xec422280f116c6) (w 0xe400d80590de2 0xd8c0208075004a 0x1db2030c0010a2a 0x2441fe86351062)))) (q (q (q (w 0x10403a8755072e 0x145402c86f10366 0xea4300406b8002 0x145348ccf00d6) (w 0x9400d8059088a 0x428a83630082 0x2b3a030c84700c2 0x1644300803905f6)) (q (w 0x9402080610762 0x1802020c0010a2a 0x186310832717e2 0x6c01280410f1e) (w 0x428a803900b2 0x6c193406b8762 0x337a039c3b10072 0x1fc404c8437081e))) (q (q (w 0x22c2c686351232 0x213c2c487db04be 0x7fc1418d4b0eaa 0x274c66781b30652) (w 0x2c4430083990c2a 0x1cc14b81a91492 0x184002844500d6 0xe400d80250082)) (q (w 0x145402c86f10762 0x104421740998002 0xe6430a80990ee2 0x29240d482ab1622) (w 0x1ac3008073052e 0xec4012804100c2 0x16401c80010a2a 0x428a871b0036)))))))) (q (q (q (q (q (q (q (w 0x961df80508037 0x83a020c1df0761 0x41427e82eb0fc6 0x35542148d6b0de2) (w 0x10b448c80010a2a 0xaac28640598036 0x1dc4116848517be 0x1454141851b00b2)) (q (w 0x104251801b0002 0x6c01c83b11a8a 0x2a4c67680548083 0x1db202cc5250ad2) (w 0x12e41948059004a 0x148c6a2841b0562 0xe41d88041004b 0x24642148d6b0dba))) (q (q (w 0x145400d8755085a 0xe401240418002 0x1d542148d6b0dba 0x246400085150762) (w 0x12012c01b085a 0x8dc5e08261156e 0x1db41df8051176a 0x35ac36e85250072)) (q (w 0xec46aa87550852 0x10b448c80010a2a 0x2f8400840518036 0x2dbc494865301e2) (w 0xd6421689190eaa 0x128c5ef8953199e 0x1040008515004a 0x35ac36e8051088a)))) (q (q (q (w 0x1202cc01b0852 0x7ec58e82dd008e 0x1641dc84cd03e2 0x8dc20387cb04b2) (w 0x1b742928771041e 0x35543aa84291ad6 0x6c21689190082 0x9402884a317be)) (q (w 0x21ba023c0010a2a 0xc0c4e4808903d6 0x1442518bdf008e 0x149400085150762) (w 0x601280410036 0x10400082871a89 0x61d880390036 0x331200dcc391471))) (q (q (w 0x2474221819b0396 0x32b2012c0011336 0x94000801b0642 0x2eac16c86bd038a) (w 0xb6400d8a870002 0x240201cc0011756 0xb64012803902d2 0x960008bab0d7a)) (q (w 0x5a42d285d70d49 0xe60a9832f02ca 0xc0c52181a70e41 0xd1455d86470e26) (w 0x15743c585c10b36 0x1412020c2e102e6 0x102c40b87a1189e 0xd1434a859b0b3a))))) (q (q (q (q (w 0x2ae434386810606 0xb8419f80410c7a 0x4840128001065e 0x54c01c8127022a) (w 0x2ea44808ad5130a 0x3c401282e10002 0x13dc35582108073 0x10600080070352)) (q (w 0x25d2023c24703dd 0xb441088047134a 0x42ed8007004a 0x239c01c83210082) (w 0x2c0a028c115004a 0x10402880d11726 0x10601c80010642 0x1ae402389a50e91))) (q (q (w 0x176c0208a071116 0x941688001000e 0x39c1ce40418072 0x6c190820d032e) (w 0x11e01c80010082 0xc840238a190d71 0x4020801b0072 0xfbc29e874a808f)) (q (w 0x166c2d088170fe2 0x1c4c43c871480a3 0x24445a68051068a 0x30841e9842d01d2) (w 0x1bc3a484430a3e 0x11c092811b032e 0xc8419780f105c2 0x88c5f283010606)))) (q (q (q (w 0xe4020801b0566 0x25d200dc0250002 0x20ac0b481670a5e 0x6e000801b11f6) (w 0x10b400088ed1091 0x13ac4a188e8804b 0x29ac230803989da 0x3224380404191c6)) (q (w 0x3c402040478e12 0xbe409286b118c2 0xb640888bf517a6 0x416b80250b2a) (w 0xe427340418036 0xbe402084430073 0x2fd401285950d62 0x3c4092811118c2))) (q (q (w 0x45e982d705b2 0x23b44ee40418036 0x421681ed061e 0x16609a84fd0082) (w 0xf9c2788c2d0be9 0x4dc178833300c3 0x1c1c35b83450692 0x1ae5e9800109a2)) (q (w 0x4dc10d82a900c1 0x146434f83450692 0x14146c7850700d6 0x205c2d185550c06) (w 0x2f4c00084d10b8e 0x11c563896a80c3 0x13b44888b65000a 0x1841f783d309d2)))))) (q (q (q (q (q (w 0x1041708bd3085a 0x16416f812518c2 0x110c227801b0002 0xb7c0928c610072) (w 0xb84000801b00b2 0x2d4463b40398082 0x110c1ef81cf0a5e 0xc3c27b89dd09d2)) (q (w 0x421682df03da 0x1ac401c40478082 0x4d402380f1024a 0x317201cc4fd0036) (w 0x13f4630840712d6 0x4440008c05008f 0xf64231844280b3 0x2834221406194b2))) (q (q (w 0x139a035c00109d6 0x180c28284ed11da 0x104170842d102e 0x2fd408882df00b2) (w 0x1ce000801b0072 0x13b456389110ead 0x1d42478a0b09ce 0x73c0028b510302)) (q (w 0x6b4170842d0396 0x233204cc11105be 0x724212834907fa 0x6540c081830b46) (w 0xb6c56488a50c1a 0xd6427685930a0a 0x264221892509ce 0xf7c03983ed06ae)))) (q (q (q (w 0x184630806b07a6 0xc0408882df00b2 0x2f4c216803917ea 0x104170801b0002) (w 0x172c4848d028073 0x100c02883ef102e 0x3c42c9885118c2 0x129c22e83d307b2)) (q (w 0x110c27482df095a 0x13cc0128bf50a4e 0xe42ca83051092 0x4216804105c2) (w 0x1bec0ad40258036 0xe600b816d0d3e 0x4e409b831700a6 0x15541a28177019a))) (q (q (w 0xfbc2e385a30f96 0x56a020c0f71226 0x14c00b816d0d3e 0x33409c8137062e) (w 0x1f2c2aa817302ee 0x165428288090c1a 0xd3c27484ed09e6 0x407b804107a6)) (q (w 0x5e00d80251672 0x4dc02783170071 0x265c0b981770272 0x155406682df01e2) (w 0x1414404860d0f96 0x13cc187859503da 0xf6427484ed056e 0x2f4c00b8c6114b2))))) (q (q (q (q (w 0x2fd40128b390002 0x110a01cc2e10036 0x29643bc804f86d2 0x110a02cc00100a3) (w 0x1ac4424885108fe 0x401c840300b2 0x117c22140398036 0x4030cbed1092)) (q (w 0xbe400b406b8072 0x2fd463086b1002f 0x6c0358bd30b2a 0x142ba88ea80e7) (w 0x168c1a48259165e 0x100c27685050c1a 0xf6402c844309d2 0x2f4c17c807314b2))) (q (q (w 0x2fd4000806b0b2a 0x110a035c0390036 0x296421480739222 0x1ac000801718c2) (w 0x1ac200bc01b17ea 0x26600d840300b2 0x165404c801717a5 0xe40358a050036)) (q (w 0xc1403040178002 0xb5a01cc0170002 0x2f1400840619416 0x186221801700c2) (w 0x11a035ccc70c49 0xe42ca840300b2 0x1aec2fa40598036 0xd1428385750552)))) (q (q (q (w 0x168c3d080050692 0x3c42ea85cd1042 0x10746308879086e 0x13b427483d9083e) (w 0x16410b844f089a 0x9fc5f984431222 0x5c5e9830105fa 0xe42ca806105c2)) (q (w 0x2fcc56380010036 0x16401c859505c2 0x95a02cc01b00c2 0x2d74104825906b6) (w 0x2afc078810b0342 0x149400881cb1042 0xbf45e9827f00b2 0x110c03082e10602))) (q (q (w 0x6c00b80251672 0x16420c84ea80b3 0x129c23240618002 0x2db428088eb08de) (w 0x141204cc5cb0c06 0x128c47540bd828a 0x11c0a28ac6817f 0x29642ca80f117e6)) (q (w 0x16427384ed0036 0x2f2060c0390002 0x11c1f788170c06 0xf4c27384ed0b2a) (w 0x16452c8c6109d6 0x30401c801b0002 0xd9461e8176817b 0xfbc25685c70f96))))))) (q (q (q (q (q (q (w 0x16545f9804700da 0x33ea062c11518c2 0x1f2c04c8d0f06fa 0x1b41f785c7102e) (w 0x3142c98bf3008e 0x26608a8c610b2a 0x31845f980470f4d 0x30405e80990772)) (q (w 0x5c0128b3900c2 0x6c52c80390b2a 0x13ac1e984e709da 0x33c200bc00100b2) (w 0x34b4331401b87a6 0xe62558580804b 0x139202cc42b0165 0x12c4414406189e6))) (q (q (w 0x2ce21987ec8133 0x28a205ec4ab0325 0x10ac16d40c18962 0x3262578a26818b) (w 0x287a065c42d0db5 0x10cc0ed40d1885a 0x37e0068a6c81bb 0x256a070c183114d)) (q (w 0x11242fa40e3895a 0x4660b08b0c822b 0x322208dc4ad1229 0x2a24491411d881e) (w 0x1b627e806c823f 0x462096c00d160d 0x97c0f14119813a 0xdd4221413580f6)))) (q (q (q (w 0x10a41ec8a590802 0x25bc0b9813101e2 0x21d20a2c0170002 0x100c463414b8856) (w 0x5861ec82bd09d2 0x261c282801d1a55 0x28520b7c053181e 0x2dc20c9c15b00a6)) (q (w 0x2b4c4d64195895a 0x29c613419f8fd6 0x43c57941a78962 0x11c45b28718838b) (w 0x1c8413a85070e3a 0x168c3018345157a 0x2d341f785c7102e 0xfa40008ae704aa))) (q (q (w 0xad4197832d17aa 0x13a41e98327002e 0x3c419380010a3e 0x238a0e7c1810062) (w 0x40e78849184a 0xcb41068327067e 0x60400b83e9025e 0x39c28f84e8839f)) (q (w 0xc9c0008181039e 0x21f41ef8196839f 0x40e780a90146 0x73e216832d041a) (w 0xa841f380cf02fd 0xbbc4508137058e 0x163c2aa840b01f2 0x5fe40b86030b8e))))) (q (q (q (q (w 0x21820e7c165039d 0x594491832d067e 0xfa400b81cf085a 0x30044888cfe839f) (w 0x1cd20e8c4070c76 0x18bc3a988371176 0xb241f781b303a2 0x168440288170fe2)) (q (w 0x21e20eac3450b36 0x1c8438a81db880e 0x97c0e8879483bf 0x7542b08d3710f2) (w 0x35042d087f1085a 0x74441183ee83a3 0x77c6a0859b102e 0x50c0a083d31066))) (q (q (w 0x5f406880f10306 0x1ae44d0806f0302 0xfa400b8001000a 0xcfc197842d039e) (w 0x59419681ff1246 0x4241ef8ce483a3 0x74410681c5032e 0x42168165065a)) (q (w 0x10dc5f94109839e 0x5340e8c403039f 0x1fc4087800901de 0x9640f983490b42) (w 0x164c3f88af683ab 0xdc65980a50b42 0x2fcc02e837b00d6 0x140d28595021e)))) (q (q (q (w 0x29840f6842d155e 0x183c0a483810806 0x93a02ec10f002e 0x73a052c0a3037e) (w 0x32cc0f1c5a10fe2 0x11c03580a5000a 0x754077805d0306 0x2400381a50426)) (q (w 0x5c307859505d6 0x1c448280be80bb 0x1ac65985a10fe2 0x1c0c18bf3008e) (w 0x2458482350b2a 0x1fc40e84071821e 0xd1407785a1029a 0x28d447540a5865e))) (q (q (w 0x164c4928a4f06b2 0xdc51781ad039a 0x11c0a687c70702 0x241f480a301de) (w 0x141205fc595021e 0x60c201827d179e 0x1e840778147029a 0x1c412c83490b3a)) (q (w 0x9fc05280bf000a 0x241f4805d061a 0x183c2ca82eb021e 0x17602280170212) (w 0xce434f83590229 0xd2432e83ed0a0e 0x168c40b87a1068a 0x73c2ea85cb0b9a)))))) (q (q (q (q (q (w 0x12d44ae8593004a 0x324c31240718536 0x15d432e826d000a 0x2db42ea85a30692) (w 0x2962168593004a 0x15d412c80990009 0x2fcc05289e30692 0x13a41e9807111d6)) (q (w 0x1740d484f70426 0x42ca82eb008e 0x42400b860f07d2 0x218a02ec10f000e) (w 0x2db421d85930772 0x1c2ba85a10fe2 0x105c4bb40718012 0xb8462f409989e6))) (q (q (w 0x10b45b2800500e2 0x2124221809911d6 0x11fc42840718002 0x2fcc03880998806) (w 0x402e88490886 0x172c0e7405d8212 0x10244da8071902e 0x2fcc1e9860f17ea)) (q (w 0x17400084f309d2 0x2b1a052c0170212 0xc4c16340bf85d2 0x5fc2d1858f068a) (w 0x13a41e983ef0b8e 0x1ac45f980bf09da 0x3e417480a50b2a 0x4268805d17ea)))) (q (q (q (w 0x5c084860f07d2 0x296203847280bb 0x1a8405fc9e70a61 0x2fc30041478d3e) (w 0x2fe0a385190d6e 0x9a412e8cb700d5 0xcdc0124147885a 0x1d7428c8702839f)) (q (w 0x75628c86fa83a3 0x101c4f141ef8e56 0x86c0a380be83e3 0x7440f883450692) (w 0x73c4f240bf83de 0x3fc0838bf5017e 0xf7c05280f101f2 0x101c175800107a6))) (q (q (w 0x2fc69984e8817f 0xbac02e8001080e 0x5c084860f0b2a 0x21e205fc10917e6) (w 0x2fcc5fa80f9083a 0x11fc4288403082e 0x110c1ef819b02c6 0x2fc42484f309d2)) (q (w 0x5c307800100ba 0x4245e98109085a 0x6cc238889680bb 0x4262038ac6817f) (w 0x2fca020c40b0081 0x2ce408283d3014a 0x29600b860f00ba 0x223a0a3c3e9008d))))) (q (q (q (q (w 0x14c00f818d053e 0xfc410d81dd01ae 0x285416482c7153a 0x163c40b834912de) (w 0x183430185a30f96 0x13b40a388090a0a 0x417580a509d2 0x4145e981ef03a2)) (q (w 0x5c307805d1672 0x41403883ee814b 0x13a422183d30132 0x2942ca884909e6) (w 0x5c000860f1672 0xcf45cb407180ba 0x2c2c1954099867e 0x11e404c8b03083e))) (q (q (w 0x13cc42889030886 0x29603880011092 0x65206bc41f064d 0x9840cf874100ea) (w 0x326462d41959816 0x1466d863b032a 0x107420c875b16ca 0x35c1978521083e)) (q (w 0xfa400084e70886 0x1a54082872100e2 0x100c05286f700ba 0x10642934195802e) (w 0x7841338ce6833f 0x14a41978347068a 0x25bc0a98155064e 0x171c04185a30f96)))) (q (q (q (w 0x1dac1ac83f3136e 0x67c25584af0eea 0x1d8c361873107a6 0x17bc00a8675020a) (w 0x211a041c3df0aae 0x20c3a0819f8856 0x109401983ae8107 0x1c01f86b9029a)) (q (w 0x1f1c1cb83ae839f 0xb840e781330bde 0x196431d83cd0a8a 0x1e342c2807500f6) (w 0x3004254877504c2 0x141f488bb0a4e 0x5c37b87210106 0x10ac077805d0d2a))) (q (q (w 0x100c05283df00e2 0x73e000819509ee 0xc3444e80ef0299 0x71c4cd80291022) (w 0x1dd2014c007035a 0x299a0e3c4a70f1a 0x1dac0e3846d0052 0x22c4db835706b2)) (q (w 0x1bdc082872107a6 0x73c3a04029800a 0x13dc26e80830052 0x1bdc39083df032a) (w 0x420180a50d2a 0xa6038805d002e 0xb8c0418ca70009 0xcbc0aa8347068a))))))))) (q (q (q (q (q (q (q (q (w 0x1f2c50a83270cea 0x244c2e381530b46 0x1b0c3b18105153a 0x1a5437b87210e62) (w 0x1c402e80170002 0x226a041c02907a6 0x171c48985a302a6 0x1b9a0caca9d020a)) (q (w 0x3ee0ca86f301f6 0x3ec3718aa71a7d 0x1fc45b6868881f7 0x1a1434885750b42) (w 0x2fb417080fb0d02 0x2bfc22e84ad000a 0x1c207dc84911ee 0xdec23540d781ae))) (q (q (w 0x35c04c819583da 0x110c07d847f17da 0xa40418849014a 0x17400b800107a6) (w 0x12b4153402980e2 0x20b4010874100ea 0x10dc00285d504c2 0x35143ad877516ca)) (q (w 0x1cc41c0851b1186 0x110c3f487630d86 0x20e201800109d6 0x3512021c04303f9) (w 0xa427480710a3e 0x2bc3ad40a58002 0x1a543ba80a516ca 0x1b0c398872100ba)))) (q (q (q (w 0x13ac22187e90ec6 0x3252052c0010052 0x21ac640808b04b2 0x2be639851b000a) (w 0x2bc06bc41b0739 0x41403880a515fe 0x17434a80170dee 0x13ac22187e909d2)) (q (w 0x110a052c0010052 0x4057c4eb1176 0xa43f480a50e82 0x42434440298002) (w 0x3ee459867c814b 0x140c1a2829f0229 0x96c13087a10b36 0x2a8c2ae878b031a))) (q (q (w 0x22c687881110ca 0x96c08a41c7820a 0x1b8c121882d05e6 0x363c28086e50d36) (w 0x17343e587a1142a 0x101c67c808b0baa 0x73e27e882701f6 0x42437581c70e29)) (q (w 0x2d9400281cf014a 0x13ac221844f01ae 0x5c00084e909da 0x296014807100ba) (w 0x35e08481c70dd5 0x21dc12c847b0c45 0x1bcc2ea85a30486 0x1a6c375882d19f2))))) (q (q (q (q (w 0x113c06b844d0dca 0x4542fd83e4838f 0x96c13087a10ace 0x15740c882a1035e) (w 0x2854551881110ca 0x35c22681c7020a 0x77a06bc08b089e 0x35c0c8c6e3020a)) (q (w 0xce408a40d789fa 0xd141a48507066e 0x17542e685a30f42 0x196c2038cf9133e) (w 0x35c34086770d12 0x2d9400240d7889e 0x1a2206bc4d101ae 0x2ee20d7c6810a3a))) (q (q (w 0x1bac3a981c7820a 0x168440b87f119f2 0xd140c841cf8b36 0x64627e81af039e) (w 0x6440e7c32f064d 0x17400b800101ae 0x107c1e9802900e2 0x35e0528419083a)) (q (w 0x120c026846103f9 0x147c51284e70a4e 0x9645ea8327067e 0xd6437781cf068e) (w 0x168c40b86e307da 0x21e42ea85cb020a 0x209c07d840719f2 0x406b82e1056a)))) (q (q (q (w 0x13f4038805d002e 0x107420f83d30052 0x2852026c0a50832 0xf4c05740a582de) (w 0x33e42e58817153a 0xa40008715080e 0x13438880170dc6 0x35e229835e815f)) (q (w 0x35e06b80d907e5 0x1bbc3798a8309cd 0x425684a90886 0x1c2c37940d9802e) (w 0x1423584c9035a 0xd9423781ff174a 0x110c280832b16ca 0x13ac276851f0a36))) (q (q (w 0x10741cb842109d2 0x10ac05780710002 0x1e8406c85d50a82 0x208c3758cf90b9a) (w 0x13437383e909fa 0x79a0b7c029002e 0x2d42948265066e 0x188c08180fd02ae)) (q (w 0x1d451b817702ea 0x1a6c37287850c82 0x3640b7842b0dda 0x17342d187cb0f42) (w 0x1bac3308cf90baa 0x5c00086e71046 0xa427e807107d2 0x29206cc0af009a)))))) (q (q (q (q (q (w 0x171c39387cb0b1e 0x107454e891310f2 0x13b427483d3083e 0xc4400084d10a0a) (w 0x364175810500e2 0x62a052c029015e 0x2d1c1f88053003e 0xd1450a896f130e)) (q (w 0x168c3e5858f102e 0x1344052860d0c06 0x1c418883e90002 0x2bc06c82eb020a) (w 0x7406a401f8052 0x303c4c3833700a6 0x163c1a28a1512de 0xe7200ec5a30f96))) (q (q (w 0x1d40a98785083a 0x1c40008a1512de 0x35a052c42b01b2 0x15fc1f282850006) (w 0x14e4298856f0bfe 0x77414f8339033a 0x303c4c383450692 0x15743c5853b0b36)) (q (w 0xc9a06bc2eb020a 0x2940a984ad150e 0x171c30680d712de 0x1c9c357866b003a) (w 0x10ac00f84070ea2 0x1c4188800109a2 0x2bc06c82eb009a 0x742ea401f8052)))) (q (q (q (w 0x1c8c39a866719f2 0x2bc06c82eb003e 0x1c4188800109a2 0xa200ec04d0052) (w 0x10fc3ed401f8376 0xfbc01180ff08a6 0x13a42d7840507a6 0x14140f284ed0a72)) (q (w 0x173440b87a10a0e 0x419b8cf90b96 0x19dc33e80710622 0x163c203804d0d16) (w 0x168c1a283490436 0x7407d8681003e 0x1a2400b805d0052 0x7602e801d0cb6))) (q (q (w 0x7e27683d909d1 0x5cc011c0f11809 0x13630687cb0053 0x4c419a801f1011) (w 0x7e0008017003a 0x13a4276804d0a09 0x5c00e813107b2 0x144098404d8002)) (q (w 0x1460008017003a 0x14202ec25918a9 0x142026c04d0806 0x7409882b50826) (w 0x6aa038c4fd002e 0xc2b881b900e6 0xb1c0ee85330aca 0x19dc2c784290592))))) (q (q (q (q (w 0x248c33e80230d16 0xe2278a5909a2 0x77409b80cf0a65 0x44c16482c717ea) (w 0x2ce434f8c0501e2 0xd24001860f03a2 0xce42d185550b1e 0x2024306832f066e)) (q (w 0x100c276801f0a0a 0x296402884e90886 0x7409884d107b2 0x1c40268001002e) (w 0xcbc49180248007 0x13a420184ed1012 0x7409883d900a2 0x7e0388001002e))) (q (q (w 0x18343e580290cb5 0x13a420184ed0a0a 0x7409883d900a2 0x7c0388001002e) (w 0x12c45e840038006 0x305415a8160803f 0xdd42ae84010f42 0x5a40b386a5028a)) (q (w 0x248c19383250d02 0x296422183d90852 0x1b8c000801d0262 0x147c001801709fa) (w 0x7409883d909d2 0x2b1a011c0170002 0x8c5e94029856a 0x20c34a40038006)))) (q (q (q (w 0x1c8427480511246 0x4c41ec87e90b2a 0x147c0008017003a 0x7409883d909d2) (w 0xc011c001002e 0x1c540b683448007 0x193c2d18555026e 0x1414563860d0cd6)) (q (w 0x301407884030046 0x13b402880030826 0x7409883d909d2 0x104c15a8001002e) (w 0x4c41ec80510fd2 0xe0008017003a 0x1a5200bc4b1188d 0x1c32011c68909fe))) (q (q (w 0x2b2026c64505f2 0x1a52028c009001a 0x18b4370407181f6 0x1c74175877480e7) (w 0xbe43d640838de6 0x191c63c871c814b 0x1c5438887190e42 0xe845528b82815f)) (q (w 0x9cc2928b14819f 0x36613685b081af 0x192c3a0883518dd 0x18ba07dc7390e7a) (w 0x9d44dc4145973a 0x58617588b682af 0x120a6cae30299 0x8bc165416f8962))))))) (q (q (q (q (q (q (w 0x1bbc082868c8317 0x3661e480d88323 0x13920cec1bf0009 0x2bfc37e87050532) (w 0x9644378b4515d6 0x168c40b83490cba 0x242401285d50b96 0x2f4c5f98bf518c2)) (q (w 0x100c1c084170822 0x2fb4279885105c2 0x19420d5c4850002 0x16cc1f786ef01f2) (w 0x14577824e8373 0xb345e9857501b2 0x3dc3078b390522 0x168c40b83ef136a))) (q (q (w 0x102448485d50b96 0x318206cc2e10006 0xc30380d91806 0x2c2c279896111d6) (w 0x45818bf30356 0x144cf8bd281b3 0x110c45d8b650b26 0xb8406c83d300c2)) (q (w 0x6ac4758bf5192e 0x18206cc00117e6 0xa5423f83df0886 0x105c62f830510a2) (w 0x6ac00185d901b2 0x100c0f140d98002 0x73c1a28bd2839f 0x73e06c832f05c2)))) (q (q (q (w 0x16843f8890917e5 0xcbc5fa8bd3068a 0x301c63080d905c2 0x77600081cf10a2) (w 0x40018443190d 0x11fc0ee830503bf 0x324427981cf10a2 0x325c06c80010a42)) (q (w 0xefc38840d98002 0x1f8c37041cf8e3a 0x105c16685d517f6 0x21442358b2305c2) (w 0x11fc2c9870917da 0x10b414187010356 0x10a429280030856 0x1bf20eec00101b2))) (q (q (w 0x77438283590856 0x3642148c6106ae 0x7861df870883bb 0x3454182847f03bd) (w 0x191420b8c5f10a2 0x19fc38483bf16de 0x10b438081ab0dfa 0x10a463081dd0856)) (q (w 0x77600084f301b2 0xa9420b80f717e9 0x11fc1df815910a2 0x2ce43aa876d004a) (w 0x10b40d584430b26 0x3184279854b0856 0x146400080d90852 0xba445b40d983ba))))) (q (q (q (q (w 0x2a7458281908357 0xfb45e583ef07da 0x2db441285b28323 0x77e13a8d1e83bb) (w 0xbb408380ff111d 0x101c15e8c6081ff 0xa2c00041078806 0x79653f800083c7)) (q (w 0x2a5a0f3c21d0001 0x80a0f6c4710f8a 0x22a43b841f19692 0x240a101c71b0de2) (w 0xa0c001420989e6 0x8564558666841f 0xa10dc209119d 0xa2c001421d8646))) (q (q (w 0x251c34442238002 0x2fe42af42258dd6 0x8b65ce83c100fa 0x43608681170d49) (w 0x338a117c82b0001 0x150446d82410932 0x8c60d985bb0b6a 0x8c61188b0f0e29)) (q (w 0x8d425083eb0871 0x24c04686a4846f 0x73c38e82370c4e 0x1d421687151222) (w 0x2f4c00182930736 0x20cc39042378002 0x172c21b8cf90806 0x2854551878b05c2)))) (q (q (q (w 0x1c62123c6810487 0x1d4118c231046e 0x2340028627107e 0x1c4c38a82471582) (w 0xa0c14788d90dc6 0x1d438d800317a6 0x8de0328069001a 0x271a123c407103d)) (q (w 0x2d7a126c42907b2 0x2c543eb426781b2 0xc0008223134e 0x9a64338d0904aa) (w 0x2135c4ad0db1 0xe6c21580e981d2 0x97c03d802084f7 0x31e5d280c6850b))) (q (q (w 0xcc143c8e105b9 0x101c1f6428b875e 0xa2c0158286852b 0x1dac0a88752850f) (w 0xd9c01b428b8e8e 0xa6613d80d8852f 0xf214dc02b0a55 0xf61a4834504b2)) (q (w 0x8214fc3d90001 0xc5c0c787030df6 0x5d42a08839047a 0xa8621b85d50f96) (w 0x4d618d83150269 0x9f2153c4b11895 0x1a5213ec097014e 0x1fc467c870d036e)))))) (q (q (q (q (q (w 0x1a520dbc23d0af6 0x4d631d870d026a 0x20e415083150cfd 0x4d60db8135080e) (w 0x9fa0dbc4a91161 0xc144828f11ca 0xef435842a18002 0x1e8428382b18806)) (q (w 0x2fd417c85750b3a 0x16545e9846f0542 0xa3c0db88eb0532 0xac2150c0010006) (w 0x4001828f0532 0x2fd417c89a30563 0x23ac14c859517a6 0x6dc0008003051e))) (q (q (w 0xacc18080428567 0x14150826b124a 0xa3c13f81c3054e 0x10e00080030512) (w 0xacc0e1c9390009 0x9f4135892511ca 0x84c13f804303ee 0xa3c14481b7000e)) (q (w 0x68a021c0010006 0x1e8c28341a3800e 0xacc492826b08de 0x2f4c5fa82b105f2) (w 0x6dc47582990b2a 0xc14781a3000a 0xf245f941f78002 0x1ac61882e1138a)))) (q (q (q (w 0x9841358ad108de 0x23ac5e981a3000a 0x6dc0008003051e 0xee44e2426b83ee) (w 0xd9c022838c84fb 0x9ac24681f70543 0xa640db8043034a 0xb8420189a2854f)) (q (w 0xac413e82a68563 0x68c002826105c2 0x9ac492847117a6 0xa3c47582990b2a) (w 0x9f60db80010006 0xee45f9804712c5 0xa844758bd304c2 0x12340d18005077a))) (q (q (w 0x9ac4928471034a 0x6dc47582990b2a 0xc147804303ee 0x107427240438002) (w 0x13b43d581008543 0x104c5f98c610542 0x1654492842b050e 0x9f40db88eb0532)) (q (w 0x100c001828f03ee 0x9ac22180010086 0xee44b18bf283ef 0x11c4021840303ee) (w 0x14130826b124a 0x2f4c2ca88eb0346 0xa640008003051e 0x9844b14043836e))))) (q (q (q (q (w 0x7de14880028347 0x9ae021827b027a 0x213ec7f119f1 0x4d4630426b84d6) (w 0x27c0718005119a 0xff406080750122 0x1b425683650f0a 0xc5e9859517e6)) (q (w 0x10ac13d80d90086 0x3061358001072e 0x12b41b2891f0759 0x16542158bf300da) (w 0x280c169827b01b2 0xa4402180c1059e 0x24fa021c0010006 0x12060c0070142))) (q (q (w 0x7344f841359636 0xa1e500857484d7 0xf6452b873f142d 0x4641068a208533) (w 0x225c3ad42a196c6 0x17ba153c6eb0c9e 0x101c1f842b18142 0xe3c4bf42b386b2)) (q (w 0x1fec0ba42b7884e 0xb2215bc2b702a6 0x102c42942bb85de 0xaae1558820859b) (w 0x7260e481cb00d9 0x172c1f886cf0875 0xb3e2ae878b0b82 0x84c0d0810b11cd)))) (q (q (q (w 0xbf46038a528427 0x2b45ae8271001e 0x23ec5e942d18056 0x10c25781fb05a2) (w 0x1b2c0e5800116f2 0x208446c8a5283f7 0x9c4007828905fa 0xe45ae806900ca)) (q (w 0x7ec42d802f015a 0x72c0008b79095e 0x55a017c0430d96 0xe65e28b2f0512) (w 0xbe00086cb005e 0x2d7435285db17a5 0x436584af0396 0x8a45d48bd283f7))) (q (q (w 0x412281f30502 0x1440fd802f0d96 0x1b2c0e5800116f2 0x1af45e9402f8086) (w 0x1b2c0e5802f00a3 0x7cc028402f8002 0x217411080010502 0x12bc0e5802f04aa)) (q (w 0xa2400140518d96 0x14413a81fb9576 0xbc12a885d0442 0x1b2c00084af0396) (w 0x9bc13981fa805f 0x14601780010d96 0x2d7406481f70d49 0x12bc000802f00a2)))))))) (q (w 0x5ca017c6cb0396 0x14ec2b140518326 0x7de5eb80008327 0x20fdc8f7142d) (w 0x22194b2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,242),(1,178),(2,1425454),(5,98967590600839),(7,98967590600843),(8,14966702233),(9,1121499123834839191),(11,932341891634380939),(13,15237960912789815353375),(14,1458263),(15,14430101679),(16,8782530966338704686193726175043598),(17,1585403418879705113),(18,1523740),(20,74960116115563510707789912),(23,127005874454574),(28,8966203114338980913327),(29,1188977240734507014),(30,96722773211589328304087096),(32,460550267830307604527801688089),(33,1695927),(35,117660227412057),(37,8191196642474418495623),(38,9150422813657874776121),(39,15235473607),(40,389297484450790414671770269821276755476486),(42,98967926169768),(43,155185875094005305429377127046689518272535),(44,132505043869835),(46,1071952929722081295),(47,74962256289212361784475745),(48,136905506963666),(53,12483428368),(54,8486502173637977514081),(56,1116992773749678110),(57,1116994974383554617),(65,1117024661197946937),(68,1121499123901980838),(76,124807254859944),(82,36574175471427284195876889),(85,73450766869706963005391022),(87,74962256289203563610505272),(88,963870386419859607),(89,932341340871843994),(90,1441218405574451217),(91,1085489569879695495),(93,11843201539279130247199),(94,1094507216642728117),(95,36574175471421784959868953),(96,8486434621845811880075),(98,113810125013131),(99,62870562857093628412641416),(100,1040428282691068039),(101,103366643679391),(102,86448526675474818955157523),(103,100952906644960378473758734),(104,115462278439071),(105,29233222134314316329596799643072931737703702249482),(106,282270278373146871828672757766),(107,1004398935513636999),(108,2039994),(109,7969822201140747640968),(110,932332544376094855),(111,999912379524505747),(112,8191196638075298193553),(113,8966158069548157657238),(116,122058341539918),(117,8892402627796626956433),(121,130872972157190267312922638),(125,5030631862445306618670890688716847),(127,164713282704414588596787910232872816140298),(128,113643491678320666228826199),(131,8965955363578688839769),(132,544999333096513592),(134,968358042658750528),(138,33853797224860848480419874),(140,8781492451183856705675),(141,8523332624586430890122),(142,4464621025926280765465),(143,64685169143700175132549262),(149,2914918868504595914774),(150,8966189594743468843147),(152,14362787926),(154,1071953478471966766),(157,15975276715387683766280),(158,102264380407942),(162,10552186181290064863254),(163,102262702284887),(165,1040445877024571527),(166,4381433804788093716920691017760904),(167,7969714099905612628104),(168,1585333595798167632),(171,1085466478256726191),(173,163425615864559321056148537350),(174,9150427321111833264248),(176,4464404832802530803734),(181,8191286724913870004366),(183,16040714286),(191,103669853657478479611355161),(197,26297162157928486757777430),(200,846820507706706249576388157522),(201,1896113853104963606),(202,8781695141207453671593),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,92919940833326),(207,1695919),(208,95117554827398),(209,34155991763778153507987503),(211,932341891634372743),(213,2398346975799809351702),(215,5829716110679912939550),(218,2089335797133173826439968242941962),(219,1974479),(220,846820506821127387566534443087),(221,237502632566871),(225,932338592696614958),(226,8191142586083341181063),(227,103366957998188231465033759),(228,8191178623677325320289),(231,1080977166776803392),(232,1523813),(233,1035927981531660455),(234,12483125315),(235,1035927981128999046),(236,1035927981531652230),(237,67102836166838567433854998),(238,34155954870290006558785615),(239,8892335047412259610793),(240,8855274878243026100282),(241,12550840499),(242,846779546028277914),(243,15168135349),(244,36271648864092855810228258),(246,299615645461887276137289482254),(247,1523779),(248,7626800098753644282063944331755574),(251,14429806731),(253,1099011915781955759),(257,1441288232415084592),(258,2170465435547780508135207559380998),(260,136905506881705),(263,51),(264,95669055742090),(265,614074481362280256629311094918),(266,113254932652091),(269,1121529912375017644),(270,12550758555),(271,36574286196931570010882095),(272,15168364722),(273,1532085),(274,55011954395986316409323546),(275,11142324371707046256678),(278,31133418915283601272782865),(279,102816619380886),(280,26421307065743990621355611054953078798),(281,28991823960),(283,133600260481088),(284,131955220938833),(285,34154552733074675485499430),(289,601668178753842197800000151566),(291,1508772402132869200),(294,133605092352135),(306,960738189015586725194300145681),(307,837722862978261056),(308,8781492448984833335438),(309,1071983720075223175),(317,13893066935),(318,235853365125207),(319,102266662387880),(322,1072086299601892661338254336017),(323,34155733468823776118898735),(325,12987624847057311547472),(330,12618117935304398225478),(331,7637699726526800527495),(332,73450582438284025933283474),(333,8781650092566124880007),(335,1761491),(336,589315982438984577577525534854),(338,436893146400636950),(339,74960116115554163516694566),(341,8523229028602338467990),(343,1466517),(344,74961038556363733322481784),(345,103367622153040725921095702),(346,136351656902713),(347,67103131058016026829774862),(348,1020135438933372122259253633049),(349,11437526291493953937430),(350,133605160050823),(351,14965915678),(353,4169319980767008645151),(358,12618117929805699014681),(359,5821640882809749832906627359629334),(378,34155733468823774910734358),(408,122105197422654854925770786),(413,247606446115881701997610811420),(426,1824012830304206914),(430,13577853039091116417041),(431,1468229558850871302),(440,8781618566815152193671),(471,936862535504150670),(481,12322933991431280402446),(491,16174997711),(501,106691651544554202632413198),(510,1085489569880162502),(514,15054083459546891345990),(538,193528073035864),(544,968389382498336903),(545,1884387),(547,9150427318912206028920),(549,1949911),(555,7637740263871517638790),(570,1621357445551800360),(571,12322785372643577421855),(574,1085494517749383337),(576,1094498969231777973),(586,1094475326912929942),(590,1441187618644992029),(603,86744892178375571109584952),(613,968389930576674995),(619,222109201236019),(621,1117005969499996217),(634,7464674484083645453358037196857361),(651,102266796138550),(660,14351864145614343323654),(662,1040445325121503367),(666,14942159955973048975366),(668,15089887040847405711394),(669,3449143),(671,3514655),(672,3547439),(673,108202698242195238399959087),(675,113643491624268673533354039),(676,3318025),(677,134156727894239),(680,3449113),(681,3514649),(682,3547417),(683,102816284008587),(685,136905506963679),(690,14499591230488700059682),(694,1860035030454681622),(695,3318087),(698,1441214007528063023),(700,3481903),(702,1544801200426909752),(707,20871651416),(711,3547447),(713,13825949774),(714,16644522104),(715,932341341543014539),(716,8855148803289835233310),(721,3547457),(722,711649014735487006),(723,4464634540575601393744),(726,4169432579004432842769),(729,12618036865563303231567),(731,2914918868503522131982),(732,3514703),(734,1585320400987488281),(735,8191142586633432547467),(736,3449175),(738,3514711),(744,4169432588351825117201),(745,1080944184179867760),(748,136905305325749),(750,3383655),(752,3481959),(759,1116972981198831736),(763,4169450602749730758703),(766,999886538719502471),(775,12483739702),(783,98968060395688),(814,1441187618846343197),(815,136905574113496),(822,1035930179480633371),(824,1080966175754420251),(828,1121528809910419486),(844,133605160050895),(846,819735405792378934),(848,837749804301860922),(850,80273610948672),(860,842270998531358858),(864,176479200354383),(866,4169450593402942357552),(868,963870386419859479),(874,1094477525197996179),(875,7600896314764337471503),(884,93697580623654449999962162),(895,963872582959571002),(901,11142342363015744405542),(930,1080981568514555993),(947,8855473083357954695207),(956,133605160050886),(957,4868209155767955183525491256770574),(958,131951059410991),(959,12322934001327489499206),(960,113262180851790),(963,9150233644884560453681),(965,3383583),(967,999912379524694163),(968,3247018808625449869326),(969,1117019159009239136),(971,12987624852554333225057),(974,2398328957551734112270),(975,1072112597870639041122626953241),(976,3449209),(979,3579064714901121007638),(980,3383599),(983,4464634536726706651192),(987,3088695),(988,3579060207452397428761),(989,36573843430029008950460454),(990,6899865994574729134214),(991,8855148803293056737310),(992,4464634531777360625712),(993,8781650097513927590030),(995,896317491185369236),(996,2810191),(997,3547423),(998,11142297321521979711530),(999,133606770442421),(1002,11142315338119512449038),(1003,1094477525801844870),(1005,11437526296992653131814),(1006,122060220801174),(1007,1771099123350428139534),(1008,1288059732078305294),(1013,2398346971950243561486),(1015,7969822186296669536391),(1016,3514721),(1017,13023946287331674546193),(1018,176478126465041),(1019,3481935),(1020,255041945181199821217651351566),(1021,19261038672),(1022,1035945575864393792),(1023,8781690611216795689130),(1024,2398328957002448101393),(1026,3383607),(1027,36574286156372784414244886),(1029,1071971074416623758),(1030,1072112596985051201050039861270),(1031,1544765462205054998),(1033,2810143),(1034,3247018808625449877526),(1035,3383639),(1036,3088727),(1037,2547999),(1038,1292563332980850710),(1040,1040432131183337622),(1041,1117010367546597430),(1043,136351656443961),(1046,2292159902539861842452735504695327),(1047,87971601784979),(1048,4169401035663287132174),(1049,136905506881720),(1052,436897546729127984),(1053,999901932284985486),(1054,2398324453952106733582),(1055,716152614697943104),(1057,8191196638075298168971),(1058,932341340804694166),(1059,14899863727),(1060,136905506963634),(1061,2398346971951317434382),(1062,3383631),(1063,4464404830053416173606),(1064,136905507012824),(1066,1085494517078286505),(1067,2941271),(1069,1044962120432017583),(1070,1040432130981970062),(1071,1035930175722233917),(1074,2398328957551734079502),(1075,8781492448984833335435),(1076,1771099121151404851214),(1077,132507124990128),(1079,132507124834480),(1080,3481969),(1084,67102836166825372690341910),(1085,136351858475181),(1086,999914579822854282),(1088,1035929631336022183),(1091,103366643761203),(1094,8781690634854282117254),(1096,289712427268365146958739079202),(1097,136346555850807),(1100,8781487944834846146698),(1102,1116976274834137143),(1105,13208332681418425950255),(1110,927803650880184337),(1112,1949903),(1114,1445686270402904086),(1115,2398346976349900914710),(1117,1892559),(1118,1071960626908471438),(1119,1071952929991499918),(1122,102816283967647),(1125,1693481561116835896),(1129,8191106557286322126983),(1131,122060220809366),(1132,133605092835482),(1133,3449191),(1134,1040449725315760270),(1135,999917328870465671),(1137,1949855),(1138,100616656593031),(1140,13872496542762007986201),(1141,16107651184),(1145,16040878287),(1146,31133086873890275574669337),(1147,16040878255),(1148,1042418959786412277015595376678),(1149,1094477526070509718),(1150,136905573728361),(1151,136905573081145),(1152,1094477526070542490),(1154,1585329197751664657),(1156,193520556761113),(1157,2398328961401300058134),(1158,23019135064),(1159,6715263390866586460175),(1160,16175128798),(1163,133606166692055),(1166,1094498968359362743),(1168,2066283061724846407694),(1170,15436562534),(1171,15237447501882203758617),(1172,3579064714900986707990),(1174,11437274089914821189654),(1175,157786428866640),(1176,3579064711049407315982),(1177,3579064710499651502097),(1179,1040449725517127830),(1180,932341341543014542),(1184,3579064711052628934726),(1186,1396214294534086678),(1187,3209985700644520189978),(1188,2066283061724846440470),(1189,3247018815222519611406),(1190,3579064711049407315990),(1191,8781487945385206186150),(1192,3247018808627060531226),(1194,569514684466311526615089537046),(1196,136905574121681),(1202,4169450606599229603919),(1203,1950088878576943126),(1204,111225344855148633803726895),(1207,1288077325875011610),(1208,13208413754460270772294),(1209,8781492448434943303819),(1214,22482264144),(1216,436892599530545169),(1217,999914579554689163),(1219,11437373169657520209951),(1220,100949475365906288218857546),(1221,4464580488581832212536),(1226,72543150055174819788996655),(1228,15503966415),(1229,116009685147786),(1231,4169401053257285435439),(1233,36574175471422335386845231),(1236,8191322730068435910791),(1237,13577312603837364265008),(1238,1771099123350428106766),(1239,968372336846889098),(1242,12618009843415447429145),(1243,3210102802481504575502),(1247,1116992773347090489),(1248,710650429112027053534472577049),(1253,100957333674372041076760650),(1255,532370438769445160685529145479),(1256,2744641),(1257,132506655146199),(1258,28991823952),(1263,12618009843414642122777),(1264,411078048925822023393198867443441444667426),(1265,21542740056),(1268,122060220342407),(1269,2066283055127776673814),(1272,130857387704486),(1273,238054401105946),(1275,4169432588351825109009),(1278,6715326495144419672203),(1279,132506654728337),(1284,103366643761311),(1287,87971601793166),(1290,1288077325875011598),(1291,134156727894231),(1293,544988885588344857),(1294,71939572589096243238879400),(1297,102816485294234),(1298,819754099772031030),(1301,69520872399639044158505094),(1302,8781546491630270398599),(1304,3579064711052628934670),(1305,1094478076094660755),(1307,7637771781922016583734),(1309,73450582312183234219262006),(1310,1121529913046163637),(1311,103366643761299),(1312,11806425149670160793647),(1314,11807033199947460124720),(1317,4827785482278861670450123736801302),(1318,8781690632659352559758),(1319,16174669997),(1322,98416425255046),(1323,8966135548799832473746),(1325,133605831139509),(1326,113647623771502378138214455),(1327,8966135551548611543186),(1329,1040432681274695830),(1342,8486322008206566809616),(1344,963870386017198219),(1346,8523224525001234464906),(1349,1035927976296177703),(1350,1080966725309087856),(1351,1040445877024710791),(1354,927828394320977935),(1355,12322888959833724805134),(1358,12617969311018801094687),(1359,927843788423544859),(1361,3209985700644520189966),(1363,927828388952268815),(1364,9150512881256066572303),(1366,837768498281513018),(1368,8781460923787441963176),(1369,8781442908838840983698),(1371,8781496958631842013357),(1373,98967590600768),(1375,824256600088977543),(1376,788217355763310656),(1377,1085464278964977830),(1381,8965959888621007880326),(1382,102816283992218),(1388,1121523314097250473),(1390,1099009713335787658),(1394,1080977169931051089),(1402,8191322738864864575623),(1407,16175194339),(1409,136905507045564),(1415,100949106403997718168330257),(1416,134156526256300),(1417,549710667370013839713662861458),(1419,6494042137350181625991),(1420,788223404620783751),(1422,8228076619823022727334),(1424,932341341542989959),(1425,193521630584911),(1426,133053390503966),(1427,1071958978312134825),(1434,10551893424772149927961),(1435,1099011912291958931),(1436,12483543070),(1438,111613048217770),(1440,842269349062525062),(1441,133605830877365),(1442,1085495067505451184),(1443,188030850195478),(1444,9150548930945954291766),(1445,136349643120727),(1446,136353804386393),(1447,5829855740962542395422),(1449,7896134288640320413774),(1450,9187577549076723065042),(1453,96722847061618768717815864),(1454,1071953480082833547),(1457,6936818041062713122950),(1458,15503966383),(1459,8855364996965891448886),(1460,13624508557),(1461,7600878300365559554063),(1462,1585329197751664719),(1464,130855776895118),(1465,100949106403997718168084494),(1469,34155069282441684479819793),(1471,824252750724522122),(1472,6789226074074862731402),(1476,1117019159009247337),(1477,8781460923237484789902),(1478,1116991675178483832),(1479,1022439174761242778),(1482,31132754692872166214721561),(1483,124806650757288),(1486,1288072926217814033),(1487,13872496542763753201720),(1489,123615100178952994481725446),(1494,927820692370874383),(1495,136905506562217),(1499,8560311685525890449543),(1509,8486430102296889712670),(1510,8781492448984833540251),(1513,1523776),(1517,102264246001680),(1518,436892596644823057),(1520,824254950418882710),(1522,98967590625448),(1524,8486430115490425069607),(1526,136905507012792),(1529,1523808),(1530,12483493912),(1536,9150620988537844391975),(1538,16309215382),(1539,16309362903),(1540,16309215441),(1542,12322780866295170981919),(1544,1441214007528095791),(1550,1117025762857664601),(1551,122601989398551),(1553,34154552728568326877552662),(1555,8781442908838773768327),(1556,436893149622255686),(1557,134156593356973),(1562,10847144907794660253719),(1563,842273747645841542),(1565,127008761110703),(1567,8523395675534191108231),(1570,1094477526070108243),(1574,8486466127797655748697),(1577,6288136293114493781555763174891542),(1582,1117010367815032890),(1584,14362820694),(1590,10884029392041627942946),(1593,16175055023),(1599,569517102317950776764696772622),(1600,132506990731430),(1601,122406174417886809864421391),(1605,8191196629278802469009),(1609,8191142586083274047633),(1611,16712097976),(1613,7969822186296535220247),(1621,1441218405574606903),(1626,932356186828841102),(1629,10588822942266880737311),(1630,34155069282443883503075345),(1632,55012581810496695578968118),(1633,28790497368),(1640,1771099121151404851217),(1643,188022327369750),(1644,1441187618577784849),(1646,7674638252319962153100),(1649,108202661326189092844003375),(1653,8781492447334156582958),(1657,122607760752670),(1659,819738700904136727),(1660,193522167455831),(1663,12987624852547017826321),(1667,3210026235790281293849),(1668,8781492448434943303822),(1669,4464548962834684805175),(1671,1288072927291629590),(1672,10551929466763308425241),(1675,2398324453952576544793),(1676,67102836166825372622725142),(1680,103916399558752),(1681,1000285777286429105597358293021),(1682,8194885798074592952549515871928349),(1683,1085466478256726161),(1686,483356),(1687,12618117929806504124441),(1690,13577312604387119996945),(1691,9150404794861318774800),(1693,130307094700205),(1696,96723215973965195295293487),(1697,594266228560839700384045252655),(1699,9187455931543536959656),(1720,132506117841041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x916311807d0dcd 0x9d631d807d0e81 0x1d6a140c5bb0745 0xa9a168c63b19fe) (w 0x2a2c3a9875708e2 0x3e437942a78eb6 0xf0449442d38caa 0x1ec3bd42d586b2)) (q (w 0x1bac545862f020a 0x101c2ea890485af 0x1ec50a87cb17e6 0x23ac06c859500d6) (w 0xb6e402854e85b3 0x1d454a84a90769 0xbc6275800085bf 0x16fa17dc3d3087a))) (q (q (w 0x29c1b842fd82c6 0x87459080310962 0x14b422340318b2a 0xe6c07480c0843b) (w 0x15740c98002860b 0x59434a810512de 0x6b413d86f702a6 0x2c84018c0310e9e)) (q (w 0x64e10e83050bde 0x54c0b981650d29 0x2a40bb869484f7 0x9ec196430580ea) (w 0xd1c156859b0f16 0x94c45e8259171a 0x9ee390832f0962 0x1fac29d825918a5)))) (q (q (q (w 0x17bc34a855d02ce 0x28405480a7060a 0x12c437b827b00ea 0xca40218721065e) (w 0x874515803104f7 0x59c55980430492 0x95a018c4b104f6 0x59c0188b210562)) (q (w 0x2018c4b104f6 0x29c2f781670daa 0x1d3a10ec9390b2e 0x287449b8031020a) (w 0x1bdc42282290d2a 0xa3452a80ed171a 0x59c51f832d1446 0x8742588009001a))) (q (q (w 0x5c05381a08063 0xca45c68229117a 0xc410e84b11446 0x5c2158192802f) (w 0x23643a740178062 0x1dd465e8031820a 0x1a40ab863b0e42 0x1d0412b8251011e)) (q (w 0xca4197832d002e 0x1bdc51181190d2a 0x20745ce41939202 0xcb414187410062) (w 0x1bdc51181190d2a 0x18ec1298069035a 0x1c0eb81eb10ce 0xc600b81931202))))) (q (q (q (q (w 0x46647b851f142d 0x23c02484030299 0x1ee431d89290cb2 0x2e343ad8cbd077e) (w 0xd6419f82af0e42 0x4643a78133020a 0x5c3b5874102e2 0x1bdc511832d0daa)) (q (w 0x1c194832f1202 0x12601884ab0eea 0x166c248884d1311 0x1c8413683470d8a) (w 0x60c3ad863b15ca 0x1dac3a0874f1502 0x1b5400b82990eea 0x12ac194832f1202))) (q (q (w 0x210c2df877111ee 0xc429280490d2a 0x2543c387748063 0x12612c824f1586) (w 0x4660df833f1719 0x4140a6cc050e9d 0x12403a802b0fd6 0x1bdc5118119049e)) (q (w 0x126194832f1202 0x5dc50a80f10299 0x166c58c878b04ea 0x9641148347171a) (w 0x1a5419780170092 0x240451183290dee 0xad445b40178e42 0x14940c081c501e2)))) (q (q (q (w 0x1bdc39080a3117e 0x93c29288d28093 0x4660518229117a 0x5c08c80491719) (w 0xa0c19780310fae 0x24041968a230652 0x28c0ae40178002 0x126216887c8063)) (q (w 0xa08cca330001 0x17bc0188119063a 0x23120a6c09d0146 0x534216887d01da) (w 0x28c2f780a90062 0x1f5c0004031813a 0x340048003013b 0x25404785ee81db))) (q (q (w 0x2b40348982829b 0x10a4000824d07b2 0x2b601880ed029a 0xa3c37b87fb1429) (w 0xf043a780750006 0x18ec34a87410eb6 0x3b40a680ad0002 0x3b42f740318062)) (q (w 0xc601880a1014e 0x73c0028d2704d1 0x90c1528075154e 0xa0c14786e3020a) (w 0x189c5e982230006 0x286388868117ba 0x342413482731575 0x2a9c03e80050c4e)))))) (q (q (q (q (q (w 0xa3c371824300ea 0x1a0411180030506 0x2840ac86f90e22 0x1994292842b0d02) (w 0x28638a84290e26 0x149400881950615 0xdec56c40ad8a1a 0x26469d8522829b)) (q (w 0x88c056814d172e 0x156c26f80d9051e 0x137c32f847f0006 0x156a04cc0030ab6) (w 0x2e2a04cc0990886 0x2b6292827304de 0x23a20a6c5250ffd 0x171c3068d2f188a))) (q (q (w 0x576000828f0f3e 0x77a0c9cb890ed9 0x1fec5ce41958602 0x2d3c34a41bf8782) (w 0x77e144800083af 0x210ec4e70001 0x13a4000424389ca 0x94626f80008493)) (q (w 0x2129c4e30001 0x1384000426d89e6 0xa26147800084f7 0x2146c2930001) (w 0x2364000428f8522 0xa4e48e80008523 0x214cc8fb0001 0x1a6400042a58ef2)))) (q (q (q (w 0xc0652f80008563 0x2182ca5b0001 0x28ec0004307947a 0xc4e42480008613) (w 0x215ec2bd0001 0x2c0c0004319942e 0xc7e5f680008637 0x2190ca570001)) (q (w 0x30240004325980e 0xcae6028000864f 0x219ecb370001 0x2d0c00043419066) (w 0xd4e3e780008687 0x2c92071c0e30001 0x4b4000435b89a2 0xd862688c1c825b))) (q (q (w 0x21b2c9170001 0x2b2c000436991f2 0xdb65d7800086d7 0x21b7c9010001) (w 0x2144000406180c2 0xdd6240800086e3 0x2055c0ab0001 0x152c00040bd817a)) (q (w 0xe4626880008713 0x210dc21b0001 0x41c00042098412 0xe5664b8000820f) (w 0x211bc2370001 0xe4000424d849a 0x7ee0fd80008073 0x21ccc4950001))))) (q (q (q (q (w 0x26400040a18142 0x26669b86268003 0xe76218816515e9 0x46608c8b410651) (w 0x115c1d0c29f10f9 0x5941ce843101da 0x7ee28f81fa874f 0x10c4421839d0542)) (q (w 0x5941d3820d0652 0x9cc137800e8543 0x4de16d8136801f 0x1a4434487bf0979) (w 0x7a60f484ba85b7 0x1b8a1cec3bf1281 0xf443118285850a 0xe9e372869b0dda))) (q (q (w 0x1b9434d86ed0509 0x1b9c41686e2850b 0x1bcc1428623079a 0x1bb421c85d5074e) (w 0x19f41dc86e50d36 0x102449742858dd6 0x24c34e43a79a22 0xf4c12143a9811a)) (q (w 0x1b8c15a80d28757 0xc9419384c6875b 0xec400e81308763 0x21ac114852304a2) (w 0x94625182c115fe 0x20141418a090dd1 0xf42cd801d17e6 0xf61608715104e)))) (q (q (q (w 0x282411f807b0d01 0x179c23a8bd30366 0x1c5c35185650a02 0x26417285410f42) (w 0x17542e682eb05da 0xf42038cf90212 0xf61608005042e 0x33440d68c811801)) (q (w 0x1c345048695020a 0xf431d87710a32 0x8ac002852309da 0x9e413880550452) (w 0x6a416084b504b2 0x1fe201ec4a3034a 0x18ec55483c104be 0x326c165422b8e82))) (q (q (w 0x7432c8283055e 0x178c2c785c513be 0xe1c1c585430bca 0x8ac1e884cf08de) (w 0xd64160830d0e42 0x1b7c3b58c010e82 0x4c40d281a90eb6 0x129c25584a90582)) (q (w 0x133a115c4a310d6 0x125c237839f0772 0x1fdc2f08ce308b2 0x7414182c50b16) (w 0x1cd4545875306b2 0x9c616088270eaa 0x11bc3f88435099d 0xbac3ed87bb0b1a))))))) (q (q (q (q (q (q (w 0x90424c871a84f3 0xb2c67180ff010a 0x15042c785dd05ca 0x13b42ea85cb0212) (w 0x2f4c19f852319f2 0x9e438b870f0d46 0x101c10b801d0506 0x21ac25580050366)) (q (w 0x164a042c3590946 0x136c08484ed1856 0x13b4615892481ff 0x21438c82eb0212) (w 0x8ac002827101fe 0x21ac25484ab094e 0x128c1608131007a 0x227445a8a44807b))) (q (q (w 0x5a44aa819913d2 0x96402a83291412 0x147c1418321000a 0x39426784a90956) (w 0xc6411089d301e2 0x235c19283270762 0x94401e8429053e 0x128c0d281a90582)) (q (w 0x2fcc02385a6807b 0x256426740858b2a 0x9b418d8229090a 0x31ca01ec4a3007a) (w 0x10a41fc40ff885a 0xb1c61a82c48333 0xb401582988353 0x1c6c1188130842f)))) (q (q (q (w 0x2b043658075049a 0x1b8c41f80930c4e 0x8dc3524093842e 0x39419540938126) (w 0x85e18080e58442 0x104437b80290dd5 0xc6427684030826 0x349c06140298886)) (q (w 0xefc1e086f30c46 0x1a403186eb1852 0x1a741ab837f0dce 0xa415e82a50562) (w 0xc14148838f064e 0x110c10b8221051a 0x17544f988d68053 0xaf420186eb086e))) (q (q (w 0x5a40b283090cfa 0x8a610b829f0852 0x237c01984690051 0xa7c19583250852) (w 0x1a740fb8b3c8053 0xc64148851f0052 0xa610b8221051a 0xa601481530451)) (q (w 0x237c5db82f50d8d 0x5a40b2819b0cfa 0x1b8c69286c68453 0xe3c4e5856f16ca) (w 0x37c22782290522 0xfa434d86ed0886 0x17542d183bf0052 0x1bac5b685cb109a))))) (q (q (q (q (w 0x1bdc19284030dce 0x10a446b80f10822 0x1bcc3078661053e 0x1b8c12c8a448453) (w 0x168c208841310de 0x100c37584370baa 0x8a6014822915fe 0x5cc0bb80530759)) (q (w 0x104420980f10c86 0x1b9434d86ed0656 0x17542aa87cb0b46 0x19f420186eb086e) (w 0xa411488f311c6 0xa9402780288453 0x2d4c39a40298452 0x57c0b186a0809f))) (q (q (w 0x8ae15080048453 0x34d2118c42d1075 0xcb409e42518792 0xac04f8a55032e) (w 0x2064283427181ce 0xa660488cb484f3 0xac019841d076d 0x10c21580e70266)) (q (w 0xf3420e83ae854b 0x39c099802b0066 0x98c66842b18086 0x1bc431a87650366) (w 0x101c600880c85cb 0x10e443c82d90baa 0xe0c1b8841f050a 0x10741d783b90702)))) (q (q (q (w 0x12b409882d70856 0x12a425880050efa 0xb66172876c850b 0x21c42bc822705b5) (w 0xc14182cb0b16 0x1a3c34685990366 0x1415882850cfa 0xa9425884ad0952)) (q (w 0x4cc015803301e2 0xae14f804301ce 0x89e25483cb0535 0xac073810f0279) (w 0x4f6073813c850b 0x4c45f98d1917e9 0x3c4142813d0246 0x107401584330086))) (q (q (w 0x2d3443c82a6827b 0xebc1c083830a16 0x9ec0988033021e 0x4f435c829f06d6) (w 0x12a4015843301e2 0x2dc425684b1000a 0x1752019c043083a 0x101c60082d1101a)) (q (w 0x4f609888791046 0x209c3ab823b0e29 0x143c09e86eb1516 0x504141827b0efa) (w 0x4bc08f81830286 0x10cc0be80e701e2 0x12c400284a90056 0x10c20e8b71095a)))))) (q (q (q (q (q (w 0xce14f8033000e 0x2fcc06c81db0b29 0x3c4019829f0262 0xac219841d0086) (w 0x4c2015c02b04e2 0x3c41ab83f707e6 0x107c015403387a6 0x39e2088b128057)) (q (w 0x90a08fc0f90575 0x209c4c3412f89da 0x150443884f4827b 0x98c21c85d50b9e) (w 0xcac4db872483b7 0x3c439180430dca 0x14fc2dc8177181a 0xd3c1a6834b0af6))) (q (q (w 0x1924209836484c7 0x6cc41e87250e52 0xc14486e5136e 0x8fc1a7834b0e1e) (w 0x8fe13187d50df6 0x98e3928105168d 0x2ac442a837908f9 0xc1118157007a)) (q (w 0x2482138c4a703de 0x1a0c15a86c90116 0x10a4000842d0022 0x1400182831222) (w 0x22ec160872304e2 0xa1614a872484e3 0xee423780eb0c51 0xe941cf845500fa)))) (q (q (q (w 0x2d1c2e187f70bc2 0xd441a6834b020a 0x3ae13887290e4a 0x1c3a14ac8e30d05) (w 0xa5214dc73105d6 0x3ae255844b01d6 0xf40538c270015 0xc111809d02ae)) (q (w 0x1c8c16080c10956 0x2e0f7827101d6 0xb84244831f0535 0xa0c01e82c50c3e) (w 0x17942c780030446 0x1b340ea81b308b6 0x9c4394872b0016 0x149a005c3510696))) (q (q (w 0x38c14240c1983e 0xd341a5877f0e46 0x38e398872d069e 0x1c8a075c9710e61) (w 0x166c426877f1162 0xd2c1978727068e 0x9c6005872d069a 0xb1c07880e30181)) (q (w 0x2c402884d102e 0x166c1a440c18506 0x98427e82eb0182 0x306005872d0e1e) (w 0x11fc18f8d4706e1 0x1cc41368b11034a 0x9c411182c10182 0x2c39682610006))))) (q (q (q (q (w 0x9b447e40c18e1e 0x124c39882e10976 0x17c43e687db058a 0x17942ee85410b1e) (w 0x30439481b308b6 0x1c3c13083510696 0xc141800b0e5a 0xd441a588a28183)) (q (w 0x9c644387da81c7 0x30636680c10e55 0x1f3419781ff04e1 0x168c2a0858f1482) (w 0xd2c0d989710bca 0x2c396826106a2 0x23fc162427185d6 0x124c14184bb04da))) (q (q (w 0x163c2f887cd0006 0x17942ee87310a82 0x9840d980e304e2 0x38e395800b0e5a) (w 0x3c40c18c230c91 0x1fc0c0817d0c52 0x5f6005872d00ea 0x8f424989690e4d)) (q (w 0x16ec42685410be2 0xd2c0b2817d074a 0x2c3968261069a 0x1a0c045823e82fb) (w 0x984001828302fa 0x1c8c395800b0e5a 0x14940718729095a 0x7bc06086cd0e1e)))) (q (q (q (w 0xfb420387268183 0x38e392834f0696 0x3aa0bec01f0181 0x335c2e185e100c2) (w 0x2114078802b0886 0x1cb439483510696 0x3040be87250016 0x25c442b80e281d7)) (q (w 0xd441a580d90e62 0x3ac0b2800b0e5a 0x302075c17d0e52 0x25c43988001108e) (w 0x1a0c13185c30bc2 0xd441a5817d01d6 0x3ae005872d0e52 0x5f6221826d0631))) (q (q (w 0x1c9c3bf83bf12f9 0x2c396834d0696 0x1dfa075c0eb0e46 0x1c9c1758b5b13a2) (w 0xd341a58b410e1e 0x8fe060800b0e5a 0x1c9c07187c90efd 0xd341a5887d0852)) (q (w 0x2e391800b0e5a 0x1a0c12b80750b6d 0x2c0a981650646 0x1c0e6826b04a6) (w 0xd341a58731047e 0x30445d8723095e 0x2c00085268017 0x12bc0f7800301da)))))))) (q (q (q (q (q (q (q (w 0xa005c0c101d6 0x1b940ea80c18512 0x5da005c72b0016 0x168c3e5834900ba) (w 0x38e1378b1680bb 0x372075c1651351 0x8c31e41238246 0x73613980048047)) (q (w 0x75629d820f058d 0x7be14184ed0439 0x1dac33684071261 0x172c0a88594843b) (w 0x2a5c10e423f909a 0x56402b8814843b 0x187430c840706b2 0x1f413a86330c4a))) (q (q (w 0x1742131c00b043a 0x1cf42038471115a 0x98c39c862b0e82 0x10b42148c61047e) (w 0xb52131c42b0472 0x19dc30d840700ae 0x1a3415f867f0d2a 0x10b42148c6104c6)) (q (w 0x98e005842b0472 0x1e0410e807d17b5 0x24cc31b426b86b6 0xd7401742718ce2) (w 0xd5c28b827590b6 0x2f6c03e83c3142a 0x173c3e5887104e2 0xd8411a843b0baa)))) (q (q (q (w 0x318411c826b06b6 0xbc10a826484e3 0x3f42d185290dce 0x175403c8077020a) (w 0x101c4828931129a 0x2a7c31587410e7a 0x9c439b86a70dfa 0x31841ad823f04d6)) (q (w 0x4411a842d0852 0x2c215823917e6 0xd5c13a860e80ef 0x1f2c43883c3142a) (w 0x17542e7807d047e 0x10ec0358b3911d6 0x98c0088235080e 0x2fcc11c80770b26))) (q (q (w 0x10ac2148c61085a 0xb8446540778b2a 0xd5c307803910b6 0x1f2c50a821d0746) (w 0x1e842e5884d0baa 0x1e6203843b0b9a 0x2ce403c807d00d5 0x2fcc03b8011085a)) (q (w 0x1de2148c610b2a 0x2fcc03b83c100d5 0x1de06c842b0b26 0x23aa03cccf90ead) (w 0x45210ac0030512 0x1edc28241158552 0x8fe07688ea843b 0x98e3ab8745086d))))) (q (q (q (q (w 0x9ae1dc84390ead 0x26e0c1809b02f1 0x8120bcc1b3023d 0x2c29a42058016) (w 0x9d6005835484e3 0x6d2142c00b0a51 0x2c5d141b58016 0xa6e0058c82852b)) (q (w 0x3520adc00b02b5 0x2c01040d58016 0x34e00580d28043 0x14202bc00b00ad) (w 0x14c0b9400b8016 0x1f2c2aa80d30fc2 0x10dc44e85d50b46 0x45c07386f30caa))) (q (q (w 0x1d7c19580f1024e 0x8fc14f84290d76 0x1c740b882bd0806 0x3ac34840518eae) (w 0x146214824d00a2 0x1954141832f0355 0x1c7408988c51412 0xdbc379832b01e2)) (q (w 0x2a3411f85d303ee 0x7ec09640e780a2 0x1408c8a23001e 0x18dc0cc83570256) (w 0x1a4409489810826 0xe5c1b7873d01ce 0x109c07881f7071e 0x144546832b0ba6)))) (q (q (q (w 0x8fc14f84290eae 0xd401683ae801f 0xd615089ce805b 0x23d2028c39b019d) (w 0x10a41d040cf8812 0x1c40d7869481cf 0xd8c3ee83ae81d7 0x4a621584270056)) (q (w 0x1b241538b4b10f1 0xdfc095c371029e 0x4b6098837b06fa 0xe041c283830255) (w 0x4a4098812d075e 0x109c256802b030e 0xe5c006842b16e2 0x4a60cf80050086))) (q (q (w 0x4a4062802b084d 0x2dc2094c3970856 0x4a61cb81290952 0x4ae1bd8381075d) (w 0x66600282d70d11 0x163c1a282c70dc5 0x6ae1f985c70b46 0x1b8c37588231a85)) (q (w 0xcbc07581ab020a 0x1f1c170887b1622 0xf4c141827b055e 0x61400e83570262) (w 0xa44213812d0262 0x31414c837d06e2 0x109c256802b0256 0x10ac094805916e2)))))) (q (q (q (q (q (w 0x140218397001a 0xe5c1484059833e 0x1bc41e481da818b 0x1a22075c6230de6) (w 0x1b245a588791296 0xdec1bf8371029e 0x4cc098807506fa 0x16404f8043000e)) (q (w 0x109c1e980c5001a 0x20c2094c42b072e 0x1a4430d868d0366 0x21c4128412b8cfa) (w 0x124c11b8a7d0ece 0xb644d688690abe 0x1df403a8105142a 0x2ac0cc812b01d6))) (q (q (w 0x140c3812907fa 0x27c0488075033e 0x314021813100b2 0xc8202cc3970856) (w 0x5a4021800d083e 0x2ce2006c44300b2 0x24602c816302d2 0x3642ca814712a1)) (q (w 0x4c40b481530c1e 0xedc1ab804311ba 0xe5c215800d095a 0x36048805900ca) (w 0xeaa02cc1cb00b9 0x64005406589da 0x171409c80cd07e2 0x261c2c685530a7e)))) (q (q (q (w 0x2e401d400b81ea 0xee2168c928033 0x24ba048c3bf056d 0xaac531409f880e) (w 0x2e61dc89c08157 0x95412b81f300a9 0x3160d6824e80ab 0xcaa075c1170881)) (q (w 0x2514124412981e2 0x4242ea84ed0b1e 0x161c163412b886e 0x103c17780030506) (w 0x10a40008b4c825b 0x4e610380048267 0xbea0a3c47f06e1 0x6cc67182cb0506))) (q (q (w 0x61602b8928829f 0x16520aec2f902b9 0x30463041ab8182 0x2c9c18740c18852) (w 0xa240ef85250072 0x344405c83a68073 0x149401c80050173 0x16400240398266)) (q (w 0x23ac5b6811d0baa 0xbe409985250072 0xe607b80030512 0x90c15984ed0af9) (w 0xf4c01c8443124a 0x2ce42c980f70082 0x4cc17c80030512 0x304050842d0856))))) (q (q (q (q (w 0x2fca01cc42d0356 0x1d0c216868902ba 0xe438a875b0852 0x1060ea85cc8073) (w 0x4ac2e583d3124d 0xee415c4059886e 0xacc49488170183 0x183a07bc3590a4a)) (q (w 0x26fc02c415d8072 0x10b40ae85950d92 0x4cc21480390262 0xcfc55b415d97a6) (w 0x14940ab8855144a 0x2e629280b88357 0x1e4403a82690489 0x140ab81ab06ae))) (q (q (w 0x1b9c09885250172 0x9a205cc4290dc6 0x1403a80ad815a 0x2dec08e81770c46) (w 0x1bba08ec525096e 0x47437980f70172 0x88c00186e3056a 0x4cc37b8cf30dce)) (q (w 0x10b4364842b0262 0x2e60ae80390852 0xb1c005816d026d 0xad43908d07128e) (w 0x4c436180030506 0xbbc02c400b8622 0x4c4099800b00b3 0xe4214842d0d92)))) (q (q (q (w 0x1a52005c0b902ba 0x4cc05c800b00b2 0x10a421686c90262 0xbbc0ea400b8072) (w 0x2fcc11180ac80b3 0x28546878075000a 0x149402c855d028a 0x10b4344842b0e6a)) (q (w 0x1b2400586eb0eb6 0x10a401c8131085a 0x79406b81188017 0x1f419780050c2e) (w 0x248445b81530116 0x190c15a86c9128e 0x2fd400182830512 0x191c214864d0c7a))) (q (q (w 0x192a01cc42d0016 0x400580390856 0x14fc2cd80d28017 0x6b416440398aa6) (w 0x9145b9405980ba 0x5a400b405d8c46 0xcc203ec5ef041a 0x63412040b984e2)) (q (w 0x65400540d3831e 0x15602a8a6281ef 0x6e095801b0b95 0x166292858f00b1) (w 0x2c03b89ff0021 0x4ce1568002823b 0x208208ec11d06a6 0x3240d08213051e))))))) (q (q (q (q (q (q (w 0x9bc5ae8b1d029a 0x14940e58c3b172e 0x9dc6b88ab08193 0x4de00580110a4a) (w 0x414175804116d9 0x164c47580470c1e 0x32409b8b390b2a 0x10a4630842b0022)) (q (w 0x10b4050800b00ee 0x253a050c0d9023a 0x14940d281c104e6 0x2fca064c00b0022) (w 0x2c03b80c90142 0x286116863a80ef 0x3265918cf90e81 0x85407b8a4f04fd))) (q (q (w 0xd641a18929077e 0x16542c98925080e 0x110c630800b0022 0x21207bc4290856) (w 0xefc23881dd00ca 0x9fc2038a4f11d6 0xe642ca8593124a 0x4407b80f117c2)) (q (w 0x110c630842b0016 0x2165f980770852 0x3de02c85c70565 0x249430782eb020a) (w 0x445e985950b26 0x10a4630842b0016 0x10b459c808500ee 0xdba03bc0d917e6)))) (q (q (q (w 0x66c0cb82930846 0x42c0b3822e810b 0xa242ab8abf010a 0x2b2042c00b0022) (w 0x6fc31d40ad8a4a 0x101c01880ad0217 0x10a4098800b0022 0x2e72018c223010a)) (q (w 0x188c04fc3c1013e 0x34dc095411d8dee 0x94c21481310c4e 0xd5c525412b8006) (w 0x1642e3812b07e2 0x42c04f86271a6e 0x2c0088525023a 0xc404284290262))) (q (q (w 0x254660403180ee 0x23c04e410b815a 0xc4047c0ad012a 0xc111800b0022) (w 0x164119403180ee 0x1d0437384db080e 0x2c00880310e22 0x21421481310856)) (q (w 0xcdc691403180ee 0x56c13880b504ca 0x17541c985a3050a 0xf0449981511462) (w 0x1bc40858623048a 0x1bb434d88230dee 0x41408186e30dce 0xc146803101fa))))) (q (q (q (q (w 0x10ac00580110446 0x10a404281310622 0x31b40d4403180ee 0x163c154833919b2) (w 0x1754685865b0b46 0x186c1e081510f5e 0x88c0018283011e 0x19f403882bf080e)) (q (w 0x1a2c33b86810d2a 0x2c00882350062 0x10a4098844f085a 0x512018c077010a) (w 0x88c001855d011e 0x1bac4138c1f03aa 0xc4056c6890e6a 0x10b4215800b0022))) (q (q (w 0x2b32018c077010a 0x9bc04a8bcd013a 0x149410389731a12 0xc204ac00b0022) (w 0x172c0a840318002 0x174311884d0782 0x35c433830880bb 0x110c1ba8a2504e6)) (q (w 0x1bdc377805d012a 0x10ac00580110a4a 0x10a403b80850262 0x2843b5405d8062) (w 0x189c69b80f6812b 0x41404a809f0c66 0xc04784290262 0x4402e844306ea)))) (q (q (q (w 0x1dc04280310016 0xfbc032850480bb 0x16422185c70c1a 0x1b9c26d8407020a) (w 0x4402e87110e82 0xc4098842b0016 0x16603b80850852 0xf043d784ed0711)) (q (w 0x88c001808f0c36 0x1c415f84070886 0x2c00880590d2a 0x10a40188131085a) (w 0x440568077010a 0x214216842b0016 0x2852000c00100ee 0x2ac02a400b9976))) (q (q (w 0x191a008c4af0396 0x1040a84031859a 0x32ac18b896e80ab 0xbac0ea859d0aba) (w 0x176000891080b3 0x19665581d50b39 0x1de42e806f1131 0x2262042c0010a4d)) (q (w 0x12bc0e5885d03ee 0xadc03a86d7000a 0x437e8171053e 0x72c03b8426811f) (w 0x1d40a983d3095e 0x5dc4a687a7000a 0x1de00083bf05ea 0x1d44f88253056d)))))) (q (q (q (q (q (w 0x425781cb0022 0x22c13080208023 0x1dc0788011000a 0x54400185d50f96) (w 0xefc0478c6118ba 0x1bf4380805d0e12 0x462ca87030d3e 0x85203bc00116c9)) (q (w 0x1dc00285930586 0x162008c05d0022 0x166630860f020a 0x752047c40306c9) (w 0x2db419585cd01e2 0x1cc370808f012b 0x31840828054811f 0x1cc38483bf011e))) (q (q (w 0x442ca86fd0dc2 0xc5c032405580ba 0xcac14180f11292 0x16401482eb0006) (w 0x2fcc008859500aa 0x63438586ba8023 0x44cc801080ab 0x101c00d8cf88023)) (q (w 0x445e9401b820a 0x16606280048023 0xb72047c00118e5 0x1b204fc0010392) (w 0x85a050c001024e 0xcac38080a10886 0x205c2e58cf88157 0x54c43e83d30b66)))) (q (q (q (w 0x101c02186fd0e0a 0x1b400380ab18c2 0x4438687010002 0x1c3400d8700815b) (w 0x2b403986e118c2 0x6e008870d0156 0x6e00d81591a59 0x16b2055cb6702a1)) (q (w 0x28438040ad8792 0x414f870d11ae 0x2460008090816b 0x1b406788e50c89) (w 0x402186fd0e0a 0x133c2518aad0e02 0x1f7c22a825908de 0x1c1c1a1849b092e))) (q (q (w 0x1fdc23b83b90886 0x16dc2ae855f11b6 0x23c002808b02ea 0x2d463083590e1a) (w 0x31638280430dfa 0x35e4b284910739 0x1c04000806d020e 0x31438484710e0e)) (q (w 0x1bf405a8c6106b2 0x2d6021870d0e0a 0x40368107086d 0x1e2c2e5859517e6) (w 0x22c2c940c582ea 0x23c0028043018a 0x169a062c0110036 0x402f8107077e))))) (q (q (q (q (w 0x110c18c84ed17e6 0x10c2c982150b2a 0x2fcc1df805681ef 0x31840238359102a) (w 0x164c0c986b701ee 0x3142ca8925042a 0x6c00880b50a32 0x318202bc3910086)) (q (w 0x85c14182eb128e 0x110c2ca80030c1e 0x46008801b00ae 0x2f4a00dc0a1013d) (w 0x34c01040118022 0x78437e40218a82 0x27e06c801080af 0x2d52050c411028d))) (q (q (w 0x414f826d0822 0x5ac5168a2a816b 0x352062c0010962 0x21c16582c9053a) (w 0x5dc029c0530366 0x21e3e5858f02e6 0xbf2069c2790599 0x163c0bc40d58002)) (q (w 0x44c3cb40f78b8e 0xd640c241078656 0x47600084268217 0x5ea093c0010301) (w 0x43e1412b8002 0x51600088d6826f 0x17f20a6c0011625 0x443e41578002)))) (q (q (q (w 0x56e0008b8e82b3 0x1b20aec001187d 0x402f406d8002 0x59e000887880bf) (w 0x210a0b5c0011915 0x406f416d8002 0x38600080e081bf 0x3a20b8c0010f1d)) (q (w 0x405b40e98002 0x12e000804a816f 0x29320bbc0010389 0x415b41798002) (w 0x60600082de82f7 0x89a0c6c001059d 0x404d41958002 0x26d40dc864a8003))) (q (q (w 0x66e0cd888c8137 0x74a0d0c1bd0009 0x8d40ec41a9846a 0x29e05380048357) (w 0x842051c0a30009 0x83400241af846a 0x6fe1258004837b 0x12ca054c0a90009)) (q (w 0x8d444041c1846a 0x72611a86b8838b 0x1201ac0350009 0x211400241cb96c6) (w 0x7665c0800483a7 0x1ef20edc2350679 0x5b400241dd846a 0x3fe07f800482db))))))))) (q (q (q (q (q (q (q (q (w 0x120efc23506d5 0x2c6400241e19716 0x386070800483cb 0x12059c0b30009) (w 0x8d40b8419f833e 0x1de03b800482e3 0x12025c04b0009 0x5dc002403b8076)) (q (w 0x69e0d3800482ef 0x12063c235018d 0x5c002401f803e 0x23e0478004802f) (w 0x1208cc1190009 0x8d40cc40e381c6 0x1f603e80048333 0x1200dc01b0009))) (q (q (w 0x35400240c5818a 0x182c3f88b6c800b 0x167206ac4710a0e 0x1cc37c857506d2) (w 0x6cc38684710582 0x8e42d6862e83f7 0x193c5a680d2840f 0x101c08540d38e86)) (q (w 0xc63fe8030841b 0x1bf2108c1831501 0x1412109c709050e 0x163c3d082c503de) (w 0x1520f7c5d50b9a 0x9841014215831e 0x67c02b42038eda 0x151c30587f102a2)))) (q (q (q (w 0x110c23882170262 0x165438486f9124a 0x41a02bc0d90582 0x26bc0ea800d0b9a) (w 0x364001832b01e2 0x1c0403b8056820f 0x2a3c114800080af 0x24141dc8bf50c4a)) (q (w 0x3c40a880f90426 0x7543f8813118ba 0x1c142ce85a1020e 0x1cc0fd867f0aea) (w 0x15c16080110e1a 0x15e38086f90e12 0x17da039c6c11821 0x1cc197831b093e))) (q (q (w 0x15e06c805680e7 0x11c4c583350049 0x14641758193042e 0xb042218bd30b2a) (w 0xec035419380ae 0x1fc40788bf5120a 0xcd42d080651a0e 0x1464475866f0cba)) (q (w 0x4c4001828300ae 0xb045e982eb020e 0x40af811a80cb 0x24145fa83b900d6) (w 0x3407880f902a2 0x16842c981d50fe2 0x19410182870b3a 0xbac0838131008e))))) (q (q (q (q (w 0x2fcc47585191672 0x440c98bd30b2a 0x1a12000c0570582 0x1a04344869100e6) (w 0x606c800080af 0x407f80111671 0x1f6c13e858c8023 0x249410b81b30262)) (q (w 0x445e982c10886 0x46001828317e6 0x1654008805d0001 0x80412d87cc8003) (w 0x606c80008023 0x10e02180658c1e 0xea04fc09f1671 0x3cc140403b8222))) (q (q (w 0xb8401a80ae81ff 0xbc390805f0036 0x27c00086e30086 0x99c0c2401b81b2) (w 0x1c6400d8c610ffa 0x1c4437181cf005e 0x10c00086f90d46 0xec035401b8722)) (q (w 0x2942388bf5015a 0x164c4928595077e 0x240ec82e10086 0x6c04f805f000e) (w 0x2606c807700ca 0xcaa00dc0010051 0x6e04f801b024a 0x1bbc08580731045)))) (q (q (q (w 0x1b8434d86e716ce 0xe4402180010dc6 0xbe00d8c610012 0x73c38c820d0e41) (w 0x10c37c86a30e22 0x55c11c81a2806b 0x3ec39c840708e2 0x11c40d1403b8e82)) (q (w 0x29638686ff0e0a 0x101c5a681571551 0x68c23886c2815b 0xd6407f80ad0216) (w 0x2b61df82610242 0x17542d1885f1821 0xefc05280ad0516 0xe4402f80350076))) (q (q (w 0x6c63080430012 0xbe06c809f005e 0x164a01ac08d024d 0x58c093403b8086) (w 0xb840798a8500ea 0x544143828f0baa 0x31842ca8047003a 0xec1df809f04c2)) (q (w 0xbc00d8bd300ca 0xc544f0405f8012 0x304410a82a30666 0x175422485a30a82) (w 0xa1c5b681a3009a 0xefc02f81111696 0x27c00080650076 0x6c630802f089e)))))) (q (q (q (q (q (w 0x3640048bd304c2 0x58c01a400191d6 0x60008bf28013 0x212017c2830625) (w 0x1b42f740358382 0x60c0ab8009105e 0xf0407f40098222 0x101201dc07f04be)) (q (w 0x5443d785cb102e 0xf9c09d85d4809b 0x6413a89090212 0x14e42a4804d0776) (w 0x6617c825d0662 0x1362d087f11211 0xcd41a4869f0031 0x286c19c8337009a))) (q (q (w 0x1ac0048bf505f2 0xd6400a81210076 0x2fcc492804700da 0x2f4c2c9859503a2) (w 0x194000808f004a 0x6c6308043013e 0x606c800100ba 0x78c00040098622)) (q (w 0x6e04e80008033 0x2012c1690001 0xc8c000403b82ca 0x11e19480008087) (w 0x2026c2890001 0x6f4000405f8272 0x1ae146800080cb 0x2036c31d0001)))) (q (q (q (w 0xcfc000409d8416 0x2961838000813f 0x2056c1c90001 0x282400040af8612) (w 0x3ce675800081b3 0x207dc1cb0001 0x76c00040ff83ce 0x426004833a820f)) (q (w 0x2085cd210001 0x774000411b967a 0x4960b580008243 0x209cc16d0001) (w 0x37c000413b83be 0x32e065800081bf 0x2070c0e10001 0x2f4000415f82e2))) (q (q (w 0x3460688000817b 0x2074c0e90001 0x224000404b8096 0x4e00980008113) (w 0x5fa0b1c22f0001 0x88c00041658012 0x3b6076800082d3 0x200bc0170001)) (q (w 0x464000416b918a 0x5b611580008233 0x2049c0930001 0x8c40004171986e) (w 0x3e007800082ff 0x14a000c07d0001 0x2404340538012 0x5bc0e181e08013))))) (q (q (q (q (w 0x4dc06d80b080fb 0x7d40c38367006e 0x67400f81cd03e6 0x65c5f280a7034e) (w 0x19402f80ed02d2 0x9ec588401f82de 0xc021806d02b2 0x7e032801f00be)) (q (w 0x9b4189806d1621 0x1f404f811a8087 0xc00d80a7018a 0x1b6006801f02d2) (w 0x1ce43a084db173d 0x1f62e5860316da 0x3c408b82b5058d 0x100c03e8805028a))) (q (q (w 0xa4141801b057a 0xc6427680b5053e 0x147c08c407d8886 0x2522012c007004a) (w 0x1a24413814501e2 0x94073807d02a6 0xa414f8319016a 0xa0c0368443001e)) (q (w 0x172c06440258006 0x25bc4a3878b0106 0x11c41ac80d680fb 0x1bbc37386f11046) (w 0x21e09886f30dee 0x1a54038840701a9 0x29e34886850d1a 0x1c440e787fd1281)))) (q (q (q (w 0xcbc0b38161071e 0x54c00b8047080e 0x21c053807d020a 0x5e09880030506) (w 0x8941978153008d 0x1c54413810502c2 0x5c37586890eb6 0x5e09880030506)) (q (w 0x86c201890d0321 0x1841e98047013e 0x1d402c407d8886 0xd64201894b0316) (w 0x1cd410d836d020a 0x42c37586890ea6 0x107c023807d013e 0x4c400b806107a6))) (q (q (w 0x5a40018283004a 0x5e036801f0886 0xa00fc05f0085 0x5e00b8025809a) (w 0x10e18181a10111 0x1a543b581c70e81 0x4c40c88823080e 0x5e0478016809b)) (q (w 0x6fc5f282ff0111 0x622021c04300be 0x78409a8177039a 0xac17880190036) (w 0x3405981d301e6 0xec221816f0152 0x5dc0004019802e 0xec0b68407169a))))))) (q (q (q (q (q (q (w 0x26c078880e80b3 0x28c0bb817f056a 0x4c40ac801b07a6 0x17e141803b02da) (w 0x8e465587fd1251 0x3c4070832f13c6 0x4e4540800101f6 0x23c043805f000e)) (q (w 0x3b402c80030032 0x5c0b681310076 0x81c07080d28003 0xd6404787570f26) (w 0x1d6c38a88270e6a 0x6400086eb0ea6 0x600b816d0262 0x200cc1650599))) (q (q (w 0x5041a04001804a 0x4e40028a810286 0x40b680030036 0x23c00f4005802e) (w 0x38c0f2861e803f 0x283c0bb8189003e 0x28c0bf81591336 0xc01d8007014a)) (q (w 0x40cf8443000a 0x2dfc0bf4005802e 0x5c2003c0650086 0x1c0b580130272) (w 0x5c00080050096 0x1620f80608003 0x1c82003c1f10de5 0x4f437540138062)))) (q (q (q (w 0x7e05d8344802f 0x2018c0f11241 0x13400b400180ee 0x10e098853b0b82) (w 0xfca023c32f008d 0x154351404b829e 0x73c0a84055831e 0x102c177821c80b3)) (q (w 0xbcc24e405f823e 0x1b601085d480cb 0xaca03bc1330bb1 0x48203ecd0f1026) (w 0x21e0008a0f011a 0x60c0468a81024d 0x22600080870242 0x2340938211141d))) (q (q (w 0xcbc0ff80d8811b 0x168c2a08c11047a 0x2fa4496864a811f 0x28e52a80ac8137) (w 0x3405140a78002 0xd6402540a38002 0x1bac06786428097 0x277a054c92118fe)) (q (w 0x19f45e5869502ca 0x1c62056c63d0d12 0x1a043718711172a 0x75c14340b38c8e) (w 0x73c1d340bb8d12 0x31638a87110c8e 0x32632582e90dcd 0x157413081d50de5))))) (q (q (q (q (w 0x40458d0f10ca 0xba4025865081a7 0x236c2e0853b0002 0x190c06786ee8097) (w 0x343c2ae804b0dd6 0x3dc009404b8002 0xad2009c6470e32 0x132c163814d0822)) (q (w 0xc0b480ed0506 0x157429d80f5019f 0x1c443718681166a 0x31206ac0010c8e) (w 0x1a0406a813100ba 0xbc16540c58002 0x1c6405981b3056a 0x157429d80c50886))) (q (q (w 0x1c443238b3501ea 0xbe00086810dc6 0xcac14180310051 0x22c05a82b50006) (w 0x83c61140318002 0x2d409687408167 0x1cd432586e701ea 0x15d437940318062)) (q (w 0xe54170805d130e 0x1bda062c1310002 0x10ec25386430182 0x2d3400b80d3130e) (w 0x166c2e580c5056a 0x15743c582830a76 0x4c40008d0f003a 0x2cc02e873c802f)))) (q (q (q (w 0x1b2400b864b0dce 0x5e01780010062 0xcac07380df13f9 0x343c40d80ce8063) (w 0x30601481290002 0x3d44f581530061 0x192c3738be90192 0x5c01780010182)) (q (w 0x7414180a88063 0x4c4000808b0096 0x20401c404b8d92 0x26c005858d100a) (w 0x1b9c5f480c9009e 0x12c39b86a70c96 0x5c01881310d92 0x3a005c02f0002))) (q (q (w 0x402e80570176 0xbc33e82e90d0a 0x8a00bc00b0c7a 0xb242c680b50fe2) (w 0x512011c63d05d2 0x110c07f80030996 0x6cc01180f10063 0x19f400080170d1a)) (q (w 0x2b200bc00b005e 0x1a4401e867900ba 0x5c09886c90166 0xbc005863d0cfa) (w 0x2e01280010722 0x404280a10381 0x1c4404a800e802f 0x191c38a8721081e)))))) (q (q (q (q (q (w 0xc4078812c8047 0xad4390802300ba 0x1c543718647016a 0xb1c17083948047) (w 0x175400e858f0506 0xbe32387150b7a 0x742e3828312cd 0x1c643fe81b313be)) (q (w 0x401781cf00ba 0x8c0988cf70dc6 0x162017c6470e2a 0x17439087150082) (w 0xbc15a87210026 0x4011813119ee 0xec0b140138dc6 0x4e01280128047))) (q (q (w 0x1bac017c0f90165 0x98c59180318c9e 0xd142d089950fe2 0x8245888403065e) (w 0xe54170830b034a 0x4c000826d00ee 0x2ca00bc0170262 0x193c37580398252)) (q (w 0xe437340418002 0x4c020899f0c96 0x3c00b82b50002 0x192c01786e68073) (w 0x1dd2017c031050e 0x1d5c32a82d3025a 0x4c45a6802f0de6 0x400b82b50072)))) (q (q (q (w 0x24340dc40178026 0xc2c1e982090806 0x2bfc098839500c2 0x17405a8085017a) (w 0x161c04d402f802e 0x192c373804f01f2 0x2d40988001005e 0xbe00b805d0026)) (q (w 0x17141f983d300c1 0xba41ac82c90b1a 0x1bac545875301f2 0x4c4017864f0e6a) (w 0x21402e8aff016a 0xbe00b80130002 0xec06c81f701cd 0xe602e80168063))) (q (q (w 0x110c18c851f0061 0xe600580390063 0xcbc06c806f035d 0x407c8d0702ce) (w 0x10600e82830076 0x19440d985870589 0x7414180010082 0x1d4c1ac80188083)) (q (w 0x10432787350eb6 0x2d34098803d0722 0xbc15a803900ba 0x660058013002e) (w 0xf440bf8027018d 0x6241d4808d0112 0x286c19780cb01b2 0x6432186eb0dee))))) (q (q (q (q (w 0x5c009803b02be 0x2c01c8001005e 0x2fc390400b804a 0x191c371871d0e32) (w 0x33414d84d68027 0x19441f783e310ca 0x6cc62687c10d1a 0x1c16382c91802)) (q (w 0x205c3d0855100aa 0x16743c587a9100a 0x1b2413085750b36 0x1e09882b50026) (w 0x5f400bc8bb0015 0x103c30685068033 0x1c8407a800908e2 0x191c37187150e32))) (q (q (w 0x3a415a80010d02 0x9e1c8800b0736 0x20140a280f1058d 0x166c1418029053e) (w 0x401385750006 0x2c1cd80e9056a 0x6600780170032 0x6600c83d70015)) (q (w 0x166c405857504d5 0x163440280750fe2 0x6c163892106e6 0x12b4000801d0506) (w 0x59c0cc401d801a 0x82401b8403012e 0x10740e2830b03f2 0x1400d8367072a)))) (q (q (q (w 0x1dc1898061001a 0x2c436481310002 0xe6c07480170886 0x2242002c0190016) (w 0x97454e83e30552 0x102c0b2805f04b6 0x1dd43b38d17003e 0x1bcc32a875f0d76)) (q (w 0xad400980070d22 0x4c40008017000a 0x2c1cd80e90032 0x6dc00540058722) (w 0x188a002c005000f 0x48200cc3b902ba 0x401d800d01ba 0x184083802b003f))) (q (q (w 0x5c221800104da 0x6a013c00b000a 0xc01d800d0246 0x140098131005f) (w 0x9c005839b01d2 0x1c52009c001002e 0x112c0988cf7025a 0x1b8c32380130952)) (q (w 0x1c84005839b01d2 0x330c1534013804e 0x3c4163858d169a 0xc0768283003e) (w 0x14000802f0262 0x3a400b8027056a 0x4ea01cc00b0736 0xec006801f032a)))))))) (q (q (q (q (q (q (w 0xe2020c00101da 0x2d244d14007800e 0x1400086f3005e 0x5c3778013056a) (w 0x3a401380070dee 0x14020800b0736 0x22c04840058016 0xb8403a8920800f)) (q (w 0x9ec20e850f075e 0x14c4b7400b8506 0x9845b381ec8027 0x1bcc37386ef16d6) (w 0x5e37186eb0dee 0x15ec29d853f0025 0x4141c880010aee 0x9e1758c008027))) (q (q (w 0x51a017c86510d2 0x2a01cc005082e 0x86a005c3710706 0x294002803d082e) (w 0x41419581308083 0x1c000404b81e2 0x124c2fc81e8800f 0x26b401082e30432)) (q (w 0x9840828aa30fd6 0xd601a8000809f 0x6c20b83670015 0x12c01a8005001a) (w 0xe4221831300c2 0x2e01c84430082 0x52401b8a37030d 0x1fbc1b38045038a)))) (q (q (q (w 0x3401580af082e 0x1cc03582af0dce 0x14000831300c2 0x1bcc22186eb0dc6) (w 0x105c2428370806b 0xe401a8037800a 0xb8411d400b8016 0x169407784170fde)) (q (w 0x34141806b0056 0x1402b831300c2 0x6cc22180a50d02 0xd634880010d1a) (w 0xe401a803d0cf1 0x1c42005c00b0cfa 0xa7c0868007001a 0x189a01ac0050656))) (q (q (w 0x25340c683c9012e 0x15b2020c10512de 0x33e42d785cb06be 0x101c3518665052a) (w 0x3435280150082 0x101c17a8711095a 0x3b401a8131020a 0x1c743908001089e)) (q (w 0x3426d40358e2a 0x45c003890b0036 0xcac14f826101e2 0xa0c0028001001e) (w 0x1b0c045804e8083 0x224c17584db0ec6 0xc14182611216 0x20c0694045820a))))) (q (q (q (q (w 0x422780450e7a 0xf3431d4045820a 0x13c03a807b0296 0xbac04187630d86) (w 0x3400e819b1126 0x4c40828045095a 0x3b4000844f0082 0x242a00ec0030506)) (q (w 0x1d5c41382610096 0x40018283003a 0x2aa00ec00b006a 0x9843768b6b00da) (w 0x241400c40358de6 0x5e4487401982a2 0x642ea802100ea 0x98437680ed0336))) (q (q (w 0xd400684ad0de6 0x437b80290262 0x1bac37180291046 0x242a00cc01d0016) (w 0x17400c401d84c2 0xd640e8d0e8033 0x10614180010096 0x3408684410d49)) (q (w 0x1c640d980410e22 0x10614f80050002 0x1c26d8be90475 0x9c49040078002) (w 0x133a013c08b006a 0x11bc1e880358a36 0x242c4038a9504b2 0x136c5f487411242)))) (q (q (q (w 0xc642768001004e 0x12c22182210506 0x1d6c413821e808b 0x11400780070f26) (w 0xa0c18c84ed053e 0x110c07282210082 0x1e00c80010016 0x1c00680eb0035)) (q (w 0x110c002829f0442 0x240dd40078032 0x1c5439087190013 0x3e08283910002) (w 0x1ce43a080090e69 0x40018283004e 0x812004c1050722 0x25bc608810902aa))) (q (q (w 0x14fc2cd80110e16 0xb8c2c688050026 0x8ec165802f05ce 0x1dc43ba8c0104c2) (w 0x43b1876b0d86 0x460018283020a 0x163413087f100f1 0x4417589871216)) (q (w 0xc14181050002 0x60412c802e8023 0x12241b380b7168a 0x4401e861f0796) (w 0xc0b4801b002a 0x2400681050002 0x640038131001e 0x173467c40078016)))))) (q (q (q (q (w 0x6d2004c1310086 0x96c1c9859b00ca 0x1e742db86610f16 0x3e376815302ea) (w 0x474034806319b9 0x3c693801182b2 0x5ec1dc83c10c46 0x1b8c002800907a6)) (q (w 0x5c1ac8b6b0de2 0x1bac373807d01fa 0x64377800b0dee 0x1c01481310002) (w 0x3e001828302d2 0xe9412d805b0369 0x15742da802102ea 0xd6402680430b8e))) (q (q (w 0xe4c05c40138262 0x4200ac5b70fbe 0x188c693801502a6 0xf4c0bd83b90782) (w 0x3c17982050026 0x1bb434d80050362 0x5c5b586f10dc6 0x1f407e810306b2)) (q (w 0x2c37b86eb0dce 0x4c400080190dde 0xa0c0b480070052 0x146c121400f8006) (w 0x11bc69383d1099e 0x243dd862307a6 0x1bdc37586e31002 0x1bbc37383591046)))) (w 0xa4098800b002e 0x642218001000e 0x3c001828302d2 0x13)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,178),(2,152),(3,100066161778719),(4,927841589400109087),(5,16711598238),(6,1695883),(7,927841589399969823),(12,127005808115743),(13,12013617286),(14,34154552733074675485499414),(15,113810125013138),(17,12282224790),(18,183),(20,14429896758),(21,14161666199),(22,936862535503896711),(24,126458267287711),(25,1540347084393595031),(26,1103514415427879088),(27,2040049),(28,2040039),(29,1302683),(35,11409768509),(36,945869182117036170),(40,12323073621712031006734),(44,106394327491050798160994368),(46,1974503),(56,1116992773749678110),(62,299612622925977310127934660630),(65,1117024661197946937),(66,238),(67,5903674260600002846854),(71,130872086546841543041736718),(73,87420973473856),(76,1116992772810154000),(78,11611234443),(79,1548461),(81,113809789476998),(83,84672529907846),(99,62870452059533946307805231),(101,12617777311),(104,14094516383),(108,12617859231),(110,932332544376094855),(118,147),(128,113643491678320666228826199),(138,289711822990003850122677813282),(146,87421443268753),(149,87971601793174),(151,15168323701),(152,14362787926),(157,84671657459759),(162,14430126230),(168,1585333595798167632),(171,87421443252359),(173,124808127209626),(180,181),(191,10671538318),(209,34155991763778153507987503),(212,1035927981128998959),(213,1035927981061619759),(219,1974479),(224,1080995317645164591),(247,106696042054296278567149606),(258,264949393471234821048244518918),(284,131955220938833),(285,34154552733074675485499430),(291,1508772402132869200),(317,16443400371),(323,34155733468823776118898735),(331,7637699726526800527495),(335,1761491),(396,16376414423),(405,1761430),(501,106691651544554202632413198),(545,1884387),(675,113643491624268673533354039),(698,1441214007528063023),(722,711649014735487006),(732,3514703),(783,98968060395688),(958,131951059410991),(976,3449209),(1005,11437526296992653131814),(1016,3514721),(1017,13023946287331674546193),(1018,176478126465041),(1026,3383607),(1027,36574286156372784414244886),(1041,1117010367546597430),(1052,436897546729127984),(1061,2398346971951317434382),(1063,4464404830053416173606),(1115,2398346976349900914710),(1133,3449191),(1157,2398328961401300058134),(1237,13577312603837364265008),(1258,28991823952),(1265,21542740056),(1275,4169432588351825109009),(1287,87971601793166),(1307,7637771781922016583734),(1326,113647623771502378138214455),(1342,8486322008206566809616),(1349,1035927976296177703),(1390,1099009713335787658),(1415,100949106403997718168330257),(1460,13624508557),(1461,7600878300365559554063),(1494,927820692370874383),(1522,98967590625448),(1536,9150620988537844391975),(1544,1441214007528095791),(1660,193522167455831),(1696,96723215973965195295293487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x16e422d84970749 0x9042bb857b11b6 0x2417b82f3040a 0x1bc437186ed001e) (w 0x3f4081835916d6 0x1bdc37586e700fa 0x400c86ef0016 0x2600380290262)) (q (w 0x3042007c02b052d 0x4600089e3008e 0x15743d0812f0201 0x46008815302e6) (w 0x7ac0d28b690185 0xfc00081a9005a 0x3c0084013800a 0x3c0788296801f))) (q (q (w 0x28dc01f80c70026 0x68c4fb83b90c46 0x110c002800108e2 0x4c437786f70dd6) (w 0x6c07680291046 0x1bca007c00d0006 0x1b8c00c800f036e 0x1e00480070016)) (q (w 0xcac34880f10039 0x2633e800100ba 0x180c2a381150a09 0x22dc402826104b6) (w 0x113c00082c71216 0x174348400f880e 0x101c0008685050e 0x1e8452e846a8023)))) (q (q (q (w 0x15d411d859d035a 0x4c0db86908027 0x12b400685a506e6 0x400481310022) (w 0xd2004c2830cfa 0x13b4078880708de 0x4614f8319028a 0xf440088cf90261)) (q (w 0x97c34887f10c36 0x213c11d858d04b2 0x110c34681b30fb6 0xc07682830012) (w 0x1c4340867d0002 0x2c00386890d2a 0x23c4ea4007804a 0x43c06e400984c2))) (q (q (w 0x1c445d683ea8017 0x4c405183c900b2 0x44c087877d0c4e 0xec507817f0306) (w 0x1c6c390871d0126 0x1c00280010e2a 0xcc234401181da 0x171c068815b0906)) (q (w 0x6c04781ad00d2 0x43c03a884b0c3e 0x4ac507832f013e 0x98401d80050196) (w 0x44c19540138002 0x26ac0284015800a 0x242dd85f90eaa 0x242a004c261011e))))) (q (q (q (q (w 0x5fc311809901e2 0xa0c004807500fe 0x542004c2610006 0x18ac3a086e70fe6) (w 0x60c11c80090e6a 0xc00280010026 0x4c401c801102d2 0xd22004c007002a)) (q (w 0x60c3be86370fea 0x1dd400780f10256 0x20c3ab873d0d76 0x1400080090de6) (w 0xe400880030506 0x1c00a81310076 0x7c08780a28013 0x1c002803b0012))) (q (q (w 0x4ea004c05d01da 0x401d800d0016 0x2140e0800b800a 0x3600480070002) (w 0x55c092803b010d 0x3e00380050306 0xc2008c0370019 0x2c3a009c0070012)) (q (w 0x1c4439083c1048e 0x5638a87190c4e 0x29f420381ef086d 0x188c317863b0132) (w 0x4400981310886 0x5e0008009001e 0x101c4028c010595 0x350441c859b1046)))) (q (q (q (w 0x13041c640198262 0x2745f2848903fa 0x3640a1813f0282 0xddc00c832f0196) (w 0x3c408780a70356 0xa0c0b480050002 0x300200cc03b0006 0x6e41c884b080e)) (q (w 0x19c56e827b0091 0x1d400d832f01b2 0x4c4000801902fe 0x213a00cc03b0006) (w 0x64375875b1516 0x1c042801704be 0x4c0988015001a 0x4004800f0022))) (q (w 0x1a000c0030506 0x8a000c0010016 0x1400380010222 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h59 h61 h95 h96 h97 h109 h110 h114 h117 h123 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1799 100)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1027,(R Z2222 u123 123),Z3854⟩,⟨Z314,(R Z1234 u96 96),Z2682,(R Z3966 u96 96)⟩,⟨Z529,Z1428,(R (R Z3092 u59 59) u64 64),(R Z4056 u112 112)⟩,⟨(R Z776 u95 95),(R u100 (R u98 Z1836 98) 100),Z3559,(R Z776 u95 95)⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1103 82),(R u110 (R u109 Z2311 109) 110),Z3900⟩,⟨Z342,(R u18 Z1297 18),(R Z2778 u62 62),Z3986⟩,⟨Z555,Z1481,(R u126 (R u110 Z3223 110) 126),(R Z4077 u96 96)⟩,⟨(R u82 Z902 82),(R (R Z1982 u47 47) u55 55),Z3618,(R u82 Z902 82)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1155 u31 31) u55 55),Z2513,Z3922⟩,⟨Z400,Z1341,Z2895,Z4012⟩,⟨Z597,Z1617,Z3339,Z4112⟩,⟨Z950,Z2020,Z3719,Z950⟩⟩,⟨⟨(R u65 Z226 65),Z1191,Z2633,(R Z3944 u78 78)⟩,⟨(R u65 Z441 65),Z1394,Z2948,Z4034⟩,⟨Z658,(R Z1770 u36 36),Z3465,Z4147⟩,⟨(R u18 Z981 18),(R (R Z2114 u97 97) u106 106),Z3789,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1052,Z2230,Z3862⟩,⟨Z318,Z1265,(R u100 Z2692 100),(R Z3972 u112 112)⟩,⟨Z539,Z1440,Z3112,Z4061⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R u100 (R u98 Z1840 98) 100),Z3575,(R (R (R Z829 u78 78) u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1113 82),(R u127 (R u109 Z2420 109) 127),Z3904⟩,⟨Z346,(R u18 Z1306 18),(R u127 Z2840 127),Z3994⟩,⟨Z559,(R (R Z1497 u95 95) u125 125),Z3317,Z4091⟩,⟨(R u82 Z910 82),Z1997,Z3641,(R u82 Z910 82)⟩⟩,⟨⟨(R u100 Z185 100),Z1161,(R u34 (R u18 Z2557 18) 34),Z3926⟩,⟨Z405,(R (R Z1366 u31 31) u59 59),(R Z2907 u128 128),Z4018⟩,⟨Z613,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3357,(R Z4119 u117 117)⟩,⟨Z960,Z2031,Z3756,Z960⟩⟩,⟨⟨(R u65 Z233 65),Z1199,(R Z2644 u123 123),(R Z3950 u78 78)⟩,⟨(R u65 Z449 65),Z1400,(R (R Z2961 u123 123) u125 125),Z4039⟩,⟨(R u109 Z664 109),(R u100 Z1780 100),Z3493,Z4155⟩,⟨(R u18 Z985 18),Z2170,Z3800,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1072 u117 117),(R u100 Z2257 100),Z3868⟩,⟨Z330,Z1277,(R u61 Z2708 61),Z3977⟩,⟨Z544,Z1447,(R (R Z3122 u123 123) u128 128),(R Z4067 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,Z3581,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1121 82),(R u127 Z2427 127),Z3910⟩,⟨Z351,(R u82 Z1323 82),(R u127 Z2852 127),(R Z4000 u112 112)⟩,⟨Z563,Z1501,Z3323,Z4099⟩,⟨Z924,Z2007,Z3670,Z924⟩⟩,⟨⟨(R u1 Z199 1),(R Z1177 u95 95),Z2597,Z3934⟩,⟨(R u1 Z417 1),Z1375,Z2912,Z4023⟩,⟨Z617,(R u34 (R u1 Z1669 1) 34),Z3434,(R Z4133 u112 112)⟩,⟨Z964,(R u100 Z2056 100),Z3762,Z964⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z1212,Z2652,(R Z3957 u78 78)⟩,⟨Z512,Z1406,(R Z2990 u62 62),(R Z4045 u117 117)⟩,⟨Z724,Z1790,Z3500,(R Z4160 u117 117)⟩,⟨(R u82 Z1000 82),(R (R Z2195 u47 47) u59 59),Z3826,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1081 18),(R u110 (R u109 Z2303 109) 110),(R Z3896 u78 78)⟩,⟨Z334,Z1286,(R u61 Z2718 61),Z3982⟩,⟨Z548,(R u61 Z1466 61),(R u63 (R u61 Z3139 61) 63),(R Z4073 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1901 u97 97) u102 102) u117 117),Z3613,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z141,(R Z1150 u31 31),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3915⟩,⟨Z372,(R u82 Z1331 82),(R (R Z2880 u55 55) u64 64),(R Z4008 u117 117)⟩,⟨(R Z590 u16 16),Z1514,Z3328,Z4108⟩,⟨Z940,Z2011,Z3686,Z940⟩⟩,⟨⟨(R u1 Z211 1),Z1182,(R (R Z2619 u55 55) u59 59),Z3938⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),(R u61 Z2929 61),(R Z4029 u117 117)⟩,⟨Z621,Z1763,Z3460,(R Z4138 u112 112)⟩,⟨Z969,(R u109 Z2102 109),Z3773,Z969⟩⟩,⟨⟨Z305,Z1224,Z2678,Z3962⟩,⟨Z522,Z1413,(R u126 Z3004 126),(R Z4050 u96 96)⟩,⟨Z772,(R u100 (R u98 Z1826 98) 100),Z3540,Z772⟩,⟨(R u82 Z1010 82),(R Z2217 u123 123),Z3832,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1038,Z2223,Z3858⟩,⟨Z315,Z1235,(R u100 Z2683 100),Z3967⟩,⟨Z530,Z1429,(R (R Z3093 u59 59) u64 64),Z4057⟩,⟨Z808,(R u100 (R u98 Z1837 98) 100),Z3560,Z808⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1107 82),(R u109 Z2315 109),Z3901⟩,⟨Z343,(R u18 Z1299 18),(R u126 Z2794 126),(R Z3987 u96 96)⟩,⟨Z556,Z1490,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4079⟩,⟨(R u82 Z903 82),(R (R Z1983 u47 47) u55 55),Z3619,(R u82 Z903 82)⟩⟩,⟨⟨Z175,Z1156,(R (R (R Z2537 u97 97) u114 114) u117 117),Z3923⟩,⟨Z402,Z1349,Z2897,Z4013⟩,⟨Z598,(R (R Z1628 u31 31) u64 64),Z3341,(R Z4115 u112 112)⟩,⟨Z951,Z2021,Z3721,Z951⟩⟩,⟨⟨(R u65 Z227 65),Z1192,Z2636,(R Z3945 u78 78)⟩,⟨(R u65 Z443 65),Z1395,Z2958,(R Z4035 u96 96)⟩,⟨(R u109 Z659 109),(R u100 Z1777 100),Z3467,Z4149⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3791,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1057,Z2233,Z3863⟩,⟨Z320,Z1268,(R u100 Z2693 100),Z3973⟩,⟨Z541,(R Z1441 u96 96),(R (R Z3118 u123 123) u128 128),Z4062⟩,⟨Z830,(R u100 (R u98 Z1841 98) 100),Z3577,Z830⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1114 82),(R u127 (R u109 Z2422 109) 127),Z3906⟩,⟨Z347,(R u82 Z1316 82),(R u127 Z2841 127),Z3995⟩,⟨Z560,(R Z1498 u125 125),Z3318,(R Z4093 u117 117)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2000,Z3644,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u100 Z186 100),Z1167,(R u34 (R u18 Z2560 18) 34),Z3928⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),(R Z2909 u128 128),(R Z4019 u96 96)⟩,⟨Z614,(R u34 (R u1 Z1663 1) 34),Z3397,Z4120⟩,⟨Z961,(R u100 Z2043 100),Z3758,Z961⟩⟩,⟨⟨(R u65 Z237 65),Z1200,(R Z2645 u123 123),(R (R Z3952 u78 78) u112 112)⟩,⟨(R u65 Z450 65),Z1401,(R (R Z2964 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨(R Z665 u78 78),(R u100 Z1781 100),Z3495,Z4156⟩,⟨(R u82 Z997 82),Z2179,Z3803,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1074 u117 117),(R u100 Z2258 100),Z3875⟩,⟨Z331,Z1280,(R u61 Z2709 61),Z3978⟩,⟨Z545,(R u61 Z1454 61),(R Z3123 u128 128),(R Z4068 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,Z3582,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1126,(R u127 Z2428 127),Z3912⟩,⟨Z352,(R u82 Z1325 82),(R Z2855 u117 117),Z4003⟩,⟨Z564,Z1502,Z3324,Z4103⟩,⟨Z935,Z2008,Z3680,Z935⟩⟩,⟨⟨(R u1 Z205 1),(R Z1179 u95 95),Z2604,(R Z3935 u117 117)⟩,⟨(R u1 Z421 1),Z1381,(R u61 Z2917 61),(R Z4025 u112 112)⟩,⟨Z618,(R u34 Z1723 34),Z3437,(R Z4135 u112 112)⟩,⟨Z965,Z2064,Z3763,Z965⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1214,Z2665,(R Z3958 u78 78)⟩,⟨Z513,Z1407,(R u126 Z2992 126),Z4046⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1791,Z3505,Z4162⟩,⟨(R u82 Z1007 82),(R (R Z2196 u47 47) u59 59),Z3829,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1087 18),(R u110 (R u109 Z2306 109) 110),Z3897⟩,⟨Z335,Z1288,(R u61 Z2720 61),Z3983⟩,⟨Z550,(R u61 Z1467 61),(R u126 (R u110 Z3220 110) 126),(R (R Z4074 u96 96) u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z3614,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R (R Z164 u2 2) u36 36),(R (R Z1151 u31 31) u55 55),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3916⟩,⟨(R Z374 u16 16),(R u82 Z1332 82),(R (R Z2881 u55 55) u64 64),Z4009⟩,⟨(R Z591 u16 16),(R Z1525 u62 62),Z3333,(R Z4109 u117 117)⟩,⟨Z941,Z2013,Z3688,Z941⟩⟩,⟨⟨(R u1 Z212 1),Z1184,(R (R Z2620 u55 55) u59 59),(R Z3940 u78 78)⟩,⟨(R u65 Z434 65),(R Z1391 u123 123),(R u61 Z2931 61),Z4030⟩,⟨(R Z643 u45 45),Z1764,Z3462,(R Z4139 u112 112)⟩,⟨Z970,(R u109 Z2103 109),Z3774,Z970⟩⟩,⟨⟨Z308,Z1227,(R u100 Z2679 100),Z3963⟩,⟨Z524,Z1418,(R (R Z3015 u106 106) u114 114),Z4051⟩,⟨(R Z773 u95 95),(R u100 (R u98 Z1827 98) 100),Z3542,(R Z773 u95 95)⟩,⟨(R u82 Z1011 82),Z2218,Z3847,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1039,Z2224,Z3860⟩,⟨Z316,Z1260,(R u100 Z2690 100),Z3969⟩,⟨Z531,Z1430,(R (R Z3094 u59 59) u64 64),Z4059⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R u100 (R u98 Z1838 98) 100),Z3561,(R (R (R Z826 u78 78) u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1108 82),(R u109 Z2320 109),Z3902⟩,⟨Z344,(R u18 Z1303 18),(R (R (R Z2802 u102 102) u114 114) u117 117),(R Z3988 u96 96)⟩,⟨Z557,(R (R Z1495 u95 95) u125 125),(R u127 Z3260 127),Z4081⟩,⟨(R u82 Z906 82),(R (R Z1984 u47 47) u55 55),Z3620,(R u82 Z906 82)⟩⟩,⟨⟨(R u100 Z176 100),Z1158,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3924⟩,⟨Z403,(R (R Z1363 u31 31) u59 59),Z2898,Z4014⟩,⟨Z610,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3352,Z4116⟩,⟨Z952,Z2025,Z3722,Z952⟩⟩,⟨⟨(R u65 Z231 65),Z1196,(R Z2641 u123 123),(R (R Z3946 u78 78) u96 96)⟩,⟨(R u65 Z446 65),Z1398,(R (R Z2959 u123 123) u125 125),Z4036⟩,⟨(R u109 Z660 109),(R u100 Z1778 100),Z3488,(R Z4153 u117 117)⟩,⟨(R u18 Z983 18),(R u34 Z2131 34),Z3792,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1063,Z2235,Z3864⟩,⟨Z328,Z1273,(R Z2695 u114 114),Z3975⟩,⟨Z542,(R Z1442 u96 96),(R (R Z3119 u123 123) u128 128),Z4063⟩,⟨(R u18 (R u1 Z833 1) 18),(R u100 Z1850 100),Z3578,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1115 82),(R u127 (R u109 Z2424 109) 127),Z3907⟩,⟨Z348,(R u82 Z1319 82),(R u127 Z2849 127),Z3996⟩,⟨Z561,(R (R Z1499 u95 95) u125 125),Z3319,Z4095⟩,⟨Z917,Z2005,Z3649,Z917⟩⟩,⟨⟨(R u100 Z187 100),Z1171,(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨(R u1 Z411 1),Z1369,(R Z2910 u128 128),Z4020⟩,⟨Z615,(R u34 (R u1 Z1666 1) 34),Z3399,Z4121⟩,⟨Z962,(R u100 Z2044 100),Z3760,Z962⟩⟩,⟨⟨(R u65 Z238 65),Z1202,(R Z2646 u123 123),(R Z3955 u78 78)⟩,⟨(R u65 Z452 65),Z1403,Z2965,Z4042⟩,⟨Z677,(R u100 Z1782 100),Z3496,(R Z4158 u117 117)⟩,⟨(R u82 Z998 82),(R (R Z2191 u47 47) u59 59),Z3817,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1075 u117 117),Z2259,Z3881⟩,⟨Z332,Z1282,Z2710,Z3979⟩,⟨Z546,(R u61 Z1456 61),(R u63 (R u61 Z3135 61) 63),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1877 u45 45),Z3585,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1129,(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z3913 u117 117)⟩,⟨Z353,(R u82 Z1328 82),Z2859,Z4006⟩,⟨Z565,Z1503,Z3325,(R Z4105 u112 112)⟩,⟨Z936,Z2009,Z3683,Z936⟩⟩,⟨⟨(R u1 Z206 1),(R Z1180 u95 95),(R (R Z2615 u55 55) u59 59),Z3936⟩,⟨(R u1 Z423 1),(R Z1388 u95 95),(R u61 Z2918 61),Z4026⟩,⟨Z619,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3439,(R (R Z4136 u112 112) u117 117)⟩,⟨Z966,Z2068,Z3764,Z966⟩⟩,⟨⟨Z300,Z1215,(R Z2670 u36 36),(R Z3959 u78 78)⟩,⟨Z518,Z1411,Z2995,Z4047⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1792,Z3536,Z4163⟩,⟨(R u82 Z1008 82),Z2200,Z3830,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1089 18),(R u110 (R u109 Z2307 109) 110),Z3898⟩,⟨Z340,(R u18 Z1290 18),(R Z2723 u55 55),Z3984⟩,⟨Z551,Z1478,(R u126 Z3221 126),(R Z4075 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1965,Z3616,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R (R Z165 u2 2) u36 36),(R (R Z1153 u31 31) u55 55),Z2488,Z3919⟩,⟨(R Z377 u16 16),(R u82 Z1334 82),(R (R Z2883 u55 55) u64 64),Z4010⟩,⟨Z592,(R u126 Z1533 126),Z3335,Z4110⟩,⟨Z948,Z2014,Z3706,Z948⟩⟩,⟨⟨(R u65 Z221 65),Z1187,Z2621,(R Z3942 u78 78)⟩,⟨(R u65 Z437 65),(R (R Z1392 u95 95) u123 123),Z2946,Z4031⟩,⟨Z656,(R Z1768 u36 36),Z3463,(R Z4143 u117 117)⟩,⟨(R u18 Z971 18),Z2106,Z3784,(R u18 Z971 18)⟩⟩,⟨⟨Z309,(R Z1232 u96 96),Z2680,Z3964⟩,⟨Z525,Z1423,Z3071,Z4053⟩,⟨(R Z774 u95 95),(R u100 (R u98 Z1828 98) 100),Z3543,(R Z774 u95 95)⟩,⟨Z1021,(R Z2219 u123 123),Z3848,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1051,Z2229,Z3861⟩,⟨Z317,Z1262,Z2691,Z3970⟩,⟨Z532,Z1436,(R (R Z3096 u59 59) u64 64),(R Z4060 u117 117)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R u100 (R u98 Z1839 98) 100),Z3572,(R (R (R Z827 u78 78) u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1109 82),(R (R u109 Z2328 109) u125 125),(R Z3903 u96 96)⟩,⟨Z345,(R u18 Z1305 18),(R u127 Z2837 127),Z3993⟩,⟨Z558,(R (R Z1496 u95 95) u125 125),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4085 u112 112)⟩,⟨(R u82 Z907 82),Z1987,Z3639,(R u82 Z907 82)⟩⟩,⟨⟨Z184,Z1159,(R u34 (R u18 Z2551 18) 34),(R Z3925 u96 96)⟩,⟨Z404,(R (R Z1364 u31 31) u59 59),(R Z2906 u128 128),Z4017⟩,⟨Z612,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3355,Z4118⟩,⟨Z953,Z2026,Z3724,Z953⟩⟩,⟨⟨(R u65 Z232 65),Z1197,(R Z2642 u123 123),(R Z3949 u78 78)⟩,⟨(R u65 Z447 65),Z1399,(R (R Z2960 u123 123) u125 125),Z4038⟩,⟨(R u109 Z663 109),(R u100 Z1779 100),Z3489,Z4154⟩,⟨(R u18 Z984 18),(R u34 Z2137 34),Z3794,(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1071 u117 117),Z2242,Z3866⟩,⟨Z329,Z1274,(R u61 Z2705 61),(R Z3976 u117 117)⟩,⟨Z543,(R Z1446 u96 96),(R (R Z3120 u123 123) u128 128),(R Z4065 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z3579,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1120 82),(R u127 Z2425 127),(R Z3909 u112 112)⟩,⟨Z350,(R u82 Z1322 82),(R u127 Z2850 127),(R Z3999 u112 112)⟩,⟨Z562,Z1500,Z3321,Z4097⟩,⟨Z922,Z2006,Z3651,Z922⟩⟩,⟨⟨Z194,(R Z1176 u95 95),Z2594,(R Z3931 u112 112)⟩,⟨(R u1 Z414 1),Z1370,(R Z2911 u128 128),Z4022⟩,⟨Z616,(R u34 (R u1 Z1668 1) 34),Z3432,Z4122⟩,⟨Z963,Z2047,Z3761,Z963⟩⟩,⟨⟨(R u65 Z239 65),Z1211,Z2647,(R (R Z3956 u78 78) u117 117)⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),Z1404,Z2969,Z4044⟩,⟨Z679,Z1789,Z3498,(R Z4159 u117 117)⟩,⟨(R u82 Z999 82),(R (R Z2193 u47 47) u59 59),Z3823,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1076,(R u100 Z2269 100),Z3895⟩,⟨Z333,Z1285,(R u61 Z2717 61),Z3981⟩,⟨Z547,(R u61 Z1457 61),(R u63 (R u61 Z3137 61) 63),(R Z4071 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1893 109),Z3602,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z139,Z1135,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3914⟩,⟨Z363,(R u82 Z1329 82),Z2878,(R Z4007 u117 117)⟩,⟨(R Z588 u16 16),Z1512,Z3327,Z4106⟩,⟨Z938,Z2010,Z3684,Z938⟩⟩,⟨⟨(R u1 Z207 1),(R Z1181 u95 95),(R (R Z2616 u55 55) u59 59),Z3937⟩,⟨(R u1 Z424 1),(R (R Z1389 u95 95) u123 123),(R u61 Z2919 61),Z4028⟩,⟨Z620,Z1746,Z3445,(R Z4137 u112 112)⟩,⟨Z967,(R Z2089 u45 45),Z3765,Z967⟩⟩,⟨⟨Z302,Z1218,(R Z2671 u36 36),Z3961⟩,⟨Z519,Z1412,(R u126 Z2998 126),Z4048⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z1798 u97 97),Z3539,Z4165⟩,⟨(R u82 Z1009 82),Z2211,Z3831,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1094 18),(R u110 (R u109 Z2309 109) 110),Z3899⟩,⟨Z341,(R u18 Z1293 18),Z2753,Z3985⟩,⟨Z554,Z1479,(R u126 (R u110 Z3222 110) 126),(R Z4076 u96 96)⟩,⟨(R u82 Z901 82),(R (R Z1979 u47 47) u55 55),Z3617,(R u82 Z901 82)⟩⟩,⟨⟨Z172,(R (R Z1154 u31 31) u55 55),Z2512,Z3921⟩,⟨(R Z378 u16 16),Z1337,(R (R Z2884 u55 55) u64 64),Z4011⟩,⟨Z596,(R u126 Z1535 126),Z3337,Z4111⟩,⟨Z949,Z2019,Z3716,Z949⟩⟩,⟨⟨(R u65 Z225 65),Z1190,Z2624,(R Z3943 u78 78)⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),Z2947,Z4032⟩,⟨(R u109 Z657 109),(R Z1769 u36 36),Z3464,Z4145⟩,⟨(R u18 Z972 18),(R u109 Z2109 109),Z3787,(R u18 Z972 18)⟩⟩,⟨⟨Z310,(R Z1233 u96 96),(R u100 Z2681 100),Z3965⟩,⟨Z528,Z1424,Z3091,Z4054⟩,⟨(R Z775 u95 95),(R u100 (R u98 Z1829 98) 100),Z3553,(R Z775 u95 95)⟩,⟨Z1023,(R Z2221 u123 123),Z3849,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
