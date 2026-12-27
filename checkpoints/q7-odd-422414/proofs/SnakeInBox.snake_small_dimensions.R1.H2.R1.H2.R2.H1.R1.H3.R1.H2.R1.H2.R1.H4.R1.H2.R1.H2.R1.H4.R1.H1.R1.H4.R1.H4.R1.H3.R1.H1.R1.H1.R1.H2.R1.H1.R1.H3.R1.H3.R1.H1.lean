import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2573450 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136902151184565) (lf 4722875450107926216752) (lf 141838208024582)) (node (lf 12013756563) (lf 127007486173319) (lf 1056865) (lf 12013756563)) (node (lf 123705863905425) (lf 1728595) (lf 105565330604086) (lf 123705863905425)) (node (lf 35737416605713) (lf 123709890863261) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 92919001325703) (lf 103366643761306) (lf 16309313747) (lf 92919001325703)) (node (lf 118207768879239) (lf 1663051) (lf 3342691) (lf 118207768879239)) (node (lf 127005875314855) (lf 16443482325) (lf 126456722931776) (lf 127005875314855)) (node (lf 132503030800529) (lf 123709823778976) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 13624500363) (lf 4362592315) (lf 1761463) (lf 13624500363)) (node (lf 12550643867) (lf 15906611405) (lf 126454038577176) (lf 12550643867)) (node (lf 102816082665643) (lf 119311441764505) (lf 133056342933606) (lf 102816082665643)) (node (lf 7852171315) (lf 66528037642343) (lf 7852171315) (lf 7852171315))) (node (node (lf 927820697673220230) (lf 106115490054304) (lf 576527830298230876) (lf 927820697673220230)) (node (lf 35736342732825) (lf 114912858316945) (lf 1425454) (lf 35736342732825)) (node (lf 15906349229) (lf 14765670602) (lf 15906349229) (lf 15906349229)) (node (lf 12282290327) (lf 129757540335786) (lf 12282290327) (lf 12282290327)))) (node (node (node (lf 9799024774) (lf 136901614182553) (lf 132507057856689) (lf 9799024774)) (node (lf 86321931657363) (lf 1646665) (lf 8658034753) (lf 86321931657363)) (node (lf 1008894837687255184) (lf 14295916691) (lf 133053121708086) (lf 1008894837687255184)) (node (lf 132503030849709) (lf 6376054863) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 900803498022609030) (lf 4094124061) (lf 136905641074869) (lf 900803498022609030)) (node (lf 1253401) (lf 1679563) (lf 1179664) (lf 1253401)) (node (lf 1035923583082487942) (lf 423386749323493398) (lf 126457662455886) (lf 1035923583082487942)) (node (lf 1466419) (lf 16242229475) (lf 1466419) (lf 1466419))) (node (node (lf 918828891648401546) (lf 4228341807) (lf 576527280542384184) (lf 918828891648401546)) (node (lf 1286173) (lf 114363102478534) (lf 1277980) (lf 1286173)) (node (lf 102816082649227) (lf 136903762043033) (lf 136355683172466) (lf 102816082649227)) (node (lf 16443154611) (lf 132506789404873) (lf 16443154611) (lf 16443154611))) (node (node (lf 114910844690577) (lf 1679561) (lf 1056879) (lf 114910844690577)) (node (lf 53330676293661) (lf 132506252353743) (lf 1687630) (lf 53330676293661)) (node (lf 4058562945234340462606) (lf 120960373571738) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 66524816023607) (lf 16175177933) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 10134610055) (lf 1531963) (lf 132506990739632) (lf 10134610055)) (node (lf 954848893111279762) (lf 13490512009) (lf 3326211) (lf 954848893111279762)) (node (lf 1482925) (lf 1089988771796639890) (lf 117660227125306) (lf 1482925)) (node (lf 106114751783057) (lf 4722803383716721328160) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10403029131) (lf 106115557187741) (lf 2040039) (lf 10403029131)) (node (lf 7969822186296669536392) (lf 13893197963) (lf 1245208) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 14430134471) (lf 123159664394326) (lf 12416524455)) (node (lf 102816485367955) (lf 495452590436827174) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 96216999387275) (lf 4722659250934311747616) (lf 16712016057) (lf 96216999387275)) (node (lf 121508719730837) (lf 113813011087502) (lf 105563585773596) (lf 121508719730837)) (node (lf 837765199746654346) (lf 136904298930377) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16443220149) (lf 132506789159081) (lf 16443220149) (lf 16443220149))) (node (node (lf 7674638256168252850312) (lf 1630279) (lf 1007711) (lf 7674638256168252850312)) (node (lf 53330676293649) (lf 123709085556881) (lf 1966192) (lf 53330676293649)) (node (lf 96768768688294) (lf 6510321741) (lf 96768768688294) (lf 96768768688294)) (node (lf 66524816023577) (lf 7584211023) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 13355901063) (lf 103916399648923) (lf 67627817787443) (lf 13355901063)) (node (lf 47832446984199) (lf 15638143177) (lf 3277107) (lf 47832446984199)) (node (lf 100617059377319) (lf 14295916693) (lf 133053390143546) (lf 100617059377319)) (node (lf 132504104607917) (lf 123709890896033) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11476787339) (lf 106115557073053) (lf 1990871) (lf 11476787339)) (node (lf 102814874558611) (lf 15906480331) (lf 105563317338136) (lf 102814874558611)) (node (lf 15637815465) (lf 53332287348761) (lf 131956428636256) (lf 15637815465)) (node (lf 133602945163411) (lf 15504007335) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 113811198713999) (lf 106115557171361) (lf 1007675) (lf 113811198713999)) (node (lf 8117414157133615939732) (lf 62127843434513) (lf 126454307012636) (lf 8117414157133615939732)) (node (lf 15906218155) (lf 9150562459341049888920) (lf 15906218155) (lf 15906218155)) (node (lf 279253966913847318) (lf 15906463915) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 14161191059) (lf 113812943986823) (lf 778303) (lf 14161191059)) (node (lf 106113677893777) (lf 132505178546321) (lf 105564793733166) (lf 106113677893777)) (node (lf 1450033) (lf 15101304989) (lf 1450033) (lf 1450033)) (node (lf 106115288719513) (lf 7449731119) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1138823) (lf 106115288604825) (lf 4722875450107926020144) (lf 1138823)) (node (lf 14161240211) (lf 1035945575865450695) (lf 1056833) (lf 14161240211)) (node (lf 123708011454617) (lf 14430150867) (lf 113261912113206) (lf 123708011454617)) (node (lf 62126769446929) (lf 1008927826794610844) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 110511187370119) (lf 102816283967642) (lf 16309313715) (lf 110511187370119)) (node (lf 118209782161559) (lf 13893214411) (lf 3211625) (lf 118209782161559)) (node (lf 100617059360903) (lf 14832803989) (lf 133053792796736) (lf 100617059360903)) (node (lf 132504104607889) (lf 123709555343520) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 86321394720907) (lf 4362592311) (lf 1117025763931635894) (lf 86321394720907)) (node (lf 12550627475) (lf 4058707078566841499662) (lf 131951596797976) (lf 12550627475)) (node (lf 11745468587) (lf 123709622509769) (lf 136354877866086) (lf 11745468587)) (node (lf 12416622771) (lf 66527500754985) (lf 12416622771) (lf 12416622771))) (node (node (lf 97317584773263) (lf 106115489988768) (lf 576527830298230844) (lf 97317584773263)) (node (lf 53328528777241) (lf 123709085573321) (lf 1490998) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 120960373571738) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 828762948696850582) (lf 15839346858) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 9597689991) (lf 9150449853405433594024) (lf 132507057660081) (lf 9597689991)) (node (lf 117108257235091) (lf 14027399367) (lf 8657969249) (lf 117108257235091)) (node (lf 160532187676712) (lf 16309215443) (lf 136351656640566) (lf 160532187676712)) (node (lf 106114751783081) (lf 1843297) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 900812294115631238) (lf 4362575901) (lf 136355885498580) (lf 900812294115631238)) (node (lf 6789122479188201341064) (lf 13758980235) (lf 102264245534736) (lf 6789122479188201341064)) (node (lf 1035927981128999046) (lf 423386199232135190) (lf 131955220676686) (lf 1035927981128999046)) (node (lf 63225878470707) (lf 1892455) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1171471) (lf 4228309039) (lf 576527280542253112) (lf 1171471)) (node (lf 33537319477275) (lf 936862535504150670) (lf 95667980976156) (lf 33537319477275)) (node (lf 12550791339) (lf 136904298930389) (lf 12550791339) (lf 12550791339)) (node (lf 12685090997) (lf 132506789404841) (lf 12685090997) (lf 12685090997))) (node (node (lf 6493974569610265067656) (lf 1745097) (lf 1056863) (lf 6493974569610265067656)) (node (lf 35736342700049) (lf 123709085573265) (lf 1753174) (lf 35736342700049)) (node (lf 97318524510375) (lf 14094516378) (lf 97318524510375) (lf 97318524510375)) (node (lf 66524279136281) (lf 16175177901) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11208351879) (lf 4501284810151336230938) (lf 132506990543024) (lf 11208351879)) (node (lf 954862087519248530) (lf 14564335817) (lf 3350935) (lf 954862087519248530)) (node (lf 12081004712) (lf 14564368595) (lf 123157785346106) (lf 12081004712)) (node (lf 132504104607919) (lf 4722803383716452892704) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11476770955) (lf 103916399665309) (lf 2040023) (lf 11476770955)) (node (lf 7969822190145161576584) (lf 1663115) (lf 95667712540696) (lf 7969822190145161576584)) (node (lf 11342766217) (lf 972895731106496662) (lf 133055269191766) (lf 11342766217)) (node (lf 133603213615283) (lf 128108608643239) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 113809185431691) (lf 4722659250934311682080) (lf 16711884985) (lf 113809185431691)) (node (lf 121508719730829) (lf 1712209) (lf 113260167282716) (lf 121508719730829)) (node (lf 11879686315) (lf 123709622395033) (lf 11879686315) (lf 11879686315)) (node (lf 9002857885867424759956) (lf 1080992019110232232) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 7674638256168252833928) (lf 56630687948871) (lf 1007679) (lf 7674638256168252833928)) (node (lf 88521223381137) (lf 132505178579089) (lf 1982578) (lf 88521223381137)) (node (lf 96768768688270) (lf 6510321693) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115288719541) (lf 7584210991) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 13356032135) (lf 103916399583387) (lf 549502933931933778) (lf 13356032135)) (node (lf 100615582834835) (lf 14564270217) (lf 3350935) (lf 100615582834835)) (node (lf 96218610196615) (lf 14832836821) (lf 136351925076026) (lf 96218610196615)) (node (lf 132503030833297) (lf 123709622460577) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13624270987) (lf 864795044787683500) (lf 1990839) (lf 13624270987)) (node (lf 10537361555) (lf 14832771277) (lf 113259898847256) (lf 10537361555)) (node (lf 15637881001) (lf 66526426882073) (lf 133055940280416) (lf 15637881001)) (node (lf 133603213598867) (lf 127008828350631) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 113811198697611) (lf 106115557105825) (lf 8255332411) (lf 113811198697611)) (node (lf 8117414157133615890572) (lf 62128917192721) (lf 131951865233436) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 14832787659) (lf 12685025453) (lf 12685025453)) (node (lf 101717107957927) (lf 15235375275) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 10403111059) (lf 127008023060679) (lf 576527829895462974) (lf 10403111059)) (node (lf 123705863938193) (lf 132506252353681) (lf 126455514972206) (lf 123705863938193)) (node (lf 35737416622125) (lf 14832803997) (lf 35737416622125) (lf 35737416622125)) (node (lf 101717107875993) (lf 1974385) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 1204359) (lf 136902151184553) (lf 4722875450107657584688) (lf 1204359)) (node (lf 14161436819) (lf 1035941177416278150) (lf 8658034801) (lf 14161436819)) (node (lf 123708011454609) (lf 118211795902611) (lf 117659958689846) (lf 123708011454609)) (node (lf 106114751783085) (lf 6510338135) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 92919001391241) (lf 1548349) (lf 133605898215603) (lf 92919001391241)) (node (lf 118209782145159) (lf 13893214411) (lf 3219847) (lf 118209782145159)) (node (lf 127005875364007) (lf 9003002018649834406036) (lf 136352327729216) (lf 127005875364007)) (node (lf 8855234388183685070992) (lf 1859683) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 95118293082253) (lf 4362592303) (lf 2039929) (lf 95118293082253)) (node (lf 12550627467) (lf 4058707078566841466894) (lf 133051108442136) (lf 12550627467)) (node (lf 102815948431499) (lf 123709622509721) (lf 133057014022256) (lf 102815948431499)) (node (lf 12685058227) (lf 13282160193960348811304) (lf 12685058227) (lf 12685058227))) (node (node (lf 114909770817679) (lf 106115221553312) (lf 576527830298099772) (lf 114909770817679)) (node (lf 35736342732817) (lf 132505178595529) (lf 1523770) (lf 35736342732817)) (node (lf 1433647) (lf 14765670554) (lf 1433647) (lf 1433647)) (node (lf 1515577) (lf 15168258218) (lf 1515577) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 9150418326558640242840) (lf 132506789224625) (lf 11208302727)) (node (lf 99516339658901) (lf 14564270279) (lf 8657838145) (lf 99516339658901)) (node (lf 1417385) (lf 14430134419) (lf 105565599039546) (lf 1417385)) (node (lf 97318524493969) (lf 4722803383716721393744) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 900812294652502150) (lf 106115557187765) (lf 134706416484532) (lf 900812294652502150)) (node (lf 7969714099905612644488) (lf 1695947) (lf 113259361976336) (lf 7969714099905612644488)) (node (lf 7046897705) (lf 119311441748167) (lf 133054732320846) (lf 7046897705)) (node (lf 11289920815357093109778) (lf 495453140528414790) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 43433863553039) (lf 1581121) (lf 576527279736946744) (lf 43433863553039)) (node (lf 51129505521691) (lf 114363102478478) (lf 100066027552796) (lf 51129505521691)) (node (lf 11745452171) (lf 123709622493337) (lf 11745452171) (lf 11745452171)) (node (lf 12416622741) (lf 136905372803273) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674566190327676371080) (lf 1745101) (lf 1056831) (lf 7674566190327676371080)) (node (lf 53328528744465) (lf 132505178595473) (lf 1835104) (lf 53328528744465)) (node (lf 97318524510351) (lf 1810525) (lf 97318524510351) (lf 97318524510351)) (node (lf 66524816023605) (lf 131957301805228) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 13355835527) (lf 4501284809600976371738) (lf 132506722107568) (lf 13355835527)) (node (lf 1237015) (lf 15638077641) (lf 3260709) (lf 1237015)) (node (lf 1368103) (lf 14832804051) (lf 126456320278586) (lf 1368103)) (node (lf 132503030849681) (lf 123709890961617) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13624254603) (lf 103916399599773) (lf 2039991) (lf 13624254603)) (node (lf 7969822190145161560200) (lf 14027432139) (lf 100065759117336) (lf 7969822190145161560200)) (node (lf 15637749927) (lf 1777753) (lf 136353804124246) (lf 15637749927)) (node (lf 102816619585683) (lf 128108608413863) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96216999387271) (lf 4722659250934043246624) (lf 1121530463204868280) (lf 96216999387271)) (node (lf 6936696433977169445004) (lf 62128917192783) (lf 117658213859356) (lf 6936696433977169445004)) (node (lf 12684992683) (lf 136903761928345) (lf 12684992683) (lf 12684992683)) (node (lf 1499191) (lf 1117020816129196200) (lf 1499191) (lf 1499191))) (node (node (lf 3422740499) (lf 118211393167559) (lf 909407) (lf 3422740499)) (node (lf 106113677893785) (lf 132506252353737) (lf 2031736) (lf 106113677893785)) (node (lf 96768768655502) (lf 15101305045) (lf 96768768655502) (lf 96768768655502)) (node (lf 101717107974297) (lf 7449927759) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 7305658333200028598407) (lf 103366643826858) (lf 549502933931933746) (lf 7305658333200028598407)) (node (lf 118207768879251) (lf 15638012041) (lf 3195205) (lf 118207768879251)) (node (lf 127005338443943) (lf 16443449557) (lf 113262583201856) (lf 127005338443943)) (node (lf 106114751733905) (lf 123709823844560) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 11476885643) (lf 851282596235411612) (lf 1892567) (lf 11476885643)) (node (lf 102814874558603) (lf 15906513101) (lf 117657945423896) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 66526963769369) (lf 136354475212896) (lf 8560118009301034123400)) (node (lf 1089971177462849682) (lf 1044962122311188646) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 113811198697607) (lf 106115288670369) (lf 8255152189) (lf 113811198697607)) (node (lf 1318945) (lf 123709085573325) (lf 133051376877596) (lf 1318945)) (node (lf 15906250925) (lf 14832722075) (lf 15906250925) (lf 15906250925)) (node (lf 12416639155) (lf 15839543498) (lf 12416639155) (lf 12416639155))) (node (node (lf 12013723795) (lf 118210990497927) (lf 1056889) (lf 12013723795)) (node (lf 123708011454621) (lf 8855446076609906966728) (lf 131953073193006) (lf 123708011454621)) (node (lf 35737416622097) (lf 14832738461) (lf 35737416622097) (lf 35737416622097)) (node (lf 136901614297241) (lf 62129856946257) (lf 136901614297241) (lf 136901614297241))))) (node (node (node (node (lf 1204363) (lf 136902151184537) (lf 132507057856721) (lf 1204363)) (node (lf 7748434236364146507923) (lf 1035945575462789254) (lf 8658034785) (lf 7748434236364146507923)) (node (lf 864779649611399312) (lf 16309199059) (lf 126456051843126) (lf 864779649611399312)) (node (lf 97318524526737) (lf 6510338127) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 110511187435657) (lf 4362575931) (lf 8121131123) (lf 110511187435657)) (node (lf 963870385950048390) (lf 113813212455051) (lf 85771570872336) (lf 963870385950048390)) (node (lf 127005338427527) (lf 423386749323591750) (lf 123159127523406) (lf 127005338427527)) (node (lf 8855301943827363070096) (lf 23757471843) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 112710479126669) (lf 4228341815) (lf 576527280542384216) (lf 112710479126669)) (node (lf 837755303000948874) (lf 114912858300559) (lf 136349643374616) (lf 837755303000948874)) (node (lf 12550774955) (lf 119311441666201) (lf 136355548954736) (lf 12550774955)) (node (lf 12148170901) (lf 136905372803303) (lf 12148170901) (lf 12148170901))) (node (node (lf 114910844559501) (lf 178126521466952) (lf 576527829761228860) (lf 114910844559501)) (node (lf 53328528777233) (lf 114912858284177) (lf 1572928) (lf 53328528777233)) (node (lf 4058562945784431820814) (lf 14765605018) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 35737953558553) (lf 1941613) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 13355786375) (lf 9150449853405299277976) (lf 132506990739664) (lf 13355786375)) (node (lf 117108525703317) (lf 15638012103) (lf 3285391) (lf 117108525703317)) (node (lf 1482921) (lf 16309182611) (lf 113262180548666) (lf 1482921)) (node (lf 132503030849705) (lf 4722803383716721393696) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 900812294652559497) (lf 106115557187757) (lf 2040051) (lf 900812294652559497)) (node (lf 7969822190145161576596) (lf 13893197963) (lf 136349106503696) (lf 7969822190145161576596)) (node (lf 11879653543) (lf 14564384979) (lf 136353267253326) (lf 11879653543)) (node (lf 102816619602099) (lf 495453140528185382) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 43433863536651) (lf 4722659250934311747632) (lf 16712016089) (lf 43433863536651)) (node (lf 121508719763613) (lf 114363102445710) (lf 102265050841116) (lf 121508719763613)) (node (lf 12550758539) (lf 136903762026649) (lf 12550758539) (lf 12550758539)) (node (lf 12685058197) (lf 136905372803241) (lf 12685058197) (lf 12685058197))) (node (node (lf 7674638256168252850316) (lf 14228750536) (lf 1007727) (lf 7674638256168252850316)) (node (lf 53330676293657) (lf 132506252353741) (lf 1884262) (lf 53330676293657)) (node (lf 96218744414351) (lf 6510321749) (lf 96218744414351) (lf 96218744414351)) (node (lf 66524816023593) (lf 7584211047) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 11208417415) (lf 103916399648939) (lf 1990771) (lf 11208417415)) (node (lf 47832447000599) (lf 14027399305) (lf 3326245) (lf 47832447000599)) (node (lf 56628540203047) (lf 16443416787) (lf 131953878499386) (lf 56628540203047)) (node (lf 106114751766673) (lf 123709890961569) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10403045515) (lf 106115557138589) (lf 1990887) (lf 10403045515)) (node (lf 1269787) (lf 14832738507) (lf 102264782405656) (lf 1269787)) (node (lf 12416589993) (lf 66526963769431) (lf 126458870415456) (lf 12416589993)) (node (lf 133603213631667) (lf 15504007367) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 113809185431687) (lf 4722659249834531618848) (lf 1007731) (lf 113809185431687)) (node (lf 8117288054694580748428) (lf 53331750412305) (lf 123155772080156) (lf 8117288054694580748428)) (node (lf 11611234445) (lf 9150593986187843240136) (lf 11611234445) (lf 11611234445)) (node (lf 279253966913945638) (lf 1117024664621220008) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 12013707411) (lf 127007486189767) (lf 909375) (lf 12013707411)) (node (lf 123705863938201) (lf 123709085524113) (lf 102266258800686) (lf 123705863938201)) (node (lf 96218677297294) (lf 15101305037) (lf 96218677297294) (lf 96218677297294)) (node (lf 106115288719529) (lf 7449927727) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 84122371432583) (lf 103366643826842) (lf 549502933931802674) (lf 84122371432583)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 3342661) (lf 100615582834823)) (node (lf 100616656707719) (lf 14564368533) (lf 117660629778496) (lf 100616656707719)) (node (lf 132504104607913) (lf 123709823844512) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 13624369291) (lf 864795044384964764) (lf 1892535) (lf 13624369291)) (node (lf 10537361547) (lf 14027432077) (lf 123155503644696) (lf 10537361547)) (node (lf 1400875) (lf 123709622509781) (lf 131956831289446) (lf 1400875)) (node (lf 1089973376486105234) (lf 1908841) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 783705509597364358) (lf 106115490054320) (lf 7852499005) (lf 783705509597364358)) (node (lf 18143888220177) (lf 132505178595533) (lf 136349911810076) (lf 18143888220177)) (node (lf 12684992653) (lf 14161633435) (lf 12684992653) (lf 12684992653)) (node (lf 12416639143) (lf 15839543466) (lf 12416639143) (lf 12416639143))) (node (node (lf 14161207443) (lf 127008023109831) (lf 1056881) (lf 14161207443)) (node (lf 106113677861009) (lf 8855378520966094717072) (lf 102266795671606) (lf 106113677861009)) (node (lf 62126769446959) (lf 123709890928797) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115288703129) (lf 62129856716849) (lf 106115288703129) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152e1f783f10a51 0xb322a6c29304dd 0x13ea2a7c2d10516 0x13f227dc53f07e6) (w 0x13ee27d83ef07ee 0xec227ec17d04a9 0xd1c13743b1822e 0x13c416d84a88aa3)) (q (w 0x15561f7847a8aa7 0x155e12181e903ad 0x15322acc2ad06c1 0xb9c137455b856a) (w 0x52c0bb42e185c2 0x157e0a584e48abb 0xefc223456189c2 0x159612484f88ac7))) (q (q (w 0x13de122824109ed 0x222b3c3370725 0xbac16745698376 0xa3c1da83d48ad7) (w 0x93e113824e876b 0x11322b6c3c1075d 0xb7c137456f8782 0xf8a2b8c28b050a)) (q (w 0x9422b9c1730076 0xab42694575844e 0xe84189855a8aef 0x15e61b38365073e) (w 0x2aa2bdc2e90745 0x904129457d83f6 0x16060cf82648aff 0x13922c1c2f50745)))) (q (q (q (w 0x2fc0044247848e 0xb8c13745858176 0xd042a8458786ee 0x162609281708aa3) (w 0x13aa16ec2dd04dd 0x139a2c5c4e90712 0x1ec053458d8482 0x163e0c28262814f)) (q (w 0x12622c8c45708c9 0x6b624a81ad091e 0x123e27883f109d1 0x124e0858493092d) (w 0x13b2121c24309c5 0x3141104495870a 0x12660a58170892f 0x97a2c9c14b07c5))) (q (q (w 0xe141c845958326 0x16660cc82628b2f 0x926270824909c9 0x166e27783f509d1) (w 0x13822cec45708f5 0x13c22cfc4e7048a 0x13c41f784ef0ada 0x125427545a189de)) (q (w 0x16862d084f4892b 0x168e02d814902e5 0xf522b8c5710829 0x16962098411052a) (w 0x169e08c818b02e9 0x8b42d4c1af0439 0xa4c14c84148b57 0x16be01f83e28b5b))))) (q (q (q (q (w 0x112a2d8c2bd07d9 0xa0416745b3884e 0x434088820c859f 0x11e423584fc8b6b) (w 0x16de19d844a89fb 0xce019803900d5 0x8f22dcc13b053d 0x72c10f45bb8396)) (q (w 0x11e40eb45bd8386 0xefe1df844883af 0xaa2dfc42709e9 0x10ec29945c18536) (w 0x10e428445058a0a 0xa1a282c5050882 0x109c23245098516 0x107e213841e8b87))) (q (q (w 0xb322e2c1eb03b1 0xabc284c2d10a12 0x172618a83828b8f 0x79e0f381e9098d) (w 0x43c0cf823d04bd 0x7ac22545cb821a 0x173e1b984648b9b 0xfb42e8c2e504dd)) (q (w 0xcc418182c10592 0x8522e9c36b06ce 0x175623c84710356 0x15840b4c11702d1) (w 0x11e423a804b0baa 0x13cc277844109c6 0x5642e980b7027e 0x10e41d483dd07ca)))) (q (q (q (w 0xe1c27482ad087a 0xdb423045d3892a 0xb4419883610bab 0xf7421383e70ba6) (w 0xab41d484f509e6 0x13a4219843d0872 0xe1c238846b092a 0x125611484648663)) (q (w 0x174e01e803f07c9 0x13b22ebc2ad05a1 0xec1f243318662 0x6c0ba403b8072) (w 0x176e0a581728bb3 0xea22eec1e909cd 0xea22efc431085e 0x178e21d85e1887e))) (q (q (w 0x5a623c847502d1 0x13c22f2c11702cd 0x2540ec45e78326 0x30c1b240958666) (w 0x5540ad81728bd3 0x17b609781728bd7 0x97a2f7c3170621 0xdd42c345f183ee)) (q (w 0x17ce1cf83a30b0f 0xdaa2fac2e90739 0x5e420145f7855a 0xa44147813c8bf3) (w 0x14960f585248523 0xb422fdc30b06d5 0xddc137427f84fe 0x17fe1bb83608bfb)))))) (q (q (q (q (q (w 0x1122300c22909a1 0xc6c13746038782 0x69e08881a68c0b 0xf5224ac4270929) (w 0xf5620784130272 0x181e19f834304dd 0x1182304c35104dd 0xf72305c40f07ce)) (q (w 0xdd42fe42bd857a 0x183e159836a8c1b 0x1002308c2b306cd 0xab416444018782) (w 0x185617182dc8c27 0x98a30bc2e90591 0x9ba30cc2650396 0x6dc111461b85ea))) (q (q (w 0x9940ad82608c3b 0x188616c84028c3f 0xe4a148c291050d 0xb4c161462385b6) (w 0x10640d6810a8c4b 0xbc41d0410b8382 0x10f41d441ad820a 0x122412841c18872)) (q (w 0xe7c07d82fe8833 0xbfe136826b073a 0x1052244c19f0821 0x3d413043c7878e) (w 0xd4c1a6826e8c4f 0x18261a586088c53 0x872177c2ef0c35 0x113230dc1c903a2)))) (q (q (q (w 0x5da315c3c1067a 0xdc16645ed8bda 0xacc1f2403f807e 0x18be16b83928c5b) (w 0x4a2318c36d071d 0x9cc1944633825e 0x18de1b9838e8c6b 0x99a31cc2310c4d)) (q (w 0x116423d449f893e 0x18f600f80aa8c77 0xe4231fc3c10759 0xe941d6464185a6) (w 0xa6014813c875b 0x5616680150591 0x9922e6c33b0b99 0x190e0cf84150276))) (q (q (w 0x982322c2e90029 0x5414346478206 0x192e15286498592 0x17fa326c26f0c2a) (w 0x121422345ff8552 0x3141b5464f8782 0x194e081859e8ca3 0x19561d0831b0745)) (q (w 0x87a32bc3750ab1 0x11fc23d46598462 0x93e120824e8cb7 0xbfa311c48b0c45) (w 0x12341c742ff86fe 0x197e241859c8cbb 0x2315c4870c55 0x127413340018922))))) (q (q (q (q (w 0x126c0004267894a 0xed609a83b48003 0x16ba127c483049d 0xaa41ee4491807a) (w 0x1276113857e8937 0x98a252c1f104a1 0x3ec1d045af8472 0x44a330c38105e2)) (q (w 0x7ac22446638332 0x80410281128893 0x199e0ac83ec8ccb 0x22334c3dd07ca) (w 0x109c327466b8026 0xfc00a80088cdb 0x284004435f86be 0x66411782628cdf))) (q (q (w 0x19a615686688ce3 0x1072096c12d0789 0x68c13143c5874a 0x104c14a8410883b) (w 0x19d60d184148ce7 0x128c223812d0895 0xfa424d412d84ce 0x111e11b811284cf)) (q (w 0x184224dc0c50c1d 0xb541c944a3818a 0x8840e281bc8c1f 0xa6420746118446) (w 0x18ae0f5862a8533 0x19de0a780bd0441 0x19e61b380830621 0x9b41bb82a90bfe)))) (q (q (q (w 0x19f617783a08cf7 0x19fe33e833f073d 0x9ba340c3730721 0x992341c37d06f6) (w 0xb0433346858346 0xe42333c3dd07ca 0xd3c137468785aa 0xaec2a6434f86aa)) (q (w 0xfa420743558636 0x1a2609b81128a9b 0x6f233cc67906c1 0x1a2e10e82210102) (w 0x2ca0e8c1d10859 0xbbc2a6442d804a 0xaee15d826e8a9b 0x97a346c04500d5))) (q (q (w 0x9b433c468f845e 0x19e2348c6690cce 0x1922349c5590626 0x156234ac2c9051a) (w 0xa8c33c46978626 0x5660ac81508547 0x15c34cc0530011 0xb6c07383908d37)) (q (w 0x1a4615686908d3b 0xb3234fc68306cd 0xac41f286a18072 0x1a5e18d86968d47) (w 0xd7a352c2770591 0xd7e2ac83670106 0x22c04346a7855a 0x164621385908117))))))) (q (q (q (q (q (q (w 0x109c1c683fd08c1 0xade15b8604871b 0xb321fec28f0591 0x30c1b546058562) (w 0xb7c2e846a9861e 0x192e134864a8ba3 0x88a244c3cb0911 0xa0416846ab8376)) (q (w 0x1abe14686128d5b 0x184a151c3770545 0xb6c34046b184ee 0x1ace118824885b7) (w 0x100a35ac22d0225 0x119a201c47708da 0x11b42d946b786e6 0x1aee23685908d73))) (q (q (w 0x197235ec63106cd 0x7c4285465d86e6 0x1afe0a582228a17 0x1b0619c83850725) (w 0x1b0e1c0837f04dd 0x1b1611081c50445 0x4b2363c0c10441 0x140a096c37106de)) (q (w 0x18a4083450387ea 0x1b2602a8174820f 0x5ca365c35506c1 0x52c11046cd832a) (w 0x1b4620581728d9f 0x17b62f6812b02ed 0x17f2369c01b02ed 0x20c1b045fd8636)))) (q (q (q (w 0x6540ba46d586ce 0x1b660d9821c8daf 0x1b6e0ce820304c9 0x1b7611b81ff04c1) (w 0x5d236fc1970b5d 0x8e422346e180b2 0x1b9609a812a8dc7 0x872373c11d02e1)) (q (w 0x44a040c2210102 0x1bae0ff86e98406 0xb22376c0e70991 0x7240de46ef85ca) (w 0x1bc60e2823e8393 0xdac1b383150575 0x1842379c28b0577 0xfac2dd46f58292))) (q (q (w 0x1be616083ec8def 0x5661f2815907b9 0x1bce16886f30599 0x1a3a37dc2ad07c9) (w 0x5841f646fd8332 0xc4418a83668dff 0xc5418846518ca2 0x171604b85c48e03)) (q (w 0x6fa381c28f050d 0xae41f24705838a 0x11fc31d470787be 0x13a402684a88c77) (w 0x92e12584e28e13 0x882385c3eb07bd 0x1bfe38383df0dfe 0x13fe27f84350a35))))) (q (q (q (q (w 0x62c386c1850225 0x91e12384e28e1f 0xdc388c0c30011 0x1c4e0b981710026) (w 0x1c5e0a087158442 0x5cc0b880370cd5 0x44c11787168cd7 0x138238cc20303fe)) (q (w 0x1c640fc824b8496 0x1c3238cc1f9048e 0x92c38c820303fe 0x1c5c089470d83f2) (w 0x90e12184e68e33 0x87212bc0e504ad 0x54c0ad871b83ba 0x132238ec11309ca))) (q (q (w 0x1c64112823504ae 0x60e0c1811308da 0x2412bc0c30445 0x5cc0c184a900a2) (w 0x44c0a081710246 0x16940b087188307 0x4940ed818309e2 0x5040f2871d02e2)) (q (w 0x163427384e50226 0x7ec0fe81f50b3e 0x1aea0c1c70d0486 0x159428641db86e6) (w 0xf7c0b0821c83fb 0x15960a385e303ba 0x1aee23983c507bd 0x147e29082730a3d)))) (q (q (q (w 0x5c2386c1cb0439 0x5da38ec1370262 0x17ac110471f8286 0x70c38647218282) (w 0x1c8e1f585a48e1b 0x10520fec4f703f9 0x11b431744f785de 0x50c0b8462f88f2)) (q (w 0xe8415f80da8e4b 0xcf435c42bf8702 0x1c9e11682608d73 0x1882394c14b07c9) (w 0x44a310c47708da 0x8bc116872b8e3a 0x1cbe10282648e5b 0x872398c14b0101))) (q (q (w 0x84413081c30ac2 0x62c089822d02ca 0x1cce121824b030a 0x1b2239ac12702e9) (w 0x2408987378236 0x2239cc1410292 0x5cc39dc05500a2 0x4c424c47398e72)) (q (w 0x994117822d0226 0x92c121873304c6 0xbc417b826e8e67 0x1cf60c4811285e3) (w 0x57438b473f831e 0x56c389471782c2 0x1d060db821d0446 0x10123a1c0bf06cd)))))) (q (q (q (q (q (w 0x9c056440587e6 0x1d1e177839c8e8b 0x6bc0e185950495 0x1d2e17c826e8e93) (w 0xb323a6c0c106c9 0x164166474f855a 0x1164272475185d6 0x1d560c180ae8ea7)) (q (w 0x91c3abc44109d5 0x1d6419d84f48eb3 0x91a3acc4b10422 0x1d661088759086a) (w 0x12fa1ebc29507ad 0x14f23adc3370676 0xce63ad84c70672 0x12f6298833d0979))) (q (q (w 0xeba263c33d0961 0x12f429a43af84e6 0xe40b843398672 0x12f614b802a8073) (w 0x27c01582970745 0x44c0e78755016a 0x9940c581850322 0x14c60c1810304c2)) (q (w 0x110427a833709d5 0x14c42768535886a 0x139c1238759066a 0x90610882490482) (w 0x3d425482db0991 0x15ca16dc0dd01fe 0xe40ba4531829a 0x9a431485828073)))) (q (q (q (w 0x15ce0cf866284d3 0x198e17482fb0e11 0x13bc3aac43709e5 0x4e409a81748eb3) (w 0x1d6e1b683648273 0x1d76103823104c1 0x3c625480f109d9 0x65c3afc19d0225)) (q (w 0x15e61bc85788ec3 0xcfe1d0833f0c29 0x17f23b1c6070745 0xc840e845fd8686) (w 0x3c607884e683a3 0x1b6a190c0f50db9 0x3d43ae46dd81fe 0x1276241849c8ebb))) (q (q (w 0x1a1a2c8c47d0b21 0x11f42d946878916 0x1976074865c8b67 0x11ea3b2c10d0e45) (w 0x121c252476788fa 0x1da62438392894b 0xe3216dc48b05b5 0xe1c343438d88ea)) (q (w 0x122e00386f4870f 0x1d9a343c1c50e91 0x3bc25246f588ae 0xe36234838c894b) (w 0x1d261dc84230751 0x1d9e0018005018d 0x18fa3b5c2ad0ea1 0xab4379463f87de))))) (q (q (q (q (w 0x1dbe10882468edb 0x129e25382d709a5 0x44a3b8c1f304bd 0x16423b9c1f703e6) (w 0x10fc09447758452 0x4943924777821e 0x9243b981f70e46 0x1c8e3b7858d0422)) (q (w 0x1de609281190b49 0x18416385e307b9 0x1c123bdc03902ea 0x1400881e30876) (w 0x5d4032877b0e0b 0x118a3bdc4130ef2 0x11b421d84f30b7e 0x1dec1f3822508e6))) (q (q (w 0x924391826504be 0x10d4108876f0b1a 0x11b42e747238ede 0x10d43b7477b88e6) (w 0xebe1e083ae8efb 0x13ba3bfc43f0edd 0x11b427884f50ade 0x7943be87230482)) (q (w 0x1e0634880608adf 0x97c0ba87050bc6 0x10ec01c82110b1a 0x1e0e391876f0882) (w 0x414274860f09d9 0x37427887830dc2 0x90423c846d04ca 0x1dfc2b7858d0e46)))) (q (q (q (w 0x183e23c86348adf 0xb6427681050951 0x9cc2d042d585aa 0x18d621d84f28b43) (w 0x904327876f0b7e 0x1df427a872309e2 0x1dbc2b7812509de 0xf740208150824b)) (q (w 0x494124456f87be 0x84412441258422 0x1c8e1b685908dc3 0x1df602e805b0011) (w 0x13bc279866d09e9 0x90421f843b086a 0x16fc32742418ede 0x1dfe37182608edf))) (q (q (w 0x1e0e1ef870707d9 0x171a3c2c1f30e1d 0x179c2c645c78006 0x49609286e10482) (w 0x906092849909c9 0x1d24111458d8326 0x18401d85e7806e 0x52c0b9806505d2)) (q (w 0x1a0427646e18326 0x46c20a82d30dc2 0x44c264858d026a 0x1654347822d0462) (w 0x13940c9847908da 0x1c522c6c0dd024a 0x1a3e12c86818296 0x16340c9812509ca)))))))) (q (q (q (q (q (q (q (w 0x99433887728b1b 0x16340c987330dc3 0x12622c6c12509ca 0xba408447498232) (w 0x8bc35a478785da 0x104c16383dc8d6b 0x1e2603d821e858f 0x1e2e2c684350495)) (q (w 0x1403d812903c5 0x14d431784e88f1b 0x6c2eb84a909da 0x194c04f81e30026) (w 0x98406e825f0346 0x7cc21f878d0012 0x8b410f803d021e 0x92c12485ab0d0e))) (q (q (w 0xa8431245358b1a 0x1c241b0839d09d2 0x13841ba831d0cae 0x11e423b842b0bde) (w 0xa843848624863b 0xd842ac839d09d2 0x13841ba831f0632 0x42418e81d30122)) (q (w 0x1e2c23c84770182 0x10ec12f81a304c2 0x8b410f878d0882 0x7cc1248687087e) (w 0x14d42c6824b021e 0x74e0cf85f08123 0x922048c0910ae5 0x2442c6824b0dc2)))) (q (q (q (w 0x16343b9824a8633 0x198c3bd84ec863b 0x11dc2748273058a 0xc7e27582d308f2) (w 0xb941f2821b0575 0x92c220831f055a 0x1acc26482250492 0x97c1d583a90b1a)) (q (w 0x2443c584f30b7e 0x12c432984ec8493 0x105218fc33b066e 0x10fc27782490ac6) (w 0x13cc27585bf063e 0xc643c5846d09ea 0x163412584410122 0x92c21d858d09c2))) (q (q (w 0x1e2c3b242498b1a 0x244124831d087e 0x183a048c58d0496 0x5741ef42498676) (w 0xc760d781128633 0x92c26480c10d9d 0xb42215c225048e 0x19ea29ac05d0bb2)) (q (w 0x164c1f283ed0382 0x1aec27945638296 0x158c15483ed0b1b 0x6140c581130366) (w 0x204110866b0352 0x117c276814b043a 0x244123824b06e6 0x117e21582250486))))) (q (q (q (q (w 0x16342b1c5bf09e5 0xf7c2c6c1b30bbe 0x6140c583ed0226 0x24412582a90cd6) (w 0xfb60d48243048e 0x91c39982d509d1 0x1766121809109e2 0x87404083ed0441)) (q (w 0x97a1f6c225048e 0xfb2102c2050316 0xfb6123824b0296 0x1cca2f7c56308c1) (w 0x244278824705aa 0x11b423042d58486 0x164a230c45f08e6 0x17e412f459387ce))) (q (q (w 0x13c42c9847708da 0x11de11283ed0122 0x90c12382d50496 0x974100871885ab) (w 0x92c112820505aa 0x13a412182470e66 0x44c0a0868a85ab 0xff22f8c24b048e)) (q (w 0x1a5214ac3d3052a 0xb7416643d38736 0x186c214816d0a9e 0x97c14a83d308aa) (w 0x10cc21885f10402 0x92c10282d5085e 0x89404882470e66 0x90a102c3ed0486)))) (q (q (q (w 0xb4c123824b08ee 0x14d43988008852b 0x89414a825d0b46 0x92c12183ed0e66) (w 0x10e42f74295848e 0xb76354844285ab 0xb74239846d05a9 0x54166805b0012)) (q (w 0xfb42c9845f052a 0xa5610282470496 0x17ba16ac05d0d59 0x11cc2368295086e) (w 0x92c1f6859308be 0x118214ac205048e 0x91c12583ed0b26 0x13ac04b824885bb))) (q (q (w 0x13bc25884e309ea 0xb742b18439086e 0x1ccc081829509d2 0x81610282470486) (w 0x91c39980dd070d 0x117c121809109e2 0x176a124c20509da 0x92c12387310efa)) (q (w 0x926112824909d2 0x9240c882db0211 0x91c399824b08f2 0x324121809109e2) (w 0x32610284ed0856 0x5dc084c1270751 0x24387805d0366 0x91c10e80810e2a)))))) (q (q (q (q (q (w 0x1aaa102c24b0486 0xea400482498186 0x5c429886e70236 0x8bc116825b0226) (w 0x52c1ef82430e66 0x1c3a14ac24b048e 0x87438a81a90b1a 0xf9c0a583df052a)) (q (w 0xa5612182470496 0x13c40bc85d90805 0xb6e14a82430122 0x1ccc08285e700c1) (w 0x1e0c0b981710026 0x91c1258715045e 0x13b216ec2430122 0x8c426482dd0d6e))) (q (q (w 0x324239846d0e2a 0x91c121824b052a 0xeec16540c985b6 0x12441d481770b62) (w 0x8140d982b100b6 0x1e0c089821d0442 0x1ccc0c2818b04b6 0x91c12180910496)) (q (w 0x1b9c12483a8840b 0x1743c181130012 0x1c540b9822f045a 0x92c06482050b46) (w 0x3261218091048e 0x322102c2310d8d 0x32612582470296 0x1a72123c0c106cd)))) (q (q (q (w 0x1d7a124c47908da 0x984132822f045a 0x139c06e80e70952 0x10d42b140e781d2) (w 0x8d411042958876 0x5da16dc223063a 0x4942af42dd80aa 0xeee0db821c870f)) (q (w 0x17821f6c339071d 0x52c38b83df0e82 0x221fec12509ca 0x5e43104403806e) (w 0xf9c2cf818f09e2 0x1574040877c8857 0x13a409284e50296 0x167c12181190856))) (q (q (w 0x11b42df844a8857 0x10ec27984f503ca 0x12c421a84f50676 0x90c22084eb0306) (w 0x4dc120859e88bf 0x44a0efc1df03ee 0x77c22f81f3028e 0x1a3a0efc12509ca)) (q (w 0x90c125873304ba 0x167a120c12509ca 0x83a121c1f70e3a 0x1c341218113045e) (w 0x10d40ee81df043a 0x60c09284e50482 0x12c419d87568307 0x77e39f817083bb))))) (q (q (q (q (w 0x88a107c3fd0639 0x10d4064424180f6 0x92e0da82568487 0x95e09284e50192) (w 0x167c048822f0f05 0x314004812308bf 0x139411180c90bc6 0x100a230c257024a)) (q (w 0x5dc22f44038022 0x178c23081e30806 0x88c12b80c90306 0x1bfa201c12509ca) (w 0x6bc0ef82190bc6 0x49427280c90806 0x117c08c820e88bf 0x49427280c90806))) (q (q (w 0x11cc1e286fe841f 0x167c048812509ca 0x83c12184f30b7e 0x100c0d481b70432) (w 0x83e064812509ca 0x49427280c90b52 0x139439f87148433 0x2442cf820f024a)) (q (w 0x83c10e42198432 0x1e0a1e2c12509ca 0x60c12f43198632 0xea42738319041e) (w 0x32410783bb0756 0x86610c812509ca 0x19ac0c6842b0951 0x3241fe831d07be)))) (q (q (q (w 0x494272822104ae 0x864126859f041e 0xeec1d583a9078a 0x49427280c9041e) (w 0x83c21f84ee841f 0x52c2cf420f8192 0x95e1c3820e8433 0x13921c3c33b0b65)) (q (w 0x86610781250432 0x13a21ddc43b0191 0x13ac00d85d70b42 0x10fc22084ef0252) (w 0x5ac09781a500c6 0x60c12f826102a6 0x864048820f0192 0x193a0b5c243022a))) (q (q (w 0x11042758265063e 0x464097812109de 0x55411685bf0226 0x139412184f502d6) (w 0x83c0648183024a 0x13cc10c809109e2 0x77432741218776 0x244278809b02d7)) (q (w 0x13d421f84ef0432 0x69606484350b7e 0x694004809f02d5 0x13cc04884f10b7e) (w 0x13bc10c81e30776 0x48421a84f5087e 0x1dba090c0c90306 0x13bc27a84eb063e))))))) (q (q (q (q (q (q (w 0x10fc21a844104c2 0x6dc10b84f304ae 0x60c09284e50242 0x244278820f0192) (w 0x1394107814f0432 0xcec32740c9824a 0x5ae2c884f48243 0x60e270818b0dcd)) (q (w 0x69627883f30ac2 0x38c07382030961 0x8b408982310992 0xfbc27740e7845e) (w 0x69627881a5036f 0xfdc270814b03bd 0x77609a83cb09de 0x67c0ee86410829))) (q (q (w 0x44c10880e7034a 0x1204198822f045a 0x8c426484ed06e6 0x77613984e8834b) (w 0xe3a0efc2ad0c91 0x83e21c84eb066e 0x10bc10cc59d09e5 0x13ca121c4810192)) (q (w 0x90c27a8591041e 0x1204198822501ce 0x8c426484ed06e6 0x115c3aa40e7834a) (w 0x83e386872a834b 0x90e0928733096d 0x85212bc6b104dd 0xc7e0928367016e)))) (q (q (q (w 0x1221ddc2f304dd 0xc606d80d90062 0x18ea024c2ed0829 0x49410943c5824a) (w 0xff608b85c48427 0x11ea201c09d0cdd 0x644131442b87ee 0x11860cb826288bf)) (q (w 0xb1613983f50589 0xdbe1b8836f093d 0x125a1b8c0b90011 0x5340b94473829e) (w 0x124615686d488ef 0x125e02e812302e9 0x127224fc2ad0029 0xab4322453182f2))) (q (q (w 0x120c09282508abf 0x49423d4563844e 0xf8a2c9c4590b1b 0xf8a2cec3e9054a) (w 0x162a2d0c3e90552 0xbac1d145a3855a 0x158e0f485628b53 0x1ba22d9c2390225)) (q (w 0xc8413182650472 0xc8438745c581ea 0x9b415145c58b8a 0x7140e185948547) (w 0xa7414b84148bb3 0x2ac00685c0853b 0x17060e581cf015e 0x16322f0c0130dc9))))) (q (q (q (q (w 0xf3427b45e788b6 0x19f41a5839e8bdf 0xe841a682f08697 0x7fc32345f1873e) (w 0x16b4160826e8bf3 0xdd417742c18826 0x188630485828c1f 0xe841d183810c11)) (q (w 0xb0618d82c08c4b 0x1bca317c2e90829 0x18ee1f2803b007a 0x19060a9815d07c5) (w 0x5c2323c2f30e95 0xbe420a46498ef2 0xf0420242f98792 0x194e0928554880b))) (q (q (w 0x17c2337c3d104dd 0xbbc31245f18202 0xa5c056437f86fe 0x43c2e081e28c4b) (w 0x109c26e45c1838a 0x9460f4825089bb 0xcdc29782d70b2d 0x30416d42d7871e)) (q (w 0xf2e1e5804885b7 0x6da2cbc05d0e69 0xec20dbc4f1086e 0x10dc2cd43b184e6) (w 0x88437882228d0f 0x52c16e468f8296 0x1a7602e817685bb 0xb5c1c78337095d)))) (q (q (q (w 0x137c253856685af 0x14a216bc2d706e6 0x922257c3f907ee 0x61c0b9424986e6) (w 0x79c28584b48acf 0x79c29284b8896b 0x142e04b84b083cf 0x14961fc83f30a55)) (q (w 0x14ca1e8c3d10829 0x94427a453388ae 0x117420c425189c6 0x5160a2822088bb) (w 0x1ab61bd808f01ad 0x10b2359c08d0155 0x6841e541fb83f6 0x51c1f581628797))) (q (q (w 0x26c0044163808a 0xc6c19180ac885b 0x8d411981128d6f 0x91612282528d77) (w 0x57e11d815f01ad 0x44a363c1fd08f5 0x3fc131415382a6 0xe4c31b84a68dc3)) (q (w 0x1b9607f8684894f 0x1462374c6ed0951 0x22376c45908ae 0x8bc23046f18566) (w 0x3be07784b088c3 0x38e25880e30991 0x134a38bc37309bd 0x3e4397471986e6)))))) (q (q (q (q (q (w 0x3b4258472b833a 0x7dc2c040ed8952 0x1a1607c86848e63 0x11ea399c2ad02b1) (w 0x3e420e47358192 0x56401d85c68e83 0x10943334159855a 0x1b7a3a5c36706d6)) (q (w 0x1bd42a246df81f2 0x1d7e0a783e48a8b 0x13bc1fb843b0431 0x16ca10cc0c9087e) (w 0x1c5c1c745b38642 0x1dbe376847a8ecb 0x17261b385c906d5 0x9b415486670cf1))) (q (q (w 0x1bc14b802c8ee7 0x1ae428d402d80d6 0x1ae609284b70a32 0x8522ccc2390b31) (w 0xe241624215824a 0xe260098704858b 0x1002382c07d0f11 0x66c0b14401890a)) (q (w 0x66e1fa83b082c7 0x17ba1d8c1cb0b81 0x121c22545c184d6 0xb5e1c282d68bdf) (w 0x94218fc45b063d 0x115c32d42518192 0x10061f78400870b 0xe320b1c23502c5)))) (q (q (q (w 0x99c3b9438d88de 0x16ae2d581128cb7 0x13ba32cc0c10cb1 0x19541ac41dd83ba) (w 0x1ddc0f143598746 0x7dc0894655838a 0x1cd637687348ee7 0x19f61cf834d0cf9)) (q (w 0x1e0a16cc2d90589 0x62c270477782c2 0x1e023bdc2190ef3 0x52c11e838901f2) (w 0x4640ba81710072 0x97c086810f09c2 0x1dec10c83a903ee 0x6d400441f7887e))) (q (q (w 0x16ae0a585aa8ef7 0x145c25586230a25 0xcdc2894623824a 0x188e09286230a22) (w 0x152c29f83f50a55 0x14fe348847b0a57 0x1bb41d480dd0c46 0x151c32985428a97)) (q (w 0x16ac376854b0a36 0x152e12f81850322 0x188e08985650a25 0x188c08985650d71) (w 0x7e40f981e5024a 0x1bb41d4853e8acb 0x152c12e86810aca 0x10fc10c84e103ee))))) (q (q (q (q (w 0x48621381208a97 0x13842d581850d01 0x145c09085148acb 0x146c25b85110a32) (w 0x1bb42aa84ee8243 0x486090812509e2 0x40c0fb82190aca 0x133a288c43f0a96)) (q (w 0x145c28984ab0492 0x76c2674249824a 0x49435a85190a26 0x52c3c141db844a) (w 0x76c29f44ab845e 0x4820edc6ed0752 0x146a0edc1db01ea 0x150c1f786ed0b1a))) (q (q (w 0xea425581db0a8e 0x7dc10c84e1087e 0x1ad409041db8a22 0x76c081843f0a27) (w 0x14f20edc1f70a22 0xfac08941f78eca 0x64c0f985a50a23 0x76c0e984e10b2a)) (q (w 0x39c0f9c43f0432 0x14dc1fa85268a7b 0x129e23d84a70a4f 0x119c231837309b9) (w 0x7dc1f384ed0dda 0x96c11280dd0b4a 0x96429e85cb0672 0xa20fbc1db03e6)))) (q (q (q (w 0xf64164840705ca 0xe240308291058e 0x4642d381710072 0x3e411b82390226) (w 0x10fc1d4825b03ee 0x96410c853d09c2 0x10b2014c1db03e6 0x5d401c81e30712)) (q (w 0xa4637684a683ef 0xb1e0b983d90a11 0xb1c0b783a90df5 0x16940fb81230522) (w 0xa74015416f887e 0xac0f080b08057 0x5bc19a81f70246 0x58411e85d9039e))) (q (q (w 0x3d404885cb0b4a 0x138421f802901fe 0x7cc12c825b0a7a 0xa60ed80dd0432) (w 0x1dc408981410e35 0xae0c981d30b2a 0x64c01587490d69 0x1e1c38184148057)) (q (w 0xf641c480610c2e 0xe60b881750072 0x1e1c20a83b50c25 0xdb436a80088123) (w 0xf64376816f88ce 0xf9c10c84e1029a 0x5cc01d806083a7 0xe4091809103a6))))))))) (q (q (q (q (q (q (q (q (w 0x10fc2e583a90b4a 0xac0f9822504b2 0x40c08284e10326 0x8640ed802901fa) (w 0x6140c585aa8053 0xac25582628057 0xa421f84e10752 0x92429f402b8432)) (q (w 0xe60c883a90dda 0xe2048c6e909d9 0xea41ef4039887e 0x5542c4815502c2) (w 0xe430c8263047a 0x1e1422382608073 0x74e0c2818b0072 0x98c13282390ee5))) (q (q (w 0xac01c81d30c32 0xe6014821909c2 0x1e14130818b0a25 0xa410c84e1087e) (w 0x1464336851683a7 0x14ac02d85c683b7 0x76c092800908f6 0x12f405a41db8dda)) (q (w 0x193429541e18746 0x76c28a812508f6 0x78419a834d06a6 0x73c1d8809b013e) (w 0x6440c586ed047a 0x16cc0fc8261030a 0x138421f818b0072 0x7e413082190056)))) (q (q (q (w 0x13fa01cc02903a6 0xe42a385430ca6 0xac37681d5087e 0x7e401581208073) (w 0x10fc014803904ca 0xe630c81128057 0x48639884e10326 0x13840b081550c91)) (q (w 0xac090819904c6 0x163a014c2190052 0x10ec014402b8472 0x48622b85488053) (w 0x5861f1816d0599 0xd82014c4410051 0x37c25441d38616 0x145206fc4b10992))) (q (q (w 0xdb42ac41db88b6 0x7ce22d851a83c3 0x11da0fbc18b04c9 0x55c01641f980a2) (w 0x3bc273402d82e6 0x8660a586fe82af 0x9260da80c30d7d 0xf8c166815d0b61)) (q (w 0x534158805b02e6 0x13bc14a864e82bb 0xa4606484fb0a8a 0xa560a485d30dfd) (w 0x30c10c429d8752 0xea414e82198012 0xa5410c42918522 0x75422b85048433))))) (q (q (q (q (w 0xcdc06484fb08f6 0x10ec1d482190522 0xa427d86c68433 0x1b52148c2190dda) (w 0x2414ac2ad0cce 0xea423d852b02ba 0x86414880c90dda 0x86619b875682bb)) (q (w 0x19420aec43b02b9 0xa7600382918566 0x1812163c77b043d 0x3cc05542e580a6) (w 0x53431643398112 0x52c0da82228713 0xe4c1ff82548763 0xe4e22d850e84ab))) (q (q (w 0x132212ac25508f5 0xdc4074c4e701d2 0xed6013806c86e3 0x14220aec15d09e9) (w 0x9cc29643ff855a 0x111e02086a0885b 0x1952233c0510d99 0xec400444778b7a)) (q (w 0x10b62168540894f 0x16c16686d107c1 0x5c20a6c14d0562 0x194208cc18f0232) (w 0x129a020c041000e 0x10aa148c3b10522 0x110414884f90b3e 0x882166c0290a42)))) (q (q (q (w 0x1042020c2c70082 0x78c09481350c66 0xd941b3807f07b2 0x106423281e506da) (w 0x4a60da8223084e 0x24094842b0a81 0x104112829d09c2 0x57401482910b3e)) (q (w 0x18b2094c441059a 0x14a209ac4a70296 0x11ec1fb83f902b2 0x5660fe84e10752) (w 0xd941b3830d0de1 0xa409481590c62 0xf9c2ea41598432 0xab40fec3dd06ce))) (q (q (w 0x148423d83f50a3a 0x148c213850d024a 0xfd428741258752 0x3cc05742918a2a) (w 0x5e40c085ad095a 0xa241b78493093a 0x1fc184807904de 0xfd438c84bb0012)) (q (w 0x9bc144812c815f 0xfec05780090612 0xa4411385c3084e 0x7b40f781f10eb6) (w 0x89c2e1841903ca 0x7f415982ad0522 0x2be133842708f6 0x5341ee83e702dd)))))) (q (q (q (q (q (w 0x11ec1fa852d055a 0x2bc28c8541044e 0x56409280c90752 0x864014815d0252) (w 0x49628f851c815f 0x78a057c43b015d 0x9bc3398633026e 0x11dc0aa83d90226)) (q (w 0x6d403f83090446 0xd9c25182c70012 0xea413386ed06ca 0x11dc068823e8253) (w 0x6d41118155010e 0x34404d83ec81a3 0x126c16384410012 0x2bc094836d0dda))) (q (q (w 0x346014838b02ba 0x9c437784570859 0x11042998337064e 0xd6c18a83830d3e) (w 0xe2c09480d10602 0xea40ae80af04ce 0xea405786ed026a 0xdcc26840af8876)) (q (w 0x2bc2e9871081a3 0x34424a41298752 0x1bb4286852309a2 0x4b611585ce81a3) (w 0x89c26981e108c9 0x4b426c84cf07ea 0x4b431b84dc825b 0x2ec3b780d10dda)))) (q (q (q (w 0x174c06480090106 0xa409482190752 0xdc2041c43b015e 0x1c8a057c0e9017a) (w 0xc44020874d044a 0x10c356844109e6 0x55c1c580f10012 0xfdc39a80e901ba)) (q (w 0xa404184e109de 0x6842d681fa8083 0xc2404d811304de 0x21c0b1865b0466) (w 0x3740da8441058e 0x1c1d4838b01e2 0x3a40ab80890136 0xfdc0ae80410ede))) (q (q (w 0x20c2cf84e109de 0x3a42c2843b0052 0xeea020c0830052 0xcc356806f004e) (w 0x654233804300a2 0x3c407484a70067 0x10401481570716 0x1cd40ae808301ba)) (q (w 0xab402c86f280a3 0xe2c07880510b36 0x14601480830082 0x14418781b9010d) (w 0xcc004809b0112 0x55c02080dd02ba 0x20c074838b01e2 0x20c07485850052))))) (q (q (q (q (w 0xc1c30a40418052 0x20e0e581e280a3 0x10ec15686450d21 0x3462c583310bc6) (w 0xcc400ac6150029 0x34622080d08253 0x162c21d83a90d21 0x1c0628650825b)) (q (w 0xd9c1ba8310826b 0x4b20a6c33106d6 0xae433c412d8882 0x10ec0a6415984da) (w 0x34400482af007e 0x536096833105d2 0x57619885a307a5 0xba42bd85a30d29))) (q (q (w 0x18c27b41638662 0xffc309805f0e06 0x53400382e901a2 0x58c0ae85f506ea) (w 0x13da0a6c331025a 0x184c1f2870302da 0x5342f185a307fe 0x58c0ae85f506ea)) (q (w 0x4b419882e901a2 0x10fc220858b0882 0x4b618685e881a3 0x138a0a6c2b306c1) (w 0x40c273415d81a2 0xcc40f581e90962 0xcbc2ff416382ba 0x1ec199416f8c0e)))) (q (q (q (w 0x6062c582850012 0x1d9c07e857509cd 0xcc423c846b0422 0x75c0ae41a181ba) (w 0x96409e81128373 0x6e40d4821d045a 0x2540b1801b001e 0x138408b84fd09ce)) (q (w 0x102c1f583d90e26 0x5742c58479080e 0xbec254816301ba 0x198c0b4400f8662) (w 0xf7c09f814b09c2 0x6040d084e5001e 0xe74277815d05ea 0xd841b2839f02c6))) (q (q (w 0x13c2007c331029a 0x11ac007801b8c06 0xcc41cf816309de 0xbbc00d400f884e) (w 0x11ac213800f0606 0x58c1ce84ef0b16 0x13d40b78331073e 0x13cc0e08433087a)) (q (w 0x1562007c3310b16 0xe740078613065a 0x168c34940958662 0xcc41ce8095001e) (w 0x15641818614812b 0x4f6198800f012a 0x4d20a6c42709e5 0x106c2794135855e))))))) (q (q (q (q (q (q (w 0x3c2ac830108e2 0x13d40a68691074a 0x3c198809505d2 0x10c41d4414d827a) (w 0x4f4174814d0d22 0x3e0078331012a 0x13aa04ac35f0b15 0x10e4007413d8a16)) (q (w 0x15640288094829b 0xcc40a6858b0b46 0x10cc27a400f801e 0x181c1d1816300a3) (w 0x256198800f06ee 0xdb4238846b0c15 0x109c23583bf001e 0x109c21e84ef0036))) (q (q (w 0x14404a84f308d6 0x2561e083ac8037 0x12c200dc4390035 0xacc19984030892) (w 0x109c1e0866706b6 0x10cc21e84f509de 0x9bc278828b0382 0x11ac279815d05de)) (q (w 0x6c1ca837506ee 0x6e21c800f0662 0x3c2c381630745 0x536198801b0b16) (w 0x161c06886b10885 0xdd41bb826f0b16 0x34600d8331001e 0x18c0b1c16d00bd)))) (q (q (q (w 0x1d3c09486a307ca 0x9bc2c385c1055a 0x18242f985df06ea 0x162c007837701a2) (w 0x177c34883310036 0x34600d858b01a2 0x7ac0a686290961 0x574007833106ee)) (q (w 0x1a8c0b183e4829b 0x139412784e682bb 0x2402f86a90326 0x574210836b007e) (w 0x5342b8817900c6 0xa3c094874f09ea 0xdd41bb826f0c26 0x10dc15686950be6))) (q (q (w 0x162c007858701a2 0x19a201fc3310036 0x9c401f84f1012a 0x13d421b84ef0c26) (w 0x3c2c3837708ea 0x344198801b0b16 0xe7a007c0d1085e 0x5242f6401b868a)) (q (w 0x98c2da85ba807f 0x3c23d406384ca 0x3460f38500812b 0xf12076c0ed09d9) (w 0x3c1c74129801e 0x53629884128293 0x105420983cf0a21 0x14741fa852082c7))))) (q (q (q (q (w 0x5be17b83a282d3 0xe8a0c0c20303ed 0x13b20d0c2f70202 0x65417c41a981d2) (w 0x22404e80ac8373 0x5be082816e8397 0x3b20ebc63f09dd 0x1cba0f0c0dd08be)) (q (w 0x38426441e7833a 0x1b22070c4e70962 0x3c1c841ed824e 0x132407284a883df) (w 0x7de007832881cb 0xb0a0fec00f0655 0x3c32f4219801e 0x96600786f4849f))) (q (q (w 0x1972138c00f0bcd 0x3c3b44285801e 0xa2e00783848513 0x155214ec00f0b25) (w 0x3c31b42b9801e 0xa600780288587 0x952020c00f0081 0x3c35e4255801e)) (q (w 0xb3630685f4801f 0x7da09ec13d09c5 0x19042094097812e 0x120c27342ef87d6) (w 0xbe621784f285ef 0x44a0fec27303f9 0x6640cf87470852 0x11a42f284e28333)))) (q (q (q (w 0x67e38484ef08da 0xab43a7864502b9 0x11540cc8399033e 0x5e408284310bbe) (w 0x9842ca84e104be 0x18341ce415d886a 0x97c0ae83cd081a 0x96c2e0860c82bb)) (q (w 0x13a423482188333 0xc5c1b082a10e12 0x1bf408983cf08aa 0x8f40aa870a833f) (w 0xe7416985df033e 0x3f408281990e8e 0x101c2b7415582ba 0x444214822d08aa))) (q (q (w 0x1d1c2ef816502aa 0x4460ae8199073a 0x73c192830103f9 0x12c2f581130852) (w 0x3f427585cb058a 0x138427782d30e8e 0x4f40cc839d0222 0x10c40ae81030866)) (q (w 0x46c030404b886a 0x1ad424c85db0946 0x55402584e882ab 0x96c082811109c2) (w 0x6642fa815d0332 0x103422a404b82ba 0x9941a583a303a2 0xbe420b815d0096)))))) (q (q (q (q (q (w 0xd44306834a8097 0x103c0ac86088223 0x113c088839b072e 0x10cc17c84170096) (w 0x10441f586648097 0x4aa088c45104ba 0x44402541558026 0x5662c1860c8223)) (q (w 0x12c22981110696 0x5c42f081728097 0x57602180d68223 0xe7a0ccc60d073d) (w 0xab413f419f86f2 0x7f616083a283a3 0x25210cc3f30129 0xd54039425b87f2))) (q (q (w 0x19c06d425d815a 0x36e16083a080cf 0x15b212fc60d0741 0x10d40144273822e) (w 0x9fe14986ae8053 0x902149c1230ab9 0x92400441b5836a 0x926008855c8483)) (q (w 0xa861ef83eb0dfd 0x1a2a162c4170cf5 0x12d406843038e1a 0xc261e6841481a3) (w 0x422188c1430acd 0x104a084c2dd0366 0x1cb413242dd85da 0xc560a581930e2a)))) (q (q (q (w 0xc5e02a801f00e1 0xc9613486c30cf9 0x86010809f0af9 0xbce02382f300e5) (w 0x1c52049c3230125 0xc8e0a0822f030a 0x5560b9815502e1 0x6f2193c4570129)) (q (w 0xd4c0d04329810a 0xcae2ef83de8343 0xc92196c1270d39 0x7ac2f740f781ee) (w 0x7a60f48418864b 0x54a197c47d09e9 0x54e1318261026e 0xf5a161c4810585))) (q (q (w 0x10c41de840d0272 0xcc61fa80948273 0x1b9a199c47f0571 0xcec04b4351831e) (w 0xcee19b8148812f 0x2c21a9c2ad0c75 0x3cc3a240238046 0xbf617f82fc86b7)) (q (w 0x157217fc2ad0a9d 0x4be0a58173025e 0x5ce13081c302a5 0x19a0e1c0b901a9) (w 0xd54160406780d2 0x46439e817080d3 0x13ec04a41af835e 0xd7e0ab84ec8583))))) (q (q (q (q (w 0xf8a1b2c4570989 0x2f40ae42ab8556 0x57606e81a901e2 0x9921b7c14b07bd) (w 0x41608283718322 0xa21c1c0c90129 0x1c4a014c435065e 0x19bc27b43858436)) (q (w 0x39607284e6871f 0xbda1c8c26d0a99 0xfbc2b6404b8096 0x1062438040872b) (w 0x1012109c45b0425 0x9ac17e4397890a 0x956246825485fb 0xca016c10d0059))) (q (q (w 0xbdc129403381e6 0x111402040f3849a 0x94e22b841e8083 0xbf215cc4850571) (w 0x61c016426d84da 0xce05f8032805b 0x138a150c14b0541 0x3d40a942fd8bba)) (q (w 0x3f41cf43998642 0x13bc0ee83948737 0xe5627584f509e2 0x82a026c04d05b1) (w 0x57c06c42d98276 0x12dc0f8851a82bf 0x50e0a18154875b 0xec6002800700c1)))) (q (q (q (w 0x13d21ddc48109d9 0x18ac27843bd85fa 0x13bc27184f50962 0x27419c43c189da) (w 0x72e2a881ca878b 0x133a043c09d010d 0x150a1e6c2270456 0xdaa1e7c52f07ea)) (q (w 0x2421e9c3670e02 0xf5e07683218642 0x1bb21eec459096d 0x7c427a43e1885e) (w 0x63408941f18962 0x1c4c3554187830e 0x115c2b084f30e72 0xfb6108818702ca))) (q (q (w 0x2aa1ffc0c10af1 0x1f403b82170e3a 0x15439c80af0d7e 0x61c0c080250bb6) (w 0x61c34084ed01ba 0x17c40d0860c80ef 0x38203bc0770157 0x2be06e845f07fe)) (q (w 0x13b41af823101c5 0x44c2b0871c842f 0x594116822f020a 0x166c04a41058422) (w 0x176c2b080590dce 0xfb410880c902ca 0x38411986bb030e 0x41610b810505ee)))))))) (q (q (q (q (q (q (q (w 0x374057826306bd 0x4140574217820a 0x2be10b819106be 0x6440c086b504c5) (w 0x17c40d082b6820b 0x6a210bc7510b52 0x37405781050156 0x2bc0878076820b)) (q (w 0x8be0d0825e80ef 0xc6212fc60d0be1 0x61c10e80090212 0x1a0433b8081032a) (w 0x1aec10881650ac2 0x70a03bc10500ee 0x32419840818112 0xbc417d826c820b))) (q (q (w 0x19843b1860705d6 0x61e1df84148213 0x2b20e1c3f50975 0x75a136c0b3039a) (w 0x75e27884f503ba 0x94c0d5843f0999 0xade1c8860684a7 0x87c11081b302a5)) (q (w 0x8061008726843f 0xbae13785d10611 0xbde34b827f04dd 0x1afa184c1c107c9) (w 0x8b436c43318ad2 0xefe014835e8723 0xc1c3b386830ab1 0xa221f6c26b0eda)))) (q (q (q (w 0x1741494289866e 0x100e01484e68527 0x13cc27783f7049d 0x32414984e1087e) (w 0x3c2127c43b0806 0xe5c27742938052 0x5fe27884f502fe 0x19a1cbc1f50d65)) (q (w 0xb8404780ad0636 0x1a34022815b00da 0x6fe21d81be80cf 0x74047827906ad) (w 0x44c08f802103f6 0x11040d4839700ce 0x3741498057003e 0x8604f84350052))) (q (q (w 0xefa033c1bf03c5 0x10ec37640218042 0x110409a411f849e 0x6d60da8008826b) (w 0x86c1b5807f0011 0xab408f8135036a 0x47c00441b58876 0x6d423981b50e0a)) (q (w 0x6fe1258008836b 0xde402084570a75 0x10d411f8121087e 0xa41b382c708ee) (w 0x4d40df814b028e 0x10ec08f82ad036a 0x47c21d81350e22 0xf8a08fc43b0dda))))) (q (q (q (q (w 0x17da090c2b1088e 0xfa03dc07f00f6 0x5c2001c00300b6 0xfe09181410312) (w 0x69a02dc1a10331 0x10f426c407f821e 0xcb4004413587de 0x13620a3c4a30296)) (q (w 0x51c26783ef04a6 0x13642ac83010daa 0xfbc26584d30aee 0xdb414583f307e2) (w 0x4d404a414789be 0x137c242833709aa 0x2520ccc4d708ae 0x135c0a38199071a))) (q (q (w 0x51e26f8457090a 0xc0432b861504ad 0xa8c34883a50836 0x134c2138457082e) (w 0xfbc26c83fb07e2 0x6863bb83de8333 0x51c14581350331 0x4fc10a413589be)) (q (w 0x104c0b08150828f 0x167415283e905de 0x3ec084415185be 0x68418c868081f7) (w 0xcdc16141098296 0x9a4306867c8333 0xddc310860c8343 0xd4c39941a78696)))) (q (q (q (w 0x4a61f98128836b 0xe8206dc0db0af5 0xf6c09c41bf83fa 0x49c19682cf05a2) (w 0x4e602e85970502 0x50a00bc0170491 0x9dc3774143821a 0x10441d983de83fb)) (q (w 0x1a42c186c2842b 0x86e204811080d3 0x32e06680cb0b21 0x13ca066c5fb09e5) (w 0x3bc25f42498872 0x7841b282c081df 0x3741218439087a 0x12e401484bf0902))) (q (q (w 0x1640e8424b81de 0xfc425984c10976 0x92a0e8c3f307de 0x3bc25c80dd083a) (w 0x1240e184c08497 0x2540e884c3087a 0x67406e82430276 0xa411b82390226)) (q (w 0x130c0e880948093 0x8c41ee80490d0a 0x120401482430496 0x12fc07784b901ba) (w 0x12625f80e301da 0x36a077c47f09e1 0x12c07740db85d2 0x40c0d0404b865e)))))) (q (q (q (q (q (w 0x12e02583ba81df 0x1bec156816d0a9d 0x256025809482db 0x1b1409787210225) (w 0x16c0d4412f8296 0x16e06e80e501c2 0x39406e82f1045d 0x6a402dc05b069a)) (q (w 0x9a412f419d81c2 0x70e35f84e08343 0x3b20e8c04b04b5 0x3ac25840af815e) (w 0x62439240eb8952 0x90e0258270845f 0xe0a125c04b064d 0x131c27a424f8096))) (q (q (w 0x95e18584f284a7 0x13ca0d9c1b309e5 0x1084279425b884a 0x9c621184f284bf) (w 0x5220dec4170379 0x12c22541498096 0xa2e025844c84f3 0x13ca149c30709e5)) (q (w 0x12c23142a3861e 0x7be02581ee8563 0x13ca160c4170885 0x12c2bf41bb8376) (w 0xb1e20b83a88587 0x19e2167c04b0b99 0x1aa427942ef882e 0xc0620b848a85e3)))) (q (q (q (w 0xa72183c04b0b6d 0x1a1c279429d8096 0x6de0db84f28617 0xb5a128c04b04a1) (w 0x12c12242d78096 0xc3e20b868a848b 0x13ca193c4170dd9 0x12c007432f8e96)) (q (w 0x74e0e984f2801f 0xc0a1a6c61d09e5 0x105c0e44303882e 0xd5e02586c08393) (w 0x184219dc04b0675 0x105c1e94365882e 0x87e10f84f28707 0x61a082c04b0209))) (q (q (w 0xe4427941878096 0x12e02582188723 0xca210cc33109e5 0xfb42794329882e) (w 0xac61f382b08663 0xbba1cbc3730ee9 0x1d82177c3610626 0x16643754313846e)) (q (w 0xea606e83a086c3 0xe6a1d9c0dd0c31 0x1d8a19fc0fd067e 0xcfc361838105c6) (w 0x32412540fd81fa 0xaa615482468497 0x3e607c8231043d 0x506086814102a9))))) (q (q (q (q (w 0x13b20aac3d701e1 0xf34300421f81c6 0xcfe1bc874c85c7 0x93a1c0c69901e1) (w 0xefe27783bb87ee 0x47c12743d3823e 0x14c17082ca87af 0xb8c1e6850c8597)) (q (w 0xd41da826e85c7 0xb8402982cb054e 0x14e02584f0806b 0x187a153c6e30c4d) (w 0x80c2c042cb81ea 0xa9a1e6c0f5076b 0x252153c3cd06c2 0xfdc3ac4095864e))) (q (q (w 0x13aa1e6c4e106c3 0x3621abc4b106ae 0x51a1edc6830176 0xab415d83e5016e) (w 0xaee0c78174828f 0x90609183890481 0x11040f983af09d5 0x45412083e10726)) (q (w 0x4561d582c708de 0xf9c21a840109e9 0x5e41d582c706de 0x454193814b02e2) (w 0x7ce08e82ba822b 0x13c2041c0830439 0x4560ed811f022a 0x19a415682bd093d)))) (q (q (q (w 0xd9c36a80c6823f 0x22e182808a818f 0x181a0edc0eb09cd 0xe1c28d41ad835a) (w 0xaf617082e48577 0x70a172c43f0a55 0x3241fe430587f2 0x7a606481e886cf)) (q (w 0x3ca0b3c0c902cd 0x3240ec40f38192 0xe4e064841883b3 0x129212cc0c904b1) (w 0x32415c43ab8192 0x95606482548573 0x12a199c0c90665 0x32409a404b8192))) (q (q (w 0xebe064845c826b 0x14a0e8c0c903a1 0x32404a40538192 0x3261bf834a812b) (w 0x382031c02900c5 0x3740d480e5042e 0xd2e12f8352842f 0x33421e82c706a5)) (q (w 0xd2c1b5437f855e 0xabc1bf80070706 0xabc18485c68697 0xf61a58037007a) (w 0xf416883b706a5 0xde157834b006e 0xf601b84910011 0x542157c3e1049d))))))) (q (q (q (q (q (q (w 0x48616f83e90242 0x93a0a8c48f049d 0x15436b43098b36 0x45608a824e8697) (w 0xc9c02e843f0611 0x20c08943538c6a 0x48c01f8119035e 0x10fc1638108807f)) (q (w 0xd4c0a58635007e 0x1a2403340118022 0x45431a403f82ea 0x1fc3b582e5087e) (w 0x142ae871f007e 0x48c00881750052 0xa6c146801c80cf 0xa4203fc3a306b2))) (q (q (w 0xb0c1484083893a 0xf6414c83d4822b 0x5a2146c39d05de 0x394171824f022a) (w 0xa0c00e802f01ee 0x5dc014828d05ea 0xd2c087817502f2 0x157c2208435087e)) (q (w 0x1438f803f064e 0x18d409180110aba 0x71c011401d80ce 0x48c0fa862903c6) (w 0x93c04181688047 0x1834011807f01ba 0xb14193801d0c1e 0x10fc21a84410abe)))) (q (q (q (w 0xa401f80670c6a 0x5e42ae871f000a 0x76091801102ea 0x12dc21a83ad0575) (w 0x29404f849d09d6 0x15740ba8179003a 0x8e20181230022 0x76c36b856b02a1)) (q (w 0x6401483270046 0x442ae801d013e 0x832008c6350246 0x99430c84150276) (w 0xf6418f401d8326 0x13d42c8848906da 0x1d0421882250dc6 0xc2c247859b0356))) (q (q (w 0x5d40b88059027e 0x47437140238322 0xbe247859b0e82 0x49c08e802d0071) (w 0x64401780590152 0x18640b1801c805b 0x13bc1f784f105da 0x138c011802f005a)) (q (w 0x87c27280290322 0x3741af80af01da 0x61a00ec0a90716 0xf1c2df84f503d6) (w 0xa417681a309c6 0x3b427484f109de 0xfe4054835f079a 0x7427083f707e6))))) (q (q (q (q (w 0xed4089401d8716 0x3b406e82a68047 0x1714270402d8716 0xb427883f3005f) (w 0xb6374838b01da 0x2201cc38b01e2 0x175c140803f806e 0x22033c0390d36)) (q (w 0xfc4278819503f2 0x13a41fc84e10072 0x13c40ca81ed00ce 0x13a41fc83f109c2) (w 0x2d2033c03900ce 0xda203fc209069e 0x20e13580bb0d06 0xc5c04fc0430011))) (q (q (w 0x3a40ab80dd00de 0x1be1c580f10e76 0x29c03e86bf02bd 0x2d419c831b0136) (w 0xfd414e407d811e 0x1c427282ed09d2 0xe2c07880250bb6 0x1c60c780dd02ae)) (q (w 0x43c1ed84990475 0x4c4135818f021a 0x43c02a873b00fa 0x3c40748025011e) (w 0x1f61c580dd02ae 0x1f40f9807109dd 0x28404f806a80e3 0xd040e580ad0e76)))) (q (q (q (w 0x94179808f00e2 0x3c40c780e902ae 0x1ba035c0dd0716 0x1be1c580f10c8e) (w 0x1ac32383d104dd 0x55c074802505e6 0xe2c06e818f01e2 0x1c60a9830e80d7)) (q (w 0x1f6050801f04d9 0x962037c19500dd 0x30407c409b803a 0x3b400e824f0ea6) (w 0x13d404d80e30716 0x27e3a9824e8137 0x29618680bb0bed 0x29e07686df0cc9))) (q (q (w 0x1dfa054c37109c1 0x38c05380af8e56 0x199405740a781da 0x29c04d40af8dbe) (w 0xe2c024838b01ba 0x26e292824e8093 0x3ec0c8843300c5 0xc2031c0dd00ee)) (q (w 0x44c0e682bf06f2 0xac13182610316 0x123c034867e8057 0x1b8c3a9818b049e) (w 0x37c07e802b0462 0x12427680dd00c6 0x3ec02484ec8057 0x1261f9824a8063)))))) (q (q (q (q (q (w 0x18e018860d043d 0xe7a034c34302dd 0x1a406e8063035a 0x37a018c031043e) (w 0x18e01880ed06f2 0xad404d845703a5 0xe7c1d0867f0c0e 0x37c07680fd00c6)) (q (w 0x37401584e10062 0xc61a2819e8057 0x1c2031c13509b5 0x164427282250bf2) (w 0x10cc03184f50eea 0xc41a2839f06da 0x56406e80290056 0xac1a280dd073e))) (q (q (w 0x1b6c01540638492 0x1b84015406981ba 0x18f2034c0690dc6 0x9c1ed40718142) (w 0x35204dc08d078a 0x26c0048043017e 0x1d840ff808d00e2 0xc4c03480dd0056)) (q (w 0xe5c124406980d2 0x44c27a846109ca 0xac06e8203040e 0x1a4264806309da) (w 0x3740cb826480d3 0x1b74089406980d2 0x1b92034c02b00d2 0x1c6015806903fe)))) (q (q (q (w 0x14a04dc3b300d1 0x26c0c884e100e2 0x1a40ff87270ea6 0xc84034c02b01ba) (w 0x1b8a038c02b00c6 0x9e204dc0910406 0xb412740a7866a 0xac06e8022805b)) (q (w 0x15cc06e85af00e2 0x18c034809100e2 0x2d616581128047 0xb6016804b0a71) (w 0xac04880710169 0xb2038c06300d2 0x1a404886390ea6 0x1c40c084e100c6))) (q (q (w 0xb601180dd0056 0x70413183990631 0x1a404880230136 0xac01680dd00c6) (w 0xae19387548047 0x2cc14f843305b1 0xd1c220827d00fa 0x3c40508683003e)) (q (w 0x8c06e835f0352 0xb42fe83a2805b 0x18e1d4802d81ba 0x25401182a90351) (w 0x15c27084e907f2 0x1544023806d00aa 0x6a4016824901ba 0x18c1af80f1003e))))) (q (q (q (q (w 0x9f42dc402d8046 0x11c022826f0226 0x4dc220820a80d3 0x23c03480730866) (w 0xb403e80ad0166 0x6a407880a1003e 0x8c06e806306be 0x18e07d81da805b)) (q (w 0x1b0c1cf406981c2 0x76c07880e5068a 0xb414b802301ba 0xd7c07d80e080db) (w 0x1b6011806d003e 0xc4034c02300d1 0x24c1cf403181ba 0xd1413680ad0062))) (q (q (w 0x1406e80690142 0x5fc273403180da 0x82c09b873709c2 0x1f416984410866) (w 0x23c323843d0166 0x1b406e80a1015a 0xc407881a906be 0x1b2a034c02d0046)) (q (w 0xd7c03483410ab6 0x1b6011802d0062 0x13d415c832704ad 0xd0432384f10692) (w 0xc4078835f00d2 0x93a038c023005a 0x1b403884ef0056 0x13a432384f107e2)))) (q (q (q (w 0xd7c034834105c2 0xc4011802d01e2 0x156c1aa81a9048e 0xc41af80690682) (w 0xd8a015c023005a 0x22016c30d0176 0x6a4015802d0e86 0x191c14f402d8046)) (q (w 0x149c29c83c904f6 0x9c272824307e2 0x8c27480f106be 0x13c403784e08063) (w 0xc412183f107f2 0x8c27480f109ca 0x1a0c1be855106f6 0xb401b80cd06be))) (q (q (w 0x6a40158009017e 0x15441ad40318046 0xc404e80890d06 0x6a41af802d06fa) (w 0x72a016c02301e2 0x9e1be8683004e 0x9c06c81c502bd 0x24044830d010e)) (q (w 0xd7c01580dd0566 0x161401180f10352 0xac01181a9005a 0xde406e801a804f) (w 0x9c0118063004e 0xb602d80e08037 0x6e013801b0046 0x1382013c05909c1)))))))))) (q (q (w 0x8cc06a4031832a 0x2f40a2405b811a 0x11411a80810012 0xd7c00d802b01ba) (w 0x11601180f10352 0x962031c2210035 0x6f415e84e9060a 0xd041a484f50882)) (w 0xd7c05e80070492 0x8c0d4801b01e2 0xd3 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(1,8486434621845811880075),(7,909811793634459680),(8,123707340480647),(10,1013426478284095623),(11,102816082485383),(13,14429929505),(14,61029405171737),(16,1008920128266493985),(17,14429986849),(19,113809185431598),(20,1581239),(21,14429511713),(22,123707944304673),(23,106113409425454),(24,132503030603822),(25,8892118859784725340299),(26,64080706283422559432220811),(27,1695883),(28,79172287078433),(29,15167774859),(30,14765645958),(31,13892731014),(32,1035928528602734689),(34,123159732133921),(36,7718445103),(37,8188207151),(38,4169428079254035619857),(40,1761400),(41,16107126831),(45,56523960509000859153277068),(49,968377285387436065),(51,1040411785721290785),(52,8265118744350599241761),(53,8892195430875068637217),(59,102816082436129),(61,13892771987),(63,75263159303789047847223432),(65,959382182908108947),(69,64987621918987124745617555),(72,123155772473377),(74,12483190894),(75,544983388365709337),(79,1523822),(82,118211392807059),(83,119305132736568),(84,869295893890867246),(85,15100747921),(87,1121502420826038417),(99,990902981179441290),(100,1121528813467205789),(101,544998779045257243),(104,1116998272919207993),(109,1085491219147391136),(114,105563586428961),(115,123158255870139),(117,83572547919905),(118,123155504037921),(119,132506252222617),(120,123158188392481),(121,35738154827808),(123,132506251927705),(125,123709487816849),(130,8188125263),(131,68010084159090768928276624),(132,131956563468463),(133,37178785752499914044407826),(136,8597218666330316988586),(140,1085468127255675049),(143,131956563632263),(144,132505044361402),(146,8486466157489234174016),(148,7583785007),(150,120960708993171),(151,102816082509966),(156,127007485976711),(158,117659959230487),(160,8486344547104082747565),(161,1035927981665935533),(163,68312020479604441179709490),(164,53332488683552),(166,8892393607393635164192),(168,16107815034),(170,123157450194977),(174,67707963330605608711839777),(176,8707800065326412341423),(177,1121528812326518960),(179,495422350444249102),(180,1035941176878686272),(181,136347160117308),(182,1017927328729538735),(183,1013428676904624273),(185,869298094189404320),(193,1040437628204556334),(204,544988887064510493),(205,3800470679781707800623),(206,12886179873),(208,1085491215993086097),(210,1892475),(211,136905372737696),(212,123158188490785),(215,72844680538322124993282214),(217,102816485367922),(218,124258706997422),(219,16107061359),(220,1085494517279613073),(221,102816350888050),(222,819754100241612915),(223,1085491219214500000),(225,102816283836462),(228,1103481976277581939),(229,64987289796530653948436616),(232,8187928623),(235,9150666050928168943703),(236,30790016876566),(238,126457662332999),(239,1035945575999725768),(240,8265010643115799937057),(243,1121502421430042769),(244,544971293066715168),(247,53332488618016),(248,136349642924089),(251,48384350666774),(253,65288746528717261354746001),(254,1085494517682487497),(256,1121502422638174368),(258,106115422830749),(263,842274846889312426),(265,517946946456272922),(266,8892393620045468876967),(267,932350687727288353),(268,6899870498173819601010),(269,72846525437937515333279914),(271,123155772538913),(279,132502896615590),(288,1017916332405285031),(289,7718420539),(290,292766964349526048),(292,1761394),(295,999534),(296,1116992767508578336),(297,136349643186265),(298,36876406899304394916298784),(300,8121114734),(301,124808731189362),(302,4482848325663525781442146834940040),(303,15235440754),(307,16175087821),(308,1085491218744606873),(312,15235178610),(313,36574175502955779451183151),(316,66528238829624),(319,14564319433),(322,53332220059677),(324,544988887064903712),(325,66527433523256),(329,14295916658),(330,131956563632275),(336,1017916331868397722),(337,14161174642),(341,129756130787467),(343,16711630958),(344,130300316123196),(347,1085495068646383831),(348,67078330392679),(352,1117019165787865203),(354,123709421101171),(355,15436898419),(358,1085491219751624904),(359,544999332425162777),(362,1040445326933483655),(363,74961001577306090384318496),(365,842273747042107549),(366,1085497266461343889),(368,116562259992721),(373,9187564032779678744752),(376,111063224967282),(379,14564319436),(380,2039922),(382,105565331071033),(383,13893181582),(384,6899902034917157068915),(385,6936818046562150465651),(386,842270997188829263),(387,544999332425170969),(388,15436726394),(389,13825359983),(392,96218878451854),(394,1085473625619161248),(395,62870636662092568835793031),(398,842273747646120104),(401,106115422871725),(402,4464634536726706446361),(403,12483256435),(404,950359589014364275),(405,16712040618),(406,1040445325121503367),(407,1080974973257072754),(408,7859245322787246628978),(409,8188207207),(413,544988887400505376),(415,123709152518301),(422,842273747041992818),(423,136903761952921),(424,1085494515534741673),(427,963853889651212320),(428,74961702814824861019668632),(429,65289410557456870878118033),(431,123158188458017),(432,7651319855),(434,6899902032168378056819),(435,4464575984431777832985),(439,129757540212911),(448,67707483715237151939543073),(450,851283145722814619),(451,544998782669357081),(452,15168037003),(454,36574249303447273030254680),(455,8892344070006086434985),(456,869297544567799922),(457,544971293066723360),(458,9150666050928706699302),(459,544998783340470301),(461,1013430876934512797),(469,544988885588344857),(471,4538444028819114754080),(472,113259563843727),(477,8188125231),(478,136352328237113),(479,15436038191),(480,9150666050929377591448),(482,64986551913254707258335368),(485,1085494517682217105),(486,11677876335),(487,1117019165250486383),(489,126457730228271),(491,13893034094),(496,16711630971),(511,123707608793245),(526,1085473625686147217),(559,869298093920878737),(560,869297544030847121),(583,16107815023),(584,14765645971),(587,932345739992227975),(589,14094393483),(591,13960339591),(599,126457662529583),(641,927841586246377526),(659,1035951073422860384),(661,131956832059503),(664,97311141617696),(666,932356185352691847),(680,119311441690777),(681,131951059804241),(683,544971292731129894),(684,14765670607),(686,102816082608270),(687,132506252337287),(689,544971292999606304),(701,1085491219751624864),(707,123709890896079),(714,1085473625686343855),(717,15436726383),(720,16174915754),(735,16643956851),(738,106114617417881),(740,1008918480274292890),(744,132505379938511),(747,13893157006),(756,120960373448851),(758,8486322025257252274310),(761,123709555335328),(763,14094557338),(774,15101305032),(777,13960339654),(778,123709286916303),(780,106115020226720),(781,134702725243050),(786,65289705903524282327285908),(788,123709622419609),(791,1085495068646301872),(794,1499250),(801,1085481872358973600),(803,132505379938449),(805,1035945575999725773),(811,123709354033359),(812,106115422896285),(818,136902151184556),(821,792729753094414482),(824,1085473625619144864),(826,1085495067505336465),(833,14832697501),(839,7084391993653597536410),(843,14564368591),(850,1040445877025063113),(851,14765654223),(859,8154420235271450837128),(866,102816485294234),(870,1085463728873414798),(871,103366643802266),(873,896312544523829383),(875,1085463728604979342),(881,106115557032093),(882,1085473625417654417),(883,1040428282691272873),(885,106115288629401),(888,13624295558),(891,8892398100556023275676),(892,131957301944492),(899,15168282794),(902,102816753819818),(903,106114953126063),(905,842269899086971035),(907,1116978477548707933),(916,124258371461295),(927,132503232192687),(935,13960339598),(937,1523835),(938,1892466),(942,1121502422637977753),(943,124258371461259),(950,13892796558),(956,106114751733806),(957,842273747645841542),(958,113811198722191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573450,get4 s2573450 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573450 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x14421382b10555 0x28c0fd40518492 0x92422b805080db 0x1fc1b6816a80a3) (w 0xd7c01280dd02ba 0x9d401a406f81e2 0x13a4182824e806b 0x1bc047826f006a)) (q (w 0x1a403681bd00a2 0x3c4031822508ae 0x16c08980070492 0x8c1af81a9017a) (w 0x53c02280dd0036 0x4dc12e40078036 0x35c0898025078a 0x2e404e808900b6))) (q (q (w 0xac06e80070012 0x3c40d4835f0036 0x22a003c0450046 0x9413781130362) (w 0x2e404e808906b6 0x11c00485510396 0x3c402280070086 0x8c06e835f0352)) (q (w 0x3ec003c01b0056 0x392012c023033a 0x6c003802507fe 0x1382003c02301ba) (w 0xc8c270401b8312 0x9609784e08047 0x522015c1f1070d 0x6140a14035875e)))) (q (q (q (w 0x1ca427040438052 0x11e2818506808b 0x13c2028c59b0129 0x16e27383bd04aa) (w 0x11a031c1890281 0x11e0b483cf03d2 0x89c1284069849e 0x1282037c4e700db)) (q (w 0x532000c3a70002 0x1c621382270562 0x1a9203ec1fd0599 0x1a9a03fc60d0b0e) (w 0xab417681fd0d06 0x9dc17382c88103 0x22612484ea810f 0xfe14a811f007d))) (q (q (w 0x18a4058408b8a56 0x23e1bc803c811b 0x1a9a038c45700e1 0xcec144836d05a6) (w 0x15602a84e08127 0x134a04dc49709c1 0xa24044409d87ea 0x28604984ea8113)) (q (w 0x37416282f70be5 0x55408940a3800e 0x9940c58191030a 0x1e431240ad81ba) (w 0x21c2fb861301da 0x1a0c05d827704fe 0x1e603d82ad01ba 0x1ee16886d30bd9))))) (q (q (q (q (w 0xa1a043c2490141 0xbfc2eb826f0662 0x109c0f582788163 0x64c31740b3867a) (w 0xbdc0b7828f00be 0x184c35383770c1a 0xba401b855f0e9e 0x18640988112816b)) (q (w 0x6440ba83110152 0x21a02cc16500b2 0x13b41f084f5064e 0x10f405084f4810f) (w 0xdb41c640a18862 0x13d4275803d066e 0x1384218843d0272 0x13c41f783f309de))) (q (q (w 0x294160403d836e 0x14d4332823d0012 0x64c132861904c6 0xa416381b50086) (w 0x13d2052c2ad006e 0x28405240a98126 0x20c2e840a5807a 0x1df411e86430546)) (q (w 0x2c430c82630226 0x48412480430326 0xf40528755079a 0x13b4043824f055a) (w 0x542028c051007b 0x2cc2584083864e 0xfe426484e10b8a 0x13a427a8243072e)))) (q (q (q (w 0x144218803d09ca 0x1d4c082405189da 0xf4274875509de 0xa4271403d80a2) (w 0x13ba01ec03d00a3 0x13b404a83ef0142 0x13d2041c08309e2 0xf407f85530112)) (q (w 0x1d541e040878106 0xabc04180870052 0xcca041c083036e 0x13c427780878ea6) (w 0x20e04184ec8113 0xc92050c25909e9 0x12c427a85bf04a6 0xb4c2198356814b))) (q (q (w 0x19942ca823702c6 0x64c01e80f5014a 0xfdc27080430106 0x1722021c09f09de) (w 0x84c05b82ad04ce 0x10c26482290356 0x20c2cd84e5058e 0x2ec3be4043813e)) (q (w 0x166c15680b1001e 0xcdc27783f709c2 0x664264400f89d6 0xbe427584f5001e) (w 0x166c02182490242 0x13d2007c09f0106 0x10c425887550166 0xf6007803d01ea)))))) (q (q (q (q (q (w 0xdcc007816b0ea9 0x139401e84c90452 0x1362007c00f0862 0x3c276403d813a) (w 0x13bc1f78094801f 0xdc063404389e2 0x2d40074083855a 0x2263a983090112)) (q (w 0x2761f080b50611 0x296156807f0105 0x1382058c14b09c1 0x17427040b38246) (w 0x2de08d84e080bb 0x138202fc16500bd 0x63c27040b982e2 0x2f60c984e08177))) (q (q (w 0x138205fc18d09c1 0x1c3c27040c78602 0x35637384e0819b 0x138206bc66b09c1) (w 0x1b3427040d98aba 0x38610784e081bf 0x1382071c71309c1 0x5940da40e982c2)) (q (w 0x3ee08c84e081f3 0x138207ec38909c1 0x78427040338066 0x43622f84e0820b) (w 0x1382087c1b909c1 0x1b3c27041118222 0x46615084e0822b 0x138208dc31709c1)))) (q (q (q (w 0xdbc270411d862a 0x4861a884e0823f 0x1382091c32d09c1 0x6bc2704127870a) (w 0x1de03b84e0825f 0x1382098c73f09c1 0x86427041358dae 0xe00184e0826f)) (q (w 0x1382084c10909c1 0x5c27041398d1e 0x4ee10d84e0802f 0x138209fc22f09c1) (w 0x18c270414182da 0x50e12084e080c7 0x13820a2c21709c1 0x1ac27040118022))) (q (q (w 0x52616a84e080d7 0x138203dc07b09c1 0x16427040ad815a 0x52e00384ea80b3) (w 0xfdc2cd80590071 0x3c04f84ef01ba 0x32c109405989da 0x12c4112802f0992)) (q (w 0x93c01c801d021a 0x41200ec1ab01ba 0x81c332821f0472 0x13b4056801d09ea) (w 0x1643aa800f09ca 0x7602c8755064e 0xb7413286e30ded 0x13a40d1841d0796))))) (q (q (q (q (w 0x13c412183f90072 0x7400780dd0252 0x1643aa84ed09ca 0xe6c041400f80a2) (w 0x1fc35386150d2e 0xfbc277800f055a 0x7604f84f1091e 0x3c04480a30b35)) (q (w 0x9a4258402f813e 0x13ac1d082cf0c1a 0x74007843d05d2 0x1834053839e80a3) (w 0x9940df81e505ea 0x14427483f9017a 0x14600e809f001e 0x7ac21e830709d5))) (q (q (w 0xbc02881030962 0xbe27a800f0b7e 0x3c01780b50615 0x852017c01d013e) (w 0x10c404e405187d6 0x138c007801d005e 0x46c095400f8052 0x1ac0138031026a)) (q (w 0x3c4176824f07ee 0xeac258806f01ba 0x1d4c27784f509da 0x13c427384e5044e) (w 0x1d4c0438309001e 0x139200ec1d509de 0x9e00784e70ac6 0x3aa017c2b909dd)))) (q (q (q (w 0x51406d80f70062 0xbc278824f0b36 0x9c3a980dd09ce 0x1b200ec00f003a) (w 0xbe273802783aa 0xeea02cc00f09ca 0x13d4277801d0ea6 0xb1c04582af003b)) (q (w 0x104a035c01d05f2 0xfa416f82a501d2 0x1be219801c80db 0xf84135814703bd) (w 0x504175407f803a 0x6ac163807f04de 0x1bc00e806d09ca 0xbe416380f900d6))) (q (q (w 0xf84184406b803a 0x16a00ec06b003a 0x16e27a84ed066e 0x16a035c43d0039) (w 0x3c0ea84e508b6 0x23a02dc06b09d6 0x294035c2ad0292 0x74193824f091e)) (q (w 0x1e4248405b80b6 0x13b4127848f00ce 0x74193805b0352 0x1ac2474067801e) (w 0x19c04a848f028a 0x16e02d800f003a 0xcdc033c5bf04f1 0xbf4276802f0296))))))) (q (q (q (q (q (q (w 0xd62017c1d509ea 0x37407582fb021e 0x684072406b800e 0x9c06e806b01ee) (w 0x7427284e7005e 0x12a013c05b001e 0xbe01384f1064e 0xb1415682f700f9)) (q (w 0x204274404b887a 0x90c1fc80f10352 0x164013802f09ca 0x13a202cc00f003a) (w 0x16404a83f90096 0x1d54013801d005e 0x7600e8431003a 0x9e17d8031037d))) (q (q (w 0x7427181b707ad 0x10fc271402f8086 0xbe0178043803a 0x26a02cc01d09c5) (w 0x13d402c80410a62 0x16e00784e509ce 0x16c27682e900e1 0x3c27a84e709ca)) (q (w 0x18d402c8435005e 0x13b202cc04300b2 0x3aa010c0210082 0x9c2bd864b0c52) (w 0x13d4273802105d2 0x138c017800701ba 0x10fc007801d00b2 0x138c21a801d09c6)))) (q (q (q (w 0xf4c271400f803a 0x3e021800f003a 0x10c007859b013d 0x7608081a0801f) (w 0x422010c211001d 0xcba013c00f058e 0x2dc09b81c30566 0x44c3bc80b901c6)) (q (w 0x3c05880230722 0x22017c02709ce 0xab403d82f100ba 0xe00780b10006) (w 0x3040bc81a901e5 0x8741118225024e 0x2c4013810904e2 0xbe007802f049a))) (q (q (w 0x11416386350005 0x3a001c00f055a 0x6cc0074041840a 0x116116800e8087) (w 0x3a02cc0b1001d 0x30c007405b818a 0x1ae060800e80bb 0x3a036c231001d)) (q (w 0x88c007406f843a 0x1e60dd800e80e3 0x3a010c0210215 0x19c4007407b8c36) (w 0x1fe178800e80fb 0x3a040c5e9001d 0x3640074083818e 0x226386800e810f))))) (q (q (q (q (w 0x3a045c31d001d 0x1d74007408f8936 0x26e073800e812b 0x3a04ec0e1001d) (w 0x1184007409f81c6 0x2963af800e8147 0x3a053c34d001d 0x45400740ad8606)) (q (w 0x3060e1800e8163 0x3a061c119001d 0x47400740c585b6 0x32e08f800e818f) (w 0x3a011c023001d 0x49c00740d9825a 0x386097800e81b7 0x3a071c365001d))) (q (q (w 0x4dc007407780ee 0x3a6084800e81cf 0x3a075c659001d 0x5c00740f98272) (w 0x406100800e802f 0x3a081c6c5001d 0xcfc007406380c6 0x4260a1800e820b)) (q (w 0x3a085c77b001d 0x115c034400f804a 0x1c411280db017a 0x1ca012c00300de) (w 0x19d411f80d3019e 0xdec06380f880d3 0x4cc034864700ca 0x4c408980810172)))) (q (q (q (w 0x38c08183b1010a 0x11a032c00f0162 0x93c0b4803d0456 0x1ac04f80bd08ae) (w 0x32c09d802500ca 0x1640178063058e 0xb5c27640258006 0xc412484eb008f)) (q (w 0x1bc038806b01b6 0x23c12f80a480d3 0x35c05b80e70de2 0x1e409881130172) (w 0xc01280690086 0x9602c802f00c6 0x304088806501cd 0xcc01880df00aa))) (q (q (w 0xd7c0d480f100d6 0x18c02c8003018e 0x94019c0dd005e 0x16403280c0804b) (w 0x7dc07981248087 0x115419a834f027a 0x89411f807b0112 0xf202ac05909d6)) (q (w 0x93c2938169050a 0x72422a833508ae 0x2f402a80ad00de 0x1ac02e809f02f2) (w 0xcac019813b0086 0x18c02c80030b42 0x9401782f90866 0x3841638108804b)))))) (q (q (q (q (q (w 0xce02c80c1014e 0x2400b80b303c5 0x22c037823f0112 0x16c02e809f0036) (w 0x16407d80c50066 0x6e012802f0052 0xdd437c80bf071d 0x30c06c811300c2)) (q (w 0x40c00787070196 0xb04041805901c6 0x9600182c70036 0x94002805901c5) (w 0x23c12f80fc804b 0x3a412d8104805f 0x3340ad813101f2 0xbc07380130172))) (q (q (w 0x3c06080b10206 0x4e012801b00b2 0x102c16082b70739 0x27c1ae80e90276) (w 0xb1c00d83e50196 0x13aa012c01300b2 0x3a41d2824903ae 0xe82017c003004a)) (q (w 0xd74205839d020e 0x168403583e50196 0x16404f8031017a 0x2c00680868063) (w 0x77404b84b08017 0x2c04684e309ea 0x44c0378017039e 0xc404e82710012)))) (q (q (q (w 0x17404f85a10176 0x164001801300b6 0xbc12484eb00c6 0x4f2005c0250036) (w 0x4ec032400d8492 0xb1c02c80c10196 0xe013800300c6 0x6c0018031004d)) (q (w 0xe00582f9058e 0x29c08582c70075 0x6c008800f0182 0x22005c0590006) (w 0x44009c05d00b6 0xe00580030036 0x2e08183290bed 0x44c0ad83b90171))) (q (q (w 0x16407481030162 0x2fc06a40118006 0x1400580610022 0xc007808301c6) (w 0xc3aa80590182 0x4c4028813e800b 0x1409081030226 0x4a002c0590006)) (q (w 0x16400280030246 0x3e02e80088017 0x123c008c1a5049d 0x44a005c00b0006) (w 0xe4a009c023008a 0x132427383bd0456 0x1ac04f80bd09ea 0x2e02c800b000a))))) (q (q (q (q (w 0x8c04e801304c1 0x4e06e80030306 0x4c035807701c9 0x10fc0058059000a) (w 0xe00184310006 0x742002c457077e 0x1400184e9034a 0x13c41f980108017)) (q (w 0x13b2008c0050006 0x12c21884eb0152 0x44002800b087a 0xdc007876c800b) (w 0x24405181128017 0x1b40b9400f81ba 0x19a009c0eb0082 0x10c427a8337077a))) (q (q (w 0x10fc27680050296 0x5e22b8003077e 0x3dc27a802b0961 0x5c008802d0192) (w 0x140a580dd09ce 0x2440f3800e802f 0x3b2007c0dd0202 0x37400780af012a)) (q (w 0xe404d841c801f 0x3c02484f10142 0x14a007c0dd09da 0x3c22b80dd034e) (w 0x6e00b8003000a 0x1400b80ef001d 0x12c2007c0110006 0x13d42df800f059e)))) (q (q (q (w 0x5c01484e30036 0xbe4002c0050296 0x460028634801f 0x1d5200bc0050491) (w 0x340ec401b800a 0x3627184ef022e 0x8e277836709e9 0x140018361049d)) (q (w 0x34400d800c804b 0x1431a8003001e 0xc01184b0801b 0x3c00b84eb0036) (w 0x36006802909c6 0x2432b8615093d 0xab401f807f04be 0x8e0028037016a))) (q (q (w 0x13d419b80350049 0x13ac27383bd09da 0x1431a800f002e 0x9e1498656804b) (w 0x13c411580f70991 0x34274804d048a 0xae00184a902fa 0x9c03f80150011)) (q (w 0x5600282ad006e 0x13ac015801d0729 0x3400a800f002e 0x13bc08b84e7004a) (w 0xc27180050eaa 0xe0200ec0050c6a 0xab43b6807f00ae 0x3c4002819d00d6)))))))) (q (q (q (q (w 0x40cd4025803a 0x5ec01082788003 0x86001811702ce 0x600280010005) (w 0x4127804f0041 0x155c0ec80750132 0x94274828b0786 0x13bc08b84e706c2)) (q (w 0xc27180050eaa 0x3c27a8337077a 0x6276801d0296 0x13bc08b80150729) (w 0x407b800f0eaa 0x1c0ce801109c6 0x340028003003a 0x13c40ee82728003))) (q (q (w 0x12bc27184ef09ea 0x4014801b0006 0x1e00b84eb001e 0x1c372807d0dd5) (w 0x1e000800d01fe 0x13a4277804d09e1 0x3d400940118952 0x76000800d002b)) (q (w 0x5c2758007008d 0x74048801d001e 0x1adc2ac4007800e 0xb842eb82930032) (w 0x2424f801f00ae 0x3fc00282ad00fe 0x1c01b800d0002 0xc02f800a8013)))) (q (q (w 0x2e00380370012 0x13b400780930e2d 0x7bc003801709d6 0x13b4005849f05a6) (w 0x340008015000e 0x3740098000800f 0x1e00480070122 0xc00d80230021)) (q (w 0x2ac12484eb01de 0x40068005000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h79 h95 h97 h109 h111 h117 h123 h125 h126 h128 h136
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573450 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1433,(R Z2881 u184 184),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),Z1791,(R u63 (R u62 Z3267 62) 63),(R u65 Z449 65)⟩,⟨Z821,Z2064,Z4035,Z821⟩,⟨Z1196,Z2370,Z1196,Z1196⟩⟩,⟨⟨Z175,(R (R Z1497 u95 95) u125 125),(R u123 Z2952 123),Z175⟩,⟨Z547,Z1852,Z3774,Z547⟩,⟨Z952,(R u98 Z2160 98),Z4073,Z952⟩,⟨Z1227,(R (R Z2485 u111 111) u128 128),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1557 63),(R u127 (R u123 Z3063 123) 127),(R u65 Z239 65)⟩,⟨(R u109 Z654 109),(R u98 Z1948 98),Z3934,(R u109 Z654 109)⟩,⟨Z1051,Z2253,Z4155,Z1051⟩,⟨(R u18 Z1297 18),Z2652,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1655 u95 95) u128 128),(R (R u62 Z3198 62) u190 190),(R Z348 u79 79)⟩,⟨Z789,Z2041,(R (R Z3963 u15 15) u79 79),Z789⟩,⟨(R u82 Z1120 82),(R (R (R u109 Z2323 109) u111 111) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u123 Z1387 123),(R (R u117 Z2749 117) u119 119),(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1440,Z2898,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z486,Z1799,(R u63 Z3271 63),Z486⟩,⟨(R Z825 u79 79),(R u109 Z2097 109),Z4047,(R Z825 u79 79)⟩,⟨Z1212,(R u63 Z2399 63),Z1212,Z1212⟩⟩,⟨⟨(R Z189 u66 66),(R u62 Z1510 62),Z3007,(R Z189 u66 66)⟩,⟨Z565,(R u117 (R u109 Z1886 109) 117),(R (R Z3897 u15 15) u79 79),Z565⟩,⟨(R Z966 u81 81),(R (R Z2195 u59 59) u171 171),Z4108,(R Z966 u81 81)⟩,⟨Z1235,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1235,Z1235⟩⟩,⟨⟨(R Z296 u66 66),(R u63 Z1568 63),(R (R Z3093 u59 59) u188 188),(R Z296 u66 66)⟩,⟨Z671,(R (R Z2005 u111 111) u119 119),(R (R Z3940 u15 15) u79 79),Z671⟩,⟨Z1063,Z2259,Z4165,Z1063⟩,⟨(R u82 Z1323 82),Z2679,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z399,(R u98 Z1735 98),(R u63 Z3234 63),Z399⟩,⟨Z793,Z2045,(R (R Z3969 u15 15) u79 79),Z793⟩,⟨(R Z1155 u151 151),(R (R u109 Z2327 109) u125 125),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1401,(R u117 Z2782 117),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1447,(R (R Z2907 u119 119) u128 128),(R u65 Z125 65)⟩,⟨(R Z507 u66 66),(R u98 Z1829 98),Z3327,(R Z507 u66 66)⟩,⟨(R u82 Z910 82),(R Z2114 u97 97),Z4054,(R u82 Z910 82)⟩,⟨Z1216,(R Z2459 u176 176),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z225 65),Z1529,(R u127 (R u123 Z3049 123) 127),(R u65 Z225 65)⟩,⟨Z615,(R u117 Z1894 117),(R (R Z3919 u15 15) u79 79),Z615⟩,⟨(R u82 Z998 82),(R u123 Z2210 123),Z4115,(R u82 Z998 82)⟩,⟨Z1267,(R (R Z2620 u59 59) u179 179),Z1267,Z1267⟩⟩,⟨⟨Z329,(R Z1629 u160 160),(R u123 Z3106 123),Z329⟩,⟨Z716,(R (R Z2010 u111 111) u119 119),Z3946,Z716⟩,⟨(R Z1070 u81 81),Z2266,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u82 Z1332 82),Z2692,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z404,Z1746,(R u63 Z3239 63),Z404⟩,⟨Z797,Z2052,(R (R Z3977 u15 15) u79 79),Z797⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z2343 62),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1413,(R u63 Z2814 63),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1479,Z2919,(R u65 Z129 65)⟩,⟨Z532,(R u98 Z1839 98),Z3559,Z532⟩,⟨Z948,(R u98 Z2152 98),Z4062,Z948⟩,⟨Z1223,Z2476,Z1223,Z1223⟩⟩,⟨⟨(R u65 Z232 65),Z1540,(R u127 (R u123 Z3056 123) 127),(R u65 Z232 65)⟩,⟨Z650,(R u98 Z1937 98),Z3925,Z650⟩,⟨(R u82 Z1009 82),Z2230,Z4137,(R u82 Z1009 82)⟩,⟨Z1277,(R u123 Z2635 123),Z1277,Z1277⟩⟩,⟨⟨Z336,Z1644,(R u63 (R u62 Z3128 62) 63),Z336⟩,⟨Z720,Z2021,Z3955,Z720⟩,⟨(R u82 Z1109 82),Z2273,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R u117 Z2736 117),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z441 65),Z1779,(R u63 Z3246 63),(R u65 Z441 65)⟩,⟨Z817,Z2056,Z4019,Z817⟩,⟨Z1182,(R u109 Z2359 109),Z1182,Z1182⟩,⟨Z1426,(R u63 Z2826 63),Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1437,(R Z2883 u184 184),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R Z1793 u97 97),(R u63 (R u62 Z3268 62) 63),(R u65 Z450 65)⟩,⟨Z822,(R u109 Z2091 109),Z4038,Z822⟩,⟨Z1202,(R Z2381 u126 126),Z1202,Z1202⟩⟩,⟨⟨Z176,(R (R Z1499 u95 95) u125 125),(R u123 Z2953 123),Z176⟩,⟨Z548,(R u109 Z1880 109),Z3794,Z548⟩,⟨Z960,(R u98 Z2161 98),Z4076,Z960⟩,⟨Z1228,(R (R Z2486 u111 111) u128 128),Z1228,Z1228⟩⟩,⟨⟨Z275,(R u63 Z1560 63),(R u123 Z3068 123),Z275⟩,⟨(R u109 Z663 109),(R Z1982 u167 167),Z3936,(R u109 Z663 109)⟩,⟨(R u117 Z1053 117),Z2254,Z4156,(R u117 Z1053 117)⟩,⟨(R u82 Z1316 82),Z2656,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z387,(R (R Z1656 u95 95) u128 128),(R (R u62 Z3199 62) u190 190),Z387⟩,⟨Z790,Z2042,(R (R Z3964 u15 15) u79 79),Z790⟩,⟨Z1126,(R (R u109 Z2324 109) u111 111),Z1126,Z1126⟩,⟨(R Z1388 u95 95),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1442,Z2901,(R u65 Z115 65)⟩,⟨Z489,(R u98 Z1826 98),(R u63 Z3272 63),Z489⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u109 Z2102 109),Z4048,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1213,Z2435,Z1213,Z1213⟩⟩,⟨⟨(R Z190 u66 66),(R u62 Z1516 62),(R (R Z3012 u114 114) u126 126),(R Z190 u66 66)⟩,⟨Z612,(R u117 Z1888 117),Z3902,Z612⟩,⟨(R Z967 u81 81),(R (R Z2196 u59 59) u171 171),Z4110,(R Z967 u81 81)⟩,⟨Z1248,Z2594,Z1248,Z1248⟩⟩,⟨⟨Z300,(R u63 Z1571 63),(R (R Z3094 u59 59) u188 188),Z300⟩,⟨Z674,(R Z2006 u111 111),Z3943,Z674⟩,⟨(R u117 Z1064 117),Z2261,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u82 Z1325 82),Z2680,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z400,(R u98 Z1736 98),(R u63 Z3235 63),Z400⟩,⟨Z794,Z2046,(R (R Z3970 u15 15) u79 79),Z794⟩,⟨Z1156,(R (R (R u109 Z2328 109) u111 111) u125 125),Z1156,Z1156⟩,⟨Z1404,(R u117 Z2783 117),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1470 u157 157),(R (R Z2909 u119 119) u128 128),(R u65 Z126 65)⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),Z3328,(R Z510 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2145 98),Z4056,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1217,(R Z2460 u176 176),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z226 65),Z1532,(R u127 (R u123 Z3050 123) 127),(R u65 Z226 65)⟩,⟨Z616,(R u117 (R u109 Z1898 109) 117),Z3922,Z616⟩,⟨(R u82 Z999 82),(R Z2218 u111 111),Z4121,(R u82 Z999 82)⟩,⟨Z1268,Z2624,Z1268,Z1268⟩⟩,⟨⟨Z330,(R Z1630 u160 160),(R u123 Z3107 123),Z330⟩,⟨Z717,Z2011,Z3949,Z717⟩,⟨(R u82 Z1103 82),Z2267,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1337,(R Z2696 u114 114),Z1337,Z1337⟩⟩,⟨⟨Z405,Z1763,(R u63 Z3240 63),Z405⟩,⟨Z814,Z2053,(R (R Z3978 u15 15) u79 79),Z814⟩,⟨(R (R Z1179 u95 95) u119 119),(R u62 Z2345 62),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1421,(R u63 Z2815 63),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1481,(R (R Z2933 u59 59) u185 185),(R u65 Z130 65)⟩,⟨Z541,(R u98 Z1840 98),Z3613,Z541⟩,⟨Z949,(R u98 Z2154 98),Z4063,Z949⟩,⟨Z1224,Z2479,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z233 65),(R Z1548 u126 126),(R u127 (R u123 Z3057 123) 127),(R u65 Z233 65)⟩,⟨(R u109 Z651 109),(R u98 Z1942 98),Z3928,(R u109 Z651 109)⟩,⟨(R u82 Z1011 82),Z2233,Z4138,(R u82 Z1011 82)⟩,⟨Z1280,Z2636,Z1280,Z1280⟩⟩,⟨⟨Z342,Z1646,(R u63 Z3137 63),Z342⟩,⟨Z723,Z2031,Z3957,Z723⟩,⟨(R u82 Z1113 82),(R u109 Z2307 109),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1369,(R u117 Z2745 117),Z1369,Z1369⟩⟩,⟨⟨(R u65 Z443 65),Z1780,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u65 Z443 65)⟩,⟨Z818,Z2057,Z4028,Z818⟩,⟨Z1184,(R u109 Z2362 109),Z1184,Z1184⟩,⟨Z1428,Z2859,Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1438,(R Z2884 u184 184),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R Z1795 u97 97),(R u63 Z3269 63),(R u65 Z452 65)⟩,⟨Z823,Z2094,Z4039,Z823⟩,⟨Z1210,(R u63 Z2388 63),Z1210,Z1210⟩⟩,⟨⟨Z184,Z1500,Z2958,Z184⟩,⟨Z558,(R u117 Z1881 117),Z3868,Z558⟩,⟨Z961,Z2166,Z4077,Z961⟩,⟨Z1231,Z2488,Z1231,Z1231⟩⟩,⟨⟨Z287,(R u63 Z1562 63),Z3071,Z287⟩,⟨(R u109 Z664 109),(R Z1983 u167 167),Z3937,(R u109 Z664 109)⟩,⟨Z1057,Z2256,Z4162,Z1057⟩,⟨(R u82 Z1319 82),(R Z2670 u50 50),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z388,(R (R Z1657 u95 95) u128 128),(R (R u62 Z3200 62) u190 190),Z388⟩,⟨Z791,Z2043,(R (R Z3965 u15 15) u79 79),Z791⟩,⟨Z1129,(R (R (R u109 Z2325 109) u111 111) u125 125),Z1129,Z1129⟩,⟨Z1394,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1444,Z2904,(R u65 Z117 65)⟩,⟨Z497,(R u98 Z1827 98),(R u63 Z3274 63),Z497⟩,⟨(R u82 Z906 82),(R u109 Z2103 109),Z4050,(R u82 Z906 82)⟩,⟨Z1214,(R Z2456 u176 176),Z1214,Z1214⟩⟩,⟨⟨(R Z191 u66 66),Z1527,(R (R Z3016 u114 114) u126 126),(R Z191 u66 66)⟩,⟨Z613,(R u117 (R u109 Z1892 109) 117),Z3906,Z613⟩,⟨(R u18 Z985 18),Z2198,Z4111,(R u18 Z985 18)⟩,⟨(R Z1260 u17 17),(R (R Z2615 u59 59) u179 179),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z310,Z1606,(R (R Z3096 u59 59) u188 188),Z310⟩,⟨Z675,(R (R Z2008 u111 111) u119 119),Z3944,Z675⟩,⟨(R u117 Z1065 117),Z2262,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u82 Z1328 82),Z2690,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z401,(R u98 Z1739 98),(R u63 Z3236 63),Z401⟩,⟨Z795,Z2047,(R (R Z3972 u15 15) u79 79),Z795⟩,⟨Z1158,Z2329,Z1158,Z1158⟩,⟨Z1407,(R (R Z2805 u114 114) u126 126),Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1473 u157 157),(R (R Z2910 u119 119) u128 128),(R u65 Z127 65)⟩,⟨Z512,(R u98 Z1837 98),Z3493,Z512⟩,⟨Z917,(R u98 Z2148 98),Z4059,Z917⟩,⟨Z1218,Z2472,Z1218,Z1218⟩⟩,⟨⟨(R u65 Z227 65),Z1534,(R u127 (R u123 Z3051 123) 127),(R u65 Z227 65)⟩,⟨Z617,(R u98 Z1932 98),Z3923,Z617⟩,⟨(R u82 Z1000 82),Z2223,Z4122,(R u82 Z1000 82)⟩,⟨Z1273,Z2630,Z1273,Z1273⟩⟩,⟨⟨Z332,(R Z1631 u160 160),(R Z3123 u128 128),Z332⟩,⟨Z718,Z2019,Z3950,Z718⟩,⟨(R u82 Z1107 82),Z2269,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1341,(R Z2697 u114 114),Z1341,Z1341⟩⟩,⟨⟨(R u1 Z420 1),Z1777,(R u63 Z3244 63),(R u1 Z420 1)⟩,⟨Z815,Z2054,(R (R Z3979 u15 15) u79 79),Z815⟩,⟨(R (R Z1180 u95 95) u119 119),(R u109 Z2356 109),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1423,(R u63 Z2823 63),Z1423,Z1423⟩⟩⟩,⟨⟨⟨Z139,(R (R Z1495 u95 95) u125 125),(R (R Z2934 u59 59) u185 185),Z139⟩,⟨Z542,(R u98 Z1841 98),Z3633,Z542⟩,⟨Z950,(R u98 Z2157 98),Z4067,Z950⟩,⟨Z1225,(R (R Z2482 u111 111) u128 128),Z1225,Z1225⟩⟩,⟨⟨(R u65 Z237 65),(R Z1551 u126 126),(R u127 (R u123 Z3061 123) 127),(R u65 Z237 65)⟩,⟨Z652,(R u98 Z1943 98),Z3929,Z652⟩,⟨Z1021,Z2242,Z4139,Z1021⟩,⟨(R Z1285 u81 81),(R Z2643 u119 119),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z345,Z1649,(R u62 Z3187 62),Z345⟩,⟨Z777,Z2039,Z3958,Z777⟩,⟨(R u82 Z1115 82),(R u109 Z2311 109),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u123 Z1371 123),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u123 Z1371 123),(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1781,(R u63 (R u62 Z3265 62) 63),(R u65 Z446 65)⟩,⟨Z819,Z2058,Z4030,Z819⟩,⟨Z1190,(R u109 Z2364 109),Z1190,Z1190⟩,⟨Z1430,Z2862,Z1430,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1439,Z2897,(R u65 Z28 65)⟩,⟨Z455,(R Z1796 u97 97),(R u63 Z3270 63),Z455⟩,⟨(R Z824 u79 79),(R u109 Z2096 109),Z4044,(R Z824 u79 79)⟩,⟨Z1211,(R u63 Z2390 63),Z1211,Z1211⟩⟩,⟨⟨Z185,(R u62 Z1504 62),(R u62 Z2966 62),Z185⟩,⟨(R Z564 u79 79),Z1882,Z3896,(R Z564 u79 79)⟩,⟨Z962,(R (R Z2191 u59 59) u171 171),Z4105,Z962⟩,⟨Z1234,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z1234,Z1234⟩⟩,⟨⟨Z288,(R u63 Z1566 63),(R (R Z3092 u59 59) u188 188),Z288⟩,⟨(R Z665 u79 79),Z1988,Z3938,(R Z665 u79 79)⟩,⟨(R u117 Z1058 117),Z2258,Z4163,(R u117 Z1058 117)⟩,⟨(R u82 Z1322 82),Z2678,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z395,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u62 Z3201 62) u190 190),Z395⟩,⟨Z792,Z2044,(R (R Z3966 u15 15) u79 79),Z792⟩,⟨(R Z1154 u151 151),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1400,Z2753,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1446,(R (R Z2906 u119 119) u128 128),(R u65 Z118 65)⟩,⟨Z498,(R u98 Z1828 98),Z3324,Z498⟩,⟨(R u82 Z907 82),(R u109 Z2109 109),Z4053,(R u82 Z907 82)⟩,⟨Z1215,(R Z2458 u176 176),Z1215,Z1215⟩⟩,⟨⟨(R Z193 u66 66),Z1528,(R u127 (R u123 Z3045 123) 127),(R Z193 u66 66)⟩,⟨Z614,(R u109 Z1893 109),Z3916,Z614⟩,⟨(R u82 Z997 82),(R u123 Z2199 123),Z4112,(R u82 Z997 82)⟩,⟨Z1262,(R (R Z2619 u59 59) u179 179),Z1262,Z1262⟩⟩,⟨⟨Z316,(R Z1628 u160 160),(R u123 Z3105 123),Z316⟩,⟨Z713,(R (R Z2009 u111 111) u119 119),Z3945,Z713⟩,⟨(R u117 Z1069 117),Z2265,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u82 Z1331 82),Z2691,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z403,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3238 63),Z403⟩,⟨Z796,Z2051,(R (R Z3975 u15 15) u79 79),Z796⟩,⟨Z1167,(R u62 Z2341 62),Z1167,Z1167⟩,⟨Z1412,(R u63 Z2811 63),Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1478,Z2912,(R u65 Z128 65)⟩,⟨Z522,(R u98 Z1838 98),Z3496,Z522⟩,⟨Z935,(R u98 Z2151 98),Z4061,Z935⟩,⟨Z1222,Z2474,Z1222,Z1222⟩⟩,⟨⟨(R u65 Z231 65),Z1538,(R u127 (R u123 Z3055 123) 127),(R u65 Z231 65)⟩,⟨Z618,(R u98 Z1936 98),Z3924,Z618⟩,⟨(R u82 Z1007 82),Z2229,Z4135,(R u82 Z1007 82)⟩,⟨Z1274,(R u123 Z2634 123),Z1274,Z1274⟩⟩,⟨⟨Z333,(R Z1632 u160 160),(R u63 (R u62 Z3125 62) 63),Z333⟩,⟨Z719,Z2020,Z3952,Z719⟩,⟨(R u82 Z1108 82),Z2270,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1363 u59 59) u155 155),(R Z2699 u114 114),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z440 65),Z1778,(R u63 Z3245 63),(R u65 Z440 65)⟩,⟨Z816,Z2055,Z4018,Z816⟩,⟨(R (R Z1181 u95 95) u119 119),(R u109 Z2357 109),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1425,(R u63 Z2824 63),Z1425,Z1425⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1496 u95 95) u125 125),(R (R Z2935 u59 59) u185 185),Z172⟩,⟨Z546,Z1850,Z3641,Z546⟩,⟨Z951,(R u98 Z2158 98),Z4068,Z951⟩,⟨Z1226,(R (R Z2484 u111 111) u128 128),Z1226,Z1226⟩⟩,⟨⟨(R u65 Z238 65),(R Z1552 u126 126),(R u127 (R u123 Z3062 123) 127),(R u65 Z238 65)⟩,⟨(R u109 Z653 109),(R u98 Z1944 98),Z3931,(R u109 Z653 109)⟩,⟨Z1023,Z2250,Z4154,Z1023⟩,⟨(R Z1286 u81 81),Z2647,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1654 u95 95) u128 128),(R u62 Z3196 62),(R Z347 u79 79)⟩,⟨Z788,Z2040,Z3959,Z788⟩,⟨(R u82 Z1119 82),(R u109 Z2320 109),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u123 Z1376 123),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u123 Z1376 123),(R u123 Z1376 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1789,(R u63 (R u62 Z3266 62) 63),(R u65 Z447 65)⟩,⟨Z820,Z2060,Z4034,Z820⟩,⟨Z1191,Z2368,Z1191,Z1191⟩,⟨Z1432,Z2869,Z1432,Z1432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
