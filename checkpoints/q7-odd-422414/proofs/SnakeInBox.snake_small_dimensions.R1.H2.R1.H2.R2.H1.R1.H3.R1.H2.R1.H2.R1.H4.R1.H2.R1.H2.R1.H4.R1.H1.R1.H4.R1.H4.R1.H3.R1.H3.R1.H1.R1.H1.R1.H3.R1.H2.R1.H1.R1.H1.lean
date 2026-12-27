import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2568059 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 792729753094504590) (lf 1008927826794610844) (lf 10603937822)) (node (lf 114908697059469) (lf 66524279136281) (lf 139104396091627) (lf 128655343566906)) (node (lf 32437673631771) (lf 680003) (lf 16712114409) (lf 16913416316)) (node (lf 1417379) (lf 117661972979858) (lf 3162467) (lf 1417379))) (node (node (lf 11208417415) (lf 97318524493969) (lf 123709890961617) (lf 14362632278)) (node (lf 12013707411) (lf 103916399648939) (lf 7584210991) (lf 16107044942)) (node (lf 103914386186389) (lf 14027399367) (lf 139104664395965) (lf 103914386186389)) (node (lf 127005875364007) (lf 14564384919) (lf 117657408552976) (lf 127005875364007))) (node (node (lf 10403045515) (lf 133603213631667) (lf 1908965) (lf 11677581358)) (node (lf 47832447000599) (lf 8389107741) (lf 16443662563) (lf 15435874394)) (node (lf 87421510402190) (lf 14832738507) (lf 8658067577) (lf 87421510402190)) (node (lf 58827831894059) (lf 136904298930377) (lf 117657945423896) (lf 58827831894059))) (node (node (lf 43432789794823) (lf 1499191) (lf 136905372803241) (lf 12214550582)) (node (lf 100615985488019) (lf 4228341807) (lf 2040051) (lf 1982693)) (node (lf 53328528777233) (lf 53331750412305) (lf 3178789) (lf 53328528777233)) (node (lf 11879686315) (lf 1810525) (lf 10469720092) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 96218677297294) (lf 6376087639) (lf 128653464518686)) (node (lf 792713258540826760) (lf 136901614297241) (lf 139104127639725) (lf 138550948364346)) (node (lf 87421711769747) (lf 1745097) (lf 1121530463204868280) (lf 87421711769747)) (node (lf 1482925) (lf 16443416787) (lf 3285391) (lf 1482925))) (node (node (lf 92919001325703) (lf 132503030800529) (lf 15101264080) (lf 1876131)) (node (lf 12013756563) (lf 103366643826858) (lf 7449927759) (lf 14362034262)) (node (lf 121506572181645) (lf 15638143177) (lf 139104597278908) (lf 121506572181645)) (node (lf 3825541129) (lf 53332287348761) (lf 128652524994576) (lf 3825541129))) (node (node (lf 13624369291) (lf 8929061901273685835922) (lf 495453140528414790) (lf 11677769774)) (node (lf 47832447049751) (lf 103916399599773) (lf 16309313715) (lf 16643981402)) (node (lf 10671538318) (lf 14027432077) (lf 8658034801) (lf 10671538318)) (node (lf 102815948431499) (lf 9150593986187843240136) (lf 128653061865496) (lf 102815948431499))) (node (node (lf 96216999387275) (lf 279253416822489110) (lf 58830516477995) (lf 126456051843126)) (node (lf 118209782210711) (lf 4228243487) (lf 1990887) (lf 131956831289446)) (node (lf 6509830169) (lf 123709085556881) (lf 3326251) (lf 6509830169)) (node (lf 15906250925) (lf 68725718605853) (lf 128653330300956) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 3288719377) (lf 6376054815) (lf 138549069316126)) (node (lf 936845489248239752) (lf 1531963) (lf 9298240007368016167116) (lf 15435874371)) (node (lf 102814874558603) (lf 1876181) (lf 8255266907) (lf 102814874558603)) (node (lf 1368103) (lf 16443482325) (lf 83572547584016) (lf 1368103))) (node (node (lf 900812294115631238) (lf 1466419) (lf 13060772240729089523746) (lf 1982499)) (node (lf 117108257235091) (lf 1548349) (lf 132507057856721) (lf 126458199326806)) (node (lf 990895282651873420) (lf 1663051) (lf 1056891) (lf 990895282651873420)) (node (lf 12416589993) (lf 66526963769369) (lf 138548129792016) (lf 12416589993))) (node (node (lf 112710479126669) (lf 12416622771) (lf 128108608643239) (lf 131953073193006)) (node (lf 100615582834835) (lf 139100905906333) (lf 139104933028083) (lf 126458870415456)) (node (lf 53328528793629) (lf 4058707078566841499718) (lf 1056881) (lf 53328528793629)) (node (lf 129204361715851) (lf 51133398278171) (lf 138548666662936) (lf 129204361715851))) (node (node (lf 96217938911371) (lf 12282388631) (lf 130307900334251) (lf 136351656640566)) (node (lf 119307280507029) (lf 279256166004293664) (lf 1892535) (lf 131957099724906)) (node (lf 811043) (lf 132505178546321) (lf 3350935) (lf 811043)) (node (lf 8707709976289488486540) (lf 68725987057693) (lf 138548935098396) (lf 8707709976289488486540)))) (node (node (node (lf 11208302727) (lf 7583703081) (lf 4722803383716721393696) (lf 12215148598)) (node (lf 5570224147) (lf 32439015923739) (lf 9298240007367613317292) (lf 15033172046)) (node (lf 837755303000948874) (lf 47834057990151) (lf 68727732084797) (lf 837755303000948874)) (node (lf 100617059377319) (lf 423386749323591750) (lf 95667175669776) (lf 100617059377319))) (node (node (lf 5033287691) (lf 102816619602099) (lf 1089999767986790562) (lf 16912769148)) (node (lf 1237015) (lf 8389107771) (lf 132506990739632) (lf 136353804124246)) (node (lf 3468267126628559306766) (lf 99740291233316286277107722) (lf 1007679) (lf 3468267126628559306766)) (node (lf 8560118009301034123400) (lf 119311441666201) (lf 95667712540696) (lf 8560118009301034123400))) (node (node (lf 43432789811215) (lf 12416622741) (lf 1908841) (lf 102266795671606)) (node (lf 118208171548823) (lf 516151) (lf 139104933028021) (lf 136354475212896)) (node (lf 6509830175) (lf 1712209) (lf 3285391) (lf 6509830175)) (node (lf 8633913990596238000266) (lf 67626072629275) (lf 100066027552796) (lf 8633913990596238000266))) (node (node (lf 783713206178758790) (lf 66524279136309) (lf 129758144315562) (lf 12482986042)) (node (lf 972878684850667668) (lf 576494840922374176) (lf 576527280542384216) (lf 16242311280)) (node (lf 1859747) (lf 1728595) (lf 3244363) (lf 1859747)) (node (lf 4058562945784431820814) (lf 123709890863261) (lf 102265185058846) (lf 4058562945784431820814))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 6510338139) (lf 123155906297886)) (node (lf 114908697059465) (lf 8120639513) (lf 132507057873101) (lf 131953878499386)) (node (lf 50029859676187) (lf 811075) (lf 16712114393) (lf 138555109113976)) (node (lf 1417385) (lf 1744981) (lf 3260771) (lf 1417385))) (node (node (lf 13355901063) (lf 132503030849705) (lf 123709823844560) (lf 737315)) (node (lf 10403111059) (lf 103916399583387) (lf 7449960551) (lf 1982542)) (node (lf 121506572230805) (lf 14564335817) (lf 139104127525053) (lf 121506572230805)) (node (lf 127005338427527) (lf 1777753) (lf 9664413712) (lf 127005338427527))) (node (node (lf 11476787339) (lf 133603213598867) (lf 1941733) (lf 117659421818926)) (node (lf 30238650327059) (lf 95509714816837451367415836) (lf 16443662547) (lf 15704342618)) (node (lf 87421510402190) (lf 15906480331) (lf 8658067569) (lf 87421510402190)) (node (lf 90068884532266470469812234) (lf 123709622395033) (lf 10201284632) (lf 90068884532266470469812234))) (node (node (lf 43433863536647) (lf 279253966913945638) (lf 132506789159081) (lf 123157516910646)) (node (lf 118208171532435) (lf 4228341791) (lf 2040039) (lf 16643981413)) (node (lf 6509830173) (lf 62127843434513) (lf 3260709) (lf 6509830173)) (node (lf 12684992683) (lf 53332555817037) (lf 123155772080156) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 1450033) (lf 6376087631) (lf 131951999451166)) (node (lf 936828446616682632) (lf 1116994424628740264) (lf 139104396091597) (lf 639043)) (node (lf 87421711769739) (lf 1876169) (lf 8389615723) (lf 87421711769739)) (node (lf 1876141) (lf 14832836821) (lf 3178869) (lf 1876141))) (node (node (lf 92919001391241) (lf 797232803100295312) (lf 123709823844560) (lf 15436374118)) (node (lf 14161240211) (lf 103366643826842) (lf 7449927727) (lf 123159664394326)) (node (lf 846763051944411276) (lf 14564270217) (lf 139104060407996) (lf 846763051944411276)) (node (lf 11879653543) (lf 66526426882073) (lf 131951059927056) (lf 11879653543))) (node (node (lf 13624500363) (lf 3825639475) (lf 495453140528414758) (lf 15369355310)) (node (lf 47832446984199) (lf 139100906021037) (lf 1099011914909499570) (lf 16912449626)) (node (lf 87421510402190) (lf 15906611405) (lf 8658034785) (lf 87421510402190)) (node (lf 129205167038635) (lf 9150562459341049888920) (lf 131951596797976) (lf 129205167038635))) (node (node (lf 87420906365063) (lf 12416639155) (lf 4501501009324950503466) (lf 128655075131446)) (node (lf 7896026202252887867526) (lf 4094107681) (lf 1990871) (lf 16242229350)) (node (lf 6509830161) (lf 132505178579089) (lf 3277107) (lf 6509830161)) (node (lf 12684992653) (lf 68725987057749) (lf 131951865233436) (lf 12684992653)))) (node (node (node (lf 2617368583) (lf 7583703087) (lf 6375989279) (lf 11677319203)) (node (lf 1204243) (lf 33539064487979) (lf 9298240007368016167084) (lf 1982531)) (node (lf 102815008776339) (lf 125358554317000) (lf 8255266875) (lf 102815008776339)) (node (lf 30239724216359) (lf 14832803989) (lf 85771570872336) (lf 30239724216359))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 133606435250403) (lf 1982627)) (node (lf 99516339658901) (lf 4094124085) (lf 132507057856689) (lf 128657222615126)) (node (lf 990895282651824268) (lf 50033081294923) (lf 1056879) (lf 990895282651824268)) (node (lf 15637815465) (lf 123709622509781) (lf 85772107743256) (lf 15637815465))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 15638257831) (lf 16241770542)) (node (lf 118207768879251) (lf 851282596235411612) (lf 139104664576213) (lf 128657893703776)) (node (lf 2214846489) (lf 4058707078566841499662) (lf 1056865) (lf 2214846489)) (node (lf 129205167022219) (lf 51133398212635) (lf 86871887822876) (lf 129205167022219))) (node (node (lf 96217938911367) (lf 828762948696850582) (lf 129758144512202) (lf 138550679928886)) (node (lf 119309428007049) (lf 576494841190875184) (lf 1761463) (lf 16242262122)) (node (lf 1368227) (lf 132506252353681) (lf 3178821) (lf 1368227)) (node (lf 1433647) (lf 139103322218709) (lf 10940039198) (lf 1433647)))) (node (node (node (lf 10134610055) (lf 7583703057) (lf 4722803383716721328160) (lf 12483584058)) (node (lf 3422773267) (lf 4501284810151336230938) (lf 7584211051) (lf 1876046)) (node (lf 837756402512576650) (lf 127008023060679) (lf 4722929499901061333084) (lf 837756402512576650)) (node (lf 96218610196615) (lf 423386749323591702) (lf 100065222246416) (lf 96218610196615))) (node (node (lf 2885902347) (lf 102816485367955) (lf 827491) (lf 100067235512366)) (node (lf 30238650343447) (lf 68723570860061) (lf 132506990543024) (lf 138552827412566)) (node (lf 3468267126628559273998) (lf 13691871370) (lf 909375) (lf 3468267126628559273998)) (node (lf 1400875) (lf 136904298930389) (lf 100065759117336) (lf 1400875))) (node (node (lf 43433863553039) (lf 16443187381) (lf 66528037642343) (lf 12214362166)) (node (lf 100615582834823) (lf 516143) (lf 9298276040563618513076) (lf 138553498501216)) (node (lf 2214830105) (lf 53331750412365) (lf 3293443) (lf 2214830105)) (node (lf 1417261) (lf 4501428942933745877066) (lf 102265050841116) (lf 1417261))) (node (node (lf 1187857) (lf 3825655849) (lf 129207784521898) (lf 123157785346106)) (node (lf 972878684850667656) (lf 576493741410746400) (lf 576527280542384184) (lf 136355548954736)) (node (lf 827437) (lf 50033618231379) (lf 3342667) (lf 827437)) (node (lf 4058562945234340462606) (lf 139103322218653) (lf 10603749406) (lf 4058562945234340462606))))) (node (node (node (node (lf 1204359) (lf 96768768688270) (lf 6510338135) (lf 15369224222)) (node (lf 97316510998665) (lf 101717107974297) (lf 132507057873069) (lf 16241868858)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 16712016089) (lf 50031738724379)) (node (lf 1482921) (lf 14564368595) (lf 3309923) (lf 1482921))) (node (node (lf 1122313) (lf 132503030849681) (lf 15101296856) (lf 1335386)) (node (lf 12013723795) (lf 102816351084699) (lf 7449960527) (lf 16643981390)) (node (lf 103914386186381) (lf 15638077641) (lf 139104597410012) (lf 103914386186381)) (node (lf 8486322021408760414342) (lf 53332287348821) (lf 123154966773776) (lf 8486322021408760414342))) (node (node (lf 13624270987) (lf 6863008549520194945170) (lf 2007269) (lf 11677679662)) (node (lf 47832446984211) (lf 103916399665309) (lf 16443662515) (lf 16107044954)) (node (lf 10671571094) (lf 14832771277) (lf 8658067553) (lf 10671571094)) (node (lf 102816082665643) (lf 136904298930329) (lf 123155503644696) (lf 102816082665643))) (node (node (lf 43433863667727) (lf 279253966913945622) (lf 9150634525732254580904) (lf 12214640694)) (node (lf 100615985488007) (lf 4228309039) (lf 2040023) (lf 16644874360)) (node (lf 2214797329) (lf 62128917192721) (lf 3309861) (lf 2214797329)) (node (lf 15906218155) (lf 68725987057755) (lf 15369207836) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 3288719405) (lf 6376087583) (lf 16241639454)) (node (lf 936845489248256140) (lf 1116994424628740248) (lf 139104396091565) (lf 14362001475)) (node (lf 102815008792731) (lf 1745101) (lf 8389615707) (lf 102815008792731)) (node (lf 1876149) (lf 16443449557) (lf 3252619) (lf 1876149))) (node (node (lf 110511187435657) (lf 1080961229026328744) (lf 1859683) (lf 15704809578)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 7449731119) (lf 14362124374)) (node (lf 990878240020267148) (lf 15638012041) (lf 1139544861982818492) (lf 990878240020267148)) (node (lf 12416524455) (lf 66526963769429) (lf 16241524752) (lf 12416524455))) (node (node (lf 86321394720907) (lf 7852171315) (lf 495453140528185382) (lf 126455514972206)) (node (lf 84023517546404981246148614) (lf 139100906021021) (lf 2007157) (lf 15033213024)) (node (lf 18144022470673) (lf 14832738445) (lf 1056889) (lf 18144022470673)) (node (lf 102816082649227) (lf 51133398278219) (lf 16241590296) (lf 102816082649227))) (node (node (lf 96216999387271) (lf 12416639143) (lf 4501501008774590709802) (lf 131953610063926)) (node (lf 7896026205551422750854) (lf 4094042145) (lf 1990839) (lf 136354877866086)) (node (lf 352291) (lf 132506252353737) (lf 3309875) (lf 352291)) (node (lf 15906349229) (lf 53332555767837) (lf 16241623068) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 7583703085) (lf 1843297) (lf 11678277678)) (node (lf 1812127763) (lf 67624059232299) (lf 8855504637150434525356) (lf 14362001486)) (node (lf 102815008776331) (lf 47834058006599) (lf 8255135803) (lf 102815008776331)) (node (lf 30239724199943) (lf 16443416725) (lf 86871082516496) (lf 30239724199943))) (node (node (lf 1812062219) (lf 32439284424723) (lf 1053968771944571042) (lf 16643981347)) (node (lf 954862087250813074) (lf 4094124077) (lf 132507057660081) (lf 131955757547606)) (node (lf 1302559) (lf 58829979639883) (lf 1056831) (lf 1302559)) (node (lf 15637881001) (lf 123709622509769) (lf 86871619387416) (lf 15637881001))) (node (node (lf 1171471) (lf 16443154611) (lf 15504007335) (lf 136351119769646)) (node (lf 87421443301511) (lf 1135011022027194524) (lf 139104664576181) (lf 131956428636256)) (node (lf 53328528793625) (lf 4058707078566841466894) (lf 3162371) (lf 53328528793625)) (node (lf 6862972516324592599178) (lf 67626206978075) (lf 10940022812) (lf 6862972516324592599178))) (node (node (lf 711647915559436422) (lf 1515577) (lf 129758144512170) (lf 12482887738)) (node (lf 828746454143238280) (lf 576494841190875168) (lf 1117025763931635894) (lf 136355146301546)) (node (lf 1400995) (lf 1008921229187940496) (lf 3227973) (lf 1400995)) (node (lf 4058562945784431853606) (lf 123709890928797) (lf 95668115193886) (lf 4058562945784431853606)))) (node (node (node (lf 11208351879) (lf 97318524526737) (lf 4722803383716452892704) (lf 1335374)) (node (lf 10134659219) (lf 4501284810151336165402) (lf 7584211047) (lf 15435874382)) (node (lf 1286173) (lf 117661167575174) (lf 4722929499900524331068) (lf 1286173)) (node (lf 127005338443943) (lf 423386749323493398) (lf 102264245534736) (lf 127005338443943))) (node (node (lf 5033517067) (lf 133603213615283) (lf 958565) (lf 102266258800686)) (node (lf 47830836387863) (lf 4094074909) (lf 132506722107568) (lf 15033172058)) (node (lf 3468267126078467915790) (lf 5436448843) (lf 778303) (lf 3468267126078467915790)) (node (lf 32438747504683) (lf 123709622493337) (lf 102264782405656) (lf 32438747504683))) (node (node (lf 43433863536651) (lf 16443220149) (lf 132506789404873) (lf 12214452278)) (node (lf 118207768879239) (lf 516127) (lf 9150688575524852891828) (lf 15705350250)) (node (lf 53328528777241) (lf 53331750412361) (lf 3326211) (lf 53328528777241)) (node (lf 4094009387) (lf 4501428942933745877018) (lf 10469621788) (lf 4094009387))) (node (node (lf 2951695242168969052172) (lf 3825655833) (lf 1941613) (lf 15369453626)) (node (lf 972878684850651272) (lf 581699) (lf 576527280542253112) (lf 138554572243056)) (node (lf 10773348927599370633250) (lf 50033618214931) (lf 3342675) (lf 10773348927599370633250)) (node (lf 97318524510351) (lf 139103053717661) (lf 10603839518) (lf 97318524510351))))) (node (node (node (node (lf 1335431) (lf 96768768655502) (lf 6510338127) (lf 126454441230366)) (node (lf 114910844559501) (lf 101717107875993) (lf 139104127639757) (lf 136351925076026)) (node (lf 50031738740763) (lf 1679561) (lf 136905641107641) (lf 50031738740763)) (node (lf 1876137) (lf 14832804051) (lf 3342691) (lf 1876137))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 15101296848) (lf 15033720928)) (node (lf 14161207443) (lf 846779546229620890) (lf 7449960495) (lf 16912449614)) (node (lf 121506572230797) (lf 14027399305) (lf 139104597409980) (lf 121506572230797)) (node (lf 3825541159) (lf 66526963769431) (lf 126453501706256) (lf 3825541159))) (node (node (lf 11476885643) (lf 8929043885775664726162) (lf 1892455) (lf 123156980039726)) (node (lf 30238650327047) (lf 139100906021045) (lf 134706483716275) (lf 1982554)) (node (lf 10671571086) (lf 15906513101) (lf 1056893) (lf 10671571086)) (node (lf 129204361732267) (lf 136903761928345) (lf 126454038577176) (lf 129204361732267))) (node (node (lf 87420906365067) (lf 279253966913847318) (lf 1925227) (lf 15369420854)) (node (lf 118208171532423) (lf 4228309023) (lf 2039991) (lf 128658296356966)) (node (lf 53328528744465) (lf 132506252353741) (lf 3162411) (lf 53328528744465)) (node (lf 12685025453) (lf 53332555816989) (lf 126454307012636) (lf 12685025453)))) (node (node (node (lf 89070240874630) (lf 3288719401) (lf 6376054863) (lf 136350046027806)) (node (lf 936845489248256136) (lf 1116994424628641944) (lf 139104127393965) (lf 737347)) (node (lf 102814874558611) (lf 1876173) (lf 8389615675) (lf 102814874558611)) (node (lf 1026919682631073954) (lf 14564368533) (lf 3187075) (lf 1026919682631073954))) (node (node (lf 110512261243017) (lf 1080961228892078224) (lf 13060754226330580041762) (lf 16107462768)) (node (lf 86321931657363) (lf 102816283967642) (lf 1974385) (lf 15369683030)) (node (lf 990895282651873428) (lf 8560262142083443769480) (lf 1139544861982818492) (lf 990895282651873428)) (node (lf 15637749927) (lf 66526963769417) (lf 136349106503696) (lf 15637749927))) (node (node (lf 95118293082253) (lf 4094107701) (lf 495452590436827174) (lf 128654538260526)) (node (lf 87421443301523) (lf 139100905971869) (lf 13724936101521842143284) (lf 15369764960)) (node (lf 2214846493) (lf 44535523139655) (lf 8657969249) (lf 2214846493)) (node (lf 129205167055019) (lf 67626206978131) (lf 136349643374616) (lf 129205167055019))) (node (node (lf 96217938927759) (lf 100617327796375) (lf 130307900334283) (lf 16241836086)) (node (lf 1253401) (lf 3825606689) (lf 1892567) (lf 138553901154406)) (node (lf 417827) (lf 123709085524113) (lf 3277117) (lf 417827)) (node (lf 15906218125) (lf 68725987057741) (lf 136349911810076) (lf 15906218125)))) (node (node (node (lf 9597689991) (lf 3288670225) (lf 4722803383716721393744) (lf 12214255651)) (node (lf 3422740499) (lf 67624059232283) (lf 9298226494919463764140) (lf 737358)) (node (lf 711654513434574986) (lf 56630687948871) (lf 2072701) (lf 711654513434574986)) (node (lf 56628540203047) (lf 1761367) (lf 10939924496) (lf 56628540203047))) (node (node (lf 2885804043) (lf 11289668610479358230546) (lf 1089997568963535010) (lf 16644333688)) (node (lf 954862087519248530) (lf 4094124061) (lf 132506990739664) (lf 16242098262)) (node (lf 3468267126628559306774) (lf 50033081278475) (lf 1007727) (lf 3468267126628559306774)) (node (lf 15637749897) (lf 123709622509721) (lf 10939990040) (lf 15637749897))) (node (node (lf 25840603766799) (lf 12685090997) (lf 1044962122311188646) (lf 138550143057966)) (node (lf 100615985504407) (lf 516155) (lf 139104933028053) (lf 16242180192)) (node (lf 2214846481) (lf 4058707078016750108686) (lf 3187075) (lf 2214846481)) (node (lf 8633859947400709554314) (lf 67626072694811) (lf 95667980976156) (lf 8633859947400709554314))) (node (node (lf 783705509597364358) (lf 3825655861) (lf 1062978719843958954) (lf 117660227125306)) (node (lf 972861642219094152) (lf 576494841190809632) (lf 2039929) (lf 138554169589866)) (node (lf 1466531) (lf 1080978823225868432) (lf 3293509) (lf 1466531)) (node (lf 4058562945784431853582) (lf 139103322218701) (lf 100066161770526) (lf 4058562945784431853582)))) (node (node (node (lf 13355835527) (lf 132503030849709) (lf 4722803382616941264928) (lf 14362001443)) (node (lf 10403094675) (lf 4501284809600976371738) (lf 7584211023) (lf 15704342606)) (node (lf 86322065875085) (lf 1646665) (lf 139104664527037) (lf 86322065875085)) (node (lf 100617059360903) (lf 423386199232135190) (lf 9664315408) (lf 100617059360903))) (node (node (lf 10403029131) (lf 102816619585683) (lf 1876195) (lf 11677491246)) (node (lf 47830433718279) (lf 8389107765) (lf 1085497268139327664) (lf 1876058)) (node (lf 87421577519247) (lf 14027432139) (lf 576527829895462974) (lf 87421577519247)) (node (lf 32438747488267) (lf 136903762026649) (lf 10201186328) (lf 32438747488267))) (node (node (lf 25840603750407) (lf 9002857885867424759956) (lf 132506789404841) (lf 117659958689846)) (node (lf 118209782161559) (lf 4228341815) (lf 9298276040562678857908) (lf 1982565)) (node (lf 2214830097) (lf 62128917192783) (lf 3162391) (lf 2214830097)) (node (lf 4094009357) (lf 4501428942933745811482) (lf 117658213859356) (lf 4094009357))) (node (node (lf 2951695242168969052168) (lf 8120639543) (lf 68727060930667) (lf 126456320278586)) (node (lf 1269787) (lf 614467) (lf 576527279736946744) (lf 16644980856)) (node (lf 1384611) (lf 12470404363979179180050) (lf 3318163) (lf 1384611)) (node (lf 96218744414351) (lf 139103053652125) (lf 117658348077086) (lf 96218744414351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c1610d82130b31 0xd7c24f840706a1 0x127424f869c8e0f 0x1c2e19183128e13) (w 0x1c3637484a10c99 0x1c3424e84ab0ca1 0x1c3e10882f88e1b 0x1b62388c197089d)) (q (w 0x4da389c6d108b6 0x13e238ac2dd020e 0xb6431d471788b6 0xb7409d471985b6) (w 0x1c7624e853e8e37 0x1c7e16c827f04c5 0x7d2390c1cf0411 0x84c17c4723832e))) (q (q (w 0x52405181468e4b 0x17d40e785f88e4f 0x144428986788e53 0xb5c16c86588e57) (w 0x126c25186e88e5b 0x1cc608381388e5f 0x1cce0ac81570b49 0x1cd616d82d70c79)) (q (w 0x1cde0bb8243001d 0xbca39cc0e90295 0x96c26f473b8572 0xb8410981f489bf) (w 0x1cf622d844c85c3 0x149a39fc45b09fd 0x12da3a0c1e303ca 0xb7417b47438902)))) (q (q (q (w 0x1d1e1e184288e8b 0x51406b80d90cbd 0x1d26310800e81b3 0x1c4007474b80e2) (w 0x3d23a6c63b0c32 0xb5c17b474f850e 0x1d4e1b684288ea3 0x1d5633c850d0d11)) (q (w 0x3a3abc5470db5 0x43c08886258c4a 0x18e400747598cf2 0x189e313800e8c73) (w 0xc4a30dc61b001d 0x1aa23adc3f707e6 0x1a523aec40b081e 0x17fa3afc5fd0822))) (q (q (w 0x1d7e3af8413081e 0x1492314c629001d 0x3b23b0c443088a 0x186400747638146) (w 0x197c13f86b88ecb 0x197c1d386708ecf 0x9fc36c47698cc6 0x15642b5476b8cc6)) (q (w 0x63a2acc563046e 0xc12310c6af0c42 0x1114293476d8ae6 0x127c2fe476f8886) (w 0xb642fb47718c16 0x1dd603881468ee7 0x44c3bbc0cf0289 0x196430c800f0ef3))))) (q (q (q (q (w 0x45408986248c33 0x1df60e782028ef7 0x1dfe08a80710295 0x3a3c0c2d90cb9) (w 0x11e23c1c1150226 0xb643314785839e 0x1e2621984748f0f 0x1b623c5c54d0d71)) (q (w 0x1b0a3c6c5530a9a 0x1cae39586810a2a 0x1e3e305849b0c11 0x17f23c8c1a10411) (w 0x18223c9c6070952 0x1a123cac5fd094a 0x1bda3cbc5ed056e 0x17d23ccc5e90582))) (q (q (w 0x3a3cdc2dd05b6 0x48c05b479d8c2a 0x1ac21c9c09f0726 0x3a3cfc6950952) (w 0x734102461d8c3a 0x1e8e17481f88f43 0x12ec25c832508c9 0x128c24e86f08f4b)) (q (w 0xc8c19484bc8f4f 0x190c1d386548f53 0x191c25386d28f57 0x1b6c1f486bc8f5b) (w 0x7b423c47af8bc6 0xb0417a47b183c6 0xa3c0c2828c8f67 0x60c0c4828a851b)))) (q (q (q (w 0x1ed60b182f4851f 0x1ede33081970d81 0x1a5a3dcc1130289 0x125a3ddc4070806) (w 0x13ac37544978886 0x13a435b47bd89de 0x1ef63de87bf8d62 0x1f0612882570555)) (q (w 0x1f0e34c840b0d79 0x15843e2c58f0aa9 0x1f0a3e3c17d0002 0x64422747bb8f76) (w 0x1f2609080f48f87 0x1f2e37684ef0d71 0x1f2c27184e50d61 0x1f3613f86f48f97))) (q (q (w 0x139627084e50d6d 0x1bfc3e7c4eb0d71 0x13b435b47d189ca 0x19ba3eac65f0fa7) (w 0x1f563ea84f309d6 0x15562ab85550001 0x99a2abc47f0a39 0x7840ec42818502)) (q (w 0x1f663b382f48faf 0x1f5e10487d7040d 0xbd23edc20b05ed 0x82c17c47dd8562) (w 0x5cc0ba82088fbf 0x173a3ebc7d70fc3 0x18ea3f1c27d04fe 0x65c0fd47e584fe)))))) (q (q (q (q (q (w 0x5e421f84368fcf 0x11c024847a8fd3 0x1fb623e851c8fd7 0x1fbe021804508f5) (w 0xbe23f8c19703f1 0x120423a47f384fe 0x1fde0e782048feb 0x10da3fcc4810a49)) (q (w 0x10da3fdc4e309c2 0x137221bc4ed09e2 0x97429247fd871a 0x7a410247ff8a56) (w 0x79c102480183ca 0x2004295880383c6 0x20160d582049003 0x8240d580210349))) (q (q (w 0xcac0dc4807840a 0x202e22e84b69013 0x98a20fc365083d 0xac417b480d8462) (w 0x20460718144901f 0x16aa409c3910a55 0x7cc10986510422 0x205e1c58312902b)) (q (w 0x12dc25d81b308c9 0x206e1c683129033 0x20761d983b50625 0x10a240fc3c10625) (w 0x11642264821903a 0x16de2db800e9047 0x15ca412c4cd09f9 0x15ce18280010f8a)))) (q (q (q (w 0x8ce11982350f8d 0xc4a0bfc17f001d 0x19c0a347c586da 0x10a41a28424904f) (w 0xc1c18683cb1053 0x1a5c20486949057 0x904157475d8eba 0x109c1918424905b)) (q (w 0x20c61c68524905f 0x20ce320840f0c85 0xb5241ac1970d61 0x10d2290c52104ba) (w 0xd9420e4435887e 0x20e61ac8352906f 0xbd241dc2b70ea1 0x195241ec5390a62))) (q (q (w 0x1f94132483f89c2 0x210e29486569083 0x936126855902f9 0x1b122acc5150d89) (w 0xda421348458a22 0xccc19b8572908f 0x1ece2a387b29093 0x13e2425c54d05e9)) (q (w 0x15ca27cc459099a 0xc4a2b9c37d06f6 0x207a426c3c3077a 0xd9c3e2481f8776) (w 0xcd408183de8f8b 0x974154484f8a22 0xec427f485184aa 0x5c019485388b6))))) (q (q (q (q (w 0x822019c091011a 0xa0c27f4805900a 0x215e286864490ab 0x50242cc0c10739) (w 0x2e41ce485b80ce 0x217e02c813a90bb 0x150432884810cad 0x3241ce48618a92)) (q (w 0x21961f3841890c7 0x219e17380c9026d 0x1062434c50d0cad 0x1164224486b87ca) (w 0x21be1b0841c90db 0x1662438c3e10831 0xc5c1ce487386c2 0x146e1f2851a90eb))) (q (q (w 0x75243bc3f10831 0x14fa43cc73703ca 0xb342eb487b8952 0x21f61f283e70cae) (w 0x195a421c3e51086 0x21a426684d30a36 0xf84421486989a6 0x21fe287853e9087)) (q (w 0x1c34224c45b0891 0x11f428d48818ca2 0x134c32b850d099a 0x2206440864c8a37) (w 0x210631d82e71081 0x21e2441c3590835 0x21e6264847b0086 0x14fa442c7190a7d)))) (q (q (q (w 0x12a422448878a1a 0x1c5c28b84ce9113 0x7942c784990b16 0x10b4218847b0b02) (w 0x194439f888904f2 0x192c32486130c7e 0x9e61c1830d08ce 0x1cda1c1c40b0a7d)) (q (w 0xb7c31e84cf83a6 0x18ec265847b0706 0x12a41c1458189da 0x18f43c182ae8707) (w 0x1324238838305be 0x218c2fa858108e3 0x9e424086570a1a 0x1eac43484ed0c76))) (q (q (w 0x102c254847d0c2a 0x9e632a8643062e 0x16061c683910849 0xa84122800903a9) (w 0x12643ad852904a6 0x162e265847b03ca 0x162c434c42d1101 0x162e186864b0c2a)) (q (w 0x133c0ea87eb028d 0x11c4265847b10f2 0x195c28688630bea 0x16042c58481090a) (w 0x191c32a83170816 0x13ac32184e104f2 0x18ec32686450c82 0x2212238c61509da))))))) (q (q (q (q (q (q (w 0x10941f986570a1a 0x191c27684710746 0x102c27584e104f2 0x193432286410952) (w 0x11c618b835084f3 0x133e1ac86410952 0x193428d86470846 0x20cc32286430662)) (q (w 0x21e61c8838d09d6 0x1eac445c4250c8d 0x17d40648840911b 0x3c05480a5028a) (w 0x2106118863b0c2a 0xc5c43181470be9 0x21043f580450c82 0x13b431d846f0c9a))) (q (q (w 0x138432a84eb0c86 0x19443f2873e9083 0x13ac4198840911f 0x9e423788790996) (w 0x1cdc02281469083 0xb7c2fa863d0f06 0xb7e31d861505ce 0x1e0e32684a90c81)) (q (w 0x195c448c75b0849 0x191c16f8783110e 0x132c42083a30f56 0x192c322883310f2) (w 0x13ac276827908de 0xe8c446427989c2 0x190418b888885bf 0x146c322446f8ca2)))) (q (q (q (w 0x146e1c8838d1116 0x210c20b835f0c81 0x10b423d81e503aa 0x193430a865108de) (w 0xe0a237c6470006 0x13b432686410e32 0x11bc24086570a1a 0x195428d88330f56)) (q (w 0x9e4275864309c2 0xc3419d86450c8e 0x19021c1c2790006 0x13b4326858b062e) (w 0x146c27086550c86 0x22121c1c38309d6 0x11be32b850d09da 0xe0c32084a90902))) (q (q (w 0x13ac41986450c9a 0x146e447864c8707 0xc186833b0705 0xe8c212427984f2) (w 0x9e627482788707 0x9e613c8861107d 0x1eac2c5c35f082d 0x191a30ac54307ca)) (q (w 0x19143208615084e 0xd2c27584e11066 0x195c2418651068e 0x192c13c8313090e) (w 0x185618b839884f3 0x15d418247838c82 0x20cc16f86148aeb 0x190c326834b0c82))))) (q (q (q (q (w 0x190c3d5878285bf 0xe1c419888b0c9a 0x192c16f8313070a 0x13ac274827906f2) (w 0x1344292427989c2 0x195c323875b05bf 0xde632585430a9e 0x105a30ac16b0b31)) (q (w 0xf7a3c1c35f080a 0x15dc182483f81fe 0x15de2a58416860b 0xcea420c86908e5) (w 0x210e23a84730096 0x134c430c3f30a49 0x152c32b864710d3 0x149432b48798a82))) (q (q (w 0x15dc442c3e107ca 0x20641ac86451113 0x12a4430846e9117 0x9e432686450c82) (w 0x109c1c5842888df 0x1954276851a90c3 0x138423786470f56 0xd64444451b89d6)) (q (w 0x195423786470f56 0x9e4270881909d6 0x11be322851b0c96 0xc5c1c183411081) (w 0x109a1c1c64d0c82 0x10b42398341067e 0x193432083171102 0x21063e288188a37)))) (q (q (q (w 0x13ac32182790a36 0x11bc18984e10caa 0x1e0c320446f8c96 0x19143288643110a) (w 0x11bc32387ab1116 0x195427582790c96 0xe0c38b446f89c2 0x192c32885810626)) (q (w 0x138432a86430c9a 0x13ac419846f099a 0x133c40c438384f2 0x190c326864b0706) (w 0x1304239833109c2 0x9e4275883308de 0x1eac3f284fc8707 0x11bc26683830c8e))) (q (q (w 0x20cc270865509da 0x2104323438389d6 0x15242a588790ca2 0x192c27086550706) (w 0x14fa1c1c4e904f2 0x9f417c446f8a86 0x146e14e863c899f 0xde61bc85490ca9)) (q (w 0x137221ac1790869 0x5e421c44dd888a 0x91e0bb82468873 0x7620eac17503a9) (w 0x5d40eb41d982ea 0x6960b981a483af 0x136a124c1770491 0x5dc12244db888a)))))) (q (q (q (q (q (w 0x137e22284de848b 0x126224ac4430929 0x110c24844998886 0x124e22184928923) (w 0x1ff2232c44108c9 0x5e43fd4445888a 0x10de0bc84368b03 0x70a19cc2ff0671)) (q (w 0x5bc11b416d82da 0x8de180837e8387 0x10c21bfc171085d 0x103438a442f82e2) (w 0x1c5616b873a8863 0x20da38bc7e1100d 0x10f4126473b8a9e 0x9961738264849b))) (q (q (w 0x212221ec4050739 0x154c20c478385fe 0x1fee203841c8fc3 0x15ca3fec40310d5) (w 0x152c42945738602 0x20de1d48858900f 0x107a2bbc3a70aed 0x156c000441f8a9e)) (q (w 0x62ae80008ab7 0x5f22aec56102f9 0x15940be45618ac6 0x157e2c7855e82fb) (w 0x15d22b1c58f0acd 0x16242c145658b1a 0x15862c485608acf 0xc122adc57f0ab5)))) (q (q (q (w 0x15c42b443058afe 0x62b880008ad3 0x3a0b9c173001d 0x5d4007417982f2) (w 0x5de0bb800e82eb 0x3a0c0c181001d 0x18ac00745718be6 0x15fe319800e8aeb)) (q (w 0x3a2c1c62f001d 0x18dc00745898baa 0x163e316800e8b1b 0x63a007c597001d) (w 0x2c0c74007800e 0x36006818e8017 0x10ba0c7c30306fd 0x10ec0c743038606))) (q (q (w 0xc0e21d8302831f 0x1c521bfc43f0871 0x1044433442f8a8e 0x9360b7824c8873) (w 0x1ff2170c4a105c1 0x1044431443b8a8a 0x15de20785768b2f 0x11c6251833508e1)) (q (w 0x17ce1ac85d58c82 0x18ae005800702ed 0x12ea316c5110a7d 0x11c0eb462f8696) (w 0x18de08b82aa8c67 0xabc15581e303ad 0x210615c87508e2b 0x15b2424c1070535))))) (q (q (q (q (w 0xde4328456d8ab6 0x190a1bcc34706ce 0x191427588330baa 0x21841ac83830c9e) (w 0x1756326864b0626 0xe8c41f885d0289 0x18ec17388290bea 0xf84288883309da)) (q (w 0xe0c3278645066a 0x190c2ea8641062e 0x128c29f864d09d6 0x144427588330c9a) (w 0x20a61c1864f0c8a 0x10e22f9c5f3084d 0x20a42f9483f8206 0x13ac41986430c9a))) (q (q (w 0x17ce1c1864f0c8a 0x1944414c48b1031 0xde42a085490cae 0x175427086550c96) (w 0x32413243798be6 0x1756252862c84cb 0x12dc25e81e9092d 0x20ce14182f48be7)) (q (w 0xde2429c10d0555 0xfe4423437989d2 0x21763ef84ba908f 0x2c00680070f39) (w 0x219e064813a90c7 0x14a243cc3790ca5 0x127c29f4881859a 0x222e00e81729113)))) (q (q (q (w 0x1cfe32682830e7d 0x1932446c4811085 0x522447c87b09de 0x9d417c489380d6) (w 0x225e4448650912b 0x14aa44cc0ff0871 0x97426e489b84ba 0x514078812c913b)) (q (w 0x149444e852a81e3 0x227e1a08472913b 0x82c1b586150ea1 0xd5a30ac4b9096e) (w 0x192c431475180aa 0x192c22f86148c97 0xac443e82d10c7a 0x122c442852b09aa))) (q (q (w 0x18561f385d707c2 0x14aa431c1e70c95 0x1942442c3e110fa 0xd3c20b458b8b16) (w 0xc4a1a7c39907b6 0x1eaa1edc3fd07fe 0x194a450c65309d6 0xe2c41848a389d6)) (q (w 0x12ec19284b89063 0xf7c01a8356864b 0x113c00a87830aaa 0x1db42c28303073a) (w 0xdf420b835b060a 0x12a418b834f06f6 0xc7c274864d089f 0x18fc324846704f2)))))))) (q (q (q (q (q (q (q (w 0x228c32186530c26 0x441ab42799142 0x15cc18cc319073a 0x105c01d835d06b6) (w 0x129419a83df08d6 0x192423e82790c9e 0x228c321834f0c26 0x10cc32642799142)) (q (w 0xc1c18f8843089e 0x18fc32484670706 0x63a227c6530c26 0xec1ab846d062e) (w 0x161418c8555006a 0xd741ad83050eda 0x129419a83df082e 0xdec13c844f0c9e))) (q (q (w 0x228c321834f06fa 0x2284309863f0c92 0x9e62198472831f 0xc161cc83cd0e0d) (w 0xc5c32984e90c99 0x10cc4464305860a 0x185429f84a50c9e 0xc1432886530c9a)) (q (w 0x195c450888f0c86 0x193a1a7c18f07ca 0xd6e23e848108d6 0x14ac44282b10a35) (w 0xd742b9803706b6 0xf4418c835106ae 0x12a418b8399079a 0x190c1828651069e)))) (q (q (q (w 0xf843098649111e 0x63c1f2865707c6 0x44000418f9142 0x15f41aa83510072) (w 0xe641ce8099046e 0xc160ac82f4846f 0x13720c7c18f0c89 0xd7c20e431984aa)) (q (w 0xabc16581d6869f 0xd6e260847483af 0xc9426a846310c5 0x12043fc87430a56) (w 0xd761ac835f0ca2 0x15da1bdc8730ff5 0x1914240888506ba 0xe641e7841686bb))) (q (q (w 0xd7c274864d062e 0x18f41c1835d0ca2 0x143432b86530a2a 0x195432285110c9e) (w 0xd763d58643031e 0x120442184c10a4d 0xc2420082cd0b16 0x1eac20a8383060e)) (q (w 0x195c32985150c7a 0x1914288864f0a1a 0x63e1ae83e1031e 0xab41aec253048d) (w 0xca43a1437d855e 0x228c0c743838646 0xf3608882ac831f 0x1f1421343cf83a6))))) (q (q (q (q (w 0x193418b8858889f 0xe8c1e184e90b72 0xde41b686430852 0x191c32984ed0c76) (w 0x195c42b8897031e 0x21e41da87528a37 0x146e451851a8afb 0x1616183845d0be5)) (q (w 0x22722c5c3830ea5 0x11743f445f38916 0x193405c887488bb 0x3fc2fa84e9028a) (w 0x144419a83df109e 0x162c1d186430c9e 0x175c1f087530afa 0xde4417864507f6))) (q (q (w 0x146c0c786470ca6 0xbe427687e48afb 0xdbc2cc870502be 0xde441783fb0bae) (w 0x1cfc32845998ca2 0xe8c1e185b909d2 0xde432a85990852 0x146c0c786470ca6)) (q (w 0x27405b418f8afa 0xd4a05bc0fb01fa 0xd7c20d4379866a 0x15f602a81468a37) (w 0xe961f583a5082d 0xefe1e383bf0625 0xfae1c583450e15 0x14aa2ccc483096d)))) (q (q (q (w 0x14a22ebc4890596 0x91a2fac4d9058e 0x91e15482ad0152 0x1d0a309c1e10455) (w 0x1f142cc46158f8a 0x18f611384be8b33 0x149a31fc04f0111 0x13843294649891a)) (q (w 0xc4a0c7c18f0c9f 0x121c44e46578906 0xc2420047058626 0xe0c41883128e0f) (w 0x90c157470b8902 0x63e0c786408e7f 0x12522f9c30d0be5 0x4240a14783861a))) (q (q (w 0x213e39b82aa8fcb 0x1c1242bc0e10289 0xf043ad47058eb6 0x14a242cc429084e) (w 0x153432a486389aa 0x1354293418f831e 0x63e327818e90e7 0x1982327c0d70291)) (q (w 0x74c15648798a1a 0x19cc16685d8910b 0x19aa447c3e507ce 0xf9c3f048978a22) (w 0x228e0e682ac9143 0x7da452c1090ec9 0x20ec32c48a78376 0xfc43f048a98bb2)))))) (q (q (q (q (q (w 0x22b614186709157 0x5d2457c1cf055d 0x10cc23d48b1808e 0x22d60dd82049167) (w 0x229245bc3b10e75 0x74c15748a58216 0x155e28585569173 0xc4a45dc21305ed)) (q (w 0xaba45ec3f907ea 0x230615688bf84a6 0x199c006800b0ec9 0x23161b0859a9187) (w 0x19a4463c4e90cdd 0x1974465c4a91193 0x230e00388c2919b 0x1972282c505096d))) (q (q (w 0x81a467c6690952 0x89410248d180da 0x23560e782ac91a7 0xe0246bc7e908f5) (w 0x6941044381870a 0x94c29448d9900a 0x2376167852891b7 0x51a46fc225040d)) (q (w 0x21d433448e1821a 0x10d426584f491c7 0x2396270866e89eb 0xe8c32e88c711c5) (w 0x238e05c865f0a7a 0xcd429e88cd0ea1 0x209427a47518cc2 0x52c08982a50702)))) (q (q (q (w 0xe8c2dd82830ea2 0x238c16e85f70a6a 0x19ac47286710e5a 0xa9632f8669062e) (w 0xa940a480730c31 0x238c16e85f705ae 0x231c38c872d039a 0x1cfc33742a58cba)) (q (w 0x1cb4039874d0226 0xb742fb871905b6 0x8f41544751854a 0x19cc4008007058e) (w 0xf7c33383e107d2 0x6ac2ec87650cde 0x3fc08a810d0226 0x1d440a582050412))) (q (q (w 0x14e432e8335054a 0x17dc38c872d0a7a 0x19ac471866105ba 0x4540898764854b) (w 0x11d41a1833a8ea3 0x1f0c104480188f6 0x1324157875100e6 0x13a433481cf085a)) (q (w 0x1c4024814a8f87 0xc5c3e1847b1002 0x13a433481cf0cba 0x197c47182a50cde) (w 0x17dc38c872d119a 0xe840a442a585ba 0x1cc3a881448f87 0xb742fb83a10f86))))) (q (q (q (q (w 0xa96152872d0e32 0xaaa1d0c6671185 0xcb401947c38486 0x14aa019c091036e) (w 0x692196c1e703d2 0x6741014825835e 0xab405482a89187 0x239e0f384ba91c7)) (q (w 0x18ec32e806f1189 0x4bc0f58052918b 0xcd41ef48e9825a 0x4e2476c65d11d7) (w 0x1372477c103081a 0x5da1c4c4c30712 0x1e92261c0a50036 0xb52478c183043e))) (q (q (w 0x5da479c1e704a6 0x7743e348f5814a 0x23de0e6837c83bb 0x23e60ba81730411) (w 0xbe247dc0e70291 0x84c26748fd8ece 0x11360cb844c899f 0x1d2247fc1ed0931)) (q (w 0xaaa480c0e501c2 0x2407541d783ae 0x20ec2ef40eb8006 0x240e0c881f49077) (w 0x1892482c1970da1 0xa02483c0cf01aa 0x123c29542818182 0x12ec3d48656891f)))) (q (q (q (w 0x242608581468caf 0xd0e23a834308f5 0x165243fc54310fd 0x4ea485c05b00ca) (w 0x2414331490d80ca 0x243e0868144920b 0x1cca488c48508e9 0x154437e49138122)) (q (w 0x245e18b8356922b 0xd0c23a88ff0559 0x2466276865291ff 0x1b8400580070afd) (w 0x1c0ba82029237 0x2c00381730016 0x2c003861a923b 0x1c312491f8cfa))) (q (q (w 0x1cc0a449218016 0xf7a492c0d51247 0x222a493c53d0a72 0x222e10282030082) (w 0xab2494c00d123d 0x238c445492b822a 0x2476006891c925b 0x714496c92d0559)) (q (w 0x1dce16e8772925f 0x15c217dc15f05f5 0x24c630280070016 0x24c2499c36306f1) (w 0x1372498c605001a 0x14ac49ac5270722 0x79c13582a8926f 0x9ae49885f903c2))))))) (q (q (q (q (q (q (w 0x714135826d0405 0x1e6c16b85f91262 0x9ae3b98287050a 0x9b629e853b1265) (w 0x125a135c2dd04d5 0x24ce25c84bd068e 0x106a49cc0731005 0xd841bc493b86c2)) (q (w 0x9aa49ec53d0a76 0x10dc400493f828a 0x250e12b82a89283 0x25160d881ad0405) (w 0xb2c24489350bad 0x15449e8780926b 0x25261658246928f 0x1f5a409c81309b9))) (q (q (w 0x23c23ebc209038e 0x122423a48f1891a 0x1cc0a5494b838e 0x71440182ac929b) (w 0x33c3a681469007 0x9ac49f80d701aa 0x250a49fc2d905b6 0x24943a8425184a2)) (q (w 0xb5c13587190cb2 0x136a4a1c93f05b2 0xd9435044db9026 0xf9c2f8481386c2) (w 0x44c313494f87ca 0x250a4a8c67b022a 0x1e92327c26b0c9e 0x25024a9c18b090a)))) (q (q (q (w 0x245c33f49418316 0xcd427984f10cee 0x19d433c89410d02 0x15429e853b0226) (w 0x24fc327894300e2 0x1c40c0826b05ae 0x606135864f00e6 0x60416d89191285)) (q (w 0x44c33e800c8303 0x192c06b89228c9f 0xbec007491785b6 0x2474158806f0416) (w 0x5cc2c482a90412 0x43448b862902ee 0x192c327891f022a 0xb5c13a85350302))) (q (q (w 0xa1c142893f05b6 0x5d20c0c26b1286 0x11c16b864f122e 0xb6c0e2891885f7) (w 0xa14143818105f6 0x18a6135893f1286 0x1cd40cf8073040d 0xa1c17d81e10c52)) (q (w 0x9ac49f8943050a 0xfa4344419f8302 0x13b426d8741124e 0x176c33c8675066a) (w 0x186c0e381090d02 0x11c07f82d70e6a 0xa1c17d81e503c6 0x24fc4a182850512))))) (q (q (q (q (w 0xa260cf818104d6 0xa2408981c50f39 0xb6c13582fb033e 0x11c4a18287050a) (w 0x170a0c0c93f0302 0x21ba0cfc6c90762 0x1942135c53d0a6a 0x16e43268647100e)) (q (w 0x201c34142878caa 0xbee24084b88513 0x3a314c1131021 0x192e039806f00e2) (w 0x19b2327c2d90cd5 0x9b616c866104da 0x7cc03982d90e99 0x1a0616c86608cab))) (q (q (w 0x253c2f083f10d95 0xab23a0c41907e3 0x1d3608a81470086 0x204632f82e50c85) (w 0x130e0a384c30555 0x130a437c4d10a4d 0xccc2b944c38e9a 0xd2c24a4333866e)) (q (w 0x245e16382a88ae7 0x1c6416c89250b75 0x27c07a491d8ee6 0x249e3a88146923f) (w 0x1c6449380710c31 0x1dcc48e85bb0522 0x247608a81468c33 0x1862493c8f50289)))) (q (q (q (w 0x44c0a3461985b2 0x250616c85ba927f 0x250e38c8655028d 0x73c400494f821a) (w 0x255e16c83a092ab 0x23b24acc2d90bb1 0x1c84327853d0a72 0x3fc33081490042)) (q (w 0x1092476c7190ea2 0xf841f38787054a 0x256416c866111da 0x250c4a787190caa) (w 0x13d627484f4854b 0xa9232ac2d90b35 0xa340dc48ed927e 0x10a41e083290656))) (q (q (w 0x109c1fa83f90626 0x9b20dcc18701de 0x9b60c383f50f8a 0x9b4096834911d1) (w 0x1a020dcc6550372 0x2740dc8787128e 0x7fc4ab864f028a 0xb2416281cf03fa)) (q (w 0x2430c82ab055e 0x1e0402a82a50226 0x1c64476806f0caa 0x9b616c866e8373) (w 0xcd429e853b1071 0xca440448398d02 0x109c214828d0eb6 0x24f43c3883910b2)))))) (q (q (q (q (q (w 0x255c32781870d02 0xb1c0e781fd03fe 0x3bc15582af0596 0x15415281130c32) (w 0x23b403786550f02 0x132c13641fd8e32 0x14ec29c846d085a 0x1a0412e80a7066a)) (q (w 0x71432782d5028a 0xaac15781bb039e 0x1c643c082a50226 0x512053c1fd0372) (w 0xa9408980a7014a 0x6e61f887ae814f 0x132c0e784e90869 0x2ae3e180ab11c6))) (q (q (w 0x14a20fec47f0c11 0x24ca12ec5270ae6 0x2342146c203039e 0x7340ba89310336) (w 0x1a40b942a5838a 0xa94102820300da 0xa961f4860082e7 0xfc603680690ae1)) (q (w 0x802053c0a70ee5 0x11b6110819b00da 0xc4a23fc3c50849 0x81a1b4c36906de) (w 0x10022b9c01b0042 0xe441ed83450eb6 0x184428686008c33 0x1956302875b0c9f)))) (q (q (q (w 0x2514103804303b1 0x1a060d881ad0306 0x1e0611382291261 0x16123c3c02d01ed) (w 0x1fe22c2c3090f8a 0x14aa3d7c4811136 0xde230cc5270c32 0x138430648098816)) (q (w 0x1d6c1e087529073 0x226e3e2842290b3 0x1802476c4810a4d 0xdc4189493d8a22) (w 0x250e1f28600927f 0x191a3abc5530ead 0xeac2dd47ab8f56 0xeac2e249478ce2))) (q (q (w 0xea436c494f874e 0x17024abc94f0b9e 0x1ae44acc6ab0762 0xcd437b495b92ae) (w 0x257e279874892bb 0x14ba4b0c0430405 0x125618683f3092a 0x81a018c3270061)) (q (w 0x21343a9432792c2 0x13a4306452f860e 0x6cc0d7820692c3 0x52c0ff82ae92c7) (w 0x1e824b2c0e1047e 0xc5c21e496780e2 0xab40e688f4887b 0xb6432f49698556))))) (q (q (q (q (w 0x15a40bd816c92d7 0xce42bc857b0aca 0xe9420b803d07de 0x14fc0fb850d0a1e) (w 0xd4c1aa82ff062a 0xf61af854f080e 0x1ccc2ca816b0c05 0xc56243852a82f7)) (q (w 0xce6336835f0cb9 0x19721d2c0b301f9 0x3543b243ef80ca 0x10fc2c04417819e) (w 0x10de21f84368acb 0x2562074c0e91201 0x35c20b4569929e 0x15e62a38840882f))) (q (q (w 0x155a2bdc00d0c55 0x35444945438a86 0x16060c588f08aaf 0x1cc2238c40b08e1) (w 0x1044433440d881a 0x146e2a7851a8823 0x20da315c1891269 0xb642674405880a)) (q (w 0x1cc60b188aa899f 0x2222399c18312a5 0x152c41948378a9e 0x2106201841a9067) (w 0xe62237c49b08dd 0x152c20e4399881e 0x222616d872490cf 0xf2455c54d10b9)))) (q (q (q (w 0x100c20c403d8942 0xb8e171840c8807 0x146a206c2e70821 0x90c0554411880e) (w 0x90e00488f68157 0x20da267c551099d 0x102c2ea4407880e 0x17560b488328a37)) (q (w 0x2222237c50b08dd 0x131418c48338aa2 0x19f633e89288633 0x462224c49d0891) (w 0xd842d840eb81d6 0x7940ec41198d4e 0x125a41bc203064e 0x110c4214497860e))) (q (q (w 0x12e2444c43f061e 0xe62478c4410886 0xc5c3774399862e 0x125c23248f78d4e) (w 0x24060848856892f 0x222a3fdc35f0ff5 0x14f443a4929808e 0x21d603889088a7b)) (q (w 0x752484c0d70289 0x12e23a84730096 0x23e20eac06f0291 0x1a6249ac0e101ca) (w 0x5224a7c5a506c6 0xd0c24c495381ca 0x116c37f449988ea 0x3447c49598dd6))))))))) (q (q (q (q (q (q (q (q (w 0x2c006858c92db 0x52a4b7c6e5000e 0x664139497181c2 0x25d605182aa92e7) (w 0x19224bbc48d0a55 0x207226dc48d09b6 0xeac29e497987f2 0x25ee00281168a7b)) (q (w 0x1c005800d02f1 0x8e42bd497d887e 0x16b41b186a292ff 0x17b41f486c69303) (w 0x15862b0856e9307 0x1f522b7c9470cbd 0x73c4964947817a 0x261e0d187e8930b))) (q (q (w 0xa9a3c8c7910fd1 0x822153c2c50472 0x256c20c498980da 0x263603685709317) (w 0x15c24c7c0410ae1 0x13b430649918ae6 0x13723b9c7731327 0x97612e89370f06)) (q (w 0xaa2153c111054d 0x6c4c744dd847e 0x263e3f787208f07 0x265624c81e908e9) (w 0x24ca4cbc3170bf9 0x8e412e4497892e 0x266e24e86069333 0x8da441c8830979)))) (q (q (q (w 0xe9c20c4237862e 0x267e2a18608933b 0x2686128894512f9 0x163a4d1c2c70555) (w 0x1b74006800b000e 0x269e0e288e2934b 0x26a6006800702e9 0x3400580070c39)) (q (w 0xb5c14e49ab8d36 0x12ac25386e6935b 0x26c608085e0935f 0x26c2289c5130539) (w 0x16c35149b1820e 0x32405d85c09367 0x26de2a5841a936b 0x162431383e70c49))) (q (q (w 0x3400386269373 0x58400749bb8016 0x5742c849bd8b12 0xfc02949bf82c2) (w 0x81201fc133025e 0x14e001801d03b2 0x76608281070ba5 0x26d42dd80bd0cbd)) (q (w 0x19ac1bc865c936b 0x26ee36789ba86f3 0x1bb248dc00d1235 0x21fa4e0c671032e) (w 0x324133487f85ae 0xa6e16b829a9387 0x1c7a4e2c15f05e9 0x8d413449c78462))))) (q (q (q (q (w 0x272e16b80951393 0x1dca4e6c2dd0ee5 0xb5c29f49cf85d2 0xc5c19a86e693a3) (w 0x1a7a4e9c35506a6 0x8b24eac4ad094e 0x153437d49d78362 0x54c30349d98aa2)) (q (w 0xe341e549db8b8e 0x277e03788d293bb 0x278618b84a906a9 0x2360f781e90119) (w 0x24940f7c10b0e91 0x7be0f7814693c7 0x130e08684c30289 0x17fa4f2c1ed1259))) (q (q (w 0x1bc47049e78986 0x27ae087874893d3 0x51a4f6c1090eed 0x71c3c449ef80de) (w 0x27c60e882048f13 0x240a3d0c0690f41 0x42c41349038376 0x27d6039874893e7)) (q (w 0xbd22bcc20b0af1 0xae42a389f785ae 0x27ee1b984ba93f3 0x27f6111821f0c41) (w 0x27fe2a3850f13a1 0x1a52500c4e90f3d 0xfd41b44a03894a 0x281e2148a05884a)))) (q (q (q (w 0x177c504c847109a 0x55c0a786ab0b42 0x54c2e086af02b2 0x283627087669417) (w 0x177a500ca010d6d 0x5940af85c113da 0x1cc03885a10e92 0x11c3a44a0f80de)) (q (w 0x1f9606787e49423 0x143c16b875d0a7d 0x1682509c6770a8e 0x9fc4fc4a1586c2) (w 0x28065008a12942f 0x28c10285731421 0x17044f185de9423 0x51c051816502be))) (q (q (w 0x22d24f1ca0f0292 0xb5c09c829d00aa 0x22d60dd89ac853b 0x1aa2507c4e90d61) (w 0x284e4da84318862 0x286635a849d0f79 0xb443104a1b8446 0x283417a4a1d859e)) (q (w 0xbea510c2d7143f 0x280c3594a2388be 0x280e50086bb0902 0x1234295832507b5) (w 0x1ac42448788944b 0x1ad424d849d0d66 0x1ac23c4c6af144a 0x1acc41b84a3033a)))))) (q (q (q (q (q (w 0x283417c4a278902 0x154c33b82d70416 0x28ae51086769453 0x1354059889504bd) (w 0x14cc16b821f0c42 0x286450d8a1d0416 0x12e422f879e84bf 0x28623cfca19144e)) (q (w 0x188426a85271406 0x97c3cf8a1d0f12 0x97e50086bb0cee 0x88c35a85511441) (w 0x1aaa3c4c2b1143a 0x14a43cfc3fb1452 0x87c111862109aa 0x23f244aca010d76))) (q (q (w 0x1544105852909a2 0x1e2444a86b50f3e 0x280435d867705ae 0x3ec2b980748f13) (w 0x1f1418983c906d6 0x258c0db84d3064e 0x149416f81b5035e 0x1abc25d84b9064a)) (q (w 0x6de4268424835f 0x1d9c2a683050d56 0x6bc24584e10fa2 0x17fc33b82d70d5e) (w 0x6be1588a010d76 0x6bc1ed85230649 0x280435d8a1d0d5e 0xb7e28a86a8835f)))) (q (q (q (w 0x1ad42a882b11455 0x3b20d7c789035e 0x14c07d80fd015e 0x20dc34087a9005e) (w 0x122c24083130c42 0x14a429584d309aa 0x1abc50086bb144a 0x13a44128882860b)) (q (w 0x12042a9883700a6 0xfec3af83250d56 0x289418283e107b6 0xc1650086bb0d5e) (w 0x1d7c28a855113a1 0x6bc18286b50d52 0x6be33b825f0f12 0x1ae412fc54d0fe5))) (q (q (w 0x19dc10582d709c2 0xb7c14e43058cbe 0x2092080c101056e 0xadc510429d803a) (w 0x4042ef43278bbe 0x17fc0d7875f0cee 0x10c433b4101860a 0x40608085ff136a)) (q (w 0x18820d7c02d011d 0xbe2182ca1d10c6 0x11fc35c43c98aa2 0x11fe25186b08863) (w 0x1ada080c1010d6d 0x138435b46819456 0x1a042a686b90f13 0x2a4050812e8f3f))))) (q (q (q (q (w 0x131429442498492 0xac415b85df0492 0x1aec33b81010f3e 0x8c408042499402) (w 0x1aa428a88488203 0xa7a262c5ff05ae 0x30c0638555006e 0x145416b81370272)) (q (w 0x9ec2ae8037820e 0x197c30f86ad0d1a 0x1ad41b881ae8187 0x157410b82190b42) (w 0x1a3409c803700aa 0x41c16b861f0d5a 0x154c06182f90416 0xf6c1fd86a90d56))) (q (q (w 0xad415b82b30bbe 0x197c16b86af098a 0x924509875f0bfe 0x280435d86770202) (w 0x88418240378bfe 0x282c01b40c3843a 0x33c3a540378bfe 0x1092080c145028e)) (q (w 0x92622781af8776 0x154435586b90d6a 0xa7e35785530a9a 0x278c2d080c30d6d) (w 0x1f9449281ee8187 0xc16508814683df 0x278c2d0806f03aa 0xdc14f86810186)))) (q (q (q (w 0x1d22061ca010d76 0x7bc08080710212 0x7be01b8101924a 0x9f414f82d70fbd) (w 0xc140a4429f8b82 0x52408489f4860b 0x27409744c5828a 0x1c43a484c50212)) (q (w 0x7bc14f830500e6 0x30c15880370cbe 0xe3c099409d8cee 0x109c1b4808703df) (w 0x5a43558087884a 0x168435781010b82 0x1684037830513c6 0x30c158809d13c6))) (q (q (w 0x19dc41d809d806e 0x10c435540c38416 0x30e06185530a9a 0x109421383bd06d1) (w 0x1684182c6ab053f 0x1abc06189e302c6 0x30e04e85df006e 0x170413e815b05e1)) (q (w 0x197c16b820b0186 0x19dc04e85df056e 0xb4c0c281a48187 0x14e0f6883700a6) (w 0x1adc33b809d064d 0x147c28084b885e3 0x14943fc8052864f 0x226a029c4e3064e))))))) (q (q (q (q (q (q (w 0x14c29484d70a06 0x154435586b90d6a 0x1aec35785530a9a 0x14e061809d1402) (w 0x58c2d083050b81 0x14c17889e302b6 0x2742ef80370d5e 0x28c3a380ea80a7)) (q (w 0x1d6c0ea836f028e 0x14c50086bb0d5e 0x262a04ec03700de 0x170435581690f76) (w 0x1aec1fd810109ca 0x14c1f080371402 0xb5c3da86aa806f 0x19dc01b85df056e))) (q (q (w 0x27142d040c38ece 0xb5c3b380c3013a 0x19dc01b85df056e 0x216435a403789ca) (w 0x15342a886ab0d72 0x1aec35780370aa6 0x14fa01bc0531402 0x12b434a40538956)) (q (w 0x1aea061c643013b 0xdc06187bb13fe 0x272c14d40eb8cee 0x18c3e34101846a) (w 0x9ec13b81bf037a 0xb5c21781f503f2 0x143c15c81970202 0x218432b84288203)))) (q (q (q (w 0x84435a85a106e6 0x8d6357820b0426 0x1aec0758643085e 0xbc63b38677006e) (w 0x1ea4182c34b0625 0x113c21483278976 0x8442d0837310c2 0xb8435a842f0416)) (q (w 0x70435d86af032e 0xc1422742e18d66 0x16141b984bb10c2 0x84c10886b50b42) (w 0xb84358842f0416 0x197c357876705e2 0xdc35d80eb0c86 0x40434a42e18cee))) (q (q (w 0x40630f86ad0d1a 0x1aea178c2d703e9 0x197c3e582350202 0xcc25f410189ee) (w 0x207c1e2834b069a 0x16841b98429084e 0x82c10982110d6a 0x65c3e540338d5e)) (q (w 0x1acc0e0803305e2 0x30c17084f70202 0xdc321865f01d6 0x12ac50740338cee) (w 0x10a41fc881e8187 0x27429f40eb884e 0x1eec01b864305ae 0x27633b86ab0aa6))))) (q (q (q (q (w 0x272080c1970e3d 0x8ca04ec67705be 0x134c29442358022 0xbc624084ba85c3) (w 0x144c0fd80350469 0xdcc17886b30382 0x83c10686b50b42 0x99c10582130422)) (q (w 0x1ab434682f30e3e 0x12ac2a682d70c3e 0xdcc178420d832e 0x84c10886b50b42) (w 0xc1625581f50416 0x99c01c820f0469 0xb5c23581f503f6 0x14ac23e83050d66))) (q (q (w 0x187c356868d0526 0xac40cb84ab05ae 0xadc2ef83fb056a 0xdcc2134039841a) (w 0x65c01c871e83eb 0x27435c87670f7e 0x197c01b86430066 0x26d42ff40338cee)) (q (w 0xe61c58326806f 0xb7c35b84e10065 0x1ac3a440338cee 0x11e204ec14110b6) (w 0x24fa0f4c1e103d2 0x89c31041fb86d6 0x95c293420d8452 0x3443a4423584b6)))) (q (q (q (w 0xad602a81488527 0xc4a16fc7d30065 0x11419d430588c6 0xd3640f8424864f) (w 0xe921fcc1650b81 0x1140f44285850a 0x10c61b78746808b 0x1b9a235c15f0bbd)) (q (w 0xbd225fc72f0f4e 0x129435144c584fe 0x143436144e58de6 0x15b40e145018a16) (w 0x147e02c840c8a27 0x1fca2aac1c51265 0x7341e6456d8422 0xabc0f182d4879b))) (q (q (w 0xc041cf45858556 0x26c289430185fa 0x85c17c409b82de 0x13a44cd421784f6) (w 0x1584161427b8c16 0xe7e28686c68587 0x1c42289c50b0de5 0x10e43394561862e)) (q (w 0x1a060e789888caf 0xb52388c23104c9 0x126c350472f8472 0xd7c2d5474b894a) (w 0x1c023afc8130b3e 0x12ac34e439f873e 0xe9c364479f895a 0xf941b086968f4f)))))) (q (q (q (q (q (w 0x8123dac419083a 0x17da3ddc1c5043a 0x22b42dd43ef87de 0x3042da47bf8fc6) (w 0x16e21cbc397136a 0x2c4d447c785b6 0x3400581168f97 0x1f7e28886f28fa7)) (q (w 0x204e3ef83cf0afd 0xf6c189848b0a55 0x1fc625587f0904b 0x100a41bc27f04c9) (w 0x1c9241dc5e907ce 0xf441cd472584fe 0x1b4a1e8c419026e 0x1b8448d48498a22))) (q (q (w 0x220e206866c90c7 0x225634b85110d3d 0x1a82456c2cb12ed 0x166a48dc4ad0942) (w 0x84449fc5af04fe 0x12f24c4c2f705ea 0xb6c3ce498b88c6 0x266e28d86088f3b)) (q (w 0x1b12420c3e51081 0x168a37ec6fd07ca 0xdd24d4c5b107ca 0x250c30849c5868a) (w 0x15ec3e582ae9287 0x113618b844c9397 0x25da4fac9610c0d 0x143c365497785a2)))) (q (q (q (w 0x1aa4064866093ff 0x280e16e853e9403 0xf8c20d833d07bd 0xf7e1f385ec867b) (w 0x27aa1f1c7df0d8d 0x13c09847df8222 0x27ae1d3843a8263 0x25ea507c39f0a7d)) (q (w 0x25fc4d1497b8006 0x10ec3394a118016 0x4c616881309427 0x286605982cf025d) (w 0x1c924ffc51513fd 0x226415547258a9a 0x44408786269133 0x287628a86bc9437))) (q (q (w 0x181a510c14f11dd 0x5ac2c941018202 0x146c3354a2582c6 0x289e06885708cd7) (w 0x140436585110ded 0x9fc1d384fe8a03 0x21143784a298aa6 0x225e44b8660908b)) (q (w 0x50606a806b0281 0x28ae16482c51261 0x1882516c3eb0259 0x9fc3524a2f858a) (w 0x42c42d4a318cba 0x28ce0b185dc90b7 0x1f2a51ac5150c01 0x165a51bc1b303c2))))) (q (q (q (q (w 0x1b2251cc3a7062e 0x1b0251dc6f50a22 0x184251ec6e70a22 0x1d5251fc6090a16) (w 0x28d42fc475593fe 0x1a1428787008bf3 0x28d628685a293ff 0x16c2520c50d0d81)) (q (w 0x21e43394a35946a 0x15c0a688ee90f3 0x5360b485ca80af 0x1b1c521c5150d09) (w 0x5640b485b4948b 0x170c28a85bc948f 0x198428a86589493 0xea405e83d09497))) (q (q (w 0xf460068920817b 0x1a92490c3170dd1 0x23aa526c5bf0762 0x1afc1e848eb8a22) (w 0x16bc1d8859087a3 0x106420d8a4d06c2 0x16cc0b38592949b 0x28405a4167937e)) (q (w 0x17441d88702816b 0x10641f28118937f 0x1cec37e4119883a 0xf944df46fd9352) (w 0xea435d49bf949a 0x26fc08c43a98ba2 0x1a5c02d85a28233 0x16fc0ae85dc937f)))) (q (q (q (w 0x172c0ae85ea949f 0x294608682ac82bb 0x1c02025c4810095 0x1ff437745138a26) (w 0x67c3da47fd8d82 0x293408c89a90d96 0x1a2408386ca8233 0x1a8c1b085ac833f)) (q (w 0x26a620886f88f6b 0x1a5a526c9af0a7d 0x1a0a529c6750a2a 0xa2433f45598ab2) (w 0x27fc29f42898d0e 0x295e3868a0e94ab 0x124c24883470119 0x12460728892811b))) (q (q (w 0x10640ae8407149d 0xa2614485bc82bb 0x124e2d7805b0d49 0x1e0a449c9b30b59) (w 0x9841cb413f827e 0x1e0e20789e0872f 0x25d22ccc30f0b31 0xb6c3874975814a)) (q (w 0x85e16c82168e1f 0x1e922b0c4a90ac1 0x62426d47a591e2 0x2596089896489b7) (w 0x15b2409c8131485 0xb943f8456d85b6 0x1136254844c8fe3 0x13f2392c2e50e49)))))))) (q (q (q (q (q (q (q (w 0xb6c17949b38a96 0x102620489d293c3 0x8ca3f9c2d90fe5 0x104c486416f82de) (w 0x8de20782368467 0x14ba09fc0a3027d 0xb9c4e1440f8616 0x14be20588ea8827)) (q (w 0x1fca2b6c54d0ad9 0x23c401c47f38a9a 0x8ce17482328073 0x5d20a8c15111dd) (w 0x164a174c0e501c2 0x1f2a475c5a307ce 0x4542bf490d83ca 0xc1c1a288189387))) (q (q (w 0x14ac29383910802 0x64413949d3831a 0x274e4e98936949f 0x181a52cc05b0f05) (w 0x14542d14997932e 0x256427f4a5b8b3a 0x10a443083ca92b3 0x20ae415837710c3)) (q (w 0x7be1fa81ef0849 0x16b436380570bd9 0x113a02bc9cf0c1a 0x297621289cf877a) (w 0x1b0252fc4f10dd5 0xd8c3c14a61862e 0x1a32532c05b14c7 0x7b424c43018602)))) (q (q (q (w 0x1df60cc877c94cf 0x18de13980d10c6d 0x1bf42d6841f0df1 0x167439d867a883f) (w 0x1ff237ec2d70d06 0xe9c33d4a69893a 0xb5c37e86778cee 0x1ba425486a094d7)) (q (w 0x128c37547098e12 0x128c3774a6d8de6 0x11fc3594a6f8dee 0x125e24b87a488ff) (w 0x29c636884a90d31 0x3f2539c4a90d4d 0x17a2018c4290062 0x1b0a53ac5e70946))) (q (q (w 0x1672361c6c10946 0x22de2de867b116e 0x1a72526ca4d031d 0x29cc3774a77894a) (w 0x19fc28a86c094e7 0x1b5424e86d094f3 0x19de33b868694f7 0x1a0a53ec1c50f95)) (q (w 0x27c245bc687116e 0xd7c3c149f180d2 0x2a06141883294ff 0xa1a541c2830b6d) (w 0x1f1c20a82db0506 0x44c42b428794ae 0x1c3439a8a54950b 0x2476038891c950f))))) (q (q (q (q (w 0x107e20a895b083d 0x51a007c73b001d 0xa1c20f806f1386 0x2594139441f939a) (w 0x1be24b2c23f01c2 0x52c03785ad0e76 0x1dcc20f80e10226 0xa1c20a895b05ba)) (q (w 0x192e0b5864a883f 0x51c08a81690b6d 0x291c5428a470c96 0x12fc0e788fe9387) (w 0x222a47fc7e9141e 0x283c25f81cf132a 0x238a47fc7e911fe 0x73c23a849903da))) (q (q (w 0x107c47f8a0f097e 0xa1e14387e91386 0x176c4f989010afd 0x1a2445b877310ee) (w 0x10544ad82d705ba 0x29a437c441f850e 0x10544ad841f0a7e 0x16f220fc28713fe)) (q (w 0x12742e3449982d2 0x126416b81690a7e 0xa1c4ff841f029a 0xa1e1418806829b) (w 0x1d020a6c4ed0299 0x13cc0a6441f8222 0x160c24e8574829b 0x1e6c08a814490ef)))) (q (q (q (w 0x22dc3bc879c916f 0x15fa3cec79b01ae 0x60406b89650efe 0x22de0a6879d139a) (w 0x23fe06b864b0291 0x105427982db0f55 0x295e45b8a56941f 0x29a41cf88b70a7d)) (q (w 0x29a63bc88fe916f 0x53445b81590c1a 0x1f5245bc6f914ae 0x13b445b83a704c2) (w 0x29aa52bca87116f 0x7542ce816b09e6 0xb5c16e877301ae 0x12743754a6b882a))) (q (q (w 0x295c53589ff0a7e 0x53637c814d116e 0x22de1d384f305bd 0x1f1a0a6c4ed0299) (w 0xb6c326845b10aa 0x2842326ca0f0f3a 0x8223cec2ad0596 0x45403882af04de)) (q (w 0x15d23e3c1cd0efe 0x2a142db8a83100e 0x75400747c78f8e 0x60406b89650efe) (w 0x3e16e87730f8e 0x35c4b2877f0e91 0x10541d3895b0302 0x29a44e1418189e6)))))) (q (q (q (q (q (w 0x1dcc0c0800f0f8f 0xa22007c64d05ba 0xa2616b85bd0506 0xa2406b81d50df9) (w 0xb743b98735082a 0x13cc33b4289801e 0x176a326c2d7082a 0x58c48488ff0212)) (q (w 0x1dcc32682890932 0xb5c007873505ba 0x38448e8582801f 0x1dfc3dc85828513) (w 0xb7432887730512 0xb5c007868305b6 0x1e740e48a10801f 0xf3c0e4825c8513))) (q (q (w 0x8fc11c824102ee 0x97616682ad0556 0x13b441982830b99 0x130a326c00f031e) (w 0x291c2d98651859a 0x534326816302d2 0x74c0e489988c9b 0x84c40782ad0556)) (q (w 0x53400784ed031e 0x19de11f857e8393 0x63c109880f0556 0x8fc0ba46fd89da) (w 0x1bf23cec2ad0556 0xf8a0e4c00f0392 0x124386853f08f6 0x3c27680470fd2)))) (q (q (q (w 0x44c2bf447b8392 0x137448186368dfb 0x45e1098117047e 0x45c08788130eb1) (w 0x63c419853f04ea 0x1bf440784ed0522 0x11ec0c7821309da 0x1934007870d0392)) (q (w 0x37e06f8292822f 0x534484825d0ba5 0x45c0ac81630c9a 0x45408885d28393) (w 0xa4e06b8a2684bb 0x11ee089810d0b11 0x11ec2e9810f0ae1 0x58c0ac81c904ba))) (q (q (w 0x13b437c4117822e 0x291208bc1170393 0x1c3429f825d89da 0x186c28a862489bb) (w 0x18de05780f48b13 0x45e007811709b9 0x16dc2b882930289 0x42c06b85b289bb)) (q (w 0x66422182888c9b 0xf8c0e6898f08ea 0x9043f487090a7e 0x294a144c1cd055e) (w 0x14fc45b841d06be 0x3c0a682890e12 0x3c29f4289822e 0x13b446b83e28dfb))))) (q (q (q (q (w 0x1c2437e80470092 0x9d44b942898512 0xac416582f5001a 0x8fc3ce80df1346) (w 0x37e3a485c10d5e 0x1ee60e7823f055d 0x15fa37ec7090df9 0x13b41f1481389da)) (q (w 0x204c12e87b910ab 0x235e14481170dfa 0x33243bc8770a7d 0x4dc3b680110abe) (w 0x177c2ff833d11de 0x1ac2008c6a90d5a 0x179c1f384f3133a 0x21dc087871d0d82))) (q (q (w 0x33646b800f0512 0x1c7445b834f0d39 0x9ca007c00f019a 0x110c0068199128a) (w 0x238c23a82c70596 0x13b43f483e3039e 0x204c12e80a30152 0x53414488d7001e)) (q (w 0x5642e9400f822e 0x5642fe40cd82c6 0xa260ac8606829b 0x1e7219ec16909b9) (w 0x5642b8434f859a 0x97226ec0cd021e 0x5644c9425d8f8e 0x45c00786fd04ba)))) (q (q (q (w 0x45e016808a801f 0x1bfa007c00f0391 0x3e00781c989da 0x1b2212ec0710e71) (w 0x28522afc6870a2a 0x256c34a80d7013a 0x10544db8419074e 0xf7c363409d8012)) (q (w 0x190204ec4ed013a 0x105416d87ab06f6 0xdd425b437b949a 0xc2c18784410886) (w 0xa9c402821f0016 0xdec0e6807112ce 0x1054007809d13e6 0x74c3fa81188617))) (q (q (w 0x24244f987e90616 0x183400784ed013a 0x1cba04ec4f309da 0x1fd415782ad1222) (w 0x29b429f411983a6 0x13b43f4811905ba 0xc2e02986ea8233 0x63a1bac3a70d6d)) (q (w 0xc2e09a879b0616 0xf9453782cd0799 0x280c23f83a70832 0x14fa185c4ed0616) (w 0x63c3cf81350f36 0x8121bdc1350f36 0x110c005837b0446 0x11d43f78911054e))))))) (q (q (q (q (q (q (w 0x3c08c830b03a6 0x46627687e9013a 0x1a5a153c6c30a7d 0x46436082dd10f6) (w 0x1a4469409d813a 0x276279809c8233 0x1e7416d887d0831 0x10ec380430b941e)) (q (w 0x274185853e86f7 0xd3c1f385e68dfb 0x1ac41d387fd0806 0x63c27986fd0956) (w 0x18e2185c09d0616 0x1dcc20c83e510ae 0xb743b9818105ba 0x106442b89b887cb))) (q (q (w 0xb743b9834f082a 0xf96185809d07ca 0xc2c1f281811399 0x73c0bb82ae87cb) (w 0x11fc29f44038f72 0x106237ec37b074e 0xf9437e834f07be 0x1cbe185809d0806)) (q (w 0x1cbc1d383b101bd 0xc2c20183e50dfa 0x37e27684f3013a 0x52c037826b0b45) (w 0x19140c080e10d2e 0x60616e82db0ee6 0x1b040c080530c89 0x9ae06f809d0c4a)))) (q (q (q (w 0x6041358403054d 0x27606f809d0c4a 0x1d0a06fc8290625 0xf841ac87f909f2) (w 0x1a120c0c41910ce 0xa9e29f826b85ae 0x12a434f42dd813a 0x29dc373430b8946)) (q (w 0xb7616e830b8616 0x1c021f2c4a90d45 0x27416f83a710d6 0x11cc2f9833a8807) (w 0x60420144f98902 0x27416f83a705ba 0x60627684f3001e 0x1a5a16ec9d10cf1))) (q (q (w 0x1b0416e84038952 0x27604e818105bb 0xe9c1a788a10bd9 0xf8c3fa87d503a6) (w 0x9843f48a43073e 0x60604e800f09da 0x2b414180d10b99 0x22741c483951096)) (q (w 0xe9c3f083e10ff2 0x8fc15882c70d52 0x74c312879d09e6 0xe7c1f187f50902) (w 0x2b629c87e9148a 0x3463fa81e30095 0x2740c084ed0159 0x228c3ce409d801e))))) (q (q (q (q (w 0x5de0bb81d6815b 0x60633f84a90ce9 0x1d020ebc25511b5 0x107c04e434f821e) (w 0x15fc08989cc8713 0x107c37e86c6883f 0x2741c484f30a26 0xe2427983748713)) (q (w 0x144c1bd82dc8713 0xb761c488b70712 0x1fa43f5834f0afd 0x27416e84f306ea) (w 0x9ae1358a5485bb 0x9ac21d83e50ddd 0xd3c20186c0869f 0xb7445b82dd04d6))) (q (q (w 0x1b0c4328a7484d7 0x45408889cd0a7e 0x5d216ec09d0afe 0xb721a7c7f50fd6) (w 0x274007834f07c6 0x14fa16ec26b0fd2 0x274a1baca6d139a 0x1fa424087f50546)) (q (w 0xa8c1f183748547 0x105416e8113021e 0xb76135809d001e 0xf9c09b809907b9) (w 0x1a342ef85ff0022 0x464e684f30d52 0x9844af81150222 0xec41d3809d01fe)))) (q (q (q (w 0x26616e83af075a 0x264089810f0021 0xe9c04e80ff04c2 0xb741d783ad0762) (w 0xd3c08782a28023 0xf8c00840998fd2 0x27400784150132 0x2914153401184d6)) (q (w 0x182204cc01114da 0x21c2151c6070946 0x13cc16f84f9074e 0x1fa404e80990fd6) (w 0x13b4008800f04d6 0x5ac0b485908023 0x27606b88270133 0x9ae304852f0bf9))) (q (q (w 0xcf2153c1590c19 0x4d442b8145013a 0x11ea04ec011054e 0x193216ec11502c6) (w 0x1040a4816302d2 0x58c2f6433d8afe 0x274008833d0212 0x33408884dc813b)) (q (w 0x4404e82a6867b 0x2760ac85f88023 0x1812008c4ed0021 0x440e442a782b2) (w 0xd3e13a8a4e8393 0x16fa1bac2b91359 0x6c453e437b82a6 0x1b1a1c4c2070412)))))) (q (q (q (q (q (w 0x12da1d6c6a30816 0xaba1d7c4410886 0xe5c01b43b184e2 0xe5e0af8590806f) (w 0xf760ad81650b25 0xeb21cbc3970b65 0x160a1d6c75d09d6 0x209a201c113022a)) (q (w 0x1fbc0a3440b822a 0xf741cb441f8fd6 0xf761d6853e872f 0x1bdc353852f0d95) (w 0x1d2c24f86f08877 0x55c0a785928883 0x18044cd85fc8947 0x5360a6869889bb))) (q (q (w 0x167a27cc1590da5 0x16a2289c69902d6 0x564300453f82d6 0x191627c86088c4b) (w 0x19362e1815b0bc1 0x1b0e300814f0bc1 0x21fa378c1530b65 0x5a42e446f7875a)) (q (w 0x10661d684188dfb 0x1b4a397c7531179 0xeb449d453f8a7e 0x17140b285a48e73) (w 0x189435e40998132 0x8a411383d08e83 0x18be1a2862e8ebb 0x1db634c852f0da5)))) (q (q (q (w 0x18be1a081e90c5d 0x11063a584410d3d 0x274234fc36f0851 0x27cc2c7474b875a) (w 0x7f60fe860a8f37 0x1bc220dc3ad0835 0x16c3f846f1829e 0x17f40ab859e8f3b)) (q (w 0x1ee62a686a48f57 0x1b4a3e3c54d0d91 0x19c04546fd8dfa 0x178c0a786028ffb) (w 0xeb409b40cd819a 0x20a62408324826f 0x1c1a15bc2b713ed 0x57c2d14707860e))) (q (q (w 0x21960b185e090af 0x1d6a224c4490c0d 0x9fc45543b5876a 0x151c2a6870290d7) (w 0x16d40ad85d290e3 0x53c2f846f18de2 0x21ee16d88ba90ef 0x21f62d381970b35)) (q (w 0x2342427c3cd109d 0x5d444541a38346 0x4e243fc111021e 0x1cdc38a4139875a) (w 0x22763df89e08e2b 0x16da450c10f02f1 0x5d415448a393e6 0xf344278737021e))))) (q (q (q (q (w 0x228608888a0909f 0x245245bc0ff0271 0x7340ba48bb8a8e 0x82c158892c91a3) (w 0xd043c248d785ea 0x55c30348db8696 0x240e2b685a291ff 0x17a2488c0650271)) (q (w 0x19ac330491582c6 0x174c0af85948cd7 0x235e46b82f8923b 0x183a49dca330d31) (w 0x17da4afc6d902b2 0x18b24b2c66302b2 0x14442e1462d875a 0x128c48e49678b92))) (q (q (w 0x247621483730947 0x107209dc3ad0275 0xeb409e441d875a 0xe761d6839c827b) (w 0xd4a1cdc3ad0735 0xeb41aa4353875a 0xd461d6835086ab 0x1c6a1abc3ad06ad)) (q (w 0xeb43f0471b875a 0x1cee1d6873a8fc3 0x1cc20c7c3ad031d 0xeb42374731875a) (w 0x219e1d6886688df 0x221a1bcc3ad06f1 0xeb442f4887875a 0x2f61d680bc90bf)))) (q (q (q (w 0x14a38ec3ad0e39 0xeb40ae4053875a 0xc061d6830082bb 0x3a008c3ad0021) (w 0xeb40e4400f875a 0x207c1a585048393 0xeb63708429084e 0x1b8445e81af0f89)) (q (w 0xe240c741af86da 0x6b43c1805500b6 0x142412b886305a6 0x149429484b1091a) (w 0x1b8427b85350fa2 0x138c37583590d46 0x16b41b6875b09ae 0x1b843e283bb06e6))) (q (q (w 0x1c020d7c3ad035e 0x17da0d7c1af0a8e 0x1f1201bc9b5006e 0x3041ce4257887e) (w 0x12c618b8356875b 0xd4a26bc4e1035d 0x740d245058662 0xc5c1d64973840a)) (q (w 0x266618b839c9327 0xa76101829d0409 0x102619a84090d65 0x17b23e9c7d31395) (w 0x86c3a2499b9412 0x21ee158887a8e8b 0x10a24cec0550e35 0xf6c09949b58072)))))))))) (q (q (q (q (q (w 0x26de10d85ac8267 0xec00a81a703b9 0x4e40fc81f7012a 0xbe417b824f0276) (w 0xee24688e6802b 0x15fa04ac0650029 0x155c0d3c1450212 0xacc17941dd90b6)) (q (w 0x6fc2ad817d04ee 0x7dc0c98195037a 0xf720bec2d903f2 0x7742d641938942) (w 0x17340b185ed02d6 0x6560ac860d02d2 0xff41ed81fb022d 0xace25683dc822f))) (q (q (w 0x33c06a89f30afd 0x17b42d681950ab7 0x58c0b5860d0b9a 0x15fa0cac15902d2) (w 0x3f2473c0d5019e 0x49c04549c387d6 0x272e13683dc824f 0xc607c80d50061)) (q (w 0x1b1a45cc1151171 0x1a7c2d649d1820e 0x1d6c2f683c302be 0x65436b86e107f6) (w 0x27de2a3874a93a7 0x1a1408689091395 0x1834380854713ee 0x17b44e9839f02ae)))) (q (q (q (w 0x1be4351849f02be 0x57c2f688bd081e 0x16b40ca86d70dc2 0x7762ad81dc93ef) (w 0x5241cf80d71395 0x1c044fb854700ce 0x19ba2adc49f13a6 0x5f417981f9069e)) (q (w 0x194c39a86850426 0x24c08980a900aa 0x15fc0a4814503aa 0x1b7c24f855b11ce) (w 0x155c2a386310d26 0x27dc0ee85ed0582 0x24e35189d30e02 0x24c306814f1335))) (q (q (w 0x65436b86e113ee 0x5f624f83dc8127 0x9fc33784f11031 0x1bfc426834b081e) (w 0x1be41b98429078a 0x1b840ca86d70126 0x278432941dd93ee 0x77425d820b044a)) (q (w 0x17b442682c10696 0x1be41b98a090852 0x1c042a389f70126 0x65436b86e113a6) (w 0x77600489288127 0x65436b86e1053d 0xd2407841f98126 0x57c2f681570c1a))))) (q (q (q (q (w 0x1b8442681f90b5a 0x65436b8093084a 0x24c0ca86d7084e 0x153448d83dc81e3) (w 0xf1442686ff06ce 0x1b5c3708427084a 0xb5c5228093032a 0x2494329810d0d0a)) (q (w 0x3c4084810b0afe 0x55c306815f0bda 0x194a049c1f90b5a 0xb5c16d868513d2) (w 0x8445a820081e3 0x28c34280ff0afe 0x1bc0ea89e913de 0x5942d681530c1a))) (q (q (w 0x24c2e6815b0bda 0x1cba0fcc2ed0416 0x1be41b981f50072 0x82c0fc86530426) (w 0x16b40ca86d70dc2 0x17340ad85ed02ca 0x3c41ee41f98126 0x5942d6815b0bda)) (q (w 0x24c2e681530c1a 0x12b435142ed8a8e 0x15440c942ed85da 0x1c041fd81f50df2) (w 0x54c30680f105da 0x5942d681950dae 0x24c2e6815b0bda 0xfec16780868327)))) (q (q (w 0x21c2178700810f 0x9f43eb822110c6 0x15fc33780210ae6 0x27bc05189350d0a) (w 0x63c03781d513d2 0x3c437081f90326 0x5942d6815b0bda 0x24c2e681530c1a)) (w 0x43c1950dae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,74962256289190918019350625),(8,74961887142613322904313953),(10,174242850776866923076974242088860648726542),(24,557138306461838824963996549264),(25,117660227911766),(27,963870386419859479),(28,1085489020795486384),(29,1139543210836074669),(30,170159960956085298622668619511475581870094),(31,66498447197157976588845200),(34,1058443230822129803),(37,76473450479738993033724076),(41,576527829425438767),(43,1089957981712416815),(67,133050168983585),(70,9298240007368015487118),(73,16241598497),(74,174242850776899110727437994935447655284767),(76,123155504037921),(77,19949416080169151672434694),(78,837756400364691489),(83,12550848575),(85,9003105586046356021395),(86,6936818045462168944774),(90,954862089062776981),(91,65289816507438526236926088),(94,316941969865882273801390252057),(97,1094492364644991023),(102,123155906789409),(104,76473450479738993235148974),(108,716157013415608374),(111,626472622171585122908642083016),(116,824246153117778006),(117,1121521666642018461),(128,69519064343934264601337886),(139,5132046385739734056614862401945740),(140,1085463728873414795),(147,66800826086393288456257672),(152,9335043388333347782801),(153,76472970706746196960116876),(155,279240771163602966),(156,279240771163602958),(157,279240771163570190),(158,279240221072211982),(159,85222285762590),(160,716157013416091783),(166,123155906150433),(168,3579078211952684802062),(174,4868164588112562001724374147334206),(179,702645114417979425),(182,10994736881380184383498),(183,2028404386284037923462673126735878),(185,463043982848657011876903919646),(186,94018043199622),(187,626468388938715869480406302854),(188,124804368777350),(189,123155906691105),(190,576527830096666686),(191,92918531571846),(192,126456320352314),(199,11677450286),(202,16241139745),(207,1135009369000501275),(209,1040428282691068039),(210,1035927981128999046),(211,8928940290337905131654),(215,1121529364297293953),(219,1026944424864219289),(220,138553498763357),(225,1378133375302656018),(228,9150620989088540393569),(234,96217938968721),(235,139102986346675),(236,711654509138894875),(238,96768768565387),(244,129206173704365),(247,1013427026764472460),(250,132506252443793),(253,1085492868750647441),(254,8855491084563197567006),(262,8892294512816187121750),(267,576490991624912913),(281,355810211233259542),(282,139104060121269),(283,18278974253087576023992800149351448610),(289,8929066404873044705419),(290,837769598330101906),(291,8929070911221921120426),(292,1121528813669064924),(294,4316799350066922192914),(296,102816753819818),(299,1085492319867273425),(302,7932924206644854997131),(303,544969643463671840),(306,391843957598208031),(309,8633787845820836724762),(310,16241836095),(316,1094504467595583690),(317,1094506661450473502),(320,4464503913093844484121),(322,7969817698090674757768),(323,544997684231807001),(324,1035914782559707169),(326,623994626140594960057253593254),(327,136351858475181),(329,6752197464743073595422),(333,549472143847866394),(334,8597218666330316988586),(335,1026944424863801489),(337,1053968767246000158),(338,711637466842644509),(339,125904685375521),(345,576527827814826031),(346,10671538191),(347,576493191654801437),(353,2515266397298923014271456770277404),(366,6899798441129268748321),(367,14362820694),(368,1139544311153205436),(369,409860003831472142),(372,824252750724522122),(376,1139543212648169648),(381,1139543212648366256),(384,14361845782),(385,23757406307),(386,8892380107599735521449),(389,15705358447),(394,1139539913106628796),(396,136355885252787),(402,132506990485680),(403,13691871375),(406,139102986313901),(409,2028466291749516073564784185065478),(412,1080963972637270070),(414,6899793937529641377825),(417,129207784546474),(422,1121521666642116812),(424,495439944778072134),(425,495439944778072078),(426,495439944778039310),(427,495439394686681102),(429,1103515515208163498),(430,1089975025887764626),(436,1026944424327389329),(442,563017027590373402),(444,70728875557744629156069390),(445,83568118472735),(446,8929066404872709161106),(447,16242262243),(448,119311374639250),(449,1139543212648243401),(452,68915671633582329186009230),(457,121508115734677),(459,85772108693537),(460,463919145969926223),(461,48384350765078),(462,48384350666774),(463,16913416315),(464,819754099772031030),(466,7969822201690302128264),(468,9298122867041077305433),(470,396364600662482969),(471,16175112400),(472,842273747041992855),(474,9335079445721964552407),(479,1121521666105114777),(484,508940846511816736),(486,846779546028187787),(487,1058449279075721355),(488,98967590600794),(493,1139536064882999453),(494,70376932360254),(495,1089956878240948315),(497,16242262139),(498,16241254503),(501,125359158403281),(503,819741997224288271),(504,6457072074813548388382),(508,963853888912629777),(513,8855279415932480438384),(514,436896997308817433),(515,549501283456376894),(516,4746653364354152197080539204247566),(517,102815008694411),(518,391843406298734606),(519,132506252288153),(520,508960090381475872),(521,391843957598109727),(523,716156463526002742),(524,576514084792107040),(525,576514084792041504),(526,576514084523606048),(527,129207784169611),(536,123708548259985),(538,15705358563),(539,1859767),(540,391843406298734618),(541,1135035757280067610),(542,3800466176732373311510),(544,16108044399),(546,1117027414004408500),(548,69519064343966153659957278),(550,3837386685927263756335),(551,1085492869623152852),(558,1090003616613032137),(562,1117020816129196200),(565,963856087935885329),(566,788223404620783751),(567,68727060914238),(568,3948067152569081397327),(573,6899798441129537486876),(575,1053968771004096598),(583,1139531665762648237),(584,100615985438855),(585,1116971880478531599),(586,626471413208890032881357258924),(587,623996742093032377854448730280),(588,837753100084658209),(593,86871888756769),(600,4058747614811778531342),(607,131957100691567),(609,103366643671197),(610,4722911452513444487200),(615,508936997617008665),(619,136905372737665),(621,9335169527061702738093),(622,1053929182813732894),(623,1135043461982617785),(626,16242262127),(634,614092012926716688527107997874),(636,1053965465220816927),(640,16913350779),(642,914291202865094670),(649,123154966626337),(653,576519582283063358),(655,3210089283434741751825),(656,1103503417425625244),(663,481935743771074586),(670,36573806464478319221088278),(671,1053965467771551777),(673,563012083009683516),(682,623994626214584604382704558251),(683,87421443252359),(684,131953878589552),(686,14315123789751604543522),(687,136351925100664),(688,3800470679781707800623),(689,3186987),(690,2040035),(691,3285347),(692,1008923974476701785),(694,544965794635972625),(695,9150548930945954291766),(696,711649014735487006),(697,96768768532615),(698,1035908187906162790),(699,4464548965584940433487),(700,97315168149536),(701,1026919683100868776),(702,10671570959),(703,133050705985670),(704,9335169526511208620205),(705,1080944184179867760),(706,9298001285247925452954),(708,837749804301860987),(709,1139543212648308937),(710,1116972981198831736),(711,1053922586415644778),(715,396364600662482975),(716,8892389116998885998797),(731,684627416971264024),(746,544988885387018265),(747,1139539913106481325),(761,9335169527061703000269),(762,1139547609687875765),(764,102265185591326),(777,797232803033186448),(778,76473450479742294387597524),(780,9335115476167445512380),(781,837749804301860922),(782,80273610948686),(784,963869287847886934),(786,86867928891425),(787,1008886590141939808),(788,118210050646163),(789,9335169527061300076717),(790,576521232624345150),(791,1085496717645291693),(793,1053937981860438171),(795,6789108968389319221384),(796,1134987379708313724),(798,8892393620597372199057),(799,6494033123002691993736),(802,1053965468711075873),(804,1139544862318100653),(805,6457076578413041164321),(806,85772108251169),(807,138549069307934),(808,139100771573917),(810,8302030238648714092574),(811,76169041809058652980764698),(821,8633895952002297872438),(827,8929066405423068823686),(830,837768498281513018),(832,8670811983992216232071),(847,123709555286161),(865,86871888314401),(888,86871888822305),(891,68727060938811),(894,1053965468308422689),(898,626472622208501129055070486728),(899,123160135016604),(900,16108011631),(901,9335137998015148269772),(902,131956831797359),(903,576491541783379985),(904,806192165813674015),(905,9150621011627119288416),(906,73450877460084016599351430),(907,8486322025257252348046),(908,12215238719),(909,17594266599438),(910,576527830096863294),(911,66524144877606),(912,1058448728514674830),(913,33249260347934903160397866),(914,544997681010171936),(915,10671513742),(916,8670739917045080899614),(917,15704998011),(918,12483739711),(919,8892357587952935305373),(920,68725987016733),(921,9150670557278186635437),(923,1094477525801844870),(924,4722803382616336891921),(925,508960090112655377),(926,4464621033075656671270),(927,1094477525197996179),(928,123155906248737),(929,1139543212648366288),(930,4722875422615034650641),(931,123709018415257),(932,963850593868234838),(933,70376932360251),(934,103366643671179),(935,6752269523437428572296),(936,6899902026121131114550),(937,132506252411081),(938,16912957563),(939,16913268865),(940,707150362641645626),(941,1139536065151606984),(942,1085466478122246234),(943,131951059804241),(944,16980418780),(945,7896026205551691227270),(946,819735405792378934),(947,1117010367546572857),(948,9150593984536427307062),(949,1117015865104793657),(950,8634085085595334041626),(951,16980418748),(952,131951999442974),(953,10603716638),(954,96217939001483),(955,87421510426771),(956,102815008759955),(957,842260551895662682),(958,8670811988390934077609),(959,842269348257251467),(960,8892141388778314014750),(961,463918595744325646),(962,1062978718233223343),(963,7969898747490334834833),(964,16711860310),(965,136353804197974),(966,16644833409),(967,1080992564033478686),(968,8929246549407895470222),(969,126454441304094),(970,128653464559646),(971,133053390487613),(972,1135035759427665981),(973,70728027219216661935603818),(974,3800385093794521276433),(975,15435948079),(976,842269899086766219),(977,4058499894839288782862),(978,9150670557827942449320),(979,1116946039942357079),(980,132505715417264),(981,86871082909729),(982,1053965469784858720),(983,1139543212648267957),(984,129206173802669),(985,562984042040131613),(986,133050571432017),(987,1035927975893524519),(988,16644055118),(989,842269349196734606),(990,835670),(991,136351656902713),(992,102816753819802),(993,1094478076094660755),(994,1085492869623087313),(995,16644055130),(996,57128534085760717537067144),(997,1026919682631098536),(998,1117021357562339383),(999,136355750281302),(1000,983126),(1001,68915671611059932532818076),(1002,704566),(1004,614082943732089349876553842720),(1005,797207506949996576),(1006,851250702478409760),(1007,7896048723000072126550),(1008,53332488683552),(1009,136349642858551),(1010,716158662683549838),(1011,33249260347934903093248014),(1012,16242229475),(1013,129207784136843),(1014,8744333220418295660604),(1015,129207784038539),(1016,463901001410535438),(1017,66524144861216),(1018,1139543212648317098),(1019,1058448728581857422),(1020,1139544862318485724),(1021,4722875442959758254112),(1022,7674561686727914774664),(1023,139104060407989),(1024,129207784259722),(1025,842269349196808334),(1026,96218677321870),(1027,4464621029226963206169),(1028,4058765631409378418702),(1029,1085497268072218825),(1030,806178421918326822),(1031,851250702478344224),(1032,963870387493060671),(1033,100615112966278),(1034,131951059410991),(1035,1026942225639637192),(1036,74962293209726508034818248),(1037,1103507267595632840),(1038,1026944424662982860),(1039,1121521666642092236),(1040,1026944424528707788),(1041,1049399193229639718),(1042,76473450448206100000374941),(1043,87421510361227),(1044,1139543212648112304),(1045,74962256266689966742110352),(1046,1094477526070542490),(1047,15101296841),(1048,139104060383445),(1049,62126165450784),(1050,8486466091509342396455),(1051,544983387359035423),(1052,16711401502),(1053,579403091215366856953171738656),(1054,67623992098848),(1055,3357699264821437128733),(1056,4722929486155488034848),(1057,129758144512204),(1058,131957099815024),(1059,123708816728209),(1060,1053965466362183771),(1061,544969643799281696),(1062,1026944424662892697),(1063,8965964399368870273158),(1064,134702725243050),(1065,846779546229530781),(1066,15704973435),(1067,79170877267997),(1068,9335174030110702182621),(1069,716158662482206859),(1070,72846488431803294082859040),(1071,2914864804417272725521),(1072,9150598488137800417432),(1073,133052987965608),(1074,85768417263649),(1075,544988887132012576),(1076,1139544312227045589),(1077,72846488431799445792153632),(1078,1049399193229869126),(1079,1139547611231781052),(1080,16913465473),(1081,1139544312226742453),(1082,96217939026059),(1083,1134992876326101023),(1084,138550679920694),(1085,851250705900888096),(1086,8486322008206566809616),(1087,6899875013319594303622),(1088,1139544860908806301),(1089,72542264296171569928200206),(1090,1058449279075696779),(1091,576529479162880062),(1092,1925349),(1093,792729753094414482),(1094,1139543212648317132),(1095,57128644878783260614418486),(1096,1139536065151566024),(1097,133050571022351),(1098,15704481870),(1099,128655075270710),(1100,56826413405859704702500895),(1101,8892357587952868196564),(1102,74960116115567355239989295),(1103,1062978719844114637),(1104,1022419930287661190),(1105,48060594291948071934803992),(1106,6715331001493094449206),(1107,6309281903255759478798),(1108,56221765929555001138872352),(1109,72846488431799445792161824),(1110,1139543211641364653),(1111,1058448728716075162),(1112,94018647244934),(1113,1094503917571096746),(1115,698092029250625550),(1116,1058448728715944075),(1117,16913399937),(1118,1026944424931295389),(1119,851283146058317978),(1120,102816485294234),(1121,1040428282691272873),(1122,55011991501149145550733358),(1123,15503638582),(1124,12214648886),(1125,100063007858742),(1126,12214722614),(1127,126456051916854),(1128,842269349062525062),(1129,1085463728873414798),(1130,1058449279075868826),(1131,56523739193092021818949664),(1132,8486322025257252274310),(1133,1058467422225785007),(1134,1139544860908757149),(1135,1085463728604979342),(1136,102815008792718),(1137,103366643761299),(1138,16711598134),(1139,1089958531266961546),(1140,66498447057536491931697290),(1141,702640713217318928),(1142,1139544862318485692),(1143,3357586662186302021646),(1144,16175112368),(1145,1135011021960126620),(1146,98416425255046),(1147,1135033558256771143),(1148,788210208669253766),(1149,118208171458695),(1150,614082943732089349876553744416),(1151,1035914782559182865),(1152,100615985537171),(1153,5313207278264977317920),(1154,8486511180284925698087),(1155,716156463526002778),(1156,100615985512601),(1157,711647911263723535),(1158,1067478468093370536),(1159,102815008792726),(1160,2914864812663677116442),(1161,67707520536664406315245599),(1162,1053928081825996833),(1163,1139513522210095274),(1164,12282347566),(1165,16107036719),(1166,8892344072202022518817),(1167,6789099961190064480392),(1168,8855473044873370263623),(1169,96217938968711),(1170,96217938993287),(1171,806231754809622662),(1173,846779545692659851),(1174,846779546095444138),(1175,846779546095444141),(1176,810742502202261534),(1177,9298244509318241452204),(1179,9335169527061367193780),(1180,851276548451590279),(1181,123155771932705),(1182,86869673861150),(1183,1116992772810154000),(1184,100065759191064),(1185,1134993974026280990),(1186,101716571013289),(1187,29688894529559),(1188,76473487157030168680571050),(1189,1139539913509036205),(1190,788217356300238983),(1191,1008885488952279121),(1192,8264857502583775559738),(1193,100615985414279),(1194,1058470169796796554),(1195,1117015863091470423),(1196,614091407983714102601770008632),(1197,1117015867252736089),(1198,9298212923638247186507),(1199,1117015863494377505),(1200,15503441950),(1201,128104850071694),(1202,1008906382692761633),(1203,128653062004760),(1204,6936818041062713122950),(1205,117659958689855),(1206,564555066033151200969620537478),(1207,1116991675178483832),(1208,824246153319178382),(1209,69519950035413760916914343),(1210,103366643605651),(1211,1139543211641249949),(1212,8412728729038313152669),(1213,86871888846983),(1214,124806650757288),(1215,8412557571359201657000),(1216,133050571563089),(1217,133051376967773),(1218,1058449279075877039),(1219,1089995916138832007),(1220,614073270923579870046956412960),(1221,1085481872895901865),(1222,52896334436872588398510110),(1223,8670987630975357599883),(1224,53199193135121246081597470),(1225,3800425643785434095641),(1226,9298240006267967250602),(1227,1035914781552861214),(1228,463919145969901590),(1230,78617229123606),(1231,70727990181595180941410334),(1232,8375664084311025746090),(1233,1139513522210095258),(1234,1053941280395296874),(1235,846779546028318867),(1236,8929305048918480511008),(1237,98967590600782),(1238,549472143847800858),(1239,128658296397871),(1240,85765866643483),(1241,544999333096521784),(1242,1085491220087177392),(1243,133050571563057),(1244,8264843986837359870045),(1245,1008905284121591904),(1246,47153494062834282639663137),(1247,79170877382671),(1248,9150620988537844391975),(1249,68916926120267930039124104),(1250,1008927826593251472),(1251,98414411309094),(1252,2287662007757119340563),(1254,1294399),(1255,8892357587952868204697),(1256,133044866637851),(1258,15704383535),(1259,1080965627274182828),(1260,16644964481),(1261,1035914785915191329),(1262,9150688561780017922200),(1263,1085463728873529489),(1265,7895994680899423969297),(1266,8744598960837414461610),(1267,7896053243092507738142),(1268,842269348257308817),(1269,4612231007314721300512),(1270,87421711753363),(1271,96217939001489),(1272,1058442681200550027),(1273,87421711687819),(1274,10604036126),(1276,68723436617760),(1277,1085497267669303441),(1278,8892294512816187367510),(1280,963870381855465495),(1282,8412728726288996737169),(1283,1026944424595398801),(1284,1026944420635943057),(1285,117653515804703),(1286,1094492369409720377),(1289,76169041687463665823301664),(1291,563016477834666016),(1292,9335043392731394293913),(1293,8264983604474263158880),(1294,123153557487675),(1295,601703543339235547127562600480),(1296,409861653031788558),(1297,9335137998015349260457),(1298,85771571437601),(1300,544992736026746935),(1301,6973711525362110013470),(1302,68916778546300497022845068),(1303,64684505060910222651138134),(1304,136351656296505),(1306,138548129783824),(1307,1049464069583937707),(1308,36573806509518714615291935),(1309,136355146326136),(1310,128658296496230),(1311,1135035759562022942),(1312,126452226809958),(1314,16241868923),(1315,86871619936289),(1316,102264782938136),(1317,102266796204086),(1320,846779545692659869),(1321,12483256398),(1324,3800421136337515962385),(1325,102264246067216),(1326,1085492869623152793),(1327,16241844326),(1328,1035877398157582407),(1329,4169428079254035374094),(1330,4169428079254035619857),(1331,76171182140359338062487722),(1336,126458870489184),(1337,138553901154415),(1340,126456320450662),(1341,1080990369439408224),(1343,4169428084752130891790),(1344,544997680473178137),(1346,102816619421843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568059,get4 s2568059 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568059 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c043804d0ff9 0xfec45e84210656 0x16b40ad85ed140e 0x17340a9860d02ca) (w 0x1b840ca86d70126 0x134085812c81e3 0x14a41668a448327 0x64c043839f03f3)) (q (w 0x109c1b4838f071a 0x16b42f68a0701e2 0x54c0b2815b0c1a 0x65436b80930b9a) (w 0xe340fc40878dc2 0xb341cf4093873e 0x1112078ca450986 0x14a415582550a06))) (q (q (w 0x7e629c89108327 0xaa427183190a51 0x63c4aa81cf0fd2 0x14e404386a303f2) (w 0xb341f1819301fe 0x24c078860d073e 0xb344424093948a 0xf8c5228111073e)) (q (w 0x1fec35140938126 0x3c637f854d010e 0x3c41d387250fa9 0x3c632986ff010e) (w 0xf743f0809307bd 0xb6c25085510746 0x24e0ca86c70716 0x1734158828305e5)))) (q (q (q (w 0xeec1de85290dfe 0x154410980930dae 0x24e1c6838b05b6 0x1534088c3e307b9) (w 0x129c16d83bb0dfe 0x24c37c87f90de6 0xf8a0c9c38b071a 0xe2c04986f90ff2)) (q (w 0x129c16d83dd071a 0x24c37c87f90de6 0x1b5c2a9838d0716 0x288c3f440938326) (w 0xb1c165884310c6 0xbc4414836b0c32 0x84c2d686f90902 0xe7c370820b0422))) (q (q (w 0x1bfa0c9ca4507c6 0x13bc35b419589c6 0x18aa176c3a703f3 0x29140e584750aca) (w 0xc661f1839f0912 0x1b84431897f122d 0x1b7c0c98014869f 0x14e429886310d26)) (q (w 0x9c445c40158a6e 0x9c621b89550efe 0xd521b5c05506ad 0x114104438b86c6) (w 0x734137897f0406 0x8064798200808b 0x2a1efc1cf11b1 0x10be0e688051006))))) (q (q (q (q (w 0x219a222c36306a5 0x117c06f44a186b2 0xc1c18683670b32 0xc1618286148a07) (w 0x7ae0f381eb0121 0x1d5c45d84d710e1 0xd061a0833a8a8f 0x1e005800712d9)) (q (w 0x1be2005c54d0dfd 0x25cc101455b8aa2 0x18ae2a986d68b33 0x25ba318c54d0de9) (w 0x13a400546938a9a 0x1cd63ff86928dbf 0x1e34315c4e10c55 0x81402a83528eaf))) (q (q (w 0x1d5c40f86308faf 0x1d5c40f87b88c63 0x2e0d7800a8ff7 0x1d5c2a6881f0dd9) (w 0x151c418844e835f 0x1ff647887570842 0x1d5c21087350a8d 0x1cd43b0881e8e6b)) (q (w 0x151c3fe821f0446 0x1cd63ab83670842 0xd9c39a8443103d 0x2447447fd8eae) (w 0x2a612280a905a6 0x1f5a122c7fd0dbd 0x75c27680a90542 0xd6429984cb0a52)))) (q (q (q (w 0xe3425a848d06e6 0xe143e38335071e 0x1fec3fe8421089e 0x1d5c1b384430c62) (w 0x1cd42408245086a 0x2a63ab800b0a8e 0x14cc2a6849306a5 0x1c2c31887c7066a)) (q (w 0x151c18883bb0ff6 0x63c1b9836706b2 0x2a63ab85350152 0x151a122c7c50ead) (w 0x2a412242d38ec2 0x2a63ab842105a6 0x916265843709e9 0x15342e780c10ce1))) (q (q (w 0x6bc18b82d3873a 0xef41d184e909da 0x1e2c188830d0ff6 0x2c3ab83bb0766) (w 0x62c34943118eae 0x17ca0c6c18d030e 0x1534338438587ee 0x2e0058756871b)) (q (w 0xc442a3844701bd 0x1d5c05484d7031a 0x153437643118652 0x117c01d86928767) (w 0x135c05483110766 0x151c29587ff0eae 0x6ba01dc0a9096e 0x1ee41d1899309d2)))))) (q (q (q (q (q (w 0x63440e878b071a 0x173c3ab800b09ae 0x1d5c26b818d109a 0x151c01d848b09da) (w 0x2a01dc54d0016 0x13b416940a989d2 0x2a41d983170f16 0x1d6c1da83c30f16)) (q (w 0x135c3dc818d0076 0x1d5c1d185470016 0x2764270855a8017 0x1092005c00b0077) (w 0x1a7c44840a987f6 0xb4e3a98890835f 0x2c2a3878d031a 0x135c315400b8076))) (q (q (w 0xab2005c00b0076 0x2c1ee403b916e 0xc4600582f4831b 0x18621c6c00b0835) (w 0x1c640c743b38902 0x11cc19f8842876b 0x108610f892e8777 0xf7221ac4e10d45)) (q (w 0x2904377449385b6 0x132e0e788d6896b 0x123a26bc0490681 0x53c2ee448f8596) (w 0x1026204835289eb 0x14ce340823d130d 0x4e229ac8090d65 0x14140f4454782ae)))) (q (q (q (w 0x73c4458805045e 0x1d2403986b5093e 0x14d416f8113022a 0x1ad41b1807b093e) (w 0x17fc4e6854680f7 0x63c46a80ff00f6 0x15742b1816d03ee 0xac412781df0352)) (q (w 0xbdc17c807d00fe 0xa44005861f0d5a 0xb7c1b1849f095e 0x1ee19a86b3066e) (w 0x1fc41ae88b30d61 0x3543a488b903a6 0x130c484814501b2 0x278c08687790c86))) (q (q (w 0x5942ff85df0b82 0x1acc03d815702be 0x1ee16f8331066a 0x283203ec49f0889) (w 0x58c20d40d989da 0x6a650589e682db 0x77e0368027011d 0x1aac1b989b503e9)) (q (w 0x1d22127c16903ef 0xcd62ab89f30ef2 0xcd419bca0b0bfd 0x93e12785c105be) (w 0x93c2ef816303ed 0x155c205874883ef 0xb7c0a785ff0ef2 0x83416281a8849f))))) (q (q (q (q (w 0x17fa0d4c2df03ee 0x5a40ac85c1066a 0x93c2e041f78d56 0x6a42ef820d82b6) (w 0x93e44386a88353 0x25d432182b11139 0x3a440f82130e92 0x211c503864300d6)) (q (w 0x28244708827121e 0x6a435a86af13d2 0x8342ef82df0016 0x43419b40e9866e) (w 0x8342ef82df01d2 0xb7c10685df03ee 0x16840b586aa81d3 0x43416f41a981d2))) (q (q (w 0x17fa0fbc0d5028a 0x3a42d081f702ae 0xfe407485a108d6 0x29720fbc0e90b42) (w 0x1f2106c40f117a 0x83435a86a900f6 0x190c4b586950422 0x23844f1890900aa)) (q (w 0x17042ef85ff0fbe 0xb7c0b2815f02ae 0x3a42d081a903ee 0x36c3a7407b8d5e) (w 0x96c14540298052 0x6c07b407d8a0e 0x6a61648a2e81d3 0x12f20fbc0811459)))) (q (q (q (w 0x2bc096425b88be 0xa2e011832e825b 0xcd60c281890459 0xc7219bc3650835) (w 0x153c19b401f803e 0xcde31686a8863b 0xf721aec2b11079 0x1d9c419436392d6)) (q (w 0x190c03d86b709c2 0xa7c218875a86cb 0x85412684fa87f3 0x1ae422d82f90432) (w 0x1adc03d809709c2 0xa4413182670d62 0x197c35b84e901b2 0x8564b5800b0066))) (q (q (w 0x25ac005849b066d 0x15944c789548433 0x8540c8803306ca 0x132a10ac2190d66) (w 0x86435982150ece 0xcc1b2800b12d6 0x2144293421580f6 0x73c3fa4219858e)) (q (w 0x115c190801e849b 0x117c0ce825b040e 0x12e44f28932803f 0x73c23f83628643) (w 0xcde35d85410066 0x20a21b1c00b05ed 0x217430c81fb0456 0x1ec31084d90ece))))))) (q (q (q (q (q (q (w 0xe4400588110d5e 0x1ad424085270a56 0x138c49b4365842a 0xdfc3f481850902) (w 0x1884163836486ff 0x9fc42543658066 0x11162b685a08817 0x115e34a851b0d51)) (q (w 0x2c29384810d66 0x1acc005845688d7 0x13544fe892d039e 0x25ac01986b708d6) (w 0x287a22bc2150d6a 0x25ac00586b700f6 0x1f7222bc4570562 0x7ec222446b80f6))) (q (q (w 0x1116357807b10ba 0x168410581fb0979 0x118c23fc56d05f2 0x1d9c222848b0626) (w 0x1ec26884d30d72 0x85435a86af0cbe 0x190c4b5800b0d6e 0x1ec23f448b88ae)) (q (w 0x1abc18984630d5e 0x190c29385290696 0x98c12d883488c7 0x106c3f983590416) (w 0xe1c35582450462 0x1ec27b846307e6 0x149c240852907c2 0x11ac3e8827f0c86)))) (q (q (q (w 0x1ad435b800b12d6 0x122c506865f042a 0xe1e22b86b70c42 0x268c231c6330551) (w 0x61411e82c706ca 0x115c01986b7070e 0xe1e23182aa86cb 0x190c35c87670889)) (q (w 0x1924210886f09a6 0x197c1b282cb091a 0xcc35b82150d6a 0x1f621b2c96b0016) (w 0x1ad4005807b08c2 0x159c2b54445842a 0x112c04b81c30606 0x25e0cb826304ce))) (q (q (w 0x177c35d807b0f65 0x1adc22280d90352 0x29c158803306ca 0x1ec3ec40d98066) (w 0x13a424b41a98016 0x30c12741c3839e 0xd9435d800b0d6e 0x70c49640c392d6)) (q (w 0x1adc061818f0842 0xcc10a86b506ca 0x24b20e1c96b01b2 0x3640198365066e) (w 0x85435a845f0d72 0x2c029424f8386 0x1ac4127864312d6 0x70c10a86b508be))))) (q (q (q (q (w 0x6a415f809680a7 0x142c35989850c86 0x1ac43b380530a6e 0xa4432f81c308be) (w 0x85435a83650d76 0x25ac06c84590066 0x12ac39140538f12 0x82c3c488fc812f)) (q (w 0x2c03d896b00a6 0x13843f986b880a7 0x82c35b865f00f6 0x6a613e826281b3) (w 0xb520e1c5550641 0x1cdc3a482af021e 0x27c42cc819b030a 0x12e4242898509d2))) (q (q (w 0x14c0e181cf0406 0x1ad406c86b706ca 0xcc0618643042a 0x222c0898074849f) (w 0x1fba131c20503ba 0x98c45787370992 0x80c102801d049e 0xd9402981c3039e)) (q (w 0x36410a86b50d6e 0xce01980c30c86 0x14e16b80a70cb1 0x1c5a061c7bf05e9) (w 0x3660e6824309d2 0x2394019856f0739 0xcc4638669062e 0x11c4638716842b)))) (q (q (q (w 0x1c9c3b281470292 0x22a4390866a808f 0x14c32e800b02b6 0x15cc10580d50b76) (w 0x11e2ec80470042 0x522127c3e90a5d 0x14c1ee4047808e 0x44c525865d1196)) (q (w 0x11c03980710eca 0x266446442638016 0x15bc0a280b90cba 0x5140718033082e) (w 0x1cc038876504c6 0xd641aa42bf808e 0xc5c1ce83a30852 0xafc27186690952))) (q (q (w 0x51405c80e30066 0x1c43b280550cba 0x11e131804700e6 0x2e420b80e30429) (w 0x1dd40a280730eca 0x852071c65d028e 0x24940a480b901ce 0x197407188a500e6)) (q (w 0x22940a24047808e 0x39e20b814481c7 0xe7210ac07311f5 0x11c27584e10ed2) (w 0x19bc2748669062e 0x208a131c7d50cba 0x89410384bd0322 0xd841af859b0cda)))))) (q (q (q (q (q (w 0x198c0f98359118a 0x19a418b84a9008e 0x1f5432e866f09d2 0x98c05c81d4857f) (w 0x176403988a48643 0x10740b081450292 0x2e415f83210b36 0x13ac270876904c6)) (q (w 0x11c331800b0cde 0xb40428132808f 0x4ce2408784810b 0xf720b0c27f0d0d) (w 0x98e4e6800b0f1e 0x1a0a15fc14f0bdd 0x1bfa190c6c5020e 0x1e9219bc66f0e4a))) (q (q (w 0x230a1b2c183091a 0xeac1d6441d8446 0x11161d38418875b 0xbb604382ed0831) (w 0x25a225c87b0a55 0x65214ac2f7052a 0x3240fc419584fe 0x115e0ca82f483f3)) (q (w 0x1d6a0cac19505f1 0xb9c3b9445f8b16 0x11863cb82f685cf 0xf8a1a9c89306a5) (w 0x118e52282cd079e 0x11ae17881b30e85 0x5635180650029 0xfcc30a845d0fe9)))) (q (q (q (w 0xc5222ec6e10eb6 0x24c17b83130562 0xe7c29c85310326 0x1d6c21186e107c6) (w 0x24e043839f0dc2 0xf0437f80871501 0xe0c37c83c30b9a 0x194a18ac39f07c6)) (q (w 0x173414183150996 0x14c41e083c30dfe 0x21c52283e30a72 0x19bc13e84ca862b) (w 0x291404385390a62 0x256437c43c187c6 0x1bfc12683ab0506 0x13c427384370faa))) (q (q (w 0x291429883c104c2 0xd4a126c39f07c6 0x90a1a9c9810a6e 0xd4c3298475086e) (w 0x11e4198833b0092 0x12635183e3148a 0x8bc0c2802f016d 0xc241f18a45130a)) (q (w 0xbe18386e1109a 0x1d3401288e701f5 0x63c449805700fe 0x148c17c8275005e) (w 0x14e429880490912 0x213404383e3148a 0xfec2d683070dc2 0xe7c21886f91302))))) (q (q (q (q (w 0xbe1fd8426804b 0x1bfa024c3150125 0x133c141866f09ce 0x10a202bc0871066) (w 0x229c01240498092 0xda444980570b9a 0x14dc29c83f30eb6 0x1be40c9839f0dc2)) (q (w 0x121c0db407f8092 0x1b841f185310896 0x24e37c8087073e 0x14dc29c85310129) (w 0x24c02b85cc812b 0xeca02bc07f0df2 0x14e4298836d101e 0xe7c1f181930dc2))) (q (q (w 0x12604380570092 0x15e39084550fd1 0x5fc0898927115d 0x251a03fc07100e6) (w 0x1fc306813b0176 0xf8c522853900aa 0x6ac390407f810e 0x1fc049c1cf040a)) (q (w 0x1c1203fca4507c6 0x2de37083bd078a 0x6de16381d70551 0x2dc2e6807f10c6) (w 0x73c2eb882f084a 0xe7c1f180490ca6 0xc543ad407f948a 0x2de370839f00fe)))) (q (q (q (w 0x17341b789b70049 0x1be405b824d0852 0x73c03f875b08ba 0xf8c52280490ca6) (w 0x2002012c39f0dc2 0x118c12384f10fd2 0x14e40a885ed059a 0x9436b86c7073e)) (q (w 0x12652283e3039e 0x14e402482c70075 0x29141f181cf073e 0xee01286d702b2) (w 0xaa437f89c70cdd 0x62416385f5069e 0x6440e78093073e 0xf8c01d80550e42))) (q (q (w 0x1e444a44049948a 0x24c02480071296 0x1b841cf803b00aa 0xee52283e3039e) (w 0x1fa415887db1185 0x5fc4aa816b11c6 0x1bc03880730b5a 0x1b5c29c85310126)) (q (w 0x29141f181cf004a 0x29142eb88628093 0x1240db83e3073e 0x29140e7803b0c1a) (w 0x1be201dc3e3073e 0x29143d785f501e2 0x9436b83e3073e 0x3c436b40498076)))))))) (q (q (q (q (q (q (q (w 0x19ba03fc03b004a 0x138c37584e7012e 0x14e401d818f0326 0x5b203fc1bb00fe) (w 0xb342f680b787ce 0x1204235852b06b2 0x72c3e5807f0df2 0xf8c1cf8a450a62)) (q (w 0x9436b86c70dc2 0xd6405b407f8092 0x218c166846b0bda 0x14c424085d70a56) (w 0x1b1c1f1839f148a 0x1a8a05bc0250dae 0x9436b80f186be 0x12602480b70df2))) (q (q (w 0x106a05bc2cd14a1 0x17b41f381630092 0x14c4306807f016e 0x1b5c363839f148a) (w 0x540c74049804a 0x56429c803b002b 0xee01286d70092 0xd6417880f10df1)) (q (w 0x9436b83e3073e 0x14c420d820b0093 0xec1f080250dae 0x1b5c298841a80ff) (w 0x2de01d83e1004a 0x120437c84110d45 0x9436b83e3073e 0x520a8c03b07c2)))) (q (q (q (w 0xdfc4d440158a72 0x1b5c351834108e6 0xf8c0e983e1004a 0xec1cf8151148a) (w 0x14e4298880e82a3 0x2914273824682db 0x14c4024841a82ff 0xec1f080250dae)) (q (w 0x64e41483b28093 0x155c2e641b785e2 0x2174089828302ea 0x13640fd82ab0dfe) (w 0x8ac3e5839104aa 0x14e429881510a4e 0x1204024803b0dc2 0x29141f181d3073e))) (q (q (w 0x1fc0b680150c1a 0x138c17686fe802b 0x14c400a87f50fd2 0xec1f080250dae) (w 0x10d200ac39f07c6 0x89c26d85ad0e72 0x291429880150596 0xf8401286d7073e)) (q (w 0x5fa00ac0490076 0xc641168151066a 0x14220b6c049002a 0xb3429087e10746) (w 0x1b5c1cf8a4502da 0x275c01d83e1004a 0x5418c822d0366 0xa4007416d8092))))) (q (q (q (q (w 0x1734156839309e2 0xcdc158828302a2 0x5b437f82f705f2 0x1be419a8319045a) (w 0x14e4298818f002a 0xec01286d7148a 0x218a007c04900fe 0x1204111821f0432)) (q (w 0x29141f181cf073e 0x1be407880b6802b 0x9436b800f002a 0x205a007c0870092) (w 0x5607a80f90656 0x24aa012c2cd10a5 0xfec35e402983a6 0xe201dc6c30c4a))) (q (q (w 0x55c3a2403987d6 0x87c2bd40498aa2 0x17140a9860280ff 0x211c1a640b7948e) (w 0xfdc24740f1917a 0x5b6005849282a3 0x1b3a0bfc9430c05 0x253c36a41b3854e)) (q (w 0xb042c941cb8ebe 0x4d4173813c83a7 0x8b616d864083af 0x8b416c80470ee5) (w 0x4540e683b0845f 0x91e0a487728487 0x8bc16b8a850ce9 0x91c039861d0ee6)))) (q (q (q (w 0x1dcc3bf822d0ee6 0x91e16b8675045a 0x39407082430c39 0x8b41178675048e) (w 0x2732116c2d70ee6 0x17f2116c22d026a 0xb2c431422f86f6 0x14e429884c48487)) (q (w 0x9361d389b2848f 0x95643285111229 0x1912153c8490d79 0x95401286250a22) (w 0x16a212ac72b082a 0x55c176c5c907f2 0x1cac012860902a6 0x57c17642f78dba))) (q (q (w 0x1b7417b85e902b6 0x168a176c255054e 0x56c0af896707f2 0x77a17bc6bf0bc2) (w 0x168c1b483870442 0x1d640f2890d12ce 0x54c0ab84d509a6 0x180429482ab0552)) (q (w 0xb3401283fb0a56 0xbb428886bf05ee 0xa441f18255054e 0xa4a12ac5010e56) (w 0x45423d40db81b6 0x25e17280968527 0x1cf2176c49f0715 0x152c00842f7893a)))))) (q (q (q (q (q (w 0xe647880388023 0x1862183c3af1031 0x14f411643098ede 0xc6625587e6862b) (w 0x140a0c3c1870609 0x55405e4305861e 0x5562a484fe817b 0x10ba195c77309b9)) (q (w 0xb6c4c44331822a 0x7e111801e866b 0x8da14ac2db0529 0x15341ee42378952) (w 0x4627b8010866f 0xc6219dc5490e39 0x1c419842e585ca 0xa5629882948633))) (q (q (w 0x2532198c4390065 0x13841f1434d81aa 0x1bd42858702869f 0xf8c27486e686a7) (w 0x144427486c086db 0xe7444a831706da 0xf8c2708a3b0756 0xdb642a88970182)) (q (w 0x259a1bdc5110b1d 0xdec3bd436d86da 0x144441d437f8226 0xdfa1c5c2550a62) (w 0x7341b68145124a 0x241c06a837a873b 0xdb40e6839d019e 0x269428883d086f7)))) (q (q (q (w 0xb2c1638073100a 0xabc154811506fe 0xcd21bdc37b0a02 0xe2c481439d89c2) (w 0x14040128255074e 0x14e40c78855112e 0xaac08a837f0aae 0xe2e51d836d06f6)) (q (w 0x14ac42683930061 0xa3c1c582a702a2 0x155c1c3818310aa 0xdec155811506fe) (w 0x14041f1886f06da 0x14041c3876f03ca 0xac4123403186f6 0xf8c2708a3b0062))) (q (q (w 0xc642a889704aa 0xe1a0a8c5110dcd 0xc42808189058e 0x14c41ce403186f6) (w 0x63c42a825507c6 0x155c15482b10a72 0xc4157811506fe 0xc6395836d06f6)) (q (w 0x62616582c712f9 0x17da0f2c34f1475 0x4c04d428f84fe 0x104c13282bd006a) (w 0x4e17a840d0872 0x2262132c93d0c11 0x20fc2f482bd859a 0x225c395850104aa))))) (q (q (q (q (w 0x1444018826510aa 0x9fc3478012869f 0xa4412a85310a72 0x79442a88970e56) (w 0x4e1a7803104ca 0x95400982bd0bc1 0xc4132872b0a02 0x4e1a78855112e)) (q (w 0xc62f485110bc1 0x215400984eb0065 0x2984354401387c6 0xbda0f2c40906aa) (w 0x183c3058607132e 0xa942a142558bfe 0x143c33d42bd8c12 0x126433d434f8db6))) (q (q (w 0x25543f7809286ab 0x12ec51b84b686db 0xd0e1a184830776 0x16621bdc50d0ce5) (w 0x10408d4387838e 0xe2e08185d88237 0x9aa1c9c95d0d95 0x26a0bfc60102fe)) (q (w 0xa3c307426b8496 0x5860b08658851f 0x18da1a1c3431119 0xa3c1e4439d81a6) (w 0x2734188439f939a 0xe7e109839e875f 0xec630580650d41 0xece35e850d0db5)))) (q (q (q (w 0x12d40cb837b0f6d 0xeee26a88dc86f7 0x1bb203fc22300fd 0x3a1e0c6a50952) (w 0x5443db43d189d6 0x4c1208897032e 0xb920a8c72b001e 0x260c380424180aa)) (q (w 0x102649086a087e7 0x28942f1815f0b49 0x108e01380f68823 0x29240b48a1d06a9) (w 0x10be270800e86ab 0x10d635087830dd1 0x55221bc42f0abd 0x884498415588b6))) (q (q (w 0xb34378444b843a 0x11544c2826488ab 0x118e225864f08bb 0x3c39f813f123d) (w 0x1fdc394894502e6 0x17e4148844b03e6 0x17e423182650056 0xaac1ca80b4827f)) (q (w 0x43c0b940b5825e 0x1bc41fd8881016a 0x2d62258455016e 0x284150894501e9) (w 0x18141fc40a1814a 0xb344c2832a872b 0x112c00580cd08c7 0x182205ac0b5072a))))))) (q (q (q (q (q (q (w 0xe56305877308de 0xa341ca87290405 0x60c0f981ad036a 0x22ba146c6110522) (w 0x1b40b9833d0142 0x286225802b0fee 0x2664303825b0729 0x2e42ff83a303ee)) (q (w 0xa3431b839d01fa 0x43c01586110c0a 0x7de2fe80cd015e 0x181c305833b0c1d) (w 0xd240ce81c3077e 0x23c044820712c6 0x5cc05781f701fa 0x33401586050ee6))) (q (q (w 0x2d4301828d0142 0x15c2044c44b027e 0x2614036806903ee 0x6b44e1812e8143) (w 0x5cc103810f015e 0x112c015808f0c0a 0x2d406680890142 0xf1426f40898896)) (q (w 0x27c07b80f5077a 0x18343e180ab12ea 0x28622581730056 0x18140508a0905a9) (w 0x22605a80890306 0x2863b9879507b9 0x203445740ab8016 0x17dc43f819104fa)))) (q (q (q (w 0x1ca43be806d0406 0xa443b981f30fee 0x3f63b983dc816b 0x17fc01b83ab1331) (w 0x193c05a80a0827f 0x1bc41628a2b0896 0x2862da84550016 0x2d6075836f01e1)) (q (w 0xf72078ca3f0155 0x1dcc078800b08ba 0xf8c05540f18546 0x28407881a3109e) (w 0x1dcc11e81108157 0x112c00582250f1e 0x4c07e40f18156 0x8943c7800b01e2))) (q (q (w 0x6440d440ab8156 0x8c411c86810bee 0x112c08782a90ae2 0x1ca44c288d5079e) (w 0xa443b981f30156 0x28637880a10b6a 0x150c30488db053d 0x180407c83e9109a)) (q (w 0x184430280a3013e 0x183204fc60b02e6 0x5cc0e2809f0e7e 0x1ec44cf409f9262) (w 0x3cc21582a50682 0xaba055c2b103d6 0x36c0698763014a 0x20c1de80b101ee))))) (q (q (q (q (w 0x182c04f80ab06d2 0x5cc3dd800513f6 0x71415886050f42 0x24c4165861103da) (w 0x20e05080cd0ba6 0x11f44fd878503f9 0xf841a086550a3a 0x1e84302829f0862)) (q (w 0xb1c00586110562 0x20e05080cd0106 0x150c30587ed13f5 0x180430482c107d2) (w 0x184204fc98504ca 0x2c302809f07f2 0x28406685d30106 0x2840c280888107))) (q (q (w 0xb0415e860a8113 0x8f4306409f8c22 0x7cc04f87290552 0x112c11283f90522) (w 0x221c300409f8c0a 0x296308800b0ee6 0x112c3b8809f058e 0x174c0668083044a)) (q (w 0x2652041c0890142 0x112c15485710a66 0x26141e788e3044a 0x27e14881f30e52) (w 0x1e3c51f800b01f9 0x20c0448a2b013e 0x77c1b9817e8157 0x2c611280ff10fe)))) (q (q (q (w 0x14411d89910029 0x4ac15587c1025e 0x2cc05582250162 0xf3404f80a10c0a) (w 0x5604480831456 0x269c210898d0119 0x24c40e2804f03e2 0x27c1e680150896)) (q (w 0x5604180891456 0x1a02028c26504c5 0x9442b880f50042 0xa440f9872911c6) (w 0x1814112808500a2 0x1460598a2b079a 0x146028800b08c5 0x15c403680270c7d))) (q (q (w 0x1442258931134e 0x20c5158015079a 0x16d200ac0a10112 0x20bc40d4051827e) (w 0x2812041c3fb0152 0x2164238821103a 0x19543b9879307b9 0x117a044c00b12c2)) (q (w 0x236384830b1112 0x27e2d387830b3d 0x3da050c45b0899 0x176a055c0fb04b2) (w 0x26c433c810303b2 0x14602886068163 0x61a069c48d1015 0x166a06dc48110d2)))))) (q (q (q (q (q (w 0x12944d240f182ae 0x3e60328a2081e7 0x182c30789970891 0x182c0a785ea81f7) (w 0x16bc1fc86d881fb 0x56c0af81630b9e 0x5ac2d741038dca 0x3144e441118db2)) (q (w 0x4fe1fe82e0818b 0x5ce2d981630b89 0x5cc0b4815b0bc5 0x25e0e0809682ff) (w 0x22c20c3c8bd084d 0x27bc4ef8925019e 0x11a42b0419d83aa 0xc5c253835705ca))) (q (q (w 0x6a61ac87828347 0x22320d6c737115d 0x182a0e0c481113e 0x17da0ecc5ab02ae) (w 0xe9c25040f181e2 0x1bbc16085e683bf 0x182c0ac86d483d7 0x7c650e867a83db)) (q (w 0x7de2e1850d0ba1 0x7f6302814f0bc9 0x273411dc00b0565 0xbda128c50d0bba) (w 0x116c5144259862e 0x98e533847484b7 0x17b424e84e90bcd 0xc640e688be851b)))) (q (q (q (w 0x11c38c42a392d2 0x186c0728922854b 0x273408482d70216 0xaf6072814a8567) (w 0xb5c4e689710c36 0x240430d42e18566 0xb5c4e682e100e6 0x1cb415987750e5a)) (q (w 0x1c447042b3939a 0x273448782b285c3 0x384072881285cb 0xacc17082e501c3) (w 0x29c15942e1939a 0x3844e640a785c2 0xabc137820081c3 0x1c40e68115015a))) (q (q (w 0x145c07089cd01ca 0x7fc0a540e1814e 0xabc2c287c104e6 0x7fe4e684ed0cee) (w 0x29c0ff81131025 0x29e0708517139a 0x38405389231399 0x11c4e680e10efe)) (q (w 0x1a12053c2d9139a 0xb5c053872d09da 0x38648c83b4814f 0x1b62053c0a705b6) (w 0x7fe33185c50502 0x1a8a100c5451081 0x1252137c6c70a36 0xda404181ef009e))))) (q (q (q (q (w 0x20e1fd8427108e 0x73c13189951309 0x126c40486c683df 0x260435180550de6) (w 0x29c380426380de 0x19bc15e80ac814f 0x98c1c440ad85b2 0x7340cc82e904e6)) (q (w 0xb64329866f115e 0x268c3e589cd05b6 0xaac15781e3014e 0x98e16b86850dc2) (w 0xa0603980710afd 0x35c37f83150b99 0xa040a584e70172 0x8fc35b84f10dd6))) (q (q (w 0xb64329866f09e6 0xb5c34289cd05b6 0xf9c18e40d784c6 0x15fc140895284c7) (w 0x44c329866f0567 0x273416d82d9022a 0x35c15ec2d70d0a 0x6d40d484bc81af)) (q (w 0x88c0cc805504e6 0xb2c17488630296 0x268c15582af0632 0x1b8427886eb014e) (w 0x19bc27986b7045a 0x35c37c89cd05b2 0xb6c32982d70d0a 0x45408982b2814f)))) (q (q (q (w 0xb64329866f014e 0x273416b868505b6 0x2b41508204814f 0x8fc11c828100fe) (w 0x273416b86850dc2 0x35c37c82bd014e 0xb6c32940a784da 0x2b61ee80a7814e)) (q (w 0x2b206bc70b05a5 0x194c25681998016 0x109a0d4c00f0d46 0x3c0cc41b5936a) (w 0x324278866e845b 0x8e637584ef0d6e 0x1a8a0d3c8e7034d 0x2b211fc6f9093e))) (q (q (w 0x138c37f800f0a92 0x69a056c23f0df2 0x69e0d4892510ea 0x11411fc99d0125) (w 0x2e437088af06fa 0x260d481cd0012 0x116010801b0e41 0x15fc47a80a3115d)) (q (w 0x18320e6c1a9008a 0x11437082a30012 0x1faa004c1cd0352 0x734004804100ae) (w 0x1394004c0870352 0x2600483e30332 0x15e37980a704dd 0x138c33784c50dfd))))))))) (q (q (q (q (q (q (q (q (w 0x7361d387308333 0x90a082c1050d8d 0x143c1ba4243858e 0x29c0fc813684db) (w 0x9be17884e483f3 0x1b84137819309c9 0x65433741938562 0x1a8c25486eb09e2)) (q (w 0x64c0cac20b014e 0x64e1368701135a 0x3e007800b0e96 0x1a12137c9d10d09) (w 0x6a40dd81cf04da 0x132c4fc868484db 0x9ce04381a9014e 0x139411642a184fe))) (q (q (w 0x2c04381948547 0x4140074195845a 0xaf622982fa8567 0xbd438082b1036d) (w 0x29c370827d04e6 0x17340ca800b010e 0x1a8c24f86f909ca 0x12a452f4273845a)) (q (w 0x19ba163c22d0d46 0xaca139c2c704e6 0x240a242b38376 0x222c0e784e48013) (w 0x8b40d480090226 0xfcc20d4009832a 0x64c0dd8203057a 0x127c25486f90dd6)))) (q (q (q (w 0x75415186a30f6a 0x6a407f81dd11ce 0x8b429b800b010e 0x1a1413981a7032a) (w 0x1ddc14041938012 0x1be415981a9040a 0x8b404386a3093e 0x9cc0d385ed032a)) (q (w 0x260c980090d0a 0x4ec02a87f704dd 0x1ef433780c90872 0x21c0d480a709e2) (w 0x111c15180090c1a 0x64c1f286ea8327 0x7e43374193845a 0x24306808709e2))) (q (q (w 0x6ec0078684832b 0x21c0d482050fee 0x21c0538138801f 0x1a8a0d3c0090c1a) (w 0x2430681a700b2 0x64c0d482250b5a 0x12740ca86ea834f 0x65611681a70df2)) (q (w 0x6a40f388d504dd 0x3fc0c980090c1a 0x127411c41a7832a 0x6ee004860d045a) (w 0x65400489d10c19 0x73c45f88d483bb 0x88c43181dd0d0a 0x64c0d481bb0df2))))) (q (q (q (q (w 0x64e0d3819501fe 0xabc129823f10c5 0x21c0d481cf11aa 0x65407f80090c1a) (w 0x18341378193034e 0x8b427281950012 0x2614105825e8013 0x64e0d48087014e)) (q (w 0x90c380800b0541 0x107437f866f0326 0x6a40e784e309e2 0xe1406b4193815a) (w 0x21c053845681af 0x13c4337800b0562 0xd9c1938476832b 0x69e25c84bb08a2))) (q (q (w 0x29c10181a10331 0x1c0415d800b010e 0x1b840db85ed0d0a 0x6a40ca80ad0326) (w 0x664082826c8333 0x2b437081b70e02 0x17b40ca81930d0a 0x35e27180d6820b)) (q (w 0x414105800b08c1 0x29e0c98087014e 0x80a01cc0390e5d 0x71c242800f034e) (w 0xdcc097803f01fe 0x109c212830d071e 0x6a43708039089e 0x65400486d7015a)))) (q (q (q (w 0x35c3808579014e 0x1b840c98685010e 0x15c00486d7015a 0xf9411640098016) (w 0x172a004c0090dd6 0x22007c5bf093e 0x13ac2e6403f89d6 0x21e00580c280af)) (q (w 0x12041c188310795 0x16e425685be814f 0x15cc112800e815b 0x1bc0a480a30b6e) (w 0x3e056887513de 0xf72056c4e90011 0x240445140c38aa6 0x19440fb40d78922))) (q (q (w 0x5cc2e28a4706aa 0x35c4a080c2820b 0x5cc082800f148e 0x3e04c85c5148e) (w 0x1972061c4e10011 0x1a6206bc59b00b2 0x191c36885a514b2 0x24140ff41058396)) (q (w 0x1cec4758418825f 0xb4c3ad89ce82e7 0x16c21a4193881e 0x2ec02b41958b56) (w 0x1e0c0194057806e 0x12ec19283088177 0x6560ca86a08333 0x14920d0c4c10011)))))) (q (q (q (q (q (w 0x12437d41a786b6 0x80c034807f0b5e 0xab415882af0412 0x1b9446083190c1e) (w 0x217c06487ce8093 0xb9c30786a502ae 0x19c437288c10632 0x6940d587a10b5e)) (q (w 0x126024882d0006 0x25bc3fb82cb06a5 0x2304101819b003a 0xac40c687db055a) (w 0x20b4156867105ce 0x11b44b7401d8016 0xafc0ab82c90b5e 0x183c15688c1003a))) (q (q (w 0x24e4402896e803b 0x12439b801d00e6 0xf0415788c1055a 0x1434364401d8012) (w 0x2c28d40498e06 0xfe432783dc80d3 0x128c0fe89cd04f6 0x66e00586f1019a)) (q (w 0x53c07e828d07b9 0x21dc361800b0a1a 0x7f44e6819b07f2 0x66e06686f10946) (w 0x7f42078089053d 0x3340cd86f10946 0x894128818e8113 0x2474426834b0976)))) (q (q (q (w 0xfe42f886c3053e 0x7f44e68089029e 0x3340cd83730de2 0x2c44340898946) (w 0x172428585d08337 0x6a6060800e834b 0x17f20bec00b02f9 0x54c2c841ab83ca)) (q (w 0x55c2da41bb8b2a 0xca0ddc1bb02ca 0x13b400441c789da 0x79611e800883bb) (w 0x220fcc4d50011 0x1cdc00441fd8866 0x80e263800883ff 0xbe2102c4c90011))) (q (q (w 0x2c17942098016 0x8e62698008845b 0x13fa11ec00b09f9 0x21a4004423f8016) (w 0x94613c80088487 0x22129c7c30011 0x2c387425f90de 0x85e005821684db)) (q (w 0x57205ec00b0179 0x2c0e4415d8016 0x9be00587388393 0x22139c00b0655) (w 0x91400442798e2a 0x9ee00582b6848b 0x132a140c00b0669 0x2c222428d8016))))) (q (q (q (q (w 0x36e06d8008853f 0x22150c3bb0011 0x6b4004413f827e 0x2e0058172835b) (w 0x220b9c8730011 0x22400441a7834e 0x260e380088113 0x71e525827f086d)) (q (w 0x632151c1090821 0x234415642b385b2 0x1c240c6425384a6 0x12941bf818c856f) (w 0x5e44aa858f0c3a 0x454279875105b2 0x63215dc2150226 0x85430e82d9094a))) (q (q (w 0xaf40d6858e857b 0x85631482bb042a 0xf4410a84f3008d 0x1dfc03880d8842b) (w 0x36615d821504ba 0xc03881d111b1 0x7463d386bc8007 0x85629d84a7031d)) (q (w 0x38a12ec169001d 0xfe42cd40e3882e 0xaf6029818c8577 0xf841c642bf919a) (w 0xb5e5318668858f 0xfec16dc15b0bb1 0xb862dd81690cc6 0x58c0af82bb0cc5)))) (q (q (q (w 0xb9617082bb8cce 0x17641fd816b0cc5 0x2bc3b242e785ca 0x105a057c85b0f0e) (w 0x199c1ed80af13e6 0x3540918786815f 0x199c1ed80af0282 0x5040358126815f)) (q (w 0x22c02684168247 0x19c07341278286 0xfac09188a5024e 0x199c1ed802d015e) (w 0x39e19d8668815f 0xb9c2cd80af12c9 0xb8417285d907f6 0x199c1fc8964815f))) (q (q (w 0x229409687648247 0x51c040806700d6 0x2042ab88a48103 0x14a40d8807c8103) (w 0x49420b842301ea 0x49c02688a5023e 0x1f6040808f0116 0x1f4033806b01c5)) (q (w 0x4c450c83a080fb 0x1f4013802b114a 0x1762013c0af0246 0x16ea013c0270576) (w 0x39a015c02705b6 0x19c43368a4b015a 0x198c05a81f50ca2 0x2bc029866702d2))))))) (q (q (q (q (q (q (w 0xae01580270b76 0x16ec01581530bed 0xae0788027804e 0x19443368a4b02f9) (w 0x198c2dd865d041a 0x199c015816b02ca 0xae013859b00a6 0x166c015815f0bb1)) (q (w 0x21e40c64027804e 0x1f60cd86728057 0x19cc029819b0cc1 0xafa040c8cd004e) (w 0x5f432e408b8a1a 0x38e3338186815f 0x233402988810055 0x282419189dd07d6))) (q (q (w 0x199c5038085016a 0x233437b86728057 0x21a073c6590cda 0xac073813f0562) (w 0x14c040837306d2 0xae33380b51412 0x19841fd808b0ce5 0xf2a015c02b084e)) (q (w 0x2ea043c30d007e 0x109c0438359103a 0x19a432e8667105e 0x1541998356810f) (w 0xdc05f81490732 0xcc18b89990172 0x199445e8979063e 0xe8c2dd86670c2e)))) (q (q (q (w 0x19a40438661119a 0x17da043c65d015a 0x16c02c863b008e 0xac2cd865d010e) (w 0x4ec01f8036808f 0x127c28682bc80b3 0x19b405486730cc2 0x109432e83f50f8a)) (q (w 0x1d92043c4290cce 0x18ec49288750fca 0xde2045c05500b6 0x1984531866904a2) (w 0xcfc1a3865d0116 0x38c336803306b2 0x21341e1820d076e 0x199c04388cd008e))) (q (q (w 0x11e061802b0b36 0x35a043c4a90319 0x17dc04082e30056 0x22e3308659008e) (w 0xb3401783470a55 0x2334426807d005f 0x199c3308053084a 0x199c106407d8116)) (q (w 0x22c057866c8117 0x1f41fd86730a1a 0x16203ec66100a6 0x14c2fb808101ae) (w 0xae03e802b008e 0x634023c86b1475 0x166056836480a7 0x82c10f879d0769))))) (q (q (q (q (w 0xdc431e407d84c2 0x2be217818c8117 0x24ea05dc1030bdd 0x2b436840bf8476) (w 0x8f41d385a500fa 0x7c40b58a5a80fb 0xcc03e851281c7 0x9842468527099a)) (q (w 0x16203ec0590222 0xc4a03ec07d044e 0x56c4b340e787ee 0xc2c0c680f18062) (w 0x39c2c580d3081e 0xb6403e83fb0f8a 0x62c29585270472 0x79c02c407d891a))) (q (q (w 0x1f601f807d01a7 0x664113816b127d 0x9843f181930ed6 0x39e03e848d0316) (w 0x1f4168827f0175 0xb6405f407d81ce 0x98420889df076a 0x1f421781e305a2)) (q (w 0x39e42c8248817f 0xb4407380bf0199 0x123412f807d0316 0x123412f407d80fa) (w 0x9fc12640bf85a2 0x9841e882a70066 0x133429583fb031a 0xb6424682d10a4e)))) (q (q (q (w 0x2fc2c083b5135e 0x113401940e784c2 0x22c352803f08b2 0x25c161408b84c2) (w 0x9b4108821704ee 0x209404582810b5e 0x1b8c31a86f50dda 0x145c2c083b501ce)) (q (w 0x1f40ed818b04c2 0x123409f80bf023a 0x1a92045c0ad05a2 0x1fcc36c85af04de) (w 0x22c0db820b044e 0xf8405f807d0316 0x1234168852b07f6 0x25e22c823e8117))) (q (q (w 0x166205fc2150319 0x102a073c183038a 0x584188410385b2 0x16606180588223) (w 0x97c1a280ad060d 0x149c1c884010e0e 0x123402c81e70a56 0x2340c640598116)) (q (w 0x47e02c811d85b2 0x47c21b81c71155 0xb6403e8261015a 0x62c3e2848d0522) (w 0x47e02c848d0486 0x123408f80d30a55 0x22b408840d38186 0x1d1c3f141118186)))))) (q (q (q (q (q (w 0x1d6c3e28311023f 0x30c24682430316 0xb6402c80d30222 0x47202cc26100fa) (w 0xe443e2875b1016 0xac40c5852b0a4e 0x822069c48d00b2 0x4a088c7330416)) (q (w 0x4440a88a3b138e 0xed416c807d01a6 0x1f143ad880b0b02 0x62c29585270722) (w 0x123402c82b104be 0x1d6c3e2811f04c2 0x149c1c8825f0316 0x123402c82b10a56))) (q (q (w 0x1f3410a805281a7 0x87c31782d900fa 0xe4420083450976 0x22c29580d30a4e) (w 0x123402c82b104be 0x85412686f480a7 0x11c01982b30f5a 0x14c16c8261007e)) (q (w 0x18bc1a284bb043e 0x13341c880d30802 0xac4295852704be 0x123403e808b00b2) (w 0x14e1678172808f 0x534139806909f1 0xec4e680530902 0x89c027809080a7)))) (q (q (q (w 0x34114898a809f 0x7ec0168053009e 0x5ec0d980b707b6 0xa22006c0cd07fa) (w 0x3b4133831b032e 0x2e4259832f0046 0x3743134023846a 0x14e094804d01ee)) (q (w 0x4ac06e8a1b0235 0x26ec16780b30156 0x14c48981170452 0x56405b802d009e) (w 0x34189817b03f6 0x14e06683fd07fe 0x8d407684b30515 0x26ec14280ab074a))) (q (q (w 0xb4027800d0452 0x6c3134059819a 0x23c094804d01ee 0xb402980591226) (w 0x5ec0fd8159016e 0xff41ff800d0626 0x7941224053819a 0x1db408381f90cf6)) (q (w 0xe043d482291376 0x14c1c183c70772 0x7ec016804f02b2 0x5ec05b803b0626) (w 0xffc1fe800d07c2 0x89405f403b819a 0x1824132817b139a 0xffc18987a90706))))) (q (q (q (q (w 0x13e01d80cd07fa 0x1341f880e900f1 0x136048808f0252 0xe94013828f0045) (w 0x1e040c782850156 0x20e4027804d044a 0x5ec05b81fb005a 0xc4c301800d139a)) (q (w 0x3341fe83ff0076 0x57c2f7400d8366 0x192c31340238b5e 0x26aa013c07100e6) (w 0x7e220801f01e6 0xb60ee82d90ccd 0x1b7401680690d7d 0xc3c21f88430d36))) (q (q (w 0x2b4384402d8886 0x1b1424e86c08077 0x1b444f586ee809b 0x212027c6c10dda) (w 0xb43ad4053805a 0x1c601687c480b3 0x113a03cc02d0c29 0xb42bd407d805a)) (q (w 0x22e0168368810b 0x3aa047c02d1135 0xb45044091805a 0x2ce01687ca8157) (w 0x1a05fc02d01bd 0xb43e94007805a 0x37601681ae81a7 0x83206fc02d05a5)))) (q (q (q (w 0xb41fc40e9805a 0x2d601680b481d7 0xd0a03fc02d00fd 0xb404140ed805a) (w 0xe601680388107 0xca016c02d036d 0x1c4415540f3807e 0x27d207bc2b105d6)) (q (w 0x32418041118956 0xac401641178d1a 0x9fc104840b0416 0xbfc1b581488237) (w 0xc0405c82fd0952 0x1a4434581170bf6 0x196a08bc03f015a 0xdda08bc11703ba))) (q (q (w 0x3ac017842701d2 0x1a017c3fb105e 0x73c04988031182 0x47e0c18386823b) (w 0x9a4209803504d5 0x48e08b8439081a 0x284a057c709015d 0xf6409e41258ed2)) (q (w 0x49e29b806506ae 0xf4435d88f70759 0x17c451a80b50e06 0x4a6056815b02ca) (w 0x4a609481690db5 0x4ae0f9870d02d9 0xa92096c1c10f5d 0x4c64e682d903ba)))))))) (q (q (q (q (q (q (q (w 0x4c4043406980d2 0x4ee098818c810f 0x10b4436413d8616 0x5ce098819a8283) (w 0x472076c12d01d9 0x103421c805501fe 0x5f609888ee825b 0x220a0c1c4ab0275)) (q (w 0x4ea0c3c60b0762 0x4c415b418b897e 0x156401d818c831f 0x4c43bb80050806) (w 0x4c42ac818c800b 0x4de09881368077 0xd8a0c6c1310411 0x4c411641938262))) (q (q (w 0x4e609881388333 0xc420cdc13104cd 0x4c413441af8262 0x6ce09887b28363) (w 0x22aa0dbc131080d 0x45c00041c18262 0x76e09885d48003 0xf20f1c13108dd)) (q (w 0x45c11b403d8262 0x5be08b816e83cf 0x2f204dc1170135 0x4c40ae40bd8262) (w 0x7ee09883c882bb 0xa32104c131066d 0x45c04a420d8262 0x31609880c4812b)))) (q (q (q (w 0x4ba08bc1311221 0x4c407c412f8262 0x46e098811a81f3 0x2ba091c1310245) (w 0x4c409340af8262 0x2c609a80b0824f 0x15a098c2dd0679 0x7c1854057826a)) (q (w 0xf60f1803c803f 0x6ba0f1c42f0275 0xea421e42158562 0x1aec2e880c10d76) (w 0x18e40018392842f 0x3844928149019e 0x984223836114b2 0xd843c1835100aa))) (q (q (w 0x85c35d83170952 0x85c28f8610842f 0x77433942178d76 0x29cc09d4217842e) (w 0x8b63cf813a844f 0x4ea11ac1810275 0x2ac2e5423793aa 0x7640ac81530daa)) (q (w 0x1e7a07ec60b01fa 0x56430841d9815a 0x8ee25484b08473 0x5ba11ec1970335) (w 0xa6c4d681bd037e 0x6f6482819a82df 0x1b420dfc1f10275 0x1b420b5c5a702d6))))) (q (q (q (q (w 0x2740f842458512 0x7c611c86da813b 0x38208cc11901c1 0xac40cc4225844a) (w 0x926525813a8473 0x9460a280cf0f35 0x94408581090b1d 0x14fc0b185e90aae)) (q (w 0x42620a86450dfa 0x178436587310d79 0x58e0e280e08217 0x3820e2c80301c1) (w 0x4b407040938126 0x76c28c824c825b 0x4ea0edc13b0506 0x10dc09d424d854e))) (q (q (w 0x97e395813a84a3 0x4ea0fec1fd01d9 0x83407042679476 0x47608e80e0841b) (w 0x4da134c9970809 0x9ae01586610716 0x1af4137c1730db5 0x6de28681b684e7)) (q (w 0x1af2073c21f01cd 0x1274334406980d2 0x87408f421f8cda 0x9de2548668843b) (w 0x7e60fc82cf11d9 0x4ea005c3a70015 0x42c342838a02 0xbbc20940018606)))) (q (q (q (w 0x27409d42858fe2 0x32401f82de813b 0x41e0838289826e 0xa2e4bb82a10cf9) (w 0x13d2146c3ad0b79 0x4d4117814d01d2 0xa6e10d818c845f 0x1c6a150c29f05bd)) (q (w 0x85c2d840c7818e 0x179c07485c6842f 0x36e18280da854b 0x14c045882f10c1) (w 0xa82045c3fb01d6 0xa2a150c437007e 0xa8433d83fb01b6 0xa82145c7550e56))) (q (q (w 0xa8609d867907aa 0x86c27981610319 0x2a2029c0530b3a 0x1964064839b0746) (w 0x19ec02982df03ba 0xf5c14583210542 0x2c43aa867907aa 0x71c41e40538276)) (q (w 0x4ec029829703ba 0x774144865880a7 0x5043a140a980a6 0xfc50040b181da) (w 0x4ec28a81dd026e 0x382029c0530152 0x604029406d80da 0x90c04740a9815a)))))) (q (q (q (q (q (w 0x9dc518408d811a 0x77c0e0408f84fe 0x120401f82df011e 0x14c0ee830b14e2) (w 0xca405f4141815a 0x90c046807100f2 0x504185808d8902 0x87a05fc053015a)) (q (w 0x77405f804d020e 0x2b402980a90782 0xfc32b82de809b 0x13602681dd033e) (w 0x27e205fc4a90bb9 0x2b41e081dd011e 0x136054804d00a6 0x1c2411784a90549))) (q (q (w 0x272029c153029e 0x2b4538804d026a 0x1a22047c04d02b2 0x2762ce85bd01d6) (w 0x2a652d80ab1491 0x23c05480530275 0x55c05681350112 0x1c0a026c04d02a6)) (q (w 0x31a029c6870a1e 0x784016406180c2 0xb606887f50096 0x2025c1090da5) (w 0x21c32e400182e2 0x66c125809a810f 0xd40cb805f0362 0x17e09b871b006b)))) (q (q (q (w 0x23e16f828d0d0d 0x171204dc5f90275 0x80433040c7875a 0xc5c1d640d18ce6) (w 0x2fe05f85e6820f 0x382084c1cf01c1 0x7cc03b407380e6 0x4d610380e080ef)) (q (w 0x8aa09bc22301c1 0x7cc386414183e6 0x1be03780e0829f 0x3820abc22101c1) (w 0x23e40704161900a 0x63649280e082e3 0x3820cfc88b01c1 0x1c8407041cf92aa))) (q (q (w 0x78646980e083bf 0x3820eac1d501c1 0x1dd407042019342 0x5de0f98176840f) (w 0x9e2016c1f30059 0x7cc309421f83e6 0x88e14e80e08443 0x382115c9ef01c1)) (q (w 0x1c070422f84e2 0x92e45780e0800f 0x382138c98501c1 0x70c07042778b32) (w 0x4ce09980e08387 0x38213cc34d01c1 0xdb40704015802a 0x1fe03f80e08513))))) (q (q (q (q (w 0x3820cec19d01c1 0x6b4070428b91be 0x7be0f780e0835b 0x412022c04501c1) (w 0x74070410583e6 0x7e00f80e0803b 0x382073c0e701c1 0xc07041f384a6)) (q (w 0x36606c80e08007 0x382013c02701c1 0x47c070425387be 0xa3649180e0823f) (w 0x1ea070c21d01c1 0x3544ab407b807e 0x2e405181711332 0x1e0c02a81470292))) (q (q (w 0x6344de40a380f6 0x256c0ae416782ce 0x1343c9809a82bb 0x155c0678170809b) (w 0x16f42ce806f03aa 0x26e33f82870536 0xa6c48381d514b5 0x145453c88071492)) (q (w 0x9fc384813b0136 0x26e02682610006 0x6fa063c0c70d55 0x1c2401d87090136) (w 0x26e01381708077 0x26c06781d501c5 0x5a4007818d031e 0x5140ea82a281c7)))) (q (q (q (w 0x31c0c68627019e 0x38c3688699062e 0xc01d803f00f6 0x94201dc04d04c2) (w 0x20cc01dc03b0e12 0xec095827f0ab2 0x29e412d8558818f 0x38e063807b031e)) (q (w 0x1b5434c87130899 0x31c03d80e30da2 0xa5409540c78076 0x1bec10986ed0d0e) (w 0x314000856081c7 0x1ec3c1806300ba 0x1bb44e0835f01c6 0x1a1c36c86a50df6))) (q (q (w 0x119c130803b018e 0x2c201dc11b0003 0x26a02ec0a306b2 0x6740c68a2513da) (w 0x172007c169001e 0x1b445388699062e 0xcc001803b001e 0x9840268001007e)) (q (w 0xd6416387f880bb 0xc5c07680b10342 0x1bb400783c10d4a 0xfc019805d0db2) (w 0x402682610006 0x1b442b0869880bb 0x1bb421b818280c7 0x26aa01dc05d0076))))))) (q (q (q (q (w 0x24ec28981f90452 0x26e03d80470ac2 0x29e404d809705f5 0x1ec13f822d074e) (w 0x10b4031802d085a 0x1ec000805d005a 0x158435240638076 0xec03d80630dda)) (q (w 0x402e802d085a 0xee3aa818e805b 0x8d450b802d044d 0x50a02ec02d0eaa) (w 0x18e07f82990482 0x5ba007c003001d 0x66c05c80cb00c6 0x66410781970e3e))) (q (q (w 0x8b4007406384fe 0x984026800100ba 0x1042007c02d0eaa 0x674313809793da) (w 0x266434c409b831a 0xc04d81a90ad2 0x1b4403d803f04c2 0xd3c36d82b900c6)) (q (w 0x3c33d86cd0da2 0xb4026805d00f6 0xf0409d40018002 0x40168053001f) (w 0x4ec04687088003 0x285c539402d8002 0x14e016813b0302 0xeb40fd821b0151)))) (q (q (q (w 0x29e40e38033062e 0x98401f8a530ab2 0x3bc14d809c80bb 0xfc0198317011e) (w 0x98433f86830cea 0x1782031c27f0a2e 0x145413f805d04f6 0x176000805300c6)) (q (w 0x71c12180710381 0x4130805d0902 0x14e029875500a6 0x162c121846500f1) (w 0xbb202ec48101b6 0x296c2c480cf056a 0x41c52480eb031a 0x15645298a79062e))) (q (w 0x14c001802d00f6 0x1741308001009a 0xe8c06e40638002 0x116c532823f14b6) (w 0x29e42ac827f14a6 0x14c016806300f6 0xb6000805d0002 0x3b8076)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150643532931240771639),(1,8671005642624014049326),(2,1080951332012187760),(3,810742502202130478),(4,1753174),(5,47153420172261449993478176),(6,9335137991967364071457),(7,136354877882488),(8,1035928528602734689),(9,15704932475),(10,6899793932026177134622),(14,74961887160647514367918126),(15,70730499339646411285061678),(17,1116978479159509025),(18,1139513522008613021),(19,8264857497636576804897),(20,1058449279075737739),(21,123707273224246),(22,76473708734158223990267959),(23,1139534413333504153),(24,128653330440220),(25,14362787926),(26,255033179546526283087032270863),(27,963870386419859479),(28,1085491220086915229),(29,74962256311734758169059383),(30,2535581004225035443403865492676622),(31,215),(34,1058448726903808046),(35,139104395567159),(36,138555109105784),(37,128657893703713),(38,136354878406814),(39,76171477256733264387432480),(40,569517102317950804256849780766),(41,74962071821751829318262816),(43,819738698756382743),(44,139103322218696),(47,31131979925113071733039126),(48,355814609279770631),(52,123152483745871),(54,79724190687278),(55,87420906364974),(57,87420772081710),(59,648596970684858415),(61,704545),(62,132506252443860),(63,1085466478256726062),(64,12214255649),(65,76473413581746696365514897),(66,98968060395688),(67,100063746252854),(68,10604478497),(69,9335169517713907490961),(72,136904298856605),(73,1058448728111824942),(74,304563475724495675623580368927),(75,8264857501485136740385),(76,123155504037921),(79,8486150840086859743246),(80,36574175471421786570547247),(82,138549069201438),(83,76473708761182572614697112),(85,123705595469969),(86,231),(87,16712073446),(89,98967590625448),(90,136904298438801),(91,123155906756641),(93,1139547055636545569),(94,436899197472727065),(95,126454307086364),(97,249),(102,123155906789409),(104,9297978721613478543392),(105,6899893026069574566044),(107,819734300642762767),(108,118210050646062),(109,9335169526511544574121),(110,139103322177681),(111,139104395993304),(112,8671005642624953622574),(115,8892366574258851520558),(116,132506251927705),(117,139103321661585),(118,139104396075234),(120,1053928084913217569),(121,1491030),(123,56522964056005322836549663),(124,409870999954382877),(125,74962256289177171707748382),(126,131951999451169),(128,69519064343934264601337886),(129,66524480462880),(130,72544035688037144687468591),(131,4464575984433388511257),(132,129205167022126),(133,1135030261869396056),(136,86868868063262),(139,355810211233259546),(140,1085460978416574510),(141,9335137998007966294048),(142,1058448727105191982),(143,8671005642625155178542),(145,215419098289353582443638210566),(146,5111781306087448420042303364055072),(147,37177826616394118884220950),(148,9297717527127064322073),(149,131956831371311),(150,71031291376486438624559135),(151,614087780985137541250898649135),(152,842258351462817825),(153,9335137998013403193390),(154,96768164479022),(155,132503030800430),(156,17594266632206),(157,999534),(158,15705358458),(159,139102516641949),(160,797231703320035375),(166,123155906150433),(167,131956831281199),(168,1053968764896665639),(170,544997684231733304),(171,97318121644078),(174,5030631860632213055198764311781468),(176,93469830922286),(177,102815948431406),(179,393712085986813761698077720609),(181,1035951069262037025),(182,8188182575),(185,8389509211),(186,94018043199622),(187,626468388938625793089275478063),(188,124804368777350),(189,123155906691105),(190,409845160357371918),(191,123155772538913),(193,8188125231),(195,72542264503350900373708832),(196,1139535512979595432),(197,131957100691578),(198,87421443170350),(199,16108011642),(201,4026925088),(202,72544035327731581707747375),(204,4026990640),(205,30790016876566),(206,1085454931639541806),(207,792727003308638254),(208,2007267),(209,32342566095827116572925966),(210,1135035759159369752),(211,1139540463869198506),(213,579425459516103902597656854542),(214,8670811972445465002030),(215,4026990624),(216,30239925518358),(217,68723235094557),(218,132506252345520),(219,563012082338586703),(220,138553498763357),(221,86871620321313),(222,569520124632220564871901995030),(224,8892393607397393236000),(225,76171219020335034714685486),(226,842268248410013742),(228,1117019163707097185),(229,131956428898385),(230,563016480385064989),(231,1058470169796493358),(232,1117015858930720855),(233,702640715096104976),(235,247715023680618510),(236,909359),(237,4612231014461949534233),(238,183),(239,1058448727910498350),(240,1085460978416599086),(241,2039918),(242,12550840499),(243,255042852170748482110970519586),(244,129206173704365),(245,1135033560404377661),(246,1080987066475348001),(247,9298240006267967332398),(248,1135030262003892257),(249,846779544618713134),(250,132506252443793),(251,138548666654744),(253,62126165458976),(254,139104396075239),(255,102816350814342),(256,8375664084310824402990),(257,16443531443),(258,1859763),(259,87421510311982),(260,8188272750),(262,1058448720527736864),(266,12684034080),(267,623986462644401837423509233696),(268,1139540460647653546),(271,8633918484298045898799),(272,797231153564221487),(273,8597218666330316947502),(274,132503030603822),(277,87421510361134),(278,15436038191),(279,1058448729051488302),(281,355810211233259542),(283,15704473647),(284,12684034096),(285,463918595677175822),(286,463901551636111382),(289,139104060448981),(290,1035951070201561121),(291,554009278647033888),(292,102266796097590),(293,1058448728715903022),(294,128657893736544),(295,4612167953620597448730),(297,71032878246906565814698030),(298,74962256289207962059456542),(299,1085492319867273425),(300,4464621029226292305958),(301,4464621029226963460151),(302,123155503652897),(303,15704997998),(305,4169401059852140388369),(306,128653464657950),(307,136355146301550),(308,69519064235865466065895449),(309,8301854517990441345046),(310,30789479956497),(311,1135030258782437467),(312,1058449279075876910),(313,138553498386528),(315,8486322025807008301102),(316,716157013416009774),(320,9150404794860983148576),(321,16913350766),(322,255041944258718492997242314766),(324,1058470169796747310),(325,1085458779393343534),(326,87421241843758),(327,1116992773749678110),(329,842260551895662620),(335,544988887400505376),(338,8892366595144202551320),(363,569507428365423409341319487502),(387,9150670557827942711496),(389,15705358447),(406,139102986313901),(408,7896026148918587023386),(412,1080963972637270070),(416,14832722058),(430,103912103673888),(445,9298194941127722131495),(447,70729060245896936257798267),(459,85772108693537),(463,74960116142580705794457630),(464,819754099772031030),(470,544983388365709337),(471,86865445584928),(473,138553498493024),(480,136354877866095),(488,1761403),(503,819741997224288271),(513,8855279415932480438384),(516,1080990361923018823),(518,391843406298734606),(519,132506252288153),(520,123155772473377),(521,391843957598109727),(527,129207784169611),(539,12483256440),(540,391843406298734618),(541,1135035757280067610),(554,9334903784441547784225),(568,3948067152569081397327),(593,86871888756769),(602,138553901146214),(607,131957100691567),(609,103366643671197),(619,14832722075),(640,16913350779),(649,123154966626337),(663,481935743771074586),(683,87421443252359),(694,544965794635972625),(698,1035908187906162790),(699,4464548965584940433487),(702,10671570959),(705,1080944184179867760),(710,1116972981198831736),(711,1053922586415644778),(715,396364600662482975),(731,684627416971264024),(782,80273610948686),(787,1008886590141939808),(796,1134987379708313724),(806,85772108251169),(807,138549069307934),(808,139100771573917),(899,123160135016604),(900,16108011631),(914,544997681010171936),(921,9150670557278186635437),(928,123155906248737),(938,16912957563),(942,1085466478122246234),(948,9150593984536427307062),(956,102815008759955),(957,842260551895662682),(961,463918595744325646),(972,1135035759427665981),(975,15435948079),(977,4058499894839288782862),(978,9150670557827942449320),(981,86871082909729),(991,136351656902713),(996,57128534085760717537067144),(1008,53332488683552),(1013,129207784136843),(1015,129207784038539),(1016,463901001410535438),(1017,66524144861216),(1018,1139543212648317098),(1020,1139544862318485724),(1024,129207784259722),(1034,131951059410991),(1043,87421510361227),(1045,74962256266689966742110352),(1047,15101296841),(1049,62126165450784),(1051,544983387359035423),(1058,131957099815024),(1066,15704973435),(1067,79170877267997),(1086,8486322008206566809616),(1095,57128644878783260614418486),(1098,15704481870),(1099,128655075270710),(1104,1022419930287661190),(1116,1058448728715944075),(1120,102816485294234),(1127,126456051916854),(1141,702640713217318928),(1142,1139544862318485692),(1146,98416425255046),(1151,1035914782559182865),(1157,711647911263723535),(1159,102815008792726),(1165,16107036719),(1183,1116992772810154000),(1192,8264857502583775559738),(1199,1117015863494377505),(1200,15503441950),(1203,128653062004760),(1213,86871888846983),(1214,124806650757288),(1233,1139513522210095258),(1239,128658296397871),(1244,8264843986837359870045),(1245,1008905284121591904),(1247,79170877382671),(1248,9150620988537844391975),(1250,1008927826593251472),(1251,98414411309094),(1258,15704383535),(1261,1035914785915191329),(1293,8264983604474263158880),(1304,136351656296505),(1306,138548129783824),(1308,36573806509518714615291935),(1309,136355146326136),(1310,128658296496230),(1330,4169428079254035619857),(1336,126458870489184),(1341,1080990369439408224),(1343,4169428084752130891790),(1344,544997680473178137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568059 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6742ee815f0b3d 0x89401c405d81d2 0x167c2ee803983ea 0x1742df816502b6) (w 0x169a02ec13b0952 0x3bc0ce82a502be 0x169c01c85e680c7 0x18c2e3816502b6)) (q (w 0x134029803b00ba 0xe601687550002 0xdcc2d3404d8306 0x6641058211036a) (w 0x13433f86ef0572 0xec01c802d04fe 0x601687550002 0x60008437001e))) (q (q (w 0x51c04c80cf004d 0x2016c22b028a 0x57c2d840018186 0x215c2f040398be2) (w 0x605680008077 0x25c04c404d84be 0x20ba013c06f004e 0xfc1cb882b07f6)) (q (w 0x172c0ad85ea80a7 0x2b4185804c80bb 0x8940da40018002 0x3a4251404d86e6) (w 0x1c6072828c80c7 0x189a03cc001119d 0x1e412440118022 0x605681dd0002)))) (q (q (q (w 0x203cc2170ddd 0x4b435a408d8522 0x4336803f0c16 0x25e0f28000811f) (w 0x204cc2c50001 0x7fc000409b8212 0x28e08a8000813b 0x2054c10d0001)) (q (w 0x43c00040b18226 0x31e1548000818b 0x2065c2ad0001 0xabc00040cf859a) (w 0x3be0b1800081c7 0x2084c2cb0001 0x1de4000410d8592 0x44e3bd8000821f))) (q (q (w 0x254208ac88f0001 0x73c0004143811a 0x5a60ef800082c7 0x20b7c1c50001) (w 0x80400041719346 0x67650d80008303 0x20bbc1770001 0x228400041a98526)) (q (w 0x7162618000837f 0x20e3c4030001 0x8bc00041cf843e 0x34e069800083ab) (w 0x20efc8b90001 0x86400041e58496 0x7e6138800083eb 0x20e1c1c30001))))) (q (q (q (q (w 0x24c00041338266 0x7fe10680008127 0x2014c0290001 0x9400041898312) (w 0x8061bf8000804b 0x200ac0150001 0x1154000420d8512 0x6b60d68000841f)) (q (w 0x20f7c1ef0001 0x740004045808a 0x85e4608000803b 0x210cc6510001) (w 0x39c00041318262 0x7ce0f9800081cf 0x206cc0d90001 0x3dc000421b921e))) (q (q (w 0xbe017800081ef 0x210ec2530001 0x234091411d823a 0x609680008247) (w 0x17a01ac08d0069 0x584003405f811a 0x1a9a003c21702de 0x163203cc6db00f2)) (q (w 0x215409d40118022 0x28f412d8008811b 0x62c422889707a2 0x26c25f82670136) (w 0x4b604d84bf049a 0xf4451e8a390011 0x225c1328a3b112a 0x1b4a004c09b031e)))) (q (q (q (w 0x26c004869900d2 0x1a6102820c8013 0x1a40b0c247112d 0xac400e87090276) (w 0x33c06980cd01c6 0x240658109042e 0x34619c80d08013 0xac400e80090206)) (q (w 0x532069c12d0196 0x7c407e8741036e 0x1c24139800901a6 0x9fc0ff40098012) (w 0x3f63f5816281a7 0x3ca096c7f30bed 0x25c06340f38002 0x24c07081890742))) (q (q (w 0x4e404d805501ae 0x4e607e80ff01e6 0x7ec158820b03f1 0x4e42fb828f0206) (w 0x3cc338408f811e 0xcc2047c08f0c1e 0x23c32780d1007e 0x23e00480ff031e)) (q (w 0x225c13283d10661 0x3fc04781038276 0x52047c7090012 0x5ec1d383170b2e) (w 0x1ec4af8245029a 0xca00ac08f0102 0x3cc33140018002 0x23c53d824c811f)))))) (q (q (q (q (q (w 0x31c04b89ba811f 0x93404d80e10126 0x5ec0ce80cf00da 0x1af4047826f019a) (w 0x2400a860314f6 0x135c0f24009815e 0x12040998205034e 0x1c0a00ac09b0fea)) (q (w 0x1b22047c67301a6 0x34c00740af81a6 0x3c0438668801f 0x14340578660801f) (w 0x2400a800f011e 0x6fc0d6400f8186 0x4640f0816300da 0x26c00780cd02f6))) (q (q (w 0x28e451d40098012 0x4f444b8895147a 0x822007c03f0066 0xc2c007860f04ca) (w 0x24185824d0012 0x774004830b03c6 0x6b4039811c8013 0xd04296400f8006)) (q (w 0x80c4be848903d2 0x560c480c7012e 0x4ec1e081cd017d 0xa7c024406d811e) (w 0x29c40b9406d80da 0x6e403686db0d7a 0x5e40398093002a 0x2a4058819f01fa)))) (q (q (q (w 0xcc04d8003001e 0x4f400ac00901b2 0x9e41ae81f280db 0xd8431181e6810f) (w 0xa7c47583e707da 0x28c10080310aae 0xeb44b380870152 0x28ec13f8317074e)) (q (w 0x1b444b8895147a 0x2400a80d90066 0x5600a830b049a 0x634018c1310285) (w 0x864013817f028e 0x240168014804f 0x1b6022821c805b 0x6a4089824f0c39))) (q (q (w 0x23e05880a301fe 0x634010828b02b9 0x3fc06c843b011e 0x1bc0a480a90372) (w 0x524036804b0a02 0x28c058816700de 0x54013802d0152 0x81c31340218012)) (q (w 0x1714087818d0286 0x1b6434c8317075a 0x5404080210da2 0x5600480d90066) (w 0x72407280730295 0x2c403880108043 0x232008c0210146 0x240088a7103aa))))) (q (q (q (q (w 0x62a004c0c3002a 0x25c0b840118136 0xcc1188836802b 0x28ec00988970043) (w 0x26c00883d104ca 0x19cc16081928023 0x183a013c02b0bb2 0x184518402d825a)) (q (w 0x12e06484130246 0x12c02a81910269 0x3ac06b404b881a 0x1764135817d006e) (w 0xcc02586610056 0x18609b803f0097 0xc2c03082650275 0x3bc04d80150166))) (q (q (w 0x4f2008c0090022 0x4604d80110a02 0x85c08480690109 0x7ba00ac0cb01c6) (w 0x440718015040a 0xac40b0813a802b 0x7400a84bf0196 0x12c0d540158022)) (q (w 0x7c0e184bd06b2 0x8141118055041a 0x1fc0038277007e 0x85c071801501ce) (w 0xeba003c0090022 0x10403a80eb0f7e 0x33c0c4897b0126 0x2410280c70562)))) (q (q (q (w 0x4600380fd0136 0x9dc062818505a9 0x26c08f81f9033e 0x9c000802c802b) (w 0x4401f80150416 0x5a2000c0070012 0x40a008c0170032 0x1c07f80010616)) (q (w 0x8143f781628003 0x6ea003c11d03ca 0x1f24063401582ae 0x104c11882750f7e) (w 0x1540b481910362 0x32407f809b03ae 0x25f407a8014802f 0x264090810d0302))) (q (q (w 0x20400b807a802b 0x114216807b01f6 0x1fc07e81bf0022 0x67c00a80c7012e) (w 0x6fc06280450022 0x26c00380fd0112 0x18c0dd40078002 0x20c0dd4011809a)) (q (w 0x44141802f019e 0xc2c00080090112 0x522000c0c3000e 0x1e0bc8073008a) (w 0xc00781630162 0x41c4b340038002 0x225c13f8087001f 0x4ec51d8a3d112a))))))) (q (q (q (q (q (q (w 0xc2c00080d90066 0xd6421340118006 0x15d4297847107c2 0x634089858f0c3a) (w 0x3fc06c80330012 0x2600080b10146 0x259a00ac0030279 0x80444b8107031a)) (q (w 0x5451d8a3d112a 0x28c00180d90066 0x4f2001c0010022 0x1cc47a81e50026) (w 0x41038145028e 0x1e00381628023 0x4405180b10012 0x3c400a40098002))) (q (q (w 0x28c05880070012 0x400180110152 0x42a000c1dd0186 0x7d44be400383a2) (w 0x2003c7f50902 0x25432e4001815a 0x4611680008013 0x200ac2330001)) (q (w 0x6c03b4017846e 0x5da00cc147028a 0x6e000814700ce 0x16c200ec17501c5) (w 0x7e13681af03a6 0x28c0bc81751001 0x6a40ad85b68083 0x18e2022c0b10146)))) (q (q (q (w 0x2c4051858f011e 0x1efc41981868097 0xfc01980b7009b 0x1a62030c0c30002) (w 0x8cc2df8697017a 0x180c13485f680c7 0xdc0fe80630b6a 0x2dc030803f0066)) (q (w 0x4fc04540618002 0x18e04481bb041e 0x18c02680a701bd 0x4030803f0066) (w 0x1972026c1dd0186 0x17da030c5bf04fa 0x4ea033c5b504fa 0x17c34e406983ee))) (q (q (w 0x4119865d00db 0x17dc11e860680df 0x19a037c00100de 0xdc0378061002a) (w 0x5605680b7007e 0x19cc01581b30bb1 0x176407c866080c3 0x411980570056)) (q (w 0x1a7402b805e80cf 0x5400080670cba 0x1340528057815a 0x13605680010f3e) (w 0x2d43df823d13b5 0x22404081bb006e 0x2b400a804d007e 0x4ea01bc1dd0002))))) (q (q (q (q (w 0x3e42ec404d834a 0x18c0a9804c80cf 0x15c04481bb016a 0x54000803713aa) (w 0x183c0568050802b 0x542fe803f0186 0x5442a8016802b 0xeb437d4015806e)) (q (w 0x19b42e580178812 0x4bc12e80011066 0x30c3df8001015a 0x85201bc03f0066) (w 0x68401288ed02fe 0x9600a80ed040a 0xdec0fb80c10335 0xcc3df8001004a))) (q (q (w 0xdc061803f015a 0x23b408a8576804b 0x3b40e081a106b2 0x19840ed86730902) (w 0x19742dd86630ce2 0xcc3df80250102 0x30c01f80ad0f3e 0x1e7c09d8001006e)) (q (w 0x2252012c001015a 0x3e51e8a3b001e 0x44ea80ad0276 0x225c0568010806f) (w 0xfc0198025006e 0x20cc00b40258186 0x20cc2e540178002 0x88200bc001002e)))) (q (q (q (w 0x11c00387a501ba 0x424080db014e 0x7140cb81ea800f 0x3040d782b10336) (w 0x5c00380690002 0x2b43cf803f0066 0x543df80250002 0x2842ee40178186)) (q (w 0xde03d815b0bce 0xe8c01b81550b8d 0x86406e805d0176 0xde000801500a6) (w 0x143434b81070d91 0x4ec03d8129096a 0x171a023c0010f3e 0x16fc2e785cb0142))) (q (q (w 0x1efc0128037008e 0x1d7201bc00100f6 0x19340da81c50132 0x4a451a850d06e6) (w 0x54012813b02ca 0x11e01b80010f3e 0x5241cb806b0089 0x66c05c821b028a)) (q (w 0x1c02385c7032e 0x5c01f80ad006e 0x1efc01280150002 0x2a0400040078186) (w 0x5633885bb0102 0x3b412182570381 0x5433680610902 0x1efc00380810ce2)))))) (q (q (q (q (q (w 0x225a003c0250186 0xfc019813b001e 0x2b4000800713aa 0x183a003c1dd0186) (w 0x4ea007c5f70236 0x44405240158222 0x193c00a8000802f 0x4119806c802b)) (q (w 0xde02f8000804b 0x92022c2310361 0x10e2012c0330192 0xd60648001006a) (w 0x122023c0c9006d 0x494330404d8e4a 0xd43d140518cc6 0x410986ed1382))) (q (q (w 0x53c01f80330e4a 0xd600080c3015a 0x199430b82130011 0x40a7803502da) (w 0x4061839f015a 0x1ba402380328013 0x24305803f0cda 0x49a004c1dd015a)) (q (w 0x1a940648183062e 0x433886ed0d92 0x2b4061803f0066 0x45c1e9823a806b) (w 0x19741f787690fc2 0x46c33186610cd2 0x401f8033006a 0x3c00480c3015a)))) (q (q (q (w 0x92004c0090186 0xdc027400f807e 0xfc01980510192 0x540618009015a) (w 0x1e92004c1dd0012 0x424080db0282 0x56056800701d6 0x1972007c0ad001d)) (q (w 0x3c330802b00ce 0xb2007c0090002 0x3ac2ca82110186 0x40078009000e) (w 0x40078111014a 0x34295400983ba 0x2b40de400d8902 0x204064815904fe))) (q (q (w 0x24061895f00f6 0x96c303400f8002 0x7b400789610c06 0x33c061895f001a) (w 0x2403d80810112 0x340078016801b 0x1e0c47f400d8002 0x1eac4858359013e)) (q (w 0x405680b50122 0x2240ee800d00f6 0x3fc07b400f8012 0x19410981d70332) (w 0x1bb434e86e904fe 0x2b4000807b0192 0x3400380e9001e 0x2404481dd0102))))) (q (q (q (q (w 0x1ec0328284802f 0x2ac3d54025832e 0x1c0008017004a 0x2240ee8081001a) (w 0x65c12a40178012 0x3c00b89610c0e 0x774040800d01d2 0x4004803f0112)) (q (w 0x225c09d4009800e 0xf440108012801b 0x44d7816d1476 0x3406180ad0012) (w 0x2b40048001135e 0x8c40568100801b 0x8242fb80010026 0x183c00081110012))) (q (q (w 0x260ee80c3001a 0x160a006c02f000d 0x142ab81c7104e 0x12c41381ce800b) (w 0x1c0008557001f 0x187402a8a7e802f 0x155c41381470aea 0x189c0198007021e)) (q (w 0x140208021904e 0x1c2ab810f007e 0x16ba012c0ad0012 0x2c2f786c904c6) (w 0x30c01f8033020a 0x65405680250002 0x940e5803f0066 0x2410c80ad0002)))) (q (q (q (w 0x9649f88328017 0x28ec0a889c7112d 0x2c09580138026 0x2e05680010186) (w 0x7ea002c005000d 0xecc02480d104fe 0x24002812b0426 0xae056800b0002)) (q (w 0x7444df803d0d2d 0x1e408281950a1a 0x72c01f812b0066 0xac40a80ad0016) (w 0x82005c0010186 0x1401880070aae 0x43c01f80ad0aae 0x8600480070016))) (q (q (w 0x72c3c180a90af9 0x840b584110a26 0x2b4004800b00f6 0x209c04e801c8017) (w 0x43c2ab801d8082 0x26e42974021800e 0x28c089858f0c3a 0x155c10c801b01fe)) (q (w 0x3c0048007021e 0x1c2ab80010042 0x2714183400f8012 0x3b40d087f90e0e) (w 0x2406182190902 0xae49f801e8037 0xa016c56d0091 0x28d2001c79f02e6)))))))) (q (q (q (q (w 0x8140ef402d805a 0xc0548019083e 0x6c01f803300f2 0x3c00580090186) (w 0x30c00980ad0002 0x2b40088001015a 0x10c02280e28007 0x51400c81470172)) (q (w 0x104404080a9032e 0x2b4007800302d6 0x16aa001c0090002 0x2994352400b804a) (w 0x102007c6ed0df6 0x43c0a4814701aa 0x15b40074011800e 0xb5c33640198002))) (q (q (w 0x3ac00580190cba 0xcc05680c30002 0x1c01f801100aa 0x1cca005c0090006) (w 0x103c00a8059065a 0x1c06180ad0016 0xef403e400b8006 0x5620780df00b2)) (q (w 0x2c05680130256 0x1c00180010186 0x84c02680268017 0xc0058001000a) (w 0xb401340058012 0x40958005102a 0xc00580ad0186 0x1fcc3f886ec800b)))) (q (q (q (w 0x1540158211004e 0x1407480210022 0xc00080ad0186 0x4e00580070012) (w 0x7ac3cc81a3004d 0xa04518821100b6 0x30c00b801f0056 0x14074803f0066)) (q (w 0xc0008013015a 0x1600580070012 0x403b82390051 0x167c12c85a68017) (w 0x1772009c5ab10fa 0x57c2f585e714ca 0x1ec009c01300f6 0x4056800701d6))) (q (q (w 0xc061800d0176 0x1c0018015000a 0x155c00e8016801b 0x8a00ac007021e) (w 0x3a009c07b0026 0x354005893f04fe 0x4406180130436 0x2b4003808100f6)) (q (w 0x140068015102a 0x246c14180010012 0xea005c00d0002 0x3400a803902e6) (w 0x76400380e9000a 0x400480030016 0x3ba 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h32 h57 h80 h95 h96 h97 h103 h109 h123 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568059 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1176 u95 95),(R Z2377 u109 109),(R Z3971 u109 109)⟩,⟨Z383,Z1404,Z2781,Z4060⟩,⟨Z621,(R u34 (R u1 Z1668 1) 34),(R u123 Z3099 123),(R Z4166 u57 57)⟩,⟨(R u82 Z902 82),(R (R Z2112 u97 97) u109 109),Z3765,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1214,Z2472,Z3996⟩,⟨(R u65 Z440 65),Z1478,(R u63 Z2815 63),(R Z4110 u103 103)⟩,⟨Z703,(R u98 Z1826 98),Z3222,Z703⟩,⟨Z961,(R u123 Z2206 123),Z3907,Z961⟩⟩,⟨⟨(R u65 Z231 65),Z1274,(R u98 (R u82 Z2583 82) 98),(R Z4022 u103 103)⟩,⟨Z522,(R u32 Z1516 32),(R u123 Z2940 123),(R Z4127 u109 109)⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1936 98),(R u63 Z3265 63),(R (R Z771 u80 80) u95 95)⟩,⟨Z1038,Z2266,Z3929,Z1038⟩⟩,⟨⟨Z318,Z1341,Z2691,(R Z4040 u109 109)⟩,⟨Z550,(R u63 Z1568 63),(R u127 (R u123 Z3045 123) 127),(R Z4148 u57 57)⟩,⟨Z792,Z2020,Z3488,Z792⟩,⟨(R u82 Z1103 82),Z2329,(R Z3951 u109 109),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1181 u95 95) u119 119),(R u63 Z2394 63),Z3976⟩,⟨(R Z400 u80 80),Z1430,Z2788,Z4064⟩,⟨Z645,(R u98 Z1736 98),(R Z3123 u128 128),Z645⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3823,(R u82 Z910 82)⟩⟩,⟨⟨Z175,Z1227,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4004⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R u63 Z2823 63),(R Z4114 u109 109)⟩,⟨Z715,(R u98 Z1839 98),(R (R Z3226 u125 125) u128 128),Z715⟩,⟨(R u18 Z984 18),Z2230,Z3913,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1287,(R (R Z2615 u59 59) u179 179),Z4026⟩,⟨Z531,Z1534,(R u123 Z2953 123),(R Z4131 u109 109)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1944 98),(R u63 Z3269 63),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1057,Z2270,Z3935,Z1057⟩⟩,⟨⟨Z329,(R (R Z1367 u59 59) u155 155),Z2719,Z4044⟩,⟨Z557,(R u63 Z1573 63),(R u127 (R u123 Z3055 123) 127),Z4154⟩,⟨(R u32 Z796 32),Z2052,Z3525,(R u32 Z796 32)⟩,⟨(R u82 Z1115 82),Z2339,Z3956,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1190 32),(R u63 Z2401 63),Z3980⟩,⟨(R Z405 u80 80),Z1447,Z2800,Z4091⟩,⟨Z652,(R u98 Z1742 98),(R u63 Z3138 63),Z652⟩,⟨Z917,(R u98 Z2160 98),Z3895,Z917⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R Z2513 u57 57),(R Z4011 u57 57)⟩,⟨Z489,Z1500,Z2897,Z4118⟩,⟨(R Z721 u80 80),Z1852,(R u63 Z3232 63),(R Z721 u80 80)⟩,⟨(R u82 Z1007 82),Z2242,Z3917,(R u82 Z1007 82)⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2624,Z4030⟩,⟨Z541,Z1546,Z2992,Z4135⟩,⟨Z781,(R Z1979 u167 167),(R u63 (R u32 Z3273 32) 63),Z781⟩,⟨Z1065,Z2283,Z3939,Z1065⟩⟩,⟨⟨Z340,(R u123 Z1383 123),Z2733,Z4048⟩,⟨Z595,(R (R u32 Z1627 32) u160 160),(R u127 (R u123 Z3062 123) 127),Z4158⟩,⟨(R u18 (R u1 Z840 1) 18),Z2056,Z3613,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,Z2345,Z3960,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1200 32),(R Z2458 u176 176),Z3984⟩,⟨(R u1 Z421 1),Z1464,Z2805,(R Z4105 u103 103)⟩,⟨(R Z669 u109 109),Z1764,Z3184,(R Z669 u109 109)⟩,⟨Z948,(R (R Z2191 u59 59) u171 171),Z3900,Z948⟩⟩,⟨⟨(R u1 Z207 1),Z1262,(R Z2539 u97 97),Z4016⟩,⟨Z512,(R u32 Z1504 32),(R (R Z2907 u119 119) u128 128),Z4122⟩,⟨(R Z748 u143 143),Z1877,(R u63 Z3240 63),(R Z748 u143 143)⟩,⟨Z1021,Z2258,Z3922,Z1021⟩⟩,⟨⟨Z309,(R u82 Z1328 82),Z2647,Z4034⟩,⟨Z545,(R u63 (R u32 Z1560 32) 63),Z3004,Z4139⟩,⟨(R u32 Z787 32),Z2011,Z3324,(R u32 Z787 32)⟩,⟨Z1074,Z2296,Z3944,Z1074⟩⟩,⟨⟨(R Z352 u103 103),Z1398,(R (R Z2750 u119 119) u125 125),(R Z4055 u109 109)⟩,⟨(R Z614 u80 80),(R (R u32 Z1631 32) u160 160),(R (R Z3092 u59 59) u188 188),(R Z4162 u57 57)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3665,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1154 u151 151),Z2370,Z3965,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),(R u63 Z2385 63),Z3972⟩,⟨Z386,(R u32 Z1413 32),Z2782,Z4061⟩,⟨Z622,(R u34 (R u1 Z1669 1) 34),(R u123 Z3100 123),Z4167⟩,⟨(R u82 Z906 82),Z2117,Z3771,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R (R Z2482 u111 111) u128 128),(R Z3997 u109 109)⟩,⟨(R u65 Z443 65),Z1481,(R u63 Z2817 63),(R (R Z4111 u57 57) u103 103)⟩,⟨Z704,(R u98 Z1836 98),Z3223,Z704⟩,⟨Z962,Z2223,(R Z3908 u109 109),Z962⟩⟩,⟨⟨(R u65 Z232 65),Z1280,(R u98 (R u82 Z2586 82) 98),Z4023⟩,⟨Z524,Z1525,(R u123 Z2941 123),(R Z4128 u109 109)⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1937 98),(R u63 Z3266 63),(R (R Z772 u80 80) u111 111)⟩,⟨Z1048,Z2267,(R Z3930 u109 109),Z1048⟩⟩,⟨⟨Z319,(R (R Z1363 u59 59) u155 155),Z2692,Z4041⟩,⟨Z551,(R u63 Z1569 63),(R u127 (R u123 Z3049 123) 127),Z4149⟩,⟨(R u32 Z793 32),Z2021,Z3493,(R u32 Z793 32)⟩,⟨(R u82 Z1107 82),Z2331,Z3952,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1182,(R u63 Z2396 63),Z3977⟩,⟨(R Z401 u80 80),(R Z1442 u96 96),Z2793,(R Z4079 u103 103)⟩,⟨Z646,(R u98 Z1737 98),(R u63 Z3126 63),Z646⟩,⟨(R u82 Z912 82),(R u98 Z2154 98),Z3842,(R u82 Z912 82)⟩⟩,⟨⟨Z184,(R Z1229 u96 96),(R (R Z2487 u80 80) u128 128),Z4006⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R u63 Z2824 63),Z4115⟩,⟨(R Z718 u80 80),(R u98 Z1840 98),(R (R Z3227 u125 125) u128 128),(R Z718 u80 80)⟩,⟨(R u82 Z997 82),Z2233,Z3914,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),(R (R Z2616 u59 59) u179 179),Z4027⟩,⟨Z532,Z1535,(R Z2963 u125 125),(R Z4132 u109 109)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1948 98),(R u63 Z3270 63),(R (R Z776 u95 95) u111 111)⟩,⟨Z1058,Z2273,Z3936,Z1058⟩⟩,⟨⟨Z331,(R u123 Z1371 123),(R Z2724 u181 181),Z4045⟩,⟨Z562,(R u32 Z1618 32),(R u127 (R u123 Z3056 123) 127),(R Z4155 u57 57)⟩,⟨(R u32 Z797 32),Z2053,Z3559,(R u32 Z797 32)⟩,⟨(R u82 Z1119 82),Z2341,Z3957,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1191 32),(R u63 Z2402 63),Z3981⟩,⟨Z406,Z1452,Z2801,(R Z4097 u57 57)⟩,⟨Z656,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3139 63),Z656⟩,⟨Z922,(R u98 Z2161 98),Z3896,Z922⟩⟩,⟨⟨(R Z191 u66 66),Z1236,Z2525,(R Z4012 u57 57)⟩,⟨Z497,(R u32 Z1501 32),Z2898,Z4119⟩,⟨(R Z723 u80 80),Z1854,(R u63 Z3234 63),(R Z723 u80 80)⟩,⟨(R u82 Z1009 82),Z2250,Z3918,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),(R u123 Z2629 123),(R Z4031 u57 57)⟩,⟨Z542,(R Z1547 u96 96),Z2997,Z4136⟩,⟨(R u32 Z783 32),(R Z1982 u167 167),(R u63 (R u32 Z3274 32) 63),(R u32 Z783 32)⟩,⟨Z1069,Z2285,Z3940,Z1069⟩⟩,⟨⟨Z343,(R Z1388 u95 95),(R (R Z2747 u119 119) u125 125),Z4049⟩,⟨Z611,(R (R u32 Z1628 32) u160 160),(R u127 (R u123 Z3063 123) 127),(R Z4159 u57 57)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2057,Z3632,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1129,Z2367,Z3962,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1202 32),(R Z2459 u176 176),Z3986⟩,⟨(R u1 Z423 1),(R Z1470 u157 157),(R u63 Z2808 63),(R Z4107 u103 103)⟩,⟨(R Z670 u109 109),Z1780,(R Z3198 u190 190),(R Z670 u109 109)⟩,⟨Z949,(R (R Z2193 u59 59) u171 171),Z3901,Z949⟩⟩,⟨⟨(R u1 Z211 1),Z1267,(R u34 (R u18 Z2551 18) 34),Z4017⟩,⟨Z518,Z1510,(R (R Z2909 u119 119) u128 128),Z4123⟩,⟨(R Z749 u143 143),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u63 Z3245 63),(R Z749 u143 143)⟩,⟨Z1023,Z2261,Z3923,Z1023⟩⟩,⟨⟨Z310,(R u82 Z1329 82),Z2652,Z4036⟩,⟨Z546,(R u63 (R u32 Z1562 32) 63),Z3013,Z4140⟩,⟨(R u32 Z789 32),Z2013,Z3325,(R u32 Z789 32)⟩,⟨Z1076,(R Z2297 u173 173),Z3945,Z1076⟩⟩,⟨⟨Z353,(R u32 Z1399 32),(R (R Z2752 u119 119) u125 125),Z4056⟩,⟨(R Z616 u80 80),(R (R u32 Z1632 32) u160 160),(R (R Z3093 u59 59) u188 188),Z4163⟩,⟨(R u18 Z896 18),Z2065,Z3670,(R u18 Z896 18)⟩,⟨(R Z1155 u151 151),Z2371,Z3967,(R Z1155 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R u63 Z2388 63),Z3974⟩,⟨Z391,Z1423,Z2783,(R Z4062 u57 57)⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),(R u123 Z3105 123),Z628⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3773,(R u82 Z907 82)⟩⟩,⟨⟨Z141,Z1218,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3998 u109 109)⟩,⟨(R u65 Z446 65),Z1490,(R u63 Z2820 63),(R Z4112 u103 103)⟩,⟨Z705,(R u98 Z1837 98),(R (R Z3224 u125 125) u128 128),Z705⟩,⟨Z967,Z2224,Z3909,Z967⟩⟩,⟨⟨(R u65 Z233 65),Z1282,(R u98 (R u82 Z2587 82) 98),(R Z4024 u109 109)⟩,⟨Z528,Z1532,(R u123 Z2942 123),(R Z4129 u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1942 98),(R u63 Z3267 63),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1051,Z2268,Z3931,Z1051⟩⟩,⟨⟨Z320,(R (R Z1364 u59 59) u155 155),Z2697,Z4042⟩,⟨Z555,(R u63 Z1571 63),(R u127 (R u123 Z3050 123) 127),Z4150⟩,⟨(R u32 Z794 32),Z2031,Z3495,(R u32 Z794 32)⟩,⟨(R u82 Z1109 82),Z2332,Z3954,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1184 32),(R u63 Z2398 63),(R Z3978 u57 57)⟩,⟨(R Z403 u80 80),(R Z1443 u96 96),Z2794,Z4081⟩,⟨Z647,(R u98 Z1739 98),(R u63 Z3127 63),Z647⟩,⟨(R u82 Z914 82),(R u98 Z2157 98),Z3854,(R u82 Z914 82)⟩⟩,⟨⟨Z185,(R Z1230 u96 96),Z2488,Z4008⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),(R u63 Z2826 63),Z4116⟩,⟨(R Z719 u80 80),(R u98 Z1841 98),(R Z3228 u125 125),(R Z719 u80 80)⟩,⟨(R u82 Z998 82),Z2235,(R Z3915 u57 57),(R u82 Z998 82)⟩⟩,⟨⟨Z275,(R u18 Z1297 18),(R (R Z2619 u59 59) u179 179),Z4028⟩,⟨Z536,Z1536,Z2965,Z4133⟩,⟨Z779,(R u98 Z1949 98),(R u63 (R u32 Z3271 32) 63),Z779⟩,⟨Z1063,Z2281,(R Z3937 u57 57),Z1063⟩⟩,⟨⟨Z332,(R u123 Z1376 123),(R Z2726 u181 181),Z4046⟩,⟨Z564,(R u32 Z1620 32),(R u127 (R u123 Z3057 123) 127),Z4156⟩,⟨(R u18 (R u1 Z836 1) 18),Z2054,Z3560,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),Z2342,(R Z3958 u57 57),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1197 32),Z2435,Z3982⟩,⟨(R u1 Z417 1),Z1456,Z2802,(R Z4103 u103 103)⟩,⟨Z658,Z1751,(R u63 Z3140 63),Z658⟩,⟨Z934,(R u98 Z2163 98),Z3897,Z934⟩⟩,⟨⟨(R u1 Z205 1),Z1247,(R Z2537 u97 97),Z4013⟩,⟨(R Z509 u66 66),(R u32 Z1502 32),Z2901,Z4120⟩,⟨Z724,Z1866,(R u63 Z3236 63),Z724⟩,⟨(R u82 Z1011 82),Z2254,Z3919,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R u123 Z2635 123),Z4032⟩,⟨Z543,(R Z1552 u96 96),Z2998,Z4137⟩,⟨Z784,(R Z1983 u167 167),Z3317,Z784⟩,⟨Z1070,Z2286,Z3942,Z1070⟩⟩,⟨⟨(R Z348 u103 103),Z1394,(R (R Z2748 u119 119) u125 125),(R Z4053 u103 103)⟩,⟨(R Z612 u80 80),(R (R u32 Z1629 32) u160 160),(R u123 Z3068 123),Z4160⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2059 u103 103),Z3635,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1151 u151 151),Z2368,Z3963,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1211,(R Z2460 u176 176),(R Z3994 u103 103)⟩,⟨(R u65 Z434 65),(R Z1471 u157 157),(R u63 Z2811 63),(R Z4108 u103 103)⟩,⟨Z671,(R (R Z1794 u97 97) u103 103),(R Z3201 u190 190),Z671⟩,⟨Z950,(R (R Z2195 u59 59) u171 171),Z3902,Z950⟩⟩,⟨⟨(R u1 Z213 1),Z1268,(R u34 (R u18 Z2561 18) 34),Z4018⟩,⟨Z519,(R u32 Z1512 32),(R (R Z2910 u119 119) u128 128),(R Z4124 u109 109)⟩,⟨(R Z750 u143 143),(R u34 Z1906 34),(R u63 Z3246 63),(R Z750 u143 143)⟩,⟨Z1025,Z2262,Z3924,Z1025⟩⟩,⟨⟨Z316,(R u82 Z1332 82),Z2679,(R Z4038 u103 103)⟩,⟨Z547,(R u63 (R u32 Z1563 32) 63),Z3015,Z4144⟩,⟨Z790,Z2016,Z3327,Z790⟩,⟨(R u18 Z1081 18),(R Z2299 u173 173),(R Z3949 u103 103),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z377 u136 136),(R u32 Z1400 32),Z2753,Z4058⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1663 1) 34),(R (R Z3094 u59 59) u188 188),Z4164⟩,⟨(R u18 (R Z900 u2 2) 18),Z2077,Z3706,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1158,Z2374,(R Z3969 u103 103),Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1180 u95 95) u119 119),(R u63 Z2390 63),Z3975⟩,⟨Z395,Z1428,Z2787,Z4063⟩,⟨Z634,(R u98 Z1735 98),Z3113,Z634⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3774,(R u82 Z909 82)⟩⟩,⟨⟨Z172,Z1224,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4000⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),(R u63 Z2821 63),(R Z4113 u103 103)⟩,⟨Z706,(R u98 Z1838 98),(R (R Z3225 u125 125) u128 128),Z706⟩,⟨(R u18 Z972 18),Z2229,Z3912,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1285,Z2594,Z4025⟩,⟨Z529,Z1533,Z2947,(R (R Z4130 u57 57) u109 109)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1943 98),(R u63 (R u32 Z3268 32) 63),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1053,Z2269,Z3934,Z1053⟩⟩,⟨⟨Z328,(R (R Z1366 u59 59) u155 155),Z2700,Z4043⟩,⟨Z556,(R u63 Z1572 63),(R u127 (R u123 Z3051 123) 127),Z4153⟩,⟨Z795,Z2051,Z3517,Z795⟩,⟨(R u82 Z1113 82),Z2333,Z3955,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1187 32),(R u63 Z2399 63),Z3979⟩,⟨(R Z404 u80 80),(R Z1445 u96 96),Z2799,(R Z4083 u109 109)⟩,⟨Z650,(R u98 Z1740 98),(R u63 Z3128 63),Z650⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2158 98),Z3866,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z187,(R Z1234 u96 96),(R Z2512 u57 57),Z4010⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),Z2859,Z4117⟩,⟨(R Z720 u80 80),Z1850,(R Z3229 u128 128),(R Z720 u80 80)⟩,⟨(R u82 Z1000 82),Z2240,Z3916,(R u82 Z1000 82)⟩⟩,⟨⟨Z287,(R u18 Z1299 18),(R (R Z2620 u59 59) u179 179),Z4029⟩,⟨Z539,Z1545,(R Z2990 u57 57),Z4134⟩,⟨(R u32 Z780 32),Z1959,(R u63 Z3272 63),(R u32 Z780 32)⟩,⟨Z1064,Z2282,Z3938,Z1064⟩⟩,⟨⟨Z334,Z1381,Z2732,(R Z4047 u57 57)⟩,⟨Z565,(R u32 Z1623 32),(R u127 (R u123 Z3061 123) 127),Z4157⟩,⟨(R u18 (R u1 Z838 1) 18),Z2055,Z3602,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),Z2343,Z3959,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1199 32),(R Z2456 u176 176),Z3983⟩,⟨(R u1 Z420 1),Z1457,Z2804,(R (R Z4104 u103 103) u109 109)⟩,⟨(R Z666 u109 109),Z1763,Z3177,(R Z666 u109 109)⟩,⟨Z935,Z2170,Z3899,Z935⟩⟩,⟨⟨(R u1 Z206 1),(R Z1260 u57 57),(R Z2538 u97 97),Z4014⟩,⟨(R Z510 u66 66),(R u32 Z1503 32),(R (R Z2906 u119 119) u128 128),(R Z4121 u57 57)⟩,⟨(R Z747 u143 143),Z1867,(R u63 Z3238 63),(R Z747 u143 143)⟩,⟨(R u82 Z1012 82),Z2256,Z3921,(R u82 Z1012 82)⟩⟩,⟨⟨Z308,(R u82 Z1325 82),(R Z2643 u119 119),Z4033⟩,⟨Z544,(R u63 (R u32 Z1557 32) 63),Z3003,(R Z4138 u57 57)⟩,⟨(R u32 Z785 32),(R Z1984 u167 167),Z3318,(R u32 Z785 32)⟩,⟨Z1072,Z2295,Z3943,Z1072⟩⟩,⟨⟨(R Z349 u103 103),(R u32 Z1395 32),(R Z2749 u119 119),Z4054⟩,⟨(R Z613 u80 80),(R (R u32 Z1630 32) u160 160),Z3071,Z4161⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2060 u103 103),Z3639,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1153 u151 151),Z2369,Z3964,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1212,(R Z2461 u176 176),Z3995⟩,⟨(R u65 Z437 65),(R Z1473 u157 157),(R u63 Z2814 63),(R Z4109 u103 103)⟩,⟨Z702,Z1799,Z3221,Z702⟩,⟨Z960,(R (R Z2196 u59 59) u171 171),(R Z3906 u103 103),Z960⟩⟩,⟨⟨(R u65 Z225 65),Z1273,(R u98 (R u82 Z2577 82) 98),Z4020⟩,⟨Z521,(R u32 Z1513 32),(R Z2911 u128 128),(R Z4126 u109 109)⟩,⟨Z761,(R u98 Z1932 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z761⟩,⟨Z1037,Z2265,(R Z3928 u103 103),Z1037⟩⟩,⟨⟨Z317,Z1337,Z2680,Z4039⟩,⟨Z548,(R u63 Z1566 63),Z3017,(R Z4147 u57 57)⟩,⟨(R u32 Z791 32),Z2019,Z3422,(R u32 Z791 32)⟩,⟨(R u18 Z1093 18),(R Z2300 u173 173),Z3950,(R u18 Z1093 18)⟩⟩,⟨⟨(R Z378 u136 136),(R u32 Z1401 32),Z2755,Z4059⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R Z3096 u59 59) u188 188),(R Z4165 u57 57)⟩,⟨(R u82 Z901 82),(R Z2089 u57 57),Z3756,(R u82 Z901 82)⟩,⟨Z1167,Z2375,Z3970,Z1167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
