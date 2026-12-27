import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2569185 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14832738507) (lf 3244363) (lf 9518817198302440800262)) (node (lf 118207768879239) (lf 119311441764505) (lf 95667712540696) (lf 118207768879239)) (node (lf 129205167022219) (lf 136355549880520) (lf 138550679928886) (lf 129205167022219)) (node (lf 3959840795) (lf 66528306077753) (lf 3959840795) (lf 3959840795))) (node (node (lf 84122371432583) (lf 53331750412305) (lf 3244381) (lf 84122371432583)) (node (lf 12550643867) (lf 122060556353738) (lf 102265050841116) (lf 12550643867)) (node (lf 62126769446959) (lf 68727060930637) (lf 126456722931776) (lf 62126769446959)) (node (lf 139101174472861) (lf 2072701) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 43433863667727) (lf 6241820755) (lf 3342701) (lf 43433863667727)) (node (lf 2080612369) (lf 139103053652125) (lf 639006) (lf 2080612369)) (node (lf 1548467) (lf 1657386792527921232) (lf 16107044960) (lf 1548467)) (node (lf 1745101) (lf 3350935) (lf 1745101) (lf 1745101))) (node (node (lf 14161436819) (lf 122610110882003) (lf 3506553) (lf 14161436819)) (node (lf 352291) (lf 1612345298024710182) (lf 11677581358) (lf 352291)) (node (lf 100617260679318) (lf 134156727894194) (lf 100617260679318) (lf 100617260679318)) (node (lf 13490512009) (lf 3457327) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 9799024774) (lf 15906513101) (lf 3440975) (lf 9799024774)) (node (lf 828746454143238280) (lf 136903762026649) (lf 10201096216) (lf 828746454143238280)) (node (lf 1433647) (lf 7181459531) (lf 12483035194) (lf 1433647)) (node (lf 103366643826842) (lf 1693419987324829752) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10403029131) (lf 1728595) (lf 3473761) (lf 10403029131)) (node (lf 86322065875085) (lf 122059885199514) (lf 117658213859356) (lf 86322065875085)) (node (lf 1466419) (lf 132507057873101) (lf 136352327729216) (lf 1466419)) (node (lf 106115490054320) (lf 14020088509751603462204) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 97316510998665) (lf 14832804051) (lf 3441009) (lf 97316510998665)) (node (lf 4362330137) (lf 1859683) (lf 15435874334) (lf 4362330137)) (node (lf 1515669) (lf 1085498367919587536) (lf 16912449637) (lf 1515669)) (node (lf 56630151028807) (lf 3547567) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 10537345173) (lf 999917878962077846) (lf 3383707) (lf 10537345173)) (node (lf 1315106069726691362) (lf 1071984270166769830) (lf 126455514972206) (lf 1315106069726691362)) (node (lf 66524279136281) (lf 2007157) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638143177) (lf 3359031) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 11208302727) (lf 1504246261309063238) (lf 3277139) (lf 11208302727)) (node (lf 972878684850667656) (lf 14967087315) (lf 126454038577176) (lf 972878684850667656)) (node (lf 1360112928808026126) (lf 130307900137643) (lf 133053390143546) (lf 1360112928808026126)) (node (lf 12953559227) (lf 136905573990584) (lf 12953559227) (lf 12953559227))) (node (node (lf 11476885643) (lf 118211795902611) (lf 3162467) (lf 11476885643)) (node (lf 846763051944411276) (lf 68725987057693) (lf 133051376877596) (lf 846763051944411276)) (node (lf 12550824083) (lf 138554573168844) (lf 15704342606) (lf 12550824083)) (node (lf 12953518256) (lf 139104597410012) (lf 12953518256) (lf 12953518256))) (node (node (lf 3422740499) (lf 16443449557) (lf 3539313) (lf 3422740499)) (node (lf 6510092319) (lf 16242229475) (lf 16643981342) (lf 6510092319)) (node (lf 1499191) (lf 1990771) (lf 133057014022256) (lf 1499191)) (node (lf 127007083520135) (lf 3473695) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 47830836387863) (lf 53332287348809) (lf 95667175669776) (lf 47830836387863)) (node (lf 127005875298439) (lf 62129454243913) (lf 136351119769646) (lf 127005875298439)) (node (lf 106115288719513) (lf 136905641320661) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772262603) (lf 3522871) (lf 15772262603) (lf 15772262603)))) (node (node (node (lf 13355835527) (lf 1712209) (lf 3424599) (lf 13355835527)) (node (lf 102814874558611) (lf 14832722075) (lf 138548666662936) (lf 102814874558611)) (node (lf 1450033) (lf 1071986469458690250) (lf 12885540928) (lf 1450033)) (node (lf 16980091067) (lf 1024059) (lf 16980091067) (lf 16980091067))) (node (node (lf 112710479126669) (lf 133605092909203) (lf 3457383) (lf 112710479126669)) (node (lf 990895282651824268) (lf 16980353229) (lf 12214255646) (lf 990895282651824268)) (node (lf 133603213631667) (lf 16040943847) (lf 133055269191766) (lf 133603213631667)) (node (lf 696397) (lf 1958111) (lf 696397) (lf 696397))) (node (node (lf 12013723795) (lf 1540279456911474758) (lf 3375481) (lf 12013723795)) (node (lf 6510092317) (lf 1892455) (lf 100067235512366) (lf 6510092317)) (node (lf 1396146124410372118) (lf 13651113095330339110962) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1646665) (lf 3326251) (lf 1646665) (lf 1646665))) (node (node (lf 47832446984199) (lf 66526426865689) (lf 133050571571216) (lf 47832446984199)) (node (lf 1400875) (lf 136904835915977) (lf 12214452278) (lf 1400875)) (node (lf 16711622809) (lf 16443662549) (lf 16711622809) (lf 16711622809)) (node (lf 6241755211) (lf 3227973) (lf 6241755211) (lf 6241755211))))) (node (node (node (node (lf 1138823) (lf 15906480331) (lf 3293515) (lf 1138823)) (node (lf 118209782145171) (lf 136903762043081) (lf 100065759117336) (lf 118209782145171)) (node (lf 102266259726474) (lf 1925227) (lf 105565599039546) (lf 102266259726474)) (node (lf 3959775259) (lf 1693419988130267224) (lf 3959775259) (lf 3959775259))) (node (node (lf 110511187435657) (lf 62128917192777) (lf 3318163) (lf 110511187435657)) (node (lf 12550627475) (lf 122060556353690) (lf 105563585773596) (lf 12550627475)) (node (lf 106114751783057) (lf 68727060930605) (lf 128655746220096) (lf 106114751783057)) (node (lf 16980091037) (lf 8389566557) (lf 16980091037) (lf 16980091037))) (node (node (lf 81604190059559036492267526) (lf 7852433491) (lf 3285391) (lf 81604190059559036492267526)) (node (lf 4362330141) (lf 1135028616360984732) (lf 14362001438) (lf 4362330141)) (node (lf 1466517) (lf 1657386792527921200) (lf 16241279072) (lf 1466517)) (node (lf 14228750536) (lf 3449251) (lf 14228750536) (lf 14228750536))) (node (node (lf 7748434236364146507923) (lf 119311441748167) (lf 3187075) (lf 7748434236364146507923)) (node (lf 417827) (lf 131407143526567) (lf 117659421818926) (lf 417827)) (node (lf 1515577) (lf 134156727763122) (lf 1515577) (lf 1515577)) (node (lf 14564335817) (lf 3506479) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1543626759) (lf 15906611405) (lf 3457359) (lf 1543626759)) (node (lf 972861642219094152) (lf 136903761928345) (lf 10201186328) (lf 972861642219094152)) (node (lf 1360113478899417126) (lf 131407546245291) (lf 126456320278586) (lf 1360113478899417126)) (node (lf 103366643761306) (lf 136904835801273) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 11476770955) (lf 47834460741651) (lf 3490145) (lf 11476770955)) (node (lf 103914386186381) (lf 1810525) (lf 10469769244) (lf 103914386186381)) (node (lf 11289920815357025861650) (lf 139104127639757) (lf 138551351017536) (lf 11289920815357025861650)) (node (lf 106115490054320) (lf 139104664527069) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 936828446616682632) (lf 16443416787) (lf 3457393) (lf 936828446616682632)) (node (lf 6509813785) (lf 106994141370980030466244642) (lf 15704342558) (lf 6509813785)) (node (lf 2007225) (lf 1085498367919587504) (lf 138553901154406) (lf 2007225)) (node (lf 56630687948871) (lf 3293455) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1237015) (lf 999917328870719638) (lf 83572547584016) (lf 1237015)) (node (lf 1368103) (lf 1071983720075411622) (lf 128654538260526) (lf 1368103)) (node (lf 12953526455) (lf 68727597867093) (lf 12953526455) (lf 12953526455)) (node (lf 15638012041) (lf 3424567) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 13355786375) (lf 1504246261309063182) (lf 3293523) (lf 13355786375)) (node (lf 972878684850651272) (lf 14967087307) (lf 128653061865496) (lf 972878684850651272)) (node (lf 97318524510375) (lf 131407411962059) (lf 136351925076026) (lf 97318524510375)) (node (lf 106115557187741) (lf 136904768684216) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 13624369291) (lf 16309199059) (lf 3309923) (lf 13624369291)) (node (lf 990895282651873428) (lf 12839492372788570325020) (lf 138548935098396) (lf 990895282651873428)) (node (lf 16308986035) (lf 16175194347) (lf 16241279054) (lf 16308986035)) (node (lf 614467) (lf 139104597409980) (lf 614467) (lf 614467))) (node (node (lf 5570224147) (lf 16443482325) (lf 3391859) (lf 5570224147)) (node (lf 4362313753) (lf 827491) (lf 16912449566) (lf 4362313753)) (node (lf 1396146674501828646) (lf 7852679267) (lf 138554572243056) (lf 1396146674501828646)) (node (lf 127008023044231) (lf 3490079) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 47832447000599) (lf 66526963769431) (lf 102264245534736) (lf 47832447000599)) (node (lf 100067236438150) (lf 66528037642281) (lf 138550143057966) (lf 100067236438150)) (node (lf 136901614297241) (lf 16712114419) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772246155) (lf 3350935) (lf 15772246155) (lf 15772246155)))) (node (node (node (lf 11208417415) (lf 53331750412365) (lf 3473751) (lf 11208417415)) (node (lf 10537361555) (lf 14967005387) (lf 10469228572) (lf 10537361555)) (node (lf 62125695688749) (lf 1071986469458690218) (lf 117660629778496) (lf 62125695688749)) (node (lf 139100906021021) (lf 942187) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 112159850864778) (lf 16309182611) (lf 3506535) (lf 112159850864778)) (node (lf 2080595983) (lf 14832738461) (lf 12482723870) (lf 2080595983)) (node (lf 133603213598867) (lf 16040943791) (lf 138552827412566) (lf 133603213598867)) (node (lf 11953940565911115726914) (lf 1949918) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 14161207443) (lf 1540279456911474710) (lf 3424633) (lf 14161207443)) (node (lf 6509764625) (lf 1612345848116297798) (lf 102266258800686) (lf 6509764625)) (node (lf 101167352135846) (lf 134706483716307) (lf 101167352135846) (lf 101167352135846)) (node (lf 14027399367) (lf 3359023) (lf 14027399367) (lf 14027399367))) (node (node (lf 100615582834835) (lf 66526963769417) (lf 138548129792016) (lf 100615582834835)) (node (lf 90068884532266470469812234) (lf 136905372803273) (lf 117659958689846) (lf 90068884532266470469812234)) (node (lf 136902151184537) (lf 16980582645) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315497035) (lf 3260741) (lf 7315497035) (lf 7315497035))))) (node (node (node (node (lf 1204359) (lf 13758980237) (lf 3342667) (lf 1204359)) (node (lf 118209782145159) (lf 119311441666201) (lf 102264782405656) (lf 118209782145159)) (node (lf 128654538793098) (lf 7315742819) (lf 12482887738) (lf 128654538793098)) (node (lf 102816351084699) (lf 1693419988130267192) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 5033287691) (lf 132505178579089) (lf 3375457) (lf 5033287691)) (node (lf 12550627467) (lf 122060556288154) (lf 10469531676) (lf 12550627467)) (node (lf 132504104607919) (lf 110016824868412175078228012) (lf 131954281152576) (lf 132504104607919)) (node (lf 1581121) (lf 8389501021) (lf 1581121) (lf 1581121))) (node (node (lf 3288473615) (lf 6241853525) (lf 3375473) (lf 3288473615)) (node (lf 6509813789) (lf 1827031) (lf 786462) (lf 6509813789)) (node (lf 2007219) (lf 1657386792527724592) (lf 16643981408) (lf 2007219)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279))) (node (node (lf 86321931657363) (lf 999917878962176198) (lf 3391869) (lf 86321931657363)) (node (lf 811043) (lf 1071984270166999238) (lf 11677728814) (lf 811043)) (node (lf 66524816023607) (lf 1099011914909499570) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638077641) (lf 3522863) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 2617368583) (lf 14832738445) (lf 3490127) (lf 2617368583)) (node (lf 972878684850667668) (lf 1117012018962530504) (lf 117657945423896) (lf 972878684850667668)) (node (lf 1360113478899417102) (lf 130307900334283) (lf 128655343566906) (lf 1360113478899417102)) (node (lf 102816283967642) (lf 136905574121688) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10403045515) (lf 12470512450370236071954) (lf 3514795) (lf 10403045515)) (node (lf 103914386137229) (lf 68725987057749) (lf 126454307012636) (lf 103914386137229)) (node (lf 12550856883) (lf 139104396091597) (lf 786499) (lf 12550856883)) (node (lf 12953551032) (lf 139104664395965) (lf 12953551032) (lf 12953551032))) (node (node (lf 936845489248256140) (lf 14295916693) (lf 3482023) (lf 936845489248256140)) (node (lf 4362330129) (lf 133606435250403) (lf 16107044894) (lf 4362330129)) (node (lf 2007229) (lf 1085498367919390896) (lf 133056611369066) (lf 2007229)) (node (lf 127008023060679) (lf 3359007) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 47830433718291) (lf 1777753) (lf 85771570872336) (lf 47830433718291)) (node (lf 56628540203047) (lf 1908841) (lf 131953073193006) (lf 56628540203047)) (node (lf 12416639129) (lf 13724936101522781798484) (lf 12416639129) (lf 12416639129)) (node (lf 1663051) (lf 3473719) (lf 1663051) (lf 1663051)))) (node (node (node (lf 10134610055) (lf 1504246261309030414) (lf 3342675) (lf 10134610055)) (node (lf 1269787) (lf 14967087259) (lf 131951596797976) (lf 1269787)) (node (lf 1071953480082866342) (lf 131407411962027) (lf 138550948364346) (lf 1071953480082866342)) (node (lf 139101174472891) (lf 1024115) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13624500363) (lf 16309215443) (lf 3359079) (lf 13624500363)) (node (lf 990895282651873420) (lf 16980353237) (lf 286750) (lf 990895282651873420)) (node (lf 16308920467) (lf 16175194343) (lf 16912449614) (lf 16308920467)) (node (lf 680003) (lf 139104597278908) (lf 680003) (lf 680003))) (node (node (lf 5570453523) (lf 16443416725) (lf 3342709) (lf 5570453523)) (node (lf 6509797401) (lf 893029) (lf 11677319203) (lf 6509797401)) (node (lf 1396146674501828630) (lf 7852679219) (lf 138554706460786) (lf 1396146674501828630)) (node (lf 117661167575174) (lf 3309861) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 47832446984211) (lf 53332287348761) (lf 105562780467216) (lf 47832446984211)) (node (lf 126455515504774) (lf 136905372803303) (lf 102266795671606) (lf 126455515504774)) (node (lf 12953526425) (lf 139104664576213) (lf 12953526425) (lf 12953526425)) (node (lf 128656552321162) (lf 3547567) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 13355901063) (lf 62127843434573) (lf 3490135) (lf 13355901063)) (node (lf 102814874558603) (lf 14967005339) (lf 95667980976156) (lf 102814874558603)) (node (lf 62125695688745) (lf 1071985919098699946) (lf 12885688384) (lf 62125695688745)) (node (lf 12953559197) (lf 942139) (lf 12953559197) (lf 12953559197))) (node (node (lf 1171471) (lf 1089988771796639890) (lf 3539303) (lf 1171471)) (node (lf 1288046537603203086) (lf 16980353181) (lf 12885426206) (lf 1288046537603203086)) (node (lf 1089973376620322962) (lf 16040911023) (lf 15435874400) (lf 1089973376620322962)) (node (lf 1679561) (lf 3293443) (lf 1679561) (lf 1679561))) (node (node (lf 12013756563) (lf 1540279456911376406) (lf 3449251) (lf 12013756563)) (node (lf 6510092313) (lf 1612345848116297766) (lf 105564793733166) (lf 6510092313)) (node (lf 101167352135830) (lf 134706483585203) (lf 101167352135830) (lf 101167352135830)) (node (lf 14564270279) (lf 3408175) (lf 14564270279) (lf 14564270279))) (node (node (lf 118207768879251) (lf 66526963769369) (lf 85772107743256) (lf 118207768879251)) (node (lf 129205167055019) (lf 131957033582792) (lf 12214599734) (lf 129205167055019)) (node (lf 1531963) (lf 16712114389) (lf 1531963) (lf 1531963)) (node (lf 6241787981) (lf 3293509) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 1204363) (lf 14832771277) (lf 3359055) (lf 1204363)) (node (lf 3825410071) (lf 136903762043033) (lf 105563317338136) (lf 3825410071)) (node (lf 7315267629) (lf 7315742795) (lf 117660227125306) (lf 7315267629)) (node (lf 103366643826858) (lf 1693419988130136120) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 5033517067) (lf 132505178546321) (lf 3440993) (lf 5033517067)) (node (lf 837755303000948874) (lf 120960373571738) (lf 10469621788) (lf 837755303000948874)) (node (lf 132504104607889) (lf 139104396091627) (lf 133053792796736) (lf 132504104607889)) (node (lf 106115557171377) (lf 68727329366109) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 97316511015053) (lf 14564368595) (lf 3408241) (lf 97316511015053)) (node (lf 2080579601) (lf 1585320401323098192) (lf 827422) (lf 2080579601)) (node (lf 1548473) (lf 1657386792259289136) (lf 16912449632) (lf 1548473)) (node (lf 47834058006599) (lf 3514795) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 117108257235091) (lf 999917878962176150) (lf 3416479) (lf 117108257235091)) (node (lf 827437) (lf 1071984270166999206) (lf 11677769774) (lf 827437)) (node (lf 66524279136297) (lf 133605831098546) (lf 66524279136297) (lf 66524279136297)) (node (lf 14027399305) (lf 3309875) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 10134560903) (lf 15906480269) (lf 3539279) (lf 10134560903)) (node (lf 7969822186296669536392) (lf 977398781112287384) (lf 10201333784) (lf 7969822186296669536392)) (node (lf 1360113478899384334) (lf 130307900334251) (lf 131953878499386) (lf 1360113478899384334)) (node (lf 1548349) (lf 136905574121656) (lf 1548349) (lf 1548349))) (node (node (lf 11476787339) (lf 14430150867) (lf 3539297) (lf 11476787339)) (node (lf 121508719730829) (lf 68725987057741) (lf 128653330300956) (lf 121508719730829)) (node (lf 16308953267) (lf 131957302051020) (lf 786510) (lf 16308953267)) (node (lf 12953551024) (lf 139104127525053) (lf 12953551024) (lf 12953551024))) (node (node (lf 936845489248256136) (lf 14832836821) (lf 3506545) (lf 936845489248256136)) (node (lf 6509813777) (lf 15705358563) (lf 16241279006) (lf 6509813777)) (node (lf 1098981675520901268) (lf 1085498367650955440) (lf 138554169589866) (lf 1098981675520901268)) (node (lf 118210990497927) (lf 3440927) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 30238650343447) (lf 53332287348821) (lf 9663922192) (lf 30238650343447)) (node (lf 127005338427527) (lf 66528037642343) (lf 133052584837166) (lf 127005338427527)) (node (lf 16711622839) (lf 139104933028083) (lf 16711622839) (lf 16711622839)) (node (lf 12175328511995280900106) (lf 3506487) (lf 12175328511995280900106) (lf 12175328511995280900106)))) (node (node (node (lf 11208351879) (lf 1504245711217672206) (lf 3359063) (lf 11208351879)) (node (lf 32437673631771) (lf 14832787659) (lf 133051108442136) (lf 32437673631771)) (node (lf 1071953480082866318) (lf 129207851638955) (lf 12885450816) (lf 1071953480082866318)) (node (lf 12685107357) (lf 1024107) (lf 12685107357) (lf 12685107357))) (node (node (lf 86321394720907) (lf 14430134419) (lf 3424615) (lf 86321394720907)) (node (lf 8117414155484147122316) (lf 14832803997) (lf 11677319198) (lf 8117414155484147122316)) (node (lf 102816619585683) (lf 16175194287) (lf 14362083414) (lf 102816619585683)) (node (lf 811075) (lf 139104060407996) (lf 811075) (lf 811075))) (node (node (lf 10403111059) (lf 1761367) (lf 3252619) (lf 10403111059)) (node (lf 6509797393) (lf 958565) (lf 16912449571) (lf 6509797393)) (node (lf 1396146674501730326) (lf 63228563054643) (lf 138555109113976) (lf 1396146674501730326)) (node (lf 126457260597382) (lf 3326245) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 47832447049751) (lf 66526963769429) (lf 9664462864) (lf 47832447049751)) (node (lf 3825606697) (lf 132506789404873) (lf 105565330604086) (lf 3825606697)) (node (lf 16711688377) (lf 16980549875) (lf 16711688377) (lf 16711688377)) (node (lf 1679437) (lf 3178821) (lf 1679437) (lf 1679437)))) (node (node (node (lf 13356032135) (lf 62128917192783) (lf 3539287) (lf 13356032135)) (node (lf 10537361547) (lf 14161633435) (lf 100066027552796) (lf 10537361547)) (node (lf 35737416622097) (lf 1941613) (lf 12885729344) (lf 35737416622097)) (node (lf 16980123837) (lf 876603) (lf 16980123837) (lf 16980123837))) (node (node (lf 43433863536651) (lf 1744981) (lf 3244397) (lf 43433863536651)) (node (lf 2080612377) (lf 139103053717661) (lf 548894) (lf 2080612377)) (node (lf 1515699) (lf 1974385) (lf 15704342624) (lf 1515699)) (node (lf 1745097) (lf 3326211) (lf 1745097) (lf 1745097))) (node (node (lf 14161240211) (lf 1540278906820018198) (lf 3473785) (lf 14161240211)) (node (lf 6510092305) (lf 1612345848116068390) (lf 11677491246) (lf 6510092305)) (node (lf 101167352037526) (lf 134156727894226) (lf 101167352037526) (lf 101167352037526)) (node (lf 15638012103) (lf 3440943) (lf 15638012103) (lf 15638012103))) (node (node (lf 100615582834823) (lf 136903762043093) (lf 10200793112) (lf 100615582834823)) (node (lf 129204361715851) (lf 136355080093896) (lf 126456051843126) (lf 129204361715851)) (node (lf 3959840811) (lf 1135043461982863572) (lf 3959840811) (lf 3959840811)) (node (lf 14027432139) (lf 3162443) (lf 14027432139) (lf 14027432139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc922acc23504c9 0x87c10842d585aa 0x15760f181c28ab7 0xf322afc4690869) (w 0x11741ef43cd88d2 0x158e22e845a8ac3 0x116e22d845d0891 0x70a2b2c2cd05c9)) (q (w 0x11a41ed4567850a 0x15a6177838287b7 0x11622b5c46908b1 0x15a416d856d8abe) (w 0xf1421c456f85de 0x15ce23484448ae3 0xc941fc8457087d 0x3b408543258376))) (q (q (w 0x15d61ad8318887f 0xf422bbc139030d 0x9a22bcc3e1089a 0x33423b457b8102) (w 0x4ec00440cd81a2 0x15f60b281528277 0x47608e82f30685 0xd22179c5730869)) (q (w 0x68405a457f864e 0x160e1b783628b03 0x134a2c2c3270631 0x10aa2c3c4bd0342) (w 0x11342054589885a 0x1036216840c8b17 0xf0c1f5458d87c6 0x26c04f80088787)))) (q (q (q (w 0xa0614085668b1f 0xfa21f0c3c507c1 0xf1c1f743e988d2 0x159e22e8418878f) (w 0x11642c8c469082d 0xf4c1e381588b27 0xf261e483e487a7 0x85412e85670811)) (q (w 0x165615c81c287cb 0x11922cbc5910849 0xfdc0dd446588ce 0x3a41e083d68b33) (w 0xf5e02d82a28783 0xe422cdc36f0721 0xc40c3459d86e6 0x4940d5459f8312))) (q (q (w 0x168e166831a8b43 0xe322d2c469080d 0x15c420d45a786de 0xfae2b083ea8b53) (w 0x14622b0c45d0811 0x12b21f2c51b07ca 0x16ae28584c9012e 0x16b60c8812d030d)) (q (w 0x16be03d813702b9 0x13c21e2c3c50895 0x622225c4e304e6 0x4422d8c13f028e) (w 0x9f41c345b387d6 0x114e23384528b6b 0xb82233c1690b69 0xcc18e45b581da))))) (q (q (q (q (w 0xc9c18d45b78062 0x15ce2b984068b73 0xec22ddc3690761 0x59425e45bd864e) (w 0x165615a85948b7f 0x8dc15445c18542 0x28c15145c38146 0xedc0a683b08b8b)) (q (w 0x172617682da8b8f 0xed21ffc46307fd 0x164422245cb832a 0x173e11a82a88b9b) (w 0x70a2e8c45d086d 0x15ac20345d3849e 0xbfe17f83488ad7 0xe4a085c3eb0215))) (q (q (w 0xe322eac38d0296 0x3d40b045d785fa 0x6c40a381ae8bb3 0x17760a081ac8bb7) (w 0x177e19e833b059d 0xe3a2f0c13902c1 0x4e40c645e385da 0x179e12883b08bcb)) (q (w 0x113a2f4c1dd03a9 0xa042bd45eb885a 0x168e19c85a28af7 0xd7c101830d065d) (w 0x80415145ed8762 0x4e41b342018552 0x17be0a383908553 0x17c60a2814d030d)))) (q (q (q (w 0x10aa2f9c32b0631 0x4e41b045eb8bd6 0xbc411183408beb 0xbc61bc835e8447) (w 0xe421e3c3c70839 0x31424e45f7827e 0x12dc2fdc2b70bf3 0xd022fec2a709ca)) (q (w 0x1dc25b45ff843e 0x180e06584b68c03 0x12dc062858f0939 0x17922c7c5fd09ca) (w 0xe6427945fd8202 0x181626d82a7056a 0x1202301c6030901 0x2dc24e46078196))) (q (q (w 0x163e0f9858e816f 0x4ec1b3830f0319 0xe6426d430f8c0a 0xdd427980a30c0b) (w 0x24187805d06c6 0x4ec302430f8b1e 0xd7c1ba84f306ce 0xc3e2c7830f061a)) (q (w 0xd8a046c08d0901 0x84044458f825e 0x182e05085f88c13 0x5d4306c1a10359) (w 0xe6424084dd09e6 0x136c05380cb01a2 0x12dc2fd82a70c16 0xc3c27280050006)))))) (q (q (q (q (q (w 0x29c18682f0814f 0xc3e164831c814f 0xbce1a082f305b5 0x10722fdc2ef043e) (w 0x5d40d8441d885a 0x18460eb82648c1f 0xbbc2b4845b0681 0xfc222dc4e909da)) (q (w 0x7413343f187ea 0x18040aa43f584ca 0x13b410f845a8c27 0x974226841a88b7) (w 0xd042f582c68c2b 0x185e0c281028bd7 0x11c2308c3f50c21 0xf40228119009a))) (q (q (w 0x57400d80f4807b 0x185421c404582b6 0x18560188616809b 0x136c30bc0a10939) (w 0x12dc2728399018a 0x186e1b983628c33 0x82c1018619054d 0x29c0e1832b09e6)) (q (w 0xd7c0a28366814f 0x96230ec2cd0c33 0x87c0e583410b9a 0x21e043808c8b9b) (w 0x10241a2803d0429 0x1064234845d088a 0xf610f8259082e 0x23613683730bad)))) (q (q (q (w 0xc7c27081cb007a 0x13b427480a70452 0x70c104820f0652 0x29c11a84e30466) (w 0x1734270441789ca 0x105c278844b05de 0x138c0e1832909da 0xc7c27282350466)) (q (w 0x105e27480a70452 0x6ec218846307ed 0x106611981c287ef 0x183a218c2ef05b5) (w 0x13742388481024e 0x117606880cf0196 0xd8220cc3290831 0xed2231c373025e))) (q (q (w 0x91c12485cd8bde 0x926195836f0386 0x82c18e86150549 0xb3411981c30406) (w 0xfe40dd45ef8672 0x18561b9836087f3 0x105c16680a70bde 0x50c0a080b68bdf)) (q (w 0x17ac1b982b106c2 0xf40e282e505da 0xce41668229063e 0x29c12484f3082e) (w 0x5e424040b7843e 0x9b413a859d0493 0x1384104820f016e 0xa4427181c309ca))))) (q (q (q (q (w 0x17bc14e82350466 0x75205bc4ed014e 0x17be17282e7003e 0x138230fc30105c9) (w 0x70c104820f007a 0x8d411984e30896 0x13b40538229063e 0xce405b861f038a)) (q (w 0x10642728417059a 0xdbc1d8403d814e 0x2403e8602814f 0x82606a8480816f) (w 0xaec24e8611050e 0x13940e181f10542 0x31425b4417858a 0x18862ca80a68833))) (q (q (w 0xdcc2c7462389e6 0x9742cb82c68b1f 0xa9a046c08d0b2f 0x23415582b10c2e) (w 0x87c03b839909b6 0x23627481cb09da 0x136430281390c35 0x139427084b7011a)) (q (w 0x105c27181c303e2 0x6ea046c03d0c46 0xb6c21181c907fa 0xd7c07482c907aa) (w 0xd1c1b4836b01ee 0x10ec22785690712 0xc8c215842d08c2 0x87c17785eb058e)))) (q (q (q (w 0xaac0f882a081d3 0x1384308826d01d2 0x139c26a84df09ca 0x13b40e181f709d2) (w 0x3a20e4c08d09e2 0xaac27284e10896 0x137c0e481f10542 0x7dc27484e709aa)) (q (w 0x23427884ed0386 0x15a415585ba8393 0xac62128459058e 0x72427981f10b81) (w 0x41c19241c98386 0xd041a3827b04ee 0x139c26f84450562 0xb1a13bc4f305de))) (q (q (w 0x11a42128277074e 0xb6c2fd856f086a 0x112c16481cb043e 0x7c4272831909c2) (w 0x7241dc82c509c6 0x13b404684f105de 0x7dc274803d0606 0x8941a6408d8386)) (q (w 0x99c03e84808393 0xeca13bc26d04fa 0xdbc1b1827b8282 0xd8c09986048563) (w 0xac615884f306e6 0x11c2192c3330775 0x139425b8225019e 0x23419982b105fe))))))) (q (q (q (q (q (q (w 0xa82046c03d0386 0xccc18985d7049e 0xac603884b6844b 0xeea1b5c2b5014d) (w 0x2341b8835f044a 0xf561448606844b 0x4e426c807702a9 0xfb4094839909b6)) (q (w 0x58c16d8439089a 0xf541c6839105da 0x139427084b70396 0xdac16284f309c6) (w 0xd7c1b182c9044a 0x234274803d06e2 0x156c2b5856882ab 0x58c0358086844b))) (q (q (w 0x116420d838704ba 0x101c2058469089a 0xccc17f82190422 0x112c0e5822509da) (w 0x7b4270861109c6 0x554278803d0542 0x954128836909d2 0x21e272808d04a6)) (q (w 0xa82112c3210bd5 0x93c1af83bb0626 0xb1a129c087011a 0xaac272844b043e) (w 0x10d423484250542 0x138c17781cb05b6 0xc4c270861109da 0x55427884e90666)))) (q (q (q (w 0x94c043835f0592 0x13cc15a83b0810f 0x21e04383ba84a7 0x956274843109d9) (w 0xbbc074821f0449 0x17ec1d3856e81d3 0x10da074c1cb01d2 0x13b412a855b0ac2)) (q (w 0x13b40748252844b 0xb2427384d509be 0x12da074c4e906be 0x112c074825388ba) (w 0x138c27884e109ca 0xde401e808d02aa 0x21e04382c5011a 0x156a046c1930311))) (q (q (w 0x187404340e98396 0x5560f881c2810f 0xad60ae801b02b5 0xdb217fc2c50b9d) (w 0x6cc0f742d785ae 0x38607080fa83df 0x8b2071c0e30255 0x39416540fb836a)) (q (w 0x4ae1de800081cb 0x6ea000c3bf0001 0x115c1fc41b587f6 0x6d622181b48377) (w 0x100a116c4230795 0x108c20942cb8846 0x4ae211812a8627 0x21b5c3f307b1))))) (q (q (q (q (w 0x6dc072400187e6 0x16a416d40e585a6 0xb4e0188104836f 0xdb6002805b0bb1) (w 0xd9a1b8c1050319 0x842125c3610496 0xc621dec3410ae6 0x5c00443bf863e)) (q (w 0x15c01980088797 0x99c1fa82a10546 0xf66040800887ab 0xe040d88119068d) (w 0x111422c838902c6 0x6b21f9c4590706 0x51c1da418f831e 0xdb6030836c87f3))) (q (q (w 0x9aa1fdc1710359 0xbb41a443fd8032 0x12040d083fa8807 0xfee06880cb09ba) (w 0xedc15f82c10385 0x34424e84dd0342 0x67c0d742bf818a 0x102e12785e6880f)) (q (w 0x6ba209c1450311 0x11c424e81a1024e 0x37406d80d509ba 0x3141fd849c882f) (w 0x77c0ed834887f7 0xd340f2834a8847 0xc4e189843283cb 0xc621a5c3390ac9)))) (q (q (q (w 0x10b619c842b859a 0xd82218c2d70705 0xac4240443586ee 0x7f40fc82108563) (w 0x94005800083fb 0x3ea21bc2150422 0x10e612c825d00a6 0x13742388127080d)) (q (w 0x1052203c0d901ae 0x97402980fb086e 0xbdc1a5405384b2 0xc9c2e34415807a) (w 0x21c0ec81b48887 0x96421c82290822 0x76627784df09ce 0x10e60e18233010d))) (q (q (w 0xe0a226c1d10011 0x6b21d3c341074e 0x36426e8457833e 0x6ec21082b288bb) (w 0xca40f883188567 0x118609381b08843 0x854108802503dd 0x816102804a88d3)) (q (w 0x117426e81750901 0x15fa2b0c0d901aa 0x20430145658666 0x8d41ea40b7816e) (w 0x106424e43d5858a 0x10e22b5c2bd0833 0xbdc215856f83e2 0x11c22b9c34b082a)))))) (q (q (q (q (q (w 0x884015802f0096 0x76c0e882c70012 0x159c01e842703c2 0xa5c12c842b063a) (w 0x71416682290476 0xbfc04f82c2805f 0xd2c0f4826483b7 0xeea0f0c087039a)) (q (w 0x6fc0ed4471858a 0x8d404381f3037a 0x15862b0849c83b7 0x10622bfc09f05fd) (w 0x16a615184198142 0x13ac2ddc3390775 0x7cc15245c18736 0xc9427545cf814a))) (q (q (w 0x17660ba81ac8baf 0x179e06884dd032a 0x10122fdc1990769 0x179c2794605886e) (w 0x181e1ce84db072a 0x13ba308c1990765 0x32c24084b70c0e 0x179c2404607896e)) (q (w 0x16a22f3c4b70196 0x1644300825b0452 0x4042264601884a 0xb34215831d007a) (w 0x113421c46178672 0x136c30b81f103e6 0x13cc30e83990476 0x113619c85730886)))) (q (q (q (w 0x10ac01e81bd0661 0x164c1c146178672 0xb1c03b83a304b6 0x3c426c8601096e) (w 0x7441a582eb05da 0x7c40f984390012 0x8ec26d86170536 0x13cc30e83990452)) (q (w 0xb3422584e309e2 0x1134276821f0672 0x160424e444d8c0e 0xac06880c509ba) (w 0xa6c14e831d0206 0xb342dd84b70c3a 0x181c22685e70672 0x10ac20a86168057))) (q (q (w 0x138c30e8297005e 0x105615583390896 0x113617581df05cd 0xeac21582930775) (w 0xa4e166833906be 0xbb4276821f0bd5 0x10ac1a58573063e 0x10541498297005e)) (q (w 0x138c19c802b0556 0xafa015c6070896 0x12dc0fa8203037a 0xbc30582a6805f) (w 0xe7c26d839709e6 0xbe01584b709d6 0x29415383770bd9 0x13cc3038253005e))))) (q (q (q (q (w 0x13ac1cf84db072e 0xd741b8402f8056 0x7d414f82030762 0x7d420c82a483eb) (w 0xe7c26d839709e6 0x34426e429389d6 0xa5c0ca818a852f 0x2941528035096e)) (q (w 0x136c1cb84f30526 0xbc01584eb073e 0x6640c442938c0e 0xed41ae8188857f) (w 0x12dc14b819506bb 0x181c0178293053a 0xe7c26d839709e6 0x13cc2b5802b09d6))) (q (q (w 0xae01584eb072e 0x87c27683770b79 0x13b417783f2805f 0x1dc12e82530b22) (w 0xfec06884d909ba 0x13cc27584b7005e 0x72c26d8399073e 0xac2d4829389d2)) (q (w 0x13c4271844b0c0e 0xd8c0a5804486e3 0x181c01582930272 0xeae27884e30896) (w 0xb24186840305b5 0x13cc1cb84eb0c32 0xc9c01a81048763 0xa5c0ca83b70316)))) (q (q (q (w 0x84427682190762 0x182c15381ed01d2 0x97420d858b0ae2 0x12dc1d584d900ee) (w 0x13c414983710772 0x13a40e586070896 0x15a2149c4e30056 0x158c02982590486)) (q (w 0x109421385a50b22 0xa5e0e5821f058e 0x13b2153c0a10311 0xaac14b837184a6) (w 0x112c1a8802b09d2 0x137c26a84f109c6 0x1592149c2930c0e 0xaf42fc43ab8b92))) (q (q (w 0xfce0a683608763 0x87c17783a7052d 0x137c279825309da 0x181c1a884f109aa) (w 0x164422c841b078a 0x112c149822904b2 0x138c01584e90396 0x7b4017821084a7)) (q (w 0x16f2017c1cb054a 0xe9e19983270aea 0x7f421982cb08d1 0x95410f829701ca) (w 0xbc14f83a709da 0xd4426a84df09d6 0x96420d85710b16 0xbe27481cb0452)))))))) (q (q (q (q (q (q (q (w 0x62c0cd84070939 0x3a427681f5006a 0x106c2c582a503da 0xc0c1cf84db0832) (w 0x72c1148259005e 0xefc1a0402f89d2 0x95410f82ef0592 0x7d627483a709da)) (q (w 0xe7c26d819906b9 0xa6c14e81f509d6 0x13c4129802f0772 0x106c1e285710c0e) (w 0x112c149822904b2 0x138c01584e90396 0x13cc1cb85d6805f 0xa4414b84ed0ad6))) (q (q (w 0x13a4149802f0556 0x137c30383510056 0x112c27184f109aa 0xed40cd85608057) (w 0x171c18f845b06d2 0x136c22185c109e2 0xe6c27582c5073a 0xac277839509e6)) (q (w 0x7d616285a8805f 0x62a0fec1d304d1 0x9560c682538282 0xcac0e181cf04d1) (w 0x24136839509e6 0xb141ce84db0b9e 0x171c277839b09d6 0x8dc11780090102)))) (q (q (q (w 0xbc13e848103ea 0x13cc26d84eb0b9e 0x13bc1ca839d0736 0xbe01582c509e2) (w 0x77405bc0b704d5 0x7d61cf84eb010e 0x136c16282350b51 0xa8c150803303ea)) (q (w 0xb14017823507aa 0x108c132402f8056 0xb540dc84308067 0x3dc1e0844108aa) (w 0x158c1a38389020e 0x17ac2148427078a 0x13ca07bc2ef058e 0x9f61cc81f58ad6))) (q (q (w 0xa4e0f181e90ac9 0xbc277839503e9 0x73c09d818c83eb 0x78c0f48348852f) (w 0xc5c186829704ca 0x186416180a105fe 0xccc0ed81bd037e 0x13cc1cb84eb010e)) (q (w 0xca14bc235058a 0xce19983270526 0x99414284170901 0xbfc01a818a862f) (w 0xd7c09d83ad014a 0x73c0e682cf06ce 0xc5c16282350066 0x8d416282970b2a))))) (q (q (q (q (w 0x8940e280b68067 0xb2405082ff03da 0x6f40df86190586 0x13ac04381e103b6) (w 0xb1427884f3072e 0xa1410440b7846a 0xc14112413b84ca 0x139c07b85eb060e)) (q (w 0x13a4177821f09aa 0xc1427540f789da 0x7b40f98225077a 0x9dc00480a505fe) (w 0x73427482ef01ee 0x127409d81c5039e 0x2dc1d08595057a 0x8d401984ed043e))) (q (q (w 0x9f426d81f506a2 0x13c4162802f0556 0xcc418c402b8056 0x8741908340805f) (w 0x2de09c815a8067 0x70a015c02b09c9 0xcc207bc2bb056e 0x166209dc3190416)) (q (w 0x76e23481bf87fe 0x3a413881cb03f2 0x15920f0c245043e 0x86410f84ed05f6) (w 0xb9400f80f283eb 0x9fc0e1401f85ce 0x9bc16342098506 0x7742f74225855a)))) (q (q (q (w 0xa240e1424585ca 0xbd42ea42778516 0x93c103855c84fb 0x9fe0d083b6840f) (w 0xa261bd816f071d 0x17ea14bc1f10be5 0xbe42ea42ad86f6 0xaa15bc2ad0b2a)) (q (w 0x13cc1ce84db055a 0x13941d884ef072a 0x13bc1ca84f3096e 0x600084048587) (w 0x21a182c12d0311 0xce40ee824504c6 0x992131c34b059a 0xb14043826583be))) (q (q (w 0x15bc30b4307846a 0xf4310431785f2 0x82c10182a08693 0xe9e15c80a686bb) (w 0x29c10f831f0bd5 0x7a417a859509da 0x57a1d6c26d05da 0x822078c07f01e2)) (q (w 0xd7611a82c506ba 0xe2c0d1845d0939 0xef609c81888763 0x8d416282650b29) (w 0xe5c275426587aa 0x8d41418087077f 0x11a21eac2c30056 0xccc16584ed043e)))))) (q (q (q (q (q (w 0xb2407283190866 0x106c2c5857105b6 0x10b427481cb04b2 0x10e411481f703e2) (w 0xd441818087007a 0xbb40f483bf007b 0x138c161826d09ca 0xa2c30142cb87aa)) (q (w 0x88c0df4319810e 0x8940fc83a508d2 0xf1421380e9058e 0x96420d85670b16) (w 0x139c10f83190452 0xc0c13684e509be 0xb2c13184e90396 0xf5427182c30056))) (q (q (w 0x88e14582b0837f 0x6fe27281bf06e1 0xefa158c22500a5 0xd220dfc4f3037e) (w 0xb0c0df802b0506 0x10140dc84688597 0x16942c8843700a6 0xb1c2cb842500da)) (q (w 0xc6615583f880db 0x98c27481cb00da 0x7a40fa8481071e 0xb2c27183490516) (w 0xd4426a84df0606 0xac1b7826d09ca 0xe9a036c2c3037e 0x13620fac20906ba)))) (q (q (q (w 0x58c09481390c26 0xb2e2ca82ac84c7 0xd8c114825b0446 0x10941f8859104c6) (w 0x138c1b7826d085e 0x105c124422383ea 0x88c163821f09da 0xeb41c7839f09b6)) (q (w 0x6fc1b7826d09ca 0x1b4275802b0586 0xec40a3838e8447 0x139411182ab076a) (w 0xac16181bf06de 0xcb42ad84ec8447 0x16540e18309014e 0xe3c17681e905b6))) (q (q (w 0x15c41cf84db04c6 0x107c20d83f10b16 0xd84114824704b2 0x13a416781cb06be) (w 0x13ac0fa84e30446 0x9b40df836f00da 0x1b6272802b0586 0x11a412c822b0c09)) (q (w 0xc842d2859103b2 0xb1c2cb85eb084a 0x87c27584d509be 0x37c0688042837f) (w 0x10cc16f822d001a 0xbcc22280e50abe 0x940ed83210066 0x137c27380e9042a))))) (q (q (q (q (w 0x6fc1378271043e 0xfdc072400d8396 0x174422282db0066 0xea2021c4090b4a) (w 0x11941c88369031e 0xcc26e844702f6 0x10c0ed800d0642 0x9c413782750902)) (q (w 0xc5c27481cb037e 0x137c273833f043e 0x138c17684f306a2 0xe42006c4eb060e) (w 0xd6c240803382f2 0xf4043842104ea 0xbb417d83330872 0xac201ec30709c6))) (q (q (w 0x16942c8858903c2 0x72c1a08445089e 0x87c00684e9074a 0x138c01e84ed062e) (w 0x137c27382ed060e 0xe5c275835109aa 0x40f7400d89e6 0x9400581b90456)) (q (w 0x156c10a805304b2 0x165c21285a50b22 0xe32000c21f058e 0x1b4272800d06e6) (w 0xeca005c02b0586 0x17ac18f800d828e 0xaf406c849c804b 0x5ec26e8147076a)))) (q (q (q (w 0x138c01282750902 0xe44272821f04ca 0x1b41b7838d05da 0x96015800b0586) (w 0x29a01ec3270019 0x8cc2ca81c3065a 0xbec01e82cf06be 0xe3401284ed05ea)) (q (w 0x1b4005836f0722 0xe4418c802b0586 0xb0c036800b06de 0x4e4022400b8056) (w 0xae07b82a4804b 0x17f201ec06700c5 0x102c0e14043814a 0x187a031c3270526))) (q (q (w 0x2c2033c2e503d2 0x2c270406d833a 0x21e1bb83b48017 0x22074c2cd0c3d) (w 0x12e20c7c01b00b6 0xc400441b981a2 0x7661cc84f4837f 0xd7a0edc0a10315)) (q (w 0x62a0f0c251048e 0xb340f041f581fa 0x8ae0a083b48447 0x61a116c2470545) (w 0x32c27e42478266 0x6742ec42498972 0x9960ce81ac84c7 0xac61c4856d05bd))))))) (q (q (q (q (q (q (w 0x10aa161c5630ad1 0x7a40e142e58662 0xce4111824505e7 0x4cc30a4223859a) (w 0x62c02e818685eb 0x8440fd8340860f 0x111421d840d043a 0x35c24d41fb8abe)) (q (w 0x84617e85d481af 0x8760e1824f0545 0x9ac13381dd03ad 0xc2611a861883af) (w 0xbaa100c2010439 0x6440c540f381e6 0xc5e081831c843b 0x5e00b801905d5))) (q (q (w 0x9ac13381cd0401 0x736076853c8033 0x80609f82f3071d 0xe3a13dc32b04f5) (w 0x9ec10042f3827e 0x17dc0f0836f06c2 0xc7213dc36f06c2 0x852101c31b0406)) (q (w 0x7a417e43198396 0x7360e684fc865b 0x11d219fc07704b5 0xd0628e84bd019e) (w 0xbce1b0832d05e5 0x40c00185e901e5 0xd261cc8546865b 0x4c044435b8a12)))) (q (q (q (w 0x2407782eb003a 0x4cc0a1832d01fe 0x9140de838b051e 0x98414d82e5063a) (w 0x18413d85bb0672 0xbcc0f0836106be 0xccc21082008027 0x17dc1b081e10026)) (q (w 0x87c109401386c2 0x78606c849a803b 0x80610183310635 0x91628c80410979) (w 0x98623c81230a4d 0x45c08a802d0795 0xd82016c18b060e 0x11340ea41158296))) (q (q (w 0x75616682ea822f 0xa6e29081cb0a35 0xbaa179c147030d 0x4fc1794307838a) (w 0xcb60e584f885e7 0xcba1aec1910359 0xecc07e820b8416 0x3f418e432f876a)) (q (w 0xe2e13a859686e3 0x82e1d9820b0769 0x16541db438d8296 0xea61cd84ca874f) (w 0x5342f880310311 0x8c04543ad828a 0x76e0cd81da8763 0x12f21dfc37b0c21))))) (q (q (q (q (w 0x133a1e5c47f01ba 0xe7426743d58752 0xfee14a83ba87ef 0xffe0f481dd0695) (w 0xbc200cc2c50031 0x100e0e182f18466 0x4d400481d103e2 0x2209ac035059a)) (q (w 0x2211cc1d30472 0x92c0aa81d10476 0xb3401a813506ce 0x8ec0f98008826b) (w 0x101e2c6810e82ab 0xb340e881550c31 0xce409a82030806 0x8e430c4135859a))) (q (q (w 0x10841804239859a 0xce42f782f10386 0xc411c4403859a 0x4d418e840305fe) (w 0x134a018c2cd0672 0xd841bb82398732 0x40425d801f025e 0x77c09a831d01fe)) (q (w 0x4d616683390062 0x4d4004823b0c31 0xc6166803103a2 0xe6425d413586e6) (w 0xd84097801283a3 0xc409a82cd0477 0x4d6166827a8063 0xbfe19482f70385)))) (q (q (q (w 0xbfc18081bd05c9 0x92c1b982e586ee 0x10b4079812f06c2 0xce4001803501fe) (w 0x3fe018834b059a 0x40c03080ef0011 0xdcc17a835f06c2 0x2407781028807)) (q (w 0xd7c1b080610266 0x1841bc82e480c3 0xce417583110806 0x3fc018834b059a) (w 0x40c14f818885cb 0x18640a682e50856 0xbac07f8061028a 0x18616683390062))) (q (q (w 0x184077c0ef02a9 0xc416682eb0c32 0x18619c82e50856 0xf0413c845505ad) (w 0x4741c483850236 0xfa41e284590686 0x11fc0b4815307da 0x424079801b011e)) (q (w 0xbac07584c7096a 0x3bc25b408f8972 0x4bc09f8143011e 0xddc1af83610252) (w 0x1334180806703d6 0xe8409a832709a2 0xd2c17582ed06a2 0xc6c18f831d0062)))))) (q (q (q (q (q (w 0x19e19c82cd00c2 0xc6c03382030661 0x19e19c82cd00c2 0xd2c03382f105fd) (w 0xb34030831b0062 0x8e425d40318672 0x19e0c8819f00c3 0xea047c33b0775)) (q (w 0x2e41db8029041e 0xc426740298166 0x3be19e83ba8077 0x111416383a50689) (w 0xb1a07fc5a5084a 0xdac202411b874a 0xe6401381ef01c2 0x46c21783c9021a))) (q (q (w 0x46e1a283210646 0x6ec1b580e701c1 0xabc0f78401080a 0xe6411282c7004e) (w 0x113c1e48589021a 0x6cc0e3811b08a2 0x87c07f8213042a 0x11bc06f84c4804f)) (q (w 0x3f42f840cd819a 0x38607b80b881bf 0x24a073c37d0385 0x9dc0bc80ff80d2) (w 0x6f40e0828e821b 0x47616285588237 0xd020aac3330841 0xce407440cd819a)))) (q (q (q (w 0x151c06284b281d3 0x6ee00a83fc8367 0x152a0e0c1cb05bd 0x13020f5c5350396) (w 0x113418041ef8396 0x87c260420385ce 0x10b401a8102841f 0x5341c740358b46)) (q (w 0x45e08b82ea8207 0x622112c1cb0a09 0xb4c0c4427980ae 0xb5e0c885ad055f) (w 0x6aa08ac1390229 0x44e0c885ad0226 0xb7e07e833b0059 0xa92172c23507e9))) (q (q (w 0x4b416b42e78142 0xbfe02b818c85e3 0x4e405b801b02b9 0x6c096815c8623) (w 0x9ac0ee85d28637 0xe5c26541dd84ce 0xc8e1ca84ce8643 0x132a029c1cb00a5)) (q (w 0xe541cb84cf0062 0xcf61b7838e8663 0x61a00fc335003d 0x5dc22b4341832a) (w 0xe741cd850c8687 0x1dc037848c868b 0x120c03884fa86c3 0x32c23b436186c2))))) (q (q (q (q (w 0x7a408e40c7818e 0x10410b41df83be 0x1dc0ab436b8396 0xdf606184c486f3) (w 0x10d216ec35305b9 0xdf425543538266 0x14ba1c2c0a106fb 0xc3a1d2c4c50082)) (q (w 0x72c1b582e103da 0xf6603e83d8878b 0xe742a383770a85 0x9e400443fd8732) (w 0x57400d814d075a 0x9e60a2814b02b6 0x10062a383950a85 0x6b21bcc3f106f1))) (q (q (w 0x10160a684038296 0x5340c483850a39 0x10141fe8509028a 0x6be09181ae829b) (w 0xc562ef83150209 0x146c29b80d10985 0x76e07e81da870b 0xf021fec1310311)) (q (w 0x264004416782ce 0xcde19b83ba8783 0x32c25482630919 0x5dc1c84405818a) (w 0xa441b1440b86e6 0x105e0d18086882b 0xe1220cc36f0769 0x10162618537080a)))) (q (q (q (w 0xa2c13b832b0c41 0x42e085857c8843 0xd32211c119021d 0x130a199c3270666) (w 0x4bc022434d86c2 0x4bc1bb8414884f 0x360a5800c882b 0x220f2c1e5074d)) (q (w 0x7a41c8442980f6 0x10b609784348857 0xc9c01a4431859a 0xbdc113834e806b) (w 0x5040a3815a8867 0x10d62bc811082b7 0x153221bc39b0a9d 0x16d221cc397072a))) (q (q (w 0x3f412a44438396 0xeb400444478016 0xe540998542875b 0x3e4187444b8a8e) (w 0xdac08882e103da 0x134a187c0ed0396 0x10dc2aa436b872a 0x93c0f4828e889f)) (q (w 0x134a147c391071e 0x1cc23f43218642 0x125a228c25706c2 0x116e24c8455872a) (w 0xeca019c37b0065 0x57213cc19904f2 0xdec10543b382da 0x119613b803288bb))))))))) (q (q (q (q (q (q (q (q (w 0xe6c29944698656 0xabc0c344818a62 0x123620983b4855f 0x127615e819b0142) (w 0x149a254c12d055d 0x65c20944d58736 0x1366162851a8827 0xc620f2c3b903c9)) (q (w 0x14d2203c0ed080e 0x5540e144db8732 0x1086210859a89bf 0x9da270c133055d) (w 0x2cc0588391041a 0x1a40bc81970826 0x4b4022420d8142 0xf0604e83c08827))) (q (q (w 0x138e05280a30011 0x143a21cc439089d 0xe42227c5530732 0x43413b802301ce) (w 0x139626d850481cf 0x68c07382c10769 0xa2073c17906f6 0x2ca014c0690346)) (q (w 0xa2160c0690346 0x1442014c2bd01ce 0x5b402240e7872a 0x16cc0ac44e7825a) (w 0x62424e844a89d3 0x30c25581970142 0xee41e2444b81a2 0xaf40a683b4878b)))) (q (q (q (w 0x151c06184ab0346 0x34422585090732 0x12ec10681e0829b 0x1324076810a841b) (w 0x62c09480f90662 0x36424d80a10312 0x12ec25c84d309a2 0x42e0a684b7041a)) (q (w 0xefa106c49d03c1 0x53410643bf88d2 0x42e0a6810b0976 0x36424d80a10609) (w 0xecc03f8428860b 0x10a62bb81390202 0x42c25d814d0609 0x834190410b829a))) (q (q (w 0xc160bc859c841b 0x7261dc83290391 0x9dc1ca8305099d 0xca60a684d30392) (w 0x14e2d2859100a5 0x116416383a3070d 0x70c11f8053084a 0xbb41a78219044e)) (q (w 0x13240e580ed0562 0x9cc1ca83310982 0x134c19484d102ca 0x130c25f84b50772) (w 0x11bc10681c90972 0x12dc09084cd023e 0xe9a0b2c119029a 0x5941998327044e))))) (q (q (q (q (w 0x12ec266846f041a 0x42c08f81210232 0x70208fc14d096e 0x4cc0c4416581da) (w 0xc8421483228383 0x47c0a684bb09a6 0x12a419382788393 0x72409084bb099a)) (q (w 0x42c0a684b7023e 0x65c24d410b858a 0x53425d814d01b2 0xc9c0f2410b8216) (w 0x72606c84a6823f 0x7960a682390215 0x962014c02903c1 0x11142c880530482))) (q (q (w 0x87c1778001068e 0x782000c1cb04e6 0x133419383b7057a 0x130425f84b50002) (w 0x132c26780310992 0x48408f84cc8003 0xe7426580010232 0x12dc01484d1073e)) (q (w 0x7940858385029a 0x5340d181e08003 0x131416281e50002 0x3142514001829a) (w 0x14ac018c49d0053 0xe7c1cb810b8a06 0xc3a08fc4bd0a46 0x12f41dc8519048a)))) (q (q (q (w 0x7b400e8524829b 0x68e1dc831d0b72 0xf242c585710299 0x11920a6c41f0836) (w 0xde20f0c3b9052e 0x110c2cd843d02c6 0x14a40f082c905a2 0x53412e826d04e6)) (q (w 0x3b428e85190536 0x12f403b82570a42 0xf120f0c4d909ee 0xfb407c858b0ae2) (w 0x1dc076815909d2 0x86c206831883cb 0x104422181b50876 0x1541b380fb0592))) (q (q (w 0x9bc11481e50252 0xa6c12e825f04e2 0x1464122814d00ee 0xe5429382c50a36) (w 0x147c08f81e10a56 0x137425e851d0a2e 0x15600084f70a42 0x440758423009d)) (q (w 0xee407982eb002e 0x71410c822108ea 0x5e01885028023 0x148c28e84bd073e) (w 0x4410940318002 0x14aa008c4dd042e 0x42918031072e 0x3ce1b9838e8063)))))) (q (q (q (q (q (w 0xe5428183bf0a55 0xdcc009411f873a 0x4018811f0a4e 0xb3408f8526829b) (w 0x40188055029a 0x5361ce8016823f 0x60427480eb0405 0x9141dc80bd0306)) (q (w 0xb1428d807709ba 0x7e415941b5897a 0xb1c0e380c50482 0x109412d825d0022) (w 0xf342b383e10b16 0x87c0da83cf07a2 0x147c0be80350a4a 0x1dc16683a10a2e))) (q (q (w 0x149c162851b04e6 0x146426e8245029a 0x147429484f7097a 0x4625e851d002e) (w 0x92a00bc2f7003d 0xb3400b81c30266 0x3a200bc2cd02aa 0x7b40e2802f037a)) (q (w 0x87c166801d042a 0x9740758306803b 0x10241e485670222 0x80407c801d081e) (w 0x1dc13980170a4a 0x140c16682c50a36 0x14ac1ca83990a4e 0x91408f85290022)))) (q (q (q (w 0x137428e83b90a32 0x15400084bd09ee 0x139c28140118062 0x148c008839f002f) (w 0xe7400b401d8002 0x5e00080110a4e 0xc442d780430011 0x7e29583990a06)) (q (w 0x4400081730842 0x7cc2c28524805f 0x1ec1f28009043e 0x14641dc806b00fe) (w 0x44407c81a2806b 0x242021c3e10b16 0xbb4149856503ce 0x15a41c181c30a4a))) (q (q (w 0x8a41af836906ea 0x10c22f841b04b2 0xa5c01a815f01d6 0x14840e582570772) (w 0x149201ac2730a32 0x86410f85710756 0x95c12e83e50836 0x10e28c85210396)) (q (w 0x86410f83330a49 0x103408783190232 0xb8421e843b0792 0x10c035815f01d6) (w 0x14840e580350592 0x5b400f82730a32 0xbc12285290a3a 0x1374008801d002e))))) (q (q (q (q (w 0x5e00084d90002 0x140a00ec4d50a45 0xe54085401f8732 0x12f428e8527073a) (w 0xe74281402f8002 0x16bc1d685f4806b 0x10c429583990a06 0xb34008800101e2)) (q (w 0x10e0188017005e 0x10c42958115003d 0xb3400080110086 0x60188017005e) (w 0x1532008c0c50941 0x5e1a28511073e 0x5c00fc1950359 0xbe00081750002))) (q (q (w 0x1552018c395086d 0x129a021c54d072e 0xbc0184055818a 0x12ba017c02f0086) (w 0x115a018c4cb018a 0xe7c298404382ea 0x10c000407b8a0a 0x132c1cf84ba81d3)) (q (w 0x314067846c81e3 0x47e0a083f28217 0x14520a6c2630001 0xc40b6c39f072e) (w 0x134a074c0e9029a 0x644270414d8366 0x3a4017c02f0002 0x5ce1cf850881d3)))) (q (q (q (w 0xbc07481a38a7e 0xddc20a83b4805f 0x14341cc854e81d3 0x35c237416d82da) (w 0x10425d40d78216 0x104269410b8a0a 0x118413180d6836b 0x4021835b0002)) (q (w 0x71e22b80008087 0x101c08f82cd0a95 0xe7402085010aaa 0x154a033c0670732) (w 0x19e033821f0732 0x78625080c50975 0xbc202826300ce 0x2c0d88119035a))) (q (q (w 0xb140e380430002 0x71c1ad81c709ca 0xe741cc8554805f 0x10c07385148087) (w 0x40ba802e8087 0x40ba800106ba 0x19e06084aa805f 0xcc406283990941)) (q (w 0x15e405e40e7829a 0x12ac0208097021e 0x39c2978509098a 0x3ac0ae804500d6) (w 0x67c131815b0282 0x2c000802f02e2 0xbc0b881b10232 0xbc0b881ad0002))))))) (q (q (q (q (q (q (w 0x138c0c4406b8002 0x1ac0c8812d056a 0x6000802f02e2 0xbe24a80dd0a49) (w 0x1ae06880cb090d 0x25e06880dd08fd 0x39e06580c508f9 0x39c23f80d50935)) (q (w 0x5061cf8484825b 0x6b20adc3f70975 0xe7c29141c782d6 0x403541e58a06) (w 0x125a0f3c4bd0212 0x4b20f6c485073a 0x71c0848001033a 0x33c06d847e83f3))) (q (q (w 0x11bc065846a81b7 0x7e40f340db81b6 0x7e60b5826483cf 0x134a0e8c0cb03a1) (w 0x920e8c1d10196 0xaa2100c5bb02d6 0x80416b4203862a 0x136c08542018272)) (q (w 0xc9421c410b8082 0x84e2dd82f0841b 0x3c210ac1090825 0x32c0d281e70b76) (w 0x83e10784cc842f 0x5ac10b8109084d 0x85e06584bb07ee 0x61c0ae8057037d)))) (q (q (q (w 0x4e418881910312 0x79c2dd83a8830f 0x85c0c384cf034a 0x104c10b41878196) (w 0x61e0b581870212 0x6fe24283990931 0x6940f385bb02d9 0xdc04f80b0842f)) (q (w 0x1162ee80448433 0x152a10bc2170212 0x6fa10dc50b0732 0x85e0c3821702e2) (w 0x11fa110c16b0c1a 0x39e110818701ce 0xc62110c39f095d 0x115c10b4227843e))) (q (q (w 0x84c073c0e702e2 0x85e08481a503ce 0x79c084820108a9 0x61c24c80e7034a) (w 0x5c410b8214830f 0x39a0c3c0e7030e 0x125a00fc187003e 0x5ac00f40e78736)) (q (w 0x61e16282e4803f 0xe320a8c15108a1 0xcd421941e7828e 0x62e14c818a8403) (w 0x115a089c16b0225 0x7c200421582d6 0x236050808c842f 0x142a0f7c1ef0991))))) (q (q (q (q (w 0xe742844225844a 0x14fc2dd853c8473 0x5060a08492847f 0x12ca120c16b06b9) (w 0x6a2125c4d3017e 0x8e42a14265833a 0x85e10a821684df 0x69c1ad82130049)) (q (w 0x7c10b81c70212 0x940b581b0804b 0x69e192816c804b 0x1422012c2150049) (w 0x10e20e3c50704e6 0x85e012800b011e 0x1312138c2730585 0x19e06b847700ce))) (q (q (w 0x177c08a8113016d 0x5b205bc3bb0016 0x9cc29d4113811e 0x44c00541158a8e) (w 0x9610b8025016e 0x155a05bc3950aa5 0x2fc2554113872a 0x9e611a82a0842f)) (q (w 0x112149c241002d 0x71c289404582d6 0x114047829282d7 0x11404782cf085a) (w 0x1161098025804a 0x2c00f8173047d 0x3bc01282d9008a 0x1ac1e54025804a)))) (q (q (q (w 0x140c06e8484808b 0x3d607a85e080d7 0x1820e3c29b0a31 0x194044421381a2) (w 0xa601484bc847f 0x124a149c30d076d 0x34424d40e781ce 0x1302014c02901b2)) (q (w 0xa8a14cc51901a2 0x344264429b857a 0x34426842a18a42 0x8ae0a2822a8547) (w 0x7ae0f583990449 0x17602e805f06cd 0x56a02fc10b00c1 0x8dc2e2410b81a2))) (q (q (w 0x5460a8834c844b 0x22e04581490121 0x36c24780c70989 0x36e14c852e818f) (w 0x52629f80d10a45 0x73c2bd42998996 0xa41be851c8553 0x7260e485188053)) (q (w 0x412017c21f005d 0x72429742b3806e 0xa8e15185448393 0x12e20dcc1b909f9) (w 0x9620a8c36102a2 0x3b427441b7836e 0x99e1628266856b 0x75a161c0d1099d)))))) (q (q (q (q (q (w 0x24a0ebc00506da 0x12c05c820702ea 0x18341bf404b80d2 0x28409e814f04a2) (w 0x6740ba810d0126 0x12c25880a90072 0x5403f800f033a 0x149c02b809f0012)) (q (w 0x562588479092e 0x9dc0f1822d0519 0x3c040804f0126 0x3c1eb8008801f) (w 0xdc0d480ad015e 0x9a007c1750072 0xacc18185330082 0x53c02c813d043a))) (q (q (w 0x14e415e855506fe 0x2cc136824f0502 0x67408680ff003e 0x124277855100d2) (w 0x3c08c8123024e 0x12c4267803902ea 0x9e034806c801f 0x992007c4b1001e)) (q (w 0x11c013404b82ea 0x12c400a800f0096 0x33c062849708f2 0xb0c29384cf0196) (w 0x2240248264801f 0x12c40ba802700d2 0x133c06780c508f2 0x5600782c30a4e)))) (q (q (q (w 0x2a40d480490111 0x67407040278156 0x1a40ba80890046 0x11e42588175004e) (w 0xb0c29380cf018a 0x3e2678015001e 0x3c24b80cb099d 0x66400b400f8a86)) (q (w 0x9e09b82fe802b 0x1472023c37b0b99 0x1ea024c0450192 0x12e167848105ea) (w 0x14cc1ce82ad0a09 0x13c15e81c8809f 0x1302025c04b04f6 0x166c0bc848b0192))) (q (q (w 0x12e28c804b05a2 0x1ec2d382f90595 0xadc282404f8902 0x13c09a8533073a) (w 0x51c081404b8096 0x15e0bb80f2809f 0x47c0c4829d06cd 0xc9c16940598266)) (q (w 0x1b600682f30b62 0x150203dc1f105cd 0x7fc102408981a2 0x42c13185028127) (w 0x27e007839d04de 0x2a60f680cb02b5 0xaa204fc26f013e 0xcec1b840ab837a))))) (q (q (q (q (w 0x14f40658490815b 0x12426240af8992 0x35a022c045091e 0x4b40b881b10246) (w 0x2e609783b28093 0xe642a380e904dd 0x151c0cf82410a12 0x38612085090732)) (q (w 0x12607081f90091 0x7c28482150691 0x7e02482410016 0x12613a807304b9) (w 0x6541a0818b0455 0x9c02d820281c3 0x51c1de4007800e 0x3d2013c13902ba))) (q (q (w 0x9c02e85df05c6 0x4e4002800702c2 0x9e06184ca800f 0x41ea80cb01cd) (w 0x1684014405b8a86 0xafc1da80a10296 0x5c21c822b0332 0x39e06283d480bb)) (q (w 0x17415e84b10a86 0x16c1dd405d8872 0xee4007405b80ba 0x100c105405b80b6) (w 0x5c21c819500b6 0x16c068801c80b7 0x10e200ec3d50a86 0xbbc16e4015802a)))) (q (q (q (w 0x30c257405b8ad2 0xe6c00b80a107aa 0x9c257405d803a 0x741cd8439057a) (w 0x5c21c805d091a 0x100c2e54027802a 0x9c29180150872 0x5600b801d0736)) (q (w 0xaf425780e70a7d 0x741cd8439002a 0x12cc06184d2802b 0x3c406481e4802f) (w 0x7c012401d8282 0x9614d8028803f 0x7940a480d102e5 0x884250402781e2))) (q (q (w 0x32606280f080bb 0xaf400a81a1010d 0x32402e802702da 0x66c15340278346) (w 0x3260ca802880bb 0x19c01481af055d 0x176013805d0192 0xe5c25780c50a7d)) (q (w 0x284064c321029a 0x39e02e80270312 0x9c07381930191 0x3442a3402780ba) (w 0x17429583210193 0x52419040e7804e 0x9c073839700ba 0x1761628278804f)))))))) (q (q (q (q (q (q (q (w 0x75a073c2c50449 0x9b420540e98106 0x3d62df84b881e7 0x1422043c19f010d) (w 0x85c247406b80d6 0x119c28040ff825a 0x40e2a385570932 0x1342085c2a30a51)) (q (w 0x1f411f40f581ea 0x47e0e58258821b 0x4be063826300cd 0x4de27f80770991) (w 0x2a613b80a904dd 0x2a419582b90b8d 0x10a054c043002a 0x3fa09cc0a9008e))) (q (q (w 0x56c09c82bd0066 0xe2a054c0a90086 0xa2c00e413980e6 0x2a41a185a700c6) (w 0x140200ec2fb037a 0xe64295406383b2 0x7600e81a6827b 0x50610d81eb036d)) (q (w 0x7600e8595034d 0x4d6027813505f9 0x97a0a3c13f0b05 0xb6c21d841d02a2) (w 0x36425641498396 0xb240a485210a7a 0x5bc0bc804b04f6 0x51c20282290816)))) (q (q (q (w 0x166c17681df05f2 0xb1a025c0a90b4e 0x34c247402f805e 0x109401784ab0a3a) (w 0x1cc24840d38b22 0x34c08f825b09fe 0xa240a382290392 0x7415580a900ae)) (q (w 0xa0c0f48405051e 0x12c13683ff0516 0x11742ca80a906de 0xa2c019404b803a) (w 0x12e15e804a8067 0x12e02583af0019 0x12c19e81e90b35 0x182025c0a90b2a))) (q (q (w 0x10942c8825d00e2 0x2a41b9842a80e3 0xb3416d821a80e7 0x4f2069c16d0592) (w 0x1ae0df806b01ba 0x7ac20282830239 0x5b405481c50696 0x4760f9857e81bb)) (q (w 0x113a09ec0730725 0xd6c2028139043e 0x4f41458283037e 0x1cc06e801d0556) (w 0x101209cc04b09ca 0xa0c01781bf00e2 0xe4c00f826d0516 0x37400e82ab06b6))))) (q (q (q (q (w 0x4e403184e500e6 0x364295402f8096 0xf240da810e80e3 0x3cc1634073885e) (w 0x3b40d8811900e6 0x86c038801f00c6 0x2a419d83390016 0x12cc227821f02da)) (q (w 0xaac07b83bb0732 0x13941ad801d005e 0x314030401d8096 0x7407b84a100e3) (w 0x76017804b06b6 0x14ac039c17b037d 0xd6c00e80d901aa 0x12c1cc80f70966))) (q (q (w 0x5ec0e881be81bb 0x3cc109852a81e7 0x374017839906b6 0x1cc281402f8096) (w 0x7403080d10196 0x76025802f06b6 0x140a017c40b0151 0x1841ad802f01a2)) (q (w 0x12e06581be805f 0xd6c030802f0516 0xbc07b8010805f 0x1212008c06106b6) (w 0x142425d80cb0066 0x166a008c0110b2a 0x51c147402f828e 0xdbc162802f04ee)))) (q (q (q (w 0x2a400e82910572 0xd8c09f828e805f 0x7405482c50522 0x9dc15d814c803b) (w 0xbc0088399003a 0xe440bc804a8023 0xbc1ad80610022 0x502008c0a906e6)) (q (w 0x134069401d8bc6 0x4c03b82cd03d6 0x4e0b680a900c6 0x8a416482cd0281) (w 0xbb4009858f08c6 0xdcc0b6838f00c2 0xa1c20281790152 0xdcc11d401384da))) (q (q (w 0x4c12b811a805f 0xbb402b806a8067 0x12420d857101a6 0x95c11181eb037e) (w 0xbc019835b0026 0x72009c0a902da 0x18c2c7816f0452 0x9b401782c90026)) (q (w 0x5b4019822306e6 0x822009c2570152 0x4c202805d03e2 0x4e0b680110152) (w 0x760df81d106b5 0xbe25083990965 0x2a400983050039 0x7a419381348027)))))) (q (q (q (q (q (w 0x11c115804f004e 0x2a40098419014e 0xcb409b40118022 0x7bc12d8259067e) (w 0x4b4262401384b2 0xce0a583f8803b 0x9a023c17706b9 0x752024c0150266)) (q (w 0x8d40dd404b8672 0x644123404d858a 0x15e04484cc809f 0x3a031c4030769) (w 0x133c06584970002 0x684031400f8a86 0x3840564063857a 0x984307406b81fa))) (q (q (w 0x34406784970a4e 0x133c2a1800f0196 0x123a025c04b001f 0x100c2434073812e) (w 0x1cc243819d00e6 0xd8c09981be8113 0x224031845b046a 0x123c0968073090e)) (q (w 0xb40c2802680e7 0x6540e0819505be 0xb42ef8352805b 0x13c1bb832e805b) (w 0xb60ca802d024a 0x1ac16882950b75 0x6542e5820b03ea 0x9a016c125005a)))) (q (q (q (w 0x9e01680df028a 0xcdc2d882950065 0x6ac17980fd03ce 0xfea013c195004e) (w 0x16c42e5820b0616 0x1b40a5800d05e6 0x360138195035a 0x3a013c0ff0039)) (q (w 0xb241ab802d86ce 0x8d400740338452 0x1b6099800e80d7 0x3a044c363001d) (w 0xb34007409786ca 0x2a6119800e814f 0xb42056c3510479 0x186400740d386a2))) (q (q (w 0x38630e800e81bb 0x3a079c309001d 0x61c007411b8446 0x4ce1a8820c824b) (w 0x56a021c3510085 0x174007413586a2 0x4de0e0800e80bb 0x3a09cc5e5001d)) (q (w 0xd4400a405980b2 0x4f61a8845a802b 0x3a003c007001d 0x105c0074087810e) (w 0x27e1a8809e827f 0x3a08ec11d001d 0x134007404f809e 0x506182800e809b))))) (q (q (q (q (w 0x2f2007c0b9001d 0x92424140b987a6 0x12e406284fc828b 0x6e427b4147893e) (w 0x52413181468293 0x64c09b4145828a 0x128406c8508826f 0x5d40cf81a8828f)) (q (w 0x19c09384c5025a 0x183c07f41498052 0xa403381270292 0xaf407f4149857a) (w 0x3fc15e801c81ff 0x3fe0cf81ae803b 0x87c0298243023d 0x50c05940538b22))) (q (q (w 0x4542ab411f8312 0x12ec0658484822b 0x53e0aa80148297 0x68a0a8c04902d9) (w 0xb14047415b8092 0x145c131848882c3 0x2ca0b6c0d10196 0x14b20b7c0f70136)) (q (w 0x314252416d82da 0x5b625f852d02da 0xff20b8c1f1062d 0x32c2a34173832e) (w 0x4f40bcc4d302ef 0x5ea0c2c07d02f7 0x8dc0c3c0090102 0xe540c34189872a)))) (q (q (q (w 0x6161ca8185030f 0x5320c5c26d04cd 0x73c0e181f10056 0x8bc13682c504d2) (w 0x241ca80150316 0xae0c2818b046e 0x11ec045c0210115 0x12cc05f80c10932)) (q (w 0x134c050839504da 0x4f205fc3950086 0x2405f80810496 0x10c01580a10146) (w 0x29412a402b872a 0x10c00a802b0202 0x10c05080168057 0x5e1ca801f0a56))) (q (q (w 0x28e080831b0011 0x3a411b80830031 0x20e2d880428033 0x28c052c2530085) (w 0x54041815d02be 0x5c00280850086 0x6600c8008800b 0x6408080a50319)) (q (w 0x10c1628015000a 0x5c2238109002e 0x322002c043002a 0x9540214017872a) (w 0x2841ca814c8033 0x9a200cc0430032 0x8bc0e181cf030e 0x40400482c507ea))))))) (q (q (q (q (q (q (w 0x20e00c80150086 0x170c041828102f5 0x20e1ca8043058a 0x6f40c481fd0421) (w 0x4042e1800907ea 0xb1400c80150086 0x9f406940858106 0x20c00a808502aa)) (q (w 0x28e1928014810b 0x29607681b50221 0x354155807b0965 0x2941f18589058e) (w 0x87c23883390a96 0x4f405180b70a6a 0xac04282870a8e 0x2c07c80050a02))) (q (q (w 0x10c1ca82c501fa 0x2160418019002a 0x34c0a7805b016d 0x16e2e8856305b2) (w 0x28e16a81670881 0x87c2ff8347020e 0x54c1c080a58a6a 0x152426b839b06aa)) (q (w 0xf0c0fb80050a02 0x44c1ef83db088a 0xe542a38083010a 0x4a404681b2817f) (w 0x9ac114835909a6 0xb2405f81030102 0x74c09980b70c3e 0xac02d854b0672)))) (q (q (q (w 0xb142e18009000a 0x6400a8101072a 0x2140898083037a 0x158c1ee84530086) (w 0x2941c4405b87be 0x4cc17680b70a8e 0x152c19c81d305d2 0x111402d80eb01da)) (q (w 0xe6c1ef83db0ac6 0x1404015854909ae 0x2407e800b000a 0x4041ca82c50b86) (w 0x20c0fb8019002a 0xae02180850226 0x74c17481330601 0x3ac076854b0672))) (q (q (w 0x3f400580050a02 0xe5416285c30012 0x6f400c80150202 0x1602180850106) (w 0x1408881b50a69 0x3f400580f90056 0x6400a8043072a 0x14ac00b84d2800b)) (q (w 0x151a002c395000a 0x5e1ca847b019e 0xa04015c0810115 0x7c41ca80cb0932) (w 0x151c00b8015000a 0xf640ee4017872a 0x39c11b81770932 0x40416280170012))))) (q (q (q (q (w 0x1400c81f10086 0xe542698395002a 0x5e118803c800b 0xb140e9806b04d5) (w 0x6c0e9804a8033 0x15c29240198032 0x1e00383ba8037 0x14a01ec16d0255)) (q (w 0x28409c404382da 0x14e068852a8097 0x53424c82630a55 0x151c26980cb01a2) (w 0x86010809280af 0x16e28180d10975 0x47a029c05309a5 0x161c00e809f0142))) (q (q (w 0x694162839502f2 0x4fa00ec12d0196 0x74096806b857a 0x21605081368107) (w 0x4b4041808b80c2 0x27a00ec0cb003a 0x74039408382fa 0x740b0815a803b)) (q (w 0x17414980f280e7 0x20c1ad81a1057a 0x167a041c2c502fa 0x67401b80b10286) (w 0x2340b98008811b 0x1834002408d8782 0x55a002c0a10b62 0x14f40e6843f07d6)))) (q (q (q (w 0x13c07c81050032 0x5a40468003000a 0x46400f80470a8a 0x123c00584c500de) (w 0x142404181a2800b 0x7403985db000a 0x31c013801f028a 0x660408608800b)) (q (w 0x1a4086802302dd 0x7410c8008803b 0x140ba80690032 0xc429f4019833a) (w 0xbc038835a803b 0x140ba801908ae 0x66002817506ba 0x6403382630009))) (q (q (w 0x3340108280800b 0x494002805d008a 0xa140224019809a 0xa4092801901ee) (w 0x2ac07b4019800a 0x1416280450052 0x28404f80188043 0xbe0028029058a)) (q (w 0x66c14c839700ad 0x1401482c500f6 0xe401780b5013e 0x8400c82c50502) (w 0x1402280cd0052 0x1402280cd0056 0x86150853c8033 0x15a015c05b0a11)))))) (w 0xb1411b809b004a 0x12c0050052 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(2,1761473),(3,999901933895573618),(5,1425454),(6,16980123835),(7,100615582826610),(8,2039994),(9,12618608874393092939858),(10,1917043),(11,64987621918987124745617555),(12,1761415),(13,16107700336),(14,15704752234),(15,1581239),(16,15436611686),(18,14429610108),(19,1278104),(20,1573020),(21,12886425658),(22,124258908258418),(25,97863179329587),(26,105565599457344),(29,129208119345182),(30,1823976541990764550),(33,68623768606604394096035633998932336674),(34,1573016),(36,1917115),(37,842273747042017394),(41,138551351017569),(42,85768417165343),(43,2064508),(44,124259780747378),(47,138550947733519),(48,16912957470),(49,16980123805),(51,1278096),(53,16979828850),(54,12550824050),(61,8670969634720803414173),(66,106115422724210),(67,139102986444914),(68,134154512908402),(69,1135013219506470942),(71,15772401839),(75,1099002567986659442),(79,122058274218099),(81,20605488376131206670254114306252963874),(83,129208120270962),(84,14295916658),(86,963886882650996851),(87,15436284006),(92,16624574865262352122691598),(102,1573008),(107,10470162529),(109,1572942),(110,15168323698),(111,134705946517679),(112,129208120131698),(113,1378164162030886930),(114,194621209395299),(119,15503966383),(120,15704997918),(121,15168364658),(122,1116998272918429726),(125,1522279351851835410),(127,139101174358161),(133,16644571256),(138,1135043459901522009),(139,8781690634858845749382),(141,8671010165468786425970),(142,1058464120469282930),(151,1581200),(154,12483190814),(157,76171182144862937690120394),(158,138548666589208),(159,139102986150002),(160,136903694426226),(162,1490998),(163,102265050898490),(164,16980517085),(165,102264782725178),(168,2064618),(178,108202698242195238399959087),(181,1117010367815032890),(184,71939757254711307595530378),(188,16912449561),(199,116009685147786),(209,15704997984),(217,138548935098399),(223,138550948593688),(227,1035945574924869696),(230,1035927976296177703),(237,1139539910891790493),(240,102265051160634),(247,126449676247070),(253,13245271208861257801798),(256,1085494517279621265),(263,131947905556510),(269,138553901662310),(275,100949475365906288218857486),(284,12483190880),(290,105557411618831),(298,12550750362),(305,12953297049),(312,127243907148985244444270679),(315,136903761952921),(319,1139540462862344349),(320,119311441690777),(331,1139541563380875469),(332,15705047146),(333,1139532765609566362),(344,36573843430029008950460454),(346,31131869222130632009891854),(352,1139531662541144217),(393,2908499),(395,71939757254709658328088714),(402,16175161566),(415,12617969311018801094687),(429,16912957536),(437,16912375838),(466,6442835983),(472,7969898747490334834833),(481,3449143),(483,2810167),(484,3547439),(500,3383607),(504,3547447),(514,1753174),(526,3514711),(538,1292558934397468686),(545,108202661326189092844003375),(550,1071983720075436198),(623,1085496717980893384),(628,16624574905800796888285198),(689,3449209),(691,3449175),(696,3481959),(702,11437526296992653131814),(725,1035930179346415643),(728,12550873242),(731,1071985919098314891),(739,16980476124),(744,3449191),(748,12953551001),(749,1581232),(767,13577312604388730871887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569185,get4 s2569185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xd2017c0530a8d 0xc604f839d028e 0x9414c811d0011 0xa40158399073e) (w 0x6400282c50062 0x1a40cb80b0804b 0x114014809d006b 0xd2023c005004a)) (q (w 0x6402380090132 0x140148045004a 0x70c0988016806b 0x26403e80650762) (w 0xdc01c80090502 0x11401480cd006a 0x160128019000a 0x7406582630925))) (q (q (w 0x176a00bc2990996 0xaf404340198246 0x9600a8151003b 0x110c0ac81290065) (w 0x52c11c403381da 0xe541ce8179001a 0xaf42554035808a 0xe60538058806f)) (q (w 0x126c02280630115 0x11e06a80cb006a 0x9c035808506b5 0xd60238035008a) (w 0x11e0228063004d 0x6fa026c035027a 0x1140268027010a 0xaa013c035008e)))) (q (q (q (w 0xe541ce805703b6 0x9c0008029002a 0xd600c8066802b 0x98c0134047802a) (w 0x541318046809b 0xa200ac0270002 0xaa023c01500d6 0xae02380570732)) (q (w 0xac02480150071 0x95414e80888073 0x3f400a806d01be 0x162023c0270002) (w 0xac00a8047059e 0xd400040158072 0x52000c015004e 0x23c000c001009a))) (q (q (w 0xae0008324802b 0xeea01ac0150015 0x38201cc3390002 0x407740478152) (w 0x3e03f800e809b 0xa40618037027d 0x4068803106b6 0x11240218270806f)) (q (w 0xba021c273088a 0x140c018839900d6 0xc600080370052 0x68a01bc13b0549) (w 0x5fc0ac4017802e 0xc0b8404f8222 0x3ac22681170386 0x29c02380f3009e))))) (q (q (q (q (w 0x2c1cf80170672 0x13e131846a8007 0xe74284809f03c1 0xe7c00b40538002) (w 0xde0008036802f 0x58c016818f0121 0x3ac0ac81570252 0x46c0e1844d0046)) (q (w 0x29c19c81f303e2 0xf241f880028047 0x374114833f083e 0x51403b805f022a) (w 0x14c0028405003e 0xe1cc80110016 0x2ec0c0818309d1 0xb6002840500ee))) (q (q (w 0x2e405e817f0869 0xe9400e805480af 0x3ac01680570082 0xc14b81c3089a) (w 0x10140a28077008e 0xce4053800b000a 0x13400f8053002e 0x29c02384de8007)) (q (w 0x142401281e0805b 0xf1c19f40258006 0x38401b82290046 0x74053833900ee) (w 0xc5c14f80e08047 0x440b580230b6e 0x5140028405008e 0x52c0678473003e)))) (q (q (q (w 0x29c19c850903c2 0x8e0018053004a 0x8c09382010059 0x33c2398053004a) (w 0x407780030a12 0x8e15e827e8007 0x33c00c804f00cd 0xaf416040258196)) (q (w 0xad405785ab0436 0x1dc00180250016 0x7c0a28005080a 0x60c0c080bb012a) (w 0x5415a800a804b 0x6040c180250a7a 0x1dc00b80030176 0x7c0a28005080a))) (q (q (w 0x6600c812e802b 0xc10d801d0959 0x17c00e84a6804b 0x9407680570082) (w 0x142028077018a 0x2c00a801f028a 0x15a00ec39d0032 0x2c00e81cd074a)) (q (w 0x51403b80150032 0xc00f8005080a 0xc9c0a485c68007 0x784131814a802b) (w 0x4d4001c0030a12 0x76000829a8033 0x1a012c00100f5 0x3fc00540018002)))))) (q (q (q (q (q (w 0x2e0028404800f 0x59415881fb0145 0x8c06b800701da 0x17fc1a3831f020e) (w 0x13040f7820f0086 0xc0c26384b50742 0x1334177800b04e6 0x131400c84c909a2)) (q (w 0x1e00180610006 0xc003801500c1 0xc25d80170022 0x12e400180f10072) (w 0x3ea001c003003e 0x39403a82430626 0x110c12e8259070e 0xfa42b8841d08b2))) (q (q (w 0x2b2003c3ed07de 0x74059824d00ca 0x1ac0304011857a 0x560018031026a) (w 0x5424d80d90989 0xe0018031097a 0x644001401582fa 0x660808002802f)) (q (w 0xa00ec0a10005 0x634001401f8336 0x5600a80e28047 0xa016c5b10005) (w 0x3400140318092 0x960128002801b 0xa01bc04b0005 0xd401840018002)))) (q (q (q (w 0xd600e80288007 0x14014801f0021 0x3e40114011808a 0x8e1ca802e803f) (w 0x8c00b802d0359 0x8c00680108047 0x8e019825e8023 0x7400683950365)) (q (w 0xd4008402d8022 0xdaa016c02d0023 0x360168011001a 0x22008c2bb0049) (w 0x8a000c001001e 0xfc4004c5670ba2 0x71c113840f0812 0x1400180db048a))) (q (q (w 0x1dc010851d0016 0x160a280390016 0x14007c02b0035 0xf7c1e18008800b) (w 0x36c1d281cb021e 0x1dc09080030016 0x3440e681450016 0xc01c8021000a)) (q (w 0x9dc0a04005801e 0x3401480270022 0x3b400f81108013 0x25a007c1290006) (w 0x110c1b482290592 0x159c2e883870026 0x4600680030ac6 0x3401e83e70029))))) (q (q (w 0x4c01f800e8027 0x14403c801107be 0x1c2be81570252 0xc0c00e80db03de) (w 0x3b425e84b50052 0x514006803b0992 0x42c13980f50006 0x14262800b0012)) (q (w 0xdc00c80008007 0xa40018027001a 0x5c2ec40018062 0x270002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569185 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1936 98),Z3665,(R (R u1 Z18 1) u2 2)⟩,⟨Z547,Z2253,Z3922,Z547⟩,⟨Z1069,(R (R Z2699 u84 84) u114 114),Z4049,Z1069⟩,⟨(R u61 Z1466 61),Z3086,(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩,⟨⟨Z172,Z2020,Z3745,Z172⟩,⟨(R u109 Z654 109),(R (R u109 Z2323 109) u125 125),Z3945,(R u109 Z654 109)⟩,⟨Z1191,Z2767,Z4073,Z1191⟩,⟨Z1542,Z3177,Z1542,Z1542⟩⟩,⟨⟨Z320,(R u34 Z2122 34),Z3817,Z320⟩,⟨(R u16 Z779 16),Z2375,(R (R Z3969 u79 79) u103 103),(R u16 Z779 16)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2880 u55 55) u64 64),(R Z4137 u112 112),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u98 Z1739 98),Z3328,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2197,Z3863,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2620 u55 55) u59 59),(R Z4022 u103 103),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1829 98),Z3540,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1943 98),Z3683,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z612 u80 80),Z2265,Z3926,(R Z612 u80 80)⟩,⟨Z1129,(R u61 Z2717 61),(R Z4056 u112 112),Z1129⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z225 65),Z2064,Z3761,(R u65 Z225 65)⟩,⟨Z702,(R (R u109 Z2328 109) u125 125),Z3950,Z702⟩,⟨Z1235,Z2782,Z4077,Z1235⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z3203 u64 64),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨Z391,(R u98 Z2148 98),Z3828,Z391⟩,⟨(R u16 Z783 16),Z2488,(R Z3975 u79 79),(R u16 Z783 16)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z2906 u128 128),Z4151,(R u90 (R u82 Z1328 82) 90)⟩,⟨Z1752,Z3339,Z1752,Z1752⟩⟩,⟨⟨(R u90 Z497 90),(R Z2221 u123 123),Z3881,(R u90 Z497 90)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R Z2645 u123 123),Z4028,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1404,Z2965,Z1404,Z1404⟩,⟨(R u98 Z1839 98),Z3572,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1979 u47 47) u55 55),Z3703,(R u65 Z117 65)⟩,⟨(R Z616 u80 80),(R u109 Z2303 109),Z3934,(R Z616 u80 80)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2736,Z4062,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u90 Z1527 90),(R (R Z3120 u123 123) u128 128),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u65 Z237 65),Z2094,Z3765,(R u65 Z237 65)⟩,⟨(R Z718 u80 80),Z2345,Z3958,(R Z718 u80 80)⟩,⟨(R u90 Z1267 90),(R (R Z2805 u86 86) u114 114),(R Z4109 u103 103),(R u90 Z1267 90)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z2157 98),Z3832,(R u1 Z420 1)⟩,⟨(R u16 Z787 16),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z3979 u79 79),(R u16 Z787 16)⟩,⟨Z1341,Z2912,Z4162,Z1341⟩,⟨Z1782,Z3464,Z1782,Z1782⟩⟩,⟨⟨Z519,Z2228,Z3900,Z519⟩,⟨Z963,Z2653,Z4032,Z963⟩,⟨Z1426,Z2994,Z1426,Z1426⟩,⟨(R u109 Z1886 109),Z3579,(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2011,Z3719,(R u65 Z127 65)⟩,⟨Z650,(R u109 Z2311 109),Z3939,Z650⟩,⟨Z1182,(R Z2747 u125 125),(R Z4067 u103 103),Z1182⟩,⟨(R u90 Z1533 90),(R u63 (R u61 Z3128 61) 63),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨Z288,Z2106,Z3789,Z288⟩,⟨(R Z723 u80 80),(R u109 Z2363 109),(R Z3964 u79 79),(R Z723 u80 80)⟩,⟨Z1274,(R u127 Z2843 127),Z4121,Z1274⟩,⟨(R u34 Z1723 34),(R u127 Z3260 127),(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2191 u47 47) u59 59),Z3858,(R u65 Z446 65)⟩,⟨(R u16 Z793 16),Z2594,Z4017,(R u16 Z793 16)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2936 u59 59),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1799,Z3525,Z1799,Z1799⟩⟩,⟨⟨Z532,Z2239,Z3915,Z532⟩,⟨Z1023,Z2681,(R Z4038 u103 103),Z1023⟩,⟨(R u90 Z1436 90),(R u90 Z3001 90),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u34 Z1910 34),Z3635,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1937 98),Z3668,(R u65 Z24 65)⟩,⟨Z554,Z2257,Z3923,Z554⟩,⟨(R (R Z1070 u81 81) u86 86),Z2700,Z4050,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u61 Z1467 61),(R (R Z3092 u59 59) u64 64),(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩,⟨⟨Z185,Z2028,Z3756,Z185⟩,⟨(R u109 Z663 109),(R (R u109 Z2325 109) u125 125),Z3946,(R u109 Z663 109)⟩,⟨Z1216,Z2768,Z4074,Z1216⟩,⟨(R u90 Z1545 90),(R u61 Z3183 61),(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨Z321,(R u34 Z2125 34),Z3823,Z321⟩,⟨(R u16 Z780 16),(R Z2381 u112 112),(R Z3970 u79 79),(R u16 Z780 16)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2881 u55 55) u64 64),(R Z4138 u112 112),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3333,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z455,Z2198,Z3866,Z455⟩,⟨(R u18 (R u1 Z838 1) 18),Z2633,Z4023,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1394,(R (R Z2961 u123 123) u125 125),Z1394,Z1394⟩,⟨(R u98 Z1836 98),Z3542,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1948 98),Z3684,(R u1 Z99 1)⟩,⟨(R Z613 u80 80),Z2269,(R Z3928 u103 103),(R Z613 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2730,Z4059,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3117,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z226 65),Z2068,Z3762,(R u65 Z226 65)⟩,⟨Z705,Z2329,(R Z3952 u112 112),Z705⟩,⟨(R Z1260 u26 26),Z2787,Z4078,(R Z1260 u26 26)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3220,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z2151 98),Z3829,(R Z401 u80 80)⟩,⟨(R u16 Z784 16),Z2513,(R Z3976 u79 79),(R u16 Z784 16)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z2907 u128 128),Z4157,(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1763,Z3388,Z1763,Z1763⟩⟩,⟨⟨Z512,(R Z2222 u123 123),Z3895,Z512⟩,⟨Z917,(R Z2646 u123 123),Z4029,Z917⟩,⟨(R u90 Z1421 90),Z2977,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u98 Z1841 98),Z3575,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1982 u47 47) u55 55),Z3704,(R u65 Z118 65)⟩,⟨(R Z617 u80 80),(R u109 Z2304 109),Z3935,(R Z617 u80 80)⟩,⟨Z1156,Z2738,Z4063,Z1156⟩,⟨Z1529,(R (R Z3122 u123 123) u128 128),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z238 65),(R u109 Z2096 109),Z3773,(R u65 Z238 65)⟩,⟨(R Z720 u80 80),(R Z2354 u45 45),Z3960,(R Z720 u80 80)⟩,⟨(R u90 Z1268 90),(R u127 Z2834 127),(R Z4111 u103 103),(R u90 Z1268 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3225 u125 125) u128 128),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2160 98),Z3835,(R u1 Z421 1)⟩,⟨(R u16 Z789 16),(R u34 (R u18 Z2551 18) 34),(R Z3980 u79 79),(R u16 Z789 16)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u61 Z2917 61),Z4164,(R (R Z1363 u31 31) u59 59)⟩,⟨Z1792,Z3465,Z1792,Z1792⟩⟩,⟨⟨Z522,Z2229,Z3902,Z522⟩,⟨(R (R Z964 u81 81) u84 84),Z2665,Z4033,(R (R Z964 u81 81) u84 84)⟩,⟨Z1430,(R u90 Z2995 90),Z1430,Z1430⟩,⟨(R u109 Z1898 109),Z3613,(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2013,Z3721,(R u65 Z128 65)⟩,⟨(R u109 Z651 109),(R u109 Z2313 109),(R Z3940 u79 79),(R u109 Z651 109)⟩,⟨Z1186,(R Z2748 u125 125),Z4068,Z1186⟩,⟨Z1536,(R u63 (R u61 Z3135 61) 63),Z1536,Z1536⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u109 Z2109 109),Z3791,(R (R Z296 u66 66) u86 86)⟩,⟨(R u16 Z726 16),(R u109 Z2364 109),(R Z3965 u79 79),(R u16 Z726 16)⟩,⟨Z1280,(R u127 Z2847 127),Z4123,Z1280⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2193 u47 47) u59 59),Z3860,(R u65 Z447 65)⟩,⟨(R u16 Z795 16),(R (R Z2615 u55 55) u59 59),Z4018,(R u16 Z795 16)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2946,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3536,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z541,Z2240,Z3917,Z541⟩,⟨Z1048,Z2690,Z4039,Z1048⟩,⟨Z1439,(R u90 Z3004 90),Z1439,Z1439⟩,⟨(R u34 Z1911 34),Z3637,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1938 98),Z3670,(R u65 Z25 65)⟩,⟨Z558,Z2258,Z3924,Z558⟩,⟨(R (R Z1072 u81 81) u86 86),(R u61 Z2705 61),(R Z4053 u103 103),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1490,(R (R Z3093 u59 59) u64 64),Z1490,Z1490⟩⟩,⟨⟨(R u1 Z207 1),Z2053,Z3758,(R u1 Z207 1)⟩,⟨(R u109 Z664 109),(R (R u109 Z2326 109) u125 125),Z3947,(R u109 Z664 109)⟩,⟨Z1217,Z2778,Z4075,Z1217⟩,⟨Z1606,(R u61 Z3185 61),Z1606,Z1606⟩⟩,⟨⟨(R u16 Z361 16),(R u34 Z2128 34),Z3826,(R u16 Z361 16)⟩,⟨(R u16 Z781 16),(R u127 (R u109 Z2420 109) 127),(R (R Z3972 u79 79) u112 112),(R u16 Z781 16)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2883 u55 55) u64 64),(R Z4139 u112 112),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1746,Z3335,Z1746,Z1746⟩⟩,⟨⟨Z486,(R Z2217 u123 123),Z3874,Z486⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2641 u123 123),(R Z4025 u112 112),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1401,(R Z2963 u125 125),Z1401,Z1401⟩,⟨(R u98 Z1837 98),Z3543,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1949 98),Z3686,(R u1 Z100 1)⟩,⟨(R Z614 u80 80),(R Z2270 u112 112),Z3929,(R Z614 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2732,Z4060,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z231 65),(R Z2089 u45 45),Z3763,(R u65 Z231 65)⟩,⟨Z714,Z2341,Z3955,Z714⟩,⟨(R u90 Z1262 90),Z2793,(R Z4085 u112 112),(R u90 Z1262 90)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3222,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z2152 98),Z3830,(R Z403 u80 80)⟩,⟨(R u16 Z785 16),Z2525,(R Z3977 u79 79),(R u16 Z785 16)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z2909 u128 128),Z4159,(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1780,Z3460,Z1780,Z1780⟩⟩,⟨⟨Z516,Z2223,Z3896,Z516⟩,⟨Z935,Z2647,Z4030,Z935⟩,⟨(R u90 Z1423 90),(R Z2990 u26 26),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z1852,Z3577,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1983 u47 47) u55 55),Z3706,(R u65 Z125 65)⟩,⟨Z618,(R u109 Z2306 109),Z3936,Z618⟩,⟨(R Z1177 u95 95),Z2739,Z4064,(R Z1177 u95 95)⟩,⟨Z1530,(R u63 (R u61 Z3125 61) 63),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z2102 109),Z3784,(R u65 Z239 65)⟩,⟨(R Z721 u80 80),(R u109 Z2361 109),(R Z3961 u79 79),(R Z721 u80 80)⟩,⟨(R u90 Z1271 90),(R u127 Z2837 127),(R Z4113 u103 103),(R u90 Z1271 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3226 u125 125) u128 128),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2163 98),Z3849,(R u1 Z426 1)⟩,⟨(R u16 Z790 16),(R u34 (R u18 Z2560 18) 34),Z3981,(R u16 Z790 16)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u61 Z2919 61),Z4166,(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3495,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨Z528,Z2230,Z3903,Z528⟩,⟨(R (R Z966 u81 81) u84 84),Z2678,Z4034,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 Z1432 90),Z2997,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z1901 u97 97) u103 103),Z3620,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2014,Z3722,(R u65 Z129 65)⟩,⟨Z652,(R u109 Z2315 109),Z3943,Z652⟩,⟨Z1189,(R Z2752 u125 125),(R Z4070 u112 112),Z1189⟩,⟨(R u90 Z1538 90),(R u63 (R u61 Z3137 61) 63),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨Z300,(R Z2114 u97 97),Z3792,Z300⟩,⟨(R (R Z750 u31 31) u47 47),(R u109 Z2365 109),(R Z3966 u79 79),(R (R Z750 u31 31) u47 47)⟩,⟨(R Z1287 u81 81),(R u127 Z2850 127),(R Z4135 u112 112),(R Z1287 u81 81)⟩,⟨(R u98 Z1735 98),Z3325,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2195 u47 47) u59 59),Z3861,(R u65 Z449 65)⟩,⟨(R u16 Z796 16),(R (R Z2616 u55 55) u59 59),Z4019,(R u16 Z796 16)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2948,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),Z3538,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z542,Z2242,Z3918,Z542⟩,⟨Z1064,(R (R Z2696 u84 84) u114 114),(R Z4041 u112 112),Z1064⟩,⟨Z1447,(R u90 Z3007 90),Z1447,Z1447⟩,⟨(R u34 Z1916 34),Z3639,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1942 98),Z3680,(R u65 Z28 65)⟩,⟨(R u16 Z571 16),Z2259,Z3925,(R u16 Z571 16)⟩,⟨(R u18 Z1089 18),(R u61 Z2708 61),Z4054,(R u18 Z1089 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3094 u59 59) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z213 1),Z2056,Z3760,(R u1 Z213 1)⟩,⟨(R Z665 u79 79),(R (R u109 Z2327 109) u125 125),(R Z3949 u103 103),(R Z665 u79 79)⟩,⟨Z1228,Z2781,Z4076,Z1228⟩,⟨Z1643,Z3194,Z1643,Z1643⟩⟩,⟨⟨Z382,(R u98 Z2145 98),Z3827,Z382⟩,⟨(R u16 Z782 16),(R (R Z2456 u47 47) u64 64),(R Z3973 u79 79),(R u16 Z782 16)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2884 u55 55) u64 64),(R Z4140 u112 112),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1751,Z3337,Z1751,Z1751⟩⟩,⟨⟨Z489,(R Z2219 u123 123),Z3875,Z489⟩,⟨(R u18 Z896 18),(R Z2642 u123 123),Z4026,(R u18 Z896 18)⟩,⟨Z1403,(R (R Z2964 u123 123) u125 125),Z1403,Z1403⟩,⟨(R u98 Z1838 98),Z3560,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1950 98),Z3688,(R u65 Z116 65)⟩,⟨Z615,(R Z2271 u112 112),(R Z3931 u112 112),Z615⟩,⟨(R (R Z1154 u31 31) u55 55),Z2733,Z4061,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1500,(R (R Z3119 u123 123) u128 128),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z2091 109),Z3764,(R u65 Z232 65)⟩,⟨Z717,Z2343,Z3956,Z717⟩,⟨(R u90 Z1265 90),(R (R Z2802 u86 86) u114 114),(R (R Z4105 u103 103) u112 112),(R u90 Z1265 90)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3223,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z2154 98),Z3831,(R Z404 u80 80)⟩,⟨(R u16 Z786 16),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z3978 u79 79),(R u16 Z786 16)⟩,⟨(R u90 Z1337 90),(R Z2910 u128 128),Z4161,(R u90 Z1337 90)⟩,⟨Z1781,Z3463,Z1781,Z1781⟩⟩,⟨⟨Z518,Z2224,(R Z3897 u79 79),Z518⟩,⟨Z962,Z2652,Z4031,Z962⟩,⟨(R u90 Z1424 90),Z2992,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z1877 u45 45),Z3578,(R Z1877 u45 45),(R Z1877 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1984 u47 47) u55 55),Z3716,(R u65 Z126 65)⟩,⟨Z621,(R u109 Z2307 109),Z3937,Z621⟩,⟨(R Z1179 u95 95),Z2745,Z4065,(R Z1179 u95 95)⟩,⟨(R u90 Z1532 90),(R u63 (R u61 Z3126 61) 63),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨Z275,(R u109 Z2103 109),Z3787,Z275⟩,⟨Z722,(R u109 Z2362 109),(R Z3963 u79 79),Z722⟩,⟨Z1273,(R u127 Z2841 127),(R Z4115 u112 112),Z1273⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3227 u125 125) u128 128),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z443 65),Z2170,Z3854,(R u65 Z443 65)⟩,⟨(R u16 Z792 16),(R u34 (R u18 Z2561 18) 34),Z4015,(R u16 Z792 16)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2932,Z4167,(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R Z1795 u97 97) u103 103),Z3496,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨Z531,Z2235,(R Z3909 u112 112),Z531⟩,⟨(R u18 Z981 18),Z2679,Z4035,(R u18 Z981 18)⟩,⟨(R u90 Z1433 90),(R u90 Z2998 90),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z1905,Z3632,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2019,Z3724,(R u65 Z130 65)⟩,⟨(R u109 Z653 109),(R u109 Z2320 109),Z3944,(R u109 Z653 109)⟩,⟨Z1190,Z2753,Z4071,Z1190⟩,⟨(R u90 Z1539 90),(R u63 (R u61 Z3139 61) 63),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨Z316,Z2117,Z3813,Z316⟩,⟨(R u16 Z778 16),Z2374,(R Z3967 u79 79),(R u16 Z778 16)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2859,(R Z4136 u112 112),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u98 Z1736 98),Z3327,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2196 u47 47) u59 59),Z3862,(R u65 Z450 65)⟩,⟨(R u16 Z797 16),(R (R Z2619 u55 55) u59 59),Z4020,(R u16 Z797 16)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3539,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z546,Z2252,(R Z3919 u79 79),Z546⟩,⟨Z1065,(R (R Z2697 u84 84) u114 114),Z4044,Z1065⟩,⟨(R u61 Z1465 61),(R Z3012 u114 114),(R u61 Z1465 61),(R u61 Z1465 61)⟩,⟨(R u98 Z1932 98),Z3661,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
