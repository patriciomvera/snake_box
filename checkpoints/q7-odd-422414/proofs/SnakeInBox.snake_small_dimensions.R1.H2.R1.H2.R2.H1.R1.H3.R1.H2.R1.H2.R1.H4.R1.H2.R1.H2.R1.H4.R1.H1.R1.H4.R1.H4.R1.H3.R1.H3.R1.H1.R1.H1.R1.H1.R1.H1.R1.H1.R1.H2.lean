import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225878470707) (lf 14832803997) (lf 136351119769646)) (node (lf 7674638256168252850316) (lf 1126003273486385306) (lf 495455339820105802) (lf 7674638256168252850316)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 1126034063570518226) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 133605092909203) (lf 8658034801) (lf 102816082649227))) (node (node (lf 110510650499207) (lf 3825639475) (lf 14832836817) (lf 136351925076026)) (node (lf 99516071190675) (lf 864795044384964764) (lf 1941613) (lf 99516071190675)) (node (lf 12953329821) (lf 6241755211) (lf 136355885252788) (lf 12953329821)) (node (lf 15906250925) (lf 65426915254355) (lf 3293509) (lf 15906250925))) (node (node (lf 13624369291) (lf 12282380454) (lf 1892455) (lf 133055269191766)) (node (lf 100615582834823) (lf 12953452704) (lf 7584210991) (lf 100615582834823)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 136905641238745) (lf 127005338443943)) (node (lf 96768768688270) (lf 972895731106496662) (lf 105563317338136) (lf 96768768688270))) (node (node (lf 113811198713999) (lf 1531963) (lf 66527500755017) (lf 113811198713999)) (node (lf 972865490711134356) (lf 127007083520135) (lf 1990771) (lf 972865490711134356)) (node (lf 11879653513) (lf 16174948559) (lf 1056887) (lf 11879653513)) (node (lf 132504104607919) (lf 14564368537) (lf 136349911810076) (lf 132504104607919)))) (node (node (node (lf 9799024774) (lf 100617462112403) (lf 778327) (lf 117659958689846)) (node (lf 10134659219) (lf 4362575931) (lf 130307900334251) (lf 10134659219)) (node (lf 8117414155484147122316) (lf 5302231115) (lf 1126033512673722546) (lf 8117414155484147122316)) (node (lf 837765199746654346) (lf 133055269986450) (lf 3227907) (lf 837765199746654346))) (node (node (lf 900812294652502150) (lf 12685058197) (lf 122060556402896) (lf 128655746220096)) (node (lf 99516339658901) (lf 4228341815) (lf 7584194605) (lf 99516339658901)) (node (lf 12953329809) (lf 15906480331) (lf 8121147447) (lf 12953329809)) (node (lf 8707709976289488486540) (lf 4353854987594686316566) (lf 3252619) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 100617260679318) (lf 4353927053985891008550) (lf 133056342933606)) (node (lf 819738705199775878) (lf 1745101) (lf 7449927759) (lf 819738705199775878)) (node (lf 100617059360903) (lf 999913480378728646) (lf 136905574121688) (lf 100617059360903)) (node (lf 35737416622125) (lf 48934106603545) (lf 131951596797976) (lf 35737416622125))) (node (node (lf 927820697673220230) (lf 279256166205571098) (lf 132506789404841) (lf 927820697673220230)) (node (lf 1269787) (lf 127008023044231) (lf 531488535422320690) (lf 1269787)) (node (lf 1400875) (lf 132505178579089) (lf 974959) (lf 1400875)) (node (lf 132503030833297) (lf 136903761928345) (lf 1572928) (lf 132503030833297)))) (node (node (node (lf 10134610055) (lf 133602810945683) (lf 1827023) (lf 133053121708086)) (node (lf 10403111059) (lf 106115557187757) (lf 138004481728715) (lf 10403111059)) (node (lf 35736342732825) (lf 113813212455051) (lf 8121131093) (lf 35736342732825)) (node (lf 1053944579064422538) (lf 14832836821) (lf 3178789) (lf 1053944579064422538))) (node (node (lf 9597722763) (lf 1499191) (lf 120960776274080) (lf 126457662455886)) (node (lf 954862087250813074) (lf 4722659250934311747632) (lf 132507057627309) (lf 954862087250813074)) (node (lf 1482921) (lf 14027432077) (lf 7986798679) (lf 1482921)) (node (lf 4058562945784431853582) (lf 122610110881943) (lf 102264245534736) (lf 4058562945784431853582))) (node (node (lf 1171471) (lf 66524816023607) (lf 127558852821190) (lf 136355146301546)) (node (lf 963870385950048390) (lf 56630151028807) (lf 132507057856721) (lf 963870385950048390)) (node (lf 819750800968704134) (lf 999913480378695822) (lf 16846315707) (lf 819750800968704134)) (node (lf 62126769446929) (lf 136903762043093) (lf 102265050841116) (lf 62126769446929))) (node (node (lf 1187857) (lf 138001394393243) (lf 136905372803241) (lf 1187857)) (node (lf 102814874558611) (lf 1035945575462789254) (lf 138005152948403) (lf 102814874558611)) (node (lf 10994520702001000833034) (lf 16174948497) (lf 909375) (lf 10994520702001000833034)) (node (lf 132504104607889) (lf 51683221192778) (lf 1917034) (lf 132504104607889)))) (node (node (node (lf 13355901063) (lf 133603213598867) (lf 14967087265) (lf 126456320278586)) (node (lf 14161240211) (lf 106115557138589) (lf 1126029664987136170) (lf 14161240211)) (node (lf 106113677893785) (lf 113263389532298) (lf 134706483601589) (lf 106113677893785)) (node (lf 11611234445) (lf 14832803989) (lf 3244331) (lf 11611234445))) (node (node (lf 10403045515) (lf 4353710855362368028694) (lf 133606435250403) (lf 136353267253326)) (node (lf 47830433718279) (lf 106115557105825) (lf 131957301805228) (lf 47830433718279)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 4722911483303528562776) (lf 56628540203047)) (node (lf 97318524510351) (lf 122609976533143) (lf 136349106503696) (lf 97318524510351))) (node (node (lf 96216999387275) (lf 35737953542169) (lf 127558852591782) (lf 96216999387275)) (node (lf 119307817394327) (lf 56630687883271) (lf 132506990739664) (lf 119307817394327)) (node (lf 3825606697) (lf 14027448525) (lf 70376529690716) (lf 3825606697)) (node (lf 106114751783081) (lf 14564384921) (lf 126454307012636) (lf 106114751783081))) (node (node (lf 114910844559503) (lf 138001260044443) (lf 1117020816129196200) (lf 114910844559503)) (node (lf 102265051635850) (lf 13490512009) (lf 138005018599635) (lf 102265051635850)) (node (lf 129204361732267) (lf 7718232147) (lf 2048222) (lf 129204361732267)) (node (lf 8855301943827497320592) (lf 1810525) (lf 105564793733166) (lf 8855301943827497320592))))) (node (node (node (node (lf 1138823) (lf 63225610002451) (lf 14832738461) (lf 102266795671606)) (node (lf 7674638256168252850312) (lf 1126002723126591642) (lf 495455339820105770) (lf 7674638256168252850312)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 1126034063570518194) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 133055269994707) (lf 8658034753) (lf 129205167055019))) (node (node (lf 92919001391241) (lf 12685058227) (lf 14832836769) (lf 113262583201856)) (node (lf 99516339626131) (lf 4362592315) (lf 7584194667) (lf 99516339626131)) (node (lf 106113677861009) (lf 7315628109) (lf 8121147507) (lf 106113677861009)) (node (lf 12684992653) (lf 4353854988144777773126) (lf 3342661) (lf 12684992653))) (node (node (lf 13624500363) (lf 12282380438) (lf 4353927054535982596166) (lf 136353804124246)) (node (lf 118209782161559) (lf 178126521466952) (lf 7449960551) (lf 118209782161559)) (node (lf 100616656707719) (lf 114912858300615) (lf 136905574121688) (lf 100616656707719)) (node (lf 96768768655502) (lf 999917878962077846) (lf 113259898847256) (lf 96768768655502))) (node (node (lf 113811198697611) (lf 34638576050203) (lf 66528037642281) (lf 113811198697611)) (node (lf 972861642219094152) (lf 127008023109831) (lf 63228563054643) (lf 972861642219094152)) (node (lf 15637815465) (lf 14027448465) (lf 1056879) (lf 15637815465)) (node (lf 132503030849681) (lf 16711885001) (lf 1425454) (lf 132503030849681)))) (node (node (node (lf 9597689991) (lf 133602945179827) (lf 778319) (lf 126456051843126)) (node (lf 10403094675) (lf 4094124061) (lf 138004616011979) (lf 10403094675)) (node (lf 8117414157133615890572) (lf 7181295691) (lf 2007157) (lf 8117414157133615890572)) (node (lf 1053944579064430763) (lf 14564368595) (lf 3293443) (lf 1053944579064430763))) (node (node (lf 900812294652559497) (lf 16443220149) (lf 122060556402848) (lf 131954281152576)) (node (lf 117108525703317) (lf 4228341807) (lf 132507057873101) (lf 117108525703317)) (node (lf 864779649611399312) (lf 13758980237) (lf 7986896999) (lf 864779649611399312)) (node (lf 1433647) (lf 122610110882003) (lf 3187075) (lf 1433647))) (node (node (lf 112710479126669) (lf 31339772813337) (lf 128108608643239) (lf 136354877866086)) (node (lf 963853893275631750) (lf 14228750536) (lf 7449927727) (lf 963853893275631750)) (node (lf 127005875364007) (lf 8191291231262545068174) (lf 16712007896) (lf 127005875364007)) (node (lf 35737416622097) (lf 48934106505241) (lf 136349643374616) (lf 35737416622097))) (node (node (lf 927837190414786698) (lf 103916399648939) (lf 136904835915977) (lf 927837190414786698)) (node (lf 3959660571) (lf 1035945575865450695) (lf 531487984525656114) (lf 3959660571)) (node (lf 58827026571307) (lf 16174948553) (lf 974943) (lf 58827026571307)) (node (lf 106114751733905) (lf 9150562459341049888920) (lf 1687630) (lf 106114751733905)))) (node (node (node (lf 11208351879) (lf 102816619585683) (lf 14967038159) (lf 136351656640566)) (node (lf 12013723795) (lf 106115557187741) (lf 138004481728683) (lf 12013723795)) (node (lf 35736342732817) (lf 129206375243915) (lf 8121131061) (lf 35736342732817)) (node (lf 1417261) (lf 16443449557) (lf 3309861) (lf 1417261))) (node (node (lf 10403029131) (lf 31339772796967) (lf 1859683) (lf 128656685744206)) (node (lf 954862087519248530) (lf 4722659250934311747616) (lf 131957302051020) (lf 954862087519248530)) (node (lf 1482925) (lf 15906611405) (lf 7986798647) (lf 1482925)) (node (lf 4058562945784431820814) (lf 119311441649815) (lf 105562780467216) (lf 4058562945784431820814))) (node (node (lf 43431850270731) (lf 31339772715033) (lf 127558852821158) (lf 133057014022256)) (node (lf 1253401) (lf 56630687899719) (lf 132507057856689) (lf 1253401)) (node (lf 1035927981531660455) (lf 999912930287337614) (lf 16846250171) (lf 1035927981531660455)) (node (lf 106114751783085) (lf 119311441764505) (lf 105563585773596) (lf 106114751783085))) (node (node (lf 88520417992841) (lf 102816351084699) (lf 132506789159081) (lf 88520417992841)) (node (lf 102814874558603) (lf 14027399367) (lf 134706483716307) (lf 102814874558603)) (node (lf 10994736881380184383498) (lf 8855378520966094717072) (lf 778303) (lf 10994736881380184383498)) (node (lf 7084346957107568115856) (lf 51683221192730) (lf 1966192) (lf 7084346957107568115856)))) (node (node (node (lf 13356032135) (lf 837769598330101906) (lf 14967054545) (lf 128655343566906)) (node (lf 14161436819) (lf 106115557073053) (lf 1062978719843958954) (lf 14161436819)) (node (lf 10805813401) (lf 128656552321162) (lf 136905641074869) (lf 10805813401)) (node (lf 15906218155) (lf 16443416725) (lf 3162419) (lf 15906218155))) (node (node (lf 11476787339) (lf 4353710854812276670486) (lf 15705358563) (lf 126458199326806)) (node (lf 47832447000599) (lf 12953551024) (lf 7584211051) (lf 47832447000599)) (node (lf 56628540137479) (lf 1695823) (lf 4722911483303528562744) (lf 56628540137479)) (node (lf 97318524477583) (lf 999917878962176198) (lf 1245208) (lf 97318524477583))) (node (node (lf 113809185431691) (lf 35737953443865) (lf 127008761233574) (lf 113809185431691)) (node (lf 119307817394325) (lf 118211393167559) (lf 132506990739632) (lf 119307817394325)) (node (lf 11879653543) (lf 132505178595533) (lf 70376529690684) (lf 11879653543)) (node (lf 97318524493969) (lf 136903762043081) (lf 128653330300956) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 1117024664621220008) (lf 6493974569610265067656)) (node (lf 102264984453258) (lf 14564335817) (lf 138005018599603) (lf 102264984453258)) (node (lf 102815948431499) (lf 133605092925651) (lf 1056889) (lf 102815948431499)) (node (lf 8855301943827497287824) (lf 761941) (lf 126455514972206) (lf 8855301943827497287824))))) (node (node (node (node (lf 1204359) (lf 11289920813158069854226) (lf 121510263619740) (lf 105565330604086)) (node (lf 7674638256168252833928) (lf 1548349) (lf 495455339819909162) (lf 7674638256168252833928)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 1126034063570387122) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 117661972979858) (lf 8657969217) (lf 129204361715851))) (node (node (lf 110512261243017) (lf 12148170901) (lf 14832771233) (lf 117660629778496)) (node (lf 117108525670547) (lf 4362592311) (lf 7315742765) (lf 117108525670547)) (node (lf 10805780625) (lf 14027432139) (lf 8121147495) (lf 10805780625)) (node (lf 15906349229) (lf 4353854988144777773078) (lf 3318163) (lf 15906349229))) (node (node (lf 7453250302387237781643) (lf 100617260679318) (lf 4353927054535982596134) (lf 128658296356966)) (node (lf 118209782145171) (lf 1679561) (lf 7449960527) (lf 118209782145171)) (node (lf 127005875314855) (lf 114912858267791) (lf 16712106216) (lf 127005875314855)) (node (lf 96218677297294) (lf 999917328870719638) (lf 126454038577176) (lf 96218677297294))) (node (node (lf 113811198697607) (lf 279256166205636650) (lf 136905372803303) (lf 113811198697607)) (node (lf 972865490711134344) (lf 118211393151111) (lf 531488535422451794) (lf 972865490711134344)) (node (lf 15637749897) (lf 16174948557) (lf 1056863) (lf 15637749897)) (node (lf 106114751766673) (lf 14564270233) (lf 1490998) (lf 106114751766673)))) (node (node (node (lf 10134560903) (lf 102816485367955) (lf 6376054863) (lf 128655075131446)) (node (lf 12013707411) (lf 4362575901) (lf 138004616011947) (lf 12013707411)) (node (lf 1318945) (lf 5302214667) (lf 8121131123) (lf 1318945)) (node (lf 1053937981860438154) (lf 14832804051) (lf 3350935) (lf 1053937981860438154))) (node (node (lf 1138699) (lf 16443154581) (lf 122060556337312) (lf 136352327729216)) (node (lf 117110136348821) (lf 4228309039) (lf 132507057873069) (lf 117110136348821)) (node (lf 160532187676712) (lf 14832771277) (lf 7986896983) (lf 160532187676712)) (node (lf 4058562945784431853606) (lf 119311441748167) (lf 1179664) (lf 4058562945784431853606))) (node (node (lf 918828891648401546) (lf 66524279136309) (lf 128108608413863) (lf 131957099724906)) (node (lf 963870386017198226) (lf 1630279) (lf 7449731119) (lf 963870386017198226)) (node (lf 127005338427527) (lf 936862535504150670) (lf 136905574121688) (lf 127005338427527)) (node (lf 62126769446959) (lf 66526426882073) (lf 1277980) (lf 62126769446959))) (node (node (lf 927837190414786694) (lf 138001394393267) (lf 136904835915945) (lf 927837190414786694)) (node (lf 3959644171) (lf 963883583378350214) (lf 138005152948451) (lf 3959644171)) (node (lf 58827831894059) (lf 14027399313) (lf 974911) (lf 58827831894059)) (node (lf 132504104607913) (lf 6241804363) (lf 1753174) (lf 132504104607913)))) (node (node (node (lf 13355835527) (lf 133603213631667) (lf 14967087321) (lf 113262180548666)) (node (lf 14161207443) (lf 103916399665309) (lf 138004481532075) (lf 14161207443)) (node (lf 35736342700049) (lf 129206509461643) (lf 136905641320661) (lf 35736342700049)) (node (lf 11879686315) (lf 14564368533) (lf 3326245) (lf 11879686315))) (node (node (lf 11476770955) (lf 4353710855362368127014) (lf 63229100089443) (lf 131955220676686)) (node (lf 1237015) (lf 4722659250934311682080) (lf 131957302050988) (lf 1237015)) (node (lf 12081004712) (lf 14832738445) (lf 7986667575) (lf 12081004712)) (node (lf 4058562945234340462606) (lf 122609976631495) (lf 128652524994576) (lf 4058562945234340462606))) (node (node (lf 43431850270727) (lf 66524279136297) (lf 1044962122311188646) (lf 136355548954736)) (node (lf 31338296188951) (lf 56630687948871) (lf 132507057660081) (lf 31338296188951)) (node (lf 1035923583082487942) (lf 1712209) (lf 138004951548090) (lf 1035923583082487942)) (node (lf 97318524526737) (lf 14564384969) (lf 113260167282716) (lf 97318524526737))) (node (node (lf 97317584773263) (lf 138001260109995) (lf 1117024664621465768) (lf 97317584773263)) (node (lf 85772310036618) (lf 14564270279) (lf 134706483716275) (lf 85772310036618)) (node (lf 102816082665643) (lf 1728595) (lf 576525630872207422) (lf 102816082665643)) (node (lf 8855301943827497320616) (lf 51683221127194) (lf 1982578) (lf 8855301943827497320616)))) (node (node (node (lf 7305658333200028598407) (lf 1089971177462849682) (lf 14967054497) (lf 131953878499386)) (node (lf 7748434236364146507923) (lf 864795044787683500) (lf 1126029664986939562) (lf 7748434236364146507923)) (node (lf 106113677893777) (lf 128656686538890) (lf 136355885498580) (lf 106113677893777)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 3178821) (lf 12685025453))) (node (node (lf 13624270987) (lf 100617327796375) (lf 16242229475) (lf 128657222615126)) (node (lf 100615582834835) (lf 12953551008) (lf 7584211047) (lf 100615582834835)) (node (lf 100617059377319) (lf 4058707078566841499718) (lf 4722911483303528431672) (lf 100617059377319)) (node (lf 96218744414351) (lf 8191327264458147414166) (lf 100065759117336) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 66524816023577) (lf 1908841) (lf 96216999387271)) (node (lf 720660063086346376) (lf 127007486189767) (lf 132506990543024) (lf 720660063086346376)) (node (lf 11342766217) (lf 14027448521) (lf 70376529559612) (lf 11342766217)) (node (lf 132503030849705) (lf 136903762043033) (lf 131951865233436) (lf 132503030849705))) (node (node (lf 7674566190327676371080) (lf 1126003273486450858) (lf 1925227) (lf 7674566190327676371080)) (node (lf 1286173) (lf 15638077641) (lf 138005018468531) (lf 1286173)) (node (lf 129205167038635) (lf 118211795902611) (lf 1056881) (lf 129205167038635)) (node (lf 8855301943827363070096) (lf 761933) (lf 128654538260526) (lf 8855301943827363070096))))) (node (node (node (node (lf 1204363) (lf 102816619602099) (lf 1826911) (lf 113261912113206)) (node (lf 3422773267) (lf 35738222026781) (lf 495454789460115498) (lf 3422773267)) (node (lf 8117414157133615939724) (lf 1663051) (lf 1099011914909499570) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 133055135768722) (lf 3162371) (lf 129205167022219))) (node (node (lf 900812294115631238) (lf 16443154611) (lf 14564335777) (lf 126456722931776)) (node (lf 117110136283283) (lf 4362592303) (lf 7584194637) (lf 117110136283283)) (node (lf 12953329817) (lf 14832738507) (lf 8121147479) (lf 12953329817)) (node (lf 15906218125) (lf 4353854988144777674774) (lf 3309923) (lf 15906218125))) (node (node (lf 86321394720907) (lf 12282282134) (lf 4353927054535982366758) (lf 131956831289446)) (node (lf 118209782145159) (lf 1745097) (lf 7449960495) (lf 118209782145159)) (node (lf 127004935774343) (lf 113813078204559) (lf 16712106200) (lf 127004935774343)) (node (lf 1450033) (lf 1777753) (lf 128653061865496) (lf 1450033))) (node (node (lf 783705509597364358) (lf 279256166205636634) (lf 132506789404873) (lf 783705509597364358)) (node (lf 972865490711117960) (lf 127007486173319) (lf 531488535422451762) (lf 972865490711117960)) (node (lf 1044931881915957384) (lf 14027432081) (lf 1056831) (lf 1044931881915957384)) (node (lf 132504104607917) (lf 16711884953) (lf 1523770) (lf 132504104607917)))) (node (node (node (lf 11208302727) (lf 133603213615283) (lf 1827031) (lf 131953610063926)) (node (lf 14161191059) (lf 106115557187765) (lf 130307900137643) (lf 14161191059)) (node (lf 18143888220177) (lf 129206509478091) (lf 7852679253) (lf 18143888220177)) (node (lf 1053944578930204810) (lf 16443416787) (lf 3244315) (lf 1053944578930204810))) (node (node (lf 2885804043) (lf 1098981675319574676) (lf 122060287901856) (lf 117661569302606)) (node (lf 954848893111279762) (lf 1581121) (lf 130307900154029) (lf 954848893111279762)) (node (lf 1417385) (lf 15906513101) (lf 7986896951) (lf 1417385)) (node (lf 4058499894839557275662) (lf 119311441748119) (lf 95667175669776) (lf 4058499894839557275662))) (node (node (lf 918828892453707914) (lf 35737953558553) (lf 127008828350631) (lf 133056611369066)) (node (lf 963870386017198214) (lf 47834058006599) (lf 1974385) (lf 963870386017198214)) (node (lf 127005875298439) (lf 999913480378728590) (lf 16846315755) (lf 127005875298439)) (node (lf 62125695688721) (lf 14564384981) (lf 100066027552796) (lf 62125695688721))) (node (node (lf 927837190347636870) (lf 138001394393259) (lf 136905372803273) (lf 927837190347636870)) (node (lf 10404224881745549475850) (lf 1035941177416278150) (lf 138005152948435) (lf 10404224881745549475850)) (node (lf 58827026554891) (lf 132505178546321) (lf 909407) (lf 58827026554891)) (node (lf 132503030800529) (lf 6241804315) (lf 1884262) (lf 132503030800529)))) (node (node (node (lf 11208417415) (lf 133602945163411) (lf 14967087313) (lf 117660227125306)) (node (lf 12013756563) (lf 103916399599773) (lf 1126029664987136202) (lf 12013756563)) (node (lf 88521223381137) (lf 128656686547147) (lf 136905641320629) (lf 88521223381137)) (node (lf 12684992683) (lf 16443482325) (lf 3162411) (lf 12684992683))) (node (node (lf 13624254603) (lf 4353710855362368126998) (lf 194620672491619) (lf 133054732320846)) (node (lf 47830433718291) (lf 4722659250934043246624) (lf 130307833036972) (lf 47830433718291)) (node (lf 1368103) (lf 15906480269) (lf 2039929) (lf 1368103)) (node (lf 97318524510375) (lf 118211661586583) (lf 131951059927056) (lf 97318524510375))) (node (node (lf 43433863553039) (lf 66524279136281) (lf 1044962122311188646) (lf 136355683172466)) (node (lf 119307280507029) (lf 47834057990151) (lf 132506789224625) (lf 119307280507029)) (node (lf 1035927981128999046) (lf 62127843434513) (lf 7852630109) (lf 1035927981128999046)) (node (lf 132503030849709) (lf 16711885015) (lf 117658213859356) (lf 132503030849709))) (node (node (lf 114909770817679) (lf 138001260109979) (lf 1080992019110232232) (lf 114909770817679)) (node (lf 102265051635858) (lf 15638012103) (lf 134706483585203) (lf 102265051635858)) (node (lf 96218878664843) (lf 7718215763) (lf 2056415) (lf 96218878664843)) (node (lf 8855234388183685070992) (lf 51682550038554) (lf 2031736) (lf 8855234388183685070992)))) (node (node (node (lf 84122371432583) (lf 1089973376486105234) (lf 14966988961) (lf 133053390143546)) (node (lf 86321931657363) (lf 851282596235411612) (lf 1126029114627145898) (lf 86321931657363)) (node (lf 10805813393) (lf 1679437) (lf 134706416484532) (lf 10805813393)) (node (lf 11879686285) (lf 1761367) (lf 3227973) (lf 11879686285))) (node (node (lf 11476885643) (lf 100617260679318) (lf 16242262243) (lf 131955757547606)) (node (lf 118207768879251) (lf 106115489988768) (lf 7584211023) (lf 118207768879251)) (node (lf 96218610196615) (lf 4058707078566841499662) (lf 4722911483302723125304) (lf 96218610196615)) (node (lf 96768768688294) (lf 999917878962176150) (lf 102264782405656) (lf 96768768688294))) (node (node (lf 113809185431687) (lf 66524279021593) (lf 66528037642343) (lf 113809185431687)) (node (lf 7969714099905612644488) (lf 127008023060679) (lf 132506722107568) (lf 7969714099905612644488)) (node (lf 15637749927) (lf 132505178595529) (lf 70375992688700) (lf 15637749927)) (node (lf 106114751783057) (lf 16711885013) (lf 133051376877596) (lf 106114751783057))) (node (node (lf 7674638247921714299016) (lf 1126003273486450842) (lf 59930565173323) (lf 7674638247921714299016)) (node (lf 121508719730837) (lf 14027399305) (lf 133605898215603) (lf 121508719730837)) (node (lf 129204227498123) (lf 133604958691475) (lf 1056833) (lf 129204227498123)) (node (lf 1466419) (lf 761885) (lf 131953073193006) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e60e781d10bf1 0x17e42d781cd0b65 0x16ce25f833c8b5f 0x17e625e84bf0c61) (w 0xd3a32cc2fb0595 0x110a32dc35305e6 0x13042fd465d8a4a 0x132c2ff465f8c8e)) (q (w 0x112232fc65f097a 0xec03346618272 0x199621c84508cc7 0x22333c25d056d) (w 0x12f42ba4669842e 0x1112336c5250cd7 0x57c23d466f826e 0x19ce00883508ce3))) (q (q (w 0x19d61a883250cb1 0x91a33bc1830389 0x19ee06086798292 0x179a33ec1cd056d) (w 0x18ea33fc5e30306 0x191a340c5250a4e 0x190a341c4bb0986 0x1a06340864b0a62)) (q (w 0x1a1629385350c25 0x1a1432185290c11 0x19d633a83528d0b 0x1a1e29285290c15) (w 0x1a1c30985330c95 0x1a2e0b681b08d13 0x22346c5e30bce 0xd8c1a8468f8432)))) (q (q (q (w 0x16442d5859a8d23 0x11e2102c12d040a 0xd222cdc2f7089a 0xa2415846938622) (w 0xbcc17d83c28d2b 0x1a6622f84468d2f 0x1a4a34dc5250986 0x117c29f46938aee)) (q (w 0x70401e849c8d3b 0x5e40eb84ad0d3f 0x1a8e14482b28d43 0x10ba352c14b08a5) (w 0xa8c15a46a786c2 0x1aae0f682c08d53 0x179a356c36b085d 0x3cc00446af8552))) (q (q (w 0x67414f46b181e2 0x168a359c2bd0582 0x16362ca82c30b1a 0xafa2cac2e30691) (w 0x1c07b45a38342 0xd6416540f781f2 0x1ad620585ea81f3 0x1ade31c85290c0d)) (q (w 0x17b235cc2a30bd1 0x70235dc5e50a6a 0x74c15f46bd82ee 0x1b060a582488d7f) (w 0x151a361c4c10365 0x57c09a43dd87ba 0x1b1e0ec81348d8b 0x1882364c1d30269))))) (q (q (q (q (w 0x17da365c6170a4e 0x1a12366c5ed0a4e 0x17da367c3d907ce 0x1b4e2f286d18a52) (w 0x1b562f984bf0bd5 0x179236bc0390389 0x103c2bc46d9854a 0x1b260ec86c88db7)) (q (w 0xa4415d819504f9 0x152c28b86c48dbb 0x60400446c58a8e 0x1b860c181be8dbf) (w 0x1b8e2a981830939 0x1262372c1e10575 0x10442bc46e78872 0x15fc2bd862c8dd3))) (q (q (w 0x1bb61bc83f28dd7 0x18fe31f84650c75 0x1162377c3790be9 0x17fa378c14108d2) (w 0x4d22fdc5fb08ca 0x152c11586f382c6 0xafa37ac19d0a8e 0xf9c37a46f783ce)) (q (w 0x1bd609382bd0582 0x8a41cc80ff0165 0xd2401e806681ff 0xc9c16546f986a2) (w 0x90237dc42d0692 0xd6437d46fd8446 0x3fe04480fe8dff 0x11619380f70089)))) (q (q (q (w 0x1c062f182ab0bcd 0x1c0e0a586fd0d91 0x17c2382c4090bd9 0x1162383c5f30976) (w 0x52c0e247098296 0xd3c17880430e17 0x17aa386c06306a2 0x17c2387c5ef0992)) (q (w 0x1bba388c5eb098a 0xa342ed46ef8aa2 0x17a415385e28e27 0x13740cd81be8e2b) (w 0x17ca38bc36103ae 0x17cc25e85ef0d32 0x119436a47198bde 0x1b5c140471b8e1e))) (q (q (w 0x17c236bc5770302 0x2ca38ec5f5086a 0x149438c40b3844a 0x6040e047198bee) (w 0xefa390c0630e3f 0xf4e1e9872386fa 0x11e2392c15f09bd 0x1c9e26e84db05fa)) (q (w 0x1ca626184bd0c99 0x1cae11384f1043d 0x1cb609e81d90385 0x1cbe298852b0c81) (w 0x1cc6147820704f9 0x1cce05e82130485 0x1cd617d830109bd 0x1cde32684c70bfd)))))) (q (q (q (q (q (w 0x1cdc26084bb0bf9 0x10424e843e8bfb 0x65c0d2849c8e6f 0x1cee19784b88e73) (w 0xd4239ec50d0a79 0xa34159473f85ce 0xa2c0b682688e83 0x1d1610082668e87)) (q (w 0x12da3a3c4a30905 0x1d2626f84db065e 0x15623a5c37509c9 0x128c242474d8946) (w 0x1d462b2869c8e9f 0x6d23a9c28b0abd 0x1d562b9856f02da 0x16442c3c5ab0b0d))) (q (q (w 0x5ac0b7812d0002 0x5be22e853a82d7 0x9a3abc50d0bed 0xa2c2ae47598606) (w 0x1d7617982f08eb7 0x63414881950575 0xa142af475f8322 0x1d8e251855e8ec3)) (q (w 0x156a3b2c01906a1 0x95c11c47678a16 0xd4c3ae834e8ed3 0x1dae0ca818e8ebb) (w 0x1db62b985650d45 0xada3b7c1370471 0x9442e54771838e 0xa7c15d45cb849e)))) (q (q (q (w 0x4bc09881ed0ee7 0x18840b686008eeb 0x14f612b853c8c03 0x6d23bbc35f0595) (w 0x10424f47798272 0x12842af477b807e 0xec01e849e8efb 0x1e0609c81b28eff)) (q (w 0x7023c1c251056d 0x9442f447858306 0x1e260f085f28f0f 0x7023aac1390ea9) (w 0x7023c5c197033a 0x7fc11a478d82b6 0x1e4614282b48f1f 0x59a3c9c3610851))) (q (q (w 0x16da0b3c2f905ee 0x7342dbc5ff0396 0x16bc2db45ff8356 0x1d462b587508b6f) (w 0x6b23cac1690909 0x95c316479782da 0xb6c1e782ca8f33 0xf0a3cdc3c5077e)) (q (w 0xf0a3cec3d505b6 0xe2c1c684290686 0x1e7e3ce879b0596 0xb2a3d0c2e306a5) (w 0x117c29d47a385b6 0x1e9e1c882ca8f4b 0xd2e009801b0695 0x7f23d4c2db0691))))) (q (q (q (q (w 0x58c23c47ab8266 0xb2a3d6c4d909ba 0xf123d7c3cf07aa 0xf8c16547b185ca) (w 0x1ed625085588f67 0x7e23dbc38d0595 0x6c20fcc1fb025e 0x4e422241fb80ae)) (q (w 0x1eee10084e88f73 0x111a3dec50b0a85 0x152a3dfc56f0ad6 0x6140e247c182c6) (w 0x3e61ae80f88f87 0x168e39d81a50b45 0x125a3e2c3610691 0x161c2ce47c78aa6))) (q (q (w 0x10aa2c3c2c30002 0xb2a2cec3bf071a 0x854124436b86d6 0x10bc196842a8f93) (w 0x1f360e781b28f97 0xa023e7c2150505 0x163409647d18522 0xb040ce82bc8b1b)) (q (w 0x1f56285855c8fa7 0x1f5e21682fb0855 0xbc23ecc1390475 0xffc2af416782ce) (w 0x1f7617a82ec8fb7 0x223efc3970a01 0x14223f0c0c5018e 0x90a3f1c551042a)))) (q (q (q (w 0x1f9e36487e58412 0x1fa609483670859 0x161a3f5c5230ae9 0x1162184c309061a) (w 0x1d023f6c2fd05e6 0x160c15947418afe 0x10ac08f83728fdf 0x1fc616482c70852)) (q (w 0x15d23f9c333096d 0x128c24047f58b0a 0x10443e247f78976 0x1fe623284de8f8b) (w 0x1fee1f283e10595 0xdaa3d9c3df0f65 0x6843f9436b86ca 0x121a3fec4df09b2))) (q (q (w 0x5dc09a47ff8616 0x5340a080091003 0x136c25882ca9007 0x153c1c348058e6a) (w 0x89c115827c900f 0x202e2a885789013 0x214040800b0051 0x104c17183c4901b)) (q (w 0x1e363c681c4901f 0x20461a880130df1 0x204e0208039069d 0x15d240ac4cd0ae9) (w 0x85428148178a4a 0x142411385209033 0x2d41d3481b8a02 0x207e2348452903b))))))) (q (q (q (q (q (q (w 0x1c042ba4821828a 0x20960f582c09047 0x552413c45d0885 0xb541d3482982b6) (w 0x20b60cd81889057 0x207a1e0c2ef0781 0x51e09a84b9028e 0x197240fc54f0af1)) (q (w 0x61c347465d88be 0x20c616a833c905f 0x99e14580eb04cd 0x20ce1dd8019077d) (w 0x20d61a780150691 0xd4a41bc3cd0a79 0x49c15e48398032 0x20cc17783ba9077))) (q (q (w 0x20fe2858558907b 0x21061a4883505e1 0x151a421c82f0311 0xf5c214484587ae) (w 0x90c00b8154908f 0x209c2a548498482 0x213616a83a29097 0x213e199832f0851)) (q (w 0x152a428c0950485 0x514229485388da 0x82c281485588da 0x167c16148578a2e) (w 0x114c00d82ec8b3f 0xb9c22d485988a2 0x1144338845a90b7 0x217623285428ce3)))) (q (q (q (w 0x3e442fc30f1081 0x3a41fa48618596 0x21960af847690c7 0x30412148678a96) (w 0x145c105850490d3 0xb0e2d082c290d7 0x14e22d0c3c70a71 0x21b622f85250b02)) (q (w 0xaf2437c3d71079 0x15fc2ba4871883a 0x21d616a844290e7 0x1c5243bc3cd0a71) (w 0x10c18c4879824e 0x4d243dc499092e 0xe44217487d83ce 0x10443c9487f885a))) (q (q (w 0x10a42a088588f27 0xb8c1dd4881908e 0x221623284d89107 0x15d2443c1290e29) (w 0x5c12048898afa 0x234059488b8486 0x165620985948167 0x1b9a2dbc2af0b6d)) (q (w 0x103c42346e78a9e 0xf4e05f83d2908f 0x1e723d8c4130f61 0xa8c34a479d881e) (w 0x1fc620087f08d2b 0x112346c7010d19 0xaa411d40458806 0x223625e84428553))))) (q (q (q (q (w 0x1bea38cc7190bdd 0xb1437f46fb8822 0x223e29a85748dff 0x22c5c58b0001) (w 0x164409640018b12 0x4b62c9812c8b13 0x22c8c5ab0b2d 0x16a42cf40018b52)) (q (w 0x162e2d2858a8b27 0x166a161c5a50585 0x15fc34a459782be 0x167e15587428b37) (w 0x1c32022c3350089 0xfc39b45a58006 0x16ae207879a8b53 0x1bb234ac4110f3d))) (q (q (w 0xc9c21446ed8812 0x1cde16683488e1b 0xe123a1c14f0435 0x1e6e04d800905d2) (w 0x1e7e261830b1061 0x137a418c4c30ae9 0x12dc0d0812f08f2 0x552449c7ad1123)) (q (w 0xc2c1f84895801e 0x226619984dc912f 0x9fa44dc03f0319 0xa24354489d81ea) (w 0x1f7e1c687de913f 0x2286281838f0a11 0x15d2451c30b0fed 0xf418d48a5898a)))) (q (q (q (w 0x22a61a88349114f 0x136426f81a1096d 0x1fde21987f69157 0x2172456c28b0fb5) (w 0xb3c2c348af8a2a 0x2541c242d785ae 0x22c604d83848b0f 0x10b2459c14f048d)) (q (w 0x100c1b388b5823e 0x20662858818916f 0x14123b8c77109b9 0x112c12048b986ea) (w 0x1ff245ec5451177 0x128c45648bf88ca 0x230e0ad82409183 0xf12462c3810789))) (q (q (w 0xf7c45748c785d2 0x232621a84e4915f 0x1eb2465c2570a75 0x10cc27247b58f6a) (w 0x233e2038578919b 0xfc4272847f0ab1 0x234607583f288ff 0xd42469c4c310e9)) (q (w 0xc6c01e800305e2 0x235e146855c91ab 0x12e246cc50d07fe 0x237624f88db8336) (w 0x220c1a1843d092e 0x4c00448df8776 0x1cf6291873c91c3 0x2132471c50b09c9)))))) (q (q (q (q (q (w 0xf4004484d86f2 0x239e286886c91cb 0x23a6262830b0679 0x16323adc3ff0eb5) (w 0x7da253c4a9094e 0x12a616082bd033a 0xafa2c6c4351119 0xb02475c1e70522)) (q (w 0xde427248ed89ae 0x23c6296857491df 0x2142479c46510b1 0x22c05848518136) (w 0xf1247ac10b020e 0x541e248f7859a 0x23ee090871491f3 0x91a47ec19d0269))) (q (q (w 0x14342ac48ff828a 0xb341ba83ba9203 0xeec04a83869207 0x119c22849058786) (w 0x242621984e6920f 0x2412485c37507e5 0xb1443d490d85ee 0xbdc17984d8921f)) (q (w 0x244e0f884de9223 0x4d248ac439092d 0x31c46349178532 0xc8c1908480918f) (w 0xc8e286874c8643 0x114a3a6c0b301c5 0x54248cc45b05ee 0x3cc140491b825e)))) (q (q (q (w 0x10b248fc187123b 0x1c1c2492186d6 0x154c2bc49238632 0x1f1c0be84b8924b) (w 0x3fc0734927893e 0xa0207fc2bd01ca 0x10aa494c29102fa 0x24ae2078921079e)) (q (w 0x24b616382f31209 0x24be16382df1209 0x24c616284671155 0x1392499c1210809) (w 0x8541204437886e 0xcfa49bc137126b 0x7c416049398616 0x127c19988da9277))) (q (q (w 0x6c0a848db892e 0x125a49ec45308a2 0x11bc165493f8956 0xf6c1e882ca9283) (w 0x114417a885887a3 0x2516113851e9287 0x19624a3c4650a95 0x152a32cc391065a)) (q (w 0x12ac26c494988de 0x253628f85469297 0x253e1e1844d048d 0x9f414080970439) (w 0x254e115851e92a3 0x17ea4aac52b0ae9 0x211a2fdc4c9097e 0x147a4abc325064e))))) (q (q (q (q (w 0x4d24acc4770262 0x90c0a2895b840e 0x5f43f0895d848e 0x643ee495f830e) (w 0x2136295884c92c3 0x151a4a5c36b1295 0x214c49e49638a2e 0x259e06088b292cb)) (q (w 0x20fa4b4c29b122d 0x85413f496b8946 0x145c107850492db 0x1404458850292df) (w 0x25c614882ba9163 0x1cda4b9c2151091 0x1cde1d183f1060e 0x15124bac4ab0595))) (q (q (w 0xb8c22849778a16 0x25ee1bc83a292f3 0x25f61a482f51081 0x25fe09a851b0a8d) (w 0x19ce17286730785 0x224c0c38f0595 0x5524c1c05f00b6 0xd424c2c47108ca)) (q (w 0xb8c2ca867311ca 0x2626049827e930f 0xf0a39bc3790e6d 0x220c1718987012a) (w 0xb1c16d8904930f 0x263601d834e9317 0x24fa4c7c315093e 0x14342ae493f861e)))) (q (q (q (w 0x8ce119853a9323 0xb2a102c2210409 0x145c09a422186fe 0x265619387a69327) (w 0xefa4cbc2f70691 0x14024ccc381018a 0xca426c499b8a2a 0xd6c2328595133b)) (q (w 0x26861878348933f 0x22aa3bbc35b0eed 0x1ea24d1c35f08de 0x7b409a47a986be) (w 0x217e162885e934b 0xb8c2ca88a706a1 0xb1416d88a8914f 0x22461948890934f))) (q (q (w 0x26a6290822b0579 0x79c26e81a5057d 0x267445549ab826a 0x224644887ac9157) (w 0x1eda4cec2190505 0x11944bc49ad864e 0x26be286853892f3 0x11624d8c14f10b5)) (q (w 0xe1a4d9c14f05ce 0x25444149b58716 0x26de17184130786 0x26e622883010ce1) (w 0xe924ddc15b02a1 0xe041dd49bd86f2 0x1a3c13f49bf85b6 0x270e0ff82409383)))))))) (q (q (q (q (q (q (q (w 0xb2a4e2c30707e9 0x3ac37649c7872e 0x26960f389a48ddb 0x2726165833309b1) (w 0x1eca4e5c46508a1 0xe5c4a949cd86b2 0x27462a382bd139f 0x15144e9c3930a3d)) (q (w 0x275e115854493ab 0x7da4ecc5670ab5 0x10cc22249db82b6 0xc040b1847a93bb) (w 0x144c28884a693bf 0x118c12f853e894f 0x19c2231c56d0ace 0x25400445118872))) (q (q (w 0xb941e14513802e 0x278e12e861293c3 0x127a4f2c1830505 0x73415a49e78872) (w 0x100c20082ca93d3 0xa0a4f6c42913d7 0x26ea4f7c2810446 0x22a24ddc0130376)) (q (w 0x14024f8c4dd0652 0x70a4f9c3930716 0x78c0e049f580ba 0x27e60c1828093ef) (w 0x7024fdc43913e5 0x18c1a949fd83ae 0x28061c5838493ff 0x280e3c681570389)))) (q (q (q (w 0x4d2502c3c712f5 0x104c2bc4a078282 0x70c3b581c49413 0x282e0c781be8ed7) (w 0x28361ef894b0f65 0x114a507c1e30385 0x12342bc4a118282 0xe2c2c34a1389ba)) (q (w 0x2856192831a8b0f 0x127c24c83290631 0x28661b1842c942f 0x9fa50dc2990579) (w 0x22dc3fd4a1d8432 0x41c045810a943f 0x594182880c9443 0x57c0ab4a23810a))) (q (q (w 0x245421c88dc944b 0x83c28b850291bb 0x28a60a081be944f 0x28ae148828f0269) (w 0x28b6140809704f9 0x167a4dec52d1379 0xc2c1fa4a2f81d6 0x28ce033834e9463)) (q (w 0x151a51ac1370365 0x11124acc54b12b2 0x4dc38c4a3788ba 0x1dbc22d4a39838a) (w 0x28ee00880088edf 0x28f609781d70e4d 0x2251fc9b50785 0x89c10d4a418126))))) (q (q (q (q (w 0xd42521c5090a02 0x10d42244a15942a 0xefc17a82ee948b 0x74444f4a47878a) (w 0x292e0a582469493 0xd3c17180431405 0x57c0a84a0386a2 0xf0a526c45108b6)) (q (w 0x293e17287b10716 0x20b624f882d092d 0x90a528c2e308b5 0x91c0aa8131043e) (w 0x28fe51f83c494a7 0x16c252ac407103d 0x1d9c2a34a57839e 0x16262c885888ecf))) (q (q (w 0xe2e1c583ad0ce9 0x25c21d6c139088d 0x71c44f459183ce 0x296e0d284b894b3) (w 0x29765298013048d 0x297e009801508b5 0x6b413281371385 0x298623284529387)) (q (w 0x10bc531c40101f1 0x1da605d876894cb 0x25d2533c4910635 0xc9c18d49758e6a) (w 0x23262b588c894d3 0x151a535c2f705e1 0x3e44e68a6d872e 0x29c617a82f094df)))) (q (q (q (w 0x199a539c5070aa9 0x139a333c5730aca 0x29de2b58a75886a 0x127a53cc46f09b1) (w 0x22c253dc4990652 0x27cc28085790756 0x29fe02b85ac94fb 0xab42f24a818bd6)) (q (w 0x27ce4f988b09507 0x151a542c4ad0931 0x296c1404a7d94fa 0x152252dca7b0932) (w 0x63a2a4c2fb05fa 0x1792543c1bf032e 0x15cc1fa46af8d5e 0x2a2e286875a9513))) (q (q (w 0x2a362f686ef09d1 0x7040df803911c1 0x2a0e54185e291c3 0xa0413d85510439) (w 0xa0451688e0843b 0x4d4548c175151f 0x1b6636c85e89527 0x4d254ac37909d1)) (q (w 0x1e942f74a9782ea 0x2a661ab89388f4b 0x2a6e2f686ef07e1 0x154454ec71d0889) (w 0x2a7e2b8856d0aa6 0x14ea550c5670ec5 0x159c10a85f50eae 0x14ea551c5f70ada)))))) (q (q (q (q (q (w 0x2232552c56d0ace 0x75c4704aa785aa 0x52406082489553 0x2ab61ff85589557) (w 0x2a662b985711531 0x6fa557c3ff0fa9 0xb542244ab184de 0x9fa559c5710ada)) (q (w 0xbb255ac283032e 0x242424c4ab79232 0x10e422d4ab98ada 0x189c16a86249577) (w 0x2afe1c68384957b 0x2b060e281790ed5 0x922561c36b09bd 0x154c50b4ac58292))) (q (q (w 0x28762a88a1c958f 0x101251fc551147d 0x632564c42b0f96 0xcc40274acb8aa6) (w 0xaf203dc07b0106 0x1d8c2f84acd851e 0x2b465668134959f 0x127a563c183158d)) (q (w 0x142c45c4ad38306 0x121618584849173 0xb1c2024ad58ae2 0x1f5e3eb8ad7858a) (w 0x17c256cc4a313b1 0x60c3a44adb8946 0x103c1c24add837e 0x2b8620785ec95bf)))) (q (q (q (w 0x2b8e1df88330191 0x2b960e981d915a1 0x27d2573c6d91506 0x6040048135027e) (w 0x1640044ae982ea 0x2ba657481c100ba 0x2b9e36c8ae70581 0x15442f8871d1145)) (q (w 0x10fc2294aeb8aa6 0xb2a576c5530aa2 0x70a577c36706da 0x2904578c011002e) (w 0x2bd6123824115e7 0x77457bc1d70269 0x126c2a7843c95f3 0x154c5494afb893a))) (q (q (w 0x6940d0812f0266 0x173455785049527 0x67414b88e10132 0x85413e8283050a) (w 0x178c0a585ee95fb 0x2a1257fc4c70986 0xc044324b0182f2 0x2c162a285471607)) (q (w 0x147c1c982c710cd 0x6dc1204867960a 0x202401f827e960f 0x2c262bb82270456) (w 0x4d2585c14b0dad 0x10f20f7c1e903de 0xdac4984b0d89ea 0x119426d4931858e))))) (q (q (q (q (w 0x2c462058938961f 0x139a589c36b0851 0xde42754b158e3a 0x2c5e46985ea89d7) (w 0x2c6610386e51505 0x17ba58dc36f0595 0x1b342988b1d88ca 0x12843b04b1f8bda)) (q (w 0x18c0328a408ec3 0x2c860e18241048e 0x17cc591c36109b9 0xc2c2f587610ec6) (w 0xaec2b383ff0516 0x3ac2b983f50d72 0x227c2f34b2587fe 0x43c2be81d115d6))) (q (q (w 0x17ac2f985ad0bd2 0xd941b382c10b76 0x1ecc21383e7139a 0x15942ae4aeb8bde) (w 0x1c6c1b085f2964f 0xa2c5574b29897a 0x15544e2849a955f 0xa7c28a8197087a)) (q (w 0xaec1b584d10456 0x15fc2be85e90be6 0x152c2a380fd155e 0x3ac13083ff15d6) (w 0x2abe1c780f8938b 0x142c1458b271389 0x27161ff8aeb0a8e 0x128c1a187c70be1)))) (q (q (q (w 0x156421e83bb0942 0x17cc28a838f0a16 0xf5c1b080f90a8e 0x159420587050bd6) (w 0x28142a54aeb880e 0x17bc2fa82d50a56 0xdac4ac4a058bd6 0x2c9c164887a964f)) (q (w 0x10f450282fd0a82 0x17bc3cf85f10aa6 0x21ba502c3550bd6 0x1d6c2f3486f881e) (w 0x21bc2f68a051657 0x1504593838f0a16 0x4bc39d85f30afa 0x2492502c2fd08ee))) (q (q (w 0xaec35c4b2d8822 0x2cb42f3829f0aea 0x2c9c28d852b140a 0x11dc0b1812f0a82) (w 0x128c2f880fd05fa 0x2ca428583ff0ab2 0x17cc2be85f50bde 0x179c4e288de940b)) (q (w 0x102c3828aeb0bd6 0x128c2f88a05080e 0xb2428583ff0ab2 0x15f42a08b27071e) (w 0xbf423b81630be6 0x3e428a836111bf 0x13941f68558938b 0x17c438e84a30902))))))) (q (q (q (q (q (q (w 0x24942fa852b0afa 0x17a40e8889f0bce 0x15f44e285cd0242 0x17cc2d68515021a) (w 0xd8c07c8a6f0856 0x1504285841106c2 0x2232240c5ef1652 0x1fc42bb887b0e3a)) (q (w 0x237c09785cd0e76 0xf7c16485f308ee 0x14542fa852b087a 0x21bc2f682d508ba) (w 0x12042f582c7071e 0x1e7c2f848df8bde 0x14ac221479f8816 0x126c0bc85e2938b))) (q (q (w 0x11c42688a81026a 0x120428d88df06e2 0xcf41a08307164e 0x2ca42a082fd06aa) (w 0x12042f5840b0bde 0x1417748df887a 0xe3c502c387120a 0x1e7a537c86f081e)) (q (w 0x29bc2f682d511be 0x17bc2a082fd06aa 0x2802240c4810bd6 0xc0423d479f87a2) (w 0xd6c20989a091bf 0x133426085eb0be6 0xc0417a866494df 0x86c003882c95d7)))) (q (q (q (w 0x4d4416c1450282 0x14042848517105e 0x2802593c4390a9e 0x1c141d14b298136) (w 0x4d40a285e50a6a 0xdd459485030a2e 0x10e453d83c7164e 0xc3c48a84af0bda)) (q (w 0x2ca62a789fb0596 0x114a4f9c54f13e5 0x10e44f985411652 0xb7417382e3059a) (w 0x2ca6429813493e7 0xb244584b2f8a2e 0xc5446e854f0872 0x140c42e809b0012))) (q (q (w 0x10e42a789f3165e 0x8824f9c2e705c6 0x5fc48a8009061e 0xb9c2a789f30336) (w 0xdfc004422185ba 0x127c53d83150596 0xb9c21c854f0442 0x11b4229422185ba)) (q (w 0x24542578b27026a 0x145c1658a7b061e 0x153c11085010a2a 0x88616e82e70872) (w 0x4244f9caad0b99 0x142c290822b0132 0x206c1c2808f1162 0x16042508333066e))))) (q (q (q (q (w 0x24fc18785f3122a 0x17dc21c854f0592 0x153c3c988dc955b 0x1f7c1bf8009062a) (w 0x2cbe21c854f13f6 0x4d4234882d08a5 0x127c46e819b105e 0x20b621c854f122a)) (q (w 0x69c0d281090b99 0x2cc625084b9115a 0x4bc0bc847b1279 0x114c0b181c29667) (w 0x2ccc09a81890282 0x179c3c98b310dce 0x243478217012e 0x15ec4168347062a))) (q (q (w 0x2cbc28085190736 0xb2c3ef89fb1142 0xb7411085f7155a 0x10e42a782e305ce) (w 0xb243cd881a8443 0x884021854f0632 0x141c243478872 0xe0400446e785da)) (q (w 0x243c373479b85d2 0xd1c28488a10f36 0x10e42a7848f0086 0x248c40d43478442) (w 0x29ec11082c705be 0x243e21c854f068e 0x179c54982151279 0x4d4542847b1662)))) (q (q (q (w 0xb2c45087df0932 0x15ec21c854f14f6 0x2a0c40a4aad8bee 0x5140a086d30bc6) (w 0x4bc25c846908a6 0x14641cd857b155a 0x104176837b0a02 0xb2c18c840b0006)) (q (w 0xd1c24c8a7b121e 0x8842f584390a9e 0x146441643478bee 0xb24450837b0a02) (w 0x90a40ac4390a9e 0x4c423d893d0416 0x140c47f821a905b 0xedc4168521026a))) (q (q (w 0x205416584ab1036 0x1c0c2818705da 0x24540cd82210006 0x10e42a78347093e) (w 0x1e6c40a881a905b 0x153c1a3843905d2 0x153c373881a902b 0x70c0c448ff8872)) (q (w 0x23740a384d3041e 0x297c24f89150336 0x10e42a788a10592 0x2164176844d11fe) (w 0x88421c882d102a 0x71c03f4147868e 0x6d60da81ad1502 0xd041ab84df0be5)))))) (q (q (q (q (q (w 0x133403f85ad14fe 0x1c0426681b4902b 0x6140c380350bc6 0x127c0b485eb0efe) (w 0xbe4179854f068e 0x51c48c81370442 0x90c2f243478872 0x38c2dd83cd0a7a)) (q (w 0x15ec04d8513011e 0x24458850b1036 0x24642f686cd068e 0xbd416f82e105f2) (w 0x153c2fb8147058e 0x66c59441478872 0xbd44918915093e 0x88421c854f058a))) (q (q (w 0x1b9c0a385170a2a 0x51c28a82210f36 0x114c00d8b2685f3 0x24540cd813508da) (w 0xd1e0a384390a9e 0x114c00d81411085 0x51c21c813508da 0x24f400d86688dcf)) (q (w 0x211c176466988a6 0x64123821a8f37 0x19a4226879b000a 0x1b9c097817d02f2) (w 0x29ec1a38325064e 0x145c28a82210596 0x10e42a78509028e 0x17cc36a8888868f)))) (q (q (q (w 0x153c09786691602 0x14d459482210872 0x1a3c10b85e50d5e 0xb842f686b50012) (w 0xd1c17a846b05be 0x153c28b82f90a12 0xbe60a382210872 0xbe42a7843914f9)) (q (w 0x11ac17642f9828e 0x1e7c2bc8543076a 0x29ec00380030a02 0x153c0a382f902fe) (w 0x152a1a3c2210872 0xb2c17a83b588d6 0x5fc53d83470a2a 0xbe41058855026a))) (q (q (w 0xd1e21c854f028e 0x214c4b28a930269 0x29ec16582f508d6 0x145c10d882f0932) (w 0xc21c854f0a2a 0xd1c0a382f9000e 0x51c21c854f14fa 0x56c0ae8814868f)) (q (w 0xd409a873b0bc6 0x19a62f5819b030a 0x29ec16582df1245 0x22842848221093e) (w 0xb7e21c854f068e 0x19a416284071101 0xb3446e88db0e76 0x10c48a877f0442))))) (q (q (q (q (w 0x5fc09a846d08a6 0x140c28b82f905be 0x10e40a3854f068e 0xb2c39a88528443) (w 0x114c0ad82210956 0x5fc48a813508da 0x228428b82df0086 0x51c17c83470a06)) (q (w 0xb2a0a3c4390a9e 0x2372110c4ab08ce 0xb7e110847b058a 0x82c28188a10a2e) (w 0x5fc48a8a4d026a 0x153c0018043030a 0x199421c845b02be 0x53400442f9828e))) (q (q (w 0x140428181890136 0x6221a3c517144e 0x26c1078009029a 0xb7a334c5010a06) (w 0x4d41a386690a32 0x57c2a7819b091e 0x51c332843908b6 0x1b4c46542df85f2)) (q (w 0x123e2fb814f0bca 0xc941958a6f0369 0x6d623382cb127e 0x26e424780e30b75) (w 0x297c0078385036a 0x178c5268a83000a 0x5a409b866508ba 0x8b428582df122a)))) (q (q (q (w 0x144c12185f70af6 0x19a411385191036 0x116c17c8133068e 0x6d62a78439028e) (w 0xfe42e6811b0209 0x16ec1fb83f101d6 0x2642f68705106e 0x53433f80090702)) (q (w 0x179436981b50356 0xdd4289857b0486 0x89c115822d1036 0x19a42fb850b0a32) (w 0x10e422d8133068e 0x245418382f9028e 0x29320dac54f05be 0x13dc1c280050486))) (q (q (w 0x6d409a8179071e 0x116c289866502be 0xd1e17c8439028e 0x26c247c7430011) (w 0xc9442383468cd3 0x148423582cb135a 0xbe433485031142 0x5f42a782df122a)) (q (w 0x116c0af81b5026a 0xb7e0a386650872 0x123c00282171499 0xb7c284434788b6) (w 0x4d40bc817d068e 0x57c2a782f9036a 0x51c332843908b6 0x52c549821a836b))))))))) (q (q (q (q (q (q (q (q (w 0x2a043e642df8266 0x1dfc18a807f0b5a 0x116c09b83470e02 0x10e40da849f028e) (w 0xbe62f184c10a9e 0x5cc12682550b11 0x6b40d98235005e 0x297c03f85ad039e)) (q (w 0x17943698a83149a 0x130417c8261042a 0x140c0ff82df0bc6 0xb1c17e83050a42) (w 0x4dc23e85f708f6 0x51c332845b02be 0x6840c981330be6 0x126453d84b9034e))) (q (q (w 0xbe2a78439036a 0x11ac165851514f9 0x6d453d81470cca 0xbe01784390a9e) (w 0x16ec12b80bb0edd 0x293400b800f01c6 0x5ce2f685e508b6 0x2401b80410211)) (q (w 0x22b42e68173029a 0x1b4c35785e706f6 0x83c11182250a02 0x228428c857b0416) (w 0x17dc09a87df13f6 0xbc2328a850442 0x51c332845b02be 0x6d424c84a1093e)))) (q (q (q (w 0x2282017c54f0872 0x2a1411081350422 0x51c332845b02be 0x153c21c81b50932) (w 0x14542884037805e 0x11ac1654173858e 0x26c28081731036 0x6d453d81470cca)) (q (w 0xdc01784390a9e 0x148409984b8805f 0x140c45082cb08d6 0x126453d8037005e) (w 0x10e40a38665036a 0x1dfc0e0402f8a9e 0xd3a01bc1490012 0x51e208836300c2))) (q (q (w 0x1d9a0b9c1e50de5 0xa142f9857d0946 0x13720dac54f0be2 0x69428a81b506d6) (w 0x22a20dac541033a 0x15dc42082f1064e 0x93613086ae8443 0x1bf212ac1a50e4d)) (q (w 0x1c0c38c8135026e 0xaf416081e1033a 0xf342f683bb059a 0xe5c1c685470bee) (w 0x1f2c12685bb0596 0x2b5a16fc3c70856 0x74c09a82bd0532 0xf1c21582df0582))))) (q (q (q (q (w 0xb0411588fc85bf 0xf342fb8547057a 0xb7c20785bb0bda 0x76416042df878e) (w 0xb7e35c82df05f3 0x89c27b809b043d 0x11dc26b81c0868f 0xb241b9448f85fa)) (q (w 0x16262148511858e 0x90a334c2270481 0x1b9e2a383bf068e 0x22379c75709cd) (w 0x10ec2844743818a 0x13740d281348edf 0x1e6e01d81be8eff 0x1e7e2e685670eb5))) (q (q (w 0x24c10f47cd8a16 0x151a40ac2470482 0x1ae409083c70f9a 0x26442fb47cd85be) (w 0x10ec1bd8506905b 0x904117814b015e 0x17d44cc820b0a9e 0xf342f683c7105a)) (q (w 0x17c2417c5bb0bee 0x20b42fa854f1182 0x20b61ff828b0ace 0x20b42f987610e4d) (w 0xae411182410296 0xffc1458579105e 0x17b420781210b9a 0x16ec3e685f7079a)))) (q (q (q (w 0x159c12682df0d72 0xa2c1ff87d50262 0xb7c2b381210b9a 0x153c56747618d72) (w 0xa2c1ff85670bea 0x6fc0a58726905f 0x210e0978197034a 0x17cc0f086e5053e)) (q (w 0x103c2bc8761105a 0x1f342fb83cd0bda 0x93409085cd0b76 0xb7e35c82df04c2) (w 0x15c419e890307ed 0xb7c38047618ae6 0xbfc01342df84c2 0xbfc20284308f9b))) (q (q (w 0x30401382c5058e 0xa6411480e101ce 0x7640e981df026a 0x20b609382bd0582) (w 0x17a435782df078e 0xa8e13087010546 0x1a7a16fc0631405 0x1e6c0e1469f830a)) (q (w 0xb143fd86ac8f37 0x1b4c2998b1c9103 0xdc454048c18bca 0xbc2fa48cb86c2) (w 0x148c46ec5ef11b7 0xe4c4ba48ff8a4a 0x240e2a587490a8a 0xf1c12180b51379)))))) (q (q (q (q (q (w 0x243e2f488730db2 0x248e40a826d0481 0x25960b1815f0385 0x25d6535848f06a1) (w 0x196e162831b0cb5 0x152a501c4710e91 0x10ea535c3bb05ee 0x15b42244a07940e)) (q (w 0x15b45224a6f8ae2 0x146c1654a458ae2 0x10b41e780f894fb 0x2a163d7842e94ff) (w 0x39a556c00d004d 0x131c3454acf8152 0x161e1d785868d17 0x17ea48ac54f1229))) (q (q (w 0x154c49445fb899a 0x27ee2a789fa9253 0x286a3d0c4130f41 0x48c41241198232) (w 0x220e20988829603 0x227a48fc553123d 0x15444ce489f8afe 0x1ea620987a8933b)) (q (w 0x29e2513c551144d 0x104c527435f86be 0x26462bd8990949f 0x26f23b1c57d0ec5) (w 0x5e44fe4b1d8812 0x2b160638ac4964f 0x2132496c2fb1259 0x104c339484d8816)))) (q (q (q (w 0x262e209898a8ce7 0x28fa4bdc52d12f5 0xf6c5354a3f8aee 0x1bfe16486fe94d7) (w 0x229a39ec57b0e79 0xc16f48a78826 0x29262c28a4885bf 0x20da493c553124d)) (q (w 0x4bc50148378a6a 0x1fae2bd87ea9407 0x1562430c41110c1 0x15ec46c4b298afa) (w 0x2cbe2bf855c91b3 0x6c2598c40907ed 0x12ec4444b33854e 0x2cde20683a2966b))) (q (q (w 0x1dc233ec2a70cf9 0x15f43b347718b06 0xaae15589c28ecf 0x1ae035800300d9) (w 0x1b60668005019d 0x26fa066c40912f5 0xf6c4c540cf8826 0x1bfe20886fe92f7)) (q (w 0xb7a191c5810645 0xeac1c542df8826 0xeae1118b188717 0x22923ffc4c50ffd) (w 0x14ac41848a58816 0x19f62c2867c9063 0x1cda3c6c78d12e9 0x148428147378812))))) (q (q (q (q (w 0x4447c49759142 0x26fe1468b2e91f3 0x289232ec4bd0cb9 0x63a4e1c01b089a) (w 0x2c660df879b0336 0xa7a59cc9690575 0x151a59dc2bb0dfa 0x2b5c5894b3d8f66)) (q (w 0x2d061638411167f 0x140c2fa87570eb5 0x1a40e08489091a 0x2cf423c83011682) (w 0x8ac25585cd0ace 0xaec14f81310446 0x12b459d814b0292 0x1c0412684df09ba))) (q (q (w 0x32c1214b4184c2 0xb1c1808b3f081e 0x2d040038b3d08f2 0x4c459d814b0292) (w 0xaec14f822b0446 0x137c12684ad0956 0x2cee130870109ba 0x22b25a0c2c5096d)) (q (w 0xb0409085cd0ace 0xc625a1c4dd0942 0x140aa4b45864a 0xd1422d4b47843e) (w 0x52c09e87269693 0x70c59080689697 0x441234b218f36 0x70c03b8b21169b)))) (q (q (q (w 0x156a590c4dd1696 0x2bd25a5c5f50eae 0x9343808b4f8f36 0x207c25b4b5184c2) (w 0x11e25a9c32f083e 0x137c59d8b419682 0x2c8409481270296 0x210c5a8813d1672)) (q (w 0x93413087010576 0x2d2a59dc6b90582 0x2c842508b3b16a6 0xb0415d82851086) (w 0x1c0435c824d0ace 0x1194240484384c2 0xb04213854b0a8e 0x1ae2590c6b91086))) (q (q (w 0x6d414f4b3b9686 0x152c2a389630af2 0x2c840908427083e 0x210c16082bb1676) (w 0x21920dac2610d72 0x15142a482410296 0x17c22a4c22b0446 0x1a434f83ff1542)) (q (w 0x98438081290822 0x15e40da85f30d72 0x4f44b485cd0292 0xa141308701169e) (w 0x1ae412682c10576 0x153c59285f09087 0xa7c3c581a51086 0x2c144b485cd0456))))))) (q (q (q (q (q (q (w 0xaec5a7814b027a 0x6d413087010d72 0x52c5824843849a 0x2c8604c85089543) (w 0x219a592c2610e01 0x2d3c550814b0456 0x210c35c82bb164a 0x91a421c24d036a)) (q (w 0x124c21f4b3b9542 0x114c48c847a9687 0x2d2e123824c88f7 0x445a8ca410481) (w 0x9340e1879b1696 0x15cc2b6882a9697 0x2d5609485ac9057 0x26542164b5786ae))) (q (q (w 0x2d6e16086b896b3 0x2d762b8856d0d31 0x2d6a5afc7df1161 0x2b6a5b0c6b90242) (w 0x87c0bb84fd006e 0x90c15d8223026a 0x10f201bc007027a 0x52c121803709fe)) (q (w 0x6d42f98b4b04c2 0x1f6a01bc24d0d72 0xdc5b1c2bb050a 0x52c0a48567148e) (w 0x1ae45b085cd1696 0x17c201bc40f049a 0x3ac3b08b658616 0x2d9e1bd8503100e)))) (q (q (q (w 0x2d9a5b4c7570be9 0x142c5b485070b0e 0x15b4222886d0866 0x117c09b82a30ae2) (w 0x52c2f788430bee 0x6d42f98b5b16ae 0x103c5b085cd0d72 0xdc5a5824d047a)) (q (w 0x90a01bc5eb000e 0x240628a470136 0x52c0a4840f006e 0x1c6201bc24d1696) (w 0x17ac01b85ed05aa 0x52c2f78843026e 0xde0da824d1696 0x22b25aecb5d0bed))) (q (q (w 0x21b42fb8567094e 0xa8c12f8b5d05a6 0x17dc0da85f3026e 0x2d2c0a585ef1086) (w 0x173409385bb049a 0x14fc5ad86b90242 0x117c151856d0ace 0x52c2f788430bee)) (q (w 0x6d42f9824d1696 0x15e43ab882e84bf 0x173412f85ed0826 0x17cc42180370242) (w 0xde35c8b5b036a 0x17dc01b82a310d9 0x2d2c0a585ef1086 0xde12681b50be6))))) (q (q (q (q (w 0x126424b80430311 0xde01b8b24836b 0x114212fc39b0161 0x11942a242d3887e) (w 0x20be104823e8a7f 0x22421c3f91321 0xde45984b4b8292 0x2d6e03180089663)) (q (w 0x32c39f8b5d80ca 0x91c15e8209024e 0x4d40a587030482 0x2d8620881d903a6) (w 0x2b5a5b3c0650ec9 0xbd421784290242 0x2d425b5c6b905e2 0x2dac1a881bb00c6))) (q (q (w 0x1ae45b0841116ce 0x2d461268037164a 0xc54166871d14dd 0x82c0048351069e) (w 0x1f9c09b81bb0292 0x17bc5a882470486 0x4d41aa839f16c2 0x104412681d903a6)) (q (w 0x77c2d683570bd6 0x29be59280370d72 0x241a783110d29 0x91c3f381bb0292) (w 0x8f453947e78822 0xb2c0e28429072e 0xb6c17183b30876 0xc541888043076e)))) (q (q (q (w 0x2d740048351069e 0x17b43f380c516ce 0x17ac208857914de 0x1ae40ef85ad06ae) (w 0xdc126826106aa 0x10c51c47e7964a 0xecc00484770a96 0x93406282db05c6)) (q (w 0xdc35c81d9099e 0x17b251cc2cd164a 0xd3c1668a39074e 0xa8c2b9856d06a2) (w 0x28e65928b67016a 0x6ec5ae82090481 0x7640e981351472 0x1ae41268037164a))) (q (q (w 0x151411382429473 0x89c582871894df 0x133c1238243026e 0x7640e981351496) (w 0x93459286b9006e 0x28e41a882cd0e33 0x6ec4178b5c94e7 0x74c09a8a3914e6)) (q (w 0x93401b8b2503b2 0xaf2417c4110d72 0x1c242f74a3992d2 0x17da539c2cd05aa) (w 0x2d4622e845f0a8a 0x10fc3e180510681 0x6410582090012 0x292c3848241059a)))))) (q (q (q (q (q (w 0x15cc2b8814b08a6 0x2c940ec81d3026a 0x1c2635c824d006e 0x8ac15e81210f3d) (w 0x1c242f78b510a16 0x7640e981350fce 0x20bc2f58037164a 0x1c62384c45d0d72)) (q (w 0x15b45398719903a 0x2c9412682a30ae6 0x9023cfc82f0bd6 0x111c09b8b690416) (w 0x74c09a85710ada 0x93401b8b2503b2 0x98c1fb47c38d72 0x129c1ba830b15aa))) (q (q (w 0x10cc2a785070be2 0x16ec222857908c6 0x90c12080c3026e 0x4d42b9856d0416) (w 0xb44285824d03a6 0x1e7c2f6840f0f86 0x1ae40ec84cf08ea 0x17dc4368441164a)) (q (w 0x1c242b880370546 0x21b45b4882f0bd6 0x2432168c2a30bee 0x151c4b184770a36) (w 0xfde20783d70a96 0xfdc2f682d50e31 0x15cc2b6844105a2 0x74c09a84cf0546)))) (q (q (q (w 0x17ac59286b903b2 0x17b2168c037105e 0x151c1eb83f7963a 0x1d5c29c4463816a) (w 0x89c2fa84630bee 0x52c52582410416 0x159c38482d10bde 0x74c09a82a30ada)) (q (w 0x93401b8b2503b2 0x1bcc2fa42d18d72 0x90421981ff0416 0x4d42b6814b08f6) (w 0x764267824d03a6 0x118e35c8037164a 0xc2c56a82630ec1 0x32c1bd80f90bd6))) (q (q (w 0x1f9c2c38095105a 0x82c120814905a2 0xdc0ec81d3026a 0x90c592824d0d72) (w 0x15dc2a785f10946 0x111421985030a0e 0x17d41058241026e 0x117c29c850b0eae)) (q (w 0x15b42b384630bde 0x74c09a82a30ae2 0x93401b8b2503b2 0x152a131c5f70d72) (w 0x52c0db848f084e 0x152415e82410376 0x4d4267826305a2 0xdc59281d903a6))))) (q (q (q (q (w 0x151a151c6b9049a 0xa8c1138463884e 0x133c1318549057a 0x2c940ec81d3026a) (w 0xb4435c824d006e 0x126453d84b8849b 0xa8e55b845a84c7 0xb4600183150eb9)) (q (w 0x141a23ac5190a0d 0x1e2435c448f8a16 0xde01b8b25049a 0x4f40df826b047d) (w 0x1b944b8828f026a 0x93601b85e703c2 0x1409486e900d1 0x1d5c4ba85f4894f))) (q (q (w 0x49c2dd8257154a 0x11c4234843b0bee 0x60c135826f08ba 0x9342f281bf15ba) (w 0x1b941478971026a 0x9360f080370bce 0x154c28cc41f0af1 0x9340af84df0e92)) (q (w 0x1b944b8828f026a 0x93601b85e703c2 0x15262a98183151d 0x3d235cc1e10581) (w 0x154c3a446f38122 0x1c260df828302be 0x9bc3a484a712c9 0x24404987090306)))) (q (q (q (w 0x25c41478135000e 0x1ae412686e503c2 0x322253c0370bce 0x1ae41268af1024e) (w 0x902126c4a703c2 0x93409e81bf04d6 0x1b944b8828f026a 0x9360f080370bce)) (q (w 0x6fa253c13d0481 0xc14014470982f2 0x15141c989528053 0x7b423882bb0a96) (w 0xeac10a8135060b 0x9343808a830b22 0x136c5a984de8e33 0x152c2a283930a3e))) (q (q (w 0xaec14782c10b22 0x5c4c289a50ec3 0x2a0c38c82430482 0x9fa3c4c24d0e02) (w 0x2443cfc27b1596 0xec449247c3800e 0x32c1d98451087e 0x145c15e80d90f86)) (q (w 0x7b40aa8789051e 0x26142a585450ec2 0x1c641218241002e 0x93454187010b22) (w 0x154c4af87308e33 0x9fa3b0ca830e02 0xa3c09987311136 0x178c54081ae8f13)))))))) (q (q (q (q (q (q (q (w 0x5a433180430f42 0x1f0c06581370ae2 0x5c0aa87010266 0x4c454182410486) (w 0xc2c1ff8a88835f 0x1e842f585f10b9a 0x3a401c804101e6 0x4c40aa81af04f6)) (q (w 0x1c0409987c30196 0x2a0c1218241002e 0x7c40e380cb0ec2 0x2409881550576) (w 0x90c3e18241002e 0x4cc1d5828f1506 0xaf443c824d0e02 0x6be1268701051e))) (q (q (w 0x90a1d5c1ed0575 0x1f9e07a87618122 0x269240ec0c30485 0x122426d482d835e) (w 0x24361ff8990905f 0x17dc4afc5cd0bea 0xa14090871914e7 0x1c9238cc82d0576)) (q (w 0x1c644058935083e 0x2a0c3808971026a 0xb0441681af049a 0x154413e41af905a) (w 0x1c663ab8558849b 0x51421d47258bea 0x20b610a893512ea 0x21e61e688790b75)))) (q (q (q (w 0x15e2552c9230af1 0xf344154ab7883a 0x2b2e1e3886c9057 0x25ce4b9815b1269) (w 0x88256ac00501e9 0x2b762088429077e 0x25c2592c14b08f5 0xe3c28f4b5183a6)) (q (w 0x2d8609e8a2a96a7 0xa3c39881b70575 0x29d62b68a7496cf 0x1b645b5c1210b99) (w 0x1e525b6c6af15ce 0x2ae42fa47958ae2 0x2dbe1ff8b6c9573 0x17c25b8c1d90575))) (q (q (w 0x1d3e0b481830e9e 0x28b4140804101e9 0x2a0c2b8874f16e7 0x3f414281af0be6) (w 0xc1c35786d916da 0x1d3e2b98a9a81fb 0x255c3924a9b8d5e 0xc1c5b785671536)) (q (w 0x154c2f884a30aa2 0x6bc2f986af01fa 0x1a543a74b6d8db2 0xc6c00180070192) (w 0x3f42a98b6d062e 0x1b640938b6f060e 0x1c9207ec6af15ce 0x128c2a88b6f0ace))))) (q (q (q (q (w 0x17cc35785530be2 0xea234ac6d9035e 0x1c9605d85730ada 0x109c07c8b5112fd) (w 0x1bbc39282cd0692 0x1a545b8857701fa 0x49c2dd8a83050a 0x1abc2f286d915ce)) (q (w 0x2dbc2b3883e8e4b 0x17cc2a985f10946 0x211435786d9035e 0x1c9634a87250bda) (w 0x2a6c422850b1651 0x1a5439285eb0616 0x17cc2a985f10946 0x1b643578b6f035e))) (q (q (w 0x128c37185f08d2b 0x20242a347258942 0x2a3c2bc86c9083a 0x2adc2a3474f8306) (w 0x156428586af15ce 0x17cc3928b6f0ace 0x2a0c07e8695035e 0x265a41fc6d90d5e)) (q (w 0x1e524bfc47705fa 0x2ec41547958616 0x16ec2f285f70bda 0x83c3648a8e9057) (w 0xbc2f8879504fa 0x2b9c093882b0bde 0x103c54186af0db2 0x1c941428b690af2)))) (q (q (q (w 0x20fc0d785f301fa 0x2a0c34a86e90bd6 0x1c942ac86d90d5e 0x1abc541856701fa) (w 0x2dbc36c81af0be6 0x1a560a6843c81fb 0x1b24032820f038a 0x9f45168a8f0012)) (q (w 0x1c9654186d90d5e 0x10f400488631339 0x6fc514813f07fe 0xa4c15c81350b9a) (w 0xc543928291051e 0x1b8c1838ae70ae6 0x154c25081830932 0x17cc25185f10d5e))) (q (q (w 0x1e5654186d9035e 0x1a7c09f812900d1 0xae409a81c1037e 0x1b645738291051e) (w 0x2a0c35785530306 0x2ae42ab8a888d3f 0x7fc07486c9041e 0x1a7c13e8281151e)) (q (w 0x60c37183070f2a 0x128425185f10aa6 0x6bc2f986af1506 0x1d3c57345578db2) (w 0x1b6454186af0aa6 0x4d44ec820f16d2 0x3f436c81d303b2 0x154c13e8a830aae)))))) (q (q (q (q (q (w 0x103c415469f8d5e 0xa0c5868579160a 0x4a409380690072 0x6fc0098ae70bd6) (w 0x4d451485ef0382 0x2a3c1488263051e 0x6bc35785531506 0xae434f474f8db2)) (q (w 0x1abc57386d90e9e 0x1cec227834c8d3f 0x18c2d4843d038a 0xa04392820f062a) (w 0xae4131813504fa 0x154c57381d303b2 0x1abc36c81af1506 0xa4c3ed85cc889f))) (q (q (w 0x154c34f844f151e 0x1b643578a830ace 0x1d8a227c55701fa 0x16a62f9855787fe) (w 0x113c2f880fd035e 0x1abc5738b6b0db2 0x6c1a8444f8db2 0x6bc3b185f28d3f)) (q (w 0x60c2f880fd0db2 0xffc54186af089e 0x2b9c36c81210b9a 0x10441a740fd8d5e) (w 0x4d44ad8788889f 0x1c960ef81eb03ca 0xb040f581e515a1 0x1e5614687628e9f)))) (q (q (q (w 0x223edc74f0b59 0x20fe399882b8cf6 0x9ea431cad90be1 0x7124cbc295040e) (w 0x7ac4ad4a8380ba 0x8541264a8983ca 0x84c3b0827a849b 0x2ade00c82469537)) (q (w 0x17bc22e814f08b2 0x15b42b3886d0a72 0x24d400b82428a73 0x256c1214ab9842a) (w 0x2b9e00b814315a3 0x292c385801111c9 0x1b8c24c8afd087a 0x60c2a985671526))) (q (q (w 0x5c2472c0370bce 0x256c12041718b32 0x2a4e371843e8b33 0xcfc183849b16c9) (w 0x5cc0ca81a11502 0x15cc2b8813312e2 0x5ce19d80370bce 0x17cc1ab8b570fb5)) (q (w 0x1f6e01b85e7035e 0x179c3c486dd0269 0x4740fb46dd806e 0x1f0c1ca80d7015e) (w 0xa3c11782bd0576 0x6bc01b85e7026a 0x2441eb80ca815f 0xaf40ca80d904f6))))) (q (q (q (q (w 0x90c057829112e2 0x57c2a380370bce 0x6bc582814f0a8a 0x17ac3ed8172815f) (w 0x794213841d0df2 0x256c1488971057a 0x11340af814f015e 0x6bc01b85e7160a)) (q (w 0x2be2f185450a8e 0x35e0d78af90e29 0x220b9c3b30195 0xe4004439580ba) (w 0x12623edc0110122 0x28ec1234afd8aa6 0x19dc1408a2d0072 0xdc2f384b50306))) (q (q (w 0x77436c813d025e 0x1c7424146d98e2a 0x17c42518b658ae2 0x2dae578800896d3) (w 0x17b45b6c3cd1639 0x17ca5b7c0c5016a 0x2b842bc469d8d3a 0x2dd62dd83cd16e3)) (q (w 0x17325bbc3ff0b99 0x2b143a14b798d62 0x2dee58a85ee8e87 0x152a5a6c0131699) (w 0x6fa17dc2fd05f6 0x32a5bec54b02c6 0x2e061eb8b7f87ce 0x90c537821513a5)))) (q (q (q (w 0xf5c1f385450196 0x854103851e9707 0xa0c01c878a970b 0x2e2633a85ea970f) (w 0xdc2f38b8301f9 0x2e2e0a481c49707 0x2e140998ae70481 0x2ae42a2839313a6)) (q (w 0x3f401b85e71706 0x2c140d787149707 0x26f25c6c149029e 0x17b42fa83c70ae6) (w 0x91c06380b51572 0x179c07e8541171a 0x6fa4decb83006e 0x2e041234b8d95f2))) (q (q (w 0x2ba5c7c9bd01fa 0x3f438a81550896 0x2e3c0af89bd0a82 0x239454e40af9706) (w 0x15b4121821512b6 0x3f401b85e70ae2 0x265e07989969723 0x52c2f78b811721)) (q (w 0x2e3c09b815f015e 0x3f45c1845d137a 0x169458b85f0815f 0x2c242a9836b0e3a) (w 0x15b4404851b0a2e 0x11742a380370bce 0x152c23285ef08de 0x16962f680fd015e))))))) (q (q (q (q (q (q (w 0xa0c3bf85510901 0x119401b85e704f6 0x120411e8b8c8903 0x152c09a8af91552) (w 0x120605780fd0a8e 0xdac482881305dd 0x145c58485a504f6 0x179c103822b0a36)) (q (w 0x11942378547006e 0x2407e80af0a96 0x90c10a8a9c8b4b 0x2e3424088e5026e) (w 0x15c42b685a5026a 0x17bc22e80370bce 0x3f4057854b08ca 0x16965a68b8a8903))) (q (q (w 0x3f2240c0fd0902 0x2e1c13e45a58b4a 0x2a760ce879a937b 0xb1c23b814b1616) (w 0x2c2e2bc89bd170a 0x1642f58a990b59 0x11dc385805116ba 0x2c2c2a8851f058e)) (q (w 0x242f980370bce 0x17c409984810b4a 0x2bc2a580fd11ca 0x17aa585c0af0a8e) (w 0x29ac1a485ed1566 0x152c02082fb05ee 0x9ec4ac871d070e 0x146c28b8b090aa6)))) (q (q (q (w 0x17bc2a388090456 0x16644ad81370296 0x16940048b0b026a 0x3f401b85e70902) (w 0x2bc5be42f7815e 0xbde17b80fd027a 0xa14491826310c5 0x58c49a82bb087a)) (q (w 0x4c4097885302be 0x6bc2f980370bce 0x1c542a585470a16 0x120605780fd05ee) (w 0xee42d2c6f50195 0x218e17b87150032 0x15b4431890908b5 0x24d42fa82470a16))) (q (q (w 0x2e14163847703fe 0xdc2f385470482 0x6bc05780fd0a96 0x218e24082f70e2a) (w 0x17c408484a313e5 0x218c2bc892504ee 0xa441cb839b033e 0x9042cc8b8512e2)) (q (w 0x17cc01b85e70ace 0x1c542a3850b035e 0x120405780fd05ee 0x8f41de8a8c8b33) (w 0x9ec1c7844d03fe 0x4cc148851f10ce 0x6bc01b85e70ada 0x1c542a585470a16))))) (q (q (q (q (w 0x17d405780fd05ee 0x256c147827a877b 0xdc2f383bd026a 0x120417b871501fa) (w 0x2407989f2877b 0xef413b8243002e 0x249440585f10946 0xdc2f385670af2)) (q (w 0x151c28581af0be6 0x2bc07e82f70e2a 0x2a0454c42778b32 0x12642f884110bd6) (w 0x9342d688670896 0x25c414881e50342 0x9dc2bb8731026a 0x178c01b85e70b32))) (q (q (w 0x17cc05780fd0a96 0x120417b8715035e 0x219c0a28134815f 0x179c0d78291051e) (w 0x151a13bc0fd006e 0x15cc2b8856d121e 0x17bc38e88e305ef 0x17d413b87150296)) (q (w 0x267413d86ef0aa6 0x31404885ed0506 0x2bc10982410486 0x3f401b85e70ada) (w 0x17d45b785ba815f 0x17dc2a887330486 0xdc2f380fd0426 0xef43b08282877b)))) (q (q (q (w 0x179c07e8213015e 0x2d2c38a4481806e 0xdc2f3829301e6 0x26442fb459981fa) (w 0x25d23b0c0af0e67 0x117c3b085f513ba 0x4d41ff81450bde 0x6bc148828f0be6)) (q (w 0x17dc2b8856d0e2a 0x173409b8285015e 0x120407e82410b32 0x1d8601b85e70506) (w 0x17d2431c90b0a09 0x2024431890b9322 0x15cc1ff89bd026a 0x3a414280af0bee))) (q (q (w 0x5c00485990b9a 0x179c14184810486 0x9043b0813d006e 0x30c2dd459981fa) (w 0x128c24e85f08ec3 0x218e01e89d90942 0xa144318b4d0011 0x2bc10a85f50eae)) (q (w 0x16641038b8d0be6 0x120401b85e701fa 0x243e53a85f090c7 0x218c38586770bde) (w 0x8542fa875703fe 0xdc2f380fd0b32 0x239458a4863815e 0x4f40a5895b0bde)))))) (q (q (q (w 0x2bc2b6875710c6 0x8542fa81ff0902 0xdc2f380fd0b32 0x2bc48685f690c7) (w 0x1c5414985cd0bea 0x179c2cc821510c6 0xa4e14280fd006e 0xa140d78ad90be5)) (q (w 0x4dc54f45998a1a 0xdc2f380fd0482 0x164c0b8848690c7 0x156c19083ed094a) (w 0xdc2b885671322 0x17d42f883770a1a 0x154c2a8871d054e 0x118427280370bce))) (q (w 0x52c2f7871d10c6 0xb42cc85e90e2a 0x17d400b850d0012 0x9b412082430be2) (w 0xa1414985530aa2 0x3f401b85e70ada 0xb624080af0bee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(20,1049431082355728518),(22,12684967999),(23,16309379303),(27,516155),(34,8154384220769223819403),(53,113261375783055),(54,117659959230615),(61,435806883542358030672054009992),(87,16711499839),(89,116560246309013),(102,63227824889926),(103,8966090515553747280019),(107,132503232192575),(123,12483526811),(124,14228791503),(126,1491007),(127,8154433764212744593544),(140,106115020071065),(150,222104838832168),(163,113813010899089),(179,69521130730617819446427782),(181,32340684347767820887670790),(183,8596759265629327753272),(185,8006783227888810475654),(215,16174817343),(218,75566571647587284057178284),(247,132503232192657),(252,1080969475564880016),(253,33248374904215516744073233),(258,34456489031063754745643026),(270,56826413423925238221193362),(272,5091464235976343886985853390094470),(281,316949224417054769037235871783),(294,1094478076094898346),(298,74962293182682366792278184),(303,1103480874954039442),(305,9224453029973129003178),(307,34088820293661),(315,9187568525932737388607),(337,8523413693231168536710),(340,4353697344013394558998),(341,55312414801313917301022762),(353,222656742391880),(360,71032878404550149320851595),(361,1089999768255258822),(363,26297235985448724523532298),(367,7933036814229268979851),(379,75264635146907629094887487),(380,106114617516192),(381,16711819465),(386,1121529364297031849),(388,3099408829990284967942),(401,544998784414605404),(419,134704335896755),(421,8191291231262544814215),(431,1121528814205788361),(437,16174973137),(453,977399330801049742),(458,788210208870621322),(469,132504104698025),(470,35667370430758767548620847),(474,136904701575369),(478,138005353488447),(480,569517707998579937309006938246),(488,136903762043084),(489,999917329071677587),(494,136905573982361),(507,117655462412310),(539,106994288989976863223627858),(551,114363102478478),(561,136905573933217),(570,8966135550450710519986),(573,9150666051479267508390),(575,316948317648898579822774288466),(576,11409711167),(578,495455339819950122),(583,1094498968359288949),(595,100617260753065),(596,8855306445777454497936),(629,531487984525697074),(648,1080981022584717456),(649,116009685147786),(652,16778928289),(668,55313337413268520492007487),(670,38690090871222504912248857),(671,136905574195431),(676,1058449279075877039),(683,62129588109341),(707,14564352151),(708,72543740522157157096472720),(709,222652312666118),(710,35667554938734102595821638),(712,132504104689837),(714,1040449725382910154),(715,136355079839911),(716,7121294459309631823935),(717,35738087784496),(718,8191327264458348429462),(719,481917598876016666),(720,8006463455270622101608),(721,1080994216724144288),(722,9187442425140620705926),(724,131948576473117),(725,968389382498779286),(727,864786795631353905),(729,4169387543009098809414),(731,1080959577744744497),(741,1116976274834137143),(764,126457662546031),(765,1121524411997741135),(766,131957100232815),(767,1080943079768596527),(768,9150422825756194070571),(799,9187528005075795230806),(812,14832836817),(813,8634076139426289926282),(814,544997684231815238),(815,131956831797359),(816,35667370426252419142180911),(817,783720353071489158),(818,1094503917638443206),(819,4464539943539661078553),(820,134702456807590),(821,4722897969754994884670),(822,4722911480553876996158),(823,6161744005855139651682),(824,9150666051479267770566),(825,972895730972352647),(826,8191331766408306016398),(827,1058448728514674830),(828,100617059221639),(829,100617059246215),(830,508942495779250208),(831,129204092354606),(832,136354878636151),(833,131956831281259),(834,136353804632183),(835,126456051998839),(836,136354878374007),(837,3947882487389555646478),(838,6862972482235436236814),(839,1094477525801844870),(840,999912930018467982),(841,9261202387537900388491),(842,1089995916138832007),(843,999917328803635350),(844,36574359983911165934223398),(845,4464621031426389229606),(846,72540272088361053138387000),(847,8191291231260195799175),(848,9224457533569333829771),(849,4722659250934244638752),(850,1044962122311065775),(851,1085489570484183200),(852,4722659249834732945440),(853,132504104542368),(854,1085489570484134048),(855,12483739711),(856,102814874558598),(857,869296994744795292),(858,1687647),(859,1117005969500332110),(860,132504104591520),(861,14362787959),(862,792729753295634571),(863,869298093920985248),(864,1040432131183337622),(865,4169243410226689130510),(866,1121529912374952103),(867,869293696008708268),(868,106114953126063),(869,1117010367815278650),(870,16644751479),(871,119309226680439),(872,16643973175),(873,16644489335),(874,16107815023),(875,8228094636420488282251),(876,75566608347399756174401599),(877,2048215),(878,619040748924405062308191338559),(879,842269349062525062),(880,1058448728581857446),(881,1062978718233223343),(882,132504104698031),(883,75263823598275122662138006),(884,2048207),(885,16644571265),(886,517964540521439261),(887,138001259356243),(888,1085494517078286505),(889,85772310077578),(890,16711688345),(891,1085473625686253728),(892,67103057766500568564629638),(893,7822356349788219818144),(894,103916131229862),(895,113813212414112),(896,12483674175),(897,8523265060698026549423),(898,1753183),(899,16108044399),(900,1058442681200779430),(901,1040432130981970062),(902,999917878492373195),(903,15436726383),(904,15705161839),(905,1053928081825734717),(906,12886327359),(907,1085481321395232934),(908,1116963084050464860),(909,136904835711087),(910,133056611278947),(911,842269899086741643),(912,932347939015483531),(913,8191327264458348347539),(914,75566497671438364191367313),(915,9150670557827942449320),(916,131957099716711),(917,1130538209128112274),(918,869295345141883022),(919,133055269232743),(920,9224241334399477915818),(921,136347160117308),(922,132505715417264),(923,549708249222812337272173297751),(924,1126029113016426669),(925,131957301846188),(926,66528171720760),(927,8523395675534191083655),(928,292768064397901853),(929,7932924208295196156042),(930,4243030393119402549274),(931,508967238213845034),(932,1085496168627437740),(933,950324400346783842),(934,65289816484907333759189128),(935,106115422748817),(936,4464621029226829250616),(937,576520132105822237),(938,32342566131844918475612174),(939,16643956851),(940,977373487780929670),(941,70376529289245),(942,69521425946094037854437510),(943,1053948427355119754),(944,118209782145048),(945,62129588371516),(946,8191291231259122057351),(947,1121515062055239740),(948,36574359866791184122036249),(949,8633913992245169733770),(950,427877702687981600),(951,9224466540222524047538),(952,596758433233301061579059953696),(953,7121280980950436905116),(954,1085473625552003228),(955,132505379938511),(956,33249260347934903093248014),(957,1126029114626760843),(958,130300718579772),(959,8892267496166426804392),(960,33249260347934903160397838),(961,38690090632502035633012768),(962,1058448728581857422),(963,105561236906039),(964,619040748924423079455949734062),(965,103915594293390),(966,4726370957172189611122971573862534),(967,6604465837232668205094),(968,6973445756352802979872),(969,132505916866767),(970,508965587939500061),(971,33249407921889691860066342),(972,9150449786876590481433),(973,96768768655499),(974,118211393167510),(975,56826413405907541311045770),(976,1040449725315760270),(977,968390482010407111),(978,69517957539324481074241592),(979,121510599164104),(980,1085485721589465289),(981,8855301946026721869968),(982,9150670557827942711496),(983,14564384972),(984,968389382498336903),(985,16711885004),(986,614091105752619530346382131292),(987,121510196510920),(988,35667370430758769427669039),(989,4353954082179651166263),(990,136904768684149),(991,468430992471277606),(992,136903694622889),(993,56826413405907541311021203),(994,132505044336838),(995,1062978719843958971),(996,1094477526070509718),(997,122060287877280),(998,941344690761965702),(999,9224466514380846350490),(1000,9224241334398806737050),(1001,12953428128),(1002,134698765090876),(1003,122059280875676),(1004,35667111987164161644027926),(1005,10403111055),(1006,977398780709625990),(1007,1126033512673812693),(1008,118209782145162),(1009,1094498968359362743),(1010,100617461874835),(1011,824256598813925514),(1012,999920077314203793),(1013,544998784213172286),(1014,127007620407462),(1015,4464404833902378024992),(1016,8855437073259412701341),(1017,130307833176236),(1018,4353940568632795340862),(1019,124802153930826),(1020,1121528813870252208),(1021,14564294809),(1022,1085496168627806416),(1023,58830449401898),(1024,810744151671111819),(1025,8523206506205483950226),(1026,8892375597952793968813),(1027,1130532713315066002),(1028,1126034609567867050),(1029,16309272763),(1030,515043509127709532471063355532),(1031,1040449725517127830),(1032,67103057766500568564818064),(1033,999913480378343563),(1034,1089973376687440038),(1035,4722911478904609554494),(1036,9224466535821591634037),(1037,9224489063168194805970),(1038,118209782366361),(1039,16309379294),(1040,1085494518957400233),(1041,6862972492131779592286),(1042,106114214789265),(1043,8596714223584733315142),(1044,1035925232752582790),(1045,824254949345083530),(1046,619044982009677809410660270249),(1047,8892389116999019921579),(1048,4722884455657577889854),(1049,999917878962176135),(1050,999913480378728583),(1051,4722911482202070376473),(1052,8191286724910715617415),(1053,12953551001),(1054,69521425955105635693084872),(1055,842273747377528970),(1056,69521425946094587946287304),(1057,121504155983932),(1058,16712106199),(1059,136903963369680),(1060,1035928531555958952),(1061,75263601795935744734019654),(1062,517970587902730319),(1063,130307027828941),(1064,14161469587),(1065,136904701575337),(1066,1121523315976364201),(1067,9224493566767821938869),(1068,8560329705974331457736),(1069,1040455772629418119),(1070,1121530463808970968),(1071,71032878404550149388493005),(1072,8671005660219757420744),(1073,1130501369985032255),(1074,1080992019110232231),(1075,9187568551774012211367),(1076,100617260572807),(1077,9224493566766748197045),(1078,544999334170386520),(1079,9187514494833246453960),(1080,122610110701756),(1081,531485235478011966),(1082,35667370430758769427931215),(1083,38690090871222505986252825),(1084,6420192083717357494335),(1085,9224435015574619799756),(1086,1085473625149415592),(1087,122060086575264),(1088,1085489569477165209),(1089,1040450275608510671),(1090,1121528814205984976),(1091,95668317331519),(1092,531486885819433022),(1093,12282380423),(1094,4353940565334864707654),(1095,4722861930511541452855),(1096,74962293200719307437859016),(1097,74962293200719307437867208),(1098,1035923583082487945),(1099,481936843349835855),(1100,1085489020191482032),(1101,1053937981860438171),(1102,75564800543957035533877386),(1103,35738087718944),(1104,1126033512673747122),(1105,62129588420687),(1106,576525630670757950),(1107,8634116676221453066444),(1108,8634076139976448901318),(1109,1085496168627699915),(1110,70375992418333),(1111,1121529914053157077),(1112,9224471048769685340372),(1113,127005875159175),(1114,999920077515235473),(1115,122059549286545),(1116,1126033509451735123),(1117,1049465722005545138),(1118,9187577554025263325362),(1119,9187564044875917402320),(1120,132506789003383),(1121,100617260769449),(1122,8966117537150907105427),(1123,8523395679382683443335),(1124,4280162597888548659282),(1125,132505177284623),(1126,1022381994384711762),(1127,2048095),(1128,423388948011114525),(1129,35667259750294327170621519),(1130,4746653366775841286068112920764616),(1131,576524530152382493),(1132,66528171532317),(1133,15772475506),(1134,15771517030),(1135,1117024664621359272),(1136,792729753094414482),(1137,1103446787610132562),(1138,8670793969594176520255),(1139,544998784414572632),(1140,481936842544504902),(1141,1085473625619144864),(1142,1085495617328259232),(1143,531488535422451799),(1144,4722884457306241294398),(1145,75264524642109967228846280),(1146,544757697290793403921059741836),(1147,999917328870326343),(1148,999917328870269063),(1149,95668317429823),(1150,103915929870504),(1151,15771574391),(1152,576527280475308124),(1153,9187564046525251584172),(1154,8929224049554385174726),(1155,1085494518957547718),(1156,1022381994384711730),(1157,133049027887164),(1158,66528171491357),(1159,8633598707281676460082),(1160,132506990485703),(1161,1085495067505336465),(1162,1094504467595583690),(1163,869298643475431581),(1164,127008761258150),(1165,819750801304248454),(1166,9224218816400468451467),(1167,1058449279075721355),(1168,1085489570752659616),(1169,9261355500028149792934),(1170,15772401851),(1171,8855495625551522644155),(1172,1058452027854921882),(1173,132505916858528),(1174,1089993170044461257),(1175,8929264585249633525961),(1176,132506856513737),(1177,995412079573213345),(1178,133603213631654),(1179,133603213631527),(1180,4058765633058645860366),(1181,132504104468625),(1182,8560329705972183711912),(1183,9224457533572756660429),(1184,1121528814004502732),(1185,8560329705974532849870),(1186,134706416484531),(1187,136905372786904),(1188,136905372664009),(1189,1085496718383546573),(1190,1121529362619465908),(1191,70428452388232082201436310),(1192,75566792796825545340256426),(1193,134706416484541),(1194,4722884457306845331518),(1195,136903627743435),(1196,75264561576132710451806408),(1197,842273747646120104),(1198,1040434330542112918),(1199,133051376934972),(1200,977398780709626007),(1201,136905506881717),(1202,128104850071694),(1203,127005875183751),(1204,106115557032093),(1205,1103452285034127452),(1206,9224466514930870706330),(1207,9224493566766748229813),(1208,106115422879917),(1209,8966153550553756868782),(1211,16712007797),(1212,9187564043226314367183),(1213,1121529362552316105),(1214,69521425959608685430431946),(1215,72544146395566073112510632),(1216,134704336044232),(1217,113809252556943),(1218,9187564044322335940742),(1219,8523395679932775006415),(1220,9224218816399394660499),(1221,1089989871509561545),(1222,8191291231262544846987),(1223,75566534713564542445150347),(1224,66528171753532),(1225,1121531013698519208),(1226,121510599155912),(1227,6899906541816393212043),(1228,8966117537701804040339),(1229,9224493566767822184658),(1230,1094477525197996179),(1231,9187564043225576104141),(1232,8670969628123868012742),(1233,9187564044874306650313),(1234,132504104632497),(1235,8634076143824806731977),(1236,1117027411990945952),(1237,8892267498365449994400),(1238,121510196502728),(1239,4722911483303461453912),(1240,1040455772629557383),(1241,1044962121035997319),(1242,133055471313042),(1243,1040450275608486035),(1244,9150666051479267909830),(1245,100067437764751),(1246,75564763609934843342045323),(1247,63777848959005),(1248,75566829690313690879967366),(1249,128106460790951),(1250,4243246590093725286470),(1251,134705007132872),(1252,8892375600151817486536),(1253,1121528813870399686),(1254,136903761993935),(1255,134706416558269),(1256,9187568541327712329888),(1257,134706416525492),(1258,1121529363693248692),(1259,136904768463029),(1261,8855234388183685062800),(1263,1117024664621359281),(1264,8191327264457945694343),(1265,9150404751430072582169),(1266,9224430485583491883162),(1267,9224466540772346904746),(1268,38689795484596856615723040),(1269,14832697501),(1270,999917878492332189),(1271,1126002723327918234),(1272,596757829287291979570710364336),(1274,792729752825897095),(1275,1085463728873414798),(1276,9224430486133851676826),(1277,1094503917571219669),(1278,1085463729074946190),(1279,8191286724913870004363),(1280,119311374639250),(1281,1121528814071316649),(1282,4908912643605128467963932409708744),(1283,8634098642579275219111),(1284,16778977487),(1285,70729023428980979902234762),(1286,1121528814138884313),(1287,1085463728604979342),(1288,1044962122311000233),(1289,8892389111500186714283),(1290,70730351734181270345859210),(1291,9224430507025847632010),(1292,999920077448151185),(1293,106115020095645),(1294,1094478076094660755),(1295,999918424825208977),(1296,8117414157133615882380),(1297,70427603630808318149271692),(1298,1049465169229701254),(1299,1121529913046163637),(1300,1040428282691272873),(1301,106115557187752),(1302,1126003273486385299),(1303,58827831894045),(1304,481936843349811226),(1305,549708249223190672079955509382),(1306,6161707950666083065870),(1307,8596714223584733315110),(1308,106114147680413),(1309,83022926962826),(1310,9150670557827942441133),(1311,9261233907786281304210),(1312,98416425255046),(1313,75566829861463123251609746),(1314,4243233078742872481830),(1315,69521425950599287017750662),(1316,508942495980453905),(1317,127005875363990),(1318,8523413684433464967302),(1319,968391031765778567),(1320,1040455773166624934),(1321,599232499111764944048062873734),(1322,16309379167),(1323,6862837375892594237487),(1324,797207507151314976),(1325,75566719221539873800667290),(1326,599232499111764944048062873743),(1327,127008760782983),(1328,1121528813870399654),(1329,121510062317725),(1330,8191349783005838442653),(1331,1130528314731618442),(1332,128657693171850),(1333,1121518367436062921),(1334,136904030486741),(1335,1121523862846480534),(1336,1035947225669755014),(1337,136355683467324),(1339,4280162597888548659250),(1340,1121528814205796553),(1341,1126029114627170474),(1342,1121531011081502901),(1343,8191345279956504141984),(1344,113259361722383),(1345,788223404419457159),(1346,999917328736551072),(1347,70729134154481968390389898),(1348,7121285486199533084817),(1349,576527280474906653),(1351,9224218816400871252138),(1352,9224218816400871252141),(1353,8929287105995609694383),(1354,531488535422361650),(1355,842272098110234792),(1357,846779546565165203),(1358,851276548451647627),(1360,9187577558970112794791),(1361,74960300722647721283412024),(1362,8929224034708830453926),(1363,35667481111223211685240911),(1364,8892118868581959295122),(1365,824256600088977543),(1366,900812294585450633),(1367,134704336085199),(1368,9261116808147917725862),(1370,1126002723126616218),(1371,109413689245831),(1372,133603213631623),(1373,1094503917571063974),(1374,8486466149785069477952),(1375,121510397894802),(1376,6862977020473640075402),(1377,132506722140336),(1378,968374537145409671),(1379,8670987641421523443850),(1380,999917878760439964),(1381,977347647378432103),(1382,106115422920864),(1383,7969808679346547925128),(1384,842273747176325270),(1385,9224430507025579335855),(1386,85772309971079),(1387,14832705692),(1389,15704399981),(1390,41709275021116697817339640095509233798),(1391,122609775304850),(1392,1826902),(1393,67103352950441142543122578),(1394,869297544299405472),(1395,842273747176317063),(1396,6899893028269067485329),(1397,1094503917571219657),(1398,1130531065322496166),(1399,14228791441),(1400,96768768532615),(1401,806241102067851402),(1402,824255500577456266),(1403,1085466478122492072),(1404,132503232192687),(1405,1062978720112394410),(1406,1062978719843836074),(1407,100616522031211),(1408,106114214731921),(1409,1080992019110371495),(1410,1121530463741853863),(1411,824256600223375531),(1412,1103504516803109003),(1414,134705611301043),(1415,1121528814205984944),(1416,495454788252196878),(1417,1085489570752692436),(1418,73148645694400096562372658),(1420,8744810635517526139046),(1421,1085484072456257681),(1422,63227824889878),(1423,132506789265527),(1424,9224466535820987424915),(1425,132506990534832),(1426,74962256293718160435437736),(1427,1085496714558021774),(1428,63779258597468),(1429,102263172268061),(1430,15772278971),(1431,63777848959036),(1432,63227757674522),(1433,4058576456583313965070),(1434,531486885618106430),(1435,4353827965996922167366),(1436,106114684616861),(1437,9187577558970112794774),(1438,16712106188),(1439,8892330561406764654748),(1440,74962145626768368505028776),(1441,138004951490731),(1442,114912791191690),(1443,599232499111751435999570624679),(1444,8523413690482456576143),(1446,12282093703),(1447,100617126535334),(1448,106115422871725),(1449,134706416476340),(1450,12953329680),(1451,869283246352506959),(1452,8191331764209014341792),(1453,932341339932188806),(1454,113811198722191),(1455,9224471048769685397718),(1456,7121294495598079500455),(1457,869291493696569373),(1458,73148645649359151680708650),(1459,75564985011400523086422183),(1460,8929278036117547376682),(1461,792729751819272330),(1462,544998782669103126),(1464,2048086),(1465,9224286370945775779996),(1466,137449155010649),(1467,1278045),(1468,102814740168732),(1469,73148646198804354406703154),(1471,9187455947484374909062),(1472,1121515614361501830),(1474,1103498469489172659),(1476,8191331766407701577806),(1477,824254950485901447),(1478,1085466477988233382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7141038011047d 0xdc2f38149171a 0x5c60d7871501fa 0x17dc4cb88d90b99) (w 0xb412685f5015e 0x17a401b85e701fa 0x12040b88009035e 0xb3451f85ec8527)) (q (w 0x9ec22482d5047a 0x238454781370bd6 0x15b457c8b8d0e42 0x3f401b85e70ae2) (w 0x240d78715005a 0x17ca0b8c48102e2 0x2bc2fb845f0526 0x152438e81708527))) (q (q (w 0x1c54149817195f2 0x17dc22f85f3035e 0x3f4016824d015e 0x5c2149c0370bce) (w 0x179c07e802d049a 0x5c60d78715006e 0x5c4103886304f9 0xb407e80370bce)) (q (w 0x1c7433741718526 0x15b413e85530482 0x3f4016824d0ae2 0x243a190c0370bce) (w 0xb412685f50aa6 0x7fc01b85e701fa 0x2c521bbc2930642 0xb412685f50ada)))) (q (q (q (w 0x7fc01b85e701fa 0x12621f6c2930642 0xaec230c2630342 0xb41268441087a) (w 0x5c401b85e701fa 0x5c62f483ed06ee 0x23821f6c1cf0b59 0x23944ad84990db2)) (q (w 0x179c140848101fa 0x2c5438a802d006e 0x7fc1bb8171055e 0x110421e82930642) (w 0xb412685f50ada 0x5c601b85e701fa 0x115c2dd845d10ed 0x31c00c80c10bda))) (q (q (w 0x15b42b3814f048e 0x5c42f780af0bee 0xffc191429381fa 0x1c5415e88fb0b9a) (w 0x9342fa80af0bee 0xdc2f380fd005a 0x58c23d43218be2 0xc840a586a5037e)) (q (w 0x5c42f780af099e 0x3f4016824d087e 0x902190c0370bce 0x1c540a58b8d040e) (w 0x3f401b85e7035e 0xa4c020800886ef 0x154c1408481093e 0x179c1bb85f30642))))) (q (q (q (q (w 0x5c42f7802d006e 0x3045ba85388527 0xdc2f3855301fa 0x7fc484829288af) (w 0x17cc190855304fa 0x15b40b885ef06ee 0x3f4016824d0bea 0x17d43ab80370bce)) (q (w 0x179c057802d049a 0x22016c0fd006e 0x90412180170122 0xdc2f3803f04e6) (w 0x256a057c02d01fa 0x5245a6824112ca 0x1bbc38e88e282e3 0xef42f685ef05ee))) (q (q (w 0x90c13f87430296 0x5c400482130482 0x6040ba80fd0ada 0xdc2f387150306) (w 0x5c605785f5005a 0xe4c16682d51711 0x17b42a58545148a 0x4dc0de8577077a)) (q (w 0x904121827f0e86 0x17c40c080fd0426 0xb401b85e70306 0x25dc2734293815e) (w 0x97455142f78ada 0x17cc17b85f708be 0x70c0ff820701ae 0x240a48b4d0482)))) (q (q (q (w 0x1a942f7871d0526 0x3f441f85bb02e2 0x10fc2fa81810bd2 0xdc2f387150306) (w 0x52412040d7805a 0x35c135871501fa 0x5c601b85e7005a 0x1512149cb410e91)) (q (w 0xbde2b8856d146e 0x974190c3cd0e79 0x4d411582f70bee 0x9042dd8137027a) (w 0x5d42f480fd107e 0x35c13585f50302 0x179c38a81830e3a 0x90a17bc02d006e))) (q (q (w 0x52c1204377818a 0x17b417b85ef077b 0x9ac0b8800906ee 0x1c540c080fd01ae) (w 0x35e01b85e7005a 0x90c0a585130edd 0x35c10a8551126a 0x179c38a81810306)) (q (w 0x35e01680fd006e 0x6bc2f98b7510d9 0x1074362417181ae 0x3f449a80d70582) (w 0x15e417bc0370bce 0x5142f781710bee 0xa3c285813502b6 0x9fc05e8505032e)))))) (q (q (q (q (q (w 0x2bc12185130012 0x179c2a889351572 0x35c01680fd006e 0x120613b80d682e3) (w 0x154c0ca81b70319 0x2bc240827f0576 0x35c01680370bce 0x2bc13f448182e2)) (q (w 0x6540db818d0aa6 0xb401b85e70576 0x21e443640af81ae 0x241bb85ed0582) (w 0x56c0a281430bde 0xa3c3ab8135027a 0x12042fb80af032e 0xb407e80370bce))) (q (q (w 0x17d406b81af0be6 0x221c0fb40af82e2 0x3f4057824082e3 0x5d4494875e815f) (w 0xb413980d712b6 0xdc2f380fd015e 0x35c3648af48903 0x242408143040e)) (q (w 0x179c07e80af0426 0xaec06b4487806e 0xdc2f380af04d6 0x1d5c22b4499805a) (w 0x854097818d0bea 0x17cc243802d0a6e 0x50c12380d7035e 0x2bc10980090902)))) (q (q (q (w 0x50e01b85e701fa 0x152c15e841d1249 0x63413581430bee 0x58c097802d090e) (w 0x2bc06b84990902 0x17aa057c0370bce 0x6bc2f98357089e 0x2bc01d804301ae)) (q (w 0x1d3a0a1c355005a 0x17cc01b85e716ae 0x50c2d680d7035e 0x90c13582ba8287) (w 0x25743ae85770e4a 0x61c00180d701fa 0x10c01b85e702f6 0x115e01680af0076))) (q (q (w 0x115c06581230e9d 0xc06b80370bce 0x1f8a22bc0af000e 0x2c741d285f506ea) (w 0xdc2f385730ada 0x206438e448181fa 0x2d44ae85ef10da 0x128c24184330902)) (q (w 0x5ec0b480fd0ae2 0xdc2f381870be2 0x2bc06b81af0be6 0x276c15d4481805a) (w 0x120413a826f0482 0x35c0d780fd08ae 0xb4057818102f6 0x115e1cf80370bce))))) (q (q (q (q (w 0x32c0ad812303ed 0x90c12082bb057a 0x17d2240c27504de 0x1e2409a882d0b32) (w 0x60406b80fd04fe 0x61c2f8803f02f6 0xb401b85e7015e 0x2da42f744878a6e)) (q (w 0x12960a282a28933 0x17bc22f871d154d 0x256c2b685eb094a 0x61c10a85f3087e) (w 0x5ec1cf8481090e 0x2bc00180070302 0x3f401680d7035e 0xaf2252c0370bce))) (q (q (w 0x9ac252845710f2 0x3f41cf8481090e 0x1c00180d7035e 0xb4057818102f6) (w 0x1c7222bc0370bce 0x117c446869b126e 0x1e841a985ef059a 0x6bc2f9856d0826)) (q (w 0x17c401d804301ae 0xdc2f380af030e 0x3f422b85ed005a 0x8542a884868077) (w 0x115e07e80370bce 0x5a407e81450931 0x61c06b81af0be6 0xb401b85e7015e)))) (q (q (q (w 0x5a45b2448188ae 0x179c05781870be2 0x126622b802d006e 0x116c166830b0b65) (w 0x128c24084990bde 0x6bc2f9857312b6 0x3f42f8817b01ae 0x10fc01d85eb0286)) (q (w 0x179c057818708ae 0xaf201dc02d006e 0x9bc24082bb02e2 0x3f401d84870482) (w 0x5ec0c080d7035e 0xdc2f3802d015e 0xaf40ad81708077 0x9d413782410576))) (q (q (w 0x2bc0bd8181035e 0x3f401b85e7005a 0xec4065414381ae 0x56c2a5824701b2) (w 0xaec15e895b02c6 0x56c17b417184fe 0x9ac12086dd04ee 0x17dc0a1857902e2)) (q (w 0x6040bd803f0076 0x2bc0018007030e 0x179c07e802d01ae 0xf34436402d806e) (w 0xfcc45c855c8077 0x35e0168574815f 0x17ca07ec9d50a95 0x764514414391ce))))))) (q (q (q (q (q (q (w 0x12f42f741718bc6 0xbde16a85ea84ef 0x17d422bc02f0be1 0x121e4e9854a8903) (w 0xb04215816101fd 0x49c16040ff824e 0x273c211854c82c3 0x129614289908933)) (q (w 0x91a267c50d137d 0x5d45164537827a 0x15c601b82688a73 0x164e26584c70c89) (w 0x1666295843511a5 0x24f22d9c0370d15 0x1edc419466f88ca 0x4e429984468d37))) (q (q (w 0x80429782368db3 0x180c0b6860c8dbb 0x414019804c8e2b 0x63c0e047218216) (w 0x1732392c0030026 0x24e4303473d81d6 0x6bc2ba475f8c1a 0x1e2601b88888edf)) (q (w 0x1eea3dbc17d0499 0xdc2ba47bb86f2 0xb5418586449033 0x18aa41fc341067e) (w 0x19122ffc5ff0b5e 0x6cc345860d0272 0x133426386328c57 0x256c5b3824090c7)))) (q (q (q (w 0xaec5a881d9026a 0x77c15f48778aee 0x221e10a850490f3 0xd0245cc1e5057d) (w 0x2021a0c2d50992 0x4d2040c1a70342 0x216a0d3c1d503b6 0x6044de41db829a)) (q (w 0x234e078800890b7 0x1e22471c05f0e7d 0x16438f48e58976 0x23ee03181c08e3f) (w 0x1daa484ca5f0545 0x71c44f490f80ca 0x24e61f38546926f 0x15fc4bac0370565))) (q (q (w 0x66c3a449778512 0xdc426e4997961e 0x1d1e2b48746937b 0x27662088363085d) (w 0x2bba4edc411143e 0x1fec217842b0802 0x15fc15949dd916e 0x1424450838493e7)) (q (w 0x28de1288976943f 0x4d251fc8af06d5 0xa2c2ab4a458536 0x2a36577842e94eb) (w 0x1b9254cc3590ff5 0x27c0684a9f8446 0x1d62551c0e501ce 0x8a407080dd001e))))) (q (q (q (q (w 0x2a9e0098a248eb3 0x10a2559c585056d 0x11bc5614ad981f2 0x24841ef842a95eb) (w 0x1d1601b87449617 0x10ac21683e115dd 0x2c5e0e6889e962b 0xb2a402c3931009)) (q (w 0x137439a8b418666 0x279e2a789e69697 0x1a9a5abc03704c9 0x1ecc21746a78822) (w 0x100420180f916cb 0x10bc20187b296cf 0xdc445a4b69885a 0x2dbe0948a18916b))) (q (q (w 0x10a25a5c3911695 0xd8426f4b75878e 0x6540d0849c96fb 0x137c25889409707) (w 0xda458d494189ba 0x21c10243699282 0x21e01b826904ca 0x292c120879b15e5)) (q (w 0xdc4aa42058296 0x2c14113886684cb 0x255609e8b4e84d3 0x1902505c79b1415) (w 0x2f400446418a46 0x119c1b784de95e7 0x11ac1f4854a86df 0x1db612e876c87d3)))) (q (q (q (w 0x10aa58dc13d1029 0x49458a4b878f66 0x2e2602b8b32962b 0x2e36200836b16d1) (w 0x8fa5c7caef16d1 0x1d6611181310eb2 0x2122481c90309b5 0x177a5c8c46503c2)) (q (w 0x1ca43224b938a1a 0x94415946838d06 0x149c29686568e53 0xa5414b8134972b) (w 0x2d3e0a48b4e972f 0xa8248ec1811239 0x2e6613f8283032e 0x2e6e0d2819b0501))) (q (q (w 0x2cca5cec14b0545 0x11c426f4b9f8396 0x2e8e47085e29743 0x1c1c2f9802f04ed) (w 0x2e9626385f084ef 0x4225d3c5350bc9 0x2ea62bb8281006a 0x1752257c4af0939)) (q (w 0xb543304bab851a 0x1c44017870e8cc3 0x2a0e0c18a82975b 0x2ebe0d2819d161d) (w 0xda25d8c52d0be9 0x5f425741e983d2 0x12be584813486d3 0x1b92584c0650389)))))) (q (q (q (q (q (w 0x12ec31a4bb39456 0x6543e84bb5898a 0x18c23e8c57712e2 0x8ba5dbc4cd0996) (w 0x11b422c40db81b6 0x2eee1cb8b849773 0x182a5dec9cf0a8d 0x197a5dfc5350a62)) (q (w 0x7025e0c47108da 0x16f25e1c17503aa 0x17022dec5cb13c6 0x16ea2e0c5cb0f32) (w 0x2dcc24e45cb8176 0x1e0626587808f33 0x18d24f1c1cb1711 0x17c25c4c4cd0982))) (q (q (w 0x7342f44bc5914a 0x2ce1cd80b2978f 0x17da5cdc5771735 0x91a394c5e50e52) (w 0x8541214bc9946a 0x2f3626685ea9797 0x2a521d6c2d50759 0x14b42ef4a958ad2)) (q (w 0x2f3e0a288148bbf 0x21225e8c17b0501 0xc56a4bd392b6 0x15dc14b8bd095ab) (w 0xc00280fa97a3 0x29f653e854697ab 0x152a5ebc04b0205 0x9c0734bd988e2)))) (q (q (q (w 0x2f760ae824697b7 0x137a300c6010ca1 0x148c31b4bdf88d2 0x2f8e1e38b1c97c3) (w 0x151a155c16d0555 0x250c4a34be5970a 0x42c780ee97cf 0x3be2bb8a168003)) (q (w 0x190a2c7c2150be9 0x2bca320cb950c82 0x53c00446438182 0x128c5944a178876) (w 0x14cc29788dc972b 0x2fa647f857491bb 0x18e2330c5350cc1 0x39a303c60704a2))) (q (q (w 0x14cc30440ab8156 0x1922304cbbf0c76 0x18ee397863b0a5a 0x17ba2efc5df0bad) (w 0x13aa397c5f70a4a 0xbc4854bbf8402 0x22560ae88949217 0x40e14e81a30205)) (q (w 0x14fa158c1c70561 0x11945f34beb8a2e 0x2f765ee80e497cf 0x13aa5f6c5170a89) (w 0x69426d44eb886a 0x2fc60ca813497df 0x2fce2fa852f0bc9 0x2fd6297852b0c15))))) (q (q (q (q (w 0x114a5fbca810365 0x2fe6160816302b6 0x140a1f6c3ed0be5 0x140e2bb82230456) (w 0x18843288a2f0bc1 0x18740b6864c97f7 0x2ffe4d282be97fb 0x1d36061874d1039)) (q (w 0x7de098813303ed 0x179a091c1231275 0x295c30e468b8d16 0x295e2958644903b) (w 0x6c246ec8dd0bc9 0xa4415e4c01979a 0x90c4458af29807 0x173439e859e95e7))) (q (q (w 0x29122cfc5f10bce 0x13042f941198232 0xb0447e82bc948b 0xa4445c4c05959a) (w 0x30263208574980f 0x279e4f3819b1229 0x302e0f5811d0581 0x3f2606c4570bdd)) (q (w 0x4c40ad8163126a 0x175c517863c981f 0x2fee3658bfb0a4e 0x2c2608c6fd1029) (w 0x304e08081070732 0x904121814f0195 0x47445c4c159092 0x305e00887c89173)))) (q (q (q (w 0xaea45cc29b1171 0x2c8a5f7c1e717de 0xca426e4b23834a 0xaf260cc8a70b2a) (w 0x22e408e8917922e 0x267c1e8854a823b 0x1494324499f88ca 0x14ac32b4c1b8a46)) (q (w 0x307e53780fc983b 0xb8c4dc892f0ce1 0x297434f8a52925f 0x4c45e7469f848e) (w 0x2f3e2c88bd294bb 0x2f4e60d8c1d0c95 0x11dc16383011299 0x2536424820701fa))) (q (q (w 0x2a9260dcbd30ae9 0x7b415d8131028a 0x30860af8922983b 0x18da5f0cbe10c71) (w 0x2412611c6310a56 0x24161718883071e 0x15d2612c2e30785 0x56c15d4c278b26)) (q (w 0x19d2614c2411092 0x89c10f4c2b85c6 0xaf46058968985b 0x30be23487489817) (w 0x1652618c12f03da 0x17d24f8c2e313e2 0xecc3ee4c339016 0xa6c15e4c358032)))))))) (q (q (q (q (q (q (q (w 0x1f9605e87e4986f 0x30e60fb822b0575 0x1dce09781630ee5 0x212261dc8671029) (w 0x2d1c40a4c3d8446 0x58c2294b479092 0x2dcc24f4c3f828a 0x310629685ec96e7)) (q (w 0x175a621c4fb187d 0x202622c5d90a62 0x20625a84b3065e 0x12ce0728bdd004d) (w 0xa237bc29b0ded 0x10442f5402982ca 0x221e2a8888697bb 0x2f422ffc1ab0bfd))) (q (q (w 0xdc1334bd181e6 0x25be2a8896e84cf 0x23a21a0c40d0681 0x10445b7440d8816) (w 0xda62a9836891d3 0x2e423e1c0930f85 0x13243304b6f88e2 0x2e462098c2a8cc3)) (q (w 0x276a3b4c5290ed1 0xb1c57a49db822e 0x45e08b89dc95eb 0x278a3c0c2ad0f01) (w 0x13241d649dd899a 0x24162098904875b 0x18aa4f1c55314b5 0x102441f462b806e)))) (q (q (q (w 0x20fe2bd853a8813 0x2d9a152c2a50f05 0x14b439b47838822 0x20b6098882c8e6f) (w 0x1a2a52dc4c51111 0xb4394468b805a 0x24be209892e8e53 0x28c236ec0370db9)) (q (w 0x14d43dd440b8816 0xeb629883ac8f77 0x18aa518c535177d 0x160c152462b8b26) (w 0x160e2a8882c854b 0x4d2416c7310269 0x73c2d94b678336 0x30ae49285e6977f))) (q (q (w 0x1d5c2f889251655 0x190406b84c70b9a 0x2044248845a9657 0x2cae59585f48923) (w 0x2caa623c3cd0b75 0xbdc2f74c498242 0x154451785e685ef 0x131c40f85f0945f)) (q (w 0x31263668c4901ae 0x251a625c4cb0bdd 0x313e2328c4d941a 0x13046258ba50be6) (w 0x179a628cc4901ae 0xaaa3cbc5f10f2e 0x2ec42f64c5387da 0x269262bcc5118ab))))) (q (q (q (q (w 0x14fc4578ac30a2e 0x207c2f88c53163e 0x179c298828b0bde 0x202c2b485ed0b9a) (w 0x2ff40e785b4963f 0x48458f41cf82da 0x312462b8c510252 0x2c7e48685dc8b6b)) (q (w 0x2ff6217887f07d5 0x3022624c28b1219 0x31465228c09805a 0x16d435589691655) (w 0xf844904b2b98a2 0x16d415e4c518856 0x4d2595cb2b18a7 0x303e0ce828f181e))) (q (q (w 0x315e098816301f9 0x1f208ec11d053d 0x1fa419a86ff00de 0x30540038b3d15de) (w 0xf7c37a85450052 0x15140a7844d0a8e 0x88c11586fd1092 0x6740d584a9023a)) (q (w 0xb0462b82bd181e 0x1512014cb2b0b6a 0x1be111822b16de 0x1bc07e8465168d) (w 0xb046078c570052 0x16d40d58b2b057a 0x1f61ab83408053 0x208a08ec81f0bf9)))) (q (q (q (w 0xcd60d580291016 0x56c1208c430af1 0x2fea411c68106af 0xcd441181350532) (w 0xa4629880b033a 0x1f602b807c866b 0xb0419a881f0051 0x6ac08e83358b6a)) (q (w 0x1bf409a411d8052 0x1ff437d819d0b2e 0xd84216887f1696 0x164c43189310d4e) (w 0x47440f86ab066a 0xa601485b518a6 0x2a9208ec1d90bc5 0xaec09885e3027a))) (q (q (w 0x1b8208ec029023a 0x84c0044335827a 0x1b863418c088b6b 0x208e2a981831059) (w 0x17e432384c90c69 0x1864286803a8bf3 0x16fc30b861f0c3a 0x208c0e985488077)) (q (w 0xec31046478bc6 0x17cc33585ee8077 0xee01d8641006e 0x47401486e10c8e) (w 0x2c942f14647824e 0x32a411c43f0dc3 0x292c1208b4d0126 0x52c59284930e16)))))) (q (q (q (q (q (w 0x191c41185e30af2 0x191e08e8029024e 0x52c2bc86fd1245 0xee515803a9047) (w 0xec416c2050bc5 0x47432382b9024e 0x1b942f1411d8052 0x248e57f85f08c8f)) (q (w 0x2a9601486470239 0x2242149c2930e4d 0x59c03487c506c2 0x11cc135823f15e2) (w 0x1cb43a481bf0f36 0x28ac4118335027a 0x78409486e50522 0xb1c39a8b3e82cf))) (q (q (w 0xffc5c9423f88f2 0x12842fb855f0ab6 0xa1441187750e4e 0x178c0f08167154a) (w 0x476014811d0242 0x4742f18ae50581 0x1c0c15e41678052 0x11e6341857488e7)) (q (w 0x11cc15e81d90075 0xee08e80290bc6 0x1c0e30f88e70c39 0x1c0c01b866b0be5) (w 0x10bc3e680e68e07 0xf1c38185ee8e4f 0x8a43ac80c10e4e 0x74c0ef81d9053e)))) (q (q (q (w 0x7643208119057a 0xa40b385e308e6 0x17dc08e803b057a 0x178a01dc11d0582) (w 0x47401d81198d72 0x207c23c403b8052 0x59e01b85e6823b 0x202c0b386810239)) (q (w 0x13ec120411d8076 0x4742bc8b250296 0xa401d85e303b2 0x59c102811c82cf) (w 0x1afa08ec0290bc6 0x1e6c54341678536 0x11ce239814b057e 0x1b943ba82550525))) (q (q (w 0x1a043b7425583c2 0xa4c0af8a0a88f3 0x248c23c46bf8e92 0x78435f8a3d1632) (w 0x207c014880b0bc6 0x81201dc03b023a 0xa401d85e303c2 0xa6c35f4029823a)) (q (w 0x178c0f086e504aa 0x35a01dc81f1016 0x202c5e980d78d06 0x56c5a3411d924a) (w 0x23dc2234255902a 0x87c09b823d0136 0x178a223c223102a 0xa1414c86c90556))))) (q (q (q (q (w 0x22b42ec8121057a 0x71c25185250c32 0x1762155c5250c8a 0xb0425188ad0242) (w 0x149430c86450556 0x17cc08e868301ae 0xaae08e85e681af 0xd3a06bc0d70bed)) (q (w 0xaaa23ccafb0372 0x952251cbd31032 0x4bc14f41f783ee 0xaec22388490262) (w 0x2a2c2ec41f783ee 0xaac25184bd0c92 0x17741458b1e888f 0x207c15584470ca6))) (q (q (w 0x1d6c2ee42ab81ae 0x4c458d44478c3a 0xa6436382548947 0x48415e82c10536) (w 0x35c40f811d0556 0x192c25e8c1a84ab 0x47431080370caa 0x35e06b881f04aa)) (q (w 0x4762f88a5b0bd5 0x47412ac5230be9 0x249421f892f005a 0x15d208ec02901ae) (w 0x4742f9425584aa 0x178c2608254823b 0x139a12ac11d0e02 0xdc2b6861f0a1a)))) (q (q (q (w 0x1b545f4843e8557 0x29040ff80630556 0x1c2c5258241169a 0x2c94219843f0926) (w 0x297412a814b0af2 0x4762f980d7023a 0x9562f883ed0d15 0x202c155c59f0bc5)) (q (w 0x15b608e8493903e 0x81427d81d908f5 0x15e423dc14b0482 0x15b606b811d0ada) (w 0xd9c57787af0b39 0x1734145895e86cf 0x4842b6459d8bce 0xb041ab84a88bb3))) (q (q (w 0x176408e8c0b01ae 0x11ec08e43578ada 0x17dc06b83570af2 0x249461385e281af) (w 0x47606b81af17a6 0x7b41d58c2109bd 0x4842ce41af8262 0x210c4954357823a)) (q (w 0x179c2e685f50516 0xd5c08e80d70757 0xa645a3447b8052 0x1aac23d811d057a) (w 0x4762fb80d706ae 0x204214cc1c71469 0xd5e1718a5106c2 0x1f1223dc43f10c6))))))) (q (q (q (q (q (q (w 0x17ac17183610922 0x148c3b784cd08f6 0x15e401481290bea 0x17dc2f180d7023a) (w 0xeac60e8c0488f7 0x35c014811d08f6 0x47423d8c1d1472 0x15c2014c5f701ae)) (q (w 0x124c014411d8e7a 0xa21d5c1210053 0x35c1d586ab1472 0x173451785f08053) (w 0x131431843ab8bc6 0x28ac13684a688f7 0x35c01485790dca 0xaec1428a728923))) (q (q (w 0x2ce406b802903c2 0xa40f084910946 0xa40d5803b01ae 0xa40f0820501ae) (w 0x1a342f8402981ae 0x35e46188488077 0x12462f987a50bed 0x16ec2e6810f0b59)) (q (w 0x124e09e879a821f 0x6b2253c21706ed 0x68439d456d978e 0x18c0e08afb069e) (w 0x38a2b8c185062a 0x19b42f7459d8142 0x9fa2ecc5f3005a 0x17642fb461f8b6a)))) (q (q (q (w 0x19262a887ce8bb3 0x192e3118abd166d 0x27da329c0431319 0x130c2f7466d80b2) (w 0x774249468d8be2 0xb1419487ac8927 0x6fa363c8a90692 0x188a381c1dd027a)) (q (w 0x11ec3224735957a 0x1d663bb834888f7 0x11ec26184c90c65 0x25e04b8b2088f7) (w 0x17cc261ca490b59 0x243a3d2c5e70edf 0x159434e47cd8292 0x31c123469d8ad6))) (q (q (w 0x4c1c547cf8e0a 0xb941e187b10f9e 0x1ad438280c7080e 0x293c1c387b085cb) (w 0x13fc122438b800a 0x166c2f347b194a2 0x1f3e07c83488b37 0x208e20383cf0766)) (q (w 0x1f3a421c03d06a1 0x1f3e203837b076e 0x167a461ca550875 0x23de2f188e78242) (w 0xedc20388430f9d 0x1eba3e7c37b01f2 0x4aa349c3b30d26 0x1ad4031805b11ee))))) (q (q (q (q (w 0x8f40e282aa921f 0x11420283970a0e 0x10bc16d89ed121e 0x194c34983bb0852) (w 0x153c2a880c3080e 0xb9406280090f9e 0x1af409a46938d6a 0x82c23a46bd8d92)) (q (w 0x23dc39686bc88eb 0x243e28a88448d7b 0x1e6c0e0813d1001 0x17a433381c70b5e) (w 0x16ba35ec10d0d7a 0x17a433381c70f36 0x43c283823d0d66 0x1af42158401072e))) (q (q (w 0xd1423a890f0bee 0xd6407c87af0776 0x10ec3e7869306c6 0x16ec46785510a9e) (w 0x30c35a80090be6 0x1c141728407018a 0x142c43685f688eb 0x1414349c3c707ae)) (q (w 0x101c10b83811332 0x95612a85e28d7b 0x23dc21684030d65 0x16c12a47cf880e) (w 0xd3c405805100c6 0x241bd82cb0622 0xb942f785f30d7a 0x1c1420384750f3a)))) (q (q (q (w 0x101c34983be84ab 0x101c4c782550a02 0x17bc2f986bd0012 0x956172870508ea) (w 0xd6407c837b0b55 0x1a4c46182548d27 0x90a12ac70508ea 0x97434e44fd89fa)) (q (w 0x90c10587cf0bd2 0x17dc2dd834f00c6 0xf1c1eb83d90622 0x2427e83bf0b56) (w 0x9542a8854f094e 0x101c17285ef0d26 0x95635a870508ea 0x50e2f781430be9))) (q (q (w 0x262a23ac5650ab1 0xf1c4d744fd87aa 0x117c2fa856b0aca 0x4bc5a345ab8bde) (w 0x198c57d84b90266 0x155418a857106a6 0x10a41ac836305ca 0x233c20385f30b56)) (q (w 0x294a25cc2550d6a 0x154c2b884b9076e 0xdf400488c90be2 0x3e42f7870506ea) (w 0x101c2f985ab0852 0x143417286b5119e 0x7da1bec2550bea 0xfb433385e90242)))))) (q (q (q (q (q (w 0x15bc2aa85710bc6 0xd8c2f7845f0ad6 0x10ac08686b50852 0x16ec17280c50012) (w 0x16ac1be83bf0186 0x233c20382550be6 0x16342f841f78e0a 0xeec16681f7124a)) (q (w 0x15ac20385ab06fa 0x117c12a85f50e0a 0x16820fbc5ef0be6 0x143422f856b0aca) (w 0xe34428880686fb 0x2bec25084748973 0x3140048653062a 0x143420384b9077e))) (q (q (w 0xfe419185f106fa 0x17cc2fa82e503ee 0x233c38285ef0d6a 0xa2c2e6437d84aa) (w 0x3e420085e71322 0xc8c2f8855306fa 0x17d42f981f707f2 0x7de12a88cf0d6a)) (q (w 0x30ea1bec67d0bd1 0x13f442289590a36 0x17dc1eb82550d6a 0x3f223ac70503ee) (w 0x17c421a888d08ba 0xeec1668475124a 0x21144ac838f0a36 0x13f40fb85f707ae)))) (q (q (q (w 0x17bc35a85f30bea 0x9542b584070e0a 0x95617d837283ef 0xb6c3d683331125) (w 0x1d433144758d8e 0x1dd409a458d89ba 0x256a2d0c80b0416 0x90c2d08555035e)) (q (w 0x12ac25888cf0242 0x208c2038333085a 0xd841ea87ad0652 0x1c140fb87af07ae) (w 0x16c084812a835f 0x2414e80b11026 0xb9440582170416 0x29da2d0c407085a))) (q (q (w 0x7fc2d085f50a1a 0xd3c41181af0486 0xccc19483370be2 0x17dc3d684ab0962) (w 0xf641e783d50f5e 0x7dc1b0840707ae 0x10120d7c5ef0e0a 0x1ff423789ed14da)) (q (w 0x16861b084070f26 0x151c5b784f11289 0x1d4013874d0256 0x255c427834f09ba) (w 0x11bc4f685a10592 0x101c23a87fd08e2 0xb94467870506c2 0x7dc0d787930d4e))))) (q (q (q (q (w 0xe5c59e87188b43 0x126c25084ab080a 0x3140048653062a 0x17d44f684b9077e) (w 0x16842a7843d09fa 0x233c0d7879307f2 0xb942b284070e0a 0x6be35a81f706c2)) (q (w 0x23120fbc9b70011 0x12e621f80090fc2 0xd5e4f8807506ad 0x19c44958a510296) (w 0x1ebc4ca89a10972 0xf40fb83d707aa 0x101c2ca82e306a2 0x1ad438281af05ca))) (q (q (w 0xb941b086b485cb 0x1686086889e8973 0x17da2d5c547125d 0x10cc272850d0a8e) (w 0x220c48283750b56 0x12e42b585f50f5e 0xb9435a8359035e 0xdd446644b98e0a)) (q (w 0x199e1bd88828b57 0xd640d780f90f5e 0x1c1425c82e50d6a 0xb9609385e8835f) (w 0x137225cc1e10d7d 0x2e4445383291376 0x1792338c59514a2 0x14f42dd467d835e)))) (q (q (q (w 0x15943c983c707b2 0x19f435a87050ad6 0x14f62fa85f70a1a 0x14f44978b750285) (w 0x17dc35a8705080e 0x8cc53b4143887e 0x17bc22f8435088a 0x50c1b085f3125e)) (q (w 0x15bc2b285f1087e 0x19f435a87050ad6 0x50e2fa85f70a1a 0x1eba119c30f0f5d) (w 0x8cc2ca87ad0956 0x7da222c79307aa 0x165418a82330ce6 0x17bc56584288467))) (q (q (w 0x101c22285f30466 0x17dc28686b50e0a 0x1c120a1c1430bea 0x16ac44144458f5e) (w 0x17d4382856b125e 0x16ea29ec4450d6a 0x19f412b825105ca 0x10ac2d5c53b05cb)) (q (w 0x11142b58565080e 0xd6429e85ef08be 0x17cc2fb85f50a1a 0x50e35a814306c2) (w 0xf5c35a89050a8d 0x4e43df44458e0a 0x25fc4b285e30a7b 0x19f435a840708ba))))))))) (q (q (q (q (q (q (q (q (w 0x1c141eb854b0bde 0xeec16683450686 0x3e42228547071e 0x50c1eb88470f26) (w 0x50e35a8705080e 0x1be21a1c5cb0bd9 0x1dc403a85e903c2 0xca427c88f909ba)) (q (w 0x165417186711722 0x50c35a81af0ae6 0x16ec12b87af079e 0x1c1442385f707b2) (w 0x101c216810d0cfa 0x17c43aa85e2888b 0x179c25c80510cfa 0x1db42f444b98bde))) (q (q (w 0x2244258834f0972 0xf5435a84450f5a 0x17dc1ec85bb0f5e 0x10b40868705108e) (w 0x50c2a885e7080e 0x26e418387f6888b 0x17ba25cc59505c6 0x17cc25c86718ea2)) (q (w 0xf1c2f886b5088a 0x17dc1ec85bb04ae 0x233c33e8705108e 0x229c18881f6888b) (w 0x111421443118b2a 0x7fc2474445880e 0x15cc2b282370a76 0xb94215448f8ad6)))) (q (q (q (w 0x243c2fb845f091e 0x2d444185ef0876 0x1a4c2f987af06f6 0x11141b0835901f2) (w 0x1c1433e86b5080e 0x95c33844458286 0xc540fb448f8b2a 0x111225cc6730b2a)) (q (w 0x229a0a1c14314aa 0x11d4222c595064e 0x1c140a1840706c2 0xc8c2f944758d6a) (w 0x17dc1fc85f108ea 0x1eb2191c1430bea 0x19c619383330b2a 0x19c43d784b90f69))) (q (q (w 0x1c141fc856506c2 0x1ad42fb81430a1a 0x2b2c2d5842e8ce3 0x14342b58565080e) (w 0x8cc2f985ef08be 0x13f419186710bee 0x8ce2fa87050d6a 0x16ec2f480ff0e4d)) (q (w 0x19f4203825704a2 0x17bc22f853b01ff 0x1a6c1c683991106 0x1094210836301f2) (w 0x19c42f9823306b2 0x101c27e850d0646 0x1c140a1856b0aca 0x8ce2fa85f70d6a))))) (q (q (q (q (w 0xc8e2b585650a75 0xf644ca848f0b75 0x17dc33e86b5078e 0x50c23a85f30e0a) (w 0x178c47b837c891f 0x141a1bec2e5021a 0x241c08add1482 0x6bc2a8837d05be)) (q (w 0xb94191850b0876 0x8cc18885ef08be 0x11d42f987050d6a 0x123c33985790bee) (w 0x10bc20387050d6a 0x101c4d38407091e 0x8da172c6b50e0a 0x10ec28381ff01fe))) (q (q (w 0xe641cb80b51106 0x3e4349869b06f6 0x1094210836306ba 0x15cc20382e506b2) (w 0x19f435a81430ad6 0x3fe38282330bee 0x3fe07f8a550465 0x9c09580bf0b39)) (q (w 0x137409a81e303c2 0x1c5c16f87f30012 0x27b40a1842f035e 0xf5c35a8673080e) (w 0x14f42f1870501fe 0x19f419387c5059a 0x289422e84710bde 0x19cc18881430ffa)))) (q (q (q (w 0x1c1435a80ff07ae 0x29b40a140bf835e 0x8ce38280ff07ae 0x2fc2f9896b0a8d) (w 0xfe42b282330596 0x50c38280ff07ae 0x194c0c440bf8be2 0xc9c19987c70936)) (q (w 0xe5c28f82cb0266 0xd3c2c6849a8313 0x1b62119c3270666 0xb2c1c683bb059a) (w 0x19f42b785e30466 0x10f42f78673085e 0x101c35a80bf0972 0x3fc1eb854b08ba))) (q (q (w 0x1372119c1430e0a 0x8de193833308f2 0x8dc16fca6d0595 0x101c25c81430466) (w 0x3fc1eb86b5017e 0x101c05f881f0e0a 0xe5c40f89588467 0x2fc25c82330a8e)) (q (w 0x1c141eb86b50286 0x2b5a05fc40701fe 0x19cc06442338236 0x262c067879d0466) (w 0x6bc203842f017e 0x3fc1eb86b50286 0x29b407c40bf8e0a 0x1ad407f83d7017e)))))) (q (q (q (q (q (w 0x2efa05fc1430e0a 0x1442d940cf80ae 0x50e4a9854681ff 0x280a0d7c4651285) (w 0x1194229823382b6 0xe5c42242378cde 0xc4618d835285cb 0x1b72191c2f30775)) (q (w 0x14a4306437d8176 0x117e05f8574880f 0xeea23ac5c10c09 0xbf4179854309de) (w 0xc9c18b448f8aee 0x2ed425f864c862f 0x13be58c84dc8973 0x13f630187810c31))) (q (q (w 0xf0e00a80110785 0x17c42e68a750be5 0x14f62bf87288a77 0x17c42b2c73d0815) (w 0xfe42a785eb0ad7 0x15ec2be86548adf 0x15442b785e68ae7 0x17a414487288adf)) (q (w 0x27ac23785758dd6 0x43421281210ffa 0x10ba2c6c56f0a9e 0x10042bb858d06d6) (w 0x29242f4458d8ade 0x47c2cec5f30b5a 0x15bc2d5c10d0242 0x2f142f545b38b1a)))) (q (q (q (w 0x13e422886890b83 0xbcc24783bb0ae6 0x1abc2a7857705fa 0x16cc21789eb0aa2) (w 0x179c2c6856f0aee 0x1cbc2e044f98aa2 0x27ac23784670dd6 0xdc21281210ffa)) (q (w 0x1636200836b085e 0x15dc2a7856f0b56 0x16ce08a85ba8b57 0xa4061859d0bd2) (w 0x15f434b848f0b5a 0x15dc2f989eb15de 0x16ac21780bf0802 0x153c2b7858d09f2))) (q (q (w 0x123e2a885e70aee 0xfc227cc0bf112d 0x13e42f843f1817e 0x97401b86a28adf) (w 0xf642bf86390b86 0x18a22c6c62307ae 0x27ac0e38565113e 0xfe421083d51696)) (q (w 0x16362a7848f0b1a 0x14ee1ea89eb0a75 0x16362c6848f0a9e 0x27ac2e181110ba9) (w 0x167631183d907aa 0xfe41ea89eb0ad5 0x123c2a7858d0b3a 0x163605f87888ad7))))) (q (q (q (q (w 0x2d2c4f581e10755 0x123c2a7842107aa 0x123c2a7853b0ad6 0x101e20386508757) (w 0xeae2a883ab0bcd 0x1b6a247c0bf1031 0x145c42e43ab8756 0x15ae49b84dc8a77)) (q (w 0x167631184c50c51 0x17022d5c32d1131 0x258c09a4037806e 0x24c1e045d583ce) (w 0x12e431943c1800a 0xdb421744b9976a 0x19c61fc87d48c9b 0x2da233ecadb0be5))) (q (q (w 0x1f0416046898242 0xfce05f83f28d27 0xdb434bc125085d 0xdbe0f1836e8d37) (w 0x193234ec28712e9 0x19742f7464d8252 0x16ec08885cc8cbb 0x1e542f941118bd2)) (q (w 0x2a042ff81b08d47 0x1ad615389e88d5f 0x1af62a58471179d 0x30ba35fc20f152d) (w 0x24744e046c7825e 0xa0435f827e8db3 0x1b760a689f48d7f 0x9344b6803f11a5)))) (q (q (q (w 0x1c162c382428dd7 0x1b6648e88d30db1 0x116a38bc1411771 0x17ca174c2e9029a) (w 0x4d238cc5f11146 0xa14547472797a2 0x20f2159c2b3038e 0x16b2394c38d0722)) (q (w 0xada089c5cd0226 0xfc12642b38566 0xdc408942b792da 0x28123a6c10d085e) (w 0x1ca61d5883d0e52 0x195e294852f0cad 0x195c30885230c25 0x18e426286508c23))) (q (q (w 0x195e3a182488c27 0xfd21d1c0bf0745 0x2fc1d343f5817e 0xea605f83a8874f) (w 0xcfa1d2c0bf0749 0x2fc19e433f817e 0x1d4605f8872867b 0x223a3aac0bf0fd5)) (q (w 0x2fc132476d817e 0x1e2605f88d084cb 0x20c23dac0bf1669 0x2fc47847bf817e) (w 0x1d7e05f875e8f83 0x2ba3e3c0bf11c9 0x2fc44440af817e 0x1f5605f87f48f9f))))))) (q (q (q (q (q (q (w 0x19aa3f5c0bf102d 0x2fc23f466b817e 0xa605f802888ff 0x121a05fc0bf0bb1) (w 0x2b42243c53f08ca 0x58c3cd45378a6e 0x2400881c48bb3 0x2e2a3fac213047a)) (q (w 0x2a7436b47f78022 0x210419488d48daf 0x178a400c36109ba 0x27545ec48078382) (w 0x205e098881388e2 0x10ea40cc3e70a95 0x189a411c4ab0a7e 0x158c2b087350886))) (q (q (w 0x15fc2f444438afe 0x10cc1eb84428e6b 0xce401a8afa8887 0x1b400e80090626) (w 0x82c108815300d6 0x7840f3802b026a 0x2184175844303e2 0x136421d845d08e2)) (q (w 0x1ecc41184dd110a 0xf5c282850106d6 0xe9200ec3e707c6 0xd0c2f2402b8ac2) (w 0x1b401585ec80db 0xf9c1eb83c716de 0xbae2bf862482a7 0x54c175857f0c95)))) (q (q (q (w 0x283443084ab09ba 0xf5c1e385610876 0x14fc3d9836b07c6 0x7600e837509fe) (w 0x18120a9c06d0749 0x15fc31343138afe 0xf5c00e88b08687 0x109c0d284dc803b)) (q (w 0x110e0f382c10576 0x141a280c20b0269 0x110c28086058e0a 0x54a221c54508e2) (w 0xf9c1e381538ac2 0x17b42a7843b0886 0x178a313c3d7003a 0x23b4216464b83c2))) (q (q (w 0x1dfc37247058aee 0xaa23bfc1e1153e 0x179c2f785e50272 0x109c036877f0bc6) (w 0x7fc2a284710e0a 0x110c31383750a0e 0xf9c1eb85610876 0x14fc00e85510a9e)) (q (w 0xd4400d8ab6803b 0x85c0048b4d0553 0x82c30246278c0a 0x7600e87348e0b) (w 0x15fc09a81ed0bd1 0x1ecc56184d90962 0x742a0851706d6 0x1dfe1b58430803b))))) (q (q (q (q (w 0xb2c25585d509b9 0x153c3bf85191292 0x79c4a045d597b2 0x208e4c988b08eff) (w 0x10ec29dc53b0269 0x211c2bb877f1046 0x17545ec836b1626 0x1ee418945d5803a)) (q (w 0x25040eb85e301ae 0x1584219813509ea 0xc4e1a185170ac6 0xc7402082810075) (w 0x29ec2f183391502 0x6540ce81d7033e 0x7a42588941038e 0x11c423283131046))) (q (q (w 0x1e4c2b1854b08ba 0xdac42389490596 0x188a01dc01d0baa 0x10cc43a42818afe) (w 0x150c458834308ba 0x158c2b0803b10ba 0xa041b5884705d6 0x15dc00e87930baa)) (q (w 0x7600e836b0852 0xf7c01dc5150a8d 0xbdc206401d803a 0xa062f685f10bd6) (w 0x29a200ec01d0be9 0x88611088410006 0x17d44b18bd90269 0x16ac49982c085d7)))) (q (q (q (w 0x151c28a82eb03ce 0xbae2fa801d0e6a 0x15e2189c5650bcd 0xd0e00e82eb082a) (w 0x88c283837502a5 0x17b415e83c70d66 0x10ec2a0844313d6 0x153c2a888bf0ffa)) (q (w 0xf5c2fa87350686 0x10841f3842307c6 0x2d1a00ec01d05d6 0x54e5e788490446) (w 0xe9a175c01302ad 0x89c5a3434385aa 0x10364a385471092 0x137c19787b30a95))) (q (q (w 0x110e2328421961e 0xafc26e85550a31 0x12c60cb819b02ea 0x7042588bb30e49) (w 0x280c22181570026 0x12c45d9818e8a33 0x280c28c879b037e 0x118e2318a128963)) (q (w 0x14661b284d110f5 0x118c2b2c41d0a8d 0xb04090829f0456 0x138425881830dca) (w 0x205c0ab4463803a 0x118c0df81c10026 0x118e00e84e10886 0x17560df8aa70381)))))) (q (q (q (q (q (w 0x118c256817909b6 0x7427084430962 0xc2c204863c8887 0x118e5de84288813) (w 0x185a1f9cb7707e5 0x1e22258c5d704ce 0x17342f3837907fe 0x17b42ebc01d0242)) (q (w 0x26b43728a328c2f 0x50c00280070e52 0xe3c1c3836b1626 0x4a42a5854708ca) (w 0x50e1eb8949081e 0x103c58985ab0809 0x179c39e83f28e4b 0x103c1eb83bf06ea))) (q (q (w 0x151a1f9c1210c2e 0x2541c3c387071e 0xfcc00e84e10b0e 0x25244a382ee8b0f) (w 0x17b420788330776 0xf5c2f642ef8bae 0x161c2eb82ef0c2f 0x784536872485df)) (q (w 0x6242a347258f26 0x19c1a789570636 0x1c9420680c9000e 0x4a40938833102e) (w 0x2b5c208858707e6 0x1e4c4a3843d0242 0x7427082ef06c2 0x175c30b85d70bda)))) (q (q (q (w 0xbbe1eb89468313 0x118c1df87c315c5 0x103c09381430b22 0x4841b0872507ae) (w 0x74270818907ae 0x17c41ff84f88287 0x15e42a985cd0bd6 0xbbc0a1886f06ea)) (q (w 0x252420781890242 0x2ecc35e414387ae 0xf5c40b8143128e 0x50e0c4801d09c2) (w 0x4d414786e50f85 0x90c1208ae70196 0xfce2c8830512b6 0x17bc17b871d1389))) (q (q (w 0x13842b1840d8bda 0x9f40b48c0088c7 0x178c54084630aa6 0x10441a844638ace) (w 0xbc422e84d708c6 0x71c0a189490a96 0x19c0c4801d0576 0x17ba231c129000e)) (q (w 0x161e2f585ed109a 0x109c20e8a7106a2 0x740a18463078e 0x118e094800700ce) (w 0x19bc2a58a0d087d 0xfcc23185d788ca 0x205c09381890286 0x161a231c01d09c2))))) (q (q (q (q (w 0x29c41e3801d0df2 0x175c0948427083a 0x6240a183f3102e 0x185e00e84e1024e) (w 0x15e437c85530819 0x2272206c4e10ac6 0x135c2068577095e 0x152c2a382f108ba)) (q (w 0x118c2eb86171292 0x49c1f981290242 0x138440b85910286 0x10360c482bb003a) (w 0x10340018ad50f3d 0x10360c485910242 0x89c2a383c707ed 0xfcc036840d026a))) (q (q (w 0x6242c88143024e 0x28ac00e84e1102e 0x62400e84e1102e 0x10340f08442881b) (w 0x13840c4814307e6 0x17ca0a1c127003a 0x110e0a1840d8afa 0x7da231c18316e5)) (q (w 0x4d21e1c4130786 0x8cc57644af8456 0x20b2119c4650aa6 0x175e15a86b5038e) (w 0xbb230bc6690a8d 0x1c5c1f18a4b0032 0x2a4c151466f90a6 0x1c2c3fb87f5007a)))) (q (q (q (w 0x90440a81950342 0x6560a58a4b040a 0x249435ec43f08b5 0xd4238bc14f05ce) (w 0x2d2c217472580b6 0x1c8e06287228f3f 0x1ee620980c713c1 0x152c2a3846f1301)) (q (w 0x4d40e987088feb 0xf0420983be902f 0xf061d9854a877f 0x32a411c6690a7d) (w 0x1fe2418c003000e 0x2c3a419c8850342 0x104c6124841895a 0x21b632c80e6908b))) (q (q (w 0xa2439cb4b0859 0x12fc22f48758a96 0x1f5615387d49113 0x1f52446c28d0d69) (w 0x52433b47d58982 0x22461bc83a8911f 0x2ba44bca1506a5 0x6f444b40af87fe)) (q (w 0x227648685d29133 0x2792453c2cd0751 0x52c22d48c38aa6 0x23261b08832918b) (w 0x136c26e843d0a31 0x14662088577161e 0x2160ce81a30109 0x21720d1c41b0a95)))))))) (q (q (q (q (q (q (q (w 0x38242ec465141a 0xc9c18c40b38166 0x23460d985e2919f 0x1532469cb270269) (w 0x16f423a454d88e2 0xde41e3802a88eb 0x13f631584fc8057 0xfd22dec73508bd)) (q (w 0xc42075c0eb060e 0xc464c2801b0006 0xfd624b832510f5 0x117a24bc1d71521) (w 0x60c159462b8a62 0x216417984508567 0x181e303862290f7 0xfd246ac0f1143d))) (q (q (w 0x10e42fc48e58e76 0x1b240e148ed8972 0x23de0908c3691e3 0x2ad247cc531091d) (w 0xb422f49058aee 0x248e04b8a1e921b 0xcfa497c02d0b79 0x2db431044098812)) (q (w 0x8ac11185049267 0x1e6c03449438aee 0x286a396c72d027a 0x49c3e9479b8242) (w 0x2a0c1078694928b 0x91c4b0854a8d2b 0x255e2a8896c92a7 0x7e02e801f0105)))) (q (q (q (w 0x257e20a8bd70ff5 0x31424b0c40317ad 0x8ba4bac88113d6 0x14d4306497f8a2e) (w 0x74c547460d8c7a 0xbb231ec1750522 0x13043e74015802a 0x140c491827e9303)) (q (w 0x6fa281c551041e 0x1f3a175c1c105d6 0xf9434d4923897a 0x262e0a68b088d37) (w 0x1152159c5530565 0x26360e184df068a 0x70c22a82f30029 0xbce234814117be))) (q (q (w 0x2cba4bac11b12e9 0x9443f7498f87fe 0x269e263845e9327 0x30124d7c4cb08bd) (w 0x226c13e49b78d56 0x93c11a489b84fe 0x70c3f680149383 0x5609a8a070de2)) (q (w 0x102a378c57b0bed 0xa242af440b87fe 0xd4417a8994938b 0x1f4c39a42f5869e) (w 0x211c1eb87288fa7 0xf8c1da49d5881e 0x27962bb811693c3 0x117a4f4c5730051))))) (q (q (q (q (w 0x10ec3f149f18d06 0x60c49a814b0a26 0xf1c42549f58302 0x212e16a84350686) (w 0x1844fbc2f513b1 0xd8c216841106c6 0x3342fa4a058822 0x17a415285f6942b)) (q (w 0x1c1c22f4a1b8bca 0x28be0168735144b 0x2d62519c64108bd 0x27641b1841107ca) (w 0x17b41e38a149473 0x268416683d9122a 0xf641b18a3910be 0x2c544ec87fb0666))) (q (q (w 0x23643274a158822 0x176e31486510bb6 0x19042ed84c7125d 0x202c3008b328bb7) (w 0xf9c20885270c5a 0x178c1ec892f0bda 0x71c50a85db174a 0x27641f383d913b6)) (q (w 0xd3c50285e300a2 0x176e51c83630822 0x180609a828f1075 0x1fec1ec885f09fa) (w 0x10442b980290bc6 0x28404e44fd87ce 0x1554004813509f6 0x1ba4576893d01ee)))) (q (q (q (w 0x17d204ec1e503d6 0xdd405a809d122a 0x17b406683a3074e 0x10441b18349059a) (w 0x17c02d89bb09fa 0xa4367834f00a2 0x1fec2b989df0666 0x27641e383d907ce)) (q (w 0x23a40f581e503e2 0x281451c89db0bb6 0x16e1b18411038e 0x115204ec52f091d) (w 0x303c16040a185c2 0x77451441eb857a 0x115629585f485c3 0x1e9a27dc0911311))) (q (q (w 0xc0e06e80e10606 0x1ce071807301c1 0x38e1eb89390195 0x4409386db0195) (w 0x1a4c0b182bb04da 0x32a27ec54b0426 0x2d4c4a688831076 0xa442c88a8900d6)) (q (w 0x13f409a897116a2 0x81c10982150a8e 0x274c071406b8022 0x44035820709fb) (w 0x3f2035c2150426 0x8f410382150bb2 0xb1c1808be48bb3 0x81c10a80fd08ee)))))) (q (q (q (q (q (w 0x1c0c57b81be8bb7 0x16245c2464f840e 0x6541eb85471776 0x85409a85db0dae) (w 0x8f40c0864f040e 0x16602c80630bb2 0x7120cac3b116fd 0x27c21d8c57904ea)) (q (w 0x1cd401681dd0c76 0x1fdc21f8bf1187e 0x85433b8b4f11e2 0x31c5a6823d040e) (w 0x197c22f45898b6a 0x17bc42585f08bb3 0x197e31d85f50bda 0x2392357c02d0d5d))) (q (q (w 0xb2402746cf8aee 0x1fc2b2811f170a 0x5a435786cf0106 0x11c45e0843d01de) (w 0x1044097816308da 0x178c103821501fa 0x2e2462a892e809f 0x5f4077843d090e)) (q (w 0x2d34006804f026a 0x104410385890bc6 0x3610a85b5018e 0xc64236843d124d) (w 0x2e143e882c9026a 0x7ac090856501ea 0x304109800d07e6 0x16d407e8411018e)))) (q (q (q (w 0x18ba006c207042a 0x18dc319863109d6 0x11ec32f804f8c76 0x1044006843f08b6) (w 0x8f405a821503fe 0x362da8019018e 0x117a03fcc5508bd 0x1af432240f59762)) (q (w 0xc6626584c7124a 0x116c32f8897009d 0x7fc18c8925087e 0x31c5a6823d016a) (w 0x16d410a800d0032 0x13c1d885e2809f 0x342da8b4d047a 0xffc33e8b28801b))) (q (q (w 0x2e1a027c5f30b9a 0xc664f588b7023e 0x178a1f9c2d51121 0x16443278735135e) (w 0x17bc09a845502f6 0x81c07e848708e2 0x854016800d047a 0x13ae0c0864e82f7)) (q (w 0x17a20cac1950af1 0x109c1a842a7854e 0x18ce5d883a68b13 0x340c0823d0389) (w 0x178c02cc00d00b2 0x19160c387988c6f 0xee615183b908b5 0x211a027c50b009d))))) (q (q (q (q (w 0x2a2412ac0cb04aa 0x2eec0bd86f50576 0x13f42a38b850592 0x84c103800d0006) (w 0x154c322465f842a 0xa343b384a10cfa 0x5ec2f985e90b9a 0x81c006800309fa)) (q (w 0x191632f82150426 0xe6c3f880f31751 0x151c5c28bbb0c8a 0x81c109821509fa) (w 0x19160bd800d0006 0xc4e781950a8d 0xe1e4da8386832b 0xee421984e70be9))) (q (q (w 0x39c5d881650bb6 0x10ac20780cb0bda 0x65411e81ff021a 0x3f40bd864504da) (w 0x151c5c2839b0a16 0x81c006800309fa 0x17a21dcc2150426 0xee439a85f30d6a)) (q (w 0x19140bd8637050a 0x7ac09482548773 0x2e1416483b90dea 0xc10384fd0a8e) (w 0x5ec322826d032a 0x65610a8213001a 0x1ba2071c0e30a8d 0x10fa12ac19504da)))) (q (q (q (w 0x169452887a1062a 0x95415d81630bb6 0x5ec001821501fa 0x8f4006806b032a) (w 0x17d2006c213040e 0x294462a406b96f6 0x8f422f84550bde 0x10fc006802d0e6a)) (q (w 0x65449285fd042a 0xcec5ee817b00b2 0x1dec4f1400d832a 0x55202cc577030e) (w 0x81c10a8247090e 0x81c4098003001a 0x142c035417b842a 0x1ecc20785470c76))) (q (q (w 0x1a845cd84dd06ca 0x14dc0a58aa903ae 0x7fc0bd818109d6 0x15dc0068213042a) (w 0x1b5c0a5886680d7 0x3410382150a6e 0x656006824682f7 0x84e0ca895d04d1)) (q (w 0x189212ac00d042a 0x223431f426d881e 0x9b42078bb10bbe 0x12e422f87351762) (w 0x9b601685e30e6a 0x44449c83e70165 0x3f4006826d021a 0x178a059c207042a))))))) (q (q (q (q (q (w 0x71c544802d17ee 0x16425c80b312e2 0x55407e84410896 0xc1038215026e) (w 0x9545e8812f0822 0x34123806b02f6 0x4d4409821280b3 0x1ae0068207042a)) (q (w 0xeaa059c18315f9 0x2d7a0bdc5771412 0x149433542138aee 0x9b62fc845e84ab) (w 0x2e3a0dac43d0369 0xfc3f343b9823e 0x17444ab824d042a 0x1ad444f8285049b))) (q (q (w 0x932243c5dd039a 0x1082126c2850512 0x119412682b5038e 0x20143a4424d890e) (w 0x17cc232853f128e 0xe7c35d802f0bae 0xa3415a81c71762 0x14c42f785270bee)) (q (w 0x108601687350bd2 0xadc0788ab90011 0x154415bc29712da 0x216c37944879762) (w 0x9342f144eb8d82 0x1cd42438b9909d6 0x15442f48421005a 0x9365d882150266)))) (q (q (q (w 0x1edc4b6843b11a9 0x15441cf8c45052e 0x17821cfcbb1042a 0x149c1cf824d056e) (w 0x9365d885510842 0x179215bca3f1065 0x1782126c535049a 0xa5411585dd0a7e)) (q (w 0x51415a8135039a 0x2ae45bc41cd850a 0x7342f7439f9762 0x24d412189f50bc6) (w 0x8541cf89570c92 0xb439a824d174e 0x108429385311762 0x13d42a341cd8bd2))) (q (q (w 0x7360e685e6849b 0x82c28b860512c5 0x121e2a08604873f 0xa8c0018a5f1581) (w 0x77c16044eb8296 0x17ba29bc12909fb 0x28ac15d45a58a62 0x3640b985888bbb)) (q (w 0x25644bd878c82e7 0x52c0dd817310ea 0x256a2efc029002e 0x91c1218b51027a) (w 0x18bc29887ce8bc3 0x1ba431a8631148e 0x9a440f84f10d06 0x2cec5258149068e))))) (q (q (w 0xa401682470486 0x4d409e8a0a89e3 0x8f43a185ec8c0b 0x6fc031845f0b4a) (w 0xe7c30281970f16 0x81440f86830876 0x30ea312c0290576 0x18946088aa10456)) (w 0x189601482050576 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(6,1121499123834839191),(10,328071086316460095474590004743319542161580),(14,136905371951218),(15,62870636662092568835793031),(20,1117014766332076160),(21,977352045357621270),(22,63),(23,16309379303),(27,1053955571093258299),(29,136905506881749),(34,8154384220769223819403),(39,134706282447004),(44,9187482954240879911051),(45,932342440383422609),(53,1121499123834839212),(54,117659959230487),(55,75264524470952838343073969),(57,7969682573058819367055),(61,435806883542358030672054009992),(62,4169428079254035619857),(63,1089988766158667838),(64,8855504637145870639246),(66,7674696810111240904840),(67,282268465021333457680875208744),(75,1126033512673271955),(78,576523981604479031),(80,8560329705973458714759),(85,7969952794534623781000),(87,75566829645245252704116762),(89,1062978719843836079),(95,136355549855872),(102,63227824889926),(103,4169446089253156413457),(107,1035928531555983534),(109,73752481730196617297141913),(113,1121530457768476806),(117,111606604718109),(119,8670987650768647307402),(122,1089941485950525502),(123,12483526811),(124,14228791503),(126,136905439903924),(127,644073574545883183),(129,4462605538907061055616509398958228),(135,85772108693537),(136,105563586494497),(137,85771571175457),(139,122056328028305),(140,132504104468526),(142,85765933981738),(145,132504104411281),(150,222104838832168),(161,1121528811319730305),(163,113813010899089),(169,599235825281127407009559593128),(176,12953452697),(179,869290946961080477),(181,32340684347767820887670790),(183,8596759265629327753272),(184,1040437628204556334),(185,549710969306100144766626939014),(189,133605629862103),(196,9187564022332908642433),(202,1121499123834839206),(209,136904768741585),(211,98967926202513),(215,75264524642109967430238414),(218,619043168362698497674293133484),(230,864756555235934240),(231,594281947880267333963476230187),(237,1040455772629491847),(244,1121528812594897041),(245,1121502422638190752),(247,132503232192657),(251,8523368657784717525126),(252,1080969475564880016),(253,33248374904215516744073233),(258,127005875372207),(265,9003105606939493245142),(270,56826413423925238221193362),(272,5091464235976380812002496802840776),(281,9261387053816064991401),(283,75264524655623515695136942),(287,614091105863399086078291148956),(294,1121529913113510067),(298,576527280341049406),(303,1103480874954039442),(305,9224453029973129003178),(306,576523981604839483),(307,3959832605),(308,9187568551774012203175),(310,8855473096553168551998),(315,16309420143),(320,1053968771004874832),(329,74962293200719305290121384),(332,6530899563708252807182),(337,8523413693231168536710),(338,544971292731113504),(339,12885418031),(340,8191291231261269540999),(341,128655344124060),(344,6530723898583773839416),(345,581888342203132635405441499168),(347,1121529914053157037),(353,222656742391880),(360,71032878404550149320851595),(361,1089999768255258822),(363,26297235985448724523532298),(367,1121517817747308744),(368,1085494515534741673),(370,136904030478549),(372,1040455773166362759),(373,8486322025807343861928),(375,136905372786903),(377,596756922740528242234702028969),(378,8191349783555661750414),(379,126457662332999),(380,106114617516192),(381,16711819465),(385,8154379702874804502676),(386,1121529364297031849),(388,3099408829990284967942),(392,41377110008946353102540412852773380238),(393,837755299779280975),(395,128657693196491),(396,1121518366428995729),(400,544998782669357081),(401,8191327264458147504329),(410,8670811988390934077609),(414,495439944778072134),(415,495439944778072078),(416,463918595744325646),(417,4353895520541424082966),(419,134704335896755),(421,8191291231262544814215),(427,328071086316457622012584443162955135328399),(431,1121528814205788361),(435,8191322757556629323921),(436,1058458625931436205),(437,16174973137),(439,1085494517279613073),(443,118209782366355),(446,4243142982560129671193),(451,136905439731858),(453,1089989321216409735),(458,788210208870621322),(463,1121529913046130869),(465,531473140380483654),(466,531473140380483606),(467,531473140380385302),(468,531472590289027094),(469,133605495595214),(470,3837386685927263756335),(472,8191196640275395297422),(474,136904701575369),(476,1121518367234302097),(478,127005875388591),(479,569517707998579934009062768787),(480,1121523864994111639),(481,8523368657784717566090),(488,136903762043084),(489,999917329071677587),(494,136905573982361),(500,136904701452441),(502,131951059410991),(504,6174687306),(505,4353949571983289737238),(506,9224435015574619824334),(507,117655462412310),(515,1117021362663121002),(516,70730646913560511880224782),(517,58829173923866),(518,1966209),(528,864756555235721245),(539,106994288989976863223627858),(545,136902150987905),(546,8634116679520457720015),(547,8855274910681773539440),(551,114363102478478),(554,16241320039),(555,16309346410),(559,70376663924798),(560,9224453029973129044138),(561,75566534713545849337929884),(569,70730683712514855479402656),(570,1116998272919207993),(572,4787230567801684267853193982386351),(573,128658297176175),(575,38689980181750314919755858),(576,15503081578),(578,495455339819950122),(579,75264598438093461522931890),(583,70376663924795),(584,74962256289160680375746616),(585,1085468127255666827),(587,9224457507731615899821),(588,9187568547375361794209),(593,1089973376687399081),(594,103911969939548),(595,133605092679827),(596,8855306445777454497936),(599,134702859387048),(600,963872585308356658),(601,534850550014494001255939178630),(604,131957100494959),(609,648580473110880288),(615,544998783004975133),(629,571996610354788220889556443309),(631,72846414644858892733243558),(632,4868328008591377420045622296182862),(636,58830046773327),(637,1126003273486229651),(638,106114617442449),(640,1094475326778867880),(641,8966135555948537143477),(648,1080981022584717456),(649,116009685147786),(652,75264561580639609889218736),(667,12953444497),(668,9224218816400804126867),(669,75264598474125007253766312),(670,1116992767508578336),(671,136905574195431),(676,1058449279075877039),(678,1121530463808848041),(683,62129588109341),(690,136905574047905),(693,8892393607393635164192),(694,58032608801092905770237990),(695,128649035137103),(696,72544220182542367950495883),(697,16644964481),(698,1116998272918446112),(705,9150679563924799938729),(707,1035945575864754264),(708,8191331763658922664078),(709,222652312666118),(710,64878770241595),(711,102816619585650),(712,132504104689837),(713,128658296397871),(714,1040449725382910154),(715,136355079839911),(716,4243233079294843084879),(717,102258943918128),(718,1053955575388168256),(719,128655343976495),(720,88515048595504),(721,1080994216724144288),(722,15436013655),(724,131948576473117),(725,132505983885488),(727,864786795631353905),(729,83567246057489),(730,842273747645841542),(731,1080959577744744497),(734,105561036013630),(736,1053955571093258302),(741,83568722632727),(746,8597218666330316988586),(747,571983611228968481653965422624),(748,8855473078960982507582),(749,75264487744096777625034920),(750,106115422879912),(751,1483635293160075014984662175257473288723667228551155957888),(752,869297544702058646),(764,131956832059503),(765,1121524411997741135),(766,131957100232815),(767,1080969473349263407),(768,869297543963803801),(770,70729023460508926341406892),(771,9150512907648506642489),(772,126458199982199),(774,1053959972763656298),(776,136355683680375),(777,1117021364273741935),(779,1121515066753458342),(783,75564800543959784178663558),(786,326707962519920645373175551464598479568958),(787,4949509650462600418247487941697674),(789,576521232355876926),(793,1089919494174326806),(797,133056343752823),(798,1126006022265495725),(800,136355683942519),(801,100615582834826),(803,132504104697902),(804,1094477526070542490),(805,132504104607790),(806,999917878022512785),(807,72844680538322124993282214),(809,999913480378474635),(811,7932924208295196278922),(812,14832836817),(813,8634076139426289926282),(814,1035894442332799046),(816,3800470679781707800623),(817,783720353071489158),(818,1094503917638443206),(819,8966158070098450620623),(820,134702456807590),(821,576525631073607742),(822,1085463728873414795),(823,75264155630656302175609001),(824,134705006510140),(825,972895730972352647),(826,8191331766408306016398),(827,1058448728514674830),(828,100617059221639),(829,100617059246215),(830,16108044397),(831,129204092354606),(832,136354878636151),(833,131957100691567),(834,136353804632183),(835,126456051998839),(836,1121518366966161565),(837,837728357784608782),(838,15705358447),(839,1094477525801844870),(840,999912930018467982),(841,1121515067424448672),(842,581900431904289392926215250055),(843,999917878491947153),(844,36574359983911165934223398),(845,122059280818321),(846,4722659249284775673885),(847,40213812376410794262656290877009477778),(849,1080922740615553053),(850,1044962122311065775),(851,132505648357536),(852,4722659249834732945440),(853,132504104542368),(854,1085489570484134048),(856,102814874558598),(857,869296994744795292),(859,1117005969500332110),(860,132504104591520),(861,14362787959),(863,75566829690313692289499290),(865,4169243410226689130510),(866,1121529912374952103),(867,1085496168560328873),(868,106114953126063),(869,1117010367815278650),(870,16644751479),(871,72544220164528519331299500),(872,16643973175),(873,16644489335),(874,16107815023),(876,75566829690313692289409158),(877,2048215),(878,1040428282691068039),(879,842269349062525062),(880,74962256293718160435380270),(881,1062978718233223343),(882,132504104698031),(883,75263823598275122662138006),(884,2048207),(885,75566829690313692826280070),(886,517964540521439261),(887,138001259356243),(888,2031745),(890,16711688345),(891,1085473624679514269),(892,67103057766500568564629638),(893,7822356349788219818144),(894,103916131229862),(895,113813212414112),(896,12483674175),(898,9003105606939090280629),(899,16108044399),(900,1058442681200779430),(901,1040432130981970062),(902,999917878492373195),(903,15436726383),(904,15705161839),(905,1053928081825734717),(906,8633913996085943459883),(907,73148535482360048163152007),(908,131957099610191),(909,136904835711087),(910,133056611278947),(911,842269899086766219),(912,544755279439118145865691332752),(913,8191327264458348617875),(914,8191291231262276198539),(915,8228090128972100378763),(916,69521425977624183921295560),(917,1130538209128112274),(918,510089633608674139846841860230),(919,16644882551),(920,9224241334399477915818),(921,136347160117308),(922,1572993),(923,67103057766454933328691287),(924,1126029113016426669),(925,131957301846188),(926,10469466139),(927,8523395675534191083655),(928,292768064397901853),(930,517946946456313882),(931,535990485245509674),(932,1085496168627437740),(933,950324400346783842),(934,8892330561403005444129),(935,106115422748817),(936,64878568546366),(937,576520132105822237),(938,66528171900990),(939,16643956851),(940,8892330559207405863110),(941,70376529289245),(942,69521425946094037854437510),(943,70729761325729785745686542),(944,118209782145048),(945,62129588371516),(946,8191291231259122057351),(948,4464503913093844484121),(949,8633913992245169733770),(950,576521231281930295),(951,1080943079768678432),(952,596758433233301061579059953696),(953,8597052035343395922076),(954,1085473625552003228),(955,132505379938511),(956,33249260347934903093248014),(957,1126029114626760843),(958,130300718579772),(959,9187564032779745763501),(960,463901001410535438),(961,1121517817142968477),(962,1058448728581857422),(963,105561236906039),(964,50583038287901),(965,103915594293390),(966,4726370957172189611122971573862534),(967,6604465837232668205094),(968,6973445756352802979872),(969,132505916866767),(970,508965587939500061),(971,70729023131681273766338598),(973,12953493661),(974,118211393167510),(975,8892330564155275083936),(976,1040449725315760270),(977,968390482010407111),(978,1080966174814511136),(980,1085485721589465289),(981,8855301946026721869968),(982,9150670557827942711496),(983,14564384972),(984,601708682491827883464031781014),(985,16711885004),(986,64878770217022),(987,8966176069101918019757),(988,972895730905047175),(989,522480784532529207),(990,136904768684149),(991,576523981403512894),(992,576523981604708414),(993,6936818040514165268627),(994,132505044336838),(995,64878770217019),(996,1094477526070509718),(997,122060287877280),(998,70729798237272470224715911),(999,64878770241598),(1000,1004408832326475930),(1001,11611144321),(1002,64878769872943),(1003,122059280875676),(1004,35667111987164161644027926),(1005,10403111055),(1006,977398780709625990),(1007,1126033512673812693),(1008,118209782145162),(1009,1094498968359362743),(1010,100617461899411),(1012,999920077314203793),(1013,576527280139722814),(1014,127007620407462),(1015,4464404833902378024992),(1016,8855437073259412701341),(1017,130307833176236),(1018,1121528812863643852),(1020,1121528813870252208),(1022,1085496168627806416),(1023,58830449401898),(1024,596757829582502938993405526192),(1025,8523206506205483950226),(1027,96768432914478),(1028,1126034609567867050),(1029,16309272763),(1030,515043509127709532471063355532),(1031,1040449725517127830),(1032,67103057766500568564818064),(1034,1089973376687440038),(1035,8670839008339363692710),(1036,16712007833),(1037,9224489063168194805970),(1038,8855274904080005603375),(1039,16309379294),(1040,1085494518957400233),(1041,9187564043223428407462),(1042,106114214789265),(1043,8596714223584733315142),(1044,1035925232752582790),(1045,824254949345083530),(1046,127005875372078),(1047,8892389116999019921579),(1048,117657945956491),(1049,1121528813870252205),(1050,999913480378728583),(1051,4722911482202070376473),(1052,8191286724910715617415),(1053,12953551001),(1054,69521425955105635693084872),(1055,545000433883349048),(1056,9187564045425672847533),(1057,8191291231262612177035),(1058,1040450275608486038),(1059,136903963369680),(1060,1035928531555958952),(1062,517970587902730319),(1063,130307027828941),(1064,14161469587),(1065,136904701575337),(1066,1121523315976364201),(1067,9224493566767821938869),(1068,8560329705974331457736),(1070,1121530463809003751),(1071,71032878404550149388493005),(1072,8671005660219757420744),(1073,128656685785135),(1074,1080992019110232231),(1075,9187568551774012211367),(1076,100617260572807),(1077,9224493566766748197045),(1078,8154402220872941338760),(1079,9187514494833246453960),(1080,122610110701756),(1081,8892330561956251828384),(1082,8560289168078717509760),(1083,8228117154969186394287),(1084,869298093920878737),(1085,8560329705974331482318),(1086,1085473625149415592),(1087,122060086575264),(1088,1085489569477165209),(1089,1040450275608510671),(1090,1121528814205984976),(1091,1099011913835569335),(1092,576525631073411134),(1093,12282380423),(1094,4722875425364820361245),(1095,8670811988390866698375),(1096,531487983787360278),(1097,74962293200719307437867208),(1098,126455515504777),(1099,8634076139426088599690),(1100,579423041406390436032704471178),(1101,75566497648920365718945964),(1102,7084252352374509142076),(1103,35738087718944),(1104,1126033512673747122),(1105,62129588420687),(1106,576525630670757950),(1107,896281202871910422),(1108,8634076139976448901318),(1109,1085496168627699915),(1110,70375992418333),(1111,1121529914053157077),(1112,9224471048769685340372),(1113,127005875159175),(1114,1085489570752209041),(1115,122059549286545),(1116,106114483200145),(1117,1049465722005545138),(1118,9187577554025263325362),(1119,9187564044875917402320),(1120,132506789003383),(1121,1058448728716075162),(1122,1040455772025577647),(1123,8523395679382683443335),(1124,1121528813870244013),(1125,132505177284623),(1126,1022381994384711762),(1127,121509860958346),(1128,6419962367698016714766),(1129,8892389088408227872910),(1131,576524530152382493),(1132,66528171532317),(1133,15772475506),(1134,15772074103),(1135,1117024664621359272),(1136,792729753094414482),(1137,8523395675534191108231),(1139,1053948428160344111),(1140,120960172171409),(1141,1085473625619144864),(1142,1094506666081763439),(1143,531488535422451799),(1145,75264524642109967228846280),(1146,544757697290793403921059741836),(1147,12953428125),(1148,576521232355876923),(1149,932341891634380939),(1150,103915929870504),(1151,15771574391),(1152,576527280475308124),(1153,1121528813937098924),(1154,1004405533187612826),(1155,1085494518957547718),(1156,8523413693231168536719),(1157,1058472914146000956),(1158,8590901358),(1159,136905506873557),(1160,132506990485703),(1161,1085495067505336465),(1162,1094504467595583690),(1163,869289297358094493),(1164,127008761258150),(1165,819750801304248454),(1166,9224218816400803995787),(1167,1058449279075721355),(1168,1085489570752659616),(1169,64878770184254),(1170,15772401851),(1171,8855495625551522644155),(1172,1058452027854921882),(1173,132505916858528),(1174,1089993170044461257),(1175,12885868654),(1176,132506856513737),(1177,74960263522864218580918294),(1178,133603213631654),(1179,97311141617696),(1180,16712106137),(1181,132504104468625),(1182,8560329705972183711912),(1183,9224457533572756660429),(1184,9187564032779745624237),(1185,1094497319091937461),(1186,12953428121),(1187,136905372786904),(1188,136905372664009),(1189,1085496718383546573),(1191,70428452388232082201436310),(1192,75566792796825545340256426),(1193,75264192524144450668519590),(1194,100617126535337),(1196,75264561576132710451806408),(1197,842273747646120104),(1198,1040434330542112918),(1199,552186847650658949638955106449),(1200,7563885732483294199953),(1201,136905506881717),(1202,128104850071694),(1203,127005875183751),(1204,106115557032093),(1205,1103452285034127452),(1207,1121529911972421813),(1209,8966153550553756868782),(1210,132506050601113),(1211,35738087784480),(1212,9187564043226314367183),(1213,1121529362552316105),(1214,69521425959608685430431946),(1215,9187573026783048908948),(1216,64878769848367),(1217,113809252556943),(1218,9187564044322335940742),(1219,8523395679932775006415),(1221,1040445325121503367),(1222,596757225156504630374375481510),(1223,63776036978717),(1224,66528171753532),(1225,4464404833902378016800),(1226,121510599155912),(1227,75264524655624065786445995),(1228,8966117537701804040339),(1229,9224493566767822184658),(1230,1094477525197996179),(1231,1121528813870309583),(1232,8670969628123868012742),(1233,9187564044874306650313),(1234,132504104632497),(1235,576525630670618671),(1236,1117027411990945952),(1237,8892267498365449994400),(1238,121510196502728),(1240,1040455772629557383),(1241,1044962121035997319),(1243,132504104689824),(1244,9150666051479267909830),(1246,132506990280849),(1247,63777848959005),(1248,35665710034614559718031385),(1249,128106460790951),(1250,576520132105871419),(1251,134705007132872),(1252,8892375600151817486536),(1253,1121528813870399686),(1254,136903761993935),(1256,9187568541327712329888),(1257,134706416525492),(1258,9187514494833112236232),(1259,136904768463029),(1260,118761148645521),(1262,355820107844632593),(1264,16711999689),(1266,137999246631057),(1267,1094503917571096749),(1268,1117024663882965175),(1269,14832697501),(1270,999917878492332189),(1271,1126002723327918234),(1273,292768064666533920),(1274,8965959893570219761815),(1275,67103537386355031503151246),(1276,9224430486133851676826),(1277,1094503917571219669),(1278,1085463729074946190),(1279,8191286724913870004363),(1280,119311374639250),(1281,1121528814071316649),(1283,8634098642579275219111),(1284,16778977487),(1286,1121528814138884313),(1287,1085463728604979342),(1288,1044962122311000233),(1289,8892389111500186714283),(1291,8634098644228005576842),(1292,999920077448151185),(1293,1116998272918356000),(1294,1094478076094660755),(1295,9224466535823403532434),(1296,8117414157133615882380),(1297,70427603630808318149271692),(1298,1080992562020270142),(1299,1121529913046163637),(1301,106115557187752),(1302,1126003273486385299),(1303,131957100380278),(1304,517967839056322615),(1305,9150675049326096269374),(1306,6161707950666083065870),(1307,544971292999606304),(1309,83022926962826),(1313,75566829861463123251609746),(1314,16107036719),(1315,69521425950599287017750662),(1317,127005875363990),(1318,8523413684433464967302),(1320,1040455773166624934),(1323,1053968764628787306),(1324,797207507151314976),(1326,1089998115900416169),(1327,127008760782983),(1328,1121528813870399654),(1329,121510062317725),(1330,8191349783005838442653),(1331,1130528314731618442),(1333,1121518367436062921),(1334,136904030486741),(1335,1121523862846480534),(1336,1035947225669755014),(1340,1121528814205796553),(1342,1121515068162900149),(1343,8191345279956504141984),(1344,113259361722383),(1345,8670811983992216232071),(1346,999917328736551072),(1350,999917878760439953),(1351,9224218816400871252138),(1352,9224218816400871252141),(1354,522480786143371314),(1356,119311039062169),(1357,846779546565165203),(1359,1085473625216540847),(1360,9187577558970112794791),(1361,534854781217969166509856063622),(1365,824256600088977543),(1366,900812294585450633),(1367,134704336085199),(1368,9261116808147917725862),(1369,4169256928722756698144),(1371,109413689245831),(1372,133603213631623),(1373,1094503917571063974),(1375,121510397894802),(1376,6862977020473640075402),(1378,968374537145409671),(1379,8670987641421523443850),(1380,999917878760439964),(1382,106115422920864),(1383,7969808679346547925128),(1385,9224430507025579335855),(1386,10470252679),(1387,14832705692),(1388,999920078052557007),(1391,122609775304850),(1392,1826902),(1395,842273747176317063),(1396,6899893028269067485329),(1397,1094503917571219657),(1398,1130531065322496166),(1399,14228791441),(1400,96768768532615),(1401,100617260572810),(1402,136905372541104),(1404,132503232192687),(1405,1062978720112394410),(1408,106114214731921),(1409,1080992019110371495),(1410,1121530463741853863),(1411,824256600223375531),(1412,932341341542989959),(1413,1121528813266370720),(1414,134705611301043),(1415,1121528814205984944),(1416,495454788252196878),(1417,1085489570752692436),(1418,122060555886737),(1419,508942495980576800),(1420,8744810635517526139046),(1422,63227824889878),(1425,1085481322334781613),(1426,74962256293718160435437736),(1430,15772278971),(1432,63227757674522),(1433,4058576456583313965070),(1437,9187577558970112794774),(1438,16712106188),(1440,130306960687304),(1441,138004951490731),(1442,114912791191690),(1443,73148498426729119549341864),(1444,8523413690482456576143),(1446,12282093703),(1448,106115422871725),(1450,12953329680),(1451,32989308665898),(1452,8191331764209014341792),(1453,932341339932188806),(1454,113811198722191),(1456,7121294495598079500455),(1457,869291493696569373),(1458,1121518366966251680),(1459,130304208887976),(1460,1121518366965891229),(1461,792729751819272330),(1463,75264524651099022461124785),(1464,2048086),(1470,132506722099376),(1472,1121515614361501830),(1473,1126029113016328365),(1476,131955220668463),(1478,9187564038278176047261),(1480,8523373161384681005198),(1482,63779258589276),(1483,103916399558813),(1485,1067475719784079514),(1486,69823804974949733793915014),(1487,4058576456033222402062),(1488,1121528812326486185),(1489,792727003308638254),(1490,15704383535),(1493,927827290380312637),(1494,16309141615),(1495,1121528813870096557),(1496,16241320023),(1499,126457662529583),(1505,842269349196734606),(1508,55313890766021444701118478),(1509,133603213631638),(1510,13825335343),(1513,136355684073591),(1514,12483518599),(1516,136905372663977),(1517,534850549461091679044518412422),(1518,1826894),(1520,1117025762320244814),(1521,119304729845782),(1523,9187564043226314358990),(1525,1121529914053157045),(1526,136905507012789),(1527,132506721984685),(1528,98967926169768),(1529,16241836151),(1530,126456051982451),(1532,1040455771689918624),(1534,74961592134360418762358936),(1535,1085473625686311072),(1537,106115422855328),(1539,869297544030847121),(1542,16308322406),(1544,1089975026156232870),(1545,465519862336850895076083253388),(1547,8965959893569615552647),(1548,72846414748457629229113520),(1551,1121529363692970134),(1553,1089997567486255182),(1556,8486371572000851640494),(1557,15772401722),(1558,1103514962096447634),(1560,1085496168560468137),(1561,14899699826),(1562,119310837670039),(1564,9039985566143269421200),(1565,75264561576132708438302900),(1566,8486353554853428838568),(1567,1040455771018895529),(1568,14362271859),(1571,83571004612695),(1572,66528171483165),(1573,15435948079),(1574,1121528814138884327),(1575,136905372819687),(1576,1085489570752233625),(1578,16242098295),(1579,136905439453353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3443a8a710ce9 0x18bc1bb85de8c5f 0x30ec115851b057a 0x52c55081b70376) (w 0xdde0148017047a 0x5ce2c4801902e5 0x185c0b9801116b5 0x304440a8093057a)) (q (w 0x5ce01483770482 0x90455085170d91 0x7640e981730a02 0xb427885eb0c4a) (w 0xc941a841738052 0x153c473437786a6 0x1622278c5e30af2 0xa42a38545089a))) (q (q (w 0x1fc26084468a03 0x4842c4c883088f 0x11341bb82cb071e 0x142c4e9887508d6) (w 0x67415e84f10a02 0xa406b815b026a 0x16222efc23d0bc6 0xddc165838f0a2a)) (q (w 0x151c235844d0a16 0xaec14d85e310ea 0x13c428f429b8052 0x4d414d83df0a02) (w 0xa42ef82c1028a 0x4bc090829e8537 0xaec14d884909e3 0xa6e11e85df0582)))) (q (q (q (w 0x4c461c85010951 0x1c60388b548a03 0x4a41b189f711d1 0xa6c09881550a02) (w 0x13c4160429b802e 0x5c61488291092 0x2abc44144f1847a 0x2e0407188310b2a)) (q (w 0x19c003803d0dea 0x8ac2784501802e 0x8f42808c29160a 0xaec03a82bc89e3) (w 0x1e45ac83488a03 0xc0422680710582 0x55411589d70a8e 0x13c428080170262))) (q (q (w 0xb0203cc0290536 0x1e4038882511fa 0xa414d84f10a02 0x2d3400c867480e3) (w 0x1cac2a380e307be 0x15e403cc0930052 0x2d5a038c0710482 0x4a43cb881d039e)) (q (w 0xb040ad88fc839f 0x7fc09b8285039e 0xa41eb86e6839f 0xaec0e387968537) (w 0xc0411181ce8603 0x90c12381370bc6 0x12a20e7c5fd00e2 0x111a180c2c102b6))))) (q (q (q (q (w 0x48421385470a16 0xa6c2f183010df2 0x9a460f844d029e 0x91c0e78243103e) (w 0x1bea14dc02900e2 0xa6c094836310fe 0x9a460f846b089a 0x90c12381cf103e)) (q (w 0x5cc2f5802900e2 0x2c0c1204071805a 0x5ce105896317da 0xaf2038c40d00e1) (w 0x62603886fd0312 0x4d40f38b230575 0xaf20c4c0710312 0x62437841cf8dfa))) (q (q (w 0x90403c82468313 0x1a7a03cc5790312 0x89c537853f09ae 0x62611e82090416) (w 0x36406583b30df1 0x122c45540d98eee 0x1c0338209869e 0x146c3bb888501b2)) (q (w 0x2dbc00b89470a7e 0x7c40c4824301ae 0x14fc42440d98af2 0x36415d82230456) (w 0x207c1ad831081b3 0x26140a984dd169a 0x4d45f78baf034a 0xb020a9c87d0576)))) (q (q (q (w 0x54c06c82bd00de 0x6cc028820881b3 0x7c4408859709b2 0x4dc2bc85e3038e) (w 0x36401483610ac6 0xca424588a882a7 0x2df426e85970692 0x1e406c836102a6)) (q (w 0x1e6038802d0af2 0x1e43ba81210d55 0x15ec31c407980e2 0xb04037887c81b3) (w 0x17aa037c6ab057a 0x2cf411f407980f2 0xd8426e8b7d0956 0x15e4243855482a7))) (q (q (w 0x54c21d82930a8e 0x1dd409a8a9f0456 0x2df409084dd034a 0x1b94160820506c2) (w 0x1c403c81e10bd6 0x315c2ed407197ba 0x1e615d8c2912e6 0xe1c0658a6b12b1)) (q (w 0x146c0db8a9b1702 0x4d414782bb02e6 0x4f455081490296 0x2d442f0800d0482) (w 0x1c44f4800d8dea 0x2f744f4415397ba 0x7ac090804e8313 0x109c40885ea809f)))))) (q (q (q (q (q (w 0x2c142a38545089a 0x24940f58129009e 0x1c45ee818902a6 0x54e0ca8240809f) (w 0x13e0388189009e 0x1b140c4c41d1015 0x13c2c8815303d6 0x2e044a3419580e2)) (q (w 0xaec37280d70f86 0x6541828135051e 0x16440358ae70486 0x13e027807102a6) (w 0x13c038c6f10051 0x3141e2404f97ba 0x305a062c2e30702 0x1b343da41958026))) (q (q (w 0x27d4121420988ae 0x9a639286f8847f 0x252a14dc1130bd1 0x154c4fc43058592) (w 0x50e0a187348623 0x84a1d9c55315a5 0x47c4b0417b82f6 0x107625e86988427)) (q (w 0x1baa223c5510db1 0x154435f44878aa2 0x13662c2888c8953 0x1de202dc12500b5) (w 0x110c39a44f18996 0x26e04d83be8887 0xd0a1dfc40f1509 0xc13443438a62)))) (q (q (q (w 0xd9e207836684d3 0x15b2280c5810fd5 0xb42e042a7854e 0x15b62c285d68a7f) (w 0x203a179c1dd05e5 0x112c24d45858f62 0x27f401e8afb09b6 0x75c0bc81bf095a)) (q (w 0xabc39a82b48937 0x1076292841c856b 0x95226dca2b0e69 0xab427842558b02) (w 0x26e049809a855b 0x2712278c57b1201 0x130428045818afe 0xa9e26082a68a03))) (q (q (w 0x1c12231c55308c5 0x103c39445898a2e 0x7660ec872c8b2f 0x240a2ebc4111001) (w 0x1e1c2f245db88ca 0x13ce27988828bbf 0x1aca2f0c1210855 0x99c2f345fd987a)) (q (w 0x5a4120873103fe 0x15c0d981b1026e 0x7844d285e3099a 0x6ce016804f038e) (w 0x6cc26e84a116c5 0x4842e68b550de2 0x117a0d9c41f0aee 0x1b3401686258de2))))) (q (q (q (q (w 0x1c2318c40f0c5f 0x1b3422f40718366 0x15cc36a8029081e 0x13c19d802d00e2) (w 0x6ce2bd85b880e3 0x16e6038893b0ae5 0x13c08c80570365 0x16e62b980710b72)) (q (w 0x17cc2f782f70839 0x9b220ec5ed0bee 0x73c0a586358d02 0x178c17c840f026a) (w 0xb4027833b1502 0x18de03885b90052 0x74e0e9878b057d 0x178c0e981190c6d))) (q (q (w 0x1c4027833b1502 0x1c427e81d380a2 0xa141ff890a89fb 0x1d3c2e6859f0bfa) (w 0x74c412879b057a 0x13f42f185f700e2 0xffc07587388bfb 0xafc2e6859f0bce)) (q (w 0x4d40f288b9180e 0x74c41285770bfa 0xa427e85e300e2 0x15ec31040eb8b72) (w 0x23ac09986b283a7 0x73a0f2c0710dee 0x3ac14f82c10532 0x1c40f28119099a)))) (q (q (q (w 0x1c415e802d009e 0x28ac03882bc81d7 0x3ae03886ab01d6 0x1aac075879b0269) (w 0x300a075c1e500e2 0x133403f41e580e2 0xa4207802d0bc6 0xbe418089350ae6)) (q (w 0x2b340f28135104a 0xa60758071009e 0x15cc016840f1465 0x79602784cd01d6) (w 0x17cc28082090bdd 0x103c07581e50bee 0x10e459241e5805a 0xbe401480eb08e6))) (q (q (w 0x13c19d863500e2 0x178c0758573081e 0x9b214cc02d03ca 0x73c40b426d8676) (w 0x190413684730296 0x7942f182f90532 0x103c0148071009e 0x27a40758573005a)) (q (w 0x2d0c22d402981d6 0x17ec206807e80e3 0x162455083d7009e 0x275c0e78b050896) (w 0x67409a822b0a8e 0x1fe01482bd0582 0x1fc01481eb0e01 0x4d40e7822b1542))))))) (q (q (q (q (q (q (w 0xa415e82c1033a 0x3ae1a185ee80ff 0x73e2f6804f078e 0x58c2a284f510aa) (w 0x91c05a8c570482 0x1a4c1eb82c102b6 0x17b203fc02900fe 0x73a0adc5ef0686)) (q (w 0x17ba0e7c02907ae 0x90c0ff84b111f2 0x10341eb81cf016a 0x17e403f81210052) (w 0x1dca0e7c04f0676 0xbf44ac847702e6 0x152c027833b0a22 0x18ac2f741738052))) (q (q (w 0x13c19d85f9081a 0x211c56b89d483cb 0x5cc0f2833b0bda 0x1fc0948121039e) (w 0xb42f3804f0052 0x142c3ad85cc82e7 0x103401483d70a8e 0x3d20e7c07f0242)) (q (w 0x7962f6840d005e 0x7940f5c5570be1 0x1fc09085cd0516 0x13c2f984bf02e6) (w 0x5ce01685e7039e 0x178c54084cd1469 0xa40b981530296 0x13c19d807f0252)))) (q (q (q (w 0x5142ee81c7005a 0x73e014817302a6 0xa403c88770019 0x152a006c1cf02e6) (w 0x1774433815f0312 0x73c00682b9051e 0xa403f817302a6 0x345b086e4801b)) (q (w 0x176a03cc02902a6 0x30d4169407f975e 0x35c5b7894717d6 0xa4027833b0486) (w 0x340f381ed026a 0x109c01d836a82e7 0x87c09a81a509ba 0xb0403c86e5153e))) (q (q (w 0x1e6014800d03c2 0x275443783650fe9 0x1e41218b810196 0x8140ec8069000e) (w 0xcec0f0853715ea 0x2d3437a800d009e 0x4a449d40798052 0x3403780288253)) (q (w 0x2dbc626817280df 0x340f0802901ae 0xf1c1eb815a81af 0x2d411e88230c2e) (w 0x79c09a8029009e 0x2f2406b800d03da 0x7842f184cd1502 0x4a4027833b038e))))) (q (q (q (q (w 0x27f2027c00d005a 0xaec0cb800d00f2 0x14c42f640d7809e 0x164403541298bde) (w 0x1372035c029001a 0x2d1c155881f083e 0xa7c0d2877501ae 0xaec111812100d6)) (q (w 0x2ebc006806f009e 0x34111806b053e 0x13c15d806f0242 0x109c26f406b8052) (w 0x13c037800d0a96 0x284c0c7415b8052 0x15940718427000e 0x1e411581c10a8e))) (q (q (w 0x11c44c285dd026a 0xaec037800d02b6 0x90c1208017009e 0x2122037c02900d6) (w 0x1fc037812f01ae 0x3402782bb00d6 0x1045a2400d8052 0x1060e586a88053)) (q (w 0x75c26e8b450939 0x13e25681790936 0x1ae08681050221 0x15dc077877b0439) (w 0x3dc019810a80df 0x40c082403381f6 0x4d40bc82ea80f3 0xe0410c850881af)))) (q (q (q (w 0x434019806a81df 0xe601c80fa80d7 0x3de3b581770389 0x1a6002800700d1) (w 0x17da081c5330bdd 0x10e406b415b8bbe 0x5ce13385cc81af 0x17a42f981d10b59)) (q (w 0x3c00581c28313 0xa2414685d08397 0xce0198104839f 0x28344f089c70851) (w 0x10441b0830510ba 0x1f9441541d188ca 0xe4432c89c883b3 0x9b60ee8ba083cb))) (q (q (w 0xa662dd825d0bed 0xb6c3bb88430f51 0xfb454086c2853f 0x17cc0168aef01f2) (w 0xb43da85f08557 0x1ed42f942b98be6 0x27c436810485a7 0x8c0418ae901e2)) (q (w 0x1e542e64301834e 0x4bc180807a860b 0x69c57480070046 0x13ec4af80de80f7) (w 0x279408b80f1013e 0x103c62a853e81bf 0x2b241cc80e68603 0xfe44c885f707ce)))))) (q (q (q (q (q (w 0x8c2fa8301162a 0x13ec04580dc8603 0xa341808551143a 0x1ec06f80610b9a) (w 0x17a439a80230a92 0x1ee0d38ae905f2 0x3c404f895f01cd 0x4bc03d82a1022e)) (q (w 0x69c57482f90046 0x51c2e04023821a 0x2345f982130636 0x1c016827f0c3e) (w 0x44422380f10e6a 0x1ee002810d10f2 0xee406fc7550bed 0x2940824117805a))) (q (q (w 0x51c38881170802 0x1ec2bb88b70636 0x44407884470bea 0x434002800710f2) (w 0x93c3c788c280f7 0x6fc2f286b1026e 0x19fc19a88dd00ba 0x98401681ab0f0a)) (q (w 0x219c3ab874a814b 0x17d438e8a470e92 0x17bc0e0899d00c2 0x120a08bc1a715d2) (w 0x20c38e83710cfa 0x5a413781bd01de 0x17c457486b1022e 0x4fc14b81a7140e)))) (q (q (q (w 0x14cc346815f02ba 0x4f42f281410bde 0x1b42078295172e 0x93c2998239016a) (w 0x4f40a085e50bde 0x69c052802d026e 0x14dc2f48b97052a 0x3bc22a41178b76)) (q (w 0x3be2f7843b0252 0x1b6c366866f0d75 0x184388890d01de 0x45c5588ae90386) (w 0xa545cb81a7014a 0x14dc39a85e90222 0xc62052c5bb021a 0x1ffa077cb6906da))) (q (q (w 0x104454785eb02d2 0x2ba4513871d01de 0x45e21d85ef0be2 0x20c1b882550be5) (w 0x174016810d001e 0x17408b85f70386 0x17bc086807b0012 0x1892007c0a5123a)) (q (w 0x15dc2a8845501de 0x4342f7868d001e 0x1ec004400f805a 0x29400786dd0e3e) (w 0x1ee052807a801f 0x9ec041c2250201 0x11e0798181008e 0x81c1078bf308bd))))) (q (q (q (q (w 0x1cd40f18707005a 0x3ce00781a703be 0x5240a6868708bd 0x15dc07781c50bee) (w 0x174383802d04fa 0x2fcc5628c5480bb 0x4f6016845f022f 0x2f74452823f0d75)) (q (w 0x4f4405802d081e 0x11c00480f300ba 0x69c383873500f6 0x17c400781e303be) (w 0x2702007c0a5021a 0x2a0c2f28bf3026e 0x17a40ff8207041e 0x69c078827d0012))) (q (q (w 0xc442a9891f03be 0x6ac007867f0a92 0x2942dd8261005a 0x3c43c8110801f) (w 0xafa007c10d014a 0x11e0ef82f91456 0x2cc2fa888701ad 0x14842fb85f11322)) (q (w 0xffc1f083e70ec6 0x264048808b00e6 0x4d45e185f315d2 0x1cc1f385f680bb) (w 0x17d4049808d1322 0x1741ff899d0506 0x4d45e18ae902ea 0x4d40d28285137a)))) (q (q (q (w 0x2a341e985ec80bb 0x13e42fb86ef07ce 0x17d42f883f91322 0x15442a985eb162a) (w 0x2f0c02e80610aee 0x3c2e6813515d2 0x1cca02ec285021a 0x24e4039c5f507f2)) (q (w 0xa142bb8551162a 0x2c5434d899480f7 0x24e208814713b2 0x12844de86e30cf9) (w 0x2c541fc88cf0abe 0x230c29f40a58e3e 0x26442fa80af01d2 0xffc49c86cd0bee))) (q (q (w 0x1ec14280a5081e 0x8ac02387350126 0x3c2e6805d0446 0x1df44de405d821a) (w 0xa341ff87630be6 0x17a439a85490be2 0x4342e6805d008e 0x3c098802280bb)) (q (w 0xa340f585f28047 0x1d5a03dc0470bd2 0x17d427380a59272 0x7fc103820f17e6) (w 0x98c13e88090866 0x6ac03d867f0aa6 0x69c0ea81e304c2 0x17c414285a880f7)))))))) (q (q (q (q (q (q (q (w 0x23fc48640af83c6 0x2bc49c87350bee 0x16c36a807b0456 0x173402e81e3034e) (w 0x8c086800f008e 0x2434a846080b7 0x28b40f181a704fa 0x19fc2a48553123e)) (q (w 0x1ed202ec2610356 0xb4103820f17e6 0x1c740ed85ee80f7 0x45c45285eb0906) (w 0x2be2f8802d087e 0x1c1c0868047125d 0x16c0118b9700ba 0x2aac4bf86d281af))) (q (q (w 0x3c400480af01ae 0x1ec13e827f02d2 0x1cd42f987070cfa 0x1742f8810d008e) (w 0x2a40118b97123a 0x7a023c00f00b6 0x7e0f186b106e2 0x12c1068b6b0605)) (q (w 0x7c080827f020a 0x434054804703c6 0x16c5cb891d001e 0xe54040401f8046) (w 0x1240d48539092e 0x7c0d3813502ea 0x2e5c02e810d123a 0x2e5200fc05b0046)))) (q (q (q (w 0x279400f40238a16 0x1fc2007c05b001e 0x1ebc1b18aef06e2 0x117a00fc8b7077e) (w 0x7422f40478286 0x17bc2f28533005a 0xf5c03683f680b7 0x1d4202ec3c707ce)) (q (w 0x78423c85e90d1a 0x71c02887810bc6 0x213c19385ab069e 0x14cc2bb802d0852) (w 0x1762f2805d0bde 0x17d402d854f0d19 0x117a02ec05d00b7 0x99a03dc02d0d1a))) (q (q (w 0x1ec2a985e70402 0x16c4a489ed0b9a 0x1743d986a70286 0x17bc2bb85e50a66) (w 0x17bc295892e80b7 0x88202ec05b001a 0x15dc353842d07ae 0x176346805c8103)) (q (w 0x211c1eb8a6d1281 0x24dc50185d7026a 0x17d42a8839f0bce 0x10ec040810d00ba) (w 0x16e02d800d0bd2 0x7ca02ec2c51345 0x179c57682330376 0x20623282af126e))))) (q (q (q (q (w 0x26940368bed0c65 0x1d404085e9001a 0xf9c2f6810d059a 0x10b43e2834f078e) (w 0x1fcc4558793108e 0x1fe423288851066 0x16e2bb805d00b6 0x6bc21f84ed0a89)) (q (w 0x20cc3f98429108e 0x16c2bb8465110a 0x11e094804680bb 0x15dc0168847085a) (w 0x17d42a883128103 0x100c2f6845d0b32 0x1ecc1f183d703ca 0xfe42f785eb0be2))) (q (q (w 0x2bc023842e815f 0xb42bb805d0102 0x11bc4ea805b0e22 0x1c4402e80810ffa) (w 0x5b45cf404780b6 0x2d744c185e30b5a 0x178c26385e900a2 0x1e7202dc2af16ba)) (q (w 0x44c08a89eb0ec2 0x1cd4020405d8b5a 0x29640e04041855e 0x17402085e30ca6) (w 0xabc39a840f0b5a 0x1062f884a700b6 0x115c062805b1721 0x17a41eb83cf0e5e)))) (q (q (q (w 0x103c40585e7001a 0x3e4421859480bb 0x2061718883071a 0x73c1998afb0081) (w 0x9a416d89eb0596 0x202c2f3800d0bd2 0x2d7433180f90102 0x1ee4004803d1306)) (q (w 0x1e8a020c40f1332 0x103c1a78351064e 0x7437840af81f2 0xf5c172804081af) (w 0x10601788dd0e5e 0x129c2f4805b0bcd 0x17c4207800d1016 0x17bc04083c280b7))) (q (q (w 0x1794369853307ae 0x2ba020c04100b6 0x26b4441405b85ca 0x1e841a8835d0cb2) (w 0x103c02d872f05c6 0x17a2020c40f0082 0x1041d5405b937e 0x173408887408083)) (q (w 0x150a040c5e9005a 0x15841fc846b12d6 0x27ac18240af88ae 0x3ce00685e907f2) (w 0x115c07983e3015d 0x10409486bb0d9a 0xfe435140418be6 0x2be2f489eb0b9a)))))) (q (q (q (q (q (w 0x3ce23281e50a95 0x4060068457015e 0xf9c08ac1110ad9 0x342f4828d005a) (w 0x3cc2f989eb0b9a 0x249430b8814822f 0x1b542f184110296 0x4f62f987070982)) (q (w 0x253a09fc00d125d 0x315420781150186 0x45c2a5813d027e 0xb408080f30be6) (w 0x173400685e9051a 0x133c2f4410193d6 0x17dc2e68115801a 0xef41058af8822f))) (q (q (w 0x30c422413d840a 0x17636683ab00ba 0x16ec09e85e3134e 0x17a439a802d04ba) (w 0x17d422b80af0bee 0xfe44f58101022e 0x4f42f14147801a 0xb402e85bd098e)) (q (w 0x45c2fa8457015e 0x341fc89eb0202 0x27ac00681470102 0xeac279897880bb) (w 0x1aec36981e50a86 0xac42d540819182 0x173414680af0afe 0x40601689eb055e)))) (q (q (q (w 0xb2c1c8874d0e81 0xd8445f815b0202 0x27ac2e6802d0822 0x115c15780af005e) (w 0x1c442de410180ba 0xabc05780810202 0xbc22b805d005a 0x83c0f0889a815f)) (q (w 0x1fcc09a84dd051e 0x15e420c841711d6 0x104401b41018aa2 0x13bc4e188a8806f) (w 0x131c2f181e10b56 0x2eb41b087fd175a 0x4042f3803708be 0xb406b8c310102))) (q (q (w 0xbc22b84e100ba 0x1f3a017c0af0bd2 0xde2f982770082 0x2892017c02d005e) (w 0x1740178bf3005a 0xe0a040c5f30afa 0xe344d680f90b2a 0x4061eb8882815f)) (q (w 0x44c08883e713b1 0x1e242f34117821a 0x4042f68b2d06f2 0x312461541018b9a) (w 0x104405781010bee 0x17d44f585cd07f2 0x1b5422f40af805e 0xb404080af0203))))) (q (q (q (q (w 0x15f402e802f17e6 0x3cc03940818be6 0x26da039c081005e 0x95c2dd80af824e) (w 0x51e2fb85e502b6 0x13342f88b2d0bd5 0x7842f1845f098e 0x137a0afc02d057e)) (q (w 0x269c2f8416f82de 0x20dc2f686db0aa6 0x16ec0b781e10bc6 0x17a40af8425024e) (w 0x51c0398285051a 0x1bc43ab8c490bce 0x2fcc04080f30bee 0x1742f2802f0bea))) (q (q (w 0xbe4f585cd005a 0x17627884a10f59 0x17dc01783f9084a 0x129415f40738bea) (w 0x232c3c040818bee 0x71c0f0805d0bc6 0x17bc1fc80730102 0x17942fa85f7005e)) (q (w 0x1ce02d85cc80bb 0x95c039805d0921 0x11544f583f90b76 0x1bc42fb802f0bde) (w 0x1762f285f50eae 0x1ce22a802d0cd5 0x1cc2f980af00b5 0xfe462485e700ba)))) (q (q (q (w 0xbc2f789eb0b9a 0x17d43ab86f10bee 0x17341fc85f7022a 0x19c202dc5f513d6) (w 0x17342f4828d0e6a 0x25f42f5405d93d6 0x19644ca85ed109a 0x17bc1e3841507ae)) (q (w 0x1ce02d85f5005e 0x3402d805d0a8e 0xb449185f28103 0xbc2f78455015f) (w 0x17bc22a807a81e7 0x10644e8407b805e 0x1cc02d85530af2 0x1cf43a2407b80f6))) (q (q (w 0x1ec2f3828b022b 0x17942fa89eb0b9a 0x1a9c2cb407b8102 0x26dc2f3414787ae) (w 0x51c2f683790f12 0x17341fc807b0286 0x16c2fa802f13d6 0x1c3c22f407b81e6)) (q (w 0xb40b7c6a702bf 0x1cc01785ef08aa 0x69603d80f30e6a 0x2cc17584d30931) (w 0x178c33f854d08c6 0x27ac016845f0996 0xbc2f78455087a 0x1cc02e808100b6))))))) (q (q (q (q (q (q (w 0x694079807b0e6a 0x4542f3405b84c2 0xa343a8868d00b6 0x2042f2807b0bd2) (w 0x173401685f508aa 0x16e01785ef13d6 0x17a202ec419103e 0x4d41fc877f11ae)) (q (w 0x152c285851708e2 0x35c4f585cd0a8e 0x10ec3ef842309c2 0x174023805b005e) (w 0x11c458405d884a 0x21840af40478876 0x35c01682c9008e 0x51c094805b09c2))) (q (q (w 0x5ba023c02f00ba 0x35c01680470f66 0x51c094805b09c2 0x17a2023c02f00ba) (w 0x1574142828d17fe 0x57a039c50b0a2e 0x4a4039804706c2 0xfe4016805d028e)) (q (w 0x35c01789eb0b9a 0x57a023c05b09c2 0x16c27080d7005a 0x17601780470e5e) (w 0xd8443f8b410f59 0x11c017805d0822 0xfe43a98c2a80bb 0x138406b89eb0b9a)))) (q (q (q (w 0x224c250841900b6 0xbc02387ad0666 0xdc017c05d084a 0x251a01bc02d00b6) (w 0x5426f404787ce 0x178c2348a1103ba 0x4bc098886308f6 0x1762198a30802b)) (q (w 0x12e2039c00d0b79 0xd046064015802a 0xbdc448407b9622 0x17d2040cbb10bea) (w 0x1972059cbb111de 0x13d403740d785ee 0x17da037c27d145a 0x49c44040f3988e))) (q (q (w 0xd4401e81f6822b 0x112201ec6730b2a 0x158c2b082d90276 0x2c3c19787f88277) (w 0x186c21a8618828f 0x5be1aa834082bf 0x127422f85350ebd 0x27fa0d2c1b102d2)) (q (w 0x80454a41a7862a 0x2bac16541af8a1a 0x8a408341b193f6 0x73e00685e88377) (w 0x178a0efc065111d 0x79639a802d134e 0x18ea0f5c34b048d 0x1c5a0f9c80b0e2e))))) (q (q (q (q (w 0x24942c941f79016 0x7cc2f1802d00e6 0xec4124407383ee 0x5240ef88970032) (w 0x1044001807300ca 0x77e522845e80e7 0x7ce00687350bb1 0x7de19683271069)) (q (w 0xbec2a3839b0595 0x83e23289b2840b 0xc3f085850715 0x1e440844221829e) (w 0x91410580b10b6e 0x73c39a802d1676 0xf7c110807317aa 0x1bfc095810d03ee))) (q (q (w 0x24e4002820f001a 0x20d419588e30a82 0xb9c0a787b3139a 0x273439f80111366) (w 0x93412041f78822 0x7de0fb89b1029e 0x8a601681df0bc5 0x2c240bc86170269)) (q (w 0x10fc4d9846d029e 0x273411489b103ee 0x7dc5d8800d0e6a 0x5e610782210bda) (w 0x83e1cb89390255 0x1ecc43f842913da 0x10444d088e30596 0x11ac0fb843f02f2)))) (q (q (q (w 0x3417389b31362 0x46c193840482f3 0x3e40f5842f0852 0xd1c3958c2d1336) (w 0x24e41f38869161a 0x10440bc80050182 0x1439586e883d7 0x3e420882a883ef)) (q (w 0x4400982448443 0x4e28a81f70442 0x189a0f9c5a503e5 0x5e41f188610876) (w 0x3e400980030822 0x27ac23781f283ef 0x150c21784290256 0x88402f806503ee))) (q (q (w 0x5e4006802d01f2 0x4c2f681eb0822 0x17c1ef854680bf 0x125441c40138026) (w 0x2c2437486790ed6 0x104400180650292 0x5e431d813e80bf 0x5e42f740138026)) (q (w 0x194265801280cb 0x1ee2009c05f0bc6 0x1cc009805f87ae 0x443b2401380be) (w 0x19634585f080bf 0x2f2a039c0030f99 0x8543f18a1f012a 0x4341b3842e8257)))))) (q (q (q (q (q (w 0x4441ec840f0536 0x4fe00681110186 0x16320bcc1310f55 0x2a6421541eb897a) (w 0xbbc2f641f3885a 0x7de29485f70a6a 0xf42228aeb1329 0xeac171840f0692)) (q (w 0x1ddc32c8666807b 0x40a01ec3ab007a 0xc8c41e41f783ee 0x1c455b82a2842b) (w 0x143c21b40719686 0xc2c2c583090b4e 0x82c50f4221861a 0x8ce49985be8453))) (q (q (w 0x1bbc2fa875708fd 0x226211fc5510be2 0x7a126ca5105c6 0x54c10f401f823e) (w 0x151c0aa809b044e 0x1a9a04dc9471092 0x1e7c216415590e6 0x5040ee898c843f)) (q (w 0x6dc3a4425788d2 0x5c008867684bb 0x99e24a857884c7 0x7ca141c55312a1) (w 0x10ba145c411024e 0x20ba14ac41105ea 0x77417982e108d2 0xd4c02188968553)))) (q (q (q (w 0xac62328996855f 0x1fe4232834508a1 0xb961ac89a085b3 0x852173c7470f8d) (w 0x1e4c2148b1306f6 0xb1c14f4215881e 0x103c1b08986853f 0x1d141f784e885d7)) (q (w 0x14a428682011322 0xc0e55d85f48603 0x183a182c81f0be9 0x180a184c5c90176) (w 0x17b429a860d02da 0xc3605d8b1c8617 0xb0420689a50e69 0xc4639a8acd0e6a))) (q (q (w 0x5aa189c9d10e69 0x92c12982030276 0x158405d82390476 0x5ba09dc1390ace) (w 0x16c430a843100ae 0xf9c09186a70626 0x138439a813b0b7e 0x5b430c81d3003a)) (q (w 0x155411b815f16e2 0x187400e84e1087e 0xc4438a81d30afa 0x5b40d58735001a) (w 0x15442fa40578be2 0x4ee0a186f08247 0xaf202bc057081a 0xb0439a415f8276))))) (q (q (q (q (w 0x5520b7c13b02d7 0x17ba0aac41106c2 0x74270843f046e 0x8e60d58735001a) (w 0x3411c81390bc9 0x159c2b181ad0e6a 0x8e602b816f038e 0x57a125c57b0ca1)) (q (w 0x1cd40b781ed09b6 0x94e28485f482bf 0x71c2b3856303f5 0x5bc0f881b300ae) (w 0xbd202bc2390e6a 0xd84353842d01fe 0x74c02b80d90822 0x4ec11c824b02be))) (q (q (w 0x94a02bc16f038e 0x3661ba843309c6 0x1cd4006857d0611 0x15e02b840c81ff) (w 0x2ec10087d90bdd 0x153c2fa85670ac2 0x173a09dc5ed00ae 0x2c2c1fc8b8d0dda)) (q (w 0x153c2fa85770276 0x1cd400685ed00ae 0x186405d83f28277 0x158409d86030c2a) (w 0x15c2a785f50aa6 0x2ee39a800d0bda 0x1eca09dcc4f00ad 0x2ec1b086a710be)))) (q (q (q (w 0x2ee09d857700ae 0x1a9c35687290855 0x15dc09d80bb07ae 0x4ee4e8842a8177) (w 0x1cd20afc73507ae 0x17b407f802b0276 0x153c2fa80bb02be 0x2742015c0570aee)) (q (w 0x138439a8579082a 0x12b428c40bb803a 0x134c0da40ff83ce 0xaf414789d708ca) (w 0x6ac07f81350582 0x138439a86ab00ae 0x2ec585401d803a 0x16ec015840d003a))) (q (q (w 0x314200ec6f10886 0x7b40b0402b824e 0x24e434984ae80af 0x1bc43e9883b07ce) (w 0x7639a801d024e 0x103205dc7bb0bd9 0x1cd400e85e303c2 0x1bc4206814302d6)) (q (w 0x243207fc45f003b 0x74452413b803a 0x202404c839c8287 0x2c52053c0a713de) (w 0x103c1ec89d90756 0x1b3409f86d282bf 0x10c401d8aee82c3 0x434020816107ce))))))))) (q (q (q (q (q (q (q (q (w 0x14ea01dc1110536 0x2b5c01b41619066 0x4341f3843102d7 0x5be14d83710222) (w 0x4340b7815f0d99 0xee01d81110536 0x117a0afc01d1111 0x7401d802d04ee)) (q (w 0x220401b8b1482df 0x10445d685bc8367 0xa6c086802d0366 0xee0b7803b0222) (w 0x17b45d6842108bd 0x103c01d802d0b9a 0x178a01dc01d0822 0x9b42f1416f9186))) (q (q (w 0x74e2bb863c836b 0x17c42f387c70be5 0x7b628a8aee83cf 0xc2c30782e70c05) (w 0x7c62f685350c1a 0xa020fdc51b1271 0x8e62088355081e 0x7043c581990215)) (q (w 0x23cc11c410b826a 0x1444163840f087e 0x145449c424b8822 0x1ec2f6424b8496) (w 0x2a045db8bdd00f7 0x12b42f18519161e 0x15dc1258135009e 0x2f640fd8355081e)))) (q (q (q (w 0x7ee20d84110a22 0x14440fd84d70a95 0x17a20fdc41b0822 0x1aec09d424b8b36) (w 0x290c22580f68503 0x71201cc5770072 0x111c27a814d14be 0x41c56f803904fa)) (q (w 0x6745c1803b1442 0x5e40fe8bf10a3e 0x107c20b857703f2 0xcc4192816308ee) (w 0xe620882fd06e6 0xe441d8945095d 0x58c0fd836b1272 0x13d446240398346))) (q (q (w 0x5e417683bd0a3e 0x3449c896703f2 0x58c17e84770072 0x103c208836b0346) (w 0x13d445d403983f6 0x142411e845a82c7 0x12cc05e8adf02c6 0x10442bb896705da)) (q (w 0xbf420f841b081e 0x2a041fa8408817b 0x255412085e309ea 0x2f42fc847710ca) (w 0xd5420785770a3e 0x2f7449c803903f6 0x206417e8373065e 0x222c5ed40bd8822))))) (q (q (q (q (w 0x5e60988227045a 0xbf40bc836b0179 0x106c20f88191272 0x2a0403d40bd83f6) (w 0x27c0688af10bc6 0xec0b280e701ca 0x10444ac85f908ee 0x107c01c82c106aa)) (q (w 0x152c1b58bdd05f6 0x7ec20780bd0836 0x2a042ff81a480f7 0x15dc57881658bc6) (w 0x12e420785ed005a 0x5920bcc01d0822 0x15dc0bc80e50396 0xe41608355005a))) (q (q (w 0xdcc192832f083e 0x106c1b584b905f6 0x7ec20780bd0bda 0x2a8a0b2c01d0822) (w 0xec48a8165004e 0xcbc20f80390582 0x2f41b58373064a 0x104417d81fb081e)) (q (w 0x9e20d807b10a6 0x8b40708aad01cd 0x1ec42980270a3e 0x107c20d893905f6) (w 0x7407a402783f6 0xdc401684110daa 0xe620785ed004e 0xe401381ed1271)))) (q (q (q (w 0x41c0bf80fa804f 0xea01cca210352 0x2e0c39c8039057e 0xcbc192833106d2) (w 0xe620f84170aee 0x1ee14b82910075 0x5f403d87b700dd 0x2c2037c4110aee)) (q (w 0xcc4390804d000e 0x146411c40bd91ea 0x3d600e81de81cf 0x178a0b2c15f0be5) (w 0x105c02888cb0216 0x11ec204410b883e 0x14541cd85190216 0x10442f5836b0a36))) (q (q (w 0x251c2a38355081e 0x152c26b847109a2 0xec073410b8836 0xb0426889470216) (w 0x106c20f854b09ae 0xa74058803281cf 0x24d401d8515042e 0x4c409786930482)) (q (w 0x11dc432863b0c12 0x9c20f8417081e 0xbec20d85470a96 0x7c42f1403381ce) (w 0xe4219844b01ee 0x90c284890500d2 0x22c0478aef040a 0x10440588089011a)))))) (q (q (q (q (q (w 0x103c09a80e7004e 0xcc23685170aee 0x106c2a385150a96 0xa8c09b82aa804f) (w 0x13ac03c85e317aa 0x23dc35d81630256 0x39c20f84170822 0x145c2bb840f026a)) (q (w 0x14542a5803308da 0x9e013841b0a8e 0x9c01d8c030d65 0x151c20f8517026a) (w 0x106c2a5803308da 0xb422f840f18aa 0x12fc2f94027803a 0x9e0738bdd004e))) (q (q (w 0xce0cf819d11e9 0xe65ee802d02c9 0x10ec2f9802d0411 0x41c07d803f093a) (w 0xb2c19283311442 0xdac01d841f082e 0x15dc01385211162 0x1fb431a4079881e)) (q (w 0x2b7c282821b047a 0x9439080e5013e 0xb42088079058a 0xec14e80bd0836) (w 0x1cec09a8417083e 0x15dc013852106d6 0x35a012c01d081e 0x1e601685f70412)))) (q (q (q (w 0x17a2044c02d1111 0x149c0af408b8f4a 0x17b4013802d0c5a 0x2ab4070408d881e) (w 0x4c456780a905fe 0x27e2d985ac811f 0x17cc045808d011e 0x106c012836b17ba)) (q (w 0x17ca012c03b083e 0xdac458843300f2 0x15dc01281330a42 0x103c2f680270822) (w 0x1e600e8088804b 0x9c20786410071 0x117a012c02506d6 0x10442bb88b111da))) (q (q (w 0x103c0068685005a 0x9c01289a906d6 0x2432044c01d083e 0x9c207800d0d0a) (w 0x183a046c01d004a 0x12fc1fa861d00ba 0x10442bb808d0972 0x2f74006840f0bda)) (q (w 0x107c012836b0b46 0x2432012c0890bea 0x7420780270d9a 0x20dc1de85e480bb) (w 0x23c39085bb0446 0x312409a85cd015a 0x178c154804f0eae 0x133438787110bea))))) (q (q (q (q (w 0x17ac2f3805d175a 0x106c20b85770bee 0x103c2f68027083e 0x104401285110592) (w 0xa43714025803a 0x29c4f788e109aa 0x106c20b84110aee 0x57405540298306)) (q (w 0x2a3c0df85c50542 0xa409a81dd0552 0x15dc1b586b9009e 0x103c208841f0836) (w 0x5f414140298306 0x1762bb81330e72 0x2eb422b82f70679 0x14c1ff80008113))) (q (q (w 0xcfc59883f100aa 0x61bc84e90406 0x133426480290bc5 0x20dc00080298daa) (w 0x104404485f50eae 0x9c2fb826106aa 0xa2000c01d08fa 0xab42f740298822)) (q (w 0x178c0b4887b1196 0xecc24f86cf09a2 0x1d5c059843307ea 0x10442bb85f500ba) (w 0x1794013840f0bda 0x1565d6845e80a7 0x1044000830700a6 0x1a142f68025005a)))) (q (q (q (w 0x17942d68027081e 0xb420885c1003a 0x74013840f0d0a 0x17d2000c4110bd6) (w 0x16ec14c832100aa 0x17b42fb802d0822 0x342f4840f0d9a 0xa43884053803a)) (q (w 0x2f7402980d30822 0x4ec01380250002 0x96013840f0d9a 0x103c20886cd0201) (w 0x941b88027005a 0x75c3844025803a 0xa600e809c804f 0x17d2029c01d091d))) (q (q (w 0x8442fa40558416 0x22628b85f480bb 0x17d2046c5050be9 0x153c2fa408f8a0e) (w 0x29e21c85f4813b 0x17d2055c4e10a39 0x138421f40b18d1e 0x2f627f85f48167)) (q (w 0x17d2069c37b0be9 0x13841c440d786fe 0x39e27b85f481c3 0x156a07bc01d0ab1) (w 0x742ae40fb803a 0x42e27085548203 0x17d2098c5150be9 0x85c2fa415d8432))))))) (q (q (q (q (q (q (w 0x58e00e86a882bf 0x17d20b2c4e10879 0x1f242fa41799036 0x5fe00e876c82fb) (w 0x17d20cfc86b0be9 0x19942fa41a3915e 0x6a600e8836834b 0x17d20e5c7df0be9)) (q (w 0x7445641df9142 0x7c6270892c83db 0x17d20fcc8b10be9 0x7413241fb92c6) (w 0x80e270897a83fb 0x1efa102c4e112b1 0x743e04209803a 0x84655c85f48417))) (q (q (w 0x17d210bc9350be9 0x25bc2fa42198b06 0x88e52185f48437 0x17d2116c8570be9) (w 0x2eb42fa4239943e 0x90613b85f4847b 0x18ea132c4e10c81 0x279c2fa427789c2)) (q (w 0xa0e2708bd284fb 0x2f82147c4e11845 0x1384251429189c2 0xa8648785f4852f) (w 0x17d205fc01d017d 0x138452e42ab8b0a 0x25e04b85f4855b 0x17d215fc4e10c21)))) (q (q (q (w 0x121c2fa42c18756 0xbb625485f485cf 0x17d217ac01d0a7d 0x140c2fa42fd8c92) (w 0xc1e00e869c85ff 0x17d2184cbed0be9 0x74159430b9286 0xc4600e89a68567)) (q (w 0x17d2189cbeb0be9 0x138407e417b82f6 0xc66270838681fb 0x17d215bc2b70be9) (w 0xe7c2fa4195832a 0x31606285f48647 0x16a020c0410be9 0x129c2fa405b89c2))) (q (q (w 0x2062708080864b 0x17d201ec03d0be9 0x6c42fa42298452 0xcae00e85d88363) (w 0x26a00ec01d047d 0x1384616409b89c2 0x4ae09585f4847f 0x17d2038c4e100e1)) (q (w 0x8542fa413d827a 0x5860b085f4842b 0x17d201dc03b0be9 0x1bc2fa407b80f6) (w 0xcb62d788d080df 0x621580010861 0x3fa198c40f0d01 0x1fc37243338a56))))) (q (q (q (q (w 0x14bc07f407f83c2 0x12e4232847a866b 0x1854262861a8677 0xcfe15f80fe867b) (w 0x4ea038c14b00e1 0x1212147c28f08f6 0xa3c23d81690942 0x295c09d428f891a)) (q (w 0xa3e246828f08f6 0x1c21a0c48d0be1 0x422038c14b0cae 0x6dc15843458146) (w 0x974229434794c2 0xd26246810a84bb 0x3fa056c0ad0211 0xafc01685e310c6))) (q (q (w 0x60414780b3046e 0x66c2468349096a 0x26c61a8a6e8697 0x208423289cb11e6) (w 0xd5626385e28137 0xd540f284850521 0x344108b670136 0x12dc25a82c50696)) (q (w 0x128400183490302 0x1234059819b02d2 0xcfa04dc341051e 0x63413a8071068e) (w 0x63c25a828f0166 0x7960cd848d0136 0x184c2868607107d 0xafc1a081e5098a)))) (q (q (q (w 0x117413a8071068e 0xa3c059818d04ba 0x123404d818f096a 0x97426982bb0336) (w 0x12d414780b3031a 0x123404d818f04de 0x2c1a038c02d0336 0x4f45b3829300aa)) (q (w 0x48c0c5818f0926 0x26e0cd848d096a 0x15a420384850d6d 0x79438880fe83cb) (w 0xb424681690942 0xc8a04dc0710136 0x2d9a0f2c3130876 0xcbc0c5826d0626))) (q (q (w 0x66c25a809b096e 0x97624680710246 0x55c58c84d30a89 0x2240c7800304ba) (w 0x62c1368b6703ca 0x26c25b832f0246 0x1234038819b096a 0xb434680fe80e3)) (q (w 0x6f432b8bf50137 0xb1441a82f104ea 0x63c091818d069e 0xca43ac835b0ca6) (w 0x66c25b85770592 0x720abc48d00e2 0x9942e685ed07fe 0x1b1c5b383450246)))))) (q (q (q (q (q (w 0x2cc0ab824d068e 0x2413c812304de 0x20d40c7818d0372 0xca419b8653069e) (w 0x15dc3f984b706b6 0x12d4038819b091a 0x3ea00ec48d0336 0x1b41a140718942)) (q (w 0x55e1f381fa81f7 0x62e0908a7f0bc1 0x27ac201835d077d 0x20c5c1210316) (w 0x48434489cd14ca 0xf944f540018822 0x9764888906849b 0xcd20bbc17711f5))) (q (q (w 0x259409a426d805a 0xaa405982f2851f 0x60c05989088523 0x2aa149c1bf0386) (w 0x8ac35942c58592 0x4a407f42f3857a 0x132c197c02d0647 0x17bc04a8b5d0bc6)) (q (w 0x190c00980f2866b 0xd84169433f8012 0xb342f8802d06a2 0xdd42f682d10752) (w 0xcd43218129016a 0x20c419f83a485a3 0x2541ba80b505a2 0xe92168c1290bda)))) (q (q (q (w 0x32c19f80130d9a 0x17b41ba80b51062 0xd8407a40cb812a 0xb4e01685e304d2) (w 0x1c2c02188a706a5 0xb34169404396ba 0x32c32180430752 0x2542f6841105a2)) (q (w 0x2b62021c0b506ea 0x2e0449c80410262 0x10c62086cd008e 0x104416880cb0182) (w 0xa7c0204043812a 0x104c3978847006e 0xb4612080fe8197 0x104c14f802f1625))) (q (q (w 0xb406582d0853f 0xa7c20980f9130e 0xebc04a87b90012 0x17cc25e83330086) (w 0x3e44c385ef053e 0x1ee40048413005a 0x32e04a8043075e 0xa6214fc4130851)) (q (w 0x27c0c48ab301c6 0x1e4c2f9829f06c6 0xb4065838f071a 0x1ee4061800d0bd2) (w 0x10e04a8043075e 0xb42065c41106a5 0xc6c00b83030c12 0x4400180cb0592))))) (q (q (q (q (w 0x3841c280d10032 0x1e4c0168043012a 0x34604a8abf1402 0x104c44b809516b9) (w 0xc6a070c0d1076e 0x32a071c34d0e1a 0x104c07183590636 0x19c1b186968197)) (q (w 0x38406580110192 0xebc2098043012a 0x28ea065c0d1076e 0x99c0e240e1812a) (w 0x38e20983530826 0x99e5288a671411 0x38c1338bf50655 0xddc07c836101a6))) (q (q (w 0x32c070835106a6 0x104c021802d0a26 0x3d2065c0d1076e 0x3e41b080d3057e) (w 0xedc134802d0bc6 0x34420980430196 0x32c1db826881c3 0x34a071c0d10826)) (q (w 0x38407180f90632 0x28ba070c09501a2 0xe3c14583dd057e 0x3e41b089ad01a6) (w 0x18c4ff835106ba 0xc06480e1034e 0x34420983b70196 0x17a2021c0950086)))) (q (q (q (w 0x10ec04740638a7a 0x143441f408f813a 0x32e0fb80528193 0x17b2068c4bb0275) (w 0x44a069c02d02fe 0x23c046400f801e 0x220c0218844811f 0x1eba071c3d701c3)) (q (w 0xf3c33a411385ca 0x69e20882e301c2 0x41c084811b04bd 0x8ac0cb829c820f) (w 0x634095891a832f 0x1f7442941f78322 0x304a0a8ca4d02a2 0x41c20c89eb07d2))) (q (q (w 0x3409581970076 0x5e4401857902a2 0xd411c8385044e 0x7e40018007007e) (w 0x52c0c840358dd2 0x27ac01d403f8256 0xb2c3e88339020f 0x66c0cc893d08d6)) (q (w 0xfc012818d025e 0x504176412f91b6 0x88c139826b025e 0xc7411c838502f2) (w 0xd401f85790dd2 0x241409a412f91b6 0x25e04b82ff02ba 0xce44f582bb0075)))))))) (q (q (q (q (q (q (w 0x3fa0a8c0250596 0x148444284b90d76 0x25c0c781330336 0x4bc00281f70282) (w 0x15e4012802d007e 0x7e446d86e9006a 0x5e41da82ca806b 0xbd201fc403082a)) (q (w 0xea04bc5e50a6a 0x4be0bd841905e6 0x39c04a8243012d 0x17b420881cb070a) (w 0x25646d817b081e 0x94c0ae803f025d 0x54201fc1cb012a 0xd45f881991232))) (q (q (w 0x1ec207821d1736 0x27ac56a4035826a 0xea04bc9190546 0x39e20c89eb057a) (w 0x1c9c228801b0161 0x25c0738ad708d6 0x4d403d8411081e 0x1054429817b044e)) (q (w 0x104418b8223006a 0x214c0bd8253044e 0x72c04a8179082a 0x41a00dc03f11b6) (w 0x5e400d800d076a 0x6e0e58415012a 0xd609185530165 0x7d201fcaef108d)))) (q (q (q (w 0x7a04ac80d033a 0x8443584097881e 0x44400f809e8163 0x39e04f85e8803f) (w 0x41e01686830645 0xb4208801501fd 0x103c0948015881e 0x5144a9845881ff)) (q (w 0x14d400a412f88da 0x104409785e50bda 0x4ea00ac0ff081e 0x3fe00a88db0b4a) (w 0x5065db81b50bf1 0x236c0a080ff0bd9 0x94208840f002a 0x3fe2198826802b))) (q (q (w 0xb9a0a0c31f0595 0xb8c4dc4145972e 0x576265813a82a3 0x58c4f98159010d) (w 0xb41044087805a 0x58e016817e82b3 0x12e20bcc02d1325 0x7ca0bfc5f911b6)) (q (w 0x298c215418d849a 0x46c0c6818f885e 0x6462088a18831b 0x6b20cbc10b0af1) (w 0xb415a4199805a 0x67601682348337 0x1fba0d6c02d0475 0xb43aa41cb805a))))) (q (q (q (q (w 0x50e016814283e7 0x82a0fac02d0ee1 0xb43b441f7805a 0x82e01682548413) (w 0xaca108c02d0ad9 0xb4188421d805a 0x89e01689808447 0x3d2115c02d0659)) (q (w 0xb419940f5805a 0xb601680de846b 0x312058c0b105f9 0x48c09540c58826) (w 0x48e207818a81bf 0xca095c41115b1 0x4cc03740338266 0x62e5c68b0a80df))) (q (q (w 0x28ba064c2650191 0xf0453742398da6 0xa6c04981108477 0x13642e64093821a) (w 0x9b42f242438bd2 0x88e11185f0849b 0x4ea129c0530bcd 0x2f44634255899a)) (q (w 0x280205ec40f0876 0x67e0fd819f10a2 0x4ea12fc14b1045 0x21460942658a62) (w 0x4ea042c049023e 0x104436682678daa 0x39c0e54273881e 0x178c3218a0f0532)))) (q (q (q (w 0x17dc14484cd1166 0x3431885e90bd6 0x9cc5a684110006 0x2d41194273829e) (w 0x236c2f188b30cf6 0x103c2f6833d099a 0x4ec13984110c2a 0x8ce20782730d96)) (q (w 0x4ea139c4c90275 0x1c3c09d428b976e 0x8cc1988411053b 0xec08d80e48467) (w 0x91c33d823f112a 0x24e406083e71116 0x8cc002800d12ce 0x104414585e281cb))) (q (q (w 0x4ea11fc6791166 0x6422c8bdd0bf6 0x91e119823f002e 0xa3c46d8be30c2d) (w 0x1164123876b1582 0x2d3420785ed0006 0x5c00c80b50466 0x1c3c497423f847e)) (q (w 0x412123c411001a 0x15944458415044a 0x2f5437e86690c2e 0x8fc12341058466) (w 0x8404a8c12847f 0x1408f80850092 0x2a0403240058266 0x236c15b80050b6e)))))) (q (q (q (q (q (w 0x3945ea8411004a 0x14b400a800d0076 0x8cc20785ed047e 0x2d340018ac10bc6) (w 0x140828134800b 0xec00a8129029e 0x17b4006823f0a5a 0x342f48233081e)) (q (w 0x310412a8bdc800b 0x2cc22d4021881e 0x1960a7801904c6 0x9241038af90071) (w 0x178c1498c4100ca 0x1420784110042 0x53c10b4021829e 0x17b2010c021000a))) (q (q (w 0x5c10b80b50102 0x10440108005081e 0xa9c26e85f2802f 0x5a42448199038e) (w 0xec05881370876 0x94006817d01be 0x845db8005081e 0x4ea00bc0170822)) (q (w 0x2edc00b803984ee 0x5e010840f0822 0x1421d803901bd 0x84208847b081e) (w 0x19dc0b2819480cb 0x178c0a48065158e 0x10440028021002e 0x4433c40038006)))) (q (q (q (w 0x460018304800b 0x70c0e3889f0bcd 0x73c0a480050cee 0x283c3488266802f) (w 0xc006801701ce 0x17b429680c10032 0x5240028679018e 0x132411a40058022)) (q (w 0x5e52585e28023 0x1b54266804f0bc5 0x72a00cc5eb0e22 0x3a448240218512) (w 0x19617c8968809f 0x17602e80890119 0x1732040c6d10275 0x19415e40859892))) (q (q (w 0x1960868537021e 0xf543d780370fd1 0x193401b4095881e 0x43420780950856) (w 0x100c0f883be812b 0x43420782c113d6 0x30604a810f0246 0x17dc2948b890275)) (q (w 0x304215892b07ae 0x178c04a810f0246 0x1794086840f00ca 0x7c41604065801a) (w 0x10bc091809593d6 0x30620783d90856 0x103c1ec816b0855 0x19608680650182))))) (q (q (q (w 0x84a060c1370359 0x10aa025c04b0376 0x103c3d7818f012a 0x31e1448300812b) (w 0x17a2072c40f0789 0x1cbc09d410580ca 0x23e098808e821f 0x1e7416d80430775)) (q (w 0x1842f14043881e 0x17ac00885ee80c3 0x17dc29282728023 0x178a0a4c5eb0bde) (w 0x276414d414f83c6 0x103c00f818d07b2 0x5960828065021a 0x1d3436a813f0499))) (q (w 0x7c1ec842b0582 0x4342078065020a 0x10bc3e5809502ca 0x434207801f07b2) (w 0x70200fc10500ca 0x1960f0834705b2 0x2cc23d893110b1 0x4ac411081e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9187410899945309577360),(1,14966775943),(2,129204898619527),(6,1581239),(7,842269348055228449),(8,15436726387),(9,136903090692231),(10,136904164319346),(11,127005875159086),(12,137452779315311),(13,9224412492628479418482),(14,16846266539),(15,1761313),(16,544971292999614496),(17,134697758580828),(18,1827025),(19,1085496714558021798),(20,63229301055543),(21,1085489570752503961),(22,16643940462),(23,16175046856),(25,66498742295524109997809816),(26,16846184635),(27,1810632),(28,126458199433326),(29,122608432676978),(30,1085494518622118002),(31,1121517267924451473),(32,131956227367026),(33,118761685901513),(34,8154384220769223819403),(35,136905372786841),(37,66498484059114329546637457),(39,1004405533187612699),(41,7919747131),(42,100617462112370),(43,132504104542361),(44,9187482954240879911051),(45,14832697459),(46,9224493548622859886706),(47,999913480378310791),(48,113809185431598),(49,1116998272918454304),(50,616566985978867840576239706287),(52,113259563843727),(53,544751652661722347974299893793),(54,117659959230487),(55,9039963064638209630322),(56,15905751100),(57,8634008573885799587975),(60,7919771727),(61,1004406633303220338),(62,4169428079254035619857),(63,1121528813870129327),(64,16643899447),(65,56826192049474558835769484),(66,85770028081211),(67,282269976215510471314017435680),(68,136905640812658),(69,1080969476168613920),(70,1126034061355532402),(71,9187514493733734596722),(73,932350687727288353),(74,8892384613399123615855),(75,14429692049),(77,15705358454),(78,16846250098),(79,83572547919905),(80,8560329705973458714759),(82,134150687203443),(83,129208120270962),(85,136355885252723),(86,66498779238556251163148428),(87,16107094119),(88,842273747042017394),(89,15705333875),(93,963834099649699895),(94,70730536237639808068935794),(95,16644964582),(96,752166012648308758),(98,8523364149785433104498),(99,544998781192986679),(100,9150548897408366739512),(101,132498533605431),(102,63227824889926),(103,4169446089253156413457),(104,7919771755),(105,14362198071),(107,117112149532786),(108,1125997770021953587),(109,73752481730196617297141913),(111,1017931176080760946),(112,127008090284239),(113,136904701567183),(114,118211594469526),(115,105563317993505),(117,1035876298645954582),(119,1121518363744641169),(121,136349643120727),(122,16107094063),(123,7785513052),(124,14228791503),(125,64684246648829265239007311),(126,136904768389235),(127,8597205120342633013318),(128,7785381948),(129,15436013623),(131,131957100691670),(133,138004414283891),(135,16644882542),(136,105563586494497),(137,8670969633072207225030),(138,1085489569477435545),(139,9187410899393808179233),(140,132504104468526),(142,85765933981738),(145,118211393101981),(148,15436791927),(149,120960776306895),(150,222104838832168),(151,9187518997882849386665),(152,136905641074802),(157,966766),(158,1085494516071653490),(160,14228717645),(161,7919722575),(162,6899906534668695027826),(163,1121528813870227632),(164,16644882638),(167,132503030603822),(168,74962256293718162717466831),(169,136901748514982),(170,132505044123808),(171,136901345615986),(172,7718396007),(173,136352328237113),(174,7919689775),(175,100617327632498),(176,75264524642104469267742834),(177,7382687799),(179,869290946961080477),(183,1058448728715903022),(184,1040437628204556334),(185,10469466162),(187,932341891634405515),(188,544971293066715168),(189,1099002568859426930),(191,131955220693103),(196,131954281414705),(197,1121528813265879197),(198,122059683504281),(200,120960171901073),(203,128657760141427),(205,35738154827808),(206,531455546046693414),(207,9224493550822017638514),(209,1121528813870293106),(210,1058473471284658290),(211,127008023109774),(212,544999332425162777),(214,531454995955236886),(215,4464630040823593394231),(216,1058472920589369458),(217,1085489566725644433),(218,1121528812326428718),(230,864756555235934240),(231,1499200),(232,1121528814138876111),(233,1004408832326492333),(236,824258249356419210),(237,1040455772629491847),(239,1126024165952209010),(242,9187564044872695849074),(243,131957100331126),(244,1121528812594897041),(245,64878770184251),(246,7248240669),(247,132503232192657),(249,8121114734),(250,72846488431799445993488416),(251,7718420567),(252,9224471039423031181426),(253,136903694655602),(254,63229301415995),(257,1121514518608420979),(258,75264487744112722489966707),(260,544983387358937113),(261,8121098343),(263,75263786691263530299261072),(264,8523219982912391184416),(266,8892366592403075424370),(268,9150639005689361801330),(269,1121511768487010418),(270,8670811983985437507616),(271,1085489569947058336),(272,2393609090270566769515741852090374),(273,15704440879),(275,7919771695),(276,75566202618106577855594610),(277,58034859457020327440465934),(278,9224493557419087405170),(282,7718420583),(283,75264524655623515695136942),(284,1117024664688263350),(285,9187523502031762809013),(286,13825359983),(288,16107061359),(289,864776897945788448),(293,105565598974000),(297,12483215470),(299,8892371099300633370793),(302,1085497268072366281),(303,9187564043223428407471),(305,1058448728514551943),(306,7382818903),(308,8191291231262276436107),(310,7718420535),(318,1058472919582482546),(320,14362787950),(321,136354877857907),(328,72846303991427043289276531),(330,995409880751014030),(331,837770147750289523),(332,136349642924089),(333,105563586428961),(334,15436726390),(336,136903627808882),(338,544971292731113504),(340,72846451641945226757922985),(341,69823399115042269267411058),(342,1040433780786274419),(343,8634076139426088837262),(344,9187564044875917033643),(347,1121528813869965426),(348,16108044406),(351,136351656632435),(352,121510464962674),(353,222656742391880),(354,136355885195379),(363,26297235985448724523532298),(367,1121517817747308744),(368,1085494515534741673),(372,1040455773166362759),(373,1085494518286573775),(375,136905372786903),(379,126457662332999),(380,106114617516192),(381,16711819465),(386,15772401778),(387,292766415130460189),(388,136904768397426),(389,1004418178309595250),(390,517962341498150937),(393,1121528813870030962),(400,544998782669357081),(402,118209782112370),(407,15436791918),(413,1121524965713756271),(414,1053955574985515066),(418,66497856869814173953056908),(427,328071086316457622012584443162955135328399),(431,1121528814205788361),(437,16174973137),(439,1085494517279613073),(446,4243142982560129671193),(465,531473140380483654),(466,531473140380483606),(467,531473140380385302),(468,531472590289027094),(470,3837386685927263756335),(474,136904701575369),(478,127005875388591),(488,136903762043084),(504,6174687306),(517,58829173923866),(526,9150666050928706699302),(546,8634116679520457720015),(551,114363102478478),(570,1116998272919207993),(572,4787230567801684267853193982386351),(576,15503081578),(585,1085468127255666827),(604,131957100494959),(609,648580473110880288),(631,72846414644858892733243558),(648,1080981022584717456),(693,8892393607393635164192),(695,128649035137103),(696,72544220182542367950495883),(698,1116998272918446112),(704,59379802447931),(707,1035945575864754264),(711,102816619585650),(718,1053955575388168256),(720,88515048595504),(730,842273747645841542),(741,83568722632727),(746,8597218666330316988586),(764,131956832059503),(768,869297543963803801),(770,70729023460508926341406892),(791,16644751470),(792,16644825198),(798,1126006022265495725),(803,132504104697902),(805,132504104607790),(807,72844680538322124993282214),(809,999913480378474635),(813,8634076139426289926282),(816,3800470679781707800623),(822,1085463728873414795),(830,16108044397),(831,129204092354606),(832,136354878636151),(833,131957100691567),(838,15705358447),(845,122059280818321),(850,1044962122311065775),(851,132505648357536),(856,102814874558598),(860,132504104591520),(861,14362787959),(867,1085496168560328873),(870,16644751479),(872,16643973175),(874,16107815023),(879,842269349062525062),(880,74962256293718160435380270),(884,2048207),(892,67103057766500568564629638),(894,103916131229862),(899,16108044399),(903,15436726383),(904,15705161839),(905,1053928081825734717),(908,131957099610191),(909,136904835711087),(913,8191327264458348617875),(915,8228090128972100378763),(919,16644882551),(923,67103057766454933328691287),(932,1085496168627437740),(939,16643956851),(942,69521425946094037854437510),(951,1080943079768678432),(955,132505379938511),(961,1121517817142968477),(966,4726370957172189611122971573862534),(969,132505916866767),(983,14564384972),(985,16711885004),(990,136904768684149),(994,132505044336838),(997,122060287877280),(1002,64878769872943),(1003,122059280875676),(1005,10403111055),(1008,118209782145162),(1020,1121528813870252208),(1027,96768432914478),(1030,515043509127709532471063355532),(1032,67103057766500568564818064),(1036,16712007833),(1040,1085494518957400233),(1046,127005875372078),(1056,9187564045425672847533),(1068,8560329705974331457736),(1073,128656685785135),(1080,122610110701756),(1088,1085489569477165209),(1090,1121528814205984976),(1099,8634076139426088599690),(1102,7084252352374509142076),(1103,35738087718944),(1105,62129588420687),(1109,1085496168627699915),(1114,1085489570752209041),(1118,9187577554025263325362),(1119,9187564044875917402320),(1124,1121528813870244013),(1126,1022381994384711762),(1127,121509860958346),(1129,8892389088408227872910),(1132,66528171532317),(1133,15772475506),(1135,1117024664621359272),(1151,15771574391),(1154,1004405533187612826),(1161,1085495067505336465),(1163,869289297358094493),(1168,1085489570752659616),(1170,15772401851),(1171,8855495625551522644155),(1172,1058452027854921882),(1173,132505916858528),(1180,16712106137),(1182,8560329705972183711912),(1183,9224457533572756660429),(1184,9187564032779745624237),(1187,136905372786904),(1188,136905372664009),(1197,842273747646120104),(1198,1040434330542112918),(1210,132506050601113),(1211,35738087784480),(1217,113809252556943),(1221,1040445325121503367),(1223,63776036978717),(1231,1121528813870309583),(1237,8892267498365449994400),(1240,1040455772629557383),(1249,128106460790951),(1253,1121528813870399686),(1262,355820107844632593),(1269,14832697501),(1270,999917878492332189),(1271,1126002723327918234),(1286,1121528814138884313),(1289,8892389111500186714283),(1291,8634098644228005576842),(1293,1116998272918356000),(1297,70427603630808318149271692),(1301,106115557187752),(1303,131957100380278),(1307,544971292999606304),(1317,127005875363990),(1320,1040455773166624934),(1328,1121528813870399654),(1335,1121523862846480534),(1340,1121528814205796553),(1342,1121515068162900149),(1344,113259361722383),(1350,999917878760439953),(1352,9224218816400871252141),(1382,106115422920864),(1392,1826902),(1398,1130531065322496166),(1401,100617260572810),(1404,132503232192687),(1408,106114214731921),(1413,1121528813266370720),(1417,1085489570752692436),(1418,122060555886737),(1419,508942495980576800),(1422,63227824889878),(1426,74962256293718160435437736),(1432,63227757674522),(1433,4058576456583313965070),(1444,8523413690482456576143),(1454,113811198722191),(1458,1121518366966251680),(1460,1121518366965891229),(1470,132506722099376),(1476,131955220668463),(1483,103916399558813),(1486,69823804974949733793915014),(1489,792727003308638254),(1490,15704383535),(1493,927827290380312637),(1499,126457662529583),(1510,13825335343),(1518,1826894),(1523,9187564043226314358990),(1530,126456051982451),(1532,1040455771689918624),(1534,74961592134360418762358936),(1537,106115422855328),(1548,72846414748457629229113520),(1560,1085496168560468137),(1561,14899699826),(1567,1040455771018895529),(1568,14362271859),(1573,15435948079),(1575,136905372819687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521792 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x178a02cc0590b69 0x5d42f1410583ae 0x4c40a082c2827f 0x152c2a3812d08d6) (w 0x4b64bb825b04b2 0x3ce20780f30bd9 0x17b2098c1f715c1 0x1c6c2a5414183ee)) (q (w 0x1044079813102cb 0x4b42f44169878e 0x7ec09a8193001a 0x179c207832f002a) (w 0x4b435d8052825b 0xf2c1e3840f0bce 0x5a40798ae10792 0x4d43588904825b))) (q (q (w 0xc0fd858f0076 0x12020b5c015001a 0x103c0b586bb0286 0x3620bac4110bd6) (w 0x19840d680d983fe 0x5ac140417d8272 0xf1c20780f3025a 0x8f2096c5bb02d2)) (q (w 0x17da0c7c1690822 0x64e20785ed079a 0x4d40f480410275 0x5400681fb01ce) (w 0xdc163819302d2 0x63c096810d0862 0x63c14083c7004a 0x236c2b74041881e)))) (q (q (q (w 0x5a41d085310b8a 0x10c41fc840f0bda 0x940c7812d021a 0x104402085c3078e) (w 0x6560c780530327 0x171c21988a30b91 0x15dc46d801b02c2 0x94096810d0862)) (q (w 0x5420885c3078e 0x63c020816901e6 0x2a440ea80e68333 0x178c09a807b0c7a) (w 0xea41ba817d0436 0x17940cc85c505aa 0x6542df816b00da 0x170c07980150326))) (q (q (w 0x63c09685ed0082 0x15dc1e3841102d2 0x1ee58e8041881e 0xc82079c21d0bcd) (w 0x342f4812d8532 0x5a657085f70bca 0x5ae208823d0275 0x103c0b488db0d02)) (q (w 0x104570830d02d3 0x104411e816282fb 0x58e570816902fa 0x104075c0eb0bd5) (w 0x103c03685ed0822 0x17dc38881f282d3 0x5aa0b1c1630822 0x58c57085f70a4e))))) (q (q (q (q (w 0x67c09a41638b76 0x5f600a840f0aee 0x22411680551179 0x67a02ac577026a) (w 0x12e20c7c40f0aee 0x256208833b012a 0x25742f98b170bcd 0x29bc52584650bc6)) (q (w 0x10458e80b500da 0x4cc20785ed02c6 0x4d40278b30816b 0xc097822100b2) (w 0x2dc03680b9059e 0x1041bc8b1d0746 0x31042f6844102c6 0x4d2027c5eb081e))) (q (q (w 0x178c1488af91082 0x4c438886d5099a 0x58c20785eb016a 0xe402cc5e90822) (w 0x104402c870f081e 0x58c0c782808073 0xa241084059881e 0x17b435d81cd016b)) (q (w 0x17cc06885f30bd2 0x120402c8135056e 0x58c01c8015081e 0xcbc01cc039047a) (w 0x3ec2f54059881e 0x103c2f680410bde 0xe4387805881a3 0x13c2f340398822)))) (q (q (q (w 0xb5c3d980ed0096 0xfe41fe83fb0862 0x88459883f101d2 0x10442f580cd059e) (w 0x39c05b80b9004a 0x14b41bc8b1d0222 0x17b408681630082 0x12e01c8441081e)) (q (w 0x151c112841500d5 0x86c185805d011a 0x1b429a83a506ea 0x4d402a80890bca) (w 0x103c2f680410aee 0x2032027c163002a 0x10c41f183df0066 0xed44f540338092))) (q (q (w 0x940278033082a 0xe4086811101ce 0x12e0b1804b002a 0x59438d8a0d0da9) (w 0x402027c0950822 0xfe420a8a230f7a 0x1240198289038e 0x51409a85e70496)) (q (w 0x17a42c38015031e 0x39c00180eb01aa 0x9420881690222 0x17b408681630082) (w 0xce0258039081e 0x103c036807b0bd9 0x21c201cc033001a 0x116a024c1fb0616)))))) (q (q (q (q (q (w 0x15dc21980d90182 0xadc5ee85e50e32 0xb341ba8049026a 0x236c35d83a7074a) (w 0x103c03685ed0082 0xe400a8033001a 0x3420880d102c6 0x2c92019c5bb0066)) (q (w 0x5642f74039855a 0x11e023815a8083 0x104420780031739 0x2b841bc8569119a) (w 0x13342f1804f0eae 0x4c4208870f0bd6 0x11c51b80f28093 0x1c3c01980490bca))) (q (q (w 0x17dc36a87110bd2 0x17ac26685e3009e 0x20a023c1310822 0xef414d87db0062) (w 0x61433686fd038a 0xcc0ec814b1496 0x2c06e4031821a 0x1ac40a68263038a)) (q (w 0x19fc00789ef0152 0xc42f281af0bce 0xaa409a8047021a 0x13c26685f70bc6) (w 0x6438885eb0daa 0x4c4570870f0bd2 0xcc20785770822 0xcc09386b88017)))) (q (q (q (w 0x183c25e860a801f 0x9402b89aa8033 0x2c018c033024e 0x12605785ee808f) (w 0x12e019850b0149 0x342f2840f0175 0x17ba027c04b0016 0x2fe42f185ad00fa)) (q (w 0x300c09a82f91602 0x11c2f984e50866 0x12c02785e7159a 0x104409385eb06f2) (w 0x103c00585ed0a5a 0x56c4bb400b8066 0x1b3409e8a2e808f 0x12e00588db081e))) (q (q (w 0x12c027c5750bcd 0x5b40e480868097 0x120402ac289113e 0x178c2f482310bce) (w 0x12e027800b0096 0x150c285867d01ed 0x100420182cb08d6 0x54218816107f2)) (q (w 0x9446d804b07ce 0xcc005803b0236 0x12c094816a8097 0x1aea025c00b081e) (w 0x2eda027c00d081e 0x3c2f1886311b6 0x3e208800b02fe 0x4ea02bc8190839))))) (q (q (q (q (w 0x12c027800f801e 0x5140be82188097 0xc2c786b1120a 0x2bca001c00b11b6) (w 0x163c058843b030e 0x2c019840f01be 0xbe40e98600809f 0x13a02cc033024e)) (q (w 0xf9c0ba40038006 0x9840e6813a809f 0x104420785ed047a 0x237a02ec04b0016) (w 0x2fe4218893d07ce 0x236c38c84330036 0x1642f580250aee 0xcc0938acd0062))) (q (q (w 0x2c02e800d0096 0x117402b401b8822 0x6c2f783ad0272 0x179456685e30062) (w 0x174006812700b2 0x103c02585ed0bd6 0x18c200dc4110066 0xc6208800b047a)) (q (w 0x236c45f867d0b01 0x10c41fc85e90016 0x94019803107ce 0x150a025c01b021a) (w 0x142c0fc805781fe 0x17bc17b81290202 0x17b42bb82890096 0x17a4208823d081e)))) (q (q (q (w 0xf9c218840107f2 0x43401280330062 0x12e005803b0036 0x179c019804f0061) (w 0x29e2027c00b0096 0x55c09a89410342 0x2c01d8401002a 0xc41f38431006e)) (q (w 0x6c08680250066 0x249c037805680b3 0x1c9c4678403026a 0xf9c2188157002a) (w 0x43401280330062 0x12c2f380030d76 0x17bc005823d0076 0x6c2f6804f05ee))) (q (q (w 0xe02c8411081e 0x10ec2f8802302f5 0x13c02c85f30006 0xc41f3843107f2) (w 0x434012800b0066 0x14d400740038036 0x17b4001800d0bca 0x2e1828003881e)) (q (w 0xc1b08357034d 0x3c2228920801f 0xc1b082eb079e 0x8a413e8134801f) (w 0x2740538007062a 0xb7423381a4800f 0x240af81df0596 0x24fc0d880e1000e))))))) (q (q (q (q (q (q (w 0x29c04e88211362 0x1f8405e8244800f 0x9a450b807500ce 0x69c007892b1832) (w 0x314171800706c2 0x15aa003c003007a 0x3e286828900e2 0x5630a80790c39)) (q (w 0xc07082e30225 0x8e0a880e08037 0x178a012c0030af1 0x12ec32a40318072) (w 0x4f42f140338ca2 0xce51b80328073 0x4340c6819101cd 0xc45a403b8006))) (q (q (w 0x12e0018974807b 0x2522027c0730bc5 0x9942f6405787b6 0x409080ee80b3) (w 0xc0cb40018006 0x2cc032823680bb 0x7c0694065801a 0x2df450985d480cf)) (q (w 0xc1b0800d03c2 0x1b6266811880d7 0xae2037c0cb0bcd 0x1b4412940718a5e) (w 0x1d6001842880e7 0x1be203cc0030859 0xc619407b8006 0x20e001881080fb)))) (q (q (q (w 0x1cda043c0030f95 0xc4f640898006 0x2560018924811b 0x1f5a04ec0031625) (w 0xc32d40a58006 0x2a6001878c814f 0x2202058c0030eb9 0xc58a40b78006)) (q (w 0x2ee0018b688173 0x11e205ec00317f9 0xc2b840c18006 0x3460018652818b) (w 0x225a069c0030d35 0xc39140d58006 0x3760018a8c81b3 0x3ba06fc0030229))) (q (q (w 0xc58540eb8006 0x17e001805e81db 0xaba015c0030055 0xc0d940ef8006) (w 0x3de001821e81e7 0x62a07dc00316c9 0xc0c640ff8006 0x2cc03f82368007)) (q (w 0x7ac2f74101801a 0x44e08185e70be6 0xda08ac1030135 0x29607f80ed014a) (w 0x14c265806b0bc5 0x1ae2f785e70206 0x179c035870f00a5 0x44c076c1150206))))) (q (q (q (q (w 0x16ec0d485ec8237 0x21436a80030246 0x17dc2f3875703e6 0x79c08d812391b6) (w 0x60c2f141298da2 0x4c60a685e2825f 0x178a099c1bf0bc5 0x7742f141398386)) (q (w 0x5160c085e2827b 0x178a0a5c14b0bc5 0x6e42f1414d837a 0x55e0db85e282a3) (w 0x20a03dc1ab00f5 0x2be42f140838356 0x56e5ae85e282b3 0x178a054c0a90bc5))) (q (q (w 0x3042f141618d4a 0x58e0b385e28183 0x178a062c0c50bc5 0x13bc2f141658926) (w 0x5a617485e282cf 0x178a0b5c36f0bc5 0xb842f1417591a6 0x5f64c585e282f7)) (q (w 0x178a0bfc6050bc5 0x193c2f14181877a 0x61612b85e28307 0x8aa013c0270bc5) (w 0x1b7c2f141878356 0x6360ed85e28317 0x178a0bbc1770bc5 0x24c2f1407f80fe)))) (q (q (q (w 0x63e12f85e28127 0x1a002c0050bc5 0xa5c2f140078356 0x64e17c85e28323) (w 0x2a0cac01f0bd9 0xa02029c05317ea 0x46c006812901c6 0x2a065c5e70196)) (q (w 0x58c48b412984da 0x3ac2d680cf0326 0x17cc2f881ed0b9a 0x7b42e640cf8cfa) (w 0x17ac33e80cf0242 0x1cc09480cb0bce 0xadc18481348197 0x30c408080cf88ca))) (q (q (w 0x1cc09480cb01da 0x48c000817280e7 0x1b5425e82010bde 0x179c2f982410e0e) (w 0x16ea000c073001a 0x1e40d48037016e 0x400d83610bda 0x6c03685ea8037)) (q (w 0x21200dc00100e6 0x1d5c08d801b0242 0x17b200dc5f70bce 0x1e4c10483290f5e) (w 0x270c01785bb0f8a 0x59c2338127026e 0x192c26e84df02aa 0x17c438884c706c2)))))) (q (q (q (q (q (w 0x4039800d0d1a 0x236c035823c80db 0x1cc2fb806d0036 0x7445e6401b8002) (w 0x194388406b80fe 0x3b40358c31019e 0x179403980010036 0x40c0574001801a)) (q (w 0x28dc2f3401b8bde 0x17ba032c0010bd2 0x53c04f406b8416 0x1c3c04981550096) (w 0x17a403585f30276 0x40818065021a 0x19608185ef02ba 0x17da035c29500f1))) (q (q (w 0x93c1be406580ca 0x1ce58b85f280db 0xea03fc11f01d5 0x137201dc10d0f06) (w 0x12ac1ad830f0182 0x1e4c4a482de810b 0x19400d80850f66 0x196625813a8037)) (q (w 0x17a200dc01b0206 0x1c3c01440af8002 0x6e005801b0bce 0x17a42f380c70bed) (w 0x8c402340b78002 0x5ac05e40478bd2 0x7c086809f06e2 0x2261fc8088817b)))) (q (q (q (w 0x2de00d80b711b5 0x1b42dd800302e5 0x2dc07185ed015e 0xe2f382010036) (w 0x52036c03b0125 0xa200ac0030a5e 0x313c00180150daa 0x4ea001c01b016e)) (q (w 0xc0054015979a 0x6e02085f08007 0x1202014c00300b9 0x4ec08980290976) (w 0xcc04040418be6 0xce00180af0bce 0xb0405780b90edd 0x17b42f3810301c6))) (q (q (w 0xcc01480410a6a 0x16ec12789768053 0x19c05785e70052 0x452014c0030e0e) (w 0x4144a040338006 0xdc40a780f68083 0x206025829a80cf 0x11a037c06f0051)) (q (w 0x24a023c5e70002 0x17a405e87110096 0x1bc00080330052 0xc5d280470006) (w 0x172c1d3404780de 0x267c2f6806f0ad2 0x22fc03a83e7078e 0x119445587c5059a))))) (q (q (q (q (w 0x11c019802906c2 0xbbc5f340758006 0x168403c40938166 0x1d241b581c7117e) (w 0xcf404982b70346 0x11c23280750b3a 0xc014803300de 0x5dc0bf40038002)) (q (w 0x180c00c80528053 0xa0c02440198006 0x80c06c82048067 0x2a42a5404787ae) (w 0x2c418784950f66 0x3140028009008e 0x1600c8033004a 0x400280610115))) (q (q (w 0x1b405f40058016 0x1792002c001000a 0x42c37440198006 0x1cbc15c4033800a) (w 0x3440224047800a 0x2409580f90596 0xf5c19282a10086 0x640198005009e)) (q (w 0x29c1784043808e 0x10c197404581aa 0x56a021c0050d06 0x140218107064a) (w 0x4e2002c0190066 0x66c0e3818900c2 0x52c00085e70512 0xce0028019039e)))) (q (q (q (w 0xc43ab83791199 0x4036800b0d9a 0xcc2f28195003e 0x18ba002c0050006) (w 0x7c000806d0e0e 0x3a002c0050066 0x17a42f3800f86c2 0xc600280010bee)) (q (w 0xce02b83d114f9 0x15142a583930595 0x125424580a906be 0x4c0ba80330162) (w 0xb2a019c025010a 0x25243c9808d041e 0x1841b087b301f6 0xc404281910066))) (q (q (w 0x17400c80050002 0x1cbc005809a8067 0x41401440438066 0xa60028165026a) (w 0x2602283250011 0x4d2022c0d7011d 0x1143bb8041036a 0x56c00581e502be)) (q (w 0x2c0f280290012 0x1401980430026 0x41442040098032 0x64453081350166) (w 0x52c0028031031e 0x1401c80190012 0xba004c0090032 0x1a9c03c809f07ca)))))))) (q (q (q (q (q (q (w 0x142f4836100ce 0x160008009021a 0x17ca004c72f00ca 0x236c47f87d5001e) (w 0x242fb85e70bd2 0xaaa007c001000a 0xd64041807b00be 0xc940d387af1306)) (q (w 0x148c36682e301c2 0x17942fb85f30faa 0x148c00386cc8027 0x17c426380130276) (w 0x17940048005001e 0x42f485f70006 0x1b341138004800f 0x222007c007003e))) (q (q (w 0xd843538079078e 0x2446d800f0be6 0x88c0038195021a 0x1c00f86cd000a) (w 0x2601d8116800f 0x8d42f7400f815e 0x179c03985e88027 0x17a2014c0050002)) (q (w 0x1c00080290012 0x2ccc028844e8013 0x51c1ad81c71156 0x132c0fe402988ca) (w 0x1542f8402f8bde 0x14001802f0016 0x2e00085e90bce 0x12dc263816d0051)))) (q (q (q (w 0x23240e888850be2 0xd842f385e90016 0x2400280070002 0x160038001001e) (w 0x17bc00285f90469 0xa84160803e800f 0x34c01b80b88013 0x142fc810e8017)) (q (w 0x2bc26185e6801f 0x16400380050012 0x17cc00780050bf2 0x2d42f340078bde) (w 0x17cc00c8007039e 0x7c3668252800f 0x2600286d5000e 0x24e405c839701b9))) (q (q (w 0x3e075811107ce 0x144417d80870595 0xa6c07380bb07ce 0x2408680050002) (w 0x434000800f000e 0x522003c0070012 0x842fb4009800a 0x5a007c2990bce)) (q (w 0x5e00185e50186 0x17a4007804b000d 0x494079400f8002 0x4ec46c823c8043) (w 0x17dc00280170d9a 0x3c2e680090bd2 0xa6418340098002 0x17342f485e70012))))) (q (q (q (q (w 0x52004c001001e 0x243978015800a 0x12040b6811c802f 0xa1c2fb80150a46) (w 0x42f385e90b9a 0x260078009002e 0x400380210101 0x19c073400f8012)) (q (w 0x3c08680070002 0x7c317400f8012 0x17ac00784cd0012 0xb0410a4009800a) (w 0x14ac002829c801f 0x141eb800f0bde 0x1c3c1978009000e 0x9c09a400f800a))) (q (q (w 0x63c0a581910166 0x1c232801902c2 0x4ec1778c40802b 0x3c0038015099a) (w 0x5600285eb0012 0x52c0ac82b10265 0x1fe200bc31311b6 0x27742d681ef06e2)) (q (w 0x1204189801702da 0x179c2f485eb002a 0xc000800f0bca 0x60048007000a) (w 0x154c0004003841a 0x1e0978000800b 0x2004c2710001 0x3c4000400f84f2)))) (q (q (q (w 0x5e13f8000802b 0x200cc27b0001 0x4fc000401f84de 0x9e0a280008043) (w 0x2014c2750001 0x1f4000402f84d6 0xce49480008063 0x201bc0950001)) (q (w 0x256c000403995da 0xfe51580008077 0x2020c6b10001 0x5bc0004043972e) (w 0x11e0a98000808b 0x2024c1830001 0x62c000404f93de 0x601a800080a3))) (q (q (w 0x9201ac03f0c8d 0x204073400f801e 0x174a029c10d00ce 0x15631486230816) (w 0x6e01b801b0061 0x1c1c02bc2bf0275 0x116018804500b3 0xa602280290049)) (q (w 0x14019804f0269 0xa400d817100b2 0x1601880370472 0x1400d8c310069) (w 0x5340774029800e 0xce00382e314a2 0xa400b828500c5 0x4e422680ee802f)))))) (q (q (q (q (q (w 0x5345a44045800e 0x1c3a484dd008a 0x36c1f540458042 0xc9c055806b013a) (w 0x135c227831b0592 0x1140a881570072 0x7400f825d0066 0x61409a8027002e)) (q (w 0x1400380b30042 0x63402880030036 0x1400d8185026a 0xce00380b30042) (w 0x227201cc13d0d8d 0xb14026404582f2 0x25c4f58345045e 0x7c00e825d0146))) (q (q (w 0x8401c8135004e 0x2cc00b816900a2 0x7e003801b000a 0x1c4c5d584c500ad) (w 0xcc00f85e9008a 0x17942fb80070052 0x17a412880c8803f 0xdac02680ac809f)) (q (w 0xf42f481f506ca 0xf602589eb08ea 0x11742fb804f0bc9 0x7412e801f10b2) (w 0x2cc002801b002e 0x5e0198029000e 0x12da00ec4670141 0x27ac01e8109066e)))) (q (q (q (w 0x8940178029004e 0x1442fb8131003a 0x2cc01c81350006 0x5c010801b000a) (w 0x50c5d54003800e 0x17940bc80178e26 0xcc2fb80030bd2 0xe00382bf0052)) (q (w 0x43400ec11900a5 0xe0028003003f 0x17a43ab898f0b99 0xa1401f8043004f) (w 0x6c002817b0032 0x5ec01a40198006 0xa6001801b000a 0x71c0ce81370265))) (q (q (w 0x17942fb8251054a 0xa40ff82bf0bd2 0x9a001c0030032 0x662f485cd051a) (w 0xc4002801f0005 0x1638381f68007 0x392007c00f0005 0x16200fc0910132)) (q (w 0x191c00c4027806e 0x5f402080250012 0xc00780270036 0x46403b89128013) (w 0x15400b80448033 0x3a400f844d0032 0x2e8c00a88070266 0x1c440fb40158036))))) (q (q (q (q (w 0x1a42f280150bda 0xc4038ba30bee 0xdc01382bf001e 0x192c50d40038012) (w 0xe0138003038e 0x1601b80050329 0xc086801d0006 0x30fc41640038062)) (q (w 0x401240098dc2 0x600d80030012 0x2cc410803b0301 0xc00080070042) (w 0x1240c040078036 0xc000814b000e 0x1792000c0310036 0xe018803700e2))) (q (q (w 0x24c4cf80cd0bd9 0x272c1668947078e 0xc01880370166 0x11a001c01b0002) (w 0x6c00080030296 0xac06f805a8003 0x14bc01b82228007 0x61a003c5e50002)) (q (w 0x11c03f81371502 0x2e24121800d0002 0x1c00085f3001a 0x260008b89005a) (w 0x272c5f3823b01f9 0x1c01b80b308ca 0x17ac266802d0012 0x8a003c0110002)))) (q (q (q (w 0xdc05980e107ae 0x17c42638141000e 0xb2004c0370002 0x17c42638007133e) (w 0x5040048001006e 0x401b85f1098e 0xdc2f884c70026 0x1600280078002)) (q (w 0x26088800b0535 0x12c2fb812d0b75 0x17a4002800901fe 0x260038195021a) (w 0x14b408680a501e9 0x60008007032a 0xe00280030011 0x1d5c00181a90b75))) (q (w 0x342f280010bee 0xc400381950012 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h15 h79 h92 h95 h109 h112 h119 h123 h126 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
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
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1248,(R u112 Z2368 112),Z4032⟩,⟨Z403,(R Z1497 u95 95),(R (R Z2721 u61 61) u181 181),Z403⟩,⟨Z718,(R u98 Z1839 98),(R Z2959 u123 123),Z718⟩,⟨Z1063,Z2106,(R u63 Z3269 63),Z1063⟩⟩,⟨⟨Z174,(R u18 Z1290 18),(R u112 Z2472 112),Z4063⟩,⟨Z488,(R Z1552 u126 126),Z2753,Z488⟩,⟨(R u112 Z819 112),(R u34 Z1910 34),(R (R Z3017 u114 114) u126 126),(R u112 Z819 112)⟩,⟨(R u82 Z1115 82),Z2173,Z3639,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2594,Z4121⟩,⟨Z546,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u63 Z2815 63),Z546⟩,⟨Z950,(R Z1983 u167 167),Z3111,Z950⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2220 u123 123),Z3925,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z336,Z1447,Z2655,Z336⟩,⟨(R Z614 u92 92),Z1782,Z2912,(R Z614 u92 92)⟩,⟨(R u82 Z1008 82),(R u112 Z2045 112),(R u63 Z3233 63),(R u82 Z1008 82)⟩,⟨Z1217,(R u112 Z2262 112),Z3959,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1264,(R u63 (R u45 Z2394 45) 63),Z4039⟩,⟨(R u65 Z434 65),(R u62 Z1504 62),Z2733,(R u65 Z434 65)⟩,⟨Z722,(R u45 Z1854 45),(R Z2964 u123 123),Z722⟩,⟨(R Z1070 u81 81),(R (R Z2116 u97 97) u109 109),Z3321,(R Z1070 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1331 82),(R (R u112 Z2482 112) u128 128),Z4074⟩,⟨Z497,(R u63 Z1566 63),(R u62 Z2768 62),Z497⟩,⟨(R u112 Z823 112),(R u98 Z1937 98),(R u63 Z3025 63),(R u112 Z823 112)⟩,⟨Z1126,(R Z2196 u171 171),Z3854,Z1126⟩⟩,⟨⟨Z287,(R (R Z1393 u95 95) u123 123),(R Z2620 u179 179),Z4155⟩,⟨(R Z559 u79 79),(R u98 Z1739 98),(R u63 Z2823 63),(R Z559 u79 79)⟩,⟨Z960,(R Z2005 u119 119),(R (R Z3121 u92 92) u123 123),Z960⟩,⟨Z1184,Z2227,Z3936,Z1184⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1471 u61 61) u157 157),Z2680,(R Z348 u79 79)⟩,⟨Z618,Z1792,(R (R Z2935 u61 61) u185 185),Z618⟩,⟨Z1023,Z2053,(R u63 Z3241 63),Z1023⟩,⟨Z1224,Z2269,(R (R Z3966 u15 15) u79 79),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1271,(R u127 (R u112 Z2416 112) 127),Z4047⟩,⟨(R u65 Z443 65),Z1528,Z2743,(R u65 Z443 65)⟩,⟨Z789,Z1882,(R u62 Z2977 62),Z789⟩,⟨(R Z1075 u81 81),(R u98 Z2154 98),Z3488,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),Z1341,(R (R u112 Z2487 112) u128 128),Z4108⟩,⟨(R Z509 u66 66),(R Z1628 u160 160),Z2795,(R Z509 u66 66)⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),(R u63 Z3035 63),(R u82 Z907 82)⟩,⟨(R Z1153 u151 151),Z2203,Z3902,(R Z1153 u151 151)⟩⟩,⟨⟨Z300,Z1401,(R (R Z2641 u119 119) u123 123),Z4160⟩,⟨(R Z564 u79 79),Z1752,Z2897,(R Z564 u79 79)⟩,⟨(R Z964 u81 81),(R Z2009 u119 119),(R u127 Z3163 127),(R Z964 u81 81)⟩,⟨Z1202,Z2252,Z3945,Z1202⟩⟩,⟨⟨Z353,Z1483,Z2691,Z353⟩,⟨Z650,(R Z1796 u97 97),Z2945,Z650⟩,⟨(R Z1044 u17 17),(R u112 Z2057 112),(R u63 Z3245 63),(R Z1044 u17 17)⟩,⟨Z1228,(R (R (R u45 Z2297 45) u61 61) u173 173),(R (R Z3976 u15 15) u79 79),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1280,(R u112 Z2465 112),Z4059⟩,⟨(R u65 Z450 65),Z1538,(R Z2748 u119 119),(R u65 Z450 65)⟩,⟨Z815,(R (R Z1900 u97 97) u109 109),Z3001,Z815⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),Z3521,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1366 u155 155),Z2525,Z4112⟩,⟨Z521,Z1646,(R (R Z2805 u114 114) u126 126),Z521⟩,⟨Z935,Z1955,(R Z3092 u188 188),Z935⟩,⟨Z1158,Z2214,Z3916,Z1158⟩⟩,⟨⟨Z329,Z1406,(R (R Z2645 u119 119) u123 123),Z329⟩,⟨Z598,Z1766,(R (R Z2906 u119 119) u128 128),Z598⟩,⟨(R u18 Z981 18),(R u112 Z2039 112),(R (R u62 (R Z3198 u61 61) 62) u190 190),(R u18 Z981 18)⟩,⟨Z1213,(R u112 Z2256 112),Z3955,Z1213⟩⟩,⟨⟨Z389,Z1493,(R Z2697 u114 114),Z389⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1829 98),Z2955,(R (R Z668 u79 79) u109 109)⟩,⟨Z1053,(R u45 Z2076 45),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1053⟩,⟨Z1232,Z2329,Z4019,Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1251,(R u112 Z2370 112),Z4034⟩,⟨Z404,(R Z1499 u95 95),(R (R Z2722 u61 61) u181 181),Z404⟩,⟨Z719,(R u98 Z1840 98),(R Z2960 u123 123),Z719⟩,⟨Z1064,(R (R Z2111 u97 97) u109 109),(R u63 Z3271 63),Z1064⟩⟩,⟨⟨Z184,(R u82 Z1319 82),(R u112 Z2474 112),Z4067⟩,⟨Z491,(R u63 Z1557 63),(R u62 Z2755 62),Z491⟩,⟨Z820,(R u34 Z1922 34),(R u63 Z3019 63),Z820⟩,⟨(R u82 Z1119 82),(R Z2191 u171 171),Z3641,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2615 u179 179),Z4122⟩,⟨Z548,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2817 63),Z548⟩,⟨Z951,Z1985,(R (R Z3118 u123 123) u128 128),Z951⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2221 u123 123),Z3928,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z342,Z1461,Z2665,Z342⟩,⟨(R Z615 u92 92),Z1789,Z2932,(R Z615 u92 92)⟩,⟨(R u82 Z1009 82),(R u112 Z2046 112),(R u63 Z3234 63),(R u82 Z1009 82)⟩,⟨Z1218,(R u112 Z2266 112),(R (R Z3963 u15 15) u79 79),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1265,(R u63 (R u45 Z2396 45) 63),Z4044⟩,⟨(R u65 Z437 65),(R u62 Z1510 62),Z2734,(R u65 Z437 65)⟩,⟨Z723,(R u45 Z1866 45),Z2965,Z723⟩,⟨(R Z1071 u81 81),(R u98 Z2145 98),Z3325,(R Z1071 u81 81)⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1332 82),(R (R u112 Z2484 112) u128 128),Z4075⟩,⟨Z498,(R u63 Z1568 63),Z2782,Z498⟩,⟨(R Z824 u79 79),(R u98 Z1938 98),(R u63 Z3029 63),(R Z824 u79 79)⟩,⟨Z1129,Z2197,Z3866,Z1129⟩⟩,⟨⟨Z288,Z1397,Z2624,Z4156⟩,⟨(R Z560 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2824 63),(R Z560 u79 79)⟩,⟨Z961,Z2006,(R (R (R Z3122 u92 92) u123 123) u128 128),Z961⟩,⟨Z1190,Z2232,Z3938,Z1190⟩⟩,⟨⟨(R Z350 u79 79),Z1478,Z2681,(R Z350 u79 79)⟩,⟨(R u45 Z628 45),(R Z1793 u97 97),(R (R Z2938 u61 61) u185 185),(R u45 Z628 45)⟩,⟨Z1027,(R u112 Z2054 112),(R u63 Z3242 63),Z1027⟩,⟨Z1225,Z2273,(R (R Z3969 u15 15) u79 79),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1273,(R u127 Z2425 127),Z4048⟩,⟨(R u65 Z446 65),Z1529,Z2744,(R u65 Z446 65)⟩,⟨Z791,Z1888,(R u62 Z2978 62),Z791⟩,⟨Z1076,(R u98 Z2157 98),Z3495,Z1076⟩⟩,⟨⟨(R u65 Z225 65),Z1343,Z2488,Z4109⟩,⟨(R Z510 u66 66),(R Z1629 u160 160),(R (R Z2800 u114 114) u126 126),(R Z510 u66 66)⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R u63 Z3036 63),(R u82 Z910 82)⟩,⟨(R Z1154 u151 151),Z2205,Z3903,(R Z1154 u151 151)⟩⟩,⟨⟨Z304,Z1402,(R (R Z2642 u119 119) u123 123),Z4162⟩,⟨Z565,Z1754,Z2898,Z565⟩,⟨(R Z965 u81 81),(R Z2010 u119 119),(R u127 Z3165 127),(R Z965 u81 81)⟩,⟨Z1210,Z2253,Z3946,Z1210⟩⟩,⟨⟨Z384,Z1490,Z2692,Z384⟩,⟨Z652,(R u98 Z1826 98),Z2946,Z652⟩,⟨(R Z1048 u17 17),Z2060,(R u63 Z3246 63),(R Z1048 u17 17)⟩,⟨Z1229,(R (R (R u45 Z2299 45) u61 61) u173 173),(R (R Z3977 u15 15) u79 79),Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1282 u81 81),(R u112 Z2466 112),Z4060⟩,⟨(R u65 Z452 65),Z1540,(R Z2749 u119 119),(R u65 Z452 65)⟩,⟨(R u112 Z816 112),(R (R Z1903 u97 97) u109 109),Z3007,(R u112 Z816 112)⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3553,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1367 u155 155),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4118⟩,⟨Z522,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u63 Z2808 63),Z522⟩,⟨Z937,Z1958,(R Z3093 u188 188),Z937⟩,⟨Z1161,(R Z2217 u123 123),(R (R Z3919 u15 15) u79 79),Z1161⟩⟩,⟨⟨Z330,Z1411,(R (R Z2646 u119 119) u123 123),Z330⟩,⟨Z604,Z1777,(R (R Z2907 u119 119) u128 128),Z604⟩,⟨(R u82 Z997 82),Z2040,(R (R u62 (R Z3199 u61 61) 62) u190 190),(R u82 Z997 82)⟩,⟨Z1214,Z2257,Z3956,Z1214⟩⟩,⟨⟨Z400,(R Z1494 u95 95),(R Z2699 u114 114),Z400⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1836 98),Z2956,(R (R Z670 u79 79) u109 109)⟩,⟨Z1057,Z2093,(R u63 (R u62 Z3265 62) 63),Z1057⟩,⟨Z1233,(R u62 (R u45 Z2335 45) 62),Z4028,Z1233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1259 u17 17),(R (R Z2380 u109 109) u126 126),Z4035⟩,⟨Z405,Z1500,(R (R Z2724 u61 61) u181 181),Z405⟩,⟨Z720,(R u98 Z1841 98),(R Z2961 u123 123),Z720⟩,⟨Z1065,(R (R Z2112 u97 97) u109 109),(R u63 Z3273 63),Z1065⟩⟩,⟨⟨Z187,(R u82 Z1322 82),(R u112 Z2476 112),Z4068⟩,⟨Z492,(R u63 Z1560 63),(R u62 Z2762 62),Z492⟩,⟨(R u112 Z821 112),(R u98 Z1932 98),(R u63 Z3023 63),(R u112 Z821 112)⟩,⟨(R u82 Z1120 82),(R Z2193 u171 171),Z3756,(R u82 Z1120 82)⟩⟩,⟨⟨Z244,(R (R Z1391 u92 92) u123 123),(R Z2616 u179 179),Z4153⟩,⟨Z554,(R u98 Z1735 98),(R u63 Z2820 63),Z554⟩,⟨Z952,Z1991,(R (R (R Z3119 u92 92) u123 123) u128 128),Z952⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2222 u123 123),Z3934,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z345,(R (R Z1469 u61 61) u157 157),Z2678,Z345⟩,⟨(R Z616 u92 92),Z1790,(R (R Z2933 u61 61) u185 185),(R Z616 u92 92)⟩,⟨(R u82 Z1012 82),(R u112 Z2051 112),(R u63 Z3235 63),(R u82 Z1012 82)⟩,⟨Z1222,(R u112 Z2267 112),(R (R Z3964 u15 15) u79 79),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1267,(R u63 Z2399 63),Z4045⟩,⟨(R u65 Z440 65),(R u62 Z1516 62),Z2735,(R u65 Z440 65)⟩,⟨Z777,(R u45 Z1867 45),(R u62 Z2966 62),Z777⟩,⟨(R Z1072 u81 81),(R u98 Z2148 98),Z3328,(R Z1072 u81 81)⟩⟩,⟨⟨Z194,(R u82 Z1334 82),(R (R u112 Z2485 112) u128 128),Z4077⟩,⟨Z504,(R u63 Z1571 63),Z2783,Z504⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1942 98),(R u63 Z3030 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1151 u151 151),Z2198,(R (R Z3897 u15 15) u79 79),(R Z1151 u151 151)⟩⟩,⟨⟨(R Z296 u66 66),Z1398,Z2630,Z4158⟩,⟨(R Z561 u79 79),Z1746,(R u63 Z2826 63),(R Z561 u79 79)⟩,⟨Z962,(R Z2007 u119 119),(R (R Z3123 u92 92) u128 128),Z962⟩,⟨Z1191,Z2233,(R (R Z3940 u15 15) u79 79),Z1191⟩⟩,⟨⟨(R Z351 u79 79),Z1480,Z2682,(R Z351 u79 79)⟩,⟨(R u45 Z638 45),(R Z1794 u97 97),Z2943,(R u45 Z638 45)⟩,⟨Z1038,(R u112 Z2055 112),(R u63 Z3243 63),Z1038⟩,⟨Z1226,(R u45 Z2281 45),(R (R Z3970 u15 15) u79 79),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1274,(R u112 Z2462 112),Z4053⟩,⟨(R u65 Z447 65),Z1532,Z2746,(R u65 Z447 65)⟩,⟨Z794,Z1894,Z2994,Z794⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3496,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1363 u155 155),Z2499,Z4110⟩,⟨Z512,(R Z1630 u160 160),(R (R Z2801 u114 114) u126 126),Z512⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1949 98),(R u63 Z3037 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1155 u151 151),Z2207,Z3913,(R Z1155 u151 151)⟩⟩,⟨⟨Z307,Z1403,(R Z2643 u119 119),Z4163⟩,⟨Z571,Z1763,Z2901,Z571⟩,⟨(R Z966 u81 81),Z2011,(R (R Z3175 u109 109) u126 126),(R Z966 u81 81)⟩,⟨Z1211,(R u112 Z2254 112),Z3949,Z1211⟩⟩,⟨⟨Z387,Z1491,(R Z2695 u114 114),Z387⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1827 98),Z2947,(R (R Z666 u79 79) u109 109)⟩,⟨Z1051,Z2064,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z1051⟩,⟨Z1230,(R (R (R u45 Z2300 45) u61 61) u173 173),(R (R Z3978 u15 15) u79 79),Z1230⟩⟩⟩,⟨⟨⟨Z139,(R Z1285 u81 81),(R u112 Z2468 112),Z4061⟩,⟨Z455,(R Z1548 u126 126),(R Z2750 u119 119),Z455⟩,⟨Z817,(R (R Z1904 u97 97) u109 109),(R (R Z3012 u114 114) u126 126),Z817⟩,⟨(R u82 Z1113 82),Z2166,Z3632,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1381,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4119⟩,⟨Z541,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u63 Z2811 63),Z541⟩,⟨Z948,(R Z1979 u167 167),(R Z3094 u188 188),Z948⟩,⟨Z1167,Z2218,Z3923,Z1167⟩⟩,⟨⟨Z332,Z1413,Z2647,Z332⟩,⟨(R Z612 u92 92),Z1778,(R (R Z2909 u119 119) u128 128),(R Z612 u92 92)⟩,⟨(R u82 Z999 82),(R u112 Z2042 112),(R (R u62 (R Z3200 u61 61) 62) u190 190),(R u82 Z999 82)⟩,⟨Z1215,Z2259,Z3957,Z1215⟩⟩,⟨⟨Z401,(R Z1495 u95 95),Z2700,Z401⟩,⟨Z671,(R u98 Z1837 98),Z2957,Z671⟩,⟨Z1058,Z2094,(R u63 (R u62 Z3266 62) 63),Z1058⟩,⟨Z1234,(R u62 (R u45 Z2337 45) 62),Z4029,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1262,Z2382,Z4038⟩,⟨(R u1 Z423 1),Z1503,(R (R Z2726 u61 61) u181 181),(R u1 Z423 1)⟩,⟨Z721,Z1852,(R Z2962 u123 123),Z721⟩,⟨Z1069,(R (R Z2115 u97 97) u109 109),Z3317,Z1069⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1323 82),(R u112 Z2479 112),Z4073⟩,⟨Z495,(R u63 Z1562 63),(R u62 Z2767 62),Z495⟩,⟨(R u112 Z822 112),(R u98 Z1936 98),(R u63 Z3024 63),(R u112 Z822 112)⟩,⟨(R u82 Z1121 82),(R Z2195 u171 171),Z3773,(R u82 Z1121 82)⟩⟩,⟨⟨Z275,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2619 u179 179),Z4154⟩,⟨Z558,(R u98 Z1736 98),(R u63 Z2821 63),Z558⟩,⟨Z953,Z1997,(R (R (R Z3120 u92 92) u123 123) u128 128),Z953⟩,⟨Z1182,Z2223,Z3935,Z1182⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1470 u61 61) u157 157),Z2679,(R Z347 u79 79)⟩,⟨(R Z617 u92 92),Z1791,(R (R Z2934 u61 61) u185 185),(R Z617 u92 92)⟩,⟨(R Z1021 u92 92),(R u112 Z2052 112),(R u63 Z3236 63),(R Z1021 u92 92)⟩,⟨Z1223,(R u112 Z2268 112),(R (R Z3965 u15 15) u79 79),Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1268,(R u127 (R u112 Z2414 112) 127),Z4046⟩,⟨(R u65 Z441 65),Z1527,Z2736,(R u65 Z441 65)⟩,⟨Z788,Z1881,(R u62 Z2971 62),Z788⟩,⟨(R Z1074 u81 81),(R u98 Z2151 98),Z3445,(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1337 u92 92),(R (R u112 Z2486 112) u128 128),Z4103⟩,⟨(R Z507 u66 66),Z1606,Z2789,(R Z507 u66 66)⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),(R u63 Z3031 63),(R u82 Z906 82)⟩,⟨(R Z1152 u151 151),Z2200,Z3900,(R Z1152 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),Z1400,Z2636,Z4159⟩,⟨(R Z563 u79 79),Z1751,Z2859,(R Z563 u79 79)⟩,⟨Z963,(R Z2008 u119 119),(R u127 Z3161 127),Z963⟩,⟨Z1192,(R u112 Z2250 112),Z3944,Z1192⟩⟩,⟨⟨(R Z352 u79 79),Z1482,Z2690,(R Z352 u79 79)⟩,⟨(R Z639 u15 15),(R Z1795 u97 97),Z2944,(R Z639 u15 15)⟩,⟨Z1039,Z2056,(R u63 Z3244 63),Z1039⟩,⟨Z1227,(R u45 Z2283 45),(R (R Z3975 u15 15) u79 79),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1277,(R u112 Z2463 112),Z4054⟩,⟨(R u65 Z449 65),Z1534,(R Z2747 u119 119),(R u65 Z449 65)⟩,⟨Z814,(R (R Z1899 u97 97) u109 109),Z2995,Z814⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3517,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1364 u155 155),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4111⟩,⟨Z516,(R Z1631 u160 160),(R (R Z2804 u114 114) u126 126),Z516⟩,⟨Z917,(R u98 Z1950 98),Z3071,Z917⟩,⟨Z1156,Z2211,Z3914,Z1156⟩⟩,⟨⟨Z310,Z1404,(R Z2644 u123 123),Z4165⟩,⟨Z595,Z1764,Z2904,Z595⟩,⟨(R Z967 u81 81),Z2021,(R u62 Z3194 62),(R Z967 u81 81)⟩,⟨Z1212,(R u112 Z2255 112),Z3950,Z1212⟩⟩,⟨⟨Z388,Z1492,(R Z2696 u114 114),Z388⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1828 98),Z2948,(R (R Z667 u79 79) u109 109)⟩,⟨Z1052,(R u45 Z2070 45),(R u127 Z3255 127),Z1052⟩,⟨Z1231,(R (R (R u45 Z2302 45) u61 61) u173 173),(R (R Z3979 u15 15) u79 79),Z1231⟩⟩⟩,⟨⟨⟨Z172,(R Z1286 u81 81),(R u112 Z2470 112),Z4062⟩,⟨Z486,(R Z1551 u126 126),(R Z2752 u119 119),Z486⟩,⟨(R u112 Z818 112),Z1905,(R (R Z3016 u114 114) u126 126),(R u112 Z818 112)⟩,⟨(R u82 Z1114 82),Z2170,Z3635,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1388 u92 92) u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4120⟩,⟨Z542,(R (R Z1656 u95 95) u128 128),(R u63 Z2814 63),Z542⟩,⟨Z949,(R Z1982 u167 167),(R Z3096 u188 188),Z949⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2219 u123 123),Z3924,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1414,Z2652,Z333⟩,⟨Z613,Z1780,(R (R Z2910 u119 119) u128 128),Z613⟩,⟨(R u82 Z1000 82),Z2043,(R (R u62 (R Z3201 u61 61) 62) u190 190),(R u82 Z1000 82)⟩,⟨Z1216,(R u112 Z2261 112),Z3958,Z1216⟩⟩,⟨⟨Z402,(R Z1496 u95 95),Z2706,Z402⟩,⟨Z716,(R u98 Z1838 98),Z2958,Z716⟩,⟨Z1059,Z2100,(R u63 (R u62 Z3268 62) 63),Z1059⟩,⟨Z1235,(R u62 (R u45 Z2339 45) 62),Z4030,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
