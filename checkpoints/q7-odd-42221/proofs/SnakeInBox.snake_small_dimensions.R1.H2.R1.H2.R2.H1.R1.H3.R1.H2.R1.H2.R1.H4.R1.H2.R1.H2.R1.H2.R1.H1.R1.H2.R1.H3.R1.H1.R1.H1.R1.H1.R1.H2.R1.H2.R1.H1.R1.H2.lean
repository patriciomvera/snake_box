import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2369363 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 55531042054213) (lf 3539301) (lf 9518817198302440767492)) (node (lf 46732801187861) (lf 123709085524113) (lf 13087506460) (lf 46732801187861)) (node (lf 123705863905425) (lf 123710025212065) (lf 13893107776) (lf 123705863905425)) (node (lf 105015642742935) (lf 140203773386943) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 188423) (lf 7896134315035445444742) (lf 3187075) (lf 188423)) (node (lf 118209782161559) (lf 990909030104334484) (lf 116559507521576) (lf 118209782161559)) (node (lf 100616656707747) (lf 195720318328900) (lf 2080963) (lf 100616656707747)) (node (lf 172627486793770) (lf 3244303) (lf 172627486793770) (lf 172627486793770))) (node (node (lf 92919001391241) (lf 745551) (lf 14228185172) (lf 92919001391241)) (node (lf 101715631349909) (lf 119311441764505) (lf 17047060524) (lf 101715631349909)) (node (lf 828759099802173576) (lf 7449976939) (lf 14363033684) (lf 828759099802173576)) (node (lf 35738356244527) (lf 3522857) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 5435957257) (lf 15906513101) (lf 109961363914776) (lf 5435957257)) (node (lf 14966579355) (lf 15101305051) (lf 1597622) (lf 14966579355)) (node (lf 35737416622121) (lf 1648378493627121710) (lf 15301738596) (lf 35737416622121)) (node (lf 1441222253865320496) (lf 3342661) (lf 1441222253865320496) (lf 1441222253865320496)))) (node (node (node (lf 1597573) (lf 125907840344261) (lf 3441009) (lf 1597573)) (node (lf 117110136283283) (lf 14295916691) (lf 14362574876) (lf 117110136283283)) (node (lf 2617548835) (lf 1013431976714764448) (lf 125357211287616) (lf 2617548835)) (node (lf 101167352037526) (lf 140203706269886) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1237127) (lf 12101460473106039095364) (lf 10200743943) (lf 1237127)) (node (lf 7895918115861830975622) (lf 999917878962176198) (lf 11275206696) (lf 7895918115861830975622)) (node (lf 127005875314855) (lf 129757741859012) (lf 15034024008) (lf 127005875314855)) (node (lf 104466155389082) (lf 3424537) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 7379382255801213173892) (lf 1794253) (lf 1835143) (lf 7379382255801213173892)) (node (lf 7969822190145161576584) (lf 123709622493385) (lf 13087703092) (lf 7969822190145161576584)) (node (lf 1417261) (lf 1071986469458690218) (lf 14227996756) (lf 1417261)) (node (lf 140200686117047) (lf 3473717) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 11879587985) (lf 663631) (lf 15033630744) (lf 11879587985)) (node (lf 1318945) (lf 123709890928797) (lf 14228570196) (lf 1318945)) (node (lf 62126769446957) (lf 1144045712696787118) (lf 2080880) (lf 62126769446957)) (node (lf 12953575609) (lf 3244363) (lf 12953575609) (lf 12953575609)))) (node (node (node (lf 1597587) (lf 125907571875973) (lf 3252619) (lf 1597587)) (node (lf 117110136316053) (lf 8043744303020015894674) (lf 10469900316) (lf 117110136316053)) (node (lf 29139809902627) (lf 15504023779) (lf 1597519) (lf 29139809902627)) (node (lf 101717107974297) (lf 3449251) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 22541666164741) (lf 110514274869385) (lf 11275395112) (lf 22541666164741)) (node (lf 48930482233353) (lf 999917328870719638) (lf 105564659515436) (lf 48930482233353)) (node (lf 1384489) (lf 15839568068) (lf 17047289928) (lf 1384489)) (node (lf 1581237) (lf 3178785) (lf 1581237) (lf 1581237))) (node (node (lf 647215) (lf 1053962173398220994) (lf 85772107743256) (lf 647215)) (node (lf 10478164982626875768844) (lf 6241869851) (lf 116560312827956) (lf 10478164982626875768844)) (node (lf 7449468967) (lf 13429720636300764741676) (lf 1884374) (lf 7449468967)) (node (lf 140200551866543) (lf 3350935) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 10403094675) (lf 1695943) (lf 17046896664) (lf 10403094675)) (node (lf 10625473221738958618640) (lf 14832803997) (lf 1884342) (lf 10625473221738958618640)) (node (lf 106114751733905) (lf 13577380161132323012656) (lf 106114751733905) (lf 106114751733905)) (node (lf 869299194036617376) (lf 3473749) (lf 869299194036617376) (lf 869299194036617376)))) (node (node (node (lf 10000343173) (lf 8412634141899923931268) (lf 3449251) (lf 10000343173)) (node (lf 6641530511650192507012) (lf 117112149942421) (lf 12215189544) (lf 6641530511650192507012)) (node (lf 55528894308389) (lf 15504007331) (lf 1835075) (lf 55528894308389)) (node (lf 101716973658265) (lf 3227913) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 79791760533807327459983364) (lf 972891882211819656) (lf 12886007872) (lf 79791760533807327459983364)) (node (lf 10330573015638421438472) (lf 5973385241) (lf 14362705964) (lf 10330573015638421438472)) (node (lf 1333091880732491784) (lf 130857387704486) (lf 1835087) (lf 1333091880732491784)) (node (lf 1482909) (lf 3326247) (lf 1482909) (lf 1482909))) (node (node (lf 1433735) (lf 7315497029) (lf 12215058456) (lf 1433735)) (node (lf 10805829783) (lf 1810525) (lf 15436513332) (lf 10805829783)) (node (lf 12819226795) (lf 15906676909) (lf 1884384) (lf 12819226795)) (node (lf 7084410014100092207262) (lf 3522881) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 29139004497941) (lf 12396576851988690042896) (lf 12215091228) (lf 29139004497941)) (node (lf 123708011454623) (lf 123710025162911) (lf 12483166266) (lf 123708011454623)) (node (lf 169328347742228) (lf 1056857) (lf 169328347742228) (lf 169328347742228)) (node (lf 1630403) (lf 3514795) (lf 1630403) (lf 1630403))))) (node (node (node (node (lf 1106053) (lf 55531042021381) (lf 3178861) (lf 1106053)) (node (lf 99516071190675) (lf 941365585509941392) (lf 109961632350236) (lf 99516071190675)) (node (lf 123708011454617) (lf 123710025113761) (lf 116561118134336) (lf 123708011454617)) (node (lf 855785096552431766) (lf 17114710238) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 319495) (lf 8486430125394151096454) (lf 3219847) (lf 319495)) (node (lf 118209782145171) (lf 990910679573102740) (lf 14362673192) (lf 118209782145171)) (node (lf 127004935774371) (lf 195720318328868) (lf 13422420040) (lf 127004935774371)) (node (lf 172627486793754) (lf 3293455) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 110511187435657) (lf 876623) (lf 1753095) (lf 110511187435657)) (node (lf 7969714099905612644488) (lf 123709622509769) (lf 12215287860) (lf 7969714099905612644488)) (node (lf 58827831894059) (lf 16040960235) (lf 15034122324) (lf 58827831894059)) (node (lf 35738356244511) (lf 3375413) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 5436088337) (lf 14832738501) (lf 10201194520) (lf 5436088337)) (node (lf 12819095703) (lf 14832853205) (lf 13423263816) (lf 12819095703)) (node (lf 62125695688745) (lf 140203773485287) (lf 17047519332) (lf 62125695688745)) (node (lf 1441222253865320480) (lf 3211591) (lf 1441222253865320480) (lf 1441222253865320480)))) (node (node (node (lf 1204359) (lf 112713432342661) (lf 3457393) (lf 1204359)) (node (lf 117108525703317) (lf 14698602707) (lf 15033663516) (lf 117108525703317)) (node (lf 11476983971) (lf 1013431976714698912) (lf 15436611648) (lf 11476983971)) (node (lf 104465886920854) (lf 8657969217) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1368199) (lf 12101460469257547055112) (lf 10201653272) (lf 1368199)) (node (lf 7896026205551489900678) (lf 999917878962176150) (lf 17047027752) (lf 7896026205551489900678)) (node (lf 127005875298467) (lf 15839568098) (lf 125357748158536) (lf 127005875298467)) (node (lf 1532085) (lf 3490073) (lf 1532085) (lf 1532085))) (node (node (lf 9887797121270329483268) (lf 1925325) (lf 15301927012) (lf 9887797121270329483268)) (node (lf 837756402579759250) (lf 123709622493337) (lf 109963242962996) (lf 837756402579759250)) (node (lf 59926403964965) (lf 1941613) (lf 17047388244) (lf 59926403964965)) (node (lf 140200686117039) (lf 3506485) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 14027071633) (lf 647239) (lf 125354526933016) (lf 14027071633)) (node (lf 35736342749209) (lf 15101305037) (lf 1753270) (lf 35736342749209)) (node (lf 35737416572945) (lf 13577380161132323242032) (lf 35737416572945) (lf 35737416572945)) (node (lf 12953575585) (lf 3178833) (lf 12953575585) (lf 12953575585)))) (node (node (node (lf 1597603) (lf 125908377247941) (lf 3375481) (lf 1597603)) (node (lf 117108525670533) (lf 1744981) (lf 17046929436) (lf 117108525670533)) (node (lf 55528088969251) (lf 15772459235) (lf 14228676692) (lf 55528088969251)) (node (lf 106115288719529) (lf 3482023) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 22541666230281) (lf 972891882211819716) (lf 11543830572) (lf 22541666230281)) (node (lf 10330320810210796666888) (lf 1777753) (lf 13087637548) (lf 10330320810210796666888)) (node (lf 1333091880732508196) (lf 131407143526599) (lf 14227767375) (lf 1333091880732508196)) (node (lf 1581229) (lf 3211553) (lf 1581229) (lf 1581229))) (node (node (lf 9961593105864873607174) (lf 5436448837) (lf 92369177608216) (lf 9961593105864873607174)) (node (lf 10805813397) (lf 14967070931) (lf 14362771508) (lf 10805813397)) (node (lf 7449600047) (lf 15906726117) (lf 1753200) (lf 7449600047)) (node (lf 140200551866527) (lf 3408193) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 1220629) (lf 1827023) (lf 92369446043676) (lf 1220629)) (node (lf 123705863954589) (lf 123710025195735) (lf 1491056) (lf 123705863954589)) (node (lf 1482805) (lf 13577380161132188794928) (lf 1482805) (lf 1482805)) (node (lf 565315) (lf 3490133) (lf 565315) (lf 565315)))) (node (node (node (lf 13221568645) (lf 8412670172895966150788) (lf 3473785) (lf 13221568645)) (node (lf 1237015) (lf 990910679573217476) (lf 105564391079976) (lf 1237015)) (node (lf 55528894341157) (lf 15772442787) (lf 1835203) (lf 55528894341157)) (node (lf 106115288604825) (lf 3326221) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 110510650499205) (lf 972891882211803272) (lf 1597575) (lf 110510650499205)) (node (lf 88520954929301) (lf 5973286937) (lf 15033794604) (lf 88520954929301)) (node (lf 828759099802173576) (lf 127008761233574) (lf 917583) (lf 828759099802173576)) (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373))) (node (node (lf 927837191354318982) (lf 7315496973) (lf 105563317338136) (lf 927837191354318982)) (node (lf 12819112095) (lf 51133398294557) (lf 12080513076) (lf 12819112095)) (node (lf 12819226791) (lf 15906480301) (lf 1835120) (lf 12819226791)) (node (lf 9371810785588751483038) (lf 3547567) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 46731190542357) (lf 123709085556937) (lf 102265050841116) (lf 46731190542357)) (node (lf 123705863938201) (lf 140202833862815) (lf 13087801408) (lf 123705863938201)) (node (lf 169328347742228) (lf 25233981528) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728707) (lf 3391845) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 1204357) (lf 97926090784102505085681668) (lf 3309935) (lf 1204357)) (node (lf 117108257235091) (lf 14430150867) (lf 10469629980) (lf 117108257235091)) (node (lf 123708011454609) (lf 1013431976714764496) (lf 14362869824) (lf 123708011454609)) (node (lf 104465954168998) (lf 17114710206) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 581639) (lf 8486466157489704943750) (lf 3416479) (lf 581639)) (node (lf 118209782210711) (lf 122610110881943) (lf 15033761832) (lf 118209782210711)) (node (lf 100617059377319) (lf 195719848296484) (lf 116561655005256) (lf 100617059377319)) (node (lf 172627285327898) (lf 3227927) (lf 172627285327898) (lf 172627285327898))) (node (node (lf 110512261177481) (lf 876635) (lf 1753223) (lf 110512261177481)) (node (lf 7969822190145161576596) (lf 123709622509721) (lf 102266661453876) (lf 7969822190145161576596)) (node (lf 837765199746654370) (lf 15906726115) (lf 125358553464916) (lf 837765199746654370)) (node (lf 106115691372719) (lf 3391797) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 10805715081) (lf 15906480325) (lf 116558433779736) (lf 10805715081)) (node (lf 14966579351) (lf 123709890928845) (lf 1491023) (lf 14966579351)) (node (lf 35737416605737) (lf 140203773452463) (lf 1884272) (lf 35737416605737)) (node (lf 11806492703664705503264) (lf 3490121) (lf 11806492703664705503264) (lf 11806492703664705503264)))) (node (node (node (lf 1335431) (lf 125908377215173) (lf 3482023) (lf 1335431)) (node (lf 99516071190661) (lf 14430134419) (lf 125354795368476) (lf 99516071190661)) (node (lf 124256223805603) (lf 1013431976446263456) (lf 12885819456) (lf 124256223805603)) (node (lf 106115288719541) (lf 3187075) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1630343) (lf 12101460473106039095304) (lf 10469212167) (lf 1630343)) (node (lf 1253401) (lf 972895731106496662) (lf 98967589650476) (lf 1253401)) (node (lf 127005875364007) (lf 15369781444) (lf 15436677192) (lf 127005875364007)) (node (lf 1532077) (lf 3522841) (lf 1532077) (lf 1532077))) (node (node (lf 647185) (lf 1925315) (lf 1106032) (lf 647185)) (node (lf 981871590655615122) (lf 123709622395033) (lf 12080242740) (lf 981871590655615122)) (node (lf 7449485359) (lf 59930565189677) (lf 1835222) (lf 7449485359)) (node (lf 140200686117023) (lf 3522869) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1812127763) (lf 909391) (lf 15436283928) (lf 1812127763)) (node (lf 35736342732825) (lf 15101304989) (lf 1835190) (lf 35736342732825)) (node (lf 62126769446953) (lf 13577312605488510795824) (lf 62126769446953) (lf 62126769446953)) (node (lf 12953526433) (lf 3244369) (lf 12953526433) (lf 12953526433)))) (node (node (node (lf 873787397950718084) (lf 125908377182341) (lf 3408249) (lf 873787397950718084)) (node (lf 117110136348821) (lf 1531274456747122708) (lf 94569274638376) (lf 117110136348821)) (node (lf 29140078370853) (lf 15369789603) (lf 1753155) (lf 29140078370853)) (node (lf 106115288719513) (lf 3514795) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 40134926016521) (lf 7969930299079227113608) (lf 12080701492) (lf 40134926016521)) (node (lf 10330573015638421454868) (lf 5973385289) (lf 11543371820) (lf 10330573015638421454868)) (node (lf 1333088032240467976) (lf 131407143297191) (lf 14228774996) (lf 1333088032240467976)) (node (lf 1581213) (lf 3211559) (lf 1581213) (lf 1581213))) (node (node (lf 1302673) (lf 7315529805) (lf 94568200896536) (lf 1302673)) (node (lf 4228128799) (lf 14967070875) (lf 15033860148) (lf 4228128799)) (node (lf 12819243183) (lf 15906726061) (lf 2080982) (lf 12819243183)) (node (lf 140200551833775) (lf 3440961) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 46730922074131) (lf 1958095) (lf 94568469331996) (lf 46730922074131)) (node (lf 106113677910169) (lf 140202833862875) (lf 2080950) (lf 106113677910169)) (node (lf 20669964324) (lf 1859795) (lf 20669964324) (lf 20669964324)) (node (lf 581699) (lf 3178845) (lf 581699) (lf 581699)))) (node (node (node (lf 13221666949) (lf 1468216364241534982) (lf 3506553) (lf 13221666949)) (node (lf 1252017190627065862) (lf 990910679573217428) (lf 13087604776) (lf 1252017190627065862)) (node (lf 1368103) (lf 1876069) (lf 15302418532) (lf 1368103)) (node (lf 864792845495992472) (lf 3162383) (lf 864792845495992472) (lf 864792845495992472))) (node (node (lf 110511187370117) (lf 647245) (lf 1105999) (lf 110511187370117)) (node (lf 101715094462613) (lf 123709622509781) (lf 125355869110316) (lf 101715094462613)) (node (lf 101166882300070) (lf 130857387475110) (lf 1695856) (lf 101166882300070)) (node (lf 864793395117523100) (lf 3424553) (lf 864793395117523100) (lf 864793395117523100))) (node (node (lf 2214731785) (lf 14027432133) (lf 10201096216) (lf 2214731785)) (node (lf 14966595743) (lf 1567303803656044572) (lf 17047126068) (lf 14966595743)) (node (lf 16040452263) (lf 1067481769849749676) (lf 2080992) (lf 16040452263)) (node (lf 1581121) (lf 3195205) (lf 1581121) (lf 1581121))) (node (node (lf 46730922074117) (lf 114912724066449) (lf 105563585773596) (lf 46730922074117)) (node (lf 123705863938193) (lf 140202699612375) (lf 109964048269376) (lf 123705863938193)) (node (lf 12349513876) (lf 1941725) (lf 12349513876) (lf 12349513876)) (node (lf 1859779) (lf 3424613) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1335429) (lf 117111747322053) (lf 3342703) (lf 1335429)) (node (lf 117108525670547) (lf 14698586323) (lf 116558702215196) (lf 117108525670547)) (node (lf 7084274890716363292816) (lf 8302034753247350751392) (lf 15033958464) (lf 7084274890716363292816)) (node (lf 104465954168982) (lf 17114579134) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1122439) (lf 1646665) (lf 3383707) (lf 1122439)) (node (lf 6715326495144419672198) (lf 122609976631495) (lf 125355600674856) (lf 6715326495144419672198)) (node (lf 127005338443943) (lf 1603340847750348836) (lf 14362935368) (lf 127005338443943)) (node (lf 12819325099) (lf 3408153) (lf 12819325099) (lf 12819325099))) (node (node (lf 110512261243017) (lf 12175328519692063703106) (lf 1835015) (lf 110512261243017)) (node (lf 7969822186296669536392) (lf 119311441666201) (lf 105565196386356) (lf 7969822186296669536392)) (node (lf 1053944579064430763) (lf 15906726059) (lf 15436775508) (lf 1053944579064430763)) (node (lf 106115691372703) (lf 3424565) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 11879456905) (lf 15906611405) (lf 14362542104) (lf 11879456905)) (node (lf 14966841503) (lf 15101305045) (lf 1695926) (lf 14966841503)) (node (lf 62125695672361) (lf 1076488969238724782) (lf 2080998) (lf 62125695672361)) (node (lf 1441222253865205792) (lf 3195211) (lf 1441222253865205792) (lf 1441222253865205792)))) (node (node (node (lf 1335443) (lf 117111478853765) (lf 3539313) (lf 1335443)) (node (lf 117108257235077) (lf 14698569875) (lf 15436316700) (lf 117108257235077)) (node (lf 24741763391523) (lf 1013430876934635680) (lf 17047224384) (lf 24741763391523)) (node (lf 101717107974313) (lf 3195139) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1122313) (lf 114912455614661) (lf 10470088732) (lf 1122313)) (node (lf 18143619751945) (lf 999917878962077846) (lf 12215222316) (lf 18143619751945)) (node (lf 6715398561535624495238) (lf 129757741859012) (lf 13422690376) (lf 6715398561535624495238)) (node (lf 1532061) (lf 3490077) (lf 1532061) (lf 1532061))) (node (node (lf 647199) (lf 1925339) (lf 2080903) (lf 647199)) (node (lf 1286173) (lf 977398781112287384) (lf 13893009460) (lf 1286173)) (node (lf 4228243495) (lf 62129722662957) (lf 15302574180) (lf 4228243495)) (node (lf 140200551866551) (lf 3359035) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10134659219) (lf 1712335) (lf 10201464856) (lf 10134659219)) (node (lf 35736342700049) (lf 14832804045) (lf 15302312036) (lf 35736342700049)) (node (lf 106114751783081) (lf 111225898279995991998988336) (lf 106114751783081) (lf 106114751783081)) (node (lf 12953460897) (lf 3391829) (lf 12953460897) (lf 12953460897)))) (node (node (node (lf 2483200005) (lf 7822338331541218279556) (lf 3424633) (lf 2483200005)) (node (lf 117110136283269) (lf 1531272257522401300) (lf 98967321215016) (lf 117110136283269)) (node (lf 55528357437477) (lf 15772475619) (lf 1753283) (lf 55528357437477)) (node (lf 101717107875993) (lf 3547567) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 40134926082057) (lf 972888033719779464) (lf 1491079) (lf 40134926082057)) (node (lf 10330573011789929414664) (lf 48933972287513) (lf 116559775957036) (lf 10330573011789929414664)) (node (lf 1333091880732508168) (lf 130857387704518) (lf 1753167) (lf 1333091880732508168)) (node (lf 1482925) (lf 3227943) (lf 1482925) (lf 1482925))) (node (node (lf 1433745) (lf 6241755205) (lf 98966247473176) (lf 1433745)) (node (lf 2080595991) (lf 999920078253867162) (lf 125356405981236) (lf 2080595991)) (node (lf 11745452199) (lf 15906676941) (lf 15302656100) (lf 11745452199)) (node (lf 140200551833759) (lf 3473729) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 46732801122323) (lf 1712209) (lf 98966515908636) (lf 46732801122323)) (node (lf 123705863954585) (lf 140202833862871) (lf 105565599039546) (lf 123705863954585)) (node (lf 20669964308) (lf 1851602) (lf 20669964308) (lf 20669964308)) (node (lf 1614019) (lf 3318163) (lf 1614019) (lf 1614019)))) (node (node (node (lf 73735) (lf 127008023060679) (lf 3539321) (lf 73735)) (node (lf 100615985504407) (lf 972894631594852500) (lf 11274936360) (lf 100615985504407)) (node (lf 1324083581831888902) (lf 59930162274341) (lf 1597552) (lf 1324083581831888902)) (node (lf 864792845361676440) (lf 3211535) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 110512261111941) (lf 876621) (lf 1695879) (lf 110512261111941)) (node (lf 88520954912905) (lf 119311441764553) (lf 11543642156) (lf 88520954912905)) (node (lf 101166412513416) (lf 1071983720075411622) (lf 2080975) (lf 101166412513416)) (node (lf 1564735) (lf 3457321) (lf 1564735) (lf 1564735))) (node (node (lf 3288473609) (lf 14832771277) (lf 13087473688) (lf 3288473609)) (node (lf 10671579287) (lf 123709890978005) (lf 12886392896) (lf 10671579287)) (node (lf 16040583343) (lf 1957999) (lf 15436906596) (lf 16040583343)) (node (lf 1441187619047604256) (lf 3227973) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 46732801155093) (lf 123709085556881) (lf 10469531676) (lf 46732801155093)) (node (lf 106113677861009) (lf 140202699579551) (lf 12885549120) (lf 106113677861009)) (node (lf 105015777091751) (lf 1933532) (lf 105015777091751) (lf 105015777091751)) (node (lf 1613893) (lf 3457381) (lf 1613893) (lf 1613893))))))
set_option maxRecDepth 65536 in
private def p2369363 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6a2b5c16903c1 0x3cc02d456d841a 0x10941e240f381fa 0xf1a2b7c41501fb) (w 0xb9c1bf43918722 0x15402b81d8878f 0xfbe21283ee80ab 0x15c60e481cf0379)) (q (w 0xffa1ecc39707b1 0x15d61e48573881a 0x10641ea45778646 0xdda2bdc4170af3) (w 0xe541f9457d851e 0x3e4082805a87e7 0x160608d81748aff 0x16a2c1c11502e9))) (q (q (w 0xa2414e45858202 0xfcc1e54587810a 0xf1421283a68b13 0xf1614282a8874f) (w 0xaaa1e6c3970799 0x3b40f3458b850a 0x163e18883388b1b 0xa7220bc419082d)) (q (w 0x38c054459185ce 0xf9a2c9c1850312 0x14c123839f0846 0x33607080cc87cf) (w 0x38616681030191 0x521fec41907f9 0x82419745138a26 0x165e07e83d28b2b)))) (q (q (q (w 0x7922ccc21f0675 0x10941fd459b8af6 0x10960b7805a87f7 0x60a2cec3930791) (w 0x36c02d459f838a 0xfc20aac1550b43 0xc921f8c3ff081a 0xe121ffc1790aea)) (q (w 0x83419645a38392 0x169e2bd81e68b4b 0x106a2d4c21f0559 0x4a409f45ab8726) (w 0x994131837e8b5b 0xc3c06e810684c7 0x165c0bd45af860a 0xc44194417b83ce))) (q (q (w 0x16c6092805a8653 0x16ce0e581cd00b5 0xc3a2dac38b0ab5 0xdd414e45b784f6) (w 0x16ee0e781868b73 0x16a2dec2f7070d 0xeba2dfc1d103a6 0x15d40ba4395872a)) (q (w 0x18411443af864a 0x2842d440618456 0x121c10f83c48453 0xacc15d82b90906) (w 0x121c15a84828457 0xaac1578285043e 0xacc11584510142 0x11f40e483868457))))) (q (q (q (q (w 0xbdc115837b0716 0x124c247848908f2 0x17060e583848457 0x8ae245822b0921) (w 0xaa22d2c3110b49 0x171617985c38516 0xdda2e3c2150659 0x172e18885c9850a)) (q (w 0x9e22e6c3110659 0xec41f580f1006e 0x53c029839d071a 0xe3603181330272) (w 0x3fc0b8819b03e1 0xec62b781768337 0xdea2ccc3110b31 0x2840c445cf8576))) (q (q (w 0x161607b85848ba3 0xcb4132801b042d 0x6e2e3813f0656 0xcb2195c3110655) (w 0xfe41d545d38422 0xec61d8837a8757 0x17562b3822909e9 0xa5a2ebc38b0ad1)) (q (w 0x2840c345d980fe 0x177610083268bb7 0x91a1ddc3fb0775 0xfc414b424787d2) (w 0x15e41de43e9864a 0xef620c83bc87e3 0xdea1f8c3f10271 0x4a40c245798b4e)))) (q (q (q (w 0x177e1c585788b4f 0xefa1c9c393077d 0xe7c02945ab8b56 0x177e0b485de873f) (w 0xdea1cbc3970759 0xea21d6c1790ade 0x4842c943a98832 0x15be08c85628833)) (q (w 0x6221dfc59d077d 0x11c11b4593823a 0x61c0ad85a08b3b 0xb8c16b45a18312) (w 0xa1415f829c8bc3 0x2e41d381768bc7 0x179e08c81388bcb 0x2ce0bb83a70165))) (q (q (w 0xa521d3c0790bc9 0xdda2f4c1770b12 0x10441cc45eb8632 0xf7e20883de8733) (w 0xce201fc03f027d 0xc322f6c12706ca 0x75c02d45ef8502 0x5c421245f183aa)) (q (w 0x46c08a84a6884b 0x71c0e2805a8be7 0x61404f85b0838b 0xefc099409f830e) (w 0x7dc10d41c782f2 0x12f608c84bc8437 0xaba2d8c2b908d1 0x9c07045f5843e)))))) (q (q (q (q (q (w 0x9bc18640e18052 0xd8c1c245f784e6 0x17ee15a85288bf3 0x15822fec3430709) (w 0x46423545ff8232 0xac0c5460188a6 0x2940c346038052 0x181e15c84668c0b)) (q (w 0xf3a034c06902a9 0xe3c0004155884e 0xe3e10f859c8003 0xc221e7c21f066d) (w 0xa0402d442785ee 0x88e0fc82228b3b 0x892110c1f90441 0x9d41b441f983f2))) (q (q (w 0x8660fb8218844b 0x4ba148c1fb0521 0x9d41b3412f8056 0x2ae01480aa86cf) (w 0x2a2053c029014d 0x9bc14140a98052 0x126013804884df 0x27210bc1f7042d)) (q (w 0x9a413c409d8042 0x96012821c84f3 0x81201cc01f0071 0x9b41b0420583e6) (w 0x8e011811e843b 0x6a08fc2870bc1 0x65c04f401b8012 0xa0e134838c813f)))) (q (q (q (w 0x14a1b0c3a100a5 0xe8c0294369873a 0xe36206840a80a7 0xf021cec3f907c9) (w 0x10841b443a187b6 0xe8e21183dc86d3 0xe92000c4230001 0x10441db43a58822)) (q (w 0x14e1fb8052876f 0xee21cdc3d10735 0x7f400a43b987a2 0x7de0fb801483fb) (w 0x520fdc1fb0029 0x144400a424d849a 0xf4625980148783 0x521edc49d0029))) (q (q (w 0x147400a43dd8a42 0xfde240801487cb 0x521fcc5170029 0x13ec00a440b8992) (w 0x10462708014881b 0x52210c45f0029 0x147c00a44238a36 0x460088250802b)) (q (w 0x942004c00904a1 0x10ec12840138026 0x9ac0fa802484a3 0x7d61388222804b) (w 0x7e2110c2710441 0x10f41e041f984e2 0x94621f82508447 0xf6a135c43307a1))))) (q (q (q (q (w 0x113c1ee42718862 0xf4622583e48783 0xfe21edc42f07ed 0x110428943dd888a) (w 0xfde21a840a87cb 0x10421fcc4390819 0x10ac210440b886e 0x10462248422881b)) (q (w 0x175200ac44d0029 0x3541414421858e 0x108e0fb82a08507 0x1232217c01107c9) (w 0xf02218c4730232 0xa82219c5670256 0x6a221cc26704ca 0xaec29441a9839e))) (q (q (w 0xaec233443b88d2 0xaec298443d8a4e 0xc5c1a4443f88e2 0xd8c19b444186c6) (w 0x117e08b81388897 0x10ba240c34b0645 0x5940f0442f8026 0x12ce1ba82a8893b)) (q (w 0xa2c146801303f5 0x132615782ab005a 0xfe2270c07f02ed 0x13ee00980110012) (w 0x4c008800907ed 0x144601b813887ef 0x892289c2010649 0xcde19b833b02ba)))) (q (q (q (w 0x4c00480110815 0x3b4245440b89ce 0x2a603780a889cf 0xfda28bc1170645) (w 0x7c05b43f7899e 0x6ec248401f8042 0x12f608a84bc8043 0xe12267c50109f5)) (q (w 0xdac27dc1bf06be 0x10be004842e8a03 0x89228dc59702e9 0xe341e4451d82be) (w 0x5840e081e08a3f 0x7ce0f9829682c3 0x95e14a8257052d 0x54c099831f06d5))) (q (q (w 0xdda0a9c163029e 0xdea0b1c1fb03fa 0x1582290c16d0b36 0x5b42bc459b86b2) (w 0xd422f0c2b90bab 0xdc4141831f0296 0xb4410e81a506d6 0x100c20282dd048a)) (q (w 0x7041b4805307ea 0x178407681e102da 0x5b414a829704ae 0xe841ec841302aa) (w 0xe5c00f841b071a 0x52e15c837b083e 0x6960db81b908e9 0x7060e180eb0a41))))))) (q (q (q (q (q (q (w 0x916134826d06e1 0x106c1c681c10296 0x52e15c816d06f6 0x9a60d881b908f9) (w 0x2e601980ef0171 0x12c2089c1130645 0x52a136c16702da 0xfbc20f83970172)) (q (w 0x2e615c837b082a 0x141c18582f70a09 0xdcc13b80b90a1e 0x6c40db834b04da) (w 0xdec20d838d06fe 0x6fc1c240b98572 0xd6c1aa83f68297 0xbd40df849d095a))) (q (q (w 0x9dc1af830b070a 0x13841b9836b09aa 0x130a141c34b02da 0x59c1b5835f0b46) (w 0xa0c26381b3095a 0x13741bf84e10696 0xf6405c84e10507 0x106c1c6841f079a)) (q (w 0x205cc2b906f6 0x2bc1cf8139021e 0x7040b0857901de 0x9b4216847f090a) (w 0x6dc0dc8269034a 0x107c1d083d90362 0x1d403e828306f6 0xf6405c807f00f6)))) (q (q (q (w 0x106c1c6841f079a 0x124203ac2b906f6 0x59425f407d8372 0x6dc03e80ed03ce) (w 0xdec20f83d90a1a 0x136a03ec1b10572 0xdec20f83cd09c2 0x1d603a807d0572)) (q (w 0x5203ec2c3084d 0x14f400980090022 0x4d404d8592815f 0x11ec07685788173) (w 0x6dc0dc84f704da 0x1fc1d8410f8362 0x13e415c810f098a 0x16f4233407580ea))) (q (q (w 0x11a41ec849d037e 0x43c2008322821f 0x116c22a834b022e 0x43e0d881b706fe) (w 0xacc2d884270c0d 0x115c3008174826b 0x1272087c31d021e 0xd7c0d8845b0296)) (q (w 0x59c2c1836b08ae 0x11bc1a5835908aa 0xe34087846b06fe 0x107c20d83d9079a) (w 0x1d4238813506f6 0x43e29a842e80eb 0x4d60f380b106f5 0xe4c1e984150bce))))) (q (q (q (q (w 0x5b40ba83c901fa 0xbdc2a0414b8232 0x150c2ef82b30612 0x140c25b848701da) (w 0x7060d881b70372 0xf4c20a81350271 0x4541e480fd0726 0xdfc1ac84b70b06)) (q (w 0x4d60b6814b0a8a 0x7242a185bd0a81 0x134409a850309d2 0x11942a4854b0382) (w 0x7240c2407580ea 0x8c09b4135831a 0x4e408481368297 0x63607783608213))) (q (q (w 0x11cc0e0c0ed0bbd 0x125c0db81b9092a 0xdec20f83cd09c2 0x138424b42838572) (w 0x126c25084530362 0xdec20f83cd0506 0x12a425084530572 0xa560d8849a8507)) (q (w 0x16f214bc28b06ed 0x1d414142d18392 0xa0e15d852480eb 0x5ae0b580ef03cd) (w 0xf9a000c1110001 0x1592088c42d08fe 0xb7629785530b32 0x5360a8814d0265)))) (q (q (q (w 0x16a20a8c16d0b19 0xf1218fc0a3051a 0x6440c4435185ee 0xd361a68516872f) (w 0xb7e16f82f50611 0xc2418782fb0b39 0xfbe00e821887a7 0x36405343f5853a)) (q (w 0x104e08c83fe8807 0x10be0ad815d0709 0x11d60f1859709c1 0xdfa23fc38d07ad) (w 0xfc40f344c586a6 0x13de188833a87e3 0x77a29ac31106ed 0xc541bb453d87aa))) (q (q (w 0x104e03f8412862b 0x164e20083a10a21 0x5da2cec34f06d5 0xb8c14e45978b2e) (w 0x178618b83768b63 0xdba303c2850535 0xcaa0f2c1e508fe 0x4ac0c5436f86b2)) (q (w 0x1826048817c88ff 0x622209c2010825 0x38c1c3460b8136 0xaa4157828d014e) (w 0xe2c27c40a785ee 0x18360cb85d089f3 0xffa27cc4f906f5 0xa7414d807303fe)))))) (q (q (q (q (q (w 0xc8c12c820487ff 0x87c1a84259864a 0x16b60cb85ac8c1f 0xe0a2e0c3650b81) (w 0x58a139c27504e6 0x9d6008800904a2 0x184600880090131 0x1c6147807105ad)) (q (w 0xcf213ac01304e9 0x5b40f04613843e 0x20403c84648c2b 0x4f4033813e8c2f) (w 0x31400c80c880cf 0x18660958188827b 0x164230dc2f5070d 0x50c1b04591857a))) (q (q (w 0x3741c34143848e 0x37602d85b303e2 0x91e013802b0281 0xa7414d808903ed) (w 0x140c0b484b68c3b 0x14140b484b88c3f 0x50402281c48c43 0x622022c247030a)) (q (w 0x7540c242478252 0xac0c44125824a 0x39405446238052 0x62407181848153) (w 0xa3405182b081cb 0x106600784188563 0xa7400e806f03f9 0x12409f41fd8536)))) (q (q (q (w 0x181402d404980ce 0xb41104605838a 0x11609480448443 0x1140b8816f0c09) (w 0x4c00883c0808b 0x2340be416f8a7e 0xefe1df817482e3 0x5be29f800902dd)) (q (w 0x7e20fac02d03e9 0xc5c22541f9805a 0x166e2cd84be8897 0x1652219c43309e9) (w 0x3420c45958622 0x8a616382288833 0x168200dc03f0035 0x1214088403f8c46))) (q (q (w 0x7f61ba81fc8223 0xf4a022c1930089 0x9cc06e43d38bee 0x1216142859081bb) (w 0x14f2290c38b0a41 0xb2418743bd877a 0xb14184453d85d2 0x6540c3459185ee)) (q (w 0x4340ac81da8b43 0x8a072c0e5030a 0x16ac28841db876a 0x3b40bd43b58b9e) (w 0x5b42ad417b80f2 0x15ec30a4511894a 0x12a42ff84da8b57 0x11fc05e81848bef))))) (q (q (q (q (w 0xe641b040bd8256 0x6440be40398072 0x9ce139853e86c3 0x4ba03ac0e900e9) (w 0x8042ec412f8216 0x153c1ac84b88733 0x146e28d81e68a7f 0x165e03c859702a1)) (q (w 0x152209cc3bf0271 0x3b41d343bf8826 0x145e1a78516874f 0x14ba194c2110651) (w 0x2da1dfc561077e 0xf241d583930172 0x4e205bc1790796 0x15b205cc11502ce))) (q (q (w 0xc04c45ff857e 0x6c02446058016 0x98c1f7401b8622 0xa72024c29b053a) (w 0xe621f7c29b003a 0x162615b84e10b12 0xec105827d0475 0x9f62bb81748417)) (q (w 0x16a079c27301e5 0x9cc2bf405b84e6 0x15fe13985848aef 0x27a01fc273007d) (w 0x9cc2d9409f84e6 0x16ce13985be8b0b 0x1a22dfc2730be1 0x9cc0e2406984e6)))) (q (q (q (w 0x4e1398012838b 0x42264c2730991 0x9cc004401184e6 0x9d613982748013) (w 0x10922f8c2730c21 0x9cc022442584e6 0x9ce14285fe808b 0xd4c19842e985d2)) (q (w 0x17cc25e84948663 0x12540dd8430892b 0x125608a853e8863 0xf541b884fb03c1) (w 0x12f61e48391071a 0x12ea27dc2e70091 0xadc1cc45f38366 0x4540b28138856f))) (q (q (w 0x18460dd84b68733 0x18962a182ed090d 0xab2313c0f307a5 0xeb2156c029005a) (w 0x4641ff43ad8232 0xb0c173856d0ac6 0xec2314c555050a 0xae4315c07f0716)) (q (w 0x18be2a585690c5b 0x15ba314c50f0c52 0x1cc1bb80b70622 0xa142b384f5090a) (w 0xdc056843f0aaa 0x18bc2ae86290a62 0x5cc0cf850f0956 0xb8c2b6456f815a)))))))) (q (q (q (q (q (q (q (w 0x112c2f84629850e 0x17fc14f82ef05e2 0x87c15f8285041a 0xbbc2f084ce8be3) (w 0x17fe284811907fe 0xe6c0bd81650095 0xc8c1f0837904b6 0x15cc12c80b501a2)) (q (w 0xcc01883ab072a 0x5e405983cb0792 0xbc4273848b00f2 0x155c08c83ff05b2) (w 0x26c17e85f10bfe 0x5cc10f85a9078a 0xa141138293015a 0x15642b7854d057e))) (q (q (w 0x17242a6404b894a 0x14441da40b38622 0x141c29481190b6a 0x156402580b30aae) (w 0x16d41d8404b894a 0x141c2a182b900fe 0x1502025c04b01a3 0x604053417b8b4a)) (q (w 0x16f410f85f50b32 0x5ee0bd82f70586 0x151c2a882e9091d 0x10c4240417b82f6) (w 0x9662a0854f078e 0x75424386250c4d 0x17d41e280a70052 0x16f416182f7043e)))) (q (q (q (w 0x123c13b853c84b7 0x96c1b880e90a8e 0xe0c0df835f0a42 0x5ec12c82f70b7a) (w 0x5b4025856f015a 0xe3420a83fb0b2e 0x5ee1c5837b0836 0x15041da8495078d)) (q (w 0x6fc30a42e98a4e 0xc7417482f18b7a 0xdec20f83d902da 0xbc412c42e98716) (w 0x12c2b7817b05d2 0xfec20f83d90b2e 0x5ee1c5837b082a 0xc2403780d30131))) (q (q (w 0xb9c24282ab07de 0x96617b8285057a 0x5cc174c5530a92 0x5ec025856f015a) (w 0xb740c085f482f7 0x16f4113856509e6 0x8d2113c2c305ee 0x16c05b8281005e)) (q (w 0x75c1f4802903fe 0x15842fb821f0bea 0x18ac03f856509e6 0x2b40b9819f02f6) (w 0x12c161856f05ee 0xbdc2de838302be 0x154c113804b0ade 0x15bc025817b0c56))))) (q (q (q (q (w 0xb642cd837e816f 0x14bc01b85e90732 0x2dc1df831d00fe 0x2de0bd862b0526) (w 0x5ee056817304b1 0x9ec18242278a0a 0xb0c2e284cf05d6 0x9b41b642dd843e)) (q (w 0xc2c1a5835904ee 0xb64074838d06fe 0x13842f485e50792 0x13f401b84130a12) (w 0xd7c1b1850d05ba 0x141417b850b0706 0x2dc113850300fe 0x146a05bc04b0ade))) (q (q (w 0x12e408a83990162 0x151a058c4890376 0x165c058825b04b2 0x2b40b982e902da) (w 0x149a058c3790572 0x5cc058852504b2 0x15bc15d82b9015a 0x13f2058c0b70096)) (q (w 0x142c28285030c1e 0xacc15c82bb0162 0x2c6025856f016e 0x12c2b7817b0945) (w 0xb6403a40b78162 0x12a41c585e908ea 0x2b42de81bf039e 0x15bc25184990936)))) (q (q (q (w 0x128415c807f0096 0xdfa025c0b1016e 0x2c6177807586ae 0x17ca059c0b30ab1) (w 0x156c1e485730a2e 0x1e405bc11902f2 0x12c0da848b0aae 0x4c0fb40b38166)) (q (w 0x84c113c2510022 0x2cc2a14213842a 0x2400984108167 0xb642f442158022) (w 0xbf410a835706fe 0x7242d1838706c6 0x12c2ac854d09da 0x157405982b900fe))) (q (q (w 0x96c05b855684b7 0x2ce059807f0096 0xcdc21983530651 0xb0c2cc821f063e) (w 0x159c188855509ea 0x4e40b38568816f 0xdc0d984c1022a 0xf7212dc0b70a62)) (q (w 0xb7600480110026 0xb7203ac2eb00e9 0x7242d1861b06c6 0x102a174c4eb0aa2) (w 0x13c41888363052e 0xbdc2de83830392 0x96c174c07505d2 0xa1415e83fe84b7)))))) (q (q (q (q (q (w 0x6cc26042f185ce 0x15cc2b485170653 0x152c03f81790792 0x158c08c855505e2) (w 0xcde02580b304b6 0x5da053c21f014d 0xd2c03c83230aea 0xc8e0da83c70912)) (q (w 0x15cc28b81b30971 0x150403f81790792 0x153c2a981190646 0xa04161830c82f3) (w 0x104c2bb805b09c6 0x72c27784e9086e 0x9642de81c9039a 0x2b40b9817905ee))) (q (q (w 0x2cc025825b066e 0xa04096805a8167 0xb242db41798b32 0x2cc25241cd85ca) (w 0x128c24c81c90b7a 0x12e02580b30956 0x2ce17782e302dd 0x7f412dc2ef0429)) (q (w 0xcec22582fd0632 0x87c15685a90552 0x12ea156c285057e 0x14d42ab811b0376) (w 0x1e41e6848b02ea 0x14a42e783b1083e 0x13b409482ad0876 0x16d42ae804b015a)))) (q (q (q (w 0x141c2a68559050a 0x7240c98184855b 0xcde27583238252 0x1574025832309d9) (w 0x3442ac82ad06db 0x7f2068c55906da 0xaf414283770632 0x5ba0fec18b05ce)) (q (w 0x8cc2e2834304f6 0x5be161821f0c26 0x14c415b85cd0ac5 0x17640ff837f02de) (w 0x17a41e582d907e6 0x152c03f82b909c2 0x12c09480d103fa 0x1220fec555089e))) (q (q (w 0x14d418c81f7063e 0xa142e4860707de 0x113c06882e7057a 0x147419c42ad8aaa) (w 0xadc2b1831106a6 0x7fc1bf816f0a62 0xf2c16c83f30bb2 0x1fc15c84e10bd2)) (q (w 0x3440fe82ad0a96 0x5be2aa804b0252 0x7f61b18317067d 0x3cc1ae82610615) (w 0x147c0ba40f38376 0x12e4310811b06d6 0xec21b6c34b06b6 0x15041bcc07f0572))))) (q (q (q (q (w 0x1d42a7836d078e 0xd7c1b1838b05ba 0xe1430d85530a0a 0xb721cac0d10b7a) (w 0xdd418b829b04c6 0xb9c1c1833905ea 0x41c0dd86208733 0x3a413b828103ca)) (q (w 0xd7c1c08309060a 0x14140df82c90732 0x7961e3834b05ce 0x15ac1ccc1bb0971) (w 0x107c03c83d90912 0x10f429385cf0762 0x14142a9838b03ca 0x344056817304b2))) (q (q (w 0xcaa0f2c395037e 0x18b42a9439b8a7e 0xcea1dac5050a82 0xefe161821f0966) (w 0xf64243856b0c21 0x173c1d8841f00f2 0x1524292838b0576 0xe940a140798a06)) (q (w 0x35c036809d0a76 0x17c1c581a10346 0xdec27c80b503be 0x8ac07683a705b6) (w 0xf0c0aa85e90376 0x3f420a839107aa 0x7cc12b83ab003e 0xae427083cb07e6)))) (q (q (q (w 0xe2c00a401f80fe 0xdec0058003001a 0x7c2b885cd01e6 0x73c0df817306fe) (w 0xbdc1c1836303aa 0x1fc2f482d901a2 0x17640ff80fd082a 0xae427083cb07e6)) (q (w 0xadc2e68508803f 0x17640ff801f09fa 0xae427083cb07e6 0xed417b83bf00f2) (w 0xe540df81d703ca 0x12c09480d102de 0x17e15c8282803f 0x2b4068825909d5))) (q (q (w 0x1b600f84f502e6 0x173203cc2c3014d 0xf2c1f985d903fe 0x1b427482b909c2) (w 0x9ec205409d803e 0x87c2e2844b0466 0x13bc15b84e30586 0xfcc2ec81ff013a)) (q (w 0x13a415c84e10796 0x7c27a806d09d6 0x13141b3401f81a2 0x1fc15c85e905b2) (w 0xe0c2de854703aa 0xbdc056817304b2 0x13c406885670aa2 0x5ec2a8406d803e))))))) (q (q (q (q (q (q (w 0x27600f80d10ace 0x3a40f1838b0ac9 0x14b42de807d037e 0xb641f983d5056e) (w 0x13842f483cb0722 0x2742a3807f0572 0x159c285806d0abe 0x7e068801f0aa2)) (q (w 0x64c09480450035 0x158c2c485308037 0x155422780450036 0x7c27a8567015a) (w 0xab42b3401b8096 0x6e00d854b09ea 0xba4274858909dd 0x1e4271817304b2))) (q (q (w 0x7c00d83370646 0x116056804b01a2 0x1142a882d109e1 0x6e068801f0036) (w 0x16a00fc197048d 0x8041d740458086 0x1dc000404b8232 0x60bb8175002e)) (q (w 0x27a00bc121027d 0xcea036c6230b7e 0x54c01c40778256 0x146c30a805d01aa) (w 0xf241c683930036 0xebc0ba839107aa 0x17ba01cc16d0272 0x65c036405d8afe)))) (q (q (q (w 0x144a03cc06700db 0xd8c13a407d8776 0xbdc1c182e105d6 0x276008840c80ff) (w 0x16a04fc01b08d1 0x1682053c0ff01ea 0x16a068c1c90142 0x16641e7804302ba)) (q (w 0x15d428b40d78622 0x87c104823681e7 0x124c0dd84c081eb 0x107c04083cd0b06) (w 0x152c15a837b0762 0x155405b85c90a62 0xe2c18880b78aba 0xbc2f340fd8a1e))) (q (q (w 0x107c03983a10186 0x13d4050837b075a 0x3fe00d84710aaa 0x4740618073038d) (w 0xc7c0fd818b007a 0x152c15a85310842 0x46407f855d05e2 0x113c0b680fd0ac6)) (q (w 0x28423f850f0716 0x13d400d84710aaa 0x65c0948182807b 0x4e6162855c81fb) (w 0x28407e84ab007a 0x6c238855509ea 0x4fe00f84aa807b 0x4fc287838b016d))))) (q (q (q (q (w 0x155427a80a10622 0x86a05bc01b08e2 0x92c0618235003a 0x16c11280430502) (w 0x5fc09e401d82be 0x39c00e833f0866 0x87c18f85f506ea 0x152c15a85310842)) (q (w 0x5b408c80ff05e2 0x155427a80a1089e 0x15741c5801b08e2 0x28405b813f0ac6) (w 0x6c238855509ea 0x11c409c803d0a1e 0x762b485550036 0x28404284330311))) (q (q (w 0xca201ec55509ea 0x284064802f0172 0x11c427a81950aaa 0x10e00e85690036) (w 0x12ac07e80410389 0x28422780c90086 0x11c400e81950aaa 0x155409c84f50036)) (q (w 0xf200ec01b08e2 0xf2021c0c1011e 0xc0414e83ef0182 0x13d405082850556) (w 0x175c1d8403d8aaa 0xf42a58081056a 0x143c2aa85990a62 0x13d4227857f025a)))) (q (q (q (w 0x742ae80fb0926 0xa8a01ec01b08e2 0xa1415583010086 0x10e2aa84f50142) (w 0xdd419f815f0315 0x8042988421043e 0xebc0ff80430a96 0x4b401e85630232)) (q (w 0x284227855d0afe 0x6c238855509ea 0x4b42cf403d803a 0xf2021c195014e) (w 0x28400e80430272 0x6c238844f0aaa 0x1554050813f09ea 0x7600d84f508e2))) (q (q (w 0x27c01ec25908c9 0x6c233801d02e6 0x62419a83828087 0x27c17b8459055e) (w 0x21600d8467003a 0x8e402d803b0819 0x16640bc812d0256 0x2940518029043e)) (q (w 0x18c01a822c811f 0xf8c1d9802501e2 0x430b803581aa 0xe741d885d50c2a) (w 0x107c20e83d9079a 0x23c23082b506f6 0x10a422e838b010a 0x27c00d845908ce)))))) (q (q (q (q (q (w 0x116c021846f0526 0x6c0988173033e 0x18e1e681748087 0x11bc042c38b0071) (w 0x10a423185130406 0x18c200832508b6 0x10c23581310c02 0x119c04f803d0036)) (q (w 0xf600e801b02e6 0x10e2a685cb0a85 0xbfc10a80d701e9 0x17d4225828b0056) (w 0x28410f82290b32 0x4dc0a781da80c7 0xbc30a80010212 0x30c1ec83cd0742))) (q (q (w 0xec4074841f00e6 0xe2c0b685d506f6 0x111c03185fb0ab6 0xf4050801d0a32) (w 0x141c27680430a9a 0xbbc2f08214805f 0xa1415583ff05fa 0x2842ab85430232)) (q (w 0xbc01e84ed003a 0xe42ad40438a9a 0xebc10082030b6a 0x14e422385570232) (w 0xbe2838043005e 0xb7c1c580e90a35 0xb742a98621022a 0x1d41ac83530a7e)))) (q (q (q (w 0xbc00e83c7063a 0x153c08c827c8073 0xbc1e3834b0072 0xbd42fc82dc8073) (w 0x9dc30a830d037e 0xe4425e80e907aa 0xe2c00e81750a36 0x4541cd404382da)) (q (w 0xc7403a85530086 0x80c04285528087 0x153c08c83af0402 0x14dc01c85410086) (w 0x132201cc02f0886 0x15fc2c882eb0012 0xaac157828b005a 0xbac205404385ee))) (q (q (w 0x2842bf859105c2 0xd8c1b280430052 0x7401c82f70706 0xe2201cc02f007a) (w 0x10a031c36503aa 0x18c17b838306c6 0x137c17b80a10087 0xf401780390a0a)) (q (w 0x401a402f803a 0xf641e6839d0c2a 0xec420f841d0102 0x154c1c585d506f6) (w 0xb2c16685410a4e 0x119c22185150a9a 0xbc159801b0a0a 0x3c40ff8060806b))))) (q (q (q (q (w 0xf8c1d9832f004a 0x12ec294800106b2 0x150c0408519088e 0x6c2ea861501aa) (w 0x10741ce83d90762 0xdec20f83cd0b06 0x12fc04080208003 0xf342c180010a92)) (q (w 0xb1c1d8837b083e 0xbc159809f0582 0x62da8311006a 0xb1c2a1804b0a51) (w 0x6c23485570582 0x141c01a802f0002 0x862d5837a8003 0x11bc0df80258716))) (q (q (w 0x4162845b0b7a 0x6c01782b3006a 0x4c04e4001803a 0x344000402f8012) (w 0x153404f84ed003a 0x5d407984b8806b 0x154c2a781190366 0x7417481c90b7a)) (q (w 0x102a01cc001006a 0xd8c12f803d85c2 0x40c1c1830d0612 0x13ac22c82f7058a) (w 0x7401a801b0072 0x11c2d640018002 0x7c00084a4806b 0x7e04f854d0142)))) (q (q (q (w 0x97420582fd0b85 0x11c1c7844b0472 0x13b201cc2c7043e 0xb14021401f803e) (w 0x114c25180a105ee 0x7c000801d0036 0xb741af836c8087 0x1241ba82870672)) (q (w 0x7f416582e7078e 0xd411084f70a9e 0x14141c5801b08ce 0x7400f80430252) (w 0x46c1cc84888093 0x8041d883af0102 0x149c0248541056a 0xd411084f70a9e))) (q (q (w 0x14141c5801b08ce 0x1b201ac0430252 0x154c01a81c90336 0x10c00e801b08ce) (w 0x1d414b802e806b 0x4a42c783630622 0x10c00f8035003a 0x6ec22840498036)) (q (w 0xec408d861708aa 0x119415a8201075e 0xefc230817304b2 0x7c01a801d05ee) (w 0x11ac00d80430252 0x6c22d838b0092 0x10c191801b08de 0x4a401a860d003a))))))))) (q (q (q (q (q (q (q (q (w 0xd8c01e40358086 0xbdc1c180750b22 0x10dc18885ed0afe 0x11640008499003e) (w 0xd400e84eb0036 0xb1414284fa807b 0x424c8039003e 0x74275801b08b2)) (q (w 0x164201ec035007a 0x2042bf847905da 0xad41c183b106ca 0x10dc1c5803d09d2) (w 0xe4271801f05ee 0x6c22c80010932 0xd426f801d09d6 0x40c03f84268003))) (q (q (w 0x116416284f30002 0x7400f803509d6 0x1742df40018036 0xb41c185bd02be) (w 0xbdc05082c5055e 0xbdc16282af03ea 0x13c40508559003b 0x42a8856708da)) (q (w 0x6e26e80018036 0x7e044809702c5 0x39201ac31900ed 0xe60c781290632) (w 0xdea01ec08307c9 0x5940f340438af6 0x9e01380448093 0xfa022c1fb0845)))) (q (q (q (w 0x28406380c500ca 0x17618983488097 0x96a030c49d0349 0x6ec256406385c6) (w 0xfd430340778372 0x2060cc860880ff 0x5f2042c2870b61 0x3bc1cf408f8106)) (q (w 0x27e0b4859c813b 0x632053c1090295 0x3ac04e40b781d6 0x3b403d80b4813b) (w 0xa4052805a80f7 0xdc412a8278814b 0x55c09740b986d6 0x18e17380628187))) (q (q (w 0x1752062c19902e1 0x6ac26140c78716 0x3560c7818681a3 0x169a06bc18f048d) (w 0x15ac0d240e5831e 0x3ae1dc840681d3 0x3be04b80890029 0xfc2078c3ef0c39)) (q (w 0x117a079c11702ca 0x3d601b8165077a 0x3ee1ba831901e1 0xfbc14d8207044d) (w 0x145422183e681fb 0x33616a80cc81ff 0x154c07280c70945 0x14dc07f41098aa2))))) (q (q (q (q (w 0x45606384a481ff 0x4ca08cc5bd09d9 0x16d41bd411b822e 0x1cc05a83ab083a) (w 0x3540c7809b02fa 0x16f42ad40d58b7a 0x35408a412f837e 0x3560df81190b7a)) (q (w 0x4bc06a81b909cd 0x16f426a81bf0b7a 0x3b408440d5837e 0x134c27581b90912) (w 0x35615c81bf01aa 0x27a084c1b70975 0x406a41198812 0x4be032823a81ab))) (q (q (w 0xd6c1bf4131820e 0x35427a413785d6 0x12ac06385688273 0x4e415c856701ca) (w 0x6e424981bf01da 0x31e06a801b01aa 0x35604d83a900f5 0x3a2072c04303c1)) (q (w 0xf6406384910716 0x3a60dc822b083e 0x39206dc0db03b1 0x136c0b482b90716) (w 0x3a423b80c700ee 0x3960af81d880ef 0x78a03bc00100ed 0x10e15c838b0086)))) (q (q (q (w 0x1dc27980ed018e 0x4a40c7813a81d3 0x19429780f50952 0x15c425f82c300d2) (w 0x9fc2b083050616 0x31c03a82eb026e 0x16f422685bf05ee 0xac4199829680eb)) (q (w 0xb8414582d70196 0x15941b18075015e 0x16f41c181d7039e 0x1dc07680cf05ee) (w 0x1a4032814080eb 0x3a403a855280cb 0x1dc07680c70086 0x182a034c55b0087))) (q (q (w 0x13b403d8129031e 0xea408a84d50ab2 0xe2c00081e307aa 0x31c02182b900d2) (w 0x35a021c07701da 0x78c2b383d501aa 0x3a40dc849301da 0x175c02182b9018e)) (q (w 0x842b440698086 0x1a425582b9018e 0x1a602185d70086 0x10c034837909b9) (w 0xd42021c0430bae 0x1ac0834069857a 0x1de15e842680eb 0x1dc18280d900e9)))))) (q (q (q (q (q (w 0xaf417b82850556 0x1de0c7817c80eb 0x5fc0868347028d 0x59c08d407b83aa) (w 0x356173829a818f 0xd7206bc3fd0a2d 0x512074c249049e 0xf7207ac1a702b2)) (q (w 0xa8c1428289041e 0xfb208ac2b3053a 0x21413a411b87be 0x7dc0fd829a8273) (w 0x94400980090022 0x26407b80ca8027 0xbd416f811f00e2 0x6dc0d681bb0036))) (q (q (w 0x93c12483c706ba 0xb24143856d07de 0x3ec1bb407185ce 0xb242aa82850ace) (w 0x143a09dc44f05ce 0x9ec2d7413f8362 0xd1c0a3801300ae 0x3f202bc2e70592)) (q (w 0x16ba07ec3750636 0x98c2db827b025e 0x39c1818130825f 0x10bc1c2838307a6) (w 0x39e00682c905ce 0xd0c073829906ed 0x3f4086812f0026 0xf7416482e7078e)))) (q (q (q (w 0x6dc0d5807500ae 0x22409d83c70362 0xb9c0488095012e 0x341ee405780e2) (w 0x4c1a183850b7e 0x21c18781cd0502 0x1d616480d30126 0x15c42dd80a9070d)) (q (w 0x4c204ac075037a 0x4c13185b704f6 0xe1c1c282fb0686 0x2a61e382e70592) (w 0xa64009834506ed 0xc0c11d40e7840e 0xa04182412f8592 0x641e9805b025e))) (q (q (w 0xa6c14480990006 0x2a40e981d101ce 0x6bc17383c70592 0x10bc086824c81cf) (w 0xd1c1a281d900b2 0x4bc2fc8550825f 0xc240e682fb0026 0x6f40698093010e)) (q (w 0xf1c164809501ce 0xd54009408785ce 0x21c049c2e7026e 0x21e12c82c9078e) (w 0x67403a85710151 0xb241e3809305ce 0x4a03ac08704b2 0x7a40e683850686))))) (q (q (q (q (w 0xf1c03a82c903da 0x17f41e3408785ce 0x8d42e081f8812b 0x264001801901ba) (w 0xa6c0f781050512 0xb2413185b704f6 0x660da825905ce 0x72c0f5860507a5)) (q (w 0x21c00c8013012a 0xb9c1648075036a 0x3842c283848033 0x40c173830f0502) (w 0x7a41c240758592 0x734009834300ea 0xb9c16483c70206 0x17f421b85b280eb))) (q (q (w 0xa0406681a9010f 0x2561a3830f0612 0x40405d85bb010d 0x8ea043c0950182) (w 0x98c2db827b017e 0x1d40de80870026 0x24c00c808b0b0e 0x6c17382c9078e)) (q (w 0x155200cc07100ae 0x134a02bc019090a 0x1d624280718002 0xfe41ed81c10819) (w 0x64408a801504d6 0xa242dc817d00f6 0xb24151820f053a 0x56c0868044802b)))) (q (q (q (w 0x6e400a81d900b2 0x16e403a81b10356 0x214049820f0512 0xe141c182fb068e) (w 0x81c09c83c70686 0xb9c164829d0546 0x100a00ac01900ae 0x182200cc0bb00de)) (q (w 0x1a42a840458322 0x159c2ac801503ea 0x1544050801c802b 0x10c23685670ab2) (w 0x6c428580150a8e 0xb0414e401589e2 0x426c401d850a 0x3ac10e4015802a))) (q (q (w 0xf040e4860280af 0x16600680030016 0x112401680690889 0x34001800b0782) (w 0xe5c0008434805b 0xb41f280430856 0xfe421b802b0052 0x16400680030016)) (q (w 0xc4400a4003886e 0x3618b80148017 0x52014c33b0029 0xcf400a402b8672) (w 0x1660948014805b 0x52034c3630029 0x87c00a407586ca 0x216095801480f7))))))) (q (q (q (q (q (q (w 0x52043c1230029 0x4b400a408b824e 0x2562cc80148127 0x5204cc5a50029) (w 0x17ac00a40a98656 0x2fe22580148177 0x52060c4410029 0xc7c00a40cd8b2a)) (q (w 0x3762d6801481a7 0x52070c6130029 0x2f400a40e78bea 0xd601a8014817b) (w 0x52075c5cd0029 0x7f400a41038a6a 0x48e2fc8014822b 0x52093c58f0029))) (q (q (w 0x178400a40398072 0x4ae30c80148253 0x52096c36f0029 0x3541f2401581f6) (w 0x7ec15982b90822 0x356001840d03ee 0x16a07dc00302c5 0xc2d9405b8006)) (q (w 0x4c600185be825f 0x7da09bc00303f5 0xc30e41398006 0x50600184248277) (w 0x3c200fc003003d 0xc00a40f18006 0xe0018064802b 0x135200ec0910039)))) (q (q (q (w 0x122a032c0010362 0x6e425d81438382 0x426a8145836e 0x156c198820d0876) (w 0x141c23480430a86 0x10ec0a2414b80ca 0x15340a5806304e6 0x10c2a1800109aa)) (q (w 0x156c032850708d2 0x40dc84d4828b 0xd7c02c80e08297 0xf5c1c6809f09da) (w 0x50c21d854d03ce 0x11a40b4814b09ce 0x155c03285070716 0x1354084855b028a))) (q (q (w 0x48403c40658002 0x314208855d09da 0x13540328199011e 0x18c00a40658002) (w 0xacc142812906ee 0x12940b285790a9a 0x139c00084d500ca 0x16d402185430296)) (q (w 0x18c022846880c7 0x1e6276800109aa 0x474294807d0265 0x2840258189058e) (w 0x129408b81650a9a 0x18c234819100ca 0x150c276800109aa 0x2842a6406580f2))))) (q (q (q (q (w 0x23404184110256 0x18c234819100ca 0x18e00084d509da 0xa34095817101f5) (w 0x2c2a683770142 0x11a400084d50322 0x6440b840658086 0x155c032854280fb)) (q (w 0x42403c84ed00c6 0x782031c00109aa 0x6c4283406587b2 0x18e00084d500c6) (w 0x9e203cc5930bb9 0x31612982050236 0x18a070c61f0a91 0xf1c03140fb8b7a))) (q (q (w 0x3361ab80cc8213 0x18a08dc2e100c5 0xb24031411d85ce 0x4ce16580628243) (w 0x18a0a1c2eb00c5 0xbdc031414585ca 0x53e17a80628297 0x18a0a9c2fb00c5)) (q (w 0xa04031415585f2 0x566166806282af 0x18a0adc2c300c5 0xaf4031415d858a) (w 0x5be179806282c7 0x18a07cc0f900c5 0x41403140f781ee 0x4060808062820b)))) (q (q (q (w 0x18a0b9c30500c5 0xc2c03141758612 0x5e6183806282ef 0xe0a031c30d00c5) (w 0x6c4266417b8296 0x172429b417f8002 0x60e090811d002a 0x3fc27281910095)) (q (w 0x8f4028804f009a 0x10c23182430482 0x60c299817f09fe 0x1ec01a84e4830f) (w 0x20c04682230a6e 0x60c299804308c6 0x61a0c4c17f09fe 0x10c231818902b2))) (q (q (w 0x5fc27f81830a66 0x5fc00084cc82ff 0xaec2ef853a82ff 0x13fc0db84b501da) (w 0x13340dc81110362 0x9040bf85230002 0x134028804f047a 0x174429b41118486)) (q (w 0x4266819100b2 0x6fc2ed80fe82ff 0x6440bf849f093a 0x91420783d909ca) (w 0x144027804d0716 0x13341218241047a 0x6dc25a81690002 0x426681b109fe)))))) (q (q (q (q (q (w 0x13629d811108c6 0x5ca027c065081d 0x1fa028c17500d6 0x55c11c4065850a) (w 0x55402d802700d7 0x3e402d407f858e 0x115402184b081f3 0x446169837681ff)) (q (w 0x14a0aac04d06d1 0x13405b4053809a 0x136026809c816f 0x2c408e84c504e9) (w 0x5b41c581e6813b 0x5600a85c88163 0x12c09e80830865 0x13d40c885d10142))) (q (q (w 0x426e855502ba 0x644050803e827b 0x4f426e85550202 0x24c03f403f8002) (w 0x28404a807b055e 0x6e4243407f82b2 0x152c1af817a827b 0x15041eb838d013e)) (q (w 0x4f41c580ed03ce 0x150209ec1b7096e 0x66427480590ba2 0x140c070813d08ca) (w 0x15242a281b70362 0x140424e413d8942 0x35c2a583d50812 0x59c0d885030716)))) (q (q (q (w 0x6dc25b834f027a 0xdfa09ec5490a8a 0x50c087417b8286 0x2fc087417f8236) (w 0x2c2a0807b052e 0x39205fc13d019a 0xe1c1c181ab01ee 0x46c0a781b102ea)) (q (w 0x2fe05f854a819b 0xf2072c1b10a05 0x1f42e8804b010a 0x43c1ab817a807b) (w 0x52c066838300d2 0x33609e815d0a96 0x57406681910079 0x45408580f4807b))) (q (q (w 0x3361a980c10246 0xd7c0df804f06d5 0x43c0a78383070e 0x5fc1bf834b06ae) (w 0x6c428180e10716 0x152409e81b7019a 0x2fc01e82210a96 0xaec0e080e4807b)) (q (w 0x2fc292803d08ca 0x15240db84b7090e 0x4268403d8372 0x3141b9403d807a) (w 0x13e1c68573064e 0x13d402c85d10aa9 0x1dc27a40bf8332 0x6ac0ee8039003e))))) (q (q (q (q (w 0x4fc021854b09ea 0x86201cc0bf08e2 0x22407882a10242 0x161a002c005001e) (w 0x18a044c133023a 0x2ba05fc10102ae 0x36a057c1430236 0x316098812f02be)) (q (w 0x5d2066c383070e 0x3ec1c18051018a 0xa2409b40c582ba 0x40407b805a81c3) (w 0x11c0ac80c881cb 0x1b402080dc808f 0x57402540418aaa 0x65c02c85d080db))) (q (q (w 0xe2c26d40418082 0x1b60c8806c8193 0x461ab83530021 0xc5206ec1630029) (w 0x4140f84101850a 0x41407c81f0820b 0xa9c08e829081f3 0x3c05d810b022a)) (q (w 0x1a4060838301ea 0x3e1be824f0246 0x2ec07880010959 0x28409540c1823a) (w 0x5c4047826b0972 0x3c625680ff0322 0x12e414281630181 0x7a060c0f1096e)))) (q (q (q (w 0x63c0be80910832 0x58c30340f1850a 0x6c400080c081eb 0x3062578001095a) (w 0xa7207fc1210c51 0xa7a082c28502c6 0xf1204bc20f012e 0x6cc060410b82c6)) (q (w 0x4860988184821f 0x502091c1ad0181 0x8bc0b9412f82a6 0x181c0a583c50263) (w 0x134426584dd023a 0xacc15c82bb09a6 0x3e40978386826f 0x119c021854081f3))) (q (q (w 0x4f6021846a825f 0x3120a0c0410985 0x3241bd40c58296 0x5fe0db80c08193) (w 0x63c02c80670241 0xac41c0818a80cf 0xacc01240a38146 0x1ec0df83810552)) (q (w 0xa94105802e804b 0x62c052838705fa 0x1d4051840d004a 0x454014802d06ea) (w 0x114c09a845b00f6 0x115c238846700ce 0x35c08c40258002 0xd420640298716)))))))) (q (q (q (q (q (q (q (w 0x56c233807b01a6 0x52c233402d88ce 0xec035403588e2 0x1ec0ad80e7014a) (w 0x9423380350126 0xba003c02d000e 0x115a012c11b0286 0xbe0db802d8002)) (q (w 0x5a41c5834b06d5 0x30401681b108b6 0xd61af846f005e 0xd41bf800f0049) (w 0x11c4233814b0706 0xe2c0f083d7071a 0xb40d8845b02d2 0x6fc237802f0182))) (q (q (w 0x9407d8466804b 0x4dc22b402588e2 0xbe00084da805b 0x3c403b831501dd) (w 0x3bc07a8418806b 0xd41ae843904ca 0xdfc0788377068a 0x2b400084db023a)) (q (w 0x182426d403589e6 0x6dc01a403b8002 0x426d803b08de 0x38c023826e806b) (w 0x57c066805b00c6 0x3141c180550286 0x1040ae814b01f6 0x10c23785690aa6)))) (q (q (q (w 0xd628680350a92 0x136c01a818f09e5 0x49407c40358002 0x13cc2b481930392) (w 0x6ac26d4035806a 0x18a01ac0350002 0x6c4286403b84de 0x154a031c5490086)) (q (w 0x19e0d8837d018a 0x19c1bf800f015d 0x18c2378569036e 0x18e1ad80c0801f) (w 0x302033c149028d 0x5241ae406b8376 0x2961aa80c08147 0x302057c14904d9))) (q (q (w 0x52407440c1825a 0x994133829a818b 0x151409e8508819b 0x2ec00f807681a7) (w 0xd4254407781e2 0x3a60af80e481cf 0x11ea077c1dd04d1 0xe2c03040f18356)) (q (w 0xf6c05e8491037e 0x9a41b08171011e 0x644115841f07b2 0x11dc134804308a2) (w 0x10423940618002 0x9a4021845100c2 0x18623c800108ee 0x11e40308077090d))))) (q (q (q (q (w 0x21400f817c817b 0x127423c81bf030a 0xf6403084870716 0x11f4248822b083e) (w 0x2f60d280bd08e6 0x8fc1a082050641 0x2e404c821d091a 0x29c01b80310906)) (q (w 0xe8c1db840507d6 0x13405b805302aa 0x70c0c8845102d6 0x2c40f0816108f2) (w 0xf640308487085a 0x10541fd841f0742 0xe2c115841b071a 0x63c239404d82da))) (q (q (w 0x1244078804d08f2 0x11da026c0bd08fa 0x272026c04d0002 0x1842438103050e) (w 0x1604087804c80a7 0x1234115841f079a 0x3bc026405380a6 0x8a026c05308ee)) (q (w 0x5341a6811300ae 0x10541d083fb018e 0x8e1a78117083e 0xae401f8007087d) (w 0x10241b5802306f6 0x59c1a784f501ae 0xa1409480b2800f 0x426e8555002a)))) (q (q (q (w 0xdac011837b0566 0x1c06b854b0812 0xe2c0bf834f02ce 0x1e01c84ab0ad2) (w 0x158a01cc03f09e9 0x132003c13f000e 0x3fc13a403f8372 0x177c1ab8353087e)) (q (w 0x6e402680ed0212 0x6c428780430a96 0x11c42b4800702fe 0x1ac02640078072) (w 0x1e003801a8073 0x9c200dc15d0945 0x12c04680830256 0x12640c8801b0142))) (q (q (w 0xa54251804308a6 0x47400a84a28037 0x56159801b0942 0x39c0e0804508a5) (w 0xfc00a817f0932 0x5614a801b0942 0x143200dc0010985 0x1412025c165015e)) (q (w 0x50c267404d825e 0x1406540538236 0x4a002c1b90356 0x2aa009c11d0266) (w 0x6606c8019020a 0xaa02bc0870219 0x52c00340618126 0x21e056843d00d7)))))) (q (q (q (q (q (w 0x21c14d825d02e5 0x17c14282b3028a 0xaaa043c0ad087a 0x354037809380d6) (w 0xa141f781050202 0xacc043811d00ca 0x17e02f80ad087a 0x1422037c00f005d)) (q (w 0x10c01240878362 0xe2c2b04099807a 0x29e0a78006813b 0x172055c00f09b5) (w 0x38409d405d86a6 0x2be0ac80be815b 0x174a00bc18f002d 0xafc2c540b18016))) (q (q (w 0x2de0e480068167 0x1a03ac075000d 0x1a400340b983ae 0x2f60a9800680d3) (w 0x1a05fc385000d 0xe0c00340c7870e 0x32e06780ca800f 0x2fa067c0cf020d)) (q (w 0x33403240d586be 0x58c0494065850a 0x2dc0634093850a 0x366035810a819b) (w 0xf2070c06b000d 0xf642c640e78086 0x409b80c9083e 0x3c603580c681df)))) (q (q (q (w 0xafc04b80fd0159 0xd842774097850a 0x37c00240918122 0x3f40b7811f0166) (w 0xa6c00f820706ee 0x153c14285e3057e 0xf5420b85cf0a56 0x2740bf84a70092)) (q (w 0x24423580ed023a 0x640bc4005807e 0x7c118822f002e 0x24c06c806b01ea) (w 0xacc02f854f020a 0x14048846b023a 0x79c0b48560800b 0x26c05a83a907aa))) (q (q (w 0xa14076809d0556 0x11ac0bf807302c6 0x414002803f0122 0x162a7806b023a) (w 0x2141e8808d00d9 0x6442a785d1011e 0x13bc0ee800501a6 0x29c0664005810e)) (q (w 0x1400084d6802f 0x5d407b80ca800b 0x7e05080928033 0x352024c07501c9) (w 0x7c00d405f837e 0x4263401f80e2 0x1c2039c03f00db 0x1cc014835f01c2))))) (q (q (q (q (w 0xfc002829300de 0x1bc00f803c80df 0x125a037c039007e 0x1be037803f0002) (w 0x4dc06480230051 0xfc0008005005e 0x1cc0378039004a 0x400a84968047)) (q (w 0x382011c023005f 0x1be029850500d2 0x3840ba80e9018d 0x144067407380d6) (w 0x1a4029408582ea 0x14140ae80e100e6 0x14c0718084810f 0x56c0638069055e))) (q (q (w 0x141403580e100f6 0x21c012807909fa 0x5fc1a7804b022e 0x4c4032404b8a1a) (w 0x1ac06c816301ea 0xf4084811d0a0a 0x14011806d0096 0x1d405c805a8097)) (q (w 0x1e600380c7015e 0x50c08d806907ed 0x574000807301c2 0x6fc05f408580e2) (w 0x35c1af83d5093a 0xe2c002817f0052 0x94042804b001e 0xa6025803d0086)))) (q (q (q (w 0x114275401f803e 0xa400f811d003a 0xf641c58150803b 0x4dc064841f09b6) (w 0xf5a00fc0250002 0xcc01b8031009e 0x59408b80f303ce 0x7a018c38b069e)) (q (w 0x74025802302fe 0x19404b83768067 0x3142a9828502c6 0x3b4018811d0212) (w 0xcc0028293004a 0x12c014801d003e 0x6200ec02f0046 0x6608e81330112))) (q (q (w 0x11a00fc17f00d9 0x57c06d81d901c6 0x8e03580e1018e 0x57c06d80550075) (w 0x1cc07080c70286 0x31a014c06b02ba 0xc0bb402f837e 0xd0c051805904c2)) (q (w 0x131c0c7806f06fe 0x57c05c805b0002 0x141403580e1018e 0xe26f801f003a) (w 0x130c01481990045 0x94275800101a2 0x74001803d0086 0xf402180250082))))))) (q (q (q (q (q (w 0x47a00fc01d0006 0x4e00980a70032 0xe340f0805f013d 0x32420f841b07b2) (w 0x5a40008141005a 0xd41c58039007e 0x29409180128033 0x78a009c10900c6)) (q (w 0x32420f83d9005e 0x9d409b80ed014e 0x18c00980250002 0x4e084817f014a) (w 0x8e00080810281 0x3bc06e807709d5 0x4c0b48023004a 0x47401a838b0032))) (q (q (w 0x1400e8003003e 0x1605383f68007 0x1c2009c069017d 0x2dc00d401981e2) (w 0x6c400c80030362 0x1a401540038006 0x9bc0bb400d801a 0x761ab80028033)) (q (w 0xa00fc2110005 0x171c001402386a6 0xae10980028053 0xa016c32d0005) (w 0x254001402f81d6 0xce05480028063 0xa005c00b0005 0x1fc0014035824e)))) (q (q (q (w 0xe60818002806f 0xa008c0110005 0x304001403b8162 0xe02e8002807f) (w 0xa1c2be80bb0271 0xcc01780230056 0x9d2014c00b0052 0xd2015c01d0046)) (q (w 0xe201ac0750116 0x740bd40458516 0x31c0098004808f 0xe2c15a8021037e) (w 0xf424b84c70996 0x2c02b40058052 0x13e2be80108097 0x31c02a80db0031))) (q (q (w 0xec004811b014e 0x19c025804f0272 0x7401180350356 0x2c01f8033005e) (w 0xa004c01b0362 0xe034800d0186 0x29c0ba8049000d 0x6fc01040078236)) (q (w 0x1c06382b3002a 0xa4007838b014e 0x137c02180250816 0xf400480470006) (w 0xe014801b0362 0x26005807500c1 0x42006c1390059 0x3e01c8033051e))))) (q (q (q (w 0x5c023800107ed 0x4600180b70026 0x4e014809900da 0x340ab801f0475) (w 0x2f405d802700b6 0x2400380790522 0x2c0078159006e 0x2600180130052)) (q (w 0xa405580470009 0x10400880090002 0xaba000c0030026 0x3c4035815b0302) (w 0xa4026803100f6 0x20c0038290800b 0x140ac803706c2 0x401c81b10052))) (q (q (w 0x14413740058006 0x11408882cf02e6 0x14023837f0056 0x132003c00b0052) (w 0x1c029806901c2 0xa40d8802501ce 0x85c01640078002 0x14003807d008e)) (w 0xc014800b0002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2369363 : (runProg 5 (evenMask 217) (s2369363,get4 s2369363 0) p2369363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h48 h52 h58 h59 h60 h63 h82 h89 h94 h116 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369363 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1726,Z3783,(R (R u1 Z18 1) u5 5)⟩,⟨Z459,Z2055,Z3967,Z459⟩,⟨Z802,Z2465,Z4069,Z802⟩,⟨Z1384,Z3257,Z1384,Z1384⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1813,Z3866,(R u7 (R u1 Z99 1) 7)⟩,⟨Z529,(R Z2168 u122 122),Z3990,Z529⟩,⟨Z945,(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z4102 u63 63),Z945⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3385,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z184,(R u37 Z1879 37),Z3922,Z184⟩,⟨Z584,Z2253,(R Z4016 u63 63),Z584⟩,⟨(R Z1021 u116 116),(R u37 Z2703 37),(R Z4132 u43 43),(R Z1021 u116 116)⟩,⟨Z1555,Z3515,Z1555,Z1555⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1934 101),Z3948,(R u7 Z341 7)⟩,⟨(R u71 Z746 71),(R u126 Z2358 126),(R Z4037 u27 27),(R u71 Z746 71)⟩,⟨Z1187,(R (R Z2832 u51 51) u63 63),(R Z4154 u120 120),Z1187⟩,⟨(R (R Z1628 u28 28) u30 30),Z3641,(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1750,Z3828,(R u65 Z23 65)⟩,⟨Z476,(R u121 Z2100 121),(R Z3972 u43 43),Z476⟩,⟨(R u1 Z814 1),(R Z2484 u128 128),Z4073,(R u1 Z814 1)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z3263 u123 123) u125 125),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1839 u52 52),Z3895,(R u71 (R u65 Z125 65) 71)⟩,⟨Z541,(R Z2217 u123 123),(R Z3995 u120 120),Z541⟩,⟨Z952,(R (R Z2588 u116 116) u122 122),(R Z4107 u48 48),Z952⟩,⟨(R (R Z1499 u89 89) u125 125),Z3434,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨Z189,(R u101 Z1891 101),(R Z3926 u48 48),Z189⟩,⟨Z597,Z2260,Z4021,Z597⟩,⟨Z1076,(R Z2748 u125 125),(R Z4136 u120 120),Z1076⟩,⟨Z1586,Z3568,Z1586,Z1586⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u7 Z1962 7) 37),(R Z3953 u48 48),(R u71 Z368 71)⟩,⟨Z758,Z2368,(R Z4041 u27 27),Z758⟩,⟨Z1197,(R Z2856 u120 120),(R (R Z4164 u63 63) u120 120),Z1197⟩,⟨(R u94 Z1633 94),Z3665,(R u94 Z1633 94),(R u94 Z1633 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1754,Z3854,(R u65 Z32 65)⟩,⟨Z482,Z2112,(R Z3976 u120 120),Z482⟩,⟨Z866,(R u121 Z2516 121),Z4083,Z866⟩,⟨Z1423,Z3333,Z1423,Z1423⟩⟩,⟨⟨Z155,Z1848,Z3900,Z155⟩,⟨Z564,(R Z2222 u123 123),Z4002,Z564⟩,⟨Z970,(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z4113 u63 63),Z970⟩,⟨(R u126 (R u94 Z1539 94) 126),Z3469,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 (R Z1904 u69 69) 101),Z3939,(R u7 Z316 7)⟩,⟨(R Z678 u30 30),(R u37 Z2285 37),Z4025,(R Z678 u30 30)⟩,⟨(R u7 Z1148 7),(R Z2778 u62 62),(R (R Z4142 u43 43) u51 51),(R u7 Z1148 7)⟩,⟨Z1594,Z3613,Z1594,Z1594⟩⟩,⟨⟨(R u65 Z418 65),(R u101 (R u71 Z1997 71) 101),(R Z3959 u63 63),(R u65 Z418 65)⟩,⟨(R Z780 u48 48),(R u126 Z2374 126),(R (R Z4045 u27 27) u51 51),(R Z780 u48 48)⟩,⟨Z1225,(R Z2884 u52 52),Z1225,Z1225⟩,⟨(R Z1657 u128 128),Z3712,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1761,Z3861,(R u65 Z63 65)⟩,⟨Z487,Z2152,(R Z3982 u27 27),Z487⟩,⟨Z879,(R u121 Z2529 121),(R Z4089 u48 48),Z879⟩,⟨Z1434,Z3353,Z1434,Z1434⟩⟩,⟨⟨Z163,(R Z1869 u116 116),Z3910,Z163⟩,⟨(R Z572 u28 28),(R u60 Z2239 60),(R Z4009 u43 43),(R Z572 u28 28)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2642 u116 116) u123 123),(R Z4118 u48 48),(R (R Z996 u28 28) u52 52)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3506,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 Z1911 37),(R Z3943 u27 27),(R u71 Z328 71)⟩,⟨(R u71 Z736 71),Z2329,(R Z4029 u51 51),(R u71 Z736 71)⟩,⟨(R u71 Z1169 71),(R u126 Z2797 126),(R (R Z4148 u48 48) u51 51),(R u71 Z1169 71)⟩,⟨Z1600,Z3619,Z1600,Z1600⟩⟩,⟨⟨Z452,(R Z2033 u48 48),(R Z3963 u27 27),Z452⟩,⟨Z794,Z2415,(R Z4061 u120 120),Z794⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u60 (R u59 Z3058 59) 60),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3763,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1732,Z3810,(R u65 Z19 65)⟩,⟨Z469,(R Z2060 u120 120),Z3968,Z469⟩,⟨Z803,Z2470,Z4070,Z803⟩,⟨(R Z1388 u89 89),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1814,Z3868,(R u7 (R u1 Z100 1) 7)⟩,⟨Z535,(R Z2169 u122 122),(R Z3991 u43 43),Z535⟩,⟨Z947,(R (R (R Z2563 u49 49) u52 52) u58 58),Z4103,Z947⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3388,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z185,(R u37 Z1880 37),(R Z3923 u43 43),Z185⟩,⟨Z594,Z2254,(R Z4017 u27 27),Z594⟩,⟨Z1038,(R u101 Z2729 101),(R Z4133 u48 48),Z1038⟩,⟨Z1556,Z3563,Z1556,Z1556⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1936 101),Z3949,(R u7 Z343 7)⟩,⟨(R u71 Z748 71),(R u126 Z2361 126),(R Z4038 u27 27),(R u71 Z748 71)⟩,⟨Z1189,Z2843,(R Z4157 u63 63),Z1189⟩,⟨(R (R Z1629 u28 28) u30 30),Z3644,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1751,Z3829,(R u65 Z25 65)⟩,⟨Z479,(R u121 Z2102 121),(R Z3973 u48 48),Z479⟩,⟨(R u65 Z849 65),(R Z2485 u128 128),(R Z4074 u51 51),(R u65 Z849 65)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u60 Z3282 60),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1842 u52 52),Z3896,(R u71 (R u65 Z126 65) 71)⟩,⟨Z544,(R Z2219 u123 123),(R Z3998 u63 63),Z544⟩,⟨Z958,(R (R (R Z2589 u82 82) u116 116) u122 122),Z4108,Z958⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3437,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1892 101),Z3928,(R Z270 u5 5)⟩,⟨(R Z646 u69 69),Z2262,Z4022,(R Z646 u69 69)⟩,⟨Z1083,Z2753,(R Z4139 u63 63),Z1083⟩,⟨Z1588,Z3569,Z1588,Z1588⟩⟩,⟨⟨(R u71 Z369 71),(R u37 (R u7 Z1971 7) 37),Z3954,(R u71 Z369 71)⟩,⟨Z764,(R u126 Z2369 126),(R (R Z4042 u27 27) u43 43),Z764⟩,⟨Z1199,(R Z2881 u52 52),Z1199,Z1199⟩,⟨(R u94 Z1635 94),Z3689,(R u94 Z1635 94),(R u94 Z1635 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1755,Z3858,(R u65 Z33 65)⟩,⟨Z484,Z2117,(R Z3979 u63 63),Z484⟩,⟨Z868,(R u121 Z2519 121),Z4086,Z868⟩,⟨Z1425,Z3335,Z1425,Z1425⟩⟩,⟨⟨Z158,(R Z1865 u116 116),Z3902,Z158⟩,⟨(R Z567 u28 28),Z2223,Z4004,(R Z567 u28 28)⟩,⟨(R (R Z992 u28 28) u52 52),Z2632,Z4114,(R (R Z992 u28 28) u52 52)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z3470,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 Z1906 37),Z3940,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u94 Z690 94),(R u101 Z2313 101),(R Z4026 u43 43),(R u94 Z690 94)⟩,⟨(R u7 Z1149 7),(R u126 Z2784 126),(R (R Z4143 u43 43) u120 120),(R u7 Z1149 7)⟩,⟨Z1595,Z3615,Z1595,Z1595⟩⟩,⟨⟨Z440,(R u101 (R u71 Z1999 71) 101),Z3960,Z440⟩,⟨Z788,Z2409,(R (R Z4046 u27 27) u120 120),Z788⟩,⟨Z1288,(R Z2885 u52 52),Z1288,Z1288⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3713,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1763,Z3862,(R u65 Z65 65)⟩,⟨Z493,(R Z2164 u122 122),Z3984,Z493⟩,⟨Z882,(R u121 Z2532 121),(R Z4090 u48 48),Z882⟩,⟨Z1437,Z3380,Z1437,Z1437⟩⟩,⟨⟨Z180,(R Z1870 u116 116),Z3914,Z180⟩,⟨Z573,(R u60 Z2243 60),(R Z4010 u48 48),Z573⟩,⟨(R Z1017 u82 82),(R (R Z2644 u116 116) u123 123),(R Z4124 u120 120),(R Z1017 u82 82)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3509,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1915 37),Z3945,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z739 71),Z2336,(R Z4030 u120 120),(R u71 Z739 71)⟩,⟨(R u71 Z1172 71),(R u126 Z2799 126),(R (R Z4149 u48 48) u120 120),(R u71 Z1172 71)⟩,⟨Z1603,Z3620,Z1603,Z1603⟩⟩,⟨⟨Z453,Z2048,Z3964,Z453⟩,⟨Z797,Z2418,Z4066,Z797⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u60 (R (R (R Z3078 u28 28) u52 52) u58 58) 60),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3776,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1734,Z3824,(R u65 Z21 65)⟩,⟨Z470,(R u121 Z2093 121),Z3969,Z470⟩,⟨Z804,(R Z2482 u128 128),(R Z4071 u43 43),Z804⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1817,Z3875,(R u7 (R u1 Z101 1) 7)⟩,⟨Z538,Z2203,(R Z3992 u48 48),Z538⟩,⟨Z948,(R (R (R Z2565 u49 49) u52 52) u58 58),Z4105,Z948⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z3425,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z186,(R u37 Z1885 37),(R Z3924 u43 43),Z186⟩,⟨Z595,Z2256,Z4018,Z595⟩,⟨(R Z1070 u69 69),(R u101 Z2732 101),Z4134,(R Z1070 u69 69)⟩,⟨Z1584,Z3564,Z1584,Z1584⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1937 101),Z3951,(R u71 Z365 71)⟩,⟨(R u71 Z749 71),Z2366,(R Z4039 u27 27),(R u71 Z749 71)⟩,⟨Z1193,Z2850,(R (R Z4158 u51 51) u120 120),Z1193⟩,⟨(R Z1631 u28 28),Z3658,(R Z1631 u28 28),(R Z1631 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1752,Z3830,(R u65 Z26 65)⟩,⟨Z480,(R u121 Z2106 121),Z3974,Z480⟩,⟨(R (R Z859 u82 82) u89 89),(R Z2486 u128 128),(R Z4075 u120 120),(R (R Z859 u82 82) u89 89)⟩,⟨Z1421,Z3318,Z1421,Z1421⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1843 u52 52),Z3897,(R u71 (R u65 Z127 65) 71)⟩,⟨Z546,(R Z2220 u123 123),Z3999,Z546⟩,⟨Z961,(R (R (R Z2591 u82 82) u116 116) u122 122),(R Z4109 u51 51),Z961⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3439,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1899 101),(R Z3932 u120 120),(R u7 Z306 7)⟩,⟨(R Z647 u69 69),Z2267,Z4023,(R Z647 u69 69)⟩,⟨(R u7 Z1139 7),Z2760,(R (R Z4140 u43 43) u48 48),(R u7 Z1139 7)⟩,⟨Z1589,Z3570,Z1589,Z1589⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R u7 Z1974 7) 37),(R Z3955 u51 51),(R u1 Z398 1)⟩,⟨Z770,(R u126 Z2371 126),(R (R Z4043 u27 27) u48 48),Z770⟩,⟨Z1200,(R Z2882 u52 52),Z1200,Z1200⟩,⟨(R u94 Z1644 94),Z3691,(R u94 Z1644 94),(R u94 Z1644 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1758,Z3859,(R (R u65 Z34 65) u69 69)⟩,⟨Z485,(R (R Z2140 u41 41) u58 58),Z3980,Z485⟩,⟨Z875,(R u121 Z2523 121),(R Z4087 u43 43),Z875⟩,⟨Z1426,Z3337,Z1426,Z1426⟩⟩,⟨⟨Z160,Z1866,Z3904,Z160⟩,⟨(R Z569 u28 28),(R u60 Z2237 60),Z4006,(R Z569 u28 28)⟩,⟨(R (R Z994 u28 28) u52 52),Z2639,Z4115,(R (R Z994 u28 28) u52 52)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z3500,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1908 37),Z3941,(R u71 Z320 71)⟩,⟨(R u7 Z713 7),(R u101 Z2317 101),(R Z4027 u48 48),(R u7 Z713 7)⟩,⟨(R u71 Z1163 71),(R u126 Z2788 126),(R (R Z4146 u43 43) u63 63),(R u71 Z1163 71)⟩,⟨Z1597,Z3616,Z1597,Z1597⟩⟩,⟨⟨Z444,(R u101 (R u71 Z2000 71) 101),Z3961,Z444⟩,⟨Z790,Z2411,(R (R Z4049 u27 27) u63 63),Z790⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u121 Z2942 121),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3742,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1791 u43 43) u51 51),Z3863,(R u65 Z70 65)⟩,⟨(R (R Z519 u27 27) u43 43),(R Z2166 u122 122),Z3986,(R (R Z519 u27 27) u43 43)⟩,⟨Z917,Z2541,Z4092,Z917⟩,⟨(R Z1443 u124 124),Z3382,(R Z1443 u124 124),(R Z1443 u124 124)⟩⟩,⟨⟨Z182,(R u37 Z1873 37),Z3919,Z182⟩,⟨Z575,Z2250,Z4011,Z575⟩,⟨(R (R Z1018 u82 82) u116 116),(R (R Z2645 u116 116) u123 123),(R Z4125 u120 120),(R (R Z1018 u82 82) u116 116)⟩,⟨(R u94 Z1547 94),Z3510,(R u94 Z1547 94),(R u94 Z1547 94)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1932 101),Z3946,(R u7 Z339 7)⟩,⟨(R u71 Z740 71),(R (R Z2353 u48 48) u62 62),(R Z4033 u63 63),(R u71 Z740 71)⟩,⟨(R u71 Z1174 71),(R Z2802 u120 120),(R (R Z4152 u48 48) u63 63),(R u71 Z1174 71)⟩,⟨Z1606,Z3633,Z1606,Z1606⟩⟩,⟨⟨Z455,Z2050,Z3965,Z455⟩,⟨Z799,Z2420,Z4067,Z799⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R u126 (R u94 Z3204 94) 126),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3778,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1749,Z3825,(R u65 Z22 65)⟩,⟨Z473,(R u121 Z2096 121),Z3971,Z473⟩,⟨Z805,Z2483,(R Z4072 u48 48),Z805⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1818,Z3881,(R u71 (R u65 Z115 65) 71)⟩,⟨Z540,Z2207,Z3993,Z540⟩,⟨Z950,(R (R Z2567 u52 52) u58 58),(R Z4106 u43 43),Z950⟩,⟨(R u94 Z1475 94),Z3433,(R u94 Z1475 94),(R u94 Z1475 94)⟩⟩,⟨⟨Z187,(R u37 (R Z1888 u5 5) 37),(R Z3925 u48 48),Z187⟩,⟨Z596,Z2258,Z4019,Z596⟩,⟨(R Z1073 u69 69),(R u101 Z2736 101),(R Z4135 u51 51),(R Z1073 u69 69)⟩,⟨Z1585,Z3566,Z1585,Z1585⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1939 101),(R Z3952 u43 43),(R u71 Z366 71)⟩,⟨(R u71 Z751 71),(R u126 Z2367 126),(R Z4040 u27 27),(R u71 Z751 71)⟩,⟨Z1195,(R Z2855 u120 120),(R (R Z4161 u51 51) u63 63),Z1195⟩,⟨(R (R Z1632 u28 28) u30 30),Z3663,(R (R Z1632 u28 28) u30 30),(R (R Z1632 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1753,Z3832,(R u65 Z31 65)⟩,⟨Z481,(R u121 Z2109 121),(R Z3975 u51 51),Z481⟩,⟨Z865,(R Z2487 u128 128),(R Z4078 u63 63),Z865⟩,⟨Z1422,Z3319,Z1422,Z1422⟩⟩,⟨⟨Z141,Z1845,Z3898,Z141⟩,⟨Z557,(R Z2221 u123 123),(R Z4000 u27 27),Z557⟩,⟨Z964,(R (R Z2592 u82 82) u122 122),(R Z4110 u120 120),Z964⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3456,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1901 101),(R Z3938 u63 63),(R u7 Z315 7)⟩,⟨Z652,(R Z2273 u124 124),Z4024,Z652⟩,⟨(R u7 Z1146 7),Z2766,(R Z4141 u43 43),(R u7 Z1146 7)⟩,⟨Z1592,Z3589,Z1592,Z1592⟩⟩,⟨⟨(R u65 Z415 65),(R u101 (R u71 Z1988 71) 101),(R Z3956 u120 120),(R u65 Z415 65)⟩,⟨Z775,(R u126 Z2372 126),(R Z4044 u27 27),Z775⟩,⟨Z1213,Z2883,Z1213,Z1213⟩,⟨(R u94 Z1646 94),Z3708,(R u94 Z1646 94),(R u94 Z1646 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1760,Z3860,(R u1 Z43 1)⟩,⟨Z486,(R (R Z2141 u41 41) u58 58),Z3981,Z486⟩,⟨Z877,(R u121 Z2525 121),(R Z4088 u43 43),Z877⟩,⟨Z1428,Z3339,Z1428,Z1428⟩⟩,⟨⟨Z161,(R Z1868 u116 116),(R Z3906 u27 27),Z161⟩,⟨(R Z570 u28 28),Z2238,Z4008,(R Z570 u28 28)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2641 u116 116) u123 123),(R Z4116 u43 43),(R (R Z995 u28 28) u52 52)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z3501,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1910 37),Z3942,(R u71 Z321 71)⟩,⟨(R u7 Z716 7),(R Z2325 u125 125),Z4028,(R u7 Z716 7)⟩,⟨(R u71 Z1167 71),(R u126 Z2796 126),(R Z4147 u48 48),(R u71 Z1167 71)⟩,⟨Z1598,Z3617,Z1598,Z1598⟩⟩,⟨⟨Z450,Z2011,Z3962,Z450⟩,⟨Z791,Z2414,Z4050,Z791⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3756,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1799,Z3864,(R u7 (R u1 Z89 1) 7)⟩,⟨Z525,(R Z2167 u122 122),Z3988,Z525⟩,⟨(R (R Z943 u27 27) u51 51),Z2560,(R Z4096 u120 120),(R (R Z943 u27 27) u51 51)⟩,⟨(R Z1446 u124 124),Z3384,(R Z1446 u124 124),(R Z1446 u124 124)⟩⟩,⟨⟨Z183,(R u37 Z1876 37),Z3920,Z183⟩,⟨Z583,Z2251,(R Z4013 u120 120),Z583⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z2646 u123 123),(R Z4131 u63 63),(R (R Z1020 u82 82) u116 116)⟩,⟨Z1553,Z3512,Z1553,Z1553⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1933 101),Z3947,(R u7 Z340 7)⟩,⟨(R u71 Z742 71),Z2356,(R Z4035 u27 27),(R u71 Z742 71)⟩,⟨(R u71 Z1175 71),Z2806,(R Z4153 u51 51),(R u71 Z1175 71)⟩,⟨(R (R Z1627 u28 28) u30 30),Z3635,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩⟩,⟨⟨Z456,Z2052,Z3966,Z456⟩,⟨Z801,Z2427,Z4068,Z801⟩,⟨Z1372,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z1372,Z1372⟩,⟨Z1712,Z3780,Z1712,Z1712⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2369363 ok2369363)
