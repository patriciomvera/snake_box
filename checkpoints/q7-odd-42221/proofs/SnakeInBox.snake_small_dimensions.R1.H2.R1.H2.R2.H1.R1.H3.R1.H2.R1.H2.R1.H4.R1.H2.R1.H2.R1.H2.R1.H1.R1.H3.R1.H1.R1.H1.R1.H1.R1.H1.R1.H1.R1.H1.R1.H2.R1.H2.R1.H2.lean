import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2481618 : Store4 := (node (node (node (node (node (lf 286739) (lf 1712335) (lf 3350935) (lf 286739)) (node (lf 117110136316053) (lf 139103053717709) (lf 1409031) (lf 117110136316053)) (node (lf 1892515) (lf 7584161865) (lf 1409091) (lf 1892515)) (node (lf 4362584096) (lf 141303419314353) (lf 15302516836) (lf 4362584096))) (node (node (lf 22541666164741) (lf 1794261) (lf 3277089) (lf 22541666164741)) (node (lf 4228128799) (lf 1843297) (lf 11543969816) (lf 4228128799)) (node (lf 1450033) (lf 1941613) (lf 13893009460) (lf 1450033)) (node (lf 117111747322053) (lf 974935) (lf 15033172054) (lf 117111747322053))) (node (node (lf 9961593105864873607174) (lf 119311307448473) (lf 3162443) (lf 9961593105864873607174)) (node (lf 53328528744465) (lf 6913024035) (lf 11544002588) (lf 53328528744465)) (node (lf 3557187603) (lf 132507057823917) (lf 125357211287616) (lf 3557187603)) (node (lf 468414498119122952) (lf 2089087) (lf 138553901154406) (lf 468414498119122952))) (node (node (lf 29139004465171) (lf 68725987057693) (lf 3318163) (lf 29139004465171)) (node (lf 1351717) (lf 531485236149411938) (lf 12080021544) (lf 1351717)) (node (lf 2072757) (lf 132507192090855) (lf 13893173320) (lf 2072757)) (node (lf 1925339) (lf 141304358904033) (lf 1925339) (lf 1925339)))) (node (node (node (lf 1409359877) (lf 1712209) (lf 3326217) (lf 1409359877)) (node (lf 1253401) (lf 1826911) (lf 13422362631) (lf 1253401)) (node (lf 57177826205732) (lf 132506789404901) (lf 14228488276) (lf 57177826205732)) (node (lf 565315) (lf 9445818464107209818288) (lf 16107823216) (lf 565315))) (node (node (lf 40134926016521) (lf 6174711876) (lf 3244337) (lf 40134926016521)) (node (lf 1302683) (lf 53332622934096) (lf 109961363914776) (lf 1302683)) (node (lf 35737416572945) (lf 68727060930637) (lf 125356405981236) (lf 35737416572945)) (node (lf 125908377247941) (lf 8523849851) (lf 16912449622) (lf 125908377247941))) (node (node (lf 1433759) (lf 14967087323) (lf 3293515) (lf 1433759)) (node (lf 87046200935750735069642768) (lf 59930162520101) (lf 109961632350236) (lf 87046200935750735069642768)) (node (lf 3557179412) (lf 139104127590605) (lf 139650862661696) (lf 3557179412)) (node (lf 8560262142083443769540) (lf 572024230805094462) (lf 139654889193596) (lf 8560262142083443769540))) (node (node (lf 29138736029701) (lf 105180088500219139439820828) (lf 3244397) (lf 29138736029701)) (node (lf 55528894308389) (lf 1908841) (lf 647208) (lf 55528894308389)) (node (lf 12953428125) (lf 140203773485287) (lf 125357748158536) (lf 12953428125)) (node (lf 7315529805) (lf 141304224686273) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 4630683653) (lf 101553310987325458780586000) (lf 3244303) (lf 4630683653)) (node (lf 2147688456) (lf 69825364451415) (lf 15033171975) (lf 2147688456)) (node (lf 129204227498147) (lf 131957033582820) (lf 15436447846) (lf 129204227498147)) (node (lf 55530505183301) (lf 974947) (lf 17047347326) (lf 55530505183301))) (node (node (lf 110511187370117) (lf 14295802005) (lf 3244351) (lf 110511187370117)) (node (lf 35736342749209) (lf 9445746397716005191888) (lf 10201251864) (lf 35736342749209)) (node (lf 11216124826914795094032) (lf 132507057873125) (lf 139650057355316) (lf 11216124826914795094032)) (node (lf 56630687899719) (lf 8523833435) (lf 131956428636256) (lf 56630687899719))) (node (node (lf 3288473609) (lf 1810525) (lf 3244369) (lf 3288473609)) (node (lf 123705863938201) (lf 468429893160960036) (lf 10469687324) (lf 123705863938201)) (node (lf 12148048020) (lf 1957999) (lf 704579) (lf 12148048020)) (node (lf 8560262142083443753096) (lf 140754603065566) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 46731190509573) (lf 139103053766869) (lf 3309935) (lf 46731190509573)) (node (lf 125905692565667) (lf 62129454243913) (lf 15033172008) (lf 125905692565667)) (node (lf 16980025517) (lf 1974385) (lf 139651399532616) (lf 16980025517)) (node (lf 7315496973) (lf 1157563658807279808) (lf 7315496973) (lf 7315496973)))) (node (node (node (lf 13221798021) (lf 132506252353741) (lf 3178773) (lf 13221798021)) (node (lf 119857371906203) (lf 105785658223678075989245982) (lf 16912449543) (lf 119857371906203)) (node (lf 7449485359) (lf 7449976939) (lf 105565196386356) (lf 7449485359)) (node (lf 55531042021381) (lf 811059) (lf 126458065109076) (lf 55531042021381))) (node (node (lf 112711552835717) (lf 7919558726) (lf 3195205) (lf 112711552835717)) (node (lf 53328528777241) (lf 9445746397715736690848) (lf 131951596797976) (lf 53328528777241)) (node (lf 132503030833297) (lf 130307900350637) (lf 13893107776) (lf 132503030833297)) (node (lf 1646665) (lf 8389607532) (lf 131956697071716) (lf 1646665))) (node (node (lf 5436219409) (lf 68725718605853) (lf 3277149) (lf 5436219409)) (node (lf 123708011454609) (lf 127558718357668) (lf 131951865233436) (lf 123708011454609)) (node (lf 1581213) (lf 69826438324327) (lf 16107044931) (lf 1581213)) (node (lf 1794253) (lf 17114710238) (lf 1794253) (lf 1794253))) (node (node (lf 99516339658901) (lf 123709890928797) (lf 3219847) (lf 99516339658901)) (node (lf 125905692565637) (lf 7584161893) (lf 16912449576) (lf 125905692565637)) (node (lf 1432213954964602910) (lf 508967238012370992) (lf 1695830) (lf 1432213954964602910)) (node (lf 663631) (lf 3227907) (lf 663631) (lf 663631))))) (node (node (node (node (lf 9518817198302440767492) (lf 1695943) (lf 3178761) (lf 9518817198302440767492)) (node (lf 117108525670533) (lf 139103053717661) (lf 12080021511) (lf 117108525670533)) (node (lf 1892527) (lf 7584161833) (lf 13423181896) (lf 1892527)) (node (lf 35738289045536) (lf 9445818464107210014928) (lf 15435874383) (lf 35738289045536))) (node (node (lf 40133852209157) (lf 1786068) (lf 3178789) (lf 40133852209157)) (node (lf 6375612447) (lf 53332690051153) (lf 98966247473176) (lf 6375612447)) (node (lf 35737416622121) (lf 68727060930667) (lf 116560312827956) (lf 35737416622121)) (node (lf 125907840344261) (lf 8523800679) (lf 15301640278) (lf 125907840344261))) (node (node (lf 1302673) (lf 123709622395033) (lf 3195211) (lf 1302673)) (node (lf 53330676293657) (lf 106993846205060452603936802) (lf 98966515908636) (lf 53330676293657)) (node (lf 1482805) (lf 139104396091597) (lf 126456722931776) (lf 1482805)) (node (lf 468418346611163144) (lf 69827243663423) (lf 139653412798566) (lf 468418346611163144))) (node (node (lf 46732801122323) (lf 68725718556749) (lf 3342687) (lf 46732801122323)) (node (lf 29139809902627) (lf 531481937547378758) (lf 12885426216) (lf 29139809902627)) (node (lf 1417373) (lf 140203907735787) (lf 116561655005256) (lf 1417373)) (node (lf 128657491869900) (lf 141304358904001) (lf 128657491869900) (lf 128657491869900)))) (node (node (node (lf 2483101701) (lf 53331750395977) (lf 3326221) (lf 2483101701)) (node (lf 18143619751945) (lf 53332690034775) (lf 1695751) (lf 18143619751945)) (node (lf 57177356402696) (lf 128108608659657) (lf 1409110) (lf 57177356402696)) (node (lf 581699) (lf 9445818464106941382832) (lf 16912449615) (lf 581699))) (node (node (lf 40134926082057) (lf 6174711828) (lf 3260721) (lf 40134926082057)) (node (lf 1318945) (lf 53332622934048) (lf 10201194520) (lf 1318945)) (node (lf 62126769446953) (lf 68726792429645) (lf 126455917625396) (lf 62126769446953)) (node (lf 117111747289221) (lf 8389615723) (lf 17046683734) (lf 117111747289221))) (node (node (lf 1695919) (lf 1810651) (lf 3342667) (lf 1695919)) (node (lf 106113677910169) (lf 59930162274341) (lf 10469629980) (lf 106113677910169)) (node (lf 29140413874196) (lf 139104127590573) (lf 13422362691) (lf 29140413874196)) (node (lf 7969930299079227113608) (lf 572024230804963390) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 46730922074117) (lf 105181121531399715726917660) (lf 3309933) (lf 46730922074117)) (node (lf 55528894275589) (lf 62129454243941) (lf 1695784) (lf 55528894275589)) (node (lf 16980123821) (lf 140203773485231) (lf 126457259802696) (lf 16980123821)) (node (lf 6241755205) (lf 141303419248833) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 4630814725) (lf 101553901283135817486237712) (lf 3260687) (lf 4630814725)) (node (lf 17593863929864) (lf 69825364418591) (lf 15301640199) (lf 17593863929864)) (node (lf 15772000427) (lf 128108541542600) (lf 16107536496) (lf 15772000427)) (node (lf 55531042054213) (lf 974899) (lf 14227783764) (lf 55531042054213))) (node (node (lf 110511187435657) (lf 990910679573102740) (lf 3277119) (lf 110511187435657)) (node (lf 53328528793625) (lf 8302034753247350751392) (lf 123155503644696) (lf 53328528793625)) (node (lf 11216124835161333678096) (lf 139104396091627) (lf 12885450816) (lf 11216124835161333678096)) (node (lf 98531217821735768159698950) (lf 2072701) (lf 138553498501216) (lf 98531217821735768159698950))) (node (node (lf 5435957257) (lf 68725987057755) (lf 3342673) (lf 5435957257)) (node (lf 106113677861009) (lf 486445941139210276) (lf 123155772080156) (lf 106113677861009)) (node (lf 1392794) (lf 69826572574823) (lf 15033172035) (lf 1392794)) (node (lf 876635) (lf 17181958382) (lf 876635) (lf 876635))) (node (node (lf 46732801187861) (lf 139103053766813) (lf 3342703) (lf 46732801187861)) (node (lf 125906229436579) (lf 62129454243881) (lf 15301640232) (lf 125906229436579)) (node (lf 16979959965) (lf 62129856946225) (lf 14227767375) (lf 16979959965)) (node (lf 15906611405) (lf 3162371) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 73735) (lf 123709085556881) (lf 3227925) (lf 73735)) (node (lf 1286173) (lf 140202833862875) (lf 17046683655) (lf 1286173)) (node (lf 7449600047) (lf 7315742819) (lf 12080144436) (lf 7449600047)) (node (lf 97926090784102505085681668) (lf 67078128943154) (lf 131955623329876) (lf 97926090784102505085681668))) (node (node (lf 253959) (lf 64877494984774) (lf 3227973) (lf 253959)) (node (lf 35736342732817) (lf 9445746396616225063072) (lf 138548666662936) (lf 35736342732817)) (node (lf 864788446912544912) (lf 139104127639725) (lf 116561118134336) (lf 864788446912544912)) (node (lf 44535120453641) (lf 8389607516) (lf 138553766936676) (lf 44535120453641))) (node (node (lf 11879456905) (lf 68725987057749) (lf 3342685) (lf 11879456905)) (node (lf 1351843) (lf 129757741613220) (lf 138548935098396) (lf 1351843)) (node (lf 2072769) (lf 69826438291503) (lf 16912449603) (lf 2072769)) (node (lf 1925325) (lf 141304359002353) (lf 1925325) (lf 1925325))) (node (node (lf 117108525703317) (lf 139103322218701) (lf 10200743943) (lf 117108525703317)) (node (lf 125906229436549) (lf 62129454227497) (lf 17046683688) (lf 125906229436549)) (node (lf 1581121) (lf 508966138500743216) (lf 15033172047) (lf 1581121)) (node (lf 647239) (lf 3252619) (lf 647239) (lf 647239))))) (node (node (node (node (lf 1327236) (lf 1827023) (lf 3211529) (lf 1327236)) (node (lf 1302681) (lf 139103053652125) (lf 12885426183) (lf 1302681)) (node (lf 15436464290) (lf 62129453998121) (lf 1409103) (lf 15436464290)) (node (lf 4362469408) (lf 9445818464107210014896) (lf 15436734566) (lf 4362469408))) (node (node (lf 22541666230281) (lf 1744981) (lf 3309861) (lf 22541666230281)) (node (lf 4228112411) (lf 53332689952801) (lf 105563317338136) (lf 4228112411)) (node (lf 62125695688745) (lf 68726792478821) (lf 12080300084) (lf 62125695688745)) (node (lf 125908377215173) (lf 8523800663) (lf 15435874390) (lf 125908377215173))) (node (node (lf 1433745) (lf 123159866572952) (lf 3244363) (lf 1433745)) (node (lf 53330676293649) (lf 1876069) (lf 105563585773596) (lf 53330676293649)) (node (lf 29140480991253) (lf 139104396091565) (lf 131954281152576) (lf 29140480991253)) (node (lf 468418346611146760) (lf 69826438225983) (lf 138554572243056) (lf 468418346611146760))) (node (node (lf 29139004497941) (lf 68725718556701) (lf 3309923) (lf 29139004497941)) (node (lf 55528894275619) (lf 531485236149411910) (lf 548904) (lf 55528894275619)) (node (lf 2072749) (lf 140203907735783) (lf 13422477384) (lf 2072749)) (node (lf 1679437) (lf 141304358772929) (lf 1679437) (lf 1679437)))) (node (node (node (lf 4630585349) (lf 62128917192777) (lf 3162383) (lf 4630585349)) (node (lf 2147688468) (lf 69825498701911) (lf 14227767303) (lf 2147688468)) (node (lf 57177826205704) (lf 132506789404873) (lf 15033794656) (lf 57177826205704)) (node (lf 811075) (lf 9445818463007429755056) (lf 16913129596) (lf 811075))) (node (node (lf 79791760533807327459983364) (lf 5704810516) (lf 3326257) (lf 79791760533807327459983364)) (node (lf 35736342749213) (lf 53332622835744) (lf 13892780056) (lf 35736342749213)) (node (lf 62125695639569) (lf 13429734148749317144652) (lf 131953475846196) (lf 62125695639569)) (node (lf 125908377182341) (lf 8389615707) (lf 125359358771296) (lf 125908377182341))) (node (node (lf 113261375897744) (lf 1827035) (lf 3178833) (lf 113261375897744)) (node (lf 123705863954585) (lf 486445941139456068) (lf 13892812828) (lf 123705863954585)) (node (lf 3557064724) (lf 130307497500845) (lf 1695811) (lf 3557064724)) (node (lf 8560262138234951729288) (lf 572024230268092478) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 46732801155093) (lf 123709890978005) (lf 3211631) (lf 46732801155093)) (node (lf 10773348921001831055364) (lf 7047274597) (lf 14227767336) (lf 10773348921001831055364)) (node (lf 16980123805) (lf 140203773452463) (lf 131954818023496) (lf 16980123805)) (node (lf 7315497029) (lf 1157564759124345024) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 11074084997) (lf 101553901350691461298487312) (lf 3293455) (lf 11074084997)) (node (lf 14563877013) (lf 105784551419033653416149022) (lf 15435874311) (lf 14563877013)) (node (lf 11879686309) (lf 131957033582792) (lf 16912842876) (lf 11879686309)) (node (lf 55530236715013) (lf 1007715) (lf 123159530176596) (lf 55530236715013))) (node (node (lf 83572548509828) (lf 64877494984774) (lf 3350935) (lf 83572548509828)) (node (lf 53330676293663) (lf 9445746397716005191840) (lf 125354526933016) (lf 53330676293663)) (node (lf 132503030849709) (lf 132507057873069) (lf 109964048269376) (lf 132503030849709)) (node (lf 13826064583) (lf 68727732019293) (lf 139653010145376) (lf 13826064583))) (node (node (lf 3288604689) (lf 53332555816989) (lf 3178845) (lf 3288604689)) (node (lf 123705863905425) (lf 129757943210180) (lf 125354795368476) (lf 123705863905425)) (node (lf 1581237) (lf 62129856897071) (lf 15301640259) (lf 1581237)) (node (lf 12175328519692063703106) (lf 17181958366) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 46732801122309) (lf 123709890928845) (lf 3252619) (lf 46732801122309)) (node (lf 99517413499013) (lf 7047274569) (lf 15435874344) (lf 99517413499013)) (node (lf 69823350956079) (lf 62129722499121) (lf 14228774996) (lf 69823350956079)) (node (lf 8707854109071898083468) (lf 3187075) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 581639) (lf 132506252353737) (lf 3326229) (lf 581639)) (node (lf 414348759850500116) (lf 140202833862815) (lf 85772107743256) (lf 414348759850500116)) (node (lf 1433771) (lf 16040943787) (lf 109963242962996) (lf 1433771)) (node (lf 97926681079912863791333380) (lf 1040503) (lf 138552693194836) (lf 97926681079912863791333380))) (node (node (lf 385031) (lf 123709622493385) (lf 3211591) (lf 385031)) (node (lf 53330676293661) (lf 6913040483) (lf 139648178307096) (lf 53330676293661)) (node (lf 1080961229026328720) (lf 139104396091621) (lf 12885606464) (lf 1080961229026328720)) (node (lf 44535120437257) (lf 8389492828) (lf 139653278580836) (lf 44535120437257))) (node (node (lf 1220629) (lf 53332555767837) (lf 3211615) (lf 1220629)) (node (lf 11476967587) (lf 1892455) (lf 139648446742556) (lf 11476967587)) (node (lf 1482925) (lf 110620845065368920025317422) (lf 17046683715) (lf 1482925)) (node (lf 1794255) (lf 141304359002337) (lf 1794255) (lf 1794255))) (node (node (lf 99516071190661) (lf 123709890863261) (lf 10469212167) (lf 99516071190661)) (node (lf 1026915284114751620) (lf 7047258185) (lf 12081004596) (lf 1026915284114751620)) (node (lf 35738356162593) (lf 141303419363561) (lf 15034081376) (lf 35738356162593)) (node (lf 778319) (lf 3285391) (lf 778319) (lf 778319))))) (node (node (node (node (lf 1089541) (lf 1958095) (lf 3227913) (lf 1089541)) (node (lf 1294488) (lf 9298167940976811278492) (lf 548871) (lf 1294488)) (node (lf 26940786647049) (lf 7047028777) (lf 1695916) (lf 26940786647049)) (node (lf 140750441808032) (lf 8892402629997261095088) (lf 16107044943) (lf 140750441808032))) (node (node (lf 40133852274697) (lf 51132995510293) (lf 3178801) (lf 40133852274697)) (node (lf 6375858207) (lf 53332555735073) (lf 10201096216) (lf 6375858207)) (node (lf 62126769446959) (lf 68727060930661) (lf 123157382692916) (lf 62126769446959)) (node (lf 125907571875973) (lf 7986798679) (lf 16107044950) (lf 125907571875973))) (node (node (lf 1695889) (lf 6376104027) (lf 3260747) (lf 1695889)) (node (lf 87045020344130017658339344) (lf 59930162520133) (lf 10469531676) (lf 87045020344130017658339344)) (node (lf 3557179428) (lf 132507057627309) (lf 138551351017536) (lf 3557179428)) (node (lf 114912455614661) (lf 572024230805094494) (lf 139654083887216) (lf 114912455614661))) (node (node (lf 46731190542357) (lf 68725718491165) (lf 3195245) (lf 46731190542357)) (node (lf 29139809902597) (lf 130857454854342) (lf 13422362664) (lf 29139809902597)) (node (lf 2072733) (lf 140203907735727) (lf 123158724870216) (lf 2072733)) (node (lf 6241787981) (lf 141304224686305) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1409392645) (lf 53331750363153) (lf 3211535) (lf 1409392645)) (node (lf 1677885448) (lf 53332690001951) (lf 704519) (lf 1677885448)) (node (lf 468400752277356552) (lf 132506789388489) (lf 15302230116) (lf 468400752277356552)) (node (lf 1613893) (lf 1007735) (lf 17046683727) (lf 1613893))) (node (node (lf 79791760605864921497911300) (lf 14832804037) (lf 3211583) (lf 79791760605864921497911300)) (node (lf 53328528793629) (lf 53332488618016) (lf 116558433779736) (lf 53328528793629)) (node (lf 62126769446929) (lf 13429788193594314408012) (lf 138550545711156) (lf 62126769446929)) (node (lf 1630279) (lf 8523833451) (lf 126458870415456) (lf 1630279))) (node (node (lf 2214731785) (lf 1794203) (lf 3211601) (lf 2214731785)) (node (lf 123708011454623) (lf 486445941139456036) (lf 116558702215196) (lf 123708011454623)) (node (lf 12148056213) (lf 139104127393965) (lf 14227767363) (lf 12148056213)) (node (lf 8560262142083443769480) (lf 572022031244836926) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 29139004465157) (lf 139103322218715) (lf 3285391) (lf 29139004465157)) (node (lf 99517413499043) (lf 57731273498697) (lf 704552) (lf 99517413499043)) (node (lf 12148121757) (lf 8855513644349823500462) (lf 138551887888456) (lf 12148121757)) (node (lf 7315628109) (lf 1157564759124213952) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 11074183301) (lf 123709085556937) (lf 3326223) (lf 11074183301)) (node (lf 972865490711117960) (lf 105785658228184424664121374) (lf 16107044871) (lf 972865490711117960)) (node (lf 4228259887) (lf 1925227) (lf 17047060606) (lf 4228259887)) (node (lf 55531042086981) (lf 1007667) (lf 125358553464916) (lf 55531042086981))) (node (node (lf 1207006482650996740) (lf 7919616087) (lf 3178821) (lf 1207006482650996740)) (node (lf 35736342732825) (lf 9445746397716005126304) (lf 126454038577176) (lf 35736342732825)) (node (lf 132504104607917) (lf 139104127639781) (lf 12885549120) (lf 132504104607917)) (node (lf 15436726471) (lf 68727664902236) (lf 126459138850916) (lf 15436726471))) (node (node (lf 5436088337) (lf 68725718605909) (lf 3244381) (lf 5436088337)) (node (lf 123708011454617) (lf 129757943210148) (lf 126454307012636) (lf 123708011454617)) (node (lf 1581229) (lf 69826572574767) (lf 15435874371) (lf 1581229)) (node (lf 1695949) (lf 140754603065566) (lf 1695949) (lf 1695949))) (node (node (lf 83418980732527781374738436) (lf 139103322218709) (lf 3187075) (lf 83418980732527781374738436)) (node (lf 125906229502117) (lf 7047274537) (lf 16107044904) (lf 125906229502117)) (node (lf 69823350956063) (lf 508967238281003056) (lf 704591) (lf 69823350956063)) (node (lf 1695823) (lf 3195139) (lf 1695823) (lf 1695823)))) (node (node (node (lf 1122313) (lf 123709085524113) (lf 3178785) (lf 1122313)) (node (lf 414348759850500108) (lf 1008928926708908190) (lf 10200875032) (lf 414348759850500108)) (node (lf 1958063) (lf 130857723322538) (lf 12080242740) (lf 1958063)) (node (lf 97926681115943859833552900) (lf 974951) (lf 139652204838996) (lf 97926681115943859833552900))) (node (node (lf 385055) (lf 123709622493337) (lf 3342663) (lf 385055)) (node (lf 35736342700049) (lf 7181492323) (lf 10469310492) (lf 35736342700049)) (node (lf 3557187619) (lf 132507057823949) (lf 123158187999296) (lf 3557187619)) (node (lf 468418346611163204) (lf 140754468831452) (lf 131956831289446) (lf 468418346611163204))) (node (node (lf 29138736029715) (lf 68725987057741) (lf 3244383) (lf 29138736029715)) (node (lf 1400995) (lf 4353927054535982596166) (lf 1409064) (lf 1400995)) (node (lf 1482909) (lf 110621361578709332567638062) (lf 13422420040) (lf 1482909)) (node (lf 1925327) (lf 141304359002305) (lf 1925327) (lf 1925327))) (node (node (lf 117108257235077) (lf 139103322218653) (lf 327687) (lf 117108257235077)) (node (lf 1433763) (lf 7047258153) (lf 12886310976) (lf 1433763)) (node (lf 4362584112) (lf 132507192074449) (lf 15301640271) (lf 4362584112)) (node (lf 909391) (lf 3293443) (lf 909391) (lf 909391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95612a828b0555 0xc4a06ec0dd0009 0x11dc21345cb81ee 0x9dc1df45cd881a) (w 0xfe423a84448b9f 0x139a2e8c00303aa 0xfe22e9c56b05ee 0x6021fcc00307f6)) (q (w 0x3a40a343fb8186 0xd0407b82d68bab 0x33c06c804c8baf 0x36613082aa819f) (w 0x10060208401082d 0x9941dd4417887e 0x3cc07d8004887f 0x176e05b81848bb3))) (q (q (w 0x5422eec0170009 0x2f415545df8bb2 0x8c416d45e184ba 0x103c23c84428bc7) (w 0x17722f2c04103aa 0x69416c45dd81b6 0xaf417682d08bcf 0x17ae1b283d28bd3)) (q (w 0xaea2f6c3a109dd 0x3442f7c21d0486 0xcf42a245f184fe 0x110c0ea45f38a82) (w 0x17de0d282d48beb 0xf322fcc3970775 0x8b21e6c3cf071e 0x14c0df43cf80da)))) (q (q (q (w 0xea41dc45fb8382 0x17fe15e82ce8bfb 0xfd61fa844103a9 0xb52220c34303c5) (w 0x21402646018662 0x181619e83be8c07 0x179a303c36307a5 0xc0426c46098616)) (q (w 0x3c4002460b8992 0x11dc20c460d81f2 0x1066001807707e6 0x5e4209846f0865) (w 0x1b40a644138082 0xb3c1ca83b88c1f 0xc1410681c28c23 0x1856015808e8c27))) (q (q (w 0xff60ea83fd088d 0x6a416d444788b2 0x186601580928c2f 0x64c116461b8172) (w 0x187e061808c8c3b 0x752310c0b70301 0x8341574445888a 0x189618482d68c47)) (q (w 0x612313c05d0455 0x11dc2064629817a 0x18ae1098041089a 0x18b60d882bd05bd) (w 0x102207c40f0081 0x6c417145cd8b9a 0x18c612d822a8c5f 0xb0615f82c10ba1))))) (q (q (q (q (w 0x70a319c06d0125 0x112c0ea4635841e 0x18de13083ba8897 0x18e614182450465) (w 0xb9a31dc0730455 0x11d4203463d86ca 0x10ee23a843a880f 0xfce23b83f30005)) (q (w 0x8d231fc3a90795 0x17e40a446418516 0x19161d483ba8c87 0x42a323c30f05a9) (w 0x8341bd4649803e 0xc1c17a84f48c97 0xe842d545d38ba6 0xd941c5464d873a))) (q (q (w 0x3a4287438b861a 0x194603981488c9f 0xe12329c36907a5 0x11dc20f438586a2) (w 0x1040638655881a 0x195632a8040818f 0x195e14982910bc9 0xeda32cc0e90b71)) (q (w 0x1cc321465b8752 0x9440b184c50cbb 0x18ec260465f82ae 0x94432f84ff02b2) (w 0x10ac23784208cbf 0x90c10e82b28843 0x110c23c846c8857 0x78a221c1d506ba)))) (q (q (q (w 0x8a2237c34d0672 0x4d40264661831e 0x99432e41358272 0x19760b184c50273) (w 0xb3a331c29b07a9 0xa241ec46658732 0xbfc18185b88ccf 0xfde1fb80028cd3)) (q (w 0x50409f80e707f1 0x19760ab865c8cd7 0xa7a336c2bd05c1 0x81c1b7429f840a) (w 0x8560fc821486df 0x6ca108c1f90421 0x6c01641b3803a 0xbe00d802e805b))) (q (q (w 0x67a0cdc1890335 0x7f414b419f8312 0xa560fe8294852f 0xd7214cc1fd0531) (w 0x6240ce435d83fe 0x84e0fc8212833b 0xb0a1afc1ff06bd 0xbb42ff42c3831a)) (q (w 0xb060c682c08bff 0xa221c1ff0885 0x1044020400387fe 0x1036206804087ff) (w 0x752020c4150081 0x119416141d58892 0x103623b840c8587 0x119a208c4790871)))))) (q (q (q (q (q (w 0x11e41fb441588f2 0x10e623c85f487ef 0xa20dc4750835 0x1184020400388c2) (w 0x75623081d48083 0x102a204c4350811 0x10d420e440b886a 0x10b621a842c883b)) (q (w 0x6ce0fd818b0365 0x6da0dac2030369 0x3a426a41b78406 0xeac2224435897e) (w 0xef41dc825904ce 0x4fc0a083f88893 0x154200846288c3 0xeec0518247052a))) (q (q (w 0xea431f818102fe 0x49c19185e488cb 0x98405e809c88cf 0x7ec20b81b2813b) (w 0x11d60158612882f 0x144a23bc06d0291 0x24a220c5070882 0xdea012c0250182)) (q (w 0xd4c1e440c18412 0x2dc26942098746 0x14840f144798186 0x84c1fa844c8beb) (w 0x5d40bb83fe87eb 0x19be00d808e8c27 0xf4a338c53903c5 0xc2c16a467386a2)))) (q (q (q (w 0x68c32346758346 0xd4c1d183c68347 0x19de10982ac8c8f 0x19e60ff81fd078d) (w 0x19ee05080a30795 0x8ac11681eb0339 0x8aa33ec40d086e 0x2c4046467f848e)) (q (w 0xf7c1f485c68d03 0x15241ed85448d07 0x62411646838d06 0x8ac0f5826a8d0b) (w 0x19fc2068455045a 0xff422c826a88ab 0x8ac0f5822c88b3 0x1a1e015810c8cff))) (q (q (w 0x7f41564689824a 0xb2c1bb468b83f2 0x1a36092811b0212 0x16e2347c43b0339) (w 0x7fc1bc46918696 0x6c048469383f2 0x1a5e015810a8d2b 0x1a6628680f70b59)) (q (w 0x1a6e084800b0219 0x1166115867f08b1 0x184a34ec0bd0301 0x4fc0a080e707f2) (w 0x1a8609584fe8d3f 0x1a8e289833d0a1d 0x1a42352c3a1046d 0x16240f14691868a))))) (q (q (q (q (w 0xb6a353c345069e 0x15d40f146a9831e 0x1ab62c681e28d57 0x1792357c0bf07fd) (w 0x1ac628284810a02 0x1ace33786850bc9 0x8a235ac30b05ad 0x3cc00246b78312)) (q (w 0x98c19483b681e7 0x111e22382688d73 0x16e42d683e10b79 0x134c0b7850c8d77) (w 0x4a405f81848d7b 0xcb40ea846a8d7f 0x11ae08d85e483ab 0x1b06091817502fd))) (q (q (w 0x1b0e23e84c70bc9 0xeea362c1190885 0x99432246c784b6 0x3be07780048d93) (w 0xa3411b40f581ea 0x176a366c3a50d97 0x95c1dd46cf8256 0xe9414683c68da3)) (q (w 0xdae1b583d28da7 0x180a36ac3e10c0d 0x86415d41038206 0x6c411c460384ea) (w 0xf4a36cc3a70daf 0x2d40c046db823e 0x54c0ac80988dbb 0x1b7e0f485e48133)))) (q (q (q (w 0xde2370c28d0551 0xb7a371c20d060a 0x19430d46e58362 0x1b9e0ca84608c37) (w 0x104a374c1b105c9 0x1062375c28d051e 0xd4c31646ed8022 0x3dc0a8462d874a)) (q (w 0x2e605c80d88ddf 0x1bc60a6866b0291 0x1794379c3ab0771 0x1bca37ac12708ce) (w 0xd541bc46f38646 0x5dc2f246f785e6 0x1740a646f982ea 0xbec07481088df7))) (q (q (w 0x1bfe19284448dfb 0x51a380c5f908ed 0x17c0a446658cca 0x103c1ff83f708c2) (w 0x1c1603484608e07 0x532383c14d028e 0xe54166470980ca 0xa3c14585e48e17)) (q (w 0x4a406281848e1b 0x7bc12984448e1f 0xeea388c3bb0772 0x1c561298713875a) (w 0xaaa38bc3190ba1 0x1c6e061871984b6 0x119a38ec1b10475 0x51a233c12f0652))))))) (q (q (q (q (q (q (w 0x30c0c2471f81ca 0x18f6184863c8e43 0xb52391c3e307a5 0x3941fc47258612) (w 0x1ca607481308e4f 0x1cae0a3839905a1 0x1752396c0610291 0xf6c2f5472f8732)) (q (w 0x1cce08c82e08e63 0xffa39ac4610e59 0xabc1558059014e 0x1442094737822e) (w 0x1cee05382ac8e73 0xf4a39ec25d0c75 0x17e40a3473f86da 0xfcc21b819a8e83))) (q (q (w 0x96413386fe8e87 0x4fc2fc83f90772 0x51c030806f072e 0x96438946ff829a) (w 0x1c8e1b287228e27 0x1d1613080650c85 0xee23a3c28901b1 0x5fa3a4c3ab064a)) (q (w 0x64002474b8256 0x133626681e28e9b 0x8aa3a7c3a90c6d 0x8c049475184ca) (w 0x904119402380d2 0x2a4043475380f6 0x1d5606186188153 0xf46103820507a1)))) (q (q (q (w 0xf4a3abc289046d 0xd6c1e4475986ce 0x54a1adc3a302ea 0x5a428540a98152) (w 0xea41e343a389a2 0x1d7614682348eb7 0x1d7e0c881950ba1 0x18ba3b0c7490e21)) (q (w 0xaba177c2ef057a 0x1c02107c20f018a 0x16440f1462f84b6 0x65407582d08ec7) (w 0x7c60f8809e832b 0xbc610682f1037d 0x78a06fc0df0209 0x1a4435147658a0e))) (q (q (w 0x1a8e19d86a68d23 0x1102353c33d0e49 0x7420b44418d46 0x68e19f81a2882f) (w 0x18b2392c3ad0da1 0x49437b42eb85d6 0x18b626586c2824b 0x1a22361c1890e85)) (q (w 0x7f432b4305860a 0x1a260fe870c8caf 0x1d7a375c1fd0dd5 0xbec34646f78312) (w 0x1c3634587368d1b 0x1bd222ac1fd08a9 0x96c32246f5825e 0x1d0e03387508e6f))))) (q (q (q (q (w 0xc7a3a8c271077d 0x44e089833506c2 0xd1e1a383350d59 0x3223afc34d05b5) (w 0x38c1fc46558caa 0x404002476781ce 0x51c38287608ed3 0xac0484705829a)) (q (w 0x1db612f83bc8ed7 0xcc416b476f8656 0x11c602084708ee3 0x1dce1e5811b078d) (w 0x184c3bac06f08c1 0x6040a681470252 0xa431a4777830a 0x3c41a686168053))) (q (q (w 0x14b409584e08c2f 0x13dc32c852c8c6b 0xd602d80348cb3 0x165a02dc3a50a49) (w 0x14ea3bcc4ed05fe 0x3a4295465f8cbe 0x1d4230477b8b6e 0x1dfe33484f68efb)) (q (w 0x1e062be82610999 0x16423c1c3db07a1 0x81c1d4878587b2 0xb9c2c24787840a) (w 0x1e2e1f183d08f13 0xf423c6c3210bf9 0x1e1c1dc43d187c2 0x77428386a3068e)))) (q (q (q (w 0x141a351c3210b12 0x1e0c2c84137826e 0xe842bc478f873a 0xfac09b83888f23) (w 0x162410086a3040e 0x1e2c36685908f27 0x1e4c2be85790b12 0x5bc266478b8a72)) (q (w 0x77c0eb813b0c52 0x5ec0ee804b008e 0xf041f783890242 0x1a8c2c48201040e) (w 0xa843c583b302f6 0x1e560c982288f27 0x314200479784b6 0x81c3c987848f33))) (q (q (w 0xf442c44785840a 0x61405582b687a3 0x80410281210702 0x176c0af84cc8703) (w 0x2ac159823f095a 0x80410281d7030a 0x195a3c9c1dd03be 0xf2c1e484650632)) (q (w 0x7bc2a6848b03ee 0x1b942c246578776 0x160418783090ac2 0xba418d8319064a) (w 0x1e6c14a83c68f37 0x133438985e50632 0x5dc200846302de 0x1e4c09485070cae)))))) (q (q (q (q (q (w 0x7dc0ee81df03ae 0x9442be854d0916 0x1e1c1dc83bb03de 0x5bc28344638d82) (w 0x118c2ba8265099a 0x75c1dd83d10b22 0x15f42c481dd03be 0x1e2c3c884eb0f0e)) (q (w 0x1e1c1dd44638f0a 0x1e1623081468caf 0x1d84074872f032a 0xc2418685810ac2) (w 0x15f42a6848b03ee 0xc64170479385d2 0xb140ea831b0f3b 0xba42a681f70626))) (q (q (w 0x1182189c5850f22 0x51c0a685e90022 0xc3c2c0876101d2 0x7dc3c985850626) (w 0x97c129854d0916 0x16242be86570772 0x1e1c27584630a42 0x18407285d08627)) (q (w 0x15e43cd844703aa 0x16242a6848b03ee 0xa522c2c22503de 0x1e6c1e483c702ee) (w 0x117c14ac4450632 0x7dc2c2814708c2 0xea42c4854d0916 0x58c266458583de)))) (q (q (q (w 0x77c0eb85850e26 0x16442fe82a103ba 0x1c7c1fc458587a2 0x1e6c22281d508c2) (w 0x15d403182570af2 0x153424581f70b0a 0x16442fe81ef0b12 0x7dc14a458587a2)) (q (w 0xa5622f83a90a9a 0x74c19680e909d5 0x5342308469052a 0x153424585850292) (w 0x17f40f785890542 0x53214ac3d10b22 0x12b403480930016 0x11c22c2c0ab01a2))) (q (q (w 0x6c4011835d017e 0x8f411a84ad0ac2 0x15e42c282b3047e 0x1dcc1e3857502ee) (w 0x91c12b84cd0c7e 0x8140eb81d30e26 0x7dc0ee81df0402 0xea43c882510916)) (q (w 0x11c607384ea8047 0x1bc223879b0af1 0x8c238814d00ea 0x16442fe81ef052a) (w 0xc4c150879107a2 0x16242a681f70cae 0x141c3c584630a42 0x16243c782368047))))) (q (q (q (q (w 0x16442be8579051a 0x8c2c685890f06 0xf9c1c08388852b 0x80435182070b12) (w 0x58431d85208627 0x59c266831304a2 0x77c0eb85cf0aea 0x1a8c2c483e703ba)) (q (w 0x1e2c011858d052a 0x11c0b2813a8047 0xe1c1c183e90096 0x1a8c2c48201040e) (w 0x4dc1f740478046 0x12e102820707b2 0x16240118383070e 0x11c10382010d46))) (q (q (w 0x94405582b2826f 0x8041028645030a 0x164429c81210277 0xaf40ea42958b1a) (w 0x98c1e282df0636 0x7dc32283b902fe 0x6c411a83a90a9a 0x80c3c4864504ae)) (q (w 0xf842c887910242 0x14e42758387060e 0x1a8c2c4838307d6 0x15e42b082070402) (w 0xa5411f82430aea 0xe1c09b83eb07c2 0x1a8c2c480230706 0x11c2c682070402)))) (q (q (q (w 0x8d40d8835c826f 0x91c2bc8561078e 0x15d4134823d03a6 0x19ac30742038542) (w 0xe6c2eb8521052b 0x10e418d83250b02 0x116c239820304ae 0x19ec3098401081e)) (q (w 0x17f435f81ef016e 0x19140c286c102fe 0x153424581f70276 0x1e4409b84ad0242) (w 0x16441d483eb0a72 0x11c2c6838307c2 0x81c011838709d6 0x141c35185890402))) (q (q (w 0x8c1c183870096 0x81c10086a30b12 0xa342f04023808e 0x12e3b38444808f) (w 0x141a09bc0630291 0x1dd40a6413b82ca 0x80e027810c83ef 0xef209dc13b0b19)) (q (w 0x141a159c32904ce 0x58c3c0431382ae 0xeec0558251056e 0x141c1ec83ed030a) (w 0x80410281d7040e 0xecc1b881dd03be 0x14e4095813b0f0e 0xef2011c0230626)))))))) (q (q (q (q (q (q (q (w 0xca43b6413b8652 0x776128864483af 0x119a011c02309d5 0x4bc0c241df84a6) (w 0xde2102c0c50403 0x6c4178405380a6 0xaac0f382ac840f 0xbc61a5850a83cf)) (q (w 0x69411943138b46 0x14541a085c486bb 0xbec16743818d22 0xe1e0c7863885f7) (w 0xb3a1e8c06d0c3d 0x1321f5c0e9064e 0x8c067404d8046 0x4d60118134819f))) (q (q (w 0x40a0f1c02303c5 0x8c23741038046 0xfb638681808047 0x137a200c22f05b5) (w 0x19430c445b8c9e 0x135a231c56b09ae 0x8ca237c4d1074e 0xa04338447184a2)) (q (w 0x122e1b3804c88e7 0x12b61c980e90295 0xb1418583130bed 0x141e2ea85a289d7) (w 0xe7c1d085a509d6 0x1812275c5ed0726 0x4ac0c2452187b6 0x6d431e85a70a73)))) (q (q (q (w 0xc0c2b6454d8186 0x30c29c4561860e 0x15361d0854c8ad7 0xe842d083a10a7a) (w 0x132402e83868aeb 0x1b3c07484ad05a2 0x19a41c8856d0ad2 0xe1c16845798112)) (q (w 0x14e42dc865909b2 0x15e43aa805d00ca 0x2240a183910cd2 0xe8429e87310186) (w 0xe1e32684eb0aea 0x1c2426981730a19 0x15d41c385ad01d2 0x118a1c3c4eb0c9a))) (q (q (w 0x16fc1ed86050506 0x150c2d7856b0186 0xe1c275864d073e 0xe7c3bd814688c7) (w 0x50c1c9838708c6 0xc841dc41438bda 0xe3c18585f7070f 0x614095838088c7)) (q (w 0xb1418585f708c6 0x15341d0839f0b4a 0xe841cf85a50186 0x16841d0864d0a7a) (w 0xe842d444eb8742 0x168c07487048a9b 0x153424785770aa2 0x50c2d083a1071e))))) (q (q (q (q (w 0x50e2f684eb0742 0xe841c984770b25 0x15d6036808c89d7 0xe0a0a1c14309d5) (w 0x1da2186c365061a 0xd21c1c2db035a 0x6dc304838b002a 0x87418781d10392)) (q (w 0x22c0864035834a 0x4ac18181850292 0xf842e241d18726 0x8f401a438b87ba) (w 0x169a01ac5930b4e 0x13ae0da85a50c7a 0xf841c980350a0d 0x141a01ac3a10b4e))) (q (q (w 0xe841cf839309d6 0x193404481d1006a 0xe4c0a440358286 0xd40e8c06d0287) (w 0xe8427783a10a7a 0xe461c883ea806b 0x9430c80b3082d 0x9440f683b6804b)) (q (w 0x5b42d440b3833e 0x884266419f8742 0x52c19b834900ca 0x182418580e10bee) (w 0xe841cf85a50726 0x69435385a68297 0x134430d856487d7 0xd241df44178742)))) (q (q (q (w 0x52c20b45798502 0x67c2d483a10b42 0x12b20a5c3a1006a 0xe8426885a300ca) (w 0x52c2a6803502da 0xc1401284748297 0x104405940258aca 0x6cc0c7843d0466)) (q (w 0xac1068475038a 0x2241c78565048a 0xe7c012805d00d2 0x118c18182c50742) (w 0xe841cf85a50296 0xe7c23184ea804b 0x6a40f140698742 0x9403485a48167))) (q (q (w 0x52c32683a1073e 0x168a012c3a10b42 0x941d083030722 0x1c8c2d340258296) (w 0x193401a80250742 0x940b48510804b 0x135a034c39f006a 0x1a401285af0e8a)) (q (w 0x164a012c39f0296 0x15a2012c0250742 0x1442034c30705fe 0x744012414b82c6) (w 0x198c1b481e2804b 0xe841cf85a507a6 0x86c026416987ca 0x33c0b6c2750576)))))) (q (q (q (q (q (w 0x185403283a2819f 0xdb4067823d0aca 0x16940b48593053a 0xe7c1f283d507a6) (w 0x9432681d10742 0x15a2012c5ed006a 0x15b201ac30105f2 0xd601a85b905fa)) (q (w 0x1692067c28103c5 0x1b120b4c39f0742 0x4ac371419f8632 0xce019804c8353) (w 0x11120d9c393028d 0x7161c786f30d72 0xc320e8c34b05b5 0xcf435381b5038e))) (q (q (w 0x1c01641c78c7a 0x9161c786c68437 0x157c2b4872707fd 0x712182c4890a96) (w 0x1320e2c3bb04ae 0xb6a065c0d30196 0x3e60d680d381f2 0xc3626881730a15)) (q (w 0x4ac1d085a10c52 0x159433986e286d3 0xda42d483f108c6 0x19342d083710256) (w 0x118c2d443698742 0x164c1b484eb07d6 0x14f432683a1073e 0x6a42b243698742)))) (q (q (q (w 0x384189811b0d6a 0x3143a581470826 0xe741c98539016a 0xe842bb848f058a) (w 0x169c1ed81c68627 0x71e32683a10626 0x16840e382450b51 0x19820e3c3a10a7a)) (q (w 0x71c1b4424584a2 0xe841c98506838f 0xe8417841c7838e 0x71c32683dd0b9e) (w 0x71e1d083930a0e 0x5cc26880730285 0x71c2c983a10a16 0xce41c141438742))) (q (q (w 0x2cc3af81e2838f 0x38428581c70442 0xe4c28383a10366 0xe3c1c341c78742) (w 0xfe40e242f18d6a 0xbc4275814900c6 0x6cc07080e701c6 0x15dc247864d073e)) (q (w 0xe4c0e385930aa2 0x16a428383a1071e 0x50e0a183a10726 0x11aa0d9c2050bc9) (w 0x8140d486f3016a 0xa7a0e2c5390e96 0x61c09e8043049a 0x1c8c1ea80cb02d6))))) (q (q (q (q (w 0x1cfc1d080250962 0x10e326814307be 0x16841dd82610745 0x10c2d4838f0286) (w 0xa740b640438742 0xf9411f873f07aa 0x19441d140cb81ae 0xe4c0f180cb0b26)) (q (w 0xf9433184b10ca6 0x193401283a10086 0x960b485ed0286 0x10e012805b0a61) (w 0x16e26e83a509a1 0x32e3b98443078d 0x13bc2768047097d 0x50e0b8859c827b))) (q (q (w 0x32a0b4c72f059d 0x94c12f8319038a 0x19142fe828d0da6 0x1404282850b0752) (w 0x32e28a85030902 0x32a0b5c6cb0b51 0x58c26f816305ba 0x32e0b381630a2e)) (q (w 0x116c28986910c49 0x1ddc29c80e101d2 0x12042808505017a 0x7dc0a3416d8982) (w 0x145c0b684de830f 0x13f20b6c0cb02ca 0x5b60b681c782ca 0x97c18c81c50885)))) (q (q (q (w 0x17f426886d304a6 0x132c26d83a90c8a 0x71626484c708fa 0x3a42dd83810c49) (w 0x14e43bb85c501c2 0x2f42ad84990b16 0xb7436081c50e9e 0x13e43a784be838b)) (q (w 0x104a0e2c1c503ef 0x604053820f0246 0x2f406c82610c52 0x13ec2b884dd0b92) (w 0x7160e2849b0b1e 0x14c4297874f0985 0x32c0b681c5041f 0x5b6366850a8197))) (q (q (w 0x71600e8239091d 0x1b7214fc6cd09dd 0x1b342d442f182ee 0x6cc22143138e6e) (w 0x1d6c129825f0632 0xa3436086450bfa 0x153c24684ed0b3a 0xbc418985930ae6)) (q (w 0x7b402581468367 0xef41d583ad00c6 0x1b1c32182290bf2 0x17242cf804b84b6) (w 0x126c2ae858f09f6 0x90416e81670366 0x1b3426841b38196 0x4a431543138e7a))))))) (q (q (q (q (q (q (w 0x61429c81e7055a 0x1234267828d017a 0x1b0418985930ae6 0x167a189c2f1027a) (w 0x6cc18984dd0e7a 0x32e06582410372 0x6ce29886cd0a49 0x58c28640cb8196)) (q (w 0xda603a83f88627 0xdb62d981650a19 0x1cb21c1c63b04ca 0x1d9c0c343878282) (w 0x2b405d83fe830f 0xe460948612871f 0xe4e1c781850302 0xc4c2698387030e))) (q (q (w 0x124427886c10747 0x16d41efc57b0aa6 0x14f2065c0cb0a4e 0x1b2c29e43e58d9a) (w 0x104629f854907d7 0x105e0af80cb8196 0x145432282610981 0x105c065816102ba)) (q (w 0x110e0b88516887b 0x4a409183ab0dbd 0xeec1de82af051e 0x172413080d9030a) (w 0x157424d82550886 0x16ac26e80bd0b1e 0x105c065843d09f6 0x54407a850c84ab)))) (q (q (q (w 0x104412a80cb012a 0x95600e823a8197 0x18a40c081870721 0x154426880bd070e) (w 0x105e292848f0aee 0x132221ec1b10991 0x1952231c4d70e3a 0x1b041c9446b809e)) (q (w 0x134c1c9c387030e 0x5b60b9816c88eb 0x5b4256c1630a2d 0x105e366841682db) (w 0x1c7427344eb82da 0x13bc09e828d0482 0x5b406584eb09ea 0xffc147823a827b))) (q (q (w 0x9042b881870362 0x18a42cf81290246 0x16ac26e873d070e 0x15742c784fb0b86) (w 0x5b409e85310936 0x59c23a413d8196 0x15ec2a9849109e2 0x4f609e85270b6a)) (q (w 0x14ec120871d0a69 0x4f609e841082db 0x1722208c73702d5 0x10442ae858f0096) (w 0x1b2c2c9404b838a 0x11d6146871c8823 0x1542275c50b0a06 0x1442283c18b0eba))))) (q (q (q (q (w 0x1044120816309d6 0x104609e80cb0096 0x167c12086d70ae1 0x12c20885c30b56) (w 0x139a025c13d0196 0x13b412084ef08ea 0x13ec27a84f90e6e 0x6cc09e80cb0096)) (q (w 0x133c3a7859c8097 0x104620b81f68367 0x18a41c3818707d9 0x105e05e826107db) (w 0x157427d85c909ba 0x12c10784110936 0x4a432a404b827a 0xe8a107c17f0302))) (q (q (w 0x13c42d983a906b6 0x16bc2bd85530922 0x32c02585270b6a 0x15c063404b827a) (w 0x1dcc15582a90cf6 0x31c12d816c818f 0x14dc044853d051a 0x151c1d48543090a)) (q (w 0x152429f85470e9e 0x12e065813d0096 0x12a063c11d01bd 0x1cdc2d440df82c2) (w 0x142a06fc6cd01be 0x98408ec4d102de 0x12c0b085a90c8a 0x94c38785e4827b)))) (q (q (q (w 0x1d6c322835904be 0x5b62cc859d0ae6 0x97c12980290bc9 0x1d6c32281b106b2) (w 0x136c26b84cb0992 0x57428a4029851a 0x2f41d1c0d906b3 0x9042e9815f0052)) (q (w 0x95436082f102da 0x58409e828d0a0e 0xa602580cb01be 0x12c0b0815f03ed) (w 0x37e2d080298052 0x16cc32282650d79 0xe1416f413d82c2 0x45417582bd0b62))) (q (q (w 0xc8428686990b96 0x5442b381b10bfa 0x4f42ca82410102 0x37c0b085b307de) (w 0x32c2d7804b05ee 0x14fa014c02909e2 0x1baa014c02907ca 0x6040c281170252)) (q (w 0x57c26e80bd01b2 0x12c2d584430b92 0x13ec2a485b50936 0x6c40e040298052) (w 0x32e0b1850a8097 0x179a06fc12907fd 0x1cd40c34115861e 0x12643bb861301ce)))))) (q (q (q (q (q (w 0x4a43a7858b0ab6 0x5b605e8181030a 0x1b0a0e0c1630a11 0xc3c2fb41f783da) (w 0x16a43a784d085d7 0x69418781c8870b 0x61e1c381868393 0x13421f2c31309a5)) (q (w 0x104636580cb8196 0x15cc246854f0725 0x123c2a883928887 0x14ba23ac5250aee) (w 0x71a0b6c16d0e9e 0x954283868b0726 0x2f40b68475051a 0x1b2c08e416d8822))) (q (q (w 0x95604d8384823b 0x2f412a828d0745 0xa7c0b68161023a 0x5b6074814c823b) (w 0x88a12ac1630a29 0x4741f54223849e 0xa7e1388472823b 0x47429383df0a7d)) (q (w 0xe8e11081e2870b 0x143209ec13d0b29 0x944119801901de 0x16cc04081510c8a) (w 0x4741c2813d02c2 0x59428940298052 0x4760b284fe81df 0x1209ec397028d)))) (q (q (q (w 0x3a4085438580fe 0xfae0d7823887bf 0x1bb2208c4ad09b9 0x51c0a6813f0282) (w 0x11d601484ac88e7 0x106211dc2a30475 0x1722151c13f0282 0x61c386826102ca)) (q (w 0x2f40c285170302 0x123e2da855d0936 0x1524247847509b9 0xa4298802909f6) (w 0x11d40ae851688eb 0x64c28140298052 0x15c32a44758a1e 0xb4e0f782d2891f))) (q (q (w 0x1e62275c1670a8d 0x2ec0c14537816a 0x9c4067454d8252 0x9c634d802c819f) (w 0x1102275c25b09d5 0x7f41e643338666 0x18c11641ff83fe 0x6140c380de80c7)) (q (w 0x11062ec860881bf 0x154624683d108f5 0x129a169c1eb05a5 0x157e0c4854f079e) (w 0x1cf41e881670939 0x14404845658052 0x30c38386130afb 0x14400587028b03))))) (q (q (q (q (w 0x524049813f0b0b 0x16040b384cf00ca 0x30c1fd818502ea 0xbc42b284af0ae6) (w 0x154601485510abe 0x61404980510c25 0x118418984790302 0x5240a683cf0026)) (q (w 0x154c248859500da 0xa42a884b30af6 0x4de0a0813688f3 0xf442a8c7370975) (w 0xf2435f861287a3 0x1114211831901da 0x4c165846107e6 0x98c0a683cf0bfa))) (q (q (w 0x1c0409f814104ae 0x16cc03681490752 0x12cc2bd85530922 0xf3e23c802907a2) (w 0xf3c2ca81c10365 0x173409841b388f2 0xf3e21d819a8383 0x752010c0210125)) (q (w 0x102422943d181d2 0x97427584c48813 0x372229c53f0a76 0x114c11540198032) (w 0x6cc252853b00da 0xa3429240dd8052 0x130c02385248367 0x11e06e852702ce)))) (q (q (q (w 0x137a229c0670119 0x11a23cc4bf02c6 0xc1c087404782c2 0x6cc38d44b38056) (w 0x6ce01484a30a5e 0x13ae02380290aa1 0x142a010c06b0041 0x6cc38d828d02ba)) (q (w 0x5ec11280dd008e 0x5ec11284eb0782 0x19c30f406b8782 0xa425d815f09b6) (w 0x37402381b300d6 0x11e1e0817b044a 0x1432035c16106b1 0x11c0d9c52702ba))) (q (q (w 0xf040bd822501ba 0x37608c81c0808f 0x8a207ac0f509bd 0x57426f428d832e) (w 0x15460ae850e89d7 0x13622b2c2270299 0x28c107458182be 0x183a107c6c10302)) (q (w 0x162635f84770d3e 0x11da2c6c01308c1 0x5bc26c4295852a 0x16d605886ae8b23) (w 0x71a2e5c3490ec9 0x59426041c782c2 0x175e19385fc8b9b 0x118438185b50401))))))))) (q (q (q (q (q (q (q (q (w 0x179e01182d68bc3 0x160629686c90b01 0x14ba275c4eb09c1 0x6c23545ed86b2) (w 0x6142fbc10d08d7 0xea421f812b0c37 0x18ae150817702ea 0x60c1ab867b0bed)) (q (w 0x19e421f862b0792 0x11c150812b0606 0x1ac2315c4eb0752 0x1afc12b862d02c6) (w 0x1ae436786450de6 0x5fc0bb81750752 0x18ae275862b0256 0x1602107c20f0795))) (q (q (w 0x136a2c0c5ed0c56 0x10fc2fb462b82be 0xa841818679030a 0x5dc0ba83a9008e) (w 0x95c35945f78256 0xc8c19487010d7e 0x17dc03685fd0cf2 0x17de0bb81750752)) (q (w 0x137c21f8163097d 0x1bd22fbc5f70752 0x95c0bf81810cf6 0x13a41d486450d72) (w 0x17dc3a5847f09ca 0x13640b185128bef 0x13dc24b83930c73 0x16042fb85870ab2)))) (q (q (q (w 0x95612a84da8bef 0x12642c5855b0726 0xd5c22a464d89f2 0x11621abc3c90796) (w 0x19321d7c3af0762 0x60a1d8c5810bee 0x17820c1c0bf025e 0x1540e043cb827e)) (q (w 0x5fc0c082930232 0xa4e1d4863f0792 0xa4c0bf811908c9 0xea41e480470542) (w 0xf161e282368527 0xf2a229c0b708a5 0x23c0a4860f0016 0x1a041ab400b80da))) (q (q (w 0xf2e05d818486af 0x71c1d8412f825e 0xde40f4821088ab 0x594280445986ee) (w 0x59426f44658726 0xc0c086446588ca 0x11fc2f0c12b0b03 0x19e423285f78036)) (q (w 0x1cc1d88149072e 0x5040a4445588aa 0x4ac349861a8c9f 0x194e0b384be8ca3) (w 0x194a328c2a10ca2 0x5d432846558606 0xec422a865502ee 0x12041c94455808e))))) (q (q (q (q (w 0x137c27e85050a02 0x14161d8816102ca 0x11540bf812b0ca5 0xd1a22ac5050762) (w 0xb141c04347868a 0xbbe1d382ee8703 0x123a282c3a70e39 0xea41d741f983f2)) (q (w 0x74607881d0875f 0x173222ac37108a9 0xcc0e5448f82ce 0x11561ce84548ca3) (w 0xf04367815f00b5 0x13bc22a83710762 0x10c1b883b1074a 0x10e1b883c10762))) (q (q (w 0xebc1ab405b82c2 0x11c15080430766 0x11541ce818303fe 0x60e22a866f0d0a) (w 0x130a1abc45308a9 0x10c1ab83a582ce 0x5f4349465780b6 0x157c32a800b011a)) (q (w 0x1b43378089044a 0x5d40bb83570086 0xe9232ac4550cae 0x115432a818300da) (w 0x10e021805b06ae 0x1aa02dc43f00d5 0x130202dc05b0752 0xb8a0c1c15d02be)))) (q (q (q (w 0x16c0c1401d803a 0xd5e235810e80b7 0x1f603e80fb02a1 0x78a07dc15d0a11) (w 0x8cc03f80050c2e 0x61222ac2210166 0x5d40bb839306ae 0xb54080874c86af)) (q (w 0x8ca235c3090c4a 0x4a41e5407f80fe 0x1fe0d6807e8c2f 0x8d232ac3e70c09) (w 0x91c11a46578522 0x19ae19586f88cb3 0x1c1c3b3805f0de1 0x1a4e07d85228ce7))) (q (q (w 0xb7e18c82bf05bd 0x85234cc33f05a9 0x67a10ac40d089a 0x17f432281ef048e) (w 0x130c0b184fc833f 0x134a34fc183089b 0x58c28046a382c6 0x98c0ea46a7898e)) (q (w 0x72422081b68d5f 0x1af618c81d48d73 0x79e15681e70425 0x127207dc05b01f5) (w 0x12ec25086c902c6 0x1936326852e855b 0x1b16074872f05a1 0x1b1e26a81630a1d)))))) (q (q (q (q (q (w 0x10fe1d4843f0899 0x116c366c12906ad 0x5dc358848109be 0x1b3425f46b182ea) (w 0x58c316847d086a 0x5d40bb86a70d62 0x3a42b286c48d4f 0x191412b86a68acb)) (q (w 0xee419583250cf2 0x1b241d482a1073a 0x1a9c17f84788d4f 0x10fe326843f0d92) (w 0x3a422184730d89 0x153c291877909da 0x3ee07d843f091a 0x16c29483930d8d))) (q (q (w 0x15542bf859709e6 0x12ba07dc0fb0926 0xf040bd8029008e 0x58c250443f873a) (w 0x3ee07d843e8c9b 0x129c23d8393093d 0x128c0b3849d0956 0x1a9e07d84ab82c2)) (q (w 0x18740a680e909cd 0x1322358c1c700e6 0x1b140c986c782ce 0x1ac6358848e8d9b) (w 0x53422dc16508b5 0x1362369c1c700e6 0x1b7e02186dd82ce 0x11f41ab84610721)))) (q (q (q (w 0x62433c8167097e 0x51c3958075072e 0xd5e1ce82a1029a 0xd5a1c8c3e70be1) (w 0x116c1c884bf05fe 0x1ac436983a50dbe 0x10fc07d86a702c2 0x13541c984f286af)) (q (w 0x15542bf852902ce 0x3ec0b083570926 0x148c22184ec86af 0xe961ab80fb02c2) (w 0xe94221c167099d 0xa4a07dc0fb06ae 0xea41ce8043041e 0x16c364852e8527))) (q (q (w 0x12641c984f886af 0xd5c364858b0ab6 0x147c241829286af 0x10fc150805b0a5e) (w 0x19121d2c35701f6 0x116e12a82ff0aca 0x19ec09884210191 0x5fc0c0811900aa)) (q (w 0xe7402183a90792 0xa841d2845b09f2 0xe961ab80fb087e 0x124c2bf82930b75) (w 0x10fc1508357074a 0xd5e255829381f6 0x10c1d2c1710a25 0x15641c986dc8843))))) (q (q (q (q (w 0xfc098445b892e 0xfcc20f84270192 0x1cac02a80e501d6 0x13da01fc17f0302) (w 0x7fc210852d08b6 0x4c607d80430526 0xf341a883330711 0x17bc15c826f0512)) (q (w 0x5fc0c081210156 0x48610e824307ce 0x1b32137c0730299 0x9bc17f80430242) (w 0x464182433381d2 0x2ec05681210792 0x4dc30e80eb072e 0x9bc0a4817f0302))) (q (q (w 0x486021839d00e6 0xc162408501007d 0x5cc263847d007d 0x64c03182a1060a) (w 0x12fa01fc04305fa 0x48401f86c70722 0x10fc09881c70666 0xfe1ab829301f6)) (q (w 0xe4c29481710a1d 0x18e2bf85550926 0x18c26a81730a1d 0xfe149803f09e6) (w 0x1c4c19580ad0bc9 0xee43a481810d82 0x14240a1854d0752 0x15cc07d83930a46)))) (q (q (q (w 0xfc2cb854f091a 0x83a031c03f09da 0x3ec150859d0752 0x10fc031848d0ae6) (w 0x110a07dc03f073a 0x13b407d803f00c6 0x12ac156403f807e 0x3ee144842a80c7)) (q (w 0x12fc1e280d1078e 0x1df43784121873a 0x2ac0c281290c26 0xf1c1cd82890856) (w 0x10fc0ea83c50636 0x18c021803f058a 0x3ea098c39d0cf2 0x62c263823501a2))) (q (q (w 0x10fc0e281210262 0x32c1ce83b100c6 0x94412b82630bfa 0x32e36483a90c8a) (w 0x32c07dc05b0899 0x2ac21540cb8d92 0x94431f81810512 0x17f2090c39d0c8a)) (q (w 0x83c24383c90d7a 0xfc162843f0542 0x95c1d4839d0086 0x32c090413184c6) (w 0xe741d88063087e 0x140c0b184c880c7 0x5d40bb861a8197 0x184c1b486f08243))))))) (q (q (q (q (q (q (w 0xe6c09f81210252 0x10fc15081d50636 0x19e4021803f058a 0xc1c1ce81c5026e) (w 0x6fc2fd82148243 0xc1c090818b0312 0x5dc021843f0542 0xe740e2867902ea)) (q (w 0x95c13185fd0196 0x11e403183a90c8a 0x19e4098406381f6 0x18c1d4839d0c8a) (w 0x954031c6c908f2 0x13e402d852f0726 0x18c2c5855b0932 0x1382031c48f00b7))) (q (q (w 0x195412881610c76 0x18c02d803f087e 0x14b2065c04309ee 0x71a07dc39302c2) (w 0x18c32a82510c76 0x48621f803f00b6 0x156424b858701f5 0x16c03180cb0242)) (q (w 0xc1c343405b8086 0x32e02881c080c7 0xe741e4868101b9 0x41c30784fc81bb) (w 0x19c05b8093030a 0x1384274846480cf 0x58405b869500ce 0x1624261406782ca)))) (q (q (q (w 0x59c26584c708fa 0xffa07dc16100ce 0x13f42408501052a 0x3ec0ff81810162) (w 0x5940b086bf0d82 0x19f2033c0670ca6 0x186436886b30e92 0x10c1d781c10042)) (q (w 0x5d40bb80470542 0x24c02886850d2a 0x1914131839d030a 0x3ee22981828043) (w 0x1854047800d0339 0x5d433785b50876 0x19e41d4858a811f 0x4c6036844c8243))) (q (q (w 0x18ca0a1c58d0c1d 0x1c0c2da818500a2 0x8b409f80130286 0x156c036860f08ee) (w 0x19c09084990a5e 0x1b434f4051873a 0xe7403381210042 0x5dc0ba80fb00a2)) (q (w 0x50c04784e08043 0x1d2418d822d0736 0x1a1433786b30b6a 0x17f41d480670242) (w 0x19141318257073a 0x2fc0bb817500a2 0x1b2407d80210262 0x5dc0ba80fb00a2))))) (q (q (q (q (w 0xc640af862c8043 0xf2412b82630232 0x1541d486450bfa 0x60405880b702fe) (w 0x19c315839d0042 0x23e0108181016e 0x46418c81310d65 0x17f41e4825704c6)) (q (w 0x19c09083a90c8a 0x2c405b817f00aa 0x23c1ce80210302 0x48c1d780dc8233) (w 0x14bc2ad805100da 0x2c404781190932 0x5fc0c08055016e 0x11c15080430042))) (q (q (w 0x861ce80670242 0x104a023c2630275 0x7b41fe40518d2a 0xef411486b70756) (w 0xef2033c7250776 0x224043408f8656 0x3763a18182810f 0x1a9208cc75707a9)) (q (w 0xe8411a4121852e 0x122a09dc5770263 0xf841ea83d3053a 0x83e14486a483ff) (w 0x19c219421587aa 0x19e12d802102f2 0x45c03380a70e31 0x1742033c0c30e42)))) (q (q (q (w 0x83c29242358e4a 0x83e06e83e107aa 0x1a9212ac0dd0a49 0x10e422e8121014e) (w 0x95439286f3008e 0xa84010820f0a5a 0x48606e851b0a3e 0xf841ea829d010d)) (q (w 0x83e050808c810f 0x95618e822302a5 0x3b2149c0a7046d 0x5e40ce811700c6) (w 0xfcc2178425086e 0x4c16583f70006 0x19bc2af822d0772 0x504131860f041e))) (q (q (w 0x5243218397027e 0x1b401082250112 0x147c03340038242 0x18e06e80030a4e) (w 0x1b4321826507c9 0xc03180678c5e 0x1c0413284108007 0x8400180dd0a62)) (q (w 0xc0b085a88007 0x9f42d940638a4a 0xc1ac40dd89b6 0x462090c0030a5e) (w 0x80213ec3a10716 0xa141df40bf817e 0xf7408c42018686 0xa1603181210742)))))) (q (q (q (q (q (w 0x61410a83db0c69 0x58414285270186 0x16a2031c0630242 0xd4433341218006) (w 0xa1639c8632842b 0x1a9214ac117041e 0x30c135c26b048e 0x115c0bc8117030a)) (q (w 0x8b433f81430862 0x126401081490456 0xc01282930ab6 0x26c090806300da) (w 0x176c08b8284852f 0xc2c584990042 0x4840128293016e 0xc031829709b6))) (q (q (w 0x8414a81848243 0x15d4031428580da 0xa5405b830c852b 0x115c13541218242) (w 0x157c116867f0286 0x2dc06181490456 0x22409081c5052a 0x1b40128003044a)) (q (w 0x59c26e406380c6 0x163c24d8285016e 0x8400180630b92 0xc0b085c88243) (w 0x14c2001c0630042 0x18c01080030242 0x17240b285168007 0x11c39286f480c7)))) (q (q (q (w 0x4860c0817f0162 0xee20e2c00307f5 0xaf415f83bb0d5e 0x1492135c725072a) (w 0xc09042858db2 0x147c241851b0a5a 0x48c2c385b48243 0xfcc21180ed0256)) (q (w 0xee400981430596 0x183c337822d0abe 0xe5c09f81410302 0x484036847702fe) (w 0xc1128089010e 0x19c293406d8306 0x19e0c1806d038a 0x1b61b8827d0b51))) (q (q (w 0x49c0c080b10015 0xc03685c502fe 0x14bc2ad858b0932 0x2c1fd85b28017) (w 0x123c001818300ce 0x19e00181808017 0x16d2005c4530015 0x5fc03381230ce6)) (q (w 0xc27d80fb0a62 0x2c2ae858f0936 0x8c16d40038042 0x8607587268017) (w 0x1c42011c6eb046d 0x1a62033c445075a 0xce416b406d8166 0x2c623184d0810f))))) (q (q (q (q (w 0x143a076c0a10121 0x19ac1dc40fb8e92 0x4861d486170e26 0x1a2c05380590825) (w 0x45c34a80b9055e 0x30c13086450e42 0x29c34580508173 0xee2028c0c30556)) (q (w 0x4f61938127827a 0xeec0f782df03a9 0x59425041438772 0x17f41b9819e838b) (w 0xe7431f83c902fe 0xc941db419f8752 0xd54172427d8756 0x941d08524852b))) (q (q (w 0x6860d081e2852f 0xacc2f286f50795 0x13fa156c6f30e26 0x4dc11a42bf82c6) (w 0x17e02f864e846b 0x13d216bc05d0c61 0xb7e2ab84950ce6 0x11a413481d30659)) (q (w 0xb1400182df08ae 0x74e1b881ef0136 0x111c12382370b49 0x7bc0e985bf0de6) (w 0x160c2ab86450bfa 0xc04d82a1004a 0x1bd4065809283a7 0x61413382590726)))) (q (q (q (w 0x18840bb81750c8a 0x74c26b8065016e 0x32e2c18557092a 0x4fc0a685850125) (w 0x5240c2817702ea 0x74e05b80650c42 0x83c08b87390125 0x2dc0e98621030a)) (q (w 0x160c2ab849500ca 0xb7e0b184d684d3 0xc161f383450b9d 0x1dec28886ff05bd) (w 0x160c2ab84950a56 0xe640a442df8b6e 0x135c0b98510861b 0xc760ae851082e7))) (q (q (w 0x2a05cc0b90d39 0xefa118c2210462 0x1c3c011433387b6 0x18a434e811709ea) (w 0x12542d2814b09ae 0x8e18e852b004a 0x52e0e0867307fd 0x150c1a1c1570a21)) (q (w 0xde2011c02306af 0x8422243598236 0x8b4009814c86d3 0x4ac314437380ea) (w 0xe4613083bc8717 0x70a1cec1650a21 0x9a40b943af809e 0x5ce18e852b096e)))))))) (q (q (q (q (q (q (q (w 0x9a615981870889 0x14440b184d70e26 0x160c2ab84950de6 0x150a1d8c31d0a56) (w 0x17040b9c15b02e6 0xc1428843b18762 0x8c2d783b10b7e 0xb7c27a430589ea)) (q (w 0xb7e18e83050b82 0xf8401281190b49 0x16fc25b80cb0b86 0xd0c2a185c10762) (w 0x8c2d7830505be 0x32e27a831d0a56 0x5cc2e0865d0a21 0x1664001831d0a56))) (q (q (w 0x13d2065c4b70196 0xacc3898445030e 0x160c2ab84950de6 0x46618e852b09ae) (w 0xc7429581390b31 0x9a20b9c39d0b82 0x16fa134c7130de6 0x4661ce85c10232)) (q (w 0x198c06a860303c5 0x7fe11f81ff0daa 0x160c2ab84950725 0x170a16fc31d0a56) (w 0x16bc0b982df03fe 0x135c08c80cb0046 0xf8416f85c28197 0x135c01185af0196)))) (q (q (q (w 0x8e0b184f50232 0xdec050811b03f1 0x8c28840cb86ee 0xc02d402386ae) (w 0x17fc00982cc80b7 0x5ce16e83148233 0xc420fcc3090045 0xb740db41ff85ba)) (q (w 0xb7e1b28022836f 0xdba173c2e70045 0xb74082430585ba 0xc261858022820b) (w 0x8a185c3610045 0x182401141018202 0xc5616e85d28623 0x8a18ec6b50045))) (q (q (w 0x40c01143438cea 0xd5e31e80228207 0x8a1b0c7310045 0x189401143658bd6) (w 0x44e089802286df 0x8a063c2dd018d 0xb74237437b8ed2 0xec62208022873b)) (q (w 0x2c2011c46b0045 0x12404c40b185ba 0xb7612d83bc8133 0xb6a1e2c44f08b1) (w 0x9941de43c7834a 0xd7e08d835e8793 0x11240098265079d 0xb3416783bd0566))))) (q (q (q (q (w 0xb3e17c83b9072a 0x159c17a804b0b41 0xe0e1c185948097 0xf2e30b802d0215) (w 0xe0e1f283830365 0x149a1e6c1570a19 0x1d43c243cf82ba 0x149a03ac6f10ece)) (q (w 0xc4c269815d04d2 0x14342bd85530922 0x49a134c4f106da 0x1bfa1f2c32701d2) (w 0xbdc08543fd81d2 0x10a42da81328843 0xa4c0a5413380aa 0x1c5a211c1230252))) (q (q (w 0xb8420c826704b2 0x5042fc80090772 0x5341cb8399027e 0xbdc1cf8107028e) (w 0x108621084f084b3 0x11a40f783190659 0x17e423083b905c2 0xbdc1cf83970732)) (q (w 0xbac354804a8733 0x38407485ad0682 0x60421182590842 0x154c248853f030a) (w 0xe0c112850d0af6 0x9a4278839f0b62 0x159a025c5a106da 0x16b417281b1022a)))) (q (q (q (w 0x5fc07080e90236 0x61c1c781230212 0x14fc025831309a6 0x15ec2a98491079a) (w 0xbdc1cf85b10706 0x6cc2d0826909e2 0xb54078874c8097 0x14341a081f906de)) (q (w 0x12e02582690b62 0x154c24883fd079d 0x16b4278850d0af6 0x1434351836d0096) (w 0x1d143a784bc8097 0x52c38784be822b 0xbc423383fb02ea 0x94c265872108fa))) (q (q (w 0x17f4025849d0c8a 0x45426284dd098e 0x45601280290096 0x4520d9c36903a9) (w 0x77c2fe4259857e 0x6141fd864502ee 0x13ec061868b0d2a 0x96406181850256)) (q (w 0x12b408a41df8096 0x5dc2be814a84d3 0xfec08b81df04d2 0x30c3458695030a) (w 0x15720efc04b04b2 0x12c01281df0a0e 0x9401481150c9a 0x7160e284ba822b)))))) (q (q (q (q (q (w 0xa60128029022a 0x1724012816b0095 0x74a0b5c11502ce 0x123a0efc4db0ab6) (w 0x1a2c0b581df03a6 0xa408a80c30d2a 0x12c01285070096 0x1374032861e83bf)) (q (w 0x12c014816b03be 0x47608e85468053 0xaba014c1150052 0x13ea08ac20b04be) (w 0x164344416b82da 0x5a202cc2af0556 0xa20b4c3bf0642 0x5a2014c3db07ce))) (q (q (w 0x12a0b4c2ff01d2 0xf7402541df847a 0x96613b804a847b 0x12a11fc23f0095) (w 0x344025426984fe 0x9de13c804a81a3 0x12a13cc3e10095 0x9ec0254217842e)) (q (w 0x9d613a804a84f7 0x12a10cc2190095 0xa74025427f8536 0x87610e804a8537) (w 0x12a10fc21f0095 0x35c02542438486 0x9b6136804a81af 0x12a066c0cd0095)))) (q (q (q (w 0xaec02540d581aa 0xac6158804a853b 0x12a15ac2b50095 0xae402542b7856e) (w 0xae615083f08097 0xfba143c2a1050d 0xfa401442a18542 0x8061ed82008053)) (q (w 0x1b214ac2f30529 0xe74058406d83b2 0x7660bd865c8163 0x4ea15dc327059d) (w 0x78a09dc1fd03f6 0x6d41ab41fb84da 0x128400184fe83fb 0xbc603c8163059f))) (q (q (w 0xa72179c21f0395 0x36c08243138432 0xda609d8412820b 0x1122160c13b0581) (w 0x4ec233436d8276 0xe7609d83fe8707 0x10321e6c13b0889 0x4ec02043cf8276)) (q (w 0xf7609d840e8083 0x10e21f0c13b0895 0x4ec22343e78276 0x75609d81d487d3) (w 0x184a1f7c13b0bc9 0x4ec38843f18276 0x103609d86fe87ff 0x1d82207c13b0ded))))) (q (q (q (q (w 0x4ec1c744138276 0x108609d8536871f 0x37a1c9c13b0725 0x4ec1e840df8276) (w 0x70609d81c087a3 0x9aa211c13b0ba1 0x4ec090426b8276 0xab609d82ac8243)) (q (w 0x50a1fac13b07e9 0x4ec11a41438276 0x74e09d81d2846b 0xaea0a5c13b0295) (w 0x4ec09942bb8276 0xff609d83fc8267 0x19a0d9c13b0365 0x4a41f740678276))) (q (q (w 0x5fc0c082470146 0x10ec1e640a38c7e 0x3ca0cdc19b0277 0x1f41bd40f380fa) (w 0xcc400c831e80fb 0xc2e18587710c02 0x48200cc01902a5 0xea410443318e92)) (q (w 0xb0e161839a8413 0x8416481410735 0x9fc3554021804a 0xedc1ca82fa8593) (w 0x4d41c442fb864e 0xede19886208713 0x14e2212c29b07a9 0xb9a15bc2b70156)))) (q (q (q (w 0x9ec1df42e7836a 0x10a60688096884f 0x1b920e5c21d0395 0x9641df442b85ea) (w 0x10ce0d981468863 0xef42fc83ab03da 0x4dc39283bb0452 0x4c008814c886f)) (q (w 0x1e603c84288027 0x1661dd83ab00b1 0xc6e18d83190855 0x10a609380e909f5) (w 0x6ce38983870365 0xe1e1958325064e 0x6cc2ae849b0819 0x126c19383250656))) (q (q (w 0x103c36141b38aba 0xef41e4806103d6 0xeac1d68149059a 0xf261dc8397072a) (w 0xa720d9c1b30851 0x34610e80d10486 0x19a207c1570a2d 0xc940a3872b0dce)) (q (w 0xafc2624429824e 0x77c10e829c857f 0xe1e1c383c88873 0x13621e4c22500b5) (w 0x171409c843f82c6 0x10da220c51301de 0xff42dc444384b6 0x111627b8559092e))))))) (q (q (q (q (q (q (w 0x3c43a0838508e1 0xb6c220859b01c2 0x111e0c3836d0642 0x125c27b8445034a) (w 0x11042cd823f0ab2 0x3941c3444989b2 0x144a1c3c40d01d6 0x1dfc36244498892)) (q (w 0xd740c785b909ee 0x112413b807b0ea6 0x1126220859b047e 0xd42898387087d) (w 0x11242ac84970b72 0x354066804c806b 0x21c0b98100819b 0x88400280b301e2))) (q (q (w 0x9dc03d807f0466 0x7a40df40d5847e 0x6c41e6838783da 0x15b42ac85a70636) (w 0x125c223444b804a 0x6b41bd44478ab2 0x1c4c1b6844b088e 0x144c06a84d9030e)) (q (w 0x112401a84f70ac2 0x166c2ac8497047e 0x18542b640358882 0x166c0a680e10622) (w 0x12e403284450882 0x39c1cc40d5806a 0xb1406a8149029a 0x1942ac8497088a)))) (q (q (q (w 0x18e427b80350972 0x144c31b843e806b 0x2f406c40d5806a 0xf54144816309b2) (w 0x144c06a83a90b8e 0x5ec1d980350572 0x10a401083fe806b 0xbf412f83b9064a)) (q (w 0x3bc2e240d58776 0x8fc04b4035806a 0x63c0e540d781ae 0x39e16285e903fe) (w 0xb4202879d07cd 0xcc1f582f281df 0x4ac0844149809a 0xd8436d81048397))) (q (q (w 0x3840e583a507b6 0x1454079850f05fe 0xae609583a48397 0xbfc17b83b10a1d) (w 0x1b8c10a82a886c3 0xcdc2e54215841a 0x93406082b6866f 0xc8419b86910572)) (q (w 0x145411e82db0a42 0x9740c784750326 0x8ac116825104ca 0x16c28b8503060e) (w 0x13040a8805d044a 0x13fc26f815105e2 0x8a407984748183 0x145c16781cb04ca))))) (q (q (q (q (w 0x13fc060822500b6 0x30627e869f09be 0xf620e5c27906c9 0x1a940a48289023e) (w 0x90c1d08229031e 0x90c03c84c104ca 0x89402d8517010a 0x13fc28a82cf0a16)) (q (w 0x1e416b815080f3 0x45c02c425d8a2a 0x2ac0cb8181030a 0x3cc04b850f0452) (w 0x1404240825d029e 0x96c27f82cf0a16 0xb7a02cc51500f2 0x144c08583d901de))) (q (q (w 0x65c16382890516 0xb7435282fb05fe 0x1c3c2878229000e 0x36c07a80f3000a) (w 0x6e4001850101c2 0xe84112805b0a2e 0x2540a8825b0a16 0x13fc28a807900b2)) (q (w 0x3fc0024059859e 0x58402c80310066 0x13f406082cf010a 0xcc436080a28063) (w 0x86c07e40598c8a 0xf3420380db0216 0x143c07d86110656 0x1c4c30b80e10a02)))) (q (q (q (w 0x145434f80f309be 0x54426f836102c2 0x6e427e80890102 0x8740ef86b880f3) (w 0x6dc07381ce812b 0x3b41b2801f020e 0xedc28b836904f2 0x87431080950a1e)) (q (w 0x14e409181290a26 0x137c28084810bb6 0x7e05c81df016e 0x130204ac15f09f9) (w 0x128427e8095003e 0x1454018850900f2 0x7e27e816109fe 0x13f203cc2810ec9))) (q (q (w 0x16426f409582c2 0xeec16985010902 0x54407082fd0752 0x20428583a101f6) (w 0x142427e869f058a 0x1642ec850e80b3 0x142427e808102a2 0x9e4210874680b3)) (q (w 0xd9419583e107b2 0x3ec308871305be 0x42409186a10a26 0x1764183850f05de) (w 0x145c0af84c101ea 0x54428580e100b2 0x142428084810102 0x7c28184fd0062)))))) (q (q (q (q (w 0xc627f80950a2a 0x7c281876b09bd 0x13f40af84c1016e 0x7e01884a109fe) (w 0xac09480ed06d1 0x4c0fb4031822e 0x1cac332813f0282 0x1d443b24059828e)) (q (w 0x206014833d0af2 0x12040b381d30981 0x1a8437e40958a02 0x28e26f801f012f) (w 0x118409181330121 0x51c009802b0966 0xc05186c500b2 0xbfc07485010902))) (q (q (w 0x24600f84df09fe 0xccc110831700f1 0xe4c28a832f0a2e 0x118420c846907fa) (w 0x644190813f0282 0x19940a3814d0026 0x140424085090d8a 0x144c27f82ff01d2)) (q (w 0x4c23a872a8027 0xbfc07482c50372 0x4e048801f09be 0x89c21b848f0a29) (w 0x120413786c5029a 0x137c17f80e90a02 0x12040098059003e 0x7c26f82ff01d2)))) (q (w 0x4e26f801f012e 0xde40dd82390a15 0x28424083690236 0xc0c3a58539009e) (w 0x137c27f80250d42 0x79803e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5704785945),(5,1031444174590025892),(9,12886311013),(12,13221798042),(14,531481937547378695),(15,12886310964),(16,982961267451935292378220634118),(17,132506990714982),(18,974901),(20,141304224686133),(22,9740205143287027277828),(23,9740205152083120300036),(24,311982955194484279556570292230),(25,905319193217540233),(26,131948912058421),(31,1026937271796375576),(32,1823983139865886726),(33,69826572361793),(35,68727060734029),(37,9445732883617782431840),(38,11678236816),(40,311990209745535162208105996304),(41,4169459613795195428873),(44,31435797930625202546573318),(45,116556756066369),(47,3556974611),(49,17046683772),(51,14610384314612012646466),(52,125357748199465),(53,1482876),(54,8892384613399527071949),(58,119989023840511191429562374),(60,7084324412717191995401),(62,125906229338214),(63,8449599696438547390597),(64,76473450475237044485718069),(67,1058473471150235812),(71,68726255485005),(74,9334827190256291717145),(76,119859720872106),(78,4612122903327317114900),(84,1392792),(88,900805694294048796),(89,1053968221517553861),(92,563003284097572889),(95,62126769250321),(99,1400935),(101,18777536198219675800707853522147934214),(102,95668317397088),(103,139103926198485),(104,77380144776882224662519904),(105,1062975419295572101),(106,309521885785522507104397991942),(107,7859182254250924245088),(108,563003286043754525),(110,9298154421375527026716),(111,1338799982066081742430052236369926),(118,34636696854536),(124,1062975420436422789),(128,1335398),(129,10268835942),(130,11678294119),(137,132506923147366),(138,563003284903239712),(140,3984965150914137309189),(142,12885917760),(144,21104029996759812081859804496444760070),(146,508963388110790697),(147,68726724927524),(151,62126769283089),(152,6308945990),(153,119687788433222471958863878),(154,132503030833310),(155,5704687635),(156,68725181423645),(157,1463728159052103746),(158,563012082606710820),(161,20771662180298659049599354449450025026),(164,4381498185528338874150457893978199),(165,2271793299714247855673516140658694),(180,9445872497398072647721),(181,1143983581363085332),(182,55528894308372),(185,131957033336935),(193,1482780),(195,14647012061240600272902),(202,3837377684774920298501),(205,262470492258837264976979705860),(206,11953940561512800755716),(207,4686036000755170156606),(208,1053962173867958469),(209,132506520756425),(212,4169459609948582846505),(217,9371513511723756068893),(218,1638599),(219,1630311),(224,33851730937316415532826630),(226,10201563160),(227,2072628),(228,72846230213461798211363014),(229,140203906613344),(232,1139536612960870563),(234,33853944816854227697107010),(235,68727060832333),(236,869289844227612725),(238,14832099453),(239,119311307448416),(241,15705260236),(243,101553901355202207348424720),(248,4021804581567745728538),(252,132506789388390),(253,1053963823135424608),(254,1148550411500191846),(255,131957033566311),(256,1148557009375305885),(257,468400752277331985),(258,62128917061649),(259,4169428084752130842692),(260,572025879736934462),(263,34636696854548),(264,12396644407632368042000),(265,12396716465226405969936),(266,77073190401493014535340073),(267,114912724066400),(268,132505178579040),(270,132505178546272),(271,114912455172192),(273,1736859),(280,1031441424267378837),(282,2535563669437265172788473585778692),(285,4353868501692438945862),(286,141304359002208),(287,119311307055200),(289,119310501748832),(290,14832672853),(298,16040943828),(300,139103053717600),(308,139103053258848),(309,4612190478217146703938),(310,121510733455456),(312,653663775470538107443168280585),(314,121510330736736),(315,121510330343520),(316,141304358903904),(317,139103053652064),(318,68726658211932),(319,140202699612256),(322,98962959310900),(323,9298154428527721807969),(326,55531511914573),(329,64877025026079),(330,4353940564782893883433),(331,1474679),(332,12913288357382577635358),(333,140202699120736),(334,9445723876418527690848),(335,9335106465120168443968),(336,1157564759123951713),(337,1703885830812074789711195846787076),(342,309519164411012158995187343366),(344,9445732885817342951520),(345,68727060668445),(346,9445732885817342558304),(349,4612194980715450351645),(351,12885426204),(352,31133492715769044853112836),(353,1000292428333994547346080677922),(356,77077655081078384784834644),(366,68726725288021),(367,140203907735654),(371,130857454600294),(373,1085497267938042057),(377,65289410742128094764662880),(386,1080995317913337959),(388,128108474212454),(389,1085496718383685734),(390,6644211732),(392,1031441426146426982),(393,77380144776890474221011040),(394,13422633063),(397,4353922552585622577225),(398,1062975419631042662),(417,1062975419899781222),(419,1085497816955330684),(427,1148550411500175462),(428,4169432579004298559535),(429,572024229798092847),(430,8449599696438547783828),(431,13503584177088541573183),(434,140754603090022),(436,4648863258642112184326),(437,140754603040943),(438,1783494179163750429),(439,1085497267937640550),(441,5704687621),(445,1081446),(448,130307496837232),(449,2535581007851886594640759165796358),(450,117108861247637),(451,490949539156009030),(452,77380144857966262831390878),(453,508960088569225245),(455,14610114065644726231046),(456,68726725287965),(457,38385830035745321546653702),(462,1783450743219552262),(465,15705219276),(471,3837283095438648680465),(482,970579147012894372153837092880),(483,1062975420436652196),(484,8523522113),(485,5354813648655275365479538621612036),(486,1783483732595408962),(487,1751925545827958790),(488,2271899778577406276412820123099173),(494,1765436344710070278),(495,468429890140839944),(496,1837526928123854914),(498,563012082606710825),(499,1769972933713297474),(500,262472305979671137239836409884),(502,1967621532471114880177750824689670),(503,262470491963644309505084358662),(504,14610393299268996825094),(505,14351864145614343290884),(506,277330608654923735874344075280),(507,14499438098204019703812),(508,14647012050793696116740),(509,53330676531225),(510,37782658402526766255284230),(512,1062975420973621412),(515,3252489),(516,2760969),(517,3350797),(518,37782658402526765919739910),(519,17047232638),(520,17046683676),(521,14610384323408374276162),(522,3219821),(523,309514328707733704327517413382),(525,3252501),(526,3350805),(529,262470491963644302907209203716),(530,140754602418272),(531,1153060608667132000),(533,4353927053985891147849),(534,3350833),(536,1153060608667197536),(537,18611402986106112216373822449032249350),(538,1026906480504512540),(539,37783064348007572041015302),(540,77380144776888824685133920),(541,3252549),(542,7379400247656378327068),(545,37783064370525570177867782),(554,70730610047152245267865753),(556,831929862612931781365135179792),(560,14647012061241271173124),(569,207994783005541166839316545542),(583,2072604),(614,1053962173263609884),(629,426024),(642,56631157776457),(668,62126769381408),(680,15302303844),(693,508960088569225241),(704,62125628530696),(712,1080963427981983772),(742,16979820572),(746,55528894382121),(747,69827377897573),(750,1351829),(751,15369412756),(752,62126769381384),(753,1062975420436349077),(755,1044961022262485156),(758,16912449588),(761,9335119959969353203776),(762,1053962173263806516),(763,7583834119),(764,8389361715),(766,8523849836),(768,1085496718383685828),(770,1153060609002873052),(771,140754603090155),(773,1080973872201539612),(774,15369347237),(775,46732801245209),(779,35736879603729),(780,328785314934104084),(784,35738288889881),(785,508960090381426720),(787,9999974485),(788,53330676416541),(794,1080962870977921073),(795,68727664812061),(797,50583239565341),(800,531478088451285062),(801,68725651185684),(802,8523849820),(803,572024230469492830),(804,75323526160420),(805,4169450606599229481008),(807,3556933651),(808,534852968530387177594783252633),(811,572022029969711174),(812,531475889428029510),(813,69827377856604),(815,8154415749262129758261),(816,13221199957),(818,486445941139087396),(820,131956697014313),(822,531485236149411941),(824,1053962173263904832),(825,14647012061240600240134),(827,831929559901816484800003047440),(833,1157564200911765568),(838,4169419062158102487081),(839,14647165196274395291652),(841,14227767348),(843,468414496172703769),(845,57177826205701),(846,53330676531229),(847,426012),(848,864785694038827049),(850,770135),(853,1053962173800874068),(854,1135035763589218428),(859,6174711875),(861,9482653343878499565664),(863,35736879570961),(864,69823350825001),(866,468429891147571241),(868,69827377668125),(869,69826908004439),(871,508942494772469785),(875,64878098964553),(876,6912925769),(880,572010485164728400),(884,4353927054535982506057),(885,29319956398876567586078726),(887,125906229502100),(888,14647012061240600199174),(889,8389533803),(893,9999654948),(894,508962286787231785),(900,29139474292761),(901,554002134774620228),(902,119687235224564391571881990),(903,53330676359185),(905,8389353501),(906,8389402715),(910,531481387187494985),(912,53330676416537),(914,8389353557),(916,752701397534941437366261555216),(917,468429891147571236),(919,55531981414441),(921,4353900032388126613551),(925,436893148548169759),(926,53332018634781),(928,68725651185700),(929,68725181227033),(930,563003283292266521),(932,8389484645),(933,62126769553449),(935,69827377766429),(940,140754603090095),(945,1144042962843959422),(946,128657491853484),(947,119988322805682997972582406),(951,68726255525965),(966,15905841277),(970,55531511914569),(971,563005485268770889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xfdc09b83c70a11 0x1e4281802d080a 0x1a6c009850f0a02 0xc8408480e301c2) (w 0x12041b4811b06ee 0x1d2c29c804f0142 0x13fc26f86a10606 0xfdc1e24079803e)) (q (w 0x1e402f856b0056 0x46c084869b01c6 0xc0c280848106d2 0x13c3a580a10d42) (w 0x137c00f84ff0a72 0xd4c1e182c280bf 0x40d4864b0632 0x3242308077005a))) (q (q (w 0x1bc420f80090116 0xf3c02084070836 0xe4c02186c107e2 0x1404240804f00be) (w 0x28435083030026 0x9426f874b0a72 0xc0c08684ff003e 0x4ca000c4df0d42)) (q (w 0x6040bf86730246 0x2a2020c5010902 0x13e1b28043818e 0x52c12f82130e75) (w 0x1c8438681230062 0x145c02782790186 0x1afc339845107e2 0x22428084810082)))) (q (q (q (w 0x7c000851309be 0x181c28b404189fe 0x145401480950102 0x4c287801f0082) (w 0xc28480010a26 0x19640ea404189fe 0x7bc011831b0362 0x4c28785010642)) (q (w 0x7c01280010a26 0x145c36b8356809f 0x142c0da804f0bfa 0x4c00085130a1e) (w 0x13e00f80250372 0x1804110806d0ec9 0x140a02fc30f034a 0x4c287805f009e))) (q (q (w 0xe1a027c0010a26 0x3841b7850b0362 0xeb40a3832103aa 0xeec2fc83bd0756) (w 0x143c26f8501060e 0x7c00085130026 0x17c281404f809e 0x144c009850f009e)) (q (w 0x2f41f6404f8002 0x181421884c104a2 0x14541c0802902ce 0x7c2808481009e) (w 0x4c28784df09fe 0x10da027c0010a26 0x13c28485010902 0x1d9202fc01f0002))))) (q (q (q (q (w 0x18ec260820104e6 0xf2428b83d306c6 0x17c28a80290c0a 0x4c28784ff003e) (w 0x13c28480010a26 0x9ac215850a80bf 0x140c1e9836506a2 0x16c260851701a2)) (q (w 0x181428a826504b6 0x13fc00f80250a02 0x428980130a1e 0x13c28480410942) (w 0x145a009c05f04a2 0x145412d805b04f2 0x4c28484ff0052 0x4289804f00be))) (q (q (w 0x4e0ad8001803e 0x137a00fc2210a11 0x12040ac84c107fa 0x400985150a02) (w 0x13e1f186068083 0xbac28185050a15 0xf541448365067e 0x104287800107c6)) (q (w 0x7c000804f0eca 0xc0c26f401f8a12 0x61c37983cc8083 0x1304027c2b30e26) (w 0x137c0ad851502b2 0x144c00085010902 0xac250401f803e 0xc2408580d70a06)))) (q (q (q (w 0xb540708017002a 0x6b4365878d05b6 0x9408084df000a 0x5628b850b0002) (w 0xb6c06380990209 0x142c0d88503034a 0xd4c3c682e50442 0x940008517002a)) (q (w 0x4c28a85090082 0x175c2874015803e 0x145c0098515002a 0x17f428b4015803e) (w 0xbac2874017803e 0x10618382ff0a06 0xc6c1c3865703a9 0x140c28585010362))) (q (q (w 0x144c1908041004a 0x137c01182eb058a 0x2011c5130642 0x143c1fe84c102b2) (w 0x140424084df0046 0x7c28b80150a12 0x4c28a4015802e 0x5540004013802a)) (q (w 0x1302009c01309fa 0x56c0ac85150272 0x4e27e80010026 0x4a00ac3070d2d) (w 0xf72000c00102aa 0xeb41e64013882a 0x4ec0ce40178756 0x8e16f83d8803f)))))) (q (q (q (q (q (w 0x752014c0290c09 0xc01f4041870e 0x17e01481c6807f 0xfba03cc2710b01) (w 0x1c2c1dc4081815a 0xb82045c32705f2 0x3141ee40918236 0x5940004095816a)) (q (w 0xdc20583e0812f 0x2660b18000806f 0x2051c1570001 0xc25140a9869e) (w 0x30e06980008183 0xac2025c0cd0095 0xeba062c21d04f2 0xa3c11b405780ae))) (q (q (w 0x1ab413484cc8193 0x34413d80dc81a3 0x34e0ae800081a3 0x12a06bc0f10001) (w 0x4400f404b843a 0x8a411583ab03da 0x7e39283bb077a 0xfa206dc3410001)) (q (w 0xab43238645048e 0xca4191817502ee 0x67a06ec5fd0412 0x39e1d4835b02ea) (w 0x2077c33b0001 0x9d435640f182e2 0x3d61a5800081e7 0xbaa005c00b0001)))) (q (q (q (w 0x14d42a385450be6 0xc3c1c640fb858a 0x4b402940fd843a 0x844204807880a7) (w 0xddc1bc83290376 0x634171405380a6 0x107403b40798316 0x14b401a854480ef)) (q (w 0x4160aa8544806b 0xb62084c59b0006 0x19a400080f70cc2 0x3de27b825b05d2) (w 0x42e12d86270bbd 0x2540168123021d 0x6641f38407055e 0x1c9403383f50596))) (q (q (w 0x1e5c1de82290e1e 0x43e12d827d051a 0x125c07b810b0b72 0x4142e284f70ab2) (w 0x4132859081ef 0x6dc32481cc820b 0x524022810303fe 0x64c165856d0486)) (q (w 0x169c1d08229031e 0x19a40428105077a 0x1bba022c4f70b72 0x5bc26c82650c4e) (w 0x171425c80450002 0x166c084816101ee 0x2161a28000808b 0x207bc3350001))))) (q (q (q (q (w 0xe40004103869a 0x41619c80008073 0x2084c1110001 0x1834000410b826a) (w 0x4b61a380008223 0x2099c1d10001 0x115400041358bce 0x21e04380008277)) (q (w 0x20a4c1d90001 0x8c400041138226 0x3e607c80008297 0x78a000c3890001) (w 0xd24213414f81de 0x426084831e82a3 0x1ca20abc35f05c1 0x5fc0c0873300aa))) (q (q (w 0x1dbc00b405582ae 0xcfc1a141578826 0x8843008763036e 0x87418781a50392) (w 0x194208415983be 0x5642de816b02b7 0x83c01381c082b3 0x56c08b86190126)) (q (w 0x6140c0849b06e2 0x1522013c1590ae2 0x9e01380938146 0x9c2cf80030125) (w 0x29c0188676804f 0x1441ce845104be 0xfec09181290ce6 0x126c2078549030a)))) (q (q (q (w 0x9c1b880630aba 0x57c298402789f6 0xa4c1b44031804e 0x1afc310849b0742) (w 0x6142d584fb0246 0x5542a4803109ba 0x2a013c0270a62 0x2dc208400b81ae)) (q (w 0x51a013c0270126 0x17e41de83ab07a2 0x35c00240318776 0x5560b084c280a3) (w 0x47c11a83170609 0x90c1ec813f018a 0x8e421e82890736 0x131c23e84d10d4a))) (q (q (w 0x16c26e8003093a 0x13141cf8373044a 0xdcc09b82c10146 0x98c12d825108fa) (w 0x31634f83b504ae 0x51c00b8767097d 0xeec194811f872e 0x60c2618437026e)) (q (w 0x316263847d018a 0xef41dc8263023d 0x11f4062869f026e 0x1d6426c40c5898e) (w 0x2ae05580cd0a72 0x34426682170539 0x8f41b583d504fe 0x91414e40d189b6))))))) (q (q (q (q (q (q (w 0x134019821f05e6 0x90c0db80ab01a2 0x8f42128003093a 0x136c112805b09ba) (w 0xce05184c5018a 0x1344026c43d0471 0xe7c25f80330157 0x1361cf804c8067)) (q (w 0x346071813f028d 0x432026c04d09a1 0x29c0f340e38246 0x38c04a83dd0302) (w 0x1144201802d0bc2 0x3441fc83f307ee 0x12fc00182f70e1e 0xcc1b9804d0372))) (q (q (w 0x1314263847d026e 0x31426d81550146 0xce0e584dc805b 0x31604b814909b5) (w 0x131402d84430065 0x894263847d018a 0x1364016809709b6 0xbfc001810e805b)) (q (w 0xb6016869e8067 0x11c37980750799 0x131c23e81370e4a 0x12fc04b84db005a) (w 0x36c1b7402d8d3e 0x14e432580ca808f 0x36c26c812b0e96 0x11f400280f90642)))) (q (q (q (w 0x40421a802d099e 0xb426783110992 0x38406984c3086a 0xac2c04075898a) (w 0xc4426480750057 0x133c02384d90256 0x34c2618435005a 0x1d625f84c501c2)) (q (w 0x34c26182c50869 0xc44023860a818b 0x38403a80c509aa 0x1203ac02d099e) (w 0xe5c1dc832101f2 0x133c04b84db028e 0x130c03a8101005a 0x55c10c40c581a6))) (q (q (w 0x6ac01c846103ea 0x88400284cd000e 0xb426784c708fa 0xee419085f904a2) (w 0x4f426c8113072e 0x130c03a8101028e 0x1e06284d501a6 0x1c01cc5cd09b5)) (q (w 0x29c10283ee800f 0xca406e864704a6 0xea407386450412 0x25c26d86f30bfa) (w 0xb4263847d09ba 0x2aa03ac4c5000e 0x1d2c26c80db05d6 0x1c25f839f099e))))) (q (q (q (q (w 0x2c2055c02d098a 0x19640a140b1814e 0x2c41b483a90c8a 0x11f417584d1087a) (w 0xe7c01684cf098e 0x2c626c80db058a 0x132408d86e909a1 0xe7c26782eb0162)) (q (w 0x2ac016800705ee 0x136406d84bf0072 0x134421e80568163 0x4a40c282eb0992) (w 0x133c26c80db0162 0x131400384bf05ee 0x4ac1014057805a 0x14c15383ba8163))) (q (q (w 0x46c14a80e3072a 0x2c41b481250122 0x28409582f7073e 0x22402140538a72) (w 0x131400384bf00a6 0x15c03a83c108fa 0x532021c0390156 0x1342029c043086a)) (q (w 0xe6c0a280590a0a 0x11f41d683bb048e 0xaf4176839f005a 0x14c02184d5000e) (w 0xfa401884be80a7 0xb426383270656 0x14c02184d50e92 0xfa202bc4c30072)))) (q (q (q (w 0x15c16683bd03d6 0xbb401684c700a6 0xe43a48007057a 0x14e02184d50986) (w 0xb340cd81b90099 0xbb401684c70232 0x13543a48007057a 0x8402c404d8086)) (q (w 0xb402683b501aa 0x1c540ab800705da 0x131c02184d50ede 0xc9c02a402188fa) (w 0x19142fc83bd028e 0xf9c216846d0042 0x14c38a876f07c2 0x131c26180390e92))) (q (q (w 0xaf4176839f098a 0x34c02184d5000e 0x99c0f840078146 0x12f411f813a8043) (w 0x9942cf4027804e 0x9441308317004e 0x2940108031079a 0x16f41c7839d0302)) (q (w 0x61c1b687130366 0x185c2e3855d0936 0x9a016c0d30a62 0x99c2cf83cd062e) (w 0x126c0c3825104ca 0x9e06985310aba 0xe5402382f70121 0x9c3a083bb01c2)))))) (q (q (q (q (q (w 0xb4091862902fe 0x1c4c0d985bd004a 0x24c2e380d30a62 0x14c42ae849b009e) (w 0xc2a013c06301a6 0x63c103402d83f2 0x10e17f86c48073 0xda2026c099000d)) (q (w 0x9c02640538122 0x15613b8006804f 0x1a013c02709f5 0xd94013405780f6) (w 0x1d60e5802680c7 0x2e0d282210015 0x151a03dc1030d55 0xefa049c5190cbe))) (q (q (w 0x1d640134085810a 0x2c60d380c28157 0x1a022c0450069 0x132061c0990726) (w 0x32e29d80c58272 0x1a3a06ac10501f1 0x1bcc0eb80670022 0x78a033c25b0452)) (q (w 0x694187860100da 0x9e401340db8442 0x3f4212810a81bb 0xe4c27640e784f2) (w 0x123404c80070d26 0x25c2ce40fd8a9e 0x53415181468203 0x3a420681008217)))) (q (q (q (w 0xda086c54f091a 0x3c38987490ede 0x1a4a007c09d013e 0x165c04c8007021a) (w 0xf4c013403789da 0x1f603e8036813b 0x12342a7804f0099 0xdc0fe8045013f)) (q (w 0x13b40bd80fd004e 0x1f6257807d0a46 0x13b403e812b0055 0x9c01b81fd008a) (w 0x4042b1817b01fa 0xc7400c82d48057 0xf641a883770642 0xac184824d049e))) (q (q (w 0xdc27683030256 0x1ea00cc0fd004e 0x444184831d010e 0x6601580370032) (w 0x11401583090615 0x1ee01b817b0032 0x1ec355824d0045 0x64022802b0346)) (q (w 0x5ec07e8027006e 0x8e04f86928033 0xf3418d80e70ac5 0x1c389818706da) (w 0x1aac0f2833f0132 0x164c30383d504fe 0x5ec011804504f2 0xe7c01b854f091a))))) (q (q (q (q (w 0x3f401380190d26 0xf5412a82c88033 0x8e11e815107a6 0xdc01180190b39) (w 0x6627680fd004e 0x48c01080a506d1 0x18a434e8031077a 0x1c3c1c58261017a)) (q (w 0x1c04b859d0e2a 0x13b406985230132 0x6407e854f091a 0x48c22184e08033) (w 0x8605a80950706 0x51c23f85f707a1 0x5fc1f380210906 0xeac0c481ed0302))) (q (q (w 0x1c5416e8229072e 0x752010c25b0776 0x1adc09580238066 0xae12d822903da) (w 0x8a40f684830045 0x1c541dd83ab05ba 0x8e00c825b0d6e 0x8c193821500cd)) (q (w 0x1c5435b84e10056 0xeec1d5822b05ba 0x120c02d802704b6 0xd6404a40238032) (w 0xc04311820d02fa 0xae12d86b70886 0xac01d803d02f1 0x8c0a382cb003e)))) (q (q (q (w 0x7b401083e7085e 0xb7411485f90756 0x1adc02d83bb0e2a 0x9a00fc01904b6) (w 0x25c297402187aa 0x132015c01f0047 0xae00c802b0e7a 0x108a018c1db00d9)) (q (w 0x9a019c06f00c2 0x1940464037847a 0x9a01dc04d016e 0x25c27c403d84fe) (w 0x3c405485f480cb 0x9441de406781de 0x1be00c853a80db 0x6202dc05b0031))) (q (q (w 0x35c09a403f807e 0x12e121804a80f7 0xc6a03ec3a70855 0xb7c013408d8742) (w 0x2661b18026812b 0x9a04fc367004d 0xf5c01340b58536 0x39e1e082a0804f)) (q (w 0x1a077c283000d 0x26c14340078106 0x25415e807c8107 0xd44013407d86a2) (w 0x1e00380048137 0x12142a3804f057d 0x3f604b80f18a66 0x18a080c3210cc9)))))))) (q (q (q (q (q (q (q (w 0x25c2a385450bfa 0xff2086c32101fa 0x11a087c4850a66 0x99403780f900a2) (w 0x150403183a90776 0x1514086804d021e 0x11e07e80970a8e 0xc4110802d0ce1)) (q (w 0x1b24037402d83f2 0x12141fe8541005a 0x32a018c5450a66 0x25c2a38545005a) (w 0x89c239402d81fa 0x3a40a6872b0776 0xc4016854105fe 0xea40448533090a))) (q (q (w 0x151c023854501ba 0xe42018c0fd012e 0x151c01882bf0642 0xbac1734051812e) (w 0xff42a0406383f2 0x1bc04a805100c6 0xc415f844301ce 0x151404b8547008e)) (q (w 0xc6299848501fa 0x3a401880150949 0x16200ac02d0a82 0x1ba023c485044a) (w 0x3a400a80470c1e 0x1294016854105fe 0x37401340158062 0xb606e809c804f)))) (q (q (q (w 0x82018c0f703c5 0x7cc01840478492 0x62018c0dd008e 0x94432d40198006) (w 0x138a018c0310642 0xc40964015802a 0xbfc27c40318496 0x42c0ca8058808f)) (q (w 0xec074872f0726 0x16ec297804709f2 0x1ac04b84990ab6 0x13e201fc03f044a) (w 0xec29240478606 0x26404e40518a7a 0x1ae13680f280c7 0x7840ed80970105))) (q (q (w 0xb406184f28107 0x78a016c5550926 0xad4189803d00c6 0x14a404a802c8187) (w 0x6c4020402d8aa2 0x1c4c01685a3011a 0x15a4034818706da 0x16ec026804f0b72)) (q (w 0x15542a88529012e 0x68432840418926 0x27c04c80b5007a 0x874121809d0042) (w 0xb409c8597036e 0x1aec2dc803b096a 0x25c2dd804d009e 0x124c2aa85510a52))))) (q (q (q (q (w 0x2d402540218082 0x13cc0108540805b 0x28c2a040218146 0x13401084f30726) (w 0x124c2aa85510a52 0xeac10580328043 0x1c540688643055e 0x2f413085690c6e)) (q (w 0x25c2dd8021009a 0x124c2aa85510a52 0xeac0f483f48083 0x1c3c38a83bb055e) (w 0x6e405e82610722 0x13cc2a0838b0082 0x25c2dd804d0042 0x2bc14c40218aaa))) (q (q (w 0x8605180208083 0x17e2034c0630ce1 0x51c0a68043044e 0x2d606e80c2815f) (w 0x1a2057c0e9015d 0xecc049826d04ea 0x4e428c406981ba 0x8cc0c782d08127)) (q (w 0x1a415e80e905fe 0x14cc242804f0a8a 0x24c037823f0a32 0x1a628c80e90df6) (w 0x5403487090949 0x5b2034c51901d2 0x404218409380e6 0x3a417f809300de)))) (q (q (q (w 0x1a42a380370a32 0xb6024802c80d3 0x8402680d300d1 0x12c04f80008093) (w 0x1942025c21d005a 0x4098809f035e 0x12c10e802d0512 0xaec0c78321008a)) (q (w 0x149411483bd0a3a 0x99405787950a36 0x1e5428e400180de 0x41328243015e) (w 0x24c297400180de 0x40378097005b 0xaea000c021009a 0x2bc02287950a36))) (q (q (w 0xb406e806f04ca 0x1bc0268001006e 0xf2a000c0d30042 0x65c1658017080e) (w 0x8a41dd83bd00e2 0x1e5400184a70456 0x40e282ff04ca 0x134010806f0006)) (q (w 0x9d40fd40018092 0x146c34680808007 0x1d2c29c85f70566 0x1c4c30b83e50116) (w 0xc05a402d8e92 0x27405580cd0132 0xb401a80dd047e 0x124000804d0042)))))) (q (q (q (q (q (w 0x12e133808e8007 0x14ba001c0d30005 0x26a034c12b0dfa 0xc840338377007a) (w 0xdc12c843102d2 0xde17f812b00d2 0x3342b7806b0871 0x25c04c809f00fa)) (q (w 0x3742d4809d01ba 0x401b8035012e 0x34c01080490006 0xd4433680948003) (w 0xd406e8297013a 0x8a001c2ff005a 0x34c00181c50076 0x13400080490042))) (q (q (w 0x108c019864e8003 0x39407587130e92 0x13ac001c04b081a 0x4026847f09ca) (w 0x28c00080650042 0xb607884e28003 0x34c28c873d057d 0xaa019c00100de)) (q (w 0xce019800101a6 0x14cc24280030a31 0xafc2a380d3006f 0x98403b403d8042) (w 0x17e4008818907c2 0x53439587150282 0x49c192832b0baa 0x3a024c2ff01d2)))) (q (q (q (w 0x1dbc09183ef014a 0x1c4c13e81850e1e 0x1a7c13080bd0d3a 0x894024851b0906) (w 0xf401980010042 0x3242d4400f81a6 0x2f4314812301be 0x1cbc02c81950216)) (q (w 0x14bc01280e905fe 0x126411280010042 0xcc01e80d30ab6 0xc026400f801e) (w 0x8423f84e509c2 0x3e069800f09f2 0xafc3a280d30a31 0x1a7a012c00f0002))) (q (q (w 0xce00780250076 0x9401980b90001 0xec2f64001801e 0x6000800f0a8e) (w 0x2007c063053d 0x82000c0a3012e 0x11fc272804d0006 0x472001c4eb00ca)) (q (w 0x960518001007e 0xfbc09080ad0301 0x146a019c0210002 0x120a01ec1890086) (w 0xf4019801b07be 0xc9436086170e26 0x34c01b85fd0096 0x28c000802105fe))))) (q (q (q (q (w 0x602680250006 0xafa001c0a309c5 0xb14000401b8146 0x960d280008043) (w 0x2019c2db0001 0x8419640378206 0xfe010819c807b 0x2021c2d90001)) (q (w 0xe040004049820a 0x16605980008097 0x2032c4010001 0x1fc00040678266) (w 0x1ae043800080d3 0x2010c0210285 0x52c000407186ba 0x1f606d800080ef))) (q (q (w 0x202fc05f0001 0x3ec00040298052 0x20606b800080ff 0x203dc07b0001) (w 0x3d4000408781f2 0x23e08880008117 0x2005c00b0001 0x2c400040938bc6)) (q (w 0x606a8000812b 0x10e021806b00b1 0xe8a035c08706f5 0x12603580370092) (w 0x1ae117808f0065 0x78a04dc0a9029d 0x60008087006e 0x146201bc0c10a31)))) (q (q (q (w 0x52043c04900b6 0x28c024808700b6 0xfc21d801680b7 0x8ac19483bb0022) (w 0x146c0dc83bd0452 0xde40de85808023 0x2ec05683690236 0x14740c2874b0452)) (q (w 0x11431a83030022 0x1384132801f00ea 0x1bc241852f0a32 0x6f411640118092) (w 0x46c1bc84590b02 0x1d2c0c3836908a2 0x4ac0c280bb015a 0x12642ad84f9008e))) (q (q (w 0xac03a80450272 0x1340088073002a 0x124051806f00b6 0x12008c09701a6) (w 0x8ca000c2210002 0x77c02a800b000e 0x2040194007804a 0x5603380048017)) (q (w 0x151a00fc2850a39 0xae051852f0076 0x33a000c00b0001 0x63c000400b8106) (w 0x14f436c80108067 0x28c2a2807d0a6a 0x1bc3a1811c807f 0x28c00d84a5007e))))))) (q (q (q (q (q (q (w 0x1a0c00780848037 0x9a007c0a30a8a 0x25c01640278132 0x6c06980a30a32) (w 0x25c01584ba8037 0xd403e801e8057 0x28c008801b0076 0xbc2828050803f)) (q (w 0x83c05384070012 0xacc15683cd01da 0x7c36780bf0de6 0x6143108713022e) (w 0xec05b851b0906 0x44051801b009a 0x5c1c3836c8013 0x1c4c24f8021030e))) (q (q (w 0x12a417a84b10362 0x1341cf803500fa 0x24251847b094e 0x127a00fc0a30022) (w 0x11ec251801f009e 0xac0268009094e 0x7e18682e28013 0x6401b80c50389)) (q (w 0x28c00d800900de 0x441ca80528013 0x2606980088033 0x6e110809b0125) (w 0x139a015c0890011 0x13bc36b84f700fa 0x102016c011073e 0xe1c08a82a90362)))) (q (q (q (w 0x1c5400b845f0416 0x1d3c31b8187077a 0xafc28c853504c2 0x4417b8533090a) (w 0x105c02640178146 0x5c28e854b0912 0xbe051803500fa 0x29c01e801d0025)) (q (w 0x4541ca83ab0122 0x60430b839101b2 0xbc02680bd0c6e 0xbdc01a807d002e) (w 0x28c008839f005a 0xe1404080768027 0x18a41ba82ae802f 0x13413080bd0722))) (q (q (w 0x146200ec0130006 0x132016c0a301e2 0xecc016812b0c52 0x4e0698013003a) (w 0x904038401d89f2 0x25c00e402f8012 0x9404a8014803b 0x1b8400740158116)) (q (w 0x6c432083cd0416 0xc5c03f853d030e 0xa412880ef053e 0x14cc24285190a8e) (w 0xd400e839f0026 0x42a007c0a30022 0x6fc0e1800d020e 0x1bac155400d8056))))) (q (q (q (q (w 0x604091800d0476 0xe7c17b870f030a 0x1412006c0110362 0x440d881bf054a) (w 0x15bc2d4800d0066 0x123c29784990ab6 0x7417b8013044a 0x2c297400d8022)) (q (w 0x34297805f0026 0xd403e80130096 0x16a2005c0a3001e 0x15bc06f80a70e3a) (w 0x2f400984990ab6 0x60409180970022 0x3405e800b030a 0xe7c009807d0096))) (q (q (w 0x440078035003a 0xe429e400b8146 0x14d405180110002 0x74016808b002a) (w 0x741c580a30016 0x6069804d0016 0x9c1d482910041 0x8cc02c85050512)) (q (w 0x4110839f047e 0x2e00480110362 0x19c4006c0dd00c5 0x2c12882750c8a) (w 0xd403e85350a7a 0x88400182f70a66 0x4405180010a8e 0x5cc0478042801f)))) (q (q (q (w 0x3c1b8804f000e 0x146424285330a8e 0x4400082210006 0x1ec00240078146) (w 0x3e017806902e6 0x7a003c097000d 0x1f429a853d0362 0xe7c2a3804f006a)) (q (w 0xbdc28c84850a66 0x1c02b805d0006 0x6c00480a30022 0x10ca001c0070bba) (w 0x1c4c030808d070e 0x15403686430bf2 0xd4000800b04a2 0x13bc05180110362))) (q (q (w 0x11fc272831509ce 0xd403e84e109f2 0x3a003c0a30022 0x440008221047e) (w 0xc84035400b8012 0xdc427c800b00da 0xa72003c097000e 0x424066837d06fe)) (q (w 0x411f80ff00f6 0x1402c800901ee 0x88411f80690466 0x28c0048001006a) (w 0x17d40ee800c800b 0x9d401a82210046 0x192007c0a30002 0xc4128874101c2)))))) (q (q (q (w 0x28c0078001006a 0xe4c00686ac8027 0x3c00984990ab6 0xd4002805504ea) (w 0x1c00082210006 0xdc400540058146 0x641dd400b800a 0x9442fb852f03ba)) (q (w 0xbdc0c280a1025e 0xe7c000805502fe 0x3600880030256 0x1542fb8079009d) (w 0xc1cf82f70002 0x6ec22c400f8022 0xd54092829501c6 0x156c0c38451073a))) (q (q (w 0x5fc050800d001e 0x2c02a812f030a 0x4002812b0bee 0x1c17b8003073e) (w 0x2400b80970022 0x31c008400181a6 0x54c00082228007 0x6)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h58 h60 h64 h84 h89 h91 h92 h93 h94 h95 h105 h107 h123 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u101 (R u71 Z1988 71) 101),Z3328,(R u1 Z15 1)⟩,⟨Z482,Z2372,(R Z3901 u22 22),Z482⟩,⟨(R u91 (R u83 Z958 83) 91),(R u60 Z2664 60),(R Z4003 u22 22),(R u91 (R u83 Z958 83) 91)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2903,Z4121,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z155,(R u121 (R u105 Z2096 105) 121),Z3472,Z155⟩,⟨(R u7 Z713 7),Z2435,(R Z3941 u22 22),(R u7 Z713 7)⟩,⟨Z1182,Z2753,Z4024,Z1182⟩,⟨Z1749,(R u60 (R u57 Z3002 57) 60),(R Z4140 u107 107),Z1749⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2264,Z3661,(R u7 (R Z317 u5 5) 7)⟩,⟨Z776,(R u57 Z2503 57),(R Z3961 u22 22),Z776⟩,⟨(R u57 Z1245 57),Z2792,Z4073,(R u57 Z1245 57)⟩,⟨(R (R Z1842 u44 44) u164 164),Z3211,Z4160,(R (R Z1842 u44 44) u164 164)⟩⟩,⟨⟨Z446,Z2345,Z3756,Z446⟩,⟨Z864,(R (R Z2616 u19 19) u179 179),(R Z3981 u84 84),Z864⟩,⟨(R u94 (R u93 Z1533 93) 94),Z2833,Z4104,(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u101 Z1901 101),Z3298,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2011,Z3359,(R u1 Z37 1)⟩,⟨Z546,Z2382,Z3915,Z546⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2674,(R Z4008 u22 22),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2909,Z4125,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z160,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3547,Z160⟩,⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3948,(R u75 (R u71 Z742 71) 75)⟩,⟨Z1199,Z2767,Z4028,Z1199⟩,⟨Z1755,(R u57 Z3106 57),(R Z4145 u107 107),Z1755⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z2304 101),Z3668,(R u71 Z330 71)⟩,⟨Z780,Z2548,Z3968,Z780⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2796,Z4078,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1865,(R (R Z3233 u64 64) u191 191),Z4167,Z1865⟩⟩,⟨⟨Z454,Z2351,Z3813,Z454⟩,⟨Z879,Z2647,(R Z3988 u84 84),Z879⟩,⟨(R u94 Z1540 94),Z2843,Z4108,(R u94 Z1540 94)⟩,⟨(R u37 Z1908 37),Z3305,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2033,Z3385,(R u1 Z44 1)⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),Z2394,Z3925,(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140)⟩,⟨Z1056,(R (R Z2695 u84 84) u124 124),(R Z4012 u22 22),Z1056⟩,⟨Z1724,(R u57 Z2920 57),Z4131,Z1724⟩⟩,⟨⟨Z182,(R u105 Z2152 105),Z3609,Z182⟩,⟨Z764,Z2482,(R Z3952 u107 107),Z764⟩,⟨(R Z1205 u22 22),Z2780,Z4033,(R Z1205 u22 22)⟩,⟨Z1773,(R u57 Z3117 57),Z4149,Z1773⟩⟩,⟨⟨(R u7 Z340 7),Z2329,Z3691,(R u7 Z340 7)⟩,⟨Z797,(R (R Z2565 u58 58) u178 178),(R Z3972 u107 107),Z797⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2806,(R Z4087 u107 107),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z1870,(R (R Z3258 u123 123) u125 125),Z1870,Z1870⟩⟩,⟨⟨Z458,Z2361,Z3824,Z458⟩,⟨Z897,Z2653,(R Z3992 u84 84),Z897⟩,⟨(R u94 Z1544 94),Z2859,Z4113,(R u94 Z1544 94)⟩,⟨(R u37 Z1915 37),(R Z3316 u124 124),(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2051,Z3412,(R u65 Z71 65)⟩,⟨(R (R Z647 u69 69) u73 73),Z2408,Z3935,(R (R Z647 u69 69) u73 73)⟩,⟨(R u7 Z1139 7),(R u37 Z2703 37),Z4019,(R u7 Z1139 7)⟩,⟨Z1732,(R u57 Z2927 57),Z4135,Z1732⟩⟩,⟨⟨Z292,(R (R (R (R Z2194 u11 11) u41 41) u44 44) u171 171),Z3633,Z292⟩,⟨Z771,Z2486,Z3956,Z771⟩,⟨Z1224,Z2786,Z4069,Z1224⟩,⟨Z1818,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4154,Z1818⟩⟩,⟨⟨(R u7 Z344 7),Z2339,Z3746,(R u7 Z344 7)⟩,⟨Z804,(R (R Z2591 u113 113) u122 122),Z3976,Z804⟩,⟨(R u94 (R u93 Z1529 93) 94),Z2817,Z4095,(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u101 Z1891 101),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z478,Z2368,Z3868,Z478⟩,⟨Z909,(R u60 Z2658 60),(R Z3997 u84 84),Z909⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R Z2884 u64 64) u184 184),(R Z4117 u107 107),(R (R Z1579 u27 27) u29 29)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3321,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u71 Z1997 71) 101),Z3351,(R (R u1 Z18 1) u5 5)⟩,⟨Z484,Z2374,Z3903,Z484⟩,⟨(R u91 (R u83 Z961 83) 91),(R u60 Z2665 60),(R Z4005 u22 22),(R u91 (R u83 Z961 83) 91)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z2906,Z4122,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z156,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z3488,Z156⟩,⟨(R u7 Z714 7),Z2437,Z3942,(R u7 Z714 7)⟩,⟨Z1187,Z2755,Z4025,Z1187⟩,⟨Z1750,(R u57 Z3010 57),(R Z4141 u107 107),Z1750⟩⟩,⟨⟨(R u71 Z320 71),Z2267,Z3663,(R u71 Z320 71)⟩,⟨Z777,Z2511,Z3962,Z777⟩,⟨Z1288,Z2793,Z4074,Z1288⟩,⟨(R (R Z1843 u44 44) u164 164),Z3226,Z4161,(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨Z450,Z2346,Z3757,Z450⟩,⟨Z866,(R (R Z2618 u19 19) u179 179),(R Z3984 u84 84),Z866⟩,⟨(R u94 (R u93 Z1534 93) 94),Z2834,Z4105,(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3299,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2022,Z3380,(R u1 Z38 1)⟩,⟨Z557,Z2383,Z3918,Z557⟩,⟨(R (R (R Z994 u19 19) u28 28) u148 148),Z2676,(R (R Z4009 u22 22) u107 107),(R (R (R Z994 u19 19) u28 28) u148 148)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2910,Z4128,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z161,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3548,Z161⟩,⟨Z758,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3949,Z758⟩,⟨Z1200,Z2770,Z4029,Z1200⟩,⟨Z1756,(R u57 Z3110 57),(R Z4146 u107 107),Z1756⟩⟩,⟨⟨(R u71 Z332 71),(R u105 (R u101 Z2307 101) 105),Z3670,(R u71 Z332 71)⟩,⟨Z790,Z2560,Z3969,Z790⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2797,Z4079,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1866,(R (R Z3234 u64 64) u191 191),Z1866,Z1866⟩⟩,⟨⟨Z455,Z2353,Z3816,Z455⟩,⟨Z884,Z2648,(R Z3989 u84 84),Z884⟩,⟨(R u94 Z1541 94),Z2847,Z4109,(R u94 Z1541 94)⟩,⟨(R u37 Z1910 37),Z3310,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2034,Z3386,(R u1 Z45 1)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2401,Z3927,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u93 Z1058 93),(R (R Z2697 u84 84) u124 124),(R Z4013 u22 22),(R u93 Z1058 93)⟩,⟨Z1726,(R u57 Z2922 57),(R Z4132 u107 107),Z1726⟩⟩,⟨⟨Z185,(R Z2169 u122 122),Z3610,Z185⟩,⟨Z765,Z2483,Z3953,Z765⟩,⟨(R Z1206 u22 22),Z2781,Z4065,(R Z1206 u22 22)⟩,⟨Z1791,Z3158,Z4151,Z1791⟩⟩,⟨⟨(R u7 Z341 7),Z2332,Z3696,(R u7 Z341 7)⟩,⟨Z801,(R (R Z2567 u58 58) u178 178),Z3973,Z801⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z2811,Z4089,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩,⟨(R u37 Z1885 37),(R (R (R Z3259 u95 95) u123 123) u125 125),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨Z459,Z2365,Z3825,Z459⟩,⟨Z899,Z2654,(R Z3993 u84 84),Z899⟩,⟨(R u94 Z1546 94),Z2863,Z4114,(R u94 Z1546 94)⟩,⟨(R u101 Z1939 101),Z3317,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2052,Z3415,(R u7 (R u1 Z89 1) 7)⟩,⟨Z652,Z2411,Z3937,Z652⟩,⟨(R u7 Z1149 7),(R u37 Z2706 37),Z4020,(R u7 Z1149 7)⟩,⟨Z1734,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u185 185),Z4136,Z1734⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z2195 u11 11) u44 44) u171 171),Z3635,(R u7 Z311 7)⟩,⟨Z772,Z2487,Z3958,Z772⟩,⟨(R Z1229 u84 84),Z2788,Z4070,(R Z1229 u84 84)⟩,⟨Z1825,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4156,Z1825⟩⟩,⟨⟨(R u71 Z366 71),Z2341,Z3749,(R u71 Z366 71)⟩,⟨(R u83 (R u65 Z840 65) 83),(R (R Z2592 u113 113) u122 122),Z3978,(R u83 (R u65 Z840 65) 83)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z2824,Z4099,(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u101 Z1892 101),Z3292,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z479,Z2369,Z3895,Z479⟩,⟨Z910,Z2660,(R Z3998 u84 84),Z910⟩,⟨Z1606,(R (R Z2885 u64 64) u184 184),Z4118,Z1606⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3322,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u101 (R u71 Z1999 71) 101),Z3352,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨(R u91 (R u75 Z525 75) 91),Z2375,Z3909,(R u91 (R u75 Z525 75) 91)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2666,(R Z4006 u22 22),(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2907,Z4123,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z158,Z2117,Z3495,Z158⟩,⟨(R u7 Z719 7),Z2444,Z3945,(R u7 Z719 7)⟩,⟨Z1189,Z2758,(R Z4026 u107 107),Z1189⟩,⟨Z1752,(R u57 Z3011 57),(R Z4142 u107 107),Z1752⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2274 u107 107) u124 124),Z3665,(R u71 Z321 71)⟩,⟨Z778,Z2541,Z3965,Z778⟩,⟨Z1296,Z2794,Z4075,Z1296⟩,⟨(R (R Z1844 u44 44) u164 164),Z3231,Z4163,(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨Z452,Z2348,Z3773,Z452⟩,⟨Z873,(R (R Z2619 u19 19) u179 179),(R Z3985 u84 84),Z873⟩,⟨(R u94 (R u93 Z1535 93) 94),Z2837,(R Z4106 u107 107),(R u94 (R u93 Z1535 93) 94)⟩,⟨Z1905,Z3300,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2028,Z3382,(R u1 Z39 1)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z2388,Z3921,(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z995 u19 19) u28 28) u148 148),Z2679,(R Z4010 u22 22),(R (R (R Z995 u19 19) u28 28) u148 148)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2911,Z4129,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z163,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3551,Z163⟩,⟨Z761,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3950,Z761⟩,⟨Z1201,(R Z2776 u22 22),Z4030,Z1201⟩,⟨Z1758,(R u57 Z3111 57),Z4147,Z1758⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u105 (R u101 Z2313 101) 105),Z3689,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z791,(R (R Z2562 u58 58) u178 178),Z3970,Z791⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2798,Z4082,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1868,(R (R Z3235 u64 64) u191 191),Z1868,Z1868⟩⟩,⟨⟨Z456,Z2356,Z3820,Z456⟩,⟨(R Z887 u22 22),(R u60 Z2649 60),(R Z3990 u84 84),(R Z887 u22 22)⟩,⟨(R u94 Z1542 94),Z2850,Z4110,(R u94 Z1542 94)⟩,⟨(R u37 Z1911 37),(R Z3312 u124 124),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2035,Z3388,(R u65 Z64 65)⟩,⟨(R u75 Z576 75),Z2404,Z3929,(R u75 Z576 75)⟩,⟨(R u94 Z1113 94),(R (R Z2698 u84 84) u124 124),(R Z4015 u22 22),(R u94 Z1113 94)⟩,⟨Z1728,(R u57 Z2923 57),Z4133,Z1728⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R (R (R Z2191 u41 41) u44 44) u171 171),Z3613,(R (R Z188 u67 67) u84 84)⟩,⟨Z768,Z2484,Z3954,Z768⟩,⟨Z1212,Z2783,Z4067,Z1212⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z3166,Z4152,(R (R (R Z1813 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R u7 Z342 7),Z2333,Z3742,(R u7 Z342 7)⟩,⟨Z802,(R (R Z2588 u113 113) u122 122),Z3974,Z802⟩,⟨(R u94 (R u93 Z1527 93) 94),Z2813,Z4091,(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R (R Z3260 u95 95) u123 123) u125 125),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z460,Z2366,Z3854,Z460⟩,⟨Z907,(R u60 Z2655 60),(R Z3994 u84 84),Z907⟩,⟨Z1562,Z2875,Z4115,Z1562⟩,⟨Z1957,Z3318,Z1957,Z1957⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2054,Z3420,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z675 u30 30) u142 142),Z2418,Z3939,(R (R Z675 u30 30) u142 142)⟩,⟨(R u83 (R u71 Z1167 71) 83),(R u101 Z2742 101),Z4022,(R u83 (R u71 Z1167 71) 83)⟩,⟨Z1735,(R u60 (R u57 Z3000 57) 60),Z4138,Z1735⟩⟩,⟨⟨(R u7 Z312 7),Z2260,Z3644,(R u7 Z312 7)⟩,⟨Z774,(R u57 Z2490 57),Z3959,Z774⟩,⟨(R Z1231 u84 84),Z2790,(R Z4071 u107 107),(R Z1231 u84 84)⟩,⟨Z1831,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4157,Z1831⟩⟩,⟨⟨Z440,Z2342,Z3752,Z440⟩,⟨(R u65 Z843 65),Z2594,Z3979,(R u65 Z843 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z2829,Z4101,(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u101 Z1895 101),Z3293,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z480,Z2370,Z3897,Z480⟩,⟨(R Z913 u84 84),(R u60 Z2661 60),(R Z3999 u22 22),(R Z913 u84 84)⟩,⟨Z1614,Z2890,Z4119,Z1614⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3324,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u101 (R u71 Z2000 71) 101),Z3353,Z35⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z2379,Z3911,(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107)⟩,⟨Z982,(R u60 Z2667 60),(R Z4007 u22 22),Z982⟩,⟨(R (R Z1657 u92 92) u95 95),Z2908,Z4124,(R (R Z1657 u92 92) u95 95)⟩⟩,⟨⟨Z159,Z2135,Z3545,Z159⟩,⟨(R u7 Z725 7),Z2450,Z3946,(R u7 Z725 7)⟩,⟨Z1191,Z2764,Z4027,Z1191⟩,⟨Z1754,(R u57 Z3013 57),(R Z4143 u107 107),Z1754⟩⟩,⟨⟨(R u71 Z322 71),(R u37 Z2278 37),Z3666,(R u71 Z322 71)⟩,⟨Z779,Z2547,Z3966,Z779⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2795,Z4077,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1845,(R (R Z3232 u64 64) u191 191),Z4164,Z1845⟩⟩,⟨⟨Z453,Z2349,Z3811,Z453⟩,⟨Z878,(R (R Z2641 u113 113) u123 123),(R Z3987 u84 84),Z878⟩,⟨(R u94 (R u93 Z1536 93) 94),Z2841,Z4107,(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u37 Z1907 37),Z3304,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2029,Z3384,(R u1 Z40 1)⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),Z2389,(R Z3923 u107 107),(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R (R Z996 u28 28) u148 148),Z2685,(R Z4011 u22 22),(R (R Z996 u28 28) u148 148)⟩,⟨Z1712,(R u57 Z2919 57),Z4130,Z1712⟩⟩,⟨⟨Z164,(R u105 Z2148 105),Z3608,Z164⟩,⟨Z762,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3951,Z762⟩,⟨Z1202,(R Z2777 u22 22),Z4032,Z1202⟩,⟨Z1765,(R u57 Z3116 57),Z4148,Z1765⟩⟩,⟨⟨(R u7 Z339 7),(R u105 (R u101 Z2320 101) 105),Z3690,(R u7 Z339 7)⟩,⟨Z794,(R (R Z2563 u58 58) u178 178),Z3971,Z794⟩,⟨(R u94 Z1331 94),Z2799,Z4085,(R u94 Z1331 94)⟩,⟨Z1869,(R (R Z3236 u64 64) u191 191),Z1869,Z1869⟩⟩,⟨⟨Z457,Z2358,Z3823,Z457⟩,⟨Z895,Z2650,(R (R Z3991 u84 84) u107 107),Z895⟩,⟨(R u94 Z1543 94),Z2855,Z4112,(R u94 Z1543 94)⟩,⟨(R u37 Z1913 37),(R Z3313 u124 124),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2048,Z3390,(R u65 Z69 65)⟩,⟨(R Z598 u92 92),Z2406,Z3931,(R Z598 u92 92)⟩,⟨(R u7 Z1137 7),Z2700,(R Z4016 u22 22),(R u7 Z1137 7)⟩,⟨Z1729,(R u57 Z2925 57),Z4134,Z1729⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R (R (R Z2193 u11 11) u41 41) u44 44) u171 171),Z3632,(R (R Z270 u5 5) u22 22)⟩,⟨Z770,Z2485,Z3955,Z770⟩,⟨Z1223,Z2784,Z4068,Z1223⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4153,(R (R (R Z1817 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R u7 Z343 7),Z2335,Z3745,(R u7 Z343 7)⟩,⟨Z803,(R (R Z2589 u113 113) u122 122),Z3975,Z803⟩,⟨(R u94 (R u93 Z1528 93) 94),Z2815,Z4093,(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u101 Z1889 101),(R (R Z3262 u95 95) u123 123),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z462,Z2367,Z3866,Z462⟩,⟨Z908,(R u60 Z2656 60),(R Z3995 u84 84),Z908⟩,⟨Z1563,(R (R Z2881 u64 64) u184 184),(R Z4116 u107 107),Z1563⟩,⟨Z1958,Z3319,Z1958,Z1958⟩⟩⟩,⟨⟨⟨Z141,Z2055,Z3469,Z141⟩,⟨(R (R Z676 u30 30) u142 142),(R Z2430 u107 107),(R Z3940 u84 84),(R (R Z676 u30 30) u142 142)⟩,⟨(R u83 (R u71 Z1174 71) 83),(R (R Z2748 u113 113) u125 125),Z4023,(R u83 (R u71 Z1174 71) 83)⟩,⟨Z1737,(R u60 (R u57 Z3001 57) 60),Z4139,Z1737⟩⟩,⟨⟨(R u7 Z314 7),Z2262,Z3651,(R u7 Z314 7)⟩,⟨Z775,(R u57 Z2499 57),(R Z3960 u84 84),Z775⟩,⟨(R u57 Z1244 57),Z2791,Z4072,(R u57 Z1244 57)⟩,⟨(R (R Z1839 u44 44) u164 164),(R (R Z3205 u122 122) u125 125),Z4158,(R (R Z1839 u44 44) u164 164)⟩⟩,⟨⟨Z443,Z2343,Z3753,Z443⟩,⟨(R u83 (R u65 Z849 65) 83),(R Z2615 u179 179),(R (R Z3980 u22 22) u84 84),(R u83 (R u65 Z849 65) 83)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z2830,Z4103,(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u101 Z1896 101),Z3294,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z481,Z2371,(R Z3899 u84 84),Z481⟩,⟨(R u91 (R u83 Z954 83) 91),(R u60 Z2662 60),(R Z4002 u22 22),(R u91 (R u83 Z954 83) 91)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2891,Z4120,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3325,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
