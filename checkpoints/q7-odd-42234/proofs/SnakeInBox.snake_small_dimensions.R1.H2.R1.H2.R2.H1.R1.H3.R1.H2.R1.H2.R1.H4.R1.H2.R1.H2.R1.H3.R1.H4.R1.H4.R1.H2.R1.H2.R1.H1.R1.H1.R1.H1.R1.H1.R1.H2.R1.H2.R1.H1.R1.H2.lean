import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3260687) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 141302345441441)) (node (node (lf 29139004465171) (lf 3277119) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766697) (lf 126458065109076) (lf 106114751766697) (lf 106114751766697)) (lf 120410282221763) (lf 136905372803301)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 990910679573102740) (lf 140203907735783)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (lf 4362592303) (lf 68725987057693) (lf 8389500989))) (node (node (node (lf 565253) (lf 3473689) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 119858847760436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834057990211) (lf 8634112179769926238370)) (node (node (lf 117108525703317) (lf 3211591) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638464533) (lf 125358956118106) (lf 31339638464533) (lf 31339638464533)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 1286173) (lf 3375473) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 119311441764553) (lf 141303419363565)) (node (node (lf 55528357404707) (lf 17046741118) (lf 55528357404707) (lf 55528357404707)) (lf 11806208975238779568176) (lf 995415378645057692) (lf 140754602934462))) (node (node (node (lf 109961364447364) (lf 3309861) (lf 109961364447364) (lf 109961364447364)) (node (lf 7315267629) (lf 126456320278586) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 8707908163813707907236)) (node (node (lf 14429642899) (lf 3375445) (lf 14429642899) (lf 14429642899)) (node (lf 846777897163571364) (lf 131956697071716) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750412361) (lf 68727060930637)) (node (node (lf 14832345237) (lf 3219847) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 123709622395033) (lf 141303419117745)) (node (node (lf 125906229469349) (lf 12885426193) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545776) (lf 140202833862875) (lf 1157564758855778496))) (node (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 12885917760) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 131407143297191)) (node (node (lf 101715094462601) (lf 3162463) (lf 101715094462601) (lf 101715094462601)) (node (lf 8120639541) (lf 139654620758136) (lf 8120639541) (lf 8120639541)) (lf 1744981) (lf 1080994218401956012)) (node (node (lf 53328528777241) (lf 10201636888) (lf 53328528777241) (lf 53328528777241)) (lf 95509714830349899919622172) (lf 122060556427418) (lf 141303956185273)) (node (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692867) (lf 1585320401457348640) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391763) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168335497) (lf 125355600674856) (lf 101716168335497) (lf 101716168335497)) (lf 125908377215173) (lf 9445746397716005126304)) (node (node (lf 46731190542357) (lf 3408193) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995944616) (lf 14228095060) (lf 105564995944616) (lf 105564995944616)) (lf 119860459299010) (lf 136904835899561)) (node (node (lf 1270064574820999186) (lf 3457383) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 101716973658265) (lf 188022797295638) (lf 139654084813030)) (node (node (lf 12013838499) (lf 15301910628) (lf 12013838499) (lf 12013838499)) (lf 8523341883) (lf 105181121531399715726917660) (lf 2089087))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 1342104577880981547) (lf 15704948788) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 98530627489893313900199942) (lf 195720318328868)) (node (node (lf 7822122132367603810436) (lf 3375433) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387139475112755220) (lf 136354072559706) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14832738501) (lf 131407411962027)) (node (node (lf 6241394717) (lf 3482023) (lf 6241394717) (lf 6241394717)) (lf 105016045559979) (lf 136904298930391) (lf 132507192074417)) (node (node (lf 55528894308389) (lf 12885426183) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421881) (lf 53332690034767) (lf 141304358969585))) (node (node (node (lf 9887797121271134814212) (lf 3227943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 12483264570) (lf 11879686315) (lf 11879686315)) (lf 1477220814650114056) (lf 1892455)) (node (node (lf 18143619768329) (lf 3490133) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163456660) (lf 131956831289446) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192781) (lf 13429734148748914294828)) (node (node (lf 1319063) (lf 3473789) (lf 1319063) (lf 1319063)) (lf 35738222026797) (lf 8265118743802991411352) (lf 9445818464107209818288)) (node (node (lf 8412526037914533249156) (lf 14630469649) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9445602263833815416992) (lf 17114603743) (lf 3187075))) (node (node (node (lf 1812127763) (lf 3506485) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (lf 128106595131529) (lf 1071984270166769830)) (node (node (lf 101715094446217) (lf 3375457) (lf 101715094446217) (lf 101715094446217)) (lf 3825541145) (lf 186922681532436) (lf 69826572574823)) (node (node (lf 10625756950164750401552) (lf 12080685108) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 103916399665325) (lf 1810525) (lf 140754200363192)) (node (node (lf 15436406946) (lf 123155503644696) (lf 15436406946) (lf 15436406946)) (lf 55531042021443) (lf 123710025212065) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 136350717116456) (lf 128105521160357) (lf 128105521160357)) (lf 8412670170696942895236) (lf 15772459235)) (node (node (lf 83418980732527781374738436) (lf 3522881) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 125358687682646) (lf 12550840499) (lf 12550840499)) (lf 6241787981) (lf 132506789159081)) (node (node (lf 14698127515) (lf 3195245) (lf 14698127515) (lf 14698127515)) (lf 136902151184553) (lf 122609976533143) (lf 62129856946225)) (node (node (lf 15235080355) (lf 1917061) (lf 15235080355) (lf 15235080355)) (lf 140200686117051) (lf 121510733455565) (lf 69826438225983))) (node (node (node (lf 581639) (lf 3244321) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 127007083520195) (lf 128108474425541)) (node (node (lf 1677910035) (lf 3490121) (lf 1677910035) (lf 1677910035)) (node (lf 101716973740197) (lf 126458870415456) (lf 101716973740197) (lf 101716973740197)) (lf 5436465223) (lf 1071986469458690218)) (node (node (lf 10805813403) (lf 3375481) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 136903762043033) (lf 132507057856721)) (node (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744817) (lf 69825498701903) (lf 141304358904001))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 117660629778496) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 196819494158374)) (node (node (lf 10330428896601853558792) (lf 3424599) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 170428463513622) (lf 16108044400) (lf 170428463513622) (lf 170428463513622)) (lf 101553901350691461298487312) (lf 132507057873101)) (node (node (lf 1564827) (lf 3383707) (lf 1564827) (lf 1564827)) (lf 35738221977645) (lf 1794139) (lf 1851570)) (node (node (lf 2751782947) (lf 1916945) (lf 2751782947) (lf 2751782947)) (lf 13356277955) (lf 17114587351) (lf 3252619))) (node (node (node (lf 12013707411) (lf 3424567) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 15705112648) (lf 62126769446959) (lf 62126769446959)) (lf 7969930299079227113608) (lf 128108608659657)) (node (node (lf 119307817394313) (lf 3490145) (lf 119307817394313) (lf 119307817394313)) (lf 35737953542169) (lf 121510599237781) (lf 69826572574767)) (node (node (lf 15100813465) (lf 12885991488) (lf 15100813465) (lf 15100813465)) (lf 864795044787683500) (lf 53332555816989) (lf 1153058409375531192)) (node (node (lf 89462576903014139050622984) (lf 131951596797976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042086981) (lf 141302345490641) (lf 3195149)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 105565196386356) (lf 128105521160329) (lf 128105521160329)) (lf 47833655337027) (lf 15504007363)) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (lf 7315628109) (lf 8855486620552901755048)) (node (node (lf 12550627475) (lf 3211631) (lf 12550627475) (lf 12550627475)) (lf 1116998273120764072) (lf 118761685827734) (lf 1657386792662171696)) (node (node (lf 1351717) (lf 16644087928) (lf 1351717) (lf 1351717)) (lf 35738356260913) (lf 1008927827197329612) (lf 141304358756543))) (node (node (node (lf 79791760533807327459983364) (lf 3457315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 126457260597442) (lf 128108474179749)) (node (node (lf 10256777027746147745798) (lf 3440975) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 99517816152213) (lf 15033401440) (lf 99517816152213) (lf 99517816152213)) (lf 7449731143) (lf 1941613)) (node (node (lf 10805813397) (lf 3473785) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 136903762026697) (lf 132507057660081)) (node (node (lf 125905692565667) (lf 17046683655) (lf 125905692565667) (lf 125905692565667)) (lf 141300197695665) (lf 12913153249393756520526) (lf 141303956119745))) (node (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 126456722931776) (lf 15906218149) (lf 15906218149)) (lf 128107668906183) (lf 128108608643271)) (node (node (lf 101715094462613) (lf 3391835) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (lf 132506252353737) (lf 132507057823949)) (node (node (lf 1827007) (lf 1089543) (lf 1827007) (lf 1827007)) (lf 68723839311901) (lf 122610379350171) (lf 25233924152)) (node (node (lf 6912548903) (lf 92369177608216) (lf 6912548903) (lf 6912548903)) (lf 15235342531) (lf 53332690051105) (lf 3416479))) (node (node (node (lf 801725406134829203) (lf 3391803) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 62126769446953) (lf 117661971955796) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443753096) (lf 132506789404841)) (node (node (lf 7969822190145161576596) (lf 3391845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 990910679573102740) (lf 13503584177088541343790)) (node (node (lf 123708011454621) (lf 14228168788) (lf 123708011454621) (lf 123708011454621)) (lf 864795044384964764) (lf 53332555767885) (lf 1040475)) (node (node (lf 10920724719606218129416) (lf 98967321215016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 112713432342723) (lf 123709890961569) (lf 3326221))))) (node (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 101716705222823) (lf 117659019165736) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 9445746397716005191888)) (node (node (lf 46731190509587) (lf 3309887) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833321) (lf 15705210964) (lf 132503030833321) (lf 132503030833321)) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 32437539397651) (lf 3359079) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703145) (lf 1761367) (lf 140203773485287)) (node (node (lf 1306066984232058915) (lf 15033171973) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 8523358271) (lf 68725718556749) (lf 8389369917))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 123157382692916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151012419) (lf 1876069)) (node (node (lf 117110136316053) (lf 3227975) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 126458467762266) (lf 33538661720085) (lf 33538661720085)) (lf 14027432133) (lf 131407546245291)) (node (node (lf 2214830107) (lf 3408241) (lf 2214830107) (lf 2214830107)) (lf 4228358203) (lf 136903762043093) (lf 132507192107217)) (node (node (lf 55528894275619) (lf 10200743943) (lf 55528894275619) (lf 55528894275619)) (lf 11806208975238779568160) (lf 1008927826794610844) (lf 1153061708313116862))) (node (node (node (lf 109962438189188) (lf 3326245) (lf 109962438189188) (lf 109962438189188)) (node (lf 4094009381) (lf 15704997946) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 1044961022799544484)) (node (node (lf 117657945956498) (lf 3391829) (lf 117657945956498) (lf 117657945956498)) (node (lf 846777897163571348) (lf 15301836900) (lf 846777897163571348) (lf 846777897163571348)) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 14832607389) (lf 3391869) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 136904298930329) (lf 9445818464107210014928)) (node (node (lf 125906229502117) (lf 13422362641) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545760) (lf 15101321435) (lf 1157564758318907584))) (node (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 139650862661696) (lf 7449485359) (lf 7449485359)) (lf 114912455598217) (lf 1071984270166999238)) (node (node (lf 119307280507017) (lf 3211615) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543145) (lf 17046683772) (lf 4362543145) (lf 4362543145)) (lf 51132995510293) (lf 1067481769849749676)) (node (node (lf 53330676293661) (lf 11274616837) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 999920078253801626) (lf 141303956054201)) (node (node (lf 127004935774371) (lf 116558433779736) (lf 127004935774371) (lf 127004935774371)) (lf 55530236715075) (lf 1585320401457250336) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 46732801155093) (lf 3440961) (lf 46732801155093) (lf 46732801155093)) (node (lf 131953275011240) (lf 139652204838996) (lf 131953275011240) (lf 131953275011240)) (lf 128656552321218) (lf 128108474212521)) (node (node (lf 1270064576834273307) (lf 3506535) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 136901614280873) (lf 188022327394326) (lf 139654017663206)) (node (node (lf 15235063971) (lf 15435874309) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 123709890978005) (lf 8523735135))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 131953475846196) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 195719848296484)) (node (node (lf 7822230220957683957892) (lf 3408201) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387141674136010772) (lf 14630748250) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15906480325) (lf 131407411765419)) (node (node (lf 4093878293) (lf 3506545) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 123709622509721) (lf 141303419363537)) (node (node (lf 55528894341157) (lf 13422362631) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421873) (lf 69825498701915) (lf 141304358969569))) (node (node (node (lf 1286277) (lf 3375401) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 139650460008506) (lf 11611234469) (lf 11611234469)) (lf 1477224663142154248) (lf 61029808136231)) (node (node (lf 18143619751945) (lf 3539285) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825524759) (lf 136354877866086) (lf 3825524759) (lf 3825524759)) (lf 62128917192777) (lf 13429788193594314162220)) (node (node (lf 1564833) (lf 3506557) (lf 1564833) (lf 1564833)) (lf 68723839311931) (lf 9150593986187843240088) (lf 9445818464106941382832)) (node (node (lf 8412526040113556504708) (lf 15033171985) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 140202699612375) (lf 3195139))) (node (node (node (lf 1234000593027235859) (lf 3522869) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 128107668971721) (lf 1071983720075411622)) (node (node (lf 119307280490633) (lf 3408225) (lf 119307280490633) (lf 119307280490633)) (lf 8120639529) (lf 1531274456545656852) (lf 62129856897103)) (node (node (lf 10805813401) (lf 12482723845) (lf 10805813401) (lf 10805813401)) (lf 103916399665309) (lf 53332555817045) (lf 140754200232120)) (node (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 123710025179345) (lf 3260681)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 11275305000) (lf 128104447385737) (lf 128104447385737)) (lf 8412670172895966150788) (lf 15369789635)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170915) (lf 126458199326806) (lf 12148170915) (lf 12148170915)) (lf 7315529805) (lf 136904835670185)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 122060287959238) (lf 62129856716849)) (node (node (lf 12013887651) (lf 16107044869) (lf 12013887651) (lf 12013887651)) (lf 17114341567) (lf 121510733455517) (lf 1720444884026638398))) (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (node (lf 102266125508770) (lf 105565599039546) (lf 102266125508770) (lf 102266125508770)) (lf 127008023060679) (lf 130307497681093)) (node (node (lf 47830433718291) (lf 3539273) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740181) (lf 15705309280) (lf 101716973740181) (lf 101716973740181)) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 3408249) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 123709622493385) (lf 132507057856689)) (node (node (lf 99517145063587) (lf 15033171975) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728441) (lf 52232909938767) (lf 141304358772929))) (node (node (node (lf 1679517) (lf 3506473) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 119859653066816) (lf 12685025453) (lf 12685025453)) (lf 110514274869385) (lf 1612349146650951718)) (node (node (lf 10330428900450345598984) (lf 3473751) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 170428060712982) (lf 16644915320) (lf 170428060712982) (lf 170428060712982)) (lf 123709085556937) (lf 132507057873069)) (node (node (lf 1826971) (lf 3441023) (lf 1826971) (lf 1826971)) (lf 35738221977629) (lf 6376104027) (lf 2039929)) (node (node (lf 56627600613411) (lf 16107044881) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 1144037465621479638) (lf 3260675))) (node (node (node (lf 10403111059) (lf 3473719) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 131954818023496) (lf 35737416605737) (lf 35737416605737)) (lf 8560226109437932765320) (lf 128108608659625)) (node (node (lf 119309428072601) (lf 3514795) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023605) (lf 119311307415701) (lf 69826438291535)) (node (node (lf 15101075617) (lf 13422362629) (lf 15101075617) (lf 15101075617)) (lf 864795044787683484) (lf 51133398294605) (lf 1040509)) (node (node (lf 10920724719606218145828) (lf 136349643374616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97926090784102505085681668) (lf 123710025113761) (lf 3244301)))) (node (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 109963242962996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 15504007331)) (node (node (lf 117108525670547) (lf 3227973) (lf 117108525670547) (lf 117108525670547)) (node (lf 837768498751226002) (lf 14362312790) (lf 837768498751226002) (lf 837768498751226002)) (lf 14027432139) (lf 9150634525732254580904)) (node (node (lf 14698111123) (lf 3285391) (lf 14698111123) (lf 14698111123)) (lf 1116998273120764056) (lf 999917878962077846) (lf 1657386792661942320)) (node (node (lf 29139809902627) (lf 1015813) (lf 29139809902627) (lf 29139809902627)) (lf 35738356260897) (lf 8265136760400524181660) (lf 140203773386943))) (node (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703019) (lf 119859250413626) (lf 3288703019) (lf 3288703019)) (lf 126458200129735) (lf 130307497435301)) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 12684894365) (lf 3506553) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 119311307448473) (lf 141303419314385)) (node (node (lf 125906229436579) (lf 10200743953) (lf 125906229436579) (lf 125906229436579)) (lf 141300197695649) (lf 12913288357932669026382) (lf 141303419248833))) (node (node (node (lf 1216014783430656006) (lf 3211569) (lf 1216014783430656006) (lf 1216014783430656006)) (node (lf 15906349229) (lf 15705047104) (lf 15906349229) (lf 15906349229)) (lf 119310502125705) (lf 131407277777095)) (node (node (lf 119307280507029) (lf 3195229) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543157) (lf 16107143280) (lf 4362543157) (lf 4362543157)) (lf 123159329734856) (lf 132507057823917)) (node (node (lf 999903581619568790) (lf 139269) (lf 999903581619568790) (lf 999903581619568790)) (lf 68723570810925) (lf 121510733373595) (lf 25233924152)) (node (node (lf 56628003266595) (lf 98966247473176) (lf 56628003266595) (lf 56628003266595)) (lf 15235375299) (lf 53332689952801) (lf 3449251))) (node (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 119860995244116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1663051) (lf 136904835915977)) (node (node (lf 7969822186296669536392) (lf 3424613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 120960776315028) (lf 13503584176538181550126)) (node (node (lf 123708011454617) (lf 14362001413) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 68725987057749) (lf 1040443)) (node (node (lf 97318121824421) (lf 102265856147496) (lf 97318121824421) (lf 97318121824421)) (lf 117111478853827) (lf 141302345474257) (lf 3162383))))) (node (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 119858042454056) (lf 97318121824393) (lf 97318121824393)) (lf 117111747322053) (lf 8302034753247350751392)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 131955623329876) (lf 132504104607917) (lf 132504104607917)) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 50029725442067) (lf 3408231) (lf 50029725442067) (lf 50029725442067)) (lf 106115288703129) (lf 52232641372183) (lf 131957436268774)) (node (node (lf 11208532131) (lf 15033475168) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 68725718556701) (lf 68726792364093))) (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3260743) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674337476644) (lf 15705260122) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14832771277) (lf 130307900137643)) (node (node (lf 2214830101) (lf 3441009) (lf 2214830101) (lf 2214830101)) (lf 11584834534455803985946) (lf 119311441764505) (lf 141303419363561)) (node (node (lf 29140078370853) (lf 12080021511) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238511067168) (lf 1826911) (lf 1153061708313116862))) (node (node (node (lf 368645) (lf 3162407) (lf 368645) (lf 368645)) (node (lf 7315234853) (lf 131953878499386) (lf 7315234853) (lf 7315234853)) (lf 1477224663142154308) (lf 1062975421309026468)) (node (node (lf 1253401) (lf 3424597) (lf 1253401) (lf 1253401)) (node (lf 828761849185206420) (lf 139653278580836) (lf 828761849185206420) (lf 828761849185206420)) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 136903761928345) (lf 9445818464107210014896)) (node (node (lf 6641602578041397330052) (lf 14227767313) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 140202833862871) (lf 1157561459784024256))) (node (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 128107668906181) (lf 1071984270166999206)) (node (node (lf 119309428007063) (lf 3318163) (lf 119309428007063) (lf 119309428007063)) (lf 4362543129) (lf 186923151433796) (lf 1080994217999302828)) (node (node (lf 53330676293657) (lf 11275378728) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 120960977551514) (lf 136904835801273)) (node (node (lf 11275657378) (lf 117657945423896) (lf 11275657378) (lf 11275657378)) (lf 46734412128323) (lf 1585320401323032608) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 15704850472) (lf 128104984289445) (lf 128104984289445)) (lf 7822338331541218279556) (lf 9445746396616225063072)) (node (node (lf 46732801187861) (lf 3473729) (lf 46732801187861) (lf 46732801187861)) (node (lf 131954281685164) (lf 119861129461846) (lf 131954281685164) (lf 131954281685164)) (lf 1679437) (lf 136905372803273)) (node (node (lf 10537361555) (lf 3539303) (lf 10537361555) (lf 10537361555)) (lf 136901614280857) (lf 1540282755446259734) (lf 1974385)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 11732696719620923932718) (lf 123709890977997) (lf 8523735103))) (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 136351522422836) (lf 129204227498147) (lf 129204227498147)) (lf 98531217821735768159698950) (lf 1603340847750348836)) (node (node (lf 7822230220957885309060) (lf 3424585) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363464596172608667668) (lf 139652607492186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 129207851638955)) (node (node (lf 6241361941) (lf 3539313) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 136903762043081) (lf 132507191877809)) (node (node (lf 88253503491431971867082756) (lf 14227767303) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744829) (lf 53332690001999) (lf 141304358969537))) (node (node (node (lf 1417349) (lf 3408169) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 109964048269376) (lf 12684992683) (lf 12684992683)) (lf 1477224663142137864) (lf 196819964190790)) (node (node (lf 31338296188937) (lf 3359063) (lf 31338296188937) (lf 31338296188937)) (node (lf 4228177943) (lf 15436054630) (lf 4228177943) (lf 4228177943)) (lf 101553310987325458780586000) (lf 13429788191944442740780)) (node (node (lf 1826977) (lf 3539325) (lf 1826977) (lf 1826977)) (lf 33539064504349) (lf 9150593986187843141784) (lf 9445818463007429755056)) (node (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 14967070935) (lf 3219847))) (node (node (node (lf 10134659219) (lf 3359031) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906121) (lf 132506789404901)) (node (node (lf 119309428007061) (lf 3440993) (lf 119309428007061) (lf 119309428007061)) (lf 8120639513) (lf 1531274456545656852) (lf 62129856897071)) (node (node (lf 15100813469) (lf 12483338298) (lf 15100813469) (lf 15100813469)) (lf 106115557138605) (lf 53332555817037) (lf 136904768684216)) (node (node (lf 22542605918217) (lf 126454038577176) (lf 22542605918217) (lf 22542605918217)) (lf 55530505183301) (lf 141302345490649) (lf 3326217)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 101716705222793) (lf 139649252048936) (lf 101716705222793) (lf 101716705222793)) (lf 8412670172896167501956) (lf 15369789603)) (node (node (lf 99516071190675) (lf 3490115) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 15705227350) (lf 12148170899) (lf 12148170899)) (lf 6241755205) (lf 9150666052579048063176)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 999917878962077846) (lf 62129722499121)) (node (node (lf 15235113123) (lf 16107217008) (lf 15235113123) (lf 15235113123)) (lf 17114325179) (lf 123709890928845) (lf 141304358887647))) (node (node (node (lf 40134926082057) (lf 3359011) (lf 40134926082057) (lf 40134926082057)) (node (lf 128654404575394) (lf 109963645616186) (lf 128654404575394) (lf 128654404575394)) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 5838675991) (lf 3195211) (lf 5838675991) (lf 5838675991)) (node (lf 103915996995749) (lf 131956428636256) (lf 103915996995749) (lf 103915996995749)) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 12684861595) (lf 3424633) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 136904298930389) (lf 141303419347153)) (node (node (lf 125905424130211) (lf 1916935) (lf 125905424130211) (lf 125905424130211)) (lf 141300197728433) (lf 69825364451415) (lf 141303956250849))) (node (node (node (lf 1679533) (lf 3522857) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 123158187999296) (lf 15906250925) (lf 15906250925)) (lf 119311039013063) (lf 1612349146650951718)) (node (node (lf 10330428900450345582600) (lf 3490135) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1396149973103722518) (lf 1917052) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 132505178579145) (lf 130307900350669)) (node (node (lf 1564823) (lf 3473791) (lf 1564823) (lf 1564823)) (lf 68723839311925) (lf 12765570287955624935450) (lf 3080313)) (node (node (lf 3154452519) (lf 1015825) (lf 3154452519) (lf 3154452519)) (lf 15235326147) (lf 1843297) (lf 3326211))) (node (node (node (lf 12013723795) (lf 3506487) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 13422788680) (lf 62125695672361) (lf 62125695672361)) (lf 8560262138234951729288) (lf 136905372803303)) (node (node (lf 6789122479188201341064) (lf 3539297) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 121510330671253) (lf 69826438291503)) (node (node (lf 106113677893785) (lf 13422862408) (lf 106113677893785) (lf 106113677893785)) (lf 864795044787617948) (lf 68725718605909) (lf 1024091)) (node (node (lf 10920724715757726105608) (lf 10201563160) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926681079912863791333380) (lf 123709890961617) (lf 3260685)))) (node (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 116560312827956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151028807) (lf 15772442819)) (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (lf 13758980293) (lf 9150666052579047833768)) (node (node (lf 14698373275) (lf 3309935) (lf 14698373275) (lf 14698373275)) (lf 1116994424494424216) (lf 122060220711062) (lf 1657386792527724592)) (node (node (lf 55528088969251) (lf 1089660) (lf 55528088969251) (lf 55528088969251)) (lf 35738356162593) (lf 1008927827197329564) (lf 140754603065566))) (node (node (node (lf 110512261243017) (lf 3195173) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703013) (lf 123157785346106) (lf 3288703013) (lf 3288703013)) (lf 126458200121538) (lf 1062977070778040516)) (node (node (lf 118207768879251) (lf 3211601) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 126459138850916) (lf 103916265447573) (lf 103916265447573)) (lf 100949364644900102929465414) (lf 62129722662989)) (node (node (lf 14832378013) (lf 3539321) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 136903762026649) (lf 141303419314353)) (node (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 141300197630113) (lf 12913288357382577635406) (lf 1157564758855909600))) (node (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 131954281152576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147913) (lf 131407277777063)) (node (node (lf 101715631349911) (lf 3277149) (lf 101715631349911) (lf 101715631349911)) (node (lf 3825639465) (lf 139654083887216) (lf 3825639465) (lf 3825639465)) (lf 131955422757064) (lf 1080994218402152652)) (node (node (lf 1318945) (lf 1089553) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 122610245001371) (lf 25233924152)) (node (node (lf 6912532515) (lf 102264782405656) (lf 6912532515) (lf 6912532515)) (lf 1017924579749298371) (lf 53332555735073) (lf 3482023))) (node (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494582086001678942224) (lf 123159530176596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1486230763086635074) (lf 136904835915945)) (node (node (lf 7969822190145161576584) (lf 3457381) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023593) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 1008911880453062808) (lf 14362386518) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 4362592315) (lf 53332555767837) (lf 745531)) (node (node (lf 101716168335525) (lf 105564391079976) (lf 101716168335525) (lf 101716168335525)) (lf 125907571876035) (lf 141302345474209) (lf 3211535))))) (node (node (node (node (node (lf 548899) (lf 3358995) (lf 548899) (lf 548899)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 125907840344261) (lf 9445746397716005191840)) (node (node (lf 29139004497941) (lf 3375425) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607913) (lf 136353669906516) (lf 132504104607913) (lf 132504104607913)) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 1270046982634954770) (lf 3424615) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136902151184565) (lf 188022797295686) (lf 139654084813034)) (node (node (lf 11476967587) (lf 15301640197) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 105180088500219139439820828) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 195720318328900)) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387141674337476628) (lf 131956025983066) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 15906513101) (lf 131407411962059)) (node (node (lf 4093911069) (lf 3457393) (lf 4093911069) (lf 4093911069)) (lf 105016045559987) (lf 123709622509769) (lf 132507192074449)) (node (node (lf 55528357437477) (lf 12482723847) (lf 55528357437477) (lf 55528357437477)) (lf 11806208974138999439392) (lf 53332690034775) (lf 140203706269886))) (node (node (node (lf 368669) (lf 3211559) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 136351925076026) (lf 7315365933) (lf 7315365933)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3473749) (lf 18143619768341) (lf 18143619768341)) (node (lf 846776247694688404) (lf 15705358438) (lf 846776247694688404) (lf 846776247694688404)) (lf 62127843418185) (lf 68726792429613)) (node (node (lf 1319067) (lf 3441021) (lf 1319067) (lf 1319067)) (lf 35738222026805) (lf 9150593986187843240136) (lf 8892402629997261095088)) (node (node (lf 8412490009117514285188) (lf 14362001425) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933327044768) (lf 15101321431) (lf 3162371))) (node (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (lf 119310502109321) (lf 1044962122311188646)) (node (node (lf 119307817394325) (lf 3342687) (lf 119307817394325) (lf 119307817394325)) (lf 8120705081) (lf 186923151433748) (lf 1957999)) (node (node (lf 10625612834976674545680) (lf 12080021509) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 106115557187741) (lf 122060489179290) (lf 140754200363224)) (node (node (lf 15436415143) (lf 119856968712216) (lf 15436415143) (lf 15436415143)) (lf 55530505150531) (lf 141302345490653) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 131952670539816) (lf 101716168319113) (lf 101716168319113)) (lf 8412634141899923931268) (lf 15504023779)) (node (node (lf 83417800140907063963435012) (lf 3506497) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131954281685160) (lf 123159664394326) (lf 131954281685160) (lf 131954281685160)) (lf 5436448837) (lf 136905372803241)) (node (node (lf 12550643867) (lf 3178861) (lf 12550643867) (lf 12550643867)) (lf 106115288604825) (lf 122610110881991) (lf 62129856946257)) (node (node (lf 12013854883) (lf 1916933) (lf 12013854883) (lf 12013854883)) (lf 12953575611) (lf 123709890977949) (lf 8523604031))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 12080611380) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 1603340847750348836)) (node (node (lf 1237015) (lf 3457353) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 125359358771296) (lf 103916265447603) (lf 103916265447603)) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 119311441666201) (lf 141303419347177)) (node (node (lf 88255274378863047984037892) (lf 14362001415) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744825) (lf 69825498701911) (lf 141304358904033))) (node (node (node (lf 1679493) (lf 3424553) (lf 1679493) (lf 1679493)) (node (lf 15906218155) (lf 116561118134336) (lf 15906218155) (lf 15906218155)) (lf 119310502125765) (lf 196819964190758)) (node (node (lf 10330428900450345598996) (lf 3408215) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 170428463513638) (lf 139653412798566) (lf 170428463513638) (lf 170428463513638)) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 1269911) (lf 3359103) (lf 1269911) (lf 1269911)) (lf 68723570860085) (lf 9150593986187708924056) (lf 1859763)) (node (node (lf 25841275035683) (lf 15435874321) (lf 25841275035683) (lf 25841275035683)) (lf 1450199766641705027) (lf 17114587355) (lf 3227907))) (node (node (node (lf 10403094675) (lf 3408183) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 126457259802696) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769540) (lf 136904835916005)) (node (node (lf 101715631349897) (lf 3473761) (lf 101715631349897) (lf 101715631349897)) (lf 35737953542185) (lf 121510599237829) (lf 69826572574799)) (node (node (lf 12953329817) (lf 12885426181) (lf 12953329817) (lf 12953329817)) (lf 106115557138589) (lf 68725987057755) (lf 1153058409375531192)) (node (node (lf 26940786647049) (lf 15704719384) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 123710025179297) (lf 3178765)))) (node (node (node (node (lf 106663500726404) (lf 3227927) (lf 106663500726404) (lf 106663500726404)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (lf 1630279) (lf 15772475619)) (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (lf 7315497029) (lf 9150666052579048063144)) (node (node (lf 120409073885339) (lf 3162479) (lf 120409073885339) (lf 120409073885339)) (lf 864792845361676440) (lf 122060287959190) (lf 1657386792662171728)) (node (node (lf 8338730055520019054755) (lf 16643981317) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 123709890928797) (lf 141304358887615))) (node (node (node (lf 79790579942186610048679940) (lf 3391779) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128655344099490) (lf 116560715481146) (lf 128655344099490) (lf 128655344099490)) (lf 117661167575234) (lf 130307766132901)) (node (node (lf 5838659603) (lf 3342667) (lf 5838659603) (lf 5838659603)) (node (lf 103915996995733) (lf 136354475212896) (lf 103915996995733) (lf 103915996995733)) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 14832345243) (lf 3449251) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 123709622493337) (lf 141303419347121)) (node (node (lf 99517413499043) (lf 1015815) (lf 99517413499043) (lf 99517413499043)) (lf 141300197728417) (lf 69825364418639) (lf 141303956250817))) (node (node (node (lf 112161730035844) (lf 3309867) (lf 112161730035844) (lf 112161730035844)) (node (lf 12684992677) (lf 125357211287616) (lf 12684992677) (lf 12684992677)) (lf 128107132035271) (lf 131407277777123)) (node (node (lf 84122774184073) (lf 3539287) (lf 84122774184073) (lf 84122774184073)) (node (lf 170428463366166) (lf 17047568510) (lf 170428463366166) (lf 170428463366166)) (lf 132506252353741) (lf 130307900350637)) (node (node (lf 1826967) (lf 57349) (lf 1826967) (lf 1826967)) (lf 68723839311917) (lf 122610379350219) (lf 25233924152)) (node (node (lf 56628003282983) (lf 17046683665) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 53332690051153) (lf 3350935))) (node (node (node (lf 12013756563) (lf 3522871) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 139651399532616) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 7969714099905612644488) (lf 3375461) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 120960776315076) (lf 13503584177088541540398)) (node (node (lf 123705863938201) (lf 14227767301) (lf 123705863938201) (lf 123705863938201)) (lf 851282596235411612) (lf 68725718605901) (lf 1024059)) (node (node (lf 10920724719606218145800) (lf 139648178307096) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926681115943859833552900) (lf 141302345474265) (lf 3293453)))) (node (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 117659824472116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687899719) (lf 15772442787)) (node (node (lf 99516339658901) (lf 3162439) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538930286629) (lf 123159932829786) (lf 33538930286629) (lf 33538930286629)) (lf 14832738507) (lf 9150666052578913616040)) (node (node (lf 120409073868947) (lf 3342703) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120665752) (lf 123709622509781) (lf 132507192107241)) (node (node (lf 29140078338083) (lf 17046683653) (lf 29140078338083) (lf 29140078338083)) (lf 35738222010417) (lf 1008927827197264028) (lf 140754603065534))) (node (node (node (lf 92369178402948) (lf 3227941) (lf 92369178402948) (lf 92369178402948)) (node (lf 4094042157) (lf 125356808634426) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 1062977070778040484)) (node (node (lf 14429659287) (lf 3342673) (lf 14429659287) (lf 14429659287)) (node (lf 103915996881045) (lf 15705342052) (lf 103915996881045) (lf 103915996881045)) (lf 1712209) (lf 62129722662957)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 136904298930377) (lf 132506789224625)) (node (node (lf 125905692598437) (lf 12482723857) (lf 125905692598437) (lf 125905692598437)) (lf 7121298999747529801888) (lf 123710025195735) (lf 1157564758855909568))) (node (node (node (lf 270353) (lf 3326257) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (lf 119311039013061) (lf 128108608413863)) (node (node (lf 119307817394327) (lf 3342685) (lf 119307817394327) (lf 119307817394327)) (node (lf 3825639449) (lf 16644014200) (lf 3825639449) (lf 3825639449)) (lf 131956429430988) (lf 1080994218402152620)) (node (node (lf 35736342732825) (lf 10200743941) (lf 35736342732825) (lf 35736342732825)) (lf 95507501207548606221221916) (lf 122060556427466) (lf 141303956185305)) (node (node (lf 6912598055) (lf 105563317338136) (lf 6912598055) (lf 6912598055)) (lf 1613893) (lf 1585320401457348688) (lf 3514795))) (node (node (node (lf 46730922074131) (lf 3211583) (lf 46730922074131) (lf 46730922074131)) (node (lf 91882494649641645491191824) (lf 125358553464916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1486237360290627659) (lf 128108608430249)) (node (node (lf 7969822190145161560200) (lf 3506533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023577) (lf 120960574849172) (lf 140203907735787)) (node (node (lf 1335331) (lf 14630469637) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 68725987057741) (lf 8389501021)) (node (node (lf 92919941079177) (lf 109962437656616) (lf 92919941079177) (lf 92919941079177)) (lf 117111747289283) (lf 123709622460577) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x323c010801d0036228c291852d12ee25cc27488c30fb2207406a8165175e25ba451cc8f003a006c64880d502ca25bc4518c3510cd32464108c358fba30d2647cbd712de323c5da8982991f008400f801d003600640b280d5103a207c3ec87db10c6230c47c88ed055213a44b389770a462dd428c85a50bc215a427b84fb07a2027400b82930ea21854646cc71130d322e2bd899a98b7316c2764c89918625144754c3798b222b25d7cc03118623243ec87df10d22ebc614c8ab109a008400f801b186e07d42268963099630a2643c5dd089930d63b38519082e008400d8851115e11244b98c35183532161e884389907132c2264c818b4a178a63fcc6118e131f608f834298f71b6402b4c7983ea21563f08854909f24dc4274c778042007c00e82d905d20b7c172896312ce25bc5eb8c4f0ed2148c296868912ee25cc4c38c7597b62dea639c5b10f2531c6010801f0c5531be204863c98db2bc44324c6b95e22312634c6e90c99319e20f865098cb300c4bb4c638dd2193a630cc471099317e219866298bb313440e4c5b918a179462cc7db11d9315e33a876698ab105c3264c53989a2222628c7df12761d6243dc87b06c1306e00f801b0d26306a627c3070ed531364a28862975f007c00e8bae986f008400d8c37089a312e2658992989316fc28b48a3803e0074451876a986b14b461a4c47928a23e2622c2cf1606212a621c93b188323cc4114c3f8d1a1d9a61ec86d12a2221a61ac767170e30d261dc7db1269209e42c893f104d30e649a8937111530de33a868f186730cc4c54c3593161a4c619c1d912c530c63498bcc985f0a4419e4829928220a2616c01f003607640fc898b04f219d44c94c2b8d7618a2614c68f1325309e14383c6984b24e4611cb570c9d30862058056983f13a44bb4c1d8fba214260dc1f512c530662bd84ec982f19f460ac3110ed1304e43187d9109a07d2608c7010f3d303e4998c0d928a250a605c52918131ee43b34c078a461db2602c5230ed52fde2948bf69807008400e84e898030c1c3b44bff8a5a1d9a5fecb0310c12fee1c88afc97f3147c5fbc5c50a2d2e9600f801b174a07d25fac5cd0a392e3e5c7897297e70b3c5f8cbad10d92fbe14383c897db174428e86610f4b0e4c3d24beb971a0a925f4c4870acd2f9e224897297cb162c2b0486b8fc221aa5f1c52917152f8646187d912661d625efc75b1266251443182a897bb1f7c4644bdb89d22f6647e8929118d2f5e3d68bb297ab23245e9c8f310d12f464558bcf928a230a5e6c30b0ed92f2e3158bc99682219a5e3c51f0a2e17142df899f0ef225fa5e2c951129d2e46010801b172225cc3ad89390fba22bc22484170cce183c5e1cbbd130d2f063268bbf96fa24c25dec021003e18ac5af875a977724d45dcc93712492ede2e5851c976b1eac5d9c99f17631dcc4cd4849925e21225d7c8a30ed12eb63f18bab92621d6a5d4c01f003a0aa25d3c433171d2e965d1885091470c1c15489668fa319bc3b3400192b6008400d800112ae016c3ff87d111461d74216893b089222c63ef88b097471f7449c875a9723008400e8b91086624cc5c787d912ee230c2744ba18a721d9a5cfc4270a0e12ec3264b9d91a224dc4a94b9b860e1edc3b44b998866199a5cbc7ff172b24bc4514b91970e2e425c9c41f089116ce2d984270a0d2e463ad8996971f148428c4b8d8eb62d765ae88629713008400d8b8897171ed43b34b89889212c42264b87886614b428c4b85869e0a925c1c2dd03b20aa45c0c65116ff21845bec95112052dee1f7862a96f31eac2a1876a96ef1b04361804896eb148c28b4b738c8618fc25586db00ad2dc6321863f095610325b7c2310d6d2db60f1867d0ccd2dae3d4879c96d31284127805696432c845594b67894215925b2c2db04f207640d48b638c9e07cc481895110952d86197856096bf23e45aec94512652d6e05b8af696b321cc5abc92912111fee3e487fb00b52d5603d84e696a706643224b5180ea1d425a7c395169317443d34b2196422ae2594c07b05512c865908b29046208bc4c287730eea2aec54f8487090a005c02b8b49023e0a641ca814306792d3619e8b4b82b215825a4cb21165208c44c287730eea2aec54f84870b9e005c5a3c11f0ac12d161c7833c968724e43138b418fba23f259fc0b505a12cf61f784e4967707641674b37816a022c28484e7165b2cb44664b2196422cda59cc4ad0d5d2cde59b856716352cde58d85cf16392cd63ec8863054d2cce30b8750966302142734b2f883e0fbc595cb2b09ca2cb63f188c0965723342834b07801206ac5834b29962a2aec5908985072a0d0c14b8299002e2ca455c8775153e173c2b34b29890e2c6a593c2970532005a592c6b10d6e096c2508056964714ec27e4b21823a2c6a58fc15106752c7658a8aba96372a7c58cc77515712c5e0e68199032d2c563b98ab896271ff4588c0490f9b1f343f84b0f8f9202143e3c7c700112c3630e84870d692c2e30e861f002d2c260048b0780921f1c49f87ee960b24c4581c95110d92c063fd893f11752bfe481864c95fb0a441b1833c95f710cc2894af987de29aa57bc1dd03be2bd6004805b0f9625043fe4af38ffa016a578c7db128d2bbe1ea83d30d5d2bb620184fc95d7028c27e4ae985ce1d62573c0a305892b9617082e71431) (q (ReplayFast.packedGroup 6 0x7c465d8c8b12ee028c29b8983197625dc010801f0eb2327c499893913161f643ee88f9115e324c4c98679132e331600c860f03820b1432182950526100c00b4c8b83e200044af8309015e006465d8977014603e427d84fd02ba04f425480570eb606f449a82c505921f6c1488345111625ac1be83a2978700044af8bc30a56260c292897703e2008400e875512661f644618c8b09d92f0e0f88cc512ce0b845e18cc583e2008400e8cc5192e25da662ccc50002257c05780a301f2053428b4cc583e200044af82d9061230b2661c2f30eb133065af8754997332e44b381f105c232e45e1cbc312cd32e60f8800112be330429d8cb88c5b1ae43164cc183e200044af8309007a02bc07d80a3197132fe14082249977300c65d88c2997b1f6447585e099771f644998ae8859707c41658cb992ee008400e8c9789d2230c3ec8c8f92661d52165c2cb03e2323c16581f1192e32c265bc953195f30ec3aa4c9783e21d540f882cb05ce25bc000895f195e14ec4b98537130602bc49c87dd115e324c4c987b1192d32d6010801b195132ce49488ae995f07c41658caf19630b844b34c9f993e306a657c2d903e200044af80af0032028c07c84fd09f604f42548057037a0b241db82e712dd32a62248c9f915e1f7464ec9390ea9323e1758962859707c41658c2d97be259a5e1cbdf03e12ec635c863c859707c4000895f004200741658759126624e43ec87dd118622bc27489770a4a14ec4bd8973183630b2165c1f10002257c0578021003a00643ac8933126a24e43ec87db0fba230c47688af09d225dc05182cb12f62ec44cf8c8f01f603e40ae84fd178625cc0218c1b131613ec2b484a90bfa04f44c18057192617940de8993097e0b24380828304b619e43a34bc383e210245e14c8f83e200044af830912c6323c616c98b13361ddc4b5898f0bd30a4459942cb804200740f8875912661f6446184e912ee24d43ed88ed0002257c61685e90612258c64782cb1315323600f801b060a0c244b7896303f207d413c81d9132619b44c54c7f97c2300a625c5a70bc130b6000895f014602bc00c85190a2e13f427d845107a212a421c840f0ce6010c0a680f69837008400d8b92976b2f3c49945e98002257c05780a301f213ec28b815d0ad217a42d28ba58bc2260a5c8c021003e253c4cbc62b130d253e20484fc859707c40578ba5039a2e420f8c00112be265c0f882d905961da4654876a8597265c0f88bd712de0b2c16d89668597265c5eb896f03e20b644a7875f176a0b2c4bd4bb5932e07c45eb896f05b2253c3af8c1b12e62ed44c18021003a006c63f8977189613a260dcc3105c6258a0f8c9970002257c0f8801f003a306c6548c2912ce0aa443187d90ed62134189831512de30b44b14c29861a1daa60dc021003e007447e8967055221a43ef87671192327a47ec30d0ed107c64cb8bd712de008400f801d03e2306c4b382a910c623f44334c1b932e2f5c4b781f1191a1d843af8bb5130600044af80af0042007400c8c1b09d225dc05180fb1852010a646c021003e230c46388fd8fb21f7442688fd191a18ac4c989870d1232744b14c7f932e02bc63f8c97992e267a0f8c1f1129d327e29e8c1e929f265c5eb896f0002257c010801d0eda14f42a285430a6225dc4b9898312f613a446087e3119a253c64f899f070616bc4c785070f26105c20f86e7131632b630b8662993f008400e800112be265c29e897709d2230c3ec88ab0a6225ec2a189830a8a25cc00d87a91336264c64f84cb0a0a111a0f8c99717ae25bc000895f003e0074186831512ce258c15488630fb2213444481f1176532ae16c876a9953008400d853d0a8a150c4bb89731306312c60142cb85960b8c4b186890cfa30c44c3898b12e6107c6388c270ca1312e46188c70fb21f7445588fd18961132653c6ff16d530b600f801b18592fb64a2884c83e3007c00d87a9132609e40f882cd17da0e82625cc8d189532965e482ac973b2e742834ca3926e2342596cb2d0a0d32864a888cc993f14f42a2897712e6300c2bd8c338996231462c85de98531a24618898712e631c46238c28983730c433d8c33183530b661681f4993b007c00d8c989937095c1624c9984f207e2613cb7d11ed306e3438c27183532363408c8c98ff17445ba4c2798fe261a000c0b5000118b63168986978f200448d8880971f107c32648a38c221d42000c8a3132e0bb405788a3132e1d644bd8c2712de0314010801f003a24cc49c87d90fba218c46188af055213a44b38977178e260c64b899f1932262c0008b8f0f62264a64ccc8f177a258c4c38303038232444b587771335325e00c877b0ef225ac4bf898f05221d445858c95813a047c03c4c278eb2008400e801b126624ec3ec87df1186208c27480d512ee05945e3898297db0d544cd4bdf803e00745ef4be78606309a000c97b115e00644c58b8f13262e9c4b980010082258c18182870cf22fb41114001915e2e245d281d500012e3e6498be7171d2fbe1818bee91c324fc4704c938042006c6414be78042006c20b843317cd3066010801d1831324614883630581323e0ec8ba498ef183c332480591ce1f5e02d87d71009228e05a88a2986b132c2f14bf79206254445448a3815e25ec63b88a2975f047c2b348a39146260c2948bf7133e1de4624897e9147) (ReplayFast.packedGroup 6 0x18a26e3c93711f5207e49b881e970706a45c14dc58f5a1daa6e1c7b718ad37063db8c4e9b7f1ab42b348ad926e22b257dc52115f536f643882d090ef224c43b4bc185ce2f043ac4dbb8c2218f26dcc4171af136de009807319b536d635683429b671c0c3ce4db18d762e226d7c3ef09d936b618783be9b5701cc19e4da9899605942f24da796ae234a5d6cbad1205369614d87509b47365444648919122224c47a85e09b430e0c1684d9f8522228a6cec66f0cc9366e62885069b33105c2834d978e36365649489269b27107c6c8c4cb0889363e14887509b1b0f7c6c5c7551b132ed42724d878b4e34526c2c2950ea12f4e30781c10ce6190a464c8c917a60a9a5f0cbe109c9360e05a82e519ea0e0c68882d09b032c0c4604d7f85a22d6c16747ff8ffe016a6bec41f0a1535ee20f8c9e9af32f043aa4c0f981e1d526bbc66d0c7935d626585df11a323b449b88d119e935ce20f8d718a0e234c49489090c9935be2d38cf49adb0be43ac48f191e623c26b5c013023e336a6b4c6ff0f4d1f6e3ed807b10ca0a9a6b3cc0f0f0d359605782d09ac7121c58683390acd358662a83dc9abf1aec3134d5d833218a26adc2cd0a1135660ec841f0a0e1f7646987dd121219426abcca111d1355648487dd10e60b3a6a9c1d905a535464a889209a9f1c243574d4d814603fa6a5cc0d11d535261bd82ce96df187c5b74d4786f61e7a676c41719d934fe03d8d3e8fbf1f7c4784d458dce1e7a6a1c09d058d350618c80a3063d34fe1ef84fc9a7b06a431446a98d520d0a69dccb71a730e0c3c94d378d72189a69ac64d16fa23025cbcb9700b534ce6948c5998b21d52698c4330cf614b423b4d2f8a5a1db2696c08b055134ae0ec864e9a53132c2ef4871926e21c2693c953120f24dc4834d2583520a945e48b7a9a470b843ac4d21811633da68fc6170d5d347603d84ea9a370bfc3ac4d19824a178268bc1dd0c9d345620f87e38996141c46687e311d2177a689c8c90fbf33543ef892a9a23235447988749a1f03b407280788c4300440098620997b1394461ccbd1185343617687589a170bb4684ccf30eb1341e17f81650eb2178462ccc591269262e154898b10d12cb659684e69a0b09e40fb4d03882e11c2680c0b502ca142467fc8cd0fc623a42f04cfd82ca178267dcca1126133ce679893099f3169467a4cf797c2139a67ac0b50a11314662888d499e702d4678c7e3119a1422675c0b50116142467582a699df09e438c4ced8dce1932675cca110c133a620b847299cf1694672c6e70f39338e185876899c333043144cdf96be18a266ec1651869336e245856699b318843a847e18fc22242578caf111f5335e265871699ab132c38e4cd387da189a668c1ed01a1333e05a8ccd86fa0b42665c56907be13fa664c1d90ca1331e58282d0998b21b44a8881a97732ee440f4cbb8a16110c0684cb982be021c06748478012211c3e5c9410f9532d60b18b139626016a658c4170a15327e05a850a9927090c11e83a6991b02d41694c8b97ee111263fc41f0996319638b892115ff254457f4c2d8616089260fc087054d306e04584e897db0d1c1d14bdf89e20b1a5e1c6e7039a193a5dec2f3068e0a923f7c7ef00912e962d28608974706a45bd4b918116139a5c4c3ef0c4d1f265ed86268f8f1f243e34997883e141a4c9c755011624ec4c5cbdd09cd261e04582a693070fbc4bdc62717b213921b9c3d3093a104a1b8c37300a20dc24b9c4a7094618f24b1c4a90819256e00a843512af079433348af8952104a428c60f0c850b2e17a803501a907c654e8523151501160f8899712c60bac022427f8a82182a022c1f1185a07c45d1800112be07c44cb8963130e25cc63f8977015e006402182cb12de0c1405180fb0a6e260c022895b003e006c4ab8851115e07d40fc8b891926097c13f87d98ff62162316cbed10c50b2e000895f0032265c5c88043015e07c44b18973178625ec17e8c7f12ee2ef44b380a3059603d40ae801f00361d6c49c87dd10a207e413c8993004222bc22484171836262c0fa81cd126a1f6c44582cd174a0e8c33583450e9e0b0a165c1f10596265c4b18b9112e62f0c4bd8bbd12ce007c17e801b0eb624e43ee885103f209e44c98021115e112420b844d097e306c4c5826b03ea073449987d911f200044af8ba50cd21d24646862c978707c44cb8963172225cc17e800112be02bc010801d00361d7449989390fb21f7446188af0892105c60f85250a312e464cb896303e22e444b38bbd85fa2f7a4c3c1f10002257c5de8c7f130e25dc2048bb38a762baa5c8c1f1132e258c17e800112be32ec4bb853b01461d6c49987d911f22e425d2c7011765265e4cb81f11962265c16c8cb912e62f0c4bd82cb18ca25bc0f8800112be008400f801b193e1d5465a898b126624d449c85050fb21f6c3ee88c311f223b44578c03089a25dc25f80a319162e92632c99705ce07c24cbc1f1185a32e44b981f1178625ec165800112be008400f801b0612265c4b78c7f12ee028c3ad893312721f643ee88f9115e306c226898b097e3194645c5371306324c4c982870cf21d34662862c98cb07c4010801b0eba24cc49a89390fb21f6c3ee88c311da22bc224850518ca2e96000895f061202bc05180f909f605740bd85691749265e000895f06122f0c4bd8cb912e6))) (q (q (ReplayFast.packedGroup 6 0x6ac09680490fea1fcc48d892f1026226c1f98005084a327c0484e258c821a4c5438755127623cc4118691150a19fc54083bf02ba38e47128e79151538961df815d0f662a247128a7c9c7300cc01e89e3016a0bb40694e258d7624d449b88ed1cae1b9c3d385a50bc236ae2b785cf14f52ca67128e63143a1a2c05786410a0625e471c8281076a36ac061814f02ae00f47448a8705c22ca43ab85411262254443682d3039a08840da80170c260ff473a87a7067e08d4351863c9c7338947318a1d0d1602bc3208e39150e0b843ab8933126225144a8886310da0b4c0e68e6102920efa71cc5030eda151406182991c7138967428281076a19042818dab029e2bf450e80c3007a0a1c5428a7f1c4a02bc7448a871cd22ca42a08e7596162a2a734c157029e39d43d3833d067e2a043818e689d0b3a1472f4e3b80da38ea744c5450ed93a1e125833a9d0b29fc71280af0f5a1ec45438a8515121aec3aa8933126225144a888f910da18a40cc821d044a073401e89e305da0b4a741c7030f4d39e654386e90eaa39e472b4e75950e2a2435d875502ae395c738c6e70f4d38963498a870cfe2a043488a85015e0e5c19081eb138a26b472e8a8b0f662a2453e86bb0eaa24cc49c8931128a24a44a888f9124e21b431481991922287417082d305a2077c73f8e2496172a1c53e85af1c621d52320ca790c822a04219867f1616183c7318d2f0cce287454381cd05c2393c6fa8a8b0eae24c44a8886d05a602bc73a851c9c9f1d5c498895110da0b4c0578e4e961729e47388a790c822a042198b0b1c9f14747278e751515393e3ca8b4e96172c2c1da8a790c822a0433f8433015e393c54380bf13c60bb43ab893112a221b40a7833d0e9e199c73bc1cd05a539a614b823496172c2c72f4e4f8cfe34ba585ca7f14f21904540867f08661eb45438e4f13c60bb43ab8933128a250c7348b0b0e9e198c3ca851c9cd31ec45428a890d7605245a783bf0f2a0d147144e4f886614bc5a787950a25190653c8e691c9e1904738cdf51cbd19063458d2f150e398c50e82e10eae24e449489271ce2397c1438a85077a1a2c4bc8e770d722a0c3088b4f0f2a147428b815b023210bc2278017036a1902738ce5f0d1634bc5438e63143a0b843ab893112a221b449c8929121224cc4a28863072e0c844e289ad12f21e243d88a851ce239840e68e81859e193c73fc6eb0dda2f1e02d8bc7071939c673883bf0e9e2c9c0a383fd085e0cfc31e83dd049e1a9425086e09cfb1a4c296876e9603133c580805a9cf718a473cc6bb151139de1358e650e3139d63bc85cd14f539ce118833a961739c41db8b0b0ba204640ad4e71867a051c1df4e6f80de0cf2734ca791c9e39a472f4e6d850e2a12735c7f1107a2ddc0d7808705512ca61708757126624c44a2895110c621b416981cd044608841de8199165203fa734cdf51cc6287434580af0c9225e43d687b1150e2a141708757126624e4498894512522544431892710da0b4c0e681491cca39841df826b169e053c38c8705067a1ae43088e67964e0ff431e4e61868a0ed47304e658dce2d3a731c1c11921393e53f8e4f1cbd398615281990439397e5458e5d8ee62a226d5c2991b55396e3b98a8a9ca710bc2894e4f94f237d47278a8714f210fc1cb87b1150a2a2435d8e5313c60bb43ab89331272251449488f9124e24243148199169e1b9c38c864f04d6097c0e68e230439394e3d88a8515121aec01e8e530eaa395e4998939128a24a447c8927121218a438c864f0332395a72cc5cb0f4d395e1358e55839a086a585c97915062c2c3a84e538dce1e9c2e58e518eea29ea727ce4114f1393640d80d29c8b105c7224e4b823a056a724c03d02f6150407e4e478c4e1c5c1ef8e45897e11c2721c6890ed1354638b89039aa2240a720c6931a5d38fe349876e9c7b1a4c3b64e3b86c60d9c0554e3991462a0a71bc1570f4138d649486e71212194a719c5af0a1138c667889309c5f30344914e2d880e18f2715c343067604d45924c7b85b20b8450e8363077d1b7e36d8c7a8dbb1b7402a86de9c531e1c3ba87770ad229ec51b8e27823a1582712c6bb0e2e1c6431484c3047a1f6413d4e23949e2a243d88a850dce29944e289ad1c46280433f868b150229fc35d86290c4e193438b8719079a12c411e827b0852216444fc93f113d388e0ec8e219502387e3818a829c3b05540ac8b749c37107c3aa8cfb0a19083e108820f08f138662d685e31c2f12c42834e158eae2efe5df86509c270b14160813f01513846521834b14b52dc65b88e0f8052190a706c4a709b5382e1718e0986fa0b3a703c68f19c538163be8aa49aab07646aa497b92f60fbc5384e03804a00a427e4e018a5a30fa6ffc6810c8d37f646484e49bf70b746f94df98a4613ea6fbc3951beb17443d04df3835237ac69e4df182aa14726f7c6ff150537b663081f49bd72f241524c27883e309a6f4c3d30915379e554853914d1309e3268c270c4d3796012802909fd378e17382d09bc31e9c3ce83910f89245e49f89169bbf06941a882a49bbb13945ec862a9bb7369c2834dd983b20b746aacd550ca5375e1f7844517a213926eac5af1a71374e3748d389ba31ea43b34dcf84f21c7247dc93707be23ec3134c6b98d61392462c9371189373619c87509b972f643134dc995e2) (ReplayFast.packedGroup 6 0x9ac5418a7f0e06398c5408a1d1a2e0b847148345054a0a9c0d7884111ca1fdc02485811c9304942f24e29877e05bc0a4854f0a2d38962d285cb1a6638862b78a7a8bff17fc3a64cf98e8a129c3a5454b9cbe395c2a58a79077233e45324e1f829a0f1a67cc79f1c421e7c3d086e70b4a35ca63bc0b505be0b4c688850c92873034467454b8a96397a3fec5310ed5152e72b8df4877b02bc16943b9877a0b641888a87061e278c1dc8e5f0a961d6c4988951119a1e423e5c7cb00111e4667c87a08a9737d453c43b99cbe0ef416c8311150e0c0c50e875712622544436830f13c60ee405a82d105a6152c53f839706421ec43d98a85151229f43c887571262254443680b505a6073453f868b0ffa2a043078e1f0cc91ff63ab893112a221b405a82d105a609944668939125224244938933128a218c4a181eb1a2e33d43c489c512ee16941c68e2510fe250471447918f622a143c481cd0d160e5c4e289ad0dce39fc63b8a8087730ef41888a87061e278c1818a1d07720ecc16c854b14fe1a2c53c879103d6392454087fd1cbd39ae714827b1282216a733c93112a221b449c892912120b4c3298e61815e393e20b851a8ffb0e5c3d887b3150a2a243fe8a7c9c931a2c219860f0cce073472747fd8eae24e44948909124e24cc4a28863128627144bb89ad1a2e32b40ef8b4f0f2a38943618e2912821ff442d805b04f6130c38d4e298d8639aa712c9c512ee38a2656cc250ead1e467328a8b195a2a1437389791506184436786b1045e1d1c26a8057021e399c19e454b877a0b641888a87060628743ab893112a2233443689391252249c499894512860c3c4f181eb0a96389405a82d305a209943c88e5f072e27144bb87b10f6639245428a8914fa1e5435d8e298e321c5c71484c906ba0d6c72ac27b0f9b01243e6885a8f23073405a86e71c922a2c3c8850d082e192c7304e4999f21e9a712ce251c8f2a143d88e5e9c7701241f987f3113724bc44d4e2594f20ef45858e5e9c47053c2b34cad8dce1ba45408a83086632b2585c2d906222a1c1818a1d0eae24c44a8886d127224a44938933128a250c1cb81eb138a25dc3d98a8914fa1aec5a786e70f2a38a438c871706ba0d6c26487f180921fc44a0885b04f623e6130825f059d152e1de82d906222a1c3ab893112a221b449c89291212249c499894511f20c3c4f183210cfe1a4410c8a81150a2c2c05a82d10a962a2c3c78e308a97140c1cb89c5135a1e243d98e7f1512152c32686bb082e391a585c691077a0c4458587bd14f219fc54083bd05b20c445438757127224a448489271266251447c843f072e2d3c373864f03be388a585c7b31cbd22661a2833a9047250444c464187be189a1dec3bd0c82208c1358287150a38945858a811c76397a585cb0b1cba2a2c71cc5c90f4138961de8e369047190471289e3016a0ef41e083c7068a0d8c0ae8a1d05be38dc543875b126624c449d894512a223cc431886d10460a941698e390332395271bc6930ed138961de864112f238941358287150a1dbc71b8e4916162a040b783c3164e2a0c1b183670c2e02ac737c2990ea138ee70f879e96172a1c53e87551262254446689391252242449389c512ee26b471d8a8b18c631a4213842516b62c2a71dc9c512ee26b43cf87a10dce169438d864f0c9a130c2128b5b0a1138de1de876f007a19044bc80af1c6e2a2c585854102f603fc71d83c28edf1a4c2a2876e9c4b00f41de8397064227144d683c1068a0d8c50e8b77150e0b843aa8933127224c44a2892912a2218c484886d054a0664112821b0cfe1a440e68a81150a31ee6318e8096ef1a4c7444b29830e072a593c03d01e9220e0ae83be877b397c3208b2918f6389453f8281076a395c54385030eaa24ec4798823126225444368939125224244938933128a218c7318a1d05c20a1c54283bd04d60e5c19089c512ee26b43c487b3151229f473789e30a9602d416982d104ca2c9c71c8161071a21fc441894111ca1fc44018b7700b61c6425a871c964f07343c48e850d160c844e289ad12f208840da8e8d1502199c33284310e062c9c73d4e8d9cfe1c6c32684bf082e11da737ca1d0d1625e401e80f500f60aa40cc82211d1607a4737801307fa10c4055847300a6137a745c18f031a0cea742c74f0c22185473dc2350675389663d8287150a09ac72b8a870eaa389472f4e6f964e39bc00b4e79807a151407e4e6998c6394616687929c4b24e4494892715121aec38c86e70f4e173c7284c7b8c8238943458e63143a39a41a283b718f539d65fe82d29cd338947318a1d0d1619044e2897712f20efc0ae8e57150e0b843aa8933126224ec4a2895111e6218c43688231c7208941118199037e073415282a905a604ac05a80b713c602440ba881100ae24bc24687f300920d6c5444e618cd22a02712c64114fe3894734834506c60edc50e8c7b951239d45438c7b0eaa24cc498894512a2218c43682a51cc206640e6822505a600f405a89e29ceb1eb472d4e6994fe389432083bf02ba395c5438755127623cc4118e39044a066472f8933128a23e43d88e7b1509395e3d68e5e9c4b190421f89c512ee25e433f86930d222a045438a850eaa24cc498894512a223e44a18863119a38941a2836306ce0edc1b28a1d151231ec02b86bb054e0a9424686270f0e)) (q (ReplayFast.packedGroup 6 0x2b3a76dc027004a0b1276cc61f1daf0a4c3a84ed58e4a1cbc3574ed38eee3b463b98a4a9d9f18743a84ecd8a123b2e68882d29d930fec2384ec78c32198a762c2930ea2062c1604ec385860b2414981c69d830b8c17289d89d7f1aec55f4ebd816a279a75dc4fd028213da756c5911d593ae63ba8eb78eee28ea75ac8b50ade24fa758c3d307fe3ac2755c011052a3aaa759c027004a0b22758c6af1d261b92757c6451d1f061c7474ead8aae164c74980569d570274754c2c50586095c0e34ea7890e12142ab840f09ed3a9629c8ea38cf61db2750c2ef1d3f06a41524e9d86fa0b8c1d04e9b8c22100c74cc48707b93a5e29c8e958d0e1db2749c6af049e1ada748c16505f60e9a747c24b03893a361be82e303b20b3c742cc3d07413a0617181d903ee33d401c4b29834e18a24adc61912b526764ca8016930325f400b495192f2005a4a2c971002d25064ce8016927f261400b492f9332005a494c9a1002d246e4c88016922325d400b48f392d2005a472c961002d236e4c6801691b3262400b48d592ca005a45cc96d002d22d64c08016914b257400b489592b2005a442c0271651010e0118042807f008c01f40418046010201cc05d007100de02e80368077017401d4039805600e201bc02b006d00ee015803a809322140244009910a002242fc88510bd210e44288428fdb22143f6405b91ca016a3fac91b0fe91f5648d87d48fa7246c3e94893923622923f5c91b0fd51f3e49787ce907f24bc41f4817925e205a408c92f10211fa649787e890f3250448848459282236a41ec941116920e64a0883c901f25044074837927e2112403c945100d01ae4a2806a906b251446c4825928a21e2401c95110051fe64a887f89003224c400480b912620921e7c8f3079d202647988d4830724a40c144bd917212f21e7c895079d060e41c8182900f20dc0c14803906a060a035c80900d52006405806a8ff3201c035405b9006016a3fac80100b501263fc80488fe71fcc02447d58fea0122004c7d500111f4e3e980088f9f1f3c0044e7f8dd239fa5adc02d16b52bde0178af6908318444204cb985e232e23b7c3150edd39ee3448c149cf30c5473c40b9805a02e213ec06104f9059e02f816682d3017c0b44091803a024213dc06104f506b600f81ac835f007c0d741e1805e0782214c031085110b6018842c885700c421543f580420fd21f9c02107e5133603184cc96db186c5b64039803600e201bc01b006d134603184d0899f018c267403b803600ea047c01d011d39de3438d2e9653092c5944e6d860e3242731c3031cc5258e0148962915f00a4457441180521042053c025014d02a601280a881570094055440d80521032056c0250159104e0148412881f00a42074415805210520e5c0270395071e01381c68393009c0e441c5804e07126f4c49d1bd10dce01483729cd71a243b64e67836606f411a4e6584920a32723c16505e20e8a714c1430b46389602a83789bdf00f407e4c8199ea278a5e3c03d08ed0ee61dc83911cbd2c2e16f8b3e938b0f4433349ad83fe11ca49bc03d01fd24d60e684170ccd249e0df8224919b1a942b24865926e2192436c1bf0c7d218e0fd866490831b54357849d0c791e460a9833c8a971b443698056877339745458b0b0a962a1c420830f0606278c50e8d6d1262254446683b914fa24243c88a788773152c54383b914ca2a2c420830f13c60c0c50e8d6d12622544466886d05b22c2c1cb8321138a26b46fb8bc690832c2c2a58a870772391c50e82e10eae24cc49c8931128a24a44a88863124e21b44208a7d121229e449a826b050239b46a2871b0e3212fc54486b912f21aec53f8a8302e618441e1834506ce0a9402b81990b9218242548644926b25e41e083c7068a05ec15289e30082066405a8e77043524262e287a09083152c5438e47143a0b843ab8935126e23b45858c810d7221045428287078e05746f787a30e92169425f85e290830ee4532854b150e2c2c7128a8919021ae47238a1d05c21d5c499894510c60d14152819906ca25e41b380570baa24e4494890910821aec53c8a7f150638a430886af093a1912712c3c1078609ac143815d1c4a2a12640c3b914ca152c5438e47143a0b843ab8935126e23b449c8929124e2c2c6408a8515061bfc3cf4c818996335438b826b0dce0f1c3d1815d1901391e585836315fa051c1e14e2589961d5449c8935125224dc49388ed0e36178c37385a50f452c2e5858e4687ef112c22683cd07ed09a61348267059d2c2e72e8b0a9b57021c1ae82a69617152c54383b914ca36ac18789e3060628746b6893112a2233443682d9072e0c844e289ad15161ecc53e8b0b178f29e405a82d105a6099471285ad178d3896286841b178d2c2e1dc8a650f6629f42658dab061e152c2a78a89150e278c1818a1d1ada24e44948909124e24cc4a2886305b20e5c0f589c512ee2c2c7328e250e361c5c3d3824115061c0c5408e671a2e077c7354dab951236ac72d47f7809223943fb4e57995e24926d5c54b150e0ee453287b3151229f43aa8939125224244208a791b5638a63738a830e062e3c5404dab8a962a1c1dc8a650f4e16946d58d329083152c54383b914ca29f43aa8935126e23b449c89291212249c499894510c6132c0f589c512ee38943d386e70e2e1c6c35d86c30d82) (ReplayFast.packedGroup 6 0x107c01a8c9f11a6235c60e880b10ee07dc069839d05a9428e346847895eb10942138af4a143045c2b2509f81162324274509d87a210f284dc5ad1de5426605a89f6966b2cd4437509794c60df45255095867a09341a14c7b9a7a37cc0ec88f706aa2df45818c7aa127298c50a909186963a32847c717211b2eec3ab508b838218fa844c1a920fd416e82d8626a10f1d440388297002d42166238922a1070d640af83a6a10341a43fd507f9b8e18a2753cea70ac941f63bb8b2114792c1e0d18b069ec3185c7b0507b8a3e13da83cc9030e3141de1a785751f2141d61828c90a0e71eb43fe50718f662422837c61920db186c48d506b896e2bca834c2d104ca0b4a833c4190a15419603e82a6984313ec27e81431841418e345803d08e93b9e3a78ee69ecb0bdc7b250618dfa199282fc0250052140282ecc850a31416e1ef84f69aef102c6bb5059850a0f1282bc06d014d41561428748a0a7022c6b68b5d96ba0a9a828cc510a11413e04287cea09b034c825c80b11ad412635d8716a0131fdc804498785e2261a823cdf909fa1654822c45120870f4420748058b1613ea2dcc8050b71410626e860c9f0314fc7c0503f9b2a1c5a81ec1a903e93e3603180610e3527367c681a9139940ee1f58444a073248c38b5037806200b42855035809222fa587c2a9161e1fba819c5330b163ee2818c6750ed93f7617d8fdca05f2c4435e871ca05b0bec0b283a4a0571afc38c502983a6193a813c3d3093a103a812c56120473f8427f4fcd8ce23f324a7c539129d408620f8444a03f1fa43f9501d874e406e3f088f4a00f401c22250198992125c38b4f8583323e1280bc163025a178280ac07b09fd404e29084f6a023149427d4fe59fca05a274ac5451d29403e3608716a01b18fc32286870819402e63682a69df3018c77c500992261b22803cca111513e561788f94a00b14c43b6500386263a8e2a28ea2a003132c38d4f2d868e3cb27ffc41707b93ff629c8fb89ff737e47f085609fd33fa42af4ff98d9e18f27fbc81101213fd674786b49fe715f404684e69e2b17842ef816709923c527f8c3471c8d3fbe2658d290252178a7f6c61f0ea13fae0a980789fd3054c2b24fe782ce3f963fa88329fc7178c24885e09fc304cc03780a69ea300d42258f5108993c76018802b1e3a26aa60fcf5f15e5205e5988816869b0d3460f4fdf8d8e2ca27eec37f1fa93f6e2498b129fb307645f94fd78936136a7eac34b1fa705941d14fd187d611327e7cd2915b938862bd8e209f9b183c637406980d204227e5c4c10836112a7e4c5ad15e523762c387d511b92e365c682a69f8f0b7c4ec4fc590ce32cc2224f478afe3d1a7e1c0670a113f0630886449f7f13042f14fbd8a4614f44f24001803a006c00080d09f7710243234fb9881213da7dbc19b16113ed620184f69f673e841908ed29f631dac7d7c6870a913eb625c85069f471fec7d18af29f571fec5798f5f19ee13941f883e90fde020c3e54fa98cee317a7d3c3ef1b153e963fd8af31ebe33dc044807f1f471fbc1f287ca9f431dec5714f9f9ebe2e42643c86918822f744338cb3011600d41f78b3d190e0b2a7cec7fb15e61ffc3e787ef1ebe0f927cdc18d04653e6642681f29f2f00e40fa4f95868e3dda7c9c5451f013e4646484e683db07b43284f8f8a5e10cc28c4f8d80ba01840fc4f8b84c6099c0f94f898eb224cc5e787fb0ffe2bcc3f78f5f07ca1f3c7c3c08519ed0f961f284e4902f0b44134881701713e161ef86449f0714b478d4f818d0e1d9a7bfc08b1efb25f44b087fd86261ff27bdc5451e353de629684789eef022c7238f7598a60a9a7b9c61f045a1ac27b8c08d054d3dbe0a683c49edb184436b86449ed700d42264f698c1e19b431f4f678d7a132438b4f6583522faa7b1c1a90c5d3d8637e86629ebf15f42bc8b1097fb2ff47504f5d97920aa27adc2f513153d660c386449eaf15e47a34f55815e2dd27a9c6cb009224527a8c3cd08593d3e78387569e9b148c3b34f4b835234fe6238c4d0c5634fc1544f4983ae074c57a4f47898a177a7a2c6430c7a09640e24f4392e6136a7a0c27907413cfe44f88969e7b09e47484f3b84f21c6a79ccad1099629c2795c66f0d023cac2658ac89e6f32242724f3587be06644284f3383ca00540c28b709e63022c2b584e69e5f1a0431f4f2d84f20bbc1d04f2b8cde1a1c5374f2986261dc2793c60f0cde198a792c27919a93c8e20183dc9e43183c31e4f1f8cea1da2091c53d02453c76265844a9e3719ec3b34f1980c6017c2f14e8d84f23a32004c3f500122272091c3130ed5041e0348123020d205e40b87fe9e2f059c78ac7d510653c4e00488a69e2315e4787c3f109c93c3649c8c2383b2308a785ca7d1e1329ec2d38a789317022c4c54f079e0e0bf417989f89e0f27f417b8a189e0b1d64781c2eb05c227e2750c3471d4116d67818f05153e16d45474f058b5616bc5464f0395762a742d38aac9e0313f477fc3d10a313bf61be834b07413bee1188e2a9df313242618b129def142405a89ee9deb02941b782c29de702d42864ef185da0bac4ec4eef860200d40fc4eed957615bc5564eeb8462152c3584ee98a961aba773c6b71d2608ca772c77714853b8e4f88dcf13b13b863ba8aa49d7f3afc5684e0f804e383a76fc4cb006a112a76eca151992)))) (q (q (q (ReplayFast.packedGroup 6 0x25c41aa82a710ca251c86a85690aea15ec45a89850b7e15840a78c4898cb1d3c7078989059642ec4bc897507de31944348bdd219a437616590bb12f2003c006800b09da15a42ba857b116a26142df85610a52053c28b50cd92ea1d3c7078989059642ec4bc800f001a002c04589610a621db4189831512e2235474fc3551a4931963a78e0f13120b2c85d8979001e00340058c6501162584298876d06260c544b888d51a270d5474f4c658e9e383c4c482cb217625e41f78023001e00340058027054e0aa41aa81a9128a25946058311044a261413582870af6267427686bb1a250b2e007800d001625f46328941219a43ac4bc90cb11e643b4472808b21ee262487389950f6a0b2c3b387690a7e25d41f7909f09d20d54465894510d60c4486e82a88597022c007800d001619d4346868f11b625d446a81a905960aa287bc00d0016003c86588f318ca43ac4bc90ed11ca022c4be90cd0e9e00a401386430d0e19bc344897511b6235401a841f016a327c82580d08597107c01a808b10ce21844348cb319422f74620844b132e139c16584bf0b4a15a40ae90ef8c121d7c30250e7801a002c00790cb11e63194875897921da23944a090cd21ce43bc84f83ef122214fc3b390f38f564342873c00b001a003c4a086bb219623cc63290eb12f243b447290cd21ce43be005800f001a250486588f3069e22e46328355128a1dcc4d085c9218d439e007800d0016427c1f789110d26439a876c00d0016003c86588f318ca43ac4bc90cd12820094011854321da0c4c4b8835521de1d9c87a899d21e6057407b815702aa1e8486850f58d02436c4c450f398ca150c877876712fa43b4006800b001e432c4798941062625c41aa831511aa433413c83a71116219448382a503522624343866f12ea236c878c41f199143be006800b001e432c479894121da0c4c4b88355062a235463290cd0e9e1eac3da876113422674707838313121aec83f50ed98ca150c012802302e203fa74ec2791d3943ae29a8e02a1d31ddc4a050cb8016003400790cb12814336005800d001e250486682d900160034007894118ca0b7c4b08b7921a1439e6f988d4a0ff06a413c907f11160e82872c37b167d3196007800d001631944a050e381fe052407d50e1839a31da79bc3ef1e6e34a286fc16511862e4286ec1a911a943064678cf49bbb0fbc0d48ddc9d671c0c3cf4c659d6615a44c2897d0096003c006804f0016168c70185390a7a25d447290c1131231942d285af1342003c006800b0eee246c45c8ca70522267447986bb0996431c4b890d982ca352e1aa85e51a961e1a863c391216b1eb43d04c6592fa261475985690096013c2cf85a31c0614e4007800b001a14f44728c6512ea008c01390b511b6107c86386e70ee61ddc4cb89a11172234c46b829116ae21dc479865105be02d40e681d905a225941bd82210ec61e7a863c41f0c9a242c4048ef2a16b43443a7800f216a10dc3314c6592ea43044c4874f009a003c006804f00161d7c6328675133a1b9435d84cb218e34a44778d950e2e246c3b987770dce1ac44d088b906661e7a863c00f009e16942d789a10f3a1e8438190c698cb26244ba800f001a002c46d841f21b21a3c4ce86bb09961dcc4d087e30b4a1e743738c64a1b31a6486885cf001e013c65387a1218f122c862c1510acd43063a78029001e003400580270c86191433786890d021d7c35c88db11aa267420f80350996112c65988ad11de249469487170b4a16bc373879d134142f63a78029004e190c862868113293ace6f28979001600340078941130a15ec4be874f0052009c8638971218242f44b08eb311e60b6c1aa90d9132a43744c486810c854376007800d0016436c3b48767062a151446a897503520fbc1528bd597aa139286dc00f001a002c347868d11aa34944ba50d986aa25e42bd90db21b2262286dc9790af61d3c007804f004e403486286b9124630343c350d98d764362759c04d00960a4418683751d6543664ae895900320d543c38947118a41fc27384e521af2cc40d581a3011a42fe1f883e9161142f62bd800f001a002c05a8165217e232c5c88777217943163a78029001e0034027800b004e403432186870d721a244ba8cd504f22352860c00b001a003c4a08de512f226142bd90c712e243544a388c5004a008c3bb8775117222d414890c1218a23cc5c8896101ea1d8c07b50d58e9e00a4007800d0016009c3bb88b9052223cc1aa87730f0e268435c87a90c8a267435d8988a18f002c006800f1282431c869c7ad21a31dcc4d050cf8d721aec3228988a18f002c006800f1282431c866c96921970a44864c77712d9431e4c28de512f2002c006800f1282431c2bd897d053a0a6c193877313421e8486485a506262cdc47250c99bca25e44be802500461e842d28157166e43244b050c78af625f40128023001e003400590c711e60a6c3b989a107221e842d28157166e258418990c982de03d2863c3071d6543160ab90c3829e1582860c147029a158285fc2e5001e0034005880b10ee033c168808b06fa42f64b48291117142ee2918e02a173406c1d150b7931a42d638189908bdf05f42f7814b0f4142ce36390b186ae1e1a857c51f09f542b636b86d500ad42ae05182c2a153014c02886e2a14f0d1416347dd8fba142a852c1d9016a) (ReplayFast.packedGroup 6 0xb6c14e800f001a002c3b58767062e43d43448693133a26246d88974990f022c643513d81a23314169513b83b2107c63b513985a644c658188e8a25b1edc3468770a2430794332511f83ca19aa868d0ed134143260d28b109bcb1d6467dccfb0a1521f66f28984809f21f402790d090fb003c006800b12810d861b087d510f942de5ad8508809f013c005800d001e2504007800d00161dd42e788b48b3721dc169404f809e166c3d34d09884e19322cdc00f001a002c4a083912191013e0278969001e0034005911f125e0e4c85b897d0b361e842d282cb004a003c006800b004e448416283051a122392894cb0305a5166e2cd8968a16f25a41c985d10b361e821afc7d510fa0d7a2cdc2cb004a009c16283b3058d013e007800d00160e4c02789810ba225044c891030596003c006800b0eee22e408e912d0acd013e89583930096013c85b91312252166c89bc5cf0f4144a6006800f001644a44a051358b9e157a894c00f001a002c3bb88b9225244ce2e78e26a2630b2c025800f001a013c00587951282168c3a8891b0d4e1dd42af88b4a25f04742b1912d8d560d0a85bd11f0dce380c85b800f001a002c49782e10eb624e45ab8d17225e258429d912ca25f24ec620893119422c0c006800f001624bc281898505c225744ac8019018a02d467a854d20d20b4c28585ad087e076457a87fb00fa1f9401d80d0a2570e4c3d98e38a253002c007800d2205447e1c9800f001a002c3d687a10b4a17440ab814d12fa44a44728cf511a6235c5ab8877016a1eb43738023001e00340058027223e23cc16f82d3039a44ac4b28c170622088446d8693225b193420f8974a257076485b5129804a008c18980f4a24f022c83b511f85960094013911ea24b0ed410d512383b20bac656512185960b641708edb12d1447e18382c4a23b0d8c19d511b86f616943d3511985f2414a639c6ef18e5445e1d281270741442e247849109c943e687c83a30252049427350f9825e04ac2734f158a5e145a19ac27104d21c62165c00f001a002c884899d059624bc4ae80191282442c3bb88b9052223cc17090f9126624c449d8c0d194223c419a89851bca1e1c3b9877506ba0d6c1aa89a1116a25141c891170f4e16942e5897d19ea3c5288bc00b001a003c4a08335130a0b2c4979109133a1ddc45c829111e60b8487c8933181a3794885878706b60d744988b03127236544ac80190dce1c6438b88f91df10cd6007800d00160b2c49789410eee22e414888f305c243e44998c4d181a311c885874f0052009c88789790ee61dd44d088b51236170488b897106aa0a9c3c384e30ad2189c2b0855f13120cd432286a10f4d445e1c887b3222b17043d051138b4e34a2888c4cb0bc9443e007800d001600a401284ff0b164412886c085054d442e007800d001644244ce874f219f00a401390cea213003c006800b12824344007800d001625048848777072a22e2884c00b001a003c4a08775220f22d448d86ff0b9e1e9a6f2c00f001a002c2b4857b1bca2542882c94122071dd445a510187060b3a87fc79d21fb05643cf50fb8552189427650f9801e003400582cb21ef1d6449750ed801e00340059072a1d70d544a050e78352337e66f8756a1bb05640a9833ea1b702bc0ae80f4a1ab05941d1888b1876346a869c529219b1ee462750cb801e003400590e885970b2c865896892db43a44b650738ee625027bfced312810b2e007800d00160b2c4a04c878352321c1544f7d851a08927b1c5311ebb0c543b54c6584f207ca5c1c279170307640f942cb859642ec4bc8503001e00340058b811706319448886870d261a344c488d5133a06a43b986bb0c5226846f9890106aa21ac4a282a90f5a3dfa632d0cd17062e0416590bb12f20094011907313123d743b090f3130a15ec632808b21c625827aec2cb217625e4839898907de43345c18b810a06003c006800b0ed63d8c1aa89451efa0c4404588d518ca06a43c28f5d0c5d3d8e16590bb12f241cc4c483ef17062e04007800d0016436c4ce86bb21a619f446a8deb835237ac7b150d3801e0034005899d059642ec4bc907313120fbc21f8b810d3236c418a88ff11ca2f7404590dca0e710fc8668b810cde41cc4c282cb001e171c21c8512a17b02fc18b5073801e00340058b810d02267433788db0e9e009c02782cb2176403435c84cb21a642f438b9073128a1ba43d689a0a1a7003c006800b17021a044ce82cb217625e42bd874f004e013c80686b9124624ac60688f10f0e1ddc69483550ee622e42d28945218e2682866cb8317020b2c85d8979001e0034005852d0ebe14c4294897511ca2614045857b18ca2624337868111b626742659073124a231427350738e9e003c013804f059642ec80686b90e2e1b9c37489a11c1f17443ce4c65801e003400583ef09da231c4658b4110d60aa40d489650d1e36c44ce4b8397060b64165800f001a002c3b58c6512c20b6c4a2907321a13196007800d00160bc4869894497070b2c007800d00162e0a5c0c2cb001e00340058b8105b21db45c1c53105be23925c0c74f1c1e262416590bb12f200a4011800f001a002c632852d08ea1d9c3b684170866236c5c1808b12c20c5418988d512e206a41aa81d917020a925c1c00f001a002c8668b8311a9433616590bb12f2003c006800b0622)) (q (ReplayFast.packedGroup 6 0x1d6449e87e1127623c449c8cb3126631344ae895907361f9c1f28af2873713844ae8959101e0e6c7df87d921d90e6e0b1839b01220a9a876c80f09c2003c006800b21da024487582a6a1db011c1a982a7074e04b4888827c98730a7402781eb0632002c007800d219622e43f5837b1d6a2584165804d009600940118c39015e03d47abc1471fb530e6005800f001a1fac1bd80b912fa1064497804f12e20b6c3ac893119422c0c16981d9131a14242d2896d8f421e9c38087c48fd710644c2800f001a002c497804f12e20b6c3ac893d0fc224c45818eb512c20a74012802305a202bc4b687eb03d60c6407a881982ba052c0a3881892db0d4c0b18c388fd7013c4b884e1001e003400590eb017225f4027897105b610644c2875912622c0c16880b7127a1f8449c8cb31266313475a895d12b20a9c1d088f90122203440987fb0fd60f9601b8fca8173003c006800b12da003c006800b1d6a25847ab8531009e25c420c898507ca25e414e804d009643b40a88153028e047445a856b01720e0c4d087a10f4e0de4165804d001a0cec11a90f38dfe1f1205cc00f001a002c75a89611eae14c4497804f083202fc1f2897912e20b6c4c28f87053a009401180f5063207ac3ac8933189a3dc449e87e1127623c44988b03127232cc5e7852f12ea140c16880b9059d43b6027897105b63ad44b08419017e0f944bc800f001a002c7ab8531125e26143ac8933189a3dc449e87e1127623c44988b03127232cc5e7852f12ea140c14e8025004643cc1bd8159072a052c16882cf134203d418c877903d622d42b085691f0e02e68768351017143ce14e804f11253d5e75a8961017e008c01280f70296013c005800f001a051c14e896d11270b2c026804b1fb52066027897105b60b2c007800d00160e8c5f683452205205629284fc888f19e4332442da03e00da1f2c5251c0502e64ae8959003202e440a88191ebe2c443f58893098a3d5c1f583e5006e1f2c22381dd096e10b2876c04f12e20b6c1d085031d6a258414e80250046003c006800b015e03dc07a85310a5e149418c892f12ea25e40f587591f0e24cc49880b9189a2c0c40a82a5059e20e411e81811f4e06ba20cc00b001e003420c89811d6a25842958025004605c405f80f6909321240f050c986f638e220cc41921da26843d5800f001a002c4a087770eea22e445a85c120d70e543d04fd186aa0e82418c157105f05543d04419a0d625e42ea8eb512c2013c4b882db001e0034005892f21e615044ba875b126624c449e8c4d16061f847b88fd1070223e41d28169105e20c43f484189fa3013c4b882db20d625e4007800d001624bc75a896121e615043ad8933189a3dc44988ca1127232cc4ba895d12b23f443f38af30836141c28584b3016e111422583eb07c200dc8649143a1d60a92864c95d12b200647dbc1a51f6d3f46027897105b641ac4bc800f001a002c4978eb512c243cc2a0875b126631347b88931194224e4659897512ba256400c84190fca1fa43fd841b0a0e142c25980b7088a0fac1f087f30f960d440cf82a49ee30d4c7b844198eb624cc5e7800f001a002c875875b126624e46268cb3054e0a94042895d12b2006420c87cb0336067c01b8fd08833257400c83e10832139422284490922432401b4c398eb230e41d14fd19622442c7e8514182ba03da879c00f001a002c879892e97db0b6c1be8beca1e7013c4b882db0eb224c45818eb512c20a74026804b004a008c1bc910f21e603da887c04f12e20b6c165800f001a002c057814f05a205541be9103867a22e2879ceb502e22582835ceb512c2003c006800b0a6e250482f858b2205419e33e876c9d6b3ad44c2910f0ad2002c007800d009e25c416d90f3125e25048298951228225f405a835512ba256400c8d6d126624c46268b0319424194152906905a6060482f850b19ea14cc835897520ce1f2a8a0c029004a147c27c510f80160034007804f12e20b6c879892f221e34844bc505386aa414a887ceb5221e26127edc37906793ad6007800d00162504007800d001643cc497804f12e235b449e87e1127623c44998c4d181a05942ea82db053a0b2c026804b06aa36ac1bc82a51c8e324c1bd837d070222e419e8fdb023a3ad27edc16512ba256400c8d070f0e17942598fdaa1e7013c4b882db001e003400590f3130a25048a09147070625448a189a0a28f0d54045857b1f21450e027897122820e04005800d001e25041aa90f3130a059416d8e03217614e44be8975228623b443e85e50bc2132c2d291459236329c4ca4fbf8b5a3efa8a1c0b512ba256400c886510e2328c83282a505a6419c0c087cb1f922bcc20d8ef2a283013c4b8800b001a003c4a0835521e626140b282db1eee0e8c4a8888b217621c459f897ca1e743cc4be80b5009e25c416d800f001a002c4a08355228214d429f897912ea32ee045909f054e21844348ca1188232ea8a0c04f12e2002c006800f12820d5416d8025228215a44648951100a440a464c08b11922e428a0c04f12e20d54879897d016a0b6c01480250a0225e40458ceb054e169443088691606310416880cf070605744d087ab0c0d43d63b587670d120c5a879c5291c0625e4027897100160034007894106aa14a406282db01160a9c4338b4121e643d289fc6bb0f0d43d6027897106aa) (ReplayFast.packedGroup 6 0x1f64027897112fa2604294852d130a25d44a081650fd60e8a4bec00f001600344be88db009625a41658025004e0b1418688e50616235420c87d9009e25c45c389850a7e42944ba4b87801e002c006897d11b6012c4b482cb004a009c162830b11aa07643ec830d11ca02d416a88711c0525f6007800b001a012c4b482cb004a009c162830d11ca0c2c46a84190eca1d8c3ec802910a21c044c48b8712fa02d461c8dbd130a14d429f897912ea0fbc75a82d5039a10dc3344eb5806a21bc4398875179e32cc620880909ca3dac06985090ad212fc5d2c15d174936f63ec841905960094013804b12d20b145c3897d001e002c006830d11ca02d43b18c391b7a380e44582c7068a013c7e9897098730dec6084b87801e002c006804b12d20b2c0128027058a0c3447282c7068a10643b187d9009e25c4294852d130a25d44a081650fd630444ccc37b0745212602589690596009401382c68833012c4b4804f12e20b2c0148025001e0034005802708320dec1c189a110920b1c1a2894110fa26643c388790d7226247e0891a9333212402589690016003c006804f12e210641658025004e0b1c4a0887d130a0d14162838313420dec3ec89471296253461d88f10fc21d644cc830b061a23544728e9102ca09e42f089950b4a1ea43d04879868a003c006800b227e1dd488389949093013c4b8841907062684005800f001a21243d78941133a003c006800b10f21aec449d0cf123618444c44879801e00340058847125e1f643ac8933181a24e45ab804b12d20b2c0128027058e0d146ca804f12e20e0c4d0838106f625744ac80190f0e17242b487a71236417c373870312f2423c38c88db0b0a160c13b864d162212c457948498832013c4b8838321922682423c04f12e20e0c4d087ab2191106620c87d9809625a416582d91db510660258969009e25c41658025001e003400580270fb221bc439887110ee311c5e78b57111624f43ac8999058a0b1c185830d068a235447283a3074209b413c827302ca057c4ca898508321ed462b88db109226243288879108e254243cc95d12b20064328864f09722bcc58883f10c4e126427248498d021d9a423c00f0016003462b88db217625f420f87670d1a24423ecc00f001a002c3ec888b187643dc3ec82cf05a202bc0258969009e25c41658025001e00340058027058a0c2c18688d511ca076405a898d13022e1c4ba884718924412423c00f001a002c4c281650fd6250240cc4e30bc91fae4c2888f11e2003c006800b10fa17842f287730b4a132c8a289a08fb30b3c0258969009e25c41658025001e003400580270fb2266420c82c5058e261418683451fa623923ecc2d1015e012c4b4804f12e20b2c0128023001e00340058027058e0d141d1815d01ee1d744728933016a031c0b28bcf1c0625e44a089850016003c00689810842312445a44218aea139a20cc04b12d2013c4b882cb004a003c006800b004e0b14163830b068a23541d081d904f226344ca839b8f6a315a025d0d1001e003400590cb11720e5402540b984f24002025c04f053a002c007800d219622e405c839b1d6a25840128023083203dc02580f48833002c007800d219622e4027829d029e224a025c2cb009a012c3b187a102a63f6a1cdc2cb009a012c0a58f568173002c007800d219622e475a8961009e25c416d829d059601340258025004624bc3ac8931127a2c0c3f080b907360dec20c8f5701ed1066005800f001a013c4b8892f05b61d644988b03053a01340258379221d0e6e75a8961009e25c416d802500460b44057881901ed042e0579140817302e44be8419130a003c006800b125e013c4b882db0eb224ec478893119422c0c75a8961053a0e6c4bc810b03d60c6421087d90702075416747d9809e25c416d80b912fa10644c28759126631346ef8f7112622c0c49d88f1179e002c007800d219622e44ae895900322bcc7c48f5f1622074488582cf05a61f642ef4421804a008c2d68e1921b61422085c00f001a002c497804f12e20b6c3ac893d0fc224c4581810b070223e487583a082172594027897105b602e44be8419130a003c006800b125e1d644998c4d073625e47b88931160624f43f0810b05a20b3c05b86c9084206048a144218eb224c4650895d12b200647c485ad0a0e2bd4210884703c11b261a882a5047a0e82085c0b908320e6c2a3843f009e25c416d897d130a003c006800b125e1d644bc8931127623c4650893916ae432c45c895d12b200641bd810b016e0b343ec8507082e1fac46d8af5084e2bcc43c86c90f3e1b9c68b46c9930a003c006800b125e25c43ac8933189a30345e789410f8a0d542bd870d054a1e1c27281a3033e125c36447eb930a00a4011800f001a002c33f8473097e177c2bd89408fb30dec3ac893916ae0b2c026800f001a002c2d285a70a0a22d4328898d0f4e1c0c08e82350685042e027897105b602e44be8419130a1d644998c4d1ee224c4581893d0fc232845e7895d12b2006416985090a16169c7e485ad10521ffc0858b9507ca1f6427283cd15ee10aa3ecc95d003217647af835119260a921f2c08510010e6e0278971017225f420c8985001e0034005892f05b61d644988b0319423ad44b0895d12b214ec4ba87eb070230e41cd8003016e0b4c284850b0b5a107c42487fe8737))) (q (q (ReplayFast.packedGroup 6 0x46de35f87eea36b0b8c0ec864f121a21dc88051b387ae10e28d8cf5f0fcd46be35c8b52a35b04a41d147cd8f9a09f248bc9170fdd3ac62018eb0a3571c2435851a98b060fac27244eb87be13aa7e9c2711fa5469e36182770e31469657b8650a34701ec07a51a18cde1da28cfc2e501160d5459a918ea33b1f5c47385ba9f5b12ec7d64c99806a0bec64c4bb187be2ec28cdc19903e9466605482c6a32f0a441635195896612ec38b5193890e157a8c8c279074d463e1c18b3ea31b2c0c59f518b87de46121ecc3d9087146261ec843ca30f09041d051858eaa460e5af862aa3030dec723517f823e0d028bec3cd199145ee1ae8beaa2f313dc27f80970a9945de1aa82a6a2eb049481ad035099d45ce35d8cc10c4d45c63f08f3ca2df0f54209516d823e1592842c4cb07de1c5c8428626a2d715ec4c1516987aa103a8b3c3550549459662388cea2c70f5476d51619d1607928afc60f0ea1073e13781cf03ed1bc61c586f10f25457618780fca2b7028c27d515988ee427423c50d7850e1d127cbc67321ad06764988b0305a602dc05a893916ae3074327841f04d22bd43fd819d0fca3e5a804cc0d179e15ec2728b31011a40243c3515784621ad28a7c2c5058204fc8a7515585220b048a9c36906d6015a8a8c2930c2a0b14160863f0c8604fc255914f84b6015a8a6c7d7123d452e185830d007d45261b38117028945162e6811b0ac1450e29184f6a25f12b40a18056a2230a44855510f89b214cc3014cd38d8a334a884c4310ccd441e1c987a0a20b217413d51038f5a305a87bcafb02ae2e9a876c293052a005a875ca611c12292286dc2950c2e0a4c00b82911dce12841e983d70cc619ac0f28bd321af19e437250d589061ad2868c021003e18ba867cc4d181a2f3c1798355130a2cc45f584191ee24026122897d092e4022865c08d215a322427350c985b60b3a85dc4c90af22622856c1630afa1782853d05f059e0b440ec80b513d9421e4fc8a27145628647468a16a0bf2cec5494fdb88ca258a7e9c277162525660d589589f830f34283400b801642b2610c00b18413e7e00590869dd7002c7754efb80163bea774c00b1dd13ab60058eac8dbf002c36f4e2b801638aa2a5c00b0a95384e0058e1296d3002c5b44b7380162dca02bc00b00ad2c960058b24855b022c0b282ad01aa3e7c3f3803a9f17050c09b833e98f70b7463d4f57a1ae139a76dc4ab081d3ad629d80a69c07311c3134dbd9ece1fba5edc53b01ed005e0058016974b12742444ba384a60a325c3c2ff21a92c261258232960f04e41e249a185c22faa4cac6170e0619aa4c8c2c3058e0c2c0e3498d8b5e360a4c4c5af0bbd26161aa878692fb0fc41f48b0692f3142c25b850892eb075c7c5864e92e314245d280ce92d3069c0ce8b0892cb02d406749618a7e3c6a45ac08b1169257634787708be717cc238495986b62faa45ac3ef17b62e8a449c53f0ecd0ab61a881ab0559224620f887d8b4e141a43cc5cd0a2d212621c851c84e709cc0d381f2908f3654677481987860efc39e87bc8fb312fc23944d182ca033a20cc77f1b150b2e29a87ab0ed5057e2d38508818f1eb43b4404f8af61392026c7a70e4a1e82025c9030e35009e132802680530604152402784be0e82005c00b22122652012cb031675008e25884d080332f3c59e400f926600366238db08017008c4c2800f001a002c026892f009e25c440c84190fb2012c4b482cb0052009401382c5058e1d741a28933127224c449e8c4719662c0c3f082d107420e8c13c89650612239405a80c91302147c293897912ea00644c68bd313120fbc5c487150899006620c87d9001e0034005804d125e013c4b8875d12662f3c0118985009625a440c893116060b441658025004e0b141638345127a1f841d0827912ca0c2447280b51302147c4bc83a3018e149c4ba80b102be09dc16781dd001e0034005804d125e1f644ae8959003233dc274849507c22c22011c00f001a002c026892f009e25c440c87d9009625a40128023004e2ba4498893d16061f84424834507420e8c135827902ba05944b28961061203d410d80af039a0b5240cc04b12d20b2c0128027214e264440c8995009e25c41c189a106f600a401386ff0f3e1ebc42389890d9e3f02423c00b001e00340278971070626840258969009a24bc4a08ae9126630341bd82cb004a009c163887d10f12066007800d00160134497804f12e20df445c894115d224cc606838313420dec40c85690eea246c45a887d0b921e9c165912e9033003c006800b0f0e44fc449404d88321f640258969009e25c41658025001e00340058027058a0b1c185830d0ec60d1446a88e5009a267413c881906f60e0c42389a1130a05944a087a1074e21f42d288909033003c006800b009a267402589690596009401382c5061a239418588d5058e0d1420c87d9009e25c44be8981217614a42968979130a25d40b2803509960e8c445888f103e22b447880d5103211324bec04f12e2003c006800b009625a41658025004e0b1418588d5009a267413c830d11ca0b1c1a287d90fd702d474282d0809b434420c82cb004a009c0258969058a1d8c0278971009a003c006800b0fd60dec1be88b90f3e1e8437f823502a60d0a3f5c00f0016003402589690596009401382c5061a239416383450832) (ReplayFast.packedGroup 6 0xd43ae8c4301a14cc6128828aa65f14dc81784fa8c03174428e4547808603ec07a86010a8d4a962e192a4a65b0c3c0bd80f8a657063c0c4821ea6530a541498928a64f2cdc05a8d2d19d615ec2be857909a206ac1b0503ba21640ea992c3930f3d33ee67d8754a647027c161473d8e7a1cbc12e532186de0db402b531f8ac2157c08b931d890a015a98dc8fd1852151434c4c538742314c15253198f6e380298bc5230a254c5617682e713bd4c4e4f782ff14b54c46306814d0c054c3e29c868d1ba14c360da8642a6171b543378f270cca4a9c0c686b6a61309e4816530783660b02982c4370ccd4c0e33586650ce210da980c77d15194bfe546877515354bf61b3836500ad2c5e58b82cea30f1dd45464d41858235041634247848e461a0e8c2e303a2440297dc33704654be62a88eb8a5ef2adc2b58aa8a5eb0a94154862b0256125c3f952f3835618a412382a4a5e31de457152ef8b26164402b52ed81464bae09e84faa5d3095c0e552e79bbe2c42972c4ab095a13fa971c1c12116190c255914ea5c32df466452df83b22ac296ec6070c16129426e52db82860dd296cc25b04b20b2281ac5df202e40d296bc67b08e611bc2a2803ea5ab169469452d38ace4b460a78bb68f2305643c852cf87060e245308e6d149137b66f6862aa59b1074260844a90f70b740ec81a90c5623dc4808b7d16062154435864f0ca20b3c4ba81f3054a0aa425c823f073204ac3fd887aa5971d3c4ab52c989f613fc299840ea05f16542cb8056988b09e481689f5061a0e841a289d5136e266c0ec902f14920a441608199188a07ca817c3a1222e0b3c1a488731b2a2d5c328864f09721bb477c902f15e5349e3c98d270c9d4b1e2c88564a58b25043b98928a5874af4960cae3257f1dd455652bd8ee61de455552bb95b64ae63b98adca56f08cc35a502b84ee40aa958d2b10d5d4ad61be92b385ce35fa958c6b30c3e08ca957ca450efa2a9a956c14105854aae2048fb90c7a190c75d84ad04b2015a954c90b101216bc4cb495d86221edc4ae4feb8e9e055c7f552a787ae1222952c48500ae163c0888560a5472c443e58083020620025ccc67f17314a8614c829711e54a7e3368664a53b0fbc222529b822e0d028b1c69122c54a6604b80bd01f14a5e3b98a2ea52b1bb457a529389861c5a948c1d903ba06b2947c35704ee0e828d6c93d0fc224cc6068359235a1e1a263c4c707da1112946c7ef066a1fea945c17b0c154a260608016a387055403c4215a386085401f52878d56159a942c38905ad4a0e26e8602a5031d141248288a4ff078c110527d8a52144a93dc257067549e63bb8a16a4ef1a3426c853f225a180c1898311007e428c23b83d1115d49d61f78c26a4e7127c24552718b4e177a937c2db199949b65228a3f13f629044df89a718f549ae51f81a913f5421e50c8a170696421a934c0510b45499e52286bb147d499650c89db142e478e17291e29b230fbc6c852638eea28844c28a52a4c3388453e8575153d497e0cc81cd04d6087292ed25b0ace157c09b84a50b45496e24d84dea4b30dcc2b3855f026e12a42d15257817e145a268c08b05e2134292ac13f06f1494e37f8ad4a4a30e4c1ca8a61068e2922927c41f07de132c803d007132d493616d80b50116059459f8cc5019d25c605a808b05be2cfc4378875179e310440484e70ad225c259acb35167d492e21e924988ea11dc2518412a48f3e544fa52458f561e72921c199185549061aa86bb05de37ca8c7c03d0449458e01e8222a0130a8c8044c8785ea321a83fc2e5231d167609980568b331664029859ca0130074804496985de41fa00fc01f12d125f600f897ca14b0b8c8524af580622bd27a4c02f1e91414e17f905299d70b7c6754fe780be3f9a758c3d51d61377e1778dde9aef1b646bb51578c3e455a791c6131e4518ce31991629613061c584506f8c2e41ba91fc09700f148f62bd8be0a4772b8c7198a9aa473033c91bc80b11952f560cc83df0af62f5491552358b5a141a919c40909fd48c63749122a45f00440dd8e12a45b0d54915c2db054927164e2840ca4530e0c0ec90c8a44f23c46945225852e1d42911c41d15e548862bd8d8aa43f0b84153521d8332268290dcde90abd486601a82fb03f1485e47e8548a42b483c27f4bbf8eba07645df52138022029a609c035182634b2908c6ed183d483e15c8750a41b1a045cd520b81160b7c153520986963a72903c2df1a59481634491fca407028c900c309058930b60e08c2ca3ff0c0c16051fd8a7a47ee18a876ca3f30e0c86451f7831e07928fac18f0ea1166e329859b121947ce337876ca3e31edc79451ef8f5a048a6e4c1a91b9137ae16e8deaa3db061c0e3442388461932276c3ef033213b48f5c07b059147a65e784e4a3cf0c2429d80a3126d479617090e698f71aec63d51e386fa3f528f0c3551341477e3fd909b884e426a8eec6ff23b71ec48ecc3910f3d475e17f91d5811233da8e9c6ed04f535263738d490f4d474667385e2a39f324c31451cd830218a237dd14d0df5472e14b833a8c83190427f51c98026029a8e3c03505f6059413c84cb0bc623b4477884f115a36540fc8f6b0c4a33528e2c53d2061470e851909d08ed47061f88d8aa37f090412383a6a37b126424985e4a28f0bc48a351bb830a071a8dcc2fd0ead)) (q (ReplayFast.packedGroup 6 0x1ddca374219a7f64f6c86293d120be284420484f509de4bbc6c48f2d27ae0e4c1bd8155170e052c07b821901f14f5e9ed905f0c620dec34e80430dfe1ac412494090e921ec45c3831902aa03ea796c6310ce62ccc381940f23ee19aa6c4d3db218a417c318945e94234f6c82f863127f6258c7ed84690ce21a2c341948314212b2e5f08950942315a41c9837b07be0c640aa814b01fa3c1c565888b142228dc5008a85149e3cb450e4a119e0e2b2c44593d71b123c14523946d1421520e1bd87511db20a54a40c8db125e2354a3fc2eb1fb14f469ed93fb218a4f4427781550a2d431624390c4a7a3258c7ed93d0a8fb2aec5458a3114c6437c4fb547b8b1e015aa3ccad328ef51bc3aa8933179e1ddc2728a889bfb291c516834f150e28444f98a2d01160bd46fe54758282050c1635473947202d44ee5471a6424de2a37cd8b146d51b652f8f2d145951a62b483df28c32b4c6c58a82a5171ecc945505f82b2417c9f154499da2292282fd3fb27b6514ca2483fb09ea11a4232905f07265184349867b28d21e5c0aa876b0296054407b83170ace3b64353946b9b0a005aa34d2ef1ee61e743b080171d56518ea318a4928cf29845179465868e513aa31d0870eee49b2a30c58b06f61f143ce81550296054407b85670d4e2e1ca2fcd8528bb3b6400b4b87a8ba292455c8a6115be28bc4fa8347170d51763bb8a3d146627745238a1728a30d545c353ed869e0d2c50c53d980f2005a82fd3fb27b6514c230846908ca514425486ff15de104c2c584f525de3dcc82f87b120a9417e37f8b6b0cee1a441bd8155029603dc18f80171d563c1c82f945a9e0f3c1c7608a5ea0bf2b2c44593d928b21d5c9f6893116062cfc82f545b959a2b7c7ec8a12a8b31ddc52354578eee28fa565c87118761d5c5088b3b159551460ac93fb09524114a2884650a2551462548415204e13bca285455a6420b0aa29d02721895146711851aa89f29245308acd15b63a34509544d82a2512e6f48566a8930dcc86254479512362c56f538da71a251aa22cb472589510e35894418666228aa1fd153058d50f643d943b8ee650e69d88adca86f1a3433d8708a1d343a445c5435971a28c2a19cae128631dcc56f542f8eee2b8aa16d185285728fc3bb8ac2a85350443ab5427958e1ba45684d43852a350aa12c57b1505508e0a7851ca84312741e9840ca83f1d54a0eca470ef62b8282fd05f1405491e9238a2ea83700044af52219282254449f9221125d50667d98a4aa82f1f043a48694a82b4d2c28c5413a4d6285aa08c2e11461503e228940aa81b1ddc52245eb8bd617b43a4540b87a210da4b4c35512d1502623084a309b5501e65093cf94e24f3c56354058cfa447aa01cae505b6297aa00c75715a54f365698f070eae24cc62393cca7ff014c02a8374a7fb1d84762513b9592283c53989f122762a5a9fdc15927e93afe75f8ad4a7f34c543ab53f7942a46e453153f582a215829f9ced327e31dec52453ef8f8a1e729f6cfd913b14fae5238a37223227729f4ca1515c228c417b8a15159e3f6457053e78eae2b829f2c15902a2158a9f1ced327c33ecc5244c67953a2b3c6338a76a7bf119427d53dd8c4e28fa6f5c34f1bd54f6e7728ad495b32b645648a73152e32a620f8ca8a3eb47d433553d99562290452c8a271fe227b29ebca4514ba28ac55a8f9513e14e5656a8a83156615ec9ca52dfa5be281a9eacfb314854ea69d48a9ca7a711949e8c4510a254f3e4cb8a94a79b2afc9e5c62b14524f260d48a0ca78f0c1485553c58ee62b529e1c7af0c054f0657093bf95c62a2c9108abaa77b1dcc56653bba30a2b0a9dcc2890f821d229dbc30b260d4ed618582c090f72b0c4db89d5159a284c43d8a2ea7672b8c54d85af15714ec64eb89b9142a2b145678c7b14614ebe56e8a970b5e2ad29d6c41f15294eae20f8a70a7532aec53b8a8b159e15ec68a53a79592107c539538d9b8e4e329d2c1e7032d4e8e55d804f15154e8630d8750a73f455c9cc539d8ee62b829cdc2c1058e0c24054539995aa4e5e3b98ad6a72b362c56953938c2a48929c8c2f31fb14e3e623938d8c4e2afa9c5c117027e0d029c4caf7059d4e1e02b84851dd14e1614886b10da2152c94dd15325354e0e0aa814f06854e0607f8e6b00854dfe0d482ef03e94df63dd928aa6f716fc54e537983820c0c164537785260a5c518834f14954dd635d8ce0972f0a1c33c8222833b076449c8b570c9e12e44988b03033a09a45cb8428a6e737a42b2537189fe4dbe03d8b8ca6db0fe4239849b07b94c8e02b9321264549fe0d9927ea6d712a4990427f89b209fa9b4c53326a14d9e8768750a6cb1d3c16253638c1e198c335867303c94d86060851ca6bf06d45b8508d85fa09e48464bb19b2a32cc38b8bb108894d760de82c8885b058c0b2842ca6b714948ad535990b209ea9abc0a3102942368468cd49e830bf47a0535586e611ca9a9c5d115f5245605e80788d9b012448a86cca6a3183c33892aaa69f1484955534d89fa3aec05344478e02111a83bc08b146641dc530534b886a005a9a4c35507454d1e21a866aa68b1bf456b53438e961d0c12a8288a68320fc3f9533f890e4ada99ec7e500754cee3e287a0a673050405440238892008c226533784460884128828ca66b015c20584f6a667186400b4c438602) (ReplayFast.packedGroup 6 0x1cfc1e3437f946a0dfc52654fb8a6e456a094c129074d53e62df855ea9ef4c848ff54f5868a53ce03d82c6a9e322c449554ef949228f42bd8a36a9d7055ca7554ed99663daaa75c14f0ac553a63bd87731491206640c82170789539e76993b2a9cb28c41798a62a9c728dc3bb8a88a9c3175c38d47eb8fd64f8aa6fca4f14c2013c52a53ad958e29c479c93ad088953765be8b8ea9b728d451e8d931481536681b864f173e077c02d54d79436288c6c98a26a9ab010418d821aa9a72a4c67a89eca9a31c6c1208716a993278c5008f3d149d526e54d8ca9971e29d2645c11100ad2f46265841f009e2f442224b058eee28e256cccb31b25287664586528fd7173c2b0811b002e044489a849d00ae08641dd949b1952528435586e7029e051c74186390c620f7c3a887a128be2874204869d087213745db8ad90f6618141b8853704ba09ac3f58a4915be2a6c53089f527f24c541be8b048fd753245238a9914be28b44f993ed06fa500c3f554c98eaa24e45ab921b8eee28d45208dfd971e28e256cc7c515b2527a50ec3df284202ac232846908c21a2c07b8605299237f47828933179e486c50e834f147a013c51b4a1d943a013c511521b8eee4faa654c5cf2435320e37f87a295b300cc56c8c8315be2b3454d8ca914e9320ea2c8755127232cc3bb8a35190628f25d4cba912cd533e18c80f4a92f0b6418c8293292d533656a8ab3009e2a0aa65ca8114f2265c5324b07827e2c1aa64cadf151228bc4fa94c78116325aa62cf191395530e3bb8a3ca9831ddc51b54bf828e0f129f5d3eb142d46168c286270d7e4d069a081aca97b325c0968d8aa977077c05b8af4a973187ca514f659eca2362a58ccf513ed2d7666182e716b952961be8a4ea2bb15ec55843bba94a0eeca588cd90b824e342b0846508c2051c30243bba94a0f7c1dd915ca96f1dec52254b58ef629021ddc5cf0775487e90f8a2aa9672a245178c1b13e90eeea5283bb29630f7c8aed43329664f82317c1b1032d0eeea5293db0c5e52c434a925908d208641ef915d07764bbaa59c7551266311c9ee542da9661e1a1ddc7a70776187c35385670236005a1ddc7a10f8a0a045c38751293e005c03a807703d2056c1dd821b033250b2a4fc281032606c40c7825d0766086a8aed3db0ac2157c31794b1294a1a542329259080a11a410c84fb293e1a9c8ae53dda7ba52ce3bb9266a7bb1ddc9ee515d829e051ca2f87a11fc245743e254b18cfe507ea579027081e4e340a992c68c5f4f6ca52821907be1a5c3178f7f8b9e3a0a317c6970c2e18bca548d851efd18bea0f93e11f6624cc9338a3f2826311c31754af915e0dcc7f454ad837a0b02a55c7bf028e1822a54c2932741529e1c18a32a94b526c9f154a380da005aa4ec61f045a1ad29dccfe9090a52842b081570b8601e4a4e93b8a943044408d949d00ad527e2b0859d00de52767b98016a8b7236c4a288d5117224bc173945aa9370864a4cc5cf009937f655b8a870af637f2a4bc8db128a235445c892f28b70df47ec543d95362b344cb8a74960b2c1459f54378a3e31229c6d027081e12a42af526594920dfc530500d835228ba66cc58b115d0cde5248adf14262984175837d28b50c9e9328a228433086419b832704324fec254949519b250dc31886390cde1a2480692ef271a503aa1bccd927f612a4193949504320c841ef8413081e4bbc349867b045e0e54a07874f286e156c1a09153287950dea1b86b299b34fec2548327292a086466c86310c721a2480692ef271a4e62a41c29712354e361c8948299b34fec2548327292a0864190856907be104c20784f525de1a4c33d8ebf19b24e641c8887b271a28a44c28a5a99b30a44a1f81b719b15236148948ca92b1a04346840ea8db159c09b85a2864f08641938337a89a0f541e986b5066e4f460ac8566a0bf08bc35a432784324fec25493d125de417c1938333292a18c4339946ca92b4fec9e8905f09520c9c19984f50432103c33f92ef2732503c30f874f02aa04749ec4d5f958a2b746af8ae2a8a32aec5708a6315c628c4a2889f686671a14348840e864f08641c7832727f64f449778219292a18e4a26828f066551360ac944ca92b086482f83270d2e4e64a49c61729231d44a47c29929130a5c00b4327a7f64f4410c94890c7218c4977811d02b20c9ca255489a7f612a49e892ef09ea08641ef948902aa04740ac944d29161d44193948d852e0722a45c74f0c3e4f62193c22f0ea21ac43948326a9134bbc1489153287e066412581b70682047c46c9185125d521e54d8a2f161627d2a42ca2928062b4c75f8757271f4e3c4995483851e0c9c3a8546f8b96144aa1fc291287d4f469fd8219115e258c31886710d06417c9e8546da81e4e62a21c22b1235503e11791aaa7a322bc1ef92510e12510a928c56928c1417e1ca82188667228c193c333064e09727edc4ef1fb5086610c93e2970f516456f4219a7b6417c318863927f612a45c393d1218a0864340866f0d121a1c80680430b1613d4277945f07260dec0aa814b01ee3cb4853877724a2513a853ca3d148a27ec51989dd05ba429c9ebcc3d26113cb68438a2e9b131eb46274b878aae1e6c3574219a7b6417c31893fb0ad20f7c86282190b16258c7ed84690ce21a2c1bd945f02aa052c1c9831901fa3c1ca2d8dfd1423))))) (q (q (q (ReplayFast.packedGroup 6 0x119434d84611ec94ee68ab855d1b953d961a293b91b6a45b449788f31eca23526dac74f0aba36d29dcd527093a173ca93855d2a2a0d0c11786ab00ae0d9c09f93b8aa635474a95d093043254ac739c2971ce554aea919093043254aaa97c299002d54b6a93849d0b9e5496a93855d1b9654a41a1822f00ae04fca9292c4aa530cb48d55517aa52353a31cc6390c62548ca8e90930432545ca95829704623a2c0cb552b8b9e544ca94c55d2a2a0cf2a8bc6312a46547484982190b9e549c2ae8dcb2a2d549e2b283310d69372e14b8dcaaa4b055c03c55239c4e424a8c1c92f11e6236446a8f4f0352460aa90c2890e91547e3aa9407a80e24c2a8ed093023a4dcaa88c55f0ac2127408b80569eff424c10c95111efe546e14b8231023a0d0aa8cd0272a253dfea888f7f2126185c73792c49eff08647bf55179146545614c92c4aa2745b49625511a1264dcc08f891b2a1f186c912550b8456065a50ec1d9143954065678a1514ee2a7453190a513ed4f265698a29157e4f244d0500da01a284a91cc0b5247152be88a8a84a32324e45ab8a71158e2e3c54a4e8795a2296c8c88a0c9b9708c41a14465a12608641488dcb08ca12a427a92ef22a63a1ca1f541f8ea24e8430b891aa3330a441b193c688cb372c8cc8465212613cc9ca8639081650fa910c80b1201466610c90931b9613ec9109199272b409c7f4519989f602740528291080a4662910c09d014a0a442059199a2a6015ca57833a9b97424c10c8dcb095222bc4b19153185e047ca804dcba1260864a0f916d07be4664209841100a6488434693951b96455ca858345273f3afc55f8627168225249cf8ad4aa170a4419d81870fd54e7e3c394251641372e4a888d9133a250449f86bb1b96013a9cad16d07764e7a910d0930432507ca8583df22da48848ab9394aa17424c10c941f22da542c9cfd39f2589543608e85c30ac5542e2e0855eaa1301ec64b5199a1260a44a83507585220d8c83a9198aa0f18c43a853c38b824f0aa82c6ff270d540631c8291080e454ca1f833b185e1674a57c22f2885507e148849d06e6454c31c833b185e50fc2ce822f1bd149b65668adb1426298437491b495e32bc4571513b9a5627e2849c1ed27c53a767468a189a7f37a47f44bcb94b62b1c7468a0c95e3292c567909315b907b60f68af10cde19eca0f4af1843207b4a578e9d29322f2c23284510d262bc4a378dc50f5a47bc16c83070f4216948608ac314262a6c5178d3f13e943063bb8deba4da285a69fc1a91a7e4302652c6bb1bd52f2e2e7938c95e33a7410c81ed295e526489d83df0d262bc45e58a4895e307b43498219295e3a74a4c913b194a15a43bb8a3f282629149338a17146630ac5788984994b1a4c2329499227613ec03d8777147e27eca098a45142e28cc615835505de329289dd41f07761a4c89d8a4915862ae45668adb1426536e5308e0b24370df417188711116311289dc69307be1ddc89d515d9412424452b513b947e27ec52292671466189c623892319de1b9c3cf8a430ec23b6475588b89d3b07b410c95011d393f6e89d8a2a9d3b07b4a5786310ea21a1c34486810c7208641dd83df29b60dc474e8fdb25de535c8ae9467146a292451e8a41148a28e420f84cb088a22a45be93db243652743738ee6a8cf1ddca33515d8aae1e9c6f486ab051f0a3c12e4e9d83da52bc31886810d121d4410c83bb29b61a1c1ef915d1d393f161be8a589d3b535c27d807b1d3a28d44fd8a49147a29045228a17147228cc20f84cb06aa541274ed46700f64fb474e8ac9141e297451582ef054e21845818e0a9d3b4fb403d8fc51416296451382ef054e31344448e9ca2bb1d7c89b4fc5a7da01ec8ae8f2d1f8a280c7468a509f8b541c4ff89fd083e132c16d8fc4aa0f3a34526841f09960b747e2550585de3f167e282a6a2bb2ac48ae8ab4a9b7361414988d5117226744a288db21222502a57d4db295d54063d6913697972b0c5098a61145e06a45e58ea0a9b707b4343896328423fa25e8ca35149228f45208a37148a2f4451c5465918e32cc3bb9502a8135194530515d9572281c52a93ed1d19445656d857b156940868ae8acc8fd70b1c160830d01510eee3d5911483db4f8c1dd81ed0fd619c44b186310432408456982190fd63f6c0f683bb0c6219c44b190210cda162c27a86730ad21d5449c893b196623c4772804307be284c56d8ab914ea34a426585a51ed617944fa815d1bd2388c07b50219d061c0c75641eda7c607b45c34e0b83b2382a0f6c2190fd63f6c1dd950128ee1024a6b92ef09ea18e431883df20421a143aa81ed12722d5ca0486ff29b6541c56a54db850a1ec4a6d83c4a8131ec4a049054a9b7053402641ed866e1d5449c8b571966541ca6d8777146a27ec5208a17146628e420f91e103da1122a6dc2c70592525e14a9496a04308643f58fdb07765404a3b840929ae13d425483df20421a72a6bc43928dd40862b4950528e21d544998939181a32cc5ab9503281a408458294d7069e536a810d21b0f0e1c3c3bb8a351482408451c5507849a486c37386b11dc954163e28755127232cc5ab95030b9e1e8c373921aaa072b3454d8adb1572364c53a547787be2e1c2b49476aa031fac5c3858b0ad20f7ca3b54ff8eee27ec8918a409fbb290c56a8ab314b628347ee89eea9fb) (q (ReplayFast.packedGroup 6 0x2b72199d3e30c72104c10c833325de11941e9855b212a512c3a78a1088cb0ccc0f684130c724bbc2b3811f23060f5430b906c86670ccc31c84a917ed0cce2098639043218c419992ef0806424c232855b28962846117954e88cb0ccc20190930826159c08f94892a0d0cce0f686710c62104c31c84a90ad20f7ca108567026e119450841ed83da0ccc2098219250e45bc1dd9258a2df07b431c84a906664a1caa3916f06e65252943c1ed0c7215a41ef8a1103da18e4254833317ef45bc1b9841324b2163c02b905f28d10cce5fb833321260f4c0f684130c7212a410c9287077651b2943c639095207b4199909307a62fdcaa3863129290e261c49096a4a3010ca675059a0b2015a5fbc3330c7207b4a3b4a11a88e2844a2c4a1d87be51e2199c1ed082618e425482190666287434383bb284251b250ec3330c6207b42098639095208641ef8a1d07fa49445fb85a3022e3e2c94387a697ef163c02b905f0ab654f250ec63103da104c31c84a90ad20f7ca108567026e119602b905f28c10cce31881ed082618e425484650d0e50842b381370665236ea138ad6912b454c14887ea88cb104c31c84a90432119402b811702860cf414b82990ace37a4243801688cb086431c863108ca4ee40f6856907be4e5ca2344658826086402681ed0c7212a434194210826159c09b86310667460c02b422ba756194a0f6c4130c7212a42b4821907be13bc27a92ef0b1608ac19987a1009a1e9c3b086e7143a411498b846503da0f4c1fd85670d32053c0a3870501f22c3402082490496086c0e68895153629d45668b8f17ee540a44ad457112a22963bb8a40912b193c4828c47181a189c3c0942c88cb08ac2098639095228748229317066608643d386e7009a4bbc27a83df08ca4eb41fd8693023a0c84a41909525420a6443d88d9133a236c44a88a52a314eb61ef902722d2159c6e68ebf157e29c45638c2715294cee432922c943b104c199821904561e9c373804d0c72162c27783df0d121a1c201950729ae424c14b8299133a260448888db127e2354265841f14393b560de82c486670ccc76a909307a60f54a4a4ed58c720ccc10c939925de510c1178b0c86670ccc9cc4465a87e0a441259522866708ac340868d204e18e425491691daa4bba115c63925de104c254821907be0ccc9d693cd0d2a0fec84984652676512c08f8017052e08ac19d92fd29094cee977933b0e9e187ca94d095297f047c00b53ad866618e42c584ef082612a410c83df0c62102420194d721264f3499d8ad30eaa24e465993aca677162c977822f20be156ca9c933aa79b0864199841300990cce31c821906664f3434a83fb21264e64a21d2ef27721d3c30f9095023e4b129e6c3330c724bbc10c86310806424c9cc93b9a0be08bc2ad90952a520cfa8c1d05f27310cce31c92ef06664e641ea83d31dab417c9f143339daa18e49dc84a904320f7c849846506664f34977822f2a9e1d3c30f9095023e460a76ac63925de104c10c944307a60f542b39399050a2c3476a824d297d510e9dc863925de12a410c909308ca0ccc97e81c9291e0cf419d811f2885072697e822f1ce60724aa653b98c720864318840321264ee49cc954fa5de1ad42ad94832a2a4252aa6c28525fa09729dcc40325de08bc9dc82992a0d552e337867b0829551e340868d0829550612686b488271734209553f96b2382aa9dd40d15b554e697e833e9b2f2a5c5478a671406294469484cb04f2365c47751c7946a28f468a8a408827173c2094acba38e27d2209cacb082618e4254953b2a7e45bc20a867b2a7154fe31c84a92a764114565841325de54fc00a83d52a82551caa4c7072809551e2e1863925de54fc1fd84132a8219f402184f509de54ec56585a504322c34117824d0492055c0a680f72a865516a748add15762b1453b8a63142a471c4fb5543878a1d841df55418b8618e4977953f07f62b2c38495412a2554fe31c8559043254faaa0c6390aae2bbc359822f212554fe849953da90654bc84a553b882619bc3188acb0c7254e62ab94959a9e4e62565c5cf273218e4209868109521a3420a92ef292a2b2c58644138b9e4e6431c83df0b86104c2e7856927821dcca234413882618e42e78b0d25de2b2e11793e2882718e410c9093159612a4a9c8413291e541aa9cc55925de520c84a82991235520e14b822b06854ee6a419506959718e410c909308ca155c2b483df277254e43a7829925421ad449782e1045e4bbc56555398ab20d0ca83822f25de22baa98d531145d54de29e915aaa6b1eb414583c4aa6702a475453ada75a2c82a98ca751512284c5618ab9190e27d2a12d425156554b63b9926caa572afc5388a0d14522a0c45a89ee8c7318e41e98fe8aa4f24c4650943caa47454c19d5513958e2b5c5388a951566509c7bfd2a9171d18e669f90931c4e086484993b91efe54ac2e7821921264ee4a8995230432424c31c8db5204e19eca948750aa47424c31c86310cde54a44514f7faa5618e484986810d1a409c2b283310d661bfc7bf551d968e005aa8ccc7b11a937366e686b49eff18e434090930d1a546231cd51d1efe424c10c95230c7254c4a968db51fd13d968b680168c730864849951d2a464ee4a988639066612748b6856506621acc37f92c48c7354c410c90932a3a548c9dc86391efe) (ReplayFast.packedGroup 6 0x24ec4788933188e05948de85e5091e189a0e9c1d327792ca63688219139916deaaa8b1083a7074c120c7731425074e3aa85b72abe0c7434d82eb127224cc6238c1d087e1dcc4ea8a891572074c59481a704822e0274cc0af019d243e30e8e9883a724e45ab95692ac224cc6238c71179e16bc2d88fab03a61ffa2dbc755063a1a6c26c955f0b4a4e644998939188e30745ab8d37121e2734aad87732ad241545308e6105fa16da82ad0552ad71b9c695556983ae1bd43274e6186f649941489153067639cc19e822f038e167416345b792722d5cab08933188e31c449e87e1179e16941238e61153616dc544956721f22c4a123c93d0fc224cc6238246aacf2a241f894472acb1264313555b89b2558c17e83011382556c4dd556380c201740ec81f6a0ab13643dd95630da64152ab1c05702f23aba827c22f00ad273636884850b1a12ba487c93916ae55844998c4718e23074626870d139a1dcc5178a89201a0bdc82791e512ea18ac3798497121d5586018802f0ca127364de82f71399557e18e955d8ee62b0aaadc54126f9556624284ae9cc3149c73041d3972a074a943c533250d34de1ef8d3703d9555e12591ec848f091c5944e6192622c0c49c8b5703b2194473082d483a7001c0e984290ca155561f886c50c4d554e7af891382c61792365c2f70d96244c3fb808d0551413e0d482f70eae24cc623862b07d224e45ab8c4d23ca40a4979904ea5eb06a417b87571266311c31591e5092e24e45ab8c1d12ea313497a86f3121f0bdc3fd890f25e61b2a97ac1a905ee1d5c4998c470c560fa449c8b57189a47948148ddf209f4bd482782a8a21f162c8875551813a13faaa7cd2b13f555263aa954792723654aa2cad115663ce438b492f8b86158218ec31d125e5062a9ec5bf0a2b149c28a531d8c221ae436186c10c8a2c440da81bf02424c7495b55258c22121ca3b91932a33159c09b800aaa2f027c16444598a3a116428b551584f61c6a811d48325de408aa67c41f19f551a60cc8beaa7d30294a34492f863a4fca40cc0af19f5195e31a81ec863b24bc31b93990daa002c18e81170522454ca3a88cd06810c76497939900161b5c36a94cf0c6a20643459433022e048435c8f05126624e44988c0d189a36545e2831d2462195ca8b89d7133e26e45718a1514c64fa45188add04f20d549158dcf07021c640d284b509222c4a918d2fd0aca1a942439539068245fc1bd829729010c767828933181a15a40a193ab0f7a195c91893e906f60a2c18e52318ee62b34509923115b5195ea8a87730cae4dee1c18a6090332064a19503f899640fa40cc11726f64bf440c931f0aca1a9486e48198d3a04f49d587bd071e2062a83c2e1145d4dee35c8ae50eae24cc4988c0d1942541ca8c8acf15c629dc5318a3106aa261498f85a526e22a2c2bd899726f62c82a91c9971539546635c8ae52a0e1d5c4988bc52a2f374c2d2931e9ba74aec3b98acd1ba62982a83c757126630342b493ab2a0e54565718a63130a28c2a83c773159a29d456d8ab90dd2541aa55d4ab0ac5541e265908ea99f24bca4ac6cf27310c761e083c502ea0c72a42c57b1575520e9778560a8f729d4532857b14d548966c782190c8a1a149128685125e06e41ca833302a60132a3cca75083e2a6a912d225038951b61ca804ca75b3a3c358517f853245fa497c92f27321844a36947928ee24a4a3d93aca8db1844a365479a7321844497947928f705646a784870aba155c2428dcb2a4a545aa3cd399125e1dcc3089477275a51b44a053ad8532047c9dc8b470ace503c24293ad00ad51de2438d4ea8db08c48d55469a5de13fa50ec291023e28745a35443885e0f729e6c5610abe045c2408056a773047c5a39095067a159c97793ab02864c8e24f85a29d6b13fc75a84f69d5f4eac2354e8b86ca3a2ca85446b8c1211ac303492f84321a149cc892f1b3e184408e93231b963aba991c37b27d13abe32283339d1e0ccc0e2492f925e4e6430886850432363c7574f03860a4c8a757c6111d5e2c3435a855d02b2372ca8a8342925f4e6434282191e06367c49753ad82aa4eb2497c6110c8a04743088e8f161a1ad44978485263e3a3c49781c500ae0a5c0a18340925f095c0dc8341053224ba781d3991b3e3c0a9d6c14100f13c0e7819398a7571634a3d4f03a77a1d544988b030d0a086430886451e0606647478773142628bc0ec89a1059e0d1408e837b067d4e4628e80bf0a9d49ee93d81c4a54346cc28e52878b1613da934c30113e9460e27b84ff014615328b7c591287d424e84a92ee9007066c0e98802a0db01549344bf78c26185448d4a1d8ace127c8a98a11846a0d0232bcacd14262b7c5309391145d104e12b83788667095c19f42378c26185400b421983da104c10c8333046e18e674193da846f07b411b867b0cfa010c31c84a92a9619bc81384130ace0ccc0a784f509de103c0a380f722d2005482293170b164bbc33a82190cae2c3412682492a86539caa246578cea5522199c1ed046e19bc33d9027082618c211bc21903da104c1998e830f4e37a432b87a1009a18e42548569142218c48498013002a08dc2b3811100ae28742c583fb0ea21f1434f8281053606f4990825c942308640f6841306663a0c6f486390ad20f7c3189093080651e2318c11d0acd119653b8abb2002))) (q (q (ReplayFast.packedGroup 6 0x47424287250e4e0d0c8a9814b1462182455d89a1278215ec3128984975f0d1456b85690286152c94d957b22a6127c8ab8baf125155ee51894e50eae24cc5e78c4d167a0a9453b81a90d222852991c12f15c63b4c09793232af32b5cabbcb47232624a411882971ce655d60a88340a6472b8c5318ae115ae1ddc9918a4aaa4f04bc6578ae0a647546c386929b023a4c8ca41822f22fe0d0414b8928a64704742b48ae31372267c4eb8a8b0eaa24cc8678a31052230bc1a08155046224a403c856702824c8aa8dd3ab045e4a6c8bf8929023a50c614b8340a82f18ac5e4922a9edf05647b74cc190ee0b5265bc303037a086a310c6211cdd17ae1799370875b1a4453842178eaa2afc4998bcf14e22cf4541406380c6017c2f2412fa73250c418e955d025e4fca0f6c58b09ee13fc052854b00ae316414185ea825f32dc6608217025e1a443b98acd0eaa24cc49c8931188e2d5c6508d3720f650f40f68d092a3625020f6c1ed0ee6085c3aa8931194204bc3488cc1159a24cc6238d3712722d5c83d943d127623c41bd87930dce0eb4a0b91451281505e30f8eeb00a217340e443ad95721a4418e856925de177c3698283045e3dcc25f89410e92505c1d6917ea0f7121ca2181170b2615920f6ccc1042e0c7409786910b1607b483d87732a4e1d5283dc58b20f5271e031805d138e107c2255573883e3bca0f6c1ed204e42842a55571a5fa55b2660ccc128612ca626b8b2899830c7409786910e1a1dcc4cd89d5158629d45448cc107de462c3aa824512662f3c59e94bd09323d4a10bc2172861245604b8914aad3077c3274e618da63982ab1c369037a48c614882c0998333049184217842e4e62011c6c50f0a27444c78a7115060fbc2c2911916221f9c45e8037004504c60988560aabf4bbca41855f090a167427f4211828251d410882c2a3d706648f5533f802a187499f555b852606cc9cd54898f762fba10bc21727e5510e30e848707ba33b477453df836208b412e53b98c3a121c74952f58eee28d210bc5a5063a04bc34882170d721b4c0e487551266311c3b98ac3246329d45c48a88842f0c7410b955ca0e712148ab4fa7890a050402b4217825e1a4410b93bd0b4a0724730822f00aa3e9c30f81b1052e3dcc317954d24613e9e2d281c91cc20a0c117929b20e6047c8bf836504ae470c04b81e929a92f0e08e8be4842f04bc34885a5042e1d544998bcf12722d5c5e1931f0b4a4a6c7d3823125ea168c2428567023e41ca97ac141022e41cc8e1c29923864ee27d3c5a525364bd47d385a2a5eb045c0a1834122fe5222956cefb090a1ad294dc4870c6149a602b915302820b22810d2ad00ad3e9e24286309df70a4494d8056978741b48c98b47178629bc540902116792f0e11790730c3e0a5c7b98bc30c5d085e9de82190b4a04bc3488217236a27342d2822f05062c3477d8fa7168e41cc30f81b1052e3dcc0cb92318dce07345728cac9f4f15a47d34efba5fa3bec1dc4fa78ee629d47d38a889df709748bf81990362462c48842178432085c4e6c4d71399085e77d820d042e4552730c369050639828dad3ab263d3beeab791531cc24eac9fa4e61845e06f412e412f825e50c2684c2990b9a4ee25afc61f052e3bea580d1571ce6121497e473185324ee2123c6f31a11074e7e083f2825f0c74097955c83934bbc98f41398c3a121ca21412f863a1a6c9cc81d30f161c340e482470d721b4c39787310a964bbc09c86cb025e282c8f28a26825f0c7434d86cb1f664bbc35c8e61160204bc7a78b5f1a6d398650b91e513f52c0608b92308d974bbc9f480a527bd04e6299860d02722012123d3bd2732074c8da821903920c7434d878b0e1a04bc1cb93f30ef61dcc4cd89d51426091c517900d05ee47943ab8933188e313431592f305520a9424b812b06c1091e5d99269160104be3b98b15133627545098a61237224e45ab9569025e28bc80686ca825f284c53091b9127a1f8449d88f105fa27544db899b1cc22ecc4fa8d0702ca3f8c1d1812f048d46d610c831d250e1a6a0e4c31d0d364e640e9878b03924ef23c5c6d1090a13542028591095d07269cc81d30b4a072436992ef290616746608d3709fd072618e939903a616949f987730f16284c8da8a61071e0474aad81c92905415602f8061074931662b0919329411e361d2915305220decab641d383a64ef2365d1e505fa46e44998c47189a0a946ef862b06a6125c7a94241896219320e9c31d2aba09040e990550d963164a6246cb9cba1e3482a831d27321a6c9f98773162a1d545308933188e2f3c69b8f1105d624e45ab8933189a311c4db899b087e1c343658b010da2121426a84af0ad2362c7ecc3e9033a3322365c99b145e403469e92f30d952c06aad837b1fb11e3682a81d3063a4e6434d91b9126624ec62388f11a6e531472e91b912722d5cab495611266311c638893b11e22f3c17e8397087e1c343b98b1525ea28bc8568f11048e1e34730864d0da2121426a84af0ad2177c2588b00848f24c45e28793048e1bcc589505585d6170c82a555ba6420a44aaf8afca0ab0c743ab8939183a4e6434d95632ab61d5c49c8b5709b22ca43b9905514c155be8a982912adb0cf4aafc33b022e413aaadce5d0eae0e5c49c8b572ac224cc6238c7109b22ca4386877325ea28bc7308fd8a37b) (ReplayFast.packedGroup 6 0x1c5c35c91569a071dcc4cd89b713aa2b3455c8a2f0dd216c41708cad0eae077c0ee8933127224c46238bcf189a2d5c58192f318d23eac20b878f1511011e02392bb277a1ba43b98755126624c46238bc51a6e1e4c9e293f306f604e41b18d091ce62502587d3571a260fec87640479a062c3c9de8303053a140c21f81eb0dd21dcc4cd89b713aa2ae44fa85b10eaa24cc49c8c47179e36545ab8d371ece31a4631877b008e292454485212ac64bbc27b404785da345c0ef8fa50ffe011c5ca918507d210a2681c5a50a5e00f47298d13277a14bc2d28b0f0eaa24cc49c8c4716ae34dc634925d1a05344e9ab8b6126d64f1a587c77315b516e618e85b92ab9229e7f084f88b734ef400c831d28661a543b985b90eaa2b6c374893912622d5c5e28ca118d2318c3c98417114e356c27648a78b7e149c28945b980320c74a198695114e16e246fc60508c24a1a2dcd4330eaa006472e877315b61ba44ea899b00420c74a1986950d2e154449989391262311c5e78d9516ae2c0c69b8c6918c6105c25b8b0f0b7213b4ab385051a261754187817b0a8200f407f80fd08e201ec03680ab097e139c09094d10b13012446f85888b7327544db85d50aa2140c0ef85b8961f16945874d1393ea0bb49fb4b0f86061dec52493231921229e689875491430b8416842478462065a010c019063a50cc34a8021048e4ef43b98adb14c2228451782f3198624e44988b57178a2c0c63484171ba61e3e2d293b30f1e14846b2851a91431d543b98931178a4fc49e288a10b4a374a450c291039201541b4822f2aea55ba123c31d2aba0c7400c86970d2a50cc01088a7277a39743aa8933127224c46238bcf189a36545ab8bc50ee62b6c6348ab90dd23d9c5308a2f05e632b44ea89b713363dc497987ef11424ecc2768793048e0e143fd48a1887e140c6e986e91ece16c43fd88a104e25382453d3bd114e169458748a7aaba39743b98adb14c21d5455c8933127224c46238bcf1b2a2d5c5e28d3718d2318c9f888a72766374a453c291039a2b6c3748f6713aa26dc4cd843f0a060e0c63993c5027222842b48b47263e4b140de822f0c3e065a450c4e71b160fa421488a1114e227c3eb827103b61c643e586bf01061fba010c0190f7e0c7434a80211b4314cc2c584f708c24c42010c01900421694a198b0f8eaa24c45e28dd280434ef418e955d27e64e2c00c831d28661a5472e8021168e36842768755126624e46238c4d1b2a2d5c638956125764f143b986e91f1a31a4631919314c2559c5178425039a4b14179817f052e187c118819725e63dc40cc8b0e9b430c7400c869500421efca1985270c06115ca9e8ae5015e1d5c4988b030ee636845304021a86615a49d58239288a13b43aa8d8b126624e401083f107d22f3c6ca8b5709ce558412392bb0ee61ba47c68c63145e2cc404687ef0f8e076c3fd5445a8661d5449c893116ae2f1458192bb0ee631a45308a2f082e0bcca9e8dd3015e4fde3c782d0a7174e2c9f94e539ca643b29cdc9dd0eee27d29c5c31d003250cc34b86950eaa24cc5e78e5d27ee4e2c8a984d3295612149cc538ba7322d1c1489193258a06cc118939b27160b1a9fbc2910ad216349d584e722a606f4a79412f825e4e62991c1bd03664eac9e694449c771634269860289db1dcc54d412f825e11ac0a38560825f0a442c7858d2756454c0de822f22fe4e6a00cc12f09da169400c869114ee2b843aa8acf126232842e69522803304bc57180191da5344e4998c471a6e4a1a00cc31d0d3610fc0978a1515c613b42d28ac515c2267c4eb8d1326462aec00c84e127ee28c40d482f723ca1d5c36286c7126624c46238ca10c56173454e8fc122f638ea00cc4ed063a04bc5708a8b0af64fdc51882f700314fde14883630f214c8e2e184ec9a270c7434d843f025e285457184ed0b4a2b145678ae1133e275c3868a632a4e4fdc17e88ed126624e46238c4d16ae34dc7ef85c315764c8c83d89f71766344c518507b9a0e05942bf858120f6178a991c5a5133e275c54595550af642b42ef907b962222f426784b5048113b60978ae309da3b4a5b0c53b22b513b60978b6109da2b5c5a3957723264bf44948baf8da241ca276c12f16c20c742768a8b25de164456b83650da608bc94d917f2a9a2ebc49481b1291a0d02276c569025e13b4571831d15c2504400ccac515c21d544998a31003229dc3488a1523ca06a43c08bea89db04bc5b0831d158a2b84148836309da55e4567859325de1d544998939188e2d5c69b8ad720f6152c1178baf068113b65b08363025e55e40978a8b16c20d8c571831d158a2b842b4932315761d544998bcf293a0b641758a150d2229dc276918aa93b04bc18e8ac515c252743488a7707de48f2a4ec31d025e2b8434d843f159e2b143aa8a1512722d5c4dc899f13ae48f41f4819d1db952160e3818b030e4ab2991d51b15ad2d86097831d158a2b3c5719527128e4c8c769834515ae2b845b081c904ae094c1b48a3129ca389c57087571266313456b81c90da64a6c02a858b0f822e34152807b035228543488baf0ace136c3a486e70d4e32b48e181cd002e4f0614b950a975f156c08f949d12512d86571834515ae298c5708a8b175e2d8435c825b0f0e46d4a424b6195c60d1456b9193168e24a4118861f16c22a2c57091570d62)) (q (ReplayFast.packedGroup 6 0x8cc35b4fa58b961e72757c7b11ca30e4c2e787a29c772c1454d421180320844a4c8bef8b9e4fd23d2c3952add084671d80190dfe084483687b11c8a39440a1813d17de3abc35785570f4939161c887a30ab22bf2108ce3b20da006437f8e450d363dc472881431f4a1ac41198293042145be97a8a749f572a3c54d8a391faa29427d2c1430e9e08427b8c39529313b0e05e80169c8b1a4471d80191c8a41b499f86ff1ca205040a18ec31d5e1ac48f69497058d3abe3a7861f038e51d2728d06d0dfe54142d1861f090a08cc3594e45803238ec348906d290a3914148947520da1bfc2d184d52a4139163488e3b20da521414880190dfe51d4a8285a30c3e121435994990f324bec2b34e3b80321bfc2e08e318f5e1e7242dc755126624e46708c471b2a06ac31383f11622216c715827b1df21c72715cb571b2a1bb4327825f0e3136861a687ee9adb0aa431284e89acb1bb45794d5b845e239c58689289a2702144be4d09847a0a92681c62912fa189a3f6c7ed1139318e7f084fa96ab285c5c889dc922b285c17c89dc91cf08bc8bf48e3a62a32b2466cb5b18c51e3e4a987928b7710945ad44f98a7613da18ec25704a6086a132c6e90c5223dc6238b7d124619347228716825f045c4668efa8043120421e4019863a006434a8697286600845678ac515ba2b8c35d812f1576099427c8a310b722a2c2dd89f705f235b466f8777126624e449881991496311c5ab8b03194234dc9cc85bd11c22a743c78929023e238c97e8485258d238e14c811f1689238609c8929114f0e3c68445bba8661d54010831d003250cc5628add15c62b3c0978abb0d2e1a5413284f9146216e4545899f13ae24cc49c8931188e2d5c5818ca1185634dc3bb819914964e642de85bb153a2e7c3c7892900ca047c14c809700f202bca08885f9bca109457b82d28f1f187424383dd082e141c32685a50dce3a4c0e445bb8b7604e449445bd8c3e08c414b8197039a193ca0886e7059e0dec71545bb823e0a6448a45b98d7615ec3aa937512662f3c60684e705461e1a27ccadd158a2b8ca19830326ea06642dc4265804204bc55d801915ba0c745628ae30d762b3c4dc899f13ae50cc34a843f14c616ec51894e519860d5466f8933127224c40d58c47181a2d5c6508d5f1a6e26142b4857b0afe16045c68a8b0fe62c4403d889b09f20fcc29d8521079a514454e85070ca209947e445bb804204bc55d801915ba0c745628ae3159e50cc34a869703d616ec4fb81650eaa0bfc9ba8933127606646238c411a6e1ddc52585bd153a1e3c545896500f645bc27f478f8eaa24cc62381650d760bfc49e87e1239e24c46508b0312722d5c6ca89b9133e275c4539555173e4a322dec7551266311c60681650d760bfc49e87e1239e24ec62089391b2a267c4eb843f0aa2140c2de8a8b0a4213f4809807b0ad2035489f91bd00760d6480f45bd8d7615ec45395551a0e1fbc8ca88e10b7916ee010812f15760c745628ae300322b74a1986950d2e0c243aa9375126606646238bcf181a34dc5d985ba8be74b6497745bb951615ec89f834516aa0b22097d4330eaa175400c802115ba0c745628ae30d762b3c4cf89d728661a5c0f586950aa224cc49c8931188e2f3c6068c4d1b2a2d5c6508d5f185634dc0978a9d0be628c40d58d03072e1e3c4fb82f91b562e7c42f85bb19e91e3e571830f02f6150401e80ff0f1e4a1c545478f80f628c4273878328222e322f9c02115c60c74562801915ba24cc6238c2b03321a5c3c78021025e2a74571831d158a2b3c00c8add1266311c61581991a6e24f43f08931194224e45ab8d950baa1aec4dc899f13ae50cc34a843f0d2e298c3df87771b42292c5459555173e17cc4fb82ff114e238c28485070166239c8d381a12529239e3f78b110ff622f437684cd211d238e2ea85510b4a226411c8c9302ba3aba453c58523ad22663f788e10b7517ce1848541007a22642d285090a0e02bc20b85f301f922662a083091c764552097c31d00422b144998c471a6e2b8c00c8add1856357c4988b03181a175435d94330d2a1a5c2a885bf0a4e04bc51887770356292c6819399027222644fb88e31516162c4538be491c744643c1899290bf238c4738b1110be123c38b91d30e3922665188527061e05ec01e80ff01fa504403d80af29460b445c6937704620dec44c4d039462267c4eb8a6329ca0d544c28b8d092a04b427188dc825f0c7400c802115c62b1456e8c471856066434b812f0f1f0c0c2dccc911da504be18e80190d2a16fc0108ae30d2e1efc3bb8da1025e292a010c31d00425572023c05b1df22174a8a4021a8661d5400c85b900424aec3b98931178a24e45ab8acd27662a6c3748c631ca238c2010c0190b72008418e94330d2a1a5c6818755008e4aec3c78933127224c46238b57178a1dcc56689f5145e2b543748c6305f234dc3c981cd27e604e41bd8d091282187c7398231052e0d14a3481968f1f4ef43748773157227d451782f91ada24cc49c8931189a2d5c5818c69082e1e3c72e808b192e34b44c986250bae423a681c31d00321a5c34a9433004216e40238773145e348c18e80190d2e1a54a1980210b72011c95d8d030ee62b34374803d0a5e24cc49c8931188e36545ab8bc51a6e31a43c98417278a4fcc1bd84710272342425f925b258a) (ReplayFast.packedGroup 6 0x27444c78a83152a2b5455985ef299a3984aaa84e707de1a445cf8a0d1fbe06742d285e122ea177a0ced56b0f450126097801900461ec456a87a5152a2afc270870d0f121d544998c471a6e067434d843f27b60e44024836315fa051c1e287330e521cfc14287a31c8a4dac2ae84ae80932b1c3aa8933188e28347ef8931194224e45ab8c1d131e274451493cb05ee06a48f2917b12ea1b145888049123222741f983cd173e1be4326419d8032008c3d8812f0f4a2a543aa893916ae2b1c3488a71171e1b9c9ed83910f461694a034131939e271c4e140238032075c10b80230f4a04bc3868789157e2b1c4e889b5131e296c5418a950eaa2b54499893912620b9c6238b57194255545cf826d14e21a440988a0d0ad20764a30865107d20672136c41f171e0fbc5c4865104ce1be4a5e86c7122d075e0eb8691087e008c3aa812f1779075e01180190eaa24c4650893919661e940978e6080471b2c00c80230b822f0a011c01900461e94365812f0e1a2afc56389d1136a263c52d8ab3152a2b543aa8933127224ec6238b57188223c469b846b087e1a445d98a0d0f324c4c4f78fdf0b5a059413685690afe160427f8b1100f62bcc06781d70a0a1942136c1651266311c7ef893d0fc224ec47891bd0bca133c45d88bd0ff62c44136908288d72a5434d918325de16440de9563287e0b64184807b0e79008e00c812f0e1a17ac01185a50b821c92011c5eb0032085c097870d00461a447a7893308d604c42b4882688d7008c34885eb025e3d3c499870d1ad1008e2f580190f4a04bc38685510d3607ac23585d5157e2b1c51489d1131e2a0c5388a950eaa462c1f7841f126624e40d59461297a311c5e78cb3171240ec01185889cc32afc5638ab3150629c454a93cf083e0fbc94e85d728c117ae7308019025e3bc42e0858b0abe409c56a8a2914b60d542f54ef180321e94097846b0b4a547a235c019042e1e940978755127a1f844988b0312722d5c4998c47157e2b1c56a8a2914b62acc5388a95171e0bcc37389590f460deca0385ad08d5085e10b85cf003115662ac90928e4b1d54499893b11e2531456a8a29136a263c52d8a830bde433a10bc0190f5e1b2c0978217087e1a4498887250eaa2ef649c8b57157e2b1c4e889b5131e296c5418a0d0bde51841738fd88e4b0a4434887250e5e08643d78755176624ec18f8ef118822d3c5de84ff1d520b140db92eea623085c730c6911cc141ee5148a5b06aa4f226b4c8270bdf509456a42178d96389c09785690bde085a413cad5145227444da898f14b6433c54145ef8d361c9400c87af0d9604bc9778591047217bc3aa893b1882209c0de9563287e0b641848bbd80f62e4a39dca6115722a6c39d89f497271cf454a4827927a1f844988ca1160624e45ab8933188e1ebc5728ac7152a29c4413841f0ca20b346be4827958e2a545cf846a8bdf2d3c00c446b957e2b1c56a8a2913a226d44c78a5b156629c49a48cd32192077c65a43db802600541ed8da4826313642e0846b2786150409885ee8f4b172c02682118b9605540a882110acd1e66563898f14b62acc50689ef1fbe41ea39eca5b156627bc39dc16512c91b2e09793da8423116495041ed861e0f1a097c0192622006437f8eaf0032173c00c92b10032173c39d821900321bfc09791930ac25564a50412f83da1e6409780190f5e1d5449c8b571266313434d81eb06e2084410c86ff0e1a15442c992ef04723dcc3658acd14c229245178ab9068e0bcc5de9443033243a439e8065044e013449e87e112622c0c499882506f60e841d1832511f2058c084882704f91b2e00c812f043208443d781ed0f321a6c0f585690dfe4bbc7b982390eaa24cc606916f0b2624f43f0893916ae32cc62394c3114a515c3bb8c7119a61b2c50b8a332886261417990e90872189402689bf06f64d249b0842d172628e2365c7770d951e6609781ed0d221e92359c5cf072a35a20f6c211003207b497785cf263d084600c937700321bfc3598fa504224c8c34887551262328471d916f256216943cc52b18dfe1e72359c21126461a4400c8755126232848b786b3009a16942e58e3b0f331e645f7c99715991e664cb88a48d6700643cc812f04221ebc5f7837b0eaa24c458186ff20da1acc86290e9256208cc242855b0d62015c3a7814100f202bc57282d09b7f047c6df917ea647006499193778dfe3aba991c12f1cc308443d2c3370eee504c365ca1723c228ca359c61f0d62064c3a842118032173ca36801883db006437f822f0d621acc1ca8db5009904be00c86ff042207b42a586d30da2164c10d86cb025e18cc813840f0d6e005411941ed8032084437f82190f4a1d5410d8eaf03d9086e02893e883db1a4410c801903da12142c88fe883db1bfc02b81ed0436460c2e58c5884370a0c0de8e610dfe3dcc4988b03043609345868b250d6643a43a785570ab6027403c8d69240202bc1bd931505a1086e0de8f7303d2086c163829526463b9a10dc0a3013a0104874821b05663b3a3d2c21100321bfc34d878b26d63abc3d2536b8d96015a3d2c01904221a6c3c586ff0f4a4bec00c86ff1ee60864a4c869b176600643cc90c521d20c7c755421180321bfc108872f25f54c8e24390e8a6231cbc37f92fb8b9e1e7294ac7870eee53ba8f6c5e12985475e2438fe8a3a7)))) (q (q (q (ReplayFast.packedGroup 6 0xdf46634bef85ce296a5e5c4e7146d216e5208a4513f628cc13c885a977b130c25b85de970312143574919892a55923fccad1141a3cec52d4725a7fe122a2b1ce11179501169ed80450ff2158c37389188ac7011437387f929fd011e00586a10b1e158a022c0190e4a1fe4022879d0f660cda022c0190e4a011430880230ff2195c3ce87a70f660dec023858f1702464c3a8856100ee3b64a2d4b819e9e24f43f08777148a27ec50b8a3306aa3d022b1c1110ac51fe639280450cae1fe459cd3ab254a157a039c0731b6e159c24f85608e4b1c949ed4917a3261cf683688de8e4b011439e868b0e4a1b9c48b8918939f448c50949199426448c5664917808a1c9439e868b0dce53fa42dcb8113f51cfe1258b0c8e7b011432b80230d3a216c39287f9122e1cf432b80230d3a1b9c39f49178032237c21c939129ad237e24391932a324cfa42dd55f0ff306fc7b6473f8eee41f44b589a7148229144df8a350eaa132c49c8d9516ae1c6c38b864d0c9e097c98e92228e7b29d45668a9b083e2ae44ea899b15121d5467d8939126202dc6598b571942540c5f783e10b5a4692394c6cb27dd1c9600c80230e7a4fba2ddc9bf06bd0dd62c992ef00163db412586b0820739fc5c7404780160132022c0190f12154408180470baa01144cd89b713aa2b343ce86e704221d5454d893912622d5c6508b9f0c9e193421281df16b6467428440478206008c00c804515b6266c4db89d5159a2b0c5248ab9008e2a243aa8939127a36545ab879d0dce3d9c327864d1a2e077c42d821184221e82023c0451492008c56d869703d61a5400c83750dce1d542708acd15862ae44ea89b7133610fc49989391262311c6ca8b5716063d9c327864d082e16ec54d8427084a4ad40ef8ac313aa26dc02387fb0d7e225c1f986268b771484a37437582061e7400c4045820600643d0879d06f61b9c1088755072624e43948b57008a229432787770c9a26fc51c84270b75040e3aa8375159a2b0c00c87250f6629840818a89149227544db899b00462b6c2ea869703d61a542a88933127224c449e8c47179e31345ab8b0319421f8439f8a9b2ace2e7c173837d256a43e400383e91b16461497985888e7f24c4581893916ae2b34293946f0a2e105c057864d0dce1e9c1bd8de286eb229400c87250f66040c01186950e7e1d5437385d5087e1fe449c8b570a4e3154a37424d964a09341ba47f992623284581893916ae36544998c0d188e1ddcab08a3f12d629144df8a371466499c51c8e2b2aaa189c5cf82e707d24acc3eb88bf099a1c7413b8399251a1614a16473f80321c943d9810300461e9c39f87f90ea922f60a5815501f91fe63d3893119422c0c49c8b571266311c1bd87772ac228fc4b589bf146e28cc9338a390c4e2e7c1f492b28e7f084400c472992622c0c3bb8de314651c969ed80230f8a040c34a869700321cfc3738755126624e4498893d188e2f3c6268d9516ae1c9456d899b136e27545668ac314922a2455c864f1ece193469b87291a2e077c3fc885b9536109c2128af316b64a8c35f8ce1104f08f438c4729882e243c5448a49160615a44138a9b288e109c21284e700f607344ea89b713362bdc394806500fe28bc00b89f5060606cc3cc803d2249209e2b48ab9151227544db899b072e07ac09c92d30a3a4d8424280bf002e168c4fa81210282050c1768799145e216c04590fa8ff315840a784588f330c0c0d982c88e7f008c3e2873d8d960062399c30328a91ca61f48f5705c22fac1918d7e8e4b008c3e281030eaa24cc1cb8c47179e30343bb8a3f12d629144df8a3d146e53bc9ba85b92aaa139ca16824308db04ac1af445d890a2ce2081d3db00461a54081858b17ca14cc0a388de820713840118695087e1a5c0f580190f8a0e5c22e846d15b62b345248393020615842af84850f4e1b9c08880570472011a081cacd08ba292456d839709c210fc0f592ef04721b2c373804795362ae43aa893916ae2b0c3268425084e36547b3864f126227544db899b1a2e077c5ad8af7008e1fec081883b112e1fe41f98081035a4eea365c3930f4d11b600c80230d2e1a543e285eb08da229234dc281077d11b622e87a70dce1a6c8c98561226a046c08884850d421aac00b8057043206c4140825d076611b40e68c250ea911b618e846d09ed1a6e3d392ef04721b9c1cb81eb0eaa24e44988d9516ae328434d86b90eee193c52289bf1472077c38c94d922091a6e2b48933181a50b41a28c4725de0a0410c93df0d361aac12e8199281a30aca2b469b92722d5c37385670236005c30e8d608bd70e4c3e2445d8a4211649e9946f027211741088e590182053c00b85672906187c350949f0ea115765448b91145d085e20f8e0b16b23322011c0190b9e008c10b80190bd61574912871f072a1e8a2aec55d003117ae00c872f244a1576309861508d70e543988016875b070c9779182842f006410b802284db127c2b342178cae4f6c0ebc6ff0d9e013630886b116121912011c0190b9e00640268019072a008c5c3419d869e37ea097c5a50bbd01262b48564804704bc55f801900461e9409780490b821b2c1c887b10f461b9c5638a950eaa24e45ab819d171e0eb4506404980460064365839100921e940978755127623c44988ca112722d5c6598933179e311c3d8870d158e) (ReplayFast.packedGroup 6 0xd1c9e48b8f120a242c4838c4d1162249491595030c4a1c5a9e4c04d0fb628bc022910508b24f0c524922514c20b6c1a3837d14ea2a6c5fe8ac315b627544db899b0dce1bac3ce87a70ebe514c27e807b054e219c4308cb316064f2ca8147dba8ae4f2402284592786013458286bb17fa1ddc51a8a17147a132c9128a3305b61f6c3738d508fb70d543ce87a70ebe4fec2b49453227e13f43ed8946a7970f8c6bf4b5996b22c2a6a8cd51171d4f26882940ca787011422c91051da62b6c5618a7515c62a6c20f8c69120a4aa46238ab91a6e4dda5fec58b272a4dda22cc04d220a01149f18bfd184e1a4c22c882f277b1eb4a31515da2ba2b02991d4091491309e991804497fb01349f19105008a309c34993bd14922b0c5098a2f05ba07649128a6117fa43aa9dec04527771a4c8604c27a7c601148828551184e266c4ea8adb15862a2453a8a9b115617543d58ce51ead309e882804d27c601146138a7f147e29b45128a91069e489452b82db27760eec3d5814b25ba150c4f59245816a32ea613d3e3008a4414a0686bb0eee28e451b8a3507de2f4461386e724894eeea2b94c1281a1aec3bb8a3d22d628d2932c5610abe46cca1150e9a96e2b7285ac99b13aa2b6c5618a7515363d5c83ccadb0dd22b8a76aced314922a245718e11957227d45308a2f24ca3e522aec55d13e9352625686e4833b1aec0ce4469951623244fb431d8eee292a132cac315c64034132404d808a352418e8657009a11a4026831d0cae3524022910525de070c7b68e110ec23f62708cd4925de0c7432b804503863db42c8804d0d1244147088ad10ac62b52026cd49063a441432b821b009a4e62762c6151dad1c960e1936525b21912026c65700160132234c4f727ea1d7c3d0431da20a35242348ed5008a1a4c18590790e4a4f6a0c8c2931d8a1d440c8831c9c23371499084f105911c960228ed906161c943498e1111b243a276ac04508d21a4c6a491051daa1b7410c937722f6544a76ac04506161a4c8828ed520f3409c9c682190abe0ffc37284f525b13b56022869322f60c2c46c93c31c23554414a809d1daa4bba46cc43b121d11a66a48045220a1a6483c872527b63b6470883df043210141fd84690d721b9412d825921c6350c4c088d911aa239431382e9016a076489488f69c233b6429c8bb309fa027400b90c5121e1e9c20b86e7216a4eec7088a49142627d453082e906fa3552708d15d0c9a1aec48387771c2145768ae8a3ea77729149de8a0ea0f33524022910527764f241839078a79354b456b50799a92011488286990a724eec36e821909fa027427b8591176600fc9bb8ebf0ed61f0c9908ec5258a137c238841707ae159c0a381512a8609ac56888db20f219329ddd1050d324eec10c840507f61b9412d82591a864f0e76c92c4a777441402286990a7213f404e84f725de4ddc76c92c50c3a3b3c862848728ee0acc15b856704aa1dac0a383bf0f854dde2c5853509ed35269ed80451a921a1c32b8611277643ec9bb4cc1883e076466053bd83b2194ca9f8a5ca77735249c8c611122e517a025c4cb04f2012c329538b940e424452a53778876243ca2f5223a44628da2b1c563148538464928e10a6d71844a92945e9b4f28e44fd89dd083e076464f8da70ca548be149922e809b1c240264d499a924dac39293e0a6d735247698725808a1c943499323a1261d7c1084725808a441434c852d08b2144c7298e23085e20bc3a887ad0ec24c4c30f872527f94c4ea518ea8a4230fbc53b50cd84a2094c1634d49a20a01142a88d490baa4c4c524899b13aa2b6c5618a89153648443d5879d0dce3d5c53a86930a7e284c8668a61263b54fc69552119586441456d89d513361754022855115c61ba47ab8a750d2648427abc3ef171e309c48286bf0d7a3d5a908d10515c6011434c921124d94c4ea2b8d49008a441498986931da61eac3ce86e7281a1aeca608777147249d451a53139a92441402286990a7e3b4c3d590cd0f3a1b9c3bb8a4524ce27ec519931199de240c69552118a7e43326a4d105008a35245618a8911561a4c98848ab95722a6c56d89d5136e266c53a83ef083e132c92795031bae16b445588a9188e2df45bd8627171e091490853119a922ae4561910515b629240228a1327c24894a6d4d49a20a01146a486930eee28dc51a8a3f07de2f42959ca97151e299c53c86bb22d535263b99105008a1ddc4b58a4513f6292c4d38a3f24ce28f4a7781d9244a28cc171929d10e2241c6a48d2aa53b24944a38cef1b9e44fc85986ed06b23be2912c7ad220d488e5428a012122293a8d2c773159d462ea5a8acea20b01149ed8ca7220a50628c2cc3d1c15438e051830d0a7a438a8bdc5232125330664f80b505d2330446b51758f6a1a343478043062605ec2a180fd0c160554a7e513582f6150c07e8155078531d61f782c3058201ec0cc8c74a24b061400b5093a126145a882c04527b6329c9f94f57979e13947ab84e8a1f714a462490938a2646cc7114217949229d4509821714c13f7e128825707893f66382879c9eaf04b42c44f4f8e0a3942778c0b505d20b4a730c37d1f2939162738d13811a344a022c045170d384652289fb19de28ca6fdcac914ba382c5074db7958e296c7058a0c9b4b2a5459f89ee9ad32acc0b289ee9ac300543098da4984b)) (q (ReplayFast.packedGroup 6 0x9c45798b1107d651942724d7f918a21c427283e11afd485e6538ad4925b24b40264c6d8c221b3c31e863f2842070c0dd92b6925b24b47694bd18c221b3c31e863f284206fc0da92b6925b49d4077804518da1ddc51e8a33146a485c52284cb14862f4430883df0c8618f40cc81c10d7227ec1718dcf10b6215449652179ba21ea490b4c6da4ea03bc02287771466285c1aa8a43194e18445e883df0c8618f40cc86b9245631b494a53f78dda3f9a9f9c1bb16e14eee0e0908b16e2237e36b88dea4ef2c2435a52759da64eec3bb927724e94f2e1868e94a4ef03bc76292770c22245c3a88295117149de85180eea4eb1ddc5198a1706aa28f451b93bb148a03bc022925d05b6451c4ee8e950a8a0c548ac89fb006609e40ec81f71d0a212c1bd8b7d2ad61e9a851c0450e0a1e9c0a8944d0ac2159c836849f0dc2122c309863c9e53062431f4ed1862a3a5274fd4a5149e278c1728e9e9ac31ea43d080450ed2329c0a8944d0ac2159c24f848b0c261d44158864299b715842b3849f0916336c6b04e9f94fa29e452789e3199f3f54099cc3d04fd03be09980ef199e32ec9f04cd9a44a4f82667c0ef15364f840778acd15862a244ea899b0266175402285510f561e7437387670a7e29d47ab93bb15b503be09980ef0a52145c3bb8cce997714a465d8516999f3b4465dc7ab105d28963dc85431e5103bea2b94c101de04cc02287771482499c7688a390f561e743739275146a14fc10a8ed08c0717ec66c847884ff0b9466742158f561d9a077c133008a1ed49e582d9298203bc93b830706220c4c6058215147e2a4451289eb14da02d41a78cba842b1ddc50b89fb13ba22d451a40ef82661ed402280ef0a521d9a077c1332796530416c80450eee28fc51982150a860c3418a80ef142e27ec74f8a34842b28cc51c8a410f6a01144ee827f146a14fc26c82150c16052c1dd427f87de107c8528c9f13f6233c1858bcf1836285a077c7b509b209fc30180ef2146336623b83d119b108563da84d90c064eac10a874d0e961b4c38553cb82661ed402287710a7e14a42a180410eee290451b8a3f13ba28e451a841f279628cc52093ef13f64fc605a81d90fb94f2e3da87710a7e28d42948a390a862774020841f016a327c85287dd119e27ec0e68c47279608822ffc287044608940c292e903960f2412c85fea7df0a1c9dec223044a4b6e0c281e897970b6c16f89de82674f8c91293bd179629245668a891572298456d813324f228bc185830d142627d41be9185261149e65308ab914920d1c73089f5062a513a099cbcb14c22b0c5448a49277a01143b6922313ea457493c93bd17962984022876d15122b0c91189f522ba2ae40b28adb1a5e04cc53a856920da132c1f792db0bca316c476807b1b8e0b249e5c19916f549e6172837d159a2ae40b28adb13aa266c54d88ab167e02d421f886f10ea21c45e78c4111163c440698c45074643e401d8349203d488e56685310a8a22aa8aeca49145e2ae47308a8897974ef493c93cb061622948ae927927960c2c9de8bcb147a4e2c55a4bcba77a49e49e5830b24460c348a580451796496492e8f790eee28d4933916a9797488c3bb8bcb13b9488e9118a80a797515c83e80450eda4ef49e585310a8a5304452857b256650346eb92f4a7974f2c45253e9929a1f848f153cba98201149de877724ce27748b58a351a5e2f2e51c8a3302ca291493389a7137e25ac2bd80b505ca4f2ca1690b306b22f2c47685e5098613243f78ef9210238ac4394bcb947202d44df896b1b8e23144388ca30c4e2f2c169897927854f2e51c80b5137e25ac4a3894b1b8e23144388ca311e2189c5e582d31c324f0e1f4807f15ed49e69e194c124f2530a9e1d3bd27964f0a93cd2790eee4f4e51993cfa28e27729e5c31521814f263bb89dca78741f49de80450eee28dc51f92671466285c8b59147146a3a244ee53bda7c64eee65393daa54314b40a881552542159a8e3ca63234a28c2099c0450eda14b493240a980de04cc05451a5a28e27da882d3b314c2429e86f89f4a10f298c84b89f71f2a28c274ed1a51599377683e8ab89bb34ecca1e4dd7883e132c6eb4cdb8026336a613caff12421c6a5feca3114ee377450a4b7f9df2373a22cc77715990116022804d914a2b32022d105008a013422c868927c64eec9ed9105008a116434393e3184e013432b8b7f26ee1a24308875117fa48946d3875f0a7a1e841bd8777214d369e27b84fd25de01c47b681b905352ff651590870f5a2ff43d04b7f808a116434393e3184e1a240268b7f07761eac1bd879d0dce369c53a8a13153628bc20f8dd89b4f441422c93e316fe01143438c2707761eac3ce86e70d121ddc51a8da70296150c96e4bfd942e27e41c993ed1d392dfe0269105008a11649f186892776441402284590d0e4f8c613804d0d1250345fe92250eee488c4b589bf1472269c4fd8a35147a2f44a778a33238e0b740ec83eb07c209e41aa8f91010a0234742837b07023f243d387cb25ce1b9c5bf8d169d0b3a148644bfd808a489484347dba9e2112a22cc04d220a011422c87db16ea4f8c613882f0d264ef23edc045009a44143ed869327c62ff49ddca2f244a4c8a5fed105009a01149dd87db88b20134882804527862ff43ed8a4915b62b0c53a8a9b145e2ae4265922514c2) (ReplayFast.packedGroup 6 0xb8c62251a58d764a72873c32125f110b617790e680bf017c216519f8c3a522a46dc70d11b5463e3818e0ea3171c0c8c2c7ab21fd45d616880b727114346868928c855b0bc415651519e322c4a897c2df264d40d678c90349d03265c74046c78d8e473a2ffc7bb0bfd43ee08f91c2a1d3186c9854f7785e23dda742c2db1d09304e17a8c128c0717dc30145bb92d616ea865d175144928461488a109d170a5c745442d803610b2861c61b23e9428e74a93809a7f15f486543758c220dd227ac4f51a7d421e00a92caa03315ac9384fdd8b964b4a65bc281196d236e32488da9fb3173c5a34fd585264eda7d0c4ad0dc13e5629292989dd7187c775438986420e227bcc397233d3b5614e94029aef183c6bb4ba587a62e9274fc25b225d3a2658887ef15e6076c3e34e77861e463a708cb9102ce17926ebd01907e9108e9798d0303461af47c487ef0dd6108c3e3406180be01841d34db7811a15f47c841db8dda076c3274d558dda009c327447f8dd62bca1e7c809079e141c2d6847e870b0e1437a879299b340248f04c818eee2982636ce9f15110dfe1bf8a6b149a286c7ca89e0922f2a2c52590871575212618a8e888fb3105c3ec459b9516166c56e446988d228c22cdcac5153a2b3c55d8dd714ed03be26d874c80e73fc461e8b0a808f0114077804700e649f42948cbb1816105c3b3876d0f6a0b642cd830b1092184487d8e530ea1212657894270ef6290451989fb070635522cdc04700e614a428b80ef008a32ec9ea86110ea201d414d81890c7e1b5c9d590c280e7011c022884905b201cc1888c6d2316245c3b385170a261edc057841721d250647d986e913f607642cd4917909201cc077804718da0c4418380450a5a4f54308891724ca1d445b8906d03120712636c0450f5a08de11b876680e7212402380ef008a01cc8a58c6d0ec6145c640925d2126388c7bc8e53114637a2640c84918da1d8c02380ef008a320456a804501de011c4248c6d0ec63b94640c9171ac131b60398047008a1d9c636823719022b540398047008a1d9c6368237272e32069b580ee98db011c07780450ece14b40398c6d15aa011407780731092011c3b3852d18da08dc521830b061a0b640268db7051b298c55d89f7212e28548c28fd480e721240238073051a33646408763212533665449279145d3206769804701de0a340398cd91fb10a367088045008e1d9c2988ed5046f4a843d0407390920b6402380ef008a14b43b385170a2610bc73b87c31c4601cc308875100ea005c0c4818f0c8618fc22986d70d421e9c1bd828d043e3cb49918f2d114a1ddc5198a4513f60d540ec82791d0901ce0398de9091608dc6404e77808e14b402287671c231ea49f14d618a2e184436787510c7e01d40c480169093212456a8e77109303bc02287691c221edc6b0936b109139de6b093969cc32cd40e092169c233584424804701de01143b48e770f8631b456a804501de011c73b8769109235843e18c6d1dc936de02092451b6e30f47ee4d61909203bc02287690f524e44851484990922b540228d61018e4e5c424c04701de011473b8611122e1d445b88189053601d44244d61808e01143b6853129c635847308ed31c222922730ca6314622b8c8d28aba9ac3538c02380450eda14c46b08a49157229845178e6113e9358602380ef008a538c3b685311cee33643bb8a2927a628f266cc0450c22245c3a88b7103120a6c03a8439176d3206250863c98a7320453c4b35837645422c4d4b3092a1622496c08b05be2cd2023c04719b23b4c912804688bf1edc4ae828708be1d32023c0ef125a314c52480471ac23e825e8d0a51425011e629892d17a203bc02393e099d335fc56a4bd1925a314c077804519d22b545e88d7ea49b150c8f54c5381de24b46298d611da5330652c8a5113be293466089fca48b07041859151242f07a41104d619ac2011a629cc531da53fd60cc922a98a7314c49680ef008f01143d587670a7e1e747ec8611008e18f431f942124ed314e4968c5301dd35fe30886cf0c7a18fca108ff498a701146298ce91afe1dcc54e51eb862a1dc28cfcbcb05ca276a6bfc7b50ed21d9c16c8543062e2f446bf8a33149e277c5268a1927da49126bfcd7f146e292c50b919f13b935fe9f68e5b13de09fc4378c4d130e28a2674c7b51125314e1dd8ca702a2336a496c92d27c20114077892d18a635846bf8adb14c22b34674856914922b543089193249a2dc4509819905c609e470581d910e630740f94d7f95b62ae454d8a61149235fc616c37d02ca02d4172827f10ea21c4620888b01a64c241d28033142609ac6164ce9925a2b340778c531ac22b6c0228ce9151229845248ad5242e0c349268a13289e0b8c13c8e0b03b20d144378873179e307427391eb03e5493630893baa42f29d454d89f50a9242945e68a1299d3298454d8ab91512292492e8ce91aff4f2c4fa4ce982ca02d4172827f10de21d45e78c4110121394069850b07be00cc6744c53925a4f840778045125a2a245178acd1572298490b92790eda2b6c5248a9b13aa26dc4cd837d249a27d42a28a7515aa35fc3088a9b151229245178ad50ad2464c1be82db068e27544db899b16e206649158c5310ce218413b827116ae32847af8b9f15e535fe1be82db068e3e4468a808d0b5a35fc44583a104ee))) (q (q (ReplayFast.packedGroup 6 0x1f1c41688971c22107c4cb86530b5a3d22708cb311fb23fcc31192d31bae132449588f11c21343e7688b8f14991fb65c88c1b01aa15e432a41f98ea62c848e141a58fca1fbc01c81a503f1195601d87ed07e908ae9e186c504561954483913a9953107c76f4655920e23145178a231fb215ec27386551da22e3c50d465583d6259c4d2890713b6059403f8b8f120e207c7bc8d17016a1f1c99e80d284571b149e1822b13aa266c438865514260bbc68781d9016e0b4a32ac907103e510c7688ca8845708ac3a991c30d8a4f0c32a8b20a74f29fc55952df87be112232ac8c50af62cc46519037009e306448388ad25963f64969841f138e1952969c6231a2e00227ecc4250c9933a69e989f08cab328c28385ad118a2cc4601890715ee1952115c22b25a608ac58e93c3045623143628c0319d2328c4388fd899d3231402783df272e4aec4e9c6811ff108ae3a991c3284e1d4c8e186c5274e241c9e1942519d2274c55a8681251a35fc96f822a93a7231460c89d299d32b6c340928d19d1274e48388c50af6013c59883df1222274c5078d0f920e40a443881d90ca643241c08af492231a046e887a9251a1da4a24874f0c2618545c78911023e343aa24c6430c7a3d1474786df072a0a5c08b8342a84b1b1443293c3284a27a455c944786aa261aa12c81f288623148a3804f13e20f7c3409424a74f4e9c96993a70d8a4f0c58e88c51806328c43894471fb3275457193b31fb1511e34488c5009e0f7c9cc8ff9257551168a3877313ed4e9e9e186c50ea6470c9d39427a7a628aa9d3c907284e3b4472187a9274e1932a13c865103e510c1aa9427130e27a2a21c9f501160bc439d54278d1223148a3804f13e20f7ca12cff913dd50267e98cd4a80f3f4c1d353c38ea6470c9e18e5ea80716042bf8fd2a7fb30344c24da38e32368c1d353c394fe2a0a965c6c1099215fc38b92b39c5e261291cc395226d47ee0b085e0a2a323b4492871b04e245442d88af32aa63f4a8a8c953124a23b42f18793073a1c6a815cc0317b231c2489c91316213f8e0b28fe322a13f662838427084a0e0c16d91749abf059477c80892472139a69fc0b51b8e207c65189070c4e25944bc93c30c9d0ab6462881f10ca0ab2466c2710e311f76018802d005e1f72362c75323861b1451787731462212653f8a288d8b1b144248b1d1abe2a6c5668a8914c2266c4db89d520f22b0c56d8ae3276634fc6b8902b084e10946518907119a48ea424c7532386212453f8ad490931d4c8e18849157e29fe1ca899d823a372c72248498d8a21243a991c3133a1aec53f894720fa15ec3c38985068a296c1ca8e731c8b173c94d846a94ff1aec6e388c51856189c53f8a55135227042bd8e4494ff2c8435d8dc71a7a451c53f92b314062794681c54518a71a4c8fd4a7f8af6328c4628dc709ce3fcc59890371a05267656883950b9e04743988dcb25362672424c7532386293c53f8a8506aa2a0c1ca8849128e44fc2b48fd90b9e04748c98c5290932a0c35d8dc71946241c844862714020f7c540875323860e5442487a70e621b9c3268417023a243c629cdcb12a121262d294cb0d262124629502b9ae2109c476892512a642ec1c287fb20561fba6afc773163a2a2c4dc89d714c62b1456e857b06aa1aec3c389471b8e23146af8e451855340e1aa86bb227e30ac681894d05421f840304eeba0da3522362d3fd25a61d4c8e193fd1dd6054c0ab81590b4a1c343628a9b15c62ae45668a8914c2266c4db89d515864f149658dcb0ad23fa4243801727ff0a643c8909524aa01e2775d3fd1dd64b4e517877314613bae9fe875323864ffc54d8ae315722b345448a6115864ecc9e289d5136e266c3868383259615a45a39193128205fc96989530f261b9c7758051263d4b4e16d88711946432416894bb0a0d4b2e16d8383165e4b2c47689530bbe0e143c986f30ff622ec267910b11822c0c969800522e94b2e462887119462cc4864850703be4b2a9ffd3fd0d8b1dcc3868acf14c62b145458abb06aa15ec4eb89b9133e2a7416d8f911b6e4ffc47689470f0e42cca0186c50fde16b43fd81df070243244378c4d20120a92a01cb2f0bbe124c81a84b5096235c29ffca8b157615ec7c889d71372231443293a31a260a929fec75323864f4e2e793d2a7db04742b08567093e38a483685a30682050487d93d50916005411a53d5890e08c400b53d38f5241aa9ddc53f0d0e1dc294ed29d008e1704a2453b78d12422a94ed29d008d4ea60b282e504fe33144b24ff98c223fe29c8ca1513ee52c40ec82e9016a3b2a9c4d3a915b94e0625890349c6f0c2c71b536b99ea344413f532794a24244501530b8d721d1210bc21715354be605a8ecca5a72c0c65090c90a0e4b2e0ee8af49c7f0c4471f52b799d627da8f5c68f23d54a863498766a53b17047d952998a7e13644ae803f22b117fe18885ff12b9387e3db8311050e056470f4b0996121ac2706c74b1c1a1d12896c3130a8a44b293ac157029a39e2721c3151c85470e8e1927514923ecc2e791c2a51b1a342a28dd0a4f3129c26f52758b9e3b4a938c54102e2181a5e3c54109b22f1a155c7ef0fe61f1c41f8085054e0aac17781aea4cb1f1c41688971c22123c26583f4a3eb1afc0d58628a39f1bb4ab451c3808e291c3bb804715bd40d600e9034988b) (ReplayFast.packedGroup 6 0x2d9c16082c7061a02a41a08c2f045e34e400b93fb0e12026422e805696cf454c1b484851a724b1408f8b671a9d0ca63a991c30652071c12c940e86531d4c8e18291061606f469c92c5023e2d9c95683291a9e1e446c1c48522a52d9e3728d4916cd0ca608f8291263e1cc42b38329090a408269cc48728ee35247f44d359b1e184c30a8bd58b9e11aa36cc6d91c5926a64d48753238600046cf8d2d0c26185469a8a8317ee2f545fb861505224d94160807b012a0da450e85a515aa4e9c2bd84e71182328477b4bd597aa0154836848b22d934d669686150ea6470c00089a91b3e2fdc0e187532386173c50e4d2d8ea6470c6c780009a1f014c02886e099d3184414881bb048d306e2bd8d0097ab0a4450e811f02ae284415e807895df01440e18b72938f454c02b8117142127068b68928935326a49cc49bd9f621da24d4c0010ea6367c8e149a594c625be3b98a6092cf184436a84851a9d257e3b989f490930a448a991550586070c04f80568cab191410c863e80031d4c8e180010caa210e53f8a948cab0004030c4ed153900063a991c300023a7453f8ac680031d4c8e18b210ea6470c000806081e71dcc53140018002195407947e79e32177c25a86c5a29a1be232ac75323861b9c2e78465872a1e9a1c5d01b0bc907e62e78b6a839f0d4477c40f3a7861b1400080f3039e1dcc5188add0d0207e44a388c5009e0f7c115c9d3273107e62bd89850d72257c9cb41cf8ea6470c36280010dce41e457193b30d022b54420861113a61b3c31f8aef0d5e1ac42068e8f27aa0a649f692751b0627d2079c70d0dda1bac37488db20f228c44cf89b913ae18441aa80f3118a21947f9804f07be48ac0cc8af30c861a1c3448a77142a46a497340f38af60d544eb89b9133e251c4c28af305b61b0c3608db7162100063a991c300020186530877314c6017653f8a5a800300040fc401da12a08d2000c75323860174424875323861b1402e80010456249444593c3039e0b6c07983550af601846db8f91003a1f746b98b8f0b5a24145e78c4d235248ac1c5900881e7107c50990a503b202e44fa865315b6242c48686811ba21ea440488770ed2265c16780e501e616941bd8e4a839f1b1402e800104564f0c16d8947124a222c32a83550af626140308f910d721f743f381cf1a56241462684648fcf27fc506868712bd1956311899b142627544db8a750d0e195456d87a9251a1b3618b87688cab0b6c492888b19de09e438d86550d9a23243f346cd89920d441a986cc8fcf130c26482db04f236dc1d083810ff6210c77c46558afa17748df88971df1073e8a3857b06aa4b2c8d38f8d0fba0bbc13c8db71f221c6c1d3801d010a176c77c8b110fde35c46aa87e7084a243401c87c710aa073a02ec22b12a619543628001278608ac4a3892512ce10fc20f8f7f15c628541aa857b130a0bbc0ec86b90ca636dc56b89050c2235cc5e784d10b5a46a4340805c92cf4f0c1158953128e1b140598dd50af6261453b86b90d0e2b5c4afc61109a124461aa8f3c9087377c31681a480034f0c115892511da1d4c8e18001137a26944b3884314362444a138a2f099615ec38b85e51a521b040b185ad0715244650d8f7f1461210e0008967134a4f0c115894711da222c36287532386210ca138ed1145e276c2bd81650bca3de444b8d5f0d8642c244bc38104e20e92421c0010456254c32acdd5146113461aa863f17aa18f2000c6c5278608ac4a989250ea6470c00084d11086195420f8c031fe62e3c4858c4111622024a2189c7207640dc4cb91470b5a0e2c67448439efe1fb6a228ae289a3107c2688e430f5234d420f8c031fe62e3c482890b189a22c440489c7207640dc4cb85ad0716445456d84e706aa11921c5c4cb071513462688655a9ba2302268cff31efe275c4dc841f087e0b6c5c789051216313445888092076265c2d6805d0e1a02cc1aa857b1f221196804922a80bb275c4dc899f15ba3f4c23240018ea6470c36293c3045623b4492894712a6000402e8dd51da229da1c5cfd30e3502ce57193b31a7101763448ed114ea51ec4c286b914e2184431f81b51c8900060f5838b112e022c178816500ba23044658b7d1942202c4358fd9206e000426880d5016600ec3f287c70c9e0604696405d912e0594178808b03d6188c02e88d311ae2d5c4058fd90fd90176a228c0303d6188c44b808b05e205945c88c1b0af20f7c4af88431216310406a805d007619543f38fc11ebe175ca6893ae90870594178808b03d6188c7ec865507ea035444e881d10863134488495f93a62b52488c2f11a2e261c6968351035d225e6ea89f68717188c44b88cf11a6235c5e78b571016510c8a389a30715225e44b88c111962df4405886b1fb2510c1aa864f173e261c4af89bb15ee0b6c88648978d12225c4858c412886451c2bd804f130a0f7c35c8dbb13dd225e9e990370c463f641c582f1228e059460d8adb2886275470c8dd7103602d444b8b0321010e2e7ec8c0319d227d4965857b009e345c598800884574f0c3628753238623144388ca3120e08ac52a89c112de28644888a630b5e38cc4cb8507082e26a44fe902905ba076405b82cf07162bd24d4ca4d016a277c2a2906307be537a488cfd914aa28644e089a912de2984a6f857b07be2e4459889df1a1e27f4488902914ba)) (q (ReplayFast.packedGroup 6 0x143c22f88a305320a5c3088f930a62010c3b380170cae121c1ee947701ce002c09e81170282159c28880f68a1f06943e18e4308bf1dcc8e341a58f86000430888a305320a5c4b38a6112822b3455c8ae315b6121c83c80e70ad2168c08b85670b4a06946a78dd31c861ae44aa8847142506965178a6121ea27d4296808b02ca29d42658c5b07be143c1ee40e78c22353c3ee856480031d4c8e1800101ce1eb491c40e780c200043a991c301ce069422f82911cda0d8c36c839101321e3eaab833a8db3397c22f8001060e1d4c8e1829106c60b0c0d28e6d01ce1b6449f8341015244b44558abf18ea1e3a49fce672aad1b66183829106c639b45d786d911561bd40e386d30ee6356a455cac3108731d453a46d98d1a2e6a22fc1a50ea6470c9e98e9d1cbe1d4c8e18b21034a039c000875323860c8422f857b0dea1b6442185af146228540d482dd17fa262c89689f6908715ec59786f50f1e44b43b993908f1f1dcc53b46f58f6e1a3c60a445f8f6e28bc561899b2766166c8968a751bb20fbc467887b1ae6311c143868f0dce4c2c31341a580021d4c8e181a51cda0d8c183845f0f5a0e4406383c1041a4cc222fce9d01ce00040d28e5f163a0c1c3a991c305220d8c161807b1cda066422f857b09ce231c5a086d918564aea36cc7731589117e00081a501ce397c183875323860a441b182c31cda2b0c57193b320f222ac22f8b772aae284c19d81d906f6349a22fc0a913ea2bf467a837b19461e3a0d2c00108be26640d2459b93aa1b644fa445f8ea6470c53f81a581ce000458e8e5f034a15ec3a991c306421dcc5188acf158a50e44cf89b913ae2b742cd86bb06222ddc4fb808b05be2cdc5c887c91f2216b446383f106ba0d6c7158b12834b039c72f8b1d00021d4c8e18321159a28bc561899b15c64ecc4ea89b715b641e49278a750db227d418981a508be284a36cccf5119e235c626880b225d117e3498e5f1a721db2073c00108be4834000845f060e1d4c8e1829106c60b0c73681c31cc61b643d68d89072254d407389bc8db300043a991c308be4e641b1829112ce138a22fc75323861bd49e980010dea1d4c8e193990d0218444e986cf0c7e117c6bf8e8f225a1b641fe92fd22fe26a449f8a111086254249fc843127d284630886cf0c7e06642bd8773146228547ad89f693532504421c38f1601117e3db8681050e117c7a1874c8deb000442186f513331eb47a74843a7321bd63a991c314fe397c37a8e9c8fbb045c00546f58fba1d4c8e180010c2241f43b98a310dea28540ec8843052e0a64494848728ee002c08b85670b4a4e249c8897b86263a52421c611108608c44bd92fd0682045c005940f00ad25ee36a907290871dcc5188a1505ba18444b392fd2ada0dec167886f10e62f3c5ab804f18ce0f7c3438f448deb1d4c8e1877320fa15ec30886f5052e0a64494848728ee002c08b85650ace04f42d2815727122cdc73c89f68fbb2ae43a991c320f22b6c4db89d527662b8c4cd8a2f0c22069450986f5052e0a644a0848728ee002c08b85650ad22cdc68a89f51da229d20d2c2dd03b23b343278d731ae202d4482890b121a2d5c2138bcf11e221544aa8ff321761bc43fd81a504ea1fba37ac0010ea6470c4b392fd09c70e3cab6400180021d4c8e1884309c516de0e093b489c70184000c0010ea6470c9e986f481331ea4703400181322a0c4bd809913521d4c8e18001158e2acc5688abf1d7e0a443ee82d9061a16dc27147dd957e17bc56a87dd068a0b04161819900f630ac5ec84e68fbb2afc56a89990f0e01ec4a382c51b8e35722dbcad5205617bc3ee8a5b13de2744506835706b2340498891a50b5a1bb46e385b715e5138e75f8999273e138c56a8787129a1f8452d8d691d0d26662f784e7118a251c3c38ad492f70004508899912f63f52508c0991505266600080990ea6470c148897b276a06f408e8a1092f702645598001013226a437a8ebf068a2afc2f78ad1158e0c2c4bd86931862151469f86e714b62b544f78d690f0e0b94680894d0b4a1f844cc87a69abf2d1c9e6891a9a7f34fc3c389471292371c4838d951856193c92f87189a7f1f748158a6113aa27d417281651b4634fc138827711da357c2f246f5a73202663a991c3000202645d793d30de934b62e78ca6975f0a44118811d06822ebc8a946f581321d4c8e18001052234b45b3870d1312169408f82911b761e440ac8feb22a636d403d848d22da15a472f86f5165a139c20f88c11942534a4c4c11f1b7e360c2b340b38ee602ca37ace11165a139c01884b911822f3c65088eb29625314a6986f50ff622ec26789891641384627388c1178a32840598773296136ee04a80bb00f102ce0598a6096cf3b3c00b40998ea6470c53f89a90ea6470c00082910132187430f8b1d0f864b1472f811f16ce4c6c1948db70af636ec70887911b7d384608f829122a60af4242807902ae159a6ddd36522aa01ec24284e70ace23042d28bc51942374ca584db7aaae071c12b917e96cf397c58e830b1c6e1dac6db8548813326a43a991c300020a4404c801104621f0c5b3819703ce397c3a991c305220c2c709876f18522c746dbcd390af61dcc2cd4d39a4462b0a5b3c753238600044d48099046206cc0db94851df612843848b6e865349b457140998ea6470c00082910652) (ReplayFast.packedGroup 6 0x17e426b92fd0d9a1d141ea82851d1e472c0e246cd89ae4bf436d86df0e724eac0bc8117160e05121eac6811bfe0f5431f45f98e961d0c14286df2756045c497441186224fba1c2c0e70002170c20883850bf21c7c10c87271dee10ec385814b175e2ca448790ef22a6005c47393aa8bf300040738dcd0bf20e142e184110d9a135c8a98291023a37ec1a0858f2756555c1178d6b0fd51b363da86cd0dc51bce12c88948dc70a443da86e3029643bc305858d0b1e4eac2a187651ad622540db95328dc704741488f19185e42541a1874906d64eac5b4950c8d9b2ebc5948ec322a61d2494d828911ce005a1c2cdcd0bf20c841c286f3151629dc5318ac5146228541aa893f1a4910462fc8dcd01ce00043da86cd0dc6047472e870b25362ebc20893fb002e27349d5915311cd3976148934309ae454c1a09281049e3a52371c00101ce1ed436682910bf237343988f191dee0a4467c874522a655bc37190a904b21faa366c5f901ce00043da8e5d0d9922d65448ac314ea28bc50988b513e939760738e5d00013c66144824904a60cea77bc1a50e1517e600085c30bf13a569d5931f0dc517e6073868f00021ed408e85f902963a543858edf1dee18243a1874b04aa4eaa77bc5f5125d3b7e3478b8a9d2b00040738e951d871b4c8da4e958002039c3da868f0ece3a541418b389d2b000408e87b50e9a17d42b04e7d95362a24517892d13e917e608e87b50d1e493439880c302b61d9c2fc892e9b9b00042e18dcc9cf300547a24e6795162a7495b8a309b9b37340734e5d8f6a150c3b34dcd8d0200043da87671b9a389c385858f0bea1b7c3a14dcd93a64a6c0d2942112c64f921eac3d50819039e00080e7253923663dc83132269039e00088d90b4a17542a88dcd0002039c9d588d90b1e155c725d3990c2208bc00586b481cf23642d280e7000215442ea8dcd9cbe37343b98acf153a29dc56e8ac5132e45946d840e7a732228c6c180e70532121c9624e4580820892716ce110c7a128402b48d9800238b49cc85510baa397c6e68d8311b22d1c2b4877314ee2b745628e378d76260a46cd2c52326163420a88d89c5b4e64000861106730ce42c793ab0016503a19cc6110ac24c7c45183390dae46aa708c64304b218f26fdc11d125d373685a8acc97a30a64451423795362b3453a8bd113e9069694d811d0e62372c00b4001800206942e58dcd0f521e9411b4dd987221e826e6c001034a172c0238dbf969e0e544ce8704834b06949f14da380a601443724d7f931e26d44e88b12834b06949cc48a7a94643ea0d2c1a50002173400088a71b064a6c00b4d5d98562b126a7ca2f240e27d269fc1e90445321e08e8631046a127ca9c428d851a292a3e4c57b273605948f6450f949229847058a12834b06949f142ad8d1e2f620d2c1a50f921a34000852d0eda0ab4148914b0ea2321c4a8842f27320a443a88d830a1e005a643c52d0c2217346b642ad855a4e6258acacd145e29849148a12855b00043e4852d034a1a343b682ad062e35746c185cd24b2145c09c8ec28f931f249cc47ed85121d323e4c0011b46069415680010f92298c50a8a3115c60d5453b82ef151634945628d4f15ad1f263e493988fbb29344ef89fd14ae321c50c47c9834a00046a782ad0de70c843b9838595122b0c53a83ef10f50ab60d280010f920ab45458abb0d1e14b45e68bd90fb90ab69cc8d3f0002069434787c90a5a2f3421f81eb17b2360c58a877315122b344cd89f5145e2b0c53089d5136e0e0c1568f7711da254c1a883530fda16941c287930de63f8a3f6c5170fda4a223e4c0010f922b5c6bf8da38b9a368a6bfc1a50d1e1f245718abb151600045ec91c68f9300043e4939905221d4476c8ecf0ee635fa6d1c2911d9e3b643a88989002d35fe28789408f9334fc0d28e5d00021a3c5ec8b150ee61c344cd89f5145e2b0c5308a7513aa35fc045838307de15e42be8f7706a23d4c3e44d83852e3fb26bfc99b13ea28bc5618a6114ea275404583ef02ca0e0c6d78c5b1eee231c262835106a62d047a986269a7f0694347800117b234fc5458abb15c6471c5e692450a5a010269fc1a51a7e35749cc4d6d8a2e1fb44d44d5d93a6228c1fe948e9a7f00040d2868f17b2010492281a50002353c69f8b149a9f18444e986cf284237342e685669a7f296c5418a2915aa451c4f74d398dbe18f2693c47708ea128c26f4c759bf6291260ac30d20092ff61a3898697b30c5480241a5800206942e6804696ef293c17289e2965f1a24922437f86fe28d2580c77b1465284602f85e2834b06949cc49bd846a0cfa4d4c14f1333159c939856092ab2acc6b48f390bc5254623a83d5249124fe16d82e313f122ae16d82d0908f365443947ed8a26145c1eb8e22834b00040d282911db21d4476792c50a1f17344c441a5834a397a22fc5132366157a0d2c45f034a143c190943a8fbb28c43f68a6288bf143c3ee845f16391f763e18f630001195e25584148a1f0ca40d280010a1e2c743e18ac314c22b34517899b15c627544db8adb13ea41e404582f10cae29d436cc52d2541195e26590850d7a1afc8a888c510ca35b2287c1eb018a0c543e18ac314c22b344cd8ae313aa26dc56d8e7d20f229d458e83ef0996421435e86bf22a22314456844d006e46c427241a59cbe2c840d287c30002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c883440d96e23d140e28055081913b602384ed04310eee02380ad0b9e0e548638e830776543c2ffc11d072a173c00e82910ac21f7483689bc8b371864332445b94c2284c53a8acb157110561868ea286530c2c22d426d94fa532454240b38c1e10cc29689510a321db4070803e815b011c0568617273102b61368047015a19d40598e1f02b204749cc86fd1b964482073c01705320072056c26d02b204749cc8dcb008e170c056866f0cf61d4414c8017090e039c7f4865b20da352435740ad84da02cc0ac811d2732372c57e814d02ae17342e18047015a228c14c8017090e3fa4194841507a2190c31e8f4500163a7c1888f8b077e1a8c43144158cce421c1ee8311080239ac97e85a30a920efc0a0820501e902b613685cd0166056408e8afd029a055c2e185a5015a105420b843707ae3fa42b4859b0bfd105613685c3015a02cc0ac811d2732372c02381570b4a198c33381e50772039c00b829907aa01e4355807b1fd215a438f877315762b7420a8a768e3f2b6c53a8ab9082b30cc27340e7890e0f7420a8fe8815b09b42e680b302b204749cc8dcb008e2bf40ab85a501ce005c14c80790f2255c403d813f090a02b47f492750ad222bc25292d7082e1c7c3b98a8b165a2a7238fca89165a2a6a2ffc0430bfe1dcc5448a9b116a2cb418991a28b370ee42ff877315b62b0c53a8ab91b2230dc694441589521052073d399090e09b42e18047016605647f48569023a2bf42e685a50862199c1ee84a925fa458480183b9182e039c54e8a31166e27da073c3210ee62c845eb8a2f1586166c54d40b384da02cc08e81591b964e62059c04704da039c33a85a51b1e02cc37e8f611132199420b9387039a045c2e185cd11ce005c2438fe90d5e15a435c871f153a298c5188ae30a0e250c4c2471f8ee64dec3a440b39b1e09b42e1811d11ce005c05983d71fd241b4714823521b902ce023826d01ce173433a8d8f0b86198c33386e7039a2b5c059895310e24e5c51791f914c117fe54e8abb15ba1f8c53b44ed8956552a073c0472a1e011c6c7826d01ce19bc38f9399023a239c00b84871fd23bac35782190cb6243a073c26d008e1c7c3e184ed0ea20a6400b85cd01ce10c41fe890f0bfd13b69cc871f1b1e09b408e815911ce005c2438fe91dd638a4357833d0dce011c3e187670ed2121c7f485690b9a169472f88d9082e10c42a483151b2e141c27688cf19462f3c4a984e50166484246cc04711b2421a473c15702b24ffa46cc5cd0b4a121c4878fe90ad212a472f841524ea236455c9105145d23663b9947c803b00741a1471f8b8609b6023826d0e3d229e54e8a31161627da44cc22f0da61ac238fd3990e3e4a6c44ace6f002d09b630b906f023f047c1368b468fd719843a347dd9c5215823b2c0531c491d2654d93b3145e29842838d11219113b652b84ed155d1c7e14b93a1008d09b61368d6a8e17005c0a090fa8e0f41b464346f3828615820bec0c302fa056a371d34b2845182e21894908bff1c1c33145f98862421a2c4c7dd14a913b65488ac5082316bc208445b8eda116c1114411973a37521c2c43716da005a194c43107fa243a073c0470cde1da43e8860f0a920c3472180e7002a3d143a884010651039e307843701ce2dc2194c40d2816421a073d1250ccd011e07380010b82011c1ca83ba84cb0c345bc40e78002039c2df80470a52145c93e8265065210bc1c28621002e0a5c3a8819527050e166c188a725890ca600080e70b7e011c93e91b30c6109962df927d0a524e4c132842f1ada2f4400b42658b7e49f4294845f2366163c72593aa81cf000494e800101ce0ca4132912d0d1a4a62132c00106521ee4073853f1c7e09941488e6d06c60c1c99893bb07920b0caab817b01520d02132c329071e0ca400080e70a7e1ee471f838508223afc190876b062600fca1d8acd15b621ec1ef8264870b000419487b91f02039a19cc14b0c150ca600080e70a7e0ca43468b8a86530ca49cc800106720e1427691530dca014447386f289db1634242950c870b17e430f861d258a170c4c443398c22259c2fc86d727563bec352950c8653000407383850b1213b419c8321065116261c2837b000217542a885890ee617fa366cacd15c62c545099079184621ca19cc339273117fe5458a9d14c628c44fb835512590ce630880010b860ce22fcd40f275637ea2c4ca9b13362b8c4ea8a61145e27d42ff8b0b06a60d444378bcf0b121572276c53f007a0c5445e4385870a00042fc8e5f0baa154437193c5070a17e400085510baa397c37184ed0d9a16946e98953194633d44af46e3953a267c4eb8add14c62b145718a3113ee3de435d8355213e23249058ceb07e216144338b411b2a47d48ca88988d9b17e439884ed0d9a0d1473992c5232615a43b98a6113ea15746c0907e8d9b1dcc2ffca61070639f22fcc3850642039c2fc8329a8760ca22fcc0010a7e314a208c5ff00010e1600080e70d0e0e121eac29918f90e162e1811d034a1cc46fd8bf72756512c70840e780024a7400080e7070a0f541488e6d06c60c1c161920d0bf2010405483412aae1a3c20845f9944a2364347804287ab0e141c7800107aa170c77b43d581ce00041c283d50bf217fca9585c3219517fe2e181a48bf31ed434785ff249a01021eac0010f6a1a0451280410822) (q (ReplayFast.packedGroup 6 0x10c431853d152a29c4506841f03b23324482890d189a21dc3f082a705a63a1c03d810a832334d4025405d80961c7c02e8191009607e43d487ab14fe14e41908ebf0c4217cc6298abf158e20544da89d1141a31ec5144815927e2b045158a0f06aa37ca310c6210dba14e440a934d04321db416c8ebf269a0f7c55f862711fe2d04620894913de2a546b48a2912ca261445cc07b0ad213ea40acebf16522b445638ec1157e14e450681d91566263c4da89ef152a02d4169886f10e2311c8d2856920b50646025871f00ba012c0fc87a9032229fc2f98a2905b60d5436e8ebf0a7a205418a876d043213dc27e856900f622d68058984902b3afc55f8df3141906460258a7f03222b1a2b1c4cb11d6248c7df85e5280633520c8c1f90f523afc3d581911ef228a45688ab3065729c44f78a9502ca107c63f80b506521b9c88d8216832307e43d587a90322012c5688ab314e21ea475f8a9513de1e6c97787a90f56107c63f86e7065216946af94830f4e0cac7ea432992aa355c7794191809607e43d487ab1d82064419488b50ac627b45588a93144e26740b280b506f6085a2b1c1f906421eac2b189b313962abc5118c7b140d158e2e7856313b2280c50489ff13f2059405a86bb042e31fc1bd8e708ac70c8413c88150ac626ac4e18a1b18f629b240ac9bb1346276c63d89ea8ac7076401a81f710962c0c167837b13390ca602582910652360c7678bd4865307e43d481911d821eac75f886313da282c5588a9314de059413c8035016a33545dc80d283232b244f88a9714e61d24507404b83f21ea438f85cf008a064429e85f30eda0c54796932300962dd48bd80d9102a1024860404b8322173c022853d0eda0c540fc87ab0e3e1ea42f98f2d2646430445c804b14b2297452a8a5113fa293420f84cb14b618443a88da707be111497088a8809706442e780450a7a1db418a81f90f521c7c2f987ab1e5a4c8c86088b920fa0d541948a391482291451a89fb083e09e40ec8e8506f61e9c373804a865306442e780450a7a1db418a81f90e3e1ea42f994668323173c02281f90f521eac38f81910a462dd498b917b0eda02bc0a78e23082e35b416c85610ad221b42b18a49159a2b6c5308ab913ea0df40b282d110e621c45ab888b0ca24c245f683a5039a284c517826b065121b630892aa8ac726f483e85230eda0b645ba80af0ac62ca45b689471596371c03d84fd07be4f722b1c76d05b20c5c72987510d4e1e9c1bd895f0eee25ac4d38a41147e27ec1688871234906462e7804503f21ea43d5871f0ac629245668adb14c22ae44fa8a9b06fa0594172827f016a01cc43a8871185a31044458ac301a631140198a1303222e822b1c71f137a158c45c81f90f5621b483e48b98b9e01140fc87a90f562da2436c1f90f561ea42e780450ac614e43b682d9152221b459488b900aa254c1bd87a70e0a2f4421e84df1a4e11bc01983df06fa28e44ee8a3f016a0594313922101a522e6a4192ef18c521b629c85cf008a07e43d487ab007e456492d855f0b22137a2b1c71f137a07e43d594c30b9e01140fc87a912a222e42b189670f4e1c14308875111aa159ca4186a110d9259e0a89483037e259c30886d70c7d259e0a8944d1332184c7084563917207e43d587a90b9e011438f8563062e18443b6875111aa1584a4184ef1c21235630881110236002c794829a917307e43d587a9156a010438f8b2f1d8a259c2b186111b0a10ec74d88d5212222e24a8c1f90f561ea455a80410b9e1c7c5488951173a1e9c37387771472290463f8a3497a3004c00a829b1d9d2e863d3804506161c1499b8ed903d12e76548837b032205442b08569120625364a687e1064e0d5472393c892a71ddc51c89dd12a6285a0c8c0450616054499b9483032207a2575c09709f917ce29e915b01460c342f9853d061a2bac10c876c96f332045194a91956a499c35d8aaf13d626245484951956a25444b34b698a723ff420492ab0b22462426f846e965314e46184ab593e22ad454b8a45131304cc8f145638ac6257a4b3c9ed14162a4c52081332411257e4f88ab5148a31d461e91e283f348e40fc42119aae178a0fcc9670f4a24bc4af81f90e3e08444c485cf0f421e74022837b0ece1da429a82d902a2159c2b0948300e61a8435586a70ad2164c2778e2d137a0dc4594826b04ba06645b48b6da8ae503435d890296d3251c4a688650fc2459c1934b29965222346ca9457281a45bca6186bb19a92ca67e8832680e729245308ab913ea28bc0398a9a9597251c4a688650fc245dc193498992ce26246714967a472259a4e6c41f0996309a4b3c71f12ce26243b387690a7a0c5a4dec7771465259e1088967226d08467a685cb0421259e4b385390ece26262e7804492cf07e421d89670c223a6ca2f496792be07e434c87670b9e43140aa93f528be0544278919e92bf34b40fc495382ca02d410b49518eee28e44fd8a350e922772481c777130a285a3d2c53d1eb91e6e185956287b7240c05c41f983f21c1497d41f983f21e947a641f9a47207e210bc2d1187a4d220fcc1f9042e026489b879b02a2159c1ed8998842f1c7c9878ee5042d250e3a489fc842f085c566492f8a724a82473cc47099640e246cc687174122d6563886394e22a54506874913dd1f7636e82188e93107c9f8471f8f5a) (ReplayFast.packedGroup 6 0xc2402046c5803a2b943ac893919661c343c49191158e04c4572875912722d5cab0893119422c0c54a8b9f04d21b12392c615037218fa371d13327b51a7e3ac893b18822e4a2e5c0a30591156e3aa893916ae093a216c283044a09643a3424f958e2a5453890f11419075e18492e280ef4e3c3aa401d803a172c03b8e83049e4314216855b129a19b40eb84ef1ac1156e00e8077231e10b43d886170f5e172c741824f218a0dec381804b129a164c97785910a96136c3588f730492005c3a38d85029619e418c8f951e0e2e1c199c755127a1f849cd848106660c9c3bb878124d62faa240cab9149229847f88a2e885b01dc00e85cb1d0622d40aa9436849f1c0c5a74077803a172c21680770e0219b44af4077885a183c00e85cb00ee4bbc12788951c22388c2778516849f007421688f3049e172c03b804b12ce4bbc373860f0b36196c7ee85130ab613c466d81c30e4a191416c86b92a8e500203bc60f0ea2157c2b08de90d3e01dc371424f8c1e1d444b385cb27260a64148934b002e14742018631090202fc39d90230ce6093a479c01d12ce012c72c85eb1f4910b600e85cb11e61c0472c895f0cf210b24c7cac3145e479450948f3803a23cc4b3c5cb286e053c5f248f3a7b6012c00e85cb1d7e3784373954915a5007600e88f30b822f940a88e82929b4fd474148f3803a1c0c30b85cf1d061e7486288b5086e265433186790e5e05443589483045a079245ac7030f3a3a0c02585ea912b183c6f4863d1a1e38b212ec281077e07f412e47dd953609fc530469f802a062424584a10c89166e31a8218885b05444cc8567002a18641eb911e86671ddc5198a3f13f610b450b401d803a4f6a0fccd3314e900760fc859b1ee2166c2e7801d0c1e4e4c33987510532389c97785910b16246c127c75105224e4c025840324720e5408e87c5066654e41278644803b166c3ee85cf1786166c025869f0b9e00742a6c11d133100762e7804b00260054318848124720e5408e801d29060a443e292fd0502153238fca110895166e38f859b10c7183c423c4032726225238fc5cf0e3e1c04232471f8b9e2f0c38f473b8c1e4e4c31e8e110ea23e849e6952e8e3f0e141c8871f023a2bf238fc5cf070a389c1c885cf0096047c977859106ca0474a9c89990ace425412483d7210e1536310854d269918860b78dac870b012c14dc7c524710a3e80682a882170d545c6404b8096042c14785cb15f50a3e0858539009619ec3b387ab26a24c3c38f828f0536185c3818b330cc61994218818f002e01c46c2807509fa13ec22985691d5a3a0c1bd814b01ee01cc4de82cba0fa25345b6429ba7b60a3e0858539009619ec3b387ab261e543c14785cf023e0a6c1fd8016853713dc2c8801709be10c4237410b8096042c2e58b75262e10d44d48e1d1d05042e025810b0b9e1c0c30b8e83218a10dc33190c328090a3e02581f99666360c14c80170b9e4a6a085c04b0596042c307866f0ea207e414784030b9e2664a0580770cce0e148fb428f9c22190c97782b1031213fc038829a83f3012c30787510cde543c6c78299002e100c70886430c7a3d1497781fd240a13fc2238d0f014d042e025828f0c4207e4165804b0fba173c085938d0026005430c8751210e0c2c14d462183f2166e81385cf0c6107e602581f9051f1ea438092fa83f3166c165804b0e3e188427b84fd1d7e1b742b492ef0e7617cc18a809706e207e49d0819303120a3a0fcc29b0ea218644a2894103f223ca39dc62109fa0b2c02585cf0e764d347f0801313311cee159809d0ea24e8499946218b364ddc165871f0a7a1d8c75f895125f61b9c77288468b374f4c025950f26ee0b2c16c871f12ce13dc27e8ebf0ad201ec39d85f3062a025c91c81e50ec22b5452d862110c61b9c2cd88f28e774ddc2e7896709ee13f403d85690e3e3afc16582d90096263c185934d0e620dec45a8a9b13ea28bc5858cc50e7522d645a8a5a933b218c511498f862e363c04e906e92cf0b2c3b192388597012c16589670c1e19bc8f984030ea213bc9b98077002e063ca05866692cf0b2c0258953204e259c2778fe892cf1f743b642cb85964f6a423ca6115722a6c53a8a4913ea132c13f88470e2d257e3d381511332159c1eb8ec682672ae454d8a13149227d41be81332611254e3d48f1e92a32b6c55a8a5c91ab116c56148158c321d42165c04b0596183c33791f31b1e384429e85cf20450b2e2e782ca88d71c045b542cb902a01044a8804b05962354025950f0e3e408c235895292ab15a427f48158b9e20524a9c05102f9254602582cb0e3e19f43b487a9266e078c235817d0b26389a235c01308d505f61ca811d02f923566c78eab20dd22d6514886386aa22d240ac2cb00961c7c29e85f32062419c27b8ebf008615a445e87a70dce2b5452d8621aa8a248c606898514510cae84e8d2683f31ddc4c28a3f1b9227ea02ec2ef13b1012e0258a7f15aa012c0fc87a91b7e0172194c355130a0b6c805410b87a24e3202ec1f90f521eac02e810b0d0e2da2085c04b14fe042c56341919592373c505410b83f21ea43d5805d032228a438f8a5b00960b6c085920515a20cac9d386c30d822a5453889ef1ad2107c05a8329042e16b41c08d7f197231746d5432b95660b6c195410b83f21ea402e819114521c7c52d82db06aa))) (q (q (ReplayFast.packedGroup 6 0x27ca03bc0770b1617042af8de900ee2296943801c8fe319c43078e108e770f5c4cc407780ee4f6a371c30f1bdd13e627c902481db0a44076407780ee0a4489980ed81d24bba03bc5cf00ee012c371801d081219c439d4077809601dc56940e9872a047484a40779d7e03b407480771d7e4bbc11c85690b9e012c6f086e715aa1d544998939126224ec6068d95160631043c38a29130a0d741708b21283627445688abf0e323d9c8f287f081d301dc2e7801d0a7603a427e46e38e0a3782074c01d0a761644977804b09be0e5408e92390ace26643e283d71d9254e497e816f01d209241df46b3934228ba03bc5cf0ac2045c5a3801d00ee3ad234fc16505ca25922f5cadb14560d3c52244958c9a2b3203bc3df1d7e01da0cac1950ea1107624a848f0bbd0cce21883dc84a31a5c01f847281db0f7c03b40e5a62a1a7a00ec04b003a23cc5c3401d8b9e0394076801d0dfe38c200ec25101ca173c076858b23262f9400e8333008a2ce408d86d70e4a005a199c5cf178603b2128c0e501da162c2e7919317ca046c00b8ed90b9e03b4072858b0abe121426e8be5028e181429b9193271a4092076c5cf01ca007402580ed0dfe008c199834d0b264bbc2c8854b1ee6136c3a3824904a609445868d43002d0cce07280ed0dfe173c19987a6869b464c2af8561090a04442a594a08667039407686ff003a012c011834d0bd6173c1bd90c50726052c0a881552906107457286d31ee6010ca4083190666025c07a45eb8c22131e3678b090c7d10762b394831fae1b4c1418746869b1acc072413183863db2076c5cf01ca007402580ed11e60114098834d0eaa24e449d8b5711e2131c2ad86e725ea1d5449c8d950839156e72c85eb0f39131e07285cf003a3b648498525008227d455c8a7515b6132c4af856925de07a42f2816514c20e4c65b8e592ad6284a1a6c01d009904c6076804b01ca173c479801d008a0d34263813125e90eb605a82ed20d2477a098c1310c22156c1ef83ad0c85156ea068755127232cc37141318eaa24e46598131281a1ddc3aa893916ae32cc6ca8933188e0a7451e89a71472156c9338a3f083e16b466a8e2b0c5219443ff823d107e4a42263c01d11e622941a643758c2238421a6c04b01ca03b400e8acd133627544db8ab914ea2a6c56d84cb083e1d5449c893b19662d5c4a688f12a06112c37386eb0dda0f7c3ff87fb23061fa42b492ef06ea179411c8ac3098e33243f78161006d03b62e780e5003a23cc02280ed2126149448d86e7009a1d544998939189a36545ab834d124e4bd24afd1930ac210e4968492781ca1b9c00e85cf008a10763bb8a3d148a132c38b86b9083a499a1a6ca2f133627544db8ab914ea2b6c52489f509960be41a687170d72097c561841d8c2218f431f8751190a100c0c49361002d097e26594d1200232b47b3864d04be1fbc20e87fa923703b448d83931cb103b647980ed0dce249c3aa8939129a4bd43aa893916ae1ddc3738dfc929b2d5ca4d4927803a23cc02640ed91e6012c48d801d0b9e03940268393124e4bd43bb8755127232cc0988d951266303421d8397147a25ac51c8a45142e107c26582e1088a0f7c48780ed0ad24bbc1ba8239285a37ac9338a3f06ba07ac66a8e2b07da3952493c04d0eaa24e46598131126232845ab843b145e266c55c8a7515362b6ca81841f07be0b8448780ed0ad20dd46998ac30b5a0f8c2cec65116b635f2076c55f0ac24dc427f84f722f212140a38111068a167405380ed294209541df491b8b9e039400e804b0f8a246c3d090c502aa10e45fa491b91e645bc00e88f31236013437389270eee1d5449c8b571bf9249e00e88f3123601343aa893916ae1b9c5c78a9a9237012c3e292fa91e729fc07246e3a986132c222841f16091b1624a84448ab728f451c8a45083e132c69984450ad20f7c8c140c98eaa24ec478893916ae32cc4db8ab914ea2a6c56d8b8f083e386c7f784cb0dd6112c2f180c91fcd0c7e313942a81cb4f6c2e78bc301c9040e6508d7a81cb012c56993db0206173c00e86c50206039414887510dc616448a992ef0b9e00740258dbf0046156c8b49357212613c4a1f82c3037a0c7a072c0e527b5220e140892681cb039408185cf003a1b1634e8dbe81cb4f6c02586e302064bbc2b485cf003a36fc0118ad501ca156e9c9811f002e184c2018e1081cb2b943ac8931160624e45ab8cb31266303400e804b0046173c5638a71157e28a452d907b130a478414186b90c4a156c0cc80e48ab71b9c72c874706f612fc864864b08890396326864f082e073428e851329aa039410e424f850606f41124103a7b61b8c2c892ef003a093c1c8836502060a4419d824b29ee156a081c04b003a173c37192ef049e1a741c887310ad2040a34ec391070b1ec43d0410386ca0e5c19083851452040c5fb8e110806246c0dc8e8a82070b843ac893b11e224c458183970d3a0a040818ab31e7236942f2830f1105040e1708759127232cc0988b57158e26d454a8a7102062b421c2cebf0eaa24cc49c8931127630345ab8ca111e22b545148ac70f0e5584590835d152a29c45688f39173e107c64f8e2b1fce1792127c04b0dc61644977801d070a008c36291530522093c3ac93f905b24442127c93916ae2b1c54a8a7117de107c1278e15039a0a0ca5681bd043e) (ReplayFast.packedGroup 6 0x2e7c284802f00950c8e4cd89d5145e0b847f982cf0fde0c8c0cf86b2875b0f7c4874021806200845584377803a538a195c2e7059d0c661e083c725fa4c8412d813b06ed08b65668ab9084e177c2f18cf50afa3f9a104c57d1a32139a076cc6d146d03961dd93da80ef0074541404b8eaa24ec4788931194233d405b8af3101e208c0478c97083a0fd2017c425016e3a2457a86bf03423382010c427084a4ad200ec01d005e00842e087af221d008601780210dfe0074025802301da164c977854b00ee1ec4072407781da4bbc01780210dfe164c2a58f732772173c00e878b00ee005ca508295013a01e40c7c1550f4d01de07692ef005e008437f85930a963dcc9dc85cf0096007453f8017170e27643d3837b02960554572807727f224f466387e1273602d47d540778a76025c03b411f817648fa076c5cf005e008437f834c81cb0a143a24021805e00742e7811f01ca1ec40108405264237a42af856725de0a140a381510789008608f802125de0cac9ed40218b9e00bc07287b1003a047c5d982090436012c011855f0ac2051c18c93f50e02008499090588043135425080210e9a11cc143803e81cb173c08f80e525de0cac025818f0b9e047c07292ef003a03b4195804b005e08b43808de90ace051c8f38ee5066d08b62e780ed289a1e9a076c04b01da007408f8bb3045903b608f80ed01c90cae14880e881cb173c2af8de9023e13fc03d801d20262d84025913301c90c7e01e8bda823f4f6c08f85cf1bd218c218cceaf005d08b62e7818e82fb1cec2b3411fa7b6173c017869d0b9e08b427c85930412047c0be422d8b9e012c00e802f004614ec08e839508ca159c3d0873b0e5611ba0c7c18f041300742908d6c831f2b4c9fc893116064e6c77287dc823700f410f40238cee008a072c0e511e501de07c8bdb007a0c62017c02f0b8200745f2853300ee01bc402407780ee00bc2e0858b2326517403b802f0b822f9400e858b232614cc08d83df002e051c3028463005e170403b858b14fe00742998be5028e181c3d983710c0a12fc0259033170e053c59c855f090a464c964807b1fc22b9407e8757063224cc49c8c47189a365418f86e70d424f7c135871b0bd6487a08dc8a5005f01dc00e804b0d961024202802f0b9e22d40c78295013a29fc022811b136a15846dd80790ad213bc060832b136600fa0c7c04b003a1b2c2e788b5005e10141fd8077031e1b9c53f8017136a187c149822d036e065c9d281cd29ee480c4718b86831f1b2c01785cf00ee00741fd8405116a012c53f8017136a156c022861f0526014411681b7164a0b041638197274a13cc104832a805f173c0c7801d13b2012c36585cf116a0f7c00e840900ee063c53f8b87008a10141d686e7023626d42b082390ad213bc195894d007a245401789c2875b173c0258728831f012c00e86cb0b9e22d420283fb00ee29fc00b80450c3e26d40288b871346029c1d685210a26156c3a8841708a61b9c0c789f113523c124d1c077003a1b2c53f85cf116a012c29d925713450eb620289b50472011420483df0eaa24cc49c8931188e30346268d9516ae2c0c650804d063e1b9c32781cd005e26ec1d690c10ad227c423384fa93e306c410f822105020c6a4dacc8b2905268e022840907be14ec195803d170e25367828933188e50ac31594130eee403218fcf730d720c7a45ac8b500ed1b2e03b801d0096173c4a6856925de164445a86cb1766268c009809d09fa148487d804506ea26cc26f843d04a126ce04e8295037a1ccc6a1834513661d5455b8a4715be27cc52f93e9285926ce4998931181a2c0ca16939b0fbb1f7452449a38d9601dc00e89a3027251724d1c01d0d962ecc03b85cf129a22d42c892ef0096268c02284df136a1b9c4d9846f09e227c24d9c417136527c61ba890f08e6094400b81bd0c3e0a4c11682c50412065a4dad2ef0b264ee400b843d0c3e0a4c0db822d08de2c945ef46cb8b9e253403b88b525de00743658a7f008a0dd44da89d98a42030428b49b593e2012c03b85cf129a22d400e86cb136a29fc97782390ad227624f8c5cf003a1b2c4da807714fe012c3d3837b170e1d544988b0313e21ddc50b8a39161627724f8ca9b13ea28bc17c8b3e936b14ec57546cb80ee173c4a688b525de268c0228375129a01dc2e789b5269a007429089a3009622d497782390ad21b2c4ecc6e7136600c45c389c38eaa24cc49c8931181a31346ca8b03194201341d6c9bb29865034a1687771f1a25ac50b8a3913ba28fc1d6835d1b7926ee56d899b13aa2ae45618a49153627d451783ad1ece0be46d046cb809625342e789a300ee22d42c884df008a4bbc00e93b9087a005c1288f730362095436581cd170e24563aa893116062452365c21d0d960c6a48ac9bb0eee28e44ee8915191926ee54d89f5145e0be464649b58b9e253403b88b50b224bbc00e804b0a76268c92b804509be11bc20b843d2312121c74986e713672e1c4d5c755135324e45ab864d0099268e53f807692cf0c6c10e494d8b9e01dc00e804b2326157c2b0848524b613e45b0821b2aa2404c27f805700f604749fa80171d06187c14981b7045a011421e93a5032e53dc23981cd0412453c62c86e711e6238e471804c89f3173c27c801c924f3b545728a2c92371a2c98648f3956e291c52f8a992752)) (q (ReplayFast.packedGroup 6 0x99c58940778096173c010801d1d061c0c30b837b218a0e4c0aa814b02a2156c7d485170ace15842a784850b460504a2f872f24a207342234069817e3c52027cd791481012e9ed80210b9e00741ca8e590f42012c38287b1023a17fc00a89988097173c1ca801d12da04744cc8561002a1c1a010c463170e118c71d804f0726007403b84630042013c02585cf00d2538c026907d0eee11bc3088069008a0e5c522875512722d5c738857b1b160f7c4d3896b0c46345c7ec8385142e190c0e0954e8097173c034801d29c60e5c1c9846f0b9e01140268ab90eaa24c4650873b160624e45ab899b13aa184431187a70dce3f64025947f22ea284c1708a2f2116237ca2f404b95b61d5449c8b571fb22ae44988ca10e76365452489b7133627541c38b8f0646012a034c3931d05013e03b8021003a118c2e785511c76538c1928045009a01a43bb804e80d32ae453080691491013e3088a3d29de28cc1738ae9126624e45e78c0d183a013c1ef863d1ff2190c35c84f8864b01dc23180210c22173c381879d0f8a19b4263408f8f4e43cc3d04021803a118c3c485510afa00841c984631c7615f400e85cf00ee15443c48463004211bc3aa8933179e0ddc1cb8ddd011e1ddc00e84630eaa24cc5e7804d1bba023c4988ca10e76300c49c8b571b2a311c49e893b0d3a173c2a889d515b62b0c78891cf00961f5c57988b7064a33ec2128e711a2e4a8c35f88270c51023e52494ef011e139a237c7b11905023e51f875512663034623942d148a04ac1e740219c760134a71802116f2538c047806985ce1d644998931127a2f3c4128b0319421f84601802d0e760df4704905521f20b440ef81dd15e602dc41480691f39023e51e896b134e26fc52494ef147e0b9c5748cf7126624c449d8d8b181a328447883f121661cec398808f07022bcc588846f21591cc62dc8cd88afb118c03b85cf1d061c0c30b879d06f60e4c86287c50afa19945bc81cd06572ba44988b030655023e51e896b137e2924a778a3f15d20b9c4998931127a33dc5e78b030fc2023a397cae517e515f630b87030cee19e4397843704131ac44ca818d831a0792010c75512622c0c5588a550afa008417387dc82130b4405b87d30d9620ac084820888c70e542e781a500ed0e16170881285370e54741407795a601dc9ed4235a5b639da03bca950b9e0a6c1c88077070a2b4203bc01d053601dc2e78a8315aa0e4439883971566118c3e7836305222bf419d811720ea06ec0e182348f9f15ec3aa8933127224c449d8bcf181a2d5c5818ca111e230642738ac7145200b439d8063011a021401782e110be141432686510dda07747ce86c306b61e1a231c57b0e1a3afc3aa9461126624e44988c47179e303465084e7158e1e1c39d8abf025638ac61583f1048635fa03bcad51dca2b5403b829b0f9e0d8c14884628f9f173c1c8878b003a1f3c3078b2114520b8408e87590ac224cc8368fa1179e321c407804e8f9f2acc5688abf0b7228a2365c7f30fde1f3c36580b720d1204e3ac8933179e3fcc49d88f11f0e4994272480f87be0a5c7ac83428f171c043d8879c85370a6c56945ef8c363aa214dd3db05362a52231c11d072a0cf214dc78b053601dc52d84630f120b9c3ac8933126224ec5e78ca111e200b456a8ab30af6013c0318ac70e760b9c67b807b0eb224cc5e78c0312622c0c49c8b57219e28a439585ee8fbb077c16745ef85ce188c57987ff0fae208c48f86f91fb2345c3e780b7171e0b4c1fa81d9091a28340e0943e88c7296c563855105ce1d644988ca1005a2b54173875912662f3c601893d0fc224ec478893119422c0c49c8b57181a2e7c559857b009e33dc4e88abf219e3c4485983ef206a118c047d0f9011d118e173875912662f3c606857b21663c444e88cf712622c0c49c8b5712760e047e48d7f107a020c231429ba7b62a5400e829b00ee173c38087a706f61e2c3aa869d126624c449e8bcf16061f8460189d1156617bc56a8a5b17de139c86790f91452023c3ee8abe811f30345e78f1121661f5440982d1167e02dc04747dd8c1e363a3c5c70d05364f6a39dc42724691cae0ef8381059d1ca67c68c030e321c5c8858fd2805b00c4016850b135d1b2e3fd87c7016e25e234ec031005a33ec4d743eb87d62c4a2f5ca7d15f22aba2ddc60f253d15f651e837d14a901a6034820889f306641cb89030382216a279ccfb0c960b4a237d07d28ae26f43aa8933179e013c1f8857b09ce24c465090370b5a300c49d8b0312722d5c6068777216626fc58987d705ce020c45b8463864a217a229c91d0df10f3eaaa8c2b0b72090c3bb85ba864b141405b8651064a2bda1a4c83903590c961f483ce80431d544988ca1206e24cc5e78c03160624e45ab8ab1139628f40108507173e4672191c7d715e622746eb8d8b0bae53447af423ba4b64d52116c425084e42da104c349074208ec19240c98c1e4c0a017c7551a6624cc49c89311276362c5e78b57194223c47e0841d09ce14242838cf51f86178421381251fce00bc0ed8008805f02dc213842515ee1d5449c8b5712662f3c788802f0dda193a025cadb13aa2b344cd89b714921d544998939126224ec0648bcf16ae2c0c65088f1087e141c2848b9f084a2d6c05b822d15ea1fec2648323053a08243aa89311942141c212893916ae) (ReplayFast.packedGroup 6 0xf3e2ea8503155a16d42b78d00819f01ec1c280cf2096057a1c2caad015a02746c7950f0c3224a21bbca31114e27dc438888b1c8d0cde2e28cba864f1e543cb815a864b1adc0c98ee68647174428942cb8e0610e2084c73f267d03a67f9897c8193007456b402195164844562401d81d21ddc0648021003a011c1dd918b148503a601080c9003a011c8c58ad48193032456f945914fe03a2064c0e90192042416583230dfe3942191c0210b820c8c53f940c86472b6c1c9846e859703a40648109059600842e08a7f25625032165c0210b8203a40648db314fe011408482cb0baa1e242a88adb13aa26dc5668a491536298419b86ff05ce1e8c3ac90c5127224c421e8b571606328413f90eb13ea077c5cf8bc7233a50f2084c0e90192154400e80210b8236cc53f82cb22560422165c0210b8224240aa815118922edc2b385272365032601087af01d229fc064953b00421ecc53f8b790aa2007401085c10f6629fc08482cb015e0c8c3bb801d00421ecc53f85510b82042416580af064653041738a410eae24c458182e7004217047118487015e0b44169837b039a076472c89fb0d4e1aac95280bf0182277400b90530c5e43b450b432385ce29246128756859700842e08c49176e149c2fb9193087104262ea8789021226f43bb82e70eb224c46508b0312722d5c2ea878912d6269c4df8a3914822e7c16582cf22ea077c212919d0a0d0b2e52082e70eb224e45ab8a39126232844df89a7173e17543c4837b0702467428482cd1ce2193a084cacd1536298454489d5133626dc524875506fa0b9c4998939126224f45e788251b2a2d5c5818ca10fc243e487582d103be077405b8af50a0e46747d691951fb2042424b849917c1032607480210f5e29fca9d80e9019200843d98a7f064626f401085c105ce3a0c1bd8ae912622c0c16582d0864700842e08e830f66298452482e70eaa24c45818ccd059702bc62485f727e9032600e80210baa03a43d987af14fe1704741837b218a0b2c06489bc83ab19cc84540c9960a0b9c01085c11d0643141bd86170e0617543ac8939126224f46ca8b0319421f841678b3f039a1ddc81b9055132a032493391ad0cca105c21b85070cfe46540ea89fa8597185c3818a9b14c22a244ea89b714920b9c3ac8933127224c449e8bcf1b2a2c0c65087e104fe43ac87c81cd132a199420b84370a0e19fc50981d51f5a12cc79d41ed9a3a0b12074cad301d24f6a0bec1bf16e503a691c8ad501d23b9408e817c81d32b5477280210f5e1704074870508c903a654a801d15aa00843d787b3072a04742e087a70dce296c5748933127230346ca80e903da158433886730ad217f453887f928c2056c220881881d300843d98a5b0f5e3afc8998569275626140748291145107b601085c10f5e22542b341d584f207547f283a482fb00842e0856102fa17dc289407385c2348c4998931188e2f3c6268ca125e63fcc788873b1625012e0b781ec804300742e78021008e0eec0258e830e06185c1bd90c50f3a1eb40aa807326ce145c2988b79059653043bb8a3d279e285a165ca891572491c524407380420b2c00e80470cde012c38186170cca01cc8fb8b3280e70074010804700961c0c1658f270776173c74190c5086e1e743d686170cde19940e6837b1a06078c00b93fb1b0a15a483680731f361ac435c89bd00e63de4167886f181a240a165c0210b9e0074023804b0e061e7430b8e8308d60eec0a881550596158428b83230ebe1992165c01d00420eec2e7804700963a0c381846b02a2185c165867b0cca1584191d06d1dd63e6c35842cb803a00842e7804700961c0c3ce87ad07763a0c862837b0c2e11ac0aa843702962654331867d0ebe1d84a0291f7008603f4008818501da384ca9885891bba15ec1654251a676251a072c67d19c5012e00e80e5004300845c38a7f009501de1ed8d2a809f24c458188a0809b183c336866280630a4416140218b9e00840258a7f00ee00c4027804d07263964022837704a24d847ee8bf5090e1a840a780170ac23b142b4875512662f3c6268b550eee27d46a78a2f0332022c275864684a300842e7804b003a29fc03b8031009a0e4c72c86e7009e0c941bb8611082e10bc9b3875512662f3c1288d7908b10946a778b54809f29fc00e80bf00d22edc4af873d0871013602580310c2201dc2e7802114fe023c1bd90c502aa05445db856108724d9c2b4806906ee4fe4499893d179e1f849cd848117220c9a018c021009600742e7925914fe01dc027839308de0c8c19281391cb21b9c92e83970eaa24cc49c8931188e31346ca8b5716060134a7189ab0062105c9b08fdd17ea094400b8485015e053c2b085690b4604840a181410f320e14a9d87771f1a266c55c8ac31a9e28bc17090691f0e108a1c2c7551266311c51e8a45147e29241e793ea864b00742a79092864729fc00e80bf00d22edc4af843920da352499f404f803a00842e7804b011e05442b08567090a168c0908a7f218a01dc0aa8bb7087201a498a837727f201342b48417064a0c8c02743258042173c025808f02aa29fc8628077176e10e4034801d27f205442b0939b0ace12142d18141127a1f840a88155233e43141bd945f0eee1202191c93b1882506c4998c0d273623c451e89a7137e28cc51f8a490f9246f470a90b30976)))) (q (q (q (ReplayFast.packedGroup 6 0x449421883fd08e6037c02583c902aa04fc07a40df8e6a11ba049c30f012612ca06dc05300aa13540e584070dbe1fac23940bb861e00f405d845701b619fc93f81bd050e2e5c73b816f01ea025406f8431224906f618781bd012a12ca0dec457037a015c06d830f007a19fc93f83ab043610c400b421b81b60c3c01e867f24fe005c10d803d01b619fc29d854117a608ec30c8332837b036c33f81bc88a31d3c1ee40db81b601ec18780bb09310ee65448a9b155615ac62540db817600f418780db02ba03d404a821b0a761514297854108a2105c1dc84771cbe50cc58e87551d3a24cc49c8931179e2d5c5e28ca109ce52bc2bd85d915c641e4734923a88ef115c18782870d22458c06f8e77002a44921dcc21b0a7615042a2801d1bba0ee456f8a890eaa2ed42ad43b99bba11dc3aa8933179e156c1dc94c088ef1dd4554445181b6086c29d85450a5e1504228801d1bba11dc5438aa915324bdc2d38b2c88ef1d544998931179e32842ad8a7910fa29ea228c52f0a7615042a28e5f2866018458e8755126624c45e78ca109ce176428340db843614bc29d85410a8a114420b80db003a397ca198061163a1d544998931179e328427385070af64eca22bc0bb061e027c0ba8b2688a300f410d852f0a7615042a28451046a1144135828701b6007472f9433163a1d5474e89331272325c5e78d9507be139c23994af0af612fc83c871a846b0c3c01e823488a3006406d40df861e00f4127845100ad036e6ee80df0eaa24cc06d8bcf0ab63c22228c03d09aa11cc1d5c3f9002d086e05d816f0dc506f60de82811ced037e5438aa915324bdc2ad85a71185036e499893b179e23c42ad85e124c22a2205dc0bf017605bc8f34019803a006205dc3ab0d261a2c348821b01b602bc187803d017605bc0ab893700f6027c23b841708a2115c8c4843d07ae005406f84af251613e2257c4af0c621662257c0450b31129e3aa8ae081bf055406f805502ae053c30294eb095e377436e8afd04661adc37384a70ab6538a253c8c116fa3ae424a447782aa037c03d8693015e11dca5183f908e212fc26984a5093613aa23bc15501be055c349868b0d2202bc00a8477094e11c425f925b094a13aea758ddd09d61d544998931179e32842ad8a7902be29ea2adc55b09cd13ae5438aa91532057c6ab9018894f00540578373115e53acaad834506c6162223bc4d308e222bc30243ab8436036c187803d017e05bc73091e70756005492543ab81b60c3c0b78937013e02fc10d803d22b2053c0aa94a30756485c23a82b9037a0afc8c483d700ae129c19e927727b50eaea5183f900ae0a0469f421b8cfe0c3c01e927f01b602ec0aa816f002e24dc218809f08ee11d425180dfa6421a6c02b40db81b6086c1d584eb0afa036c10d867f061e00f493f80df059202ec0aa801720de0efc21881fb0ccd15f61b194e88757086c33f80db061e15f41648e7706c60eac1da8eb327b516de3aa8ade8afb086c2be83630726055c31c457d843619fc187803d24fe037c2be81fb07260efa2bec0bb002e41bc884421b8afa16dc10d8391029e30ba10dc57d061e15142a080db0a7614bc06f803d0b6e0b2400e8393077e083475c8adf15122a6c55c8aab0eaa15ac2d3821a8b830e4c1e145b78afa007401e830f0b6e037c297853b0a821514057834506c616243d8839317cd16262c4875515521dd456f4589926624c46068ca10b122a6c55c815f15551626930942c8afb0c3c06d852f0a821514057857d05920d8c2c445b78d1639822c4cb1d28661d544988ca11da648ea2bec0af0a8a15042978589033207042be4589861e00f4143869122c639dc0c28d3e8afb018458e94330eaa24cc4988c471942142491d8e331aba4eba2add2610ad62aaa2a7d32126ba015a11ac235044513e6a198cfb00c113ae187803d0cfe49fc27589290c3210c4333830f007a4db499082c9037a07ec02b817501ea05541df44eb861e0a541618ae306c63b4a259c0bb093305bc593446f8c1e19c431e421b926624c449d8bcf194223c4272887d0bbe0f7c3ec4137814a253c052805114ee11bc4fb84eb14c613e410d82e509320b1c2db81bb142a00d427d8569205e4bbc09b8abb02ca3aec201892900f202bc069881f11da178406085b48933014c8a994188437153c23789f709c207c405a84eb14c60b9429a8abb02ca13e453b805100a6086c1858a15006a034c40d8b0304fe292c4519393138d086e10d859b0a6a2aec27081f109d611bc4fb87690f861264259454f8a6a2aec27081f109d6298c23789f7079e2b8a27cc4eb14c611bc4fb80a500a213849948403043613fc75d902f03e22b8c1e78aba89d711bc4fb8a77014a01442708307241a3bd456e93290806086c27f8ebb0ad240bc29181f1157616d46ba44b389d611bc25989f689d714e4263c4091d7512ce0628acf14ee0104597874914291266340860f093218f431f8403037636144944499a41a298c57184990c76086c1e74499814a014ca1f84819312292a237d20500860294186853d25da03fa232c2e303b22d8a02fc8c7179e32cc475844d00be1792231c31520cd11662119067008d108e18892c3015a425c531830b14622a2c18a89f714960d1c4968a9d1462298c4fb8a8b015a292c1a3898710c22c0c93780af1892245a1edc61115ad) (ReplayFast.packedGroup 6 0x2ab23e4c675173608ac39a80ef206203cc3b985ee8d233d8437e92a70d5d17be55c8a611536305429689f5089e16be0b28cbc81e708ac030867501de03cc20a84811512113c27288c119421f24283448180c2254c1c2c7730e7e0c72079c0610cea254c39a8b9b01e627d42f78ab881e741f4079877313ee306c54540618e6a37748e28ea5008219d4348927f049e40c429189530e6a2e6c03085a50b6a4ecc2a892ef070a1ddc3ec8a38870b16942d78a6313ee0e142404061a062148c8e2867512a603bc5cd80610fba1dcc5318d0113ed1f762f789f48fa72aec5318ae3153a0f3c4fb46918cea254c11586910dfa4e622f7c5ef14c11f3e1c48abb14c62b8c54e89f714963b0466746919d561a44a5480168d23005430c91208ba73bb457144f5951e2a6c2b78a8c856f3d8421a87d281df1cd40778675179a0adc291821b077653bc04c8fb2856f03bc33a8bcd01321cd415b853d04360eec3e742b78cea2e6c39a80ef0132377427a85d3056e0eec10d42b7861615a4594879b008249fc3ee87eb0d2229842b78a53168e0ada3f5c56913ea15bc4f393cd168e23923eec569153615bc54687d9a79a2d1c4c046918ad217bc2b78773070b0e14556951109fd17be4c68ae28ba71cd40778ddd0cea02645cd85d329d22b8c54e848113ed174e5808a6289eb19d45cd80ef013226940ab867517361cd40778099061637742e98ae3153a27dc2bd82e515162ca4020927f09ea0e246678a4a8ba7026439a85d329d24e641dd8baf09eb174c14887510c32325400b40ef8e6a08ac33a8b9b0fb203bc00e89530f52374498782d9061a3d340c284f514aa27a454785ef11ae21dc13f8a3d072a30422f7ccf50b4a11aa27ac01d0ea616042bf856f1bce26c44bf8aa11392279c5298a05151a00d40b280b501a62074410881b103e311c6598b0311163f2c36384a3a1021fba0c2c9f514262ae45308aab14ea2a6c0b28d6f006a02d482640ef8ad21f6433a8b9b01de40c41868185094627d453085ef15c6263454d44a38ad21f6407781850ade19d431984fb09ee52a425187d309e9128e30c84a28c671dcc55645ef92b643b46fc82b5813a507a0c2c6750d2103be33a8b9b0e6a1f6429e85230a7203bc0c282b520fa14e429e84e10ee6298c50a81f113ee29dc2168ec102ca00d4069881b160609fc52580cf232d0ade1488751274218644a241d1806a059440f8871115a034c0e8844b1ed63d4405883cd1e250ad64fa8a13157229845718a9b14ea4b3c0b282e5006a02d48c68e4c830b1f6429185390cea15a41158185002a18644ab83d1242906162b481850c36071c02a840f09fe0abe04e8016830b4c140c2843712ad03be3ec85390a4608ac33a80ef0ec60abc15f82b504ae3aa42f791bb002a4c12157c7d9045603bc3b18eab20de19d42b487d901de1d8c1158eab055e0adc3a842af858a4d9414984ff12ae0f4400b40ef8fb214e439a822b0cea2e6c3b482bd055e1f740778edb0c660054251c3d112ad03be2518055219a03ba3eec9550fb1128e3f684a3051203ba3ecc7350f2e007410d47d38c2e517a3e7cfb329dd1f2620b8f6115a91e5e9f1873f87764b0a39ac6750f6a338c39a80150c321cfc37e91208e7f19d43da8ce30e6a005430c93990cea1c0489047358cea1ed45f187670a7e10dc39a473d963e0d0239ac7350e0217245b547358cea1c167b093988713425c1c494a68d373af4546444f94ea0fbc56142b18706294a115c2b1009a1c0411581bb292a3da2158c2b10c1e19d411581bb0c8600543b3844f16e23d3421b42b1845606ec7b486cf0f524e62115c7050d360f4415887a904551a6e3078675009a1a6c38342b18e0a183c33a8ce30ed21c1c1e8885105621d42398c9e5151e33f4528472f87120b3a383c60f12ad1c16307946a8d3b48dc06a469b9c0e1c8484546918ece1ed46ee463b8d1e2f3231cd4e91b064e62317d09524aa0cf22ffd153080a4d5a036c52300da13ec27e84a9081e0f4478080a782ae144a036c5230bfe169498b8b7500da4d3405383d100a6103a2ffcfe10a461db418882d90c5e18e443488f10c762b8c55c89f5145e29840b283830bfe0e8a31dc63910d223c44338b410a461db416c83110c5e1dcc4cf89b913ae298c55d8ac514ee27dc518835502ca391c7a385e30bc20e0426085810ff61b1c3f746398a461db416c831100f6173c4b785230eda0b64188807b0c5e173c94b8fe100820a9c1aa8ab913ea05941c182a9074a0664135821f039a440443a88f10bfd18be03d888b10ca173c94b807b111621942e7888f11e23f84153896f0bff148c1aa8ab913ea05942f092c3273215a47538ffa8b9f298c518917715c516261a38f7517d913e6a56805689d7148c82e44b382ae321498b44af89fa4d3403680130872146224cc90f19da4ee2245c6bd236d11de2bd8ae288af328c6bd445591523284448442d89c214f484c81f0885311e426f84a51ff90eae3db8c3e84bb15c48fd423b8e2e193426184cb079a10a210dd26115562ae42b58a8883972c2c662869e837b19f43b440df87ae122a06dc22304420a040e5409388620ff4239404b807a0c3c1438b971cee05bc02582590496095c12e88bd071e024c33084550859024e7b093da809700f405d8287061e2e5c73b81e301b605bc02b81cb0126)) (q (ReplayFast.packedGroup 6 0x194c54e42038dfa185c368874702db126c35740798cf21bf4570816d00f2080c36884d70e8d080e570816d00f219e410286d3040619e403c8617040a1b4c2a586fd0cc6240c961811182221592102c6fd0e8e17ec2f8834d0183185c34840798f761d0439b86fd0c2e19e433282830dfa185c39c9387155a015c1358a6305ce2b8c33c81cd03c6081439786af14961274241801702320a6433180170eb224cc5e789090b8e030428b80790a3e01ec2104909882e2a7421b84790a8242646f2442188422a2a39cc2830cf21bf430b8053122a1aba0b6c6fd0cf2185c0b6866484074eac961416d92120a1c1418679040607ec1028ae104d6298c17381cd0dfa2b8c3978a4b15d224cc4988c0d189a2c0c48b86b90da2152c39c816d126a28c44948985153a15a42e38608926b05b41b590db24d21e4430449298b9e0b4c03d80af016a03d44fb49178dfa185c357874309362452397cefd187a1cba484c6790dfa2b843a28cf912121b4c37e86170d6e24564818f60921319e437e874b0e8a1ae42a584d90d9e2b1453b86d319f2185c352866502da078c7cd890914c62ba44998c4717122a2c817950d2585242611983c5a5fa0e3c1e24903a54a4a9a479c17b0a821b8a472c68f0a7a01049de48e38c2e418246fc77b0efa2a7400e8a8c91ab185c77448c3954e1dd456d411b8236259a124c249051522f62998fb8916f4bbc5b048b59f361ada457c01d115e1ac4357823300aa4a9a457c01d0daa1b5c95391d2914b100c9a648998d12031a44ac68b18dd21a660e8cb31a0a24d4224485f8d0e3a5c20488d9229611e42fd8ffc89df18fc31e81fd09de12a44e2485b9792189a41ec77d14d10f6628b852d07b120d64f68ac915623374537482b89ce29ea414c56b1e6d18de31b9516904f1eb41c98df4903b48647c28f6a820f1bb408347e798a235f23c9c6730c1e199a382c56b131516762d9841f0b39194e1768c51193d18666ed86528b63169c6804555803a1e5a23ec6751ec10ace438888b0749041e49d88f10bbe178449988350fce2bcc2648829107a041c23e8554839f225c0e783a6851f18643b541d1861601820e5c38305a21e4c05785a51c9e2f02008c79715721f74159801103a219d481881cb051e13ea0e8c6491426140c53089f505ca2b8c1c18ab9136e266c56d87c326123e0c3e8888b14ea235426585b103a11b3620f92a918d10ace1598639862a3d7430cc76d0d1e1f0a159cab90fba4f849618ad51c3a17340d24011959a2ae43ee852313ea29845718a1303b200445178317162a1b343b688730d1a1a0460e8a75158600d49bf4011959a284c0ec8ab90fba148c53089f502ca0b945718383273253a431c82cf052221c44518ecf111625041d183450021072e55c87dd0a461db415981cb062e256c27e822b0952103c2198704856719d415985230396374427d882527c10ace37a82d913ea2a6c15985350ec62ae43ee801d155635bc46b887721ca3042159c6750565072e33a828f0616072c2918be31ba24f842918751292201c487b934d080601b20e5c28f061628bc37a807b0c32186c30794a30396148c5f18ba71ba201b20e5c1cb0567374462b87dd0f6a2ae20e5ca9b14c227d429a876315721f7461c81ca851f0b644fa807b14260acc009809d145e0c5c3db8f4d0ece2a6c29c80b514ea00d489e80d1039a20749828c4d0c1e0a3c56142b385b227d441382b3003a4c3c6e887011556148c29a86630cca2a6c0c28ab9082e073418385a718ee28ba413c6190c362502159c07b104e0acc3a8482794260b644fa83170f6e3d343b38a9b0a7214d405a8a75276600d4068913d103607346508667082e3bca412d2c327324bbc30b86fd11311f763ee8a9a9033149c219851a8b572d6c328447788ee2a2a1bfc44f09c90a267068289268502b6056801d14d21dd453a40ad94ee286c52684e10baa27841bf80ad14d215ac2d590de90270a4c9a580a6901f3ae455547f98c222a923f6cd670ea91fae3dc853f1c7d1f2674f81430c3a12a41e9954100ad1cd620184ff1d3e19122f7d1d7138117a64e4801d13ad115622a8ca88b5f09e4265803502ca179447688ef109e22b46ca8d050896192c80044818b364dda235c6bb12d103be29a8804819f1cd483e877300c20c3418582d90e6a08ac33a8b9b01de16942358a6313ee12040b280b50a0616d43e78291019e363c9d086170c3224a46db8a1d00aa50fa144c4db00aa0a22240c48101de16943b9806106160b6433a8b9b0f2e298c50a8a9d02ca256c2918afb0a262dd453b8417015e00d4069882119661ddc2248a4b15ae0f7c30b8f9f09f903be3b980ef0eee292c2f48ad681df03bc00e87a90eea2a348c78aa481df03bc240c061061a1dcc4fb801d0eea279a077c7730cea2e6c0778a63003a03ce3ba8a5281df1dcc077867502ca17844768ca31de635bc20b8f6115ae007455240118522004404e80f309fa13ec4c884a9056f01442cf40f39b6e350a030c06101e6120456a40f38cea0ada030c95300c21cd4a7380f280c303cc0308953077617a43e48ad70b562a92079c06101e62a243bb8a830bd228da079c0f3045619d481880ef0e6a2e6c2f785af29861f2639a85e9156516be33a8b9b045603bc818895300c203cc3e48a63153a305429689f7004216ba3ecca4b0776) (ReplayFast.packedGroup 6 0xc2c0e081d5044a095449b49458a5208524a0c8a315a918de31b800a926f07047be4935802a18549f9438b8d1219bc5588a4113da3cac52c8aa314163f140b293090ad60e2a494ca3d146627744fd8a351d8216ba48dc68919c5245e30a81c4911f0c342a191f284db278c5278a7d02ca09b43e1888f003a23c453d821b189524563dc8c00921318443678f2e92071a247308e6b0c86119c02048a785160f22452d0b91b51186e00a861b2609207629a8b8a902b1ed43dc8add1932298a409c53910d91f362da8d2885332b1414c829d0f310a6614e8ac50c221384902831113ee298c6c188a30532005c20188a50c7a14d40f8800b15762b8c1e78593090e42823ccc6111b06228c7a282990806005a333c76d0ed61a343e144a18cce4c14a058e7884831bac120871687cf14b428b43d98f960f9c588406f85222ccc037416d8d621adc250848880df0a4439e955704620b1c3a8861d002e528c037833d02b20f640b6474b9856318463247418a0e142c2d38ebc857b454c15e84fb095213f239cc0a1028613ea39bc53d061a028c07d47339d624ee49779142824f049c7f3472f8172298a390c2791b9e1ae440e46e58f564b0a36ece4100811a465288a5514ba293468a8a588cc328845298a9f21be279a32fca6514f629f453c91131aae265a32ecabb14c636a456e465b9436265c50f46578a6a127427d8fb50137026c00b4653a32654722fdc047257d153e5678a63142a382c52544f9846250c226dc4091235029e21a80a70a3112768179334886f052430244218c7e18f40e1840b00ad0f56052859709f5080e307915f1b0a080a1a6c259038d080e4098202840b185c38188b5132904be30b84a1254e04ba025c205069a3f541ea861700f2361400b84871fd212b499c804a869b4c8474f84a106990f5633e8c0105af1eb49614205840a4c8474f84a105ae0d3633e8c010f5a0f5216bc2052642128474f80790572002c35c8fe906c602ec16b831994f61dd454442d785ae1d544998c471d7229d45c48ac285af3ae456f420586060b5c04a8205002e0a4c983420585ae0c6410283d70572002c181834d0e06196c330821d050235241eacfe925850d3610283d7002a47fc1488ee684431144160420585ae025403c80bb0572002c32b86170442198c33581e3002e081448783932585088616b807901760ae400586570d42185c181831904420b0218cc617241d0b5e18182b90a9e128400592d91a920b5a100c663040219aa16bc3030f320b5c1614233871e08ca16bc61705223fa411986b70e064b0a15cc05300a20dbc04f93790dc90816103862084070a4ca0a416d82b237c208fc9f71a162a7203cc079013a12ac256955117a60c0c08f81e3036605b459986dc82db19e4143821c823f005c03c8814813b0c0c77a932109f101e61818293052a01e400b809d02da100c25590a90a9e028c15c811e82db01e404e829505261d3c00b830317a61b74143816d094212b419984ff01460ae4722416d80f202745e986dd050e42a414a82930e9e005c18193210a9e015c051824f008210c43318721040901e60b6867f0ce612ac20786790dba3e5c75880790cba028c0208cb682db19cc33c874f02da015425086dd04060886228945e840719cc33c86dd0cb6436a0b6c6730cf21b74990867d0cfe19e414a8293060601e405280a300ae01041408cb7039a197c00b890f02da081410183931d0605341df420389ee080c28f87bc840b0f240a5831884070a448c18173077e0deca0e875512622c0c10193011471080e10189f7016a0b5a101c7791d7a4a1451d416d8b3e030689592c2813b01e415c8293014a028c04e86170606005c08f80c100ae0a04112804108620ccc097c6a10cc5047e25583fb00ae010465f40c18c2e015425090db07ba0ccc3308041044101e6972804b86064b64a3887330dca1bf486d404995c63b4c060820300f22b8408f87550cf21bf4143874b097e1b4497e8ae30a962aec30b893112762c0c4788775155a045c02486a51fae012c9c2833f1f520dec453404995c61dd4556804915c61dd4556812f0acd047e0608ae30a961b4435c807915c207ac53182e727ce24cc6068775155a045c08f816d15c61ae455d86cf0c2e1bf45628ae105ce4f9c4998c0d0eea2ab44988b030a96048438689d7133e1a949c28a31130a256447c857f0f99047e060854b15c61ae45708a6305ce4f9c4998c0d0eea2ab408b86d1023e05b60b6835514624f44ab7416d80921e1a08fc6170dfa4f9c49e87e115c61a9495f8487270a28c41aa83a106f62d7c1ea80168183080c33c86fd0c2e1d0c571831d02da1bf433c82030e8a0a0c02b8ae315c2435c53182e704d61d0c03c8abb0e1a185c4eb89b90d621abc7eb810f15d224cc49e8c4d0fc20814060833d068a0dac09f8143074e28c42e7816519b227dc545853b023e14049ea8ba48183185c37e86af0d620a649ea80c0840b0dec0aa814b07420e941aa8165146227dc184809f164d080e57180790f820d3436786d30a9619e414382030dfa185c57088e30cc6078c1028ac514ee1d544998775155a2f3c210934b0b9a45144da8569167a2a2a210c43707ae044497780212745081633c86fd0c2e198c20b820515c10d3633c8287040601e437e861715c21d1c331841709b608160258fa913ee))) (q (q (ReplayFast.packedGroup 6 0x1b3c005802d01c603b407887ad046e14f405092ea866f3cb475c9322846f1ae411b92fe864b2d440614237846e0cdc21d8325149910ee11b82950876169c5588a070e9227a221dca05154642944f34237846e298219bcfdb052a04d44698ca31b2a23b41928835083e3ae45908a170fc50c9652c894313bd0a565358a6913c229342b785b081e300b400588d90e1603c43d0879f0b4a1b9c35186a10876054c79182931d72523c1a14293959a284c54d8a75083e076430c40f1872603c2132ca13153627d43a48a74830b15a42804135a9a614244cb80b513c103c646c80f100161c2c07680e3005a01740c283951d7103c6005853d0c6a1d9a076c7ab00161b3c07685431f26172449b40ed81c62874507837b22561eac01690f50a5203b2071c02d0c22227c451829101c61bcc8958265141e0cdc1bd80f081eb165c32b40f181da08543438a0a81db14fc50540e391460a4444f800b0c2203b41858b2f0382240c7358ed112361a2407880e301d60b249028643026a5084193832481db228c1498295002e0a4444f802d0dae002c36780ed014a100c27e84ff0a7a14e42918e9f027a03d44c08a1081eb0c1c3d688a681db228c44f802d00161b3c076830d2796010c4ee8637018e0a44021809f0b3220c407a815d1d72143a4f9ca5314aa169c348450f959a2ae42879131077103d60a2814f01e920c614889f28c6f0c34005809f0c6e04ec85180f50ebe20c24eec30d0016027c298900501fe04ec31b40ed805a228c148889f0d9e03b441392af16f224a64948eb914922b3455c89f50a1e0df49eb492993fa27ea1c5d2af04361a1c5bc8a090716277449489fd9426439c50249dda55e1a1c10d838b1252382c3bb887511e226624c0cec113be0ba44fe49519502260453e40ed81da1eb46c48faf180103b60768951145628a45168a351492277460d8a32946b32043bb8132945b28f452a89e926d62a3a514ca2b145228f455c938b156128ae54d8a93264e28e2514c5a7101d28761ca8a0e942f15bc2658dcf1409284675c8184941f1eac71c4a0b99823ae411b4a09951229ec8738a36940736145b349f3868a3ae4a2749f18c0a1d8c30449ed852208c439e489f805a4b0a385c5231e9a18d631a8eba8de70c2c0e089030a8639aa378c81513ed0f2699883c888ef11dc55d46a58af62e421c1d0670c361f4208ac115002d00b60168181803a4f8a016c02d07060eea016c6f30b8600740c0939d0706060400e86cf1b3e1bcc00586b90de200b43b9870b128e30eca14402d803a00b43b99410805b045c0908159068a169400e833f0d4a15942e685690eb224cc498893b179e313465088f10ee62ea401694c515ba28c455d8a9d1a660d540178b37113d1c2e3b9878708ee2c82378c01d1cb515e60ac8dca8707002c08b86d7070506066cf86cf0de6002c08b86d715b62ae456f818115120e0e9778565090e0d86a4788a2830327544db801d15c628bc4cd85a5024206041708759126624c449d8c4d178a23c4378870b0ad215e41b0838306a231cc60f436193aa266c190812114c227b4121836093db28bc1708d4f055201ec4f6470b8bc2177c2618ef906a2090c9038fe6830316944ea89b7003a2b8c4cd812105c2060488c875914c227d44998931127631345e288f1054e1bc403d89ed0ad217842ef84c31fcd06061798759127a1f844988b03178a24cc626838324561bc48648c730d9206047c446f38016045c38586f309f11c2e005811717d21c2c329489f8a0e13942f085df1f82059c258882d113e10aa4f6c1752291278e3dc87fc8e6f02842c984fa82930c3429e80431a9a052439b49d9a04e276210cc2191d623b6a4ecceb11db61aba4e8c2dd1e95272e0ec82dd207917fe14885ff215518b61778ddf0c5a09ca4e2c9c515b510463738417082127164e292b8938f0e441e149c595b600743ba8aa6817b41bc32c80bd0a31146e33d8c5f042a146a4e1c36f077d2396188895d050e14e447249c18a4618ea4dfc1b1044926f62918f4d0eda186e18887c281b7186c06d47dd8fba2ae2231c53d08c521e629880bf10f126ee29f839a936b1ee460b495b8526256a4d9ca63157628547928a76935f10d476349ab934e00749cc49a9862a06f2468c8d10bc5269e7708ad4934b09e40ec82db03522d940f986e710961e7c581837b16750ef64928d9510e20ef446388ef09ce179403d914093470dec3d043eb84de0fac7b5496d8d1225b2382cabb15162ab438289f68bf717ec571414b82964b7202ec9a313be01744ed49a393460bd417889fc9347286417d89f893332b6c53089f5157236a453a499194c245744fa498b949e277c50c907714a5261e51589f913b6288c2d78a1a93032a145278a0113c629945bb85ae92d72b6c53089f5145e2ae4544953114ea022c4b5497d97ba214a4b7c1570a3125ae0b284cb1b52316c47688ef103e2ec422180d492cf29644f68aa315922a045588a6f12ce15ac4b5496d8c2a4d7a4b5cc891b5125a67bc8bcb14311b763448bd9165e0c2c36e496793da2a8c5588f31144d257e0f18b9892b70a549a5895692ab1df4551494f9c0a290a28dc52d1f0619ec21987c30f2a1db485e851a929b1eb48ec4937a5ba014c09e9282876b1d1c1da87428c1b05ec2a0860c8fbf1f7c6d448a582ca0b9445242558c1e) (ReplayFast.packedGroup 6 0x26dc4cd8a89043600ba050c93b11e224e460e80a10a76102418f8bdb01f21404509803305b215a478681f70e26177a083c06315be05dc016833715721b3c5558a9b15b62b344ea89b71336002c09086b914c20b9c3ae8931160632843bc887d0b66057ca1e8425256a041c29d84c6820f2ae45558931194221f421285b3127236544998bcf13aa26dc544821b020e1ca20bbca9b005a2aac566806315be1b3c36b800b0daa1ae40c8822d02ee14dc2a08a890eaa2a6c5668a7513aa266c499893912622f3c5ab8ca10b3a50f41f0855309c905de057839702ee2b6c4ea89b7059623cc509830f01f20b643ad893103b23c3458182cf07171df473f430f815e23cc5098adb013e28bc17b875b127236540a0877915c61ecc30684bf0e3a0e4c1358b06859705dc165932d028203c43d992f0859729d420f8a13008603f416c8bbe845b2a6c56f82cb0a8208b2165c00b02ee2a6c56f802d15560b2c3aa893119421de42848ae30b4a1ecc3038e9f0b810b2e16c830f0eb6284c49881d9225108b6a678a74832305dc09086b903220284997419194c22b6c54d8acd0eaa24c465085b3127a1f84581893916ae36544998bcf1512175406289d5136e266c17387290dda1ffc3fd87e9105a05a40c884f3194216cc05b85050b56001c32882cd0aa60e8c1d2823f1f4506461738acd0eaa24c46508939183a2a240628a9b13aa266c2848997287a141c05780390a82105c1168d05142600f483180f707be5422031c02d25861ae4367800b024200b4071805d04da0a4c03186890daa08543d58a0f143a14fc2a1837b09ba3ae45178a89153625c44fa4063843606444618319059625fc5108aab15462a7c5298a8d052a11cc76889471292252c53488c51b2a23c40318d1485972c643ba8a2f0876298419b82ca80c7018c2d385ad136229a48d49408866f2aac55c85a715350b2e76890a6852709b402e868901c600b400581210d9e2f6414982cb0436266c56d89b713aa28bc5558a89157227d479888cb179e1f8447592c3104e298411b82f121be17942d484c91fa6073a165c02d04da0a4c10d805d0d122f6407186b92586209c19b843d12d20b2c1dc4337805a09b418c42cb8eea0a56529914713cd0a4e02e8689005a2514961426d80ba1a2407186cf01e609b45ec8523095e100c14589bd190a171c98b428b88720c8a136c05d240a0174344802d04da14d410a92c284db017407980e3005a002c09086cf0d7209b44b488c316360a4c145897f139228845558aa3136229a452989e709960d540b284571a96222c476857f074e3efc7e942939536287c27a8a6713ca294426590d88517169c09a8ca311da0a2c14a8a748517169c26591130bc615bc11b426d805a01740c8c31111324b0a07fc299283103ce344881281e305e4820405d805a017496140eda6f62b8a056c06705a50176071802d0d9e09b402e80ad0ece1eb419b40ad80ba09b401680e30dae1b3c34383370f5a37149128827051616947b783a90f3e1b9c75c829280bb09b401680ed01e2038c00581210d9e1ae416580ff104e140c343821b00ba27140568b1b138a1a1c0798a2714b23cac4c28e2f032103ce06280f308e6251c4a4894b118a219443888ad1b2a23c478e893f17520e2c19a8a1b13fe377c5bf438b80c6132c66b8cd51b9e1794375839d13f2205c50040ad808628bc5668a8914262ae453a8a6105ba0e2a02ec21b00ba259c0568adb14262ae453a8a610b5e27d2056c96700ba086c4a883b9015a27121dcca2313d22954045899c815b017405684cb01e6261c4c291471292365477140ff859603c407680e3005a1b5c36a86cf0d720ee434380fe85971844165875088e7261421ec77514410f1e27283bd92fa07ca128ca211556294c12889848717076413c84cb077a3352165c6cf01c609b43b387ad138a00b407680f104361ae43088297291e3d141e883df07fa0c8c1c582cb1e1610ec27288c5128e498a1c5cacd144e2a0452c8c6b13090b2e10d865f0876139434888c1118a32844a389850cb509b601680ed01e2086c07186cf04da0f1c298882712a20e2c3af843d00ba0b2c957443d8c221d44413805d0d9e00b410d800b0d720a5c5a78395021e3d1437386a307be25ac19f834518d61e1a1c5c02d01da03c436780e3078e14c441383170ed237dc1c543c784da03c407680e3005a1b5c00586d50d9e1ae41e380ff07730a2c1dc40ff938a086c07f843b959a2aac55c8a9b1b0e29d21e3c3370a921eb40ba831305160e4c1e3426d81e203b4071802d0dae1b5436786b90c221a1c2a2852d007e09b43d6828b077248947b7834524f210ec1ef8f4508e6005421e443b8436282427288cb118a21ac4a39295145e482c4fa43b98f5a431c97e8f6e84db03c429685450d0e00b4076821b01c6002c3678611062e4bfc461876908764e4c7a283df07fa005ca478113072a0cf41a183450d4609b43d384e50b4a2f3c3308b2111d61dd411b83b888770174165c929131503fe8c389c5043627cc58d821b0eea281451080ff14d108de55c8a6102ca27d20c9c99714d103c60788687102503c6016800b0daa184407887510a463aec275840300ea005c1918193254e0b2c35b40ff89964acc6e740f18d9e002c01680e301da03c43d682370a7a0284021843b01fe1d843cc83368877)) (q (ReplayFast.packedGroup 6 0x18dc78d91850dce00742798eb90dc72984566931d14251afe9b589f4826b04d48c589aa8cc3183c3378701088e3c9c0fe940b10a1197e4b984dc826b2874279852911be2874279801d12aa04d450e84f3141e0dec29485350a7e150c3d5801d0cbe1b8c89589e1149a1afc2e482e510e2329c4458a730de6246c3308a748de727fc9048a748cbf197c4f788d7016a21dc16886bf05d239ec50646e3883e287427985290a860074371850b0efa1a6a371ca0f026a14a450e8543225613cc1bd853f0f56007446b88770d7e1df44f346bf84fe2c2c660891b143104d650e84f30a7e150c09a8a6d157a27ac20f8c9f11ae21dc13f912b14ad04d62a1853f143a1b8c00e86bf129e329c2d281348dc72874279801d12aa00742a1853f0a6a287427992af0f56175435f81350b4a1b8c6238c711d721df43ce89c914d229ec3738f568dc72874279801d0f56150c29f86bf026a1694482883d19ca2e3a35fc8d710ee28742798543003a1df489589e704fe294a35bc2dd05d2276a34ec3d11e891a4679984a08cc329a450d8a65224e278232fca711af627ba32dc0e5126a255a325c5c920d518de29f8693042918d63da85350ee10ab63d48df680db1a3c4e082ad00d918362918dc08c1300643a144d78b921e721e2c701169d05ce0b987bb0e5a135c1e24607979e0a2a2f8c28500ad17be3d8870123b117162ef85e1092632d22e0c6eb0e1e244c6b245b38ce600622d7c52d1f0610cc3dc8d27007e0c44833439b8a6a0e6a2d5cda90ae623ba210c535181103d631f8421038606ec07a459d85f634122ccced9055d162629c8f1a8ae70bec01a860f183a21a479a8c9881f7139c03d80fa8ad715ac6c340fb861a428c07d815d015e44e42f2456f8d0e31ba2b6c40924f2137c637864700aa245a2adc53d23e1149630982ae8a1f15bc2d38cff112113d629e876c89e72924263d3e3003a3ae2239c9192381072e37481ca88b312ec13187fa887b0fbc35f827723d2248c66a443b9b9e420c77c43cf8a5a30c401f8f831a6219ec2198d270be249f21dcceb914910ea62e380bf10310e962c291d4874701ec9ec439d810a325a1c5c00b084101e603c908a86a31104272430f8d3a139a165cab909962b6a15cd5611d110a2e270855a84eb007447041358a0604d211fc01d0bdd08ee00e8d5a83f31dcc1e741d185b616220c8c57b0fd905e6876931282ef00544b6404b83a2012a0bac82527c5046600e845881cf02ac07341138dfa2352086cd63291d041e3818d1e802f044c00b40f1821a005a055c119002d025e04b8016812b025400b407180e2005a03ac075002d019603280168027004c05540c38026030a066c2fb0b5d00be0318adf159a00bc078802d15562a243678adb0d721d5449c8d95019a05dc38b86e702ea41e2066c6cf15b6018c56f8acd019a1d5449c8d95005e00b435c92c302f21c64373810706f639c43cf85c50f89041e3678adb00c62b7c56689391b2a1ae406687190dd61bb449e87e10016298417389d5136e266c09083a1020e28bc1a88b12820f00b455586111b1e041a0bcc6cf001604845308adb13aa26dc4cd81790dd63f4a0bcc99b13aa002c0908a610d9e2b6c35c8adf136e3f4c3aa89391b2a1c5c2588d7882eb2d3c083c77d149103c60668a610d9e018c56f802f15b600b435c80f10a4a147c29089f5046e2ae43e28a7505fe132c3ae8939127636544788cd723a24b0a078c02f005a002c75d840908060a2c96140cd805e00b400586d50d9e041c06685970a3e22f411680f0819b00bc08384e10d9e018c56d8acd005a2aac4ea89b71336002c09086b90c462ae40fc90790dda1bac0ba85690ada08ec292852113ea16dc53a8933127224ec2658c4d1b2a32cc478871d04d605e42d285e307260574579882316220fdc13a823d047e033450982a5032228ba0bcc6cf02f241e211dcfb91f6a0a2a0fccab915be07e475d840914ea395c66b41f9957214842db8a75207e24e20bac6cf15b6002c83c81750b4a05e61c98e7082eb2ae456f81751d7610240fc4175957214842db8a75244e24ea083c6cf00c62b7c01783970a062b6c566802d155627544db86b91512041c55c8755043624e46ca8b5702ea0e2c6c589d5136e1c64130871709861ffc5ca823a82eb2b7c3aa893b11e224c458189391b2a24cc5e78a89005a086c00586d5057205d40bc89f485732b7c55c86cf00161b5415c817982f2284ca3f8ade85730e5c56d89b702421ae44fa82b914ea34a42658cd709764fdc2f242b98a5e0ae451788a1015e51fc3718a1285730ae4a3f8a12820f00bc0168106845b1ecc96141918606270a0bcc99309ce28bc03d947082ef15cc2478d8a820f4b0c1c99070805f028454d806315be00bc4fa802d15561b3c56d8acd00161ae42db8933127224c45e78d9516061de45718ca10b660bb467a80b50fce16942858a7502ee29843d98191020e05e20c8c6e70f460dec8c6417982f224e46ca8933179e1ae438b8f0d097e284c30485691d3e05049bc855c82ef27d405a89b70242041c1698a890c961ca2083c59711790286016833700c62a6c01789f519e616da017ca9b0d9e2b6c0318adf159a00b4555800b02ee2ae419b8107072e05d4017875515362b344ea899b1262328443e85b302be50f421280af16b60282017cab913aa) (ReplayFast.packedGroup 6 0x6a40918a9d083e0f1c76e8a63120a31349164123942a28c407a8add0f2e20743408ac503520e6c56785350f6a03bc53b876b05b2048c4fb84af006a0f7c0ec8dec82471e5c07a8add07362b3c40e8681158a28540d480ef14ee14d457187b50246298c1aa89d1282e213448289cb08863b72084c299159d03d60778a77142a2b5c0ce8ac50c222b8c0db87b914c603d429485350a8617b42fb875f151627dca808573118e142c31e83df284213942ba855f155903d656b819d158a227c08480f50e1a2b5c0ce8ac50c2203bc9f1823122ae1ac4a10856d0e1104263868ad7033a2b14084861101fe017409b8e8f235503fe5188ac50cde03fc8f9413781ea005456b819d158a184432a8645081604dc1188488826f0674562870d15ae18440db863f0cde1ee4578410981ea00540db87b90e1a2b5c0ce8ac50c22142c0dd863f0cde0d8457840f5836e2b5c0ce8ac50c22120428580f5070e0eec32a810926cd03d609b80f5093a1d840e180dd0c8a100c1574387955a0674562848115c62a2c2ba86371516142c0db8ad7033a2b1430880ef14ee285431e863f07be06641c3888f08fd0e1e1c386f08a172b5c0ce889f1589120656b819d158a227c56b848127c6142c96183bb0b16475c04b450ba58620141dd448195ae06745628ae3036e1ee45318a3106aa2854177861101de29dc4fb84810c8a066440a884d189a0a92240cad7033a2b1457193e307aa100c1b043d587764afa0dbc19d158a06dc29a84810ecd0f1e53b81230e9227da0dbc19d158a0f1c29487d1008e2ab43b582d915ae017456780ef14ee2a2c0db89f7142a00d4571861103b20f548698a310116449c609913d09e6066405783611dfe19121eac7d10e1a2b5c30890f51b1e2bc21e3c0ef14ee06dc4fb8ad7033a2b143088a15153a0f1c5319501016a19bc8d08573062e234c658865a878f03bc53b81b713ee2b5c0ce8ac50c22285414c8acf0cde245434842998e922a720dbc19d158a150c3e8847e833b2b8c07786231da64b0c1dd858b26ee409ca8640ef8a7e0a641e3819d0f721ed43f38ad714624f8c14892c3008e03bc1ea9377080a0fec02b82af045e079c30f81b7032d11a617183a6833b067451884690a7e313a234c8930d1a0f1c0ce8a31053214fc5718a15159e07645628add14c60b8c3a5819915e22b5c3b5847f05223b3c2198a0304624e92219c2910c3e0af415782c688430a445018231164a13e20cec8930d1a2b741e38ac505322854571819d0f550f1e34388930d0e0a645678a150f721ed45718a6315ba2b5c13c861100ba18f42b7863f07be011c5458199155a15d417181d9078d0e1e8f4884c853314fc14c84330fa10a6650a8ac508de06a414e89bb0cf62b8c2ea89d713720a6416e87e709e6108451285af069e2e1454589f7153a11a4733892d10c202d42ba8387194225e48ce446f95ae185c518942f1b1e13ca219c7b914c62b5c30b853f0cf62b8c39f8a3110be10cc36a877709e6454c14889ed0e7a1a8c890443395164f2c4fb867b08de18fc1ef81bb0e0e105c2198a9d016a142c46788d7179e21dc272827f0aea1f6239fcae3098e0a664dd8ad70a7e19ec4b087b90fce188c8f982990e7d1f9e5318add15c628549208ac48f572b8c14e8ad728720174308868718de11fa244c4890d691de646c873512f61f0a3b8cadd19ae2aea3aec30b1cd51cd646c8e970f860c1c188803f07111cb61ef856c8e530d1479e4727a7260792385caab1572234c6518d9511da373c8898a1308c6086a038cab914ea0cdc4fa823700e1128e05a82e509451bce17d803502ca132c62088b111e203547b58da900f6332a372ca9d0b6a234232fc60f211519767788a9c8cb3063c28b45fd860e031a2f3c8db159d15b63378f208a4b197453b44ed8c2e1d44876895b090e10d4276845088d704745a640dd81ba070c61084fd0586100c87640dd858a0374164423d8e2e1c7411e82631ca90e2620486870a7215b423c42b5aade2ebc24285910aca475ca5f4215a91e457a06ec74f0e6a43b206cc6150a4902f605f8f8e80e3132c4684053817a14a4053807100a6179c2ca859716ea4c5c82b904309f9014e05380bd0a5204d48a190af01b20f4420780532426528c62492c280e303647a680710a52411a038cf4d014e04d403883df07a2321433e8659292213cc3bd8a1515c62b145188ca515b901c62948f4d014e02f42578ebb0cb210d490980710ea103662e3927c814f117c29480a721da036415a90ae81b314a405390ed0b2a103c15a84fc817b14a405e8c29061a305406c915b26ae028c2fe85e70b2a428c822931681b308541dd80bd0a521b9461440bd81ba278c05e867d08bd02f606c89c5026a02f4279838927c21dec5318ac5146211ac50a40bd826a14a406c80dd0d3202f4a4884350a2616fc96140dd8a5204d46058bd927c6197c571926d01ba2b5232fc1350a5203644e28bd927c61dcc19093b115ae0376053949281b314a409a86f30eda117c30780a70cbe4b0c29485bf1892037406c89f1100a4eac4b18e1088bf14a409a92c30b7e117c2c580468de704d4379848189024b0a379c1350c6f19bc23fc04725850ce609a92c2842b04d49f1414b8dda11fa09ad185026a1eac10a85c90f42052c393833882971eac09a814b0b92489450e87ab026a))))) (q (q (q (ReplayFast.packedGroup 6 0x46547e942bd95c22aec56e8755127623c449c8cb31b2a24cc6268c0d087e2b8c53186230eea1aec3bb8aad19aa1dc44d9908d149609dc8b9802107c60fb49ba82d5057a4e5a16ac2770d76423426589d7133e26e41798355130a068c2c087ef0fe61f1c3f49065006e112c25c8fd2857b066421f8a631576275c4cf8a310522480c4fb81650a4a03d42b485810b4a4d040bf8652853310ac79f83f2851b19fc5674111828604fc088848727b1069e2c58dfa833b025c27e40118ee600420bcc773155505261dd93e2819f184406740ef8ee61f72067c63f0c7a3a3c20383fd091101163438bfe806703bc0678033008a1de40db404595c600cc06783850d0e10247fc89aa8067033c0228a31029206dc29c817914c606743468ae306aa2b145678a15035248b4a0b886707be30745ab89cb1dba00cc20b8474833b05e453180cf036e14e45628149159e28540228a3115ba09e414c417995c6033c02281b70a720eac56e81490eee4ec20a4cad7019e19ec0a48f610862185ca4894188293052406780ef15c61f0c2c4838482932b5c0678ae30eee13cc1ea8ea50b120ebc1d98e7315ae185c067867b0c16255a022c04515ae033c33d8b3301ff17e48764045819e03bc50a8acf008a03fc148854f03b221cc5ab865102f21f3c2a2814882f3105c296896f1ca503fe0228a63159e033c0778a1505c603fc0bc819d051a2b8a0cec47f01de033c02280ff0a5a199c56b82bd00dd05e62968149861a199a07fc0cf01fe4b0c1868047116e028c64d90aa81ff2a740228a63142a0b8c56781d9158a033c0778abb133e26e401f89f702ca02d43e980470a722b8c3e780ff15ba052425f84d522a605e41bd82d510ea3104478869f117217920bcc11d0679052634680470a72456207fc0b505c6076413c86bb22521d2c9888921110e069c376843a808b03fc0678ac5008a14b498c8ae315ae0c1c3b68acf2586067476c8149120a311c69b82751da5052676c86510c9e105c37385190e6605e207fcacf03b22852022c04515c63b4c8cc8384808b033c0778a15159e27dc17481d901fe14e454e83070eda2b5c57192bf1db205242d2804503920d8c736834d047505260ec8109816a0ba476640ff953a02d402385b51d99033e50a8a77019e03fc4fb8149146204241c3cad70c2e363c9f1414995ae05243088a1501fe27dc17a829d14ee00d406783870d720e6c4598855021219bc250863f039a466a1cdc0ff13ee03bc55d8a77019e2a7450a840f15ba132c654839b1ed5103e50a8a7701fe27dc01a80cf086a2a721c3c149142a29dc07f89f7006a03bc0678a9d070e22c4207843585ba4b7c4e9440f95762b7426592c119523dac016839b8e5a2b3a1c3c1490c220a7453b80ef157624ac1c38add2582335c01686e7275a19521c3c1490c22285407f89f7053a033c53b86cf12123a3c35886fd0211052653b8a1501fe27dc0678a9d01de2b140a48109142a06a407f89f705ea29dc01a80cf0cea238c0e681f510962c0c32e42dd882e107c23e8ace82932b8c01a8abb15ba132c3bb92c109e605244588ca9089a112c56783df082e185c487949082931aec0d488ff0c5103fe0678a15036e14f40a48a3105ba2b8c07f81a9070e298c1aa922d10ce2d5ca0b83df09ee05d456781d918cd0e1e29e83130f6e1daa07fcad7036e0b7456286810ab6298c0a48a31142a033c571853d153a29dc07f86110d9e242456781991d1e076420f838724590b7607781b7029228c450a82dd0a7a033c55d8a77153a2b7456b84cb0736298c13c840f159e076420f8299158a184402e84350c8a19541ef85b5200d10d650a8a6304f2066474781f30d62213c37389250e5d103e1cd8ad7036e0524518853d01fe188c3f3439b95ae06dc0a4853d15c65064190839b2872185c96087512a1e523c24383c7081e4bbc74f822f21ba18c2207d39509ed0f1e11f905f25dd0e6e0db814915ae28c450a82dd019e50641898a770a7a2a748f98acf00ba076420f861106c2100c27e864500f6066474782a9070f1ac471a886681bb028c06e40cf819e2b8a14cc1d905ba06a44e88f98819f033c43c92be836f0e14571419d808e13b456b40cf819e1e5a09bc66f0b5503d655d8c3515b903460b282fb01a5033e29189f714ee285417480cf0246105c07a8acf03b2034427e8ebb095e036409b86811a7104de50a803501de2aec56e8ad70996017422586451166066463c40f5819e188c29180ef0fa247cc07a8ad701fe0c1c3e140f5a3e608ac6e1831681a3033c2018ad706c25062067c52301ea033c50a89f705d229dc01a80ef026e03448a185912585034620b8523157629dc4fb83df095211246fc88b3196601ec642880b11de034406a80af02ca145c53185a51b863f3a09bc5692286409c7f485d2819f048c06785692086450a091c52301eb25bc98b40cf942a27dc174852314ee00d40778abb082e033c56e84cb089622a44598cb316fa202c4778edd086a103c27e807b01a202bc96a8516819f105c50a8ac50a46033c51880f5062e370c76e89d1120903d62919031180e411425740cf95c628544fb82e901de18340678acf051a454c0378ad681df28540778a7701ea2b743cb839b159e048c0a489f708be0a62091c0ef14ee285407a8add0f2e0e6c5678ae30f6a28c440e8681158a) (q (ReplayFast.packedGroup 6 0x99c32a41278ea6007474f86550c1e184c30a8019012a191c4fb84a905fe4c845314115803a0a74a08410d8cda006206ac11d168902c61c787910349007e002839715c22b7455d89d7133e2b8c08686bb094e24cc6238bcf003e2a2c23b819119c21ddc239824309ce16e4236401f95ba001408684a7127236544998c0d188e2b8c35d8ae1072e2aec4eb899f022a29dc265801f146206e49ba91e519a608f200fcae315ba043435d8005094e24e46ca8ae1022a29dc55d8cd5126624ec6208c47024e2b7457186bb26ea189c66983df07c64d5c4fb831d0332275c4dc83630522324416382d9060601ec50a81ef188603540588161003d049e5718add021a1aec00284a712723654570811514ee1dc455d8cd504c6132c4998c0d127623c462089311606311c1cb89b926ea189c1ef91830ad234cc3c385e5030e4654093411595c62b740868005094e24cc3ba8aad127631044988b03188e2b8408a81390d764dd431383df176627dc0c3c199153a3b4c1b1829119220b1c16c830300f6285432e80b519a104e657186bb0a424dd4313819907be3b4c9cb8c91027210cca484115800a0434253893b11e231044988ca1160624e44998abb15c62b7435d8c0d146206e45ab8c4715c233840d48a1515ae04540c38a9c83730d742c08786830f267c4eb86bb09c210fc67081ab03d61ddc5258775155a36541cb89b90c4e061c3c382a3053e06e42478f67083a08cc22c826326b106e60cc81eb087e13846ca839713ae267c4dc87f3047a1fa444d803b07e63f042d285db03923be406a82811c5627dc1468e76830f15fc3f9823d1136175c0e9411595c62b7435d8c4715c22b5c6708ae30d761ddc5258775155a066431383df04ea16f430f895f159d0436562811515ae04340c386110579061e5708c8f179e04545718ad7021a2b1430886b927460f7c31e839b258504965e78ff2821b0454571878115ba001408a8ae315ae04341ef8ae1158a184435c92c30caa049420c8a8a824b066408a8ad715762b745708a770eaa4b0c5628005021a166c49c8cb309960f7c22686110d72100c0928199006a28548458186824b001457089f7024a061e4d08a30824b184418290ed07160dbc855410d95762b8453b8755127232cc2658ac50c222b8c36186c10d72275c4cf810d0ad21e142e984770af616043f9863d0c8a13fc44d85b303320fdc50a8035134227dc0518a30821b2aec5708a770eaa24ec4788939196630744998bcf09962b1469985e50b4a18445718ed3258604340928a8b0392195412b8167837208ea092c39713ae267c4dc84e700f604943ea883302ce022c0658a3108960d8c9bc82c7096e28540cc83eb1ddd045657192bf158a0454133818715c22b7455d89d713720b5453b8ad7099634cc3088755046618f449c80190b6636543248a150ee2465413786fa85ab0e6c1d54115958a061c2e9811514ee0e6c16a83ab87b618f216acac50ba6099e0168ad684671d545dd871c822b2b142e98abb0f7a00145708add0eaa24e46ca87710dce08cc08a9399005a2e0208acadd15c22b142b4939923ae04520c3c7bd000a2b8456e8abb04ce174c23b84030816102453b8755127236543b881870467183c30885e6830f1b9c9cc81158eaa24e46ca8cd504d624ec4788569005a19543588187049608cc02b8b07022a15842d28c3502ba45249f1426787be2b841d78ae315c200146578947272e1dd45568787068a3b4c201840b291e138a002cae104ce29dc0028ac507560b5420493be875f362c54542d5958a0b5457143ab94ee2b1457183df05ab1dd4556939707361844016863c800b2b741338a7705aa2b8c5318ae115762ba44998939127624f45e78c0d1b2a23c43f087770eea292c55683ab000a33844c28787272e0664518834506b20a441d78a8b29e6139a1d7c29107be275c4cf89b917660b044fb82d902ca341c2f285a5232a123c0e480551fa61e32002c3df14c62ba449e87e1127623c46208931194224e46ca8933188e29dc5718abb13ae267c4dc856908ee15ec2c0857f075e28c4a72835523ea1fcc0858811113601ec1f98501000a14840488a9d02ca3864a0343af8afe16042bd856907be29dc4eb899f176627dc80984ff05fe059454e807b0d8e03543f987e9113600ec1f98dcf0bae3f021d5ca6315c22d0c57442d584ce2b7456b8ae30d762b1430886b914ee2b8416a8a8b08ee4b0c1cd8d8d0c790e6e338801885ab2b8c35d8ac5057b1ae47e68c6f00324b0a133ca6315c22b7415e8ac505aa1ae456b8611075628c41cd861115c61b0c3608abb0eaa24ec4788939196630746ca84cb14c6275c4cf89b9033207040e18a1505fa09e4397872103e61b9c13389f7039a0ecc1d784771a66170425d86fa87672b8c36186c115761d5449d88f113ae267c4dc8aad0ba634cc2e085a90df50ebe051843f25de13fc9ad940b07be166c54e84450cd2107c56743ab95c21d544998c4d15c60d547fa839b8caa4b0a16ac2bd158a2b845718a630eea2ab416a8a3129ca0d545f58ad703321844183c02d0ca90b5615e8ac515c22b743aa89391b2a10fc4d98ae30eea2ab42d9877714960a440e082d5061248040eb8b3505d3184c04a42d595c22aec56e87551272365421f8ae319aa24ec4788a6313ae267c4dc89f702ca149407a85810afe) (ReplayFast.packedGroup 6 0x138429c81f1023e29da023c9f705be011c382411f8a062b3c4fb82df006610fc20f85490206218445482a911ca032e03d8abb15ba132c222844b07be032c372800909fd0456308865481ef3acc0ac922481cb0a7435b8fc6816325743478311050e14f429c8e4480a3015402885a080971d544998bcf1662362c7f990be8013000400e8033009626ac2aa80090a7a2b745628463159e2b8c35d80b11b8e189c1ef890725de12640ce8d8327c502c600e8001158a012c56e80330aaa002423185f314622b8c35d858b25de08e42b485510bd223b44928947130a298c1408a63159e2aec56e803303d615a44dc80b114ee132c08a40b18d2608d2004c01d00962b740008ac50aaa2b8c35d858b15764bbc11c8591006607ac2b489b90aa217a44fb8009159e02c41cb831101ca2a7407b8a770a7238f208ac5df0e2e1c74376845926b103de2658d51083e1bb437587fb10b209ec66a89251946327a072c01d006615442f485690002012c2aa92ef0b22162c00480b106222b745678abb135626f42918e4114ee424c09184cb0b4a41142ef843911da241c24c40b1958a2b744fb8abb15c613840198a630f8602c40f88a9d137a1b64091828f208a0c2c25740b182ca0b9435d8239006626e44c48a4b0f3628c44c283291a96251c4a48087098613246e388711b2a4342004c01d13ee012c56e8001158a155457186bb0b162aec01985690cfa002453187c302ca338c2c48a3114ee132c6a54009803a00cc4d586170aaa1d4433e8ae325de0c441408ea50082089499582590011012e2aa801d0b2600cc025853900da0c54185807901622a749f1948f1c3a4bbc2ac9095029e2dd2058c593009614e400e803325de162c0368315061601e44ae8a6315c628c41aa8abb13ee140c4c4837714960deca478751212a52fc30f8ad680f30fec8e484fc80db007401985390d1e1db2030c68f0be60104127404b803a162c019800100da2a7455d92ef15c61bd4531804b05b20c5418589f71462262405a8165042e292c1bd8ad70da6360c1178b0d291e54a2025c01d00661bd4531828315c61a3c27a89f7008226241128a4b0362096412b823b2731012676782ae80030074024804b00022b8a025c01d0032012c0194001803a0f6c000801d009201e4058804715ae018497740b1803a049a03cc01d0066007c9d580f715ae1954392800984ae08ec18e4001803a0124000807915c200245188aef275604e2004c01d009201e40048ae080f3007401980e5008d002603c801d00122a2c0c394188013007403c80b115760e5c0248acf0002188c2b4899f137215442f484e10eee1d647c38a4b126624e4498893b179e049465088f101ee03241c781a50b4a155c2e685df0bc2047c35a8a9d2746442c06282270e76265c7e080091e2e2bdc0cf8182816300749d587bb050a1b6c3a2874d02e60c7203cc01d053a1c3402480010aa217a4531835500f22a2c0238ae1022a2aec2c7921d16e501e600e859301ca2dcc019819913422b82024c01d000215442f4804900f22b840588abb000a1c340a4811502ea2a2a08aca3115c6298c4dc87591266313466c85ce81630074024807915c2298c00086230ad2267c4dc85510bd24eac2c580b104722b8c5458a31022a28540b38a770fe20f7c5f0416786aa1d6c499810b13422f3c626808d033646a46c583e1055504569d581bf003a183c0d4865480f3183c00e8033022a0074019860f0d1201e43cb80e5a5de164c0be4079803a2aec03c80330c1e1a2457187c315ae0e0c8d089a9005a13bc8e38539151501e600e80330162039411587c28093183c00e8049029200cc3448079036d052600e8ae10162183c0008ae3003e19b45778139a5de1d644998bcf01ee18f41ef93a281ef00740d440b18c1e00749d581c3027101260a4866d01ee00740a481c5146201244fb80010ad202c4545808b02cd071637a803282cf33dc57040b1829219b430792ef0b262dcc0df80b08293007402489f71462059c0a492ef003e1cd40198689062201044414149803a28c402489f702ce00740a4801e82cf00042b4801d0b16059c57089b50065059e00e8d21151503de00e93ab0f760a1436d93450e89012600e80490066183c07b801f003a4eac571831d06ca2b5c01681670ca903de00e80490066183c08680b12756162c2c787bb02f6384414286db16e63f7c3a6815509b217d40218963002603da058c01d0066043430780012832061c83680b11ed206a60169398816300740198ae10eb224cc6269419146206640e282a5052e0d1405880c8830f4bbc2c98e110db60d945b984030e4a092ca5f948f06810126307801d0ce6012497785930b16118c0df8b73003d049e00f8115a7562b5c030c1bf060d0126030801d0ce62a2c08a80492731045600e8ae10ad2007c6c593ab07be0dd456b4061803a06da025c68900310006000801d04cd000600e80011462012c0308655037e4bbc5718127022a2b82093c01d07760c72030c01d07b5012e0198a1505ee2b82000c2d9003a000402581c1006628541758ae080974d941648e9f0ca9000616c801d024e2b8401986890ed21d742fb84f10002018430781d515ae012c3e14127828200743a981270376070c0e080572756285425684a9003e0c0408689f705d218f2093c2d9003a049c160874f0273))) (q (q (ReplayFast.packedGroup 6 0x19940f180da819703d433e8703062a254c4e291030c2e032c231801d026a086c33184171d4604544208849254e041c35c8117033204643ba82508233271454d8a61066e29d4165870b0a0d045e32183d116e1045600e821b0c2e1c0c33184170226461c30b87030cc6105c00e811514fa29ec53285a70fc5045630b87030cc6105c00e81150b4a0a6a08ac5071656328c2f588ed1a521dd4534411384362a6c19b8a89089e2caa07ac1350cfa1c0c88186170cc6105c33281cd0196007407a89e70eea27d207ac1130eea03d41728a5282272a6c5308337016a0b94766410d8b4e31da07ac77520fa2a3434d8ecb0e8103ce55c8aab14c227d42d88a9a81b7185c38186650cc600743a88ee7025e4a9c35880551f35032e30b8703026a26bc2e88e830cb22d3c70e853109e6517c3bb89908193160c787401b807a006c80f803a805700f400d802b1625027616d821680c31ebc325404b8ee6002201ec9d50eea1dcc2f4402d87f613f2011c69d210d0086769939700424b0c2e1838f034900860308a8b1f664b0c9cb8ed3072e002457089b913ae2aec00f84770e1a00b406480cb158a1d546c5893312720f7c0108bcf16ae008c273807b007a0a440258a30807b002400f92c3013a455c089803d159e168c26a80db0dce19341c7811d034a055c20b890f27b1036e22e87470e860ed430e83b1297e0cf2065c00123ae00f4a47809c81930e5c9cb92c31f6601845458abb0012007c23b802d15c2362c1ef80c90c22043431e40c980c211dc545800915c22aec3aa8933179e139c76992c306ce007c38689b913ae2b140258a3101630a4406a404b8eaa24cc62390090c521e044d0402d80122b844cf89b913ae1ae4016854b158a04846708d8b03220fc4121835f0346012a030d2c3272e3b4c00480610162007c2a58593022e0d9c09340b19da6069c961406d86063242030c0610c3a187ca5f806d007a4b1c97792fd047501b630e861f297e1d3c356848525fa0d02030c06100da027624292fd01a901b68ab83c680c3523c14b8487078d011e308802d073631ba019d2ef1fd1002600480470a7e0274019804715c6018456e8ad701e62b1435d80090fd6298c03682db053a14fc961880526ee01ec1ef885b0b9d01b60198047001214fc6188a30808f1e5c00480470671018600485351dbe00ca023c047158a099c01980090b16018408a8ad680c306d40df8656808f00249bb858b0c464e5201ed157047d0026019804700c2002433e90670c361d9a004c06d00c22b5c56e8047157600cc56780b1153a0024562868904da1844079863f0c7a29dc0da81bf07be100c20580571b26026c65984fb11de000408f4009a586018456e8ae30d762b3c0588a9d00da011c55d8033001213dc27d83df0c4e23fc62088b11b2629dc1fd840501921cdc3b7803d00ae0a043e140c9806601b4023869309f601ec54e8abb13ee1a7c53183110ed900f634983150e6e00f404b89bf00ad02c6036806115ae2b740238abb006626f4344869315c62b1453b86bb2586002427b82191a6e1b9c473409d80660464961406d80da011c01984230ed901b6019867d0bf501863cb8ad7258600cc023895d14c62aec00484fb00f602745258fe9090a121c05889f702ca074451880a500ae0c2c0368060816325742f98737012e0dc42a5805705064f7a04ec0470066257404e863913ed0276004804709f600cc023895d14c60b94062807b00122b8c55d863b1b0628c47f0865306aa15942e78487189a524444491811b69011e55d80330f2e138429e853903e227dc53b80470cfa02c4531809d14620324571898903f2292c00489ab2a1e194c47182dd0b4a4382064cabb0f2e14f44fb80b114c60594023853914ee13840f8852315ba2b5c26586170dca002457189891496475ca4840b1808e11bc058826b008e00cc188867d15c61e5c0e28add0a7229dc29e804113ee13840f8852315760a740648ac501b61aec66a81cd124a21c405a82df05a5032605880470f2e2b5c30b80330cfa14e429180c90ada18fc20181fb2609032601692c08163011c3cb81c500660c4433e8ae315ba14e453b853d008227dc27081f1044a088c0cc81cd016a027451882df05a621bc43a8c4d0eee23c41548a4b023e01ec00484ff10c64e5204ec387008f1e5c01980b111ca02c41cb879709c207c429c8a77159e107c29e804113ee2aec01981eb133e275c56e8ad709962b8c0238a31165e2b1435d92c1001202742d295730fc6233c469857f0b02311c6ca823d185502768c9855f21da121404e40b18f2e14f40588047146102c655d87970a7a27dc5318165159e14e453b84e103e200cc571850f155a00240588ad71312115c52588ed0f364c7c2d280f481632b8c019868f0f2e14e429e80410616093c55d84e103e229dc4fb8a6302ca2b3c2878aad001203244c48a4b263e056415a4047959e27dc27085230a7210b40f88a77020623a44438861103622a4058804714c648b457140b1883e27dc16f8abb053a00cc0f5899f1372275c0cc80b114c6059434f8cb919263efc1518377074e0e0402d8af310ba2c4413e84c50d8a36a2058c41f13ee0b7c55d829d006602c456e8ad70196132c2228ae307be0a9c1a2834f1496047c00484ff1fc2049e2b2846b090e523a08fcabb155a174c8894047808e) (ReplayFast.packedGroup 6 0x1c0c3938d9c804728140ae92bd00122aac09a8a9f01fa29ec4d58611022a0a7421f9393081a228c011805d09a1057617780e5257a00243d48aa704f22aac1cb8135153e03f453d829504360d54343875f0ec229a4265828102ba428c03d8f90850340742f240fd81ca4af4004811513560a74136879905021d7c07e426d8c221a24065826d108e18f2140c9e71356184414e80e5257a00243d48aa7026a2a7c5558a05007e24441c4888b111a29a442788ad1b2a132c39040fd9356039495e8009022a2aac1aa829d0f522a9c09a8a9f240a281413c82ef0f3219bc3438761154629a4021807703b21b9c742837b01fa05343d340fda14603f403d80af1cea45da13ece8f24f509d60e086890616095490b40e581ca093e0bc800881ef41ac279402585ca4c24012888681cb2a9413e8aa3026a2a7c0728a53155603dc70780450dfe29a42e88df7154e1e8412784f306f6086c1a588a504e909f613e8db281ef2a3409a8a9f01ca294c5558aa301ee329c3d08aa7072a13cc1a5898904eb3a344f38e43140903de5518a8d026a2a7c0728a531556169487e86e70dfe2a9c07b8a69083e132c4e68aff04f209dc47488a91e8e1c7a07bca8d153e039452988d91f2629ec60d89e681cb39ec502827501ca29a407b8aa30502209c546841f03b24c942d286e70c310a06912827481ef09d407b8aa484fb056475940e584ea39ec46c8f93008a1a1c4f38a8d0bfa28840728a7b026a2aac10d88c9166e0d3c2d28dd909e509d63198aaa842308444cb426f927a1f848d68711222d099e228948e84c70a4488e425f8622226212cd28916e9095e25984ea824712a4822812284a737e48a1807b1d3213aa128c7a90511037629e830d01b9093e4178b7480ab015415b420f86124d72101c5230405069e05a8ecb1add065620484ad094a083c7dd411181962b52077c66112a5039e54d851f1571001600e9399000a4a6c243861d1fd24bbc00cc22f20be096c86e4011845e54e2002c11d022215840d3948f290642541c7801d00221f04073822f0e7a094c74f81550ace360c3a893d90c2e1a9c278809700321d1428b80ef0009004608e81110ac2520c00e948f212a0e3c07381a702aa00246c193d909e2025c008411181ce523c0ac81570ab204447f440e7a91e15340ac811d068606540734111823a0cf484a84851b96044402b424ba7260d8407342498dda233211fcd17033e193211eca9f03f2294a0c9c193154505d60ba806884770fbc5bd8627048a07ba11cc12700d108d6347830b0c6908ce948862a807b00f411e411f807a047c2e0422d823e00f42e24223807a047c251414b823e00f40a54221807a122a10cc03d023e0f6210bc03d023e3eda102c03d023e1bea0e7c11f039d07c601e811f04bd07be01e934083c7047c01e86ca83af047c01e919c80e7047c01e807281d3047c01e80e883ab00f408f856283a300f48ba41c9807a0ae20e3c03d1ca9071608f803d1fa5070e08f91a4837f00f408f8d12836f047c01e8d64836300f41af41a9807a047c86841a5807a047c867419f807a2bd20cdc11f007a31ea0c5c03d11b9060e08f8fe68303047c77c417d823e1f2a0bac11f0f8d05be08f803d15e5052608f803d0ffd049e01e811f0ff503e608f803d0fad035e08f803d0fe9016e08f803d00b5035601e87d4817b00f43fb40b1807a1fca04fc03d162101a601e87ee80a3047c01e8e7e806300f45ad402d805a00c41d48305005a00c404f817b0a5e2c3c05d875300a216fc00c81831ca64c8403480b12a7a0b0c16080d7079211d4301837329f101460168031013e04541b18050813f14bc0ba4051845a05ec58780bb060a01440a440698a5e394c0be4031806201a41b1811480d300b4182809f00d210bc06a4069860a027c1648069005a14bc28c80d7017a035687682c0817b0fe4238849b0441027e0348055005a14bc0b980bb060a027c0e380bd080e0354217861307ba120c3ab8931160614646c780af14860b4c56381d9024d035687681a8813f062c76b406980d200b42978519017e00b2034c02d00d214bc3a99257060a14440b7815901f20f0c1df809f0be21ef2034c5d100d102c600e802d085e43b406a93e2806306041b180b0805b05cc0cd802d003a02ec18281a5006204543d8830502de067a0d4c095058500c63ac893b11e2007410d81a900620ee41b1829107220cec12483bf02ba178458d4031803a0cdc8c3801d043606c467b807b006213ca0d8ca7b0b4e29f20d4c3210229069600e830502f61ecc08a819f86c6271a018c363006100b629d80a3005a4c8420284fc83374b0c0cd857d016253a20cdc02115c5061e67b8a88805b00b49e3417385d605ca0c1c4d30b1a18120bec54102f60c1416082c3038606ec04a8f030c260fe421784d307ba127c302402da1da028c016405180a2229a0bac4d90b8e4df20b9c0bb142602ec0b9801d0ee628520b9c7751409049e1908a0d0c261b542419276823f26dc08f81271371045e18691f30cde23f4447822b0c1e075c12a8bd30cbe070414880eb284212ac96c81170f86081437041678de6214a0a4c5c724e104e659282310499049e00e87751361047e3b989b682331854309819c822b13cc75c877d155503d63ba864d1545036e118822f0156043c24180568197032c33e86170e06)) (q (ReplayFast.packedGroup 6 0x189c00489010f5a21ac52982f122ed012e0448a9e8083008c03f8a7b00822884025892f0f4a29a44f38055154e021c33e8aa3018e2a7c09a853500a600243b58a8d0dd20c445c782b116b1031e043867d154601fc53d804b125e29a402a85d501ba294c1888c05018e2a3206ec07f14f6012c3d289e7125e29a4043867d1546015455380411442008c1788da902ca23b440f80f701ba2a3207bc67d0f4a24bc29184af0246094a06ec5d5018d021e03f8a7b009624bc5348055154e1e944f3804114423d343b38769151a14d41888a9f14a626346d4800911da21c422b8b0b15460dec7598aa480ab01fc53d804b0f4a279c34786f515563d343b38a53151a14d411e8a9f131203dc2d28d008097038c5558055153e04d4025405580fe29ec0208a2100aa2a8c33e80dd129623c455385d5010e294c18887ad02ba301c3e640878baa01540978aa280ab2a9c0118aa10d760104510807f14f61d4c4bf877300121eb45298355130a251c4a4894b181a371c43289071b2a23c48fa8c2b0c4e09240d183df00aa29a46f3815d18a60b644f3917720ca021c10c824102dd0156553802315421dcc0048135153e1aec4bf8cd71b5204dc55286e713ce3ef4546914301ca01546a4849f0d5e187c30e819c82bb1d4c5348de71c7904de35d81d519a62e3c0b1809f029503962919143014f3aec2cf404180fe29ec0118aa106162ca453480e5008227040538c0715562a9c54f877300121eb452981371b52279c8719357014654dc10984a90b3e050c164413791da23ac6e38c0d185644fc75c8199068a48c2020c0e500fe29ec1858a8d00821a3c11a87b70f522aac27a8a9f14a607e44f3404181122a3455580e50082294c3d6804a80832a9c0208aa301ca04be1cb80fd0f85010603f8a7b165229a454f84cb01ca0c2c0118aa112fe1b3400487ad1556294c35d8d51154a1b9c0a580410eda04bc4f390e30146084c90082c926ca0a4439c824c825f1aec0b287df03aa09dc6238c0d19a644fc1ac809e8083008c55080e500fe29ec5948a690d9a002455586bb0f5a294c185897f0a7a1d7c4f3804102ca1f7c0ea826b188e490c11240e580fe29ec5948a69061630140de876b1c0e2a345518535018f2aac0118aa1153e2a9c3668009083e1aec3f18ce718fd01fe03f89e7018e1dbc5348aab00462a84097853123d60392097caab02f200240118aa100fe279c063876f14d20fbc54684e5118232843bb8aa501ee032c2d2819281d72a9c3d4804a818f031c55380e38f52093a063caab01122a7c03f89e700462a8435d916b1a0629a2044c135049d01fe55580e314420c2c0118aa101d629a43498c310a7e14b454f8a8d0096031c04c8a53154e045c5518c1b0d7605944bf807f11da24944a385e5049244fc8598359030101fe2d686bb018a25fc6e388c51946241c31386292aaa139c1f4807f011207243a081a1239e067a08bc04b01fb032c55240eb81c628840758aa701324b0a075c0231c6e2a82072ce37154d038e0458023154203945348daf01d6294c55588c5128e008c55080e306aa1a3c89f8aa681d7008c550808b01ca29a46d788c716821bd45538db11555039655586930116139c071c8cb118a21ac4a380dd0dea511c52940dd80462a8455386bb0ee626140048a530622031a011c0e50046034616b8a5280bb23e40e3402381ca1d4c95e8009026a1ea40118a2100ba29a434393cb01ba00fc0688de7081210a2068c0e5257a00243d480dd0046288402e8a69279600fc343813501d61d8c07183df01a203f2071c97f01ca4af40048aab026a2a7c3d48aa70046288402e8a692796279c06e8a05043629ec27282fb04f205944658bcf0fc2038a07ece110c7a11e407e89730dc103f631e84790daa137a075d2bd001204d454f8023144201745348a7b04361a1c3fc8aa501d62f3c14584e5022a01ec1ef82910c7a0b0c1b5800a81d7017453492bd001204d454f802314424f2c4f380e50436037450282fb0f522a9c13c8165155625fc44480e391d63cf484185e506ae225c0c040dd8046288402e8a6927961a1c95e800901ca1ea41cb8c3106160704594922f04ea119c32180d18c2226aa02ec023144210fc02e80dd0082034459780e5257a00243d48aa701a22a8c09a8a9f0046288402e80dd13ce281417d803504f207640b381f681a34af40048135153e008c510805d01ba279c21f804101ca1ea455383970cde095450280350ae6208406882030d35017621f80231442039495e80090f522a9c09a8a9f072e086c0318a0500ba279c06681371545017607292bd00121ea455383970046288421f8063140a09e409a821b153e2a94308804314f6132c071866f0ebe2a8c02e80eb284219140cc81d905c60ef40ec82e301f503ae1cb80e5257a00243d48023144210fc0318aa7140a04d454f8aa501c619bc02e8aa30c221abc373807681c7039495e80090f522a9c0118a21087e04d410d8a9f154a184453d8c15151a038c31e83df2842139408388c715b22a8a071c30d0c22038c36b86d5025e1c0c6ce88491169018e3448177061607043ae8275008203ac08b920126ca0b2487693b70c86096c20080e30dc1008e95e8009026a2a7c55589ab0c2203f453d80230d12032c03184d080474af400489ab0c22045414e8a0502ba008c53480cf00ba) (ReplayFast.packedGroup 6 0xdfc2278983087a231c35e8d950172017a03bca75026a2ae403180771425029e05385d1017e2dd2053c53d14ea2b6c0388acd026a2ae400e8023153622444698ca3196623b46c9911307be15a427b4071826a2b6c53a82cb003a02a423180710a7a284c0218ac321c628bc8068ad50c2e1c0c4ec80cd1b9e1ae408384f7026a007424f80a6819b2b6c56a861705de249442788651946319475081cd149219ac20b80cd066e141c54d40cda68e5242054c0a9018f044450940a994ea04d455c8a89003a086c56d82cb03d602a41bf844f118e36546598dcf0172111456a86b90dce105c30b8208815300740f580a915a901d60318a13026a27d403a8a61046e01c417d8135157229d456d82cb003a008c56680cd08aa15a410d8a9b04a6450c41083df29d901d609a8ab914ea27d40318a1315b600740118071159a11544138a9a80e3018c00e80a91355018e12f8071018e01d4517822b00c501d6344807517b227d412f8a61018e0b9400e802300e22a2409a8ab904363cc40458bcf1f2223ac1a38999078a2922063c68900ea2f644fa8071151204d400e821b04be298455c80230dba28bc79888cb179e21ac4758999055a2ff42794075803a01c453a81351572086c19b8111287a233c6518bcf11da34a456d80990f52390c2ae4071803a01c454d8135066e1a248fe825f14c21afc03a4071826a2ae453a868923fa097c11b8c071e9a148c18587a9059603442f189990b4a15a45ba914309f6031c82b860f0196343c03840d1826a1a24603830b145e097c8fe823714c223d43f08bed00eb29241368ad480e31a248fe8403211618fc0da80710a46034427580750ea101c609a89f504be298400e8337153601c4a1e88d710ee521c13f837b04962922038c01d1536097c09a80ef00e22b6a068c1b50c1e1a243b6876703fa4c146ce879504b100ee17881eb087e04d455c801d0046086c54490df01163cc42d4830f119600ec3f087e5112e049a054c6110cde1c0c7938d9d10824a9c35790e903c9027632791a725210236042808d02e9015618285ca8097027c0db404980461d54554402b89ae4b0a011caab258601240118a2100aa0452011c115154a4b0c024804b154e00ac502802315420c844a6870303362a8a044c7ad0bfa362429c869900ff0e4c7594049a5862a940258135154e2a7c0158a050046294c13c81150112279c03f89111d2240b4510834506f60a4419e833b1ce6555c1638049015101fe08a804b154e008c55086bb258604d40158a05111622246e388c5211230343148a2103320a4403f8a7b04361e1ca7a84e680ff012c553802b140a294c13c92c3026a2a7c0118aa10d7622346ca8cd514d2373c25f8cef0dce222c6e3862707be42245108889181a328c044803f022a2a943a98de700fe11c43c384170ad2175c283914315190226044888b00562814529804b154e008c55086bb258604d404489251b9e2a7c13c8cd514d202742ee878308d10226044811500962a9c0118aa10d7600ac5028dc7211218a4510819905220c34573408980962a9c0158a0514a609e40118aa1258604d454f8a7b043603440448a6881a31aec66a83ef23d2248a044d2c3026a086c04e88c501110276529804b154e008c55086bb258604d454f802b140a25fc4a38985144210540e18aa281134b0c09a821b022a012c553802315421aec0158a051b8e42243148a2103320a4418682c500f620aa043c61f027101fe1488ecf068a18a40cc82c1058e10cc05282af0842054473940558f5a2fec0a98dd880972a9496187a90dfe43fa020caab25862a948ee84c6805700ac020821b026a0e14555402b8096093c01589e723fa1a3c55380231542118c551831502ba01042b48aab0d76015463f8cd7151a249447d914280ab00ac4f391fd0d1e2a9c0118aa10f4a2aac35d80410b0215fc3d68a53062a057426584631546340c2b481eb12fe1b9c4d586ed0dd60154546841f024e07143f28cd5006e1f6a02ad1431bf213ac4ec8eb12971014e3f481488057012c029892f14d201fc551802b0616381c6028aa7151a132c02a8009010e02243738d4515561e742d2809d14a60594108409d8722131a044cc7f154d021e0118aa10d762aaa015c02314422a84029892f14d201fc551804b008215a40f5897f010e2a9c26580c7151a040c01588f71242218440d88a91232364c1ef901505be259415481610c4a00f2015c16505be031475e810311ee23a4443881b23ea24647df8897197200aa043c07f15460b7c0118aa100a624bc534804b018a010434786f515563d34529857f0b022a3434d81650206027447b88e9110e206c1c086c71f7e00ae01580d280ff014c025867d182e3d3452980871519014e0298a21165201042b4807f01122a34063c257228502260118aa100a62884185815d00fe2a8c025804112fe2aac2bf85810c661eb404c8a53154e059422b86bb11da24947df81c519a901fe08b8aaa80a701fc5518053151a012c0688087931a03f4004407f8096014c546804100462a840718aa700aa00243d68aab14a615fc2c0835505e2059454680c512fe1a6c04e838100fe222c49283a704ee07140c086eb209101fe6e3881f194647d4069909b0055015602586cd02ba0c444c68a5280a701042b491431bf22aac1ef807b01d6008c55086bb0ee6)))) (q (q (q (ReplayFast.packedGroup 6 0x45c4486407180a6009403880348037014c0128035003627d4038c5451a061d9c3b687ad061a01fa00dcadb0036031409a8ad5104e08dc029803515722b0c0388a61004a34bc1858a2f05b20074011899b00ee105c24a8905121624344838c47188223c43f0892523ea225c04c8f670b4a16a41f3816f015e32e404f4099826a2ae400e8023133609740c085e280ef14b4191401b9586014c5668135157200740118337153635bc05a88cf11a6235c6518c471b2a2d5c40588ed1ece34ac12e801b0087086c0218a888037284c0628ac3006a10fc09a892f16521eb45178969046e47d400d80d280a700d402980251a062b5402fc01d0c2e1c0c3328663086206340b6405380a61eb453087a915b6009401a81351572007401189f5046e017c1e78337153601dc59485391d4a284c01f80ff05b204cc6b788d111ae12fc40587e108f225949848f3d080a102403d837b068a1e3ca1f4077826a00d402987a900be0f3c3d6801d043603ca02fc0530f5a04d411b89f514c21ea456d8025006a28bc02f852d26a600ec059851a80bf27d454d8ad50c2e1c0c5178025026a2ae400e80230cca198c0e684170219014e01a8135003a16247c1821b15120cdc54d8053008627d2029cf7b0069010e01281351572007401185b1166e29842fe8a2e807300740128035026a07643b387690a5a151416c833715364be44fa402595aa00d43498a130cf62b340ec868d15b61a1c561813515720074011899b008629841718077066e2a6c02f801d00ee2a6c09a8337006a1a4c509804314c21a3456d82790cf62b343438ac3157201fc04c86eb0dda0094445884f1946014a012c0350cf62b343468adb026a2ae43438ac30d26284c0218a61003a01dc19b8a9b00fe026437686eb014e022414880c5004a0b8c0ec843f188a0dec0938b5f0fca3aa401c807b0146341454486071099014e0298e80813309e404c40a7803a01dc54d8135066e00d43498a130d1a2b6c0218a6104f219ec566868715862ae437380999a56242c4868907101221543f089251d02311438d87e50702130c0934077804a00d43498a130d1a2b6c0218a6104f219ec5668687158604d455c801d00ee01fc04482910bfe2d3c10d8a890dce34ac9888465120a18940cc8bcf03d9022653082e303b213cc90d90ea80ff284c53082e315b609e456681d91586266c517900d2646119463283210c5a1bac426884b10f6311c6268b7d160634f491582a90ca20b4c35e8353079a019c0e44077806a1a4c509804314c20b8c3468adb04f219ec56681d90d0e04d455c823700e21b9c5a7807594c213cc875837d056501c64fa8a1314c209e45668ac31a561b8c232890d149240343f0872900dd009601a86931426010c530868d15b619ec5668687158604d455c876100e201d498d89f5004a17444d1407594262b6c5308279159a403423286e71c1d01c63b080350d26284c0218a610d1a19ec566868715862b6c00e8023026a018c18689a5145d018e54d83371426298417181d91572266c02fc9f5046e03cc6b788d10ae2124446988d70986307443b82730445010e01a8693142619ec56681d9026a2ae400e80230f5a209c19b8a9b008637146558313034e27d2021c0350d26284c33d8acd03b2151408489f4806b04d40218a9b003a0cdc01a87a900be018c04c8071159a50f4a3c876911ae35c418a88770dce351ca4340718222018e02f80350f52018c0388393182101c602180350f522b343b4831304c9018e02f81350086007419b803500c62b34a1e88d316ae010c50994791991018e09a870104a1017e09a8a7500862a6c00e8337006a1a3c33a8a131ab22b32021c03524a600d43d48e0e806b010c03a8ac3006a2b6c53a8135157227d4165801d0046018c530823700e2017c03b88290bc60c6447688710ba239c45ba837b015e0b94168407780be007409a8a750596010c4fa803500ea018c11b807114c2008c2d285531ce226641bd88ed05ca2314438837f05a23d5418c405f803a04d453a82cb1572010c01a8adb00ea2b0c031823700e2298401180770b4a154c4cc805f11da0c644838c55262d01de00e80231052178c18c88ed120e193420b85d1262d01c655c833704222a6a031c01d022a04d43d6882707220cdc54d8d451ae500d6566806314ea010c03a803515aa01dc2b48acd00c6010c03a8ac315b604d400e861701961c0c22d89d922860cda01ac9f5026a2ae400e80230f5a2b54381803511a601c203bcacd00ee2b52038c79d0ba201c203bc063008601d44fa8a75026a2ae400e8023006a234c4778999104e01c66b78a9a806b032c509803515b62b0c09a82cb183a32cc2258417132a073403880890b3a2982038ca13145e403417a81f480c729d40218075026a27d4165801d04362a241bf844f118e32cc7b580c68087010c53087ad00c62b3403f8ad480c70074011804314c247bc5448a75026a2ae43d68adb0ffa15ac54d404395b629d409a8ab9003a266c0388acd014e086c544807700862b0c1bf8983087a2f3c35e88eb023d010e03b86e715aa01c45668a75026a2ae456d801d0046029c544856b153614c410d82cb00c618441498a1300861ac4357827905c60764a10864503323a3c0f9897d01f501de0388acd14ea04d455c8adb003a029c544821b059601dc02fca751586) (ReplayFast.packedGroup 6 0x24c431386291a2e19446068b0303420b3c0a58823009244fc03889190006138422083f280930d641cc809f091e1c72001c6bb00462aa40638d951b9e281404e8b410c5206848e680b91442001c001819916ae09043b98aad12fe01244988b030eee28ec14882e705a602bc0e480710b02480c54f8bf90d35031e0118c9d155102760118aa90172288404e85691232160c2bf8b4114f62a7c49c8d1b018b53ec4f340b98d760bcc0d18cde813b008c554809d181e44fa04ec6bb013a1c744928c3b0091027635d802315520e7c1cc8757126624c46238b030189018e0118aa90d762ba44998c4700b218a449c8d9516ae09047158c0d12fe018c6e7871d04ee027448c8985035a049c41d409d8d762ba44998c470c5224e47158b571b2a303404e806f01720d2204ec6bb227e26141ac81ee80c7008c55486bb15d224cc6238059127236545ab82410c4e38ac606897f091e018c89f90b306b208e2031c6bb00462aa45748933188e0164313848f0c5224e4715893d0fc22d5c6ca82e70f0601bc41c88450172288404e80710e2613841d380630bba161a05ccae91272365435d8b57048224c45818933188e0b9c8fa810b025a06a202cc02315522ba449c8d9512663034623897f05ce1aec02c91a70e32412413886290c4e02e42478a21021626140df812d0302062a05cc70d00462aa435d8aa315d224e46ca80590e3202e413891a7018e24c45818933188e0b9c1cb86291dc24b0c38180cc8173008c5548ae912622c0c4998c4705ce0e5c8e680c522020dec5568aa50e06032a02ccaa300462aa45748933188e1ddc51d86bb154a185c02c817f0c52068c5108291140501660118aa915d224e46ca86bb017212d438e827712fe1bbc5568aa500b21b9c0638aa312622c0c4998c0d188e0b9c1cb870d0c52189c0668a2106aa042c4c281bf025a24640c580430baa0dec3e28eb2819b0a740d6883b106e0784167837b01971e9c75980c98b921f12063c02315522ba449c8d950d7633bc6e784b50173008c5548773017103168e682ce81732ba44988b031272365417386bb066a0812036c9e700462aa452982ed00da281489186e71aa62d3c34d40b392fe29ec10d83f10eee139c09581b0807f00fc13d40a98d7601ec15182a10eae24cc6238c0d0c4e1e1c1ef81848143028438d864d096205ba053c68b10d9028638d8719048a124c04f409b80461d64554409980460b9c55440938b060bcc5f08759092e4ff4499400d80462aa40068a2105461e0c67b400d94a6090c0118aa90eae24cc0068a69179e25fc14e802d13ce0e9406487770361022e4988ca1127236547d691951c2e423a044c02315520b9c27081c1058a01ec67b84e900e20f7c5e98aa2809b1ddc55540478522184432481e719d2280a01ac297048d00ce338860f081221449558539006a02240198047009a4b0c3818215115e0802026c6710c1e31bc01986cf08120ccc350804c80674f6c10a8671081200d401988510862024c0ff8792809b00d4338840910a210c404981ff0cd100ce338860f18de00d436f8099255614e42048bd31aee022429d9369269e1fc44288751009a105c21880df064a026c078948f006648cc2b4813d011616ec0e681fb03fa029c1bd815901421e2c96140a1924e028416740a782b60efc2d28927014e51cc050877721d5029e1698875101223c42868730814321dc49e8eb900ed013601a8671081221443078c6f009a1e4c39189ac813304fc74f9232806b19c401a80ff22bd024e9b486710c1e31bc93c8092806b19c4307840910a200d47a2408b8dfa269a044c61509b501fe0ab843680ef2b7c68689f480eb01d42bb857512ee027a03ac97f14f6160c04f40718efe008c554875712661ddc51d89391b2a09245ab8c4714f616142c1897f1c423b84037809f234e09dc375871d024e22ec2668db11b3e2a82037c649029605bc38b84b101e900ae9618ee10f5e1bfc015406780462aa453d808b179e139c17c8c4d0f060a9a031c3590251014e17e8757127a1f8413c8783074101160b483a680870b9c4998c4d054e24f43f0893116061b244508e470162019c7fb403f80b6217201dcaed06c10096055833c8037006c012403981f222fa00dc01b2586006c571877b000a292201ac18922bd00963cb801b803a04d455c8035003600ec19b8a9b007e0094768825f13ea34045304025803a04d401a8053003600ec01f8acd004a284c01c87ad01e64f2c56a80a1019d00fe2b48ffd043500ee00d8025006a04d400e80451a5e14b43d6803b08124aac7dc80e509fa04640ca80d9062d00ee00d8035008a1eb453087a915b614b40298135007e314c36e89f5046e00ec517403f803600d40298025003a00fc9e58ad50526033a01fc01b006a01143d68a610f522b6c509827900a62b340ec8135004a34bc16c8237062e01d400d82911281006e01a8135003a006c3d4928d261e380401f89f4803700d409a801d00e227d400d852d0a7200fe19b80431535006e0388adb00361b9c012801d004604d43b3876d0f5a0b6401f8bcd145e018c5a7811480c708dc53089f51572266c19b8a9b01e635bc2b888d111ae1c4c3f081ce807f014c01287670f5a29843b6807113ea2b345618adb15aa00d409a8ab9003a008c509803f00c60c5c0ec8d270112105c0378651068a)) (q (ReplayFast.packedGroup 6 0x1c555402b838e028200bc75512722d5c8e78072800f3adc9618007154e47744d340078046000c0078aa9001a28841cb8a9f0eae24cc49c893b179e3654478802b14f6086c0928007099201042f286eb0dda1a940c1400780462aa40018a9f001a28840158a7b002e003c3ab8933179e086c092893916ae3074498832112fe001c05e8a0510ae00cc27384e5054625d4114880322fa0232019c97f00462aa40018a9f002e003c3ab8933024a027c5e78b3112722d5c6268649247a0a940a58217079a03d200bc35b0d860642003c02315520034510800f00061d5c4998a9f005629ec55285b915421844961839104362f3c27284e70d4a07ac092893916ae32cc6ca8c4d0c920e5c4bf80b10fd220fc01b8007011a06bc1e583cd054a523c07a8345067a0cec3738e7301b6005c00586ae800f02c444d809f000e076c1fa81c7259a06dc800402b801a28840118aa9001e000c3ab8933181a24ec478802b03d600cc01d86ed0dd624e45ab8d95072e2a7c01e835b0f020114264803f0e3901164bf809f00dd00f60068a2100462aa400780030eae24cc606893b11e200ac0f58033007613844988ca1127236546268c47072e2a7c4bf8b8d054a01ec02287870ad215fc01e84cb0bae29a49198aa123ea189c05480b10a42226c0e98a8c808b1bac4bf86c10d86012a01dc0230006003c5548a9f037216041ae870f008d00ce01581eb154a008c554800d1442003c0018757127623c44988b03127236544998c4d181a0e5c54f80330082011401d81b90b020d7438a80479c922e32022c35b1a110106264900e8077003c4bf805c8067000c54f871920021ae435d8a691542184444a402b864228140118aa9001e1d5c4988b03072e07641678051224500360208aa7022a00ac5518aab00462aa4007875912622c0c4998c47154a0e5c1b18d9f15421dcc615800d155a066453d805500d9003600780231552000c54f86bb185600340c8402b954a2ccc14881148007000c059802b13ce14ac92b402b806628840118aa90182294c0159053155500ce0608a53013a2aac0668aa50c222aac3bb8d8f1475000e555803300462aa401580c114a6027427085d512fe003c3ac8933127a2f3c3f090f9251e000c510809300ce4d2403881688007008c554802b013a003c0608a530eb21ddc51d893d0fc224e460e8933179e00cc1488003140a09e40298f4109ce0d14552807b058e06640f981d916662a8a001c023155200ac04e800f0182294c54687590eee28ec1488931160624cc5e78003154200cc0448309167e279a019c09d0182294c55580cd0182294c1c0803b15560274019870d004603043df878900562aa45298a8d01321d6449e87e11262328427085d512fe1dfc2c1808b02de049c0eb882d19ea16140e2807506ae011201dc033013a1c3401180c10f7e2aac0158aa914a602643ac893916ae36544998c0d06f602cc4bf8be1154a3a0c551803b0d721e1c0378357009100ee555809d00661c3401180c10f7e2aa4529802b01321d644998c0d17c20f7c552861100762884059837b1d062a8c49c8c1d0c8a06640e08b83140900ee4c291af23c100ce1bd80b300661e84556403381820ac2015caab00c600ac51080c114a6008c555804d14762aa453d80990eae24cc6268aa50066000c8bb8aa100f600ea019ca7b0a6e279c28f8a8d0056288404c8023155200cc5348757154a24c46508b0302f22ab40598b0b1af60dec7418aa2805700ac5508aab00c603040238a52805729ec04c802315522aac08a89a700560a44553875712723074051800b0b2e0dac05280b5058d028e3088a7b0172165481785970262100c05140b98c220a4453d80a7016a1914163840b0806029405140b5806629a453d80c114a606640e08a0519320312053d1530816191415f84fe8133030404c8a52808f000c555403394f600cc5518047013b02745534047818214cc05c8aad0176203c0118aa90182294c17387570dce2a940638a8d0dda1bac49e87e10a6602cc2ea87a706f6032c05a8127105a2aac001826f154205a4053804726922882066c0031541032e4988b0300462aa40608de314a5031e059818f17f102ee0118aa90182294c173875712722d5c6958a050182294c2998aab134e000c0538aa08173008c5548a5305ce1d5c4988b03178a0ac43748d3b17820b440e58505151900ce0608a5314f600cc5508aab0006018e0158aa68007008c554800300c602e451040b3a57a172455640a3a09e122204ec02b1555026e007809a80e30354419400f80462aa406580710166003c53d809914a6008c55482ed13ce028c997836d041d003e08a807100462aa4066800f1542398c04e400f80462aa40638071016603340118aa905ce02ec5298a6902f60d8ca448755001e2a9a066c02301962aa2059c023155202cc065c2eb140902ce0118071155202cc55082e714a6398c75c40bb80462aa417382ed14a602ec4f340b380462aa41738a9f0046032c53d8aa90eaa24cc5e7821b00e20a7452980cd032233848f482430165033603882d90d762a9c1438eb925860d8c1c887b10781032e011807115520b9c1768a5313ce466408a40c785da279a04ec2e714a501c60118aa905c2288202cc0b7033d000e0118aa905ce25fc35d80c700b2018c3ab8b411b2a2d5c00381dd1266) (ReplayFast.packedGroup 6 0x4fec84a4029803a00443b98a3127c600d40148007068a523c0078037212a01ec1bd93d90eae02bc0274035803a0082014c01d00221dcc003802900425392014c01d00221dcc00393e306c60b9c531401180122b7c0088a6105ce002400e801115be00149f1948f0052454c1b58485258e021c7b28a890ad2159c67b815707450046002801d27c64bf42428b6f002100a65308a2f000a00740768029006a00e60438143003a4f8c5a58dca806b002456f801d27c6523c9ec80af17e222aa014c009145e2b7c1a2936e800b002400e93e3291e00a424286a70d560d0c1a0837b071e05540ac834522a6001449385610ad2050c0078413006a4f6403d80370ee628bc7c88a88806f0074a1a8006806b00749f193c1006a00240e6892715be2b8c5308bf1220100d600489270ee6001c5318a3115d224c45f58b03162d00a62b38009003a4f8ca4780290af23d942b493ab25de056419e943302ae4f6403d80370ee600845458e2914c633dc04a82ff13ed00a69e890948027121c00985648033187400c4027aa0e1d5a009c01d27c604740098a9b090e187400a8569003a4f8c571801117d2298400281590b862a2455c8039067a3a7c3e486af08220f72009c0130b9a2fa2009c01d023a4f8a008c01d27c600440098565071e1214243948f2ae1004e00e93e300260e3c004801d27c6523c0578adf15fa55c4517849f0ace16942e68a9b05c24142009c15717d1004600e93e300520044009802680234bbc1c785910021004e2b48012804f00749f18027005215a4544801d27c62fa401a85cd00722a6a01acbe90b9a00d201cc00915be0a44a478a2f17d20b842d28d9b17c2105c1d64035801200a454d801d27c62b7c9ec861d090e2fa42d2838f067a2bf43e483dd082e00d46cd4013803a4f8c0a0803700260e3c57e403780122a2456f807b09ce2f3c4998cf7006a025403b40358012541c56f4029801200749f18adf0aca1214243948f27b211ac03d834525fa454c5308b5d145d009ea4793d880370ffc00d80568047523c354949080371d3ca4783d320bd002600480030eea006a004c01d00121dcc00d400f82860de2006c61f0069001e0048ae080072aac0138aa31d720034510829125863b8400780231552000c54f800714a625fc01480370dce1bfc55387c5072a1d5c3d08933127224c449d893d0b4a17443c88c0d1b2a2d5c65088f10fc22a341a28787234e355401d40378052009c5518eb9001a288414892c31dc2003c0118aa900062a7c0038a53169e0e54546808f0f3e1d642d287910f8a24c449d91530e1a2c0c65088f1091a265c28385df084e133c395803880533ae40068a2105223b84001856904361dfc04d89331d9e367c62385990c822a82013cee10c2e00345108d8f1d7100369618ee11d72003c0118aa900062a7c0038a5312fe0d543ac89331262313465082a7001a15ec2c0857f004e010c1bd808f0b4a00f40588811169e2a347e18cf50121009e013800d0efe008c554800f00062a7c3ac89391b2a4b0c77086e70dfe4a4c553402780462aa4007800714a61d6449e87e106aa00a401b8027074e4d241308126804f25fc0018a9f001a15fc2c08029007a02c440880370af6001c5298355001e008c554875912663134153893d0fc224c45818165024e024401380ac807b000c006821b0ad2001c5298355001e008c5548a9f0eb224cc62682a700f624f43f0893119422fac75c895919262a840b2923313ce404427f8a8d080608540c9403780062a7c006857f0b0215ec10d8569000e294c1aa800f00462aa43ac8933189a0a9c03d893d0fc224c46508beb12fe20340348c9302ca279c04890111f862a32014c003153e00342bf858100462aa4007800714a61d6449e87e112622c0c1aa8beb12fe17641d38c9311f208e2006c029000e294c0118aa900062a7c0078759126630344c2803714d200f41aa8c4d054e24ec478893119422f3c9618eb90ee62d3c546803f0b4a3d1c80b85df0a0e265c1a8800c807f4b0c75c8b4f151a0e544988b0312722d5c7708773001e001c529800300463a0c3d18aa30f8a1cac386805b08a62e3a01ec0231552003c0018a9f0eb224ec47892c31d7213042ef8b4f0b5a2a32014c00714a60d5400780231552000c54f8beb0eb224cc6068985048a24f43f0893b11e224e45ab8c4d25863b8437387030dfe2a8c55386bb1aaa03d43278029177a049c41d81d9035d00de9618eb9072a001c011800325863b8401b8a8d0ba2023a01bcee1000e294c0118aa900062a7c0078759126630344c2843f06aa2fac1228c4d054e24ec4788931194200dc961403b8bbe141c258822c806f023c3cf85a50f8a177c283870d09264e02006c0231552000c54f800714a60bcc3ac8933189a1ae461d8aa506aa2ab44bf8aa30e06041c23d922d008609141bd8381017a027c047879f02de24742d285d10f8a1304546870d08361bdc25e4007954a2aac0038aa3001a1ddc51d92c300670e44741400d954a001c551800d257a2aac0118aa9001e2ab42e887590eee28ec4988ca1151a05640a985a51b961c0c6cc9362801b00345108aab0046000c04d89330eee28ec49d88f1126232845818c0d188e2a842d2800f000e2a8c5548a9f12fe4af455685d10bde2a3455389590d7606e466f8627034610747e081e2800f))) (q (q (ReplayFast.packedGroup 6 0x29d4a5e823a805305c44fa402180120004001877515364b0c0038703159a2b7c373899b0b4a1d6c6b88cad1262109c0188cf0803f0004001877525860454004802115bd006e00486230002000c3ba92c3000e1c0c5668115072a2b7c19e814f021e051c3008057003628bc00c82d905ce0bb453089f507864f1c01687b328f2044a00cc00100061dd496180070e060064566401b8012000400187752586001c3818acd15be0b8400cc01928f20fe41ee40198012000400187752586001c3818adf0dce0062009c0090016000400187752586001c3818adf0dce04541488267145e0b8400b801300332eb424a401780120004001877515be04541488a2f05c20f7c96180070e062b3437f89c50dce266c28185d10c02144c05f89f500ee531c49c8a891b2a2d5c29080e7003629d409081f08027002431180012586001c38180030efa1dd41ef887b002a07a44428a2f0dfe27145668adf13362a6ca3c83fb0632005c58c912b1cca046a005c0090002000c3ba92c3000e1c0c5668adf022a0e54373899b0d562e94005833b067e43741488101029e14745178a9b05c200646568939127a07740ef8b57092a08fca3c805907ca200403e8a8900f62c8c4fa400b8012120c00380150c460004001877525861c0c5668adf0dfe1b9c08a834525fa454c5308ba3145e4ba41798cc3195a24cc49c81cd189a2d5c1528495201a002410e821f0e062b3408d831b28f20384300400780120004001877515be1d540048933189a007c00092c3022a002c019861d0d621724357814d072a08bc241805707ae000c3ba80131586001c56f90fd006a2b34331899500521e441a2836722a629843e28a2f05e619e480682a480530cb40f2820b0cf2081c1df8028806b002400f800b00024b0c08a80330c3a1ac42e885c90b4a000c3ba8adf153624c46508509164221f4581893916ae24cc11383cb00262b0c4cd8b9f016e00c43278751052228bc1708269033e068c4034033801200cc00f85a50002000c3ba800715be4b0c2e485d10eaa24c4650800900061dd454d8adf022a523c2848cf5015e27d49ec807b012e025410d8a2f05c2061a019c153003d008617382e114c22fec517401f800200843d392c28033002400187750eb22b7a009c0010016184408a86b12882000496187a70032000408a800b0c221ac435792c3174a0e5400982910c8a18f401486851d1d004e00480012586045400586110d6217442e486af072a2e940ab8b210b4a000c3ba801914c2036c56f833d068a004c517836b22a638b4322849f03820afc15d80a70436341c87e802913ea1a0c2a340138012000c3ba8adf14c20bcc009401980024b0c00f85d10031007e00092c3022a0e443d3401980120004001877515362b7c08a92c30016184435886af01b62fec51782e1072217245908ba50eb224c46508d6f13ea006419686450c7a3a3c1068620803318443c8834500272d4c5f5400b80024b0c0018775002600bc08a8019006644ac590800b000e002456f85d126c62a6c20b887d1012043c49d8bfb004d006600080130d9e4b0c08a83950051004e004800100061dd456f8019138a2b0c35c8115006e00d400982d905c20bb451789f5052246640b9836310860c62009c0090002000c3ba8adf0eae00244998c470c4e0004001877515be18a449d88f1126232845818bcf12722a6c4cd81152586004c566912b00662c8419b815310fa057c7e0841d01162fec05b8a2f01d2068c0d582991fde078a009c00916ae36541cb80030eea2a6c56f899b0efa4af4715824101ae22041c682cf05a22cfca3f801f015e004c4fa8a1311e629d201ac001006900de0008115169e4b0a01ac01900424b0c014c0090f3e03243d34021800204541ca92c2803f1d6c4998931188e2c0c31383e303a1006600486d30da200040018775000e2b7c08a92c3003201842f7861716422984173801f1426111c7cb8f61082e2eac0e6800100061dd49618b0319420b3c43e837b15361744741401f801200040018775022a4b0c2f78a610da22b0c35c8adf03d646e44c7834d12660a448a98d41188e0c64313844f0cee017a00cc00100061dd45618acd0032002400080030eea2b7c386811525864af48ed8a6105ce2ba41c089311942007c70a8cad09721be407c891e803f000408a92c306f6018459080030eea0b345a4801d82be2a6a00cc0090002000c3ba8adf159a1ae408a92c323b629841738ae9065624cc49c8931188e2d5c5818ca10c4e0b441ca8001022a4b0c0308b490027000c3ba8a9b066e3f04008c99b15362e7c01840078002045400a82310c3e05b2000c01d27c604740004005801216da000c01d27c600140008be9090e0062000c01d000a004c3b98007090e15940008ac527c6004414894110eb624cc518899f0ad24eac9778b21151600842dc81a514c500460048011003a00140098773090e15945f485a50c3a4f8c19e90950f923a7c9d585cd07ba1abc00f8a9d082e1b9c37e8d71159d0046002815917d1001600e93e3291e001419e834109f208bc235815902aa159c7d393d8800b0024002801d27c600443b9803500520da48a9836b090a021c7b28e9f2756129422e87c1003e185c3044029800a00443b98035007200749f180110ee600d43b280290ca6523c01b8057027e055c9ec4037a91e) (ReplayFast.packedGroup 6 0x51e40428895151100460048001022a000c3ba83452586001c00680150e0607a41ca800b000a2b0c5668adf0dfe1b9c0088a2f0026005c00c92fd1746448c4d08a1303321a2c08d4019801a000408a800725860e5400580030eea1c0c56686e709061d941ee912b082e10bc54d83371ae1005e004800100061dd40088a2f00260454006800725860e540058703159a2b7c373801725fa120c6dc83dc802f002400080030eea28bc1a292c3000e003400a870303d22b3456f86ff0dce29845d1912313422f045098199082e51e4a6a80bf0c01004e004800d0002000c3ba92c3000e1c0c08a839500160014561802f159a2b7c37f86e707be2e941fe840308021f2482f831925fa015c26e94c714c204ec4fa8d8b1782086ca3c85c90a561812008c009001a00040018775022a001c9618395001600145618703159a2b7c373836322a6298420084831ffe2f02006c00100061dd49618007022a0e5400580051586523c0068dcb067a007c00885d10f42056c6cf93d9076e18ba008c0090002000c3ba8a9b022a4b0c0038395001a372c032948f067a1c0c5668adf0dce266c0198bad001f193c3268d1703be067a006c001022a02ac00480012586001c08a80030eea1c0c1ca800b000a2b0c0179157174a39cc1a28adf0c8a06640dd86b28017187c30e80ab0045001600080030eea4b0c0038115072a002c351800d06760d0c1a28033000a00d405540058002045400187752586001c1ca800b0d46003419d938300661bfc3118da304b6015c35080050c020062006c0070d421ae40028001022a009c133893307be380a005c009000a188c00080030eea4b0c0038703159a2b7c37f89c5022a0e54373899b00161a5434b800d1ce600440078a6100360a440138a2f124e24cc49c893d195a2f045ab81dd03be008404780170d560cfc080814f021e051c3008a9b00b2004c1f2806b151201ec299831f00f1005e004800100061dd408a800d0036003c1488927145e4b0c00386ff072a39cc00887030c460014005869515be099c1ef801707f600c41ce83188037000408a92c3000e0e547398011000a0072007c001022a4b0c0038395001a39cc008800500061dd40078a2f0522006c1314011a91e0092007c00f001a00049618007000a04541ca83cb0c02004400ec33b003708bc355801a8023002400080030eea4b0c0038703159a2b7c3738115004e44ac49c893116420b845ab8ca1003a0044656400f801a00049618007000a04541ca80030eea02bc0a7801f067e0cf4355802707ba44ac49880171642328400e400d8012000496180070dfe1c0c311800500161a5c0f580030eea2b3456f89c5022a1b9c4cd877d257a0d1401b8029001a02bc00f83cb0eae32b449881dd03be2c0c168800f072e4bf41b1838d091a28bc43f802b02f9003e004800100061dd496180070e062b7c37f8037022a0e54002815727061aac117814f068a188c34a802d22a628bc007862f171a023c01d8009003e000496180070dfe1c0c311869500061dd406180310a82021403f8a8908c21402016c009003e00049618157000a04541ca802d011d00ae3ab8cad171a268449c81df010206ac6ca8b57005500360048005001600dc1a2800100061dd496180070e062b3456f8115072a1b9c01c92fd06c628bc4d08757195a066449c81cd001a2d5c24a80210f420edc193833121aa02aa01cc009006e000496180070dfe1c0c3118695087e00140018775159a2b7c4e28115072a1b9c4cd8a610eae32b45e08933127236545ab8021011e00e42ea829d22a6123401e8515153500f662381df03ba004c02c8427084a03e4093889d117e20ec266871729a20884119810507e6020c03540218002000c3ba92c3000e1c0c56685d115361094010403980120d1400080030eea4b0c0038703159a2b7c37f8037145e2e3408a83950eae24e45ab8933189a1b9c65681df0c461a5c34a80051336023c01c823f0a3a2a6a01cc07b20ca02144fa8a8902e20c7a014c009000a002c01b834500024b0c00386ff0e06188c34a80030eea2b344e28115072a1b9c4cd8291291e0cb41978027145e0f2c35a893312722e942418c4d16ae4bf415380390c022a6c010801302b6023c83280288073002400280012586001c37f89c500061dd43818acd022a0e543738157011e00e401dc527064500e603d899b1536030c0098541010a13f454440378002045400187750067002401b8ade804f002400080030eea2b7c08a8291004d001600092c3000e000c3ba87030dce105c24a8b5712720012005c001258604541ca800b291e00cc739802480670024000811500061dd456f8033006f0b9c1708a6106c628ba019c3450016000408a948f006602ac198803580120004961800700061dd43818acd0dce2b7c3ad9123195a24cc50981cd189a065c0cc81b3054a28ba019c01f0002045496183951b96019430080318012000400187752586001c3818acd15be1bfc4e286e7133600c200fc00900020454a4780030eea4b0c0038703159a2b7c37f89c50dce266c9c1814f0462007c032928900632a6c3ad893916ae004e8e7823e8017002c35a80130ea100b6004800100061dd4961800722561c0c5668adf0dce1d5c4998c47195a07748918765053a0f74004848d0002000c3ba8adf13360f7c1ff83f90632)) (q (ReplayFast.packedGroup 3 0x4400080030eea003496180070e0604541ca800b000a2b0c0178adf145e0b8400783df174a100c200905f0632015ca63810f13ea1d6c0b58933179e1394274856900f60512007c00900220004001877515be28bc170800d2586001c3818115072a002c0028ac3005e2b3400986450002000c3ba8a2f001a005496180070e062b3408a83950dce003c509827d1e1a009a007c199001d004e1ca800b0dce1d5c49c8b570c9a105c1ee86010d56053c19f400f80120004001877515be0b843ad80090002000c3ba8a9b15be0b8496180070e0604541ca800b000a2b0c0178acd0dce266c4998939189a2d5c154864d001e) (ReplayFast.packedGroup 1 0x26ac004800d0002000c3ba92c3000e1c0c08a839500160014561802f159a1b9c56f8011001e0a44617833b021e08bc02b84010c8a07044e7400f8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h64 h79 h91 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z981,Z4037,Z981,Z981⟩,Z1725,Z2480⟩,⟨⟨Z427,Z3610,Z427,Z427⟩,⟨Z1200,Z4117,Z1200,Z1200⟩,Z1883,Z2684⟩,⟨⟨Z580,Z3783,Z580,Z580⟩,Z1395,(R Z2169 u122 122),Z2837⟩,⟨⟨(R u1 Z795 1),Z3922,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1539 27),Z2345,(R u61 Z3167 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3436,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z4054,Z1001,Z1001⟩,Z1757,Z2537⟩,⟨⟨Z460,Z3644,Z460,Z460⟩,⟨Z1283,Z4133,Z1283,Z1283⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨Z633,Z3826,Z633,Z633⟩,Z1428,Z2251,Z2887⟩,⟨⟨Z852,Z3938,Z852,Z852⟩,(R Z1609 u64 64),(R Z2380 u126 126),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3495,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u6 Z1073 6),Z4084,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2590⟩,⟨⟨(R u79 Z513 79),Z3707,(R u79 Z513 79),(R u79 Z513 79)⟩,⟨(R Z1317 u122 122),Z4149,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2016,Z2767⟩,⟨⟨(R u70 Z677 70),Z3868,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),Z2267,Z2905⟩,⟨⟨Z886,Z3989,Z886,Z886⟩,Z1635,Z2411,(R Z3313 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),(R Z4100 u126 126),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2639⟩,⟨⟨Z561,Z3750,Z561,Z561⟩,⟨(R u27 Z1379 27),Z4166,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2117,(R Z2803 u126 126)⟩,⟨⟨Z752,Z3904,Z752,Z752⟩,Z1505,(R (R Z2325 u105 105) u125 125),Z3096⟩,⟨⟨Z921,Z4020,Z921,Z921⟩,Z1695,(R (R Z2458 u44 44) u64 64),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3403,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z985,Z4041,Z985,Z985⟩,Z1733,Z2485⟩,⟨⟨Z434,Z3615,Z434,Z434⟩,⟨(R (R Z1210 u72 72) u87 87),(R Z4121 u126 126),(R (R Z1210 u72 72) u87 87),(R (R Z1210 u72 72) u87 87)⟩,(R (R Z1900 u69 69) u103 103),Z2688⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z3789,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1415,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z2857 u87 87) u103 103)⟩,⟨⟨(R u65 Z826 65),Z3926,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1547 27),Z2353,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4058 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1768,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z469,Z3652,Z469,Z469⟩,⟨(R (R Z1293 u25 25) u58 58),Z4137,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1949 70),Z2739⟩,⟨⟨(R u6 Z648 6),Z3830,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1456,Z2255,Z2892⟩,⟨⟨Z860,Z3953,Z860,Z860⟩,Z1614,Z2384,Z3295⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3501,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),(R Z4088 u126 126),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1823 u44 44) u52 52),Z2594⟩,⟨⟨Z532,Z3713,Z532,Z532⟩,⟨(R Z1321 u122 122),Z4154,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2025,(R Z2776 u53 53)⟩,⟨⟨(R u79 (R u71 Z717 71) 79),Z3877,(R u79 (R u71 Z717 71) 79),(R u79 (R u71 Z717 71) 79)⟩,Z1483,Z2271,Z2909⟩,⟨⟨Z895,Z3997,Z895,Z895⟩,Z1639,(R u79 Z2418 79),Z3318⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3569,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z4104,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1841,(R Z2645 u123 123)⟩,⟨⟨Z567,Z3758,Z567,Z567⟩,(R u27 Z1383 27),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2811⟩,⟨⟨(R Z761 u15 15),Z3908,(R Z761 u15 15),(R Z761 u15 15)⟩,Z1512,Z2329,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R (R Z950 u67 67) u87 87) u91 91),Z4024,(R (R (R Z950 u67 67) u87 87) u91 91),(R (R (R Z950 u67 67) u87 87) u91 91)⟩,Z1701,Z2465,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4045,Z992,Z992⟩,Z1743,(R u121 Z2519 121)⟩,⟨⟨Z443,Z3619,Z443,Z443⟩,⟨(R u121 Z1249 121),Z4125,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1920 6),Z2692⟩,⟨⟨(R u79 Z610 79),Z3811,(R u79 Z610 79),(R u79 Z610 79)⟩,Z1419,Z2214,Z2863⟩,⟨⟨(R u65 Z834 65),(R Z3930 u53 53),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1564,Z2360,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3471,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,Z1775,Z2570⟩,⟨⟨(R u27 Z477 27),Z3658,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1297,Z4141,Z1297,Z1297⟩,(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3858,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,Z2259,Z2897⟩,⟨⟨Z872,Z3961,Z872,Z872⟩,Z1622,Z2390,Z3299⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4092,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3719,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z4158 u53 53),(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,Z2035,Z2782⟩,⟨⟨(R u79 (R u71 Z726 71) 79),Z3881,(R u79 (R u71 Z726 71) 79),(R u79 (R u71 Z726 71) 79)⟩,Z1492,Z2276,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u27 Z900 27),(R Z4005 u53 53),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1670 65),(R u79 Z2427 79),Z3322⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3575,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1172,(R Z4108 u53 53),Z1172,Z1172⟩,Z1847,Z2676⟩,⟨⟨Z571,Z3762,Z571,Z571⟩,Z1387,Z2156,Z2815⟩,⟨⟨(R u79 Z772 79),Z3914,(R u79 Z772 79),(R u79 Z772 79)⟩,(R Z1529 u126 126),Z2333,(R Z3104 u122 122)⟩,⟨⟨Z972,Z4028,Z972,Z972⟩,Z1710,Z2469,Z3373⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z997,Z4050,Z997,Z997⟩,Z1748,(R u121 Z2528 121)⟩,⟨⟨Z453,Z3633,Z453,Z453⟩,⟨(R u121 Z1261 121),Z4129,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1925 6),Z2696⟩,⟨⟨(R u79 Z618 79),Z3820,(R u79 Z618 79),(R u79 Z618 79)⟩,(R Z1423 u91 91),(R (R Z2220 u105 105) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z845,Z3934,Z845,Z845⟩,Z1589,(R Z2376 u126 126),Z3247⟩⟩,⟨⟨⟨Z163,Z3483,Z163,Z163⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,(R (R Z1795 u67 67) u103 103),Z2583⟩,⟨⟨(R Z496 u15 15),Z3683,(R Z496 u15 15),(R Z496 u15 15)⟩,⟨Z1303,(R Z4145 u126 126),Z1303,Z1303⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨(R u70 Z670 70),Z3862,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,Z2263,Z2901⟩,⟨⟨Z878,Z3977,Z878,Z878⟩,Z1631,(R Z2404 u15 15),Z3309⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4096,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1833,Z2623⟩,⟨⟨Z556,Z3735,Z556,Z556⟩,⟨Z1375,Z4162,Z1375,Z1375⟩,Z2054,Z2791⟩,⟨⟨(R u79 (R u71 Z732 71) 79),Z3897,(R u79 (R u71 Z732 71) 79),(R u79 (R u71 Z732 71) 79)⟩,Z1497,Z2306,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z907 27),Z4015,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1682 65),Z2439,Z3331⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3591,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1181,Z4113,Z1181,Z1181⟩,Z1851,Z2680⟩,⟨⟨Z576,Z3776,Z576,Z576⟩,Z1391,(R Z2165 u105 105),(R Z2830 u53 53)⟩,⟨⟨Z781,Z3918,Z781,Z781⟩,(R Z1533 u126 126),Z2340,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z977 u52 52),Z4032,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1720,Z2474,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z4038,Z982,Z982⟩,Z1727,Z2482⟩,⟨⟨Z428,Z3611,Z428,Z428⟩,⟨Z1202,(R Z4118 u53 53),Z1202,Z1202⟩,Z1884,Z2685⟩,⟨⟨Z586,Z3784,Z586,Z586⟩,Z1412,Z2170,Z2843⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3923,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u27 Z1541 27),Z2346,(R u61 Z3168 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,Z4055,Z1002,Z1002⟩,Z1758,Z2541⟩,⟨⟨Z463,Z3645,Z463,Z463⟩,⟨Z1286,Z4134,Z1286,Z1286⟩,(R u70 Z1944 70),Z2730⟩,⟨⟨(R u6 Z635 6),Z3827,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u61 Z1432 61),Z2252,Z2888⟩,⟨⟨Z854,Z3943,Z854,Z854⟩,(R Z1610 u64 64),(R Z2381 u126 126),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3496,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨(R u6 Z1074 6),(R Z4085 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,(R Z2591 u122 122)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3708,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R Z1318 u122 122),(R Z4151 u126 126),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2019,Z2768⟩,⟨⟨(R u70 Z679 70),Z3874,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),Z2268,Z2906⟩,⟨⟨Z889,Z3991,Z889,Z889⟩,Z1636,(R u79 Z2412 79),(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),Z4101,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1838,(R Z2641 u123 123)⟩,⟨⟨Z562,Z3752,Z562,Z562⟩,⟨(R u27 Z1380 27),(R Z4167 u126 126),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2135,(R Z2804 u126 126)⟩,⟨⟨Z755,Z3905,Z755,Z755⟩,Z1508,(R Z2326 u125 125),Z3097⟩,⟨⟨Z928,Z4021,Z928,Z928⟩,Z1696,(R (R Z2460 u44 44) u64 64),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z4042,Z986,Z986⟩,Z1736,Z2486⟩,⟨⟨Z437,Z3616,Z437,Z437⟩,⟨(R (R Z1212 u72 72) u87 87),Z4122,(R (R Z1212 u72 72) u87 87),(R (R Z1212 u72 72) u87 87)⟩,(R (R Z1901 u69 69) u103 103),Z2689⟩,⟨⟨(R (R Z604 u5 5) u15 15),Z3791,(R (R Z604 u5 5) u15 15),(R (R Z604 u5 5) u15 15)⟩,Z1416,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z2858 u87 87) u103 103)⟩,⟨⟨(R u65 Z828 65),Z3927,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1552 27),Z2356,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z4059,Z1035,Z1035⟩,Z1769,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z472,Z3653,Z472,Z472⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4138 u126 126),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1950 70),Z2742⟩,⟨⟨(R u6 Z650 6),Z3831,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2256,Z2893⟩,⟨⟨Z863,Z3955,Z863,Z863⟩,Z1615,Z2385,Z3296⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3508,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z4089,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1824 u44 44) u52 52),Z2613⟩,⟨⟨Z538,Z3715,Z538,Z538⟩,⟨(R u27 Z1330 27),Z4155,(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z2028,(R Z2777 u53 53)⟩,⟨⟨(R u79 (R u71 Z720 71) 79),Z3878,(R u79 (R u71 Z720 71) 79),(R u79 (R u71 Z720 71) 79)⟩,Z1485,Z2272,Z2910⟩,⟨⟨Z896,Z3999,Z896,Z896⟩,Z1640,Z2420,Z3319⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3570,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,Z1842,(R Z2646 u123 123)⟩,⟨⟨Z568,Z3759,Z568,Z568⟩,(R u27 Z1384 27),(R (R Z2142 u41 41) u58 58),Z2812⟩,⟨⟨(R u79 Z766 79),Z3911,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1513,Z2330,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z951,Z4025,Z951,Z951⟩,Z1704,Z2466,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,(R Z4046 u126 126),Z993,Z993⟩,Z1744,(R u121 Z2522 121)⟩,⟨⟨Z448,Z3620,Z448,Z448⟩,⟨(R u121 Z1251 121),Z4126,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1921 6),Z2693⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,Z1420,(R (R Z2217 u105 105) u123 123),Z2869⟩,⟨⟨(R u65 Z835 65),Z3931,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u79 Z1570 79),Z2362,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3472,Z141,Z141⟩,⟨(R (R Z1051 u69 69) u87 87),Z4077,(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,Z1780,Z2573⟩,⟨⟨Z478,Z3660,Z478,Z478⟩,⟨Z1298,(R Z4142 u53 53),Z1298,Z1298⟩,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3859,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,Z2260,Z2898⟩,⟨⟨Z873,Z3963,Z873,Z873⟩,Z1626,Z2393,Z3300⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3514,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4093,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1829,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3721,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R Z4159 u53 53),(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,Z2048,Z2783⟩,⟨⟨(R u79 (R u71 Z727 71) 79),Z3883,(R u79 (R u71 Z727 71) 79),(R u79 (R u71 Z727 71) 79)⟩,Z1493,(R u61 Z2279 61),Z3052⟩,⟨⟨Z902,Z4007,Z902,Z902⟩,(R u65 Z1673 65),(R Z2429 u103 103),Z3323⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3577,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1174,Z4109,Z1174,Z1174⟩,Z1848,Z2677⟩,⟨⟨Z572,Z3763,Z572,Z572⟩,Z1388,Z2158,Z2823⟩,⟨⟨(R u79 Z775 79),Z3915,(R u79 Z775 79),(R u79 Z775 79)⟩,(R Z1530 u126 126),Z2334,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R Z973 u52 52),Z4029,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1715,Z2470,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z4051,Z998,Z998⟩,Z1751,(R u121 Z2529 121)⟩,⟨⟨Z454,Z3635,Z454,Z454⟩,⟨(R Z1263 u91 91),(R Z4130 u126 126),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1935 70),Z2697⟩,⟨⟨(R u79 Z619 79),Z3823,(R u79 Z619 79),(R u79 Z619 79)⟩,(R Z1424 u91 91),(R Z2221 u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z847,(R Z3935 u126 126),Z847,Z847⟩,Z1590,Z2377,Z3257⟩⟩,⟨⟨⟨Z164,Z3488,Z164,Z164⟩,⟨(R u6 Z1060 6),Z4081,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1797 u67 67) u103 103),Z2586⟩,⟨⟨(R u79 Z501 79),Z3689,(R u79 Z501 79),(R u79 Z501 79)⟩,⟨Z1306,Z4146,Z1306,Z1306⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨(R u70 Z673 70),Z3863,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),Z2264,Z2902⟩,⟨⟨Z880,Z3979,Z880,Z880⟩,Z1632,(R Z2406 u15 15),Z3310⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),Z3546,(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R u7 (R Z298 u5 5) 7) u15 15)⟩,⟨(R u70 Z1103 70),(R Z4097 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1834,Z2626⟩,⟨⟨Z557,Z3743,Z557,Z557⟩,⟨(R u27 Z1376 27),(R Z4163 u126 126),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R (R Z2059 u72 72) u103 103),Z2792⟩,⟨⟨(R u79 Z735 79),Z3899,(R u79 Z735 79),(R u79 Z735 79)⟩,Z1499,Z2311,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z911,Z4016,Z911,Z911⟩,(R u65 Z1685 65),Z2444,Z3333⟩⟩,⟨⟨⟨Z421,Z3598,Z421,Z421⟩,⟨Z1184,Z4114,Z1184,Z1184⟩,Z1852,Z2681⟩,⟨⟨Z577,Z3778,Z577,Z577⟩,Z1392,(R (R Z2166 u105 105) u122 122),(R Z2832 u53 53)⟩,⟨⟨Z784,Z3919,Z784,Z784⟩,Z1534,Z2341,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z978,Z4034,Z978,Z978⟩,Z1721,Z2475,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z4039,Z983,Z983⟩,Z1730,Z2483⟩,⟨⟨Z431,Z3613,Z431,Z431⟩,⟨Z1204,Z4119,Z1204,Z1204⟩,Z1886,Z2686⟩,⟨⟨Z587,Z3786,Z587,Z587⟩,Z1413,Z2188,(R (R Z2855 u87 87) u103 103)⟩,⟨⟨(R u65 Z821 65),Z3924,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1543,Z2348,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,Z1760,Z2560⟩,⟨⟨Z466,Z3647,Z466,Z466⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4135 u53 53),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1946 70),Z2736⟩,⟨⟨(R u6 Z644 6),Z3828,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1449 u25 25),Z2253,Z2890⟩,⟨⟨Z856,Z3947,Z856,Z856⟩,(R Z1612 u64 64),Z2382,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3498,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1076 6),Z4086,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1820 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨Z527,Z3710,Z527,Z527⟩,⟨(R Z1319 u122 122),Z4152,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2022,Z2770⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,Z1481,Z2269,Z2907⟩,⟨⟨Z892,Z3993,Z892,Z892⟩,Z1637,Z2414,(R Z3316 u126 126)⟩⟩,⟨⟨⟨Z368,Z3566,Z368,Z368⟩,⟨(R u7 Z1127 7),Z4102,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1839,(R Z2642 u123 123)⟩,⟨⟨Z563,Z3756,Z563,Z563⟩,(R u27 Z1381 27),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2805 u126 126)⟩,⟨⟨Z758,Z3906,Z758,Z758⟩,Z1509,(R (R Z2327 u105 105) u125 125),Z3098⟩,⟨⟨(R (R (R Z945 u67 67) u87 87) u91 91),Z4022,(R (R (R Z945 u67 67) u87 87) u91 91),(R (R (R Z945 u67 67) u87 87) u91 91)⟩,Z1698,(R (R Z2461 u44 44) u64 64),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R Z4043 u53 53),Z990,Z990⟩,Z1741,Z2487⟩,⟨⟨Z440,Z3617,Z440,Z440⟩,⟨(R (R Z1213 u72 72) u87 87),Z4123,(R (R Z1213 u72 72) u87 87),(R (R Z1213 u72 72) u87 87)⟩,Z1905,Z2690⟩,⟨⟨(R u79 Z607 79),Z3792,(R u79 Z607 79),(R u79 Z607 79)⟩,Z1417,(R (R Z2195 u44 44) u59 59),Z2859⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1558 u15 15),Z2357,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z4060,Z1037,Z1037⟩,Z1772,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z473,Z3654,Z473,Z473⟩,⟨(R Z1295 u58 58),Z4139,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2745⟩,⟨⟨(R u6 Z651 6),Z3832,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,Z2257,Z2895⟩,⟨⟨Z866,Z3957,Z866,Z866⟩,Z1617,Z2387,Z3297⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3509,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),Z4090,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z544,Z3716,Z544,Z544⟩,⟨(R u27 Z1339 27),(R Z4156 u126 126),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2033,(R Z2778 u53 53)⟩,⟨⟨(R u79 (R u71 Z721 71) 79),Z3879,(R u79 (R u71 Z721 71) 79),(R u79 (R u71 Z721 71) 79)⟩,Z1487,Z2274,Z2911⟩,⟨⟨Z898,Z4001,Z898,Z898⟩,(R u1 Z1644 1),(R u79 Z2421 79),Z3320⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3572,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4106,Z1168,Z1168⟩,Z1845,Z2674⟩,⟨⟨Z569,Z3760,Z569,Z569⟩,(R u27 Z1385 27),(R (R Z2143 u44 44) u58 58),Z2813⟩,⟨⟨(R u79 Z769 79),Z3912,(R u79 Z769 79),(R u79 Z769 79)⟩,Z1518,Z2331,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z954,Z4026,Z954,Z954⟩,Z1705,Z2467,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z994,Z4047,Z994,Z994⟩,Z1745,(R u121 Z2523 121)⟩,⟨⟨Z450,Z3629,Z450,Z450⟩,⟨(R u121 Z1252 121),(R Z4127 u53 53),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1923 6),Z2694⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,Z1421,(R Z2218 u105 105),Z2875⟩,⟨⟨(R u65 Z837 65),Z3932,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u79 Z1576 79),Z2366,Z3245⟩⟩,⟨⟨⟨Z161,Z3477,Z161,Z161⟩,⟨(R (R Z1053 u69 69) u87 87),Z4078,(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,Z1786,Z2579⟩,⟨⟨(R u27 Z484 27),Z3663,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1300,Z4143,Z1300,Z1300⟩,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3860,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,Z2261,Z2899⟩,⟨⟨Z875,(R Z3969 u53 53),Z875,Z875⟩,Z1628,Z2394,Z3307⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3515,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4094,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1830,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3722,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R u27 Z1347 27) u59 59),(R (R Z4160 u53 53) u126 126),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2049,Z2785⟩,⟨⟨(R u79 (R u71 Z729 71) 79),Z3884,(R u79 (R u71 Z729 71) 79),(R u79 (R u71 Z729 71) 79)⟩,Z1494,(R Z2298 u41 41),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z903 27),(R Z4011 u126 126),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1676 65),Z2435,Z3327⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3578,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1176,(R Z4111 u126 126),Z1176,Z1176⟩,Z1849,Z2678⟩,⟨⟨Z574,Z3764,Z574,Z574⟩,Z1389,Z2161,Z2824⟩,⟨⟨Z777,Z3916,Z777,Z777⟩,(R Z1531 u126 126),Z2335,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R Z975 u52 52),(R Z4030 u126 126),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1716,Z2472,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z4052,Z999,Z999⟩,Z1752,(R u121 Z2531 121)⟩,⟨⟨Z457,Z3641,Z457,Z457⟩,⟨Z1269,Z4131,Z1269,Z1269⟩,(R u70 Z1938 70),Z2698⟩,⟨⟨(R u79 Z622 79),Z3824,(R u79 Z622 79),(R u79 Z622 79)⟩,(R Z1425 u91 91),(R (R Z2222 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z849,(R Z3936 u126 126),Z849,Z849⟩,Z1595,(R Z2378 u126 126),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3489,Z187,Z187⟩,⟨(R u6 Z1069 6),Z4082,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1798 u67 67) u103 103),(R Z2588 u122 122)⟩,⟨⟨Z504,Z3690,Z504,Z504⟩,⟨Z1307,Z4147,Z1307,Z1307⟩,Z1979,Z2765⟩,⟨⟨(R u70 Z674 70),Z3864,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),Z2265,Z2903⟩,⟨⟨Z882,Z3983,Z882,Z882⟩,Z1633,(R Z2408 u15 15),(R Z3311 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,Z4098,Z1105,Z1105⟩,Z1835,Z2627⟩,⟨⟨Z559,Z3746,Z559,Z559⟩,⟨(R u27 Z1377 27),Z4164,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2060 u72 72) u103 103),(R Z2800 u126 126)⟩,⟨⟨Z739,Z3901,Z739,Z739⟩,Z1500,Z2317,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u27 Z913 27),Z4018,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1687 u105 105),Z2450,Z3335⟩⟩,⟨⟨⟨Z424,Z3602,Z424,Z424⟩,⟨Z1186,Z4115,Z1186,Z1186⟩,(R (R Z1875 u5 5) u53 53),Z2682⟩,⟨⟨Z578,Z3780,Z578,Z578⟩,Z1393,(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨(R Z791 u72 72),Z3920,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u27 Z1535 27),Z2342,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z979,Z4035,Z979,Z979⟩,Z1722,Z2477,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3401,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z984,Z4040,Z984,Z984⟩,Z1731,Z2484⟩,⟨⟨Z433,Z3614,Z433,Z433⟩,⟨Z1207,Z4120,Z1207,Z1207⟩,Z1895,Z2687⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z3787,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1414,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z2856 u87 87) u103 103)⟩,⟨⟨(R u65 Z824 65),Z3925,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1545 27),Z2351,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1763,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z468,Z3651,Z468,Z468⟩,⟨(R (R Z1292 u25 25) u58 58),Z4136,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1947 70),Z2738⟩,⟨⟨(R u6 Z647 6),Z3829,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1455,Z2254,Z2891⟩,⟨⟨Z858,Z3951,Z858,Z858⟩,(R Z1613 u64 64),Z2383,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3500,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4087,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1821 u44 44),(R Z2593 u122 122)⟩,⟨⟨Z528,Z3712,Z528,Z528⟩,⟨(R Z1320 u122 122),(R Z4153 u53 53),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2023,Z2771⟩,⟨⟨(R u79 (R u71 Z714 71) 79),Z3876,(R u79 (R u71 Z714 71) 79),(R u79 (R u71 Z714 71) 79)⟩,Z1482,Z2270,Z2908⟩,⟨⟨Z894,Z3995,Z894,Z894⟩,Z1638,(R u79 Z2415 79),Z3317⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z4103,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1840,(R Z2644 u123 123)⟩,⟨⟨Z566,Z3757,Z566,Z566⟩,(R u27 Z1382 27),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2806⟩,⟨⟨(R Z760 u15 15),Z3907,(R Z760 u15 15),(R Z760 u15 15)⟩,Z1510,(R (R Z2328 u105 105) u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R (R Z949 u67 67) u87 87) u91 91),Z4023,(R (R (R Z949 u67 67) u87 87) u91 91),(R (R (R Z949 u67 67) u87 87) u91 91)⟩,Z1699,Z2464,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,Z4044,Z991,Z991⟩,Z1742,(R u121 Z2516 121)⟩,⟨⟨Z442,Z3618,Z442,Z442⟩,⟨(R (R Z1214 u72 72) u87 87),Z4124,(R (R Z1214 u72 72) u87 87),(R (R Z1214 u72 72) u87 87)⟩,(R u6 Z1918 6),Z2691⟩,⟨⟨(R u79 Z609 79),Z3810,(R u79 Z609 79),(R u79 Z609 79)⟩,Z1418,Z2201,Z2862⟩,⟨⟨(R u65 Z832 65),(R Z3929 u53 53),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u79 Z1563 79),Z2359,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,(R Z4061 u126 126),Z1039,Z1039⟩,Z1774,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z474,Z3656,Z474,Z474⟩,⟨Z1296,Z4140,Z1296,Z1296⟩,Z1952,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,Z2258,Z2896⟩,⟨⟨Z868,Z3959,Z868,Z868⟩,Z1620,Z2388,Z3298⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3510,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1093 70),Z4091,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1827,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3718,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4157,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,Z2034,Z2780⟩,⟨⟨(R u79 (R u71 Z723 71) 79),Z3880,(R u79 (R u71 Z723 71) 79),(R u79 (R u71 Z723 71) 79)⟩,Z1488,Z2275,(R u121 Z2943 121)⟩,⟨⟨Z899,Z4003,Z899,Z899⟩,(R (R Z1661 u41 41) u49 49),(R u79 Z2424 79),Z3321⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3574,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1170,Z4107,Z1170,Z1170⟩,Z1846,Z2675⟩,⟨⟨Z570,Z3761,Z570,Z570⟩,Z1386,Z2154,Z2814⟩,⟨⟨(R u79 Z771 79),Z3913,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1519,Z2332,(R Z3103 u123 123)⟩,⟨⟨Z963,(R Z4027 u53 53),Z963,Z963⟩,Z1707,Z2468,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3425,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z995,Z4049,Z995,Z995⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨Z451,Z3632,Z451,Z451⟩,⟨(R u121 Z1260 121),Z4128,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1924 6),Z2695⟩,⟨⟨Z616,Z3818,Z616,Z616⟩,(R Z1422 u91 91),(R (R Z2219 u105 105) u123 123),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z840,Z3933,Z840,Z840⟩,Z1587,Z2368,Z3246⟩⟩,⟨⟨⟨Z162,Z3479,Z162,Z162⟩,⟨(R (R Z1056 u69 69) u87 87),Z4079,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,(R (R Z1794 u67 67) u103 103),Z2580⟩,⟨⟨(R u27 Z490 27),Z3670,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1301,Z4144,Z1301,Z1301⟩,(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3861,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2262,Z2900⟩,⟨⟨Z876,(R Z3975 u126 126),Z876,Z876⟩,Z1629,Z2399,Z3308⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z3524,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,⟨(R u70 Z1100 70),Z4095,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1831,Z2621⟩,⟨⟨Z555,Z3724,Z555,Z555⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),(R Z4161 u53 53),(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,Z2051,Z2786⟩,⟨⟨(R u79 (R u71 Z730 71) 79),Z3895,(R u79 (R u71 Z730 71) 79),(R u79 (R u71 Z730 71) 79)⟩,Z1496,Z2304,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z905,Z4013,Z905,Z905⟩,(R u65 Z1679 65),Z2437,Z3328⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3579,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1178,Z4112,Z1178,Z1178⟩,Z1850,Z2679⟩,⟨⟨Z575,Z3775,Z575,Z575⟩,Z1390,(R (R Z2164 u105 105) u122 122),(R Z2828 u53 53)⟩,⟨⟨Z778,Z3917,Z778,Z778⟩,(R Z1532 u126 126),Z2337,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R Z976 u52 52),Z4031,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1718,Z2473,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z4053,Z1000,Z1000⟩,Z1754,(R u121 Z2532 121)⟩,⟨⟨Z459,Z3642,Z459,Z459⟩,⟨Z1280,Z4132,Z1280,Z1280⟩,(R u70 Z1940 70),Z2699⟩,⟨⟨Z625,Z3825,Z625,Z625⟩,(R Z1426 u91 91),Z2250,Z2886⟩,⟨⟨Z850,Z3937,Z850,Z850⟩,Z1598,(R Z2379 u126 126),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z3491,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u6 Z1071 6),Z4083,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,(R Z2589 u122 122)⟩,⟨⟨(R u79 Z507 79),Z3696,(R u79 Z507 79),(R u79 Z507 79)⟩,⟨Z1312,(R Z4148 u53 53),Z1312,Z1312⟩,Z2011,Z2766⟩,⟨⟨(R u70 Z676 70),Z3866,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2266,Z2904⟩,⟨⟨Z884,Z3987,Z884,Z884⟩,Z1634,Z2409,(R Z3312 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3551,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4099,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1836,Z2630⟩,⟨⟨Z560,Z3749,Z560,Z560⟩,⟨(R u27 Z1378 27),(R Z4165 u126 126),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R (R Z2061 u72 72) u103 103),(R Z2801 u126 126)⟩,⟨⟨Z751,Z3903,Z751,Z751⟩,Z1502,(R (R Z2323 u105 105) u125 125),Z3095⟩,⟨⟨(R u27 Z916 27),Z4019,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1693,(R (R Z2456 u44 44) u64 64),Z3337⟩⟩,⟨⟨⟨Z425,Z3608,Z425,Z425⟩,⟨Z1187,Z4116,Z1187,Z1187⟩,(R (R Z1876 u5 5) u53 53),Z2683⟩,⟨⟨Z579,Z3782,Z579,Z579⟩,Z1394,(R (R Z2168 u105 105) u122 122),Z2834⟩,⟨⟨Z792,Z3921,Z792,Z792⟩,Z1538,Z2343,(R u61 Z3166 61)⟩,⟨⟨Z980,Z4036,Z980,Z980⟩,Z1724,Z2479,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
