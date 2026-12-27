import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16846119099) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 3539327) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094124061) (lf 119311441764505)) (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 12080021521) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644359235) (lf 140202699612319)) (node (node (lf 7822230218758660702340) (lf 3195187) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (lf 972891882010476680) (lf 131407143526599)) (node (node (lf 981886983818403986) (lf 3440987) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819308711) (lf 1712333) (lf 7449927759))) (node (node (node (lf 873787397950718084) (lf 1153060609606910172) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 12483338298) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 12765570287405265141786)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 25841543503907) (lf 16912449553) (lf 25841543503907) (lf 25841543503907)) (lf 55531042021443) (lf 827491)) (node (node (lf 14429642899) (lf 3277117) (lf 14429642899) (lf 14429642899)) (node (lf 11215841098488869093392) (lf 136354877866086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119860459299010) (lf 15638257893)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 14698602707) (lf 16040960209))) (node (node (node (lf 1237127) (lf 141304358756543) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341855) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3244315) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 56630151012419) (lf 59930162520133)) (node (node (lf 119309428007063) (lf 3162439) (lf 119309428007063) (lf 119309428007063)) (lf 1532083) (lf 15906480325) (lf 1908905)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 117112149942421) (lf 811091))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 15503532199) (lf 14630469639) (lf 15503532199) (lf 15503532199)) (lf 4228259873) (lf 6376054863)) (node (node (lf 46732801155093) (lf 3408169) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 14027382981) (lf 1062977070778040516)) (node (node (lf 10404224882845128286226) (lf 3162451) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 14027448519) (lf 7315693613)) (node (node (lf 2214830105) (lf 3539321) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 1540278906820018198) (lf 206716307046456)))) (node (node (node (node (lf 548883) (lf 208915598770236) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1106053) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 16711885013)) (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 14227767313) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 1004422578034032798)) (node (node (lf 17044108140563) (lf 3375413) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040468655) (lf 136353804124246) (lf 16040468655) (lf 16040468655)) (lf 1044953874766004360) (lf 1071984270166999206)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (lf 12819259543) (lf 5704933443) (lf 69826438291535))) (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 122610379350171)) (node (node (lf 1204243) (lf 3211543) (lf 1204243) (lf 1204243)) (node (lf 3154468899) (lf 92369177608216) (lf 3154468899) (lf 3154468899)) (lf 13758931139) (lf 6913024067)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 797232803100295312) (lf 139654620758136) (lf 797232803100295312) (lf 797232803100295312)) (lf 5167996997) (lf 15638257833)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (lf 8120639529) (lf 14698569875) (lf 17248936145))) (node (node (node (lf 9739988966106397196292) (lf 1153061709118554302) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 10200743943) (lf 1368103) (lf 1368103)) (lf 12819325103) (lf 139103053717661)) (node (node (lf 14161207443) (lf 3490077) (lf 14161207443) (lf 14161207443)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 12027736546106338197510) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824083) (lf 5436465227) (lf 7449976875)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 121510330671253) (lf 2056419))) (node (node (node (lf 1417349) (lf 3326211) (lf 1417349) (lf 1417349)) (node (lf 15503581351) (lf 15435874311) (lf 15503581351) (lf 15503581351)) (lf 1441185969646010416) (lf 8523603999)) (node (node (lf 86321931657363) (lf 3162411) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 14564335815) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 14966972619) (lf 68726792429613)) (node (node (lf 88521290514576) (lf 3391869) (lf 88521290514576) (lf 88521290514576)) (lf 103916399583387) (lf 122610110881991) (lf 136904835801273)))) (node (node (node (node (lf 1335429) (lf 208915598770236) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1187973) (lf 12013887651) (lf 12013887651)) (lf 4094074909) (lf 1117012018962530456)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 14630469649) (lf 97318121808009) (lf 97318121808009)) (lf 14161600707) (lf 9371950412022486253726)) (node (node (lf 10256777031044682629126) (lf 3506485) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 6107553867) (lf 1908841)) (node (node (lf 10478020867438799962132) (lf 3514795) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 104465954128022) (lf 5839151123) (lf 16040911023))) (node (node (node (lf 1351813) (lf 210015244632126) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429913244) (lf 9224371956933029675210)) (node (node (lf 5570207763) (lf 3375385) (lf 5570207763) (lf 5570207763)) (node (lf 96218878664867) (lf 117657945423896) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 15504023779)) (node (node (lf 10330428900450345598996) (lf 3506497) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3557187603) (lf 7315497029) (lf 16712016101)) (node (node (lf 6375612447) (lf 3359083) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 186922681647172) (lf 17248886993))) (node (node (node (lf 237585) (lf 141304359002361) (lf 237585) (lf 237585)) (node (lf 10846892702916925472774) (lf 12080021511) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866527) (lf 1135028616763637916)) (node (node (lf 1220629) (lf 3522851) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 14430101703) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3342667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638579221) (lf 5302214727) (lf 7449894955)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 34638576115739) (lf 990909030104334484) (lf 1859763))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 16912449543) (lf 22542605918217) (lf 22542605918217)) (lf 1441184869865881632) (lf 69825364451407)) (node (node (lf 117108525670547) (lf 3391789) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 15637995657) (lf 13208364209916567371846)) (node (node (lf 120409073885339) (lf 3359063) (lf 120409073885339) (lf 120409073885339)) (lf 6936804533563976614036) (lf 16040845519) (lf 15906676909)) (node (node (lf 2617548835) (lf 3506557) (lf 2617548835) (lf 2617548835)) (lf 9224227824150620029098) (lf 122609976533143) (lf 136904768684216)))) (node (node (node (node (lf 1597575) (lf 141304224653533) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 11275378728) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 1558297154224275530)) (node (node (lf 139273) (lf 3490067) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 15435874321) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8338874188302428700867) (lf 193520355377184)) (node (node (lf 118208171548823) (lf 3440955) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 66527500738601)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 14430150867) (lf 140203773452463))) (node (node (node (lf 188423) (lf 1720444884026638398) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 16644087928) (lf 125905692598437) (lf 125905692598437)) (lf 4228341807) (lf 9224362949183415074970)) (node (node (lf 3422773267) (lf 3490073) (lf 3422773267) (lf 3422773267)) (node (lf 95669055742114) (lf 136349643374616) (lf 95669055742114) (lf 95669055742114)) (lf 125908377247941) (lf 15504007331)) (node (node (lf 101715094462613) (lf 3178821) (lf 101715094462613) (lf 101715094462613)) (lf 1482931) (lf 15906480331) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3539307) (lf 4228112407) (lf 4228112407)) (lf 16711622809) (lf 186922681532436) (lf 1071986469257216176))) (node (node (node (lf 368669) (lf 141304291885304) (lf 368669) (lf 368669)) (node (lf 11342766243) (lf 14227767303) (lf 11342766243) (lf 11342766243)) (lf 4228358201) (lf 6376087639)) (node (node (lf 46731190509587) (lf 3211559) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 130307497681093)) (node (node (lf 50029725442067) (lf 3244369) (lf 50029725442067) (lf 50029725442067)) (lf 11363464596172608782372) (lf 7449731143) (lf 1630363544824922154)) (node (node (lf 2214846489) (lf 3424633) (lf 2214846489) (lf 2214846489)) (lf 11584834534455804051482) (lf 52232641372183) (lf 25233924200))) (node (node (node (lf 647185) (lf 3178761) (lf 647185) (lf 647185)) (node (lf 57727649128485) (lf 10200743953) (lf 57727649128485) (lf 57727649128485)) (lf 5570601027) (lf 122610245099727)) (node (node (lf 117110136316053) (lf 3211569) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 125358553464916) (lf 4228243499) (lf 4228243499)) (lf 15638143173) (lf 13208364209366475784230)) (node (node (lf 120409073868947) (lf 3490135) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 1513254010252525584) (lf 139104127590573)) (node (node (lf 2886000675) (lf 3408255) (lf 2886000675) (lf 2886000675)) (lf 9224227823600260169882) (lf 999917878962077846) (lf 16980599003))))) (node (node (node (node (node (lf 286725) (lf 1144052860663316666) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 57349) (lf 11208532131) (lf 11208532131)) (lf 8389107771) (lf 16711885015)) (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 12080783412) (lf 97318121824421) (lf 97318121824421)) (lf 6644392003) (lf 140202699579599)) (node (node (lf 7822230220957683957892) (lf 3227955) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 119861129461846) (lf 11879702699) (lf 11879702699)) (lf 1044949476048404616) (lf 131407143526567)) (node (node (lf 981886983952621714) (lf 3490139) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819308695) (lf 1728595) (lf 7449927727))) (node (node (node (lf 1089541) (lf 1153060609606910140) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 14227767301) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 122610379350227)) (node (node (lf 1319057) (lf 3293461) (lf 1319057) (lf 1319057)) (node (lf 32438747504683) (lf 16912621692) (lf 32438747504683) (lf 32438747504683)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 14429708439) (lf 3309885) (lf 14429708439) (lf 14429708439)) (node (lf 11879702701) (lf 138553901154406) (lf 11879702701) (lf 11879702701)) (lf 119860593516738) (lf 128108608659625)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 14430134467) (lf 16040960177))) (node (node (node (lf 1368199) (lf 140204578693311) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 1187847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705583) (lf 139103053766861)) (node (node (lf 12013707411) (lf 3277083) (lf 12013707411) (lf 12013707411)) (node (lf 3288703019) (lf 116559507521576) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 59930430971973)) (node (node (lf 119307280490633) (lf 3211591) (lf 119307280490633) (lf 119307280490633)) (lf 1466531) (lf 15906611405) (lf 16712016041)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (lf 1116994424494424216) (lf 121510599237829) (lf 811059))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 11745419427) (lf 14630838362) (lf 11745419427) (lf 11745419427)) (lf 4094107681) (lf 8523604055)) (node (node (lf 46732801187861) (lf 3424553) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 14564253893) (lf 1062977070778040484)) (node (node (lf 10404368998033204142098) (lf 3227987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 14966989007) (lf 8389501005)) (node (node (lf 270365) (lf 3187075) (lf 270365) (lf 270365)) (lf 105016045559963) (lf 1540282755446259734) (lf 141303956185305)))) (node (node (node (node (lf 548899) (lf 25502392380) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 14564368537)) (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 101716705222823) (lf 14228267092) (lf 101716705222823) (lf 101716705222823)) (lf 14161584323) (lf 1144036915530088606)) (node (node (lf 47830433718291) (lf 3391797) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 138552827412566) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 1044962122311188646)) (node (node (lf 2214830101) (lf 3408225) (lf 2214830101) (lf 2214830101)) (lf 12013854871) (lf 5704933395) (lf 69826438291503))) (node (node (node (lf 565253) (lf 2089087) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 14630469637) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 121510733439131)) (node (node (lf 1543675923) (lf 3227927) (lf 1543675923) (lf 1543675923)) (node (lf 3959808043) (lf 98966247473176) (lf 3959808043) (lf 3959808043)) (lf 14295802051) (lf 6913024035)) (node (node (lf 18143619768329) (lf 3375425) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 16712016103)) (node (node (lf 2214846491) (lf 3539303) (lf 2214846491) (lf 2214846491)) (lf 8120639513) (lf 8043744303020015894674) (lf 17248919785))) (node (node (node (lf 9740061023700435124228) (lf 1153061709118423230) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 10201653272) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 1135028616763703500)) (node (node (lf 12013756563) (lf 3522845) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 13893165251) (lf 13134568226422340206660)) (node (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 5436465223) (lf 7315677259)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 33539064487979) (lf 990910679573217476) (lf 2056403))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 8486285992611741450374) (lf 15436144742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1441185969646010400) (lf 52232909938767)) (node (node (lf 99516071190675) (lf 3195179) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382921) (lf 1892455)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 16040714443) (lf 13429788191944442740780)) (node (node (lf 88521290481808) (lf 3416479) (lf 88521290481808) (lf 88521290481808)) (lf 105015911276699) (lf 122610110881943) (lf 140754200363224)))) (node (node (node (node (lf 1597573) (lf 141304224768221) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 10200743941) (lf 15235113123) (lf 15235113123)) (lf 8389107765) (lf 1794139)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 101716705222793) (lf 14630920282) (lf 101716705222793) (lf 101716705222793)) (lf 15235342531) (lf 23623090256)) (node (node (lf 10268893331) (lf 3522869) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 6107521091) (lf 66527500755045)) (node (node (lf 10805813403) (lf 3539297) (lf 10805813403) (lf 10805813403)) (lf 101167016493206) (lf 6107586627) (lf 17114718415))) (node (node (node (lf 1613957) (lf 210015244501054) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429847708) (lf 8191345281055680184474)) (node (node (lf 1812127763) (lf 3408153) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 14295867589) (lf 15369789635)) (node (node (lf 10330428896601853558792) (lf 3522881) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3959840803) (lf 14027432139) (lf 1908965)) (node (node (lf 2080595991) (lf 3391851) (lf 2080595991) (lf 2080595991)) (lf 16711622837) (lf 186922681647124) (lf 17248886961))) (node (node (node (lf 368657) (lf 17249067261) (lf 368657) (lf 368657)) (node (lf 10847144907794660253702) (lf 12080701492) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 17114325167) (lf 9298154428528259072156)) (node (node (lf 15944596496403) (lf 3178789) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 15503843527) (lf 13134568226422339960868)) (node (node (lf 7969822190145161560200) (lf 3408207) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 6375989323) (lf 1630363545496207434)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576050203) (lf 990910679573102740) (lf 1728691))) (node (node (node (lf 918828892453732484) (lf 3514795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 16912539772) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 69825364451359)) (node (node (lf 117110136283283) (lf 3457325) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 14564335813) (lf 13208364209916567371814)) (node (node (lf 102815008776339) (lf 3408215) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 16980484301)) (node (node (lf 2885984291) (lf 3539325) (lf 2885984291) (lf 2885984291)) (lf 9224227824150620029082) (lf 999917878962176198) (lf 1153058409375531192)))) (node (node (node (node (lf 1335443) (lf 141304224653501) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 12080021509) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 1558297154224275482)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 15436226662) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 23622975520)) (node (node (lf 14429659287) (lf 3473723) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 136354743648356) (lf 26941189365801) (lf 26941189365801)) (lf 120410416439491) (lf 1621361843598311464)) (node (node (lf 10805813397) (lf 3457381) (lf 10805813397) (lf 10805813397)) (lf 3825639465) (lf 14698586323) (lf 1144045712428351662))) (node (node (node (lf 319495) (lf 141304358985919) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 16912449541) (lf 125906229469349) (lf 125906229469349)) (lf 4228341791) (lf 9224371956382669815962)) (node (node (lf 5570256915) (lf 3522841) (lf 5570256915) (lf 5570256915)) (node (lf 102266259734699) (lf 138548666662936) (lf 102266259734699) (lf 102266259734699)) (lf 8412670172895966150788) (lf 1035953273856082082)) (node (node (lf 119307280507029) (lf 3195205) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 14027432133) (lf 15638241449)) (node (node (lf 6375596055) (lf 3178861) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 119311307530389) (lf 1153052362329948336))) (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 127004935774371) (lf 14228185172) (lf 127004935774371) (lf 127004935774371)) (lf 4228358193) (lf 6376087631)) (node (node (lf 46732801122323) (lf 3227943) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 125356405981236) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 125909316706469)) (node (node (lf 50031738724379) (lf 3260753) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 7449862223) (lf 1941613)) (node (node (lf 2214846489) (lf 3449251) (lf 2214846489) (lf 2214846489)) (lf 11584834534455803985946) (lf 1540282755446358086) (lf 206716307046456))) (node (node (node (lf 385055) (lf 3211529) (lf 385055) (lf 385055)) (node (lf 89462576903014139050622984) (lf 10201735192) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644342851) (lf 140202699612375)) (node (node (lf 117110136348821) (lf 3244337) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 126458065109076) (lf 7449468971) (lf 7449468971)) (lf 14564237449) (lf 128108608643271)) (node (node (lf 837756402579759250) (lf 3539287) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 14027448525) (lf 1135037413527748780)) (node (node (lf 3422871587) (lf 3441023) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 999917328870719638) (lf 16980598971))))) (node (node (node (node (node (lf 548871) (lf 2072701) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 1105925) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 14564384921)) (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 101716168335525) (lf 12482723857) (lf 101716168335525) (lf 101716168335525)) (lf 97322144410151951708749891) (lf 140202699579551)) (node (node (lf 7822230220957885309060) (lf 3277107) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 125358687682646) (lf 11879702695) (lf 11879702695)) (lf 1044953874094915720) (lf 131407143297191)) (node (node (lf 1286173) (lf 3539291) (lf 1286173) (lf 1286173)) (lf 12416508055) (lf 5839167571) (lf 8523735119))) (node (node (node (lf 73733) (lf 1153060609606779068) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 14228168788) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 122610379350219)) (node (node (lf 1450129) (lf 3326229) (lf 1450129) (lf 1450129)) (node (lf 3154485291) (lf 17046683665) (lf 3154485291) (lf 3154485291)) (lf 11953868503918561476612) (lf 6778806307)) (node (node (lf 7895918115861830975622) (lf 3277119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702697) (lf 139653412798566) (lf 11879702697) (lf 11879702697)) (lf 1679437) (lf 16712016103)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 14430134419) (lf 17248936169))) (node (node (node (lf 1630343) (lf 140203773386943) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 1105937) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705567) (lf 139103053766813)) (node (node (lf 14161191059) (lf 3391773) (lf 14161191059) (lf 14161191059)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 59930430971941)) (node (node (lf 119309428007061) (lf 3227975) (lf 119309428007061) (lf 119309428007061)) (lf 1466515) (lf 8707854109071898132676) (lf 7449976931)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 121510599237781) (lf 679987))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 15301640199) (lf 127005338427555) (lf 127005338427555)) (lf 4094042145) (lf 6376054815)) (node (node (lf 83417800140907063963435012) (lf 3457321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 15637995717) (lf 1044961022799544484)) (node (node (lf 10404369013426501148690) (lf 3375445) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996995749) (lf 16040730831) (lf 8389500973)) (node (node (lf 270361) (lf 3219847) (lf 270361) (lf 270361)) (lf 138001528627387) (lf 12617996332616565440534) (lf 141303956185273)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915598770236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 1187845) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 136903762026649)) (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 14362001425) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 1144036915530023070)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 139652339056726) (lf 12819226795) (lf 12819226795)) (lf 6107537483) (lf 1071984270166769830)) (node (node (lf 4093911069) (lf 3440993) (lf 4093911069) (lf 4093911069)) (lf 12819161239) (lf 6107619411) (lf 17114718439))) (node (node (node (lf 1122437) (lf 69826438225983) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 14630821978) (lf 99517145063587) (lf 99517145063587)) (lf 851282596235411612) (lf 121510733373595)) (node (node (lf 1812111379) (lf 3277079) (lf 1812111379) (lf 1812111379)) (node (lf 3959775267) (lf 102264782405656) (lf 3959775267) (lf 3959775267)) (lf 15369543875) (lf 811075)) (node (node (lf 31338296188951) (lf 3408193) (lf 31338296188951) (lf 31338296188951)) (lf 3959857203) (lf 5436448837) (lf 136904835915945)) (node (node (lf 2214846487) (lf 3178857) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 1744981) (lf 17248919761))) (node (node (node (lf 11342651529) (lf 1153061708313116862) (lf 11342651529) (lf 11342651529)) (node (lf 56628003282983) (lf 11274616839) (lf 56628003282983) (lf 56628003282983)) (lf 17114325179) (lf 995415378645057692)) (node (node (lf 14161240211) (lf 3391779) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (lf 14430036163) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576596) (lf 3244363) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286643) (lf 6376005711) (lf 7315480619)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 990910679573217428) (lf 2056371))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 1441185969645944864) (lf 69825364451415)) (node (node (lf 117108257235091) (lf 3244331) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (lf 15638143175) (lf 61029942616135)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (lf 101716973625493) (lf 14966972615) (lf 16980484325)) (node (node (lf 88521156264080) (lf 3441021) (lf 88521156264080) (lf 88521156264080)) (lf 105015911211163) (lf 122609976631447) (lf 140754200363192)))) (node (node (node (node (lf 1204359) (lf 141304224768189) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 10201636888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107757) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 15301640209) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161633475) (lf 23623090208)) (node (node (lf 118207768879251) (lf 3359035) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (lf 104465954029718) (lf 6107586579) (lf 17114718383))) (node (node (node (lf 1105927) (lf 1720444884026638398) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022027194524) (lf 9224371956933029675162)) (node (node (lf 3422740499) (lf 3424537) (lf 3422740499) (lf 3422740499)) (node (lf 102815948431523) (lf 125354526933016) (lf 102815948431523) (lf 102815948431523)) (lf 15369609413) (lf 15369789603)) (node (node (lf 10330428900450345598984) (lf 3547567) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959840787) (lf 13758980293) (lf 15638241449)) (node (node (lf 4228112411) (lf 3441003) (lf 4228112411) (lf 4228112411)) (lf 12416524441) (lf 1531270608053633044) (lf 1153052362330144976))) (node (node (node (lf 630801) (lf 17249067257) (lf 630801) (lf 630801)) (node (lf 10847144907794593103878) (lf 12482723847) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17114325151) (lf 1135028616360984732)) (node (node (lf 29138736029715) (lf 3195173) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503909063) (lf 128108474425541)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 7449731147) (lf 1630363545496207402)) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (lf 32439015923739) (lf 1761367) (lf 137454121795762))) (node (node (node (lf 253969) (lf 3547567) (lf 253969) (lf 253969)) (node (lf 31339370061861) (lf 17046683655) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 3522861) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (lf 15638077637) (lf 108202919607636519910162470)) (node (node (lf 120407194820755) (lf 3424599) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 1712209) (lf 16980484269)) (node (node (lf 3422855203) (lf 3359103) (lf 3422855203) (lf 3422855203)) (lf 9224227824150619963546) (lf 999917878962176150) (lf 1153058409375531192)))) (node (node (node (node (lf 1597587) (lf 141304224522429) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 12080685108) (lf 29140078338083) (lf 29140078338083)) (lf 95509714816837451367415836) (lf 1558297154224209946)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 16643981329) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412128323) (lf 1859683)) (node (node (lf 10671546515) (lf 3522875) (lf 10671546515) (lf 10671546515)) (node (lf 3288719401) (lf 138553766936676) (lf 3288719401) (lf 3288719401)) (lf 113263389532354) (lf 15638257893)) (node (node (lf 12684894365) (lf 3506533) (lf 12684894365) (lf 12684894365)) (lf 3825639449) (lf 14295916739) (lf 16040960233))) (node (node (node (lf 581639) (lf 141304358887647) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (lf 8523341883) (lf 121510733455565)) (node (node (lf 82814444134824463330082835) (lf 3162395) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102266125508770) (lf 139648178307096) (lf 102266125508770) (lf 102266125508770)) (lf 1630279) (lf 1876069)) (node (node (lf 119307817394327) (lf 3227973) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 14832771277) (lf 2040041)) (node (node (lf 6375858207) (lf 3195245) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 121510330785989) (lf 1153052362061512880))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 11745435815) (lf 14362001415) (lf 11745435815) (lf 11745435815)) (lf 4228358177) (lf 8523604059)) (node (node (lf 29139004497941) (lf 3309863) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3293521) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 100949364644900102929465414) (lf 8389501029)) (node (node (lf 270367) (lf 3473785) (lf 270367) (lf 270367)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 25233924152))) (node (node (node (lf 647199) (lf 3227913) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582308) (lf 11274616849) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 6641530511650192507012) (lf 3260721) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 15637979273) (lf 128108608643239)) (node (node (lf 981871590655615122) (lf 3359067) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308723) (lf 14027448525) (lf 1957999)) (node (node (lf 3422904355) (lf 3473791) (lf 3422904355) (lf 3422904355)) (lf 4094124085) (lf 14564384981) (lf 17114816731))))) (node (node (node (node (node (lf 286739) (lf 25502392428) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1089543) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 136903762043033)) (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 92919941079177) (lf 12483436602) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 1144036915530088654)) (node (node (lf 1237015) (lf 3309875) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 126458199326806) (lf 12819243183) (lf 12819243183)) (lf 1044953874766020744) (lf 1071984270166999238)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (lf 12819259559) (lf 6107603027) (lf 8523735087))) (node (node (node (lf 172037) (lf 1139548160517701820) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 14362001413) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 138003676373211)) (node (node (lf 1712273) (lf 3162391) (lf 1712273) (lf 1712273)) (node (lf 3959791659) (lf 17046839422) (lf 3959791659) (lf 3959791659)) (lf 11953940561512599404548) (lf 843875)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 138555109113976) (lf 11879686313) (lf 11879686313)) (lf 5436448843) (lf 1908967)) (node (node (lf 8117414157133615939732) (lf 3457383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825541145) (lf 14698569923) (lf 16040927441))) (node (node (node (lf 1122313) (lf 1153061709118554334) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 1187975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732696719070832476190) (lf 139103053717709)) (node (node (lf 10403111059) (lf 3440925) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 119858042454056) (lf 7315234859) (lf 7315234859)) (lf 12027664488512300269574) (lf 57731139018789)) (node (node (lf 119309428072601) (lf 3342663) (lf 119309428072601) (lf 119309428072601)) (lf 12550824099) (lf 1695823) (lf 7449976907)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 34638710399027) (lf 119311307415701) (lf 203416228479026))) (node (node (node (lf 1286277) (lf 3293443) (lf 1286277) (lf 1286277)) (node (lf 15503515811) (lf 15301927012) (lf 15503515811) (lf 15503515811)) (lf 11806195463340117327904) (lf 8523604047)) (node (node (lf 83418980732527781374738436) (lf 3522857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 13356277897) (lf 1062975421309026468)) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995733) (lf 13893198023) (lf 68726792429645)) (node (node (lf 88521357631641) (lf 3375485) (lf 88521357631641) (lf 88521357631641)) (lf 103916399648923) (lf 119311441748119) (lf 141303956054201)))) (node (node (node (node (lf 1204357) (lf 208915598770236) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1089553) (lf 15235080355) (lf 15235080355)) (lf 4094074925) (lf 16711884953)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 14362484822) (lf 101716705222821) (lf 101716705222821)) (lf 13624729795) (lf 1144036915261587614)) (node (node (lf 10256524826167014998022) (lf 3473717) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 5302214723) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (lf 104465954128038) (lf 5839151171) (lf 16040911055))) (node (node (node (lf 1220741) (lf 210015244632158) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429913260) (lf 122610245066907)) (node (node (lf 3422724115) (lf 3326231) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 116558433779736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 811043)) (node (node (lf 10330320810210796666888) (lf 3440961) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187619) (lf 7315529805) (lf 15638257833)) (node (node (lf 4228128799) (lf 3342697) (lf 4228128799) (lf 4228128799)) (lf 12416622761) (lf 46734814781461) (lf 17248919729))) (node (node (node (lf 6198790635083801870468) (lf 1148555359906676926) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003266595) (lf 11275395112) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 1135028616763703452)) (node (node (lf 7748434236364146507923) (lf 3457315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 15503777987) (lf 13134550210374361710628)) (node (node (lf 7969822186296669536392) (lf 3293515) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638579237) (lf 7449747535) (lf 7449894987)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 34638576115755) (lf 972894631594852500) (lf 1859795))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (lf 1441185969377509408) (lf 52232909938719)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 14564253833) (lf 61029808365639)) (node (node (lf 120407060603027) (lf 3539285) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 16040714439) (lf 15906676941)) (node (node (lf 1335331) (lf 3473789) (lf 1335331) (lf 1335331)) (lf 7010609527555859234970) (lf 118211661586583) (lf 140754200232120)))) (node (node (node (node (lf 1335431) (lf 139105067049149) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 11274616837) (lf 1351717) (lf 1351717)) (lf 8389107741) (lf 50033349713947)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 15302008932) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235375299) (lf 193520355377184)) (node (node (lf 10671562903) (lf 3391803) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (lf 104465551376534) (lf 102157552558725185994768402) (lf 140203773452495))) (node (node (node (lf 73735) (lf 1720444884026638398) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 16643981317) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 9224371956933029609626)) (node (node (lf 5570224147) (lf 3473689) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 126454038577176) (lf 102816082649251) (lf 102816082649251)) (lf 15369674949) (lf 15504007363)) (node (node (lf 10330428900450345582600) (lf 3490115) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11289668610479358230546) (lf 14832738507) (lf 16712016101)) (node (node (lf 6375596059) (lf 3457387) (lf 6375596059) (lf 6375596059)) (lf 16711622825) (lf 1531270608053633044) (lf 1153052362330144944))) (node (node (node (lf 237573) (lf 17249050873) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 12483354682) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 1826911)) (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 118211393151171) (lf 128108474425509)) (node (node (lf 32437539397651) (lf 3211601) (lf 32437539397651) (lf 32437539397651)) (lf 29140480991253) (lf 6375989319) (lf 1630362445313294378)) (node (node (lf 2214846493) (lf 3408249) (lf 2214846493) (lf 2214846493)) (lf 11584834534455804051498) (lf 52232641470535) (lf 2039929))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 17046757502) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 69825364418591)) (node (node (lf 117108525703317) (lf 3178801) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (lf 14027366537) (lf 13208337187768711561254)) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 5436465229) (lf 139104127590605)) (node (node (lf 6644080675) (lf 3383707) (lf 6644080675) (lf 6644080675)) (lf 9224218816401005428890) (lf 972895731106496662) (lf 17114833147)))) (node (node (node (node (lf 1597603) (lf 139104127525053) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 12482723845) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 1558295504352788506)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 6913040483)) (node (node (lf 118208171532435) (lf 3178813) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288703017) (lf 139653278580836) (lf 3288703017) (lf 3288703017)) (lf 119860593524939) (lf 136904835916005)) (node (node (lf 14832378013) (lf 3539301) (lf 14832378013) (lf 14832378013)) (lf 8120639541) (lf 14295916691) (lf 17248936173))) (node (node (node (lf 1122439) (lf 141304358887615) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341871) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3195163) (lf 10134659219) (lf 10134659219)) (node (lf 102266259726498) (lf 98967321215016) (lf 102266259726498) (lf 102266259726498)) (lf 47834057990211) (lf 57731139264549)) (node (node (lf 101715094462601) (lf 3342661) (lf 101715094462601) (lf 101715094462601)) (lf 12148170899) (lf 14832738501) (lf 16712016041)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 121510330785941) (lf 1153051262549885104))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (lf 4228325409) (lf 6376087583)) (node (node (lf 46731190542357) (lf 3375401) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 130307497435301)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 14027448523) (lf 7315693645)) (node (node (lf 2214830105) (lf 3506553) (lf 2214830105) (lf 2214830105)) (lf 11584834533905444192282) (lf 1540282755446358038) (lf 206716307046456))) (node (node (node (lf 647215) (lf 3326217) (lf 647215) (lf 647215)) (node (lf 89464347826474012186542088) (lf 11275477032) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5570617411) (lf 140202699612367)) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 138552693194836) (lf 7449468967) (lf 7449468967)) (lf 1044953874766020804) (lf 131407277777095)) (node (node (lf 981886983952629915) (lf 3391835) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416606375) (lf 1712335) (lf 8523735143)) (node (node (lf 6644129827) (lf 3506559) (lf 6644129827) (lf 6644129827)) (lf 4094124077) (lf 136903762043093) (lf 17114816699))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc4ca4cc3876e33063a187f0992322fc4054c8f99320d82000c1e50002323c51b4be3805600a45f14c558eda2fee25b86e0975b1db441143c98ee63242000c1e5020e000421b8c510792286a45fcb4312190f2621b8155073a32ac1fd83c90826287c51d834118a900065d681e50366041c00088bf147e282c000885114760e741d38a1b142e31442268a1f08061d0c5fd8ca398de328c62d4cbd968625a245fc1e5117e2eb263cc69f0de1307634f86f694170e641d38c1d142d22fe45f8cb894071a9c37948bf93ea21dc4c486630d29223e42b8a3a8003009c0128137116222d445b887710de21c44fa892f11ca31e465d8a1b1956000465e8a3e800300940138137116221dc4fa8057141600045018833106219d43368163117e21844478787010132fe1308708997b05541fd8c77143e0ff450d8cbb974a0ecc1248c5d0fd931de1a0844d18ed32e6331883298f30554235846f197228fc4288a3b18f2100c2268a1e9973015c5058001140620cc41886750cda0bd46394cb7992623825d6c1e5175a323e1d58c8e996b13543834c8f804e00946474cb384c230325d6c0570366000450181111152218445f816103ca041c51b8bad086e0f246288a1b073a32aa658c82f195f2fbc4c44cab8052009c012813706c2322664a88b2975b28dc02b81b30002280c08888a910c222fc0b18161144e07940838bad191232aa656c311012932ae1ce8a1b1953180c64d4ca792d21a6c652c86f131932265d6802b004e0e741d38a1b142e31446448a3f10a2210451d8b990806288c2dc8ca392da202c43989f0991300ac0138c891446197441985b916c32d844fa4bad8056009c0128137116622d4436886f1216259c497898d179a286c6518c9b0bfe2eb45114ca388d6100c51d8851147e328632e8694993f21b4496846a993b1c943f54c9b87661fba64ccc951259325e33386990a9f153c4174c5d80520094388874318b932564f5890a992727ac4cb4c918eea01ca647c7dd026e32364ef8c8b932222e2644c5ff1849321e5de8830990b1cf43f54c838efe1be2640c4b30b9531fe43789d8917b278c45e4c7d93b2276c4974c7b89aa17da63cc3fb0826100c50d8a1f067631de3ff83f298eb1e144184c738102058c4478c7193ca22fa637c609144531b6630890898cf198c6334c6b8cc631a63bf882e98cf1f74632cbf11065318e2ed8559105d318643b89f51065317e21183f298bb09fc50b4c5b8056009c6294c598d4e27745b886f298af12e40394c558ff60fca629c5850b69314619c83b30721313e201880a989b21c44724c4b8f8e24244fb89c698931cdc3f54c478ef201ca622c87713ea20ba60dc7431835310e3c688489883136c2fd4c3f8ace147261ec7e1101630ee4eb8c3993d627a261bc86d13d2202a61acbef121130ce2ff87f0986300ac0138bac985f195c4194c2d8b3217da615c6030fd530a63a18bfc984f1fe431a4c258e862fea611c65d10652f1e0148025178e09fa5f0cbe111c9308611d8372983f133c5a74c1d8e861fb2489c8751225306e30187f2983316d460bcc1312cd30564858c1390da2f5e4eb87dc922b242443b891517ad30464198a3e981f275c4f5890b06b9303619c83af0725302e439896c981316d4603c99b138a25aa602c35d180725b4600c99112212ffe4f5896697fb180c3f84bfb877a1fc25fccb69121d2fde3f089d517eb21dc4fa8bb297e720c45f8c9d517df27dc4fa4be98d3e2fa25f6c6f117d72e7c4ea4be9805600a43678be796ea1f7a5f2c67b0bf52f8e34f86ce97c327144ee4bdf93ea21dc5eec9d50fb92f6e1a2834300412f6650580031406020412a889111b7274c46d4bd787fa0f5a5eac87712292f4e5068a050896112404a4bd186561f1a5e7c7270f1a1c325e6c32d179700a4013835c979313545d54bc791ca21c44ee87de978b18243f54bc3898a176c2ad86f09783176c41c8bbf92ea2ef64ed89fa97771ac45dcc4d50e152ede4e98944976b21dc4e386a70f8d2ece3bf8830976312dc373466b8b1a19ac26285da975f12f43784bad8b0e16d25d5c5990bfa17da5d4c78d0f792e9e3ef8b7396e6242a5d2c33907660e4a5d1c4c50d4e1e043784ba1865a10241ac4b9f93ee26825cec53f00e52e6e34f86cc96ff14dc5bf4b998b3217fc2fa4b9785de0aba5cac4770a5214542538b939292278c49c4b918dca1b8c2a0877100e52e1e2b78b86971f1a843ae8752971b1a843ae8b4d0ea62e2e4f38b8993ee26c25c3c31501292e1642a884697071ae40104b818d421d625bfc53910410f9e3e983e70c692df615983f496f716c425e849b09312de635a87d496ef1e4c429884696eb265c5b9c9eb13ad2dc64e289a696932d240064b6f81a216ca5b6c1790c692dae25e857296d321c44cd4b678bbe16cc5b2cb6112e12d8e42f800c96c321dc4b24b53801a089c5a94b5f8c8601ca5aec6050bed2d6e4478b5980be21844414b5790b600325aac00d16a7017c42d89e311012d4644689e312a92d3e3e88b34969b104c4044b4b89aa17ca5a4c08110be27944474b47911e02025a2c807168721bc4f64b41938e27dc4ea4b3f876a054259ec4bd0ded2cee2d185a500412ce608d85f6966f135459ac2610e152cce25b86e4966303e42e74b2f896e172a596c02f018206540bd808300e5) (ReplayFast.packedGroup 6 0x289c68b860b1a15345e62e8257144e000450983bb009a041c0a780f91a17288c62d896710da275c3ec800114260eec69642578002284c1dd804d020e00ac013860502a2053c0ea80f91446095c2fb85f90b06195c2da8c1392ce21b459dc98b0d29095e59d80011426041c02683bb0c0a053c07c8a2318ba03ac12b8c1190da275c3ec425789aa28cc4b389971a2e2f8c0478a2f0e76095a59dc0011426041c02683bb0c0a053c07c81510336283450280230e22304428385050bee14ec3e785a3167612ec1168b9098231c440008a13020e01341dd8605029e03ac0a8819b18ba2834502802309aa133412b8a3300420714389822d0bea28bc3e78b9084af2834502802309a2133404a8021045a095c14c445b98ba116c6098c5d08b6342c6084d2f84b20e4a685cc5d08b60e646978a271a16288c62d896710da275c3ec8d2d8e2231740008a13020e2834502802306723034696826114661c4c517823b06ee03ac07a80210d662e42697c0011426181422d83990002284c0838a0d009a05440a7819b01d634bc69385f89a5f041c5028023099a0084696c2591819342e22d8c5d18260004509860b1a1534ae4fd8d1198fe1f62685c45b18ba30441cc8d1099b70ce41bb4c138752285a608c39f1435116e62e8d0b1436116c5118c1319b52f662698bd38f1e1c1a22dc45b18ba342c50d81070052009c5e98a270fba27544eb887710da27d4485835d179a0cac50f8391086e113465c8a3e97a731746858a1b0002284c08386010b3217dc2fa856d141730540838029004e0d745e68bd288b731746858a1b0002284c0148027004a0ed450b8a0b144e1f744ea89d713ba21dc436887112e227d448588e506ba0d843e284131476214c51f8663197220bc60885db037210fc22d87170ab22f62505cc5d0002284c08386010b32282c2fa8657182331740838029004e00943ed89d513ae277443b886d10e227d448588e506ba2f3413f832b143e09241cb8437089a3042694c75b0dc1349e0e281e89a4b00041da8a129a47346462d4d2184ce0e4a689c6590d29342e6898c5d0002342c5094d1f8eba28ba68ec7dd18b6346e5ff89d69a3325b43ed887313bd344e6868c5d0002284c0838339072210dc6898a270fba275c4ec886d10de259c4978c5b144603e40a6837503aa0fec2354d13820e0ce41c98391062231746898a23182e345e5068a050056009c2da8c310b0628ac2fb85f50cfa15b404a4d1585ca01ca689c0011426041c07c8599029e173c27385f69a230004509810701f2343e026814e9a1b00041d88a129a171f744eb886d12ce342c5138c5b0c16288a685c0010c0a284a5e3c02b0052342c51787190d9e2f1c34e82490e11342e50280230d6212dc38386e50b9e133c11a859f0041342638c8717145e28cc35884b70dca173c11a859f0b3a0082683c87713ea20e2682c60f07321fba681c2490725340643b8cff92e2176a67ec3990fd933ee4038ceb97de279a62ecc5d146e0e6439e800119da284a62eca3718ba33aa5d6c3fb175933ae0008a1319d30ee46784ccd8e6e1fc262eca3718ba0004509860f19f633ac50d8029004e1fc46748851147e3334195834106ba287c484843d10ee27d465c4ccd820e33341c94cdb805600a4013890b12ce336a62eca37144e33ec0008a130c0e33ac50d81070fe21c4401480270e6e1cac62e8a2f146609245f1899b072621c4195890f06b92f4e1958a1f17a60e42674c029004e28ec2098ce917f20d8267dc0010772284a67cccb919ef2efc2ed4cf593b625d25b2cb650bb533ce4fb897099e3183c3f74ceb820e33ac0008a1319df0efc676c60f0fe133ae5d28ccd8492317638887370e56333462e4ce98e221c943988ce599ca28ca673c99b106221c44fe4ccd946633345174ce597c628ba66ec6d1145d249644989c31249336611d87350dc52f665ec827a994710ac2148ca2997710dc5d94cab82f2033a505c717141500060008a370756009c01287dd13be21cc45c8cce8a9f15342a74ca38ee601ca637c4d50bf5282e5e48a32912f00ac01385b890d702044358896911f1dfc5194001820e33640008a0b1956223c6288437194628ec4288c6e994732ec50f8403194532ee21b844d18df28fc65c89f510ee259462d8c6e911f223c655c39d1435223e61283a7142d00060838cd90002223c0f2802b004e009409b88b1116622dc43b886d10e225f44b388e51976286c6558cdd07f60ff451d8a1f0ff620942dc8a230c7e28ac671c58d0cb2186a66ec4131955223e44787e703ca00940138137116a21bc49788b110ee27d466e8c510722286c1a08cab07fa287a66ec43708d632e451f8851089a28ec2018a1e911f07940128027026e22dc43888e5116a21bc4978cdd143632ac209888e99bb00a40128c51174a0ce41d9843704921fc4235871107f609fc1b98289142d3366513810719b2180c66e4ce1994e16e266fc96713d6262a66eca0d140a008c1ce83a71436285c6288ba504ba096459d85f70bea15b40e8809499b70d743e285b499b3289c083802b004e00940f28137116622d4436886f12ce263466b8b990b72288a66bc6570d29335625e85fa99a70ecc3f84cd190da259c2dc4ccf83ca04da666ccb717c5332e0bc83f899931dbc03948e790ea239a663c789105d238e4ed88e2998b)) (q (ReplayFast.packedGroup 6 0x36d614e8d9d87321f72363c7190fb104ae4f486c714fe367454f8db5025636fc53d822515060fec38c83990fbe2764437892f13aa21dc4d086a11b3e2a8c2118a8703ca11ac2388437087a09bc55387f710a621243be878d0de62a6a6dfc22507622a0a6dbc26f08d104ae6db812b0c1629ea095c6c714fe089454182171b7e367454f86c714fe1c646da83990fbe277c43988b901a2333c3638a7f1b6a335c6ce8a9f0e320e643ef89df10e622e40688dc513b221bc4c6892f13d209dc095846f1b9236926e6c58f16ad372621b8dc90d29372e28986209b93195c32c866315262a9c3fe8dc790a6212a6e2c3991b8707940984db58d8e29fc1128a83042e36c46db8d9d153e1b1c53f8719042e08945418dc114f6085c6da4dc181f2336a6d5c5911b5536de6ce8cd70d8e29fc1128a831392259c6db4dbb8e4e1e6a6dbc6a1151616145e885d5042e18442d980d107620dda6d5c3350f8d335e547860513d2335c6d2cd531545335e4cb86c714fe088c10d8d9d151e36dc6de8a8b14f62a7c38c8967010e01940308a111b56034407f801d01520314060851d1b5e290c50680971b762764437898d1b4a1284006885b10ba220402f81e10b66161c54987f919ae18ea6d5c9971b3a2a7c3638a7f0e32085c1128223151e36dc6de8a8b1b5e29ec1cc8a831486283404b8dbb13b2277c4378873125e22e46df83fb1b56108c06b80df150e079402f846b08e2220421d827710ba04d445381109b7f0ce41bc4dbd8bfa2a3a6ddc3990fc136de6db860514f536e62c4858b16a936de3638a7f1b3a2a7c38c82251506085c6d88db59b5636ce0688cda9b630ce41b94dab87f636aa6d7c6a10ebe128c3654dab875a07943f089d913be21bc439892f117211c413b81369b4b1a8436585b90b621d7c6d54d9d8d8e29fc1128a831392259c10b8d9d076636946d6c603151d36ae2c48d989b4b36946c04da98e4a215c3f64da793ee22c26d2c6a10b0a2f442da80d106ed368e05380a50eb61efa6d0cd8d1535367e3ae88089b3b1b1c53f821b0446259c3018a8f0c12183c5458a7b094612842c28d990b65366e1d983769b33290c506809701ae037c5aa4d75897a140a363c6c71536085c05280a11ae9365e21b83969b2b279442f4d93814e028439784d50a052d8e0f2847090c321842508b629b23078c5adcb5b0101363e25e85e09b1b029c052806500c61e345d48d878ef61ee26c1c2cf059211c26c0c60915151bd61db829c8d8f27a44b382170d421b1c37a8d810fce2a7c3ec89d510ee26846c18a831b0e2a9c3bf80a501421bcc1248d8b8e820a5a6c4c7590eaa14ac28a4d8790a62a8c6c2c75d1699360e1d78d81814a02843a0829c9aff0ef414e46f592ce029c05286c70dea1d6c3a087be9afb03741ad46c7842e029405087110e261b1c14e8a9f077a1824301860f15062a2c5478a7b18a7038462946f5932e085c35086cb0936029c05280a10e821ef414b8503053a1df412484bd07321bd44d0887713aa1f7c1db8a9e9af70e7c6bcc32d07fa0d626bbc7410a052ea605380a510a62ea26bac72f04c20a5a6b9c72f0e0d35c613083969adf220402f4d5b8cae19746ad4d6d88260e7c6b5c80b1ad330ec3ee4d67968a27626b2c6030c1e2a3c53d8d638b0a358607085b29abf1cbc1d68a7e9abb0e943ee4d5b8c622a4a6acc43707e1302660486ca9aaf12f46a44b5790ba2d5a6aac9e91aa71d744034c119822259a6a8c9df181616ca6a7c41310153536070835a9a971c446a4c49b0a05351e60385b09a8b0a9c156861b0c32056c0af85130a1a2d526a1c7cb16bb046c5ae4d4197f21b324a4c9e3129110c62448535097510be218806d085d34fe101838506ed34f62cd86349a7720944118649079134e6130829a9a6f1e44132870897a713745e94d358b46136c38385fb0f221e3c09180949a6714fc25d4d2d8f221ef268ec06300ca029c3bd87be9a1b1ac43724d0b8fee1fe45948cdd8cba2c4a616c5a10c7618c42fd80c70c8a05ea60cc5f509d217ea5afc64516bd2fa62b5855f0f792f1e3c9857f0f79282e269870691cb1f3c2e7445b8c0230b212bc257142e317422d88e514360ea40158029004e1f744eb886d1216265c1b08bcd06ba0fec2098a1f0f8628ec3fd88230eb61db466e48e584ae285c62e83a90002284c0838a0d140a34344728a2717d228cc68e8a230c1603e4505814d0fc2275c43689970e4e2f1c3c8878f012a070c19c8390941731740008a130c1603e45054be998ba00045098a0500461c5c5f48d23145e288c25b860b01f2173c3e9859f0b3a0ddc11a802091cb343462e8257142e0ea40008a13020e00ac013860511ca28cc5e484d5144617dc2c18c1891cb095c50b8c5d0e2e2392684c7270e11239612b8a1718ba041c01480250fb6277419c887111ca0e4a505ca0500461c4468448e591ca092413f425784ae286c62e8d0b144e00045098a0b0c16288c6968c5a9a6312b43724d2d92ce21b44eb8d27873e1f72692cb750fb1282e12b8a1b0002284c02681071a4a05440a7819b18ba0e7c50681e90122282a685ca0d020e00045098605009a34940a8814f0336008c12b8d0b0206169469385f49a2f10dc1c84d0b8002284c0268d250002284c083860502a216642fa81c5029e066c50681e884af31740008a1304ae) (ReplayFast.packedGroup 6 0x41c54785850bbe25c443b896513aa357c2d84e179c5a054a6afc49b1c2e00740898a7b014e02840438a470a12140438884df1abe1f7a716c3990fbe38ae38885089c2f028c0508083148e385c0924e29820e2a3c0688b678b0a2d9a713c06500c2188c3264e2599e62752711c4bd0a0138861fe8a869c3f305c7004e1d81a203841ba8a829c37020c03080cd02f938660418a470192049270bc3b102a536d643b81071b69385605180a11c27052c1c181529bf70ee43f74db592e2177a5e8c6a102561cf46da86cd132a21dc4e389a11b461af405380a50142019450888551b1a1ef468e8a9b0efa1fdc37884bd0c12140c54584bb091616142468bd10fa9368e553873d02561a8435e80a7014a198c6da86cd132a21dc4fa8d810f7a1df46e94d81814e0294032806310ae20bc3bd8d578efa1ee24cdc5850b6121c639e8d811aae21c44288aa30eba37ea438cd571b021824545858502561a8435e80a7014a02846d186cd132a266c43b8871134225ac2da849b0a0612f46c687bd15361df43784d818d7a1c446c08d569bab029405083b71a71360642a8d8d0fda2a6c38a8dd49aaf2a9c33186091516161409586a1014e02846da8d8112ca25ac43b887112e2266c2ed8d570da138463be882e9c1f355c2ed4e0d8c7e18c2705c79b0f7538161db83929b6b1d746d1885715450f3e1e78a7b0c1e0f3c53d8db5153e0f3c53d860b01a2051405280a11c0a1c44704c7190e2629fc69c8a9a9c0b2a2c3ec89d710da259c7004df387f6209a6dac605151d0f3e068812b1b6a0f3c5518df31c0a2a7a703c3bd0fd938163018a8f100e27b443789691b033604700c5850b6537ee350812b15461b345a2cb45133137e64f6880683b7076c34c4df395461a8423387110e321c4c53f8a9b1b4237666b387dc9b7b21b44f488069b43029405083991a7135c635086bd08ce2d0638887131b41119e69286cc879f0f3c429846690531f845ba86cc88cf1af40938467079e1fdc0308a11104a171408280ff00360074062833f10521f524d8c7c716821f7a414c6bb0e4e36321e7c097014a029c5068a43025603446da8aa71ae21a842338dd9152619746f988250ff62a1c6fc8a8b0b8e20a404380650a3e37ec4ca887712e226c44e389f51b7a1f2c3e48aa7148e28442c685db0f8e12f41968499150603cc0108e010f3a381454d877f079e1d52702c7c91c07099c3874e01814e029404380850f7a1e6c6ffc2670e1537de05380a11bed37ee04b80a5014e2834521812b154e197441287fb150e37e454586a1010e021436687110f7a1df43cd85fd151e16346fd88771362271c4fa87550f8e0f3e1e788389bf727546fd8dfd8c122a7a6fdc711014e029405087190fba29fc28183990e0a0a6a6fcc6a10b0e16cc4b2896b10ee21c44be89b11336351436687550e221df43de4df380ca01846fc4dd9824e119c6b88087010601940308a110ff220942e280ff003a0314060851d0c761a3c6f98dd89bef1c442814d71954e36d4068812b1bee1fe46b84ce799ce1b326fbcaa71b6a03440958df71ae32a4c32e8d709bf317143264d718d42215c54f83ab03ca1f744ea89d713be21dc436887313ea265c45c8833105e1b340988437087a1dfc38c8107150e2a6c1a08d7114fd37de6f98857153d37ce6f9899710da275c6fac3ab0fb937ce3eb8db5024e04ac35080a70142021c04180650d9a1b4438887190e26126c53f8a9b1b26140c308868f099e17142dd851d0c6136d62338127010e01940308a110eb61d745518dad154e36d442b8a9f075607943ee89d513b221dc43789f5131a379c41385c50c9a1a5407f86110b42195c00e80c11bd3147431d4de78ff61fe45438a931b7710f46114db588ce1d6c3ae8aa31b5a029c0528087010a368c6dd87ba9b5b1fdc429882288cf049c06886a1014e02940308a1107f6119c54f8de90eb61d745518db506de0dac2118dad150e379c4ea89d713b221dc436886f1342259c4978df1154e214c6f587bb0b8a1df43c68a8b01fe2a6c2d980c5017e1bc42c28587097a2a3c5f28a929be30eac6f7c43d1bdb07942354deb8fee214c4104db588ce2a7c1fd812701a204ac35e806300c2284454180fd074a006c1b08245121621b44eb8db50fc137a62338a9f07f603440958de915060e9460a83609bd31a841b7836b1b5a1b344cb886d13ae379e1d587de9b5b029405087110e320a7453f446788ce36b26f2c6bb0fa924ce500846b10eb21d4499446787f6119c09388571bca1fa40428a4700c2284430487430e56041407f8367003602fc13583929bcb01845088609020a0dac3f64de38efe1bc26ebc3fb01a20e641b583611505119e0688aa30eba119c6c04dd38cc620ba233c5851ba616ca095c12b10da22cc4968dbf153e375c2334dd3997a203a233c2171ba629fc1128a8308ce37863078a7a88cf29fc6f080d1042e0e9c6e18339020e0dcc1fd8391086e07941d3813704ee119a6f0c21719b5375e6df8a9f1bae377e1d98a829bbb1ffc4244ddb9686367a6ecc603153d375e1128dd5876e29fa6e9c0a501421cfc14e4b43968626626d8c3b31b611bd605280a10de936fe095886d13ae36fa6e8c7130fb136d605280a10e221c646da8a7e9b9f1c446c64dc98e221f626e2c77f0de536fe10b80a501421b1c53f87d90e22))) (q (q (ReplayFast.packedGroup 6 0x18243f74e9f8c16054a6e0c409101521be03280610ca1194e32b886f1d3e3a9442a8a9f1c7a29ec329883d1b822a8c1cc83b10fba2a0c755c9d71d5321b44f48d4e9b832a8c71e8a7b1b82275c43689e91d52353c5414ea9867203e471b83749b83029c052806500c639dc3ee8d270f720ea45418a7f1b8208ec3bd4ea590de194c7528a9f1d4f1cf45e24ea59546029c0528ea50f7e34743ad880713d221b44eb80a7014212dc284860b0fba0eac53d4ea59d4a39de38887db075239da752c9d710da27a4403875d1cf93a8e3c686a715353a86393873315361a7c54b486f90de194c04380830c7e1a2274fc86f010e020c3474e99814e029474f4e97814e028438887190a1212dc54b4e9181f2054a437c6531d222a7c73c886e9d0f33ac405486f9d2e21bc7438aa31d222a7c5538657014e02943ed87111d323a7e3df87bd0eb61df474ec8071d3733ac4174e999d2221bc74388589d2f21bc7438aa31d222a9c32b80a7014a27544eb887710da27d44f4882f100e1df43ad8e9590b21eea715c0a7014238aa748c6530bfe3a44749c73d0fe13a464378aa71d0e2a8c32b80870106018c03083b3086a2a0c209880b13ce21dc4fa8833086e10f454383410d1a18a431383f29d1f1a54746c80b1d1730e44c54e898146028408d83b902a13a1e3298087010618fc3464e8582aa186a741c34107e13a0621b88489cdb03447364e7f81e60de273cc0a301420e641d58a7b023618040a8486f80c2019433d86510ca6195c05380a510a621bc3df87bb0efa1e3473c8a9a9cfb1ccc54b4e7b8236116a73cce790e7a2a7a73cc6a70e22166471e8a7b0c021d0453f83a90fb6275443b89a10de212f459c4e778e8229fa738ca9b0e4e2ea26b8c0f914f521be329806100ca19ec328875b0eda2a5c7388a9f1ae2195c05380a3014221bc71e8a7b02a2054c2f885c90a0139d622e86949ae304ac6b8486f87320184032867b0ca21db454b8e71153e214c35087f70ca6029c050886f1cc22ea43be8a9b0e261f6c4ea887713421bc4739c4bd0a0d21be1cc8a9f0eb61664388879d0fb621244ea89d713b221dc436886f1342265c49786cd086e1c441cc838306fa17dc3ea84bd0df62a6c37b874114fe08941378a8308de0ec40f28a7a9ce30184032867b0ca2214c3298e6f8bfe3212736c49b0b9d39ae6ef87d49cd308945cd465380ca01843298e690cf61932734cb7b0ca6195c03280610c9a189c4394e67844a1b3a732ca871cc70d041f948738b422a9c439882f0efa1dfc54d87271cc3029c05287bd10321ee272fc0a7014a215c72ec7250f7921ce4fa887713aa21cc54f8e5b90ae382639e8c2a90e7029405087d90fba1c441cc88731c122a5a439c0a7014a021c042876d0f721e6c358839f10e61f5272cc3f3150d395e3ad86ca9cab029c0508e5389aa1cac30185069ca303841ae4e4f8e8629fa726c737152d392e4fd8e4993b62692723c0e11c8b305c2d94d5181c235443ef49c792fa271c4fa86190f8e1d3c4174e4182360542713c0611422046c09080fe96f7019403086548ca7021c04186530d1d2d9e19c83f28ca7019403086550106021c344862515162a3c5b38e270ca639041a18339153e1f4432b8a4714222a0c1a280211a4e16144ea89d710ee21b44b8896716f6176a721c3fd07b1390642e88511c431cf43f6485d8c1e21726b2c0631422081c11f485d951629ec42e887386722a0a42ec39906563594070896d10e624441ad83411c41194e71386530106021c344862916ce195c42e4e3f828a05040674e1f90ee271c3e34ddf8036007435d4dbf92e627ac4e4485d8faa2a3c545885d153e21446df86b10d222a5c1e78871019e1cf43f6814114f603846ef4dbf95162a3c2c28087148e36fc35984df014e0284307873714f6140c0f2849b182616c26dfc73d014e02845c18493091a140a5c1c0a70142021c52380651422137c25d85029103214438887150fda29fc1e083bd10e229ec0708a8290bb2a2c54780a501421f5c308885d1a4e1f743ec8a8307320ea43888a7f053a0a6c11d82611c3d21762c280a7014602840428a4700c6018450889d513ae276443b886d10de25c44b38997131a177c2ed8e010b621a4c34a8107015612f4068849b08ea14b40f180cf0a06052438886911536217415c80210d662a5c6df8b9b0eb636b41d8842d089a0fe242eca43141a025c0f786b5001a2a5c42d8dbf10ba2e6c440876100bd1a465238a110d6e2e0a329c0870106019403086270ca61fdc3484e318f7a1efc3c6876d1c3f2a6c3898a9696cf2a2c5478e31153e2d9c32b80a3014238f453d815102960e640688e1e9c7b0eac0f287dd1c771a54652cca513b138c6043808300ca0184718868f10a21952718ce310fdd38e621b88329c6f0fec4054b6596ca380271ac22506c138c65478657010e020c03280610d1e19544288e3119362a0a719c9890d2938c65458e2f9c5a0ee453d4e2d81c23804714c96710da385e4c58d5f83ca1a525b3ca8f1516195c043808300ca0184083868f0caa2d9c54f88511c521fbc5418e2d073229ec0708e0112ce079443688b302612d9e54781070b0a029c05180a116ce177c06889711abe21dc541896513aa03842d88a7b0936385a716c0a30142018450881130772040c0a94e299c52357c64d8a9e9abf) (ReplayFast.packedGroup 6 0x313c201843d071e27a41cc8c9e90e72a3c4398890917317f47744891912201840328e790ca9224661688910fae2162448cc2d1546029c0528085010e1f744eb89eb13d2201c3ad8e0b014e02943ad87bf0e3a1d7454b487390261fe454785a10ca621cc2fd85f51122136c5ed87d50df61c047304891985a021404384ed1df921ce409863f15162a3c61687f90b42284452381070242389c08d8a7b10e612f44488945103a37d41d581e513be264445c813101c22a0c19c8ef8928b2a6c409863f15162a9c3fc877f07563bfc3ee871113ba27144d386f10f821a7c6a88a969123204c3fc85a10d22136c78a4873951e048440987f90b4221cc34887270e160e2c3ea4873951e30b443987111dfd21ce5478a9b128a204c31f8a8b112221ca4a2cc2d0efe2a9a448c0a701421f047508d491da121ce4098a8f0b4230b455387f90fb227644ed89fb13ba27144d389d713d6265c54d86530be6290c04b8085010e1bc437988730f3619a43338e6110621ccc17e8a970102335c44886cf13a611d44a284c6985b204c2d086530106021c03287fd1e2e214c7188ba91096211c54d877d1d461f644ee89c5134e1bc425e85fb089a0e2461687d5092e147278bcaa310261ff42d0865300c2021c03286551e2e1f644eb89dd13d627144f489a71e361df43c68ea315361bc425e88071be217ec3ad875d0b862a5c70a8f1d0d661f5437386e11e1a1cd46b24f1d9422291c0108bdb16f13c6e32988130ffa2a8c03080650caa3c5c78cc7d913ae27ac4f4884f189e11345434f178e223b5c54d8d8d0d623c5a76bc713152e17f476b4f179b1a204c3fe85a10faa194c3c6871d109e0e1c3844f11810601847884f158faa2f6e5088a4717b53c4e041806106823c461a2817a9e1f1ac4786c3390fa93c2e21b88309df31f541bc84930412008270ac01d018e37a26fec1e50d35204e030806510261932437c6f1097a37c2409cdfd0ca6204c4378ee9151d21be409872710dd2ea6429878d1db121be4378a930cb216344098dfd014e02847308ba90efa2a9c41789fb13b625d473985da902737f44098e151cb13ae62ed86f11cef2dc44bb4e59814e028452380870a0e142425584de9c2b21bc4098e610efa3be454f8a9b1d722a5c34f87131bfa194c05380a50142166470a88530be61efc25e875b0de2268c4f589970d96126c2844e1590263bfc43748139536204c70a49c797e220ba409cef9153e3ae454b871310de37f45498653103a204c4298aa70cba396454789c71ced396672c8e791d833b2c4194e159df22a7c54d8eb9152e1c4c4378a930ca638547848aa71db21df477c8a9f1d722a5c34f87131bfa2a4c32980a7014602843ec89dd138a269c37884bd1be22a3c7608a7b0a0217240a94f098cba1dfc783cd2b105d385677c8a9f1d722a5c3898a93073238545538f058cba3c0e3ed8f0193b2276c4fd8c689c2b0e6477c8a9f1d722a5c389886f1bfa2a4c329806300c21fdc4258ed9089a0e0c3ce88231c2a10b43ed85f507622a3c7608a7a9df33be46fe8c849dff02140438efd8f36398277dc77f15352ef63e3882f177a272a77cc85710dd3bde725882e9deb1cac3f84ef3873e2a0a778c25b0e113bbe4eb8d5593d6355275cc06100ca3ae43284eed989e3bae61d87da9dd316645a54ee78efa20c2772c7371da93b8e35887069daf1c4476a4e65886e10f47324ecb97e21f6a4e3c66d0b1a275c4ec89d513d6276c4fb897f13f6271a75cceb91032204c76b8a9f1bfa2a4c32980a7014201845088a4700ca193425b8ed50a021c4439d84bd14fe0ea47658a8f1dc3163432c8edf8bb638943f04ecb896e166426685f50b9e02fc01086b516f2081c3734e59886e020c030843d150e0d041f9817d1c36031c2fa49c7938e186c419832b02aa10dc1e88e589d733b2c75c4edd84762a0a75cc0a7014a3ae276dc4bd0bb53b5e39b8ed69db31fdc4234ed79bfa0184032864d1dab12dc05380a10a113b4e0a98a7a9da31f6468d85b09d9f1db405380a510ae1cc43df4ecb8eda01840328ecb0d621c7437084b70c993b2e3b680a7014a0214043879b10a63b2a6f8c5990be53006358823b0e461b924b6c96d18020d6a6a8c3ab014e02943b687bf10461c441fd87df1aa2276454189db084624bc6f88a869d9b10f441845ab8036007c2d54ecb8e661efa764c6a10d993b1e44880809d8b359c3ec4ebd8e3a1b826feca9300c20194326860b1d7a37f2761c76d1b5938c605380a50e2238c275eca7b0b8617f4547858d0cb23af44ed898d1abd3b064ec89db131a3afe32c8d5e9d7b029c050897513b2176c25e8dc90a053aee65786949d731db43dd4eb783ca1a5465287e09b430eb46d08a7e9d6b1a6c4c7c991131d38562df85991c2a2a3c53d8eb38cb238f2108c44d042121b61a087d4842321b4032806110a6194432a859b0ffe3a0c04280630572084c10887d497172e2c3aa4eb198762042757c2b907e9367626784988dff1b8437f849890db0d0440e806300c221b421a4877803a05e46f4486d80c2019440e86550ca2166c55183fb0ffe194c42787d50efa215454f87a50f1a202c4f389e910ee21b44d089d71b3a2a6c34e80a501420214523838f0492083c379826b0e260a7411d8a969d5b0ae41f84e918146028434a81e514f618241df8e909d4b)) (q (ReplayFast.packedGroup 6 0x2c027adc05f094a221449ec9d3127924ee4ab89e512751fce3a1860f0fe53d6610282449eaf01340a44f5586160ae27a9c2d9057139ce2ba8e72841b083410583f09d5b1f243e886b51d593d4616c83f09e9f1df44274f4d8cba31a27a5c57916a32d440404f498cba3c1a7a3c4ad0dc13d1610b82949e8719ec4274f418b421f5279dc4bd1e753cfe0ea86989e7b05dc0e94c8d991a04d279dc5750a013ce614f83f89e6f1ce43f64f35909e1df45014f338b1a2bda798c5750a0d3cbe2bf85029e5b12d43704f2b93f620ba664c771199139ae0668e6a9283278c4a04f298d9a1b4c35184a49e4f09841c749a593b626943794f2584ce0e5a791c59b0c7e209469e8f218c620ba40cb8b7f00e53c7e3588f1d89a61c2a78dc9ed131a202c0c6c18d0d293c6633b88329bff1ae46ff4c87990e269278bc44b170d3c5618782b89e27192432380729dff197471e4efd8cc21a642a585da9df301bc038842c9dd3074422b4ee590aa1faa751c7130fb62fac37b4ea186ee0dcc0d080fe9d331ff44008af29d232c5c3ff8ae89ccf00cc3724e6190aa3822703c73f1c0d27264e487c69c4708bc3714cad808632b270ec44d19ad38563ca844f1091383e01780330b9d382e39886e89bef20843df81a51b9f0b842164dbf8b3217fc2e649d9844a27647344dab94de0252651c1cd0bf5125631a8637092a1472446c9e3111927665fc8358934f122428e49758c122c4a4b8c02f03420f224b4c7c71b7e176a4b3ca3119462b6a4a1c02f0066174242fc9431536217c55388130ffa0a84551885d153e194c3c68f1892872a6c42f8dcf154d217e1508aa310ba2a7c54b82110cc6217c485ceef0fb1217e551882b0e22216474c42a1952e08444098653014e028431f8a8b0b0a0a8454d885f0e222ea47308aa70efa198c41789fb13b625a44ba8e0f0b61217e42e8a9f10262a6c108863f151616142ea80a701423b4442f849b0c222246393850891072ea4553485f95360844409863f1516161442e8a9f0fb23b444eb89d913aa126c25184a113d6276c4fb8967121626344b885b310be198c4488aa690bf03440938a9b1486029c05180a1012e28342ed85df0d261a5425e81070156152c0c58503029213243978399128629fc4f28883113a217c02f80e5001a0884207832f06b122463298ba885430844409863f151616142ea885d153e2a5c3298a43012e1c4c34f88910c22049c1508dd113ae27744ea89eb138a27dc4b389a712e216cc3788bc30dee17842ed82ff015619944cbc081021e224c4e188ac8543217454f8a970e260a844b889f713aa1f62150c2110986131425e88130c7e21742ea8653153e22443088a970d3e1c4c54585850ff2290c05380a50142025c5068dd11da2275c4ee89d90936128c4f589c513b6140c4cb89671392269c49785b305422a9c4298741025629fc36683a90eb61eec6d6877d07f61bcc126824b109610dc226846b150e36ac0ee8b4885432a7c54b8dd113b2276c4c689d713d6233426184c5024e198c2ef86930d2a02ac0ee81e30d3e290c04b8a0d0e8215e453f895512ae278c4f2885b111a220c44e800d0102017c072824b043e0cbc15082009bc30cb41ac4cff8b62301c3674891952e2a2c3fc8cff154e1a7c38986eb0b0a175405380a10106018452380871ba23b444ee89d5093627144fb8d51134e25c428086f70bc2137c1248107003a169c247863b112205ec6d3c44d072d33fe38985850cc6374476889d5093627dc6a88cfe96f704a4700487390a23b6242ec81316f618fc545885d153608447678a971b4e21cc440c88117a1369e5bd885d0e7a3bfa439cb7b0e7a21ca5bdcb7b0c12084442e8b7b0baa368e39e8e589b03092437b4d51814e02847114cd786820e5a616c6091dc927d665e85b093d3276c4b4485d8e562174108881300c201944398aa30fd6215432a8aa70b36198c61689f913ea27ac4fb89e91312353c7488a82985b215455386631972360421e86b1150e2686400886c90e7215c3f5485d8422204c329885d0f921f3c3e888730d622a5c1e7873d185a18fc54588711342204c31f8a8b0146028440e87e70292387453d4c2d80c20194616499993b6266242ec06510ba0184616c6090ca921761088813142201943fc863f0e7a3b3c42b8d8d152e1fb45538da310ba1f542d384bb1bee204c10886630c7e2a2c730877d0b0a30b264fc979132227fc4174c2d905e12f467b49a18fda21c41d98a8301c23782439c08700ca38543484211951e21cc54f8603042221cc54f89a110a232124d0c813151e16843298873153e17cc25e85f5020e084431f8a8b0ff22a9c744812114f622443ea869d0d2230b454d87ef0fd6326c3bf83990e222a0c37880e1134207946d38130985b21cc54f8857042122d64ed88b491233c4c5ed848f0c7508465518a8f10e62a7c40985a10ca6018450880650caa17fc5cc85f31d1204844488aa70ffa084407e85cf090e2f6c3ea869109ca30b43f8421190261ff454785a10ca621cc54f85f301060184043806519360ce410887d502f6124c6f44891954617fc7448a7b03ca16844488e93185b2a6c0308a1107660edc54180fd14fe353c2e789ed0936276c7728999152e251634f87151ccd224641585a1010a020c5088a4709b61a445ed80210faa099c4008a8708ae) (q (ReplayFast.packedGroup 6 0x3fb656c865915ad3fae57b865915e93fa62028b549fcf1a8470f4c6d887a31b44f24fe598e22d1a7f1c9d713be2ffc48e8935131e16cc30d86190d461a9434980ad0a922d227f0c58d0bbd3f7e1d4839f157d3f764ea8fdb97de3f6621e883293cb0ff44f24fd59faa3f5e32e866316053f565868659162d3f4e341868500313f462b1856d0a0d3f3e7d984930bed3f365b18aa89f9713cc27c87b89f9330ec6cf4fc7839605f27e2cb1f0e322b427e1ccc900e63f0625c86e69f7f0c3c18982149f7b09943874fbb9b3e2c6a7dcc7270e0d3ede38c8eb69f6b022404686889f67011402085f69f63079434b4faf8ada137a6e2c6a71b893ea67d48fad8eba2c7a7d5c1cb02f53ea669a8b1e9f4f0f3c54b4fa58d423e8e3ae86ca9d232c7c2018d9e9ccf25fc69ac6a10d95317e0188e6694ef023c347468b806200bc1bb46878d1602443434a73811a02243474a6f839e0492535c4ab0a01299e35b870694c7166c2e685cb01f6269c0bd863894bf357c5564a5b8b9e068c2e54a57867e167c3ea4a5382420e42504c01b067e2822527c8bf1011292e037817a948f0114021870e948b270c105838e93b308144ec4a3d87722aaa516c225174128461dc8ab4941303cc502c37706ea27de172824093d7182477a49e5865a0e6c112835893c7182466649db83ca0e9c23849d985b208fa4e9c2231735274638a89d8939f1adc69a4877900221da010ca290041272651289c8938b28f44e249c39472270a4deca411379264650e8990930f28544c34983946a260a4bfca3112fd25f650c897c92f328844bc4963945a258a4e6c7fb18bd0256508809492c328444b0495d941e257201fc02d007d00d650380349253008c49449cb80623a42027c02d009d012604c8048809702640254049806e0122025c0370095025650480948033006404a4017802e025200ac0150129008652f80209393296c01049c594e600824e1ca6f004126f653b80209323294c0104987949600824c1ca6b004125fe533802092fb293c010497994ae00824b1ca6300412586523802092bb2914010408b81160082044c0890041011602280208087010c010403f807e008201ac035004124a65028020811b023401040418082008202fc92900bd0036494800c915f24a4457487f925221fa452c929114902064c3808090cf261c433495b930e25724a7c987129d228e4c388a2910f270c4434869938621a2432c9c310c9254e4e1895a91fb270c47e48d193a62342466c9d31199218e4e9886291af274c46b48ab93a622aa44fc9d3113d21f64e9887c919f2794467494b93ca26f249bc9e5129523ae4f288ea91ab279446a489d93ca22722cbc9e30b2d23a64f188e8914f278c45348f393b623ca49ac9eb1391231e4f588c6918b27ac462419193d6064248ec9eb12fd245e4f58916920f27dc4be42d5926a0b5244cc9351131225649a8894920b24d448e48bb926a22ea242c9910909224e4c88892817b264405e49039322260a480c99112f123264e288c88403271410047c793a21f1a47ac9cf0f8d23ce4e587c691e327343e3459792c2165a468c9630b2d15764a9855c890b24dc2424337920a0cda467c901066d233648183369197241c19b42d591ea0b52464c8f305a9231e47882d48403233c10048c5919a080244cc8d1040106464628190912b232c0c8489391920642445c8c7032102f644c80bc8103225404048879126020202fc88b00bd2216442805e90d3221c02f400d90d20032433c86700192196432800c90c7218c00646ff8d6e1bfa69ac0191a693e863fb87d49cd7032c73548778b5221da42dc02910b53a8e34f8ea292cf1db44b34da38c12368a69fc3431a7d34760528d1c99071a9c64147f387821fca78bc0451e2d3c7e3908f1e9e4b0d0c7924c5f8676317a734c7151cd138c64298e309a6f1ae469b4321813a0c82073c02701cd08a60148228822300e4088410f8072043a128c03b04a1094e01d825284ab00ec12a44c7807a131a264c03d0991129e01584a6972b00ac5ca44a5805612925bbc7f716ed012601280488af3027c2bc404b804a012a072c02701c90f9e3e683e69eb31cdc5fe4e9185b23d62744c6071d1137563968dd49a6700cc69944df808a137a07ec02f01f90406017810081ff00bc07f4103805e040a194c0a5065107ae05181ea809f00fc02741ed814607b25cbc2c3172d2e1e0228b86824b01040924105805e0412123c031048d07a605181e884d7010c13544bb806612ea122c031048909060188240848700c4121423f806208fa4d3c535134d234e74c8e90886300cc218485b8d3e1aa4355800d0452216c4f188d29f3f0d047934f9d83ca0e742354f9b834a19547ccc07108693e5e2b885630f793e563db85650f7d3e4e3c68ddc9f2332bc34c49b7938a26da7c7c2870a053e3602681529f172f7c6e94f8986b224364ed890c9f0f163467b4f858cda2bda4d9c9eb13653e0e25684989f0312d43744f7f9d621f727bec1cb07e53dee2c68af4911b22340404f7985ba0ae27bbc6571eeb15d434c4f7383aa1a6a7b8c41b10153dbe33488329edb037420d835a9113017c4c388889ed719b47b4c58d0bb53d9e3e086ca9ecb0c6414e4f63987225ca7b0c69f15f1249649280809b2b36540064f319e621a6262ccc590fb53d7e57d8f5d8efe) (ReplayFast.packedGroup 6 0x2ef6353877f177940fe0ad903098cf1ac438f870698ab0f547ea8c5515c22c9c56790351655315662a8ae315be2b5c7ef843d18cd3b8e3888f490efe1c7456e4c559dc62ca45868b170b1a0cb456883a30fba275c49a869d207e3152822c9470991410e0d98620a07f1a9c3908b249dc73f547718b09158a0e8c81f89fb18fe1f6c3888717096e410c583503f905e1dfc81f8b069dc73f5477190470d3a1a9c8228acaa08f3f547718fd913f631fc80e869d0d4e2c84822c72118a941062ce84b109313b8e1969041159a2b1c2c68969126a12f44eb89f90fb220bc38886ed0efa3b8c5655041865a410449a858d0b1e16445158a6115222c4c1d187dd13ba27545f78833105e1114221877d0efe1e145888ec70e3a1ac4431870904320ab41248200a083275c4fc901d2081410e3b686b10dc14106417877f164240fe3b6903d8e3a40663588bfa87ab3f541e283d520322b6c58f903d16363f645008875087a0ff47ce8ab50c1a28443f7503d959240d67ee901ca0330f141ea90191faa40d45848b0d158a289c5468a5d15ae0e8c38c901d044a0cb44eb89d5192632545f78359106620bc2038405088a110c350878520771b345a3875f16b140d67ea903515c62afc50d8a5115022b7c56c87190b1a1a843ec8f4913ae275448e893519e62fbc19983350bb6177c41985590372110c1e88ec70c4211f443150359faa0cb43509035162e28ac5308a91158e2c4c11283a30e3240744eb89d5192632545f786cd06b220cc41787850ebe1d842039039888a110c5ad5035865a163470f89d5206a2ca480e8ad0a06f1f441c85035865a1634800501d87461f7280ccfd52032407458b8ac718da2b62818c0e710ca2282817c7250fd9407680e84370b1a40bc5718abf143629445408cb90d4227ec4fc89fd13fe33d4479891d131e176c19983352062218c30c86930c36149c0ad9033a01e2212818c4c3203e2b72807c22307fe0c7c153900ea05f10dc2c6832d0d42387c49a890913f220cc4f28ad0a05b1c44366502b8c1a37ea80ec58d203a2b8c350843d197227ec4ff8cf511e6263c2ef832b020e0e446af8a3ca053057c5aa501d8b1a0cb480e8ad10d42400649a9000a04f3654454810ea047227c442501f8c1232723e3c09f01361a621eac3d515ca287c52a8ac115d62b4c5748ae70b0e19643e38aef07461c643ee8ed113ae27542508bff19e616cc07180db2027247430d90130c311f1e5728ae90b0e1f1c5ff85b301c23fa66748aac8f8f2ba45738659131633a452f43d587aa3fac7f387c71fda3fa4581858520453fa62c3865916122b145138a8d14ba407a7f3cb050cb22c3a3e3cfed065a1f1c58185871fcd1f1e19685850cb21f1c5634a939526006400a801712c50f561ea8fe915f22c6c5178ac914ca2b6c582900787460cb42c287dd13ae27544ef8bff126a33cc7fec98f0bb63fc680286929fd33fa45618af715ea2b5457e858d1ff93fa67f48b09158a289c5468a5d16062b5c1d182250b0e3fc27f4c5851fd22afc56f8ad90e321f644eb89d513be2ffc679898f0bb6401c2ef4fe98b0a3fa4811ca2b14c22a445638b13203f08941d18ff18fba3fdc4eb4fe9865a16147f48acd0d42387c4ea8d269fd316147f88fe89ffb0e8c19687dd1ffa275a1eac3d515f22b6c5828b0f065a161480f8bff123a24d42d985b10c32120c06d8529204540963538b18a047299451786af2043129c006893ea03f161419689731316176c2ef86930d2a06b480f8e1f12ca16cc2d880e101b611d429684a71272229c087501f8d262994517900512ca241c30d861902be1a9c2408a2f0d5e3fea802c4810a9616cc2d880db0a5a40121eac3d515862bdc57a8ad5203b163480e43d587aa2c0c56b8587065a3f9e8058fe712c9402e2d980e119d22ac21eac58507aa2b1c80e8ad887ab161480f8abf1436294454086a107aa2ffc48e89350b6616c430d861906660cd425184a102b62d5c805889b0bb60394719ccf303ca38ca1eaca8114a2286c2c289731316176c2ef86930d2a152c0d6902112ca25ac60589070c3618640ad815f08fa149c47a8333079a0f546ca8863168e221418d8223201d40862d981291556183c51e87eea03f16143eb832d1fd21a8447a8c0b0b0a16cc0708ce91551407619687c78d421f1a803c91d186216cc30c85b10d261a540c580ab08fa14a404f803d2016401c55f901b865a24d280ccb0d158a31b456b501793f61a844795015920e2e246a28754a027176c2ef9007036624d40b0832f2023218c460500f8ec22322806c3b90fd9402e6499007126a0ccc4318ffb110a402638a876113a5401e34f86a51ff54016253893912822d5c35584c8a00724044ff8fd8a00327e47ec4fff926a27e27f4c5871ffe25cc4c585db0bbe1a4c62e839b013e152c01e82250b0e400435186a51ff225944b789071226186c30c8de102b6057c2938fe89ff31a94351869f007a380406d8ff8a003161c19687c78f8e244c4f24fff8b0e0cb47fec6a112693fee01e85511ff3132400689469fef0cb45ff8c95126a0d746f086a30d4a038c06d840516ae35bc7fac4a30b613fce35389349fe30cb41d18719044a1f746918ed113ae27544ef84a309422ffc64a893519e6263c70083590d4a176c34980e301b6101401e809f16a93fbe49a869f160d))))) (q (q (q (ReplayFast.packedGroup 6 0x161c32e88f30c3618640ad82d582be057424189f9123a28046a286af0a1a14443a58d9516ae35bc5a3840504420c6c16a4a11942219746e54a119422372e57b8dcb161e31263018c489cdf16242c58b569b970cb4350822513f627e449a8603121a26643f587ef0e220e6436785af06b928466368a0110ea27e448e891713f62434196843d07fa0e6c7ce83d708d22f2c04e8a110c0e2abc52485871a8928463f587ef0e622842129cac70cba2b0c2c38a4d142e29f41968fd913f627e44798917123a41f43578d450c3618640ad815f02ba14342888863110a3b1c202844307ad080610083d51eb6094c56d8ad90cba2afc7048adf0e321f6438c86a11502294450d85ad13ae27546498bef106620bc22284430f0a3b1c49e8dcb0016086c36686cf0ebe12926e5c91d11b21f1419a83d11b96218a46cd07d126a23162ca88628b2f10f41d48ec084a73d6c10083d50b2e2b2453f8ac704a61c448418acd0e262b2c2fe88b9179241ac0e786b70d721a34840897c84a719741298acd0bfe1fbc4628c9d159523161cc85ff0d42293450b832d0b321dfc5de882f0b2a164c4fd89f91402392482d88751b8a087c6ca88d9073209441dc82f107fa3f32129ca4d142e29f47848f490fb239bc3c388db04a6275c350832d126a41f42ca8863043e0ab44624e6f8cba3d243ec87870f0a27547638bef088a20ca2cbcf5b04020f5419685990b2e39bc32b865d161e2c4c35082250bfe420c2f987ef0e2212f41cc905b1346378c842c8b91621420e2ff87ea9cdf165c6368e6e9fbb2a645348b5a9cdf39bc58d4597865a16b42ea83a31fba19745878a2b15221a8411287190fb6275c6498c95126a1b34367835906ba02c43af876108f2101c2cb8d6e9fbb17f47ee87110e321c5c74b8b1911722f2483581cf0d6e1ae4346897f21033f4408a804e9fbb0e8c7ee87da9eb708041ea8b1715c63d6c7378b28a0ff276c1dc8abca0b7324c64a86cf1cda0d727adc32d163e2b441128aa5147e16b47e283a30fb6275c6498c9506b2101c20286a120fa1b34367875f1eb53ff62cc860110df046c2fa4201a0b6195c7fe83d5040219745638ad916260e8c45c85fd16221c5c3bf86a70fb627745b8886e8403416c32b8ffd07aa2ca451f8a75154a2b4458b8ae30746196c32f88b9164a1c5c3ed89d70402277283ec6ad0b2624d2100cb71065a1a9c49a85950b26418c37987831d8e218c15682190401418e126824b1691416e7fe83d50b32416c5948ad115c60e8c1969063164a1c5c3ed89d7192a12dc2fe85cf01a241ee1fe835aa0f315d43dd5077938e1f6a82dcffd07aa416c5708acf164e0e8c8318b230e2e3c0a831c6b10e4241aa82dd06320b541d625e8e7aa0e327ec63f9072a0c7418c63489fb140224347248c7f10ea41cc566843d07fa41c41cd846904f23782839cfdf0fb941c61fe843d159a0e6c2348de120df09bc6e250638e6610f441989fb1402243463f887520c61ac48378d7b042e2cca837c3fd159a0e6c3b68de1042e1b8a831c3fd16422b2c831839f20db35ec13c8468a0d722e45e48cb50ae2073c34650698dca1b84833c2e7047d41963b687b4a0c72c8456583a30fb5418608d8390a0bf101482ec22106b1401e4a089389ffb0f5462ac5ff189123262ca859302ba2d221eac3d518aa2322771c58513f627fc4f48cf51ffa23ca464c6bd1faa23247718b29147e29d45688b0d1602401c5714ee391923f547718b09158a40d456b4ee391923f54771905b957e2b7c7ec89fb1fe331fc1d487dc9dc73f544648ee31fe20cb457b8ac7162616141d18bbd0fba2c444ea86b119e62fbc2ed882f097a1df43834ff1865a1af47ec858d13f627fc4f48cf518fe23cc4c785db007a416c3ee83a31586285c7f8505b807a2bf451b8ff09a0334044ea4ee3a0b62b7c7718ad8a0b70cb482d871115ee2c4c2c287d913ae275449a8cf317de176c41786ef0e3a2c4282dc32d0e221af47ec858d13f627fc4f48cf518fe23cc4c785db0bbe1f6401e8c5d1fe22bf2464cfd511922c345808b1715c61614196873720b61a9c4b489351c3e12f44b9898b12ca177c34986950b6616c42ba8129093613fc3078abca0b70cb45868b010b0a28fc3f683b9157a0384700896519e6241c70f85db0bbe186435686af02163fea82cc9191302400e6a283d691933f548018af5158a289c5468a5d16062b5c2c3832d0e6e2ef45838fd913f627e44fe89e911e624742d985b10d5a1abc6a2861901c6036c24d8b570a1a1d2c6868d6f042e101418f88c8a0071af47ea873720062b5456c85851fb227ec4fc89ff13d233d448e898f0b6616c42ed85df0c32186c34a80ab08ea14340ad8129094e0394452893ea0073f54801832d15ee16145de8b110fda0e641dc8ab301c23f644fd89e9121a16d41ae849b042e3432801c32d1faa16345de9002a0ab069432650039faa400c35e90550fda0e642c6832d0fae176c2ef803d097a3174633877d105e27ec500890d11e621d4240843d07fa11ac6f0835b1f3a07740fb80ab204d415e43288aca0ab16345198fd919ee00f41968afb1fb227ec4ff89e911e6263c7f84c5587aa413c62a505399723e74828c8751401413e39b8bc4a09b27ec4fc8a01121a245c43a904b86b60f647ce846b030e02b40d5904982c6039c823c89f1181) (ReplayFast.packedGroup 6 0x181c64e50b3878a1fe43be88231042191421682e10e7a1eda18dc07f04de35e418d509d8c063272137c26f044a1fe41e28fd90cae198c85890a7213942c6030806310ba42be2168824a14f1db48538b050b423c8432283c8a13b1fe41e2882310423be4322842d0ff2208c17088210c8a0fec41686630cae08943be83c5215e32544968f9d213942be3fc882305c2208432283fb044a1df419683c506b6038484ed09d215b1cc43db509d960a285c55a426f84de111484e50a78eda28c2137c613214e199c1374d439a863b344fd8d79921a35e26a1cd431d9942ae1c790a9849237126a1c07f2152199c334826f887a27ec4869097044a184c1378a0110ea0ff4235809b1a861db4532426f93f6243484b89f9122e08943fc832d0c260f14411882107f62174322835b07b210b406d816300d231c4500887513f6392410b846b08d2026c18e826f04f22d1c6e28a6514d21ac438f8b90a15320bc5008875215211147f250a98c2601fc41790a793f627e448b8a0110ea427a852c40510c5428e3018508a13f243484b832d179610f41fe8c6d1f3a37841ad83d90432036c0b188c1080a218c5248a6509070ee439887ec880b162435688f280ff10143318ac500fe0e64241407f94fe286420286570cc62b142d08f210c8a190c19683c500fe20b41fe8a1715523c260708f9d19320d6a50bc5a10ff2181c2fa85f3023204540bd863b0ace123c28e407f94fe286420286570cc62b142d08f2116be0b043348a4d14fa184c21e807f106110165268a1714fa0cb4202843d07fa20cc4fd89f9140233d448b887507b20f5c7ce82fb1552426c1cc90a30fde181c562858511e6176c2ef81ff0ab21204784509b940221d44fc891713f624341fe843d149a29f43098de11fca426c03f4405880a111441789f9122e27ec67a909f21470e6419683fd073a0f6455481b30fde181c56290a18b0a177a84fc405088a20bc84eca0110ea3f961fe8cfd83ba11aa202c82f13f2245c1968cfd080a0a9c7f2509b880a0cb41628fe5887a0f5a67ec82f1fca1c4467e8a4d14fa184c03fc9fb121a425c500887513f2245c196843d07fa350c23483d906b601fc47ec0ad02c6230c47e8320a13316144794fe59fca0e641ce8cf115513f9641789fb121a425c7f28d78a12f0cb4203909581c60d6a7f2c9f9122e27ec4868999142e29f41968613087a0ff41ad83d907ae036c0f981631182230c46b88691b5e08a26a1ca0110ea27e448b89fb121a0cb421e83fd07b20f5c1ad8469015a058c1778fe487ab08041ea8d431e462caa849c019002a010a848c35b03120f62847c7550a561d62791cf23164d419e37286e10406419a791cacf0c263c8a846c4b70ba1421e35890178e3a1b8a791c3a3154229c457f843d209232e441888331616156c32b866920961f6c38b88b91645350e1e287f91e4629045538b010b3618fc41288211e420ba46a1842c9e473c8c80b8afca09b1a843af8754a0771a843c3903aa02f2b0c1d18a591512405c33486670fba412e4eb89e1192a245c43a832d087a0ff48264f23a0960e6c3fc863f104a2084174859b12860f148438fd90cae3c8c69e863100ca021c59689a70ba12e9e1128719174e3782845c2250da5421e3099048a0972b34838863f0b36250c53f8f210cae3f621eac2010c260f5457f8acf1656412c3318b0b0bfe420c84387311639421e3f7843d13ca0ff464a892d1f3a0ee455d504b959e0e6c7ec9049940221d44fc891713f62434196843d07fa412a1eac3c507aa2a9c1298b0087ab0f548248ac298e70bec639504d86b60f642348f9d08d602b40c3831d01ce227c7635049a02e198c7048af49e431fe441288211e4218d280bc32d0c2610f41fe839b209a20ca7f1c0ad20910f561e283d504a5350e0cb81a10c7217445bfc569134d0f563fc863f104a208417483c500c210b2129c7f90c7e209441082e90b36250c7918253034201cc5bf863901823eaa129c59b0c7e18242e6420187aa08041298ae315aa2afc50d8a5115022b8456c901715be3f8c56d90870fb21f743888717075a2b7455586b109aa1db46a18dff0dc6208c172823ea10f2b5456c85870cba275c4ea891d17de186c30c8833105e0f443a789349fc7161c32e87190fb2275c4ea891d17de186c419815d08860f447f1501795aa2b6480b8c4915b5405e32e8a511436405c7ec83350666161c4fd89f913fe27a448e898f0b62186434984a1094615245ab905b92aa15e280bc65d1fb2161c80b50358e423432602c90514010c6e4fd8fd884a70cb410083d504a628fc53a8aa515a22cac5808b170b0e0c6c59483a30fba275c5ff8c95126a16c434e8c05163e35ec24d82170eda1b9a602c2251fed0c6e580858715a20c6c6248b1e86370cb41128c051d822af2129c32d04020f54129831b074640d432e86690cce2bdc5158a6115221f744eb89d517fe32545f7905b1d8e421c49a85b10b6611ec06d886303ee35ea844c3a320bf0cb482f508795ee298451585890b16218c10c8d7aa1030d74835c7c10b5e1b3a81ad03504a50c6e18d8fd90cba3824589505b88863f363c388309eb708641108db89e132d1c0598d949d83181c6fd4dcb980616e26a2c9e90b6130161d08a1181c230146b044838c061fba18dc9f9123a27ec1968a1115fa28dc5368a9d1626)) (q (ReplayFast.packedGroup 6 0x27b463f8253159a43243ee42538c26094a83cc32d212e0d6c06d816284a737044f6890d13d20cb4204889704a60e8c5368a9d168e31c46da816301c60d7c2d98219213d36d62c580db0b65094e6e089ed13d2225c4f8898f13ce2fbc63f890d065a10243ee8de1212e417c1ad8a6d153a086406d825298c719d46314d058ab2176a67bc67519ee331a50bca5d151a094a4b3ca791492094e82b82018cce36d203fc3c5040201fc5718abf143a2a0c57087f9142e2b542cd863f04a63c84412882115be195c2cb871912cd285e5708abf214e2b7c21e8a1715b634141cc83a719e22aaa682d0e1106627fc4c78d0515ae3b046fbcd5f155534162c290dd21c220cc4fd8999140221d44ff898f13f226cc1e290e30efa341410d82230ff22a0c50e8df7104620845af869305c241e26fbc999150229445418a1b143a1d6c1e481850d4236bc36588f31ade12846fb50e399ea16142ed89e913321fe45408a5114360f14682821b0446438c41183fb08d611a4349899b03ba078c18e854b21cb128c5ad50e393322a045288a83143628743ad83c9030a1a846d787531ade1b2c47984771bef0cd45ab4d058ff237dc68288209bef1fe45418a1d0c8a1a4c1e4857510461cf46fb50e18cc6382456b50df81be04da86ec71515ba382464e8ad70c1e198c65c8aab13fe436e0f290ad931e1a5250bca83143a0f1485a83fb21ba285c4198a0110ea11ac0f290da942f2a0c50e90b51df20fec32b866315ae168450b8f2115562d7c40f81e505c211ac4958bef10621df485650dd874e436e2418aaa942f16847908645142d42d63fc882510461de45af50a795c22a045288a1b157e10f485387190fb2275c4ee89d513c22ffc6268bef10ea20c44198cb90ab6195c3348ad70b423f7c85a821b0446036418e846f214a43560f28aaa81b322345a3909f1c8a16c425184a11ade03646ca50b597fe324c5408a51143642f45a390a515560794235840107fe42d406b906b21a942de3938cb4a14f1fe45418a1d15b63f7c3ee89d517de20c44198cb90efa195c853882310422d7c17090b6a1b3088c86bc88d168e435c84f8e44a1af037c06b8d6f093a365286ad0d31c3e1b3c1998860a1a71a943518d949a0b1d6c76443d58cc6428203fc32d04020f5403f8acf1656341455d83a1087a3602868cd61213f16242c58d94a0af22347638863093a35ba682cacf20ae0e8c6828b26a0af2b3c3099057164e10f47608b0b0cc632e44fd89f91402245c43a8fe5213d433e32b90cd8b42181c4375057954229c43ee89d7192a10f423dc47b1af501fe1ea807f040112fe07180db1ade22145ab887d0496012413f407f80fe2b441cd84be9b030ff47844ce98b0a2c3225fcad1097e2ca41968e09161a33a455e80e107fa0d6c4888c0b1c0133a656884bf19d22ca225fcaa514ea28fc196861307461f744eb89e117fe325448b8875212e417c1fe8d7b06b6086406d90c5097e3f940b183d8897f0e8c3ee89d7192a0cb45528a75147e0ff41ad80e101b635ec10c905f212e27546798439087636048578b0d0cc216142ef85db021e12fc82b50c59182230c431849d10d136062d083a30fba275c64a832d0ff20ff41ad80e1157a27745b88437023631ec3028b250bee1c5c25e84cd04de1f541cb869d1b0109be1a18345137901fe03f826f218a3f7c56650cb823631ea864c3a5218f2aa432b866321622b12862c39b04dd31ee3028c7aa1871dfc59050c184ce137484950bf8132027414050bd85ea0bfc13e50af8fba275c5ff90ae88f71f744ea8bef1066199c334883113ae325484b891717fe0864014832d1d1242f42c485b108f624d285ec86510c6230c763816305f60f7a85ac88d1ade128c2dc50af911a3b1c6b7849d1d12218a7fbcc9519260cb4112871921023fda744c58b01b6391224ec589093a16c2137c07f04de3a2433186570ff20cb421e83fd1e1242d43ad90af174e27944e88ab91612242459085a102362f542fd83d909b613740aa87731bd142be1e290aea17731fc48c50af8ff2429c0308063042242ba85ac32d087a0ff4784861300fe09bc6bc88310efa3a243318657216a37844898c9513c224b423483190fba2ae458487bb0b42046c60c50b58c2601fc1378e890cd2199c331843d1af220c432b87f9078a208c41086451b9e0cb421e83fd1e1242ec48989e10fba42d455c50bb865a10f41fe8f090c26425c1ad80db216a42e655c8a7914921f744eb891707b231cc1eb50b5844a1df485a891313c21f7458d90b78e661eda85ac2250efa0ff421e832d0c26425c1ad80db216a246449783d907ae11ac0b182fb0136230c4438a650efe1edc38e8a68a16b31fc3ee90b3961242c62d090a58236426e30285f4a01716c434e849b0dcd3a263098d791fb136d62a786929af327ec4869097065a2f2c500887513f2245c63f843d07fa3f9423483d907ae37841ad827903e6036c3ec816314da4294460426f865a184c53e8a4d159a10f41fe909b0fba20c441989d70cd2199c64a8917212e0d6c1ec83d701b631ca03fc07f073609ba6a1ca7b1d122a3a18dcdb5029109be03f8d4304de1fe419683c521620c6c32b8663105a42cc6bc8919125e42d441283fb1bc20f644888155181618d42c185a1201542d6853875b065a19141fe8f9d13a20f245148a15146a) (q (ReplayFast.packedGroup 6 0x2c4c3318b09078a412a791cc152056197458a85ad1e4540ae331865d0cae30541e2902b158e2b14825c5fd228d40ae81583a50fba275c33386690cba30542d6843d22922984548904aa293245c32b832d0ff218fc69e81551c85451e2cd87f90c7e172c2e68d3d0c62450e0ca80c102f645062448535228140ae8158c14a283024428e51339ffa2aca815d133013e026c8158a7ca267198c32b9133158a3ff455451338cc6195c8998a491ffa2972899c3a3203a199c33485ad209544c61128719207542ce3908cb498e70cb41ad83d907ae036c0db8c72982b30547ec847b8cba29845488ac715ee2c4c21e83a3203a275c64a847a982b30548598fd8a18f08641ae50b3865a42cc5668ac320f70e946ae80e113ae325483d50b38cce19a41d090b31512296457e904b1ab942e619684071af942ce1d0843d1b030cb46c050a7813e026c04c869b026e22d44c64c15982a431c7ec4c159fb2195c3318c15155e42c457a4c15887a20c460a809f01362a74815c69b194a407260ac6630cae305463f901d205530563318657182a102c815d0b31571305633386690c260cb460a8ab907463a241fe90b8982b24bc48c86630cce19a4309832d07fa0e6c23483d9063a30545368b4718e2058c83c8c031b6930563098e89203a058c4eb89dd118632545b888871bc200ec52e82791b8a44c4534440b87461f745b9909680ff0e8c60a4005800a01fc57190a7081644cc500887515aa40ac55591411d4944ce002807f15c6102c8538ad522662aac62789f310ea450c7ec51458ed2274a8a1c66315ae17fc3f79141873244fe21e912ea267429c8158ad4881701fc89b840a98ab0eb43ee440b800a2b7c03f8ae3214e2b545408a5114362afc89983ad0fba275c4ef8c7f1872263c62a8f1b0815110e39986e2881720cc22184451016201c3498201081614bc5ad4ec187ae0f6c19a816298ab198c56b86670cd2195c55f83ad0fba275c61c8a8114a2286c405880708161034760883118aa1e2c45c8adc9d83199c3348a8114a2286c76051339556429c56a91331fb144f63b28808a2770d0c1c851398e221c6438b8adb20322b72899c6570cc63ff456b50a7a14e2b6432e8587226627ec4fc8c39123a201c405861b0c320f343a588f2a26736ec56c50cfa26e36ea853cabf214e0e9c8998aab15be10f4867913793f244d661c8c4ea19f32e441990cf15ad44ce7ef90a6a263168486550a7a14e2b7c21e8c4f13ce27cc5f78875197220cc56b8657219a2aac897c4031bd944b654180150032005c4c850a79502294450d87dd13ae27544ef8c3917de263c40588070402102c20690a7106220cc334878718a944a63ae8adaa14f2a045288a1b088a3b062218c55968e1d8c5ac400580fe00148538c54825304a434a4c5595a23b04580912915a23b045808dc113e2263c4f68c7f121a28b458f87dd16523154815911d9abe2af262acc551fa9429e002807f214e44727edcfdb13cd429e1cd90a6a23b2b1c21e8252a20f12dc68650a7800a01fc21e8253220e1f745898253152229843a890a720562acc889911ca25716642e75125833e054a853c32d081210f41298a6115222bdc6e089e717aa2fbc1eb8831106631d417d8669214d094e32e911c800b094c0028ad116024494894c3a307422ca48158abca24f06cc0598162a24b094c0028b010b362b44196807f081244245948dc113da24341ad8a2d163e0344580860921dd448e34f87150d9d44866388162a237243448c400584a6184c03f843d000a2b0c88d83991fbe3a94566511f802e25f287fd0ff1551446e88d911d906644144fc511b8ea2293453e832d081219a43338dc113da279c4868bd517de0d6c1ec83d7106202b463940058736001287dc0ad01cd424600b89c291a343ec55c4005800a1d46196840921210016309832d081237044f689e7116a24345ea8bef06b60f641eb8cb9106220cc056866902c6230444f88ab01ce04443a888f311a20014889809b013204d288cc5790d31445e3ee8a6ca1233dc44f689e7121a2f5484851159ee222fc7b651138cce19a419684091b8227b44f3890d17aa2fbc1ad83d907ae20c4888c0d518e5443e81180e6a21b4124419510b874644263ee910793ae441661c8dc0a20742b44f851018bc6176c05b810ea1ff195c3318ffd158943f605585910bbd43ee32b86631ffa2c2287cc785111943de2ff860d156143d60138025000204ca879caaf219a2bd2878c4b70dd143be25b85cea1db046c0a750eb9222322c09950e99bc2417c10c8b54a1cf164405985dea11312c42e54c15982a4222129c07f04a62b44760c39b1d81438e0d786949d8337044f68c7f121a27a419684090fba37841ad8a2d1652085c0708b1f157a3b04586858513364386479849b0d3a437639b86e484a701fc21e8252a1930cb44f689e711e62f543a883d6a14f102444388c31b82259e19689ed13ce24345ea907907b1094e19684091b82279c5ea8bef07b20f5c418883305f6094c6e089e717de20cc3338669106210241968bd507ae0bec1ec89f1131e27b448689e90c26225c6da896714fa29344438b471186058c071835f0b6607cc84f49678736259a50bc0e306bd259e4f48db5106619a432b883105f632e4486832d1bc2425c82f835b043203844b390cd142d094e33386691b82) (ReplayFast.packedGroup 6 0x40645808dc113da0cb42048ad122e62af45d082170816195c6df89e9065a43842d8440b947e2b445d082191b8227b44f49097154a417c53a8409065a0d6c06d90c513e621d48b58ff703ba102c4f3890713da27a418e846120ae259c2a485870c314066204832d06b603445d0821715a2442c4728b28a0173a2c34d4ff7a2063702472c6090e6e12dc47286e480ff0b540028b2b10ae01fa7adc49b21b936fe2c28587161a433458b440b88162b422bbc1e501cd110e43a89da8817276c83f8751157901fe16a8ad1154a29d451f8b29074636fc580901d13ae01fc7fb8b1e80ff0b545958ad1165236fc80e89d7192a2ffc58089d5065a01fc32b876d07fa35ec8b98217157a3d6c3b682171602160c2c28b0d08861acc35a89bd022a426a03fc2d515a22ca480e89df131e275c48b8c9517fe27545808a3f065a0e8c1fe835b01b6102c552807f14ea35ec10c90c5042e1db434a869303ba15dc7add00b1c3d15de6bd821907fa102c03f83a3065a161c7ad90790aee0f6421c90ae9e47161c2d84dbf85aa2b4459483a316560ff45d38b1f0eda40644eb89df13c2325464588751b7e195c8188abd1ffa2af432b83c51e463f52818c3fd065a2b4459483a306b603446bd821914ea28fc09381e51f3a276c06a83c3086e10ec13b8135020e40c42ea8111072222a413784731b2940c68ba8fd50c7e42326dfc2d515a22ca41d18b2b07fa2e9c58f876d2032275c64a85ad14ea28fc71e8abd21e636fc58b9031161940663ed87110e2e40645924dbf8c0216645688b2907460ff45d38b1f065a36fc1ad503187fa0e8c1968d270b1a275c4ea8e1f192a24746798d7b06b6456c2ed821921fa120481850f387fa0e8c1968abd1a4e275c64a835b01a243ca886c1e30d2943fe25b90c8a1e7182c81350c98b3217f42e550278b3618fc2e64fe38bfa17326dfc0d121dd1d463078ccc85ab0b546df87511fc62b0c6e089e717de10f4129883319722b1c32b90269fc71d446df82d5087a094c7f1883321fe41261ce912f220a24b27f1c5ad081227e48248c3907320e74554860d0fe21cc46cf8ac88ea336fc20482d5065a1d4421e82531fc643cc6e089e717aa2fbc1ec8833197231d441881b70cae4322879cfe304a60e6c8248833214f32e432b90a69fc7102419691150742094c7f1910ca1934584879832d13ce2f541eb82fb07b227b4486916d110e2d1c46190c90b16427c0b18219142d44568b99113917e37027f1c3a11fc60cb488a825314b2444a8b9c3a11a9945865308a49219a2972879ca9114f2433454650a7a1e62bda7f1ca8901c2429a3a8cdbf08120cb42d691610cba19a421e917307361d446e089ed13ce24345ea835b1fc60f628b9d1731b8145d62cc859b1fa945ce1d0917193e621d489751618b5a10f41299161106545be2c785daa2db009c014835ea2d737047458692a2d31d9c3b48b589b7f0b540028dbf10ae2b3a813cac51b0243345544d81873a36020ffccf5065a16142ed90e7214223cc24081b303fe409a6f0c58d126936fe16a80051bc2215c57f843d0736360455d91690cba36fc58a5169873610f46c08abb147629c41968c6d10662c743988ee316160ee48b3c6070fe1454e08390a0a2a316142ed51118e5632d2801c9f9122e247480150f78c1e3bd2838c6031695378619685ad20e244445388a3b162a197421e83fd073620cc4fd89f91402243448b88751bc20d6c1ec915f0432056c0af90f6a297241c4c4511185aa215c00250f781ce226c83e8b56a0e316b4309843d21ee45844198cb90cae2c2c83888330cd231d44188aa114e2184c19683a107fa457c8a5892f125a243448b90b906b644441eb50f7887a0b548a986130b5a0f148b090f6a2773eac31c50f78c7e1fe42cd88331972195c87b86311a7a17342e5902b01ee03b424483b922a205ec01081c9038e44ea8a9c63f0ff2184c2d69161229620cc0aa86571a7936fe32b86631b7d41c67fe8aba9b7f43345854c3f8bfe2e646f881210bfe166c6df85cb205603f4243863300de30fa6bcd1530c610b5600282d5182b201442c48a38efe2b2a16acc1520e22b341cd82d488f7161c5de42d5914630548388afd153a29b451b8acd13f224744fd890d065a425c6bc847b1626161c49a861905aa186a6bccc15114641c457e8acd0c2635e2837c5851779412e2d483450fa9228e1e2906f0cae197433188a3164e2c4c8258b08a0df30544518acd164e459c590839b140221d44fd8e49121a10f41fe84691bc209e48375167959a27ec48683fd073631b46f08b1b042e459638e86b10eda1b8a8b1c6a11635457e21e906d87fa3e72451cc1513f631fc8af8d5d0b5a41b45638a0110ea27e448b89fb121a0cb47ef843d07fa35ec1ec83d708d20d6c164815b02be0bbc19080e7114623fa836cc1513f631fc5008875121a0e8c3ed83a3087a0ff4836515f982a457c2d68613159a45861cd9048a2bf27ec63f8d26a2a318fc2cd86010b9a03b407b85cb0ff245447fe515d8d5a24d28adc15b0c35305660a8fd8a2b3043c2f250b38d6242ca8abc77f164545560e580cea2631e148985153839618e28a8c6791f56453e4d38638a29b09a4387514784c60e3a815c195018203f2791c60b228d305660a8f2320562c9a8a5c32d07fa3e741ec9149922e24b2815c6570cba)))) (q (q (ReplayFast.packedGroup 6 0xbdc2a88529168e3b1c49b88d90a2947ce0098011001e07fc4e187d118be28c4389832b006600b44788b711aea1bc28f8c37d10911b0661c880717fe24d436085b0a3df004c008800f03fe47463ee89c28637004c008800f067226448e889c90636475452051e18eba28c28eac0130022003c8eb80130022003c0ff89c3073e0ff421e87dd13ae275461c8bef101620cc8ea89c4863747bc22a91e1067200bc0078013002207fc4e189910f9a019c0168793108e195c341867f239e28a44b1858d1a4e38f44ea831b142947be017800f002600440ff89c30f9a00b4424884b0f2a1e4c32b8095038a073c0a491ed9c7a261a8e8c0130022003c19c899123a20ff48eb48298e32089441451d18022003c0098339132207fc4e1839f065647448b08986a3a300440078013067226448f68a4103fe270c1cf87cd00ce00bc01691ef23e200848f98149239e47440f451f38f9a17ac08c8c2b108d47c60098011001e07fc4e187cd00ce00bc01687dd13aa2784679887523e2052408390a10cae0e2442551f18f9a07542358437239e212a8f7c0130022003c0ff89c30f9a00bc016814f020e43b451487dd071227544258cf30cae42828f6c341144247ae21e80130022003c0ff89c3073e0cac5078a0700461f744eb89d513c22ffc64a891717de21d41ad8359212e0f5c1ec8831106631d423480db03e60b2417d81b720ad47a608381d5029147563e98033005e004c008800f0ba218fc32e8962a1bb42845144c2b8f2a43720ffc1ff23c90d8e35186a516ad07fe0078011002647ac4e2885703fe30ac0078011002647ac4e281ff0f9a180c39b87430e561fbc518897d130608948ea899f1cd21d6c1b18822a3ab0e640ff91d5144a0cac48991e906b947ae39e91eaa1db00bc01690eca3d707fc8f5839917f947ae3e88c5f146207fc8ea8a250c061fc48f591e981c247a28f5c32b0026004400783b712fa08941ae890d13da0d046e08a20949f293c1ad51d7868225e21b1c36300d2019c8eb51e9877228528f3c37d109507060a9814f038207a20ffd1e7001e004400981ff138a215c71051e79452003c008801303fe27143e9894310ae28942c2839906561f440098011001e0ee44c38c850fd2317c5188339132228441db822512f9479619c8a1ca3c71f441bf87e90e1547862298094870f0e1c38750dd8f2602520ffc1ff0fa6019c03588050caa250e3048e0e83ff28a43e980130022003c4a18a250b0a07fc4e28341144200440078013067226445128c4f13da27a44868d61142a0ee486e8a3113ca28643078cc0a3bf038c8eec4a309422d5286ec7d1006600c486e51d99c3e279a7fcc54b1ff107fe51491d91482198c3e98943144a0cac50380130022008c00783390682264451083fd087a32e46c089fb13f2245c1eb81ff07b1476e2b48638a3b31f34034806710a2209419c91d7868210b28eac7d30bfe383a8e9c603004147460e1884aa39f07140f448118ed210544084ec9844e3b228e6c0f906e9472e037806d0ef547261fd83789cef178473b86f6a38f1cf428451c58922158426f51c3898613145a451c1885210ac0394b9d90462084214842b1739345641188210dc6069468a51bf8b0e35828dec8f3237727b440451b9890e137a8dbc58d11e546d625e8504a36706641fb51b187e60b6c1fc51af85ee07e415751ad96ce0fdc1868f78a35708ec37151a988260e6c11291a4a34f105c0ef8470a34b266448691a38d9a46863e18358a33f1ffc22683f0a33b14a425250f3a1e61b2a8cdc6a5065e23ca5a9c21f16a5106620c876910114666352832f1269465e1d9838ea32b00f45ac918ca32710248c8c35b180616ca8c7c6830f2e213a8c6c557231706f45a34c578b9a173c0d28c56a3131c643ed5187896643228c2c01700320102338c671198d460e1d18ba6a30300bc01985d2a2ff126c2e5517d89723af28bdc671105d45e62c3861aa2ef02fc07e516d93ae1f6a8b0c0e11aba2dce5b9835aa28f16142ef90eb9c4a1f7262ec027004a31745e590eb142544e645d897aa26f279c4838618a22b057c0ad80e6a217302c47a4d4d873a3532881c585158543ce5b488f0a1c300dc01d8a65044a09fa623c777188d435e85f8225152943164cc86cca0ff00f401c85e0942f017c4af440b865a101c50b407f93ca2c3a002c07f15c6102c00290790cae19743318ad915ae168421e91370c0620c42f984d512cd41e621e91371065417e1d3913e84eb11ac13a846c881b103440550318686451a5bdccf513d22dec85040058816201442c8004881701fc0028ae110ae102a80cc33507b136fe1d381e508dd102e03f8adf1fbe01fc56f8ae30fba27545f7840b155610f44198cb90cae197456b90b115b1102e03f8adf15c2102c56a87dd13c221d44ea8bef13ae245c5ff8ae31502294450d8abf087a3bfc0f28def106631d4237840107fe19a418e90d7168e001c1998c7102c60ab41ef4a2d8d56092c379440b80fe2b7c55f840b15b61c6403f8ae3157e3f7c21e85970fb6195c33189d515ae2fbc45c883112cf1dfc56e440b80fe2b7c7ef807f15c62afc0028adf081618fc40c8ad9227219742cb440b95be2f7c25b90c915ae10f465c407f85aa2b4403f839b08151186745869688172b442058b1f145a244c4f98e908817444c568910b1652) (ReplayFast.packedGroup 6 0x3c009868b132200bc016924b0c0228a469389d713aa30e4679813d0292041c0e18963249f480492641c38b1a19642ef413d83fe019c09e81e903860e42925c067005e00b40e0523f802600440078399247e272492589c30d160e7c4c8524b8732004c008800f0d162644928924580ce00bc016860d038148fe91f89ed19ea31fc9258a3924ae491492a924ea4af0044007801307321a2c4c89251873a261a876c60721d94916008800f00260e64345899100ce00bc016839b143249149285255873207fc1c881070236494e1ea8a28a4a300b4018873f0531493e5208011001e004c1cc868b13220e6c1ce8a19142a21543f95245871a05240e181e8a47f0044007801307321a2c4c8923f073625f291fd24514721d0c1cc923ea49b36144e2468b83fe1a2a91fc1ff00260044007868b0fda264442b923ea4970e6405d8a31005a00c46e88a35249628641308dc90531492e05d86c7146149161cc81ff005e00c492252478b0a1782922c39f24830ddc50e41af835e06c4419523b8ad614726cdc84f0f4a212a05dc033006202ec51c8d9b0eda382a908c31104d548160f280e10261366e9028a41001e004400989c5017628e46cd899103fe01a403380330062382c39884350eb61b946868b4d0d3a1f244c189ef13ce1dfc4db8bef1d9a1d54418921112f1481605d8a3900d200cc01888550e621fb43728d0d076e1f24922845308aa0ca404a8c2b1f2e2e126cdc1ff005e00c46cd51f5901240d661c892c817702ec51a8031006640d28f7c249072d02ee0098011001e48144be91ef23ea07fc019802f006202ec373875b0eda27143ed89d7187220245a683fb06f2287205dc6eb00260044007920512fa47bc8fa81ff005e00c43f089d713aa278461c8bef10ea02ec50e837706f20ec41fd8987248229043bf8ecd12f248dc91d524187f6004c008800f12fa47bc6db9241248936de1fd84371bd902ee0098011001e48144be91ef23ea1f844f0887513ae245c64a8c390f921a743758a0f140e008c6db8a29249629049238437089a114c22a8a21012a0ff46bd832d07b2151c1eb8c7d08d2086449a80bb03560bbc2c78b48a49727545f789dd16e2275c34e80130022003c902897d23ea283c50380230efe20c44178de31b8a11042eb85570986418c924c3311269491e0098011001e4914429924108262712922c7c903fe0044424884b18561e540e7924384d60e5a920c0130022003c429923b901627126dbc9d71872004c008800f12fa47bc6db877d0efe290491d884910a648fe6a789c4a477245c61c80130022003c21b844d08a61154510809507fa0cb434183d716ee1d245a689c4a40f07fc9034db7869627745b880130022003c4be87d703fe1bcc1248db7240f0e3c1cb811b078536de4f0887513aa2fbc4eb8c95086e20c4520844d14420ff46db8d7aa3df07fc1cc83a323dd4816008800f0026481c4c8839f2409481e0ff802f00620ebc1bb52058026003c00881ff005e00c490283fb06f2264420989c50eda481a902c033006248ec3ad9204a47b0bf41788468a477004c008800f240e1db47bf89c4a4731a6c2a68578a46f07fc0178031246b108c1bc523390ae3272811d02301c948c62c385b2a0bb103c82e522f881e0d64164c2c908d148b61fd83f2a45710440f18c7ca257180489551fb8c0247ea914c5570de1489e302814aa44b104c234522385720fda84ac411212931f63ee8c7d08d548863fd88268d7f1afc3ed521f8d3e260a90ec72d0fe1486e6ca918ca43316642fe8e0ea42f104c0709212a42b17fc8fd496d81c225b46b1521386b624348c0c9ed1a9d01ae3048067006600bc03585cf2302166c32851f5806600c4388871723e9484614f8d58a41f24e443c804901c21292906c0ad02c1482e3ee92099c4a1782903c0330062481639a86e8a40715e434d5201806600bc31f91ff8b3617428fec65d1066186c21b815507e524864348920a3f7166470751f98eba3dfa8fbc4770a29464e2c39192a1c7199487151f59a1a28d28f9c60b0295464e0709192a3e3387c4ea51ef8d1628728f5c73b0dc9479e32b884e9fcb10ec7f250dd820e046c86e4445888a3dba8b0c3a522c14796296899aa3af4754235818b1c0147560c78e009ccf052450a4d119a2227b262fc4091efd07fe62f8a25001e004400981ff14820ce41a0899114420ff48f54de1844e103c1ac4c5f83fe29048ea91e4863710f48eb41ff8636003c008801310a627140ff89c3067235b44c848d99d561f7223cc78d216d0c6e18d84790f9a23648f88a4091b3004c008800f0fa200cc01888d913ae30e462f8a310dce1d6c3b688071389317e18d88d913ae32540098011001e07fc4e1839906560ce41a08991144247541fe89e5144a28648b083b51429236618d839923dd11e618d839923de004c008800f08f229043be89d517de3b348eb447986360e640098011001e07fc4e187cd06561f4401980310f1a1e543c98983012a1a9c23c86e714621c4c3ed89d723ce004c008800f0d0a1a045148de112c511e63ca8793012a06a4009800f00221e344c181ff13861df43e8875b0f3a1e8462f8a310e261f7c4eb8c931cce004c008800f03fe270c3e88c5f14621c4c35387df13ba2dc437989d719262e6c0f886f113660cac5078a07004647cc3aa875308f2)) (q (ReplayFast.packedGroup 6 0x110c4f0481780260044007897d12c62fe475280bb14621c5409e923f07660ec44e189871ba2278443a8817144a161c7684817944207fc0348067006600bc01888169d4b288405d8a310d3e04f491f80130022003c5d38a1d0766499c4e183331ba2275c49a85871d492e9e05d8a310026004400789e5065a2e9c4848e1f1472161c90a89c8a4cf288405d8a310d3e04f491f81ff00d2019c019802f00260044007803107660ec44e189871ba227544f0887524ce272440bc5990ba20de42198817103a38f40f28def0cae11ac9348a40a4cb02ec51887150d3e04f491f80130022003c92a8a1d0766270c6e889d719262e6c4e986cb043649b49359265148149b60ff802f00624722935c0bb1462004c008800f027a0ecc4e18dd113c221d44ea83b1130e1a7c91f81ff006600bc0188f7f138a1fdc1bc9267139216642e8881d1c7a079432b846b24d310dc4255267817628c45078a070046161c25184a11c3e0cd4431888502b6077c06f8894a4cb02ec51880130022003c09e923f24aa28741d989c31ba249864ea8bef248949561fe832d13a12fe600780130022258c5fc8437089a4374520854724aa00440078013132204f493083b9242a261c51280e124ca27e461152658b0e498e5ff85b2a4c300440078013017628c44e18dd113aa2fbc6115255827a02ec5188a0f140e004c0088023001e0ecc91b89c3138a37444eb89d518722fbc41988310ce61e2c44691e10ed21d9c6b79253882e202a8f0c0bb146243b66b38dd097f3003c00980110dd604f491f81ff00ce00bc018924302fa47845fc8a1d076648dc4e189c523923dfa5fcc0130022003c4be80bb146243b45fc8e68a3c3003c03386eb248605f4009801112c602ec518897d0e2a04f491f91e1132243b44888c951816275c3f08a39077248544c391bf144947860078013002202ec518923723c143b60098011001e25f409e923f017628c40ff834b044a43b41dc9215130e2894070836107f6104c1f987fb1389492e05d8a31141e008c298920789421a2c6b750ed8dd648fc05d8a3103fe004c008800f1386481c6e8826b13aa0c2c5f783f90ffe43b2921c1ff0022023c0919242a1db290405d8a310026004400789c30d3e26444be882921da27143fd8a21248b10f45d9524182460e5a90cc0bb1462004c008800f0fee47863ae89c48837106c06e8360a3a719d466350ed81764782752d2191391399e2c692448fdf15d418c87b88d17281c0118331065e2d5a1b8c4bd0aea140a09ec13d1442004400780130d1626441fe832d0fde270c05d8a311d4a289491f81ff06e2399c92a8391071e275c64a89e506b62864070825d23a62852733ca210022003c009868b13220ff487687ef138602ec518923f005a00c421b87dd2306278450c8875053a0c642344371a1da004c008800f0fde270c7528a25247e00cc016857f0a0612f426884d31452260c2c287dd1c4a490209ed0ed03fe00cc017802d0026004400780311cce0dc44c8813d0042492c86e857f09a2140a925c0130022003c3f789c31d4a289491f81ff24aa0e444ef8c8b240943762258449012904f67528a250026004400787ef138648fc3ee89d519e6161487681ff027a12f42f09241020e28d41c8839304d2134c2258094827b17541e28a25006600bc01685030a0a15fc308813d0292041c08b90dd07aa070c04a86571482234c3ca8449109d490691f80bb146207fc2f08ea3020e340a733c3fb03fe49043fd8e671482113442983911092212c0e78c2a9ccf00440078013246e399c4c852458cda177a733cea5144a48fc0098011001e1fbc4e187dd13c221d44ef8c8b13aa33cc7338107240a494a733c1ff00ce00bc0168391086e112c7ce81e91ccd48160098011001e041c08d9205130d49061fd80130022003c3f789c3017628c491f91f9138943b60ff802f006243b492051d3822e0252876d23f0026004400787ef13861c443f089dd189a275c64a8c931d4a28948768741143143b638880bb1462283c50380130022008c00782250e4e260c7349123094612846788331065e2d5c43184bf06c2103c2088884897f02ec51884a1094608945078a070046038490784bf059a0a02678c0bb146208945078a0700460d7482e80e1097d1fbe8768cf11482004400780130d1626447528a25247e07fc09380e103ca3acc1c88107026222cc5ff91e9138a21443fb87ef0c0629bc4254eb3886e11346c08a2099e3004400780130d1626447528a2503fe3acc3f787ed19e2261c8e9839107261d0c3959210a3a70794070923f002600440078107026222c467983d523a533c67598cf0a1db2854307924a9d67004c008800f1d66215c4e24eb38022003c009868b13223a94512923f1a9e27b44f889e919ea263c759802121da261c8f4d2170f8a3582759c02f005a198c6b183d50d2a47a450a4ea580260044007868b13223acc90a92451452261c9308a411d4a07943318857138a1a547458d4e9a2f041c68b52618026003c0088eb300d627144288ea480d72014035525f889a377292cc44116b5494633688329d67004c0078011138649444c3868b132248645149259138a48047598962a4bb209c92dc7ab1049496691f88d8a4af48640104dc78fee371a92ad23f017628c40ff87e11ba21c6451a8f271431494605d8a310022) (q (ReplayFast.packedGroup 6 0x8c5ff8c950d1642544708cd080cf003c0098011027a019c1d78991076e270c1da8987012a289405d8a31247e09b46e889d717fe277c6458c9501c21e9c345909519a202ec5188a0f004623862518b5910f6012c667468b81c202ec5188a0f00461f142da84a309421a2c43c8d6f0096077c09b47a7881e089c1b044bf8b1a19642ed4095802600440079257001e004c008809512c604f403383b5130e079405d8a31076e270c6e889df131e27546798033005a163432c85db0d3212f42ba8d76812b02ec51880130022003c09e8067076e270c6e889d718720ebc927899080cf003c00980110f4e12fc4e4859b12c602542c18067145200cc016865911c2176c25e86090e7a1412470c00f002600443d384bf1392166c4b180671452196409e8095077238cc4c345d9931a1a5225fc013001e004409e80950772261c1d989910f4e1f2c2c18067145202ec518897d0e2a1a7c91f80e1185622cc4b9898b134607940988a070bb2195c33186f114821df4759884e8887041c1cb40958f4e160c05d8a3100260044007897d0e2a1a7c0338a29138637444ee8b7113aa33cc5e189e110ea277c6458c4d13ae2ffc649813d247e07fc017803111c2196433289630b36289425f89870786079404a83790bb20fec09889db01be110a470c7a70b0602ec51880130022003c0338a29138637444ea8cf313be263c019802f005a176c2ef84bd020e23844e48925142a182c280814b0aea3dca492c0130022003c71e89c291c3004c0078011017628c44e18dd113aa33cc0338a290f4e160c2ed84bd13be263c4ee8c4d13ae324c019802d0b5a12fc4c3861103ca3dd428047a780ce28a40098011001e25f405d8a31006600b449285ad0b0a23844a189c31ba2275c4ea89df192633cc4c784bf130e18440f287a70bb63cec34c47a78026003c00880bb146225f40338a29124a250c4e18dd111c2275c64984bf130e16b43088033005a195c33186591482258c04a87fd097a140428287b10f4e211a503c13d006600b42ed8699097a15d428087e90a05250e0338a290026003c008813d0772261c49283b31322038491f81e512fa30ac4598131021604342c280bb14621c5434f89a312e62f0c1128a0f140e008c7168cff0bb2128483186f6924b004c008800f1392250c0078013002227240338a2912fa04f491f80bb1462283c01189c31ba2275c4ef89e1192630e464a898f10ea28e44b19201138a249409383b11322089473484130ece1da41b083591ee20cc488749258026004400789c312fa04f491f81ff141e281c0178031130e0f0c0f2869b06f238f4627854d07f6198c33289db08d60c7449284469473004c008800f13861964707860b23d9238605d8a310e2a04f491f80130022003c4708c4d13ba1f8451c83b3077226444c380e1185519be086866f214112fe05d8a3100260044007897d0e2a1a7c09e923f07720ec44e189911ba220a411289d72246325425f4ba7863e088c13e4443817628c45078a0700460c7c18e90e5133502560338a290b0a02ec51880130022003c4be87150d3e37444ee8b7113aa33cc5e189d71926277c91f8a0f140e008c2f08ea30de204340859063094212143a386ca80cf2fe45208ba7088616840098011001e25f409e923f006600b4033878b0f1202544c88cf114720ee490a8987144a07940708c2b1166262c90286030bea3ddc8e34cf1817628c40098011001e25f45d38bf91482019c3c58789012a264411287150d3e04f491f87d71ba220a41e189d713ba47ec6498c95189a289489184bf985614c425084bf0d1633c204ac13d017628c45078a0700260044011800f07660ec491b89c3130e27146e881e513ae277c61c898f1c7a1a6c4038811101619a4297841716b5019e5fc8a41027a02ec51880130022003c04a865700ce0ecc4e189c71ba1019e5d38443012a19e486e8067239e04f491f802f005a3a9408d9226812b2e9c22185a1027a025486e83831e9f13442fd409597f229045d380bb1462004c008800f12fa1c5434f86eb027a48fc0ff8a0f140e008c04a809304d60e5c083811b130e3a940f283b3246e270c4e28dd113ba27544ef89e116e22fbc64588750de61bc4418882f026a09348c6827323c2469c8b440958dd6490c5fc8a41174e110c05d8a3100260044007897d0e2a1a7c09e923f03fe283c5038023012a0bb485889871d4a07941d99237138627146e889dd13aa277c4f08b7117de322c43a86f30de220c44178249231a0e5c8f081070ed21d9c09a8b5904e6469a752c011001e004c4c880bb146225f438a869f03fe261c1e19215144a038461588b3134648148f786f2985702ec518822519263254734912306c20d74169841124952fe62218ba710021bac226867b17f12e9e22180bb1462004c008800f12fa1bac09e923f1442205c5d38a1d07660ec44e189871ba2278443a8ea5148219ec3fe8c2a9d4b205c6f74c2b83ca11ac21b8bf9a48630ac4274ba7944248fc05d8a310e2a279464a89d70fc228e4009800f0022205c301813d0772261c496890f16e249545d38def14812e9e2d080bb14621a7c90c867b0be617d425e83831e9e1bc2221cbf91442110c40bc3fd24da2872221c0130022003c4be896317f2288493280bb14621a7c09e923f174e28741d983b1102e270c4c382cd1ba2) (ReplayFast.packedGroup 6 0x45e44198555036a02b40c48301110e3b1c5a388c310c6434c0b09003866624d27e7c65d0fb2275c4ea89df1e923b4448e8bef131e128c8bc883304021a4c0da83011e953f0e21288229f6b1fec4128821084e0f227d9c999121a46843674f778e52097c3844f75906231d40d782f5168d1b4e01580290da53dce5098a7911113cee3848707099e099c0224f2181e603ec0be4f138b36476c69e4ebf81c6443466f8e009d6703245374ea594f6005c00c8015130d3a863e9838f072607340924e338a1247142824101818a0402707c1a101f936de1bb80c51471369e2e883cf0b9535de23a916e9ab3021404180870b06166c2ed865915252e763ad87b8801f003c5ce4d3b801e470268dc00f2309311e0078c469a2b003c68a4c57801e315a678c00f1e41332600790b49857003c8604bf9801e424a5c8c00f1f85022e007808a94e7003c5394089801e0222020c00f00810236007808c8087003c0214b63801e3eca022c00f0089291e0078a4696bf003c7e74b53801e3c4a520c00f199128e60078ea09463003c69d43c9801e0f22514c00f16bd21ee0078b9080e7003c039445b81c20794016813721a221ec02543e7834a06641fa4187801e1f343e987d10086011401f8961030e1d6c1f38a2912fe28c451c870b130618244e187131ba2275c649845b0ba2140c4b887ad104928e651883e7030e1f343e989611472209427c89710ba128e63d581869463003c0c3896114620f2251ac9dd0fb128c600781870fa60f9c2e687cd008a00fc0d0882514621eac2834a318f5a061a514c76d030d2896336882e92c7182c07e445b801e1f440218045093613e4365870b243d0f9e00781870f9a258440c881f1a750c6e8f887d8830f003c3e680890082011404681871042209c6f5885707f626f44e1831b12c60f9c347845b130e28761d581e518f90f9e3e687d30c6a0f9c50ac19702f5258e4de831b12c6197441989fb18fe349c19c8990830f003c4b087cd0fa6022402080450116023401a895d12523c4c31f82c112c6289469d8dad143a215c4de868d12fe270c32e85fb142a00844c8858d1a4e275c4ea89df123a2fbc4c7861b0c3220cc10086930d2a06d4293843f030e2d6a512c00f011a18fc4b189611e260cac3e980890082011401a895d12520fec2128979144a26f4346865d087a17ec010858d200632e2512c00f0c7e2584789842512f20fec02080451756003c4b1832b006a257449480211f6a163432c8dc7175210dc4c1905914431a9c4794a1d801e0ce44c8863f12c625843e6832b0fa61f440448043008201140468d3b1b5a215c4de868d138619742fd839f00421f742c689d713aa24d45f7869f105e260c50cc77d0e1d2856007833b0f9a1f443b68a151e261924214823d172234ec3d982bf05d5285600787cd0fa6209c8e0836709721742507c8450bf5281e3e68374924b06640be48e18a9a462a40bc399072907fe1ba8379077a090209ec6630d2502ee25184a116a500c634f8067006202ec09e40319736274c018413da0c62d1c13e82cd16b102ee12690bd0de5019e111803184362d52017c00f00860104195832d1b4e25e2016c21f065e0d72011cd1b0b69004e1db873f0fe900468898ba0801f02ec51880130022003c91f813d004628541dc83b1076a270c4c8897d044a1c643f089d7123a00b452086a110521d743b089c5005e272490091fb12c63f545148f490b1a1d1c30c402f992602ec51886cf124a41ac071924b126900b60078013002202ec518813d004628541d88991076a25f411283b9138648fc38c87e113ae32546bd89791872019c51a844d1f26214c926402383ca04f40118a1d005a48dc5108817247e004c008800f0766270c05d8a31075e25f438c87e113c221d4235843d148200b43fb8023143a07fc017803106f248fc0098011001e04f41d989c3017628c41d7897d0e321f844f0887500ce28d43c68db700d7214c424402d804628740ff802f0062472400780110026271491f813d004628741d989c3017628c41d7897d0e323f243f04023801e004c00880231392019c51a923f00d627140168c7f23a2003c009801111c22722345c1c7024900b64c6800f0026004401189c900d6271490089630d160fec1fe8979005a485475f8a28805b003c0088013024e008c4e4806b138a1fec497834b027a0f0c0f2802c80d3071c0be402d80ce28d4130923f03fe01a4016801100621ca414b8319064a11bc15c8d588d17003c00980110046272403589c500ce28d434588e18c1248ca345c92f024e0d2c0338a35027a48fc016803107860984394829706322d8a035c0bb1462104c03589ed1b3d01ae91f80130022003c63f806b23a102563948cbe8047038405d8a31247e004c008800f0046103c3d38c95125a275c345897d00670c7c4ed402381c202ec518834b024e04f491f8a0f00260044011800f012a09b411283c3006625ac4b78b69122627941ae836112f21f0c1fd8411082627143fd88e1017628c4368875b10ae208a019c095027a0d2c093826d0786019c51a80331ac628a2019c72b006600b426a86030a09250e3e285b2924b02ec5188a0f00462ffc64a835d06c21f1420885b511c3128c9034095a47e286434589d713be322c04a468b80260044007813d076e270c91f87dc812b038405d8a31141e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x408a8e0c0a301420e640898148869b321454f869d010a020c04380d101d648c4722912d12ca47041a68e1ea4d73e8c6428a9f014a02849358083010a021c3e487cf1b2601947d186b30a3a18c4549926d151e16346428a9f0d622a6c35a896100c60ae440287d100c21f7436b89d715163fcc25b85d1018203cc896832d150e10d41fb526d8106021404387c90f9e364c0328fa30d6614743188a930c0a29ec93686d70bfa2a2a936cc85153e0294050926b87320e941d68a8314fe49a611d92678e760a7236bc587190a2a7c3588a9b0fa21a7405380a50fba39144eb89dd01a203845ff8c3916e22a0c2d8880b100e14c41fd82d30eb60de436b823b0f7229fc3be8717145a1bc423a8d989f4720147d18a97190a2a7c34e812b24871d742334fa3952e321454f87110e262a6c92188591a39364e6428a9f0d3a020c04380651f4649a49338a9724d604ac3ae84670e3229fc34785fd244e364a935cc85153e3e8c5539267152e195c54d8f019e023742933cc85153e2a9c32b80a7014a021404386b124d61e6c41789fb18fe1f6438892670f7149ae3588efaa4d33e8c05380a5010a021c9348a970d621ccc933923ea4d3321454f8805249f018c03286bd0eba1dec7628c85153e029c05280a10e221c4c3dc85070e022a6a7d1c80500c601947d1924f0ef6499e05380a10d661ccc36c85030a1217a47d7524f80c60194358877aa4871ac46c64fa39f46490c3938a9b0e8229fc3998a970e221f3c9278a8b24cb172c7d385d0a49f321454f86570d3a025c0428083141a021c3ec89d713ba27544ef8c9317fe2dc4679898f228a1a4c34a924f152619ec54785851c0247945e192578316285e50b8578a49f321454f87d913be263c34989d7123a30e463f8097141a161c4038f1b1da218642988b590a92492e4ab85789f47126c6428a9f0d3a492c54b92430e221c9c54d8dd113ae324c7d14d259a4a1b2a925c6d52487029c05287b9107a1efa642c0a70142021c6429243152e1ac435986030e6e137c28186d92495493632b86592431492e05380a5010a021c3dc87bf10aa1e6a921cc850c12490c35e8c85014e028403292270c061cf492552438d7a321405380a100ca1c946c386090e02490a6c3c0a7014a018c0328e5f1b0d492e5c184930a05490e9138502a40f0fec1b04e658c1e18240824c858f9e21749038a8b0b96321405380a5010a021c42a8e65152e1ac436a86d9247d39966428855154e215c55187cf10ba481c54585cd0e7a1fc41cc92430d221d74732524380ca1af439e8c8510aa215c05380a5010a018c043877b247f1e6c3dc4e6595461f24042808300c6018404380c101da03cc53d912d086a07942098b4d1cca48de81a846aa40f029c05080650b5a481c8e39227891a12ea90fc7cf010e019432b8663151e17cc6ad84930a39356e3e787c91ab548663188a92a40f1ac464280a7014a0284042808710aa1cc43cd87b90db2471a900c1790c7147ee5b489ef169922068fd8a9b1cc22a3c7678881152d47ee3c68e5ea2ff16347ff9250a18f02940508261076a0a6a76ac7211da93b4e05180a1076205425edc32f218d0cde4328336965b2cb45ed872715352f6e5968ed30cc62a5c54d80a7014a028403285070a1212f4243849b097645fc3ee89d713aa324c5f78cf30bb6178c3e08107105e20cc3be843717b60e5c1308a7f0e322e74365517f814a028c05080850106021c1cc8da114f605440a980bf01f22584133912d05360e8c53f4ed3965a2a6c05380a301421c8476a85070a122a2c25e849b0b0a45fc4b9890117fe277c2da87dd01a20e646d08ed2a2ff161433185da965b029c050866322fe27546798b2d23f62a2c2c285db097a1ccc2834b2d952e2cb41509201154547ee37585d50e6639628bfc5d50fb2354637580a70142021c38891e0965b198c54b8dd113aa33cc4eb8bff19261c4c5968a7b242a45fc05180a10b0635642ef8d51020e17048f9517f8d3e45fc36791fb0dd617541128a7f0e823962902c1b91d8d2cb654b8dd113aa33cc4eb8bff1056175404180870d1e4854902920722fe049c6e889df131e27545f789d7192631fc389869f1486025c0428083141a021c36586cf0eb60b4490c8a93165a2a8c6e98f1b0ece474c3c5805f16b2257c5a381af22312cb63fc806300ca209c69e8b2d084640aa90ccdd113aa33cc5f789d70e261a7c5218097141a16349288e671e9224d42ed8301021a042c0fa91c2a42b2a2c2c285db1aa2126c2d85207952e1734902cdd113aa33cc5f787131486025c0428083141a021c2c1859f0b3616746ac85df12c22a4c086810b03de49447a48301238548063318a43012e28346e889d713aa277c63f8c3917de263c78d88071ba6474c65c87690ece1e2c8718b5aa3f72a0c8f7c0f90b9947b636787c306b9478628391b90a11476e24d8d50a3a330e46c251c98e7e0edc3f651c588460cec1f851c1901627b44f48c7f11e616cc1a887dca34f0e4c9088390a317007407f5185a2920f5a872c37706e60684872516f86760dcc8b4c41f084201ca889c33d0d6a0ddc1b986e30dca06842a090e585d201ca86ec663105e176c2ac84c8a1a30ef41df804ea183013c28150bd920627fa858c599216142d635a86e6a16317fc2e550938a86069403948c58b262312835c91d0c32) (ReplayFast.packedGroup 6 0x1bdc12481f1104e093c1c98a7b07f61f441cc81e51b2e11aa127c3fb14c62a2c3298a971486028c0508097010a020c0308a0d010e05440a5839901a2375c1b5912d020644341ad80a90f8a02ec2da41f18d3a194c54b8c85153e1c4c53187d913ba2dc40329227014e028428084bd0dee1bc40dd8d250be2124c28486eb014607c453d815102961aec531834d1546194c15087c900c2006c081836b24b507c63298a97190a2a7c5318a8b0e261f644eb8c930eb62e6c0f8869d0d9612842518bff1a4a021404180870efe1d045538a7f0cf6088c5498d99246106ee0dd8d250f9e21ba0ddca7b025e321471e8a9e825f194c54b8c85153e1c4c3ec89dd16e204bc0dd812b0efa194c32b834d15460a8490f8aa710a63b620ddc6571a4a194c54b8c85153e1c4c3e7869d0de212f409585f2825f194c54b8c85153e1c4c3ec89e110ea27745b886571a4a1f3c34e8467025e1bdc37984bd1ae217ca097c6530d3a321454f8a970e26119c3ad8a63151638ac25081bb0fb2278443a89df191627745b886571a4a17543e78a43012e28346d386f1097a155c26385f3128e2edc302887f14f6400c763824f049a003402580d703ca04ba801c7c9069a2a8c32982a1104e0fec6428a9f037a06c41d5846a9f471d6c6f54da7869a2a8c32982a10eb635c490f8deb154d35c63e4834d1546194c150875b104e0fec6428a9f0c0a29ec6f58aa7105a0eac6f641bb8ca62a5c6428a9f0e261f644ee8b7113ae2ffc32b8d250f9e1a7405380a5020e06ec2fa85fb097a13b437886f70c0a1df42ad82ff14f635c45ce84669ae309245318a8b190a2a7c3298a97148602940508097141a085c0f8829714fe0eb486c4d25810e1bac6d08653152e321454f871314c62a2c54787d913aa33cc2c28065244e029c05085030a02349408385df0ca62a5c6428a9f0e261f644eb8c93069a2a8c15087c91b4e20843ad8d709b4f214c3318aa69b43124c26f4d258dd61f44692839907260e441078741242134963298a97190a2a7c3898a8f0d3a34946d08da715063e8c0958e2a9f4736843e4834d1546194c150875b104e0fec54b8c85153e1c4c5318a8b151e1f644f0887508462a1c8018469059a275c5ff91d70d3a16147d183351269400e3e88d969f47298c5458653152e128425187c9069a2a8c150875b104e108c5438c85153e1c4c54787d913ae161434e8a43012e2834442900310c5369e3e4834d1546194c150875b104e0fec54b8c85153e1c4c5318a8b0fb2278443a89d7192a16143e8869d1486025c5068da71c560d8425184a12332038c06d8863072e221421b8e79859a11a26d3c65302562a5a6d0c653152e321454f87130fb2275c6498d7182562e6a692c6eb010a083c3a0826a851b0e5c146839094c734945478a630ca62a5c6428a9f1b42029c050850709aa2a6c38984bd1ae22dc44ee8e790fb535c63298a97190a2a7c389834d15461a7405380a51bc61bc4553877d10a61ef2531cd25151e1f3c1a68aa30ca60a846d085cd1b4e321454f871109ca2eac2f980bf0e8229fc5318b6913ba1f6c1d183ad1ae22a0a531cda11b4e126c3298a97069a2a8c15087c90d3a020c04386cb0d9e1d6c11288271bd62a0c346842314c534966d08da70936321454f8653152e0d3455182a10d3a2cb45538e311bd61d6c6924da18ca6369c24d8c85153e2a5c1a68aa30d3a13e42fe860b151e29ec0958e2b0e262a6c6d087dd13ae27546498bef0da21d6c7d18e31154d3e8e05380a50cc6355c4174e2b8fb22dd43674da7869a2a8c32982a1152e1f3c6d34d4ba192137a409c0a7014212dc2814653869a2a8c3588733014e029404280870eda1ee43df88530f350d366428a9f014e0284043834d042217547d18e2b1516408c35984df0ca627b44f48c7f1336352c3ec4653a0461ad43598961069a194c4098065010e21dc6278a86a0470d347d18a9b190a2a7c6a88a969f471bac358885e9c570d3410885d5010e2a6c7158a970d66137c05380a1096e1ccc2814e2b990a364e54f8d519dde374236bc17907ed0d361a68c85153e201436b8a8b1aa2493c54b4d518f9e2cba36bc6d701a20d346c98c85153e1f3c3e480850106021c0328e2b0d621acc35a8a9b12c2147405f86310bea2a4c6a88c11982248c2715cc85153e0d3403285ad244e2a5c715890a8daf0d346428a9f0fa21f3c34e80650b9a3e8c53d86d707320e941d68a8314fe0dd41bb83fb042e08ec54b92271c56202c4f6899911231d7436646d79f4629ec6c9834d0f9e17345458c85153e1f240428083010e01948118a8f0b0a1f744eb8bff187216c48ed926b11221b5c28e921891230d34935849b014e028444886baa4d7126c05380a109261402811cc85153e2f5c6c9834d0f9e17cc24985f51f4629ec2e68a8b0f92021404180871872476c4b080c70c6a2a4c36b90229f47364c051834d0f9e17345458c85153e02840a9814b0732041c08987dd13ae30e47d18a8f0be6124c4b091db8d6a408e6a98a969f47321454f87dd13ae2ffc2c2920b23b6266a1a6cd930f9e1f240428083010e01947d186b30d6a14744b08631152649b4547926b14f60d3454580ed21190d3653d858d0d661ad44b080a9190a2a7c3588a9b012e28341a691c10fba39144eb8bff18723fcc4cd880b100e14c48ea83550eca)) (q (ReplayFast.packedGroup 6 0x194093812f06720ecc64d87d50fda21c45d28743234e182400d885e97cf21441cc87ed074e393a438c5e71c3112465478585097a02140418087151e137c2ed8491091e4932032c72700c9217e1018a38874316942d1896082ff3d9c2d84065874205fc1278aa7024e1af43c68064874337540bf885f01a20e8454186bd21b2099c19c83b31409019609780a7014201943838cb5099e184425d8508874305fc54580e1049e2a9c35e885f153e0e8453f872f1b19217e35e80a70142019472a872b151e21c46c3850887430e8438c8be682ff1af4375885f010a020c04391d1153e43641d5826704c229fc38c817f225a2f9e5f382250d42093c55380a7014a1b343ad878d23b505fe1278aa70d7a04bc0418061067248144b0859f1412295c07983850ffe1ff40bf80cea40b16742559264a3a3093c5538dd790aa375a6acc5991ab22a3a86cc12f049e2a9c863c78d1a113bee49f84a49cbf1e2c41882fd1c5d368e3318cf317de290c04b8a0d0f8a0cc41978cb9105e318c2ef8863060248125c1c01d01f90f3e7438830849f093c5c18a8f218e0f3a6c3c507090e12ea5c1c5d5049e0f3c3be8b831b461af46c34b839cbe29ec33183cf049e0214041808715163bec5c183b31c5a44b277dcdd51df52e0e72f85d5079e093c3be882b0d7a493c5c18d878e56361a5c1c0830e7a2e0c00e801f024a469a72fc3cf049e1df41dc90d9153604bc05380a50e4a397c3dc870715461d6c25e91b91516183477a51b98cc616142ed8f63100d436612785d5014e028404386eb0c1e1cf48e391b90a0d431e72a8efa849f0f3c1278efa9b4b0b34169847097e714bc34d4b378cae22e2596c2cb0641093e1278a8f079e1df409790b6849f2a7c59683cf0efa093c3938a9f014e02943dc875b02561bd63508466849f04bc3888719049d0f3e35e812f17e61c4459b8a8f0dea2a7c38c8713165a29fc54d885f218e098453d86110e160eac1e784bd09c61f742e889d519e6356237acbf3166e2a3c33180850106021c37a8da5225a43645458609105e48cc4fc91d1154543665f98b37151e1bd404380850106369489690d9077229ec90ac6631c59436633189eb151643dc93c4da58cc60ecc87b8da48deb2fcc59b8a8f0cc61c4435e806315361c5453f83b70dea43641228c250c1e369653d81e51d76374a59bc7110d7a018c6d28b37153e485454d871514fe0edc37a90d90489485659b8e55153d2cde388812f0e321c4c53f8b371535369638880a50142369454f87190e2629fc54d83af1a71369638883b317f93286055835a97e72fcc21e8a8719422a7c3ec89d7187227545f78da524ed38be34f86f29b4b02140418087242a198c7834ca197e610f45439275068210dc09780850106021c6d28a8b0faa49f44fd89ff19ea263c650866307aa041c62883911c5e44b293ec341025e1f540428083010e374c90aca8f0b424852650ca8f1a860794650527b873a47a293ac0850106021c3fd880115462a4c6a9865d1d3536961a0812f010a020c0438da50b3249dc3ea89e710022fbc90aca931c3719744174da5868204bc5478663105e27e461c8ce70faa1fec6d24ce78682020c3e5859b0b3e167470d896107f2082c1c78397077204925f9cce715361a7c5f98a9f24ea2a3c331883713f627a467a8e490de6092454792151b462a2a90ac663010a020c04385ad07aa041c90a8ba50c1e44b493cce2d14f549d65f98a9f19ce2a6c34f85d51a86079441889fb13f227fc5008e491872263c43a86f30492328493a9277825e49cc6d25275905602140418a8708ae457c54191978672465a939c7fb10d932860428083010e16846508a92a4e316844364ce799ce29fc6ea8a9f17e72fcc3ec4ce7906227e461c8ce71b4949be1ea8a8ea4db1d743508d9f0d9a49ae1fd821706e5496e101824099cf20c44fd8c7f0d8e339c54f524f86820ce40028a86a43f27f4418521993f633d48504ce7814e0294392885724661efc095875b0d42339a8edc7270f7147062d485a712c1436605280a1053a080c14d50239066400e0dc85de9f4f16147684f1181460284030815302a202fc0814e5d877e43da6ebc0a7014a1e3472e46c18d82129a6d3c10718a1365e10583f89aeb11341c84d71821a19dc2ef4d058ab63412631ccf317de318a6adc5a902f2200431a4d29846a0de2692c43f0f1620c2642c49b0dc1298e4fd89f913d230e42d88883900e126c694487f825e18d43ea833b1e211a4620188088ca71054234448b8e462cd21a6c48b0fa9093e65f8a7e83770894896412f837604bc54d80650ca6298c91380a70142142437d850083770194043812f15361adc28e834d1546194c15081bb0cae356c44141bb837629ec329812f15363e9c12786910f9e31ec6428a9f0ca604bc54d8fa7037629ec12787dd13aa33cc0328a63244e2a2c05380a1151e16143938d750bb51a460978a9b0d22298c5458c85153e041c08a9147151d093e0978a9b23821a420ddc12f153601943298a63244e321405380a1024e184426a87270a0504be6428a9f037634943298a970e261f6409789df131e18146af8a7a83e30ddc05f8a388377321454f8a630ca62a5c38987d913c221d44ef898f13ba2dc44eb8c9517fe06ec0978d2500ca489c1a68aa305421f443e4869d014e028428084bd0be2) (ReplayFast.packedGroup 6 0x19454b875b0eda028a095c339147207c400d91a6814701845514097803a05ea031ca631ba501860a9880713da31fc03087dd153d018640389f310ea27c44c789e7120e27b467a89e902a6028c1a5838b02562a2c4028065152e04bc042808300c601840438097046a0ecc5068a8f0b0a16cc068837508660f141f287d523822a4c32c910d0d2a45e40f281dd015a0394823816087cb0f943ff8c510fd22a9a506c3b300ca3d6454b40979afe29fc545812f1486025c0318061141a2e841fd84331a861f542c18d4b06ee0efc53d81e513b616cc2d8869b0d2a11ac18e831f01be14b45ac88e09a97019454b806106d603143a880fe9a872a2c1f287ff154e0ecc6288377020e389c9374ba187660dca0a9c0a3100e0e640328a97014a02844f68c7f02a62a7c1d48a7f0476372414e41538732019454b8d7f14fe0e9c3a88a7a814704ac0428083010e44b4051839902a60e746a58a7a8fd3041c1ea4153810e0214041912d073e2a7a051c0a313d237e2051cdf902a62a1c6ec8a9f010e0214041912d071604ac545812f19ea2e845478d631c02266c53d80d10936350c3f487d5151e2a2c40280a30142018c03091c10772052408383d5154e113421a820d071d1fa65478065152e04bc05180a1010a020c0438a930386041c0a4814b07821fa483485ab0fa9350e0958a8b151e266c2c28065148628343ff8801154e3f5c40391b91aee279c4f88da31c3e263c802813c9743054c5438087010a020c896838b02562a2c0978ba101c235849188583152620043ea4ba18baa37646a18a9e82a7376454f8087010a020c896838b02562a2c09780a301421024196880f13da27a4486835b01a2038453d8ba10b0616142c38a8f1526181c3ea81530ffa0f0416a8aa697432e8410b8065152e04bc7ad85b08717375c043808501060e2c54f8339225a3bcc62f49618812293a1c5c34506720e2c0958a8b00ca2a5c09780850106021c8968d651caa29ec0708e4d0dca126c6e5812f071635940328a9714fe395453d812b1516021c0428083225a3934372832b22e610245438347095a2582726c0651c9939560328a971c630ee43a8438b825601846bf81030715375e1a08a868717021c04280831afe44b40328a970e720cac0958a8b08262d344f6890d07160e641e0921714f50e2e19580a50146028414e829b042e0d7c0708a7b07160522095c065152e04ac6eb4d7f80ca2a5c39c80a5014235fa095c0850106021c718912d0256330453d4dfb8cce331a095c12b076a019454b8dfb02563964117896101da395272cc12b00ca2a5c05280a1076a499a72ac0a301423a7a727c0f907760dda718c065152e12dc0328a97025608ec09791ea9bf7019454b84b11bf6175410890c89bf7019454b84b11bf604ac097873b0dca39643058a7b19823b7270ccc7f1ab935fe11d8d7e9bf704ac0328a97010a020c0438c2d1daa12dc54f860b180229ec8968cc19aba275c61c8b4c98ab1ffc3ea412b94fe33040958a9f1d2e182c53d8d6718a9375e6168a9e9bab27546cccbef18d536365438801152533060958ec5153d093e3908708825701946168a9680cb093c553812b10aa01925e8c3c119812a6e5b489ef1aa50196095824f154e39845478dd71536019453d8d8d14fe1c545e88dfa9b1b04ac03287f314f5352e3078f109a3b041c0e14c9b840a09025a0c423104d04ae1278aa70256214c5a04921924210725f3c60b0b992d065518a9f12162a7c1278aa70d7a2d02095ca9f049e2a9c09587111c623472095ca9f0256242c5514be58b422f92541ceb10fb1220620991a9237504ae0958a9e82ff2ffc649817e90bf09641c744918776182c07c8f8c8543324c64a91a28257093c5538e710dd6093c55386a10fee1af4150806514f6029c05087d913ae27546498cf31a962a2c410875b0d961b3424d812b0a021424248874114fe39a4541811b1da5019664d888116d227740328a9b1ba22a7c42f8be699cf0ecc3f64be79b1a093c5538065153622045b489dd1ba22a7c3fb899f10ea079435e82a1104a2f9c1fd846b086e244c042808300c60184043912d085a339c1128d9914fd339e097835906c20cac07087d5151616646734d99a39236364408b6913ba019454d824f154e374442a8a9e9103019454d869f049e2a9c6c68aa31102366442a8a9f0e26490a6cccaa30eba40b468e4d9388d611c41798320999f23e419048819b1a2a8c09588810eba019454d885d1b2522066c68aa30eba22040328a9b0d3e1af405380a1010e48146cc8d1d0e22333c3654d999b1a2a8c3ae80651536093c55388551b2743b454f4d8d910201946a5c24f154e214c3fb86bd054220843ad8a9b1a9604ac3048a9f0e262e6a6a5cd4b049e2a9c42987f70d7a0a84410875b15361a7c05380a11dca142472c8a9f09363b5c3654d4b8d7a0a841278aa7240a214c3fb88210eb62a6c34f80a70142021c3888b9b0d9604ac667c49b1a961402440c6bd19360a845458c9b00ca2a6c34f8881153e0eac38987df13be322c4ee8b711b5e029c0508d8d17361b2c095849b094214242808741097a29fc37b89d3043609c46cc8cce9b1b093c7d18aa69103093c55388811b0f1cf47724c9b849e2a9c5518c9b10aa1cf468ec6bd1a39326e0328d93153521c63a1850890bf093c55387f710a2))) (q (q (ReplayFast.packedGroup 6 0x33c60308cf0999301846644c2b80c230aa5c8c0611721005e0308016802b018400a401980c200627e9c0611fa52d4e0308b52948301845204f1780c23c5a4b8c06112e1273e03089ce9463018451843c980c20f22514c061145121ee030887a809f01840274b8780c22e1a039c06100e524961fb83f103922492952c58523e21f72951c713044e2e6c1698358a5431c9c3c7929f89a61c3294ec0610106005400c8017008a1c3294dc78d218e1c1c2698084a5331a7c38986ca9c830ed4720529780c2190431e8072a52b1f4c2ce859f06ee08b40205275876203e493a52938fee1fe458b48918d422242948c2e504894a3e1fc928d832e05f2945c3b520c14a2635986b513854a1e0308d3b10464a161738378a123018400c909081ab03541ad4dab80c219fc3408daaa4ff018493f86850d060052941c65710954a066ca8b59065e2a9a93fc0610d0a1a0c00b8fd3138549f64248e4d072d49e6030823b23561b942a090e4a4ef2f7c928516980c245a293ad1cd06ee49be1729269834a10ca933c2e905ce0dea932d13f206a1a4292ac693221a285a927c0610e56140c27f860f009d447e0308019223d49360308d3b0eda3cb272cc06107261c2c72c8708a48715ac90bc5a10c762f94318920d83323c42902c7ff089e0fc4187884e9efb07447be4e4b906e392c71751eb80c2005c00a801912f147a608780e5113a22a28edc1a306e94746030876d1e5a34528e2c061096e2cbc37086e514b6150c1738072a2ab1f443e781cf22a9470e396870897731cbc5dc51c182420e5a8d1c22f1f7d467e00e8124a33b1e644274fcf8e26161c7e74f11838e3c428c9c4d10be533e62c28cf89fbb11547ee518d8c3e18640db920ca2fb1e4c423514586461eea876c11f01114366331858513f627e44ff89e919ea30e44c7899b1c02176c403880b027a128c0c784c50ed2285a149c0610526013a831c29f0ea941767668ceb0d21411e5f78ecca0831df4809502d926a27e441c50139d36354a802c2e507e13fee13487089fbb114c8964fdb9fb61a427dec6590d253ede188845501053e8e2c28f77a3b2201a7b3caeb044a2b027adc63b0c6206640bd4f4180da1952788c0c702f53bce030884b1cb2211a76ec061002a346a76bcafb1dab2b7493d8ab69da714dc28e4ecf886218ec31881990a7e1952764c1e51826358275bc25d071d370e070839d1b85343e0f481eb0336343a758c1a108693a7e1db83f9041609aa74bc061002e006400a89c49cfb1414283853b097539c66c08aba9cb307345c34e5589361412726c3130105389e09185f49c2b2d7c558408380c2020a6fcc7c120090b561a582d49be70ea47db4de78ec23b22529c34514a5193e030819500e5192e325806f0c9d378e2c6901280cf00a403340bb805202ea6ebc03d2385372e1a5800485ab20ac16a4d918076418a6bfc32d232520a61d188289ab328cc7ee4cad87563ada5fcc39b24a92d7e1ce9216954f0e6c82e4aa38ede45f24e9c71513a52a7e23e8ffa952f1a9c6f14a8f8f9e2d7a545c71522892a1e3c88f7691c3027c4704a7f807a463253dc6b91f79291e3ff8e1494171fec8e2487f88ee4672409c341233d1a2e3599040842314142b08508825f018400b80150032260a053ca0b01450296063868a8147018400a8019002e291a050cacd04c22c82043c0ed019d02160308cac8107005c5fc406595fe2cac1ea8b0a80c3019454b8733010e021404180a1225a01841cf839d153e395453d406180ca2a5c0308aa301463b3c54f40a39b2201845518087010a020c050912d00ca2a5c09780a31516204c25e8d2713ae275464a8bef19e635ec43f8d5910da2a1a051c21106561f744ea8bef00c22a8c09780a7014a0214041808701461efc3dc88530efa2a9c41786630cba2a3c6168a92842335fc0308aa300ca2a5c09780a7014a028c3df86e110a6126c55387dd13ae27545ff8c9517de379c53f899b042135fe0328a97025e35fa6d1c665037242826c8c065152e04bc10b8d7f81461b8a53fc087010a020c050912d00ca2a5c10b86df1be60d621d0c8bb12dd0186030875b07422a2c0978065152e1b8c10b8a7f14f6021c0428083014244b472a8d6d153d29fe0438085010602848968413073a03841b08c0323d1217624d86e88743019454b812f17f502861d0885d153e02841d48a7e81430e841cc8065152e02940509268982f305c2d84d65897a321635386f690ff1fdc6f38aa687430e840328a97096e04bc05187330dc10e8643f8aa300c21d6c545885d153e019454b812f190a359437086e3093608d41d08f0d1afe2f5a6c6c78d216535fe0428083010e2ffc61c85b1189e161c6c64c859516217454f8a8f0fba275c5ff8d65190921fe0328a970e6621fa6b2c0651cf921fe42e8a9f1516019454b812f10fe1f744eb8bff0b62126c05186e0985b1fe47a0487f825e021404180870b06161c78687f91525217619c8065152e2174616873707662a2c7ac8751151e29ec0f28d4b10fe26344f48c851d9e2a8a642c065152e04bc030875b190a266a6a5c01b046a28e243fc6950cc621fc5534d43868e1f525d0c1dd1b21290e2cc87d4941b2ffc4cd487f810a020c04386570cb22a4c3fe91c110fd1fa61a0844d071d0f965df8cb887170ce408d83b10725054e00d80fc8147) (ReplayFast.packedGroup 6 0x136c02252f582464bd2996d3190d060052995d241072e470497a930326520102920c45524814c7e209846a8147137478b84490896028a98dd31b263d122e358848aa653136c387532797924c960909302a64722e42fe856314d54c8618387baa63f07442b88315263b005400c89bca63715c40e88315002d437e0ef90dea63304842d285faa62f0e0c1ba53158f1e1e4476e42e38f7a1ed41718328a6271a140918455011e3c943828fd30bf616940445311a0c60fc2987c339075e3c9a986c4db09ba005402246fb8032005400b802081474a7405186fb0f9e17ea985c269185617ea984c0ab02213d0e3fe8f42986f100c8978c371259346e3ca87931a354c1e19c83af1d6d4c1625c85caa6071ae435b8040a60328e407f806d04814bfe38492fd84d2029a97dc23506ed4be661d8c4ea5ef09a4229838ea5eb1e5c3cc8edc9fa73f4c2d185fa832705240c981e898032c945688ae318022c7a979c44d0ffe213a978c3250f7132c66588696a1f31e1c87c52098b0a48243ec52e9948e21243c98edc903f207c97452ef81ea0dd2976c42316824ba61ba80f5079139d6130839288b3198c974880b08b21f744ea89df17de263c231ce7519711166331845908c64bae75d8cb8a5d3198c4f689e713e231fc5f7898f0fba32e422f8694a5cf1ecc3d582eaa5cb11a4971cc9906b14b861dc83b7009d4b7e2ff8df0a5bb1d0c30483b70fe14b6e1d7833921c94b56750825900854aee5188fc725754b4e3048d86a5870fec1fe8c7715d94aee41188210c8e34ea958c22f0dc93bde3bf8ef71b89411e5d98b069fdf20944108fc78ee634ea625c9e50d3e312a248c2350dcd01a695889d7187216642488b0b00d235066278ae69763411c4f34b338e96186235fc1cf03a23c922dec453002d12462cc85bd160a166c0348ae70b3e167401087cb09221dcc1e486490d7e2b5c69d92d5104a08b44298fd5158a2c3438c85968d7f16642de8b0509221a843ba875b00d22b9c2cf859d0042160c1968d4116661c6435f8ac518962ec26a0cae707fa0e7c35085831fde1afc10b8d411af51afe57383fd065a1f4c2c187cf042a0a7c15d8fbf061a3f1c586843d0d7e24641eb4fc78f9601aa248c5990b7a2c142cd8b0300d22b9c2cf859d00421f4c2c187cf09222d4c2df8d0915ae0e7c1fe8fc7161a36b416d82e5042a2ccc7f7c32d23061f6c56289d704b63fba7e3c43d18461afc4fd4d098fa608c42148378892316643e585bd160a166c581806915ce167c2ce80210fa6160c6f58827161a0fec21e8c2313f628044868c7f10ea1b1c5628bb10d7e2b5c248839907560ddc07c8ab0892310f46f7846b1562075424846bf98fe2434196839f1af61afc4794bb1842e08b46bd8ad68b7b16640348ae70b3e167401085bd045e08cc11a8b530eda37ac00245bd97621db43e587cf104e16f43734bb18b3201a45738b9115ae1f3c5d881a51a113cd63cc88489a131db46f586e3161a1cd416a4bb18f9e311c5d84b91972210a421592ba97231f4c3e5837925aa16fc623882680d34ac44eb891d13aa2fbc2cc80691e6a0fec61c92d32562275c48e89d517de16646848b0500d23cd41fd8c390b3e16740108b9125863f1a5c8c7cf040a0ad45c852d987ee07240be4f358b323cd458652d78892005a79ac5990b363cd458152cf8cae15b4417870f0efe2c1a79ac7d30f96160c8fe40698b32342458292b113ae24742cf859d0042166c58187d30f96160c0348f35259e01cc22683f107e60adc0aa8169002e1e4c42786570c354b563e980fb06f13cd622683fb0b3234245828069256227745b889d71872167c2ce859b0fa61f2c3e78f3525a7109c7e3c80b16153cd60108a4100e608cc16d86e3210e08541fc8711160e09247e38f3480d316642cf859d0042166c3e987cb0f9e01bc0388b9104060814226839700d20fe2968c75b100d4b3e03682b507e20fdc228817ca59b1c8405352cb8f961f3c37384b90b7a4b2641392c7884e109403952c5904a20842138c46a57b14345ad52bb8f9e01cc7e0cc471f8134262cc92bd1a124ac44ea8bef13ae30e495d92c38b322c342cd8b030b3e167401087d30f963f54611882f086e0fc41fc842702fa1dfc0e38f25160d4af62cc87cb257a2c2c960c853257228c495fc42516a54af677792b09a134ac44eb8c390b32342495dcd53161534262cc8d09161a167c2ce8021056a2d4c95cc8531f694ad622687e9109e0e5c1da8a6e9a134ac44ea8bef256a1f3c3be85990b3e1674010820b0efe342458352b79e420de295ac82b22ea20ba5c5c6a11b3e1d745c54b338b324ad458387110b3e167401087cf0406096c562871916662c12958d2b10fb94ad638885990b3e167401087cf0e2e1c4c5628b05045e2cca959c7cb0f9e1e5c427856d0e1d4ac62cc92b1073e2b5a958c3990b32167c2ce80210fa64ac41c98ea101f24a5495752b184b24abe1d48ac4a55b2b7457d8acb09222ada73cc2d31cf10b2616782c8a55705f403981c9084a0ad41f84bf197e23b32954c0ed17cd4a9e9538ac90e2e2c62953c7130e322b2a849cb1d0e322b3a030c0612125434603090d0a1cb0184872516f80c245ba860c06121813ed60308fb4a2270184889400f80c2003a69dc0611a75346e0308d1a988f01846234d1580c2345262bc06118ad)) (q (ReplayFast.packedGroup 6 0x10c49e083e1277e4f846a3845708624f049f18a4b27b218ca6a3c43127821c4422b843127c6126c5258d46a7c719fc31893a58b4e16a40464d47a74a18e400c80151d2e160c4e4897f1a8e3e929f0d3bf27c21ff40e484569497006400a8a4b09754f863fe93bf08623ba431953df8cae4f769ce883313f627e463f8c390fb22c6c6a98b26a7b7285441353d9908220829dfd3bf07c24f629dcc0c127714f669e98453011e024c21886310d1e13e4218863909ca17dc0638389008212343ea53d793de1a429eac84110b14f4e2d385a901153a663fc87fd1d324f3e5958fad1f522d0c34853bf8e7a4efa7d4cfa916554f3666290251fbe4e543ed89d713aa324c64a8bef106231947d293c795e22b844f28acea77f0c5418387f90ffa13d474a53bb8f9a49b253dc06f00e210ca1f0ca7b07c23a4496b52c988262b6a89dc9991f4929ee1f0913b1d22005c25b8a7a9d2307440e493ce94f71cf489d808f06220c3427c93bf00360f844d393bb14f64f1c2cd849b279a1c4421b82170cae409496484371d222c7a9dfc59b00364f343e493bea777166c9dd8632a7a3414482f4a7b862a139453d53cd8b9a4ee48a753c787c216f289dc3e122764f1c35a86dd279a005c0bb81d1279f269c31953cd868e0c449e5c2b704294f262278451002d4f1e89d83e108624f1c0e892d6a7332cac58f9399274d4f1e319817725ad4f163638ac4a74f1b1c568513b803e006c9d387c90f9e1b5425d843100de44ec31853a787c24f1436e89a7274e4f1c0e88017010a0c341a18214a78f18cc0b58017010a0c3410a87d30f9a18c29e2c3e109ea007c25d8431278201bc00d817b0c6616f49e286390b421a3a9e2c017062a0c1c9e24e919d221b3a662ccc516514f163fc873d1d293a463fc899516d22fbc4f788331d323a4459553c3932a2da45f789dd10661f6c59453a7a74e4f060e881c90c6718cc3e58636a74f005c04293a7061a4efe3e68214a74f006c00b808502f60c3431c87d3042916f622a85bc87c30f849d393bd8122024c22b53bb8b9a4ee60ca817aa76f001457853a7a74e166c1f0809100361ff4789817b032a4ed627c85cc8047008c3ec419b829e05440cd8102a7671a9c57d53b18b4217ca9d7cef715f54eb6573858515c94eae27c84e50be54e9e39983e10126024400f801b097610c4037817b08ae4e963fe867f0c6d4e7e3fe93a687c320041a383e10b362de439e874110020f8478983e3274a113433c85630ae24e7a9d4cb1b1f4a2c9a9cfc8270126126c388939b00e21c9c9cf53a587c2200478983e3089a05c42cd87110c62145c2b5855f0e4e1d04039849b23264e7e413843710b21eec16f939d198a4e7c9d1ccc50a76275c4ea8c9317de4e8c5d98b22a74720c47d28c64a73f45bc1cc939f0fc1331658d8b21164e2ecc6628fa4a73f27545f78bb3271620ca9cecb2916561f649cccb751f514df66328830a59340949cc8c651c56430a632c77f16310f8639e873307c114ee7ef87e087db1f6459043e19002024c00f849b0e2212ec21880710a761c9c3a0939f0f9e4e9c1f6857107c2091c5a0939a87c315c4049939d0cae40941a3843707c20854124939b1682487c63287d91dee2c8290fd3a315c50fb600f880108624e9c388849b097601bc038853b0e4e1d049cf85a10f9e409421b92c90c6e4df41f683e30efa487c10b93a5273320c44fd899918fe1b3c3ec8b1aa43f40941a3801b086e4e4c10a8249272a487c5b886f327322c8a9cad39516554e9e33f879326f94e7e40086390c620f8c33f8571273d4e965948e2b163d4e865908acb27422c629d1cb2915a22c7c9d0c2251c554e7e049939d904e4e6e1948e94a7332c849cbc459160d4e565948ad1163e3eb44148ae2a7270dcc1bc83b101fd4e461de8372a71f2cac3318b0aa71b198c582538b8cc62c1a812c6a120494e265958ef716454e1e586899b160149c64009270a70b198c5844d2b9a5620ca9c1c6b90fa94e063508e2aa59320049bf851725914dfe400863707c6209a9bec6310b3612ec29d84e50ae54dee0348b2ea6f327248b08ea4a6ef07340e383f8a6eb08941cd827e97d71c4c7178beb0fb54dce3998bfa96db16a45b65371849a4dbe3c186f2a63b005c98e536d88521dd44115235867648d28a7c59b1e26453a9b5c4a90a0614cc24c53698e6a49e29b3c3351c3d4d963e88376a6c7169408f85faa6c301a430091eea6bf180489580f90b9a14fc5a98d3b046e0dea493c5f30bea137408c8edc888f249c223512b81f244aa9aec6b10e461c22814c15b20514d563429354a6b7135438653598e1e4c0c5f253578fee214c95d53558d06020a966c6b125994d4e08983c2a6a30d141a18186a69f1ac439091c485b7072c1a083f91efa0b6c15c532b8d0a1a0c9a6826926561f441a1932f0e1d4cae1348397265617c453d534d868a005413491c0a697114c93e5349868602229a3d0a5156d4d1645e8160a6870fe4185839680d71fdc3ca806aa68312ac2e551938bfa464a99fc25d072d4cf62298455003103f62e78a5b01f94cee12e8394983f1cbc60f5333876a4cca99cc72f17714cde3978294a65b4c64342932ca66b0d0c12c9240a53f115408e839697731e5c94f4a0f8e5e098426a8bb91bfe2d3c38687cf26564bd4507533388aa4cc608b8394a65f) (q (ReplayFast.packedGroup 6 0x28245398a6f072a080c1bb85c901f63eac8a750318cf219f42fb8a531dba40c45b14fa987321f6c4eb89d519262fbc4178fa918c9513e24d9399a7322ca2a26cd33097610c431c806f00e23c440e585f728971a3c04985712735511e0dd93a90e221c9ca234ddb9bb63e92a24c7d90046275c2c28c93160a3e9458554478cae126c74c943f0fb2275c4ea8c9317de20cc41794431f531dfc7d28b2295372c7c5958a9b1f51450631891410861511657593e70d421b3aa21c43d15d54f4e21e8aeca7534f4c3938ecf09ea06ec42c849b0e224e74a1d943f275245029e9c74103764eac388849b1d321f3442c83e109f213d4393943f28024f4c69993a98b924a5c3ec93a913ae30e4a199439887a2bc29e9c49b287e4f4c2e691ef01f603cc3ec89d517de50e45789245164550e624d9443134e02440929438a88718cc7889439872e0924a1c543f95de10f4662543993ae27746498b711f4a371458c53d3893612ec218806f0c663c441cb839104920e64a1c8b1d16462c9c3bf8bea83770f8424d87110ffa06ec2cd85a11b3634cc6f587270e824fe49e990250fa640c4131839728723acc58e8b27159e0ec4a1f5441844a2b82a1ec63f1a654fe633f868127f14f6600a817aa28318c48a093d883770f843fe87271b361a0433f87b30e82126c388943d00d636ac00b8083002a447c76e897f072e4e0419c81ba8f671aec1098017041e1e5442487b3062d50fe5708225280d50f63fe871109361f54a1dd40506860d144e1808b01124f044e25439a7ae50de58d8af91f4e2c129ebc75d1f4a2da44ee93d70fb22bbaa1ac225270150ce6a993cc87c31cf41f0537d867650d2911c4490682488a1f0d37d07c2268624685a7134150b62b9801887c31d041f054278d422c121f0d42d096e0f829d1cbb327150f861f0853f0e4e509ca16863f0b924df424d871128664e8a9fdc1d127f550d61a38242a74710dc9d1939ca8674a5c400833b22d24fd410b82d904620fdc0bc897f1386260c34f8e2aa86319eca178b87108d50be33d93b0a7eb0cec9fa542d87c21ccc699542b86761f52a14c1cd1db9509e226937ca84b00844e18fa71391508e6e98ae6a8432bbc6e08adea83f13949d8541d800a2bcaa0dcaff0b0a2c2aa0bd4171601506657e8aef16122c8456f858513361a9c196910aa82f2ecc57d5415834606941bc5413875e336a9bec73326f95046002940f95ca4eb4768540d95ca2c0416a8ad4a8170ec41b954098762336aa03ce2b16394fde0e681c901120d1406753cd989e2baa990c31526414df639e937d09ea4fdc1f08711093618fc94b85c90e4e1d049ce843710b24f3419c93a9a7521eec16f82e1064e0de4a0053a98efa4ea44185401800a2bac5788aef27ce1d7437a53f787c24df431f849b0e224fdc27a873d0cfe211442081d126424fe674b8dab2783006400b801527814fde3fe937d0b360f849fc801d09124fda9fcd37d0b361ff49fd83e1252e18fc2e185c90c82126c27e845328021cf49fc540586860d1404653f98ffa10dc0f493f91c261c4439387930d76211c10982090f660bac1fd940316362bbc593875d27ae2da47d254038fb2275c61c880b143a2aeaa00d3fb134e00549fbd3f70c754fee04881c9134e18ea9fcc43708aa07a43ea8e1306860d144c38979138a270c2018a1ca6fb0f8429f843109ca34cc913801d0b4e13e49fb937d0ff218ec9fc81d10b4e115c0e8809327f61a3a9fec3890fa94fee61683890bed4f7e4ce8b69181627743ec8afd13362c229bec3e11a6610c421b849b0e224fec9be873d27bd4df624d83e10862139427a8d3309f24ff439e85a7003a4fdc31d85f327f61c449ff87110e4e1d049be879b0122115a9bec01f0ae600640e68437198a4df47d687cd086e469c1cc87db13aa2fbc418875d18c94ff639e93fca6fb40949be53ff95fe2c2c7d38b26a6fb201c4f689e713322fbc7d486cb26f94ff621883e11a660c5418384f51d2a4fee00e93f70b4e1ff431d93f98cfe4cf29fbc199039205ea9fad16906f14f8e2d093e2a7b3166c9ec8634a7e720045b693eb0c614fc600a8569240320042d492009cff0cfc73f53ef95de2b7c19683d8a7db2b9c16a8ad6a7d303bc06750f5867207c41c94a13a1ea284a9bfc39f22110f8639983e09c870cb47214fff95fa2bbc5848b2115be0cb42c286a71ffe2eca748cb0115e62c345928ae316520cb41cf8a4b8d4e4a921f5cbcd143d0f86525859b26fe20041f0914f02f24fac31883e3104e0fac748871110021124226859b27d21f542468a730bfe2d8a9f4c49b27d212ac53953e98cae10dc33c80851dba4fa41c953eb934e122404653e98732351a9f3cf6715a54f8e33c8019002a2d8a9d4c9fb133231fc3ec93a8a6ff4dfc5258e9107c2115c9f180930d1e13942558bab0242022a9e8d3d11fb13a460488e90a7c7292c2cd8093011e269c31993d9a7724ed29e1c3bb06e94dfe52587fd229e07249dc859b2769292e1f08431149620049e1937f27b2210441383e327c6169c31c53e5963e1a8490f53e3886213e49f185a10b5229ca9f1c8010c7205e49f0cb6314e54f664008820a7870f84525873d089a10dc24d871127be2004218849b0e222db431885a7138a270c9e0c97f0fb24efe5ba8fa49a8f4f0c7d4883313f631fc3ed93a89497) (ReplayFast.packedGroup 6 0xad41f8842505c23a529dfc53b13ae324c812863727433e949cf86cea43f51f422188170e6604e41f08711243e37aca2d8171068e200424d93f90f2a0adc1f8843506464e6290fd47d088620041f094489e072c9c6ed8b1a902f1c9c221947d07c21c449f9865716fe48044e18983102e487c78189bca43f51f4221873327e62dfc900808b09361c446f593f8a153200431886350a6a05c403948178082010c40b4f518ada15c43874d3f868e1ae49e58265002d110e39e85a90b361f4ca3e880102720f8424d87110e6612ec27a843109ca01c439393bf1042209c1fd8deb0e821e941239425088605dc1fc820b1a7d110e2d08443204a487c5668b1b15be2c84a328f2b844a0e6c3bf8fb31e55110e81285a1243e1f644ea8bef08862b5c317c9671ba5110e2d087d913ba2dc44ea90250fa6160c3e78801274242a42b9862f07f2082c2218f50a1531f4c3e790a9279550964e1899112fe50d44be53bf8e661c9c2cd81390e8216842c1849b0e224094a1b9493273e3e944ca899d1c3e302ca2c83531bb54e7ea208acea59f2c9c58d8adf0826376a691cd2314453d4632b8bef19e6177c9678b0c89fb079455b4139a8fa20041f0833b027213f429f85c9252e45a47a893f489fb13e427e872b0272166c2e6947d10020f8407d939f067612cc8b4807307e21f5415a86baa73f0cec36a44fd89f213f236ec4b927e913f6a3e8801168204e42cd83e10e22173407d80f309fa3c3c19d8801093612cc8b4807307e22d9c15a82b302ee270c4e2808d278113f609c859b0b9a03cc07d947d10022d041f0849b0e2212dc259833b22d201cc1f882b5138625fc4e28983277e374209cd47d067620041f0849b0e2213f429f84f91a6645a436e84e50e6e0fc45b3837906e650540bc86290c9e03fc09c82b50bf250929cdcfa7004113f627c873d09f94e66131831689fb1c9ca4584bb0a4a51f44008b4109ea0f84a4492010676126c388874128aa4e7c27e85a10c6235e432b8679002e0adc1f883fb273218dc6ed8fbf964e2b3c591877f291918de58d8ac918ca523227ec8011682126c90084bb0a4a5154038806f292220045a084fd0c6e1f3ca2586308c6f20045a084fd10b2126ca1b920106763efc31b93929f7f005c9e58fbf060a1eea31bc3fb1002024c9cd877d0ae218dc1f482150492376c5938acf16460ea45f5539fa9160f84a3e94890e22126c4008b41240212ec292874128aa4094272939f28ae50bca4982170f66523aa49d43727be1b3aa47c0170676523aa2ac9c3139225f44c1808b12fe00d44ae89c5011a022434f87d928aa275c71585890b162ffc61c80670b72063c405549186762004120925b040a0fc41b4838ea91f098c9e5d3cb002d52361d49076a91751f41f0948924021b7419d8801096a45a45b381712725522619d88010a6a10c48b486dd07e22d9c9fa81790c9e0ad49f5548787aa2c1a53bc09314ed5216134838ea90751448d351438b36052c8a1914ea90302449dc547f96322b2c4f28adca8fb1cf4011547b8b0a33faa3cc37906e60efc07f459795e22cac5858acf0cc6165aa3bcaef17632ec462752f9a81e4be43ec54759016100c6a78ad2a8e7100c2098ad2a8e3045c76e5351a6a21f52a37c1b9168d51b619c9061025551a6a348832a8d7020c76e8394a8d31dfc9e95467818e0102a32d385165133a66748b00a8473b34a114d3f9a7e0e5c0e78636a8c710f4a30c66315cd517e1cf8ae2a8bb0ce41d78372a8b71ff431a86390cfe269aa2ccad713362b52a2bc6810ffa0f846cd4bcb9796286a940d281168d008e3998022a8ab424400b8ed11391514e3fe8d9a8dab1b543ea4b7396e61f6aa28c0bf0081314e5858aff15c2314c55d544f84560852a26c17501114d261a29348a893213c9d48630a87708dc1b94d479a8e50fa9d7c33d27054ea62b589a6a6a70e140674d3f838e05d41cb820b011130261cb838f26a60102504cfdf20ed06ee5ba9122829718c4a23863880470f8424d87110376052c2c187cb0fa6166c2d085a91a6612ec27a843100de1c9c3a08a09104e0fec77c80230c6634fc60482491f531f4c1cb838f07623aca69fcb291da22c02011c17b1e2206a404481ef072e0e4412483990762008c604cc0916422c243318ef698131f644ee8b711b8a2b2c576938b0b2d008e5528a3f163e2ca45928b01161a2af45f58ea30046287406b83011bad2826038806f14124e6432b902514e650047d48391071e092469f93af01a2512458d8b270eba3022504c63702f613f6048808f0f364e6a0a5ca09287a450427c872703761d0427284fd07c21c44a1e87f9289a10c431c84bb00de3eac060801b03963c4432b93a90bee1a3c049826b072a0e6441391cf07f650ec0a58aef15723f648288deea89b1fe48a79027288f072c9dc543b8cae50f43fc849b097610c403785250c72072c78885f70d1e151c3ec89d513be2fbc4c78833105e510c3bf9381153229a45198acb15da088c8869038a7532bcc3fc8005104e34ec21585350c7239ac7d551418ff2450293acd4707320dec7ef4d479a8e1f6ca2189d713aa324c5f78fa522ae20ba708cbef1c2140c6134839694134ea40dd83e10e22511c27c84e509ea1c9c3a0865709365134a278fa9141250eca00927523dd3ea67d4943e9413126c818943b2802))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec453e8ac3111a02046d78d6f11ba038c0168250a763379c17e855721ae10f4414822528013efe29d89d517de2ecc21b89dd16e22a5c25e8dc504921dfc5048657204a3efca2193b106820e3c30283c2a87f017c6bb8efaa00b41dc80286f0a87b1dfc4d189f9152e20bc802c4bd0cae40127dfc77f145e2a545648adb15f22c141d187d9254a161483b89dd13aa0cc4631867716e2371454b84c31b213616112889089cb1ccc81287110c26139429d89d713ba324c4d98b711b0a2a845918b1d28722b3c7df915715c2371454b939f078a10fc6f388290aae500653f86cf0ebe23ac49b8475235e14545c050058bfa4ec26c2c7110e6614ec4ea8bef13ae30e46c2877f1d9a1ccc388853b13ae324c2729401200a2004a2193e71121500661c83412865401638887330a76275c61c89dd16e236146e282490efe28244d984e5086e40941c783970786046ca00938d1b3e1d748024d8595ba361458c542d8242133402252dba5b629eca2e541f87520eac55454198efe2bb2a08c0f323fd4fe66eb86f0a7c308f45148826a7bf3b3457253dd9d9a2b4a9edc9b713f92cc63058b30a7af044c02053cf8d521bc2598c59b166113b62fd84ed0be945162cd80fb22894efe204832d07ad4eae28e9200a74305c421a4f639ec6353a9cac67f22f94be62128a28a5af112c96b52e7868e0fe418b8177002d1b5e1a486d6a4eb33ec4185145a52e174227cc33b02f213e45b6509182f22db48d883f30c764a5c0d285370ca940161fd93109f57166c94b85d112c6172a7d2c01521213d06802823e8c474c643114f03a3624a5a74cc51b0031398e0388f408dab50549c94623888617ea272c53b13aa31fc5f784e489f318ec29b916909eb2d9c1fb830d0571139641889671766460459144438d661ad402043e1952e2c8215fc5a7003205dc31d41398e4e008e39e86230daa1fe41f08d9b00461ccc21884430a7e12ec2d386230daa1fe431d801d0c8a04e40bd808f09ca13e42f98a290e8212ec00f849b0e22409415f93df09ea003c69d92e7042e1b3ca1b44f5a822506209cc0230e6610c4221853f0976169c31186d50ff218ec0bb8a29084a13d427283e10e8204e4411494596422b3458d894515bd04e63d2813926f91b5639e871109361ccc0118e63088614fc25d85a70c464eac3fe88010daa3a62731c0230e66110c29f84bb0b4e188c76746d58daa50fa54dc41315bd26866a78ada902f198c57a46d5a5f24ffa011c73d004506ee9fa833b05b24e52011c02307c21ff43118d9a82730acca1640238046188c22185c3283d008e09c88010956008a09cc4ab088618fc25b92970b36188c1f0849b0e2251f409c8741204a2a6c36a817903760d1c15a83f107f63c0c9df853b271a275c64993a08dab18ec9e791b106924faa311c73d228a0f8422186270c52398c51486d51f4a3eac5be93d7091a121c311865709361c449ed84f90e4e1d0440b8b2913420ce461648178cae205c32b8cad16722af240bd0250936205c31b943513f6266463f86cf0fb6085c1cc946c96fb10945be4fa5a28a110c731864514524f5c36a86290c4e14fc1f08fa4a28b110c7318a290daa19fc340885309ea00643ca91449f4b007432b849b0e2212b4393902527ba3e9457e8b0928322c6ca3d8d3b042e0ce49c94fa58fb227545f79435161a3e9c5804e63888614fc9eb8655034a068c03686d5003e18a4313865707c2126c3888fa50cf64f6c54d87270e82090473192749f4b4f5c36a849b0e2212b49ff943727be3e929eec34123614f6e25686d4a7af12ac36a539d8fb2275c61c9433273732b455d46d5888618a4313862307c2126c388947d09f24e74a1e8a290c7e1b549e783491392270c5b1939aa73b14fc9ce873309754e7631484f90c4e188c24d8711252e4f3c8d88349096e4e729e7c347056a0fe29cec08b27f24f827d5c6790cfa00624d0d435000a27ec4cc94448b2f19fc854801888871cf422184890b4e268431887f90ffa007c9f9849b0e221ccc9d58741273a165c5778b2716364e143ae8fda8b2f1f642cb89d719263eac9ee8fa527194eee3e683af06e93eaea218fa52871351e1e183909343110c24485a7003a26846a387f90c7235e49ed4d47888626847d587cd0ffa12b432b83e109361c4439387411d3218dca1f8d47286a205c1cc89fb13f20e3c4cc8c3904924eec9c44fab9f56110c33d89a109361c4425684ab286e4f5c9ff4fab8886268424484ad0b4e18e400e8fab00da35e450a814b0cae007c24d87110e4e1d049e7824124eb49d4a1f53cfa79e2bcaa1ad469105d509656a822515854df69be92e6934326842215395a2d20fc29bed37d07e1487e12e8316a277158c2b887baa153215452344438e7a110a4c1cb5f139106ee4e1899112fe260c4be853b044a06ea795cc932245110e3a084429d2b078c6c94443888651f44008e950e4e487c39981390e22209c32b849b07f64f9440b8adf159a2c6c7958b20902f14ec4eb8c93204a282431b89670d9e089445144438e82487c399813928fa20042218e9516fe18e40b88d790e4e205c1a3902507c2126c38890a907e208344ec82b504264f2c03986790966524ca1b939f227627b46a950a9a04a4e5432b849b07f618dc9df8ddb164d3a5690f947d102e0d1c221880107c218c485484f52752) (ReplayFast.packedGroup 6 0x166c31f88270b960fec3058ab907c30e9c6f7424d96421dfc41789fb1c920f844cc8acd1dee092c1268aef16362bf46d78afd0efe20bc4ff898f13f627a44fe8a9d14da28dc636900f221a35bc43488851cde22845de833510c6128426085b503b60392662cc350c7e4324a324c3595de2b3458d8afd16421dfc34f8a9d14da28dc76689fb13fa28044cc890d1c92403c43a8daf13ca0f846e2937115be155c12494650cd20e2c5a38ab916b20e9c2008dee916f0f1c590877f0cea1fe409c8acd0e662c6c45b863f1682432456f9385044a0e6c4178c351f7d22de1e38b210efe19d456687330e2222dc77b882f049a27ec4ff89991c92263c1f08afd163636bc54e8a6d146e331456f8de7185933163fc8a9d14da28dc5a08a29058230b6886869316b2152c4a2c95728b122de32b8733078e2bf4590867516361a7c5668a9d14da28dc3888c2d15be08941cd94650b4213b4083811b157203846e188b3116e22c46498c9516e22fbc4a28e51005a0f849b88bb309420cc490d4c2d8682195c3fc873308462d04a328643145219142d08c2d09da377c08d80ff262e06ea33ac3c70e662c6c5938cc50cea1c446628b211aaa50f49c24cc596421dfc809467595fa2b343998b1b164e1d74590877f20ba2bbc33a8b45a3f639a233acb210e662c6c59394570cae1a7c54e8a370e22184c1e28675161216846aa84ed1166268c4fc810702362d141f0937117662ae48ca81e5074e233e06f81308ceb2c8458d877f164e515c34f8a9d14da28dc33a86770b0a233c21f8b4711d633141578a2d03fa3fcc4d14cc58eba1d545c589b5082e266497348cf96421dfc58d869f153a29b46628bb3094627ec4fc8e4911e626cc6e29371145a233c5a3509186924242613c43f184d076e02f8b5912be076aa34c789098a1bc20edcb470af2076aa2dc44b08923e92a2ccb470af2077434b4b458ece2d14272545795162d0c408545595a620a456053b5a52e166c8a280fb2769512e04d809d08dd51160028aeaa23f005488f5257945216cc34a86930582495aa20c5810a89500669d8826a727277c4c789d7192607945f9869b0a5a4a62973c4e516b149660838130a40f199c3348b4724a62d62826c24d0f1638ba5f1c9e110ea275c6498be2a0772bfc25193fea00b275c61c92529ee730e4783c767100d395e01e803b0ded194e18f865280471c4424d8e57004533f65ac892119fa2d1a64dc2d91935309e929925897c739e44e9492390024b9a36ac00b0496131c37b44e589461d9c36543c789ca1ccc1e38acb16321b545f18d551646248c41989fb18fe1b1a5f1c9d70d8d1b5658c8a691532409438887d913ae27544ef8c931aaa2fbc4c78b23124620c463a87871ee62bec6d7938b0cd21b5487c821b12aa1b342bc87611ab2078c34d46d5a04a2c643ec89d713aa2fbc4918afb067220c43c383a917fe324c32b85a1185a2f8c6ef86cd1e0e085c2c58935066a2bb421193930daa05c46134f738ff218fc95d87ab027243249c54f0798ea28cc5348a991a6a128443186691d8d2f8e418878718ea28cc5348a990ec219a406c49238ff210dc9e983390846282c4e6817902e20f245a08a290c7e0b6436a46378aa647da1e3c4e50e664094388877f0c6e0f1c7838a7d149a248c1d58aa90fb227745b88dc504920e2c3318ac492471dfc3ed8beb13ae27744ea8b7117de2a5c5d98557087e06f40408ec711ba2edc128847f03f624d21e3d02507520f1a2ebcc93187249b21e3c77f0696184c3ed8beb20ee275c4ee89d513be27846268b7117de322c43a8a97078e20142eb805300a2026c02a8099013a42fc23883391d9a085c1fd841d150a48d41b9892301a20ec409b8f728baf2ecc0de85571366092c126803b0efe29fc76388eb176e3b3423f85d712690f1e3ed89d517de2ecc4ee8b71152e275c3bf8beb0496093483b834b0c260f1c6aa8aa0878f06f42ab89b3187200ec53f8ec711d62edc23f8935078e175e467805d055e413223fc5570bae11fc26343c7878a0f1c6cf9438919f24dc47594008c6f1dfc2728733204a1c443098a951592233c31b83a90fb6275c4ee89d513662dc45f78a9726e22ecc2ab843714fe510c49b8a0b053e1d64847847d0a29233e3998ac90efe13948128711119e0ea43ed907713ba2dc4802938c919f0d2c1d48af9163a299454a8a2f0efe40943ed907713ae27744ea8bff16e22fbc54b9371145a2ecc2ab8a7f037a427c7638935176e2f8c46783c718792f8e57c8009015e38042634a09882211aa272c73309ca40943888a0915962b7458c8829044a0e8c3ad87610ebe1f6c09c89d7192a3efc57d8add15960e8c58c822517c53efe3fc863f23fe209c068920697c71f6c4ea8bef13ae32546498a3314d22a647df878517c620cc220903b2763038c208836097c71e143c387db13ae32545ff866917c53efe3ed89d517de275c64a8bff20ee20c40de843f0cce2f8e5198a691532356406c832f212928263bf84e50e661c44504865717c6166c31f8cf1184e1eac09c85cb23fe182c8154be38a7627745b88dc513aa2fbc5d982fd0efe282454b8557007631344eb89b3192a324c7ef90250c263efc5f193b115022afc56a8a7f145a10f46d788eb126e427c49a9401919e002428a87530eb21d848d753b185fa06f42ab803b1bce)) (q (ReplayFast.packedGroup 6 0x4e545708b3106721f546ef94310d0229bc9a58e96a863211c6cd94038f2a115474b53ff8e221f649cec9d7187250ca88cc59b0ffa19ec6cd90330bfa50c2819c67b039a13b2467d025049a1c4442988cf0cae19ec88c87d913ae27744ea89df187233cc4c794331a821f1c51d8a7116462c745788aff0b0a40ec8868e1f0bb61d04199833509862b3c4319032a2330934467865710a61eac09c87111b92275c61c943322322cc49ce511995e22c7464a94a697c738f455648cf849a214c81287fd0e222f8c6e489d713ba27544ef89e119262ffc61c8b7119e6263c43a9433147629c45508b23163a2bc457f8daf119e35042c28e1f17860ccc6cd84370e822b3c1d49371201e475c06c8b590cca07744ab9118919f09344298be31b92275c61c94330e22324c58e8aff1b5e2bc45918aa114e228ec4ef898f13ba2dc446790250ffa168431a8d9b09da072478881850e822b3c2299371201e3a5c2a3949097c7233ca52824d0f5604e43fe91451a7a5044a55817a919f093442990250e22500c6e489d713ba27544ef8c9317fe30e45b88cf3131e50cc51d8a7115422c8c58e8af115fe36bc4678b0b27fe16142508e1f17860ccc19a874126ce3654567895507524dc480794590cca0362467c24d10a6500c6e489d7187250cc3888c93163a2bfc6d78b23154229c451d89df131e322c4ee8b71204a1ff42d08d9b086e1d042768acf020e046c1d48be326e22aeca4481e5119e5242a01c24d10a652946e489d7187250cc5788b1d16464a5c16087ab027240943fe8d9b086e52a44eb8c3928662c2c5788b1d154229c451d89df131e27745b887110e822cc45678abb273a500c9b8866108024e4ca4854ad817e0492a54caa11476278443a89df131e44ac55d8e3d03ca4e4c1d5846b0d3610042a68a16a94b093442994a52952275aa55c1c91b3552a664a8c3928662c7457894a795c227943a08acea94b1c443a0853aa8ab2bac576869f28a9528e00a8019293d45160369144a76b4ed403954a18ffa19ec4234d419a822c2aa4fc9c5293b313c4bc549b88a24f2400c80151391045608a8040926724cc5d954998f8a4252a4bcad3074a2ab2a4ac1790119524e30585ca97cf166c5f3547b873e2b727d5c5a11f554f9611b945ca763168419c886f0716418433c867d01094b5611b8072a3ab0feca2e4fab8b4e16a496a4b6d955a313c55d424d8e8209343998b2916da51ec5688657163e2c9434f871107521f6c4eb89df1926263c0118fab0b3618fc2e5860b22393eae399824d163e2c945948ad107521c443ed89d719262c048ea8af31b5e3eaa8eac24d0e662c0459291d516522b441d493b0a3ab51ec3fc842323aa4f92a47c0b101cd523630591eea6cf39bc9b38b56a91712f460e4b6d849a1ccc58f948d16da2bcc1fd8b2929162b8c8c1874115a1522ea46947b1a7609343998b2516da14945798b291f571c443ec89dd163e1a7c3a08ad1201e523a5b6d48d28f609343998b25291651eca4684270ff210945148b6d258e1dcc09c84231f55522e594842328be522aa46d47b0ff2523492e824d15e61ccc58f8b250d3e2ca4388863f14522c0416087d913ae324c6d7948f8e221f644f0887513be263c4ee8b7114ea28fc552874115a20ea49b894892922078c200869b291e11aaa48cd6f16b222344ab81dd2405523e21d8f4aa91b51ec12687f916522c9439991d527ca517ca458a310f56209aa45cb0127632ca438887db13ae324c58f8daf15c6379c4ef898f13ba2dc46268c9517fe1a7c53a8a3f154a36d49d853e596821eac7da51d5849a1ccc58f8b250d3e2ca453a8a3f154a1c4431f864314522c0416087d913ae27744ef8c93192a31345b8898f1b5e4754571945f1d124ec63a08ad127ca08949b884a129124ec436ac69f1ade2d64018894116ae255ca2c86650da94756388824d16021ccc58f8b290fb2275c6498daf13c221d44ef898f13ba2dc45ff82c1078a1fe44028b2506960cec8ea948b16ce0fdc21b82d922de0e6423581e507622af2a45c24d164a1ccc58f83c516020b0459487110fb2275c5ff89dd16e2277c4c78c931b5e0d2c8ea869f02aa0d2c38887d913c221d44ef898f13ba2dc416083c514ea28fc552874115a20ea49b894892916078c449846b01a210dc0dd548b9ade2d6467e888d12ae06f4a2c54898f021bc42ab8c2ca3ab1a7c53a8a3f154a1c44490910d23aa063c0f185b30d3615342bc89550e82250473786d515a151f61eb83dd0876058aa3dc733049a2cac58f8b291f5a201c4f68c7f0e824e9aa36d08113450c3618683f2a87b0cb470f5385980e39a298bc7f925cf18fc5188821079225c40cb914f23fd45b611283a322da42066498c95210224d290dc01b01fd334666889d6849b1d0412651fb9bbe0d243ea514182aa390a7dfc3fd073e11a277bcae7065a2b5a6dcc09f01361a6a42fc34310bd33167ec8ad298db0d5c2da4b439bce2d0c20c4c358b7216c40718db8916f107c11b833b06e519d6046851c89830fec6f643c7989e2bb2126c733078e2c8458d8acd049a1d6c3d586750ff21dd43b98a290efe130441789fb133239a456f8d3b1049130633a824d0eea28a43d583c70e661c4432b8fb5186a33142cd9140849b0f1c5668b210e661c4409c86750ff21dfc45b8aef198a20bc5008875049a) (q (ReplayFast.packedGroup 6 0x319458f4d199a323802a07c7770c862082906c631241a18eaa03c8b31b85426684c8b08a8071de411986e6a7ff08f437353b595961a9c5618ac5157e1614a1e537d95ca2b4c6e18aaca5d308eca0952e788524f92940c091003a146c0bd863aa4fb0b940cb8072a48744b46bd91eaa3532b6c34f8adca2db28a440e93e4a2a70ec409250918ade15ac24c808ca0771ff42b79242a067454c1c94f03a806212a69ec1231db933f657f8b0b1ac62b82011c733004530b63fe8d2310912a2e3fe84510112233e2d490908f671e54a3547b18a6e18ea276cc3b28e909d669e91ff03924ee2011c24d04ea008c272c8530ffa4ae410dca290eea3f0a011c023049a09d42728dab05da19ec340867f0cae2c9c5908b1b0ffa13b419d8d5504361ec467e421b931625cc3ae8b090d3e2a7451b871115fa16146a990a10bb61a547bb89ed016a06b44cc87411bae224410d8acc89db2c9c58d875d0e222b7c5a689ed2352233a272c24d0ffa1ecc13ac023049a09d4272945300d636aa272c023049a09d44298d2284eb008c5778b2708062c8458d869f14da28dc12687fd0e2230b457e880b13da279c4f8899913d233d4724898f09ca09d42768b091336161470084a11c3e2f0c05783331b2a255c6918a8a84eb1c445938afd0d3e2bbc201880b13da266427289f1131e392467a89e913ce29b451b87fd0f4a09d47a18b091336161470084a11c3e2f0c05783331b2a255c545c5791b36195c34942758e222c9c57e869f15de100c40589ed133213944f9887513e2263c7248a9d14da28dc21b8741159a2a2c22a84531f4a151c9b888912922078c13a4ddb8f2a2122691c7fd08aa114c9ca8fa4985b1c440118b2716362bbc2018d9f13da27c44c7890d1bb6126c1268c2d28a6195c3a08acd13ca2b7c5988d5f157130b63888023164e2c6c57784031b3e27b44f98875121a376c24d84370e822b344f28adf16622ae41d3912e919f1d0456640d9868233f2011c24d0ffa03640118c2d0676233c33f868119fb1134974927c985b093406c84ed204a1c4467e88cf0cae1f644eb89dd13aa277c5ff8c9516e233cc4c787c70e8230b458c8ac915f22c1456d93710b0a42845e185db0986348a777c017003225fa691caf9221a299451794371b6a1a5434981ad0a5a4a02616d0250cae1a0433f8fdf0fb2277c4c787c713aa33cc4ee8b7113ae324c7778d231e0629a456e8afb025e379c6d7858505da30b42ed4f039fbe348c3ec89df131e1f1c4ea8cf313ba2dc462689d717fe324c72b8f031b5e16148508e011f4e2f0c87e84a10d2a1a4c0c581ad0af200c44ab8abf1bce2d62781cad5284a2b0c34a86931bce448c0f1852d287d3bbe5838af5144e29745628daf221a4dc48049489292113b633d84ec99fb093446786810cfe03643fe92e7004633f45238e9699fb1c443a0853b13ae30e44d08eef0a75233e12687fd00461ece2268d9a81b3008c1e29025049a1c4442988cf0cae19ec06c834b0f621f644eb89dd13aa277c4f08c9318722dc4679898f10ea1f1c3a087b3147629c45918b1d15fe2c2c81d8acf221a161485083a926e22f0c8048b5928de33f23d9cd53145e299458c8ac915f250dc58293710b0a494c349880b100e2f0c29682d329211ec619d824d10821a0433f87ab02721ec43fe859b0faa1ecc24b80191b9215143a093b522d20acc9be4dc98c523c0a06cc24d119e19ec32b8853204a1c446e487d913ae27744ea89df19262dc4679898f0f8e036451d8b23163a2bfc5708b0b207616146f38bc324a903663ec89d71872354c3ec80d913ad372612688cf10a640943888dc913ae27544ef8c93187233cc4c787410b5a40cc4d08b1ca06719ec32b8d5314762a845708b0b159e4e7c6f38829280e1d7c6bb84a5127e443402f48cf849a1e9497980228dab47fc502837704624a5a06ccb1d1d522b6a011c24d119e008c3a080d90cae19fc340867b0e221f644eb8c950ffa4b9c81286d520663f7c8b687d913be263c3e389d519e627745b889d7192640945758a1f14aa2bb45738ae5275a5154560910d1b5e2f0c3b0937129211b563ec89d7192a1ff4973902514520b049b68fdf0daa45b69ff832d22da2be49528b04a2db3f7c8b653ffa25a114c035516d865a45b49528de8a2db0cb457a916d15891b567ef87d913be263c3e389d519e627745b88c4d13ae2ffc649902515d6287c52a8aed15ce503c57293ad15822b4c88684a3094236d45e193710da937a64f28ac281b30934467802316ee13b43fe80d914524db4160874125ce1c443ec90251db2366c3be8795086e37a47ef87d913c221d44ea8cf313ba2dc44eb8bff143e29545768a8515ce47ac57293ad15822b4c8eb81a917864dc451690ae89db1ff42d094a109da4e546cd8795285140ce6f58fc724b937a63fe80d914524db44ea93951db2366c3ca8de90b06387c1968fdc9bd3191432187fd08aa1e769ec80191bd1036676c879d1bd5008e4679025049a1ff438880230fb2275c4ee89d517fe30e45b88cf3286628ec5388aa116462c745788aff206635042c287411c3e2f0c567833326e2403c1d4939501b206a474b934b8f2a44662298848a0671ff42d0867b2942366c9ca879520663a5a011c8cf204a09343fe87110b3644649ff8b1d15e21f644eb8c93192a008c3a08acf13ca) (ReplayFast.packedGroup 6 0x2b842768df481ab2bf457f8a231512296457a8ad5155e4ecc1cf8d5d18be100c50e81e5065a275c4f087630eca10e461c8c95126a21d420680d50b1e11c45ac90e9199d33c61968cf0a6ff2ae455d937f155533c65af83fd22c22c9a602c43d1d9a3014721481b90363e0469d4ced8c0617d4a1685f297d30ee46764959887a24ca149c95910ae52243f584bb1c120a4a25dc8570ff233243b68821097628a2439c4f30f7d0a4e439895910ae52243f68399201a4724a5a87f90526190c3228a290792208c1fd82e10f6e3e543cd94bf011e0c541898125072e0cac0028ae515ce2b4c4b68aac89770b8417287bf09e6382a149c8570ff22084678882507921dcc2d381970fda12ec319849517d2159c2af82930a0521ce4ac887310a21fe4425831529123984a5a93950fda0e648068fdd267a11542de86fb1d4a00548f5812f005e27242c280e107fa1a9c1ad94c5a87a242268ac7f9281e1db468a4983917a058a4acc9590766260a89fcc4f206a44fa77ed0c11dfa444c5728aaf080610f40f289329307260c30194890fd6256442a94c515e22bfc5708b2b276e50e4a6454c592b2260c86683b727bb4304a5982d522262b92860d0c1160125664c18f5912b13d965728afb155e2c047ae8403087a3b340f2893314020e9c43a8ac308da08ec7b251139dfa4304a3a89ed13ce27a45f7877f27ba2ec493d8aaca1832b8c5958af329aa2af26e6c23b28b9363e2c88dcc9a9708d48894cef8a7e1b823fac3c10fe9260e4c18cef16562bc49c78fd913f633d403281071b1e2564a4483b3067238c46288ba51d42352c93e921123b61f2493c4d8f93062bfc5858a7114762bc44ac86bd15c20cb46778b2b271e3b8c7ec4cef93061ff45c288550f263c0a4c1ccef1306530a677c9592912260ca6694f319de4eb457983b3067238c493e8ea123b61f248604cefa9125334677948912b2260ca6694f307660ce4750927d23b61f246c751dba3b618d26c7c3391a9649e48d381071b1d430653194589b1f53140f28c4f13da279c4f88a2113d233d45f7898f0f8a16c4a2c869b09362c342ba8d8f218153ce6778b0115ea2b9421e8cb913fe263c3318d5f155d53364c18959299a53c65728ae715e62b4c3318e2d1c622ab2a66c98329120014a66860f07821fc2510c9ed13ce2fbca2c8ce914415336a7786a72999531655894c5157953be57a8b0115aa2abc21e915f29db414465c54eb877e1d424fac9f528e953a651089eca9cf0f043a849838ffa52245c28ee510aa1e543c9860f1096260ca72c45523d5260e3fe885510962e143c987952912339c2de933d08aa3f747528015065a260aa71ccd315c1538625e857509fd536e8128934a3b718ec731853724d2476c32a4efd95da2bec56e94d5156d25664ac87fd10aa4e545c28f0312b22154a4487ed076625643fe885510964e545c2879529121fb43be90251dfa50ca8b8c4550df53bf621b87fd13da27a477e83b908aa3f7493d8ea49dfb279c5ea89ef136e2b9456a8efd1c8650f428581550b0618ea77ecb8f15f128f61968fa292b3256477e8a3d073243348b84a3d92b228f45788aff165650e41d98ae1276e53266c083c1157528f677e895907665154a3a89ed13d228f4571941d24f60f0455e4a3da8ea27cc43a839929922b4c89f8a3c9dfb2564a6183b3076e0014a6b94b292b3536ca618efd12b22bc457f8b1d16562c2c9c78ae10d3e537e2c294dd9fb2406c4fc4efd9dfa2c8c59293d3078e279c5f78cb929b62c1a77ed48917fa3bf293ec0ff06ea0ddc53d927ca9b752245fe4efd8c2625645788a3b14e22a8457f8b1d16562c2c9c794390d3e16147ec89fb13f227fc4f48cf511e6245c4c78ff500ca176c1998335221a041c26184c518a22e9443288630622230c4428457224e0ffc0d483db05463b1a4acd489298e1fc43079025286627b44f389f113d233d45f7898f112e51647d6938714ea2bcc58f8b0d19d22af47bb84a309420794199833510c63bf434d89590af13a8619c85a90b4e3a84a378a3881ff03040ca80fea9b31c544484b6f86561f145b78374a9af531c50f8a8515ce2bcc57893ad15d6198c86c9475105e32e44f6878b088227a467a919b1b6a375c2ed54cda99a2cac55e8ae329ab0cb45af54cda9a60cb4a6654d395ae531457054c9a992534c578947513da27a493d90cd1559534e1db8004a9932b94a0683c12991531ea638ae4a9a351d4a67ccbd24f539c659594391ce1533670a94cb96164e3c7168aba9c2b51d44f688f30b0a38528b8caed16462c949e98ab722e20f1aa64caff16022abc56a9475206a457aa63caff16022bd4a62c66320f1530e5768b23164a4e2c83c53d195fe2c045618af527a22abaa60c5430a7a1efaa5fce6b003a16a491d863aa97b04848d354bb8ff23324a078d3aa9732bac56d8b1f15f22ad421e8d80a96f442c2d854b58ff2215c9b68a291fdd3f1e7e388249b4f10dc6d354b3800a2b4aa58caf115fe2cac55d8ae1295f50e46c04cfd99fa2aeaa55c23d26ca499c37354a981120234045879ca94f0cf46a554a5a8a22812a50c2df05c20de2777c0151ddd36ce10b8db2a9131cf401153d18cc64f42a37c2030085440e8818ac4a8b31dfca11545595fe2b9457c8b011eba1d7482e5453865624d2a1fc77f161950de4b38ae2a863)))) (q (q (ReplayFast.packedGroup 6 0x19fc7f48c5c81ab120c59086a701a910361da933a81ab120c57e8b0915de0354309834b081a16146e08b271b561e544298c2c8feb1cfc3fa4df99a9a2af24facd4d1569120e06a848322e61a9c5838afb0cae2c8c5768a330f82353c4f6916b13ea27a467a8ff90bb527d63e0834b28ea27d48b589ed005627a467a8df90bb545ce25d902496bf3a945af8e96890703542418b0715f61614576865722e6537459251738d0219fc0978fe98ffa39c62298dda9c2b358c55e4c5d802a006462e4ddb90aa376a62ec0171391120e06a84830cae317457888571fd22b947168ae698bb035470a84830cae0d2c62e80051ce245cc42b87f2a2e72c2ca6f8b2a9ce30d2c7388f09800a3a0642b91c898bb035470a84830ffa19fc340885518ba1cc425d8ee50c1e3a0262ec0d509063854a5f88550d0219fc3fe86571d020cb41fe8c5d0df62ac403584371e11317619688550e7a1fb41cc8c5d07fa1ff42c294c724ae2b2455a94c522e5495e2c294c9121224446798c0b131e176c3e384c5276a3fd492b53b5869620843ad8bf9276953261fe832d1a9a279455454c790aa4722740c32d15763a5c1fe8f090f2a3a0270ac48315fe12ec57c8657298e532470a44bb90ae1cc425d87eaa993215c1a587f30009531ea63873109763b92a63c65715f23854a5fc73d0c1e3b9270ac857155e07948e48ac313ca42b44884483900a0d2c2418a2129e2535a510c7fd0cfe1a0442a934b23d51ece83c8b0c89070cb4402848314423504a5f8805298d120e32b87fd0cfe1a0442a87b30e620cb41a58483201a3852a5fc5851b81120e2418aaf297b07947fb48d78b1e130c4b447b390aa0cb41a5943313da279c4f9890d11e621d43d98585160a38544f287f327691ece42a834b08062be44f293b50fe6215455783b71f3a10dc3d9884886bf35bc4428b5711ae036c1ad835f073608a2a16c43b1c85503e07185b281ab0d2c06a506b8b0e41aa92ac02724a94ad63ff92b4a557006c9554ea18b423a829e5c01b27954f8e33e93e2a657114c99542db83a20b6a976c7fb25d9474639991d0a49b1ccc92654039002233a9afc3bb26bd485e3fe9216a53f0d1494f51c1868a4702018c7150061116e1ce845aa0d7009c8354c738ab631ca0edc7c703b549563e39254a7e31c644404f75813a3dd2784c39d1e1137e601e8df89e531b4c79452aba556060267bc4c519ed4f2e1a294bc89eb0cec27a532b8f324caa16dc08f05b54bb619d92eca50f01c494351ad8e26397a6e4c33b235903663ff80d88c4f189c6e4504d8e2a413215fc801057d06ee03881baa28717248a153b1868e4f2a991c4d126454dc63539370a6bf16649af52178cf6485a94dc727253525861968960a4570e7c915539587624ec29bfc7fd2729188e3e7862296fb1fec5be5361a7e2356a954c59f2551380e35c8e02a63716648c9424f8d62093a97dc7130fbd49162ea9360a3471ad48d140878b3e021a5edc3a317b530ae1348c2aa3ef1ad4a0150e98ff2503a31bc5290c6d1b5e40086d6a0230cf497d4b418ff62d027ffc52923ed2a8e3588aa29d67211498d4e958bda3aca030c2e900c1370619691d91b8131f621d81dd18f93a4604d809d08e1348e3328ccf83ba1a52525c43f0f1620da206ca3714da2c8457e8b0915be2ca4a328585065a0ff421e8fd913f627e44ff8cf511e6245c4c783d50d521aac9f7910d224e439c80840d581aa0a4c2068aed15de2b9c5698d2713aa2fbc6358af310a62ddc76c8dc70f2a5392206c0d5081a184c6678a4b15ba286c5288ad70d4e16145e68ae3000a50dc21e866304da3b345de89fb13f22804199833519ea31fc4d9887507aa176c6fa84c50986365400688a911f225440878d8900f6077415383cb064211b25e6cb771fba371a525cccf065a0ff41cf87dd13ae275464a8bef1af60d6c525843d27463f62525c21705261f744eb8c95179a2ffc649832d0ff252246918b07151a297458686a710a624d45bb85830b5e3a44582876d1a2a1ba435986b51db2371c52580209d231c4c951821f1b5e30d2691c32d254a3a4434e902510a63452667c29316422c2456f8585065a1a9c49a89f9199e49145944ccf852613b64298d231b8d103606a829329122bf457d8ad52766349c19689d713aa24d45f7840d160210f4a0b440d95ea349c4eb8c951af6085c2c1832d07fa0e7c1ad8a5914461fe44298b77081a049c2768af90eda474437486b30d6a3b646e389c914971e549fd801489db164469389d7192a35ec4f0887519260ff4196839f23064a8c10f8d8f113623dc74a80e6881b2abc50e84371b8d035614990e901aa13b4667812729861034a2c89f91872350421e8a4b1ffe116457044ed89da0a4c7488ccf21d32bbc5788d6d15a5333e0938293199e1032678d1d928e9333e3fe948914962b7456f8ae115ae1a9c2c2947513ea27b424d89e919ea31fc4798e010fba0cac06883991fbe013462f84551fba15fc0c9c503097a159c2f081070292064c0f4819f0c65317e42783910f2a1e4ca384a4b865a317c1cf91091646292c5854c5f865a2c845848b270b0a53a46e0440d95fa2bfc57d8a2315122bd456a839f1a4e317c201832d13ae1d8c3b28c39192a3fcc206835b0b22443a276c29301aa2bbc5729497275a2ab47238ad281ab03549bf8cf115be) (ReplayFast.packedGroup 6 0x232e465876f0e620ecc6a594091c1603ac29f8a7327e52f461d9833b1002086c436904b234e169c02048cb877e051a10dc739077a49e20a3c33b22d245bc1ba823d01ea01ca055c0ab15ae086c8938b0b15ea353c4f689e924f638c455840ab84361f5c06a8fc701562b744658cc91646104c40589ed13d23b543988ee5215221543f6937f0282051c097868108a23cf2465c585164a232c25d8b231a9e279c5f78c6319720c048ed48cb964a12ec5e88b2281571f5c06a821b01561df47e3917311964bcc32b8e2d18a538760418edd1c3945ce7e3821b015612ec8b9925715c644e44f689e924f64be67188abca4af1e243c5896723b7198c2c28d4f1c5a27b44f889e919ea263c6da907f07aa348c3e38996a2e7086c05584bb22ae2caa8b6d1b1057102ae05587d701aa43a6400844d10aa4dfc425868101b102ae05589fb21d202ac89389fb13da374c89ccd4f1655449e25d821aa1d331ac5714e0586820e3a67ec4c3279d32ae43c8d6f0092088414049918226110a055ccf513d23f1c2c2821b0fae035405587111c0a33f457184bb07aa2b840838dd31c02298c06887cf0fa21acc35a8cab132133f67028fc7043643a467e821aa1d327a4718912699fb38c425d89e919f938167e3821b0fae03546648e05100242a442a937f1d2e1a047818b849c0b27a4465927b18a738c440090a910aa4dfc7fc8ea49197200487440ab9c9233d44f48fc70b0a1f5c06a83c51c0a44e46298a5114362b8c55f866307aa28b42ed84c31c0202ac43388cb1779314e10d8e311f8e16144f48c5b2272381410d9127097633d44f48aa100ca4e3c55d8c53159e043408585db1aee13146c89388a2731f5c06a880121d2086c71887d701aa086c70289e91f8e316c66488b5100244e455d90a910aa370c9bf81071d2e11340bb83e4a27339244f4927b1b6a29e455490a910aa28b49bf8ea50d4e4dc40d493f89c0b086ca638e0515c6198c6e989ff29ce263c6fb4e05843638c47e394c704361f5c06a84bb13d2449c67a8065271e041c70282492711449e93d8bd1157943a6854885526fe44b47fcc68108a2212a7e3c7d701aa086c7e38afa9f57200443683b71f5533264288cc921d24b1a7e3cad510c23d744308b0109762f4457f4861900242a442a937f10c23174340884a83c3078434a4f319b8644e48504e05868238126efcddf20953c264f488b5121a116a74fc80110424be44114bd19a9e33ac6e94b5f8c1e2f42430c44f293518be74d8d4e8547132408785e084371f5c06a88010546215c10d8fb487cb0d041c88e9f072d0a8e15183e51502286c56e8ad715aa2b6c5708ae321b218ba1f2c2a307ca2bfc44194ca87cb21841f28d4f13da27a493d888315610f9643082a316be16141f2938d1d92353c55a89ed13e227a467a898f1336176c349849b0e7a183ca7043e58b0a353c4f689e713d2466c5f78c631b6a32e421f83e490c30a8c5af8af515f6218457c4b5f9602353c4f689e924f62af4441c3b90b2f183c74942a38fae035440090a910aa4dfc15186810b2e44b400a8c5d002e00bca5f8b5e85472154854884b08a244b41518e9690c33d742098dd319d6367a1f2c6630b0a353c4f689f113d233d44c78ff51336316c83f87c710c22512151c8552152212c9e48451204a005462e80190df600bc4bf85850eba3dda126cbff1872220c4cd40d587ca03545778b211e121a9c56f8b0916520934a328b2115fa161421e8fd913f227ec67a85db067212f41ea810713fe263c8868a0110ea27a430987b3164e0a8c3b68fc71fd21ad479883b1234d3cc655c8611009e07947984fe98eda1fe4371924d27c13f1ea5d87f922da08ec40d88268547130c48b8afd0b0a29b454e8a3716363fd449a833506662d5c4318d6f11820ffc89383db05860a8c23681dd1bad3c261f28b210d4e0f9406a8adf1e122c9c7b2c7fd10a64db45148fc71bd53c2606a83e515fa2bbc3fe8b090b0a2b7c5368a37100a1ecc62786570cc227b44f8948913d242644c7899b1c020cd4199849b01a23c2458d8f6509360ec41d78ab90c22013c0f285090aea1a6a7b2c32b16de352ca558a7b086649a40cb91db274a1252784cc4f13e2263c4f689e913ce3fd42509367113625542bc869b03ca078c07243e581aa0f9456e8293296a530c3fe8f6487cb1a9c1f244838d561aa434f87c10806202c4f689f113d233d44c7899b18b6380483f90a10d2602ac8f2902087cb03541f28add15da2c1c57d82930cae52d43d98b2287cb0a4c06a83e509062b4a510cc9f07a9120e1d98ae715ca4eb4a5a8af1144229dc5798ee918a2041c78483d487cb03541f284829e1325cc5cecbff187224d471b8b6e8f67161462789ed13e227a467a88f3131e316c4cd8e0120fe35dc19a8333221a1a545ab81e509f7226c07243e5852613ec1f294b51e110f9653b8ee90cae3fa46288107039e3b742b185710f662c2c595943907ca01923d9cc51232e0ce41d987b30b0a041c39e87f10c1e177c0f88973040630e4135869105062e727f4d4d315c513ee14986810cfe1ff427d87fd05263d9633f86811ce23b740418ba489f744b47ee8dda8907035456a8483296a13ea616c26b047607c23a8c249232d13ee6168af90e622bfc1d987f10ea24f447b2823b09f64b6c7054c2d8d7a5152241c2930d02)) (q (ReplayFast.packedGroup 6 0x4eaaa61c6b10f9e13543018ff90bee1fc409f804ea92b023c0448349208145b669b80169d0f3a1c41746bf804202ac392942f22da34dc35f8016a2db2004055802105b61c94a1793db22da531400a8d5b199545b6392942f003a45b2a17c56d0ae21c1a8b6c68f265e4fca820d16d07f1385618483050e11356e185830f0e111b5e4cc86d106ae23ca15fcb011c2a2c32010c80101561c9474f82bf0f9e1ae401081791ab61ec431d8e630126145c36b40218f9e50bc01047b1900205e43d88d5a857f02ac39294951a6e0afc0489040892b3e6c24a8f9980de3e62a4ac0ab0e4a2004a0182bf0f1e4f8c383863b09b2525215fc2bf01561c9422593da8daf195415c81a50dad21de15a83f68f631ec443b54bb89de0a5aa01c5a70b5253129edd3f3010a2e1c3844bd98ea64f6c41842bf900202ac3928e9f28062f642d0942f17a6526c15f4bd99d3e500c055872500422f64a5d50418f1e029a010c6b70d721ac44de8043004201144e2897f0cc6410438654bb9d3e02ac3928801057e0d1c69b801702ee46c41f983f9041652ec03781a5092952ee8cb8434857f3a7ca0180ab0e4a2004a6285a7298652ec24782bf0c761e440b887090caa0c142a1853d0f71531602180450e15530e40086310c6a05dc9f9848f008952ee74f8e6301561c94400870b0e0e010c3c88e4d0b4e0ae40bb942b1f360fd2a5ac4d3249d52ae2b585671c05526e1a39382a8ab006400b8fa2a85f1adc35c8fa2a7f32be45828b1f271a45429f9c70b1c9a1c1a9f1c56b0ace1c1a9eec3b71d6d4f462b384fea7430d1c400892307e20fe417093a09997200466553cf9f560fc29e5c6a70ea94ede35986b501154ed635986b50119332e1a48ccaa4e30ca416b82e107e148661738244a3f73bcc370853900e5444e0d7846a9de71b9417386e0815702ac2d0819b0cf61ff4301942f0bea215477950e9945e299454a8b5a9f47011402085fa9e7b046c1dc8f3d20c13bf622b946a951f0c9412e829a89770f1c59142939abe2db20cdc19b01562a3c149867d0cf20ecc87485eb1d250f0639f83c083372a3c1498657015612ec8898efd276e50cc0cd8fa321813bf639f8efca227396c0554fc78fa20e5a25dc0ab151e1cc425d8efd276e38c49ee4efd878252c48898efd155e0e7456a4fa393da279c4f48bef18d23b5a6a1c6b51a850c3618683f6951f02ac301873d0fe23a7c90c88010b420d0493883b325c23e8c7fc91fb09a2133402292d704260fc45478f9b0be218c4767851d0a66428a7d1c3410c06168435986b516c633b47d18fc6a72b1efc3da830906514e4635986b513913a7e42b8e9f1f6a19141e449a19aa626829c4d4cf1a9d4cee0708136a4af29043704959877e459a1e0c3c122cd13c60f283fd12b1066e30185a102360ee48b3819b09e217da874d0e91749066e9ca811b07724f2c0cd52198156476e3018cc2a1d3021462841058346041279bc3b71e6d3b4e31d8ed30c69306e1db8c1aa19b07946574a8f951e412e10783969ff314142468e7c9f8f19e433e801727c53ade1a084491d6d32be34c8caf18d13e8e0bc88010b423e8c0908449019e0fcc0d08104991332246e14fab85d210d2697c11b1a5d3e8e1a090cd02360ee4830867925ae469a79ec08507252d8602080430725233e25786e09197442c6b048618cc620cc5b08e0087c7486463440ab8fae03541f180ab215221549bf8f5d0df502ae1f18b070fae0354055833b10022c34a1f86a710c22c2c4658b051aa61d7480989ef13ce195c4db8bef0eaa20c414f8437119e0fe40bb83b318a2165c092499184764e42430d4b501550f8e3eb80d501560cec79e94b507c6264457d8af915fe2b0c4308715160231ac1d985d713f126463eb80d521d226427aec8011ff1264605594b50b0a0f8c79e90250fae035419d83c507663eac1d9861313221614812834b1f8e412c7d18807173a27b44b989e920fe316c4cd8e01094203440578a0503de0cda1f1cf3d015652d489383e315f62be45808f5d15fe198c809517390fe1b42893c8551c0d0f8e2c280ab077a52d479e9025239221541f18fab964a2c8c5ce897313f20f546d3cda719710f8e30987d701aa0f140558f3d296a0ef48e488551f8e26442c29025069620048258fa3173a201c4c589f913da26644f48b6f1c02034466d8217045a1b348938597157a3a847d581e50d761a5424b86570c760f8c0528c50a24f46e43768dd2a097161451d8b2b271e29c48ab8bbd18d627ec4fc8cf513660f542ed8755016a130c0fe83369f8f2644812834b0eba161451d8b2b271e2a848ab8cf7105e2ef43b0875f13f627e44ff8cf51366263c1ea85db221a02d426188851ade23344a481fd1b1126462c29025163e2c74a1889911ba53ebe225811d18a12d962c28b649eab21546734a8b8d022a2a42ec75b10b93cf63eb80d50156232c19d8801076611343f48c511e7a1acc35a844328a205e40dd8f5507f13cf605587d701aa0ecc400886d1c623a82465c8cb01553b56036823d10f533268b4880100e605c427a4bd18ede3cb24c8cb9d13f1232e39887d701aa0cec40083b31a962f443e786b31196264411d823d0db6013c8d380a5088613d427c91691f5e314e2c08502932345bc3b784b51c15232e39883b31a962f4435987cf0676232c11d8991234d) (q (ReplayFast.packedGroup 6 0x1a0400a814b0196258694b8323096e1e543fe84531bbe09a4386831709c20b743dc46bf89c21ee2312c72700450ac656f8aef16362c845fc8acc819719fc3408265002a052c3fe914f018e032c96992a912c1052e13286250e66052c19f941101e64a5c942882882974b4c13286250e6619fc34080150f2a007400d8657262e052c320929729ce290419186e90f7208e42ba8cc112fa41ca0a5c7330f2a007400d859b0ffa0ac48ff80f10296290428e86e900e21604978823e8c4b19fc3408265002a1e542cd87fd0c4a0cfca0880f3252e173c94283231bbe1c9c13486bf179d330656f8aef22d62c9a537c269218d189633f868104ca005431292970646006c00e879525a6166c3fe934d1bbe0d1422989610e4e4bdc1348bcf28a20f0c18b85cf139652ea4b0c4531a8d1afe27487b88c4b099433f8681002a1ff48ff80bf018640c46ef42b1803a4c5c3fe817924020d2422783f31f321472132c6810cfe4c5c9698265093612dc25582b11b56020c74b801727823bbc0228713179e04ba158c26509561afc3ca808b056212ac045867b0b36523466042658d7e1a0433f92d3228a0994a3f8083002e01149bf8bcf0046140c2c080732a321892414c23d0dd118962cd87fd2a123c32132c6bf228a09949db8a4126e5099635f8b310cf629bc969867f0cae4c5c2cd87fd10521894132802312c20ce4786845307224cfc6d08399009e140c2ba897d0fba2c9c3498e8b28652586227952a90531afc8ff8b310cf629bc2cd87fd1052052c7868263092e022a414c44f06760e441cb836b06160fc235fc6810cfe4c5c9698829093612dc4b08dab1d2e4f0477787110e261afc0974961905212ac3ca808b12c20ac694b83230562114c9cc4961905212ac045867b12c23306537826388a6098c1a1839692c320a43fe84ab01162dfc30593010f2a19fc98b844f056e098c9d048298d0219fc32b931725a625846d5947f1d2e005c896804526fe20a477787330a0a140c30585751d4a35744bec9df131e1a4a414c01726fe011489686a10eba20a44be87410a0a182c6608ea492c319fc2cd87fd12c21ccc9db91c50dca2f44779860b252e47fc8158e0f0c72147400f823f0cfe4a5c3fe859b23fe40ac31c851d003e435c15e879508a639fa86bd02b18ed25862cd89610c4a099496980230cf64a5c98b865721ae4f1c56f8aef16362c9ca7b8b2117f22b3490f94bd15714f1e13283230f2a14ec229921f04ba39fc53789cb05620b7499f829701161ee43e884eb0931487e1da804d151d0996a8f8264a1af534c4b04d47a67e351a4b1ca8121ae29f2132cd9d218e099404549618f2a19fc98b92d30b361ff42e589632a4247fc305806d01a2383c0ca86390a3a007c24b848f18ee0af48a6921f15be2bbc59394f715720e744b0521f8f2a114c73f853ba54e14ec9e389d69cff0c9490f42e985d20b9c73f5539809a4782942c061250954de58e8c7916454d36305934ca5631cec958533f88a64cfa85dd0bb15c154d639086b11de554ce2b3848f1da554c63fe88d6a92701bc28c808902f5235e2cd949311ad42d611a90b4981f303c3ed552fa7524bcaa69c44d29a531563588c54aa5b26cc9e54b9390fe2e4c7ff550da2d25432a95c33b0c4d54a671e8abaa6c31a849b0943caa4f14b4349552595e250f457055238d422c72a90c06f0966258aa8fc6b70d72022a4b1c59b0b96258c8ff48d78b3618d481591fe8d531aa446b551d87620e42a8dc4131efd546611e87710dd1452656f93ef22923e72a89c44d2a25545e3fe8f430f3e212a14ec327046e0a726abc5751aad54566a98b18aa271ff41a092f323621e543c9951182ee3872a7ed4fd15c142eea7e90bb1a4d08ce35a82330dc5543e6e88b75253154361a38017056e4f241f8550b877649e2206c45308195426340867f28fe005c35d550795e241b457055058cf61ff404984dd263252aaa81cb1d15c220a4567550182ea3b4aa7fc6b70d7202229e3cc95187250cc9e38b1ca62f214c98b54fd9c862bc2a73c44f29ce022aa7dc347030d53e635884b11a8653e43ea40438d6e010aa7cc349298953de58d875d164d53d61128adea9e7483428e8ed300de3c42a78c25f0e1953a60f1846aa9cf0d2431354e586764fd420f82d907ed537e0f28ab4a9bb215481754d78f1a2e12818c45320613cd62298f34a7070d0c9c154ab9eb63a64a558674a9ab02941cb54d38682189aa67c453109d53361cd8aa8a9970d0c5bc546b8cfe1a04420946b04ba0e541c7834514dd51fe33f868100314dfe00a8019007d4d8610f8d8ea603166c980534d81da173a980c14b0b9942a6a3f8aec9d5f1c9435f4e9fa85e4f8c31d4a8b84c20edc72c8f2694ef4c045024987900200844c380910d0211440bb8f5d10a229cc1a383f307f21254105919694e705dc2288681011e02444008a8b2082169c19d8635092a398c7574987804202ac392885521524dfc35fc78d253913663cc808b099e299a021c79709b21c1a010c8010156008435f86b70d72010c0bb81d12929010e74f80ab0e4a1afc35c86b70fa2008453986791e7a010c00a84492699010e35c86b72606010c4e4808b138a261c5d29389225929ce400868f14ee29cc2b685630ae205e49b0870d2082398c1308329244601843dc54c784d21c329d5cf991f36) (ReplayFast.packedGroup 6 0xcb4a1e94db0d3a34520a5c67b00d6008c04382ed0cae052c2278a6d153a2c245908afd164e1a9c2c284d915be231c58d8d5313da27c44f48cf5131e3fd48a886931a4613147a544d996422c2454e8a371a9e27b44f88cf52132263c3129150889f052c03580230cf6113c5838b0b1ada2b5c4638d511609113e043814b0cf601ac01187950cae1b5429c88c7089e1f6426c92a6889f113c19d897d0b0a0bb44eb89dd13aa277c6498bff18723134679898f18b64544850907f139654542628c3917fe3554929899b1016348ca93841521d1272e08382ed16462c7488684c50e2636bc99f8391072e2b3c1cc83b104922e9c0ed8aba92fb2bec57f8d5115f1231e29c86810cfe1ff49db8bd11daa543466446d58cf601ac01186810cfe1b5483987dd0732036490f946a8dab021c32b806b0296159c2c282ed13ae27544ef8bff19e6263c8a890a120fe1f1c4cd86930d2a549c2a58579035a2d42312c331065e348c6eb456794462a2452c93b315f62b5457f8413073e349c7bf89d713aa278463f87650ec6325467988751e3621a44448d6f114223fc2b38e1f0bb60cc419785c389862d5a2b3c7c50b22363c1ac835b0432039c0f28d9289b30d0412e92b48297113c0a592b880d71e54035871d0b8501ae043867b0cae01ac7b286251a6e136419f85390daa2c6c58e94330ace3fc44f646d58daa0d2c4638b09164e2bbc35087b2918f09a497b8bcf073212f43ee879d93ae275461c8cf322a2350236acae515fe100c158839925ed14e63ca87fd089e05e46658b67060645a42c087b900c214e4900431795fa2b9457c8ac315fe0ea420191f885632bf457c91f915fd01ae33f86251a6e136400e806b056209a4229834518110ac669b8795064a097c15e8317052e13ac2298e7f05621ee218bc7951396091418b82e710821eda035c01d010e1ff42278179069201ac9d5830c8ceb0ff48c1462d877243da2e1c6b11ff515ce6d2831f1b06231a2b3cac908a64c3a29dcb5923ca1a4a27bd43d13a90c8e350943c857b1cbca7842b185ba0af20a5ca290c522df2065c01d1d15021e04380cb25a618942cd87fd0296190494b863d056212dc25585c92a260ce4786928529420c8c3c693a90f261aec90685bd20950c8e2cd87fd299e213c3dc93fb0afe1e72174d2a70fb50ac60a592970c82021c96986250562290441442b18562021c598814b0c7a4a5c32080cb25a618942cd87fd1e1a0ba43c687950f261e7422a884b0f520c8c7138da0864713fc28185c5009e08dca0942e9867218f4320859b0ffa533c42784550f3a0ba46ef80f317723a641c086d485d319042cd92810afe2cc431e92971eb605eca54953305d208c428185c52826013a158c14b252e032ca89427585be1ee20a5c08701964b4c312859b0ffa18c431a814b096e269c048827522860ac473593eb142a0ce4786820906f10ac63fe91430b3618d4a468631134e464c0528567275212dc7018cb31772512419c8381140909d62cd80cb0ffa18c4a97814b8b36021ca4687fd019618d431892d30c4a50448a290c9014a052c3c687950f26544413a82b123f61ad435994930ce90ac619c8f0d072e125c10786ba82971ff4065853b04ea213a043c2b1096612ac25b80cb262e4b4c2cd87fd0646021c3c693a90f2a1e4c318863b241a19049ec814b1d164feca54934904b20e5a1d2c04d23e5021e19182b1096612dc9699317019618942cd87fd12fa190494b82c1010e533c427843727f640c481a879d23260e9474c9072810f0ac44be85c30c821ff41919143096612ac25b80cb25a6189498b859b109e4fec0f484531c261e7427384f7009a50142b9814b0c5a2ee4a55838d010d25f615887fd06464c5c25b92d3019618942cd86310c6a269c0aa8b6d289210dc5f3897d198242e6818856a998312dc74c903120e52f9e85d8b2696db0ac43fe832322862f9a158c3230562032c96986250b361ff46608641252e18f45b68a4104663bcc37486b305be52a474587930afe1ee2745d5010f392db67458cc1252e0b0431e864106460ac4065931725a6166c3fe90d7109e1e343c9879d16da389e2fe8e2696db052c13683a5146e29b456f8aef16362c9c5848a9b157250846aa839d03ca279c49680111b264d8447b43a58ad6275c4ef9031187232544c78b6d286628ec5508a71163a2bc45858ae1164638f41d284392726198485c94908ad715ac3ee50d786463304745863d0c820ac49699317019618942cd87fd086e11543ce9031206a1f748398e990ad751ec2b58dd115b540d656f8aef164e2ae4a10903520d940c64eb89e1187221d45b694332a0d3a661308bb89d17330431e92970c820c8c06592d30c4a166c3fe8e8b148208cc779934d0d6652a2745c60b198218f432083230562032c9698625262e166c3fe8ffd1d161e7422a884f10961e343d4953902953a2e2bf850909fe0134269814a9a8f54cc31d4cc1819654c24beca9b22922ae22b5cdd11aba2ad2191c0cb06460ac406593170b361ff4318863502ee3a6429d923b0ad601c47cc801712c30ae4409453b81964bca191d513252d0ba62bf93d08563032c132c7fd0f2a533a0a5c53b29ee0ac2065d2d30c4a099433f8681002a052c3fe879516fe032c4b084b3229e4804980816f00e60c8c1748fca81974b4c31282650cfe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x34497490251632387c2508335066600344328947115a0a8a2bed48920e602443ee83990b0a01ac6fa839f15562b4c02684030afe202c4f689e919ea064e700899b01a2126c0c943238fba0e64191857d0672352c61d867f16a20e3c61683909877115499e801516c115f63ee947b073e3f741cc8df5073e2aac62f86a7065633c2191c7dd07324094a1989ed13ce23cc195857d064615ac22a8c5e8afb15f46e88df51dde2ad4414c45516a115f60978df508aa2d4455b4539862e16145dc84df04b6522422789d70a7230ec126c087187250cc19c8bff04ca01ac3fe8e011336202c403879301a2126c1fd875b049a213c974882906ea1f3c9da83831cc6033c194816f0f7215f432a4c3b987250cc132806b0ffa09343e786b30d6a3b4ca4f817529452ee626f806b04b6522422782650ffa2c8c5dc8793109e30ec3ee8dd11bea349c1d48b1d15762b845678cc925d203ac9da4c3b8ffa01ac309844f062e096c58584df15e22ee43c9884f086e151c59186a70b0a275c4ee89d513be278429c8bff136624d45b8943d131e21d419a83331875332619c87fd1e1a3b549d282bb046a352c1c0821490531ff466087cf276a18d4318816f0a2e2904414807299831ff478686e5046a4e9236ac339075e49e497487cf0da930ee5388a3b154238044cd8d2301a230ec58e92e9159e1c5c1d4937123ae3b1c82b889f07fe28740724c3b894200346ca8951168e3ffc155878317012ee622782651d2e11545dc8df51a4e2aec5a88ae097731ff40358265089e021c18b825b1616137c74b84551096213c3d4879f0efa1614a4489d713ba14e45ff8b7116a218445dc849b13352ee65dc86e90dc208d411d86b3138a09ac94f4bb996461a9c58e8713175e13fa12dc4df089e099403587fd04b62c2c6a08bb913da1e3463f884f0fba11541d4929d13962b1212dc31709be096c5dc82650f1a1ff4035884f08aa4a746608b6d049e099c9d28f0f28ea30ec8394cc184ca1e343fe806b109e115494e8043280a50cc4f689e918fe38043ee80d10732272c8398c5da5362f9e35c8a0497731c443ec89d718721c74a19425b862e113c26f826500d61ff43c68727109e10dc22a8e970086096c3ee89d7122e2ee4358824f04ce4e947878e9f02aa53f25dcc72704ca1ff4035878d109e115474b804304b610dca918bb91639096e1d5839f07522aec5708acf1966096c9eb4bb995e229c451d8aa10b0a1f7495289d713ba27544f0833317fe21d47fa899b23ae12849b389cb1ade403c5674317889e137c0438aff15ca0c5ca448bb915f513de1cf83a9155e2b54561833909ed2ee66b68c4f15aa27b419c8c7f0fba37441d583a915f22abc56184f78476542ca0480eb27210c5e0438aff15ca100c03587fd0f1a213c21b8a1d155e0c5c6b68c4f15aa27b463f87dd07522b0c6598cbf02264c0a18bc71d0e520c5a26fc087089e099403587fd25e611341a0884b0f4a1e343c98e1d14e605dc272801f07f2125421084df040a082c1098b5110f61fa430883af009e39f2276c23b0dd113963fe817708a20fca227c06b09da0994035844f1b8e2ddc8b8444f977201ac5bb844f0d4e021c035826509ca16145f38f65179a371c22a91eb09ee349a5f3c44d1b8d13966e38b7708aa3172227c06b010e2bec272858510a63d940118bcd089e349a5e7c23b07760dca4bec4c512f92ee60358ba8974f0fec50e467f802a020c33f4b5186722d425becff5180e36ba5b6c26126b92d4608b951c966300f401c924714b9272e130933892fb19848a848c7807a00e49048a5c86471bec8f58eef225a1614191479d81a248d212dc6b904b63c72132c06b04c91b569dc86348d0321ec11c80728cff0ce41c79153072d19ee1ff8b588a771a844b4406b810e19fc340806b0a763abc05545c38e3e1ac49f9453b8d0219fc035801728fe00544ae8929006a19ec37d808718ba195c6d585c3025e1b5474b8e1d23d6120c29d87b28dab01ac33f86810b8604bc6d5801728fe00544ae8929006a19ec37d808718ba195c70e91eb1eca44b429dc32d1d7e349c1cf83fd13ae27544ef89e118fa45845ff8c9519e6263c43a835b2142454406d84c5132e043c21c88a9245e14ea312d12d181a447a2e1c06b0cfe1a0400b947f002a01142b3c083179d136601c89968297013c7fc406b810e1ff43ca806b0156376c42a872506220c1c64e870d09d234b2035c67b0cae021c0358023029603542b384d91a8238f44f68ab118fe1f741d4921f1589159e035867b010e052c06a80230cae184c26c85670696170c31287dd0fb21b5438b86a71bea1e743d98ac1243e2ab23cecacf243e2aea36acdf507522adc90f8aca8c4b275c4ea89df0f3a30e4679898f097642843e384c517fe316c01e8c390b0a0bb435389350c4a266c4059527221a348c44684151add189605a832b020e0bb4578833308a6375c1c8810d07622aea2e1ca23151229649d98afb15ca2bfc2e187dd07520eac561921f155d170e20189d713aa31fc61c891719e63c6c34887650ec635bc31289350bb60cd419985c28c4b22f43e285911b1e0ab4a3e4567810e1364035867b0296035401187950cae1ff42b385850a7241cc3ee8399243e51ac88c453993ae275461c84bb0d4e51d4a9244d98f2a1ff44299118889f27544eb8add15da) (ReplayFast.packedGroup 6 0x16a408f88551faa032406285830d7a0d2c37594eb19a60ecc7d78c5109c60dd421b8a7307f61d6c600883313f627e467a8c390bb620345854c0196563004758cabd15e60e9c61b49c38d621c94a6287cb13863cb408e8eb09e5b1ac43928ed51e59270e3588725298a170c4e18bba9e5b2904796807297771c2478e87910029170e33f878f0b85270e39286b1298a0ecc38286b1067e1c9405383112909047e39286b1298a2f4c5dd811f13853e8e21083ee823f047c8594bbb8e4a2eea758c33f02ce4fa21d0c3a1026d047e08f87051d624d8a7b2c6b10e4a3d1a758c1d118a1079e08b81e701ea05220dfd1b11d620fca0cec19d037e07a27a1c7fb258e3d0c1f94877868e21da7aed43b00e53d6e11e80729e971db49b94f43869253ea767c5cf0a121f3c2cc859f0f523cec7194ebd842e0d8274fc90d13d22c046a6832d15e600848df8b169d1711d42634e7f95b62c3c73ec5871d9139ae64a893523320d841988e6396ae10446b74e55865e1abc49a4e13897a39526efc4b30ba5376e3968a8a9b6736cc2da4daba7c614726c7c1cf0d11265e43589470b0a42842ed8997001213226a8c073188e3cb2660c58119821e3c2a087b89a6f2c2c6898b1498bb1a7c23344a9895200642658c5c8d131a24035868e9a2b150c3264ccb8b6633262c38585160533062698c5d8af6140a1b8c65906e130b6116825905312cd635b84cf16692fb63e587c917cb133c9b54bb98f9a1f2479382611cb12e3e18e84391b7d29ce3588ebc86e3275c4ea89df17fe33cc4c7899b097e1a4c24d837091cb03ec30484b711ca296c11a89bd8b3a167c4de430990e61b8418484f30f6921ce43986e0942b161c58b49cb876e487405549c389aa4fca3feca310f3e209a3d8c34b28e91dc60358ae88dab18fc32e8ae88c4b1ac43ea451b9dba020c31244e58e4646aa26fc7630eca221224ac44d10950d7e1fe909706bd0c8e24d87110dd103561969160810f13a4386406b8ffa01ac06a808729ae02aa14ac5a120e1099639584cf0d6e2a2c927417ba692307c267924e82eb5054a3c416b9202178206ac17b0daa2c9c1918aef01aa0994035816b20763d0c21b817517ca485c28d84952912313c201932d02360e0c1c689f313862ae481a887503ca44bc23683a706322b341168294892b12540b5417581aa13440b5c17b01aa1684132806b0ffa3e9426f8f430efa048c5f285f509ca5224a8b816b163613342718ed326921ba40ba946f248105ae04386d502f62c9c1918aef189e27c44c789ef136e100c0d48a9d14da03542d0806b0ffa2e2c5c782ab0a16113c318863b1572398c0b581e500e61a6c29285491e951b560358b7702f60354132806b1f4a137c6e3432380d64bcc3c983228ad74c4c92042a382ee3b4a0bdc0d50b4201ac3fe82a30daa40ec7a1817b09a22f9431193fc8a731dc43dc417b8daa01ac06a82a320763d0c29c85a10ffa1ec4a448437010e02441328ecf09a22f9490b932d02360e0c28b855f0a06013c0bd86351cc649a432a877b03461ee4148837b217105ee0278155277228540bd91cb0f720a441bd856b13ae30e448b943329f91ec604885a109ba541428b92168dab0a8c035879325e519fe358857d8e3a1c1a29cc2a300d62dda24ac0d504ca1ff48c784dd0f2e2f94996838d26b1113e08c909a854701ac13280d50b4212543fe84df1e86212c22794890f3e048c5f285f5054613342718ed326921ba40ba946f072d0a8e06a806b04ca168424a812317ca12f43fe84df1e86113c151877d064640942668ed3269205d41c8804507324cd43ee92a713ae13e461c84ba89f32fb43ec444f80d6035413285a1092a137c22744e589aa035226fc5a10ffa07340e48d4717c9125600a9454864703542d0826500d6021c3fe87b106460a8ca2a817714e6007c769444f8ffa0c5a191c451279200647d142a380d6371a126cad520da2aba0c9c58312690356227826500d6021c3fe8193049a2c8406a92f306821e4c7d282a302ee125427242a386762c9c043826500d61ff47d28a7302ee114427283f907f6108414f82050426202c4f78f5d109e26dc3d2877d279621eca7b424d80d60994043844f03262c245938afd0ffa0c5c12682a315de313c4f689e91c02266c068849b08aa3e9426f832307024a8226fc6b10e3a3302191c33908aa272c62e424d8ffa01ac2278317086e021c0c98b0915fa2c9c132824d1316348c2c28a9d14da28dc56f8d4f13da279c4f48bd5281e36d41518aef08aa4efc7d282ab055a0a9c2a39056862f1e3442742a380d6096e3c692f2849b2c9c0438afd0ffa2ffc61c8e011336353c4058807189e034424d8adf07f61d6ca7b8aef06760de42728235047a3e949d284f918aa4a2401186e08327113c03587fd09be096ca448bb903262c1c6a08d6d13da2b5c63f83390fba37d46e8839907522ac45828ac518be115415141939772137c035825b29120c5c043844f04ca1ff42c285390fba1f641cc83230afa09346e88df50e2e0ce4048806b29121ff40c98d4b274a3c349da82a3234e044c55442a3810e1ff436a823b1cc649a4a2e4193812216140359489204a50cc9538ab5173a27b42bf804d12e627a40c9424d8afa151c3ee8585291228cc53484bb15da09346fa83a913da279c4b9898b159627a46918e011336)) (q (ReplayFast.packedGroup 6 0xfe00c8017002a383a01ac017003200540228083007e3bbc77e812f0a36061c7858fdd263a006400b8015005e2d847d287dd13c221d44eb8c95245e245c1a5806b152609b401a8d8b0b1a38744bc924307fa390c49a835b015a216a77ec7231df9146e136851a9e1709b45b08f651f4900fe7ee931d002e006400a803f1d2e2d847d28fad13ae30e478586911ffd3c2e01f875d1d2d362e00b8019002a3c2c4e480451dba2eac37d403f802e006400a8f0b13923f7498e87f70d7a00fc0418853257628c49488ff916a60b846c54ff99fba4c7400c8017002a3c2c4e487f710a64aec896802f16c23e941cf8a3107f6061c0358a93125200d495c89790d421f744eb89e1192a245c49a907d10ea0d6c1ac83d90b2a3e7410f903e9e173f7498e806b1526161c5b08fa5030e09b400c8017002a00d476e80831c3a25e428d8c0d073e00bc1fe87dd13ae278464a893510ea490c1ad922f1e16036c7fc41879fba4c745b08fa50032005c00a81871d2e3eb44eb8c391c3a5272818c6571c79061e7ee931d1c3a2d8421b8fdd263a09b47d28edd0032005c041801512f20e5428d8397076a00bc1fe81869fff38744bc4187830e4de27fcc85b025d3fc630f852b100d3f767ee89d517de3fe45d98ff1025d3fe600c8017002a3b740418cd7886e10f466b89789fe33f744ea8bef002e006400a804501061ca4773cee70e193f765b08fad1f493ebe16b82969423161c5084f0b8d3a005c00c8015008a020c38587230d4225fa77ec6b10e15327e41890512449312e766897906822ed67858396974b0cb46254b639cce19b464f4b61976a4b4c77e8ea503ca005400b8019176a2d8c37d8edd01062e94896839d263a2d841db86631f5e27140c38397086e4baa5b1c5ff16c53ebe16a897906820e5c21b8cb920a24c7a5dacefd1d4a3b740418ba5225a006400b801513922ed442b93891d2d2ed65da8e090df52ed600b8019002a27245da931d1dfa3a9476e8083174a48548964bb59dba020c5d2912d1dfa3a9400c8017002a01ac757885501b200bc549812f12f2161c1fe8d4d176a242277ec3b9297e2d8600c8017002a2d841a08efc96c716645b14fad8fba0ea47b2c39f0a353cee3b68dea9c1f12dc0228089011a022c01f87331e961db428285030dd21f243e786b10c1217f43058581025e3e9437d8ea51e76383c2e84f3b8c7e2d4c54982390cb2447c38b8cac9c1f209ca008e0e9e67163c8ae43f5877a09921f7c3f50f9a0fba796c33924f13bd62f881cf27e53ac6a1793f3039e17da750c0df0b653a36835882e8ea310dc3a84e55809e14221bec38106fa245c64a84371af60ff4196821707ae0d6c14f80d127ee1ae410a4d3d8916136c13087230d623c745b691c1298a0d0c79291a31a7936a629f8379282a17243264d4180d2173267cc5110f021d4a600c59d0962174403086e696eb1c643ef8b75112129de548806b15491b0661c8bff0b0e202c40385b105a6063c2988d6f10d2017c450893f0d8203941aa915d14ed1b0600480af0d8129de5ff8db51caa2d5a4fbd1a5237525661d98264906b270c03585c2902f35544c542659dea537441a89591dea180c132467b880219ea132d4dd13d620d413288171601099672e8da929ba20d49c789f714ee198c5798c4f13da27a41324a7793d636a4a6e8835271e1c944fb8657161a2b9c558913f074e2b1419c8ea1151609845dc8e750d6e4a84a7942658e4a3bd4a6e8da913d620d44fb86570cc6266c7008abd093603440f283391d62336c750927d06ea1a6c53d82e524d215d467c863304ca52d428e49f7906a27aca6e8ef5130e25663018fd490c32cac32e8b14906b047c6d489eb0e4a218441a8aff15ea256455781e50d2a262c61c8c00906b3bd4a6e8861106a180c5864835823e3bd46d4886113ee29dc5ff89e9131627b434988070a5e50cc08f8ef51b5227ac43089f713d227b440582d317fe262c3e38965120e2fbc4c385c30b0e18642888d530e8e29945178c27106929de77a8da913d621844fb8a771a820cec4c38ccb01a20dd472e83fb1d1a0f826a0cd4113e2263c72e83e094ef180c77a49f78c062c2a430ce5d0e4a047ca6e8da913d627dc19c8eb10d2a079455e8aaf20f22ab453b8861261e098473a93dd089638169508edc94ef1ae41338e591c09218619c8a77140a3144068843710c13ac64f5811f29ba262c61c8eb11aa62c7a758c98917de262c61c8339101632e41fd843706e63c9c8cb8c51040629da4fbc5d515762bfc0f283390d2a26344f48cf51c0201948a880d1020e12f466d8375196637fc4fb4e538d7253fca8f808d253929de50280bf14ed33e65dc8e750c6a18e42f585691b1d33a62ba8e529803354c57c4bbb8cc633e252bcce900d620364068cc915e9270e7d68b2a8b872c3c3ae8b14823f047c39283b31a95047e3588725023e007479d85c3023e1e7c7b2480d99923cca2e1c72519cd0f866af8ab0823f1c9408f8ce684373854696411f90ae1c9435894c51386295c19f87d50b52047c42a8fd5019203142c1821b101a19fc2e1877d07663ebc6288375086e53ac1fd8bbb106a27fc500898f10ea1a541f08a6303ca2aba1f0cabb159e0f845784bbb96563ac4568480d8e4a1ac4a62880d17761c1435892fc901b12f442b87250d6253144e1833f0faa) (ReplayFast.packedGroup 6 0xcf419f808886fb03d41d88374869336a44134047808e04da077c0ef01110a5e16d868884df12f424542458ae21a22115c65d195d064e7ad837281fb0d2404440c78ada073c00a40bf8e522c7c13086a1166a09bc5d38ae321720e641db80fd072e041c0c987c90f9e4c0c090811d018e2c3498a870d097a02fc579832d02d6163458b8d470ada1a3a05fc2610e522cd413780fd072e2e9c57190b907320edc0c99303023a4c5438684bd1652048458680c7017e1ae43e787c9020e41048d88325048a0a5c27784e70b9e295c905419384de0e5c0838b290e161c2425e8e410246071c0e78b0d0326482c2c1858d162e234c6a34193961a2c7c350832d07fa064c0b58a570b1a4a4c2c1935082d705ac47a4193a1362ca207ecb3504de2e9c85c83b716520ed41cc8b1f15c61a841308729086e0e0c5a5870b0e123c7454393db0efa3c5c75981c915e60cb41fe819306fa26f42ae8d7b06b637e410b80d116024fdc0678215057608ac27784e701f9157625e86a1154a29d451f890f121224344db8bd513da0f641eb8d9f055a0a9c1558b2b0aba2c5c9498d468abb23242c986150c2e1574814852f0ea526f61fe832d086e23cc70f891912120f5c6bd835b053e085c068821527ed0df61fe832d0b0623cc70f891912120f5c6bd8df9053e085c58082151379064e196839903260df25a5c437166a09bc5d390b9076e2ca41da8abd07322c7c57186a104c21f243e786b925422d2c00a844915e60ff450e4b4ba7ee112c0e481d101a22bcc769832d07fa2c5c1ad8909287a16342c38b0d160217f45a550b984c21ca47938e75039a396498a86b904c21ca438692a1002a0c94547933709d648643dc4ba7966a09bc1308729075e32cc9878265086e39645949303022602fc55e8ba706e9426e59589c31efd2cd63948b34a0d70ed49984e6b8736089438a869f1926325473486cf0f4e0d7429884a10f8a39aa828c4cd1671412e81d8624893f365424f8b58a07f0cec1fb503b8b4a168c0444b4f969e39d281ac9871d02192a017c80d15562b640f28695068200ba73fce7f1569304e07081e5182616e27ffcad91d922aca7fcc68500293f7632e8e9c9f5f190405540f181e202227d6c8071f4b32f49184cdb86720ecc8d3808f039a09ac8cb413b9a960ce466d8541234e04ec05f945103e2110c25886e48a831ac468686e30a8243927c3d137100d3d962cf859d01121f3c7a9c4b7256108ae1158faf289d3c2e2678eef895613fa76ecb2728ee2ca2752c5f71dea17ca74cc6e30dc208f425c80729d2f167c2ce8089046a441a6dbc315072d1c8e35887210e450b9e17382408e4750bc9f9408b8e46022a651c7d31b6d16a658f865d161d0236997870f011a02122d3c5a90b4e0222046c1d11945022e358927881130224046808b002939063c8878f002938762698fb89c1f2c9c7438b289b171a0c34284d5057a0052687c3b120c134263e585cb0b9a12cc07d807299af1db466c4c618b0e3dda625d251177e399a5fbc21f000e00b41ac818f221d22de1d788b716a62d025d6cd95213e11d42da4a9388a6115474c801493eb0134437811b1c82071468749c98cda3e1a4e2c82f060220ca4bfca7914fa1fcc54e497988aa00524aeca571c3e2424494c34b07fa0d6449494c9284901fe03f8ac6925327d457c45bf96a616fc68441eb830607ac0d3492599be16ca438cc611311216e1d98374869b163430d417590ae05d216ec9e91c0107fe1a686e082eb108c3fd882503fe05d4035863f004107fe21187fb104620942a180190676006c0ff80731b92030494341ff80da068c0ff417588461fec41188250a86006419d892505ba2d4c0398175034608140ff40458676108c3fd80448fbf2bdc7008b028df70fdc2b3c30d025f08147a94083809a21c2022d2d9141500d61d989ea805f262c4c4891d17de47f200cc33b08461fec4118825188e1de40cc9415046a13d200bc4291045005601a931d002e006400a8045005e159c097403596c23e947d689d517de0054041801700323b740178035025d146e38c8d8489831d8c4034035808a312c3be87270e1900be00c8017002a3b74041802f263a335c5b08fa5006a447c1d48717005e2fdc98e4187aa4e16c201fc7c3065e0cc44318d911d8e1e2c379402f9dba01ac5498b611f4a00d488f87170032005c00a803f0fbe275c017858d0df6161c4e48045175500fe01a911f16c20ea47d2402f90b6006400b8015007e25fc34f8187225a00bc49a41878fee324c5b08fa50032005c00a803f12fe00d488f8717030e1d6c5cd82171fe60cac4298fef282a0f220c3c019002e005401f897f006a447c5b08fa50d8e278443a86eb0672005c01a8edd234e0ec47528083072e10dc5b08fa5223e0ea42608dac807f2d847d28035223e005c00c80150e2e1f640c389c507521fdc4f088750dd63b74041803f06720e5c8d3843707623a940f2846b10a62eb201fc0170032005401f89c916c23e9401a911f0e2e1f644eb806b1526161c28d4187830e005c00c8015007e27240358a9316c23e9401a911f0e2e1f644eb8c3910162ffc918818f100e0b4c494895d0b0e3b442988d6f117a221449e891d0d7a0f148c68477094d00fe01f885b9d2e38740c3451ba25a00bc7f9418796c23e947d689d71872006400b80152939))) (q (q (ReplayFast.packedGroup 6 0x1f4c690903a811b0ee4303886f167213745c381d1011a1f4479e4b8794a63262046c6071672137443781d11e7a2e1c1a183450119326699785f11e4930ee26a94c31bfe40ec31b464f8b364a5c2e585cd229e12cc32741c181f20702603c6091d25300e0108609178d2fe6720870c947b2b8c4e18b4c8547200415140218042183c4e546378c6e32d2010d1db005e2fe4601806b004252e4a58943313da279c350875d147a301ca778ae4980f301c9c48ad6980f2fbc4f4927b0cc6331251ecaaf155a2aac51e8ab0980701ac01090c097f30fd40554bc7876e48725e0c2610e1910b626d8a6686df0684172836f08592e964ba8af6970b114400a4a2987ee0c3415c477989e22d4c3bc8fc294231cc4772499f9f4a353a4b1cabd227232f46b0495d87f24a341f8494f88262b52439c7d30f9e376a42bc857299a2aaa42bc39d074e2afa3f6d1bf180635323d1c68322f91c1655d8d6115fd1c062de84dd1c0513ce06892e889e31fec96244ef95d22b9455691bf15a513a628892bc805f1cf401743e795b62bac55a84f1163d0c0e19688f4857f16f461d42bb8cba2bda147cb110b0e2bea123cb0f0b0e2be20e9cb0515ce2b5c5628ba5160d00be42b87eb0c12215c3f5860f005d05ee4f28c9922bd00be42b87ed076600bc42b87eb0c061fb41cc87fb0ff21fdc14791c902f64a4c5718b1f142a2af456882bf1601032e8df8ab0805f0a3c42b802f1f6a3fbc41283fb1d021fb43f5839903a6180c30780cb1056511435093ed1056001456993ad15ca3d9c5428a55143e2ab43318f3101c2042c0868361121224445f78cf31c3e318c60589c522a20cbc5d68b4682f720ac002882b1faa2b4c5728ae71c5a2ab2065ce8110ae00bc7f787ed01961fac307860303a60e647da87750eb60a3c15d806b26960ca40bd84ef09e6409408e84550efa1e846e38657048e13a215fc2251421091e812824715ca0afc5764247a04a0c0c1238adc86070cb4494891118160c0c5548ac7237e2b0a181c32d17f208945888ab714222bea15dcae3163e2bcc35082ba83a7215c5e2416b887a2ba2067ccb91589021e0678088805f032c3ba8857010e1e8c0178849060e4724194402f90ae4724017828f01961dd45148e5b1faa2d4c40680870f460f240d1819910ae40bc919895906520c1c18283031c2a1c341f3869d0f9e1f4435b8e53097a033c71f810702d63bdc2ed897b117600149be416b82d6074a1bfc6a115b5074e56b8af51562509c465408790ae1fb41db8086823b21240e88ed8810f0dfc42b87ed051e032c043811d1cc205eca5f81d309e7005434487951709074e3ba8b531056295c81283990792066451480610eb631dc22a8dc71092195c3be87a103a613a412382bf15c913a656d82bb15d50afe1238ad315822ba45568e69180e46fa123c04f14ae091c15d8abf1502294450d8ad90e2a405475c8995097a352469a42bb865a2572123cad717f22b120e9d02514662a645348b1115da42a480a890882f73e5c5bb411d810e00be065828f204a0dfc42b87eb0fda0e643ba8b53145201843ad900d0c063f540bd811d005e52ca08ec17b023a3f54406824703a62b145548e2d1585091e57d8ab71c5a2c1a0e9cfd51cd21c544ca899d133e2e7c67989071c3e322c4c788e7209a0cbc1988a1307c2258c2ed85df1bae35c40d9861b156505ee5718ad1163e2c949c282be823b16a473f8af8810f215c3f5860302f61f1419580cb0eea28a403083c90332215c3f684f3201a0dfc14782470fd6068c0cf8b530ee613bc7ea8687142a021c4a784cf09d21ef46968e410e0a1c0415d811d03a5021e21b8381010e1df43d0883913f627fc67a898f07c221cc2ed4a1595e60cb4571417b81961dd403083c90332215c3f684f306fe1fac0d1819f16a628a414787730c0605ec277d34b0f1a2ea45e3801503a221220bdc80d048e3f54343944509de253c26784e909c61ef46968e410e021c1415d81d302f6047610a8041823a01024a7d1e3129e3ee43868a670f9e4d4c729494f8f42390492781d3244e0e1438544ef886e0e04043877d0f4213bc439c4bd249e489c38544ef89de14ec58644ef89de40b2043c0870f7913ce1a083f308960fdc91183811c82084c38444ef9782509a1bfc85719cd066e50a8b008197032c42b8821104606943f687eb09e601cc17087bf0c1213a4277806b03361c2c1bf87d51bfe500a065c8571042208c0d287cf0fd613cc0398d3b258e0b843db8f950c123994277806b033639043c894ff22aa032a279c857034a01c4323853d272a40d4703842c851f215c398876d09e621cc3e487ed1042208c0d282e100e614fc29e8e0b051e4e52439c73110ae1fac27987310eda1b8c42b87ed051e0c22279c76d0e62215c27988730fd513ce3b6873110ae1efc3e487eb1042208ca6081a500e613cc1728e0a861321cc18486e28c6f180c39584d520e215c475245538aa60abc477894f010219cc31b4da98112005496684ad21212f463998bd09a2b1d745644ba789621b9a5aec4cd16b92d2e18590408d571aac49a81fb0ded2cd601687a71cc60d824dec66d1fb1243e4128d1510451a3e56b8fed0cc601ac571461581ea44922aed0bd0c3507fe25786e68227044c22181ff011113be410905510450c2618482df0651139e19487b8867f) (ReplayFast.packedGroup 6 0x165ca7b4e479c8e34541d38db49c8f2b3c1d38aba9b6b1d7455a4cdd8e4e15fc3da4cc793da279c63f8bef0fba33744194c9d993a071c0c14c9da8ce071c00e4ba18d261a542978ba0816302c42bb499f998e1e2491449139cb20e3a339c673088220ca3d8ce010b6236d48ef46d781c2267a149c2931c8e2ab2149c02f15e21b5c572829312b2534456946d78c121ec47238293009e1b5c407cc9d096e40f43d691c68f630a4c36b86b10e3e18247b291c48daf4b7475993e71c8e013c57586d713e600bc7598ad30f622bc236bceb315a6391c556839d0526244c0178af128e60d841ac91a10e4a03443e2875d101e27b436b8609203e126c7674eb3806a0a4a73fc1cd0249391e316829299f3080c11f4ced8e56168431b4293852638c472380ab15d22b946768587155a3b2467c8ad29cdb13cc2d94e658e6e2fea731c1070bc9391e96e82931c62182482784b70e6e2ab402785090a0a07942ba856125a61eb4579941917f61ad46d084431bf3195c6584baf9e5a4ba46a589538d660222149c95325a60a4a4a9c2930c1237e44a98ae715e62bb41498663005e2bc4575871528ae391c5d78ae89c8f2bb41498af312a62b9c0178af10b36391ca448cd29c8f2baca2b871504da287c5428a5515a64f9ca39888107361d9c723890d1f6639b41b04e478cc627b44fd8f7123a6328c4e28b5a9bf3330c5604baf975e36a61d98c06975f09b45788aeb150a295456993e728e651d4440839b170e27b44f387670f8a0cc4197890d1f66241c3f6836092a70a4c2ff8cc305262bac0178af115da2bcc560871528321d7434f8807202627b432b8e49175e4b7a149cae501562ba42c3895315e6220c556865d1d920a4c569495392a621547104953805e2bac1d98af101562ba44a994748fe318343f84d2f843e2d548cc4d1b84c206041cb47718cce196c3b88af28ab7156c17a888c9a1f0cfc1bc4cf98b5a25640558ae90527161c0178af1143e2a14149896517fe27a4483898b13da3c6c30c86931016201c295854905a6285a149c02f0b0e16c439e8cf90526279c4f88907131e24fe30c86932a4e11dc2a4893b894e24ec2bc429395d62bc42c385b1093648c450f8a8514aa202c40382d3031e1d6c298805f0dc224fc35a86b3094e53ac054800b0526452c3f64cf9805e2bc42d68d5312a72b942c389ed13ce27c44f48907131e48c42d884a319da186c30c80ad0312333c34981610a9215e44a988c299db197432c8af31cc22b9a5c8cb91046a05f2260d253098235bc61390f9106133367b991ad16b5328e2208f1898e710fc4184a198cae17c450c882e983f19a40d786948d832ffc360923098130ed430289f4979b0cc406d835c96ab1f043e290808d97434c36686cb043e127a529c6b70d725142522c5fd238928e6068923092bb01040b3808687430e842d947ed804e2d521afc32d06bd1a1684b8c728bf303cc60445e7867e52922dec6a719f116961a18d2e8b3f05cca4a437d86720df2277c33b1f45110e81d8cec885f0ce468743458b3a42220c0cc1f01e505f62ce818081e70d0c0be408981e602220b6c16d0111059e0b3808882e705cc044412182420222074c0e9011103b6076808881d703ac044417982f20222061c0c3011103360668088818b031404441818b3e0222060c0c1011105f61a280888193032404440a98152022200ec01d02f9006e00d81808307006c0be4125803604920a6c103294e0ce40a686850d0602140c1839114a6013c2f585f1011212b40f5c7330a0905360a68fb706720e4406a8a530886040ca53808900d61334256849917a2147a0c1c339047609740f882bf0721053608194a706720354048809309a2188c98c8da9147208ec13541038672343c08d838b08aa114c0429355020103563e985990b4a40ec2d185e707260e44131946f0b7a4d5406a8ca30203134430285f881ab40ec3e985e707260e4408084550b4a01ac226818304c64d5421b825904ce16642c18f59020607a406a86050299035603580d516262bf456f8aef15720ff419687ec81ab215c03580d50fba1a9c4eb89d517fe13bca1e8aab179a30dc57041018fa6179c1c884550b4a01ac22683932076098c9aa85bd0b4651bc2cc842f06e613442fc8605020207ac5bb864a885f1f4c2f383932076098c9aa83910b7a11342d285a328de06841bb8b77085d179e81d85a50fa61f2c03581230bce11343f4820b251e08322f3c5e72076166408d94a70b062574a4b8aad15a6391c572495d8246169408d8e950f96257468d884e92bb40ec2cc84370b7a2574555839f22122ddc55d495d92ba29141d58c3716ee2b82522c32d20f5257656a839f16ee37e22f3c5e72076166408d94a7199a048c2d185a50fa61f2c55c8afd15be25747318aee92bb01ac2268a4512b9398e1ce80e100d62c4c1fe832d06b6244460591be81ab2b745908afb156e4b0c06a8aec9cb7161c2968ed0967f013459f4e5395ae2c0c55880e11f5938fe58a8659161538560f28aba9bf32bfc5728c37155d05be0b780889bb73f7ca398f7e9a03161468087dc9a9b16146314d498b0a305a07ec34701f9348641386e907f63af2022c1a316a618fc07982d9008932f63e88393041e469a64cc10707c5324607c940896ab186c30c818908ee2d525c3cc9106b12ce61dc811b011a)) (q (ReplayFast.packedGroup 6 0x15fc4f6850719ea12f426884bf1d7120a61dd804d0e82487c616833916a200541c8857f27ae132c28345a9900a3b944e1806b0b8635b48948a171b6a0eec02687410c5e01048128d1f0eb620a43058605106a3acc75c86890cae09141b8857f0f661ed46e885a91082299454a833b07221b0408389732141285e4028ee5138601ac2e18e3d0cbe285a41ac8051dca270c6b69129008240941dd860b0c0a3acc75c88350f6616a419c844d0ffe317a414c8051dca270c6b691290352285c4148db4942f201477289c300d6170c0808d1f0ec60eac0f28e3d0fba196c4ef89e11e7a263c43a80770d36369450b4101882e202c4f68c7f02021f720e0c3bb038104063178f1d0e2620140208ee5138601ac20b880b13da31fc773874113e2263c1cc83ab073e36d4894921f0672078c34a86571fce4a2c08d8101057d3c7620b8d119a22202a772c62f1dca27545f78d2513ae30e43b18dfb1df6494c79e4efb88823dba777c41718793b9e72382e89dcb37d46da80410fb21f7438892a707320e7c0269129185a116475c89f58c0a40ec4fa4e2b876a27d2378c4cd1ddd0bfe37b82ff0de12f6e220911297830ec48e64a67a46e202a41ac6630cb220d24b6c80510aa25b21f2c1cb07c928e6076814e831b19644eb89d513be30e4679898f10160b4c0c641ad8d063fe20c6c91d0b1a177c0c686951b7224d430d81ad016a35bc1e6934493431d946348bb3232a2a5a317c0412069181e7b891288b531d74575458f9c0604841c686b70e1d13ae1838014870f1ca45e042978fa20e1a05bc2691f8e4532020c75b0e4e13ac02080930f1e33742bf87b9016e2014a7b8e470fba275c61c829713860ca416b82e1102650ca14bc8051056216205bc0410afe134c275872712b218b48948db5009e4e2428386091d6501062d48eb90e4e201402084cf14ce1df43c689c3016e25646e989f91872268205bc805099e1c9c533878d13861df42d48eb909d6391c7c594f680831c9c05b80411c82531c00a4041900a010489482970b1e53dc2d4880509d6391c3ae8eb9100a3eb47e1458f848e0a4a14bc7271bfe16a475c88050896167c3e488010ffe1c1c2e189c30efa19b431740418e4e37fc0798041100a13ac723895929ee0a5c3ee89d713aa2ffc5f7858f273a05cc2cf88010b861f2c043808914723aca2c7c43708aa0e0477389c2852f20144ac94f70e4e37fc07980410b523ae42758e47072210dc0e884550392270c3ee927713aa170c5f785a710623b4c3be81b98f923ee205bc0f3097a0a5c02085a91d7220142758e471a2a18b4093880529ee1f744eb89d518fe32545f78cf3097e170c03589c31e3a32e46808f1b0bc6176c21b8039016e095c0dc810f0b1e0e4445483b1113a365489480e717b50a5e25e85a91d7220142758e471a2a36d414b94f70fba27544ef8c7f17de33cc645898f097e284c2e1806b13863c746808f1b0bc6176c7d287c7007202dc3e0858f0ed21d9c38c806700be3bec71542978b523ae440289592252091c149860725a6270c78e89c70b86166c400949b02f20a5c76949c78b1a3d8c2ed46079d6616146b085dd93d24602020c5a91d7220142758e470e4e010425e84d3099e181c05289c729ee256489481071d7220146c782470526372c2e186590b1a3d8c2ee4dcb930e20042cd8ed2938f041c40287dd241627542c68cf30b86178c035896d9e3a270a303c11722da4f5a020c5a9100a13ac72387271bfe181c02086b714ce1c2c3be878d070a041c75c880513863c744e38b630fba170ca7b8c072045181e3938dff09d61d6c4028e411f721c3453387d114a609a41c293d717ce005402791290afe140c3dc832900e2489c4f58d6d29ed16a639384d51bfe16a40918fa28b53201439384d51bfe40ec8658db50bf617dc32b86031c7a53da275c8050eb60af41db94f7075e35b489442bd84c24a840c087271e4e39d40e680151c820c1c54782bd09d61ee21f3c7410f710f0633e867900290d7e3db8f950f35091e40283c11c8e3454204832d20aa170c4058b8713da279c01482d1044a0864486890714ca2a543b1873d07ce25b4759824706be144c30c8fe70b52181c772496d87ce1cf43068ee51b950f9e1e0880520aa170c68a832d0812391c5c38225101627b4486873d07ce0d2c6da896d1b950f9e4028e47065a0d2c1e290a911060f9c49488551e6a420c75c505587820d2c0358004a06b1d7458c4dcb9b960f064029035138641541e08eb8a06b102419683c120e23ae21e0c3c1206a0e746da5071900a01ac2e1880b13ce241c4f6858d0cb22ccc47950559e3a41e281ac409065a484c96e8eb301c20f046da502f900a391c9538c3c9e6b44a419683c50b1a4094678496d900a44a4204832d1c8e3cd423c8eb912da4b4c7594f358f921d6c0028eaf8e4a215479a878d29ae310c3da84550ac63aba123c247204701ac0558959130e00847f6c00505253f0e3ee8c7f13be263c4ea8cf317de3e927d6c6631fce01ac4e14fa58ec61d9454a8a2f100a3c6c02f895f0d2615e42a5854f097e20d27d1ce41085a04827cbc3b502362d3c73a8f6789b603ca79ec7650eba43a278ec5d50eba4e3278cc38b0236099c81d8c7a9d7b19dc8114eb98eba2c12759c75d15f1391e72383991d723acc5674eb99c8e0e6468a8eb38752) (q (ReplayFast.packedGroup 6 0x344029807900aa01dc02880750132026c5f090e90d8e277c4f08c8b10ea04dc53c940b07f63a425f0c6b101a2026404d87dd13be322c09b8a7901ea311c80b4b3b967629e41d68be115420de41fd842908563a444978c7f23121f8454a87110d6235425f0cb3b14f20eb41bc83fb1efe1d6c843804096770ea43ee89e110ea3a441fd83b106f5272e7e487d892c71f6c5f090be901f2cac8ab95368ab34f5c043424b945a092c60e8559098d066e91c869481072cec407802f0e7e41ec58089cb0336020c4b18e0a81072cec407873f0106382e6698ae28107203c39f802f076e2cac6a7916713e2263c4f689e91676203c83d89cb01062c5a59dc609101e2c04301860f1d02295c55e896315c60fd40558b3a8dff382c247c48f0f3e121c37f50918936174a844c121010d2d265368a37169141ee96e880e9f23026c04f86631f22374a838c06b14c1415681d90caa09f0ce41c5921120c13bae7758806a06b12ac5c185cea05f0edc08f8baf0155408e96e8986a00f0ed40524ff9847243c27f3c23b23a93f1e38b8ad099a334ec1b983790732034466887dc9f870d544a14fad89560482280c17d0bfa44ac86485cf14b6013c0448073099a14027d2c93d094d3e8e6a586b301d53e565c8884b01f217427c2c4c9200e12927b7c65f199d155e26385510aae18627b1c6a50666387a75cd48528e20e4274fc0ed0b9d26863b189a09ccb0b940d080729c1703cc3ea4c87a09a1e2c21f8c8698bf18dc26a8dff207528f67c28af491cb266c24d869329c24542407ca3d0e6e203c5718c5f0c1212dc4f188e521a229042848e0b0b023d6a62fca3d101e2b8c08f80ab1c620ecc55e8f59167707947ea8c5f1675203e0178b2b147a2b441cd8413101e353c4f68e9f25f1203e4f184b7209e18240178b2b08261cdc71892e1157a203c2828ecf0a1203442ba857f0f5a399470586b51b42085c22183610cae24444c78fb0947b2b4458f8f6315c628f45928715005e2cac58f89c3110128f65688b1f1ec62b8c1128a3f0dd60e6c0178b2b082628f45808b871a9e50743e28331065e27b44f3898712c633d44838b1716722c347ea8eb8947b3d8c571802f1656104c568839b0e562c7c112860913d6407c4e18a3d0d4227b44cc890d0da20d8424d80d125c23b3a7b1c959163e2c9434f83b31ec600bc5958c071d262c0452b80ab0c1e2e747ea8e1715793d8e1d98f358c063a4a280c53d0a01285e07c8a1698bf00bc5958b0117fe30e493d8c4f15c60a4c4c38b171016317c9184f1d81a2216a773c1e5074e04d2772c3f10896112400a454380e2150c9ca4eb9a2a22a7e54f861881072c349c38fbd093615d40414eb3821a042c5a44ea7897a28326e5ca93076e06047934db39b66093a6dacd8f072d28368a88a0d12e536ce304934f096e05f41018d0c8fe30ee43f84d8b8fa21ae435b808917cd36166c588b89aff161c7f94bbf99462efc6b84d1f8d6e1ae40444d1599262ffc6d986ce993f1ffca1545a98e2a16a262fc0d107f6216a62bc4a10d9d30061cd831d087e1e1c64f4ba78ce6223487c917a970b40ac0df4a298ffe28a250bc96d047a315c2e7837509620cfa4b6c37712da0dea3d4cbc909aa141c1c287a90e19216e19c885a92db1f44600833e90972d4c214884a92a71ad44a9484b8c922d4c623823d10960de43e88ba7067d212e5a9823d0c92311c2e4884a906b1fec3bc833b106a2d4c31f8819047a0d241bc884b8dce47dc4a948358eda2d02094c6590252070a3a8c7ff07f11c8e40083f8823331ec30281190e4617ca378c0cd1bc91b5e18a94288c5f2b745888afb1afe2ada303cab301c22bda2ebc6b7024116a619c85d7134627e46e2875117650afe6498d84848f2e144254041900a0404a7b8041110636d2020c805020253dc39e8763057e3acc96986091386079402082470de216a432b86690cba199c5cc931b0b864b7466981232252001400a841305260bb46e58d4f1e7a05544f980dd112916a6402810129ee182496989c30d2a18bc402810129ee1cf43b1898b131230e45f789c51df637ec79e8cd30c0d091e402810129ee0afc75986090e7a16a42ba82bf1d6601042cc8805020253dc96989c30c12049c317834b048e0a4c86686570cba4b7c2e184e11002351c81585ce8083201408094f7057e3acc36b81e525a6270c3178eb912da01042ba8cae8083201408094f7057e3acc36b8eb925ba1cf43048cd32252104c093804f1a2a25b40f280410eb6141c8f0856f0f720c644ed90ad12611b5e40281011d4e53da15fc805020253dc15f8603008216b405585c30e7a1b5c2d4ccd322510afe40282bf13860404a7b80410b5a02ac2e18587204a3ae433686d703ca44a434a898b07662e7215fc805020253dc02085ad0156170c36b8805020253dc42a873d19ce44a2080ca17020220d402090250c5e0afc95388051dce27745b88e5713ae3b944e1806b0b86347c6da86c10b523aca41ac76300ea01dc03c8f3c905311c418c87ba8b53201402082bf1dce275c61c8ee5138601ac2e190251a3e1d8c0c68d4f205e50cc75c806922520fec3ff833b0b524914895830d0a7e066432845a9835a4c6c2278014857f35b48948a171b6a16a441485a9100a3b944e1806b0b8635b48948a171b6a0eec0268741243e0ce422682bf2866) (ReplayFast.packedGroup 6 0x29d401b8f37149a52fc275cee714910c1e4bf8a6d0e2629943a18a610e2e29341838a710b1a00e401e84bf0cb2271c4b9920b14a230e41cc880b07f627d2183c97f0e26299438b8a4d12c629d418385d5007600f442987f70eda20848e8869d14ee2964598897716e21be43be8ed920ca21243db811d0ac613aa53cc23b001e1ba253bd0f104722d4a4bfc74314c2163401d8039007a19642f2897716e232124b1c03d0072198c2f1803b12c51d0e0358a75007600f43a1896392ee249e5b88c828e8701ac53a8663007200f42f14307860e1cf45364565a6ea2932183c6eb0fae008c530858d0e2200ec01c803d0d4e39da10dc7cf0d6a1acc74f409f8e421ac426a8cb50e1613fc68682030aca40ec752409d8e4e086c69687c9060e310a04dcfff15ed01e619c8261261e0ebc6598e5914a60dd203bc91d22f101d60488ee480c700bc5894055835a249a029c051004a00dc5ad405197c2018c53b8c21151a01d403b805300f2014402a8d590136027c4b18cae80c71d0c62f8aa118422a3404e8a9d00c629f404d809f0c26258c34b898d131627a461c92dd1512202c8df8ccb07f63c74540474398422a3404e8a9d17c229e463380ab152225fc552866d1512018c53e809f1f7a26344f48cf50e86183c026899b1c2645424bfc09d153a018c42a897e98cf027454e806325ba29f262fc09d005e2a72610c06314fa027454e83b718cd2f8662f8c211512018c53e809d153a317c3968be10136027c6338a8d12c6161434c898d19ea0f542ed8107097a2d3a633c06314fa02746148a9c98bf018c53e809d076e2a72610c09d13d62a725f0c09d153a018c53e872d1b962a925dad03b0233135408c4baf97be20ba59dc5fd096e3d9452d4a998f9e40ec10186e2952b212c2e884b9096234ec6874a8592a617424fac73b04760dcc3e88d31067d059e1c79007072d02760b3809d0fb9272e27185fa92c719643318a768a370ebc39d8bae82cf0e7c540806314fa059c552851b153224c698787291525146e0b38aa5073e2a0419c83ab14f224c4546842f0716114c7db935516ee146c550493182ce29dc1cf8a81075629e41cc806314fa026c04f86590d32263463f8dd10fb22a54388871f84ea3e8c9744167873e2a0403c807700ea015404d8051013e014c38f8a8d0cc61a644c48bef1262059c6ac493180c629f471c930e82cf026c04f871f02ce2a32471cd9913111c7e1d58a790732018c53e85418b4a27d228dc39900c629f46dc898d131631fc61c8dd110162a541fd8c2084eb1cec79642079c9e08b40be41678cc632ba04cc7170fb5018e04c8a9d075201d403b805300f2014402a80631ab21c5c3ed809d82ce277a04ccd5101320e641d3809c81330264540806304da081c748944b07f6100c21b8a8504870cec6d8885b232e3144101826b19b65144049830b1dca0fbc40081950039081e4988167931e36e209dc3b30276334a04ec59714f10266209839b1d223aa4496406380c60cac04c809d1502059c54e802f1542104c59d8e910e3e24bc10b8f8882cf0274540809902ce081c4b1908715421d6c20989ca840f0274540809900c60cac10b82071542104c9718e90840f02741368063040e08fc17281670e3a1f4483486df0f9a1f4c6d6800510da2a120b3c09d1502018c029807900aa01dc028807504da43a428d8aa112c6081c121409d8672018a04cc06307360ce4540406380c6026454e8541042e014c02a807500ee01e402890e90e3209d204cc05500ea01dc03c805100c600bc5508f3d005e2a844ac8b3b1501018e0b3854100c61ac4390870b1f721df472082030f1a2a945da8a8d04922a7410b8be10cda2a442d387d510022a147668217013a02644714be1813a026441788e393f6238c1d4827a976b026c04f8123207637e463740638e421ac401787c718ce2a84544806318be2a3213ac7d913ba31341d490be82cf135454687210a821ac41368167153a00bc08f8aa10f8e2a24031870920ce080c36f84e104ea08fa031c5850d621df43c6806315491f1e390901f1b661e7c81e416782ce40f452086b1096e135454684cf097a1c842a0826d0f8e2a9453b90c70b1a080c83480ef02fa17441d481992416041c04347c7976a182c53c86630f8e0eb465287dc976b4d3c0be8203049e1df47c841679512135454685850d6215045e884cf097a085c04e8099176a2a0411e823500e603bc1d487dd13ba27546268bef19e609ec2f08249020e135454684cf0d62093c863877d1c822a940b38a25010e169c5484bb589aa2a342c284bd0d62150410b809d01320e8c80e89dd13aa31345f78cf304f617841248107049e431c3be8bb5154915062a08a8117c22a747058aa10a3641ec54a451b8746089438c851b196e42fa83dcbe1153a150454083a31c162a84843875b2a353a0672090b29c1715045408be1153a258e1d1805300f2015403b805100ea459487482250e32258a5f0cbe11aa300bc5504be18a822a0438f8b3b88260e6c4e5d1f51d211c7e03c807700ea0154028875b1e7a1ac438f86e28a8315044ac8a9c8a83014c02a807500ee01e4028854121d21c645f08aa116761b1c4e589df07f6322c1b980d10132026c1cc8137076229e22a0cb3b01a2026404d86b10e3a15041cc87dd13be322c43d813701ea29e25f0c3a91676))))) (q (q (q (ReplayFast.packedGroup 6 0x44c2433c03710cd003601b800c90cb00dc4324963806e3652493c051006e4162464c03700a22322431c03710c5239e01b8b56918f00dc0288b46917700dc0288ec6911b014401b888c90d700dc028886a910f00dc0288886810300dc028808090d30144434488980a2222202fc05100bd22160288884916301445ac482180a235ba40ac0371bc51eee01b8ee28e8701446c846f78efa20da19bc037066d15065668b1b29b22c8227fc7bb26420ca2279c3931cfe0e3a275c4232366243a1d6c74109fd09fe5778ae71a022b92099c6b70d7243b2080d2ef00e5015610480eb0d660902021c5871c8900f63fc8c4727c100ee0808806806f00dc2a08a6d00761f4c01e83a9073e0eac5268a51040e292201ec0370076150453680690b0609fa01dc03b14ea04cc53480370a8229b41d68a49007a0e641d4839f149a294413083391922303499992f7045a00549eb88b1008500f602a8a5d0a8200f453643ad807629d40358a6100aa29742c6854114da0eac13fd0eb20fd015601d8a750a8229b413f813314d200dc3008ffd2656015201dc54114da0eb452683a900761504536803709d601a452e8133219629a2275c54114da0eb452683a9007b43ac01e43ad826629a4130872f03020eb426984cf09d613cc52483b51d724f5c35c8e5889e7150441044eb826629a40c0854114da39d41cc83b500750eb60998a690e5e09842a08a6d0e1637fc38686b70efa0eb46598d1b169e294421b83b51062292470c89fa875b150453693d704fd00de2a08a6d006e09fe40a8a48806f09fc01b8a4d14b204cc53489d519e62174598427f806e29342a08a6d0fba04cc53487290a8229b41cf8a5104c232cc90f92a128e100de2a08a6d11762f7413f854114da00dc38c8a650e2229640998a6919e62cc426a8dff176909fe2a08a6d117600ee2798a488073390497f403794b2150453688c70a8229b40998a69006e0eb41d18a491e32294201bc54114da1f6c0998a69007600dc4eb89dd1872313413f82170072294487091651a9e29c201cc6f714ea1d0c52a89df191627545f7843d106619740998a6914c216848658037007213aa3a1c03713be322c4ea8bef0dee29d401c8743085e13aa3a1c13314d210dc224844b002a13747208e030b1e40ec61785fa8def1d0c52686f714ba1504536813314d222ec6c68a6523121d0c52686f714ba04cc53489df19161c9c0998a6909aa00dc01c8dff20aa13aa45dc541075229b2458c1330e5e29a242ec72f1f2d1d0e37b8a5d0266283c53446f78baa29642a08a6d166224044ef87dd0baa29642a08a6d166224044ef813314d20ea41cf8a4d14a21f649878711152515063a18cf30a82297401ec039007a178c0e186630ded1d0e458813314d200dc01c874314a239745248ee707ea29323a1c74314b222c40998a690072370c3168a488e8722c40998a690e5600dc01c92dd0fe213ac52646f7a0e229d22a0c13314d24274017860314e2215453a813314d22564528854114c2168426a8ced264a17da2b2c6b9024115060998a690cba353c4f8898f16722f1c524804f19d23ec2183c77d216504ce09986f7060e29742b2854114ca1c5460d8a4c8acb1a9c01d80371cae26ac473854114ca21742b28743026521760998a510dee0c1c6548a5c8a8304cc37b830718922972099c821149229b41838a5d02660e641d48541149904ce4108a4914da04cc53a803b007a3a8c53287dd13ba2dc44b1830714ba0ed406a8c08904329b440ac3ab09e700dc01c81e5191a1f72099c30714ba04cc40a903b0b4a13cc52645a5876a169240ac133060e297430284f31c562932279c3a909e504ce0998a4d14920eb4279c717007600f44bd4133949204cc528803b007a20846ae41339bea277c64583ab007600dc01c803d1d4604cc2798a648dcb1b9437487d10d6a1acc52080ef06f11fce3b78f808def217453888530fe629b440a8a4d0e2e0c1c52e88bb14a2217453886f714ca249c01d803d12f629d240ac30714ba22ec52886f714ca2174538823b28ba20544bf8a4925d203443f9892714da00dc01c81331916277c6fa497fa5d20ebc2d2903b01d625de3598f0c924f29b41cc83ab0752292452685a525d203ac3598cd68def1fcc536803b007a1bda42ec7f314da00ec01e885d0def1a7c38986f716e228d242ec805117629443f98a6d060e297442e83ab1492040c42c485d94ca249c52c87f314da25fc42e897692ff1fcc60a497b90421f6a42ec06b14c2161c3f98a6d117629443888717149a08ec3ee89d717fe30e42d8885d100d249e3f98805117629441838a5d12f61fcc536803d00763a8c532892713ba2dc445d8a510a36258e526871712c525ee53683ab149210bc9ea8ffc91771fcc53688bb14ea214c538839f1a9e27b463f892692ef1f6c4ee8b7112c71a9c72b49278fe6445a45dc7f3007a00ec536839f0fba208649389dc8fe7215453a87f314ca1dfc0178a710d3e00ec01e86f91aaa268a3f9c7f310aa29d23f9c7f3005e00ec01e8c8314a229c475489a28fe70ecc1838f5914b91d0e18391db14b917960a690f4860f258c53a830710aa1d0c530858d007200f418386590bca25cc5ff896314ea25fc4108a650e2a293470392d30fe6294452c8d61149120863a18a610b1a00e401e83070cb217944bd88bb12c6) (ReplayFast.packedGroup 6 0x142230ac3b527ae0e4a2d4c43d22fd067e07b819f1f19070602683bb029e18540e04571911223fa1dec8ab11750b7e269857f0a0d0afe38c8225181d0a6e8c482bf13ad0a6602683b5077a01cc10884ab053209649eb8a3885330a6416f829a877b12cc2bd850882a33f446c78689038a0542171c65d0cae3f5c8998af6827710546d28f7e813b1c9c3c6809d05c5018e03183bd158e04ec587802f162a15c456c85c3110115c639e8f550135018e1de8ac702762c3c38a8b1100c6256456c4063813652fc55992d30fae018c57b93891629099619d837506e6326c81f807501fe06540c1801d01d5026e3eb8063162a04ec587809b15ee0ef4563826515b208941cd84130b86220c3508d9f1102013c4f68711133224344ba86d106c21fac24d80d11d9d099604187d700c6099458a409b813615c458a88511566020c9c48ad904cb0ecc13283b3077a2b1c09d8b0f0b522c42428c3b90e7a459a2eec9e919ea239204dcb03010604ec5878a2b01362c442b88b1514c231aa04dc62d0b5a3f54406895901350fd60f788e6877b0ef496e8af687cb16642ff90b114b619421dec3bd16be2aca1dec7d7077a018c58a43bd87ca2b6489383e515b20ef41fa8b10877b0f9456c8c250c063f542d6880d077a04ec587869f173a385a1f2c3e5162a0d2c09385ad23b620348e488511faa3ffa1f2c0e10bba358c2d98b030f8a30a41cc8413242504ee1f2813b10aa020a4fac6b50d6239aa09dce3102751b6645888e0827704ec3e3813b005e20ac3988ab303ca27d456383a7162a2c445d28ad9082600141498341126610dc52287c90d6a1b648788c9993b23d0236cc6b30d6a1f3c3e48a410db203c40b685d100c20fca522c02f174a20ac5888b1515b21cc49b9875b169a279c5f78c6b18d22c0c8ba8a44974b1cc43eb897519a504ee017882b0e622acc4fa8ac7074e2c5457b9389227e2b64149895906762c4409d823507662ff48d38b031faa326209dc731027627d64fa8ad916be2acc0178b1525ba4e2457b49f596be2acc39c802f162a20ac1de8bfd13ea3f541fd81e51d1d15c63eb806287cb0f940178b1487cb1cc48068ce715662b6439887eb0fae4e245d240d9889a37742b88e7101b2073c1f24ed98126023c3444ec7834610ac1ba4eb39176236c1284ea9a2b6452c0f04e9fa16e22e45e487270f1e3bd2748c1e5074e3b9c98481369c670aac15384e8977318243e587c90e6e4712319c6570c663f52396c3b70e5a2ee26d0cbb7117513ce1a184f2942f03cc09091a68a0b12dc28285090ac2368471991c48c1b18341df8a16929325244104e8d887213a273fc0f3072d29de39d864914ed39de39d90ff167629de6238a769cdf2d4c0a745bf8b7e05f2341c683263539ae35993d71979139e049879309cd397611694129caf0ce45e04e2b889a535463b4e198112173250bc0f9142e40440be4e138b322912706c4b31a75053e07c83bb0c160134a469295029d367635b8d9c9c17191c3b984b32881381e3e982069bc7195c32e8d0b1c1a2c4a4b6c0f9077608ec4b64c678972319a6ebc77d16d936e67d885270a9236ce4588944870b03cc1c280869b6301b429c82df10f5366625e867e9b2b1e3433f497988a625e26c8c0610ba135e607d895327fe01ca248c7cf092205f26b7c36f0dcd354632391869a8f2b446dd8ac09a632f4c7208ffb002934b63e493729a1f2d4c676c2e519d31ccc8784cc5998a2b8a666d2590be9332e23782cb124132de2fe8d40996b0aac1568b5699572b645058ae899531acc35a80ea994b1cec53b8c8d9eca423262fc34118be00523f9c23b075e1fcc8b74c678ede1ba2447c88f147d0f062cd83c11a8e4b7a151c2a3003e05dc04788010682317e2259040989301044034c3596522c7c5f58b24984f182c2e942a38b36200407e8091054607443138d790a3a01bc0bb87230b3e082c8a78f7d039e17442e58c2706d60e52613c60b02a530867dd8b269837350c2cf440d8236103493f4c158f7620ca5fbc7650ec620825f0cb0928ca19640358b12975b04542fa498383c607744c1882091cb263c4724ba790c622ea5d0c41129d12d6e56b858d15b12d667b08afa9693239c41046c1911a2082028c051169100de01b80510d812d5e01b80511d65268602889a0969f00dc0288ba0968f00dc0288ba68f63014401b87b089d3014401b84e88d97014401b86ca8ab7014401b855a966b014401b8ccc8fdb00dc02887ec898300dc02884c08aa700dc0288552966300dc5d6467b80a219ea24fc051006e127a552c05117ed2a86028803716692a7601b80511cd52a4e01b80511d1900fe0288037007d265e01b8051132d2a4601b805123b92a3601b936089bf014426f44d980a21362544c03720412a060288caa94ff00dc7844a7d806e4d9a22dc03708b5251601b80511289076e01b81da94eb00dc0288c2694e3014401b920694db014401b8c3494d300dc028902886c700dc1b14a65806e014487c4a6180a24362490c0511241297602880371f9d296601b80512029231601b88c494ab00dc7ba4067806e014403340bb806e014405d403180a200dc01848e1806e2382528c05114fd29360288dd6949300dc84f4a35806e39ba342c051006e1a12507c03700a242ba4d5c051006e40e24bfc03700a2415a4bdc051006e)) (q (ReplayFast.packedGroup 6 0x8fc43088178f1217623a7c9f1131e357c4418aaa82f7015c041802100c619742c38d4f1d92279c5f7873d17d231a455b405781060084031865d20f2161c392817b047e21844e28673102e353c4f389070082186430d874f0a2614447bb88c706620cbc638896300ae058240bc17b01060084031865d15b621cc40b8d5e90e718b45554861810619744fc89ff1872263c5f48d4f1bed08fe041865d105e3a1c4ff8413131e2fa46fb417b8e4a020c01080630cba41e414983410b0e1ac4545817b0efa298c417417b8d621c94041867f049e12f4133906709c236c485b8e31047e421c3ad817a8043020c2d680ab130e256414980051762375c010476f88ee14a42534745815a06240b0470582c6177663888c68887153c34b42958d2a079401b417ba372394a04fcc391891026e3a2882e811b2e2470f87530eaa0ccc289850d054e2d2201fc03f08862aec307808d013e2f1c04d409f807e1dbc32b8861052a4e3a046c03f02f6160c046941a8137110c55d860f0ede2cac0bd803f12b22b84375873d15fe027c58e870516160b5457889870bba026a382c44315762ce401f45dd8f52177451289c51d7a34144cb44438ede05ec01f895915c22bfc221809b10c239f201fc17b15fe1dbc055809b0b0e1cf404f8b1d165621844718b0b007e2b843d488731b4e019201fc17b15fe238c58580ab0ede218404d8587013e2c74591869f0e7a2cac1a5896b159e4e7c38a8cff094200fc0028af10f5221cc0328cb907720d0468b403f95fe28ec55d870501c2232c4b28b65173e33cc2628d71007d25ae0bd8aff11c62c2c055876f10c2026c2c3809f163a1cf459587a910e6019465c8107086e1dbc59583b707220d04a1c48e382f602ac3b7886115fe026c2c3899d11c63b245af8aba91c72b3c0bd80ab0ede218457f809b0b0e2c8c5958bbd013e2c744ce822516461c540bd80ab0ede218457f809b0b0e2cac51d88e312ca25ac5f78b9f120e2da46fd88330c36448c0da84a1007d2676301873d29c5238e39e817b17d21c12439c9ff131e27ec0bd8aff0bba1a543078b7b15751ea64b98cf517fe27ec4cd85b309422a4a2eec9fb0bba27fa31bc9f9123a27ec4f485b30312186a2ecc673138a231a059c587133625945f78cf3120e19cc4e28e670c3602cc26c42dfa31637920bdc2df161605ec591809f163a17fc3b78cc3159e1c5431b804f1c2a2cac39e87a90bb2203c7398cae8bb3330c31b8e15134626a4649898f0bb11ea604f8b1d0bfe1dbc661873d19a64e7c0bd8e0916462b3c38a8637009e195c43092df173230fc25e8faf22ee203c76789a309363caa16fc6090ede2cac0bd8b230c6e385416f88e30c6e1dbc6618e151656198c2ecc6990aea18dc0278acf02f62c8c04f8b1d0e7a471c669849b273e448a16fc663133905ee31b876f0e4a4b74027860913d6407c70a87a9271e267431b92dd009e027c58e8acf0e4a182480f876f16562aec16f8e1513d60e643d483b315c24e7c9c7817b01a23b3c24d80dd161628ec43986d10d2a26244c98bef10ea328c4178da50ebe0d76532882082f72c2c2ec817b15e20d0451d8131020e1a544c68989121a33d45f7835d005a32e441789c50f8a10dc3be8c630bb63c941cb8b57097a09a42398fb9002a1f242cf45d9916a17624bac5ff21061ea4619454f8a9e25d251cc86b12bd2676856899c92eb223482d4873813e548a3f3d3af01111f960e880848c6f0ee4603448f8d622a2c65f848b10e6123c07944438ede2cac3f38afe823f27a4736409f8ede047c39b8bfd1c620ecc55d8ae108862bfc04f849b0c6e218460946378e6e168405586b10c6d027e3b78443023e180c39b8e311c2a2ff49708b2b013e428c05591570aea218465844438ede047c39b8e311c2a2ff49708b2b0f8e166425b8bb92996428c8ab84430aea37e208fc7e50f8e047c1d98ae10ede38c455d8b0b15fe4e3c716411f8ede1f947188abb161627ac57f938f023e38b457047e7930e52bc14947e59c622c8c585876f165638543f286090156238c69b47e58ede4e3c7188abb16161cdc7498cd325c22b842828e2d15fd1f8e97491a68edf1cf4035882b297e2aec6c386030c1238fc57f8a571d923d54570473f9b1e0e42396c20304d511463ff808f08a241022d1c6b30b46327a244c6b309121b8219ec33d1a5104e63b78cee8197032c09c88551fa91c2e0cb8c9c8dff036c0718b48827301ac0418139052610f420186ff01564e2c5d989f9187244146cf868f271a0ecc4f146ff8dfe01ac04181390526256416a868e8dff01ac0418139052610f4065873f25ba02ac439872d04c2300c3f191c30dfe1c2a3f1c06b01061f8c9c586b118051f8e39f806b01062ecc4fc91051aaa1a3c817938c8273261c2cd880110da032c15190230fce1f8c3f287ab02721c942e78cbd110652b23f3c0cb00d6020c4c390231472166c40086570fe2013c4ba87e707661a3c327806d206a2914a4d82df02f23b4a522d38b0a0a4e340208b4492eb301c4c340cb8e7a2f1439e8ce72392195c5228fd500c61254a3a89ed13d240344ba868f01962bd2522c06b130e3fb251ccac512eb198c32c808300d6018a24ac7ff0929239632483c890ef191c5a9863f0ff64b1c9558876874712dc10d9372857f0e8c15f48518f9e17323f5c7410b02) (q (ReplayFast.packedGroup 6 0x310c4248b110f2609146c781c50d4e1ef456c832d073e0ff469392a513ae277c57b8c95126a263c1ad858301a2357c559860b074a43bc03f47bd80c62c4c5a88e3d156513fe0318b1310a61fdc46b8979108a158c3de8ad926da0ce47f78e3d15660ec440f87b50e8213fa3dec8d712f2158c422843700c62c4c42987f7269606b45818ae914560cb41cf83fd1a4e48ac4eb89d513be27846498c95131e21d46bd922f08d20c6452387bd0eb61db43888b0f151a34d4a93882091af371c5bb89788f8f1ffc22683410f2609146c781cb13d51e86592806b162116ee59c83ee86871e8435883430b7606043ea47a18e421ac45fd8343148216ec56587cd150e1f1c3d084cf01e225723d0c3430e4212dc68686b117f619fc77e87a11f1d1f1e72092cc89df40ac73283f68703195c7ea8801252e235a1a1c7210d622fec52085bb096e0d0c50383810f8e1e3453790690cfe387400a80fb099e25721a1c339068641a21c0c7210d622fec520876d0b7612dca9a8a070faa1f1c83480fb228a17444018199167213bc1c0844b1c82093a59ccd5b05711f1e39086b10b7647143058609096e343411a83c28b7716ec7b284b72a6a1c846868e9719f23c7c4ec87d30f961ac45fd875b140e1db43e390c71672174c03080051dca2bbc6ed8af09673182c1e145bb9eca12dca9a87211a1a3a5c67c824f0d622fec2dd84b714821e8407b8e54940f1c843588913096e54d43908d0d0d622fec130826719f205f478791c50c16013c50380fb01122f940394a079b22281a599c38d1cb12b2e35a8f52952705f42e585cd096603c40394a8b82fa38622e3cb91152a171c4a986e6888f0204223408d926a0cd404648bf93ae247461c880716660632316c69f183a0bfc75940119a9e22fc008455588263f6c74387850c5900462098b8700220d843e2832f0c36186474381890aaa18b21d1c60b0745298e25c8f94924f23cc49348e5a5762914577806b16260fec4728b5305820b845318c4325062c843538a472696371c00a927f03522c242c68adf065a28dc18188f31206249c8ad8e8d0c31298e5a982e111ca29864bc8a47a2762dda522d2bf257127ae16d8d97072d25b6638874492d71e3438e906491c72ea43c68c43070e15b44bc44eb9fde01ac00c8423067636b4487881f09d650541dd8c9a919735fc57e460d87323cb4a0f428f930227b47f8417595aa10bc57a4025804a00a4140403d99524d92011d4eb164200f414787dd13aa2fbc6118b1113ae30e47ec86572716008c6278b22804716840118fe90c0a1ad43598bac807b0a3c21b93d3085e00f45918175164218340108afa82eb0a3c9e98437085e00f49cb8b22807b0ec40a3806f067205d42118b2117820dd41b98afb01a200f46648e44851f232c4f588e312d62c44147843708be25b432e842f02aa2c1c30d914b1a2527ae4658afb07322c8c0108b2107522b2c19c92e9047632a4a2e927913530fec4cec7111a2125b621b89cd27a525ae4658afb11c62c44147896b29d62c824b5c3a918462b2c08fc11f13f5238e46580ab16420ea45658cd719524ba2465c96d0c1a2b2c1d48b20913f01045a64873810223fa430c5d101a2348214cc299243e00523d1c50d0c311dbe60485a520751d3e4ef898f13aa2fbc60f47018e2639e41648c5c8cdf17f49bd462f8696330c002885700c6020c6a789f1131e20bc4198441138a00844478785043a016c0f18442843b176444e8c711a9e27c44c789e7120e27b4486883308822714209862d000e0cbc0b0835b06b21874073821d1b7118b66a789e7120e20cc22089c50826176445d8c71118a186c3a292130b1f0cc40b041d983b2110449945298ce619c444644a790c62532241c6b90d6e03ac5f344778056009c2db4247913e22ea121c7ff02f7291c3d181ad048d036642a8c428043036431680d9004205ec1218295a65606b2121c02101b205ec14a8243109e1f2488842958f2e1e6497a8979002a3c94989903b24823d9c2fd424392f208fe38084dd2076074e2c785fa82f70364010817b100e1d6c4ac8eaf0ffe51d20bdc9f1131e032c1f086930aea00844f680d900d6018c2c389e90b62126c67a9151097a1cac6e5924e81b3008442a802101b205ec065806b00c638841d981d30d7a08fc02b9474847f161c2d689ed13ce27a467a8907112e16cc2d88ed70c32186c056852908ee129c3538189151224e447988bd065e0ccc5558ad70cde05820e9c3b707660e6401080d902f616b4065806b00c6161c02b829303a618bc62784831b821d3a0bdc60f1b0e008206cce610041015e42a87ff01b21252010c0830042018c02b823f069619741218833138a19cc04f898b0d2a080422e88bb1016227c0bd424393f627e44ff89e9131e225c14a423f876625642c38731047e27e4531869d173908fe1a5865d20f20a4c41989c50ce610dc11f83fb101627c40bd898f11360804446423f86822644121417b8b0e27b44f389f113d2241c4c785b30c36357c88680ad01c9015e041802100c6197483c858700ae05ec35e823f1a9e104c4f689e71d0e27a45f78907138a19cc30c861b0aaa22ec443893d11861d143b785b6847f197450d823f13f227fc4c78294847f259c417417b80ae020c01080630cba05ec50d8adb15ba1d3c9298f07102222c439e80830cba) (ReplayFast.packedGroup 6 0x5ec56c85af162d250e0318b130b862c5a27fcb1700c62c4c27f85c38e26291227fcb1702f62b642e186a109fd170e3ad85250ece2c5469d8dac89ff2c5c5d28af709a6018c58987d913ae278443a84ff0b8620342c587c5122e05ec56c8a2b128611ac73c898307b22ba4226842e928710dc21745c389fe2e940318b1315ee1f644f0887513aa33cc4ee8b7113ae2ffc269817b15b22c5c49a832b0b8521365488ed08b87018c5898ff514562a341d88b110b862c0c1c5842f049210dc4bc8beb08d611a473c854703ba078c17a86c08b872a34588806316263fd435e8a2b17861c3c4a1843707220e3c083824921422fac32b877d109a214c2e1494388d239e48eb8821111a48f417a8bea8e1f07746d1846a8b5f214c27588d70cae01fa27fcba500c62c4c57b87d913be263c4ea89dd16e2275c5ff812702f62b6458b8a2b07320bec1d48b15158e2a34588869f0b5e3fd42d9893516de02bc2118ae909fe226c4aa80e50cef078c0cd45af8b0620341c5811b049209749aa8b3d0bf513fe68a8f630b5d134e0318b13174a2bdc0bd8ad9162e0fec26983a9158e0ce4546945d27862c4411680d11ba203ac4eb84ff24c516be2508a7c89a72e9457b806316261f744eb8bff02f62b645dc8b1507f6049c58b8a2b0b5e134c2928ff50946162c2dc80e5113628d40f78af700c62c4c3ee89d717fe16e4068880d0b06324c27f833f022a33449e18c7b042e2b1c8918b108b5f277c4c789d717fe0fec57b8401031e443457485b30fbe195c19d8583240a181422785f309a20052269cba515ee018c58987dd13aa275c0bd8ad917720fec0938b1714562f9c25084d3124222144108bb70cee16bc7b18a7d0d3e291233bcaf700c62c4c3ee89dd16e2275c5ff86bd145616cc70087df0b0628d40f784ff067e03ac08a93c318f62b1c58892a70495134e5d28af700c62c4c3ee89d717fe324c0bd8bb9162a4a4c1fd8b1707fe0b4c57484d301a2250c33b44d395b22ba419d82c10d7a48d49e18c9b24b62b1c1208cab13a608249e48b110f2e134c3874be797fe324c2d885b90f82162c07288a110d20b3c16986d097cb03e49e14ba5974a2f1e5dc8b14978b354c58a4bb985f6018c58986bd17631f745d6c09f13ad081e103817c974b2c5c0bd935715b12366a9384a48cef1a8433b417b91b22c540b588d302f62c5a253c4a70a2905ee0b58ae9089a214c6e3817b0f8e377233bc0631626214c0bd8b03258219da5ccc33110c52e0e10b8ce891b3018c46c4b7b874a20825bbc6a7162e199c3bf8831211e1d6454b8a0305fa11f428a893714a12dd66d084c896cb1d8c7754b5f837a22325aed2fb0e260e646818a028b83018c58982fb0fb90e96532882e840f018c5898207162a0bec3ee89d718721f3c62488071016353c3ad83fb15b20cf411a85c10dcd081e0318b1300d2160c1d28b1722ea2d744ea820696bb2fbc6798c6b1066177c5888437020e3c92522ca8d162121de3248876874b018c5898b5d00d21f2c9ab885315b228c452283a496bb018c58993571a4e2b62103c7dd1a4e2b643e9806316260ea41d58ac7040e2aca5a2c19703052ce60e58450959712ac24c4a8d95962a3456c8a9380c62c5446ccb1305f62362546ca9315d211341a0806316262a3414a8acb162a0bec3ee89d519e62c0c32b8b3915ee428471e81072a3a2aca59cca9315d211349878ac7068220ac469806316262a345658b1505f61f744eb8c3906862c3c6cf8b7507f6085c7be92b718ed2a4e5658b1500c62c4c17d87dd1526275a565ca8d0cae2b2c1e2807e95972b2c57488531f252b2e5468657089a01fa546c06316262a341308ac707522ea40318b1317ae096c5748a939872313c58a4a8d84b62ba43c68ba9049e2c5458782fb08063f24545c0630fba2c4a537c24917d5235626084152279106e02086908453048c2fd41df882601640ef841b1eda364c19788f911aa08a2503c17d26822a4a4f5c73b1ff126762118078921703b404483c291fb05f49a08a8a908b31a458847bd8762273407f92348e3f0d0477287058e160fe2342c5911269030e0be806f097217445c1902b01860fca27fc58316ba203217dc06316260bec1d48ac685f70bec27f8b0f0476018c5898399067251741fd83ab156600f44ce950a89ff0bec1cc880500c62c4c35e84ff0e221c4c5888339057a4c3c65982612396073459992a114a600541ba92671d6e10ca27fc06312162c4a0e0c60b03810bee0318b13073e2b6214cc60b0e820a62177c73b0e3d09e638583f082d70ff419683c500c62c4c1cf84ff162e05ac0c58ecd1fb231d40d5846b08d206bc2ad889b036e275c64a891706b61a1472181e303ca43ea0dbc0631a4e2c4a0d5c3fd065a24bc496890d122e0d6c1eb8e4305f606dc05681890e09062e1fe832d073e27ec4fc8a01121a31fc48b88751af60d6c3ed83d71c8611ac917846904f2062c17781ab11f913fe1e287bd0cae13fa3dec06316260e7c3ee89d7220a235c58a4677a54a2bda1d2c3a50f7a018c589839f15d20cb41fe89d7192a0d6c4f0887513aa2fbc48b8b1702d619dc234846b1c86062c52a80ad22411ef657489d7220a2c5432b88d689ff018c589839f0fba0e9657489d713aa44145f78b151fb22c5c03fcae910a61fdc0318b132696235c0d68b0309fe)))) (q (q (ReplayFast.packedGroup 6 0x324c3fd8a2b15ee081c43686b90d6e0e943c2895506fa0174292805b12f63d0c56394671a350df62bc869286cb028c21b83651566046c792905486cb175400c80a3087e018c589805515b206dc4ea8bef1df6277c4c78c8b073e079464b88bb11560d946e18e8902210d960318b13014610dc01e8ae90ff62bdc103903106930d0443686b90d6e167c090930b072d028e00c805515b206dc4ea8bef1df6278443a89df191600f45748cb9106620c463a8b030cae1df40518ab31172018c5898a2b02d62bda051c11b05f640ec79280a31c050bee08d834110de17ec26d80a320c20e5c7928145070a05cc615416b873e2e840f28dc31f3a11bc083840f05ea31bc50781ef207501560318b1300aa2acc1d58bdd00aa2acc0f2806316260eac00c8a2b17de05ac21f82fb162a1f744eb89df13c230e44c7887504cb04ec132869485f72fbc0b5843700aa00f457489cd06ca0d240528437007a2ba44e6834b1956108c3fd805506760bec1cb83af041a0c2c135837d01fe347c103886c86fb1fec0dd82b8869305ac21b803d15d227341a58cab08461fec00c805506760bec1d78349246a081464d903b0c4a21121a4c4230ff60cec07f8f211efa0d221b2cbef02d610dc01e8ae9139a0d2c65584230ff6006402a833b1056195c7ea82fb075e0d941a4923486cb2b1c7ea829f17122e7c5f780631626081464d903b0c4a2c4438b8b76869303fc79082071c4d0bee1ba839101fe071c790416b80323bec02a8ab3007a20cc4188c7505f605ac58a42fb83ca018c58983ab003228ac3ee8d6b198e277c4f08415131e21d423782f504cb29c45f9880682d707940318b1307560d2c40287dd13be27844c7887508de11ac2ad82cb123e255420e805b240501560318b1300aa2c540b58ac70752006451584590fba1d3c58189d713aa277c4f0842f18722fbc4c78875086e080432984c080ab0ec401e8ae904ca051c0388063162605ac56383a906761fec211877714c60d241ba8b4115ee08d402a80d10272391438e904f101909960b583b1007a2ba419d82fb0ff6108c5e0826485f705ac563806316262c3c36389d71872324c38c83b1007a2ba419d926d162905ae0b5823b161e2f1c0b5823b161e0ec401e8ae90676108c1ba8bc101a20bec4eb8bff0ede1f7a17dc06306fa2c4a0b5c3b1007a2ba40b589ed18fe170458a817f884651720b5c03d15d20cec1b9803d15d20fec211880b162900f600c8063162605ac56c82fb162a05fc1cc83a907562b1c55985c30db60d9419c941300c62c4c3ec87110dba00f4a8546dd80c62c4c5878dd112e20af458846db80c62c4c0b58ad905c601bc11d8b0f06ca374458883c90579170e0318b1302d62b6419c8bcf161e0d941bec7d91ba21c4403c8b1086cb20ac4ea8bef1fb21dbc7ea42e3867234ec1be8f5c82ff018c589816b15b20bec58a8019087a28ac1718af70fba275c4ea89df13c21d3c5ff891717de263c43a8ecd1fb205fc1b28ab306720ec42e181e303261494232846907fe0d72232c43d14aa119463888b105863b020c9c3b1067234ec1be81928b8711ac237869b07f60ffc200855b06ea2084068852d0b710d963be843d03ca11bc34d83190aea1db439987b882ff018c589801905c61f744ea8bef1fb23b344f0887513be263c3a789d715ee10f45158b0f06ca07946f7846f07fe100417a855b104223dc2518bf306421c640bf4365961e0064415806316261f744ea8bef1fb23f5432b843d02d62b64559833902360e2c1b283b117662c44269c267140a40ec62080ea86cb0e2c124811b00c62c4c2d28cb320762c4466a8ea285c70bec58a80631626006421e882b0b5a1f744ea874f17de3f6465c8fd506ca2c3c171882b00c62c4c4ea8bef1fb23f5432b8ecd13c221d421e8a2b03ca37bc23783ff0802156c410939321090d960318b1302d62b64425866e85f7018c58982fb02f7100c6b5401980322c542e089d71872313c0bd8ad909a62c3c00c8b15162e17044eb8c3900c62c4c57488d3089a0d9455985c3101638f41fd8657102631dc97980ff03760cf478a45c395d20d945598b17089a234c0bd8ad909a62c3c00c8b150b82275c61c833900c62c4c1038f0d12a606ec4058e3d07f6195c9028eac86cb2c5c0bd8ad900322c542e089d7187238dc27f41ff92a61b6c36e40d58bfa43ba00cc17b15b2134c58785c31a7603541b2877703fe018c589807f156607941d580190fb91b9e3e7884b09722a1203fc6b50d6232a49eb83b10fc500664f08875162e134c58780190b860fec03f40d589a62c3c00c85c307f62c5c0318b1301aa2acc1d581e51516278443a807e81ab2c5c0bd8ad909a62c3c94985c306ca34ec3bb81ff14c62a341d88f0d01aa16ac06480eb0fc50d9669d86b317a107fe3e8833f06ca07fa2e1cec3162d00660bd8ad909a62c3c58b8853003116be2d194668693108c19d837901ea32a462383490dcd134e2d780631626134c5598df513ae30e45e245af82f62b6419c80631626134c5598df513c221d40f283ab02f62b6458b85af07f6108c03fc46b086e01fc32b8dc68b5f2c5c0318b130b862c5c2d7875b1b5916be9498ba502f62b6458b80631626214c7f7890f282a085c37a44ff86760ec4226837d18ee32741c844d389a62e940318b1309fe250c5418b152526) (ReplayFast.packedGroup 6 0x86638884bd0dda140c41b849b13f627a44cd41738b021a02076c60b0a09032e13081810d62244a055c06b0eda1fdc42983a31bd636b48e881a50fa21ad432681131aea3be2041c01115722b7c8248b2680fb2cac3fd8599157a18041a08ffd1cf6046c436856d092601f40768087204e05cc346407d8682083c96b8396807f1f74286402f80fa058a010c43d20a5004e534861c80230084009801129ba00bc01f83b90ca6032a010d2d30023004414982bb000a020c017803f0042004414982bb25ba2b54882843d125a27e4129915f214e3f62009c01325ba02ac15d821881574b4c009c02f007e008415d801105261f5c56a80ab189e0cb400c89ed121a433c286885507662abc1ce83b71422004c49443b7805e00fc01082bb15aa02ac0088293189e27b448687d70032433c28683b30c06032a1d9c60f10aa00bc01f802100220a4c50887f51bd22be215dc2bb077e165a170c06b00310aee6d483b3005e00fc79a80cb804200441498c4f13e2263c55781e501961a52151c7551c661d4a10ec7d1090508660088fec842323bc8d740d9a0c60fda008c21925c20ee41d98011005e0d0440080d90b361f54304864f00da40d410886b50d6243bc39b8179170a141422483c08423084439e821c84230044017803f00d6086406c83b307722004304864f00da08440a983410b361f544288c4913de26dc109820f03de0104160869d01060a8c1e287230c4e0e5c1f880a507f60b8498d892316c21df41768e870cd2199c46388eb055e1d5210ec011005e00fc035821901b21824108859b1892279c5f792e1010610dc96b83831fa217d40658832842308641d983b901b21824008859b1002193c036903525c20d043ea82a30d7605e439591b108920e0c5b080871e2617241084219980e03620bad041193a01b40cb896082b32d2c3a84057834a10d2008c057002100d63ff820b041a1c2c3a840118d0a05d40418035003203641a083c5110600442ff865d010601046de89f9105e50c40418d5313ce2fbc6348c07076618bc56e4011808233ec0658041010600642d68833086e201c00889ed020e33d46d480190106070c0ac4011819601040418c5107220edc40389ed13ce27c4486898f002105d6402803501b21cc425b89e30c124b8428290a30b020f920accb07287e2b5c74d8b4c806b03641a180190106010401a880713e2263c4f389ed121a036439287f125ba16b41e28175019600464838bef10ae37dc20985c3002208645648b050b1a056210cc225043e2aa40f0855482eb1c9406c87f125ba013c4ba4035806a03660ba80578ffe113406c805682eb00bc4c38175010600fc01082bb0106008432986030e7a3d7c669894f1d0d05d61e28341130e05d4017803f0042020c51e880d1586288c00c815915aa0ecc4ac8f5f20263a1c57c83fb0e62352c42d8cdb234e51442cb919e82b3353c209839b13ce3a1c5f789070f0a087430d8619002217640ac85130432258a37ac091011e317a36fc9c924a11b6ea438afa891f05b41fb4175805e0edc1a0848f02ea256485c4175807e00844c3848f15f2288c00c83b706820f1402b8afb01060aec36d81751e0e202c408841711621b744ff898f0d2a07942cb8aae8dbb19c42ec417593da279c4f88cf517de263c4198695086e07941c88aaf020e399c0ba46db8826353c7438e8f13ce1e240f18bef043a117c419448f807e00844c38019076e0d043eb86db101627b467a848f0a1a11348ed83911a3a2bd2247c03f0042261c15d882b1e6e0d0401f80210db61ce4743848f1ebd1b6e01083fb0826264456a4685805e00fa329c72b23b630ea303c1dd088211aa2e1c02700520d822e0c29315dd028e4a980a28a1b020c594441d8a2614345a443858a26187a1b2c7dd13aa2fbc0148227043e08946a3836513aa2fbc1c28e1f0d3e2c949e98c22870b278443a89d517de275c64a8587118a164c2ca88fb12c62194450838515e60ff46c9835b03ca078c07343858cba308c417881727a50d964ea8bef13ae1af41308729017e197461189c5105e10dc3be86a10f0a1c2449a87d10d721adc2c688c5072e22ec090844515cd0bae5a98a06840f0e7c6f041b7864e0baa051c5d1152a12e436f940080c722c492540558d26176c2a58b4e8033015456c8019152500f652683310d0900660318b1301462c4410387130032015456c81b713aa2fbc77d8d251bf6231c47589dd16e2275c4d98c93007a20ac6348de71b8a46bc5bb420780c62c4c00c805515b206dc4ea8bef1df6028c5888d251bf622ec46d88c7126e223443c89df191627745b889d713660e7c01e8ae910562c3c10386571faa0d94418843706821a9c1c28ab303ca0e941288c83097a012c3118f4b0c0e04da128c25103f2002c6c443a584da1c5c1e190aa870b018c589811b25160e5c56382490e2e37121b2c01901461dfc588420781462c4402a8ad9036e27545f78c690031028e02a8ad9036e27545f7803d15d21fec00c882b014610dc1a083651faa20bc3be8385161e2db4358886d040e16ac64c9164870b006441583651faa2c0c051843f00c62c4c02a8ad9036e27545f78efb13ae2ffc1cf8385228e353445d8e011156036c070810e870b00640318b1300aa2b640db89d517de20ac1b28fd5105e00f457480a3086e3bec4ef898f13ae)) (q (ReplayFast.packedGroup 6 0x506008834100d6113401d87ff019a00d43f4819507e60e640ba82130faa082c2c18205056a041c09281bf00ae0f0c08b811b02824ec42d58d4125660ba43c989d525e633cc32b85de832b0d04035844d00761ffc06680350fd20e640ba82130faa082c10282b5020e049400c81c7193a06649d8806f2396065495993f50f264bcc32b81ad1d2a158c2d581410ba6139c24d8711041a0ba403489d519e63f82106c011259d082e105820d18ed082e226885f076a3a54979877d07320d0403580350ffe05d4109829f040a04941fd820b0246083c1e0825b80823dfa107c011164e2e2c58d420d889a217c1da8e9525e60d0403580350ffe05d41098205038e082e3c993b0819b410415b8278807700ec3ff8341089a04941c883af072e0964105828b051a033416d81ad0f8e0a14344420ba3963de49e740cd80220d042268391076a0ebc1cb8261073204941e292f30efa1e4c00a81a902b2010440389ed18fe1f7454d80cc82b32c742418b22819b0044035801910562c9c58d94f716422ae44048b8b03ca27bc53389b705f216f4223403b868211341cb87ff00d600ec066820b0bfe0fe40e592f30f3e1252066c1250076472c1a0844d07220e5c3ff826b1ef21e3462183f125e61eac3d78fab05b606b434483b122d2013c660403b868211341cb87ff00761f54107826b0dfa1adc381859f25e64a742b187ff24e21ee201dc011068211341c88399072e092409287ff00d603341359025041608342ff83f907f6072c979877d00762c6c5908acd18421c544d289ec8077409417492a713ae277461c8b710de600ec59140cd868211343ff806b1e4a4104066825b05720fc40cb815884b71134792834100d601b40acc01d1672096a092c125068211341cb87ff02b20834409830b1ef20ae4038806d05ae0d0422683970ffe107c14686810f9e1acc60d80150f264bcc142c5630f7105661a0844d024a0e5c3ff815904160c2c1f4904082b30d0422687ff07f2065c092839702b229041428505060a107c0d682031b361ba454c8344860b1ffc0ac8125050a065c5208341089a0e441cb826306260c1481d85a30e661ee43748fcb09c217da2d1c369193114161a0844d072e141420f8597862615b676c92f28a0b0d0422687ff07f20e5c03586b5040617fc0e58d9b0dc5107e3ff826b0f1a19fc38e92f30ada0b6c94e4285832e29040aa83fb068211341c88397267e0ebc1468259050a1ba421a849b083e27ac03580191056295c40589ed13ce27a448385b11fd6186a20fc1ad20760d164e585f4824b11341a087ff00d6049438283f0824b049422683410ffe01ac15b8093061e4bcc1a283f31db204842d185ed0be21acc7cc851f1f050d1603587ff0682113409282b7061e4bcc0499467193a1acc037851f1db217b42f88f82856f410415c806d1939049622683410ffe01ac0ba82b7024905d69bb85fe827f31dc07f833c824b0494979813f0246165a09fc159024a4bcc1a0806b089a00d43f4839903de041c09f87dd13ae30e440583fb18ee1e4c0e38014827f00440358019146e2c245f0858d1fc225cc67a891d1b7a186c30c87650e9624d478d80b9083904961a0806b089a00d43f481cf035a0054092813f02821ccc7e84159802211341a087ff00d6006459385050b864bcc0ac85ff056e082c0d683970fd22c2c092810707620ed40e18e2520e5056622683410ffe05d41cb8159068211340ba83970b864bcc28287ff00d605541a2830b07e2065c00e80cd018200445938341267e2b3c226839704d22c8c38b82490cae3b6430184bd190a03544d1891d083d180e0088341089a0e441cc8b270fc2275c48e841f1cf64e6a20fc06b003245e457f4345868211340ba85c325e614143ff80150ada158c1a283f1032e19fc520841e868b170c9798505002a158c1a0844d02ea3de4966841e82eb11341a087ff00d605d400881070b864bcc32b8505164e11341a087ff00d6024c38f830b05661fa41cc86031452519c64e806f0332147c3048b0b233e451c0a0834515fd18260088b2700d600642d185f102362b843458abb15fe0384021460380d61ffc22680930e3e0c2c3f482b30b864bcc301843507623a5478686b302423b62301c0110b8601ac3ff844d01261c7c18587e90732041c9798657164e069430493d7023605041a286028c13004432b9529164d180e585914715fd170e282844d06821ffc2e186030c12410418787508c1301ac64e806d032e3c544094603889a0d041cb87931c99170e282844d06821ffc03585c30bff0fc45a283f88b87141418785978f2600522aac3310839141622687ff00d602440478505039e071c38f92f31e06317c09782130f3e1e943714505889a0d043ff83970a0a4bcc16d81cb04161d42282c011068211341c88399072e092459387ff0efa14142cf82591e4a2b3c591871718b114163c680910ffe0d0400f8b391e0611341c88397011e09ac3cf8d9b076a0a141e086e9090e3f4a241c0110efa2c9c1c88397073229ba20fc391072e09ac146828b0f7103a6074808687cb385434a43c180222c9c55d806b1c7e38f21dfc5b10b66037c54843b9802228dc577815f02b610721dbd2a7195a2af21d9c9fb18fe0ba215dc5990b9e0de4246820902410a4e20f82b3207d094e895853f17ca393c9af916924dd) (q (ReplayFast.packedGroup 6 0x179c1ba8449057a032c3b98a7a88571ae4133891281970ebc06582bd24ce01cc3bd842b00f1097e12f8bf886230e2c188842e8f5319b43d4424b8e2a092a001c32f00051de6429884487130e0c1c441e78762079a03fc6b300fd19463fd87788c27184c328468d8c26200a343c6130d191936309864c8037184c00d41838c26060a00ec6130039192e309864a8a43184c290451f8c26147a291c6130a4518e63098686803318e400c46318c62006231ac6350031215ea26801882f305e400c416f82de006231ec63d0031190632080188c8b191400c46298c5200620b8c171003105de0bb80188c5718ac00c463f8c7e006228cc5190031190e32180188cfb19f400c46798cf2006228bc5170031169e2d380188b43168400c459b8b3600623fcc7f9003120064008018816719b405947a98b1a1ea2012c0251501092e005824a8da719644e3400380062a92365c6d30d9518de2c3863690ab214c5234851868238aa000c001196916762ce90348d03540c24140e9a07603a2146c28d0a0913fe39a868080d701ac27f452d8a5a24ea422c7f711c51e8e2c387a287130e2459948358e26317237fc0270dfd1fce39987f2902f03cc4ae481188ea3e12406c3b1209d1fd60008b568a8714f42a147f1884620d224fc02b093d1fbe0158a908fd301c4a7247e580562a223f1d3c5083d1f7e3ec84828faf4e9c28642e387620b8a03fc33f00fd19be2ea866e8f5f214c4b54275875e09d23d2c6b726511e261a08ee48ea31e3c66e473d8d62362a39cc3af18591cde3c78e1c8e630ebc796411d8fee0472395c741243d1c9635a92b081ab166406a463b8ffe4b02177c3bb05dd18563c6824e868f0d1c43b44e58d621392283d47b0609123ea2f850c866f424c24142199f8a14320c0d28b0fca1c0a055c39f1fbe0e641d58aab066e086402680ab03021cbc73a8a8f1c090cde7ef8261066d086610c839f066f0eac0558aaa84330e7c1d58aab022e3f7c1cc81811ce9054631d801881570e647ef872528f602ac0a8945f0ede1a3c56b833704323754145421994361c2c56a858518d20f8c5de89fb020e02d467a8c7f22a208643ec43378ede2b5c347804d0e822b4c662843d13f627fc67a8c7f131e374456d870b15aa2eec85084bd020e141c59f85751e7d05463a0804d0ede054446b40ab9fbe01343a083990c0a182c56b8ad5066e2b8c035801901560dc414543378c0a2b5c3058ad50b0a1a3c50d81271fbe0e6463483e3177a27ec4ff8107016a33d463f898f22a21f6414584c304322b4c19989631152348c08742198eda130c1958741243e0f143fd833703de08643708bd10dc612b49638681025e123a10cc04d0d6640dc30a8437089602142bf82188e4b1cac00c870507562aaca3d8fdf0e4a1dbc3988ad68e4b1cac38283ab155651ec7ef8725006a06fc4b9876f28ea279c4838ad300321a9c50d8ad716b61a3c25f8cf114b2186c26183330ec61d945344731a86e00d40df947312e6344437684be8e571c141d58aab1fbe01ac392d45f0ede1c8e22c8ad68e3f1ca4130935d197e1f4485c470b874612dc3058f6514b62902382cae1073e120a2b7c56f1c9a36dc3cd470382360ed41c941158fa21ae413486b702291bf635986b502411bc624a87b4874b07941d586990fde11c208ac121072d03a608a80e8802300441d2468b8022430a342c011121519d600888e48ca70044465464f802230d2317c01117c1189e0088de28c230044610440d80221032028c01100a109fe008827e8c1f00448b1460980223b72301c0111c1d0ac600882b08bff0044a7b45f98022516a2f8c011213117b60088a9a8b8700449f745ab802217e21f6c01107d9028600880a08b470044468456d8022342a1e1c011078515060088acc8a0b004451b44a38022184224ac01110b1120e0088b26883f004458443e980222bf21a2c01115bd0c4e0088ab8860b004459042f980222c6a16bcefb138a223215bc58510163a3c4f689e703ca07744f48cf517de318c2d985df21fa0ad64e284d8851b00ac5178a331446289c3898fa685171f746e8839f15b50a1620b81e31d1d09e63b38dbd1f0e262c293869284c73f842c680b521ce23d4481861a84a728ec5788b1d16462bfc389869f0b0e3b443ec831b0942128c4ef833506661dbc4c788e71c2a083e4aa819a84174a9c71e941f15763bb455641c780222c9c5788b1d0cea2b3a0a0c011159a2ae41d38140837f30e4a3a41959aee019a0bac865115905060088b2715de30dc55c40cd84a64912049c01100d60064584858d17c2186201dc06b0032195c0d68fe1161500d6092844d06821ffc0358035011e00ec1cb8263061609a41f883f90de2065c00e403b806a024c092844d0ffe01ac38f830b061e1fa497983990cae00ec08d80cd176254a2066c011024a00d403587ff0126113438f803b061e4bcc08d8657164e53dc55c8dbd1c2d00ee01a806b0ffe024c226871f061e15b201ac01106821ffc226819507e60fec01d806b019a05d410987d504160a7c01a812502822c9c58d94f7159a083c404877d13da4bcc4cc81ad1b1e3d442a08fa929e905061a0806b089a00ec3ff80cd006a1fa40ca83f307f60e640ba82130faa082c0838125003205041d88e9525e61e4c00a81230b5601a412d8b1d159e1b1c4ea8cf30385) (ReplayFast.packedGroup 6 0x24d48bc833314d10bde1d8833913ae27545ff8cf31c02177c068810728120e4c0a482870e590b7e3ad82e10e221c4c95386c316460b8c02687f726ae214c6f5800f0cb214f457d8ea70a05094e02082530e261b0c5918ab726ae0eac6a48afa84a701043ad87d913aa33cc16f839906720b840e184bf04a6041c25e8abb07221fdc9ab88531b5a507c4bc84a3001e34ec2bd83ac85bf1f644ef898f13aa33cc1708253156e2aec33593570ebe1d8432c8aaf24aa010a129c2e10cb232b2127c0d70fdd082e06f8062838b0ebc19c882728ba0dd4763822d046e40ec5a982de82b320745b7413581de07d419c81d7008217fc09a81c5041606b498d8158841707d407781d70bfe04d401a8453041507160eb8035067207144bc8159041710bc3ca930723ce082a0e2c2e103ae2bfc2c38b23163a1c4c01a8af1147640942a387df13ba27544ef831b04a63b445b88f63131e0cd4567937105ed05660d68979002a213c0918158826b07d40778339026a49040eb80410bfe2c743af838b1c2a2aec6fa89df131e093c00a8035038a0eac170869b062e010c98d8afe862f1d7c3b0854714764c6c03180df15fd093e1c58abb05c20bb42299307159e37cc0e9c69b0336153432f8a38838b0e2c32b81ad10864c1c105413583ae010458e875f0ec217fc01a81350cae06b412e8311041504d60eb82490f962c8c58e82e1038a10bc55d8e151bea0eac4ef8beb1d46322c4c787810f0612f42f985fb0bfa041c57f813502623dbc06f8052838b25e41c68f4e81df00ec3e4847900761f2439b81f500761f243e587f7038a074c98780ef00820cdc7238b0b0f1a0b847dc84bd1dc103be01d87cb0f921d6c0fa824f0f3200543908a73095a12d4371823501dd093e0fa803b0f921f2c2be824f002a1c847fd424f8eb61c84539824f099e12d4371826701df08f407741d38eb617fc3c686150cfe1c747fd82670dc23b5424381d3002a2f44077c07301de205a0e9c56103a507164bc803b1076071201dc75b03ea00ec18b897908a6005a11fc9790f2e0a5411f40178ef2214c42a801706510c5e01d82c590a6310a01dc03b188625e40e2c75b0ea100ee0fa803b12f2071439b41d389ca1c7476a84e6819313cc0648392838b20fc42089790f9e1ac406381c509ba074a0e2c0410781031e35c86b706720ec49eb8e75039900ee0fa833905c24c3c0d380c70d6217fc02083371c8e1f6c3c68b0b13aa277c427865919e6263c76c803b020e0e441d883e4834f0a548c7884f233a15ac00a40c783ea4c3c3ad833905c20b1413482670f1a213c0d390870bfe010419b8b0b0b1a3ee432b84bd018e0e441cc8ede834f195c19c87270e0e50bc25e80c7002a0e440e581c507320db41b487d502fa192c16181a700822f447ad42c586721f547d4831685872c2c2418d0115fd07d60fa872707b607d4162834501560b8426b86570d1e22e456a837f0586161c8f844d7868a02ac5eb81f5058a0d1405582e1123a0d143758e3d155610ec56b858d0fba27544ef8cf3131e070c25f86931a46135c2408e1e89af152c2c684c9128e22bc08790e70c3510ee26a8dff20a90f6e0fa834501561bac170834315aa161c02187dd13ae27544ef8bff19e6263c2d8843b0d26363456b84bf21fa35dc2a583da887707d46c6868e87b70d140218ad70d1e3404094910d09920394452894685ef12847b78ba6858b1f141a280ab03ea286c17082c313ae27544ef891d131e0b1456a8043015e3dbc17b8ba90cae38f430c861b221a1a4c07285130aea226c3d788bd11ce2b6c7b1816085ef0d1405582c313ae2b8401a81be858b07d41a280ab0586275c61c832b05c20b1457081bf1892135c3ff86b114850b160fa834501560b0c4f0887513aa33cc16282e10fee214c31d8c4314622b4c0eb8779086e0fec19a8ad7157e11a450e8c7d03860c7426c42c58f8a0d1405582e10cb6144416189d7123a1862161c7dd068907d61a28add0bce2b6c38982c303ea2b84121c0411dd507d617081f50b1a075c56b41f587b60d1456e85e715b61c4c16187db13be263c4ea8cf313ae324c42991a91fe6090c3be87810f06231c44688bb12aa0b1469a86cd03ea0bdc92f8ad285ef286c170833510c6075c23a84bf15ad0b163af8761143619dc4584243868a2b742f38adb0e260b0c3ed89d705c23fcc1ed89df131e27745b889b31926214c8d48a1b17d631e40fd82c50ebe1d8417b8ad304862b5c347910d1f7a131403142f793ba2dc44eb891d068a2b742f38adb0e26286c170833511ae075c32b8ad722b633f45a442c583f634d436685bd0eaa11d417b82c5118e23ac4b18335055d0f6e1a28add0bce2b6c38982c30fb6277c4c78f6f05c10b0e055834483af214c3fb88d7269606b20d8c43b02ba0f6c1ec846908d60b0c15687c5066a075c0d8841d0c41179e2f3880290b31a9c91e936e908b1db47618d0f1e75200e17088030eda3b0c79d8ef9034a01cc676864c90070d140558ae10ef706fc5eb45e795ba049435e834510a618ec055824315aa2b5c34787dd1a0213146a489df0986263c2968692811b275c04689d489af286c56b868f071f16344eb88bf0ec636f215ec1ad024604842f984d7002908762c391d910150736358821c81971c9c19c842b07260e3c9508389039a1ac435b8a53002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e2009c90507bd000e35e85ff07d200ec286875b00061fe42cd863f104e0fec00985c1087a025c1828bb313f2245c05b85d10b9a0a6400c81551c1a170a05bc50d0b8210f41828bb313f2245c1fd859b08a2065c2e580b70c6a15a42fe86570a1a10f41828bb3140221d476c879b0c160c4c0f28def08da32bc1d383190aea0f9c2a040b7834217041fd815527723c441ec85c303920cac1b58390812f14342e0843d0ff218fc41383fb0b36025c0d08451032e172c05b863502aa4ee478881c90286107c65c89f91402245c43a85c301f20d9a0a1c6010bf640ac26d87e6816f15a40a18e410d12005430085eb0bd202dc134914d070e0a5c1c98d1f0785050e0d0850d0b8210f433e81cf03a2107c65c8a0110ea0d9c07c8143028a373c00287291a710d9e1fd8313004237bc1a2839906ce0e42228c631288e00620cbcb7f134e520431a40978a1a1fe431f882707f6166c2e885cd053218c400c81cb032e3c4404b87f90c7e166c00c81550c4e170421e883313f228049a8891710ea170c65980c70e7a0aa618983991bdd0a663fc8b7f0a6a4ea431a94011f96065c6e740138ff218fc41383fb0b362d049638013062602463058c80802714340098437012106a631f859b0ff235441a0841f18d606a418240918682049c31f859b0ff2354420f8091035321b435c86b702f2067e8208ed90c69024635083050d1631ac4fc89b31c1612cc28585d10eb240ac79c407b90da0d2435c81150d6e19e40bc8c5e80270d1428690531aa2107a001c6bd0bfe00ec28687610ebe1d6c32e80130352114421f883713fe263c03d8d5f0a1a197421f883713f224745008875136627ec18982ed002a17043fd83e90a0a0d042fc848d022e0d140018399073641841ca8541083e09642c68e8518bd01ee286865d087e20dc4fc891d140221d44ff898f136627ec2e087fb07d214140488d5f062612341a2800307320e6c2a0860b0532109c0cf8826800724343508003174221a444288c3118a0aa403d448d8682108c5e043ad8b3221b42fb8121091a29ac1d6804e85531554479407b80f61d6415488c50c3a163c479445183521af42ff83e9002600ec28686a108a2170428885470ff6197441789f9123a26cc30c861d0eb2160c2c68155053e107c6a892c70a3e0fdc3e880fd099a2b2a228c1a908a1121e0f181dd0d81114601d850d0cba1d843af845103c6121c220886b12be14342bc8cb0890f143432e8505106e27fc4c78b4e88a3197428288b1118e110441b89ff131e25120d4c6bd0bfe0fa400985c10076143432e87610ebe1a2c3a38451090e18743fd891d13f249440d4841e890f1d1c28687870cba14142208a651042078c30e891d131627e422144518e8e00ec28687870d161e143be86bd0bfe004c2e087fb0cba1d843af850502aa114421b8441139a299445d834507da23dc41081e30822062424386191302261448688751c6a364a243c3410a0a160c2c688c510da107c0f78115208111460aa87fb0a1a19741f4875b106627e44ff8a01123a263c43a845116822d4c30c87e90b1a347c74f841e88a31974282834507da2e846d943ed868a0e641cd871f0a8106a62cc8055a64e21b2009c03b0a1a015401d850d087a0f1432e87610ebe1a842828917123a06a4009874d07da1142009c03b0a1a1974282875f0ec206a44d9891d0d42004a0d4c91d0cba06a2228c61b08a640b21f6c7c50c2e0f7a009c7590c320ab42c9801283531e143c387470c3a05740ad86c080ab27e46dd403b8d7a17fc3ad87f710a600ec1f48a310cea37aa01dc6bd0bfe015401d81a880ab214c3fb80550cae211a02ac0550353075c20f405585c2161c42987f70ec21d7c35085050eb617544248847023a3b6400a85630f6a1c441f683050e82150402a8317089a170201dc2e10ec21d7c35085d50c5e14143be87950f1a1e4c1828015035211444b989a300763da4131866b0a82130c38a87430de51146170858d0a0a2ffc48e8935062e38042d891790656170405787ed02aa07bc228403b8d7a1e543c9801505c216342ff87610d421754317850512e6262c131803b0d86266ca5b89650656241c30c917902aa114c22881ef221a1072229c5c106660ee201dc78d060a0b842ea862f0b1a268c3ca8793002a1df4350803b0de60d1412493331d920c4a02ac9a30ec24dc44c5897305c216342ea862f0a0a01521f6c8530fee2ea41628ed903a21d4400a403b85c2163442987f70ec21d7c35085d50c5e14143ad834b26ae208c1f484230b820c5c4b9898b13ae1a4c886845300760fb2229c66b00c50c5e48e831707b7144c30c4253808240943ad82e11056094c5138b0716162c14389875f0ec24d5c46b8dad14ae2bd432b84231ba23b442298ae684a701043ad82e10b1a094c58e87f726ae235c4298deb1b5a19649a58af9034a34ec71e91cf0a7a2ad41bfc2f70fb21c443da8793048a0b7e4bc8b5084a70104812825305be0dfc01a83db15fe0b840208659006a2bc43b0875f147616343ec8fa708a7275c250831687b7395c64880f905ca085c93493810c1642421bfc2e10b1a1fdc9ab88d710a6195c275837f14462b943b087d90636275c1998335123a18648ad841c86ff1d6c6f58dad11ae06948e787f710a6195c9a582e10b1a0bdc3ec436d898612845064317923a) (ReplayFast.packedGroup 6 0x1adc24983050bf62ecc499841f13f624840c782dc830706640c182310743190c039408f8026170435e85ff0eb61d7c3b0803b0006055c060808f0a1907e62b3903e83933bec63a88c6811f0cac21187fb011e2dbc4b28bef176620cc0e48304811f197441989fb13d22dba03ac08f025e01d2060c32b0b82143435e843703f20e841a28b4108460ec450589cd03320dcc1ba8c9b025e0814171808f0182007432143a18f8a14141978331088210fc1d08487111a221c41088c3281e038c2088bff13d2222c4c581650cba44321d0c7850cce20bc4fd89f913d226cca078889104223bc47382af0a1e2e020fcc4370b5a1f1419585c10d7a0c4c0d983450662014e220843f1d92014c32e86670bba0592029c0e1073a0794220843f1d9235841d0866712de014c20888948367108c50589cd01fe0dd41bc83af1935055e35e85ff002617043fd80030b5a00ec28687610ebe1a84282875b03660c1434581f90b16161420f8157086e10fc2208341096a0c4c1de83450846282c0e28c9b02571ef409543bd83ca0f7c1ce80e1116627e40988dfb077a044225ac11b251610bc83083970a820d141cc82490e2a0894a368e2e82af000c0fc85890b161a8401d850d002606cc182868b036a1d842828bb313f627e44f4890d1c9226cc0ab85410e2a28b47178c7910c623b44a691af170215446c44157800607e42c2841f0ede000c0fc8585083e06cc35e85ff002617043fd87610ebe14143ad831302ae0d1421181c483f300ec28681b3060a004c00187610d4223cc4fd8bb30a1a0c143458bbd0cce19a433186a1126a268c47989b5036a10fc46388bb11d62edc22b82af03f2002c2638c8288af231c49b86a117023624005847d152e320c38a8eb2836b197423d41b38026000c01d81b30b0e1a8488585870a1a19743b0875f0d4214142d988f3130245e40c48869118606d2205c4d50e4e03443fd843b062603841a28423246a01e464d804f1e5e1e220dac58711e626044fd861922f21d1c0568161036a20e20d9c003007614343b0875f0d4214140d9841f0c5e1614479898d13f6328c8868b7a83671af42ff80130b821d6c14981b3086e16843fd807a852716843fd8b4106764ebc3ea86450c861adc03981790fd20a4c529844f18dd06ce001803b0a1a1d843af8345036624bc4fd835c87bf2ffc64a815686bb0d14282883118ea0a643be8787090e20841f68a0885333bec5328830836716843b0875f0a0a27a448690cb0626055e070839d212a394401688210d9228d42da40978b420bec22784490f2204547fd402f98de041c6e140138d7a000c01d850d0bfe1d843af86a10a0a025c01786570ada18bc32e86690cce06cc1a28457087a055c486835d0532231c15588f30d42162c2c483df00be21a44a888c31b12058c00989b887bf16242c586a1080e102c1eb821f123600344db89511b110a6648688b10532102c10f8a4886bb2434350878711e610142c584b482af0d142d08505123226d40ab83d707be101c1ae4157868a16841e2850505560ab44638a491162038c20385c302aa055c31a815100a2190c239923b07da464222bc3450a1a199c33486a10d16115a1efc3df0eb205542858150896b141446380511162087c20544579d9a10f41fe89fb13f223cc20289170b16115c1eb41b38a1a199c334865d012e1a84282843d016e0c143458bb313f627e44798405122e26cc2c581b308af0aac14bc2ad00a106ce1eb8d890802252205bc50d0cba15b419c81c8805f1d7c3b086bd0bfe00ec0018097078a1a8405b802f068a06cc14b930f19661ca413093bd02461b5c8b687a502410a5e286843d078a0a5c18988711abd113e33e867900290e362c389251abd0c0e133903b04d20e347748c6e852f0ce41d8842f06220e2c08d8ee909a506ce286841f0b0a4002017c50d0ec21d7c3508505089e00bc3c28787052e107c2c288f3060624646058901281e428445889ab118e06cc1ef4297887a24541b3402f889e14343b0875f0d42141422b843d096a135c2c58589052e20e410f89fb13f2243448b89b308160f7c02f886912a2230c0178d8889af1434350902c896b0f9c18991bf1a0e259222bc50d0d42141420f85850a7623cc181902d136a302c5c0940f0aa226aa227c50d087a0ab43a4850d0ec21d7c350829687cf1c9c21d43679b022794189885d0a810a6607189e9121a16dc364840a852f14148168839146a27ec41089e9121a102c3648a6c816f1af42ff86a10ec200ec001875f012e0c1405b83450a1a0f14a1a8005087a27ec6c085f1028b1dbc18940b7878a14345de8c690b0616144ff841f131e0a5a04bc1450a1a1a2c196834506660cd43e2832b0d42141405b8ecd012e27ec4ff89e91c92263c14c86570c5e19a433385a10faa42941898ea1060a1af428288210fde25fc47385b5209a11cc06885411cba1aea14cc50d087a0c141e281d10b420a5e0e7842f0622115c774844e83a3141420f8bbb221a130c5a44145865a0d141998335065614343508505016e025c0a289fb13fe33d44c781c9039e0ec406387d50b42169c20f82672065073e6af83128393195c31785a10faa4ebc0a1c6b70285051621e8fd91d9a3bec63a86570c5e1e1c02885a108e64ebc0a1c12118dd025e3e2865d012d02de3e285050ada1fe404bcfd9062e)) (q (ReplayFast.packedGroup 6 0x2014136850d018a0c4c0f287c506561d6c1a285ed065e0cc41ce8ce9045e08e4078843500e612e455186e1060a1f24499843707e6030c060801281e305f43b1876506260794282818517ee222447388ff08e6364c078816d125e021c67a81070242107c31785de820b0324062800305f21d6c2418105023e1704196834504762e44425945d0b8e4c1469d411f8a1a1fc46748313068a0e7439a87fb03ca08bc11c817d16a648841fd92c709722a8c4308305121224cc5f784371e9a06a2082c0030906032428680c5062607943e2832b05f214143ad83e9023e0d14196839d01c21704082821704720b3491083fb258e0d842928911192a302c496940f1b4a0722166cec90cba05fe32283a0820b0d141f4850d062605fc9639221020a3b2439a862f0cba1ba437185a1095a1ad437e81eb82f2021a0bfc7fb0a1a3b2432b862f0cba1684321927316f218d43598178823f0fa40018483019214343e282f90eb6139411d868b02fe170408f8ecc83231fc4211837506e603fc0fc41418dfa32f2064c2cd05c207ac32d865f019203143e28191100a00d40a085c1066a0ccc627843907a201444f38513120e187a166c0c9018a000c17c82cd077a134c0c843bd85f20d1411d83af0bc90b3616683778b820cb428d8344859b39dc01a41eb81920314195800305f207ac2cc82cd068a0cb42e0803524e6113437e83911cee0f0a191d2c724410b3606481eb00060be428d82e10eb601c62cc85fd096e432485a8a5b10961404038861283d70b84062831303ca1f1400182f907d20e346af80d101c2262c4c98345123a21d497491790c3215040aa83a71b4a114c01a844d1399032617080c506261f1400182f90eb6107c31780c907d2128c1c68d5f01a203844c6834513d233d4974899b0bb6013c24d84bd03d50326189862f059a1fdc19583230fe211340648fa118aa2de43598377077a165c13543bd994a0974815904086ef11343288851072e16ac213881d22ee3232064c17d2596007c101822f07860322191c7f70b820cb41a280a39722212c0518f0c859b07942418e8f080612d2062c0c507d2000c13ec2f90eb60e8a0c1ca630325031600180c509060ef4286818306560be43ad84eb09ae0b0416682d1058e09f4191896517de2ecc41983050ada19741a8c5a10c490c8e3e2875b0b62126c53987c50b62126c2d980d106561d6c1828bb3140221d473c839906a20d1485a83770476203213ec50d0f8a1f0c1958437087e1104830928b023610bc1cc8541072e0d141248cf9065e0cc48b283050d16143c4b288df0b620c8c13e450f97de2e7c5c48dfb19061d6423e805089d71f143e1832b00060be4292852f0a5614c42d8896517fe2fbc5c4898b0d2615b432e85a10c4a0c143458bb31d9a1d6421b85c109cf0a7c96383f089af143426b85050ed607244dd89bf03c60a644ad84dd93fe263c0cd408f8a1a1f14282832d0662023c0e489fb13d2503a26bc50d0a0a10dc21e843f088210bc1a28331065e1f143e1876b039226eca0788e911ce29944468965055e143c5c48758818b0ef428681830f8a000c282875b100a1d943b184d7078a031419783311a9e27b44f389f113d22fbc4c7940f1df6023c100843f12fd031628682f9068a137418283b1085e031465d44dda10e08d45da44d78a1a0be4304877d21661a2a1dec183077a134c081834489a720143e287c31b8212d601a85c0877b060c0c8c1d70905060e093818303220d14001848305f201fc0c98bd105f10646241862f083e1f1419685c1032225541ae850d05ba0ef425a89fb19ea176c2a58578896b3bec1efc9c50a9d0ef6198832d0b820d7428681650c5e1a4a0b2c41f0f8a26344c48cf517de318c75e816485bb14bc298813d19be266a0c8c32d0b8218bc20f8ebf06620cbc24187c5000614144738191081e0b3416e850d06bb214c46b87c724bd0b7615a892b05ba11040ee846c85bb229c0878a6514410ad65f78c6305ad0646198832f0c5e107c282819105c214340e4852f093a337c09e41c980be27043b541918f8a107430c898113d233d46bb85b0830718bc20f8505100a0a145fb81830b82064420982b7006a14320c8c345030617044028035076214340628dd30f0a0b5a0c1c7c3065a1eca0b2c7c5083e18bc15a85de82af1fe422840c58f8a1f0c4fd89f913d230e45ce85b310160d541a240c18332055400182f9006a184c2868aa30d1600ea04bcf0f12ee285a03ac68b1d0d00ee3e2865d0aba20ba009c1790c561acc3ea400382ae1f1400985c1000600ec28686bd0bfe1d843af86a10a0a1d6c0608075065e0cc404789fb13f228044f48cf51c9226cc43a85b306aa0d5c1a880e301c21bfc303846908d621a444488210fde0c4c53288ad11de3ecc0878b970e220f543ac841f0a26143c23e8097090e0c1491e8c82811f0d2c2828bb310623bec63a88330532060c1828787090e19744108c7106ba038c2088165032224b203ac75b0ebe1d8435e85ff0076000c0098157018216b43e2832b0b8214343ae83451682023c03a9235282a03441d8918b243616cca2880c512ca2fbc5d98cb910660c1420f865718dd060e4188787039101d61cc85c1068a108c2d6832b0ff61af4286850500ea07e40cc8183075e0ec41208313036601c40f283830c9a18a431581790faa) (ReplayFast.packedGroup 6 0xd141f48e410f1e098424584bd01ba17041a085f91a7a41ac1cb841f0c5e0c4c0838f3081bb10f46c08bbb0626217420f40c180420fa4415805300060be4282875b060a1a2c06e81b502c605040db8483092a1d943b1873501820bb419287bf02e615d41fd8e871016199c4f884871d6903061f4882b0d160c140a082f9036a06dc24182330e6a1254400835f064e0ae411783fb079e10dc1a0928b20820c4c07f92e9018108ce17c8735011d08be11783cf086e3a0a117c2f91b9a17b20b9c73510021efc1af87b7062a0c3c1f783f102e21f440b941b78b421a9c0d48735011e076432b844f18d20c944fc89b303fe08bc3228643103a01cc11c82b3036d08be400922100324b1c28584890a661d6407e87b9053e0c541fc41ff8c5205e491086b3119e4b1a0ecc735011e20040e4817102f21acc24486e109fe14fc31841c98e6a18d40a886450c86122428e923b00e6157c193853882c7170400182f900a6008406e81b504da0c14353868b10560fa42828ecd087a27ec4fc8a01080a23cc48b88750c1220140b183fb07fa37341a241638b160f5c1ec82ab058e0ab451a886311ee26ec46083210ed611b402d81dd02c506d618281b507d10376182802107d2014c00182f901ba17040a081b50b4220041a0886d1a861acc37e8a1702f205b431a8679089e17e49a1416d8b4220046a1886d0d6605e41a086fd010e004c1b5816d1f35004e2d08801068221b46a18013061a317c22784d10c4506a640084f1104605b632192c68283107c317906e81bb014c01083e910561a2c00182f901ba3b34002814113fe03c4297898f076237f418941418a8220ac17c8505000a03c41d883131d9a10f4500887503b103c618280f106721a9c0b689fb1e9a31a431785a1028105b619c85f111e6160c0a0cb79012d03c62b6847b0ff103761e2868b10561822062d0870e3a08cc102916d00e605a41f7408f8d6a388a02fc6b309621b82010c003004209f4189402180be120c00182f900a600841a287f10b82050417c80c9087a07944998bb3080227fc062898f17e500860f2805f0906014c00182f90a0a1d6c1ce80210b8203c46d2808f1f3a10dc06e8341068627ec4fc83050d1624344d986a7020a35f40e441058ff61494273908e811f017c24180210b821fec00182f903ca14143ad816d020a14bc0478b530c7e160c32e8cb10d161ac438e94f91de503c601085c100060be402f84830eb624ac5f781ff01bb10dc1a183051e9a18fc0d483228043000c17c805f09060e740f280530eb6457c21e83fd004224b44958933083e245c5f783050b320f5c3588aa30e3a1d243708bd3106e12c428e8626818b141406282d30391031621e82f90a0a03240e48def058e461202fc00305f21d6c02f83a30625017e41588050ec61d9400182f900a614143ad81e501820d0c182868b019203141fd84170c12017c4af833b033612dc9b98ce9131242d43e486b303f22fbc7a6817881930e9c28d8540818b0d0c18281e512661414220843f101627c44c782cc8183079428283450bda0e747478a67242619a4333843f01ba1b02029c003018a0c4c064850d0182150402980f103ca1f1417c8505045e10f421f84410b821fc404784830eca0a64166898b1872202c538841716f50b360f282990a9e1a6a14cc9f913fe30e44c78a710d2908be1d381e50f8a0be4282822f0b821fc404784830eca299c20b882100be0a644af84dc845f0e9c0f282f90a0a44fc2418b91045e27fc500898f10ea2fcc0ec422f976620cc182856d1e1d07fe5d9814083b30e9c0f28da5225e11ac20081c882830d0c182410587f6104c910848281e31f14062831303ca03242868053018200142e0808f068a150400182f90a0a03c40a08343060a04140b6c40f08220722082c3a703ca24cc0ec843f020a262449586951b4a23844a5876a82830d141d381e50bda30046a78a6713ce1104082cbef0a9d03c600285c107860d1418981e501e2120c8058d4e81e314341a1868b196218bc8ba814124e5023e3ad85250a5e14ac3b184830ff64b1c413863f0cba1a5c8a5861880a7031418980c10a820e9c06481e500060fa40788345000a038404780530a5e14c4670408f85a20b4c6478da480a714349c483310f8a014c04740f180060be406283e90182032418981e50f8a1d6c0828235047a03c4358871d0dc2126c0b68495272a16c42ba8ca682db1f14195811f025738a42d8411f8c5e15b482540f1818a0fa418980c10a820e9c064850d03ca1f140018505060a03c44998bb305a627ec4fc89ff140227a461c898f10ea2fcc237831d023e3a840e4411f94e2357a078c0c90a1a1a2c182800305f2041411e8235018a0fa4060831303ca1f1419585050eb610dc21e85c1023e120c24a80f109361ccc9ca86e10aea16043e486b3045645a40bc81f8823f2d044e68155033200ec1d0410580060be406280c101921f143ad90870e660c141f4850d0a0a1d6c374849b01e2120c0828bb31a8a27ea082c50d086e10f409585c081e31d943b180f08183032428680c506261f1400182f90a0a1d6c08287650ec61cd406083e927120d14272823b060a1ba424d80f18b6225945ff89e917de262c4f6820114ea2eca060c00305f21cd43ad83770182030e11d8cd903fe1ba2060c00305f204141bb87350192))) (q (q (ReplayFast.packedGroup 6 0x4bac20f40a58a1a170421e87cb0f92000c2828e9f0bfa0c1434594350b9a23f4684893317b227e44ff80d103de0b042008513122e26cc20e83b9079e0cd42ca81090179028e3b68d2d014501be2fe8bc91a3e0aea000d357014a00046a881ec80030004115941f014a01bc1e488b683db0e64000822b283e0ce40528647091a1264172851b00de07b41a585ad051210dc1c8806f020e3c4411b87f908a2145c6c7863485cb0ce47938e751a3e1cbc1c44289a83e09b41d58abd15622ad495682838cc61c4c695423787562ab45588abd087a312a115c0a50c8e060e07c812c829f0ea4568412d8966309a052c00106720e6469d8e5706ea0dcc07d8073046e507a000c14f06720e6405281070002324472b82e5025a496c1c9412d8002395c64882e51cdd000619c839906260e9c2a092e7000234ec03980fb06e900061cc8313074e150424692e716a60ce424c839906260e9c2a092e716a6053c052810719660ce40008373025a209c91087f707220e4c9de825d05120a0c2c0923e825b01bc1e4400192e212cc18983a70a824b9c5a98399091a108c0a780a5020e32cc182812d067200043e4903707260964044849708a215142ba822b0a1a15ec4bc4001884617041cc8313074e15040a782f9014a041c65983050d3e4b9c5a9812d0306143421e8d51083e18bc65c89fb13f227fc67a89b3131e1a642ba85450a16107c246810719660c14189833908f61f5404487f908e6000c33580010ead060e19c848d1f41053e0c18313074e1504974823b1b9a254c07d8fc11a7502960528541074e0c4c64880f91cae182c1728d3b16a6377a052c39926ae14349738b53029e0ce4246849901f601cc6a8841f08f6022405285191c1512661ba8e0d0ba112362cc817d1c0e11ee12c84f2814b175419c8b63189610dc21e85c10ff6108c2468b6714160dcc0528c9b19661a2a236c9c3169a2caa230c1bd2005114e32e9076886b197c463440d8bfa166459784b701aa1cec73b8b3b0e4a000c709848314821acc87889eb28a201cc2fa85810fd6195c14894c10f721df441e8e9d0a19101628288bb0e862edc26386f887f31f141e8861a835b10f441c81ad13f20a9ca96416782ce0fca1f7c32d0b810f662558d9c879f1704001875505561d4c28282a30a220ee4200901900a10ef639a84ec87433ac42f943779822120a1b7c7570eaa1e1428a43238d723bc218ac4611ee10c3e4178d570d250b763028f8c85ab113c31842d18d622f4a166c58d144a271475e90dd1a0a3682163c39d06250ae605587dc81db1cec1a1804d01d90ace01a8af08533160c2c387f90c6109f611d83af21e908e639a83250f6d08be4008630841720040bc863483bf1c7435880950cfe49c435f41b78e3a1ac401c41ad8b0e10f441c89f9123a1e8c18b41478762051a0d3c01f0d6e136c81d8498833302b42db40c38e6a030a074c49b14e5026e07986852905017e413805386de1742010c40d1ff9000e04d83050d4e008428682e100a6000c17c875b01ba05cc241805f083e18bc2c68e1f11ea279c4818d4f189e202c30d83450b820fec0aa87ff067607e4674405f8042143400182f901ba05cc24187630eca014c3ad805e810718648a5869480e344ac258833f0b32180489591ef0a7e184ca0a8199046a03a202fc2e105f205cc2418505006a170462789ed13e227cc486898f10ea01c413687350a36017c047834501e6048499f81ad1ffa0c4c04181e5073a077c21c8ff70db21a6a038c4830b82100c2a08071068a0e6c5c18b8682e71fdc4298f3b0cea3b0a06ec09b060a1a9c010850d05c2014c00180dd0906075c07ec3e90b0e0c1420f862f0be252dc354898d12d23ef4262852c81bb008428682e107d2161c04d83050d4e014c00185050ec6037420f862f296e1aa41428fa509bd037600180530042143404d80dd05f21ccc1a287630eca2014010850d05c20fa42c3809b00060be428280350b82313c4f689f113d2263c07e811f062607946af85b30d36196c105411f8762352c40640fd868a0be4398807f0779037617083e9060a1a9c209821c8137000c17c86b1004214343ad809b0e3a421c30a878d0dc219fc2708db10f720a0c67c40c1847e069a04dc0210a1a0d2c077402180060be43ad80c10d6203f41a2809b004208d480b409b81fa0ce41a240218006030407e83450eb60be43588021047a405a010c00300a600841f480c10eb60be406e86b110561c74370849b023e05cc317809a82e740ec38e86b117a61b8424a939506121384752411f85f21ac43ad871d0dc2126c08f809b20961fe42c385b112ca241c30c874b296d026e20f85851336026c4b2413986761fec2118b4103f204e40cc864c8233168493940fd8182000c17c871d0d62014c01081b70b8205cc1f481190b06161c400822f01f905460a886350a6e36aa119c6570cfa1a4c72085750de108be4e7867d1a61046617c871d0d6205cc08c86570cba273c40085a101fb03f43ea411982e6026c4b2822f13f627e4479891d0e960be41f48d610c320c4c2d08118845f0be4183882e82e70fa4282841f0c5e161416e809b131205cc3dd869321c60f7a04dcbef0136387a0dbc0dd05a906d682586251bfe17bc79241738a0a107c3178c1482c7113c31a40dd8182000c17c875b0d62008404a82f909ca) (ReplayFast.packedGroup 6 0xe1c1c88127078501b600080ab17be03dc1168c23086e354496385fd0ff600041a0886d07e2084c175806d04821aec828859c8483175c5e4422d81ee000405587fb0fba27545f78c231c360c0441687dd13be263c4ea8cf317de275c48e8c95045a09045138b05287e19cc3c28b07118e22ec43686b70d7202a409b87c5118a087c34a845d06b104de48e9199026e1862120c301105a33cc5f7891d0b1a3dac2308c6311762edc11b90dd0dd61bbc632888f233200f211bc47d0c3108b64168ad718d616341ed82cc84571a7c01e40f78ff6000431f809101ee17f4044d0c90112173207bc001015608243ee89d517de0d0471c819e81231fec30580910b9a4b1c07b822a833f18fc3fd8001045a4b1c21384b3012217448158153033d08b631f87fb045605c41f942098c7e1fec00086570c6a05c41158425258e12cc1c041e990ba0c4a0c1c50d1aba278443a81e5163e0f1432b865f02922c949c98183088e1e0c0dcc2fd0c9d060e51f846f174220842ad888d05e2193a0a4c86d0d7221b41a486b70892112c090930d0bf504de289896282170ed438f40bd8a1a0d1420f85c10c1e0cb42d440a395ae19b46624089a056007200dc01d0ba1000600d8d3b0c8e060c000407987220e4c22a925b03d201be143814880034d5c044801b1a76354432380bd08460fec03780010fba275c4ea89df13c204dc48e8bef131e21d40518bef1aa201e458f8af3161a1a842c68e0b025a387c28583d10c4101e670d80790efa20b439387730749022600d8d3b1aa212cc32380bd08460fec03780010ff2166c2e880d106d6114428c808903de4ebc3ee89dd13aa277c0dc8b7117de322c21b8a1303a62c7c55e8af3161a1e8421c8c7d03ca1c4c098810702160e5452682491909074e21e81cba8c250d20dcc9d513c22fbc43a846b037206ee9d194348373079455e413793aa27845f788751bda028e5588aad137a2af2022c59b0376173200dd3571cae006c09b863f16a616fc02285fd0b9e12ac19f8379046204845d585f5010e13440e58686808b04dc5a9863f0036028c037800106724f9494294a105121f744eb89d513be24745f78cf3131e386c11b877d1ed6074c0228109097a06e20e9c9d517de0904084872713aa277c5f7898f1846386c416830e826f006c03781370baa32da09bc01b014601bc000813703a61f243e587cd0ff617342e8837909c6126c10b93bb041208b41d98108845b3ee43be8bdf1c35082658f82192701080e3898b1e83a7006c09b80a300de000441288270ffa49743ad87ad0eea0ce41bc8375042e0ebc173925b0412074c24d8709204a4a9c17480a508ce27540968c651889074e02785d10a0601a48ba84bd0e123da471282e8826f006c051806f00021fe42cd8825104e08ac2e685d10eb61eac3cf849b0956138c19f8379042e00740b8816f045a080c3869025254e0ba4052846713aa510c5fa8b18803b00645bf8634803701bc00080fb0036354403980a3026e18fc9f2827105d227544ef89e117de263c43a801d0ff6042458f8abd15e62c9456881e51c7a4e4c5c781d2803b000403780a301f6006c6a8807327ca04dc13882e913be322c4ea8bef067218fc2fe859901a21f5400e8109157a0edc0f28657199909c668f8e9e826f028c07d801b1aa201cc2fe80d100de00040f690c90376126c11587c927ca3a7c95382e913ba27544ef8b7117de322c0848b1f157a2b44592938103ca04c409b810704e235945d5422b8792209a00dc06f0002028c00d863f16a617242e293e5009e0a2411587dd13aa277c5f78cf3131e01e411b8727236a3daa115c06f0146006c31f8b5327ca0a2432385bf0b8a00043fd8347011209043f0871104564a9a120c9d713aa277c48e8bef131e090411b4289963e2af4568812d1be509062c68c230cda10dc30d815516cd08de09683e0803703ec0f6806f00020f2441387f90fba27544ef8bef131e006c03c8abd025a357a03cd43528c6308a00dccf317de1f2c3e480fb0e4e1cdc03c804f046e0f64044801b04ce37fc3198709097a1df47b4882f161908de2918bed0a3d08ae78583d90afe147a0f6c3c9168106ee3fc859b08a2065c2e540458ff61fa40dd8155086e308c586812d069900763e485c5067216fc324863f068e01140448373092637c42fb82db070600745b3412d8cb2197458641098cba50d2052cb1f2a1e2c92037c0a516a610a472b831303ca18fc9ab850d0cba01bc20f858d177e1a54041898d1312144c2888cf517de3dac7a689c516e901be0008339014a18fc5a9842910960be43078e5727ca15041899357058204242e0812d00de3a7a096c50d087a19740f280030a0a0c143458f4d190e24cc5ec89ff0802263c6dc41098672029431f8b530852212c72b831303ca4d5c286865d0bfa16fc3fd9273068e01bc35d868b099a32c42ba83ac817b34ec2118b910eee12e43738d6f0ba1029605280f91cae04b469d40a5862600049ab850d014a0fec2118d3b0b82354421e8def29da107a052c0a326ae143418981e5067202943ba83c90ee603ec1bc8375075e090464d801f017a107c31781ed0b821fec7da87fd0f5a04220f6cebb1fb104263c4903f141605c421b85210c722dac36f40bd8b323f8a052c0a30c1e4d5c286831303ca00045a088270b821fe42b6843d014a)) (q (ReplayFast.packedGroup 6 0x82e2118dcc841311bc596846a83ef21ac11b904483e700040f0c4370145067e24986ba81470cec051418394164c3c64d87bd06e505ce2c38ff481531fe405441458ff20d42054c5a71e19028e21781b280fb08f43ce40538b4e082a01fc7f700f9000601f805302e6014c01f8343060a1434000834500061a2c35380a30b820cb421e8c051d9a2f644fd800511e6142c7b28a77191a185c0ab40a380a600fc1a183050a1a00043b68f4b074633a43e883130146079420f862f1d7631aa02fc43d07fa0cb41ac92e512120c645f786f70f71014e01f884500a501561a09377072d014e01f80010eda014c25b9373074633a43e487cf00be29dca0e80050daa2f8a029c053007e1db402a800101561fec32884b726e61ccc1d18ce90f9e1f4435986b50fba275c64a886116a629dc40e82d9078632641fb921128ce0e4a051c7fb01aa354473b89d909dd02261978b9880a700040558ae301122b4c0298bdf1b75014e044803f0eda1fe431f859b104e12dc0298ce88113000457180550156022432e9437175d022601f80010eda015456e8ae3015618fc2cd922107f64dcc1d180890fa243540cf8437126501561a1803f800200fc17087f703ea0154054850505f2170419680a3060a1a7c42988d703ae28c40018657083e19d42c68deb126a23cc47883c912e6262c48c89b516d206147b4866b026e0a8c3c186ed118e43cc6f39527116104de0ae942c8153000401f81f5026e015405582e10b5a075c0544137814600040558055007e07d481287dd13ae32541f5813703ea0ff48c1832d05c216b464a8935040e35ec1ad85950b26087c4628865114202c43ee88fb07fa278443a8d92826f40941708aed0e261f6c4eb8137126a16340eb8ae6826f1c4c3ed89d71926379c4f0887513be263c4ea8cf313ba2dc448e87f705c21f14197833110a6075c46b8a3115ce195c1fd84bf0386011442c841d208600f2058c1e3016102f60608295047e03cc42784db25ea17ea054c7dd13ae32541f589df131e27546798b0515d61964022858d065a35ec1fe943d1e660d6c0fb90fd11ce226c6af80e6814700fc048c7f710a601f646b8779188625e42b1809c80db121c34d40558c7600fa022c1e31a2500fe0008055008a2b8c286848f142a2bcc58f803f13ae32546bd806d06ca166a036c001142a123c5718af307fa00fc4eb8c9506b603442868d7b00da17f42e683650c7d01b60008a15091e2b8c57983fd007e275c64a835b01a214341038d7b13c221d44ef898f283a09b458683651fca0ff431f85cd0c162af40f2906d0d2a364c21c866110e5011602a8001008a166c2cc80bd22ea01b2022c055000201f41a282f90b8210f402280910cba20cc4fd8a01121a21d44f2915f028a1502048c091008b000403e834500aa17041fe843d083e414c18980bd0c16011203ec00100aa01f4051865d015202ac2d6813713f627e44868c7f122e0fac3ed8df503060cb421e83fd1af6390c1ad83d703e6057c88a889b20fa239a0c1caeb155a46243898ac110ba2bb209bc05500fa028c32e882f0efa04245e488b909aa432c99381231c0635cc3438121009e4c8a054c0ab17be3312051c07d012317f402a80458c7e011203ec001015601543ee89d713aa32545f78cf300fa028c6118e1b07d6510c180882d123a3f643398ae7097e16348cc823704560b3203ec00101561f744ef898f13aa2fbc4eb891700aa18fc3fc8001008a182c03e8fd914bd01f632b868f28c218d421e914080ab00042d680550b3616648ba807d15c614345868d2713ae27544ef8cf3131e024203ec00100aa45d403682f9068a14142cd817d03de1f4c2c187cf0b5a000c307807d060a1a2c6348bbd13f627e41988999136639a43aa87530a820a7c2898259042a239c10b893922e501f602a859b02fa0d1c00f87cf0ff6099c39b87270a461c2470592c70ff901b62cd817d03de160c05580690fba275c4ea891d17de33cc63189c5105e3af47b58fe1118e22ec11b825712c62edc05a84c90dde24d202ac7fb0002201402a8ae30a1a123c01f806d00fa022471e89d71926143458f86570cb622e459287131bce060a036c00100aa123c01f89df131e275467989d715c616b4586806d025a0242052c9df131e07949c981e100c61a62048c50d097e163448e8b1f147e1a848cc893506620244592866b0986258c473895712721a4c46c85790ebe0292048ca3f0dd62a7a036c63f0412024488e40558152354496385fd00da0be400083450ff6000c30780890cba01544fd89f9133226cc1a0886d264e0c143458e690eaa150414f876f07ee1e2481584d10b9a173c5d583471f5901566348055060902262fe87fb000218fc0488088815301b4317841f05f200041a2860f015227ec4fc891d026e16348cd88f30662084c21f84410c32144c2888050842700041a280a913f6107c09b858d11e60cc48cd8a0110ea27e44d98999000614141e285ad04261a2c3aa87530a26218c47388ed12722e5c43f86d106a60d3c2344213815227ec0008345083e04dc2c6919b13f2247467a862f0dd616342828a9f1ed504de4ff898f0c5e18fc04881ce815318bc20f8001068a14143fd89c5106620bc77d84370efa1a2c3c288c711760d0443686b70d7222ac0cf80a90b1a04dc4b980f79ed6399c25e8107021e) (q (ReplayFast.packedGroup 6 0x20bc3c28c691df627146798bff160e1b6c2c2819e82cf2be47808afa82171fe408581671bea1f743ec8ab5073202ac38880c7067207b63ea842b0b4d059e015816702161fe400089d517de3f64419882f138a3bec57584370efa1e1406781ed0b4201ea0f6cadb015627545f78fd915d60d044ef898f221a33cc4eb8c95145e2c1411593f907aa049c25e84d9070e001c5e68ac90442283a085c7f902161f743ec839901561c4419c842b0b4e1f5406381ed283d042e015816713aa277c5f78c8b1fb2042c2d087f900560004419882f086e1df4108824d089e09a408a87a5143239fa108c5a10ff20ce40a187d5022a113a085c02b13ae2ffc14a89df131e44344ea8bef1fb233cc64980010d4220cc41789c51df610dc3be878514ca221c45682110156042c115832b06824a94573410b8d42049c12c8ad704821c640858ac484b30f5495280b5021d08ae4ea8cf304460784558422387aa454408384bd07220e1c1e142118d420a5498780cf15822b9c9d687191fea0a24410820784461b320f0d0db13bd067e49a8ff5030702d426c81e50885059e015800115f2059c0c189fb18fe37d4363828a8307168400087f91fb220cc572816b886e01ea0b3c00115f2059c363804b8fba012c561416780022bd457c89d713aa277c6498bef19e6263c7ec882f138a328c65c8ae50f0a2994443843712aa22b4067816b06821fe438c837d1586149413092c702cd05ae56a87850efa288c3758de7195a440425e8387158650944bd938100b62042067c3410846060a025c39903da02aa015c65d0056409406786690cce195c000816b0156067c3ee89d713ba27544ef89b316e22fbc64581e128622c6456d88311a4a10dca21808110d622ec1a088dd12a221f400892a70e2e4a2c0258ab529be4cea008c5a109f2280c25e8251002217ea0f0c001005605ac05586570cce19a4067819f204a07843ee89d517de3b344ee8b7113ae26cc6498831087e020443588dd11de254410382e717d5081e21f88bb086e1f744eb89b3192a2ffc51993d315ba0d040178105040e35620f0c0ab204a19a4333888f105a1dfc3c38a650455067e05585a115f22bec7af825915aa2fac38983c50fb6275c4ee82c9192626cc5b8843f1bce0204108845682d700ac06785a10ff200040b5819f05d60bc44ea8bef1d9a20c40f08aea85e337d43ec8ab50ede4a9a175c6670cd200ac0008657019e16840b587f9033e40941648437087a10fc051842f010221ac5768aad11ba23bc4a88dd10756275c4ee8beb192626cc5b882e784a2115c80491ae859320c417589fb18fe37d49a3419f8cd2199c32b888f286220b419c819f0fa909261c5811b0492522c2fd419fa04a1dfc3c38a6504560eac1d48ab71146046c2d2819f0bf508ae47b87dd13ae277c4f08c93131e21d416492a70e321dbc27e820882d72be457d82eb086e10f40518ae48057033c2d087f90cae000411582e701561f744ea8bef00563b340a48aea80572be43ee89e110ea277c6458adb145e19a43338657105a05ac55a802b10ba5112115c0cf0b421fe432b800104560b9c05587dd13aa277c5f78c8b1d9a09360a490cb18de041c9be42419b5e0902115c0cf0b421fe432b8001105a0b9c055822b0fba278443a89df131e322c4eb8c93105a1df433486670cae1e1c53290cb0d42284c63782c902461c4421685651a6108ae11589e1029221d4572940d10ba0932173c5a10ff2050a115cdf521962aba067c6690cce198c5829427019e4e2c3bf87131ba213e44eb89dd13aa324c4d98b7117de280c5d98d251d9a05c6528808108ae23ac49b88dd235e402412840cf8cc6289c0008af5160a19a4333817101561a3c3ee89d713aa2ffc64a89b317de00bc0678ecd1062518421b843f117622341a081051042081e10387610f8a02242508270819f02ac3ee89e110ea277c4c78c8b13aa2fbc4eb8c9517fe324c3478663144e19a4333877d0f0e20b453282c90e32116c067810b156105c6000866315ea2c140b8946105ce3b344fd8c7f0fba08ac1cc81ec85cf198c3be82f107564abc1738ab085e319a453288f70cce1e1c21e8663144e1f744eb89d513be27846498bef131e21d41648719019e08240f28ab1077607b613080ca82e300043318b050ff20cec17d87dd05e227545f78831086e27340b881b303da031c315886c85f74abc394899c85e3199c334878714ca20b43318a2700022bd43ee89d713aa277c4f08c9317de263c43a82c90e221c644ce80ce859325546d782c90af201b2164c76105921b32175cbb313f631fc6e84143a75e0ce40a187d4852716843fc93af0526108c1e481711b910b9e063809485cb1fe47f7936d02fd0b661f4841f0b0a3b243d48996859b13547019054805f5264a07402b85f600bc55a40298056009c01491ed14350aee8bc896d0bb10a5662d8a2685172abc42e8ac2835313c40d48645188d0a263318761050f0ad441041ad8d4e000c28281ac84e3324c5ff893518da1b420dcc461088e0c040dc40118236004204cc3a90131096657c8afb15aa3d7c389839f1d964f7a12bcb050e262c1a120cde7104108fe2c3940e846f1f741458506845b2b9456a8f5f087a062c9ef422b8fc62c12004c009098d085639084d51bfe412a109c73b25d208ec6e682750342206c3e48c4714f1) (ReplayFast.packedGroup 6 0x357c30c819f0d2500c61a580af163e04b432d80a7164a1c4c018814f07561dbc55e403181a228fc085803101462b440ea81e5157a0eec16e40a7815e2c7c05f8219029e029c085c1e3031e066c238846b12aa0bcc44640a7947e028c0f28abd01ca41541fa889a81471a8434d80630ec2360c366404b93be263c4eb800100562c0458f8a3f0146443402580ab15c6029c592871301bd03de4ef8c8b13ae32545ff845a81bf324c1208de717fe1a8469780de814f00ac05180a70b42277c4c790cb2239029e015804b15c6000458089df131e028c88689d714ae324c58f86a1233224d419880bf043207b4568404b814600ac58f86a10096275467989dd16e2275c0008b01163e0e640a783ab157a02fc1718b250e2603d452b8b0d1a2a454424d84bd0e820134629404b8056028c58f804b164a03dc05340f58b4203d207bc5a10e2627745b881e1157a03d61248311089d029e4eb800116022c7c592871313be263c88689d50d4228fc52b8b0d126a451c05a80a715e60a2c7b181dd05562132053cb2500022c0468084c3228e02d44ea8cf312fa275c6498b1f0e2636bc1a589df131e44344f0887513ba2dc46268a3f100a0f140538abd01ea2b44804822b0061029e08680a68097028c000802b009602fc10c404b8ff2012c2d093af03c2415455e404b93ae324c5808b1f13be263c88686a1147e295c5868935228e02d40258af3066602fc56882071099028e0158b1f02162c9438989d7192a2ffc649800116021a8451f80a301562b8c697802f1bce090406fca35126a0cc43f785b506ae4e02051c02b021603dc2d08b1f164a1c4c32b89dd16e2028c1d58130814700ac08580f70b422c7c59287130cae27745b881310056042c07b80010512028c57987c50baa275c6498b01163e2c943898daf13c221d44ef898f191627745b88c7f0d4228fc0f282ab03de2b449b8824b0802437c06f869b08e211ac445827304ee23841e988991491092e4ee8b71104225041258a3483df00040158b1f02162c9438981e50556049c07b828901462bcc17285a113ae324c5808daf0cae1fe44f0887513be263c4ee8b71147e09b419c87d503de100434d88591b2611ac2a68b5f11ed07be1368821111228d447f81ef1b261aec1fd8497038a206414c40a38b422c7c59287130cae27745b88001014604c61248abc81eb0cec21183bb27864bb41b980f50c864b52051c5a113ae324c5808b1f164a1c4c6d7865713c221d44ef8c8b147e0794051824d0896112406f80150262041c7a742ab93c221d44eb8c9305550a2617285a113ae324c5808b1f164a1c4c6d7865713c221d44ee8b7117fe1a8451f893504922af40f28ea1049a2bcc19a833305760ebc1448ad085770ccc19a87f913662ffc35081591a2a18c43f7850b0ec20a9c3ab424d869620141e280a3086e0932155c7611b062e6a07bc9d7192600045808b1f164a1c4c5ff86a1147e295c58689350cca0a2c05380ab0d1e34bc6f387b0814f2bcc0008b0113aa33cc592897d13ae2ffc402834b05ca029c0a783ab01ee2af2145c6a10e262754679897d13ae24d44ee8b7113662ffc6498335066606e490482ff0c5a1364144d009077d06e62618a4d10c60aac3c1894d1b11029e4eb8c93163e2c943898daf13c221d44ea8cf313ba2dc45ff8a3f03721c048eb892110422164446404b96022c7c4eb8bff1fea28fc067804b0896112455e8e410e4e031c05342078d421d84103410b8cae1fe40158001017e053c08585a102860524a0e410b817e2b4410c89d7192a2ffc6498b01163e1a8452b8b0d126a042c347802f23320cc40f6cde7044a1fbc9c0410b8656275c6498b01163e02fc10c8daf15a21fe4393810b157a031c1d881ec8217275c5ff89dd16022c7c51f804b15e60cd4199900f077d012e1a589e110ea275c5ff8805078a033c21b91d7009503de1dd815925d9012e0f28ccb143900ae07b810b005600040258af90fba09a62c3819d04b327ec4fc89ff13d224744c7893f0b61012e07b80010056042c0258df50b0e1a843ee839f033a27ec4fc89ff0c6e27a4479891d131e16cc0b98619046f1a4c057819f8a2215e407288a512bd06762c3882f106619cc7ec878508be176434a8c71131a262c4f48167923a16cc3a2917880971b1c025816681ef042c01589d517de20bc4eb891d17fe00043398fd901ee2be42c38785057616ca07bc10b005627545f789c5105e275c48e8b470f0a255407b87a313be263c1be40f793aa2fbc33989c5105e1e1444388ad18d21a847ec8833086e1df467989d700022bec57280cf068203dc71d81e5059a2aba07bcad515ea163492480f68217042c812802b0002059c0cf8df50fba1f6411b8399073e1c44953819d0e2628bc1788ab518d22c1417189fb13fe16141f185250ee6190c4f48cf511e6263c5a09151016a443457584c306661f9447384fb0b6906763fc8001156e1dbc171804d160e1dcc32185810e722d0441385a727a650d45dd89fb097a33d428186db086200740838157033a3d5a0cfc10b005627545f7819f18d22c620cfc0010056042c0b389d517de50d4812819e849b1c04490846a8457248438741839df6060c49a419f93be263c886834113aa2fbc4eb8c9318d220cc4178efb146610dc532819f01462b7412081e1254e4a2c55b419f97de))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc37e80b90176195c227943513f631fc3ee8399283e09741c940bb8b421fe478686fd29961db42fd85f50e66084c27180970dd20da411e817f104d02e621180131681020e2d081451d0203cc33e812318810126018800d0002020c05c80ab0fba27545f780a906821f744eb8bff052a27546798bef00922714634882f1df62c1c36d8add0f0a4a9468080b509b2231c19780e1166101263ee89d717fe0a544f0887513aa2fbc4ee8c4d1366325432b868f2716012c3bf8bb31a4a10dc0de81050cc62b14333802f0e2e231c45d88b110fa012205cc00d0062020c053876d000202a44fd8c7f1bea1f643ee871107320ea46a585a7017216148818ab100fe336205cc39913d20b943fc876d11e6056441380b9283e27d492640b98ff21db497483bd016f065c0ab40a983a606ea053c33900621fe4006876d0002082c5a086450c86051c0398191283e08f43ee92350f7a275c4ea80d1086e2ffc5f78e01208d020e3fc800122ca1ac4015821701561f744eb89d5192a2fbc02a8083105e3f6413f877d1b31020e3478d7b28c10156358871d10da169c13382051bfe1c240db8f1700a9012e3b681d90e6a023c2d34049881e088418f828113b60122018c00116021fe400680311ebe2bec02580ab045a1f744ea8bef282e31a463584370cae2bd42d0927329961acc37e903702da014a025c04b105e27ec63f8df501322abc1778ac280971fe432b866315ea1684786807f0c462abc25e8df513ba084c5b88ac30e2e2a5a018c00116021fe48b2871d0d62085c01580ab15aa1f744eb89d5192a33cc6bd8ae5068221b40a285830b4e2bd46ff86631db500ae11a80a8801b00ac00083e9001a143417c860f01ba00c4025407b87d2161c0f2838d1abe04ac04180d11316126c285891d034e1c9c26a91791bfe055481d90888097161c32e8505060a1a2c7a68bbd007627ec4fc89ff0c6e02e44f489b3131e3fd42d885bd27963dbc34984a100c607f41528050806300041f482f90b0e143432e85050dd600c41a28ec906260f9c20f87a922a2098c02589fb13f2466c48e8a9e8097197477d882f138a1e1416c403180020fa42c3850d0cba0be41a5803113f627e44ff863713d223cc48e898f1fea16cc30c8d5f046d0036015850d001a0c1417c800101ba0fa402585830f8a16242c2858b028201ec1a280a70626429432b8c6913f62664734876f0a81029e28280e1016e033c3338669014d02de21f8c87176629fc4fd40a781c20e744438051115a00b40888c8880f700ac000800d060a143402583e90f8a05042c1807b0622113c852407b8056143400080dd0c1e0034345830507d2012c3e2814100f627e44d987530a1627fc4c789fb1c920b943fc83131abe162c2c285890d160c1417c860f0cae199c3348299103a20640e28541209a1012025c02b0a1a0034345830505f2183c00080dd07d2012c2ea85a1016e0d140538313214a195c33c8c69177a27ec1958999030239a42a040a78a0a038405d80a7019f31a44fd89f913d222d44868a9d08b502ee49a8e1f116626544b289091cd2116a053c6690cce195c1ce81e50ff20cbc05d843f17662f6449989fb0a1610444f480a70c6102ee19783311176014445584a1022209c4a0340b7800200ac28683e901ba183c17c800d060a1a2c02585a10ff20b9403d89fb13f227a447989b30ea6142c05b831307620c440ac82d4816f00ac286800101ba183c006868b07d20be4182804b00f627e44d987530a1627ec47993cb03fa0a7c4f48ff50b421fe428281e51d42029c31886570cf232bc2a480b70b820a9c03140b788461e22053c6450c8616c42d980730582093a03dc50d1d9a20c40f985c08097141420f862f02820f8c6358cf7016a27ec4fc89e919ea26cc7fa915127961d4c26181fd094d00363fc802b00020fa400685830b0a107c02580a30b82052433c85f900f5028e1a2850d087a00146c081e8809700ac00083e9001a161420f85a10ff2050c10886790cfa0214720872726b5003602587f90056183c00080dd0a1a00342d080a3068a029c4fc8fd9106605ac2e040a785f20fa45ff8c95126a466480d82712196503c19885c109361fbc189840b073a1e9a051c02b00020374307804b001a16843fc850d05f20fa4282803105264ebc4fd89f913fa27fc50085c113d223cc4d9898f10ea3fd4195910d0faa050c10890cb0d6e113c181831302420bb41c98c0d073215046f7900f0796076c3c28754801b1bac28682f900020fa420f80a3068a00344b989f91d7a20bc7ec8833138a1df43c285c1086e0d041118127132d003620f8ebf0a0a324c5ff8c95136624d48cc82711fea0cc425080bb0fde0224006886711ce258c366894d135e237438d836f07360c7c1528aa104aa0384907816504f6251463188de8147107c3fc850d00020fa401889fb19ea23cc1ea91510656041c25e8cb30e4e37fc2d387d5018e128c0a5404b805618bc2d086570ff20be4307800107d2143402583450292170421e943d12120d9a025c02b016d00c67ec88330b8210dc067402b80562c7c01887d71ba2028a018c00100562c0458f86a1147e275c4ee89df13c2324c5ff8c95123a31345b8898f10ea012c2c38173126a16c42d984a1006202ac571802f01be086438980a3817e2c92018c0af1ede161c1a58031221a) (ReplayFast.packedGroup 6 0x214c7f788d70cae4d2c19c8ae71c7a00fc5568aed0762374476391cf05ed008e000800d1056075c52b88d70cae0b845118ae515ea008c3638dd115861de457d40239c7a1a844eb89d513be247449a8cf31ec6263c30c83350386348c289802280630ce400680010846113403581b280573a84127402382ea043a00cc69f0e261f744ea8bef13ba2dc44eb8c93133e34bc00c88bb141e02241138c5680331a7c38987dd13aa2fbc4eb8dfb1a5e0c6c52488c6801b006400080dd07d21434282800d004619742c3802b068a00c4182868b1e9a06b45de89f913fe01244c78f6e8063006400083e90046161c286865d001a03743b6802b068a3b2418991650e3a29cc10b849b0b6225945ff89071316186434985110aea02cc20f82d110ba15041cd805f0b821fec1a085f9036900ae1f485870a1a197419c802b060a1a2c3538f4d035a2ef401d89f90b8205544d987fb08460362015c3e90b0e1db48b2871d0d6229cc09c849b0b8216c44b28bef1b75008e00c850d000203741f4800d0046170421e802b068a0cb46c0831300620c14002876f028100c62868083083e00141378bba805714342e0843d07d200f401583050d161a9c5d989fb13f227fc50089b3131e21d43aa82ad054e00c401987c501e20ec40e74033806227a40158305087a1fe41f488f3066a0f2c0c381d10b4202ec22794cb06220aa404b40318cae02ec317402ba2ca1ac401540238032143400080dd07d2003435e8033060a1a2c02986a7083e31ac2c289fb13f233dc4f489b30ea62e544cd4019803200343b680010046012c580806f0fb21f746fa87110156053c0188abc80df161c57989d713ba27544ef8bff123a2dc44c785b30b623dbc068849b14e62c943538ff3287a285419a8333216a4ba4568871726e201bc71e861922b60394288824680df3dbc51f812d0cb6203445d886b157a218c4af81e5093a066a025c023003200343b68001009601bc3ee86bd0cba09a2037c58713ae27545ff8bef0b6203a4084404b95ca197421e8dbb1a5627ec3888c7f0fba37d427b403180fe1cc2011c00d004600c43ee80ab0416053a018c02300622c9400c80011602161c51f8341078a00343b689d713ba277c4f08bff192a3fcc5b8898f10ea16cc2d88f6f01a2126c0258ae31f860cbc02480ab0cb604b48df8abd005e01bc21b844725163f1c42c406f88d611a40ea806e809324742c386190092144c04488c080df28fc096865b00de2b4418f831d141d01be08d87350e060ed403786e88097161c4eb8bff0b6603444ef898f1ede278443a89dd16e23fcc48e8a3f06821fec1e2820b08462dbc91a8ad103f20ec438b8155157a4dc48bc861f1d4213a432d831f088e36fa018c0190002008c5808587001a1db48b2871d0d6229cc09c804a80470f1400c800d0d7a00c401140558cba308c36e867318e201244c589d70d2a117c3ee40498b0e2ffc0b340318cba161c12c865d105e27143c28673033a231c3ee804318e2275c3a280768047006400680010cba008c7af8afb1e9220bc38b89fb158631fc3f982b88047006432e83410ff600343b6800122ca1c743588a73027202ac3ee89d517de308c41784370efa3fec0ef40198ff2003400c869d0d4e012401185a101063c345928aed15ba00149e9818b185e033a011c04900321a9c34e8031001a0154592938b15da4f4c0548d2b13f6062c3888c7f15ba1f74011860c80ab1f0434e876d22ca29cc015804b893602ac60b404980321a7408c80190d4e00340198b2500321a9c006803314662c1c35686af0f8600c49c580a701562b743ee91471d7e275c4ea8c9517de353465189c50fea283c26c840f194100ce3fc805522c90066018800d009200640298af3006602ac5718a15283a033c3ee83fd0e6a113c4eb9161064a097464a8abd1af60ed47a240338092003400c808300a61fe42d094cb017600f440686571c7a2af200cc049006200340008a57161a0384592801915e600cc01e80b8806728fc0a78ad10fba4a9438b89d713ba27544ef89e1066a0ccc5ff89b316e233cc4c7887526e200cc6918a4d1a0100ce33286610372178426c8ea112fe0ffc019403d85ca1fe43b68cd91b9a4ba41de87cf103a02da00cc049006203845928b0d147e003403e80ab15c61f744eb89dd13aa277c5ff8c9516e233cc4c7802f12fa00f468084c300322b4438b93711a46231c45d8089154e22c4a938d4880331ccc3fc876d011e012c2d382db03fe1a24122857f0ad21ee400c832702fd00f63ee89d519e625f44eb8c9517fe00bc4ee8b71078a28fc32b866500962b4438b9371088e4a941978331007a283c904840f143a136203ec76d04162d040a78ad10c8a190c38b8d1900fa01ca070cb0d0ff200348b286b100aa00ac05cca1501564a92024c031001a012404180b901561f744eb89dd13aa2dc45f78053286a195c0678005158250645768771143e19a44188717086e28b469280119366231c45d893711b62924a298010819f16843fc800d0eda1cd406787d101e61b84257848909fe191431840cf8b421fe4006876d03921cd4041805329961f5435986fd0c4630640b788570ade1ee41938dcf00e6190c41340538ff21684a65834110da1acc37e8179019e014c22784492685033e0d4881d002502e600680830b421fe43b683391e1a)) (q (ReplayFast.packedGroup 6 0xcdc3ed89d513ae324c4ef898f16164e3c0008bef105e1df45678337003216b405e875b0d02003c3e082b5127102f639387b50aea04f205dc7291d3e22e426a8bc90266097c22740b98b3e4c3205bd3271d3d01a60008727046622e202dc05b017e1f7403480a713ae02ce61c889e80d3016c00c87dd000227540598b0b00d2432c45c8e150cae38ea059c00119e62fbc2c6866d144a49443be843728720d041308387072e12f4731405b8002016c054cb1d01524b247bf40ad80ee2082054c00100822c7202dc0a700b608640008b2b05362b4202dc05b1bb202a203bc67300ed02a6000802f00b7010400080a714760cdc9cf87db038e275c4ea89df078a324c64a891d17de263c339805b0ec202a40f1865d07be1a5a02dc05b0a6214ac36791ed0f821a94351918d0c3e23040568862815300043398a3b104201de5328c73168d017e0008034805f548c340401980020064241834507d2000c307802f05c20274630402f80020064241834507d2353c4f689e924f60c4c4f38bef1332000c17c850d005e0c147348c6b0a821dbc20f402f8002006424183450bda000424183e91a9e27b44f4927b06261c9c21d802980021434241862f056e107a00cc0ab003201dc56a401980020064012cbb11639006600080a70fba275c61c801905c2161c6249523126a00d405440198fba275c61c80a7004a353c00087dd13aa2fbc4eb8c9517fe28ec5958b231a4a3bec0178018804b1f744eb8c39014e353c00086eb0fba277c64589d7192a2ffc0538a3b0052009402f826d10ba116c55d4029800228ec39387dd13be263c4eb8bff13aa1f0c3e28ff5016610ec0148abb0e3203da059c001165633cc5f7938f161601944e28d4d030502a6000832d15e2010c02083551efd017e0008b2b0fba27546798bef13ae4e3ca0d8b0b00ca0b0c4e29199126a353475e84810fea265a012c0010fba275c64a8bcb13ba31345ff8337159e4e7c69782bf06b242047288b55179a038c3518ff506c6009416586fe80531f143ee89d7192a2ffc649802900bd029e0008bb115c10276000832d09690246000820c811f0a34041408d80021c12045c69f133e2cd2041c7d9006e275a03ec0412a3501de0008aff08260ac2037c7151d3e0c12035c6670f0a41da02fd40f01bd014e95390251361012e2c9859512c6232420e80170c3901263318d010fba12f44ea8e110e0d00c62d090a480470c44396838a801f089484595271e5100362c38f7a8003008c0068ec31e76069400782e10002075c326835d1df1008e018800107d20034170804b13163dbc4b980dd05f20124182869f0b0e141400781f503ae107c317835d1c5a19ac13181c30b82136419683fd00460c04493404b806200340248305001e07d4170800103ae0d741f7865280930034170803100020fa42c3800f03ea1fdc42982c50f1a2ea408e86571d920c4c024898b0d2615d43bc809c80930b8432b858717fe24742d9917901a2055494d87cf0fa21ae435b8558807f02f43e980c080630034170800f0156017c3ee89d717fe00c4618858713be263c4ea81f5007e2c647b788d7204a195ca1e80491fe500fe018800f0156017c3ee89d519e6275c006800f03ea2ffc170823f1862161c0eb88d70d420d7432b8935065a0cc477b8aed06da2052018c001001a20ac01881d714ad00c602f800116b2003c05587dd13aa00340fa81d706ba50f45724023865a161c28285f11c3e24644da8965026e08fc151400f801e075c00640178cb610d2007c023002e003410983390fee214c46b934b0eda4db4007804a802f005c011c02305f2017c182806b0a821c5434f80310b8218bc19c800d05c200041f485870fee000c5be8853269600fc7f7936d06520c4c1d8881f00a501ae1d78339001a1fdc170800110a6235c3a08fef1d8e19341e485810f6a1e4c4bc873e80bf0244006403f8b0e04ac2508587071a3aa46af80d700ce43144c64023801a075c011403d875e08ec0a6838b21e9008e01e803f0045012e85a832904d621545308db480470ce400680230fee1f743ec83990e22352c109941f234e064c3bb8112807f000400682e11056295c01f802313ae2ffc2d980d125d2277c4c7834b0fee3dbc025885311ae4d2c3b6936d0cae0ca41f0805390aa29845a880148097277c4c789d519e619640e18045025243f48f4403f807a008c0008afb007e02641098ac2807f0034011800105c22bd432c803f15ca00f457d93b3144620ac52b89d713ba27544ef893516e233cc4c78335066612fc1098ac30e2e4dc46678a4c807f0ce400687f70002108c226806b102631dc09f81910f7a04bc902830b1db216bc1cb403d8046005e3b6801680770ce41d7808a80670b844ea8cf3097e12f46ca4023801a1fdc170882b00020ce446b885303ae4d2c32b8fef14ae008c57c8b051c7a2ad41d8881f1d8e19348e7853d06fe005e00687f710a64d2c162801712f1008e0188023001a1fdc4298fef000220ac0eb8a5711ae195c19c834b05c200cc01d8df50fba1f646e883990e223b1c1e4864d0a7a150c3da87790f26091416f8ab680771a844eb89d513c22ffc48e89351ec621d40b98c310b6216cc30d861907f20cd418b84a1031205741e6851112c621943b0808d118e228417a80e5075611a2019c001001a20ac0eb8a570fee) (q (ReplayFast.packedGroup 6 0x27545f780b1012235b456e409198d635b456b406f80ae01bc003408986821664400886d1a861acc37e809b03d501be2cc84b70e6617f406a8e1300de296c0a986b30135015e048805701122b8a02bc7dd13ae30e402b8d4f0115015e04887dd13aa2fbc4eb800700ae02c604f80e718d1015e61c9105169a072c3ad83410e1612dc05e937313d61f241c0882f10661df421b823902523ab402b8c8c812302f40488006812b51d405940918e6a12dc2fe866f167629044f590f100e61fac14894c081132b5c4b38f8a80df1664300821b14b6495a007cceb1699001e00380bb001e0b841a282f90a0a00642d680030c1e02746248f7713e616542c988750bda293c5c38225044e087c46288e711f6226c0588d92801f001c05d85ed0172006400382f90a1a003c08a80bb0bda0d1428285ad1df601bc317841f1fb227144178003169a27b44f789f31332243467a89b710ea183c3c28a65118e22ec49c89ad11d622ac0488541044a1b441ac887f0f8a0cbc19880890eae2e5c23a89db22b10246375826d0e3501be28683450122170459b809500dd045605d85ed068a14142d683050e2a04544fd89f91402243461c887508323c1c7b88809027a21a436288f911420d641b08d93066215da08acefb060a37ec34f80bb0bda0d142d6809100062d344f689990d163d345d98b8d171610fc5c988c70da223ac113821f055d003e05e8007017617b4286834505f21414007862f083e045409180b9817227e2091c305083e18bc28680bb1ba632e47ec877d086e17041a0800311022d342a080a113da0e1c1cb8cf5097a041c2f141158d3e04544fd89f91402392461c887528d204f430388c7087e1e2c91e8e4a822b1a7c6fd8efb138a04fc45d8881169a27dc4f6821f1c9218b42618a4d011216447bb400f800e02ec2f680b913f2003a05ccc390245003e003800f0a1a0d1417c80bb003202442e080031102150459b80958e5220cc41784370efa02541c38323085a1f2408a80b8812302ec882843d1fb224b483685a2801f001c05d85ed0a1a0d1417c8305001e0f14001868b01222d344fb8b43171a2e2c4f689e7043e39245f78e5f0aa631a20a0c341251504fe3b387690eb63bec6fd8a4b105e0b5c24388c70efa208409e831513e615d443a8828827b10647838f711161003e1a280bb0b821d74007406f8a824c9c03740018002182209cc00106ed01c60008070826f000434641338002184a098c001097504960008124825f00041f2412b80020f0202bc00100ad04a60008b8482470004308411d8002203a08cc0011c8d044e000926e8223000470a410f8002180a082c001283503de000952281e700042ff40f180024b6a073c001271d0386000915681bf00043ef40dd800250e206cc00114f5033e000833680cb000403240c180023e6a05fc001147502f600084948177000424140b380022b82054c0011575029e0008afe813f0004591408b80022caa034c0011615016e000865480b30004219404b80022c72016c001159d00960008af0801f1a7c1969105081227444d189f913ee267c6e28e5f088a087c7594007800202a4000800f000e2ec45914007800e1a7c38981f505c2003c3ed89d713ba27846498c9516e221d4672809f005e379c3e2802d0822078c42c835908e2089410f8025064100b600082e10e261f6c34f802f13ae324c6f389e110ea27745b889b3123a3254159871307fa35ec42c821f009623142de875f1109001e007800715ba2f5c00080b31645001e000800f00321c4c3ed89d7192630e4672808b00021c4c3ed89d517de27745b889d71872324c34f800715c2016c77d8068800f000438987db13aa2fbc05d802d000e029a016c7130fb627545f789dd16e2397c34f899f1df6223447b88bb13c221d44eb8c951926016420881e31b2608948918359011211d454b40078e261f6c4ea8bef13ba2dc472f869f133e3bec463889d13c221d44eb8c95192616b4003840f044e4a8c3d382a1066215dc6d240078e261f6c4ea8bef13ba2dc472f869f133e3bec463889d13ae32542d688b1272602f400380e7005902f60008abb0e261f6c4ea8bef13ba2dc472f869f133e231c44e88bb13be275c2d680bd0f8a523c15f90750c5902f64588c93126a0cc404486cb093e39ec29584bd090902ee3898eab0fb5029e6358b0a811711b4571407d8e261f6c4ea8bef13ba2dc472f89d71ee61a7c6498c3900b6278443a807d035e11048028571041101f638980699dde022a02dc76910120b3c36640358fb627545f785291dde2082012c8c511f5003e000800f004900be0008034801f2ec4000800f03ea0b8400c878d2a4600bc6c28b0b0b1a1f7401ac9d5287a0aca017c001001e07d4567802f0566101c8c1402f800200d40008a3b2a461a043af8761110a24f419b81f5273e2b3c8c489d719261b3c17080190b5a2bc4196907d0949003e00780bf0002003c58f8b2b014e00bc568400f814e01f4007826d00b6029c00c805d000202ec585938f1a4e27544ef834117de263c65c84371e4e0ed41f2405d800228ec5789439065a0ff40c58ecd1fb231d40d58fbf17b611ac17a855b11ee0c8402c805d245e446c232400f8002003c054402f80824fc2007c0a700fa000402d800f005e000419b87db13be263c00c875b00d1003e00080a7092a) (ReplayFast.packedGroup 6 0x68481b807312f20c9c3c9857f0a71012600880490fb9016e6b48130806b016c01a800f05c21f6c4eb89df1872322c0988a131dda1f6c4eb8c3915ce201c5b286a7031900d602d8011001e1f6c4eb8c39006a04c201ec0010a3600f201ac7db13be322c4eb8c3905c21ccc0238a13006a026462787db13ae30e440389dd16e22b049298e3d16ca1d949b888b1002d026601e8000812b00041d883391922395c07c82350226469c0be85d109624f5a046d3690001020e081800080b700443ed804993ae30e40008733067201fc1d88bd11daa38dc080403581062aba010c04915610046020824300421c4c0088aec80432bac008c4031efd003e0078025011603845f887dc801f016c04a800f24c21f72007c001001e004404d808c80230004010800f0a36433c0108a1f00222b044ee8d670e2e2dc43b2876326e200d2046c021143e2b940088ac10b0e275c4ea8c7f0e2e30f47758bff17de105420b86710ce6349401a8887051e14c4461819902c10086010805b82f62bca010c095011a0254010800f0b4202643888717013a0074000811f227e2aa200ec001047609d46e692e905de03c437487c901b2068407f805b003902760008ac101373f9c6b54099812a1f6c4ea8bef286a195c01887db13ae30e440389df191627545f789dd16e2284c6929253134100860078021164a0004579851b15a21c5c7764021804202560bd8aec80430084046c7dd13aa2fbca2c4021801e0084388804681033c14045405595ea3d7c7c540478002384c4a980d48043008400740439e1a0002010c001096e035401080431af1003e007804b013e1c4c023400f801e4a9c17489d7192630e467283c7279a015434f89d71872201c3b3876913be263c4ea8bef13ba2dc48d6899f00eb201c5388b4e80ab3bb45794047804a022c3ed89d517de0384766402f84062c92010c63d230d006600080231921003e136800f0806096a007caed143e2bcc03e8aea800f0d2c00040058cae00c2000c00500021bac0468007068a0fb41cd839d0efa1e34720854101420c4c001850d20d6112c82e85c08003001400081f505c2003c0558507073602742a0839d0d4e0c4c35e876f01da03f2007c00103ea0b840028019204a02ac046839b189202742a0839d13da0c4c01091b7083d00060008007083e0c142868345001e02ea000c005000e0d141638007000a143405d839900061a2c93a8001086e0d0483040078156001600281f505c2001c01780470f1a19fc25e8055083e1b4c05d4055800e011c35884790009011e01780bb0bda001400181f5013a0b8418286a7008e107c2c691bc808f001400382e103ea00bc04e8003060a1a9c05d85ed043a293c04c83e8805f00141708007005e1e3433f84bd008e1f744ea8cf3012a12fc0344047800e00146c6802f800a07d400380470fba01541708069013e1634353802e80ab1f74170812500a9011e00281f505c2001c03a80810222027c05486a70fba00bc4ef85871916029c06a809101a2011a04cc0d101a902563ee89d7024a06fa048c7330bfa035425b866f034614242c081328103001402f877a80eb00140fa82e1000e017c3b78075013e009401683fd0d4e0cb438b8099005e2dcc2c380d101aa029a03ac76f000a017c0fa81bf13ae4424008405d855a0f7430b875680ab275c64a910507d62b9c024c659071d010e3ad8eea803f290439a835e80232bb404c8ac0800b001c00880050176143400f865d00aa17b40148307021d007e00280bb0022001c02a83e90bda00a4051801f0b8100a601483e8800b001402a80810cba012405980a70fba010c4eb89d513be1d3c07180db123a2fbc4c791791b7608040b08c710bb1012632e87dd1ada275c71e8a1b006e2b52002c0810022015402e80070e3a1ac403a80a70092001400f802480eb00443ee89d7000e06fc00f8d6d0e45007e2d0871d0d623a0433e801e80bb020402a800700221c743588091014e01240088091016609b402e8801000e1ac403a40918fba275c0df800710021f744eb8c390e3a1ac465f83410916390478b880b02ee48b203ac5a1150e113c0a4406f97ee201a00fc80102ee1bd400f81508093012403440578b42432a02ac0070686004602b806f000a004405d83450a1a0c142e085ed1a9e000c34589ef06821a9c93a8fdd1d0e26dc21b88010cae18bc9e587530b420a7c28583f1018218c2008c08100ae01bc03a80050fba275c4ee89d513be2dc45f78cf3131e024405f809f005a37ec02a8d251df61c5c03280e10d4e2ecc6348a2d086e195c008406f80ae01bc05d83450a1a0fa42f6938900061a2c189927500023a1c21b81410c5d01be0378081811635b4571406f80ae01bc1e2826d0fba275c4ee89d513be2ffc4d98b7117de33cc4c780750122027c6fd80551a4a3bec463808110d624dc46e894700ca175407086a718d209446418e8b08fe16c2032cdfb17fe01a4073810500ca454441781870dde060a048c7dd13be263c4ea8bef13ae30e45ff8dd9112e1d3c405820105a6130203acad51ada029a037c26d0fba275c4ea8c3917de0254084947500b9015e003805701760d142868305012200142e085ed00de02ec044865d00e90246182850d01761034037c41f001f000c0078c6a80af015c0378b2501162b8c56884130e2e30f2037c06f0fba)))) (q (q (ReplayFast.packedGroup 6 0x3d46928064802b000400780150062012c006801f005a46244ea8bef0116308c21b842f016200be0008727018e00ba018c00d0002003c1d880170e224a9c0e6802f8072112c5a840158002200407c859b0c1652342e786410c7a12ac03993f5046205e43f4400d808a000401881c104da049c00780330ede0054146808f006e095c4b989f9005e00346118e1b0cda3af468283010132265a018c031008b012c00081c1014e022c00780330ede027c07387131ba234ac4eb89d513be10fc5f78cf3131e0192019c00107761ca47cf8cb3018e0e22018c76f0056005c12b845904061e8200bcbad0fb100565118b0115f200cc57a8afb0fb2198c03e89d713aa277c6958f7317de263c22f8441087e110a007c00f002e0054a0f805b0062005400783ab015100c6020800f002a008c000800f002a005c3508339283e0e64498801d0e2600c201ac001091a0ce4341897910be4c1c15e8390802b00040078035002a01fc19c801f002e0e643998bd11a963b5408083fb101627b467a8045009b000419c873712f23ae2022c001001e00d41cc801701064abc19c82e11a3a469a01ac00105de0056000800f002a005c08c8339003e0e647628711254e073401c873708aa3ae200ac001002e24c41708015009600d404f871301bd0056000804d001e0e643a0829d0e72005c041893104a61cac0e082e128663b144f689e9006648c4068801500020ce402c807306f601e408b84a927ad00560008007002e020c17081c1001a50cc4f689e91262094c76280330b62126c8128f77246202bc4f8898f18fe392467a804d0e821ce43958339024e06140f380e5002a22742a3857f0a0612f42658f6f097e4f5c4638b05160e1e0c5ae403395f61c4c57c403180022a0c9358466802f00c400780170056007c9578459029d00c60008339002e003c1cc802b283e4184188838b277a3ba4133903b02363104029402387562ad200ec3ab156d005e0078017003a007e1d4802c803b003c00b814f003a1164957401d8002003ca0f83390732008c188842f1dd200c400e811f13520dca00ed2a700cd005e000800f002e027c04580dd075602a400e80e71a561c4c177804a803b005c00783ab0ede02a200bc001017a0ce40078399002e0114042801f0129005e000801d017a0ce400783990066005c00fc08d1b9a4ba403f827d0342097402c8327003d005e007876f0756005a033c7d913ae27744ea89df192630e45b88bef131e3394098880700da4f343b487670ce2397c03a40338002007419c800f00660eac55e90cf155900760008339001e0e640228067010a025404687cf0039025604a89ed13ce33d45f7802f28464e5c04cc7130dda4fe204ac3c70e264f32042c7d913ae275461c8bef078e5164036cc4f15e5019e022800f0ede019c1d58ab7155a2ad420187131a21019e2d0801d8e820072022c001001e146c022806107562adc55e8aad156a2ac421e828280c30704000404580020ce4007804100660eac55b8abd155a1dfc82e4033819a0002012c7331e8d005e55b8abd156a2974557400f80c2005c0228069004a003c01987dc808b003c0128d8d00c1009600b8025001e0184000804b126200b48c489d713aa277c679898f007e001c00082e100d216346498931019e00b4077804b01ee34d449a86cd066a19640229527032900fe01f87c908f10186000800f00c2005c04580dd00ce49dc034813706720852031c4d50b4219f41144061802e022c012806700c6018405340678002005c0458025001e1f744ea8bef1d9a3f643be865701ce42dc2d087c90285018e00b808b01ba003c045802b016e033c0738d2a80c3161c025865d0fba2f7c4eb8c230d4224741fc893480a70004217838b04ce021407593f68093000419c9327148500ee00086b11da900ae0008261075e032a00bc007001e005c0778dd8802f000405e800f0e4e005c01587dd13ae27545ff8c3917de201c3ad94330d6200ec5398ed509364e549c384e128461df433f402b817a003c39384d51bfe40ec3ee89d7187250cc40386b109161d6c18483a0802f003c1a1939d0fb9004600084b701f2182c87785d302fa1244030833c801f00440078025013e0b84015802d0e2e014c054811101be275c4ee89df13c22dc44c7887526e2012408880a90e66005c02380690cb204ba00bcbff017e029c2c38ea11c7a1a6c32d80171cb6018c33d82a70ae50126003802d013e1c5c4ee8b7126e2277c4c789d71366324c05f82e1009601248049393026a16f4036939313c221d44ef898f014a018c32f815b0802042c449405380a61ccc00080530056004400782e106720ec404180951a9601a405391a70cb2041c8a340538056004400780830093000417489df131e2754679804b005a027c170806904a6163432c81c3008a543c41a80531aee549c05a80668057003c024802b00b71cd404c402b8022012408880a9001e027c025812b0fba1c4c4eb89d50556324c5ff800700961c4c01282e1026a4a645cd849b042e016c053858702723d8c015405b80020ebc19c848d0bfa0dcc8648a5b01b204ca024c00105de004404f800f05c2012c38987db006b00043a081c1009a029c1b8876f00d1004602480350e220044007809900b61f7438b89d7226a2b0204cc001067208ec28d873125d237341d781f101b2) (ReplayFast.packedGroup 6 0x25543c1888c801f002c0068009000a000c1708305100e27bc4db85bd13ce241c17c86a700be1704007841f0c5e024c2c68ce314b2144c7b1815d02be1e0c028400f8012002c006800500be1704201800305c20c1440389ef136e16f44f9887513ce241c5ea89ed116a266417c85d5001e150400c94d906260e9c5c789db036222ec13b88ab1d21003e00280310bfa00d2002c00b00120054002850d00063f72002c0090026007c40080050006143434583050d4e0024286802907f6003a002c01f000a1ccc25b801700390056004868b0a19004e0028013003d003e0058059100e49d44f78437136e4c42002c009000a0be4317800e800b002400580050626079418282f90d3e1434001868b1892003c93a8dbd13de19a421f898b13f226dc34d87530a4e153a002c00905f2143400a800905f20014007401f80121704004800b0a1a000c345905c802b1974007c009001614343459012801b0024282400b81760026007805f001a002c01b800d0016002401580ce801b0054006801f0016507c00787dd13ae30e4004871100761ac45e880390e6e0204039844b02d216ec96880c4803f0054006941f17610056015800b801e017c0058009001e005404f8717014600b200ac0210012003400a941f003e008c2c380250fba39146b589d713aa009c20b8c3917de014a012c0330011008e00a8021001a507c00788010012007c00580590fba275c5ff8c391016201c1fd875b004600940048711001a003c02c80d101fe16e437d849b0139005600a800a80673f1c5924025814a016c0bc80450119008e35980248043002c0048711001a003c019941f008e12dc3ee89df1916284c00b801d025a38f4010401d8b36010a00bc0750136290404a400b80162ec4004804b0e26027a005c009001a008c389801c8013003c02f80090016005c01bc00d0152022c0078eff006d0026005809f01160124053800d015237d44ea8bef1a4a27745b889d7001e0f1407086a71b8a2a5c5d9899f088221ac45d894700aa161c5128ff303f6002403f40558016022c00b800d015237d44ea8bef001e004c0584049802e0d0c024800d0016030a024c00f002e00cc005808b01121f644ea8bef0161002e0058017001a507c00ac0a3001d002e00a8049001a1f6c4ef8c8b002e002c50989d517de275c61c8bff1dde014c5808eeb1e461d6c074405380ee01ba024c00b002e003c01bc71d10021ac402c80790b4e00dc1338dff10f6030438480531e2e0fca00ac00b0686005a005c05500161f6c4eb8bff052a278443a89dd16e230e400b8015164a2c349298ba300d201240324069a6e2216456883fb016501260068abd021a19948a340158fb6275c5ff82950b5a27546798bef1872005402487da80cb22345fb8eea801701543ed89d71872005c032800d157a494c5928a3f0baa27745b8891d17fe003c1e280130b0e48c47758ff301ae2fdc26f807f1282002c2ab86aa80cb005c00780130fb627545f789d718722ffc2c3880b100e11dc16992531e4614c4056401380b220042d080bd1a861acc37e8179010e028c04b806500260c340b14055812201a402a8b0080d301a40078017006602440068a3f164a2af45688b0d0fb627745b88ba326e2278443a81e516ca04ec0358665017d01ae4ef898f18fe3c6c0ed406981221f6c4f0887513aa2fbc63f80b5010a4e2c035806916ca3bec0f28f1b02763562042c7db13aa2fbc05a800d13be322c50989e110ea263c4eb8c39010902d60068ab718d62ac2042cd2503ca0992019c0330e6a02d46338a4100ea0212048c7db01222bec5808a2300933bbc02440bd900216844364091802e003c0508089001a013c0488016809327545f789dd16e234944d08d66808702f42e84017801e017c00b808b0086029c00680a91bea27545f780690096275c6498daf13be263c1d581111df601ac0244069887e3f32024c88d041d010e007805f001a005c05483ab00860124375808b0fb6275c4ea891d17de33cc33980c700d216343368f6918c627140fb40c7816e0122021c049002e010c3ec89df131e0b84006811101ce1a52024c00f0092017c0068017018702a41d5808b01c2114a024c017013e03dc025800d0152003c1e282e1011603841d587db20ee2fac4eb89dd13aa324c4d98b7117de397c08e899f176606f40b84043801e2004024401b8b362004021938301561adc0bc801a818305dc39392a117f234fc2678178817f401436040bd8c7a1904042804500e502e602c88010b361f52000c0c9000102d60618000816737340004097812e0002038c071000102be06380008157347c00040a5867a0002051c7f30001028628d8000813b1b94000409b92a6000204ccc910001025674c8000811f1fa40004007800e1eca046c4f5000102169fa8000810345a4000407f800e233203eca05000101e6787800080eb03ec000406d81f20002033c339000101961b5800080b70de4000405986760002029c4210001011611e8000806f08d4000403384760002018c3af000100be1d88000801b003c02f800c802b2c1c00a85851d7900565f78b0715f6161463188d4801b003400a800e803f2b0c38b8afa802b000403f8bd1028d00360008031002a029c025800d003e00b48c489df131e27546798bef13ba2dc44eb808b019e003c017809f0102)) (q (ReplayFast.packedGroup 4 0x36004800b001a004c286800706260be400081e5002a107c3178285002e16340078e8f04f2262420a8286802f166c40080b92706006c05586b70c7a19040bc808f00e5005605b80008027002400585c10a1a001c18980110a820e9c0209264802300ac0004007801600240018001100e27b44cc80610012002c03682f900ce0264017807d042e10ac3888890800b002407940018012002c002800305c20c1400386bd0002107c317858d1b7a25cc4c5800f00220fa44038f871f7a25f44f6851313d214b44cd400f801218bc0e740018012002c002800305c20c14000880713de26dc2de89f310ea27c44c789e7120e2f541f48587000e1a9c02f803d010617042a0831308060e9c5c789db03ca3dbc533831f001d00060048005000e0b8403883130012002c00681e5000e000400282e1060a1a9c001805f014217042a08691080627bc4f389f3136e2f5448388750b7a44bc5c789db036222ec18f800f0f8a0174462400f801a002400780130a2613a40ad889507ba034c14b40138c3e0f4c3ab400f80120cd419983d1070a0142003c00900160014182800f07d21a9c02f85c10026020c20f862f000d004e004800b001a0014001830505f2003c1f482e10b0e201c4f789b70b7a27c44c789ed13d21a9c18981e51d423fd47b7819b0546) (q (ReplayFast.packedGroup 3 0x33d4006878d0cfe12f4007841f0c5e4542007c001007e003600580090002001438e80070006201c4f38bef13e2263c00982d10a1a1ac426a93f30876018c189865d1abd0016002800d0016201c4f389f117de263c0038001001e004c01780af0099003600480010e4e019c006800707ce13541898dff00f640ec32b8c6f139e0482006c00b0012000400382e11892279c5f789f1131e004c2d0800d0626079434d85750a1a357c32b89f310ea1c9c26a80110a82013c4e7905f0a0617042188d33045d004e004850d083e18bc2318028801b015c000400780020d0c004800b001a0054003805f0b82106c4f8898f001d) (ReplayFast.packedGroup 0 0x160024002800707d20004001880713da))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h53 h58 h59 h61 h64 h91 h100 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3150 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z3886,Z814,Z814⟩,(R u32 Z1484 32),Z2253⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3983,Z977,Z977⟩,(R u1 Z1656 1),Z2424⟩,⟨⟨Z471,Z3555,Z471,Z471⟩,⟨(R u7 Z1130 7),Z4122,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1847 100),Z2632⟩,⟨⟨(R Z631 u69 69),Z3737,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1353 91),(R u120 (R u100 Z2049 100) 120),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3205 u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3912,Z856,Z856⟩,Z1513,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1005,Z4011,Z1005,Z1005⟩,Z1701,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u91 Z516 91),Z3602,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1186 u56 56),Z4155,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R (R Z1903 u69 69) u117 117),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u121 Z2102 121),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3247,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z3938,Z894,Z894⟩,(R u32 Z1544 32),Z2362⟩,⟨⟨(R u65 Z399 65),Z3445,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,Z1758,Z2547⟩,⟨⟨Z563,Z3642,Z563,Z563⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1950 70),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2152,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u91 Z933 91),Z3961,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u32 Z1595 32),(R u48 Z2387 48)⟩,⟨⟨Z437,Z3509,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1826 100),(R Z2588 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3697,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),(R u71 Z1991 71),(R u53 Z2760 53)⟩,⟨⟨(R u48 Z752 48),Z3864,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1456,(R (R Z2194 u44 44) u59 59),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3898,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,(R u100 Z2263 100)⟩,⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,Z3993,Z981,Z981⟩,(R u65 Z1673 65),(R Z2430 u112 112)⟩,⟨⟨Z475,Z3563,Z475,Z475⟩,⟨(R u71 Z1146 71),Z4129,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1851 100),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1360 91),(R u57 Z2072 57),Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3920,Z868,Z868⟩,Z1525,Z2306⟩,⟨⟨Z368,Z3424,Z368,Z368⟩,⟨(R u53 Z1017 53),Z4015,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u100 Z1720 100),(R u57 Z2502 57)⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,⟨(R Z1210 u96 96),Z4166,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1912 6),(R u120 Z2680 120)⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,(R u32 Z1393 32),(R u121 Z2109 121),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3259 u123 123),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z898,Z3943,Z898,Z898⟩,(R u91 Z1571 91),Z2374⟩,⟨⟨(R u65 Z409 65),Z3456,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u36 36),Z2560⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,(R u121 Z1261 121),(R u7 Z1962 7),(R u53 Z2704 53)⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,Z2161,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3327,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u91 Z942 91),Z3967,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2392 48)⟩,⟨⟨Z448,Z3517,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1830 100),(R Z2593 u122 122)⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,Z1306,(R u71 Z1999 71),Z2771⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3874,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1462,Z2201,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3902,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1493 32),(R Z2272 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,Z3997,Z989,Z989⟩,(R u65 Z1681 65),Z2434⟩,⟨⟨(R Z500 u27 27),Z3569,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1866 53),Z2647⟩,⟨⟨(R Z656 u46 46),Z3763,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2080 57),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3926,Z876,Z876⟩,(R Z1530 u96 96),Z2323⟩,⟨⟨(R u1 Z377 1),Z3432,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1031,Z4022,Z1031,Z1031⟩,Z1727,(R u121 Z2516 121)⟩,⟨⟨(R Z550 u44 44),Z3618,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1226 57),(R u6 Z1924 6),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z695 7),Z3801,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1404 91),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3291,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z919 u27 27),Z3947,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1576,(R Z2379 u112 112)⟩,⟨⟨Z421,Z3486,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1777 100),(R Z2566 u58 58)⟩,⟨⟨Z578,Z3670,Z578,Z578⟩,Z1272,(R u7 Z1971 7),(R u53 Z2713 53)⟩,⟨⟨(R u71 Z732 71),Z3841,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1440,(R Z2168 u122 122),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3335,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z3975,Z954,Z954⟩,(R (R u32 Z1613 32) u64 64),Z2396⟩,⟨⟨Z454,Z3528,Z454,Z454⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1835 100),(R Z2615 u59 59)⟩,⟨⟨Z616,Z3716,Z616,Z616⟩,Z1316,(R u71 Z2004 71),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z795 1),Z3878,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1476,Z2214,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3198,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3906,Z847,Z847⟩,Z1499,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3408,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4003,Z1001,Z1001⟩,Z1687,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z507,Z3593,Z507,Z507⟩,⟨Z1163,Z4147,Z1163,Z1163⟩,Z1883,Z2662⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u121 Z2093 121),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z3934,Z884,Z884⟩,(R u32 Z1536 32),Z2327⟩,⟨⟨(R u1 Z385 1),Z3437,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4029,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1736,(R u121 Z2529 121)⟩,⟨⟨Z556,Z3632,Z556,Z556⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1941 70),Z2688⟩,⟨⟨(R u7 Z703 7),Z3809,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1411 91),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3313 u96 96) u112 112),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z926 91),Z3957,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u32 Z1588 32),(R u48 Z2383 48)⟩,⟨⟨Z428,Z3500,Z428,Z428⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,Z2573⟩,⟨⟨Z587,Z3691,Z587,Z587⟩,(R Z1291 u58 58),(R u7 Z1977 7),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u32 Z745 32),Z3860,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1451 u61 61),Z2188,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3351,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z964,Z3979,Z964,Z964⟩,(R u1 Z1649 1),Z2419⟩,⟨⟨Z463,Z3546,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4116,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1839 100),(R Z2620 u59 59)⟩,⟨⟨Z625,Z3722,Z625,Z625⟩,(R Z1320 u122 122),(R (R Z2034 u36 36) u56 56),Z2797⟩,⟨⟨(R u1 Z804 1),Z3882,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1480,(R Z2221 u123 123),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3155 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3895,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1485 32),(R u100 Z2257 100)⟩,⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3984,Z978,Z978⟩,(R u1 Z1659 1),Z2425⟩,⟨⟨Z472,Z3557,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4123,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1848 100),Z2633⟩,⟨⟨(R Z632 u69 69),Z3739,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u91 Z1354 91),Z2064,(R u53 Z2819 53)⟩⟩,⟨⟨⟨Z35,(R Z3206 u122 122),Z35,Z35⟩,⟨Z858,Z3917,Z858,Z858⟩,Z1514,Z2303⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3418,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1006,Z4012,Z1006,Z1006⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R u91 Z519 91),Z3603,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u120 Z1193 120),Z4156,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1904 u69 69) u117 117),Z2677⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u121 Z2104 121),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3253,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z3940,Z895,Z895⟩,Z1549,Z2363⟩,⟨⟨(R u65 Z402 65),Z3446,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1060 6),Z4037,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2553⟩,⟨⟨Z568,Z3644,Z568,Z568⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1951 70),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1427 u96 96),Z2154,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u91 Z935 91),Z3962,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u32 Z1599 32),(R u48 Z2388 48)⟩,⟨⟨Z440,Z3510,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1827 100),(R Z2589 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3701,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1296,(R u71 Z1993 71),(R u53 Z2761 53)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3866,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1457,(R (R Z2195 u44 44) u59 59),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R u100 Z2264 100)⟩,⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z982,Z3994,Z982,Z982⟩,(R u65 Z1675 65),(R Z2431 u112 112)⟩,⟨⟨Z478,Z3564,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4130,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3759,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1362 91),(R u57 Z2074 57),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3211,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3921,Z872,Z872⟩,Z1526,Z2309⟩,⟨⟨(R u1 Z370 1),Z3425,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u53 Z1019 53),Z4016,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1721 100),(R u57 Z2503 57)⟩,⟨⟨Z532,Z3614,Z532,Z532⟩,⟨Z1216,Z4167,Z1216,Z1216⟩,(R u6 Z1915 6),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z688 7),Z3792,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1394 32),Z2112,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3260 u123 123),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z902,Z3944,Z902,Z902⟩,(R u91 Z1572 91),(R Z2376 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3458,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1773 100),(R Z2562 u58 58)⟩,⟨⟨Z575,Z3663,Z575,Z575⟩,Z1269,(R u7 Z1965 7),(R u53 Z2706 53)⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1433,(R Z2164 u122 122),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3328,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z947,Z3968,Z947,Z947⟩,(R (R u32 Z1610 32) u64 64),Z2393⟩,⟨⟨Z450,Z3519,Z450,Z450⟩,⟨Z1105,Z4083,Z1105,Z1105⟩,(R u100 Z1832 100),Z2594⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,Z1307,(R u71 Z2000 71),(R Z2779 u56 56)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3875,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1466,Z2203,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3187,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3903,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1494 32),Z2276⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z994,Z3998,Z994,Z994⟩,(R u65 Z1682 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u91 Z503 91),Z3570,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u53 Z1869 53),Z2649⟩,⟨⟨(R u70 Z661 70),Z3764,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2081 57),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3927,Z878,Z878⟩,(R Z1531 u96 96),Z2324⟩,⟨⟨(R u1 Z379 1),Z3433,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,(R u100 Z1730 100),(R u121 Z2522 121)⟩,⟨⟨(R Z551 u44 44),Z3619,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1234 57),(R u70 Z1935 70),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u7 Z697 7),Z3803,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1405 91),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z3292 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z923 u27 27),Z3948,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u91 Z1578 91),Z2380⟩,⟨⟨Z422,Z3488,Z422,Z422⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1778 100),(R Z2567 u58 58)⟩,⟨⟨Z579,Z3682,Z579,Z579⟩,Z1274,(R u7 Z1973 7),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1442,(R Z2169 u122 122),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3337,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z3976,Z957,Z957⟩,Z1640,Z2398⟩,⟨⟨Z457,Z3531,Z457,Z457⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1836 100),(R Z2616 u59 59)⟩,⟨⟨Z618,Z3718,Z618,Z618⟩,(R Z1317 u122 122),Z2005,(R u120 Z2793 120)⟩,⟨⟨(R u1 Z798 1),Z3879,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1477,(R Z2217 u123 123),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3907,Z849,Z849⟩,Z1500,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4004,Z1002,Z1002⟩,Z1693,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u91 Z510 91),Z3594,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1164,Z4150,Z1164,Z1164⟩,Z1889,(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u70 Z670 70),Z3780,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1386 32),(R u121 Z2096 121),(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3241,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,Z3935,Z886,Z886⟩,(R u32 Z1537 32),Z2328⟩,⟨⟨(R u1 Z386 1),Z3439,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4030,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1744,(R Z2537 u117 117)⟩,⟨⟨Z557,Z3633,Z557,Z557⟩,(R u121 Z1249 121),(R u70 Z1944 70),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z704 7),Z3810,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2147,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z928,Z3958,Z928,Z928⟩,(R u32 Z1589 32),(R u48 Z2384 48)⟩,⟨⟨Z431,Z3501,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4056,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,Z2577⟩,⟨⟨Z590,Z3692,Z590,Z590⟩,(R Z1292 u58 58),(R u7 Z1978 7),Z2753⟩,⟨⟨(R u48 Z746 48),Z3861,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1452 u61 61),(R (R Z2191 u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3352,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z972,Z3980,Z972,Z972⟩,(R u1 Z1650 1),Z2420⟩,⟨⟨Z466,Z3547,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4117,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1840 100),Z2623⟩,⟨⟨(R Z627 u69 69),Z3724,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u100 Z2038 100),(R Z2804 u117 117)⟩,⟨⟨(R u1 Z806 1),Z3883,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,(R Z2222 u123 123),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3158,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),Z3896,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,(R u100 Z2258 100)⟩,⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z979,Z3987,Z979,Z979⟩,Z1661,Z2427⟩,⟨⟨Z473,Z3559,Z473,Z473⟩,⟨(R u71 Z1142 71),Z4125,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1849 100),Z2639⟩,⟨⟨Z633,Z3741,Z633,Z633⟩,(R u91 Z1356 91),(R u57 Z2067 57),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3207 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3918,Z860,Z860⟩,Z1516,Z2304⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3420,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u53 Z1008 53),Z4013,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R Z1715 u36 36),(R u57 Z2497 57)⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,⟨(R u120 Z1196 120),Z4157,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1905,(R u120 Z2678 120)⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u121 Z2106 121),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3257,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3941,Z896,Z896⟩,Z1550,Z2365⟩,⟨⟨(R u65 Z403 65),Z3452,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2554⟩,⟨⟨Z569,Z3645,Z569,Z569⟩,(R u121 (R u91 Z1258 91) 121),Z1952,(R u53 Z2701 53)⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2156,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z3965,Z937,Z937⟩,(R u32 Z1601 32),(R u48 Z2389 48)⟩,⟨⟨Z442,Z3512,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1828 100),(R Z2591 u122 122)⟩,⟨⟨(R Z606 u5 5),Z3707,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1300,(R u71 Z1994 71),(R u53 Z2762 53)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3868,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1458,(R Z2196 u59 59),Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3900,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,Z2265⟩,⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z3995,Z986,Z986⟩,(R u65 Z1676 65),(R Z2432 u112 112)⟩,⟨⟨Z481,Z3566,Z481,Z481⟩,⟨(R u71 Z1150 71),Z4131,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u53 Z1860 53),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3760,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1365 91),(R u57 Z2076 57),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3231,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3922,Z873,Z873⟩,(R Z1528 u96 96),Z2311⟩,⟨⟨(R u1 Z373 1),Z3427,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u53 Z1022 53),Z4018,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1722 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z533,Z3615,Z533,Z533⟩,(R u57 Z1223 57),(R u6 Z1918 6),Z2682⟩,⟨⟨(R u7 Z691 7),Z3793,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,Z2117,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3262 u123 123),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z905,Z3945,Z905,Z905⟩,(R u91 Z1573 91),(R Z2377 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3479,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z4045,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1774 100),(R Z2563 u58 58)⟩,⟨⟨Z576,Z3665,Z576,Z576⟩,Z1270,(R u7 Z1967 7),(R u53 Z2710 53)⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,(R Z2166 u122 122),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3331,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3973,Z951,Z951⟩,(R (R u32 Z1611 32) u64 64),Z2394⟩,⟨⟨Z451,Z3521,Z451,Z451⟩,⟨Z1110,Z4084,Z1110,Z1110⟩,(R u100 Z1833 100),Z2600⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,Z1309,(R u71 Z2002 71),(R u120 Z2790 120)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3876,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1468,Z2209,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3904,Z840,Z840⟩,(R u32 Z1496 32),Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4001,Z999,Z999⟩,(R u65 Z1684 65),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z504,Z3589,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),Z2651⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2083 57),(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z88,(R (R Z3235 u61 61) u64 64),Z88,Z88⟩,⟨Z880,Z3928,Z880,Z880⟩,(R Z1533 u96 96),Z2325⟩,⟨⟨(R u1 Z382 1),Z3434,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1035,Z4025,Z1035,Z1035⟩,(R u100 Z1731 100),(R u121 Z2523 121)⟩,⟨⟨(R Z552 u44 44),Z3620,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1235 57),(R u70 Z1938 70),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z700 7),Z3805,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1409 91),(R (R Z2141 u44 44) u58 58),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z3295 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z924 u27 27),Z3951,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1579 91),(R Z2381 u112 112)⟩,⟨⟨Z424,Z3489,Z424,Z424⟩,⟨Z1079,Z4052,Z1079,Z1079⟩,(R u100 Z1780 100),Z2570⟩,⟨⟨Z580,Z3689,Z580,Z580⟩,Z1275,(R u7 Z1974 7),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z739,Z3858,Z739,Z739⟩,Z1445,Z2170,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3339,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z962,Z3977,Z962,Z962⟩,(R u1 Z1644 1),Z2399⟩,⟨⟨Z459,Z3534,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4113,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1837 100),Z2617⟩,⟨⟨Z619,Z3719,Z619,Z619⟩,(R Z1318 u122 122),Z2011,(R u120 Z2794 120)⟩,⟨⟨(R u1 Z800 1),Z3880,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1478,(R Z2219 u123 123),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z850,Z3908,Z850,Z850⟩,Z1506,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4009,Z1003,Z1003⟩,Z1698,Z2488⟩,⟨⟨(R u91 Z512 91),Z3596,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1168 32),Z4151,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R (R Z1901 u69 69) u117 117),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z673 70),Z3782,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1387 32),(R u121 Z2098 121),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3245,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3936,Z889,Z889⟩,(R u32 Z1538 32),Z2360⟩,⟨⟨Z391,Z3441,Z391,Z391⟩,⟨(R (R Z1055 u69 69) u117 117),Z4031,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1746,Z2541⟩,⟨⟨Z560,Z3635,Z560,Z560⟩,(R u121 Z1251 121),(R u70 Z1946 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u7 Z706 7),Z3811,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2148,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u91 Z929 91),Z3959,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u32 Z1590 32),(R u48 Z2385 48)⟩,⟨⟨Z433,Z3505,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,Z2583⟩,⟨⟨Z596,Z3694,Z596,Z596⟩,(R Z1293 u58 58),Z1979,(R u53 Z2758 53)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3862,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1453 u61 61),(R Z2192 u44 44),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3353,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z973,Z3981,Z973,Z973⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨Z468,Z3548,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4120,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1841 100),Z2624⟩,⟨⟨(R Z628 u69 69),Z3733,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1349 91),(R u120 Z2040 120),Z2806⟩,⟨⟨(R u1 Z809 1),Z3884,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1482 32),(R u100 Z2251 100),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3897,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2259⟩,⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z980,Z3988,Z980,Z980⟩,(R u65 Z1670 65),(R Z2429 u112 112)⟩,⟨⟨Z474,Z3560,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4126,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1850 100),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1359 91),(R u57 Z2070 57),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3209 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3919,Z863,Z863⟩,Z1517,Z2305⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3422,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u53 Z1013 53),Z4014,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R Z1716 u36 36),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,⟨(R u120 Z1202 120),Z4165,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1909 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,(R u32 Z1392 32),(R u121 Z2107 121),(R u120 Z2891 120)⟩⟩,⟨⟨⟨Z141,(R Z3258 u123 123),Z141,Z141⟩,⟨Z897,Z3942,Z897,Z897⟩,(R Z1560 u27 27),Z2372⟩,⟨⟨(R u65 Z405 65),Z3454,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4039,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1768 u36 36),Z2557⟩,⟨⟨Z572,Z3651,Z572,Z572⟩,(R u121 Z1260 121),Z1958,(R u53 Z2703 53)⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1429,Z2158,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3325,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u91 Z939 91),Z3966,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u32 Z1608 32),(R u48 Z2390 48)⟩,⟨⟨Z443,Z3515,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1829 100),(R Z2592 u122 122)⟩,⟨⟨Z607,Z3708,Z607,Z607⟩,Z1301,(R u71 Z1997 71),Z2770⟩,⟨⟨Z766,Z3873,Z766,Z766⟩,Z1460,Z2200,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3901,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1492 32),(R u100 Z2269 100)⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3996,Z988,Z988⟩,(R u65 Z1679 65),(R Z2433 u112 112)⟩,⟨⟨(R Z495 u27 27),Z3568,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1864 53),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2078 57),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3925,Z875,Z875⟩,(R Z1529 u96 96),Z2315⟩,⟨⟨(R u1 Z376 1),Z3430,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z4021,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R Z549 u44 44),Z3616,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1225 57),(R u6 Z1921 6),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z694 7),Z3800,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1403 91),Z2126,(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z188,(R Z3263 u123 123),Z188,Z188⟩,⟨Z911,Z3946,Z911,Z911⟩,Z1575,(R Z2378 u112 112)⟩,⟨⟨Z417,Z3483,Z417,Z417⟩,⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1775 100),(R Z2565 u58 58)⟩,⟨⟨Z577,Z3668,Z577,Z577⟩,Z1271,(R u7 Z1968 7),(R u53 Z2712 53)⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1439,(R Z2167 u122 122),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3333,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3974,Z952,Z952⟩,(R (R u32 Z1612 32) u64 64),Z2395⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1834 100),Z2606⟩,⟨⟨Z613,Z3715,Z613,Z613⟩,Z1312,(R u71 Z2003 71),(R u120 Z2791 120)⟩,⟨⟨Z792,Z3877,Z792,Z792⟩,Z1475,Z2211,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3194,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3905,Z845,Z845⟩,(R u32 Z1497 32),Z2294⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨Z1000,Z4002,Z1000,Z1000⟩,(R u65 Z1685 65),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u91 Z506 91),Z3591,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,Z1880,Z2656⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u91 Z1374 91) u123 123),Z2086,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3933,Z882,Z882⟩,Z1534,Z2326⟩,⟨⟨(R u1 Z383 1),Z3436,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4026,Z1041,Z1041⟩,(R u100 Z1733 100),(R u121 Z2528 121)⟩,⟨⟨(R Z553 u44 44),Z3629,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1237 u27 27),(R u70 Z1940 70),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z701 7),Z3806,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1410 91),(R (R Z2142 u46 46) u58 58),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z3301 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,Z3952,Z925,Z925⟩,(R Z1584 u96 96),Z2382⟩,⟨⟨Z425,Z3491,Z425,Z425⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1783,Z2571⟩,⟨⟨Z586,Z3690,Z586,Z586⟩,Z1277,(R u7 Z1976 7),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u32 Z742 32),Z3859,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1450 u61 61),Z2181,Z3052⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3341,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z963,Z3978,Z963,Z963⟩,(R u1 Z1647 1),Z2401⟩,⟨⟨Z460,Z3545,Z460,Z460⟩,⟨(R u7 Z1122 7),Z4114,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1838 100),(R Z2618 u59 59)⟩,⟨⟨Z622,Z3721,Z622,Z622⟩,(R Z1319 u122 122),(R u48 Z2013 48),Z2796⟩,⟨⟨(R u1 Z802 1),Z3881,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1479,(R Z2220 u123 123),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3204,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3911,Z854,Z854⟩,Z1512,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,Z1699,(R u57 Z2490 57)⟩,⟨⟨Z513,Z3598,Z513,Z513⟩,⟨(R u32 Z1174 32),Z4152,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R (R Z1902 u69 69) u117 117),Z2675⟩,⟨⟨(R u70 Z674 70),Z3783,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1388 32),(R u121 Z2100 121),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3246,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3937,Z892,Z892⟩,(R u32 Z1543 32),Z2361⟩,⟨⟨(R u65 Z396 65),Z3443,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4032,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1757,Z2545⟩,⟨⟨Z561,Z3641,Z561,Z561⟩,(R u121 Z1252 121),(R u70 Z1949 70),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,Z2150,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z931,Z3960,Z931,Z931⟩,(R u32 Z1593 32),(R u48 Z2386 48)⟩,⟨⟨Z434,Z3508,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,Z2586⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,(R Z1294 u58 58),(R u71 Z1988 71),(R u53 Z2759 53)⟩,⟨⟨(R u32 Z751 32),Z3863,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1454 u61 61),(R (R Z2193 u44 44) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3359,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z975,Z3982,Z975,Z975⟩,(R u1 Z1655 1),Z2422⟩,⟨⟨Z469,Z3550,Z469,Z469⟩,⟨(R u7 Z1129 7),Z4121,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1846 100),Z2626⟩,⟨⟨(R Z630 u69 69),Z3735,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1350 91),(R u120 (R u100 Z2043 100) 120),(R u53 Z2817 53)⟩,⟨⟨(R u1 Z811 1),Z3885,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1483 32),Z2252,(R u121 Z3144 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
