import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 14227767313) (lf 6644097059) (lf 6644097059)) (lf 4362592287) (lf 12765570287955625000986)) (node (node (lf 385031) (lf 3178801) (lf 385031) (lf 385031)) (node (lf 1342097980676988962) (lf 116560715481146) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117111747289283) (lf 123710025195735)) (node (node (lf 5838675991) (lf 3342687) (lf 5838675991) (lf 5838675991)) (node (lf 8855234388183685070992) (lf 136354743648356) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053962173263995074) (lf 16040911047)) (node (node (lf 6241361941) (lf 14362386518) (lf 6241361941) (lf 6241361941)) (lf 136902151184537) (lf 6107586579) (lf 131407411994799))) (node (node (node (lf 873787397950718084) (lf 3195149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 16643981329) (lf 125905424130211) (lf 125905424130211)) (lf 35738356260921) (lf 51133398294557)) (node (node (lf 139273) (lf 3440955) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 126456722931776) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 1585320401457348688)) (node (node (lf 31338296188949) (lf 3309935) (lf 31338296188949) (lf 31338296188949)) (lf 11363464596172608782372) (lf 1695823) (lf 7584129065)) (node (node (lf 4228128799) (lf 16912523388) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 120960776315028) (lf 811091))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 131951596797976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115288670369) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 141302345474265)) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (lf 1396146674166186006) (lf 16040714443) (lf 16175161517)) (node (node (lf 14966579351) (lf 14227767303) (lf 14966579351) (lf 14966579351)) (lf 35738221977629) (lf 14564384919) (lf 25502392412))) (node (node (node (lf 630789) (lf 3277089) (lf 630789) (lf 630789)) (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 9298154428528259072156)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 123159932829786) (lf 35737416622121) (lf 35737416622121)) (lf 972891882211819656) (lf 13060754226330580041762)) (node (node (lf 120409073885339) (lf 1187973) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023605) (lf 132506252353743) (lf 1135039063197843628)) (node (node (lf 123705863954585) (lf 16643981319) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021021) (lf 136903762026697) (lf 141304224751809)))) (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 516155) (lf 122610379350171)) (node (node (lf 9961593105864873607174) (lf 3391797) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (lf 125908377215173) (lf 123710025162911)) (node (node (lf 87421443301523) (lf 3490145) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 136354877866086) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 7584145509)) (node (node (lf 12684861595) (lf 15033475168) (lf 12684861595) (lf 12684861595)) (lf 1116998273120764056) (lf 51132995624981) (lf 1974385))) (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 92369177608216) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779568160) (lf 68725987057749)) (node (node (lf 1187977) (lf 3309885) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 138551351017536) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 1585320401323032608)) (node (node (lf 10330428896601853558792) (lf 3391859) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608667668) (lf 7449747535) (lf 8121098313)) (node (node (lf 6375596059) (lf 10200743943) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 1761367) (lf 2040039))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 102265856147496) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545760) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3539273) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 15705210964) (lf 7449600047) (lf 7449600047)) (lf 5436416071) (lf 141302345375905)) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362543157) (lf 8781650092566125297862) (lf 16980467917)) (node (node (lf 35736342749209) (lf 14630469639) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810925) (lf 119311441764553) (lf 208915598639164))) (node (node (node (lf 1286289) (lf 3178789) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 116560312827956) (lf 101716705222821) (lf 101716705222821)) (lf 111063963566275) (lf 6510338139)) (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 131956025983066) (lf 62126769446953) (lf 62126769446953)) (lf 120410416455883) (lf 55531981545509)) (node (node (lf 837756402579759250) (lf 11275378728) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 132506252353737) (lf 7584211047)) (node (node (lf 123708011454621) (lf 10200743953) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 123709622395033) (lf 141303956250849)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 15301640209) (lf 29139809902627) (lf 29139809902627)) (lf 516127) (lf 999920078253801626)) (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 136351925076026) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172895966150788) (lf 1008928926708973726)) (node (node (lf 711652314142883974) (lf 3391845) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 417811) (lf 16913350780) (lf 417811) (lf 417811)) (lf 13758980293) (lf 8121098343)) (node (node (lf 14832378013) (lf 15436128358) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 1531270608053633044) (lf 17248952559))) (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 109961363914776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389089) (lf 68725718556749)) (node (node (lf 1543675923) (lf 3440961) (lf 1543675923) (lf 1543675923)) (node (lf 1450157) (lf 123158724870216) (lf 1450157) (lf 1450157)) (lf 127008023060679) (lf 123710025212065)) (node (node (lf 84122774184073) (lf 3252619) (lf 84122774184073) (lf 84122774184073)) (lf 101167217803412) (lf 6375989319) (lf 16040943819)) (node (node (lf 10805829787) (lf 12080021511) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 52232641372183) (lf 2039929))) (node (node (node (lf 6198790635083801870468) (lf 3490073) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 119861129461846) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 9445746397716005126304)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (lf 4362543145) (lf 53331750395977) (lf 16175112365)) (node (node (lf 53330676293661) (lf 15301640199) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 136904298930391) (lf 7449862207))) (node (node (node (lf 1417349) (lf 3227943) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 125356405981236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 6510338127)) (node (node (lf 7822230218758660702340) (lf 3391835) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 126458870415456) (lf 106114751783081) (lf 106114751783081)) (lf 129207314784459) (lf 15369535652)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 106115288703145) (lf 5839167571) (lf 7449927727)) (node (node (lf 8265006124671624773776) (lf 12080021521) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 8265118743802991411352) (lf 1157563659344281824)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1916945) (lf 55528894341157) (lf 55528894341157)) (lf 105565935583390) (lf 53332555817045)) (node (node (lf 1695903) (lf 3506487) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 117660629778496) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 1843297)) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 1712333) (lf 8121016361)) (node (node (lf 8117414157133615939732) (lf 16107217008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834533905444192282) (lf 119311307415701) (lf 17248952497))) (node (node (node (lf 188423) (lf 3522835) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 123155503644696) (lf 3154452519) (lf 3154452519)) (lf 141300197728441) (lf 123709890978005)) (node (node (lf 5570224147) (lf 3195205) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 141302345490641)) (node (node (lf 119307817394325) (lf 3449251) (lf 119307817394325) (lf 119307817394325)) (lf 4228276247) (lf 14966989007) (lf 130857655943338)) (node (node (lf 10671579287) (lf 12885426183) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 1540282755446259734) (lf 16711884985))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 3288670247) (lf 126455112319016) (lf 3288670247) (lf 3288670247)) (lf 6644342851) (lf 9298167940976811344076)) (node (node (lf 86321931657363) (lf 3277139) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 15705227350) (lf 16040452263) (lf 16040452263)) (lf 119311039013001) (lf 6778806339)) (node (node (lf 102815008792731) (lf 1106053) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 101553901350691461298487312) (lf 16980418733)) (node (node (lf 87046201075363972919820304) (lf 1916935) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103916399665325) (lf 136903762043033) (lf 7382745150))) (node (node (node (lf 918828892453732484) (lf 3195179) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099802173576) (lf 136351522422836) (lf 828759099802173576) (lf 828759099802173576)) (lf 97926681079912863791333380) (lf 6376087583)) (node (node (lf 1677910035) (lf 3342685) (lf 1677910035) (lf 1677910035)) (node (lf 132503030833321) (lf 138553498501216) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 61029808365639)) (node (node (lf 2214830101) (lf 13422862408) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 6107619411) (lf 132507192090799)) (node (node (lf 2885984291) (lf 12885426193) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 1794139) (lf 1157561459784024256))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 14228267092) (lf 6644129827) (lf 6644129827)) (lf 532543) (lf 12765561280206010400794)) (node (node (lf 647175) (lf 3211569) (lf 647175) (lf 647175)) (node (lf 1342104577880981547) (lf 117660227125306) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 5838659603) (lf 3375457) (lf 5838659603) (lf 5838659603)) (node (lf 8855301943827497320592) (lf 138553766936676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1679437) (lf 16040911015)) (node (node (lf 6241624093) (lf 14630469637) (lf 6241624093) (lf 6241624093)) (lf 136901614182553) (lf 102157552558725185994768402) (lf 1080995317913600174))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 16644186232) (lf 99517413499043) (lf 99517413499043)) (lf 35738356260897) (lf 68725718605901)) (node (node (lf 270353) (lf 3522875) (lf 270353) (lf 270353)) (node (lf 11068316686594672508964) (lf 15705047104) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 98530627489893313900199942) (lf 1585320401457348640)) (node (node (lf 84626873552489231146975240) (lf 3342703) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782356) (lf 5436465227) (lf 8121000009)) (node (node (lf 6375612447) (lf 1187847) (lf 6375612447) (lf 6375612447)) (lf 104466222637226) (lf 118761551593620) (lf 811059))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 136349643374616) (lf 96218610196643) (lf 96218610196643)) (lf 141300197630113) (lf 139103053766869)) (node (node (lf 84672462880915) (lf 3342663) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (lf 44535120453701) (lf 141302345474257)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103722518) (lf 14966972615) (lf 16980467941)) (node (node (lf 14966841503) (lf 14228185172) (lf 14966841503) (lf 14966841503)) (lf 68723839311925) (lf 14430036119) (lf 25502392380))) (node (node (node (lf 368669) (lf 3293473) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 125358956118106) (lf 62126769446959) (lf 62126769446959)) (lf 972891882211803272) (lf 1876069)) (node (node (lf 102815008776339) (lf 10200743941) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 123709085556937) (lf 1135035764260307116)) (node (node (lf 123708011454623) (lf 16644104312) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138605) (lf 119311307448473) (lf 141304224686305)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 14630920282) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 122610245001371)) (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 122610245099727)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 138553901154406) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 8121016421)) (node (node (lf 14832345243) (lf 15301640197) (lf 14832345243) (lf 14832345243)) (lf 1116994424494424216) (lf 51132995510293) (lf 7584211025))) (node (node (node (lf 565253) (lf 3162383) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 98966247473176) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238511067168) (lf 53332555767837)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 1417387) (lf 116561655005256) (lf 1417387) (lf 1417387)) (lf 127007083520195) (lf 123710025212121)) (node (node (lf 10330428900450345598984) (lf 3424627) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996881045) (lf 5302214727) (lf 8121098281)) (node (node (lf 4228112407) (lf 10201653272) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 52232641470535) (lf 2040023))) (node (node (node (lf 79791760533807327459983364) (lf 3375385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 105564391079976) (lf 783718705347707014) (lf 783718705347707014)) (lf 9445602264933595480224) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 131955623329876) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576584) (lf 3441021) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639465) (lf 1712209) (lf 16980467885)) (node (node (lf 53328528793625) (lf 14630838362) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 136903762043093) (lf 17249050845))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 117659824472116) (lf 97318121808009) (lf 97318121808009)) (lf 1613893) (lf 53332690001999)) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 136354072559706) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206509478091) (lf 6778560549)) (node (node (lf 981871590655615122) (lf 12080021509) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 8265082710607389065360) (lf 7584211023)) (node (node (lf 123708011454617) (lf 10201735192) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472861) (lf 136904298930329) (lf 141303956250817)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 15302008932) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 120960977551514)) (node (node (lf 1433735) (lf 3359031) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172896167501956) (lf 1008928926708908190)) (node (node (lf 963853893275631750) (lf 3424613) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3959840803) (lf 136355548954736) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 7584145481)) (node (node (lf 12684861589) (lf 1916933) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 12544200348022960848916) (lf 16175194321))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 116558433779736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744825) (lf 68725718556701)) (node (node (lf 1812111379) (lf 3522881) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 125357748158536) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 119307280507029) (lf 3375481) (lf 119307280507029) (lf 119307280507029)) (lf 103366241058964) (lf 7449731143) (lf 16040943787)) (node (node (lf 10805829783) (lf 12080701492) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 1540282755446358086) (lf 25233924152))) (node (node (node (lf 7379382255801213173892) (lf 3522841) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 9445746397715736690848)) (node (node (lf 10404224882845128286226) (lf 57349) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543129) (lf 62128917192781) (lf 16980517069)) (node (node (lf 53330676293657) (lf 15301927012) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 123709622509721) (lf 901214))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (node (lf 828759099802173604) (lf 126455917625396) (lf 828759099802173604) (lf 828759099802173604)) (lf 55531042054213) (lf 6510338079)) (node (node (lf 7822230220957683957892) (lf 3440987) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 15705309280) (lf 132503030849705) (lf 132503030849705)) (lf 120410416439491) (lf 1892455)) (node (node (lf 1946378261) (lf 12885426181) (lf 1946378261) (lf 1946378261)) (lf 106115288703129) (lf 6107603027) (lf 13503521126143398363182)) (node (node (lf 8265006124671624741008) (lf 12080783412) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401632412) (lf 9150593986187843240088) (lf 1157563659344281792)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1917073) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105565935485086) (lf 53332555817037)) (node (node (lf 1695919) (lf 3522871) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 119859653066816) (lf 4094009387) (lf 4094009387)) (lf 56630687899719) (lf 53332690051105)) (node (node (lf 18143619768341) (lf 3457383) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286613) (lf 14832738501) (lf 6912811049)) (node (node (lf 1302559) (lf 16643981317) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 121510330671253) (lf 16174948529))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 125354526933016) (lf 6912548903) (lf 6912548903)) (lf 106115557105825) (lf 123709890977997)) (node (node (lf 82814444134824463330082835) (lf 3227973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (lf 8486466154191170060422) (lf 123710025113761)) (node (node (lf 101715094446217) (lf 3473785) (lf 101715094446217) (lf 101715094446217)) (lf 4228177943) (lf 16040730831) (lf 16175161573)) (node (node (lf 12819095707) (lf 12886007872) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 12617996332616565440534) (lf 141303956054201))) (node (node (node (lf 630801) (lf 3178785) (lf 630801) (lf 630801)) (node (lf 3288670245) (lf 15704850472) (lf 3288670245) (lf 3288670245)) (lf 5033746499) (lf 8265136760400524181660)) (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 972891882211819716) (lf 6778806307)) (node (node (lf 120407194837147) (lf 139269) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 114912858317001) (lf 1135039063198040268)) (node (node (lf 106113677910173) (lf 1917063) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665309) (lf 123709622493385) (lf 7382745150))) (node (node (node (lf 253969) (lf 3260715) (lf 253969) (lf 253969)) (node (lf 828759099802157192) (lf 138550545711156) (lf 828759099802157192) (lf 828759099802157192)) (lf 112713432342723) (lf 6376054863)) (node (node (lf 47830433718291) (lf 3162463) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 61029808365607)) (node (node (lf 4093911069) (lf 14227767301) (lf 4093911069) (lf 4093911069)) (lf 136901614280857) (lf 5839151171) (lf 132507192058063)) (node (node (lf 6644080675) (lf 12886089792) (lf 6644080675) (lf 6644080675)) (lf 4362592315) (lf 52233044189211) (lf 3162371))))) (node (node (node (node (node (lf 548871) (lf 3260675) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 14362001425) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592303) (lf 12765570287405265141786)) (node (node (lf 385055) (lf 3309873) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 123710025195679)) (node (node (lf 5838725143) (lf 3408225) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 15705358438) (lf 434227) (lf 434227)) (lf 5436448843) (lf 15503777959)) (node (node (lf 10805813403) (lf 14630821978) (lf 10805813403) (lf 10805813403)) (lf 864792845361676440) (lf 1744981) (lf 1080995317645164718))) (node (node (node (lf 73733) (lf 3260685) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 16912449553) (lf 125906229436579) (lf 125906229436579)) (lf 35738356228129) (lf 68725718605853)) (node (node (lf 401425) (lf 3178813) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 131954281152576) (lf 11879686315) (lf 11879686315)) (lf 98531217785703672605851654) (lf 12986944728738600452128)) (node (node (lf 10330320810210796666888) (lf 3482023) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363446580124630417428) (lf 5436465223) (lf 8120999977)) (node (node (lf 2080595991) (lf 1105937) (lf 2080595991) (lf 2080595991)) (lf 104466222637210) (lf 120960574849172) (lf 679987))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 138548666662936) (lf 127004935774371) (lf 127004935774371)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 1220629) (lf 3408201) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (lf 4899528773) (lf 123709622460577)) (node (node (lf 7969714099905612644488) (lf 3375485) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149972701069334) (lf 16040714439) (lf 15772459213)) (node (node (lf 8191210140627843104918) (lf 14362001415) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311917) (lf 999917878962077846) (lf 208915598639164))) (node (node (node (lf 630829) (lf 3326241) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 105565196386356) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 1826911)) (node (node (lf 99516339658901) (lf 3359063) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605737) (lf 126458467762266) (lf 35737416605737) (lf 35737416605737)) (lf 1663051) (lf 6778806341)) (node (node (lf 120409073901723) (lf 10201636888) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119913) (lf 132505178579145) (lf 1135039062795190444)) (node (node (lf 106113677893785) (lf 16912449543) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 136903762026649) (lf 141304224686273)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 15033171985) (lf 93469629776035) (lf 93469629776035)) (lf 4228341791) (lf 122060556427466)) (node (node (lf 1433745) (lf 3473717) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 15704997946) (lf 129204361715875) (lf 129204361715875)) (lf 7822338331541218279556) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 3195235) (lf 118208171548823) (lf 118208171548823)) (node (lf 483379) (lf 16108044400) (lf 483379) (lf 483379)) (lf 6241755205) (lf 6913040457)) (node (node (lf 10805813397) (lf 15301910628) (lf 10805813397) (lf 10805813397)) (lf 1116998273120665752) (lf 1531274456545771588) (lf 7584210993))) (node (node (node (lf 1122437) (lf 3211535) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 102264782405656) (lf 125906229502117) (lf 125906229502117)) (lf 11806208974138999439392) (lf 68725987057741)) (node (node (lf 1450129) (lf 3375425) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 118211393167559) (lf 123710025212113)) (node (node (lf 10330428900450345582600) (lf 3506547) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366442524836) (lf 6375989323) (lf 7583899689)) (node (node (lf 6375596055) (lf 11274616839) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 52232641470487) (lf 1892567))) (node (node (node (lf 79791760605864921497911300) (lf 3408153) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583082487942) (lf 109962437656616) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933327044768) (lf 139103322218709)) (node (node (lf 29139004497941) (lf 3260747) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3506557) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639449) (lf 53331750412361) (lf 16980517093)) (node (node (lf 53330676293663) (lf 15033171975) (lf 53330676293663) (lf 53330676293663)) (lf 95507501207548606221221916) (lf 119311441764505) (lf 16980353213))) (node (node (node (lf 1679505) (lf 3162407) (lf 1679505) (lf 1679505)) (node (lf 101716168319113) (lf 119858847760436) (lf 101716168319113) (lf 101716168319113)) (lf 46734412128323) (lf 6510338135)) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494649641645491191824) (lf 138553095848026) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410282221763) (lf 1603336999258325028)) (node (node (lf 981886983818403986) (lf 12080685108) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023577) (lf 8855378520966094717072) (lf 7584210991)) (node (node (lf 7084274890716363292816) (lf 11274616849) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971885) (lf 136903761928345) (lf 141303956119745)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 15435874321) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 122060489179290)) (node (node (lf 1695879) (lf 3408183) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 109964048269376) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 1008928926440472734)) (node (node (lf 963857191877664902) (lf 3457381) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3959840787) (lf 138554572243056) (lf 3959840787) (lf 3959840787)) (lf 1679563) (lf 7584145449)) (node (node (lf 14832345237) (lf 1917061) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 1531274456545656852) (lf 16175194289))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (lf 106115691323553) (lf 105180088500219139439820828)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 1417381) (lf 126457259802696) (lf 1417381) (lf 1417381)) (lf 127008023044291) (lf 141302345490649)) (node (node (lf 119307817394327) (lf 3408249) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 7449862223) (lf 15772246187)) (node (node (lf 12819112095) (lf 12482723847) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 1540282755446358038) (lf 17249018073))) (node (node (node (lf 7379454313395251101828) (lf 3195163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 123156577386536) (lf 22542605918217) (lf 22542605918217)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 3260753) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 125358687682646) (lf 16040452267) (lf 16040452267)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 10404368998033204142098) (lf 1105925) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120705081) (lf 62128917192777) (lf 16980517037)) (node (node (lf 87045020344130017658339344) (lf 15435874311) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 136903762043081) (lf 901182))) (node (node (node (lf 1679517) (lf 3408169) (lf 1679517) (lf 1679517)) (node (lf 792726454291169416) (lf 15704948788) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042086981) (lf 6376087639)) (node (node (lf 7822230220957885309060) (lf 3490139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 131956428636256) (lf 132504104607919) (lf 132504104607919)) (lf 129206509461699) (lf 7449927751)) (node (node (lf 4093878299) (lf 12885991488) (lf 4093878299) (lf 4093878299)) (lf 136902151184565) (lf 5704933443) (lf 132507192090855)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 9298010295745849426076) (lf 9150562459341049888920) (lf 1157563659344150720)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 16107044881) (lf 95119098552483) (lf 95119098552483)) (lf 105015844126878) (lf 68725987057755)) (node (node (lf 927837191354318982) (lf 3359035) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 123158187999296) (lf 3288703013) (lf 3288703013)) (lf 47834057990211) (lf 53332689952801)) (node (node (lf 31337759301653) (lf 3211631) (lf 31337759301653) (lf 31337759301653)) (lf 31339638464533) (lf 1679557) (lf 8121098341)) (node (node (lf 2214846491) (lf 16644087928) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 120960776315076) (lf 141303419117745))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 126454038577176) (lf 6912532515) (lf 6912532515)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 138551887888456) (lf 3288719399) (lf 3288719399)) (lf 8486466157489772093574) (lf 141302345490593)) (node (node (lf 119307280490633) (lf 3506553) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973103820838) (lf 13893198023) (lf 16980517099)) (node (node (lf 14966579355) (lf 13422362631) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 122610110881991) (lf 140754200232120))) (node (node (node (lf 237573) (lf 3211553) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 131952670539816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570617411) (lf 9298167940976811344028)) (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 936859236700815496) (lf 6913024067)) (node (node (lf 102814874558611) (lf 1187845) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542185) (lf 123709085573321) (lf 1135039063198040236)) (node (node (lf 123705863954589) (lf 16107044871) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021045) (lf 136904298930389) (lf 141304224751857))) (node (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 6376054815)) (node (node (lf 2080579607) (lf 3277151) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 15705342052) (lf 132504104607913) (lf 132504104607913)) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 6241394717) (lf 14228168788) (lf 6241394717) (lf 6241394717)) (lf 106115288604825) (lf 5839151123) (lf 132507192058031)) (node (node (lf 2886000675) (lf 13422362641) (lf 2886000675) (lf 2886000675)) (lf 4362592315) (lf 52232909905947) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 4362592287) (lf 122610379350219)) (node (node (lf 647199) (lf 3375413) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 123157785346106) (lf 102815948431523) (lf 102815948431523)) (lf 125907840344261) (lf 123710025162959)) (node (node (lf 84023517438318590189256710) (lf 3440993) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 10537361557) (lf 15033171973) (lf 10537361557) (lf 10537361557)) (lf 1116998273120764072) (lf 51132995625029) (lf 1076488969238724782))) (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 16912621692) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568176) (lf 53332555767885)) (node (node (lf 663569) (lf 3277117) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 136352327729216) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 10330428900450345598996) (lf 3359091) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464594523139899412) (lf 6376005711) (lf 6778593321)) (node (node (lf 4228112411) (lf 1187975) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 990910679573102740) (lf 203416228479026))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 98967321215016) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545776) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3457353) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (lf 40136939708425) (lf 141302345441441)) (node (node (lf 7969822190145161576596) (lf 3391869) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 16040845519) (lf 15772459181)) (node (node (lf 1318945) (lf 14362402902) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 123709622509781) (lf 208915598639164))) (node (node (node (lf 9887797121271134814212) (lf 3424547) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 109963242962996) (lf 97318121824393) (lf 97318121824393)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 15705260122) (lf 62126769446957) (lf 62126769446957)) (lf 1486230763086635074) (lf 6778806309)) (node (node (lf 120409073868947) (lf 11274616837) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 132506252353741) (lf 1957999)) (node (node (lf 123705863938201) (lf 16912539772) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472885) (lf 136904298930377) (lf 141304224555201)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 15033573472) (lf 1351717) (lf 1351717)) (lf 516143) (lf 122060556427418)) (node (node (lf 1695889) (lf 3506485) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (lf 8412634141899923931268) (lf 1008928926708973774)) (node (node (lf 118208171532435) (lf 3309923) (lf 118208171532435) (lf 118208171532435)) (node (lf 417827) (lf 16644915320) (lf 417827) (lf 417827)) (lf 14027432139) (lf 6913040425)) (node (node (lf 12684894365) (lf 15435874309) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 1531274456545771540) (lf 62129856716849))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 105563317338136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389105) (lf 68725987057693)) (node (node (lf 1712273) (lf 3408193) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 119860189937736) (lf 12685025453) (lf 12685025453)) (lf 127007486189767) (lf 141302345490653)) (node (node (lf 88520954929301) (lf 3539315) (lf 88520954929301) (lf 88520954929301)) (lf 103366442524820) (lf 7449731147) (lf 8120770601)) (node (node (lf 6375858207) (lf 11275395112) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 47834326425623) (lf 16644882646))) (node (node (node (lf 110512261243017) (lf 3424537) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035923583015338118) (lf 116559507521576) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602263833815416992) (lf 123709890928797)) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 8120639541) (lf 62128917192783) (lf 16175112397)) (node (node (lf 53328528777241) (lf 15033491552) (lf 53328528777241) (lf 53328528777241)) (lf 95509714830349899919622172) (lf 123709622509769) (lf 140754468700348))) (node (node (node (lf 1286277) (lf 3211559) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 123157382692916) (lf 101716705222793) (lf 101716705222793)) (lf 55531042021443) (lf 53332690001951)) (node (node (lf 7822122132367603810436) (lf 3359067) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 125359358771296) (lf 106114751783085) (lf 106114751783085)) (lf 129206375243971) (lf 15369543845)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 8855446076609906966672) (lf 7449927759)) (node (node (lf 8264866511433774596240) (lf 11275477032) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971869) (lf 9150593986187843240136) (lf 141303419248833)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 15436226662) (lf 55528894308389) (lf 55528894308389)) (lf 105565935583406) (lf 1810525)) (node (node (lf 1433759) (lf 3424567) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 1004422578034032798)) (node (node (lf 963857191810515078) (lf 3408231) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 8121016393)) (node (node (lf 14832607389) (lf 16107044869) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 121510599237829) (lf 17248952529))) (node (node (node (lf 73735) (lf 3391763) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 119856968712216) (lf 2751782947) (lf 2751782947)) (lf 141300197744817) (lf 105181121531399715726917660)) (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (node (lf 1548461) (lf 15705112648) (lf 1548461) (lf 1548461)) (lf 7896134315035445444742) (lf 123710025179297)) (node (node (lf 101715631349909) (lf 3424633) (lf 101715631349909) (lf 101715631349909)) (lf 4228325399) (lf 14027448523) (lf 131407411765419)) (node (node (lf 14966595743) (lf 12483354682) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 1540278906820018198) (lf 17249018041))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 125355600674856) (lf 26940786663433) (lf 26940786663433)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 83418980732527781374738436) (lf 3342673) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (lf 114912455598217) (lf 6913040483)) (node (node (lf 87421711769747) (lf 1089543) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 101553901283135817486237712) (lf 16980418765)) (node (node (lf 87046200935750735069642768) (lf 15436144742) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472891) (lf 119311441666201) (lf 770110))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 828755251310133384) (lf 131953475846196) (lf 828755251310133384) (lf 828755251310133384)) (lf 97926090784102505085681668) (lf 6376087631)) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 136354475212896) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 7449927719)) (node (node (lf 6241361947) (lf 13422362629) (lf 6241361947) (lf 6241361947)) (lf 101716973658265) (lf 5704933395) (lf 132507192090831)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 9150593986187843141784) (lf 1157563658807279808)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 16107315312) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 68725718605909)) (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 125357211287616) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 31338296188951) (lf 3285391) (lf 31338296188951) (lf 31338296188951)) (lf 33538661720085) (lf 1810637) (lf 7584129097)) (node (node (lf 2214846487) (lf 16912449541) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 990910679573102740) (lf 1153054011731607728))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 15704719384) (lf 6912598055) (lf 6912598055)) (lf 141300197728417) (lf 123709890977949)) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (lf 8486466157489704943750) (lf 123709890961617)) (node (node (lf 119309428007061) (lf 3539321) (lf 119309428007061) (lf 119309428007061)) (lf 1396149973103820822) (lf 14966972619) (lf 16175161549)) (node (node (lf 12819095703) (lf 13422878792) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 14967054551) (lf 2072701))) (node (node (node (lf 368645) (lf 3244321) (lf 368645) (lf 368645)) (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 9298167940976811278492)) (node (node (lf 99516339626131) (lf 3424597) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (lf 972888033719779464) (lf 6913024035)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 132505178595529) (lf 1080992568731861164)) (node (node (lf 106113677910169) (lf 16107233392) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021037) (lf 123709622493337) (lf 141304224751841))) (node (node (node (lf 647185) (lf 3522861) (lf 647185) (lf 647185)) (node (lf 32438613270563) (lf 109963645616186) (lf 32438613270563) (lf 32438613270563)) (lf 125907571876035) (lf 105784551419033653416149022)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (node (lf 7084346957107568115856) (lf 131956697071716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173398221003) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 14362001413) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 6107586627) (lf 131407411994831)) (node (node (lf 3422871587) (lf 13422960712) (lf 3422871587) (lf 3422871587)) (lf 4362592303) (lf 12765570287955625001034) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20444a3887706761f543eb8bd90ed220ac4cb87fd0ab2216c1d681d90d361f122acc37117c50cee014802507f20cec204896f07a2112c22482df06e2304a030c35b12fe1eb44c7840312fe01844ad802b004e00943d98bd9126a24ec49e882b1062203440888130ffa201c46e88c710a2234447e87d50fae04b43b4876f0cca071c0e989970cfe261c2ac8ba712f6171c2e286d3092a15a462248fb928223ea02fcc63133625ac4bf895312e6017c4cf87e5132e1eb461c489d8056009c5fc43cd87a20cb202fc025004e318c4cd835b0f6624f44098851025a25cc07e896b176a1eb44c7805f08121c644b7896707a20dc45fb405f8f6624d440689471266205c44e897300be017400187d50fae2f643b48771105620b44cb87fd10021fbc4528879130e0a0434d87c5079a0c341cc4b2986e20bf4222495398c6266c07e897f01ee254c4cf835b004e00943d9893d1026214409681d3130e1f8c4cb84030faa1da45d9495393360d6c4bf802b004e00943d98933126a24f440b880d1026224c46e8851025a074c4c38b290b8e25ec2c88ba70f4a256c4a984030faa1f5c19e85350cfe0b1c41ac90110170224405883496530094013899b06b61ecc49e881310a204b40e9893b1022231c49a880d11ba1efc20f897f00c2256c01587f308061e243ea87d70cca14d43d685c5131e12545ec882b10621ff440388d111fa156433f84cb174e25dc594897a98c704045f9478f8f1e1a9a630c3b90729317e2aa86a698bb23744a48904922b25740158029004e008c2ca86170c52267c3e783ad07ce0fac1f4896b00f20ca43ab8591111a262c3d08811122a1bb2407c88b072a203c4504c5b860a0c9262cc1670755315e3a7807898ab0f9c3e74c538ede1f4a628cb350f89313e4438324989b19c43ec4bb582022ed2625c75317992cd659a888a98932cd446f4beb8fae2fac3368986988f303c4bd4c45899625da5fbc70b17ed310e16b809c9883203c4834c3f911222ba5dacbb512fd30f64288813127a1eca61dc6710d4e14a629487d2911325244444c398e22263a488c94912212f363aa8078976b2f345da4c37927a307e4858850976b307c1ad8bb496531c2c38c898b1652259a61ac4890de130ce3258c31890a1672617c89312a222b2616c80f126d30ae1d68428985324dc49c88b0983f009c0128c1f0259309e0e1841a984b1f5c29a87d49847185c610c3ad0f9d307e4288813127a1ecc5da4c1d811205544168855928621525e6c1011799306e33687d6983316cc29987d2982f1dac3e94c1585fa1132609c25d12cd30461ee83a4981b00a401383c3065230344454c0f8056009c6034c0d901e302e4a587c29813122c03c4c078ae21642602c3b30f89300e408887698032fcc4cd4bff8d1613dc30a4bfd890216725fdc75900f12f364bf87ab17992fe6314859497ef2edc4c54bf5902a238a5f9c7ab12fd2f4e42a894310892f365e68bd297e319943e94bcd823e266c201897307f2053c0148027067210244b78b4917992fbe4a4894697db20344a387c497a725fc5e98bb4974f00ac0138ba697d71fa43ea8769132d2fa60148027060a0c9419e8be5969a221a5e9c97f17a6047c0d28be497cf19a43eb4be580ba00043d6898f17ca0c340a98855100220b45ecc95b12a61f5c3ea853517b12f9619e8be197c2224a5f1c2fd089d2f4e0808bd297c3205c5efc9330f652f7627c861497b718e43074bd98ee20222448c81511212f4e4bf833b17a52f5e1bf8bd585fa09e25e9c7ad179e263a5e8cbc711b92f3e37b87d4979b25ac5e5c325179322245e3c80d178b24d43d94bc387d201e25e0c81311c12efe1928bbd91c22eee485888e9773252446e4bb784560cb243dc87b02a921c64988870976b1eac4cd4bb38f5a263a5d8c81711392ebe1838bad8052009c1924bab8912138a460c93111812ea6044882d100221e41404ba78ae616425c6cb8d11112e961f3844e90f72164403887b05012e8e48f887a97430c1c1dc8320973f0f8c03c4b9d8de214743a8807897371bc428e848c97330a4439c4b978ef602725cac7750e712e4e28a82ab00f12e4628a8612971f16d40808a38971b252449a4925820a040c59e491b924a246a5c5c0c50b1d2e260ac83a4970f03141924b85874a070c3074b8382ce183a5c0c81112292dfe080833e96fb11cc2c64b7b94722de60808b7781a22dd62da858f16d72dac4724b7389362ac25b8c80d11120c8a5b7c7ff00192db6065858e96d7205c46d4b69902e23942d94b51801a08645a84b678c8e01e25b2c3e116952d8e39c82b716c3145403c4b5f95ea1c745774b5d95ea2d6e3888af096b30b5c1064b57905a2086033880110412d563fd800c96a700345a8c0670ff6250440f4b4f92662d364a8889296971d2c3a4807896930f441d24b4788121f525a2c3c30f852d0e2538b4189e611a259fc70b15dd2cf611e823f1677003404487ff128620b259cc82d01112cde3e08b35901e252a599c35515492cc607185a2965f087c1984b2d8e222a92595c3550f652ca62448b2784561bc2592ca730e2229da590cb21163d2c8e563871115952c86590835906aa08ac5254b21868e0cb458fc34f06aa299258dcb1b163b2c04584870916252c6e58d8afb0e222bfa58dc70b0e3a2c1a58cc02f017e061c0b4808b00f1) (q (ReplayFast.packedGroup 6 0x34ce1fc87d69a631ecc5114d199a321e7a672c0af01521c8c6724d2f8d461f14696cbef120934ae355808f0116190c32686929a530c141904d27829e1802692c0e30665348e21186a296eb0e1c074838c8d572dd43558d219a02287a68fc22b04f5347620187d89a1f02bc05687cb0f3d1aae68786aa9a370e944fb4d198ece1f4a68bc709142534562588a169a271eb43888a169a1f343c688c7ad142d343e3888d089a1b03441924d0b8aaa1a82684c7ab1445225e49c8896923324e448c4d07869e1eca682c73d0f0d340e0688bd197a2163a680c73d143533fe1b687b299fb30444fb4b758d5601b403486630d021982355c665011e022c34a86ab16ea33ee48a89fa99f305e43514817893615542d988e5102e240c3504cf791d6242c44c4cf591ce25244944bcb97962372679c571093611cc66fc5b316d6163266ac14b13d52fd63858a1296eb280c5038bf514462dd4332861719aa27ac66f8cf186b61eca66fc57119bd33562b880af015602a40a5814506fa03144f78cc911b6205c47285b3092a1cbc66a4cdb86da074c3d986a31883310449b4bf5940602a45ba80ab17ea052c4f58a070ae2199430b808f01161a5434b8cd90c7a2394513881711b625146648cdb19db0eb43e24ceb87a210725facb75140e280c3328617015602a41a38ceb13e633b44f5814507060e0406289ef13f60c143d48a170476100c19e889b17ea3322677c325111e204e40988e11991256e4ad8cc899db33ac67189f299d70d1c2b8837b06f20dd44f589ef13f604042da88eb102622643d48a170476100c1a14ce991ca205c48186a299c715c45bc4b7783a61a8a5bac0f71406281c2b886650c2e02ac0548ce313e62ddc51185b516ea239406280d1102e27ac4998cb302992dde50186170cca338c4f980f7140e15c46748b7713d533a64f980f71406281c2b880ab0152022c4d38117060a02f40a68347070627bc6748899102623ac2da4ce9868208ec673c7a9142d338e05580a90116269c6718ce7144604541bd814c99cf03dc5038571015e02ac054808b134e16d4472881711b616342358115029a0ddc4f7872f19cb138c4ff4ce381ee281c0628b758ae22dd2670c9531265337e668893299bb15c466c4cdb818a034419789f299b304042da4cd7860a0c8a66ac4e113fd334e46d8cd18202205c47285b4999b33341914ccf8ae21632666c953110d332e24a84dc999315c42c74cc783961a9a662c63d0f9d330e27e861499830ff45f348b3815a02a4392827b13dd205640a88b2997f19b43e94cbd8ae218a42c78cbb98921f1a65cc101196f0c3419f4cb587f2102422583d713ed32ce1a387b299630cf41298426995f15ec3fe4cad820232ae1fd833e995315d42bb8b529933224c4a8884a96df0d1c1a1834108060c1464c44c78b6e131c09447ff92861ffa400c80108de2dba5abcb570111329e08085b6994b0a8414e842c994704041a04ca1860a0cfa64fc1cd080210aa64ec37904f5326e0668322980f03446034c9993e60dc44fd4c9786c20c1c1d78320992b1994307481f903e019a649c6650da12cde59b8936992315c45aac0d10b1d1ff63fe8b54991f0fe41d6844a991b126c2d94c8b8e3a287a644c3c30f89321e0688322990b02243b9883311fe2482641c4650a221242640c7e518fa31fe3a98bc298fb1f3c32b8c4a98f70c941938347075a113a5e1c3eb17852fee3ab8bfa98f307a432986ce98ef147c03c86530ec531d657785d115a931ce6398ab10ba22ab2639c5d50bce2b4a638c51b0921311e6238c71149a1c845594c718e5a1c7c52b4c6f8efa1e7a636c0ab015e281c50785d10da5311e6238afe98cb1d5c3ac8c6498d700c401989790e4e31a6378898c98cf1d543a98c6596ce01e4631c3eb0f9d311e55c872714b9311661e8ab50e4e296261ec70d0e1e29325b3c64916cd30e62a085370f3d304e1be81eb029530362f486d298030f9c1974bf985ea10725fbc6870d952e5e3be8b96979b064428f8bcc97e70bf42234beb86c21eca5f4c029004e316a5f1c2d904f12f66406893516552f2e40689050d452ed612182769767199c35148c78812306a403c4030fa914a64cd8529100e0d1c02e89630f561ea43de897f131e17942f685eb176625ec4bb898711b615c424d866d16d1201e4cd87ab12fe201c4638972900f201c4bf48778ed21f52294c99b10ee14a44b5805d12c600a401387ab12fe2ed41828325111e204c4708bb30f792ed61c0838312e6259c3d4898f0476100c5f44bb38bca311a43bc99b0a5225ac6008877130e1fb43ef8973181a267a43bcba712e61fac43b4ba78cda245620187d691fb24e4474452997e601744b1837b0a5225cc47e87bd0f5217942f685eb131e25ec4bb8987093615c448a866d12b72dac2d9495392a2239247ec52912e62fcc463c7ed0fd6261c43bc9970cda1ea44c788118ed21f4a294cbf300ba258c1bd88110f7a100c294481197e6201e20187a917d6263a294c5eb1836261a02ec10100ba318c4cd8367067700a40138061860a2f2a02fc5270a51017607b8c63133625ac07e805f00c225cc1ad897f12ba009c01280230f5a263c38c8c3d12ce04b41b881c700ba267c1f387cf089e0cbc28f82f7032a01e202ec1c718c6266c1ad871912ce25cc07e805d12b61ecc49a893b101a) (ReplayFast.packedGroup 6 0x370627584f500f200841ea815d074936fe1d583a303122d8a62bc347069e29a41e884448ebb1d4462b475b8eb601dc3ae48bf928222fa6dec30d08120e526ddc64316c31f3c307860d056e06245b04419924a329a20bc419012e105a6bcc94b120e18bc6bc87c49b7310446dbc67d0fad36d652a8af5150e0ba41fe84269b670b5414a4db18cae195403c46518ca2194c03c4daf8cd2336a6d6c26d09c536ae33586a70a4a16ca6d4c07500ee0fc26d3c331065a064c0774da5951a0ecc5514b9b973600cc3784da38a3215aa6d0c3511b3f0c341fd833c925324a43d34d9d89861a826cdcc4515f9310e0218c429b33010c16b824a9b2f00bc01985a296fb15cc5be4d958b9616826c9c6d7160936460c486129b1f1c3455b4d39928220aa687c46509f933d60178193189533963d38cf50b652fd601780330b49237e5fa8a271a0a288c5098d130b2e185c6878a0f0c72280c2b8872313fe1f044a5893911be24dc2c687b308d60d6c67285e913d5343e5fa8d051426344c2d4806900da185c34c8663144e288c05580a90116269c39189ff0f82252c49c89370f660d1c1ad89eb0bc634e25facd051446284c5fa8a170e3a343c50f4bf59a0a2fd45114d77860e0c8269cc14b029a02f408b4d178cda3472682c7a9142e341450f87690b2e345c31e8a0f197e344a682cd051a2f35dc50f85971a2e18e45078d130cda34e43f58cfa9a7319b469c4d8d8ece32fa6bbcd130b521ea468b8d771b13285c3898d6d13fd35de68b87a9142e178438989fe9a2f1ea450b86ab015e02ac034806d0cc6345c36985e713fe35dc6c4481381a2204c4a64d77942e1c346bb4d8b8e76286a68bcd130f52285c2d480af0152269c04786c10fd2287c6c589ff1a2e138c270847f097d362e3d48a171b131c4c50f4d8792a223942db4d858bc22eaa6c1c4730f8231242c64d819272237a489c9391225213e49c884e9a27281c6898d089aff100c1828c89069235c26a8c7a50b1d344e5038d51144e185c6898d37966e1eca689cd130d5602bc055806900da34dc1ad866313d6174c3694d13944e344c6bec7b31af7185c59b4d7982f61a8a689cd13143e01a40368d3706aa198c3f789fa9aef286c6bac73b142535ce6b78a169ae3252c44b833e9aa3281c6898d20913722d444d4d0f9aa2343a6b7c70b0e2e284c4ff85c91ac135ae11582709ab311cc2ca4cd586fa1112645c34706b633522cbcd59142635ac5118597191534063d68a068b2f34042cb4d6d815e02a44d3808f09c2138c23e84be9ad7165c6ac8d69143e34163d4808d011e34146874cb5815a02ac65a4d699426358e3d48d629acf1eac5034d65815e02a42704d638e12285a2cbc6ab015e165c055806900da197c3698d591ac6288c05785971416289c6ac8a130152185c391870b13fe285c27084950962281c33a857911d31f04474894a9ac701ac03687e90ec935662cb8ba500d201b43308d590f56288c3d68a171ac31c5c6b04d5f8ece1f52474c93911d216ca6acc6ab015e165c055806900da2e9432f86d30cc2357c4fd87ef0fda287c6ac8a229ac32eac4ff4d5f940e282c6aec6751229345605780a90e2234542704d5b8e52288a6accbab1a79355611589f2975702bc0548baa9a9f12542d94bbb829a27aa416c6690fa5165e355806900da165c34c86c1105a281c63685c70b9e288c6a7866091c323845dd832299fb0ff43ea4ba58e86286a5bcc10106a63364201892599ee0cfa416c82d144601b403485970bba19842f589eb1406282c2bc86c1011a022c30b867516f227cc49289fb083604041a98cd90806239c4758949121623c444c8601067e053c1868cfc924b02b405583751749237619f8925067920be4178088905b282c33a8597141615e44d1809f0c2e35543d98935126625244a888dd128e23c447285ff0fa61f5c2d985b5059214cc0d5845b011220b44a188cb1ab2280c32687c1144d35662c68d578a0e139a6aac5970d820d1c05680ab0fae0fe4226835513f5165e505806900da196c32f85970bca288c2f18d4f93fe353c6a44d538b66132626486a09a9f1d343918a128b2f283c30b89eb0b2e288c2f085cb13fe281c6808d4e9aa31dd450d4d4f8cce15e450f85550d42352e483893911d23362665c5790cce33622cbc597141e185c66585c913fe19a43e987671a1e3522665ca0f0cd21ec44f58a070bee15e46658939120e352a665c0af015223a466585b29a97306c33487d3059215e44d1809f0d461a840e5805f011220b44a188cb1a9624d4499894912a223c447285ff0b6614146a6c45b09cd352e35181d313f61a8460d83f90fa602b40558d4713e60f9c22587e50f16287a6a4c729143d351e1b387b29a8b178c6a1c71713fd35066a08a1e9213242c4844d418e3a284a661c01d02ce330a590c347088a2c8269fc3ad074934ee2bc8cd89a370ee43e24bd997b2251a5e3cbc7128d203640689470f811aae68d86ab011e022c34a86390d2d346e68d86651a7534f639489fe9a7734e450f87ad1022285a69cc0af015a3462695c94f11220c8268dcd09011e022c35786930c1234ac33287b10fea34e421984390fae102468d4d398d5634dc6958a270cca185c3d980ad015624d440689470fae1f141fc83ad088934de05580a9068e0d3c1ad89f313d6173469ac0e90299))) (q (q (ReplayFast.packedGroup 6 0x111453481eb146621463d6882b959a130420f8251140225ec4e08abf02021ecc49e87d3121619f4428882b1c73103c3ea4de19c821bc26eecdd7159a2b2c38e8e391589375e3d486c691cb013c0a646c7940625f45638e530d8e0f541e9807911ca2b345918dd18e16392a472c37f1ba22b2c39f8ac88d8f394c5638a0312fa1b1c5668b230e160bf4562844b1bae111c1be8de08d8f0dfc22382fd11c91ade4498a0312fa1b1c35b8aab1bba2b1c3d48acd0e521c8c5658ac505fa1d741ea844b03d22e4a6eeca0312fa1c4c38b870d15962b3456282fd06fe34ae3ae83d5088d1ade35b83ad07a20f5c5348acf1a560bf46ee87a9159a0d3c701ce3b0f6534ae35b83d7159e0f44534830507a6280c4be83d500f20eb43638e0f159637743d48acd0e3a0d3c56284870de2083c69587c29bbb2b2c3638ac716462b341bf8dd18f561ef455f85e71bde2b0a35bc6c71386280c4be86b705fa0bc417b8acb11ca0e941d187a9159a1c745628e4f052a091411087070de212bc2438dad813a056403c48e594062c8c566837f1bfe1ef42f38dd08d6f1b1c4498a0312fa111c225837f06fa2b347018de11b9207a4565871d158a384c03c87ad090e146455f86f10a2a147c6d686b70fa6183471946c78d8e0bf456588e51bba2aac3948e3c9c83121c3b04ddd9bba2b3436382fd15961c7456288e512fa270c21e82f705e2280c1d18e390fce390414a87610442121c3784e398fe238363a18ac89bbb1ea4472c6c705fa224c5918acd0fda1eac4728ac2928f1cd430946c79126251c56686c715561ca438b8acb158e1fbc5c9cb93158537161a3834f1c191b1e4a38acd140625f436383d5087210fc1e98c5700f237146ee4e358642222e49c888a9b8b2b345e38dc49c3324e449b87b29bbb2b3470c8aca8d8f394c36387ef1b832b0c4498b93997e1eb455f46c7928e2b343638e5315961c74562897d1386224c50183a31b821f9c6ee8e130f5a2afc3b087d300ea199433a8ac10a3e2e4c3064e1385560e8a6eec3a3074a0a4414782891c261c1c13087450de201e423f815d004137065658e3915911b1e4a38acd15961c7456284451ca625f44e1889314060e941d18ddd0fce1af436386c91b820aac3b0848709b638d425884ab05162afc01081670fa638ce33a8ac09b830e8c148828f0512384c7198dc10a9137761d18a031c723774721804f048e091413d82290529394e4a38e519c062b324a3c7ed1586224c3d588e5997e2afa449c9c3140625f43b3894711260bf417b8acb11ca2b3459187290e3a2aac5628ac91c9e0f546f94e4f9b7e0a4417b82f11c260e94383874504ca01e4726c185089138fe3368e089127251c3b3889307aa280c4be83d300f2383c71f8aca9c331c745628745159123963b487a9158d224e4a3844706fe2b344498aab0e521c8c7248aca91271d9c4a3844706fa280c4498de11b922b2a449c947088e0dfc566837d1c060dc4534830514660d1c70c8abf0f6604044998951112623941a0833f1c5b08d46fd4e03958e2c8c3858e48928f380c565894707aa38b2725c75d158938b6501897d1c593926562873b1591391e7108c849c8b24843b94947928e2b22721c279009e37724a3ce0315961f9456787eb159a1fbc56182fd140625f47158e43068e1ecc49a8949128e1f0430e8ac102c20e92721c44503ca3772701c9c3140625f470182f105ee10f43b48ac715921ea456687290e3a2aac5628e418e8a01e41d283a302ba0a4439a80211c2611fc2344e13895e12ac7094e03940625f470183d507a601e471fcac91c7e1c743a28ac49c7f1da45638e3d8f522b3271dcde71269380e3b48ac7159238e470c87ed157e2b3471d834706fa0dc45198a691a8e04041828e029c771da45638ac91c721fb4566871d158a386455f84451bb607ac5348a33060a0d3c6a381011c0724cc4a8889311ca0d04701833e9c731e243d48acd0fe21c743a18ac49c6f062c1d24e35895e38ce04e81b1074938c60de83a49c5f15e455f4e2d9c562b225e6cbcd0f9d38ae39f874100f138a614483a29a7334e40444e2785560a52712c62f1c470f2c3e24e2185920b1c19e4e1f8822387633987d6819b03341e583229c3706041914e139c26027270cc7690f5a2b1a709ce130749209e03388ff104d385e33a85790b6538560ca86cc9c27058c0104e118c3a2b02707c5190f3d38366ed8a689c1706dc2264e09860a04041a6834119ee16e2703c62d0f8120ae336867b011220c4415891f1282218440c804d025204ac06681d89c0b07a422547ff8ffe00326f0cde10895380e11a85a91bf61eba45dc931117538061d683a29173250c45c4dd19bc211226e6c04f1b9a37426ffc5ed0f7937362f481eb029a37342244dfb8ece1f446fd4dfd817e061c0794dfb8b7237e624a87069bef08241194df5809e050a6f9c74500f137c610583a29bdf1da465f4ded809e17b40a54deb8c3a1f026f4c1011465379e4a489470f85373605e8dcc9bcb1dd45644dc3875a0f5c6e14de38ac61b326f0cdd50749377e14883a29bbb0e946ea84449bb708ac1e64dd9869e29a26ebc1e90eb937560d8818503dd374e0f181650389374602781eb0bd2052a6e7c3ad0f8537361e883d501e5372e2bc8ac09b931fbc6e3c5690f3d371622684450fca0eb46e1c7c3159d) (ReplayFast.packedGroup 6 0x1ce24aac2a7045d254618683fb06a208ec19e8c2f084d00864cc8020928726044a1494192fa250249cc975127124c64d08930925f2624497492d933a24b2495c995125524a64bc8928924f25b4493491f92ca247a487c991121d24364c6890c921725a448548ff92e223fa47ac98511e902764b0809c91e3258447848ef92be23ba01fc02d007d00d64ab80349157008c45549498062376a49bc2cb126d0156016805480a300b40284053805a014a025c0a100950136050804c809700dc025404d806e013204ec9590139006600c809c802f005c04e4015802a0272010c9df0041250e4e380209283270c010493993760082498c9e7004124be4e78020925b278c010492b93b60082494c9bf0041249e4d98020923f26ac010490f93ae0082486c9d30041242e4d7802091ff26dc01048f593960082478c9a7004123be4d280208127024c010409181220082022c0450041010e0218020807f00fc0104035806a0082455c9550041025604a80208083010401040679156019a006c8ab001921964558864811323fc044486391fe218a412c91f1049202648f8808900b247c40248d5923e2352466c91f1199200e498880290d724c443548479262211a41fc931107d2076498881c8dc3250c37048cb9286232a43cc94310f120f64a1883c90db250443648439282210a41bc939106d081649c820491d7252449440bb929202ea46cc94911e1227e4a4889e9067254441948b592a223ba151c8b5054520a645a8828914722d44514853916a214a43fc90b11e9219e48588ea8f4f24bc3d34839925a1e9a41bc92b0f4d20ce49387a68dc324343704831921e1b822c1c8d90b050a8e43f82a2840b219c10240bb906e02ea414c839017502264198088904b20c404440679052019a411c82300cd20264128066801b20240064805900a0032401c803001937f6388871914ba08ac38b8c3515712cf601d8b3c9bef1ecc57b4bcd81562f32633c7e518cd1fee01487fa9bdb0e0c6ff4de5870637b263cc7e718f10cee1a7833a820f00e408342ed814a0bb2175c0a505d5075605181d483b3028c0ec41d78146075a06bc02701ad086e014821a848300ec12044a3807a128a252c03d094911e6015847888ef00ac23b404b804a012a2abc0a70aad0136012804c81ab009c06a4ddb854e37da6ebc375079924de05689369bab0dc46ed4da3815e368a638c03318e112fe02284be896f011425b44bb808a12ea25ec045097912e602284b880ab00fc02a456b815e15aa2b7c0af0add15b6057856c81db00bc07640f1805e03c2077c02f01dd03ce01780f2860302b418042ff815a0bfa0f6c0ab03d907ce05581f280a300fc0284053807e014a0f7c0ab03dd04460208110822b010408a41138082044a126c0430499092e021824a822f010408b448d8066123207ac02f01e90c0e056830283e302ac0f8424f8086093a248c0330921123e019848e892700cc2494233806208ca118c031046108be018822e9b8b02ac6ea4dc1805e37f2687c5111a1d320e0198c82972f087c11382948ff71b5c36e86df001a086c3fd894110d124de15283028d6f074c1af8428873f0e7c35b8433126e0bf44e18a030826105404e83f91b8a1eb45cb8dc1157d37166eb8e50873f24dc17e86b71386280c2098415013a0fe41cf8ac70f5a2e5c55f8dc51b831e7c2b08dc09b8b0e7c56387ad157e1adc49b83f90fde370660d8ac2873f1adc6eb8acd126e270c5018413082a02746e28dc1073d3786027814a9b8b1adc49b89c31406104c20a809d0fde0e7e56183f90faa1d9c1cf8ac8926f37146eb8acd0d6e280c4be8937159e0f5c3e78b230f5a2afc6e88ac30ca237763a58ac89ba30fe460d49379bae2b3456586b71386280c2098415013a0fe449b4dc59596375c56686b71386280c2098415013a0fe46ee8ac30fce2b3c49bcdd10f5a2afc38e8ac51b8a1ecc49b893912961f043eb86170cca19d45608ac909ee18326eec6b707f237443d68c1b157d375e35b89c31406104c1fc897d06fe1ea43d58abf1bae0bf43f587bd18362b0c2f585e700a609e413d8207049d375e3d48dd1958e1adc56587691b9b0fe43ea4dc38da21b2c0f585f49b830bf46e08a0312fa37426e0c3d503d2113a6d6c1e5089d0e7e1fc8c1b0fae2afc334839e9a57151c29c879e98af1c8c5554b938e3a2b12449c71715550e7e56084f717fe0e7c39c4851809e1382415c4f70a911b1e1a68b7e8d6f1b1c555882b158e1adc3d48acd0e523772415ca0312fa1c4c38b870d15962b3456282fd06fe1fac69546c78d8e1adc3d48acd10563784562482b8d8e21441e98a0312fa0f5403c86b7090e20ac38086f10a3209b426e482b8d8e1ea44498b9310a20f445348acd069e0f4c501897d07aa01e462b86c7112637342b1882b0962173c26d48518d8e1ea46d686b71bca21426d6ca030d8e315c35b89c3088e11241788dad03c602743bf8ac89b5b37043634c579b5a10f46eb8acd087e315c5e38dc29bc31c746eecde5159536b636386b71bca36b2415c82b146536b63638dd7159a2b2c38e8ac50d6e270c501897d1bba1f9c4288e3d05e20bdc6f083a31b5a08847134de19b5a3782428cacd15961c745628dc50d8e224c1be8371146621445344dad8e8e1ccc3a2877f1b5a0e9a71ecdd7159a371436388931bb6)) (q (ReplayFast.packedGroup 6 0xc40198c689bff0e046ff4f1d8f52264278dc7a9160d3c663248f1792ea2d2c5514f0f9e1e3c563368f138f562942788c0d10d6e30fc1914f0f9e0e3c367418a4a9e0f25a44f78f069e1715c42da4f098ae220da783ce8914b53c0618383b71b77034c1914cb5800a32d46dd8f009e0b06dc2254f03803200540214f01962e29844f1866d1d6f3adc56f4eff864605cc1ca4ed990aa21e414083971d8b02cc0aa4ebf90f22ce275bc7191bbb1eb458542e1926a24fc444889f102a0b826ddcdbb12fa280c76c866516c237745b342e1860e0ff41d782e09b773adc32187cf056e2fd41c78e630cca36ec307860d00da023c5118b190e4a169450987431a1d398e75b864317ea0e3c3eb83fd1cc63afc3928ec5174a3192762c64317ea3b12731c6430f9e0adc5fa89fb07e22d840c481930c26169429f8d0f0e861cf47318a9e9d6f190c5fa89ef16c2199475b4cb5800a32d477ec9e31df719b477bc7ab15bd32d665a8ef69df30b0c60e42e186460e5421386b7085202cc0b882e101ae20fc4174ef79db23b7633687ab157d3b360598ecc9db325f45018e83152e2b24744cea30c922d2a65ac38f1b221eac65a4d918c861f3c15b8bf51b7636443a1875700f206240c986130b4a376e29f8d0e996b190c3e782b7071e01a450383f1196a306a6c8c6430f9e0adc5fa8dbb1b22064c03c85150c2602fc6ed4d91856e190c5fa85a10b4a178428e848f00f211946c840059d1200145238a7b0f5629e43928ed914e100160028af91dba3b6e57b8a550e4a3b2676d8aee98ff1b7436f8b3a919b2bc43b48af4800b3b247448c7f1dee001433488cc9ddb18ac31388209dbf0d94706c3071dbd001663f83651c1a1ecc49a893d12120014466c7251dda2b8a002c7d707fa102c2068eb311b22ee42b9861907223a142ff858d0b1e1a8c00280830a0e034c4664e0d98fe2b3c706872515893bde77c89e29deb1da45a34ca9842208546544ef397ca26aa1c8c6190ae60c1c1b180d116aa236c47188b5112218041c883229dcf0d8c5dfc0d1177e2d5273fced715c532ce2ba85770ff931fe1838a61149e294c3d58a5f18fe295c3a18a5a98ff19a43eb83fd1496102c20683f90ae626b44b389ed1cfe32cc63f4ec99d123b9c7648a5515de1eac3928af68b0316044014ec99dce3a2477b8ec90e4a2c0c509898d15c62bf43348eb11d062a7a764cec90f562c02764cef91d061c843938ef51d921eac7794ef98cd21eac5754ef79dce3a2452b87ab14be1c2c3d68a589deb1eac58b4ef38b92365c5118aa719022c4a778ca1513aa2d5a777c72f15653b9e77389e30cd23bb676b8aec9dd715fc4754ee983aa1aa2773cedb15f13b962a886a084b7325c12d84269dc71bc415a822e9da3297c7688b129dc30ba42134ec99d922a5276fc3b5042a0c8276ec7ab1d113b6e3a18af296d32da44994ed98e8629d276bc74315cd3b5606886190b1d3b4e7418a9c9da30ba41ae84269d9f0e043de4ecd82aa035c41f88569d97102419f4ec9956e25e44ff8eb09d8f039c2d34ec594263ac457e4ec3881a102c5ab4ec186ca1eca75fc99d14463ac45874ebd861a20da75dca651d730ff460d4eb78fae0ff45258eb114b53ad641f88229d67029c05186a69d633a8c32b8b4a9d5f0c144754ead9416006400a801711e93aae3928a5892a30ba44a84ea988f2003445e4ea188be14942c7858d0196130c2848ea09d4f0c344754ea5860e23aa740ce8102a514ae36b86db0a553a8e3e783eb16953a8623c88b7117e1ff436f84a49d3f211c4174e9d8f52296274cc6db0db21b5c01e858d199211cc0658e989d3707544048860919b075427388cd10c114ae01e852b1d33129400688c29d2f189c74ac4750b193a4e3878b089cfb39f45234e918dae23aa747c72514a13a36571872514a533be0688cee9d1729243928a889d1339c44f14e8790b60752742c5730c321a84351805f104a21840ea817102f218042c78d8111e53a0e1fe87d69d03215459c4c7f8c3225a44f7871d14ba31fc4838d81106e1b942c64c7f8d46071c63f84489cff186449a893d1772236447589090b1e18042ff86d90db61a840598523167539f63928a709cf7232c2734e798d4630ec3138b569cef39dc1b58361148d39de525836514c939d661687b31ce70d641a78a4693570ebc4d54e719cda2b84737c67515a539b6334866d15a139ae186833c9cd32bdc30e8aea9ccf14e42a184e09ccb0fec1d984269cc7292c3908aa49cc30a446df4e5f93362bdc4f08a211626290c35186a1039e072c72ec5530a9e2d5a72dc5b5020228fa72cc0eb07ca0cba72bc1010b7139561ad83591451394e16a82d9041939464f18a909c9f026c29f873912b20a4a725c5430a7e11a2721c1c102293906579861d15cd38f64f189e69bb706f40b449e7922a29f24f1c4090fad277e2a3878513b7025c34a4691806200bc198468f8d22026434749d78382045a4e9c7210e562c0202ac0a900a9273e0808a369397168c0ca859c8c0f1aac3208606938f23d430e892e9387119424089be936f006c4db45af8b5e0d024dfc9590ec9255610489549377085c5d046078c0e19144ac8078936f038c4d9c331065e0acc11849af89f213c4303848f0b3926ae183835d042e0c824d3c3fb06a2109a4d2c483134313e423449598556) (ReplayFast.packedGroup 6 0x17e400284091eee3dec7bc87d69eff0d345144f7d802e242a7bcc66d14a239cc7bc4f7b8fae3bfc4d689ed060e0ee433986711ed2252c4a2888b17620c8c1ca83930faa02cc77c4f798f56297a7bbc34b1ee13dd600b892c9ee33bfc7b84f738f56281277fc30707723bfa7b8c5f9060e0ee47b4894b128a222c5d88d771c1a0c8c1ca83930faa1f5c10880b3058619cc43d4f6f8f66278277fce25129625144458bb11dfd3b7676e87d69edb389459a80cc9ed719c4339830707723da44a5894511162ec4191839507261f540638ef89ed30ee43e14eb59d6a035a2c1c307077224d45f78889113e346c71283950fae18b433985829ecf253448486a29dcb18b47724f6583f20a641404f63816215f42da4e9b90423a6c59c4f618b96179451a4e9b8ce211b402f862d1d361a9a02ec027004a01740944f5f9db22ce27aec72f13f93d461fe840b081a3d427adc4890b393d661088b529eaf15f405b85b49ea31ecc49a88891c1a208459c86711ea13d56241859c8b070c1c7068323101202cc42c81548017001c00585829ea3241c42e8f5116713b7e5e48ede9ea719c47a8c05f03aa1a9a7a7c30707720b0c1c988a3129e1f0a101c30712962514445883717620e541c982030502018c10a815501960c9a798c3b9104a21643e18307129625144458bb11e620e527a4c0d3064d3cc61838f010646032c0aa4b6d8aee2db260cc67b18313bf629985b2980719ec629446d8ce23cc2172cd3908da2ce2002c00505ca29ec77e8a7918063d227a6ca770ed229ca7a5c7a914e53d265378f438fae3c8e33687ab14d53bf653d8a471dfa1c947914f3f81620cfa791c9f30fae19947914efd94f6300e1fe8c0314c9398e69c8b391dda398c79c8bd09cc7033c064846d903e11b43ff4cb58db61b643ff4c0393e625b47448a74910319b478542e5800a0e3c4408af91312283c1728ac30c8636445b086651cc50b9652a8a0d130e27342fc8c03153a05c44d58ec882e30d741d783fd060e221c447888917622f04457839507261f543eb8429084e06a4161853502e20b9469c8b391016216c40f88551202075c0aa867f01a215f4664850d0b21300e50789891d122bca440c005196a300c53088811dfa291279dceed16aa3ce62ba85770ffd3bf677e80d106c628944f283070bf2351c49a8889064a102418f4f3384160a4a440ca610696220277bcc1b1ded22062fc8a6111023bf677e8b16910328944f287b3126a22244408aa907fa3c6e18f8c969103267c512841f13ca04644408f0f8f6624d44448e0d1e0224f44848211063e3c6c206840b0fa21542601ccb518060012783c3af1e21300e7878c031e66297c7838e769e67300c787836506ba2a9c511899d1e4f3c9c73ccb4b161d3086239859098073c3c2fc8c21083e3c1c7a18f3b0e4a3cfc79c888188120bb22a8cf3303aa39e2176c3070f6624d4444832501a2032c7068f01175a24f4484893b1806227c3ea87d70ce619c47a48cb11a722ce440c885b1102207c42a8eed03aa055435483990aa2154c0fe804b05da09727a4c2bf05860b1c12e839902aa1cbc42b881d00953cee2048f3a9e8f09fc1cb4f3b98363cec56e870f1e8b1eb45844f43883e0c1c2fc8029042e084410a8f3b0f6624d449e8bb9111224247808f3f1e723c6c18f87d1081a102c73c8f3303aa0344658805f18a61a843138ca9104e3d06475859108b220c2658c7b3126a2ee46584f3992ae268c63289d0863f1ecc3eb86710ce61f5449a88891e02227c5dc821100520c1c79c889f17720854108821700520c1c3138eed1952209c59c88eb0ee20b0c418845907260c7c2c84f3f92be027c6328a109e733cd479c85750b1a3cf622c88ea9e7320144018859105e055479c4f3b933a288c6328b009e730b0c1cc4f379a722ce440f8eed08ea165278dc7b3126a22247808bb90fa61f543398671081632c669c882f1672207c776846d1e6a200a610cf0f1e3630843328cb1154e27ec3928f229e6b15dc0658bd088db15d4236858c99630c1c1fe83af1e2217e47878f1b0faa308433686710ce632c46bb8891127e3cd2658c5f91e1e3c6c61086730ce219b41fe87d5060e0ebc7888cb11e6b1ecc78cc30713c2288478c8887169a2ec419f8e9f016e0e5278cc3071e020c8c0658f18996324cc49f8b4d102a32c278cc9e114423a7c78c88949d3f0cfc7108e9f020d3c6644f83951df20e4a610c3070fae103420583fd154e27ec4fc89b912e61ecc49a893d111224247808e0d1cf23ccc0ea80d106463c646104f3390b6217469c8eed1e63017c3504f1b860e17e44f689ad14be292c1fe83af0f661f543eb89350ce619c4444889f1e020c8c1ca839301963be2787cf0f06963c6a797c4c30d4d3ca63d58ad89e373c3c79789e30cda359c7928f2918ce1c3c3908f1a9e5f3c3c5a38f31060e0e3c7978f330cca19b43e88f35114222c479b87cf075a0e540a7860e9e6f3c8c3248f17075e1c3c79b8f1d18953cde21382e91e553cd64458d77075a0ebc78c87ce9e670e3c71e4f31842e3ca410b838f13c619947918f2f80d201ac68283f10f9d3c8e7908f230eb22d9c5b04f239e422d843248f229e5b1da45504f2b8f562b6a794cf211e522e945094f299e4e31947914f278c92318a792c7ab13013c8e5a58afc9e4326343a189949e3f)))) (q (q (ReplayFast.packedGroup 6 0x2fd433686710ce60c1c17289ef12ce26b47398a5114521ecc2e68935126624f42d0859d113e2d344848b471c4236f40738511104a0ebc1db83b500f221843aa8ee914b90b9618383651d8224cc5a682e5072f00e401d834085cb0d94760893511122ebc49e890912662d3444f8edf0cda19c43398585060e0b8420487d5072a0e641db82c3104a218477482e50fca1cf455142e595b639ac3d6823b160d018e0318edb15f1020e3958af481030c1c19183950726032c0d48ef880c70c1c00282e501021f5c3e9840d08160ff40318a6113da26b45298a5f149e292c2b986190fca29743b58f99119615441b38d0280c71f5c1fe840b081a1f4c1cb836300c62b3c4bd8a0113822b345608a971a8e1f9476f8935127a2b2c44489090ed60c7c7cc88211cba186c35040638fae0e440318aeb0c56189c04143978fae0ff41cb8acf1e1e2b321cbc7d7072e18643158627130627245048aeb06ca3b046168f50872f1f5c1fe840b081a1f4c1838397162e2bac4f08a21154e1f94589876b1f3232a646585518ae63a1448389051b0220dc46c858d0bfe11646ab43979d82154413fc93d12123aca040c6690ce619c44c189c91412294c5768ac115d6020476f8ec11f4209fc49e840b07fa3e64484882515363bb443087e503aa2ba472e86a885cb0014172839713c5020e06883630fae102c20683071a8e3b7c49a893d177222244848baf064a3acc10b82111cc6209c0418c5319523d0270dc3b71c350e5e30b83070cca0e5c52f8a4f0c1e053c4d6896713da19c433984090faa203c73a88a0901f0e641ca829b05863bb459c43978ce219cc1cb8363101e2b3c50089c1159a3b041708f0f952e1f9461bc72b1595203e1b1869b01a2203c0508a21025a30dc760480f86c619c433986650c2e17e41838081162e266c4f0860f029e3e7c3ea8f07154e1f94589876d16723bb41da880f1c190e5e33886730cca185c18383971402270456683651dbe3b0449a89330c1e227c5a6814f193710245a38e6b1c420e6411b8ba8872f1a6c2fc8397014a288451283651d82102449f8815085627e43f2872b14390e5e33686710ce60e5c58b899b13c210241a58b471e320ebc1da8aa71dda1f9459c876d16250b9600289e3060e19cc338866d05ca27b44b389ad14be293c73987b308122d1c79a893512662ee44448b4d1d3e39ac71080d116aa2ce419281f71e710b9633886730bf20c1c64d836305ca28044e08acd1a8e3b7c2048b47126a24cc444889f169a0c7c19f8e6b1c4203e411b8b3910aa21e40aa8f9c85cb0d8c33886730bf20c1c0688fa301022c5c4cd89e108120b945a340818ce219cc731840b0101326e33686710ce60c1c64d8a0113822b3472fc36508122d1c3d98935126622245a68e9f067e39ac7108007001202c405c823b16720c9447582170dc1326e787866d0ce219cc2fc8307072e2c5c4cd89e108120d2c5a38f19075e0edc1da8aa70fca2c4c3b68d391cba216c0ea86a9120e360444b8b6d1d3d0e5e1838ec112662d34204827f05db00e401d834484ff0d94760893511122ebc78d82ec80c70d8c3eb83fd081610343e9830701a23e8c64d8b171336278455387e516261dac7cc88551cbe0ed410a8e0d1dce221c2bb8f39176209fc1cb806302a9397e4f0899b06c603447d181191cbe241c6c0888b1e763d1e108832499370d8c0688fa31a8e398c49e890908d90c7e18383b719350b967838aa70fca2c4c3b6831f1b02222c5b68e0d1e020c9410882e49e0f0c1c783431f8cca17e41b180d11f4602044cd899d1446278445086730ce22ce47a38769161e0c7c0b78b4a863f2c3c4f0836301a23e8c59c88a1133617e4183831f064a223c5e08f371f4b1d0c580431f90f22154183821704220a0479c8f3b0732236c0aa883300121b82040c0d106c619c433983071a8e398c49a808111120c7c1924fa3814e028c05086a9025a213c4834f47860e0a5c1da821516ce3b9c3078f39029e3d1a731c0d106c60c1c6a38edf126a24f45dc8889183e2ebc19282111cc600e401b81288aa31f5c1fe840b081a0d9476f8fa11d8224d449e888912122ebc2a886a30d4227944dc81d50fca21744ee855310413c3e05380a3144231063548c411d810bb61b28f0f05d93e861b287b3171a3c0276fc3651dbd3ba672e8ee89f3f1f445a34f9d85020e621ddc3bb0f853e66206840b16713d0e204830d06ae2dfa002c0051f323d0c5374ecb861a3b2a7cdc3fd1f253e660028f949f2f178c7ad4f9594f229bc4f18a470cda29ac73984090f6624cc5a68e6b04763e327c9c3b31f23074c2144f8f93e6005400c8017124d3d0e2048f429f1b1eb45394c1d8e3229ca002cc1d1f1a0d2c0024e118c523842002cc1d000a3e3652a8a531f0f10245f34005983a00142048f871f171f5c7c4c7ab1ce13e1e57b87d70b071c6473887ad15e1001660e800508122f9c4c18a090b061ecc5758be718361eac5684e879d6611b43518d3902f23a1a7c2cf6d018e19a423686a1167220843ff85050afe17fa7c1c19102993e0628286a09eef14bc2308b3a834b069405b81549e9f2f1c68d4c1d8bf200147bb8a5508120d2c47bca0d139a0c1c1dc8f69129625144458bb106460e543ea87d7184a05cc0598f4f0352307231ac635101223da7bdcbc71ed13de65e483229eef) (q (ReplayFast.packedGroup 6 0x18bc1dec3bd0f89203e0318a77101e3d127a5c8fd1b023c2c08d8cc89e9311ac667492392461dca407ca470e2a3d2a058c30d067e3a7c2bb80b1016e203c5e84f4580c63e527a0c23b1cd53cee2ce8f1b88ca14442474f198c1e3c5617285a49e1f3d9c68d4f078c2e168277fc81d10453bee2b9858c9df3125c5e94ef789123b762e4859c9db702c40834b87841e2e1a72ec5cd0b41310632185a091ef17242d043919882075a031c0c7000a018c1c88af914aa10241a587d711ee17e47c44db591160c8a5d1c40b081a39721c8ca55141a2734183838f0fc21f7454e83fd075e0d746da88b1115e222c44f8e0d1aee0e541c987d705db30943ea821103520b0c5d440c7818e018c2048c1b1e25031e1c88063018e10245f383b9060e1f5c33986710cda3b743148d1b1296225c3ea82ed1ee6080e183894517620e4c16183951296222c5d18089104a2ce443e8859040615dc79c815504223d2259acb351a353b661b18c869d9b2cd41914e5d9db23e62063c39107720c1c2c280c713c619a433984091cba0d2c77f8f69129625144458bb106463b341ca4e5d9ed20c1c1b18f6d0cd2253c40a8f9313f226e47b54bd38af616ca063c063072200144f1866d0ce619a41dc8307018e10241a58f691dfe252c4a2888b112e2ec4191833f072a02cc0838bd303492e8e0138029064d031e33986690fd60ee418383631eda39742048f69129625144458bb106462e8470683950726031c108815510b22e8c3ea876d0501397618383631eda19a44ee8a1d08123daa6eecd1b1a5a1a8264ac0a71cb91b861af8f068723018c1c88f15072200140318a610fc23c321c8c063000a1b841c88c9515523bec7414ca98ae216ca64ac9e30cda2b7c3f58b1508121f543b48ddc87230c1c3f087dd1db632541c883fd075e0d741748427116222bc445889f064635dc70683950fae1f546128173042206a4334876d139228247af4391952e2a6c30c8669137227e418387d70fa6103420583910ed632a459c4ee99e7223aa22fc45f09493b6e2fc83071dd2278c339866d1db60ff41d7835d05d21f54213876d116222bc445889f1c1a0c8c6bb8395072602cc0b9821110f53ba655283fd18363caa76dc7ab15311b863708edb1f0e2bb2481c8b512053b7e3d68ade9db7018c76d83fd1f153b6e00280630fc20e3c54d8e878cd238f264acae919822a9258cc72d15291b8603184091dee1024031838f0dc2190c5fa87d7183619947b0860d0c1e16842ce851105ca039c06e8b1902d201ac04c8b4b1a1d1b86321800500c61f743f086e11d0e2a92370c6430dc21f5c0a78c949d0f1cb43908a95153e3a162f08f5a9cd314f427e4e1b9c361832031c00500c61efc3fa8edb14be0d2c51089e113362bdc52f841f07720c1c7428aeb1cd219a45f38d1b081a102c4a58945129a222c45a890917420c8c70682111f0a3a1a76dce731ef6018a75bc6291e9d3a162048f709ceb067c19f4e63875e1ada64dc71114b1096e1d7825a8b071554685817d0d4d15463968aba85c310245bf406380c60b8457c8a5515ee278c73185831472295457c85f9193617342a84c9b8cca2be4321860f029e29541b28a0d139a0c1c569867d0cf63b7c76089351266227c5a68c9a9cc7199457b858302322bdc321860f05ca16943928aef0912397e3978ab09c8b139c30242e185c2278a70dc1bd0c25355e0ea8c41904a218241ec6a70a161a8a172c187017e03b213fc27f0f650b860318005071e1994334866d05c22c5c5758add0c86183c0a784090faa0b943708aa70fca2c4c3b48f448dc30c1c1d786b7072a0e5e44f88ae85cb19a4575866d15ba199452185cd072d0b8633682e11d6e2982170c2e506ce1ecc49a889f0cda19a43328063060e00141c782e114a6294432183970c1e17240a78a4d107a0e541d786e0907b0ff4370ca4b0fca1ca452e42e185ca0d9c3d989350ce219cc33480630b0a001476f84090faa1b844e48a0905c22a6c3f2872b15d11b8644f866d0cca0c1c1c78643072e183c0a78399072a0ebc3708a050b923d72370c2c30cca190c306860f17ea19b433886730dc227145038b3910f22b6414084f9169607d40af89428dc31724395872f152a1f9455c45518cca1c642a88e710c371eb45724551871e0e5e3218bf50b3a1684307860d030e02fc0b484650a220264045855085cb19c43398063060e001417289e5144a29843f883651d821e244998b4d08122d1c710833d011208ec72242e585ca185c33686710ce619a418383971ce227245048a53146e17341b28ec10b4224d44998409168e03144448b4d1d3e0cfc19e83251c42001c00480b90476085c59c86e111d50e5e30b866d0cca0c1c1c7860f0c1a186c1b28ec1072e24d44f48a05111217342ce85a10a22031458c8325042e1d64508461b8cca183c3068bf50cda0e3c4f78a51145217342ce85a108ca144407380dd02d202642a8cb4b09f90e5e18383651d8224cc5a6839706ca3b0449a88890aa2227c76f86650c2e183c0a786710ce6161418384090faa0e641618b39107a21e414080070422035c1924551860e386a172c66d0ce219cc3348307000a154417289c91cbe294a172c66d05ca298456f83651d8224cc5a684091cd608ec6ee42e58aa21994321860f0c1a053c1724551814e028c62089ec85cb) (ReplayFast.packedGroup 6 0x15a42704fd188c612fa7e7c5690da93f363358e569f97062c1d44fc985560ea27e3c33f16e32dc444a4fc5874a0eac15483f69f870e9415483aa9f830ecc4a84fbf874a0ea41698e269ae3100c1828d7116893ef619f8fa5080234e27ddc7a3064126be610863905ca183c4d786129f7306dc0f64fb784561d1c3a2832d0662064c03c492f941e005c00a892e9f6b1b6c184883696a3084c5a84fb387921f0a7d8c6db061223aa7d3c03d10423e9a7d7cb4d10660cfc19e86dd01f203f459e4fad86462ef42c74fab86e60f327d4c1b902213e9e29881af16713e9619f82c50681125e2bd84970b6d30262d085a3032e30225cfce59173d3e7e02784de9ec3121476e4f5f802e00640204f3183d60532789c67718a52fde2b08bf69e1b19d456a4c4f9066313a770c5670da93b0e2b986009d8307ac22442998fc61f3a0b8c1710406297420482989d3b03446a38b8d06450a6614c8a5f0faa1da474e4299935a27b41dc83070fae3c9c6128f69129625144458bb107260e540d4882f10d639cc38e832103f20a6410d4e79894a16da176c71d14ad08462b885b519c21eca101c1710406278c176840906960842706c3b91bcd084610887150f522852108c3b9060e30947b4894b128a222c44b8bb1174238341c983951e4e08440d4828110fa022401c833e9753034409442ed93c610241a58a1d13ba0ee41838f69129625144458bb1174238341764ba38256154642988ec86c71b7441b420382e20ee403189e31cf21cac4cd89e114422ea42a88ec117460d8c52185d30bbe2b74566867d0cf63b0c10187d49d87346c1dd86330c623c32760c72b144227844cd83b9060e19d47898add1296174c2e3888b14863b645664ba38e56154451089e11ed225147618ee08aa33b045d18363148617a42a84ec18cea2b742e78550974728844f083b9060e3da44a5894511162ec45d083231c1a08447608acd1db23c0452185d315ba19ec5d14ee19d822b325d4c34b081239e43958a2113c2266c1dc83071dc219dc33c8f13129625144458bb1174238341c98f2704222ea2789c6790cee346c1dd86230c4a3c364108f2716713b8673c872b144227841dc830715d63da44a5894511163b0c1918acd018a3082761c3b9060e2ec41ca8f27184a06a47984ec18bb6154273cc3b9162638ec7604da98c4618947614a0b928a22d42ff425b9146253a0b8c063071e096c0b88a6113de25a43ef8e790cca282c2e885e714a219d4529863d1b523a8c52d4d77978220e2505c6650fbe0e3c6bb8a0b14a619d47894ebf83d61b3a73ccd771e19321e1af8c869aef1f7c4b489ef1ee2296a4c2c571149d05c612d830700c6278c4c2817113ca289458a8aa907fa0ebc1ae8f6082e31994183838f0fbe05c46bb85eb0bba17442f38da91cf22a6455f8a35075e0d7475f8c3f1db136a631e87cf1b520adc1f88189031e184436885370ad935de0b887df0cca0e3c505834b1aee22244578f9f1d7f0ff47704d779ebe19e433b8e0d060e1ea47cf83fd075e3b846bb88af0422227c1c98f270faa1da414089d5142a3afa7cfc7a91dea2a827afca9b07fa1ea4768c87715c939e6183867d0cf619d454d89c914120ff41d7835d1dc222c4457888b113e35dc1918e0d072a3c9c10881731ebd05c6183869913ba265c50e8aa5075e39e42f585dd0ba229045658adb1db219d40b84e798fbe19941c78a0b15d219d47954a0b8c7a1b3c3e7818f056e0fc24c2c98514162c52636cfa71671308631c85a094171ea477a8b0a930b1fb433286991f3e39e42e8898518da26047b88ad8930b3b4473c85e70bba17ac3f686650cea282c4c283631f5126167d28985111e2f046108fa9947e25947b84c219f523dc44be8c2112f13ea65648ab7184315c40688c209da31d0c73c85d115b21fb47684e798fda39e47d44835906a19fa7d4c6ab1f5126167d28985042e0eb46bb4fa98e423e927d3ccb5106526164c28cc515cd26167b887cf0c7a26127d2c98d1ee22bf273cc7430fda1aac73c86751e513e7e3f68f9e9f47119c29e84b69f43194c3e745398d9e1b5429c856c9f3f287c4cc8f711619096e12d8a6114be297452d871d0e86295a7b8cea30ca62d2a7b3c0c50b213d867b08ee084b7096c7b34f2788161db43ea4ed18cca19d473c8a0b815602bc505863d0da139e63a18ae7132a3192355c6ab1f3d31e6017803312fa19342d346ab815602bc35586d4901f19342d0425b98f2096c4074c799da2018c4f186651ee21cac4ce8a23162e3c9c56e85cf18f239e2793ca23133a19d47938aea9f3f02ac05786d29f3b31e400789850c7a3db430781e302d13e563848ac69f0b00f401c85b69ee319945898b15143e26647b88adb0b9e31e43928bfb15fd3dce57f870f160d3dc64cc8a1f0cea2ba4632872515fd3db631e86810d9d3dae0f1844a9ecf3d9c39585509ecf2c4c7a2c72f15713b460318f450fe6096e12d84091ece2224457872b1da13d9e12d872b154e2c3c4d58fa49ec322c4457888b113e38346bb82ed872a0bb41c94ee1875e3b8212dcb13154a0ff47608b1306ca24d449f8889102a096a7a2c7e7101d3c8e2ed86391eb53b4655383af1da1096e589825b1549203e58b872b1629018e002806314de3d144078f230fd63d767418a6486d30da47cd4f5187763d3c703881e9e9f))) (q (q (ReplayFast.packedGroup 6 0x2fce41c87a7178222442c886eb064925c6019802f2031258633487d70c020fe40a783a485830f3c40488a6818f1f945f9400592e20b04002896112ca004c008800f125a24c48208927069e031c058898917c2308a635c033005a403c6354c2383d6004400780132082249c1a78409061a00bc016833f01ee050c819837d1fe102c6204895f12ae008c3d989351266227c5a68c1b20721f5461280b0818f004400780132082249c1a78409061a00bc016894118462624063837d17c20cfc07b81490b9a306c4c04c23801e004c00889410bbe31e24b0c0130022003c4988c23128225844c48f318c9a2fd2774c6751132219c66c4c23801e004400989312082004c008800f125a249c019803118d203441ad8409061a257c4ab80231a8e24d44998889169a0c944f187d5184a0cfc19e81f7035a388407c8b39196a3ba24b0c033005e004c008800f13c619a482b4005801e004400982c1126225c43f09041124e3cc44c4800512c20d347f7894318462504792c5cb1b2d308e1a6866908120c344af8957004618642b98b55177e236c5a688b510661f6c19f85ff03f6388407e80f91eed2586007801100260b044988f31131200143348971061a25947928c230af217b48234005801e004400982c112623cc44c49041124e1f844b8830d12c223d46c8897d000a0d341a589651e4a25a433685711bda411a002c00f0022004c16089310fc23cc44c4896111ea36444be9041124e25c4186903d000a03444b28f250bda19b42b8904792f200cc0098011001e00c43d486f1121e263424d903f8dae339281ec011001e004c16089310fc23cc44c48c23123e3e747f7c97108120c343368fee984700bc016800f07021eac0a6814903be045a002c7e10022003c0099041124e0c3481e89651e4a17b42b88979000a22545dc88890b1e308c191400593120e043f0904108120c340168031067e0cf407b8235208e40fc21d8271000940fe2b8866d0fc21f3c30b8cc911b6254c6468f1ca07b1f84008800f002641044938409061a40fc19183ad0f9e185c8278b55207a236a827c0130022003c2b88f9ca07f0044007801308120c34443903d969a0cfc0808f9d8f56250a798c011001e004c82089270fc225c4204830d209e3f1c7ce8f310ba217ac81e8981123e23d408080d1198a0cfc1d68b709e63004400780132082249c7e3904f0fc23cc448f80d1207e20e44198bc1110e0c8c1d690350f9d40fe008800f002624ac3a1898d0dae3c7281ec97108120c340098011001e17442f58981123e19d47f74f3187023cc27cecfc70fc2004c008800f0ae215cc4a188f50ba21a047ce4fc78026004400789410bba31e2160c97105823f1c4b6903f207a267281fcfc712da40fc204830d12be255c3d9893512662fbc44f8b4d0faa278c612833f067a38840d6808910fa416282dc6310f8141661868409077600bc0098011001e00c4198833306e20eb44858393046e0a027e3c0130022003c8278fc71ef624b27e3d04f0772102418680130022003c82c85d10bba17ac4c0897d123e04040688fc6a0b31fb420487bd00260044007837f0702247c0098011001e242c8278317061a00cc3d5898102023b8c19f898d112a22244dd4f31805e00b4798504f805e00b41a3834d069e25944ce85eb1e610b064b884090026004400789890582249c60d8943209e1eac4ce504fa07e413a160c97108120c344af8957005e004c0088023001e00c481e8331066624b41a383ad0f6624d44998bef113e2d343e28f4f07760e4c70f8c25067a18b440f82c11a713ade1a78eb6813b0a3c04e4f0f838e3c3a492c101124a336282bd01911e940068008898a0ab10c4367504f8d322f1c8275053a0960082828c1050b69413e4c480130022003c75b8d1b209b250430b8bf4a09700cc018871d18d14126487803300621c2c6345047805e00b41c08142a07b00bc018903ca08b20cc499504387ae0e8a820c02f00620f9c199503f868e0d3c348896ca07b0dd4198503b87a20e8a81cc40d1c3940de1b38e9ca06b004c008800f0c2e18f447a85730b1d31363b58c4ca06700bc01681eb0bd20512818c7e7198940be215817b084d142e284850b199d40b6815842902fa05e4664502b830605fc664502984ea25a2813c76b0ce21f4a812c7670fb1305e33d8c16a047257c01185710202336419f8fa51f4e16da810cb39203f103c71087d4a03b004c008800f0c2e18a480dcbf51281406632185a4a02f100c19e50158e4a242a2c5c58b0649404e3d9892c932b1cec4ca5011805a00c4805500f8ad2138a806c1c3037a0e9a805c2fd04f5402636c86db0ff9401e39e8994a00b1c84485500385d2269a800c867194d33362b880d1199a33627ffc37b12c93ff60a68149036607c240bc571102d3fee0e98bcb19213fe647588e719b12d4e23a846f16a53fde41989449feb18640e386a29fe714fc3094ff198d6242a7f7c961002600440078101067e22644338cd91e1615e44a08d9111e93fb63368e3c9fd7171c2d04df38e8e37ca7f4c23b0dba0d0408188029fcf0dec7f2c0e9065d3f8e03a80730ec53f861d683329fbf127c2508b3a9fbb0fb41f780788847236c4718b4d10a60cfc21181269fb7226c3d34fd99b22190c3e78fd787be0f8428e80789dab15cc76a4fd58ae2034447085909fa7) (ReplayFast.packedGroup 6 0x30aa4abc5cd0b4501be038896500260044007806f1b2e2502011c00512ea100c01989890b5201c41a48e1f0faa3094792800512ea0d244998b4d060a388449a8889080600cc4c4807112be255c0118e9f1672032c77683bf064501be0028975080600cc4c4807112ca0c141a4895f12ae004c0088023001e01bc2ec8f25125a1ecc499893f169a205470f87d70faa309434d8e2108522ce41df8eec80df003c0088013000a25d4201803300de07c40388965060a0d24017802d028a03dc78e833e9e4b16a44b2830512be255c0098011001e176449687b31e6a24cc5a68e1f0faa3c866128e9e9b2f17346cb486b90d6086a78ec89b127e1eac8094033801e004c008803312861eac3d69049125925c610088710481238616d841a8067004c008800f00e2259401985eb060a00144ba8349080625c44988f1111c20cf2788c8951b772fbc5a248e180260044007807112ca16a447083831b76242a1c3c88b112e2054190833d04a60e1a74ec6750fad25c600289750806004c008800f00e2259401985a90bd623841c1890b12e225f42b8830506921ea4487823b067a225447586d71e4136ee11d8f1c870f0f0c213403380e225940098011001e24b41c385e9006531a618283490802041419f4215842a3d624bcc3c11b7500ce4bc803300621c8c6344daf85be08d4016803104b240a2614c7b3185210a224cc67b093216ca1c3c317000a01c44b285a911c20e1c0098011001e24b4128897112fa15c42d4807112ca0c1400289750692257c4ab802f005a008c00787b3126a24cc49f8889169a254c40a8e9d028a03dc08b8daf1f4a0d042da85b703360eb42988323064220bc06581f710e23f7c1204e9d838e0c140028975069200b4018809d067a10ac11a82df04e936be2d48305000a25d41a480130022003c07b811703720cfc0df83fb074a23fa4b8c07112ca177c6cb48e1805e00b40078149029a108e0d9811680e323840078013002200144ba8349060a108c4968071126225c482649c788de200a038c00f0026004400289750692108c49680711312238430b89c7075a1f3c3f190529ab31f5c6128834938f0c140098011001e3a7480d48e1802600440078423125a00144ba834911c225f406889c711ea32962b98bd0938f01c44c4800f0022004c002897506920c14211892d11c225f44b889310c7a034408c806f19fe3a745e88935075e15c45dc88ff12861a04307816503da271c49485cf1eda1eb43f1890f17eb1c4401049c79ab23c824b8c3c31d3923860028975001e004c00880711312108c4968f3112621f265ec8c8880e3004c008800f084624b418b800502320e241828975069200b401881d31a8e24cc49e893f169a307c40a80711262027419e842b046a0b7c138890b04ae04b4068894112e22fd447a86171b5d0276002840312e901c60098011001e108c496800512ea351c49f8815126a22245f781d30d320c141a4831712be255c038806f00461efc1e180cd07ee0c8435b8ca507f20fec1ff840111fe0e8c1d287c90c5a271c4108165167202744954423800a25d42018422911f0f0c06886290646222c4a58c88884700144ba800f0022004c44789310786108c4c481d3060a0d247888429128222c4792889716fe2602447c0130022003c7ce800512ea108c4c4830500260044007888f128225c447a85790cce2de2447c101000a25d40e983050692257c01180d10ae2049c426884b177222245a6895319220c8c19f8fa51e1616dc313862b077e3e9a211c305000a25d41a480130022003c3d58981020240f43ef8fc701a2108c66688e10646131c3328617111e24a460f85e7024e071c36744238f56260481e8fc701a20404182800512ea0d248198423206940f63d5898102020c1400289750692004c008800f12620f0c81e85dd0bce25f44bc84c781a215c47ea8323110e223c4a98c1f098d40f60028975001e0044009893107861eac4c08305069200cc017903d0c2e23842d1894091c303444708c90a07b00144ba83c30f5626040808305069200cc01785a712fa03441918887169a100c19f50338026004400783ad078624c43ef87ce99a715cc648867519a54076473901197de2364807c7c5075a258264cc12919320d0278fc49b1c1100160028f1e931b1fac3de4005800a26744c68f1c9eef3b343e1498d8e122664387896906fe4042002c005005e00c44c6896d07a20cca4c6c0130022003c4c68c7992161c9478f4c2388220cfc0d687d6931b308c63c898d00090276290809c931b3ddc4bc872913320bf480787231319403e1a787b312662d341828071005a0044018873b04ea08d4701833d075a0fe41d182d10529401e20880fd067d3dde30b80130022003c7bb80211fe2401c1a78033005a004c008800f09be1254807894309621c44487500fa01e4074811c7b319c216da80ec0f7020240cc4b2500f806600bc0098011001e15c42cf8940a00f0d3c18280130022003c2f485cf0bb61ecc48f898112fa24cc74e86310c662d344a983c920453fc680e89889fdf38b41a04f778c2e0d3c1828033005e00b40098011001e00c417e901104ea0df411a891f0f6624cc5a683410202250c7bb89890c5225042e4859e9eef00cc01685690b9e138a63ccc23069e34da4cac9951319308e0098011001e24c482590071331)) (q (ReplayFast.packedGroup 6 0x284c2d480af015201b427084e3092a118c248907b0f6624d4499888912a616cc2dc87a501ee1f5c83f8e5713d541fe05580a9011a022c0478145029603140748f8f064a085c20189ef06fa27ea83ec0af0156199433686cd141d41ee05580a901160d1c1ad89eb1917052c0a680bd022d2eee05780ab01522eac27084e31406125423585711916239c4338bb9127a16443d980c5068e0d6c5dd4c8b8ae202bc05580a90b6616dc332866d01ee283c36686170b1a2ee449a8c8b0f6541e62ab86a6a0ef03a42d0507589c23f44271507387d62d2a4d3c3dd074516be3d285ae872f0fec18689a7072e0e4a835c331065a064c8355071865a41be1ec83db00f141b6198832d0de2064c28e906b856e01e27dbca171f6d41a633687d30b6614cc2524b598e620ad45ac8dbe85530e941d58197055201e2833c37906f60142832c3d502c20662831c2db083a02643c150618b9616722c0c51f032e01e22bfc57f0b01417e0c2816a9d0323642ff8ec30fae14bc0d380b302e60b24412882f167221644018cb502a60c4c4754605a0ba194c62541778c0a17fc0d381771d0141763e783e1189541665a583ef0f9d415e2d286ef0665414e2b485db0d95413e77286a10d4615340bd8b56a09b2f1c3e28c298d3630a2825c5690fde1b52824cc93061e200a823c0e301d605aa7f9cff30c1d40f6069903d18ba332248fc9eb002e006400a891ea07f0c1481f5041860a0d2419e45538aa6189c6cb503d83a218ac3515035832603b27a0cad71e822a0a7ecc2e716ad2f4e2298bd2800b00147ec4fd7800a3f5a5cfc005173d3f760028fdc9ebf00147af4df3800a37ca758c0051d613ede0028fb6981300146044b61800a2d82744c0051d113c0e0028f029d4700147514e61800a3982049c0050125181e0028606812300140484041800a010204ac0050129010e0028042808b00140224bcd800a2f326d8c0051b611d76002875c8ca300143284dbf800a36fa715c0051c55369e0028da698fb001463e4c77800a31da625c005189532060028c8098cb00146324bfb800a2fea5e1c0051785319e0028c6696cf00145b34b9d800a2e7203cc00500f12d8e0028b62969700145a54b65800a2d92819c90f121a1c3449450298a3a123a80dc6750fa5405628884faa0270abc18150059c3222c27ffc18902d13fc6395871d121608ac4864fc7854e0a4a7cec18d08953dc60c5816a9ad70dc46b54f6d9e4a24aa6d7cdaf00413c96792892d0e86243439e871d00413d660ca8f35865e0ccc1bc82309e4b001402188f116960fbc39e80210e961d0c049803f1e4a0c0c79a832d04f208c279ac021121a0de48024f318ae22de2792c3ef1b5e24b41ba87e10f9e3c760ca832e9b5f1c744864b35800a2cd20fec1fd0481365e33686a096a311d42378b5098f3001402180450e16243c635c7750e0d30ae2b484dc974316dc29885b492d316d44b48126966b1f9c7b8499984260c2419249958202049a4c4c5e71319260659a8ba092fb1e4c3684975893625b62bc86670b65095e0958257085520a638480208d23252c47e888083ff15e40ff42bd8a9613720ffc6750b69068e0e98126813b18a444787a516a901be2038b56806315e433385b4805f18a4667402d8ae216da011c1a103461f5a009cbef115d003e162800e802307fc0fb8320801f0af42134005905226644ca80130022003c615892d013a1a44011896d000a25d401680310f6624cc49f8b4d102a00bc213842905be31ac494806f1302262463c827b046a0ddc4be4989802600440078c2b202a24b2037c06f000a25d40098011001e175c2e7891f03a62622649c3110aee23aa63cc02d006209d2017c02312da00bc0188fe08a4f1aa4293855698d7003c008801318561c8c4964829802600440078829185701bc011896d005e00c44cec7b9066125a60e38c9280df003c0088013004625b4037830d11fe30ac4988691000a25d40178031080625a44c4833106663fc41d687c51296253c61688150f6610a44ce81d31ffd25a600780110026008c4b6806f061a23fc6158931005e00c41988333075a31ac01087c3000a25d42018691004625b44a5894f185a20543d98427133a0ba41bc896898d7008c4b6802f00620ccc1d68331001e00440098c79133a0de4635890a98f3003c0088013004625b4037830d11fe30ac49886911c0530ae017803113230f74199497d923e2596080834292bf11bc2c64829a09624b2037c09d00de1a46011896d068e1a42037c02312da00144ba802f00260044007803100de225c44d88b1127e1ecc4ce833106660de41bd83ad1216247c214842705d2074c4cc8c6b131101be0098011001e01bc4588c2d105224b4011896d005e004c008800f00620cc44af896506ee31e24afc00519fe25d2414c33d067e008c4b6802f00260044007803106620de41bd890b123e08ec08089910f5a250a14ec61f0f8901be19e802312da00144ba802f00620ccc1d6806e806715cc30f858e8047008c4c08033131200145d3897481630efc190829d084d01c6065882880df36bc2134023800a25d41a4807112ca365c4be80130022003c03785d9125a008c3d9406f80e22594037810d000a00cc016802f028a06c40da81c71b2e25f44c489750692004c008800f0f5624b420180b10f6623fc49f83a5102a) (ReplayFast.packedGroup 6 0x5f60be8428974b1aac12b8a03174a288c2ee87e90f561ea46c48a1e974b33446ba8ba5144e344c4fb908d8766380a6adcd5b143d35d612b8a03015602a41a3836d06c227ac4f985df1a69344e12b8a031a26288c2ee86ab0fd2287c6ba87a91b1135d66848d139a26131412b8a03015e02ac6ba8a070b8e2fc43664cd78786335a6baccd11a260234045808f11be1f4c33a8ead04ae280c26286ab0d6a2e0c3068ba5144e1f541fc85df13d60db470183ad143642341d14d139436344c35587e914461c8c6ba4d498af219d46464d1399a2107c50f86ab174a1da467387f299f7189431188209387120c4e14cd18d5627ec3f68a230fde3522355c0af01561314368866519f62e9451380af01561314368825714061aac2ee8a230cca177c4f58cf10fae0fe449a8bef015a373c22544c584ae280c31c859684af131412b80af01560234045808f0ae215cc5038d131d5a174c34086cc898b095c85585eb0bd2288c4ff90b1126a2ee412b90ab0bd6288c2f489ff098a185c6688d48a16b06ac2da4cd1974a289c66889fb04ae42ac2f58a230bd2174c2c280af015a02ac3f78dc30cca1f5c1fc844b089a42ce1d683471c0542c605680a9011a022c04787b30e461cbc1a38a1313de42b613d822b1a7b0d3c7c744c584ae42ac2f58a230bd227fc2e98a0719a227ec5d28a27015a02ac054808d0116023c0368cc90b1a03142398a13098a42b433a8ead1a7a287c3f78b3721621eca69ec2570bd634f451150ad8b1a131412b90ab0bd227fc2398a130ba6281c66480c50bd6288c6a482570bd6288c2f485d319a227ec5d28a270b0a02bc05680ab01520234045808f00da1fbc8568dc30f66165c858c347089a050c39d841d1986045a262c257215617a44ff85d3140e2e945138665098a23a2857c80d11cd42b605680ab126a2fbc3e28c8f0fad42ae66889fb04ae2e9451380ab01520234045808f0d561fb43f78a23143e237c689908f1d5a187c854858f018a05341be872b13dd42a66c090a792961f02668cba5144e095c85385d30bd2281c4ff8571215e24d45f7909d177211c4668509d878e35ee31987c499a342bc49f881504ae429c2e98a070ae22e9451390a9144624cc60c8d7b02321a644d1809f12ba42ac8568809104234e4430909d03ae1f5415f8cd0a15f42a45958a22a15b0f1471d50aba152288c5d28a27013e257440f8355213d11c631884710b19429e8548a23015e02ac46f8d13214d35ee20390a9144635ec3eb50a98156095c2f58d05015e429e366866512293f6605580a900d205340a580bd01e535ee12b808d0116023c33e8679140e344c75685d3211d346611a8d1586aa0d0a668c35508550b8e1718fd884af095c05780ad0156334450f8d150da2199468c4d159a0a2e945138d7b0b0a095c3558d150b5217d45118cd1143e27ac05680ab19fe1ecc4fd8347089a37247dec3f91abd33464f58d150ae22e945138fbd144633c4499893517de095c05780ab19a2199436890a58c2e1f027dec257015e02ac68286d10cca20446734cdfa0923e3a12bcd150ae227ac5d28a270b0a02340458069011e337c319861f0c623ab47de8a230fda1fa44fd8a1f083641244f98257075a0ecc4fb83a502ce03bc850c7b7065d095e6f3840306a604044268895115e239c1a1842719b216dc5d087d5001e0b9c3b48256a0930d4c06883c3060a2dc484b4fbd93d60d6c3d88ba5144e337c31886330c2e34542b889eb0b5216144d180af0156027c4ae87b3126a24cc49e893f169a254c60f8815020233642db8ba10cca1b342fa84c1214242941e2881f10463ef43d19049093e095c1ff8343058e1f5212bc09f1346257440f8fbd061e209c43988211f4e2ce41a181c904ae0902852c10117421a644d1809f13f61fbc50f80ff214620bc412881d10c20764095872b0099428e3b68e38a1432e947018a26a13f0f1470140ff81fe19f42da4efd8a6a3bf260cc953183142764d1809f080a101c59c509b844a0cca66fc9eb174a289c66f8a1f0fd21fbc51189fb166e33fa840c40520fb1dc43ea4cdfa102426c4ff8d150ae227ac05780a919e2288c68285e720fa138c270846b092a337a84dcd150ae227ac5d28a271b06284c3e0894b1b021634648846b13e61bc4115872d13dd42065d28b37144d345605780ab140e344c68a8a230ba2420436687ed0cca33ea848cc49006534564f58d1514260d6c5038ba5144e268c04f808d0116257404790910cca1a04756861f0ae61ecc5e88935177216343e9846f1d0142466898a07015e02ac84886cca133187c69b508d89f2423268fcd1f13dd34565dd8a070e5227fc2e78d149a830ecc3e14d2193d60d1c1b3836f13e62edc4f74ba59a421f7c51187e3174a350284bc40316fd425627c860c9a432e9469050918b9e4252690d0911446348450950958e4627fa690c71d1a41424e026812ca1231aac2f389ff174a284c50d873d0e3e287a847c0af01561b3434088df140d34f62f48d3ca11b0a44478508b815e02a424484dca113059c1d44d6b815a02a4046824f06b20d541a789ef13f635ac4f95087827e03d2090c1210d4542160098428a107059c30950818ba21aaa83fc8eb112a2dfa83dc0c517a13d1e1848f469b17103c3b687d891bf237c4ff87230e52284c5ddcd8b143d237e5dd88df20fa))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c0b84c43869235c25ddc34d1999289e0518d569447263c778488f86be223a295c4610a55287e2a38e4e9437171c4074a1785a23cca25cc53d0971284e1048fc6941f03047d44a0788d6136a487c061002e005400c890e9273018400b8015003224e2501c061188527fe00b8f0291c7214c47149fb87ae1f3a4f7c66513c527ae24485a491bf10247354257818a0cba076c01b044a369a057c3c3015b0d2469440ab818a1652054c6690c3a1a8204fcbb9199d023e1a7832280d725541d14061943601ac509874300c1023600d80ec80c30184513408b8bae138a030c257141e022c51180611406023c5038629015e02a43e088e911be252c24a85ef1b023d2426e408b811a022c1ba809f143e1fac675409f811e281c12b8a0f0f5237bc50b408f9a12022c0308a0304ae283c314806b142602bc054808f1296360461687b3013e03142ca846b216227fc27186f10bae0cac690409f868e01ac509833104560d644f7408d811a023c4a58c2d015634c2047c257141e01846968a02811b022c1a389fb00d6284c05680a9011a288c1b58d1e811b27ec04f835113dd022e5dd80611406095c50786290f822534484894b1b0232741a3808f011a022c7c780611406095c5078629069a27ac7ec85ed0bb227fc5038ccf0cda36744744c9d811e02340458f8f069e288a5ddc0611406095c5078629214e2eec511808f011a022c7c780611406095c5078c9d140e15c43d48a17060a23a441b8d058df232fa64ecd09177701845018257141e2eae3148d3693ef0ee47bb49f381a20d3419144b18766400a034c34d1a1901860348a231776023403080ad015212c413c8d13049d12c61bf80ab93f6359c48a409f80d6284c05680a9096101a612b806900c2285c047808d011602ac7c789eb141e351c49a8bef12662d343e183c9013e23c63388c5280d301a40308bbb00d6284c4f9822111e203746b589f693e7018450b8bbb015a02a44f9827b00d6284c09f8d6093e727cc1a389f7978e018450b806b142642942d284891a8527ce5dd80ad015209ea4d2c0e90b2f0ddc19840ab80d6284c0308a171ac201ac5098bbb045602ac2cc833121660cca055c06b14262c9c5dd406980c2285c6b7806b1426120c5dd8b2700d6284c24180ab0b4a167400e8061142e01a46a280ec815701ac509848300c22eec2cb86f11ada178c4f58d55214a02ac4a545978b2e01840358a13011e12f44d28a1a815730b46a3406180c227dc0558a231ace278a258c22b193902ae5dd806b142602b4054808d0116023c0558347215902ae5dd806b1426380c7bd83ad076627cc4fd806d84560dc4196406184ae12c45dd806b142602b405580a9011a022c047806d0f5a281c3d48a2311be17dc08b8bab04f6050c107822b018a3e3c1a7806097570234045808f068e0df41bb8d891c0501b63d68257096227fc046808b011e281c34a8bab00da3ab42bc8257141e281c33689ff0f82252c4a688fd1212354a036c06b1426023c0368b831986341439d8d5a9757095c507808d0116023c30b861d17063ab2258cbbb00d6284c12b8a0f011a022c0478d851756122484584b11446178c5938495140e27ac7c78d471266254c3368e56977701ac50989ef211e288c3958bbaa11f27bc0358a131b0a27fc3968bba9acf095c507866d1acd408620190409b1327ec1e18f8e9aeb081c1254d738fd63b3a688c209046134062f185a099cf03a41994cb7803603ca5b7c3fb196d268e1bb85e301d223924aec49109c522ce18283408d57221c5a68e6a898b03f4095406b8dc602b4054808d0116023c6738a231a223e3c2628935126622245a687250e1601ac4f78a1713d60d6c18288b306420eb4355833f06820fe4204823513ee09d44a483a2916701ac4f58ce714461c2c50b872513de13144998b4d015a02a410788b304ea08d45b786ab8202340204fc257141e38941b389a3013e25743e0862d10420c148039020898b023c046808b1a223e3c6738a231a8e27ac035cd1119ce288c26289fb0dc601ac39289ef06fa1aac4594d1199ce288c38e8a1f098a27ec0558d7307a23444594872513dd34466738a2304ae283c1fc8c1b1a2135ce12b8a0f19ce288c4fb88c71a23281c3858d1099d702b4055808d01161134675844e8d8f0c143634d69891e359600e80ec99cf339c6b284c513f61c2450f87eb1ad20dfc38789ee9ad302b40558dcd0899359626289fb015e02b43b38769143e1fac3cf4d2d8c521f025d2cd2d0f8123a633685710c5223a214fc29f05d51aae6898232813b0d7c04e44c5898a27bc3878a170f521c9451144c5815e02b4054808d098a287c4038767174a288c3cf87dd144e1aac4f9837904f2344c3d4824e8d57100c3558d6392962d12689c0ad015209ec1038278974b201c3b384c5143e107c3d88ba51435334633489148973119c25c4ba584ae02bc056879f0e7a1fd2355c8971116341405680a906920c1482086ab174a08d45018a0704ea2e1c6ca4ba5815a02a41a4830520822dfc11a89eb070609e2355c897111602b40548349060a410411a827504f2083c1c18d0d13d5131638e8d631445095e12b8a030d562e944ff84c514461fa46c28d69143d131612b8a03174a27fc2ed84c5015602bc366808f0116423c34b8cd1096235ca668c25714062e944ff85db1ac9) (q (ReplayFast.packedGroup 6 0x1cfc71590d9a0de43620dcc1bf03720eaa8c4c2d7083503060dc80c1022d461e585861f15c943463f790d0a30b08ac1b88334a3071f9c7d0cfa117f53b863f78ee0a3033fcc68786129ef316940628f78a2ff11ec26e850f08d145f603c913d1a4545ee10f90b0981b15a460651798bb643928bbc221173545d62e6916d01d2168428d8db11fba45ce1138334a2e3173483b516f82f2289a8b6c0e912ad45ae64184dc8107020c52a516987723da48b3c25b072945962e490e48d5f1ad4357859ca2c70bc4138516181a23dda25ac4b50089457e3cf82b105fd250e00c8015002e250a8aec72b14b1456e28f8078a2b30654077515784f209dc1568302a2ab01e4245859ca2a701d40c6856d0d9945465f78deaa29f0ab4180514d8bbe43cc2d0514b895a1712870c68521c145261be81eb028d451e67181011a1a2d44314862b0c4e068c10c82c0a28b15c46725143859a0c028a0c51f0fc2450422581911c2601e28a0c51f056238dc03c513f86fe111c22482f7032201e2691c0e5065d10863368629227e1f1421087b3127a24246918c1a8843108460d513f8c5219b44a5894d185a24243d98c1b084a1a8a301c61f0c0544f61f283e300f121b62b9861917a1094e307860d02c213c403c400f8786003c21383210162094c120886d043544ee20186fb0fa9237644b88370dba2372714c3df1c5144e61ad8355145d3ee636a8fb90d9544de1f3832d18aa0ad428f875ea26b1f8475851338c9e38aa898c21f065936a63e787531fb933ee49a8bef19f636a43b586770fa536a61dd8da90f8133ee793893517de0eec3eb8c250cf22ce467d87c0a25f0a3400b512d869e29aa895c3a9037605aa894c61d12c1449e1ea83d300f144961f083df00f1448e3e783e117f544863918aaca23f1c7456d4b75865a2dd419946058fc6181261ac221186932163ea8c25190908de1a8830f046e405a88ec16b00f206ec1ef82870745446e7558a570e322bea755c70b1d554466581872514c141ce57b861915d50186030907296b301845ac458180c21602833c06120cd0aa603082a8a0d70184835507180c241c2302c0610c094176030905ca0db01848364b3580c22cd2002c06100093f5e0308fd69fbb01847ee4df380c237ca758c0611d6130260308c0896c301845b04f1780c23c5a6c8c0611b213a8e0308ea29cc30184730401780c2005a00ac0610029006603080189b6301846d8475d80c21d72328c0610ca136fe0308dbe9c5701847154cf580c233d263ec06118f931de0308c76989701846254c8180c23202632c06118c92fee0308bfa978701845e14c6780c2319a5b3c06116cd2e760308b9c80a30184028405380c2014a03cc06100f12d8e0308b6296cb01845b24f7187520e8c0dd8f70a08b15c482287b2a22f15d42bb8b3ca22b1dec2578706a22701844ff80150032005c0228706a2230184322864100f1443e0c78fe4973f03a45cf510d856608ca885c0611fba442615a83329eeb018400c8f74a20f01846d88760a20b0184115906ca207100c552510184762bc2837c06120dd2e7e0308fe506622e7c15990ff832e0fca87ecf9b21f7004c6a050f981ca0dcc19750f7a19e2caa5a5c061169525f63c8897c9efb018400c8f7c9e07062c7814111817a0442718c1c31c6143d62d085a50bb6123a879c0610c96193c03c50f18c82184a877c709151143b60308017002a006447f50eb8e222b92874c2d30525439e03086491695416603090589d1301843f08e88a1cb01842448f5b0de2272c28f82b500f1438e1bf898c89eb007c27a8294a1c3018427880790c7e056c30750df8d9e1b442e7856c9e0706e478150dd8d9e1e5c36650db8c3e1f0286cc1610751435e3858a72a1ab1c2453850d385fa3722436c86d10d10b9e1e282e7084d43460f586d2a19f24d4866cbef1a81432e0e186d0821f043c04850c9837e030a863c79f0a962e9435050c5a0ea430e030826f00a143061c188e4a17f102418683449b0715c46c150bd8212024285dc06314c542e63848a76a16f01840f48e2a8a0b14142ab50b38e1229ca858c24504ed42b620487daa157150c501509785660e8a847c06109f213c40b0816700f22d64049508b916a1f5c3e985ff059214bc642500380c215a42f3898d0d960e041bf805109c613842318c709fdb0c345314fdf8cce1a82655c34919553f662b88fc79fee1f027d4ca8f15121c245454f5f9512085c5244f498c2a18340c581689e6701cc3314f03818205a2778ca651456298c750c3531f353a6638687091571393e53b8a730e26299a708c061002a3d7a6c4c70914b936167088ac30c3e2b826b8c10b01e605326b7c5370a1e15ba6b6cc830c2a18340c5851b0cc52f2e0e98bcb16a9068e068835f034535ae0c983f69acf15c467287a70942127c44d88dc9ac3179c26d4969860a15c408080d1069a2dfc44a88991772307c433858f0c2e25a25b8cb7116fd356e0308017003200544984d57897e355626f84e10a2e12426a9cab50e3e2c1a6a2c46b09bd350e56a8d318e1e2942694c04f04f5348602782789a3f0b644ff488f911e28d24ffc06113fd344e3908a589a131e847504ceb8ae23a62101c2510405333620f8fec97770d4c84b4b51860a2eea32ec061030e01e232cc65900ea1972014c02916a1327601e8fde82e3) (ReplayFast.packedGroup 6 0x18c440f53278c2a062c6f9532581ca0cd2991d30f22223c52990c34f14cd4bfe07592fea63f0ee418383929fd31b7c7f4531d8c7249ca98dc35914914c662018aa8a62f1cd41d453158fae1f4c881876925494c4e8f287d4a6230f4c709530fa222183a986d30915794c2e27e9082a6132aac3148ab0802300445c15307912e4102982c01705294c0e55e849b15bd4c0683783a4a5ff44442d252fd8c1e18340b084ed00f14bee0b38b831f860e9430a91112406065c289866296872d0c04a52f98d9610fc366517d86e645f27bac0151ee9480e31d9202a1a3174c86852f788264b0a97ac3c90f894bce2ce85a501d217da978c2b322213cce03b8f32a5df0e941d482d305294bb660c8a22a5d70acc1fb49b386ea26ca974c01902ca1852973caa7078629e2972c66d157d4b8e5488cfd154d4b86837927ca5bf08ec527520b8ac2482a95ed1e9054e4af296ec0450082171296dd127074d4b661e18aa2a5af29fc5268ab51b422a52769ced3150d4b565498abd16162b7c57c8acf093619b41869144a5a7179483b52d186ea0cb2967c5470f054b363418685003147868f08af2a5972b2c56d8b5114814b261e88375258f0e8c1658446a58b2bf455b872714b54b0e17a844aa4372acc5628ad5238a2bea7ffcfff24354b06566857115b9328e6518a32a57f040445952bda0de0e8a95dc403154d4ae648a8a9ea56f2a6454b8cdd145d4ad62b88c8ca5670d541ac8a4aa5632b645a88a3ea55f1834307851102c201e2956d1e5253e1f52955d1b90492005a954c28704194a9e8f287d29b871fbc6e152a588062a8293fd27f15954a8e14883aaa5430f448d2529f88062a8a94ec915154504fe199813f06594a6e0b286850c2146e68dc8016a5332a24524870f15154a5e1868a8c93b7026c4ed5295a43a1682949c093012a024441452919f524a3e0b8928d94ee3bd4539528ba43a46046879289813205a2943cafb14b22a844d58a72a50b1c3c5275283a4722b1a940d24315bd49fe58a862915e948e691c8b0aa4fb0ccc196837b01dd49ee4a588971b4149e63b48cfc9b4308ec6d052778f8a47d45318c8914f9493e8fa924f14c549d67418f2d0fa549ce2ef9076a4e31a04306526f869e29d2936ca8f02e229da935d19d246149a65498a870c522a02933ca8b07fa2a82932d2350fa5498e07385a0a4c301e492fc0e722994976543866d15053cb67968aa4a4b745341c6525993be183292bc4f70d06183292acad719b228f272dce5b15b1494e5618ad314de301c51c525182b601e2927c3c314f92eb65d6896a9c9b0624726524d95062a641fd8f40a4972a048678a96a4932b1c55f8c8d15553e760c98f9ca48f01cc0af8093052549167598a0ca4872b4c3148abe9143225c45052418ae22de61868b78817b02f4020523f87f62a5a91ec9e3151948ee1c689b2a47318a45784f959f2a2b1291bcb47151148d691887692467278c547523193c62a2a414c015121e005c414522f84860832047c08f14ed48b656f8acf14f6301c522522b843a0832914c70b1615489e113832ca44b1c245524f959f2a2b2a911c6850d06005a910c40314f9487e0f1904aa43b183490b8612a43705a41994fed860a3fb290ccad915e6484c60d5217837a05a290ad2130fad26de2048a92884705344db84230291483e9078a88a4272a341fe8aa2a42318e4638520f87f62a7a778cef114dd48361ba832ea4171a0c2a45209869e29c2507ca0f0b89481e56f8a7b0d8e2912902c1bf1c213c7e0318a871492298c53f8a8b150628b411d866d1e3d31963f08c64a40718fc03c5201959e15c456f51ff832a065c19951ed813247b28feca83020228b28fdd13d230947e621884330da547de540817114d147d61dc83b314c947ce89e832ea3e319b456c51ef8032470e00b91c2a3db026c20e51eb9b4a1f128f4d06f0665479e1ad8a3a8023005429f9082801f004400751e5960a478e3b48b0c9a4b44f469251e18c522b228b4c30722d141562199054a3bf1444232848ca3bb1c4458a51db952205c453c51d9860a29d27a0cf4114a1475e89e8332a3ab2a0c0b88a6aa3a7037c061405d80ba258a8e8ca7f15161c6c52451cfa34e2a0c66c8a2ca39b0c1c1d78394975f2ebc4b74f5f9ebe298a630c307176231828e5c377065d472600a8020a38f2c7c1a48aa6a38b126c8a251c3802a24aa0b4c0bf02d1228e45187a687e701d403b83f2a3832a7c1e18a70a37f0f0c70145bd8b7a12da8dec1c30376183a8ddc2d723730a2c10651b78fae1f548cd8769233946d60e181bb0c2146ce3848a8e82d3061c0b451b1860e31828d7c1490296063407951ad959615c456d5101a20229528d5c063151946a62b88ad8a34f2a0c2b88a80a32b465456251a586e63f92898c3792261468e1bc832ca3432c0c585870f14c1467e56f866d15f1465e8cb8ad4a33b2bc43368ad6a3372b6c3368af49b27364c57e519995ba19b457b51978cda2bba8cac62915dd464e5a287c1152e3ebe3148a9c9afb05840c983a898ff3ebc419840f18fd249e00c8015032a065c4938d7ca3231eb44a1518f967a0cf2493c347069e0cbc493518d8512463403c81610c2a184c3328d330551463614782910f5a01d4278918d1c561d1428f861302ca059c00c890f105320a4486518d85121a2c28f8252a317))) (q (q (ReplayFast.packedGroup 6 0x2b7c8cf8a4524822aa27c9c40928de3a0c602866d129e28d440a83531f2551be4638a98a8db1b5ca35c4732889505ea0a9468a5ab2c0c36b92d4a82b50543869416a8bf517ca34ca8b233a519e7418aa0a8bf517c57c8aef15862a1c75ecad3278e1b5c2b88ebca8bf517c2f6836928cb2a0ca31cba714f90da6a308369133e27945128b0314c22b7c8cf8aa90dae26dc18683511acd0da62048c1b06d1518655f8eb9152d517ea2f9413a8262a22a2fcc3d282d3c7e30b8f1f068e0dd41bf83810f562efa78fcf1f05fa3d7e28f8f5f0cc53c7e3d58f1f0c2e517ca238ee72819517ea2c945b8a3e198a78fcf1f05fa0dfc7158f5f832e06442274f1f8f56516c30b8f1f1dce0d1c1c08bbf9fda481403191a714c63d7c5df8a2ca8bb517456f4ee78f7a17b47f6920500c6469c5248a631ebe3b9c516545d936e3fb44cf89e5144a2c0c530919f14f61b5c1a58d66a40b018c5404f1fa8b6015490283811e3d48163de85f11c5607940cb81950892113c0a191ed05ea4812a2dc3751c5651661f28f1ca8af2d1c54554559566514e38d8a56a8a329cc538870d14cd50d6a1a8b069de729745478b0715fe29dc5528ef327fd513e0688a3ea89b1d5c7ee544b998a18f45e194498a2a1832370ca9f151229c45628aef14760ff4370544780c62a2aa22cd770b19510ea1c87e106ea44daa20cac915b22204579543f8e1e2922a1ecaef28771c3c52a54398fba1d545b38da89b072b1c58592831b0550de3868a7ea86b509457f54338e1205c4538543185ae093aa17c769162950b63b48afea7bf4f7c522542b8a3e1d92a14c6390bba1672a13c49b0ae2507e11d941e9f8329547e08a9ca393005c8e4450f8a6e143c2b654258e1a2ae2a11c6d726a31c249a853fd912e4ff29ecc01527b150863868aaca6a329747539351154943be8778a8ea6ab4d549afd19713c54d56384919b13c54a1e5398a8b15424d549434c2f999e31249af436995a6294454c8a3506d230bc6d0442381d20dec2f28422a83f329c080835727074e0c476541d8e4e29424d5ca4f14d22a5c9aa89aaa837219c41c5419840e010aa0bca9f232e3a0aa0aca9526ee3a0aa09ca83150229fc5439269282126164c28a50a82319b4679540f88122a02a06cab70e36296aa05cabd0e362982a04caab0e36293aa03c567227950161a58a789e07183478186149d7b3af44a54fd98c523f628b3c30d076635041fd91669e133c2456e5403a5fe2feaa00cb0727ff2a946d08a5ca7fb2c145518da114b54fee57981d3147d4fe61aa8aa290f70acc15dc18900f1067621384290576067443d53f794e21b5c53953f58e56296a630cc6112894fce2a2854108d202529f6cdf30e6218fc9f653f1a406183a9f7d20321c218329f6c15b0c214c9e27c932721294fae27b8958a7d313dc4df53e7836a06fc0a553e5820a4e7a8f9c37123e53a9e8d68ea6a7c70bdc22253e1951e350455253df959e2b7c6488a7aa7a32a8454583b327a14b7e54092df1cd5328e56392df194543b67c783b921d94f763aa8b66a7b713a430653d9802e006448653d5a7aa2aca9ebd1e116214f5657d8ac5256a2b529c4caab155a299c2b89388a7a72a2c5418a7f234e32329e8c30d07294f3e0f486d0a79b0df42264927802e249a9e5d1f50f854bfe03992fea79303948e5410b821601029e3ca9d180a2a1a9e2c19f03ad4f0e32187cf07ba3f7428e8515278348742d253bf969619249decb650f9d4eee2d0859d27730b948c053b78c4e16529daca6306ce28b29d9c28921114ec6168820b049d4ebe5a38a82a75b178c2ce53ab81ce30824a3c161128e43629d4c5e906ee03940f388e4a74f0fe44d350e7a1ce41629d2c22700f14e8e3848af4a2c7160412948f98486458a31bc06711f218da9d0c94904e14e7e1a78ca0a73b0d6c520539b852208329cccb15155249e45495397831a063c19753958c76158c36553938e122b6a9c8c7e5089e0794625538f8bc641da9c6c1e926cd3c160e18f04a7170b4c1d25389860e20ca9c3c2b520d54e160628cc8a707226c1a14285850a0e8a8e1d2cd238524be00c892ea703449c209844aa6ff006c077537d86e2089c138537b829e47329bcca87060e29ba9bbcaad0cda2ac29bac0a701461aa27aecf5d14c54dce24d8e56a6e3449c9a0536f85fa0dc43f7913d088d4db61ec9226a6d72a346a08aa2a6d3079c03c53678fde15629b2ca871a3629ba9b1c37d03d6113a9b0c4f912b1165e06d8596a6bf2a2c6028aa0a6bb1fbc0f18558a6b7480c129535989e2065403c50c9a5f6432400a535782c2185286cd0d900f14d4e7ee87ce91a7234c9a9406f880a01ba9aac88b1ac5331e033882111ae2ce42ab8cc6a6a72ce42ab81cd0d494d4644a8da0a69f4444129534da5fe01e29a5c9e3150d4d2605180a508553df600a8f7ca68f34e4353934591a2155a9a1d06f26830e941d18161205518be1e287c2878f19c43398b39104218bc1e387c4a0570a2403c417d927e205449a8bef078e05f43e24d7b96ce094a688c3cb1af516ae1538d1080df427403744a38c6640ac3e2445d8a6216ac22e84a2a67f1fbc99ec1eb18194cee0d8818503d94ce62b485cf0d954cde31c9052a66b12a402253338ace01e2998c36b06da28a2997c0e30b494cb61ad8a2aa6571a1430753298c66) (ReplayFast.packedGroup 6 0xecc183835e93570c341a98cac87e710649c986d707e61b5c4d5841917da0de49a843f386d2179c4d587bd17da0fcc30786150d86379e64184db08ce14f425f4bed8ae23fb441b894b279526ae20c8f948d8b12542a584da88330da43f48419068e1b144d5900306ea0dfc1c087ab1fda31145448ad514e228ec55981010772131a4d5c7ab06d2106436289ab1512469c5f685eb07063034524872714fd2fb65418a8b145a2fb453f85e718e52fb6239849b0e36329c52488e706f22ee46038a62935710641a389ab15422b5c1fd830d17da2dfc51e837b07064a1a5f6c3b31bce22524d5c36908321b141a389ab153e2b541fd830d0ae22fb48008383181a5152800c34715aa15c45f68a3b02022dfc44c88670b6e126c6398ab297db179c2f58ab31476126c8008b7e93570da420c8bed135643141c18c0d283a2ab2862cc73284126ae36b86c50ae226ac1bd83831fda23ac44a8c0d0e1a4b5a606c7e90ad2303436581411d7b138c2708463242126ae1a38c73135649ea639c7e90ad21b4c3658191240607b404c8097218a30f63cf87410f0d2fb61b484190d8a1a645f6870d18e52fb62f385eb24f60d1c4d5c409061a15c436b907e8d8b1fa45638ac50d8a400c1bf8c3c8d8b1eac55f8a810d8a2a5c1d983470fd248fc18689ab1d7615a4365861717d926ae5628a8106f60e0c4d54bed94662dfc5f688948d8b179c75d441986d21fa43de85e708323af454544198d8a106263ac2fd185f09e413d8207177f0ad411946c586d21fa43de85eb0bce014c2e886c514b22bec3938ab48d8b0da43f487bd0bd6179c02985d10d321b145628c7514762acc52b85710812126ca0f46c586d21fa43de85eb0bce014c61e85d185fa09e413d8207049e0b6416b879f0d8a113220cc3690fd21ef42f585e70d323aec2e88afb153e31d451d8ab307f60d4c2b88101061a126c20c45d18bf20da43f487bd0bce17442f58ebb177e2a8451e8ad7156a0ecc1fd8353061a15c45bf8473112a225c6178bb917de227c47588b10c6616449e883bb07261b6c064819c977f1fa43de85eb0ba2179c36b935507e6183c30b86bf177e0c349c4835327454e26186938927472a6454a857128d54e266028cfd129e1d9c40a879f05be39925dfca2f12c626a44f48bbf14694d5636b87e90f7a17ac2e885e71fda4d545328a2b14d64de62b88f0ea6ab4d549b2c349069a28ba9aad1f50dae49ec0688323110e1c349c44ebb9d762b1a87fcb03240a2c2a7e0cfc115e93c764a788151d41198e30a8f330a2643fc78e8662a61b1c7c51850d5a1aa29da96acaef27462bc21b4c36925a933ae4c78ad7233a15c47ec85b308da33aa96ac7ab24d5494e58192058e122c521b4c7ab06d1431e8cf8f93a85e1f4a1b4c36926aa43ba6daca9f0e1e292a655c8371ac50da63d5836890f7358c44b8caa86bf0d7c06886ab9b6a358a1b4c36910f62a1c57c8af115de1b5c3558a9d07662b0c56985710c1e053c18688a31b793c3e18688eb112a2eea5dfc5710dae301467e8e8312961dbc3b8867d1b0220dc417858d06260c544e3487b8f562efa1f9cd6d065e0cc41f9887a9dcf0acc03c4bbf8d562efc752ca93233e3a0c5544bbf8d563a945df92809d4b1aac1b4860f029e5194a378c618766301412d8dbc977f18a44ddcba7152d1aae1b4813918c20d1c1bf8381288e2efc57c8aef150e29bc52a9101137610243554bbf8f564814a2e8629177d31861b481390fd6107c3de87ab18c22be44c389cd141a2bbc5618a8715e229bc569937907721b5c2b88ea5106e20cc42688e71296236c44393650c6618c4386930d0bda28e492980d101fe3b641938a55041e086401482fd04f6208407d804710ba07640924c6186d21eac3f5813918c22c2c941944715ae4674769c2fd1b1a431a630c7eb0f7a0da409c860f0c1a3fb463092811da617b46e293c7133e27945128acf1606467c53d8a45136e1b5c1a68d669da73e4c96a4c61829e1fac3de8c611dce17b417e8dc51872113c226818903760fd450182b304e5318696a8ed31e1e504c2048c611a353c3e535941114e13b4e5408abf14d23b4c3368f0ea78f18a490282fd1ba211327c9c629240a2b2417e84f109ee15ac398879e9da72b3c55f92050cda0bf48638fbd089904e63f583750f7a183c3068f931da604e27c9cd6d065e3b4e28a913c9adb02fc0c380ee82730cbc09c8169037611221b4c3690fd6185c2fc8f931ada2be44e68a0d15de2b0c5438a9d1da64f1c36b83b307fa33f429a894b128a1dc45d8830d072a20dc0d4857110693e4e3d594689adb1eac6b64f1f8e1a2af25c5c7a517160cba75dcac50e1a2aaa6b6c3690fd6185c6b694651f26517a6b6c3690fd63aeca328d6d06f60e0c0314d6d86d21fac7998d6d1e3e018ca0b804f09c6137c2af879d097e09ec00f82329e3f3ccc87f832f032a516a75dd47328c9223e75d8307111e3c7a75dcebb14d551ce30b9472a8235044533545fa8c22a0293dc70d14613c7e56f919f15523fec522488fa4ee252c41b8571111e2a621b4c6171e3e517c3d583689d7b50dc5444369a8e251a475e836915f2295454e927b278d0da6031837b06d151cea3094170bda3e4aa2fc7bd0f56517c75e947195064906a318a869d7b51a49208af915de3af45615241a8c2505c6f68f939f26)) (q (ReplayFast.packedGroup 6 0x4a2a8bbc01f22ed3f7e30c8fde93ef0c1c4fb40718aee01c2923c5df275548fe17b937ca38f058492351078a3e441a6b0c5691ac13d1e1b28f469aa7107c6a9505f8c86167280ac317238d16f62a185bc89eb026c27a41b18362417a232c4652029160615b8580a45b0c1c3148ff71a3534a61be8d28a43315c45aa86a10d5219bc0ea442d8146029421650cd8cde400e0e686a29f371c445474eb9a3ba2c2a68bc4050ee21f625b0caa723323a0a09cc13916c21eac68b4b618fbe18f45b04d17827243347448f9b1d72400c5458a87150629f43b48d16a423466c7414de78e8637b43e58de69d732bd45478adb1d722a926f3c5ed0c1a35bc6f342bd892a0af2902ca6f1456040444051f5a35a2b6c520919b19b1474655f8a97135628ca87dc5150ebd14f629e84e0a19b3e6c836ca8d23ca2d1a801c409236d3e6e09c93dd0fba2d826f4c7091475131e6f48abe82731eac09c4013980a004c7cd43b5876a1c6c3898a5c876b2ae438a8a4c86d3281c115827b04ee0bc4127413986d2131c1da837502723b3c801913d0c765122801c32d065e08b46b693f09f8350245634ea58e2a298209cc139200604e44094caf8afa32ba503c22520d9204e4098a8b11bb2a1c6f78a8e90273f044638af087e71254503413986d2131c1da8375027251643ae43b7a50628f44098d1a876b131c1b485f91fda237434c8ecf07e62a4c4cf8a25159e2b7c53d8a45069a04044db8ecb16e222541da83b71772324431bd22d0a1a18da1f9cea507e6400e56b8da19b422a0a1f9cea50fda400c5458a8f0e2629fc2f387bd06fe0fca801d28d1d9e43047f683b920060ee42048b711dea28f2860cac71596503c43b5003a1822902752cecf1fda1cec8018abf150629ac51a8409077203441a68323110e2ec48d8814f1d49400e8018a8ca18310245b8500395923fb453a83b91d9e102451f8b7181a20d345b848dd91ba400c5438f411505400e46e90031b422b5a801c8dd20063d04578500391ba3f067a08ef515e93d063369235197d3c762f690c091bb0da439d88dc987317b46b948dd951a0da426387eb11ba0e046b985ed18720bf40314c399ebe18343078c391b461d743cf8e4d05b61e1a46ec0630fd60bf41bf8f5f0c1e371422781890eb9131e26388dd1de34e6458548dd898e0da4450c73b1621198e2f58816898f0da433184c7114223745458a8f199a0fca46ec3690cc6131c45088dd15422a946668bed8e2a292a46ec3690cc6131c4508ccd11ba2c1c52c90fb0961237667e8769219a22549ff48a18fd2228439d887b199a4744666840911ba2a8454b8a99145e2a54a138a4a91bb33349fe894b1a8121ee2f5837b0f79131e263866306d23fb446e887b1516469c53e8a6308063bca43dc87b1e5a2d1a43dc87b1de249e456d487ba3ea3fb45638a7317da05c41a48a3d10f6358c2f5838301ee222c19180c5028e079c6f94ef19de249e453b4ef19de215c47f683fd1de7358c44b883722764102778cef5159523765468aa3098e479467e44c78cc60da445087e9098e3fb455f8a83153229ac8fa83fb06be0d246b18a35112e17ac7a0881787061ef2263cfed0e763a946e080c1102e237453e8a97145e2a5453291f502020d3426348178fd217ac3de838300aa205c0a24ea58c1e1d449014d53a6ca0d4c51548dd9fda23745408a63209228b246ed1f511ba28fc4d588951112321c53a48dd94d228cc080887a91431fa42f385690f7a1b4c639881783ce1d72331cea528d2198c90288a115022a1c9348a8314fe2a3c336881691432374902836911423f04666c379220922861b4866311ba48146a98f1d1de60dec450495181b60cba46ed2050cc625447f68d53199a261c4e68a0d15a62a745378af50ae20ff41a48c1711ba358a666d46f199a368677a8ada92a32a1c9348a8324ee19b44a588fd27a522864508adb15320ecc4a8910514a122864508629180a252c6c08897005e11ac378822b25ae1c4c9ff4c618e262a3a450caa50e262a52447c2251735198ea388369111e3bc4801837b220a198c0a78c61153a29541d98dbd11423682630d46f0c523182331c6630c1d400e7788ef31e3a2b4c6568a9c9e3b18a4a378f1d18093bc66a98a80911f51c403192050fee37b46a98ef31fda400c3149277111e252c4a787a11b0220545aa8ef0a40b0da4862c73b2431400e8fa8a9d06be29ba779ca39145e3ae451a4d53a8c22b0a1f9c715149107ce0cc81b503e50da63d583f316062c2c1b48d531e3e1fb458190032409354e1f98b0b06d24e645818b0b1e3e30363f485e70f7a303463943f38f560fca43dc30d10f510663878a5c87e710641b483f31aa62bec5448ef315661c4c57f4ef395fe1fb42f387bd06ea0dfca194d53a18a0da420c83f31de6354a767c7ed0bd63b3a7eac30d07720d347ea4ef38fda3bca862c4191d320da41f987ed08323bce2f387bd06ea0dfc94843f387e62bec20c942d241e1f521f9c4191f5210641f98d5307e6106474c43f388320da41f98ef3160e2a846a0894f102a179c2588a590706013c86287bc9de70fcc1b485e708323bcca11804f218b400475ec6c31d794006306860f190603042f3804f1bca1b242714ef387e60da42f384190f7a0e0c1bd87091de50fce1f98aa115ae28f4656c3b30f86252c44b89aa97db) (ReplayFast.packedGroup 6 0x1b5c6b3409d9376200450289c525022b5c5698a9915aa322436b894b1b02225c04e830508060d246558e1f067e1f5461280b91d3d20064dd857110022a7c5779197232a2f2c6448a3b129625346c088fd121200bc9ea85b30d4211ac2f686c4900315c43c4938915e22a849418c89129625146c08fb5183200bc5b68c1b08e6101440053898ae21b5c7598cab15394df63eb87d307f24d5e3b38e6099570c146554eb3997e19b42b886f5207d234e27b93571c55200633686290ae232244a5894d1b0223f44848e97005e303c7c28eb31002234a6b3cadf16162b3c554899f13ca28948cf840306920c146b35355927224bc9a8cba7128526ee55f89bb15854ac69c98ad48a9b179c3de4139827215345458a6326a2199495853519ff204e43418a8b151243bca1b933d8fd2179c2b487bd20ce41d2965d225153d346e68d92c7952246644f151b18c52203289dc371220936861158a07059b09ec13b82cd049d346e6d08d1a9f5f336451d4f419e9a32fa6d0c1390cca48c47d78da102723ebc3328f409f5f04e42a68faf1ff31cec5464faf9512382ca1f4ed98cca3abea0787d69bbb319474494429a374a4409c4ced81ca2fea630c665262927be5bc8a3a9027239c5dc8bef11d633b45c5454d93de04e2261c30d1ff10fc66a08faf0f810ede2a68665076e0fc42618a8b0dae204a261c6830d0a199489d8eaf09862c2c1dc8ad7158e199463044c39d5e1e8c18b86d70986346c76c8ddd07723b3c40892ca9db33b3c76c873b23613b66029831716062b545598a3b07724ad447388891db21b8452b4d1b8fda179c68d817124eb0dfc3de522d90222bfa89dc66528ce199436b927522761cec90a513ba41e1f5a863ce831545392689d901687e315341db866507e22a2ca338e49218e2c2a724cac715ae2a2c1dc8c619d9e2d4451e43f18a9a0edc34186651c92469c1f88a8115060c5c6308a7f09363fb48a24c619a364ac21f8c317245a18f43ef87cf056e0fc40c792c714fe318439e8a8ca58f1f7c7e792b190222a3a916ca7d15260c5c5a2894b1fda20da860c3850f793f3e2f38fce9c9327bc2a64ddda85e26dc3ed4d1b9d9e31d62f3856921c62dce028907491bb438c69844c3a592430472484c31d9e1b8c0298fc10dc30dfc63a44c385ea37243bc8ac8876f153433288dd0dc22a2c1db8eaf28cd0ede3708ad7158e2bc454587a10cca0c5c91c8b0b288e0edc6ee8d1b1bca252c55a8d8111fa00bc26185b28dc3199436b86e110272a2454687d30ed21cec54746e18dc248b43328b730dc248b44094f419e824cf2916c3171c16018a8e2ccf70d8d46c658883b92561382e3f5837f05fa34ac34a81c31c151b86a38866523621b84332840918364cf2370c6d7062e018c3708de5218a5052370c317218a1b82757cc651d12364a6d1cda30f3d23762a688dd158e2b5c5458571060e3abc41b894b218e48e43e08b0aa18f3a245824eaf95161994a3348dd8a9a19949638eaf11ba2dce4088ada91bb3abc46e91c51d5e19948638b731d12478e33292a696e7199418b80631bca2dca863c3070ae2431c74488eb11ce47d48f187d2a18f431c916933d90222bd28e2d0c11d5f319c33289ef1506469c540926919c628b461c93d31d5e239a5b9c30716e6471455e522d8ae248b2964c01500324b226f2c5ed009e399c34a81c1036e379296bc709153d24a600a8019002e24a2964c01712814b1e2a692918cca38f293cc70f14b5486628c856ea3633a0c54c4b73860e15c49168b7319c9215e2bd849f19c9153609c8b090a9a215c5b0cb131dea2a4242bc6d716021cec587454d90ae153409c8b611602460c09c8a91060e2b745668571162e0ee441989450f85342617b82291a512d8642b854d02722a445b087e728952d86371830716122c5c1dc8b1b159a2b742b88833110e236c3f7870d15764cf452180d1180e1bac193485782722c2442b8b610dae2c043a18b0e96c3215c09c8aa715222c245b08b010e9a34225b0c54d10ae04e45488aa715ba2b3458486e3163618f41d783070ae21f8c38688331576221c2b48c870d9617a452148578272215c5b08aa69f33121c03c4b6182722c2458786d715222d84684d27916252d8609c873b160121462f4856910a1215e09c8aa702722b345488b17060e2b742b88833128a0ebc3e1454d82722b345488b0915ba17e494886d716022c3c5b0841f0e862bdc4f08a2113362c5c31483b90dbe1b7436b85710f8a252c4a2894d1b0223f45d88909005e4af45b687fd10061ffc42d88b710ae48642848d0908f216dc2a681a51f3246c2948c139159a2a449488b60a57b034c315858ea5232c24948919910214a4657b8add0ae248b458b8c6716252d8609c8b6115213a062b98e8086bf0f0c1af4ebd80363af25b8c30516e143e61f290f8a2eb0ddc8ba46038ae6180a038c30b00e1478e3c491e2a51b1f8c3aa86511b51460e8c187571785463e19f81050206463a740c0271d01020629a8080998f3acc6635147869a451a827ceb3209d251e4a38078a193059c8644d09807a342288ec07326b53af688e816c8d831b0475e515388264b1a414c019105145060ca91528f9b1f348a0508f8e6a423a885c07722152d661488b58a07b18ac81e4203862e080a945c68527d94a1e20992c8a4f701dc95e52778b36)))) (q (q (q (ReplayFast.packedGroup 6 0x93c13c47cd8fc21f329ffcb0b0e1a2c0a9c5d38b07514f569298aa0a7471c6c5335285a7ae1f1293cc2f304f1494e54a870d153d48d611982cca4370344096435f860a0d7a2b7c4e109be145c2b75205a8022a3a87fc33f1d9648827f4d2351e3f278c91087d89da70de46d040118f5600421dac3b5160e29643968ab49d9b2bf493c8b049d670d241a88a4699430d2465040f5832603d265ed29f1979382e3248bfa9a630adc1fb4d1b8a3a124a5cbc70f1219251e04e86128023251c56c894700223acc56b8b9715aa1ec468d8e0b1a613ace4a38b970aa3154456a4b97928e00443d88d1b172e1cec56c4e479d9a1f126eecd7716a92e5e9d18ad8928f2e5c4a38af299d730e45584947928e2bbc3d88d1b002237746758e0b1c8e31125cbcddd00221ec468d83d119d61fac9438dd7128e3b4c7598b970b553b4e1e88dd71c1616ac759cdd10745391e1ba83d1065e375c61c8d6d0752382c2d54ddd9c8e2c14723801119d6319c4a387b11a360e3c5648af31bba3b4c314866d19e63acc61c93ff1fd1391e0088ceb18ce1e2487f8e469da718a43f58f1f0cda3b4a723c9d5142a2b1c5788a7316164a0c182880d112a239c482888108da32fc70f8c1b066e391a87fc94700221ec468d90ff073e4a1287fcceb128e00443d88d1b21fe2bbc705943aa1ff33ac4a3801118ce1ec468d838f1bba382c78f866d0c5233cc36b85711d6630e47f48305106642a64a28d2c9fd348147afd1b111cd3ace7598a669e3f18a44c589d1142229c452b83050cda0d2c6018ce3197e36e451d8771105e30e49ea921b11da226c7f44e0b98ce1fac17e837f1c163d7c3a082529bbb29ec581899f233e43fc61c8f1e99d733ac00883750f62346c1e8832f018a251c6ee90a918933e5496a8b0b250633246248d2ca153251c0088ceb1f2a4b541ba87b11a360f4419780c524a618a48548cc8a4a700446758ddd128e494a87fca25228e29123e6c7cd13f533ae4a38ceb1bdf4eac96a4ceb928e004474492d51f2a43fc3148def14e62bec182880d1a5a239c482894b1b0233aa6f7cdef15fe3acc53b50ff928e43fa8a3c3050ae2336447388ed1112214c8a34c6589ee184a4a3c011128e319439d8ac915e62c145889411187215c48d888e70cda396aa08c5712362239c3368c8d156d4ffe6718a3e928f251c57993aba3ca32fa9d1c745224e4e8c9a04947802246dc1fc87b11a36211e3a29370813b05846f9401180222b640088a99013a1ec468d894725022b7c9d5840315ae2b5436b8abf15a62714502897f1a5a24544a586730ce2225c3ea8771105e211c4e384030f4a15dc88b8345202e0d4c08349c79b0220dc2c68311061e271a4a3c74327fe251a008c01126ab4f1c579522da45a2bf2974c311100546d6a1e8af0997b47943ec40118f62346c04e8cbd0022462e148918aa1cf1cfc8374011813a32f4a1c87b11a36439c97480110132059c8da935501be38aa942d2851589256e2b8895a8023059c20d80110b020e929aac1670186390c86451b581b6042406150e78f62346c04e8cbd25d246d487352e9851e462a8dac4f9013a32f43d88d1b236a026470d92e91c62147c83751b58836468e71580752685439e049809501224d5265ed1b50f62346c04e90e705224ffca08820d197a093416b82d91b7d32f67ca91a306f20eb419880c525aa32f487f54118f62346c04e91b521ce4ffc148822321b250ac28a8b9913be094a9ffc29107ba0ea40b08b4aa1cf1ec468d809d128e50449ff832d06660dec6b683a9074a0a24147841b21ce02448de80df22b54ffe1ec93fea8234ff43d88d1b044e4ffe873929302ce2e463b2942b1721439e27c87652856147484a8e1b1c961a524a3c3dd21ce251c3db832c928f251c9fec2b50461251e1138b670e92251a9eec07500e61d828dac7b11a3602749d593dd27e24ff400f8225173a01d48ff83db02c243641d2828b0836026427e91b4a7fb4fc43a793eca7e301cc1168b9ca7db41bc03c816125dd4f769d593c7153a4f4620191b6a78f19b494e53ab8e7602743d88d1b0e8a4d0c9d1c3f9236d4e661bd9393a0de41c4197822d01ca01e2724c74521b102767248a9915ae02744038ad90ed21cec56d52258e862b62724ce4915e22e9c5504e49813a3924912876915ea1cec5795225813a39245d38f2d207b1cec5514e49900e32fc54e4de79f860a526f2c1610755359e18283491c9232aa0d1c207049d027604e8ffb013a068c57d8a9f232e50b468e41a3813a068c35bd2251541073e31581cf0d45068e04e81a30aa34e4c56b41a3a74602746b386b70aa2344c38f8af10cda2ad45828de5034628f22a8c7090d6d068e08081a30aa23c2a35bc09d160e106404e93a315ea466c81e8b07273222c44838b0d1d3202748cd8b071a2e27744cb8af51ace130488187d90ede379452081d30d6e20f41df8cc69bcb37946f35399943a265c2b8889711fa16cc2509398a74702747ca5399893e4e2618284030692463a916cb0d21ab1c245824d67813a359c7fdd0d514e5359e04e8d6721fd360e27c92e89acf4b543fb8f951ace2bec8cb922c9acf18a46b38ad7233a2a845838ffb1b0628f455a8ded1a25359e7599392813b1ec468d809d0fba4f7482e49bb922a2a6204ec09d100329ac5378ba714c9027604e8b031616) (ReplayFast.packedGroup 6 0xe941d1816102ce16ac93e4cc380221fa43cf82cb1b4e366a35fd45315f51ab607782850736004430284310d5a1de46c991a10d7e2b22356ccc30d5a3f161fc89d78cca1f5a356ccc301de0a1402a839b00221fa47e286bb0ace1ab4359809b218244744eb801d2615275e4eb81451b8203cc0c9938aa23b0a3c6df4fc581de0e6c008860508621fa43cf82cb1b4e393e7f191de9b4f37947154cc3850a0e6c0088605086246843058ac91b261afe62286be855f058469840ef850a10c400882af01dd24ae15a92e08d7f2b5454f8a710ae232aa358c6b10bd61b2a25dc4bb2415182e88e8e2a855f1a0c3428da681df0a14218839b002218143f482af01de106c04c81650c161e1c6c1918b237a024439f920320de4eca305d15f0ace41bc1d482ab250d03be008839b0fd20abc43d82850862181497d8cdf0d7e347c30585610eee1ac47f1920301de49ea35fce0f20de4d0c3b18fe3056a49f2157c28508620e6c00886050fd2330c860892b083602640b2860f0c2a480c35f915f187a1e1c39b82af075124ae97d8cdf1256347c6d385611c9e1ac2798cf7d27b23bce393892899870a1402a839b0022181421887e90bd63bcc20d809902ca07840df860f028a18ec31f80f31c56330a779cef319bf337c17f4ef3a5f624ac68f8da70ac21b2c727d2030b02384a6d3cf7d27b21c3c4874d1f8132507c3c3492ba2be383c2b0903302ca058400c80171c5624aa142c39b00221fa433180531b4e1994341868523b20bcc14283790f7a09e435982d90f3d0a161cd80110c0a1fa43318da70cca1a0c34291d905e6014c218828507f223848c482d31c1e09d415a807902c20ea41d68d1f152e2b3c53484c71885347e5a891611c9e4f542b88f31147a3bcc51542858c0a1fa41798d1f1c1e0a147e283ab051e3f8a8ecc9151271369e008839b0fd2198c02986051b4e025c17991d906f209e413d91890486089c97d809324064bf28ecc39b1b4e0bcc04b80110fd2198c02984310c0a476447091891c1e09d415a9287a406094c3b151d98736369c00887e90cc6014c30282f31a3e383c819828582c201e46988284a0670aa43074d1f812e026c16a8d1f07560e8c13a816125d5369e008839b0fd2198c302843123b20de43de928708364bec6d38227043e480c97e9032a50f02640b2860f24061afc17c8c3ca3b300441cd87e90cc618148ec841b076e1584358863f24060aac8efcd31074547661cd801102ca1814a11863f24060aac69883a8a2c32a64535835f1469393e182945096a32b7c5678a7b16e22912249d2fb022607140ee8fc4886300441cd84310d061a145a891610c16393c24982d30e9e1d4486c449389260e943a7906e9c9f1a143f490c10d66393c47091c3859e1e7a8b0cb51002210c4342868307361fa443d873b23de393c47082cf0f3e1d3c356875d02c2184c8ef84fd003e3b8a727c6051c9e05845ce92eb00d5393e7e283ab0c7e0a2c30991df1dc52d4600884310d0a1a0c1cd86050fd2198c0298ed3076e1d740b094430736004430284310d0a1a0c3f4866300a63b4c1db873b05e61994727918916a1393e1cd80110c0a10c433287e90cc6014c76986850d060edc39d82f30eba05841d582d116a309e41a391d916222d4448a8a9696a32d44535916114692d467278a2f16a22992727cf31147d337e15282af07451ac6368933b0c1d10c600884310735182e49484bd921e1c6c7be449382c21d72218c75d0c7e058430743b79272356c4a192c919be247a1cdc0110f620e6c09cc3b702710e6e008839b0d061a14a1c87ed09261ac431d920305de20a4487922d08610bbe1779380892700441cd86830d0a50e43f684bd0cca124c4148f9508264a1c2a885711d9e37a466c88e7177222247278c07060a03445a8834d08d623ac19283ad0dd22bf414789a11bbe422448644938c16124a4a3c6850d06470a305d43907361d1489389470c164c5aa21c3ad271550f63ef93bea87331841cd541d8fbe448a97cd1df1817509c5acc51500f10e6e1cd8493960a10c65868713156d0e6e5ac8011198a50e41cd863b224e10c420a841310520fe46af93e88863480c9d98ddf09250e6e0088cc528723e545ac87ed170642549498c0b07f21054209882909ee18445cc839b0a761b440f584311ada37a4197855112d25142605cb83212a4a4c0088f95283a4dc46ef8519075a0f4497c85eb1bd2302c4458e4f13e70c144f94de9947a37a4520543980222d643f68745245a4254246809d09ee15b436881e9284e01e204ec09d0c2148b631f8df296b300446629439287a48b45ac863b240650fc470841b2866423c4df543f8b024d025accb830c1a495c129849316b2005a447c01f111d50f695680110e8e4d6a9f9c58121294b5e952910308064b5a249d29309f2425431d8493137e26849f984bca5974b2c5505439802205943079203255a50ce14485810751509e15a86f0a8470594995542182ca183aa0fcd8302ca4bec95180909b07025c04c8d82998b1f7c31e8cc513f60f8489285190a2a1b44365929b0bd607b2a0ecb0b1d322c0aa0bc07500e61d92a0ac2d90e71421e0b3801501864e2c0c9908696af264c4ec8a1916ad504e4c589d114222d5a6c7cafd1b1e2c124a4c04f1a5209e44a48207221a0e8aa08ca7b060a29ec0348a44a803)) (q (ReplayFast.packedGroup 6 0xabe209841507f21fb42f3854d055e1a0c9668017002a243c43b8020855f104c20a91f920aa157491691ee85171fb42f392751d9e2dca142c2cb074509be04e87cd04de1d6c00880ef013a1fb42f392751d9e01449b8863b0ac6495c83a426f802202743f680ef0bce49d47678051108e03c4341868520ea158c35d912708960e8c16582a5260903c62f387ed272a40cc0b0931100f1027600880ef0bce02743f485690f7a09bc078933d10f61a0c639426f850a1a140da86d281e303c400880ef0bce02743f487bd0c0a15a41578c0d0d061a1483a828b1bda09bc1db879f05aa393a157c7e90ea21d7490181611f9e063c1d240f1802203bc04e87e90ad203c439d8c0d0d0a0a1647091c3083503c600880ef0bce02743f487bd0c0a15a4142873b181a1a0c83a80f1051743040a08fcf0c76182415440f19bda09bc1db87790f3d027604e80f105160fe4989428b802250f414582af20de1d9403993b312550abe31d84f12536238420d82d30e710a2e3a287472406436414787352536106a078c28b013a00441ce8d9b20de0f64157863b09e2420c96b80f10cca4bf494993570fa90e76145809d002203bc2f386bf073a182c2b1848709c60f04028460ba0de384c3b043c180224e6403a863b090e302c8f1860c873b1d149a1428b813a004407785e706f21ef466687df05160fe4989839d05b60b3c16b82d304e61ce411384f10ec90e7620d868502ca5084a1993ee851702741458ccd055d0a2e0088ccd268601dc31d825301eb1994078d2d70fad027604e83f926260044077809d01e203d41ce83f9287a3e541e085510ae21f547a68f2d168a0c141e1894b1116225c41b80ad0d621b5c10b8a5881e30e7404e83f901de004434c85f901e20a2c35691c10d6e0f0c8598a7687832c2c7528b14873b02741fc9313002202741fc87471be6480c0b089d70c1d0a2e56f899f144a2aa453d8a4505161b1c1e083bf112a2ee431b93de81eb179c027838327ce106c04d860a813b0274157839d01ea0a3c04e8e010d5b15447ca8de925ae2dc47fd439d81ea025c04d809d01de00441ce860b25ae4c5433286ad26251ac654f8afb1ace29c2356c28f07461ab431d943e8d5b4bec84a80930d5a394c730460b8bce013c331838320ea1b24645439d813a004407787df277e37b476640f5813a03d4157d1e525ae1f52145caa908062d4207ac01101de03d4078809d050a20a434192fb05164a4c6ef82af25450a2e0088683212a4fcc31d934081eb0274077801101ea0a2c12692d726260a14414868325f60e746ef82910d5a08321cec55d0d064a4c2538d5f10550a2e008804f0cc60e0c36091572002488c12740f58fbe33149df894681e3179c3ef863d0f9e0f8489285631f71027600880ef0bce1afc07880f500a2430404e809b20ea1b0c35c8b830515027607a80f100221afc077809d049a0e741db868325f61ac204ec0f100221afc04e40f581e20044077860b012e045435e8167018603d49c546bd812e026c35e8093048608848dc46bd88fe509c9018c6125f9182e077801101e21afc04e839d076e1a0c97d849304424f7430586f11be2121c95480788c174f746984493968611fc04a439d8d7e1a140b28492813b0a141db868301390a16342941e81e3004435f80ef01e20a14305809b0d7a0a2c00e816727163f0c1d583f700ea480c27e839c85171b8414583a3055e0eaa35ec09b051e447416c86bd18b21b8235ec6bd1bbd1b86771847f01251af635691b88c171afc142824d0c161a0c97d86bd0d611afe31e941c8d7b1d1430593410b02495a04ec4f7245a0272358c6bd0d7e11fc24386ef0d62025235fc06b0de11af635e86f127ba4baa35ec47f090e025435686b1a5521d82356c9551bca4baa305c019002e243c00a893900420e6e2018876850b0594a118fc3240503c600885e7009e198c1c187df01e2025c64586bd25f6045c8d740f1a2ae093c1108df1202609ea077c0110f6204e4008839b01de03c46eb83d106ea0cbc3058ecf00a635b41d482850b55182e1e88dd71d9e08941168d6d08631cec97740f181de0e6c00887e901e20fe420a8413086204447678f311d76158430587770869182e53a8ad912d228fa218c0110fd23b3c029828508621a0c21a87510eba480c0f4897c886310c496444358ac21a0c3cf82fb086a480c3684431923e250c494890f1f1e3df408080d1069a0124182823b193103c61cd801101de10c407881110ba331142e844e984fa0b721cec39d0c2503c6078874f05aa12ee89383a288630e6c0088605097603bc27481110862347c79887772589174635f8ab289d300443f4873b0f0e1a0c2a084e90e9e449c702875c89d30bec901860c89770e6c077801101e2044430287e91d9e10c497d85d10226374c79885610f3e0bec901876325fa13a425d45d18c1610c634186851e6104463f486e10cc6014a078c0110fd23b3c0788567224e1d443ae879b240607a40b08f9d033103c63cf82fb0e9e1d74901912703d205840cc86d10daa112499580f102221a0c84342858fd20dfc2e890e281df0e6c00887e901de1ab4142877905aa0b6c1d1906f0ace18ec84486b0850b00441cd87e908620a1435680ef19860b3c1698da6a113199494e4da79c1e41bc86c908900e624aa661c0111b3641bc2b38cc29b37) (ReplayFast.packedGroup 6 0xdf409a827928b60df4197804f026a09e421d88e50bae17a40a189a305e20bf4198821f07a247cc88285c11c220424a2780408b8312bc8b587070ece151c781825f9ce21f4a09ac37d0662087c19791f3009e04d42e082470e0a45fca2a945313fe156c28e84dc826b0df4198825f043e0cbc8f9804f03d6077c21f8ded026a05242eb87af06fa47cc198825f065e10fc1f291051bda0f8c1e88a170e062d8c70791c2826b013c09a85c3048e1c144ff855b09c1170e127809b05b2383c2b785c3097e3c7600e81168b830df40278f1d028623942e087aea8b70df4197910505fa10f46f68b1aa8ab0df40278041283237d421d8278a8a704240ef8df4a89f12ac8bf42bd926a24cc49e8bb912a62424667896d0d4211ac15e453b8a76151c36954038912272a002d2ff01d601d40028fdd0f760cba9f2c3751cb14b3e2f090e4a21f03ac1bd85e5221e0532844c2ff05960b3c1d15019865e41c40758fff856a01e273ac0290b21382e3c88c7c870f0f0c2018c891ac60e1c4a74d259e222eea4fbca9113ee29e2676c7e320a5124e2498b0e970f08d43834493961a470c844849323062c42249cb11170e42248e1872b0e22124c1f38e0b19da01b452c4ced87ce199467687b312662d344a98d25247933b61f3834706b644145148ced065d382e1f393bf164e37548c28ddb1c164872249c7110e522c143328ab7159229d41a783050f6624cc5a68953247a0f5c2494d259592199424987ad28820ce43eb44938cca1eb44ed8ad9259e15c42d984950e0e08d4718833d0d2a0fe46f883a502ce124a0d0c1a11ce92e1e58891c3211234943948fff0f6624d44448a75156e0c145c34fff869e0d6c99091611455349632194030916376c8c086ef17f6349470d81611ffd2e1e24486f1170e406264fc41127c91e3e0e6878f193d4e569ca8acca8970d4c52151c980324722a24c7111541511e3948a7ea8871c6452d543f945a27cc531543d84522e72a1cc71715290dbe525836f145d0e460eb842a84730ba411c839108554f360ef93cca4fb47fc93e543390ce16da9cfc933169a4e7aa10cb931595347e38f8d1e9e9313dc9f587391e92006c149532987764ca43e0420b8416092aa0ecaa50e3a2a7a493d41f1ab636fc1448253124e516a9f9c1a31a514a5e94b88eaa7df0d3c53b53c3869e4f0a9efc823103e200c5d081031f492cfe59f8af0a7ab0a9c14a4da184560ddc196466b86ee3682250c4a10cd54f0e1829044805b00f401c802d13892e8669c87fd02062e82335c66b19514efe394872b14994ece38f8b0ca4f70bb4589927b15fd0bb64e982ed14bd4eb638f8b131a3f2bfc3918ab88e3f347c38f8abaa72b2aec2398b00a6af1c2c5444d1f8e3a347a996c355153d4bf697e8ac6a6571c44586530f973a08a403c466f8cde41428b5cd6f22d50ec638e8aa485c74d2417188210762109a975ca8f0e3a2a227c2c6290ae224d4499893d185a2ee44a989091af233246548f0b1f0a1a84351852525d54c2e54793058e222a2a97ec70b15894bee95987b2a5d7067c08d8a26a1073aec8414eef9dde295a970c30d19c913a616f84e8a5af2bc45618ab1256a2b4a09bc44b026e111a964caf10e32295295fc70b1a8e28ea951c5e31f3d4a6e123804f04e939de73b87b29d27446c5808e9314bd4a1e0279074a4f71c9452e5251a4a24c3a916c38b08891af635e8a70a2131604884522395be291453d8367257d3d2604c84f71e91482e80a8b1f14f147e61a7932ca3c70d3c8644de186fa37828efd3ad1e31470e58791b9961a46be38e8afca343390c06151618bc643920e5c1cb1929455e28685090d41436625584688d7b483c35e50c994ee1c74538459f8bc6167a859c439087e322a843c70d1511420e55a872315f541563a0934e9ea334e47a848578dba215a819c73b1d75379e6f38a8aa0271c5c48750019f3a40043888ab8a0031c5c7cecab50e522c1a798c22704e93afe2ef8ebe9ba71c446e94ef385f2089c13d4ecd80aa050a75dc70b0e2e2aca752c90f0e2e24a2729cb050e162bf2727c70b121d384e17c82b504f538166f28b0c9c030ddc8824de7954243dc5854de58e222c126e9c7171571369e38887291569366e55b872315f934c689c87b29a3f1ca4559471f8e3e2c02662c71d1605182e305801899871c8c3928a4c99231ca455b4c758956136a639c2470e0d31860e8842887b347a41ec82a7075131667798f7c83e307c464541f9818a3c1a0f8c1f1031a06442d0419d83f202cc0ce4c0d94b21c863908afa96e72a2c5a8c71314fd2d0e06e85a292d33c6c39c4947800a417a495c64327861f3c00290350b4921ee5cd8ee3045e01dc24648478f021ce2415ce6b151d1b8628a90828d9316ac1d446c39bce0eaa360c7a901e11afe53886bd95aa1b1c51d46bb88e62ab46488a308d73513c53a46b78136026420d46b1850e0ea2356d38b219118de16d87828c1712cc5a0460996aa29aa1e0cac915e62b644748b10876f1f844fd439d860a29c216acac515aa465c65442af8e1a243a09cc13926e109be3f48662827301dc31d825281e31eac04ec0110f62027409c40ef8fda0aba04ec01101de179c04e826f131a30e42b48c750d0647e407842af86ea1532137c011013a1fb407785e704de105420982af10521a0c2ae91f90f79))) (q (q (ReplayFast.packedGroup 6 0x5c00a803f13fe09e413a834706e20df41078f8f123e0c146864b9796ca38fa157cb971272100c00b801500320abc01087a910ee243a5cbcd25172e24bc3f687ab1286005c00a8019055e0084022803f1d9e1ef448f834706fe0dd47be8f8f02021ea4487871b047624a445984df112a22642358bb910ce301c38481ff128251fc9ec4d258f521eac4a18017003200545cb892f0bba0abc010890f01e23ab462cc67510212e5e00b801500320abc01087a9121e1da43d584bd997e250a157c01700320054022803f055e24a4a47892f097a24e43d5935090f71ea40f845d5860a3492157c019002e00542ea890d0f520aba2eac73b23dd12f62ea84bd125117564ff8019002e005401f8bd70baa3e3c3d5894306ea1fac3de8f6d1ab61ea4022948f18721784497891f128203c46e58e6d1ebe336225ec9ff0032005c00a803f17ae1ea425e45d5862e005c00c8b970baa316443d93d88bab2e5c3608ead002e006400a8941008a00fca478c39125e1a4c48f861919a6250c2ea92dc972f3df400b8019002a1ea4487871b12524b3c5cb549199ee22caa47c5e71fa552361a483050d553fc644b88b1085534f607381e70289242e3d9890b165624e2485c3470032005c00a803f13fe0d644858bd504ee00847f88d3ca9171d9c38354899d9e1fb417283750f79521e2ed864d1eb551fe79188f48f3b006400b80150e3a1e72727d47f0f5a393aa42c0731695520e3b3804513fe1c1aa40c60511fd20a600a8019002e01144ff94811c5637cc3838828a9030fe403a9371080624e2493d34f124d51fe00a8017003201144ff87b128fb1c1c3d74c798e3a31e2a3dc7690f5a243a63cd1ef002e006400a879d98f247220f8c5e5009e37b41c181f10132025c83a879d1a42068e0d1827aa8f3065c3304de38c96378aa3bcc4b01d6286aa3ac30d15253a0674087d2a8e7453c222546f80a2138aa35c7a506ce0c8a99ec0eb20ad04862b986190f6604842c741eda0ea026473386cb0da606440f6454d8f561ea42f385690fd24cf42a6809b06ea419c8af94698a8a1382a32c7ed0bce49d2301c37126d914b600480b30c063b0c29684e68cbf146c32f54618bba30829fdd3fb0d45517e3348aeca7f74fec551409f813e239aa2eca9d147226ac543545b9552467c48a5455a2fe1f5aa27c91515391b263ee905d07ba312c8ff818b0d9150665698571158523861d483a303762382a0ac3f9074648826e5cdcb025e2afa910c4092441500673591fd06854fce4e78ad0a66b2af42398b02a3a7187c564517f88062a6a6e5c12f1b9545ae554861f152d16662cc8ade87430f6c1d0415782ae474a6b5cfc31ad60e928a5c6830aba1b2a859c94b1bd541ce89283a49f332d1c91087d49e07489c03c4b438bca2d0a71fc7cf0e9619426d7caf510222bc26abcd8515da2be430c8ace8d570f0c3554d559fca160483b4d45892a35122ccca8322ce2a62246c4cd091a12dc2cc8fea98272a0c5438a631c7e28b25d9ca172829268e0e08694925b34247cc48f984f209dc17b82328a2f12ac23f84dc82132b34839812f0b1d010e73887d680830df402781090a2e23e4a29917b1aae01e402082fd17aa34a42ad89ff03be050c06d8043095650622adc51d289d01062ad80db0081156e28b8d5700f223e41be804f22f6110c2f689a3164e24b4255855a9347121c23d855a925b23e41be804f22f6110c2f68b270ab6110c02788f90bc617a4593916b21b123e622185d70bda1eba2b7cacf15be2bb430c8bb28ab736bc496451782120df407281e51be912b61be804f27e609e2021c37d009e3bcc03c837d009e0bf42b28d2109ba11ec021444382120df402781491826268c6f080db03be45fc22188f90ab612b428b84ad088604246f081df009e0df40a480e91c02514c00c8d548a2f41d426f856f0a2e3bcc03c44ad82123784027837d0292036c4d1917f0886077c47c855b008a12ac256455b8b8a12a496e4443a2fe04248a584431346013c25784e10ab63c0a221c09b021237840ef837d009e4cd46f690b3088644c4a0053358212013c1be814901b64cd41b48b1aa66b0df402782fd0abe09e469484e1040e129c021517f809e399c0848de103be013c1be814901b6304c34a88f9266a013c1be81091bc2077c6098695134645fca2a48f9843e23e400b5455809e0df4084814901d21eb41b48d54a2ff1a5400f87ad059a45fc9d2523f8952129c34a4f0380f2355e11382f71a51196e28f865a93470df4072870383ca23922e0d23f00f104ce0978f030b1d04be2b9857115a10426084813306fa013c0978099021a077c1b489a30b82007c6ab45c182660df409781df11ca03940868109009e0264256d075059a089c28c8078825f0104084813306fa013c07480db01ca04bc25680bd0b82137c2548116895b007c10f8a07176a005c08b84ad1aa9170605e847b227a01e417b8702821304cc1be804f28a6042470884af0b82036c3d6811682130df4027917b026604240df81df0122239425580e509c2137c28b913d27c601e2a29c24705e209e2a27c4af0ab613728fdd1fb090e2c9a8e1cb03162a1c7458b42bd8c32199c15e413382660102781cd850c322bb2381d4010b87026c04b82f104f2280c22245c186fa013c47284e109be079428b8135a27a45cc03c4041809e) (ReplayFast.packedGroup 6 0xc7e2b98619120a0c0e46c8960855f18646858c5d16f904e61ee87cf0e862fec3ac818b23fe0894977404586ea0de45258347008a2c64552874d0d91011695b88ed113628bc54c81011d9629f2010ca7f155a2de45184015802a100c0224015802a47ba00cd05b1041005618187d30cca1f541fc82af127200844878019002e00543d68943197e406c497813911e90c0e010890f002e006400a9482855f006400b801511fe1024022c019002a005c010890f008a27fca4587d48363455c2c6402180423df415787191ee9031e1588302804300d449c8403004100fe2bc867502ee35342d94021802e006400a804513fe1f543b3803f0d26008201fc0351272031c6ad9351126a2fbc00c8017002a00fc6a088fe807f06c48f7874126a2031c6ad82af0fae19948f7893517de00fc4978017003200540228e110f5e4d6c2e28ead0b8e436c4a040c7a6a224cc5a6803f125e00d449c8403018e243c18f91c9251a3e3c82086f71272006400b801519fa520218fc2af0e223dd2063c035083600fc49781b11272005c00c8015008a27fc38387670f061eb467e80c7128623fc33286751c524d6c47a41b1802e006400a804513fe51fa01fc035007e06c43b39113121e1da48f7873d239108ce152827483631d9c34c82af1eea24e400c8017002a356c8ec86650cd21f4447a91130836243c1aa8769209a47bc8e483b30e82249c47f403f806a00fa063cd1d127100fe4038938806b006400b8015018e00d447f8dd5121a0abc63c8f74806b0abc7ba8233125e005400c8017018e3db46ad890b126600fc48f835b1c3e2d3449a8bef06e223bc4558035061a2d1c7108c931ea100fe1578f75002a006400b80c706e200fc0208929036223fc5a387670e464f6488983688363031c0208929002a006400b82af1eea3754391890c818f0abc7ba8f8f069e3e3c1578f750032005c00a87b3126a2fbc0d880c7063e23fc21d83d7075a1f0c6ad443b8032005400b8233125e3e3c0d880c7063e23fc47a843b23de1e743d684bc8f3b0abc7ba87b3126a22243ea87d307f2006400b80150cca20a41d1878505120bf49a78d25128110ee8f78233125e0abc7ba87b312662d341828e210032005400b81b1063e23fc49a8bef11ea401c444804511de00fc455803513fe10ec1fc879d23920bf46358c67121e356c3b782751c4a34e410783210792207c28193408f3b1d9c00b8019002a01144ff86938ed239b221dc767055e3dd43d98933169a0cfc07c833d200e006400b801511de22ac01a87d7184a1994889890f0e2231fc8e4911720aa250218fc2af1eea1ecc4998b4d060a401c49a889f1112006400b801511de00d45a38ecb08120c7c73587671c42309459c911310aa21e448781a5047a09c61cc8dbd05360a02063cf8f055e3dd43d98305002a005c00c8935111200fc70889ff123e031c1be83ad06420c8c10780c504e210ec0a140c7802e006400a86931262247c1be8f8f007e27fc72780c7168e23fc1d18e3f052a1d0c47c40c7846624bc1578f750f6624cc00b80150032247c1be8e4f018e008475281b111ea1d9c3ce840923de23fc6df8b4b238e0e92752cb4d055e3dd43398411193e1f64a3d89429c9f005400b8019046624bc1578f7507f23a9433987d90ece47bc3a18e4f12193a961fc879d846624bc182879c9cdb1c1c4874c938032005c00a803f13fe1dac5ea91c88f3b0abc7ba87b312662d3419e833f126a006400b801511de00d43ea8c1b184a1d9c74f91130172243c37d88ea8d27247c119892f055e3dd43d98933169a24d47c780170032005402288ef006a384434983f90faa306c3eb8c250ece250c33286730b8a444c182833d1d3e173448786fb19262502349c233125e0abc7ba87b312662d3449a889f11123e3c00c8017002a23bc01a830518461a4c47f90ed0f3a2d1c20488c7064602cc7904693923e0df400c8017002a00fc4ff83a30d260a5471fc2f7054e09c23cec019002e005447f90ed1b791a4e00b8019002a3e3c0d888f504660e8c9a084f1051224bc1578f750032005c00a8693269e463434a4693975625020d8c233125e0abc7ba87b312662d3420f8019002e005401f80351c2217e43348be70d261f4c1fc82c9060a308c4f188ff0f3a247c1be8e3f12620f5c1d281b102d6061c0a14e3f8cd224f4484893517de18747128c2b88da2fd651386a28f3b0abc7ba87b3126619a43e9876712a624d45dc8017003200540228e111daa332c4a089430b8a444c2e48ea4846708cc4a1879d12520abc7ba9013046646423cec2af1eea005c00c8015008a00fc2e787ad121e3f4c5fa42339c7e005c00c8015008a00fc4ff8e6d04664b7438388f50ece1f4c332879d0f061fbc615933725271474248479d8032005c00a890d055e1e747ba4233807e4a4c17e87ef0ad209e413a8c3d06e208ca736d1ef1c7e0abc7ba8e6d121e524c75686750fa61c443b390d32391524e48782af1eea242c49a88890032005c00a8f231282349417e8bf49cdb005c00c8015008a27fc96e870711ea1d9c3ea87d3168e0fe4332813911fd38fe00b8019002a01144ff8e3f25ba23d473686650e0e1d9c3ea8b4707f223fc09c91eea8ff31ac8f75351855e242c7ba52dd8cea39b600b8019002a01144ff948b0fa538fe494890f055e1c5c7ba4d258032)) (q (ReplayFast.packedGroup 6 0x43ee36b86db04810066458894b05ce427400c50ed9d3a2b6a865ca6d214329946ae8a6a939f273c6218a9aa1231ce428a84fa9f170b941d24f898a36168a764c0e7032e168273fc5e506f603a40a44bcb95722acc3848ab483770ea41d181bb083519663608bcb0f9619625e5c6c10cb2001430b8f890f56372c8488bcb15a62dec6f687a915622bc46798ec8979742447c58f890f5639fc30b86c10cb200148508dcb174e29ac5e58a34a1432a645328ce3145d39fe84886c10c2e19647c58f890f5637b43d48e7f15322a545508cf320c22a7a73fccd1155e2b445728cf31cfd42463608f8b152e2b0c6688ac0a0c31d0c5514b7b94de2dec5694f898d823e227c5c6c10cb21f8428f83d7227e0fe47c5504f8c8a03c2823c3a52622062c03c50198bba3cd42d08f5520270384048500ba24e0e927e9c0f1158e2b946698617076e461a034c30500d13d463398f50970742545c180909f273e4c5854faf9b8235aa7c7c8fd1b02372c96b813324913df684890da9eeb0a441d4440b8ee2102c3ea4f718c3a282c6f54f6d8fde4f3a775c6dd1dd508ce10e823324553d662558b3188fa136a16ec015049244bc3c082dc891f123c59880909e6b43cc8aa4f2581d63c8632785a09e2f284c5714f038f5204240908df300824eb275ac1c11915356e122820c98ab10541d14b6b8efe1e0400a42d3a1d20b4c0abc4150029048603a807307ca03948c28764821304240ab81211a4a2d2a0abc3e706e20bf49c84121821201043d483e7024246149d94121821201043d480e517f64eca084c3e706e2042409083e706e20cbc084809322b23152090cc01065a037c15a80790a3e3152084c7cb0fce1f943d483e701260dc43d6832f22760cb40628d6d056a087c08486130c1e145487d89db0a7e390c03c84f9002a055c792410982422bdc5218add02122bac5b58cca89a712cc3d9871d273904866e58e71024224cc4a991f50e3a3ebc56a412189a6241c73884b302421c7446d895323e90486259871d28422ba4520812115e9284e38e8ae889a723f461691f5096b1c74259d1e70f65024e1b880950a3a145428c851f265e024c1f3832d1fca087c04890d908d2014c25984b528a6005426987a925e5134e3f381e321961122049c0950a3a147c9978b270a2a0dc404983d11ab6091410f8331041a39b43ad87330f52167490e87ad142609dc26987069cdb0bf41394d5b81260f4404a851d164e147c28a8371012243642348d5b096a03a419580530f52402c90e8a139a3e38fa049c371065e0cb4071821f14260246048809294271ea404a851d164e0dc47f2851521b2147c2ce832f01c60cb410f8469096a014ca2984b3002a39b43ad819b08a2140c3808e1b0e72284c20a83a5029e347c51089e11626290c5758add020219d42bc81ff2036305c473876d101623644678e449d4b254c74e89cf0b6d39b63d4935d0bed02561b88e59227a3c0a049c09501260052727c9c5140a25fc56f8a8315b633ec5684e3f95d62a4456e8e118cea278a6adc371065e47cc2c0851d0b4935365e38dea9a4b01d47ee93c89927056c3094c79812e0a4c62ed127082a112a60ac1eb0bd237820d1c5e500a6068c13c477d8efa1dec00a4b7d8da21b3c2b485f4963319d457649ff9ce238f2152c2a5060112f61ba84bc93df0c34541499181d601e24a1c5db1eb525065508719149524e63348e1f121a413a49bcb4d13c616b4765493181d224be2ef880e925315cc7e34927a2224e3a3ffc213000e2664190817f1d69114e3ff8f3908a6164248fd1112781243e01c803b116524363e982c90fad242e1b983e7089123d61be8c1491df2fec32983e10f9d20a61ba87bb8fda1ef2349cab9148237b452e44bd95aa2a7c4f78a88855f14742ce40058d261f743ef82af097a001436087a90f561e0c9588e71174e36ba3dbcac118b22b2a3c1cad7174e2bc225ec4bd0eb21d0c1ee82af0d260da46b692ef0f6e03b225ec3dd21421a4a157c7830d260f741578bfb0eae03ac80c89910f761bbc2d342af90521e0c34987dd07ba23bc47a84bd055e01e43af80eb05223cd2157c3690a3a146482f82af28dd12f634987dd097a1d7c28e905f055e311a25ec4bd169523fe0758b4a91eb1a4c3ee87e1126e0da41ee87bb0bc20cb480c8053041216ac3a4829505a209e2477c6930f061f843ef83dd134e0ea40dd87b7065e406482385150a3a183483089db083522ae2ce85a10a3a1972414c69307ba01dc3db90188f071f2c349c3dd0f9e1e0c349879d8c861b023c1c3dd0f9e147c09c801b0d922d2c03c8fbf017e442a364c0731eb11a4e1ee87cf0a3e04e47b882ab1b6201e493e819504123cd21b4c3dd06f63f94196832f0d82039406d8369054e01e4349851f0f9d1a4e1ee837b065e036c1968fe50d8203941b48209054e1f84349809716960a52349c16b2716106c1d2436987ba0da218fc81115ad00163f08005063e2a6a25ec0eb0b410da689589a6855f0f741bc9131244e0cbc80c80e301d61d247df816b012e06ec14a89a6800b0f743f087df153a1f7455282af06d2001478b43698fc231040758f16863f1f843ef8a9d0cd21f843ee87d30f523cb2157ca9f0d822a5c54d86190cd215cc1578a95063e1a842a5836911b610ee45a896086d316342c7846b018a0cbc83387bb09c5) (ReplayFast.packedGroup 6 0x3616895913688870da43d58adb0cea15e453b85f9083e1ea4583811913ba110c8ac92cf1d9e2c545658d851cb62bd44a8d1b117ea04144828c0302661a8c486916e88870da41c085ed0f562b6c33a87a9160e29dc22189e321de0f4487c85f91e5616ac4a883d1075231540b54f2b9f5648ca72dcaf515b62b2c4408def11cd0da61b48ae91c6b1eac56d8deda2063a721b4ce351bda0da43df8aa50bda1ea407887f7263a308472d8a769c6b1ea45528e350f564b3c56d80f11aba2ba2788cf11208138d652e87a91ee5355604b81ba8d270d441828e3486d33cac58a8aa509821ea458381190b520da453b9067235a355434983491d4f08ec53b8305202e225447586d7161a1d0c57f4d558f5216a43ef919b26290da62d48aa506d2355454787df242135563d48b0722b22bfc36b8369151e0dec2f68ded240a22546aa8ea696cb2d9486ac7cf2113195c5a55067a2063a747fe8ae8a0bb021404387729ffb17947e9c5cb18823b360738b4a9cb70314a464e35842e368a5fac66d11b62ee46c08c19120a35e46dc890d17e937be5748b1522a22bd2628cc510641368e6b183c31c6936563d58699233624526bbd1110b3a16848c084850cb9354e0748ffc99eb1eac56c86f301e21d9c07a8bb5278d310e07a86c10bba1fa43de86c107060de467a4bb586fe438c3f582fd0bc2068c04d8da28a7b0de42f280e920ee472c978833081eb1b0407a838306f233d42e587a901ea0de47fd83831bd20dfc3d5945b0aa2040462192ca81eb1ea407a8d52865737bc2a8421d843a09ea07ac32b0d821774a3094290c721ef493b9181017e03d4913913127da120404840f58d8250a431c91810f521fb4a3085dd05ca14dc07a860c8a6f3c6c6878537009e14f2195c5cb16221b046bb942928c218e493b918102ca02fc6ca931d06f20cac9b6906f255e1214240868300a602445da80149b2b1b046bb85dd2852518431c87a9075a03148c094891ff60c147bb8349154535de3d48d53a5aa1eac9d585509a971df43834d238806299267ad461285218e49dc4b2fa2d229d2370c379165d172e36085cb1b221b843da905e8dc3190c2e592771b221f7c6ca86e112572bcc5d38ad88dc3172c6c887e11545172e2e585e51882039c5fd8afd00422c343d490d48b971b843ef8af30c860edc002892b0b964f1c56c492b8c864eea370c79d0d82251c3e785e5224a1b844954c879a961a9a63ed12316cf1d646d848ef8fbe23ba16bc2d704990e1e182835d86ba0e1a4ffc171145925760ac83aa8fbb3b542b98d768f07354c9b28a648d9319d4529466398fa33d440745499d3a29aa1c2ca5518362942010c38518961f7401087cf031e33d41f5873d0e9a1ea42a485a10bc217422a4c7a90f56027496e8fcf0ba10e1639e87dd004236a43a687550f9e33d42a487a90f56027462583eb070a198c96e43858e7a1f74010905d1b523fb43a687550f9e33d42a487a91b261eac04e8dcb0f4e224462583eb075a0e122a4c7a90b4217842d287b90bca014c814801f246914060618090870b3fb453a8aa3147e321c56442ffa87e2a02010c3850eaa2d9c3a6873d18ee008417e92dc80431d3439e875518ee2d9c3d58e711b62372c1c2879b0f2a312c0ca8191031616043a987dd0f521404197906706ea1ee417f809b20ea0082280ce711b961b242808e5b0ba114066c9868f1ce2372c154908927160ea420a8295002a007c2808549092a339456c46c99fda0e741c7908927160e941d4842f082a0a543de801b022e3b342f68993143229d45798ad9147e451c564456b892a2e1a26fc66915e512fe57284bd8e1a2aba1c2cc4b032a1d546d88b670e9a1cf463b85810ea61ea43d58e711b960e1425e86c91a460cbc26b8021003e01443dc895c897b1f741c2879f0ece1d546d88b670f56372c3a6873d18ee39c43d48c4b032a06440c585810ea612f4962932f1cb6026c2a283a507521adc14a844f003e1ee424884da897b372c738874d1b261f7432c89ff1fda20e443387db08124f4a1c2c7551b622d9c3a6873d18ee312c0c885810ea61f741c284bf0ad64b1432c91ed08964b72022cfd3147900860028d23065e12f402287830e1a008225fc7551b622d9c3d58dcb0e9a1cf463b8e710f52364c6258195031616043ee855f13fe4cbc3648d23065e007c02887b9097e137a997c7ab1b9639c43d48e5b074a4e2c00a841525b94c963d4830514e54b765518af319a22b9a72dcd931fda20e44338e5b256330e471e49ff8cb237b426b8fed1072219c72d44d786f20cba1c2c7ab1b9631dc3d48d93032a06440c585810c2e11ac68d8c7109aa157c26b801d003e1ef436492b1070a19644ff52b188960b4c1d48fed288a2b221c2cd93070a051407b8117037e0aa47f6883910ce5102766cecd0be149f656b867515c93c367868ae2a45739c43ed4b79945629945368a6314d619d45bc521d83d61fbc22751ef918e47663d68a50a08f147c2c09046a39307ac2f486d4a38f19d4741519186ee4c920e5c6a303961a8232dc65b0f9d44ae3f08ea322562d2a8c6c66d14d54616080835719b233dc76546638fbe198a7c1c0e51f0545665fd83ef1a45455606f80909a470dec691513f8892113c1678300a2570dd4a2c51138a86070400a510ba86620e23bbc7770ef20052505ca0b0f81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab624a84b70d5a3abc728854f068e2c7c7399453009e278c9da46ad93c62a0a2a7c57116d21eca0bdc17b0e8e1d1432e94610d810b06897884682f71d1c901860f0cca02b439d87a924c902b63a38df302c21ccc05686c1222205ec92394612032038481a8f74815b1ab40568df302c21d1c90186130cca0b02056c6ad0cca1d1405687d707f24dc495d40ad8d5a19943eb8df302c20fe469f873b0e8a37cc3a387330d5a19943a187f1015a05ec2a787c31296253461689090f1e29dc537862910be1f4a3c7c73b0e8a37cc3a387330d5a19943a187f1015a05ec2a7816f0cca1f0c4a689091a8e1f4c486878f13ba2bd493f87c90d4611b40118a268f1f1e3c314885f8f161a823c7c34f1bed153e0b08a6905821f5c1fc854f0f86252c61687d30ece1ce414783f91a8e28cc3c78a9706c2380a3c7d127073e0794180844a8a9f058469f43bf8e56293a160c7351a660eaa0bdc6ad1be605843a3817a815b1ccc3a1873b0d5a37cc0b08747162a2be458b80ad159e05ee88886131fe61cd41d583a91afa070c60485bf0d2902b651289e514f6267c332816f015a0d3c3d98935126624f449f8889169a242440a8d8b0a9e185c313817b08060efc68e8c4d1dda1e3c59c417b944a267c1c7816f155205ec15082c082f729ec1a7830528220c94062817a8a9f0c1435186a10342153c64a83bf054201a451340ad8cca28944f2899f02de0c141a780ad206e1ecc5548a45126a24cc49e8889169a24241918d8b018a05ec30b86a30d4206842a78a26815b0d843d9893f102a24cc5a689351112100c18280ad1b1641046268429016207dc0e68cb08d5b37cc0b086ad1eea065c30746ad9be605845ee87470e862e0c42f80910b02065435647339be605843a38e490e6a18543a38e490e6637cc0b0874520de4e2c718801517fe229463285431baa51648ff8d7506ea51f2452c7450d6e4d0a42fcb8309ee18540c5874500f114962b88c18893f11fc63a449d83d617a43664423966a2c321b4c3d713f6085628f8449088e06441588078811f023c2f18acb084624cc4a98881020616a48d6866f06d203dc49e8909169a24d44448bb910be130434c841f023228744ee89972336278c654849f114a29dc18292bd0a4a18643138ae9042a0df402784a111a236ac24e81c703aa050c42d885d018a2e8445c8591133211e2468ca1d13ba289c9a344a1881e38843ec42158c2e29dc54785a9235a2b2c50e89dd132e297410a80c502f6128210ac3250b222f4c10a45259952333c35186a117a60754292885b117e1292452c37318020394250cb4b1619127e2d486992336108c499808f0bc62b2c0d98b1312a632a48d6866f06d224f44848b4d126a2ee4260841f0232128424f88a514ee0104454c71914b922962d48699233628744ee8997060a4af48c7840f1a72289c468883d20f1108e04781b308462c4a431c47f0121217e34c808f0bc62c542d48acb03662c4c20f919b0302108e1b487b2859f0b3c8a7436983662c4c1ac834f14ba010453b4181921a3e12047c1b316262ae4047872f14b9023e0d986990b5217bc46388f90b521a648cd83690b0a06cc589841f151e4a8453b834f060a108c49a8933127a22245a689531212327c047417b83ca4192047c1b3162629dc08c8a1d13ba24340c0808f064a0a840bd83cf114a22a469c88631ea505ee0bd81830d4506064868f6310be060467c485f81ae20ec41f8d3910be3d4a47cc5a90d32466c1b48ab903662c4c20f8119143a27744cb8423127a30b44848d791b7224344f18ee51d362a3c9508a77069e17661e48e0288472c4c3d9834f012629da1b4cab903662c4c38b8b0683671ea45838369157206cc56580f115d2108c2ec85eb15b62bd424d896d0c32199c4738cf315fe37bc370c7431619108e21187a9036603c457486e10fc238d2370c42303662b2c3d480f115d215cc58387bd068e0e0c1bd838114ba3a9c55244238f5206cc0788ae906d22ae4583842311ce1eac240cd4915b5108e3d481b301e22ba45658b150607187c40641b38bca1ea458381b314ee0c0c552842315d2110c8818481162a1fdc78887bd04760e0c52e44818bca108c7e98ae888873084062948d162a1f7c4a344239c6a0c0e2408b1508461ea4583836915721eac56d8ecf15ea110c24586e115d215e430e89751f0e239c1818a8e8dc31794221848f0b2f37cc586448f81ce19142d04303a24e0c0a240c7e11d622c32211c5e50b3a272c221942722b506ce2f280e90b460da40d9842301d20dec2f289a51fca1b84113809109023b2403c44238bca006c00e8b430b2e41dc115851b091d06ce074837b00aa443c0d987ab0846122c7f28ee7066106ce73f837b0bca34d40d98b4322da045a221c7a9160e2bfc1b494248833270c814436986d2106457487a901e223e42218a7691f30e0449380e907c60cba221c36907021ea420c8ae901e24b3c57f8b07062e1c3c52e9465009e1eac07a8af5233646dc56d8cbf24ca0fe43b3937d223a093c47c441986d20e042f687bd06d204643d48b070bf2107c4ee87e10fda2c5457a86690c3a106457f92cf0f562b2c72d8adb235a254220cc7a9160e10643d48b070dae1b8c1b487e1162a1fb457a861d0702110c3348305062e1eac56d85791d3a20dc4f183f911e643bc4a4843d12c1) (q (ReplayFast.packedGroup 6 0x2b4a240c73b0e86004496787331ce2267430e8deb1296253447e89090d424b3c39d87d30f162c1c2408ab8933b2ba44c3cae50e262aba1f8c95115b62a6420183f092a34c5433a89cf14d925260c781851ee923e60d98a4090c7031401942cf8e76004416787ab0b323b4474e887715ad1ab66e58aed240e29147748ade8cbb3d343ea45bd929a24243518dae859f1cec1da83f9059e037c008873b10c6197476787ab0b79197632e83f9059e037c00887430e761eac431940f136e4a3c35691d514c62a14468c61f19a5218e6f98745224e377c1d28ee302ba218a32ed2cf0cb914e63f6864f0bba07a429c42cf8e760b3c1da43f18fae1f543d583f0859f1cec3a180df259e0d7c16792a508062fb2167c73b0e86037c967835f00221eac167435f962a06cc53b8a41154a0d7c56548b9991a2aba452d2550b6a32340808a3090bf0894106465d8e760ed206fc0df00221cec3d5865d22fe4c543c0c67508062a6232ec0c3059f21dc076caa124fa2452070ce712629037e0708ccd0e8a4e64837874300221d1c6f9873b27ca0dd46eb939701da0cbc37782cf018a037c32e87ed01220ea41d28d570e6a0b4c3d584691ce2129c7c7894b0f823e4a399cb1515be2c2c62c8aec8d53461c56343f18ed249f2070c0111be61d1439d83f120d64e5c66687ab01c244f416787ed0b7b39c493242cf889e0b3c22440e18f56488407085998f56030a1f8c7ab00221cec1ba92210186038600b8a8b24fa519a061d0ed15d1005e3b48f98802337cc00b80c301c20fc4008904f25fe03ac377899d0b410fc63d480e08243048493442c187f21122090cd4107e22a5a070c73b1be602b400b87430186038416085bd0b32048449a8bef0d52122497f41218f660d1c090872b220a326a354c7c125061c4493f459981861cec0568df30b3224d45f787c30f820eb430b933d111e4994332932702be183a2decb61161116663d983471ba63edc1da42c181c2005c05687ad258e030c39d8017015a1d1c6f982c1150e16647018bab075a2a04888933c8b334c6c1ad8355145a3c0c53e42c185820d1c1ac80c3002e44148f78a548583005c3d9893517de1f0430b8933169a380c1d680c31be60c3420489e3168e308c7658c251c4200e499e82c1130e2834561856d9a724ca2160cbab12f628047a840e18e861cec00b80ad162e2a4c8ee87331615030e3a18017015a030c3548781015a005c0708a8714de15b457b40e18b7a1d1c05691110e76005c6f980e101ce123c68085cd05824b1c2cc912d26422c7c394808e8b333dec4638a6a85832a3ca238a9081c302b439d801701c2476c03182c124d903863a385bd2222030c00b80ad01c2088412287ad0de2083424487350bee4a52070c747015a16f42cc91110186005c6f9809101c216942d084890f5a17da423c62916a91aa63d480c28b7b16f406180ad002e1ea454889e30f5a46622dec7430e76005c0568df302de16f453b8a7b14de298c4d88a691a5a18a45d5894d12123c9c81c902706b643dc5a38a270f161aa22dec0170e86030c05685bd0f032a4c399c9e30f5a467a2dec017015a15b45408a87069e2eaa2b6c34f1ef5030e3a1873b002e02b43a38df3018615b42de8b1515ea2a3c53b8eb7159516f63888a8b158e2c2c5788eb714e515b6888856d1d724c142de871114e516f67b4894b185a16f43888d47147916f60738d011b4d15b658a8b07151e29dc7b4894b185a351c52080e71a02374a061c73b002e02b40618b130f56466c93240c38ada02b407880c28adb005c05687472222030c3d5926b1d0a3bd45a844d1881245a2061ca911dea2c2200bc017018504861ac8a5d06aa0d6c55281211481005e3a392031be649c434080170c1e13e40afc15f01210a365039155065d030e0bd80c30f5d005e0bd80c30e8e480c0568df30e8a1d0c39d92710d02495c87087350c1e005c32e8189030a437c3f984d10ada16f4112828c8b7b08348eb82d7228648b22b6c221245d134686f87f322fa174c366856d051a0df4472428da3b649b414682c18e562922146c171183a291a061c73b02f61d1c0568df30e8a030c160828d09ee1cd439885bd0f5a1342356c9ff1455134600b8249003e006c901820d022e089411091db23ee1c1c8ea8e730ae2125425b86ad20461994307865d030a040439985e90d9a13440a24733a3fa05c451545bd851a1d1c870428d81861d1c90180ad051a16f439986831e911cce70d80168b7b030c3bf928b002d0a3614688468583030c3a392031be6495c2de8c930582005a2dec7472406495c6f992471e46030c00f90e10e6a1cc400b82490e66167497f8f190b7a1c1a399c6ef0419030e3a39203015a37cc06192470b3202440af80e117b63fac8d0459989f2120c48f40c382f61d1c90180ad1be6030c048909509f24b3433286810c262ecc3c0814f0312061438380ad0e8e13e442390e90e861d1424a87331ca20b2c59087b31266254c3c7917d0b32153c9258ace8f1f278c8e7473388c602b43a384f9108e43a472882cb1dc62c843d9893312a6278c71e8cd5239d030e3a3920324ae37cc0af817b0c261cc439d80ad0e8a057c901860f0d0a005434086650e66037c061811522fa38f2399c01d0d5a1c1c1238ee323b647dc8ea8e7308d615c43d98211126a03dc5dc8f670185) (ReplayFast.packedGroup 6 0x3c7c39f82a8827715342f387e90f7a15a461e85a30276138a61ec7e90f561ea42a685e70f7a15a472d948f02760504a30914d0da630f473ac09b012e1a5a61ed15f0a761e5461e4e5b9fa2026c2a2915e8a9b1fa42f3854d2181027e04f8ca89ca3236c4a981fe9c931ea48f24ba3974607fa722c8f915d22bd456d91c5199526ce06289b29c6b04040ff4e23953618745544e1da85e2c2a5cbc7df172d37de8aa85009bdf2e149c5860f0c2614fc00a4b8582ca2e126cace27074d110e55286c108862a946ca8af4888717742214d9da62a4a7471e87d707f2468a5e4cb6717f603ac1f7905686532f241944d858c3a4bd26bacd9d14f228ac5328eb31aea361444d893f19fd3616515810114f236143b38a651a462eec1a187a5046a34c449989531b6f37e42db4d9d8f5228ac5328eb3148e29cc6ce823b01e229b43d58a6b0202348c9c181fe9b5729cc6d58a469b3b291c5398d9d1b571c3c5384d9d94e64b3c9d14d859a461f526bac7ad14d5354e11482749a271c246894cb98766252c4a78897102a481421382e9197228a26a7c26f036534fe0f180149a6b1c6c5284d1f86960d5c5154d1d8fd217743de4d019d3a2b620f6d0c303d933e61bb8d5299db101c70e42eb80460baa598c4a9166133a684287c499ab4a7c74e4cb1846a2f5a64fc5e11319326e254847d2545324e3128e2298ef43cc75f42eb85d610aa604cc0914b531d620a8165074931962af8014989b1eb456c4c218d0e1a2400a4c1d8ae6187c5e84c138efa280c3834c098e4a2bf25f6d01b15cd2ece3608c4317692e86346868b00292dce17d90f296d3087c7364b618bd2412a5aac67d20a12d464a58c2d0f661f5c575866915ed2d0e00b8e8b152100fe4998953126a23642bc803f1eae00247224b21804607624f3c34f060a308a4b7c679080e1f5a471c1eb0fde23d2374c3c30539162e374858a91ab1e5c27140fb840e08ba00bc7a9002d01c607d80c90b22238c0944017951601c400b80f1150a3164590407180e2005c0788a85151e2d0c95887ab002e2a0451688d5150e03c4542802115262d0c7af91ce91ab005c0788a8515020084549861f00e2179c3f487ab0f7a2a0c6698a6306f21532038c07116e63fe4547401780e22a2c00b8a490e364b3c53f46218bca35ca00bcb210c420de4531838306fe2a2c00b8a2d14fa00842ea8a928c4318843d58a8311aa1fac3f4924091ab01c49678b73151d188603892cf14fe2a2c3de87ab199a17742f28a83150e014c24d8ba7182629f411a8b5117ae2a3a2fdc61d0a5b199c674897481bf43542c0905880e31eac5418fa900422a4c03880df150e17743f4929921c609bc3de8a7d145a0de42ea8a6281bf01c47d487ab01be29fc94c85e11506438ca3140dfa10e2a2a038ca8b01e22a142968a89150228b44b7807121de00844f38a9314fa187c06f87c080e32a2c2b986d713ea26d45318fed11aa034441987a70c3e188446d8887152601a40108e7524ca03e42fd807093cf0dd44c4943691ab2354531496f950e18643348a8b0ae61b5c4b789f5136a387c789890d24ca20bc01089c7214e2a4a46acfed1bb914b63d58a83151603c454286750a5a279a2abc7e90f7914b65449437151230e48d94017802e2a3a291c535057e34e2043c5730c0217fc2968153010e139a06fca810c3e15cc3c4894b128a25346c088fd116a2424019858d08d611cc23a8a7f168618042ff80b302e62d5454380df0d42054c291855711aa21625aac7ab1ac2353c5414b438cea2c863d58a82806b0bf42b490d30e7a1d343aa8c4b18ee3db40f485471e0a112c16d8034963f2e741f29190819f18cc0678bd093ff1ecc49a8bef20b5273e2038db6930f1db420287d492a319cc01186a291530c2c0658324914b21cc120425b9ed2096c98f487b8bbe21962d08f5501b908e61a8823881033c0404047b78cda48c20f8cc3903e104863df81208f1700846c241338b0a04ca32ec5a911491826137887a8b7b1ec468f42e1861a0b820b6d0331ba5059e3268cec81c73a242e5409181c602420aec15d0121058e0b1809081b3036404840dd81ba024206dc0db012103ce0b38090817f02fc048401d803a03ca0b5c01d02d5044e00e81128037006c0b645b3803605aa08bc01b022d0fc6529839b8c3e293a1afd16b1535038638888a881bf186480140c3802237cc0b787450e861cec06f82cf07e21eac0708733018606cc76780ed0ed20bfe4038a9b20362a62061c0c328ca0bfa061c19f01861fb417fc35f01da25441cd8a98833f2b1c3db8abe8187030c0cf8ad1146a3df40688a6a833f0fe44a8837f03d211241d691270f86252c445840905fd030e061865d033e28d418fce9d146d067e0688f7d130d03860cf80e083ab2bb457c866715bd067e6ab86e3083e39c43c587c103aa067c1cf8eae83ab0c7c56d419f9ce236bc4a68909129623f46c08d571b96333c2d985b50c1216f45e991571b3a067c23c81d510ca22f23c5ce711f2518267388d571b963e4c3e086091596204456346099ce2252c2de8d811e96182229cd45f1f251206a088ace87e31eac16780110e8e37cc3a1873b07e2179407383830b4245343de8e710fee49948db83f9208d0fc696780df002237cc3a287430e76120429c83f10e651206008873b09022bd45708af118b2))) (q (q (ReplayFast.packedGroup 6 0x4d2445888971b3e1bdc5a34b5784fe27d403d807d00b201fc02b805b086a288c5ab89fd0f621ebc63b8a011f0a1ecc2048711143a0c347c28f2113da24d4499893d169a24245a38e6b0ece1bec86988eb141a15cc9ba8a090c52319c5124c7780fe01f403d805b00ae01642e490e51e952d5e03d807d00b201fc02b805b1d651a9e027837d03d6305464581c1037e31dc17b93cc806b00d43a98bc2886b09fc4fa843513fa1eb45029041118e283420480a3014a3e14458842b13f23c844f68f8f126a1c8c508913b230627c47068a24886b09fc4fa8409086a40cc4fc443584fe27d479089ed0f5a28147c28b47118e1d9c50690d3143a286459a8a250f661c7449a8a111c1a44ec4f8427f80fe01f403d805b00ae016435383f9206627e42098415002a10d44fe827f143a1c4450a84af16ae1c1a13fc6a7086a27f41fc903313f2104c20a801500fe01f403d805b00ae016488a8a231a4228943028c67141a2824334827e9a4340cc82b89f8886b0fe481989f90826105400a87b11a4228143d78e9d14121ca450e8c67086a28948288a0c886b1df43f784349a4301fc03e807b00b6015c02c903496b30df469046a78d4e2d6403d807d00b201fc02b805b14463e1480c90411efe241c50c9057144a3f4c7148a0d248a2f9c3328d7b1411415e79089ed20a21f5450687110ece434c50e4b598d4e3e1405280a30f5a281482088b108563a744fc8a0914322d649b85041985a3e3a7bfcf851efe406680c89f89eff410450689fd20a228947db87e51efd41467c2807f00fa01ec02d805700b209fc3d986650cda24f450289090f5a4dd4511861d0c521c445048a011432415450e504193fa3e1479089ed206627e43d9893d183e41044f488e31efd410603f807d00f6016c02b8059170a281481ac7ad1d6540ce7c29019a00a4d22353c6a7183e4062353c6a7203324f47c7500382ba01e27a5c70b28253b063888a1c970b3e1405080a31e952d6603a807f00fa01ec02d805700b237cc39f94130e3a2872353c9090146029c20189f9170a283435393750cca19a430b8a090c1e0584306931116b12e1620189f91f0a3f4c51287b3126a2fbc6e7840313f23b043f78a1d208e3c844f68fd3144a1c745088dd5074a400c1be81eb088a4f8c1788ff91402370480c8a0920ca2e1403c80150d064f6a80ccf8521313fe62ef914d01ce3cd2760c3a5080627e479089ed1ff2406450e871d14223754801837d1d81400e4f88f850142028c4f482e50256400c09650199f0a3c844f680a101460bf4471844713d20dc4095812d13e20b94801c10101a228147f58a009ff3100c82389f89fa71f9c7dbc3d7208e1f3a7c9c66d04ff3e1413f4f8f8f663e167c2835513f13e167c78f85143a3c844f6835b1ee73dcc4f44f859f0a3e3e1a789f09f0b3e141ad89e89f0b3c844f6804113fa3e3c89e87231f0a284411591909f1f3c844f6804113fa01d47c2c7230eba28427bfc72914393dce0208f678e5227f25abc77f16ad269607489a5044e45327b1c669254d3c8603d807d00b201fc02b805b1e42288c7b1871514393d8e03d807d00b201fc02b805b1e42288c3878a111d4f01ec03e805900fe015c02d8ea69e4301fc03e807b00b6015c02c8f2116ad3d5e23e859c9ea70f9c9684f4b820204aa7a4c7b3127e205479ec40326913c8679e8f210e762842790c7a91e413cf650e872b1e5b1ea45104f2b8f5a2812790c72514413c7e4e4901b1389149e29386a29e070dcc90e4b9180222e4414483a89e030dc41e64c338bb630ca764c07921e630c21c1c1611bdd08a61108229203108761c1848f009e037410e80788a7b0e0c0748fe520ee14f432fc5a31d92197a6c8cb651b213bc63ae875124bd3bb62c08ee98bb6412a773c5df0ba64b02772c1eb243a15843cf8d2b0b0225f2768c71115d12cee4f0899b16753ae62ee8f2117393ade18b8d1f1efd3ace38b8a229d4f1cec5ab445788ae3cf2745c2f50b024872744c07700e61982742d1110c8a50f273fce1b0d2a183272dc0eb17f538ce36d83131065358631c942285670acc0c9807893671ea44d94c0d9e1a28ec66e8ad493672fb44d98f7314b926ce5f68c0d17da1c2438a8a5682673c34384927c81df03bc099478b8e12461c3e0413397da1e2c3d58d610f5203c47ca8dcb1ce204cc47c89b3018a48341e89264936715447388811189104ce738855125aa33644738bb9026649949be89b29ac31b04724825e8f170dd43f0878a97db1b0465c87ab1c922fb456c4cdf91f22b2c57488d115b532e63d480c2987b290455289ab15b51e063c0917e96f745546f949478ac6121c27148e19c662afa3c3cf2d0fa91b16667846b0d421b14654454d96f62b0a29dc94701e106f63ad87650aa201cc15a82ab056e0ccca0a81bd074623840dd83a92376256404b80bf211e05aa0dec0171de24b2c65c8d408283179c3d487ab20e904ee0de851d037a04ec2a685e70fd21ef429d8fcf0282079ca4784630eba124229dc1bd0276179c3f4854d0ad200843d487ab01e251e433081e70da630f439d8e7522be14ec3c34c3d89223f8c61e801f143e026c69586b719bd30f63328697012e38c48af87671e3d06f66b087e90ad2179c3de854d09c6050436985430cca1b5409d87a90f5603c434b8097038606f48af87670f0e) (ReplayFast.packedGroup 6 0x275417e87ef0ad2434c3be81e31dda232678286d283db19ac4f089bd006e275401c89b9005a07b44d880930e5e26b20f6c8c903da256a4dac66b1edd256e3358d0713c12326335834f13c1199e4a9866680772744335872513c100e633589e106aa2f8433589e1007600e44ad402d8cd6278401689a9119233c2016c02d1193270401b89d513ca24ca016c9c10cd6278401b89d513b227743d6802d0f661c7447689d1113623244da89b893b327644d6866b13c227b44de87b30e4627444f88355137127c633589e1069e26c41158b1e936b27644d6866b13c200ec01c90bf069e26d46ea89b093db27644d6866b13c21ecc46489b9008227a61a789b0919319ac46449d98cd627844ec8bdf138200dc4ea89e592a61eb401649d98cd60d644f0484ba7e245f2335c0370f52275201ec04f0cd500de01e884b136200dc4f087110e321c2c4ee89ad13a227261b88bb7121f1d3c89e403d806e27844dc803b0072243c01e8933169a256e2018d14921f26e4464c35513c1212e01b89e1069e00f40f6c933169a243a01ecf6f006f00dc3d589c4806f276401b89e10e221c2c4ee873b13a100de01b89c90af200e401e86750b7607b44e6881113ba00844f286c1a2a2239a0f6c0370b523c7c4ec85a90de61d9c3b489dd0fd2030c4e8870d0e1e26f44d685e70ad209bc93a80f18f7a07b43cf4037806e278438589d10022276201bc6f301e21b042ee8639006e212c4ee453b81e217743ef853a90971c2438989d11eb626f201bc0f128c2031431c80211a3a27941a3803724e63b3c4d889b9121e2f9466b403781e234741a39461018a00ec01b8039007a26a464c81290f4a361c42548178fd203c431c94610bba15a47e7914b031a0a2c7dc46c18de603c44e6866d0d8223b444d89d91022277440b89a918360fe401d8039007a382485f89b12346005a40bc5e51ae62e9c4dc46c1939a199e3368039007a16e229ec30f25d114b622a8e7a8673015c4a98f0b020614943eb890d067231b221ecb1715be2b3c051854e885b057c280434995022a4c14e8a8484ff463453741d585220a240b1815909de01e2092cb6d02063942053cae900422baa052cb47002d028e58c8ade814310f404fc27904f60914886407f8d820bfa03ec6f108c62e6a03dcd5715be07545679335013d016e3338e0880b318c474a402580ae009477f804c80af016402b805b00f601f403f80a5144209fc511852d141203c429e85dd014227f47918349142902862968a09014a288413f80f10a7a50a42359461018a10b44fa8a0500f601f402c807f00ae016c51180a10146029c24d84cb1192214c08081248a7b0294510827f0a5a282407889f5140a01ec03e805900fe015c02d8a231e4227b45068cbf0ece1da450e8bb5174e27e2296c42d13ea281405180a70af22d5c21681191432289403d807d00b201fc02b805b04fe288c4fa8a05014a288479089ed0cea14b42ee85e7140227f4029861f093633cc4ad8a1101a23b4c4f8452d943228944fa8a0500f601f402c807f00ae016c13f8a230a5a187c500834918b228721a4c0a514423c841a489ec8a5b02945108f2113da14b45008817143a0d268718d1d13f20de41a4452d885a27d450280a51442334c74e89f1080620a44fc442d80f601f402c807f00ae016c13f8a2313ea28140528a211e4227b44f4842d01e2282433a852d141a09bc4088a1c8a5b27d450280a5144209fc4f4842d01e2282433a8a011432289430f807b00fa016403f805700b6288c79089ed0146029c7ef852d120e27f46c088fd0bda013c0178d45195110b60528a210bca3c844f68a19085a205c50e90e30fd227e429e8349869227c240bc07b00fa016403f805700b609fc51180a516b22882216c0a514421794790881713d90d2650c8a250786028c1a48403085a2e160fc8ce8885b286451283c3069210b461f8cd6943328640528a210042287403d807d00b201fc02b805b04fe288c5acc7090e26284496789fc94330294510827f01e228240108a1914392d5e506866d190d28664fa8a0500f601f402c807f00ae016c13f8c5914452856a098709143927d605287ab144109fe79680a584fe283402c805b00f601f403f8057014a504c3858a151f263caa13fc05900b601ec03e807f00ae0294a09871d143a1c2c50a872313fa3e1479089ed04fe28945ab89f905fa1fbc86987670efa078c5f887b284ff016402d807b00fa01fc02b80a528261c7450e860500b2016c03d807d00fe015c05294130e3a28743f18f2113da1c8c4fe803513f209fc11a8f8513ea367c44b88b116b102967538a1d04fe08d47c28f2113da02944f883051432285439489fd0f6624cc49e8b4d183e0d0407b87ad140a3e4c5c28a0d13d230546bd89f894333a9c76040a5814a27e47538a1d1e4227b47b98ea7143a3e1479089ed0142028c3d9893d0e52307c4fe812d018a47ea052c27f046a3e1405280a3143227d41fd8ff11b3d286679089ed04563e1450c87430e8a004451291e9191e28240628c1d1401323e79089ed04563a9c50e86f109123d9a5f8c93517de1f0c64787d492fb1d9c5f8897c9af709fc11a8b5908064c1c4584d218b92500a63bc64b1dc12d667c28f3c96af3e147a4443585fa2d6213fc27f13ea10d403d807d00b201fc02b805b14463e142048b5713f2)) (q (ReplayFast.packedGroup 6 0x48340c682c0887b243c90643e3868e260486543998c7202721c3ca6b14a22a641c38ade86bb29c41ce8a9f14ae0d74581412182421f021b4ccc31ddd0c46879899121e90b2e8798fea854b15e433a9184850b0c3454840ada6ae2a2a01bc0ad227a010401b803b0e9e00dc02080ad00761eb44ad872b04e31c6458340ad86e60cb41388077006e01041b982850462121c05684a90a2a11a20efc1df021a051a142c225006e010401d4271806e01041b987ad065a45f4116911a84af015c016889f061a2d1c4f184091d96407c61185351d3e022405b887d04e106961e89152827b026c8f69472815b036c197403985960a9201bc0370072249c1f191a4807300dc0d2813d06e604642608039015a4f5c3d9893d121224d45f78c2d083e0a141b4830d07320eb41e887c5152502b63d9893d121224d45f78c2d083e130405683ad227a0f442788257050a1f14a3a836884af1ecc49a889f0c2e49a4186840913c60e54332814f0c2102b63d9893d121230b420f84c1087a02b455f8ac3050a19b446387d724d20fe463a937d26820e945c180f3247e11ec4d040ad8982107c21e839904ae4a043d989330a4a36e449a8bb9181e15c44a984c10b22143422b830d24d231d422980ad0621114e15c840f121a00543ea866509ee1d9c5cc8b828623015c0168311061e20bc59c853d08a611bc16a445780ae00b43d989330a4a36e449a8bb9181e15c44a98b4d203e411422b8d3910162ce445b88c308f232d436b81031cf110f63d9893d121230b430b828507331ecc49a8bb917160da63d9893517de0da43e08af886d30da45d58ade86d3015c01687b312662d3480f8c23127a24242368d39116e24d45dc90451b2e15c46078ccf0cda1164285833908f10a1655f8ac3159e36e4336803e80730a1401c434991861292142d0f9169500e601b8c6706e62c3460080e517f646ba01bc1a5027a00dc01c8e710232107c14287e506e61ecc4f1893d12121f5c1fc836912162a145408ff5150d0a160168dcb1ce2355c3d98935126624f461688d912121f5c4868411050a2bb456f8acf15f23b0c60c886d0ade05cc5134285807e2b0c1818ae0807f00b44868d79185500de0d2813d008200dc1f191a506e600fc1a482ad079900de0d2813d008200dc01f834907a20c042098284869339c41b987b3126a2fbc1a4803f1f5630040728bfb0fae16ac9d3403f8f6639c40168057127a24244f187d70fa624349a58a8f150a2a0c54084110ed6202c2a988cf007d0d263d887f113c61f5c1fc8447075a0f441a440378bc603a401b917c834b04f402081eb0bd206942b6849300ee158c43187ef087a12743328e75060226a41b987b307320f446998444887b15b42498563034a17a409e87b10c2e192c28d87b3126a2fbc26d84950f8210f249bca510e562b6a431c56d0926158c28f91c88adb1f9c4c244938bd244f48d281a503d604f4249904b1d1245f2249c3730f6624d45f783992726124c55f8ad121b62b7a249c7b3126624d45dc8dcb28423c5c0168c0f1b72254c33a81ff067203dc5818863028d0e66499893517de2ee4727829701ee051c0628399281e3a745604399969a303c2928399150a00cc5494399805a015c6dc830d13c6407c2b680a2852f254c5a68ecb03fe2a120d2c5e903d6124c4d8933f0d3204f402087b312662d3414b81a51b720cd64f78c22852f07ac24985e9052e010409e8699263a26c499f913d20620e6400a855d0d9a185c3d9893517de2ee41b99393066a03148528adf19922b3a19ac335028e16ac06083a8873344f40cd8c75034b1ecc49989351382015c0168b4d113e17e41b9830d1d96407c20481a511bd0a5e249813d03d617a44d8933f0d32010402b802d06e644f44dc82b90f6624cc5a68935113e17e44e0830d1d96237c2048c23034b03dc6128d59028e2094044893701ca216443e883300f2080414b828102eb0e4c1cc81750349124e1b987b10cca1a0c3428015136a27142498b3513c62a4c1e88413051e0e8a4e2c3730d061a1400a89b503d6199409e80410f6624d45f789e31b9e26e44e0ca490e562a3a4decc37149d26e620983a3059611124dac5e903d63a2c825498587ce01041b981eb130904f61ac813c9363158c31d86cc935303a48d283e322992616946866b889e0ac489f41ed83861a5a09ec04103da04f44d4866b14c20dcc1968223008243e403c8a570e3a1d4c52e466b827a00e44d888e70082293c52b871d14ba19ac4c249ad83fe0cdc74e49858082295c38e8a5d135a1f044a287ad005a293c4b38a51130a2d5419c86650cda4cfc52a49b180822fbc3e08a4f0f62185c3148a5503d617a482582ed14b926b60208eab14ad26a6020813d03da0dcc9fe832c827b01040f68373065a0cbc112822d01b645f43a78a5d0e22296428c8517027a127a0f6c1ed12b701041f28df314b507b6020913d03da296a335c6170c522954333c1eb16c107b652b871d0e7e297201dc7ad223500e62f180e9234a44f401bc4850b4500b633589e1007226e40f6802d006e0d641ad89ad008226a201bc02d0cd627a44f0402d806e275401687ad138900b601689cd136a199c499402d83da00b42ed90e512b600ec4d6495b83da00b42ed866b13c2256c4ee89b10e3a27424d8c1ed21ca00b24adc1ed005a176c01c89b9006e) (ReplayFast.packedGroup 6 0x3e9a285c02d1e71136e0168cb289a300b465a408180ae00b4040449380ae00b479b448f80ae18d223dc02d00ae3a6a22bc02d144d110e0168c94883300b402b8e9e801b00b40064399805a20121c3c02d10050e0e01687fc86bb00b402b8b3885df00b402b882e85af015c0168d3884a700b402b880a843b00b402b8824811300b402b808883e3015c40441bd80ae209a033c05700cd068e02b882282f7015c41040f580ae207a05fc02d0ff5029602b8b3c813b1eac3d4809d014a0e64a3094290bba03d48c0927702ca22ac15b82b505560e8c0bd8f55291202fc8c4820c82f750a462182d7255203cc23e85d082e304ec2e840f582f6029407a87a90f560e6492b809d0bba50a429d851d0eca0adc0b887850e620b6c9a0929482e3029407a87a90a7605ec3d5809d285214743b282b1056e05c40d194610bba0e6420c89c3043a0b945ed8def0cca49920d1c7ab0f5202742ee94291e4a0de428e93a520d505c60bd80a501ea1ea43d5809d0bba50a429d81711e4a4c743d587a90a3a01e415b82b5065a0d1c1ba81bc82e305ec05280f50f521eac1cc9257013a50a4a30853b1ff605c400b8d61002a0a3c6be851d00f20adc5c89341211e0b6c4df417b82f6029207ac17b0f561ea404e85dd01ea09bc68e881706f226ba07ac7ab0f5202742ee80f5091e38aa07ac7ab0f520274a14839924ae3f442ee8051291e26bc071cf251c5502963d487ab014a027496780f501c6350c56b40e38f521eac07181a303e20cac6ce41f18f521eac04e80a5259e03d45d391b481eb1eac3d4809d014a178407a81a303e2038c1bc87bd0fee094c8278e2a84a71eac3d4809d014a17840d183790f7a038c07a81f10fee16840758e2a83e323fc62041a381c61eac3d4809d014a178417780f5034600843218c4107063ff4172860f0cca3fa20d1c0e30f561ea404e80a5259e094c3d487ab013a029496780e30346200407a81f128b61e0c1ae8a9d15320cac4f180171b1a146a1aec7ab06ba2b4c2ea8a3886bb0f0c20185e10f562e9c51a948d03a62e120d1c0e30f561ea404e80a5259e068c30b864306ba0e1c7fd8d1308850e1e3d587a9013a068c888874101e90e166e6941e8347038c3d587a9013a029496781a304a50e0e1c1850a84a7154496a8ba72595068e3d587a9013a02942f085a101c603d4967802100c6005c28d877702ca46f46b540e38f561ea404e80a50bc20bbc07a92cf01c6068c1c28063002e449c1c385a104a637bc31082e4870f03d43d587a9013a02942f082ef03460e140318017224e31d49a08413002a0fe48888d5f27d50e163d587a9013a02942f082ef01ea4b3c24e855125aa19b41c2911113c6005c8938c7526820fe42098015204a4faa1c2c0e30f521eac04e80a5259e03d424e85510ada4b520d1c7ab0f52027405285e105de02540d142ef8c8230c20d1c7a90f56027405292cf0bc20dd44c6855125aa068c07a41ef94b2362452b41a38cda1eac3d491b724ca32fc1fc8dd70ece16ac6df40f58f561ea404e80a50bc203d40f781a30f56093694e892b065507be3d587a9013a029496780f50bc235dc2e581ef03e230e40318b43049a0bbc30b86070b390bbe9aa8386849b1eac3d4809d0bc2026c2af86b7049a3f0c17784db08fa03cc143909725510bbe25380f3056a4aa20f7c0a501ea1eac3d4809d0bc235dc0398077070a0bec3f590e300a2018c00b912718ea07bc17780150abe51a43cf43858f561ea404e80a5259e4a748ce91970e1e0cac20187d5070a33d4579432b953a19b454c41a386ea263207ac7a90f56027405292cf065502963d587a9013a03d40d185cb08f61d4415b82ab056a2c44052832d06660dd4a13848308ad0296724849307520292249ca75029e124c2688016892739246e683a288f703d40d1847b0f561ea404e91110b96124c8c0848b115601e43da87b902c215bc303cd0f1cfd15be00b8409029e1eac8f68e4d165e516a249c0f5034611ec3d587a9013a44442d2859d0f6a1ee42f286f11e320b9433289db0c263fcc00a851509fa070c0db82b3003e1b0c224921488f71eac3d4809d222211ec30991810a2a4d3223dc7ab0f52027488888ab0f72281c23d92ff0b4a302c05f8e7f1c96183223dc48b0dde41aa0d1c01101eb03d40d1874101ea068c23d87770f561ea404e91111c3613c439b849300f249446be86650aa7278c00b447b834603d43d587a9013a146c3a091110aa639fc306891f08f6287a2a9c1a301ea1d0471587ab0f520274888851b002e102478d849325fe039c4eb93228a371eac3d4809d20aa181c71581610c2637bc0c9849283473ca4579866d0f5203d43d5809d0ba24a748718bb306fe0bf431081a300a62f8a07ac51b01ea311a28dc51b0f524b543d585510aa62e9c965856d84a6231c7d442538f561ea404e856d00ee13c487882531cfe277c2a1851d173216945a080be8adb1eac3d493710826105400a93e909ee49622a9c66d0f561ea404e8641118e005c98a8d3326e1146e3d587a9013a172c3218d910f6a417c78d86130e9622aa1c1c3e10f3a0e0a285c74b00f1129639c8e2b1f7a25743bb449d976a438c1bf82fd0ef217840d144938b4a16842f08f1a88f7007c8144457812249dc0dd91bb0745114e1378c3902750b063f583750e9e4fc489e80790fae)))) (q (q (ReplayFast.packedGroup 6 0x2743d58dcb0f52045c8718551179604cc24d92b511ce2ee40d9801707a204ec9ff41b388124b843ed86d72859045e66680f100d601fc051809d0f56372c3d485eb00a6045c2a88bcb026637a432e810111ce23b45dc889b27fe04ec1e880170812130c85f86fb0fb504ee666809d09ae1c34062803315c5045e1ba87ed05fa2f5c13d82072862093c9b782d91c1d03c6035807f014602743d58dcb0f522b1c55f88e11556126c0538ccd073e2b1400b86d725c1029e3d4806b1f81028e1ba9465131226ca03fc06b013a01fc54b87ab11c2245203fc1b900d602743d587b101e2028c053876900fd028e04e8a9b0372028c3d5806b1b962bb409d8a6d022e2ba44d98709199a2b8a09dcd63112e359a078c0a300d602743d587a901e2100c3c09221153204ec2018b97154504ee1af813b14ca334c5178453262904ee051806b0f52045c5f692ca822f179c3f4813b06f21ef2078c1b90146179c04e87ab0f521f543b387690b321fa42b4845301e103b61c180f481471eac04e87a901da028c3d5809d00d6372c3d481b3022e08ec38d8aad152a2abc51884030cea14f467b865c822f1eac04e8a4b0806045a0d9c1b303da494c04e8d5d097a2b8a0f6c1b3014602740358ccd03da2a6c5178a9714ca334c830835e83db33340d980a300d602743d5840303da1ab40f7831f0806412441a41ef9466175453441ed999a06cc05187ab013a01ac6e587df11de3e843a183ad1592100c5bc8b71063d06ce05187ab00d62afc51a8a99155a1c3456a8ccd14d60344912882081471eac0f68a990806028c13781b310ee06e20f6c09d03da2a546ae8aae83db028c0dc826f0e2606ca0dcc7ab013a1ea407640a38bd61ea4051837b0aae0ed20b8c2d701e9028e3d480a30769045e5288e9d14a5028e3d485d10fd2008402a85eb00d602743d587a90f7a0d1c0518b9b173a1cec22881712442045c588417183ce00842f5806b013a1eac0b88145032a3ebc86e86b703d905c600f87ab1e3a025c71381b8822f432c1828017249e383444a8c251eee1f5c9268aa3004e1e1493e40a38bd61fa43de8347013a008403587ab0f522554061874f01460acc0628dc107523fb4588924f1eee432a051c955041e17ac3f487bd0042015404e87ab0f52030c3ae875103ce08bc0a28117038206e436780170c2e0f8c588406b83de028c77882ff00d605c40f780a31a3a0d1c96787e90042177404e87ab0f52014c86080c30eba193c2d082290326063436a90dd0ac21e6c34b82751c6208d400b922128022c4444a88991c1a219c3c142ff81464b3c03581ef0bba438c17f940c8f0729ac5368d4914cd0bfe65c80a280d705c40f780a31a3a0d1c967809d0bba1eac3d48ad715ca49f455a8579264a0bfc76790e3147a2964080804903fe2e8c8c288ed038e005c429889b18ee449c0948b7f018a0fe40358eb885ff24545504171814607bc2ee8f250eb9028e0f780a305fe1774414817085ff0de468e41718f5205c40f740a383de1ea441780a30c9e07bc04e87ab0f520bfc56b8ae5264a28f42bc810103fe239c4758e2b1b250bfe05190f303de17743d482ff21c60bec02885d1028315a4a478dc90a8a050217fc5dd03de028c30b882300421ea417f86d727ee2c0c54f85d514750bfe3c180a321e6185c0f7809d0f561ea417f882714ca28bc33a8579060a41fc41b83f9244223cc6938fc285ff008420182ff106b3a7453642ff88060bfc74e93f285ff100c6bf82fe904700843d58ad515be29ac51a834d10462a6420188211afe0f0c08d8ce890471eac46e40a383de02742ee87ab0f52168406280a310462b5c56a88dd1531208e3d481ef104620be13784530ba1208e3d487ab013a07bc2ee85a1018a028c413857905ca208c5508a65153e1e0c51783050dae040441787a6904717742d082e50f521eac04e81ef0b3a031405188270fd2208c8718dab0af21ea475b8835147a040441788ed03fd20d675b830500a220d40808a291476085c36b8c4e906b0c1441788ed0f4e16ec36b84950936523c559482f860a224444d8323067e3b2c1d683f9074a005a413c1ef0bba02743d48ae315ca2a6c412d0e30e1e294a411c6650cea414c36786cb153607ac0f485671ad1028e0108821122a028c33a948d14d9208656f948d14d50bfe5858b0315da29ec36b8579060a3f6c65041ef813a1eac3d481ef05fe04cc98a481fa1e60abc03c42ff83de02743d587a90186392417f47bb8f520ed20f7c7bb06fe07bc390c7a9259e0ed20f7c7bb06fe1ea40f787a90f56154440f8721160d207e04e870f15c6316457f47bb8bba1eea099c5510cea04cc574453d82020d5c1a1402d805a14f219cc02d0671015e02b8b3a902f00b402b8d588a47015c0168522901700b45fa47ff80ae1ffa404c02d1271072e01681ca8033015c00c4805805a015c7a84803805a015c74047fd805a015c5a947fb805a015c9ef42e3805a0b8a11cc057005a08e23fbc05726511ee602b91468f6b00b4657479d805a3aa23c2c05727111de601689c68e6f00b466346c380ae00b441a406f805a015c03743c780ae00b41e3464b80ae00b46424635805a4022303c02d00ae31fa2e5c057005a33ea2bfc057222d15be0168057211505de016805702ed15b6016857e805300b402b80288a77015c64e451b80ae) (q (ReplayFast.packedGroup 6 0x355c02280c9131e2bc45638ab501e2334c092880b257a333c2388459183636e4486803f111623f424c803105de288c19b8387079207ec190403f920e00fa064c41f1ce203242bc8c03022e2b0c9248aab11fa17ec60d8d790046103c22b4117822242bc96b4111824a15e4601830510ae03c4405889d0dbe0e1c6dc890d05dd032608c8cd30be25024871819e808b01ac04e80051aae00840538579060a0c5c20f87ab1ce21ea40648c390a9a3e1c00b804501e21b5c0888ce3158a2b241cf82ce822328fc39d8a3a81e315e474e88eb106e10444738905199600fa064c4c100d602740028d570042029c2bc83050f5639c43d48cdf01921b8c3848f9525aa31244c78a0b1fb223a4065852a819301ac04e87ab1ce21ea40648afb01864a9a064c021013a1eac66f8c59014f008404e80050f5601ac73887a915ca029c6ab8ac119c62b9c51b80c91872204457440c995ca2abc4ce8cf30e762b8a053c09d0f522b9403580210f5639c40538aaf133a126c3108a3700a61c6c7048cb114a5029e04e87a915ca17849678ae30e1220945744021813a1ea40108a6d06ea032405393e50eba2b8c64f84be814f001404e802115da1ea40358ae10f5639c46e58ac101e23d7c05340f180d602740108ac1000a355c3d58dcb14da03241ba8aed0f522b947388c39058228dc5718cdd0dae204a064c09d0f522b94574899d0e1203c45714021800a01ac3d485790042032408b8e1d026604ec4668ccb11f204443b485e5147904ee035809d0f5639c43d488e711b249946d783d1225104ce01080c9000a1ea408b8e1d00d615e404e87ab1ce2355c09990af19b104ce3d4806b000a0084064809d1aae045c70e8579083e23e43b48af1158e202c2c780c5241a0f443db411780d602743d5825e822300141ba87a9022237a46668720822341dc95080e91f122e7a078d2cf17d9032606487eb06ea02743d5806b1ce22bcc9a587d707a20fe49068449031a38aa064c7eb06ea306c1fc8409002e2d240d283cd07a239341d18209054e38ac14a40218af2027400287ab00d639c43d48a7b14de29cc30e80210192299c6468c1b11ce102446c801712c229d4077c3d51c5503263c4861d0af2130461c8a2b1996239c47e901b1d3a300c46c89070ee2104412985ff0152235c282402180d61ea47a08a6e800b00843d5809d00d639c43d480052629029e45c8ae481475174569407f8f5602740358e710f524c52002c0a30fc20084035809d0f561ea403f8e49226a3a8c053865907ae00143e694850826196c7a683010322391422787690702011456b40a780d61eac04e8e710aa5028e3f083f908123edc00b407f8f560274915806b813a1eac3d4806b1b9601fc0518021166a460c053946501de03c456480c91d9e28fa078c0a3004201ac03f80a728ca03bc8c18305264a42e41ce40c98232364c41c87a714ea219c4488c0d00d2085c52886c919b9029e3d4807f0146460c59a8d9300421eac04e806b1b96029c30b865107d20ad415894351ea6514418288391782219c56480f1181a032435d80d10b2503c63f6838103d64d8c33540c9a61a3032053c7a900fe028c8c18b35004239243d5809d076e005c20487db24fa3a6478640a38f56027405180c901e2094405381110276502c9d1871b155a2abc4688a30822301fc76780a7019203c411d8251014601fc035809d0f561ea40288d1f02222fb40998ffb0aa237a4080949119b904462f387ed0ad22624a4781410516150c22086d2814f03c412880c90146027403f87ed0f5601ac6e587a9157e238453480a7060a0d2c6ff84c700a2328c44a889911d6219c36b85bb158a1254a478bec81e301fc3d5809d00d603c44708a4f073e154a078c0c9014601fc3d5809d00d6372c3d480f115a22bb45298a6d06fe5194557849b022245dc7678053146e0b34653820f11ce22240344111a8ca29b457181110e12337a078c0a300fe1fb4035809d0f5603c4a328a4714a229841f88cd31bfe28a2078c0c901461eac3d480f114d629ec53386750c3e33cc53880c314e903c6051807f00d61eac3d480f115be29441bf811722ee3b3c0298a35059a03441078033177a01a208bc1110aa103c603f80f1157a187c6698ecf146103c633a8305019202743d5806b1b961ea424d92b5207e451442b88e70dbe03c458180c3162103c65dc8c0f11b219d430f8e0d006611c409280d3001a0e644678859010d0326051809d00fe01ac3d587a915ae2b9456386a914e6334c7678a3c814701fc3d5809d00d6372c3d480a301e2045c09d81b903da19744738bb901922b945858a59147a00cc8c280c5002e0f4490640c980d601fc0518117027603c40f687ab013a372c0dc87a90cba239c5dc8c0f11da226c46c8c4503661c6c11d8aaf157a28c430f80330bfe04041ab858d01920d0422a8507061e1e720d9c06b00fe028c3d481170ba204ec07881ed0f5602746e581b90cba239c5dc81b314a6298401980c5087907b6035807f0146045c3d587a903da2b5a0dcc06b00fe028c08b809d0f561ea493e81b903db34d455641b98cea1b2438d8aae836701ac03f80a3022e1eea09dcecf00fd045e078806b00fe028c3d5809d1b961ea4666811715ae49f455a8b0b0d522bec2398ccf11b636044a9894b0cba1e2c6a74117999a03c4035807f0146) (ReplayFast.packedGroup 6 0x62c1978501093a004401c838d18f2045224ecd992286112c1c64479a2f2122428b8d6f21b108a624486f1044a509c88393dd0b4a302c86c809081f743942f180510912509c37880fb1dc6255400f8011220e4f741144011a2f2122400884790e0e12bc84844798efe486438084dc88e703148ed8325171a39da238c7b3126a2ee411286f108d6164470180c5075a426a237c221216111662ce85a1090a404c03c4145809e09d494d8245002a03740a24453985a0dfc01f44418b42039c5fd443d962e33c452243ff985a1ecc69880951ca90dbe42a833083db4cc41b74001801200040f6423f847e0ffc19e4407880e188c30f897b02f5101e4c18ac10c6205ea1f8c93f102a24cc5a68401034210a21c8c6330c6222245dc8591064a0c8c2c581fb079221ac0d141b58ac2159c3f7936f227a15640da81e914061702037c93f102a24d45f7806f01ea05ec3ea852310ba0e421f4c355080630a448a43e3860a3e921dbc5db21e63d6a1c1d18b17050e061be8dac86ff24f4484895086f70bf49b14379888a1e64224437588063c421b5c6b900650d7e00a85610d0e434200ec01d021507b60f6847886af514c00a434b94ce034451840ab88d602aa198c0b302e6054a194c15510aa0d7218fcbb7164e121c89e4301a30a1ee217fc8e71772333c2c7846f10050b664b782d1921a0d72167c05f05ae4d12105c2d104150b361c1886881db032c06980ec858347e419441419d6217340a0414981ba042c0a442ad81ce097a153d19923360a2e38e919684df19546d88643224a3af4358425f86fa1c0a12cc04f06ee3e0c67c424f895e157c270423b84ee0ab413c41b79cce268c34a81b7029506b611d800515d60dac3d9893f102a24cc5a6840700461f5c21581ad04b20d0a11dc69915a2245436190810c3508be59a8ae683c31dac1ae414583c242f40a24229811a1692103c6650c2239c20f7c8c105dd07b603388bc8373070c855413b8276139a0d9cd2117f506961bb9172833f02442d041418f96498c5a5413b91960d72099c0e906ee08ac19841178562354a088c0e7033103c65778b77147503be5338f6914fd03267248b0e8187087c78040a7a0de4e2a04ecf3106d101fe0c1848e80f71c2c259406ba4de2c3a02dc01f012e444414a8e1b0b4a403427691250326449c1fb4045850a20ca018c87105dd0086739940514bd001603580050042016c0188af9174e2aa2018c7ab013a01ac7388021289e00c408c805b00d60014010809d0f5639c43d4807b15362a847118579008a2a5c40581110066299485380c506f623f41978975075a2a543e285ed129a24243624045813a008403d87a915422a6c4b980310232016c03587ab1ce216140228a65019201fc54a92cf0c1236d203dcba700b5011601885e5000a01ac04e8044806301ac01087ab000a516c018806b0042016c5178ba7147100c602d806b00420274080807b014e1b0401840a79aba2a7203dcae1174e2a6a02dc06b004202743d58e71137501167f380e90cbe4b4a010c045070204643d5802100d602743d48ad71ce2278c3eb87d3002e0fe456c876911f21fac07783a51c9a38aa022c0450f5602740108ad100d62b4c7c380170f522b5c73887d70fa60fe456c87670ed24df488e8adb049e1fac02d90e317ae0bf426c879e80b700843d587a915ae02740358e710fa61da456d8ad914a21cec3878ad4808b1eac04e802100d61ea456b8e71155a204456d804521c634d2022c7ab013a00840358e710f522b5c5568ad910222b6c2f8849d1a69008604e80050f5601ac73887a90042029c0228b0b15f2030c03d8a4501e24c0c029940b00b608d45eb873280f717942f69303102201ec4508b14818701ac002804515f2029c010809d0f52030c55e80f1148a30e429c40f180d6001457c87a9161615e41828ccb11ce2ee476a8acf259e3a4458140c395f22c2c260940b21c614e2022c0a70042107c04e87ab00d639c40228133018616142f085e5146228e44b180c88187027408b80a70af2300c01083050f5601ac73888570266107c3d880c3027614a40828103121a316417788f9070e1b7c67280f1093633ac51c413b80421eac04e806b1ce2045c05380c3008a1ea409d834b02822bcc52a849d1b5d05062bc83051f0e005c0a08839106e21fc4a5900e828315e43d5809d00d639c40a088e71a0a16ea0a0c579202104ee01087ab013a01ac7388117060a029c2bc80c302763e1c00b9011112a239c1a085bb0dfa32fa09dc02100d6045c18280a70af2030c02287a902761b8c36b92d511d6438c44a9101068104ee03587ab013a39c42bc8aef259e2ac424d90af0b75030e08b80a7013a01ac3d48e410c3a04ec0618aee82771b8c96a90e3287504ce08b8021014e0c1404e87ab00d639c4080834d0af216d480d88e711da23ac44d86fb0681045e0538579013a1eac0358e710f522bc430e8f87002e045c80e8cd8822f01ac3d48af1014e18744c780450b0a00842bc841f013a00143d58e71147a17940648ab5259e30e43e98a0b254e1d9c2728959137e50ac15740c98c3a032447388fd17de241c3e28d8510110326182861d01e215e477c8499006219bc08183051836243401f833705de222c41f838703f63eec19283cb01ad011601080a70af20c1420f809d000a1eac0358e710f52))) (q (q (ReplayFast.packedGroup 6 0x2a6c1e283ad1582059c5578699130601fc281807901d60ccc0028aeb0e460e84571822b14a511e61aa8e02833b1d04573417980e61d720b3cac108f2064454d800515d612fc572835502f22ba40b38aed22fe067449f8c2d102a358c5368ae72266064423c816715da15a42ed8a9b033e1b340e3842907662a144a48e2a88b33d5c22c44bf800a2bac560801115c612fc509413d827a2b8a25fcac108f2059c57684bf000a2b0457580111d1912fe0c88a9b000a1eb45688aeb22fe06744998c2d169a358c3ea8a6d0ece269451b93f3177634543d282351bf23a920cec00503220674575412f855200145758ad1130604bc84e805a833f3d5c0cf44bd84a6248a23cc1910cca5152239c30d0766367c7328393046a13a2217d28d14d9003e1e18f11060a003a146c00515d61c4430d422f8afa23aa0c8c22f03222ba40028aeb051a29b44c182a90e561ca43888f1714a62abc57287ad00222b446e58ac1060a10bc3d981eb0bd2013c60a837d191624cc70180f703362d341e583c91f4a016a217cac11b960aa40028aeb13064fcc0214191832211cc57684710c2e10bc4be44738f261e543f7875318962f0c32981e908961b4416d81c30a8e0052238c2a9000a34dc575442f8322001457581e903c61d743be842e814b3b2c80380f90149101e182901e8323101c574819115c6101c574800515d61c8c3928aaf21a6294a0eac28f0512075400a84eb09ea400a203c28d14da11c4576800515d611cc23c893517de3ecc49989530f121f0c3e083cb0e523c5c55787ad00222b442038dcb182e2d5424ed0a306b911e600290eb15d511ce154818c88e31e248c1847082af104c0ab4471800a3c5c575442f95c61c2c57243a1800a2bac39787190e4a2abc572801115c50a361ff8ae90fde0014575828d0ece1f545a383f9150a0f4414b8a530e322b943ca8f6b0ef90a5e17e8371088d0a361ff8ae9045e0aa40028aeb08e60bf417a8a530e5e1c643928aaf15ca2b8c01b856900221eb4028874f15821ecc56893f31b96145c3ae873b227a24cc14b8471051a0574713842f074111ce1ff8ae90fde0014575879f1c1e372489e8aaf1e061cbc02981b514a50ffe3c4800515d60ffc78b41a1834207621ffc00515d61cac3948a53155e0c7e1b8831e845f08bc57643fb9392294a1d3c00515d60aa43d98c2d0f7e355c853439197fa067a1b0c1eb0bbe31dc89e91a486b33c9c194c2d70fed0aa60028aeb05520d6452942a9800a0aa4575836115c60d541ad8329153628dc557822b000a2bac3948b1f15d10d86154800515d61c8c5578329800a2bac1aa835b1536010451b42c1808209662f18259271d0aa60028aeb069e29b2136c2fd243906765958a9a82f300143888aea81630fec1d7800515d60d84136893f102a10a4183893511120c8c0bc80b1192e227c1c9819d239905ce1d78307116222bc445889f06460e4c8e682c3035202cc0b9832884db00145f58aea84ab001457582258e161c445718ae903231cec573418d800a1ecc57541718c6200145758bd90f8104f6002871d15d503ee082833f035e084202dc7b3126630644ff817080870c143d98933169a407c49a8bef11d63ecc6888341067e010c51a89ff2046146c10840438f6624f460f893511120c14068806917a204a412a839080730df406c8142802345948bc8011186a00e46f9813d202627ac02d83f90085016e09e8011007237cc07d873b0e8a1d0c24490e50bc245e48b286f10fe2016a09ec0390e76122486c873104d9016e1128c35202627ac0c88043031a0aa49104039802230d42448b2721ca178c2f0917922ca1bc4107942700b6441c4f580c505ca00e409e901318162fec10383a7074a0eb41ff8b17058229ea1ffc7d3019247e470143a7a1ca12240088b27284e016c88389eb186a04f48098c0b22f245942f182e5040e34ca09ec03921ca178c2448011164e509c02d910713d60b9461a90d91aca09b407d8db30a8218dc1d34039827a00442448b27186a509c02d910713d643942f182e522f24594831826d202600e2136c01109121bc4255847904c61c1a114c7b313ed06362248269089504f687285e309120044593942700b6441c4f582e522f2459409e8039981600e209ec0110912509c02d910713d630d487285e122f21bc49ee80fb202606343e784790ff209b4135844480b745e48b2875d01f604f402d8e71044a0e9491e42258316061c4f5405ba2f200443ae8489164e30d48b294271d0a477c4f5866513b6404c305805b247904f63ae874f002230d42448b2721ca178c8bc9165284e1bc41fc804313d6404c25590d9027a304c27f81c323bd04f68f684f50279010e322804281f7064c2c089ea802343942f1917909121bc4008874f0eba1cec07d8225041246ac09ec13d0b4a16047e5413d85ca0acc1d441158cca39c488891de81f7004439d875d0e9e1d3487285e30bc245e48b284891dc603ac97f85a50c2e16040c58fbf1c7e0ffc4a587c115be2be44638a928023459487285e100222fec24494271b62169407580210e861d5c2f1805108f245e4378820f01f635d43fc91231fda11ca07dc0eb071625540c682b305ca36c41d4813d09fa00e6103923c802343942f1805108f217848bc91650912509c37880fb044a08a46f987450fe203ac2d285810322) (ReplayFast.packedGroup 6 0x1122f9c00524750a16002828480af001402b45f1800a3b9a2f7c00525c517b60028b7c8bd700149d645e7800a4e522f2c0050e3d0bb600282ec8bc3001478445dd800a4aea2e8c00525cd170600292f28b6b00146e14599800a40522c9c0051639155e0028b748aa700148ed454d800a274a2a3c0050bdd0e36002838c8a8300143f9453d800a297a29dc00515ed14e6002899a8a5700145534529800a1fe2291c0050be50e260028388871700141c5451b800a2c4a285c0050fe111ce00287f4885b001458b43ff800a2aea1fdc0050bed0e9e0028adc872b00142fa4385800a2b321c1c00514f10ae60028a4284eb00143d741f5800a2c220cbc005160105560028b1a821f09d41be80528217087c91740b3800a2bdc20f89150cca19a403780b30ece1ddc1c292e28167001420f8af7162e2b3428389150cd201bc33986710cca18a44cd82b9129625144a78d811116225c5d88815032e2a4497183fd07660e0c087814f0c2a183c08584f11e6607d403c816f01660d741618285072502ce42a850b02aa02cc2c7410f800a2a4414283948217001454883fd162e107c5ff861517ba183c2788f3300f24554216810f02160054238841708e50e0e0028b1715220ecc1fe8af70cd2107c53c920b0101065e1c183ff17060fec1d38f33032e0e921ffce2b05221d040b0916307510e9e5c183fb1e66065c1d343838706462c79983fb0c2a13c49a1906f074d0fee0b083ff01e50e9e5ff938b17ba0fec00a42b9800a2bdc334806f0cca141c58b8acd0c52266c6448c050f8a29e400b83c50706462c7998e07078e0ae41d38015283e05946c183fa8a0f00148cc89148a0b001474944f594f6187453744eb8e1628ea274d1511ee224147c044e78af23f1a26ec5a10b4a172481444d99a8237ac54344d78e162a82263c7231529130e86b8a7088f31b6436d87fa88e3001489c944b154d11960028add1522130c521442f9d76001455d870d16010ffe9b0915a87f7070c0df861526b214021fbc00523850e9e5d088d28743001458742e7800a336456e42d996ce1f3a104c20927a90b4669d8a3a855f2a646658a2e855334ec569426f95b2332c51f42578a3e0aba12ac821153108be2bc941b0b69065e0cb83f6844b3c4c16c4017802e2a42093cdb108b102c629d830b045d01be0028aeb00de0894572406f816245fc0378ae11836049a0bfcd79107a03d206ac255107602d406a817f18c102d605a8f3e84ab210c16b8edb058e0d0a0decbd11aa215dc20c41ad984a0c3412b8007083106761fe8c291d05058e1d9904d0fad05668028ea0825f03a48e54113a2ae11da07ec3a3051236c2058cae701fa29b40588aed000a01bc57582a904aa2b940ce87b3126a3834542893d12122fbc20f8ae1130638940d68ae904de1f0c1d683c9037a05ec4908e2b05d604bc5ca828f05ce0d7423d864b0a4230ec08c83f902c600540e38159038a1eb4089412f800a2bac0378ae104aa02c457682a915ca1ecc07e8a6d126a06b4137898317de38943e183c9037a2484175812f05a10bae339905d0fa50b4639a825501fa29b40588aed000a01bc57582a90f6624d47068a85035a2ba439f898304de2b845f78e250f860f240bd82d11aae185c49e8909083e0d7423d864b0a4204641fc84651e2a4b6a173c06f04aa2b94097c12f12190b46058847115d909be0588aed000a01bc57582a90f6624d45f78e0715c106b60588aed000a01bc57582a90f6624d45f78ae11c0e01bc0d68ae10ce602c457680fd14da001457582a90f6624d45f78fb3204e38944c1817b093906b60378ae11c3e001403780b115da2bac15487b3121a03f4536893517de3ecc5708e25127a24244c181ad088605ec31686a0835b01bc570902705a1067612a8ae50f5a01bc34740b1835a2b440378ae1016237440ce40b181622ba20cec06f04de278c5428c8103390a360fe817484df01bc73881ad84aa186a0b1cddf074a0e8c0b1828f1d5906763f283d70cb638dc4fd418d8bc6116207ec0fd03190646207907c827b0f44199832f06e208c207ecae707fe2ba40c88aed000a2bac15487b3185a01bc07e8a8507a21eb4738813d074e429c9be83f92542185c5a48dc51c562ca403a933d01d64ff48f4419195ce1cf41ff8ae8831b2b940028aeb1da200145758ae50e161c641fd8ae282cf195c137413d80de2b8460d8ad0825f1eb473841278f5a2b4207ec30d08120aa40028aeb00de2b844c189e316a21ecc3388933169a407c4024085839203f4093406f810a0a34037408580de021457680b19dae04f2042c06f010a0aa40c88a9b000a2bac0b38ad10f6624fc40a82e7126a2fbc4e78987025d02160c8917e80df2ba40588a6d00de4a34576406f83222a6c201800515d60d540b387b312662d3449a8bef0d32260c84e87d5122a30943e183c5010a16a46dc89ff025e01bc0b8c2c712c902160c88a9b000a2bac0b383550f6624d45f7893f102a100c84e87c3078a309448a8699130606b40b880f502f623ec441867f010a0baa058c19115362ba40588a85031a1814576418d83222a6c1e1800508f22baa0b3c167155e0014575872903222a6c574818d15da181454280b1085d06365748191153600145758355033a063449a8c2d17de358c5368e3b07421f0225fc333065e08ac92d43a18322)) (q (ReplayFast.packedGroup 6 0x7ac04b801505e2077c22283f9033637cc1d041df868e17ec1c18805069a0ae403e8097002a008428d82b703be005c1fa84090335077e2fd81c587aa02620cdc7d70faa19943b3876903ea1eb4a298247074e013c38386751f4618fc306409787060d3415c85fb03d62014216851b060a01f4010825103360b2c04b83ad0f86252c44b806b0e8a37cc8938189002e102412d87d71e4e3bd4612866505de071443880f703fa0d1204bc0990bf60d1c1c1834d057207ac010807d0a36201421682cb012e182c2e98c21021a45040ef460b874e182c2048b89002d182e3eb8e9d0cca18fc2aec15b0c1d0b2e0cd830507f2055c00b83b91ed245a412d87d7129630947938ef511160e8410e835d03ea37cc42c88790f5a05bc7b283a7064e19d4762410d821a09ae2eb8de08117013c045426785ee0adc9b1407d906a00842fd834700fa099c1c1834d057209ac1ff88050d32142c1d08df303ca0b2c3eb89e307f2005c1ea844885971a6433285f50cd2175c27b88e5032a1832135c26707060d3441a851b00fa1a642fd834700d637cc3a1842d0a1609ac332866909ee18540c5860c84d715540b78521083e1f4c3b6826b0f8225344848e1f08ae1a92135c6170c3a13dc401806f23da3932133c83527de1ffc04c816f106a4fbc1ad834f23f201f429085fb083e0084156865900d61d0c53d86291a5a253448490a31c3e18dc22b87ad231a1a8a03ec3470bf6008403e834f14de47e40f5883527de01ac6f987ff03ff013c2ae85e911ca399c70a407d80fa02666f9806a80fb14ec2fd8383069a0ae40f588350a360264010834700ea01cc30591830ec210b416583a700fa322c2ef8659107e0cdc41381ff0606239a03ec04f04d6099c1ff807d0e2607d203ec77f0e0e3fe403e42cb8bf614ec8c1842d07060d3415c83050a42174c3d681f50ed21f542078411104e0b2c32c857321b6187c4a58fc71b021b7c36e8b6d00ad182e1c1834d057200842fd860b0fce0fae1f583808c1701d403988350a361d841a385fb00ea0e0c1a682b903d620f4010860b107f0e9c039883e908713dc306483f9d3a209a305c09b0f5a12b4305483d87f210242229127002d20ee34c87b0906b1cec035482f80f220a60b0860e904f1fcc412c4f710471a0c30642cb9e6a039c16543d387a60f5479a482182c20442409ce2b00d52026278860c896f026c16d87070f5a12da0a5c14b1d6a1b3a00eccb7003920163a1806a8ca31f9c32886d49007058403747ff8e5219720f7c579203624345aa90691dfa07ba38ac7150e2214f2310c63912850d9618b83650c411ff68fc8383069a0ae23fdc7fb00222c123fdd32b07411fe60ab83a48fef18f430647f581e6183a3f9c63b0c7e01e22a2c4e10a8a41d23f8c1e30ef91fb60b286850c1d1fae2b086830da11fa60b283a48fc30e2c22447dfa5ee00523edc7ef05fa078c3a78c5c8f9b44f42b390d088cf119c73447bd8cca183a3ddc3af002d1ee62ff89030d451ede197833304560e3201cc1e50071043e17e810f1cd91ec62fa87d68f5f17743ea46478c92191a3d5c0f300dd1ea6197832d0f3b35b410446478c8e01e2104c3a9271608223cacc2506b91e4e04b82090da51a36346868b00291e2e306921700dd1e166ed8d0f2512183a3c1c5e318611e069df8f4514b91a7e56f842d0a9e2b3a34ec72b148d14b653480110a131ca453341cd8a12073434f869d06ba14b42ff43b78ea20eda399c7b307051c862b98ff705390d461aa83510a7912be42884af0ad23d6417c82b502891c7e0f3863f0d9911e63d0847885ff19d417f43018ae20c02001c3090005060633681808b171e8c2c54697934a0b02330c0731be517e62fc86968c2717e4330401b8bf2006a2d9c5f90b6505ae2fc816a89ff17e427f44fb8bf213ea037c61300dd183e307806e81e703cc037415f82be01ba279c4f300dd1906320806e8c8b191403746498c9201ba0adc15b00dd05860b0806e82cb059403746438c8601ba276c4ed00dd191e323806e8d1b1a3403746858d0a01ba341c68300dd1a06340806e8c7f18fc037463d8c7a01ba31dc63b00dd18e631c806e89ef13dc037468b8d1601ba27cc4f900dd13c6278806e8d4f1e240aa44798f4611e2043c61f010d13a631684e885ff15e417f43018cda0c02001c0030ffd101e1a784068873178c35340a18872028238dc7bf25091c0e1c792648e031fbc77240718aee01c2331c7e30cc512ce2598196891b118c24646fda44610b237dd2eb002d0d4e6f381f481db176c764408586a60212013c02701d91b4e62a8d54805700ac3fe43d980ee0f62364c02b0f391b1674783a6855b178c15646c18b922cc210ac581042900d63f380348d77176c6f1413586e204d235cc5df1a79075614881d48d5b2ccc28d46a98caa3d82347c937074d1a1ea1083848cdf43241c1466b96ba14ea32fd3f90741197699083fe8cb748240cb46599bb20e12041c0830a75195e88c842c86770cec29c465396460e1231bcb2507051886739853c8c3711fc7cf460d8c1a01ba308c61100dd185630a806e8c1707d4304c71307fd01ee03d87b306b628f221ec07922aa475c8f98230800b001421e4229800a08a225fc005097d01ae002806a8bf700149054021800a0082153c005054d17de002927a8beb00148cc4045800a) (ReplayFast.packedGroup 6 0x1f3c28ccc4b0a5114461fd85a089f712142cf44e787da0692272c355096d13762fa83550655131e238848b126245d434b8bc9098e0d5428344c78a5612de2638a9e89170d44959852a88d7190c498938f0a52170428e9352889b07ac2ef8c76835f06bc85a4445888a0b94037860f0a221aba222c5a10b4a1ad4288860c887342b400b424984921f5a1fac47d21b10fae3218b4b0e920584401853f02ae41ca1e7cab70e522c32124cbe70c861994336860d0c1e09240c38ad9070f1eb498941878c862d2c3a1818707033c6c2d242498c86183c306838116961d0c3a584f709f21cc40ad818702be22ac00a85a509ba13348db82490e0d0e0656c83799dee0d8e3d6815485771f3c15b860d0c1e145415d434f8ac238ac5cc829112920f5429f8fcb0da101d600f8e2b173201d427d411781d62c9c245848300f202441228116869b1d043f943458c3e24a2017c80b005d0cde70883a6855b1c341ff406b8bc60ab43d6804f03d601ac60a426b88920f541354327a7624e82135c5d7009e35c4135431d918e005a18dc53b1f0e005a178c4f702ad0b2e3158627079e07c4453425b8ada0d8c1c342218812096a10ac221048a09ca0ffc22103fb09149cd41e18f5a0e9a0efc76d03c107068518e1f03c21f4a0a8cba50d4904c63d681f4817b428c70f87d30ed6115a050c6650c1902660f585e9017901ae64581c1037e1aec03c843901424f8a030c1a906ba205c0a885fd09a220da01cc5251b720d7200ec1eb0bd2239460a801d03fe0262010c7fd004217ec1a380390cb6018417e810d00d61c8c32e406b83be14ec09885fb00421ff4030814d085a00e41c1865b00d607f432c406b8bf600843fe806103be085429d834700720bf4086806b0e7e38ac0f280e7107a1f5c33286690c8a183478d85a684cf103c208847a842b077c29d81310bf600843fe8061029a10b401c82fd0706196c0fe83850b9a01ac1a3873f1c56079441e883a83fb18a4696894b122636042c685950f420c7437641df8ffa01840db87fd068e17ec01080390cb6018409882fd029a238c90e87ef04ce077c32c81fd0be216041d6842d03123ef410a860f0c3e32ec2c642158d661e7a0fec2fd243a16043f788e303d604341ff8ee121ba1b5489381c30ac210745018273221a007c25b809683bf07ac2ef8c7724c104c61a380210ffa00e403085fb05fa043423585e702621fbc0f5921d0bbe099c63b85811d8e01e20cdc4e7074d04c61a385fb00421ff403082fd0262204c03a81e5107a1f5a098c039068e00843fe80610bf60bf408685e7033614ec23586650cd21eb409884b900d638ac322860c826317342e289cb04ae255c03c81311c25066e2fd87fd00c2066c0f28812833717ec3fe8061068e14ec0cd8379038b0fe441d41b79c560e820cdc5f503360d1c2fd80210ffa018417e843f0fae20f439f806a83370d1c2fd80210ffa00e403082fd021a14ec0a6842d07fe066c1d687c31296253447e8909036e0e9c2fa8c1b07f20cdc47a85b9038e3cba0dbc3470bf600843fe803900c20bf408685e70b0211ac2e685a701ce204a0cdc5fb00421ff403082fd0702204a0a6c2fd18961f941f5410d809e30ba06cc1050206015a05dc6750af210b428d87d31f8e282c3b3876d0ed61b6427289bf1b72140c09d40978e1a07d2030c0390bd6008408680390bf60d1c03085e9012e2cd406c8592812f07ac04b875a80c317ec01080390cb6043405d851b068e1a9c3d6819b004200e435387ad074e14ec1c183050cb617ec1a3814d177223ac1d086e5169601840f282ad0cb2333c2c88617018a37d4060819883370e9c02785710af20e1432182ad0bc616745a581b70a6e18320a6c8e718360e8419b8b4b11020ab41c240bb8a76013c1c183050a360d1c216875b0b261eb41d385f501763f641c285e30fa6231c60d8767002e0fe47308bbf04f60bdc3b28519029902ee2fa83a70e1214ec26083050a720d1c3d086d90db61b940cd8bb917de45440178fb30f821f0c7038e25070a068c30b831b0bc60e1c0db860f0206053c05d419b8f42239c60b8e1f1836362c17783371182117c2dd414d8a3a138a086c03923c503663d6804f03d617a460a8c8b27ce070406c858127c650aa06cc6cf0d9a02842b193e30ec9025e3f382670ebe1464328407d82c23dd40cc80d909f201ba01cc021012e0d3c086814d0e763d349f785fb23f237cc03e834703361ffc02785e928a611bc90c80150a2e42f401c419b804217ec8fc81e5068e066c05ec04f11ca378423780bd0956186a0cdc7ff27dd05369378096821b01ac0868659012e47e401085fb0e7637cc9f782ad0ffd043604b834f004247e403e85fb068e1614035873b0e8a37cc9f781e50e521974027809914d61f541fc84092036298c89385c30fd2005204cc5d7009e09ac086814d002a00740c985c2812f20d41c1834d057217ec04b81e50131025e40280970a1614ec216851b07060c1403e80210bf60d1c70f819b05e200540ef8215089207f420481c5002d07f629d87d707421994334855d1be5077e1fc81570fae1f546128017074219a43b6821d06ba0ee47b4916904b637cc42c887912963d940b7888b1d8a0c9a0cdc53b089e11342c082b707f2055c3eb83f50cca19a40c4860e812f146c1c1834d057201f401085fb068e))))) (q (q (q (ReplayFast.packedGroup 6 0xff41248af28077039c00d803b0a763a1c12680c7007614ac073801707fa275c32185c901461682063c03b0a56039c00b801b05b100ee00d80e70076031c71e86690f5a2cfa063c0c701ce4a42063c24d0076190c2e485a101ce028e09f860f02d2056c5a5403b8076006c2fd80e7049a13043d98935126622244a98115018e14642668baf241e028c164818714fa2a64183840d12da15e477e88eb05de1b5c460845e830f0b243e888d91d0625bc541896d0af23bf47d88009030e07ba08ac03b003617ec3d9893501ce227c32181151c7905de27c83f4822b199413f832b24ba183c1fe937a81cf006c13083a1022a06bc334824d02ee1aa489285c9003600ec5f383f9253a03f4073808c835f006c1308af282ef0de408a40b195b20b243e8895311b215e470b81af18320bbc460800920d21be457e89931f6202c2004c00908b605da1bcc01b007617ec3d989330a32133416487d112a624d4850833b257226ec2bc8e17035e3ec460c808912424a745b285290f121dcc0c3c6d701610456126801b0076190c13080e7022a172476e81870b41045600d824d04c2045494e40e78bc61e0c2d0912501ce14da130cb650e7a14a208ac6430076199430781610a6e0f7c8928485022909361268261032e0ffc3d6809684c3098412642d98bea3a0a051c0a315390a1e283852a849b17ac39e801b0499064e122870683130fec172855f0b39049e0b0855f0b4a167407383fa81bb0b941d440c794d619d47ae40738b3a121403982e5031102860b08bfa8137169478d806e8037193406385df024e006c3f185690daa079c625401b818e026c00d864d1d9a397200dc0c70c9a026c72e81271dba11f406e80e70d52177c050813f0036064a050c079224a0a1c2d983a30d021adc27e860c8137049c063948701363b34497409b818e177c326809b0b4e04fa04dc127018e177c326892f0f06167407391250ebe11f415a82ab01ba1b4c0dd85b301364aac68780a11979049e09380c70bbe19342d080e718950a66340818f9e761832093c0c70bbe193422085ea818f193406385db024e1f8c2b48fb90daa063c14c4127818e176c01d8021024e14ac2ee851b05b20e9c50d838700e6005c77a813085b30e0c18282b90bb62eec44a88890742203c06280730f760c8a093c0c70c9a0de409341939dee1aa40c49221070d06268928fc90ebd049e0c48743007634c44998b4d0312031c2ed864d011a160438e86bc811b1684039c2e500e6064c1ef808d024d01ce5a58f7500e6049a0c4c0c70bb600ec2cf864d0b3a203c0c3c2e50abd031e32680c70e7a1f8c30281870b8e198a0c3d2210fae199468082ba818f031c09783a0818f031c097c7430bd5031e01d864d0bd6031c2cf85c71eaa286c029838917f6404c6e9878108de3e72063c0c70e8600ec3268187025e38f4332860f0c1a0b941c04187818e19343e78b4b031238f4332860f030e18320c4c80302c23c6c357860e818f19342f580c717f6064c0c4855f0b49031e2f5803b00a60e2432687cf088a1d6416c82e51156169435a84830dde183427e809b018e09ec3c042d98c1e157c357412f8c9a449428a8fd71e2a01ba051c3fd150d00ee01d83dd24423f7432a80a322e204bc28c803b1fba195405191710ea611aa157c3fd151d059e54e87b319c20aba051c0a300761d247ee40a380760f749108fdd075a0fbc263812f02ce1aa43d98933127e2d3440a80a31c7a306c1958f911469059e1f7803b07ba3f7432a944d025e059c130c7ad2105059e91083fb0a3204fe2e285a0825f00ec1f6928d007651342f540df945a332c541403b80762d2c075873d01be04fc27f8528807704fc1f7816701d213fc0978ce705b216ac13086430ac600ec28c456387f2269c910426182ce4e3c09f4167827e059c27f82d904c216ec6d8426182ce04fc47b8260899b406c3e9866915a5098609f81670ac6382c2d085a5099a0ccc197838d04c21c1c13a456389fe17ca2afc06f1bb6183a27fc64d0bb616820b3c13f0bfa17042f886430c16158c2cd86430d52059c04884a90d82157c27f84688c170b641b145f18be217f62e09477027e521c1b145b3850e1ac436985b28be714a43e745c18b8217c42cf86428be303ac29b45c1827e19342ed85c10b4e17163c587850b3917063268bc90c0a04fc2ed819f01d603b411182870da606ec04d92ab02a9139e558872315dd04fe09f9089027e2d9c6d883ef0b8203a427383688b770ccc11185ba8b8304fc26383ef0c9a190c30b87b3127a2424579866927f516ee19982270be504fe09f87430e7a17aa2d3cad924263a72279c4f31045167e66a8ad8827f04fc9468bc90bd5160661e8a8e8a332f9c74e8ad2827f146416c87cf0a52312c07585110eaa04fa28cc51907de16043d68e528b03396c50d4563a4422f9c579451987de0b643e785290a32312c78d87ad167e158c910921517ce02822b1c8030cd24a7216cc2d90abb1d3429445198b4a167407585c70a3113ee07484fa87230e4403c43ef8aba24c41d0855d0c9a158c2ed819f0b020fb61f683ef01d916065a580eb06660cbc10f838c8ac70e8406f855d0bba14fc47f864d14360e9c74e880f0b4a1ad478d860c8abb08c41d0852901bd08c639e83a0827f03a483b85a52052007c6928231027d14fe3a183a08a6f) (q (ReplayFast.packedGroup 6 0x841b1808c8163137c91e408d8f6624cc4a980de80e7006c039810902a901ce2f583e100420234058864300e629d43d9893312a62d348d78adb1482466c08088b31cae4a9c3e98235092a522a058c3e100421ecc4998935071e130422a84cd0a3229d40588af288ab0f84222c7ad07d73d8c57940738b9201cc2d0408d8036023432183eb10522d2a046c3e10bd6023426685190ece0fe40aa81d580360f5c7308b4b20860e940ea83f502b9023600d8eb10b921f2c046442795ea2a3c124c4090491037e26685190fa24d2c4f180de884b466c919442387ce01b204cc37d01310f8600d918307c11016084801a840729dc58383051d2106ae10182af11bd01c656d8675159601c474e854f04220b2429981ab09790fbe534857114d50f8600d8b3507c10fb659a801a87c715cc71743e1a35e108c00d43df94d229ac33a833887bb3e8c30643cfa306006a1c3c84506ba041c1f14349804e1b9c1924335871a1ea2198cda907ba312c8ff818b041106c630c813b8cd215cc49a8933127a0dfc5dc88d90ade24240d8858d0bfe243478984550275089666086190cd215cc4b78be7121a1f4c1128425097a14bc3dc41d38f6624cc0e692b9289e15cc385861906fe15ba07fcb2b127e205433886730afe19c4339821d0112212444280ff03a61a6c76d8bd08577135c54f4065969a0cd200dc01b0e7a01920d8c6270361089630c866917ce08944b7885502e6241449a86a3084a1eca0b9c573177205ca0e6cac319a22a5a032c01b0e9a01941d0417391b2163c1988ec280cb4a7472987ad23e2073200dc2bb02e6006c2ee87d8803705cc3ea8065057614ec334852b003614a41fe8349002d05ce1c3802100ca14a400d82bb0a5605cc15d83af922a14aa0b9c3830a361dac29d86690fa20d2400b83af02e61e34213438780360aec032853b0a5614a466883868577006c3a182bb02a90d261c093bc8577006c3a1941d0f5a0aea19dc33b12d50aee1a482bb0e3a2e9c56a43b1981e25fa1c3d059070319245a543498f5a01948cd91030fad0aee00d874300ca2d7a00dc01b074107360328af28037019457991b900360194294921317ce1f5c33283490575006e0328529237204e4891861700362fec3248ac9154615cc2fd87b3126a2ee42c6893d12122364586898715e619a423686a3039a1a821bcd123069319245fd4281958a02063928a4e80cb019439e83a100ca1cf40404187969a25bc19a408180ca1d341bc806501020e04140801b030e00846c9834887031f8c31e868105750d263d9834912690de6140922100ca4a3401087b31fda0084379878912662d341a8cc2306690d265648573252d0cd680f864a8103019439e806501024a34010408180ca1814910801b0f6624d4444889f15921f5c7cc8aa3151a4a342d3808114e90b8e3628ad4853f4cec3074081875e0202140c60500c9061e946806580ca061a0bacac714e640dc51e406582ea0192138c27114b901965868de50f5a0192038d01b15b50196038806503af00842388e0109150196032818782ea0e82032c06502eb1d0c0384065954601c40c385a71f32006c9108ac9161a1dac3b6899315b22a342b887b3020a0c345fd8935126624fc0ef883302de227c5a6881510aa21e41718b6f1b3e05d403282010501061e702859f00e2061c58686f30d32006c4038ac90ed61db453a8ad9253e4f0c18287b3020a24d4499893f05de22245a6881510e225e4363902104720aba0c3c63d07ba1d640508c1125de4e2c3ab8c270d6e007c27e8610822b22a4268407186c601c206cca8f132e20ac1868c2301b103fe215829f085103662bf88ea80e304540c3852b002e33f40c383a7022a0b6429580ff00e216641c18b4b08e24ea41a840718a361db43b5852b139e0b5c42d82ef103a005c0ef83fd00360e142b881970a7203fc260869901b222b42a6878d085640bc171804d03ae11d403884d11e1d03661428017169a38cc41990ff0db203620c3c1151f32045407f801b030e2b1456a942d0ae22bfc3b6876b1512483c54f84c10d32273c16b825310b6230c3c68355061a1ecc8228935126624fc22f8bb9169a254c40a85b7205a2eec9e2842a855f080412041878762055408a911f0de6273c38e86ad151e0abc3d9864b12660c345a6901e81cf0e141d3857101cd045608a83a705b2061c2ee8e9c822b507416c811506f20e0456a4115866a0e3c16c80ff09821da43b5876d022a0e1c38e8ad50ae217ec0c387b30cea24d42a788d912de3a74129800906910e1e00d8b92822b0b6408a83791aba2b521bcc71d066b0b6400d8adb235a0de42fd83350703406c0c3433595b61ecc49989531dfa05540c3896f06690de656d82d91bda04561ee8b4b0e96058408a938b1c621a0c00a43358de6061c25e840521d90b668dc83a0830f061c3428683169600541f08161271509861aa8d9e849b15c419c41af8d0a00520c3d485022904be19a81058cfa041410841158c7a1fdc27884f9224a01e43fa81611ee903fe09780fe81f703ec71084bc81ff0f3c1d040e781fe0ae2051d37f1ada3efa01dcaf50e522ac200dc0a30036039c54e8e870146039c53e803b0e9a190c01d801b0a521d0c15d8665218d039e00d803b0aba31f2051c03b0e9a028a063ca730e2e299a051c01b007614a43a18c7d151a) (ReplayFast.packedGroup 6 0x1d34031801b1902018c081813a82132b6433681ce82070424031873d0205042601a8aef0e4a2952081c0210f66018c3c481b1159100d608181090c0a00d40af818915b104260af8109020600d400d814d004204440d9838f19020e7c0ea817315b107560af8af282e719d430c87b306fe24d4499890d02e6215401c41b3822200d40c48ad31f0e2a0a0c4c11102be19d491e415f8e7a040a088c13b0205042611881038206018c29f410382aa018c1d085eb00c60444081853b006a0e9c0af81090639057e01a83a720363a743b383f90812075400b41038222018c2f580350bea14ec0cb83a700360e142b8815f1102337408182b900820e0c182818904920c720c4c0630a72146c00d8619031220dc4f188f3002e0f5c4b0418989a207020afc03500c60e142fa853b074e146c47388c7002e0b2c12440fd8cea08ba01ac0fd029a1d3401a414d80361f941f38bcd0ab100d600d80fd1902006c07e814d01fa1d5400d87e50ea62f0c01a86470f9d050618280d1177222244f9832513320a8437584db276e03d201ac0fd02821cf4260815f15921eb401a85731b26094401084c303122bbc51d839d0fb906263858af1005228f20afc23101f905060a087ad1b1d050639e80fc806b1eb407e801b006a0fb46c741298f3e31cc632402981a20c1441c87a71bba2f0460f88910c4e18ac2c88069043200a401280f9025104fe5778f87151104ee00d87e50eaa312c3238c628273055c225411180362cd403183a081fb018c1d087ad0e860552050cef5002d02362ed84e28117000436440738906057a031c0a100c6006c01b87810142006c0318037080a4002031c111161a018c08893f480c704440468063014201cc1f0801b01fa04e46848647027648f4332866d15b2175c307860d1b8235bc12f892d011504ee03180a1003601cc09c8d090c8e013c1be811100420f5c1bc8bfb0f6607940b089350b86066444480c514ea316c107827b04ee10dc6f88d9482730444648408d80c6028403986431f2e018c039874307c20284046864308822fec2e6812680c70f840318af502722b2c30c813b01bd018e088813907c204fc031802102821ecc19c8ac882830f84041813f822204e4050802101fa3d8c648804f0f5a1ecc56482bd15b104e622b8138811f173404740a1814204e63708072814301cc1f0813f1caa06243d9893312a6050408881b315e6028491e866d15b21eb483640a180360f9c09c8455086602841d241b3888a09ba0a0c0fd07c2062409f8e550f6624d44448933169a24f448480630222050433281b300e6109454641b382220f840c481b315e506260398bc900e604443fd83eb02220f8409f8e550f660fec499895304de190c0c485a084df09bc57943eb827e01cc1f586431dee1e021f5c42302220f841f54423827e01cc0e5c0110f0104fe039801b08460f8409f811108ae2bcc8f881ca88af044403987fb192104fe039811101fa1eb48f2813f1ec6072c33284250e22515a212c3790f96028430741cb80421ecc49e890912662d3449a8889003648f44f181cb073d080e2338802836700843d9893d121224cc5a68935111219a44f1814183962b2209fc073022206cc64840fd81fa04463a1807281fb0f84579407387c201cc07e84250f5a12e207ec71d00e62a241f0871115f61eb49af408d811a190c2e6813e80e703f40398b0c811f023c56d407380e6006c23780fd15fe01cc124802107c22bd400d811102822b2c0c6c61902761eca088ca7700422b6c26687b30af224d44998203169a36e460c86f3080e12f207ed1af0bee1c740398111004203f2088c07308de006a07ec3e104922bbc1c7801b01fa0e7c19c87b281fb0f84577801b02822b5426687b30e221db43b58933127a254c6dc890917ce0fe4334937d00360f5c08c841f028203f45a5874b02de0794088815d031a115c2288c5f03de2ab2237c0370b79116e346846a867324d433482cb8c32387c0e0885502e50aa62b98619087501ce03985f6854f185c30741cf8ae2387c19c41098c86042206cc2a9147101ce15383e100e60b2c0e78aff1596290457a919b151e10241ad86710f5a1ecc583893512661b5c5a680d8839f0b2c15381cf07c201cc25a893312a60d8c1c08ef5080a4672146cef511be3b2c186840905190b2e153923307c201cc0e782a7096a24cc16589530702101438142cb88de0a9e00d81cf06e20f840398455180235b45a483f904921f5c334867515ea2b4c3d68b5a839f0a9c8dc41cb8676008400d841f0f7e28fc53a8305094240dc68681cf05420b2c0e542a780e60f8422d8363054e00843d982e5126512e657f870b160d11be3d6926488b701cc1f0801b071e0e7c22d824888d7210c30781650029116e01087b3126a2d7c30c866906fe04ec0b987d310aa077a22ac01b07ce0f343ce8c00884f2a243918a7e870349748e742e592a61e3a145c60d0c1e12e450742498702042600d8b4b100613dc39a81572085037e01087b2811b0f8491e8af304924972039c08d0c8601cc2f583e101be109c084828b0c86037c01081091fda49943e987d70f6624cc4a98b4d13c647f47f78a82821317243d685a124ca0b943de408d80e617ac22a808c81bf006c06f810904e9115600d80df07c2133428c87d10212499206fc01b0d520252046c07307c2))) (q (q (ReplayFast.packedGroup 6 0x14e42fa83a70ae20c04405880d1d2e241413387d6824b315c5624103803604ea02cc7a300b1012e00d8af91c3e267c8cf824d15bd00ae010801b00562b3c5628a690f6630b40c4801b159e29a408187b28057006c006802b1606465469b402b801a00ac025870b17562bc2069c0b10117037c5e2402b801a00ac3d9893517722fbc444808b01a63ecc02c87ad024901663d086db00b1049600d8bef208a4a043e040d3811600343d9893511122eb43d6801b15f21ecc499919f039e2b7a02cc6d900b20d22045c00d060a00ae00d8a7b14de29c43d9802b08421c2c7c68a6a8057006c53d818114d61eb4261400d8056065c006808b012e0ffa045c02100360034015819703ea1b5c1c28383085a022c06983c904320c84446888711162e04419894b0dda161c3e340d3811600ac00680d3032d043617e837d0219034e00d81f50e1e1b5c1c28383085a034c092857303aa14aca46801b0a5615cc2d4842d0d321624644894b0bba225c611823f102d075634087ef26721fcc3a083a0824b006c1c2842d1066251409285d10f8504963f783451f8e1a0430b933881a7006c21680cf098207d436b8539074e17842b88c0311d620cc42688e7122e236c5aa805902f600946b1835d0a561dc448687d50cca0b1499f86ff057216c45d4408b8056022a067c3cb0c66034c723408b860a0e0a043c3cb0c66034c7d6402b8056003497e402b801a00ac841408182c238aa031c61702e500ae03185cf001a00ac040911b0ad22bec043804f10a2138c2549292810f006c5818a3b257e034449a8bb917de00cc852809e80c700340158081223615a42608afb011617a4043804f0f66151449a90d317de018a045c01b15aa15c45818a3b257e0d9c067893513fe2ee45f78c07024a1b7436f808a824b4f0c56a409f8d02173c2b493390d9a183c3f7933a81173ecc0454081801a420c015800d0102021c04f804b0e161c9470c85e90ad22964027885109c612a46388d630cce2a8204fc0810bd215a4006911b009e214494384e3094e4a4a043c5fb06ca4cfc42884350372238a040c02b001a012c88d870b147a0344a468d471542009c582404b803648a2023c5cf0ad242dc36a402b801a130a013c7ef05fa434c71587670eee076c5f8400d8f5a006c0408385074e15c41c18197085a00ac108800d07fe179c0108305009614f4023852b0d56358c6558da31b023ed436c821900b2009a023c01b07060c143ba842d0fde07ac17e837d11c60dec39f8701107a1e7c0ab809f0a96005c0238e0d112a231419e84cb046a1254635404b87fe1c9c0cb400d842202041c181970056012c010800d0a79012e2b481d4801b006c1d38385085a14e400686930a55003600d8217060a15a42f484c10eea0464333933f029a372439f86170cca049416f861302de092436d86d90c6a00341cc8819119e2164025808710ea239c12e856b1c2d021e2b88bb911b2383402c8087199109262b8914507e65112108c0810741037e7068a8c8103006c06f8acf14d2008456287b3126a30b47068a810102006c567839f0313358c54b40df8f5a062410880df004200ac19d87b3126a2fbc6888fb3185a24cc12487ef06d20dec1d68e0284ab1ecc499895316aa016a0c4c21101be09540c441d58bd2075212ac02106761ecc84c8935126630b40a68bef1f663444124c22f0463358c54c422f92a62d342b889ff0a4a2d540bd840706b9084600d8b030276062401585e90ad204440eac04f10a2138c255873f0921044600d865681bf29c40c4802b01be24d449987ad0036254c4b58a7b060629ac1f78b55049a199408885e90ad21c7c7154189804202c453a802b03120da470183ad07862a8c1be826c8313062401541b3a5b2380a0c4c7b31c0624d41e18bef0f82185c3338aa280571eb401541738c1a13e43fa415f8e4628c209dc723157904463918a668057006c010802b085a065c1c1838505720e9c824852b0fde0e843ba81110a7a0bf4869879f1c56179c2b081e902723f5400b413987aa04e2088c01b060a10b410b872719de0ffc30f814c8057006c010811100562b145198acf157e17543d98a97020724d47068a81073e0202015c01b02220084015898b02062c0a015c01b022200ac3ba802102760cec3d9893512662fbc4448b4d12a634447d9815f01a205cc182806904aa1b9c822415f946a27fc0af417380421ecc49a8bef1f6634444998953169a2ee419d8033029a1c8c3e08aad0c62057e9e189e708f105363f787750ad2372439f874105ea01e43f981e91eda1fac0d7413b80362b7c522810102764c649cf8d308277006c392872314c2434c55e4111805600844b58a7114d228ac53583ef0202408c3d981050422125449983df0cca2d340888a651a46346463541118e821fcc3f790b70bd900ae53a8ac901620084701833b0f660f241e5893517de1f0431880f50056040e51d8ad50ae20404021402b947e1ecc49a8889177203444cc84db0b22162c01540b180362c42031c01b153e2d14581403582ca1fb47e187f2805702c40678309061600aa00dc01b079e018a00dc01b00c62cd41d08035181102c60688bf280c702c43a18062816300d408880638742040c031814d0e7a02c409d414d80361cf43f28330820705343a18102829b00d408181118e7a17da081c3a100c6) (ReplayFast.packedGroup 6 0x2d3410bc01b2632481a06bc01b00fe035c077c27b1605035e03f817d02221c94137407f80b205f406b80ef0f5a006c57f807f15de2c0c4c5841f0de62b548cb8cbf0f6624d4499893d185a380c5f78b4d12a636e44848d7907921f0460d8407097a18b413385331f9901fe3d6801b001a18e410b8b030fde1a641ce82fd1316161456a87b31c0624d449983ad07922fbc5a693630f8228ec35f807f02020fe42818341089608d40f48fff021d03be06b805902fa03bc11f82490f5a2bd44cb841f23362b6c3d98cbf126a24cc49e8c2d17de254c4848d791f66381c3eb890d01ea36e413382d70a66395a124c7ad083e1ecc19d8935126624f45f78e0d169a254c4848fb30f821f0c30b83cb04ee381c07a8e1f080e11ec16b8671184a1f4c1fc85331f9a2a0c56c873f1c56200c0b0824884ef03bc3d9893517de38343e183ad0f82185c4998b4d15a6139c1828a87001a043451c8b7f02020fe41a08af3046a1dd47158ddf02ee1c1c0b090130fea44748898500847f006c0be805901ae03bc58a87ad003600348cf87b313c624cc5498b4d12a61f4c3b3811301621cfc71591270c8a079403e411380362b7c52286fd0ad6395a077c7ad0036044c4cb80ef001a1a642c28adb0f6624d44998bef1c1a2d347d98a8f0f821f0c182807f0a0617ac0358a4116fe0fe49888764846313e439c411381de00343d68639042e1c8c55687b3060a1fbc17e893512662fbc5a687c3075a0dec5188b7f07f20af2077c01b001a18e458a82170275035e006805902fa16140898aff14ae03bc39787ad00362bbc581898b15aa465c65f87b31c0624d4499893d07920f2c5f7888912a624243e0890d0c5a08c407a81f10f6a15f44208f4701ae1cdc61d8533023616e2118c95316aa3064a0941138f5a08c402c817d0de600342c281110e461ecc49a8bef0f861f040c18fb3127a2424499895312221c944b38a5114aa044c70380f5117e08fc37687a10db241a211fc2130dce0c643da88ea8227060c286807f034619b445d8bd3022508c602c85f7001a03be31c802b06d1016607780590f5a07be56a86752571016600d823f01de2bfc581827700b2006c3f78b030cea1ecc7018933075a254c1bd82d081df03bc3d9406b801a0df403540ef83de05f449a893301de08c2054c4cd0a321f44054944e858b358c55242318f5a2fbc1624029859600a411842cb9ac62a52162c6f3168a09fc54c40ef83de05f449a8bef1f66324c49e890912662d3411f80ef058a265c57a861d0cd2381c486817b13ce11b41ae42c581de1c8c3d6893312a6133428c87d1054203640868ab08543454449a40ef926a2fbc7d98933169a1c8c0778363054224ca077cc93001a0bf43f787c10f86185c31183ad042e25dc077817b080e279c1ae852102ae0af622581e91c562ada150c6f315b609fe4a985790cea406c60c8b55121a12f20f7c1ef04bb006c76f801b26323a720f7c7b300362c5411f893312a61c8c55e825d0036434c3d6876720362b7a004c00903dd097600d8af9021a29146658ede847f006c006823f1606097413dd1c11c05097600d8aff16060da412e82779a9a2bba12ec02b21e60bec6e487672036016211fc17d001a04442fb872506d2097411f826fa37e292a12ecd4d14a908fe01590f305f637243b3901b23b102362b4808c82fb29c438e8e7d14e2003453b823f04ba348c3918a6702fa1eb4400417d803629ec2c286990c7215a42ed8f590f6624d40be880c84bf176c2b4804f095e138c242926082fb006c532896b14f624d40be8bef0c5e4f2c48a87d5091e298c33287670a061fd4306860f03260584715846684bb006c5388a7b0e4634dc53b8a67021a28ac379800d0c2e085c53787b31266254c70f87ad14d609fc72b8cbf121a093629984bc84931cd496d423f94ee08fc69187ad0a9108fe00d8e7d14e229ec006872314ce34dc00d861709ea085e77487f121a507562b0811583d204e204bc40906a100ae2ed8667243e01443be824f1b920bd400a402992a615e474e901b16aa126416484bc801b003401485930042003401483850706065c28d80970056252c44588950a721eb41d38571182e0c1461190a3106e0d7437381148057006c21685391a2200ac3d683a71b72305c24e4097803610b429c8bef111234447d9905b01ea1eb41d38571060a23ac31a86e7115100ae7d9905b02f500a60068687001a055400d8029001a00840158b0315fe0e7406787b300362c0c4c5893512662fbc7d9905b214605ec01c80598f5a2b52015c0290f5a00aa017c01b07ed00ae00687b3126a22245f78bb900563ecc38e805927862b6a015c01b0e3a2c52014c66f001b008400d802b001a00a429580b3074100a6015802907fe065c04b800d00560e1401485e7083e0e0c3d6801b085a14ec31483a7042215c401741418e4e14f2014c02b001a0e1400d81d503ea1304216853b0c520e0c0cb870f0a7a0bf401482b9009e10d41be84ad1a520c9c1219431041e44344c083a3002d00a600d842d060a033c0cb86d70a7618a429c80d10052391c2bb85750792050444a8905200e11b42bf833d081e015c2498bbd133107561c181d50a7a043415c87ad0423006c216853b0c5217d467183a683ab006c20f842d0a7618a40cb8217060a033c62883c90f5a006c216853b0c52)) (q (ReplayFast.packedGroup 6 0x1cec0ea87b301161d74086822182c219142af42058c8a190403c41d58f6624d44448bef008e1bc410787c10c2e16940628c5a8337459413a410d85422bca045c73b0115037e06f893480c30c147b48e0d04422d1c4f1840912962254161876b22d20b840304047808e000c05a8383001a0434159852a821b02d40018197001a066c0ea8003016a1fbc08681e083371fbc29e802b0e4e0ffa023c00303ea0e0c13c80470a56177406bcbcf06e9011e0018279070607d41b28017060a02d400681970e1a0ffc387853d0dae0e8413c8205008e035c30b819a85670e8413c948d018a1d043d6914d074e0a6e2ea82b883ab005c0ea83a0821b000c13c83831c1a225417082b9016a00340868283860a0bf413c8e0d0812225419e833f16fe08d407b82b9021e177c22693630566452212dd01b1b72077a109c6390fda20945b5801502ae44720eac7750fde0bf43cf81d51c55081631c810681bb19e43eb40b58006037429580b5040a164a05ac00d0006037405a42058f5a141a05ac52b0a0e0e841c1853b0a5616a405a8017075e199433480810c1e04c63228e2a816b33b413c83071c1a33f41fe8e83112a22bc29a8e630d5602d420c40dd80060e0c00681310bea03742f589e3002e0c141d08593074e17d429d82130fae1f4c9be83f90409084e13c81970c3a006a102c7671b7e05dc39a90470f5503760018131074e17d429d838304f203740cb81f50742081400b86d7074e17d429d821304f108161b2827881bb1bcc4f1801701770e843c48205128a1f5c1fc80dd0c3a15e405d42138fae0fe406e861d0af20c147e342058f8237ac30b81068263000c09887ad0b2504c6001800d032e04c429d86f30e1a1c3c1ff853d01720e8415c86d7070609e429c8367071e002c6f5882d22a2252c3b787710dee2254445830518460d04177835d01f2096c43c8213040a0c8414d828286cf0e0c13c801706cb383444a8b470dee237a05dc8b50ade069c300401b803602ea1b1c01b0c250d4e00d869e8167006c0594005803600121a8c01b09010d2600d9318868b006c8b5433980364802198c01b240d0c9e00d86fc8633006c1a9430b80360f02184c01b27b90c0600d93d685e7006c8cf42f1803649fa175c01b24d10b7e00d89b685a3006c91c42cb80363f8a15ec01b133d0ac600d8540853f006c285427b803611ca13cc01b085909de00d8aa884df006c53d426780362912124c01b159d090e00d8b1483f3006c58541f180362be20e0c01b1579068e00d8ade8293006c3b1414580361d9209dc01b1605046e00d8a6080ff006c549400b81ba02040ab868b0015000e02c800302a9009e31c802708d613c403f40278c721832001cbc50036000c0138a9f14e236ec581402780062bf4013800300b22bec006911b1d7644cc06b410781020374178806e81df1fbc07740278036000c581802723822a7c577813b14e1037639f80812015009e001805915f6446c75d87b3004e24d205cc5c905fa013c1be843519360522013c01b00062bbc581805915f629c45f7839d021a12cc7d9801b160638944998b4d11e206446118e072825000e02c81550e16000a005c4f70c29000e06e8bc503821e940018be1203d000e006858500b2009c3c48a73028a16a45f78fb3131e2bc47038e2503e2070444481a30006002c706872502f62474437824105d61ecc49e890912662d34545898f02f621143d287890c96288c58283f901020d0405c81071876046c1d283ad28d5000e2b680030542351a0e0c00d0b0a01640138a73028a07045e24149895a090c0a441c1a10617245f78889060a23ac37387c103f20c920a2c98f15e2467456b87b3126a24cc616891117de35e47038fb3121a068c07a88bb028a1e842bd87b504261c8c23b86ec828b254c5aa92ec804f01640aa870b004e03745e2805914e636ec550407f851e12ea013c0dd00b2051403f9083004e1eca0d9c7ef06f6113489341458e16016458240ef8b8e18e43408ebf20a60a2a06ec01b00b248a2023c7ef2266011a06bc5db21a6487c3bb407f80b2446a015c5db0ad200ac87982b705621e7c3be81e31191016602c817d01ae01fc133898b15de06cc3d98935185a2fbc6bc87c11f6618b40bd81c080ff01fc07780590f12092413385e501ba09bc54440dd803600340bb85db0c721fb45b594171866207c87a89bf056e0a2415882b501ba13dc0a2426f81ae3dec0be42678e3a0162124d1af00b106ce3d6919681df016437980ef01ae1c744c58aef0e521eb456a84cd0eda1dac3d989351266172c46c895300132f9c3348579001225b2077c0590f1217ac02c80d70e3a09ec02c871d00fe01ac51d87ad15aa1ecc6708e3481af006c662805880ff0bb402cc01b00fe03bc02c80d682770fa43e440d780362c540be807f237e2a9202cc0d700fe01640be800d027609243d687b3126a3834a3881b31c56380c322880302c20eb498b425f9ac62a72124c00d02fa18e413387ed0efa09240d987ad1c56200c27b8fa3002a304c88e4249801a18e43f6877d04be176c2b482490d06005412382f318e631bc1c48279099e1aba133c00d02fa493c13392211fda275c31c860d1e363de2133c25f0bb615a491089d7049318e414f86cc827701fc09d823f80361eb4a2d413b803601fc06b800d0276097c3d687b31266) (ReplayFast.packedGroup 6 0x2fbc68880d11772340c2c888eb0c62000405f4379843a0bbc430881d0342424a114c02906ca29043d9893312a629dc49a8e0d000608a456d8e3500522a3c583820f0c72250c55c8b0d104a055c013866526e508a60148003041e171c1144365805229dc3d989351c1a2a3c001820f06ca0e7c181836b961a01f60f587471be61fcc1ea807c803b0df400e43658052000c10785df04510d7e33e840d0fad083e0c480290c6e00a4335820f23f21ecc49a8bef1c4a0d7c7d990270e22428c70f8e0714450d7e014820f23f21ecc49a8bef1c4a0cec583819111e2387c1ae8fb30663381c0bd420f841e0cc419fc71522b90cc60148270864b00a4178919b08a50c8639481c084534394800420f8052080c014866b041e00843d9893517de08a4696839e845300a4010800322c24002107c029042e083c101421780522c92107c02900423dec985420b8c3e1f044a288b50c01080e08a81f8831307e401481158e22090a014c021005103fe49a8e0d07322a1a069ce5f14a9011e55f8d5d152d00a60698029008e1cec1d083dd0161031e1f183a7034629ac51a8abf0117187c681402981fe011c063801103121bcc069808b0f123bc4014827904060e0a014cd31126630b45a690a10052085a087c88b185a0c9439940ff808e1d3c04587ef021e078c77880ff0fb610541af40ff808e022c06981891de203fc1078047011606240878ef101fe0e2c3d98933169a04540f187ef0eba193c70183ad089e11243cd81c31ed903fe023808b018e062477887ef002203fc114838281ff06243d98933169a0454023873b01fd06ce80d93ae821f022c3f78047018e1d3c778810f0366449c3ae864f03d24bdc1bc80150f363db433285431a96082c69983a285073a741d341b3821e011c0458ef1071606ca107c53d0572005c15283a683670624069808b008e06cc3d981d5866e005a0d9c7ef126a24cc5f78b4d022a1d743e181e9075a11245fc844e822b0b7c198410f808e031c00881890116034c778877d0fde1d3c17e930f0f3e193c0f48561002a17e408a824721ba3fb46a5810f091a125410785a5018a06cc0ea4229802e0a0c1d341d5845200120d9c935126622244a98c7b1c2e29aa0c4c7ad018d035e5e387c4818f0e240c480d7018d04de55a872f14b1035e09b80d703f246fc55040d7831204dc0ea94390806035a0c4c0470642011c04580d3026e0edc39d80b10f6624d46168bef03121ba4551413784ea0f9c1f080d3011604dc0d9833f0f6624d41818893158d0d7e89387e083671a240f187ef0b8e31dc3678b7318b904de1f3833f07c2034c0458047026e06cc023873b0f6624d45dc836b159106ce3f781eb06be0bd43a79380826f022c02381b30756171c1e987ef17ee168400a815705ea04dc1b241b38b8e0f4c3f781b307562fdc2d081571f150f9e023810d0116011c069873b076e0f7684c8ac88757193c3ae43798716113a14dc5cf07ce412a101c3a7053614aa069c0d3071104e61ee870681a7011c09c808b01a6080c023837b0fd9080e1f4837b04060de41d543ed848e49e21bcc68307d9080e1bd85690406014428b874f0e761d4403c816110060de430742038efa0fc400a8c730e761d743a7820287e3445434184f3048a1fd21f4cef107d21a140b283f10fda185431f92f887e31a142b485e90e3e1d721f4cef107d20fcc1bd83ab8efa0fc43d6875d02c2200c7d187071826082c1d543f38d060dec307860d02c24be21f8c7ad07e200541238d4b0eba3e8c31f880287e31a0c1bd83ed8c1e0fae0b0875c87d315a42f4849f0e9e1d4439d87f300f21c7c40183798d0613f201ac379082a00d21bcc37907cf07a43ae43798eba1fbc31f83d50fd61f7a1b2c38b088d04e61c4836501621ecc09c836506f104e6023873b160a011c04583e10e76510c1bd813887c3034c1c443df9c1a2254183840907af2d1c6118e21102d0f3e1fe83f10816205a1e0c7ef0d024ce41bdc63f0eb90ace38c871714990a2e31c85c70d020a2a077c0ef04e904e617e87ef0eba07a43f581388117022c1c442a199a209da06fc1811531022e06f808b047e011c39d80df06f21eca093c6230f81037e1e782b3008e022c39d80df0f5a107c3d983d71591037e023808b0f6624d45f7873b01be37ac09342218c3a24f448486690fa624341bf846d0979049e00887ad0eba191409340df808e088439d87b301be42ea110c08b0442011c3d9841f0e7603fc1cf818118990886023808b0e9e4c3c3d9804700220a84322873b01fe08840b0859d024e16fc30740ff8f66037c53a408b808e0dec07f92c901fe022c0fc833d8e32046a045c08b01fe2eac15ecac70e32293a07fc0ff0711097e05983a081ff0f0407f8a6f03e2097c3d940ff81160f041ef8bab03f21e2413b82bd04a203fa15ecba7034503fe3d9893304ee420413782bd169a16a41a487d7060a0cf407f8ca087bf1ecc49a8bef14d2464c12443d783022b621e0c0d301160e7c1e083cf86ca2bca1e0c0470f6604348d88934873b020430a84f70ff10e66540807f03022a0a069c36501a629d2045c08b0713011c1bdc73b0741097e616825e86f330b453a8d6315450d9e322807886cb1cec023433f83aa07e2045c04701160c8639d8a748117022c159c10d008d075638b81c0821b1cec058408b808e)))) (q (q (q (ReplayFast.packedGroup 6 0x146c0fa8715000200a428d81f50ed214ec0138cbf074d009e1288001004e0e1402182b9000200a428d81f50e2609e41c1853b0c5200a406883051c8e0f24067851b03ea1da429c803b20b61f4c3ea894b0ce619c42078d811232043c129884716da02fc461845d0afe1bfa01dc17b0075010e00080290a3607d430480010052146c05a81f5004e1da45a380171a120df414f87d507f209ac0f280790e8a0e8201dce1f214623c41ae4027800207d4014851b016a459430440018042009c014824301fe000402c80270052090c137803b0de6094418280690346010c12487b3208a041449a893311122d3429290a3011221cc02d80990641016e1a8832703f60902021c029004e090c0ba8000804f0084013402d881a0372013c027005206440348027010e023c3d98935126624f45f78b4d183e00b40218c1700ba279c851805a811f009c000808f00b1021e01380290322021c0138069005203343d9893517de22247d98c9317d2049c34740cd804e000402c80690052072c0164087804e00a40c8802700521e040fb80270002016403480110f6624d44998bef11122d345f489e72146010c60b805b86ba086c1df404380521a3a016c30500522b6c4cb91ad0f662b2c0438935126604145f78b4d1f66407c02d402780d2083c0218a6b14561ecc49989531c6a00a453b8a6b14561ecc4998c17127a307c4a98b4d126a2fbc5dc896b00020164128803b0d321bcc20f90a31b720404170808905de298c43980cd14ce125c0168b7f06820fe411a82411bf608043e990450cca29a40138a74819b00a453b90a3182e36e416b885b103204042608011009a29a409584a31641010e107800100b201a401480cd008600443d9893312a6031c3948a311c6a2ab2063cadb1c6a2902021c0cd018e0f8c19d87b30cea010c49a8933073e2fbc4a98c19043624345aa835c819b000401d80cd042a08a46488213025908a67bd9446842b000401d8059019a094434c841f0982004419d87b3126a24cc49e8bef183e3ecc021839f0436416c688885d004a2c8490d82291469010e7bd8a8123fa469c02140cd800200ec014899715b629043d98f7b126a24cc5478bef11122d344a983050202279c3638407019a3ecc45982351bf61f4c33d835d02f627fc56582131619083e0008059005200ec04c820f0a1229da107c00100d2016401d8099041e085411e82f721320e7a17bc00100b200ec04c8c91059b07fc43d874721e5049e12d812702f509360bd81de847b1ca45568e1114fd0856107800100b200ec04c82151ef60cec3d9893512662fbca23839f04361ca41148aac842b0df431c887b042a0bdc7fc420f80021bcc0148adb0f6624cc13f81f78052000402c8f7b151e0dac01d418189460952011c023098904b63d9893517de3ecc49e8c1f11120cec01d8699083e09443948a3115560d2c18280cd0436416c42e8025164204b20bac0110641044e0fb8240807700040108059007600a412181f104de107c03481a305e61ecc499893d169a254c6dc8909204e428c3e982ef0ece23040ba81c118be160c05e8119022505d60d186f309820044124835308be4f0a07fc72b0235022e6f587c10c3e2b0a01fc89d12f500ee01080690052000420f80590f6600ec5378a7714d60604296403b80d200a43d9893d183e24cc5a6893511122fbc0008059083e00ec02e803f15ea28e456983052146279c60b80cd043a0d74430821b16422b0c4ca80110f8203141fd8f06807f1ecc49e8c1f00ba24cc5a6893517de1bcc04580290f6624cc4a98b4d1482466c56d8305203e279c72b824d0fa500ee03480290002107c08c803b01061ecc49a888917d2016401f808f802205d201fc933169a24d45f7808b064900ee08c802901fe00ec3d9893511122fa44998b4d17de022c03480290f66107c08c8935000201647068c2d064a2a3c8cd8adb1b72023c01f8b0d0c2e07fc43240ff80d200a43d98933126a22245f7800100b2107c00880ff073e2fa41078af515a6086c114d0a30071083e03487b3126a2224000805917d2107c00880ff073e24cc5a68bef17720c940c086290436409c1bf8b6d070d064634e8a768117428c4f3808a82eb00a43c0408b9f66389403ed02706620d72034c7ad000300a41018021005218dc11480010052000c84c8ac7041e45e48004001841e00040018229060a05d40348ad7032200a403e87d30cfa19ec851808b0bb2288a0bac0cf158e18846d3408b800600a44ff8ac70c72250c800407d860a2b5c8f2807d147a351c4998b4d16fe0fe43b391e5223a36fc07082890fe501a6000822922ba083c00080690452369c2e7800321ca2b1c00e808b147901a6000833f04520c144c780030002083c34c841f04a208f40348a3d02ea2b1c06883cb1a8e24d449e8bef183e086c40d885d164204b4394804c847b08a40c88003041e01f458242298e220002045c5730115086e7d9905b1a2205ea0c8c21700021c447bd8a8a81c31fb4412801480d318e44a1828a800300a458380e1004209440148a77160e083c34c841f0f6624d47068a8f06ca08a41cf802914ee265c3d9893517de290400186e31f661c5c3d98935111201a44998b4d13ce06441828bef1a22034449e8c1f1276246c1bc8c530ede14c400087a10aee15d437f823d059a086a000c7b3126a) (ReplayFast.packedGroup 6 0x1eca036c5a900b2001c047900122ca01b434c804917bd01b600086530cd61ecc3148935127a035c1bf8bb917de24241d6889d08da01b41ac8270811f000400389c901320f048b287b312662d34047873b17562bca04cc2b3026d023e563940f25bd019600089c912662d346168064810f35b4307406b865a0002032d0b32202237a02cc00700022a2c38c87111492272454740078026001c02c87b31512433c54f4059800e1c2c545908d1541001e000800700b22bec5448ad526be1c643888a5715fe0bf43f7806914760d8401b9363227a38444f1863b0ace19942da405980b2001c3858a8b15ae2b1c082830d08121ecc38e80651265016600380590e162a2c7088ad680b3000400380590c7249cc3858a8b15ae28f4034c7b3169e0b82030c0010bb6067a02cc0070e1649aa01dc633077900a65698ac328320602003c0130b5200ec34c800715f62a244c587b3126a24cc5a68029009310241868b4d07ad001e01d8699000e16a43858ac70f6624d4499830300872a2c204830d169a48c480f8c25008500ee00387b3126a2fbc01d8aef1a5a2b1201dc0070075010e61186c280771c2c5788bab158d001e88d8007002500b60008227043e43cc1c840218002171c12b936e800f000400385c7015a0084792908301da01dc04a92210d4e0aec0168afb1a82252c44b88df0dee3e62016c70b061a1ecc0c38932805300b43858f13246e0c3420488df035a3bac05240218002001c31c927302aa027c84140078026001c88d401383f21c2c09d4007800e02b4000908305820084385801280432bbc0ac8a3a80270ecc5788a3d033a004a003c0ad057600840aa9083017204fc385898f000e01ea010c0012106025400ec6411ec1003e1e382d702fd001e2e5870b04422bc2001c3170003008400e86e300060004295838304f2001c37985dd1ac6222c0078dbb115d0076001801d074e00a428d80010a560e0c13c80070de615345a2894b1116273c60b898705de21c41ba8113015d000e0108003005229dc0008a6504de25ac003817d0e52299c0088a69003a29ac1f787b3126a427c5f7909d004f261c12a4003804e00a4121872b0006092400085fb003a068c3d98933169a09dc9e18c69000e1bcc60b8987204225c41774003800e009c00085fb0052090c0ba8002804f009c1e180010bf6380a013c02900020c142fd8003000e2a943948a9500222a5c0678973003a2a643d9893512662fbc7d9822e803b1eb4003c0290002001c28d801b83ea1da43d74007800217ec10b81890f6630b40038d632891003619f8270800f000401482c48003008401480010a360e0c29c8279003a1bcc00686e3003600ec1c78059074e19d40138385000e1f4a013c01b00b2009c000901b074d009e030800d003a004402a800107fe006c02c83a70cea15e429e803b004e1a64014851b070609e420f80c90eda1dac02183050e8e43cc03482b90092040417389251746239c476841117de226c16b8c9310b60682034c87b1eea37cc06086b8800f0c14067861f0ae61dac3b68303112a308c0ef808910aa086c4a58945106e22d476185ff02a61184003883080c300ec00d800d003a009c0008059074e406c1d386750af209441c786f30052146c1c1827901921db43b58061059a0e141058e9d1efa069c1b781de80c30e9c33a8579060a0ae408082e71d3a03f44768411113602244598873055d01663d6801c8077006c00e8001002e1eb419b401b80020e84006802700d2000400d83a7003a1bcc014851b070609e42a9801704a20c1c706889506be3c9c60b8089043a21cc42c89e31d9606ac14685ad1145006e00680270d3200041c182790b5200ec1ef8016801b00041d0800d000214e413c80290a360bb4013801d070617ac34c819700d60ae40308017060a1eb41d3801b0c4a188c80d853904f21d9c3c686750fae096c1fc817b1b7e3ecc1e4821904fa0a8c4a7400d800214e413c80290a360bb40068027003a0e0c2f58699032e01ac15c8061002e013610983a0803b00a4000851b03ea00741d38c5900020e8400083830052146c02c8385003a013400b8593004e01a63a387f30e8a449c03c816127160382026c3a703ea14e413c830707720d7c7938c1706b2252c44585e106461b7436f80cb00ad007600080290a3607d400e87148077198402d401d8076000402c80290a3607d42c98027070600741d0838505721d1c02d86090ae6034412887690d3214e413c841f09820c1406788110cee19e471c821d05de0d74430881d04360764026894b128a213c30380f90245016e34087f3101220ba00ec00100b200a428d81f5004e00743044059804e000401485930a3607d48bc860880770004014851b014207d2013c0010a7609e401d83850c5200a428d83830a72107c01385f5060a08443d880cf081e104405e81511a5e0f2422140278f5a009a01dc027016a0004014851b00220ffc01d872d0a79010e1ea8df28077000429d80270f5a0e9c65f8001070600a405a80270f5a17d429d83a713c6005c00883ff0a3603240ff8745224e00ec15c83fb0202010c6858907112e23f43eb8e2d1165010e06486170b423d548098df2807700041c1802904f2278c00b851b0aaa107c08c803b1a1605444828bef1c4a02f201dc0c904f2185c30e8df303ca2082013c0010052)) (q (ReplayFast.packedGroup 6 0x2d630b8027000e24cc5a682eb11be2d1c4f182350ece19943d68138811f44ec000406d80021d3c89e817900f203ac0368645065e16841b987ad07f5021e01385eb011e021c068409780021fbc1b98f0303d60bd417d87eb089200540df8685028616d40729332811f009c1b48001000e0dc404780270f66380c49a83ad17de1f0404b80a1a32a1c8c98440978fde09b49b3829700a6078c8f68356811f023c5e380010f860eb48d28001004e014c1b88bd5046a1ecc4998b4d010e237c5464087810e009c2f5408d92f60232043c0b5012e021c3c4922117be001c3798b4d1d3a01245414097804e17ac0008087004e1cfc715913d012e0da4000938d0079025e013800700d20da2043c0270bd6009c1b48001010e001c01380970f5a029471e86651c56380c31f83ad0c1e4f240c2839521b9025e00087751c561d0407586450b4a40a44b48463142e31aa047c02706d1021e01383690002009c00383710e7e44f47158741010e014c5ea917b142e2e5427c843c810f4f24000401f80021dd439f8e2b0e8244f4075864521f2144441285a50fde43d40f48969003e0a4c16992c280d3024c0004049861a025a013c007014200440438069016a1ecc4998049126a2fbc5dc807323d62b243198027218e2b648d48c190cfa023a024c007014200440348049016a0372024c0070142004404380690f5a01243d9893517722fbc0398df327c205bc0138d410e56292a013c007014200440438027151d01260008069000e028491087ad0022021c7008df302de1ecc49a893317722fbc5a6807302424f8434c8c25004e428c024835f06524742050c08700d21ecc49a8bef017e3504a0e402780d229f45408a83234e427c01340698002021c00380690142004401b8112814300040348087006e0284089c7b3126a24f45f78c1f0f82017430f808c814300040438127000d01a60008087000e04ac03482d9063e00dc0504069800204ac0038069063e1d1c3a2917d01431eb43d9893d183e017449a8bef010e1a3c4e0835f02261cac60b8359149d01a60008087006e1ecc49980b501421a6405f8123009201a451d412b8002021c0038011024f024c2fb408d811a2a02091c0490e3a044e0348a4081c7089c21e40bf810e4baa057c0010c1e18346b6815b09e204d2050c7b3127a307c02e80af0df502362e58aca810f02fc7018da5000202fc003808d01421ecc49a8bef0f82185c4998e03075a038c1c6873b0f5a033c1728665010e0cba06ec7b3126a2fbc06e87c0814302842b480bf01c6001c3d685e901a2488439d8113000238ac07281e70e76105c003871f0c7e1a1434186d50f320b749fe81159fc2380a089ce9d05c5038e05f80e301a1043e00085690bd238041bb804f1de6138c28e814881c7000404680bf244202843c480070de61eb471593a90f663e644998b4d28020b1c3258db9025e2afa046c001017e02840038011021e038c165811300a20e340468485270e0522089c00102260ad415b8ce68227000487984fb00f1038e00085db01c5043e0008007014215a42ed8f59017e3e643b380fd21e6089c15591091ab6024207ec0010ad2176c7ac801100c209140c98c330b3a0c44267823281f700042ed86391e4a018401680ed048a0aac10640f9a21243ca06ec3450c3e2a048e38abe81a3369470140cf8c3e0a02066c5db0ad2414c7dc86d503ba17e205fc001000e028401b87ef005615a43d9893517de02fc9f8874f00f21f0430b8f6d0cca033430f8eae819b00049f8874f00f207a43d687ef0056032c3f5877d002a0bd46e340bf8002001c05080370fde00ac3d9893517de02fc3d687c11c06185c1d680c900a203348e980ca819b1df46e482cb05ea0bec03c855b0029032e3f781e30d0a17b2064c00121a61fc49b340bf8f5a1fbc015814d1c561f040f486170c3e3b642f6402b8002024c015403d807a1eca05ec4d91bd62a72050c0a1016a51c43d9893517de38f46a0832a8143000400380370f6624cc49e8b4d12a6307c02e80b5015e028205ac7ad000d02be05680690f6624cc5a6893517de2b4c4f783bb2072381c7a78409203e05ec3ca40ad9472231c51a40a1945a497454187d319b2395c3b38495170e16ba045c303159501668828000808700dc000403d926a2fbc0454007807a07e408a803d021a001a01ec0a1007a010c4c78a8b160e172c3d940438002028401e8059000e2cb47cd83b31bfa010c32940a1814242340578a8c8143016481e80068087187c06b403d80b20c64000804300b248843c380070e222a3c1d9830d20021c6452e803d148233fc0ac8069079d010e05a8a8b061a02845638059244202b434c8789017a2d340218f99184a03ea05ecaa1151602e64a28d40816b01640578bdf169a3e6455186f704c22a32057c73b000d02b60508059014b1ecc49a8bef0241028600080a10c7249cc003862105161cec56c8a8d00d228fa050c059000e02848b290c481430164050871702da2ada050ca8b1542499c0b18af080b301641018059000e00040fc89c90679023e58683591591016602c827480e70ec44bd406d8eba0196000863903d20f9407581990b4a426c0394059800e01b402c900122ca42643294059800201b402c8007139202648b2803700a201942e7829b0ad2251c27183630dde06548eb406580ca) (ReplayFast.packedGroup 6 0x4acc3d9893517de1f0400386171812029e0008081014d0026016800906d1017e00080270c2e18748b88120801300b405e802725661304003838f22361bcc3d685190f6624d4499893d11b2254c48484cd01521f44164805f289e00244dd40bd804e00b40038043256600dc3d9893517de02c68f087c0814302f4528409381be2a72021c00101d2178c9c785a30c8a190423e807923d2088c07983d8805b010c09d8103000200b402181f10142009c15040438142010c0498001134a009c09284e52131024e049804380860284013878901621394273818d024902c60008377004e3f941d684e509ce187406b40438142000401382590f12010c08280b10f5a04843c4810e82432a746ae8ad2821f19a40e98303044a239c4d68a98820b2bbc33492b881631c2c5788aa10cd20d540e940a1800e028409d8105022602c2082c1030002000c0f8802704ee001c08c8259049204141a487b3126a24cc49f8bb9169a205448a8e1f18361f54612866501aa02c40de8081054d0286050810f000e366c089c0010e8202043f980a780de038427880a6821f024c050c027021e044c27280a11a6d044e0008377004e3f941d684e51c05043e0008377009e3bcc0138259000e010c01b810f0f5a0fb48bd829503760eb438d8e031296251426e8d811376513c95c8073039d043e01f87c1129630b459582ba806f001c040803707524e2c1d280e3984e1cd430a40438002009c12c8a9715864bf43d692e5122900fe8ca870b05a100de00090e7000d009e01f8001000e0f440138da1006d00fe000802706e6001c3a79392804f00fc2fb8001004e00fe0218001008200fc07140ad8ae61f0421d8944807f000400383d100824a841b9826d2106139c050839f0f82252c4a2894d1b0223f4484803f0f5a02b48cb8ab309920b52056c72326ee073c556404380860da2013c0410bd5001e00380ad256600040038347220a001c056802702131ab438e932c806f00dc3c040ff86be0d62060c77f09ee2562056c0ad000e395401380ad00861e02056c027000e02b49ce808f0e3a479a056c001004e010404785ea8057269400040278002001c1a3802b25664414003802b004e4acc23884e501270004016d3a91c56043a013c0070056009c3d684dd1c7900ae003802b1caa00b43a7884b000100b60008007022600ae00080ff004e001c1a382fd005a1fbc052802b00a606d43cf877d010e024c28f81e3072a3b82015c0010fde0324869802b227a147c3b3877d0366032a052c0010fde0bf4020836111c609b489e85671c1e147c3be81c30b6900b6013808f000e03fc05280e3018201fc034802d0c521f04003894b11fa0e041ad80ac812b025400040c1811e02940608767168e109a060c123011e029408480ff0242145468d81270002048c013808f014a0424003834701fe151c28f851505fa383c06e80db0256030410389e3084d04ae0008147087e472a093c469092a0c2a091c001011e001c1a38121227a489c0a4412180021cfc715913d279104260008093004d038e081813a814b0004013808f01fe001c1a3803700d2148c052877501c50296003807f014a00b431491e70f82252c4a28d8100e60422071c0010e7e44f409080e309561c1c131832c81c71cfc06e808f000244f4071832c8243000439f913d011e0fb4779824f002a01e40ed8559024212ac24888d482431e5c27041159bee0002089ce55006e0da207fc7ad004d0376000824516d1009e003802701fe0372082c35504ed03fe39d865e81bb001c068c355057502f65258a550842293a052c35b04cd025e000836105ea0bec04687f3012e501c2da408d8d0606ba043c001227a4dbc9b391ed05b634fa016c35b1465008600082fd0b8e3c94016802104e647b450181e318ee0252024c0010ba607ac471826d0092070c20e913d1d163b82024c0010f9a09b2013c001000e009c72a80370131009e00080071392009c024407f86b628e2024c35b09d628f2013c001139200dc8414007804e01241218321004e01241218007010e01fc046825c80ff009c00380870092090c03f82df011a09dc00882491e4e33f461280b10e8e1eb43a281a300f21ecc08288c702de24d4499893f03be022444f8b4d102a215443988df135608e4146408d80020c7c07f4087804e0124121871d02750126013878900fe001c37987b312662d34024406d8fde00aa013c0bd01a21ecc49a8bef004e436c0464027800e009c04380bd01a21ecc49a8bef00da0ac405287c10f86185c6d287ad1c7a199430684f10a1e1b44365874726d20e52068c0870e7601b406840a580da029205ec06d010e009c00380bd01ba1e040008b2702660c2428e805300f2045c15b87b681bb02f404380270f0200041158df301d6045205ec00101ba01b404381790e9e01e40758bc7000202f43e183ad097d03765e380dd00da4daa06ec001010e37cc07586450b4a1bbc08a406d80da021c013808f0f0102fe8be8000816b15c412a406d810e009c003808f00da02d405f87b3126a2fbc86d80d395561cbc52740bf80021d740f487ef07ca05e43f987ad011e015404b80cb0fd6005417a844b07f2275c2f640b580da00f403687b3126a2fbc05a87c080db000404381790e9e44f403c806d21e64cf2036c007004e021c047806d0f6624d45f78deb01a5))) (q (q (ReplayFast.packedGroup 6 0x394c06ac7b3126a001c181811280f7446c0aa82fd000e0484841803f0fde37247de81aa807f004c01692fd000600fc59b807a805b394c01690832236055413a80070e8203b414880d5094a06ec0a484850a263b72076c5c9000e1164076814900f2062c4e5938b074a11f420d81bf022903b62e484850aca168c3608090805b055488d802d000e420c067814302fe030c0768003012a04f4048818d02424bbc3c98dc502d604d47e2813082eb04846f9904702e90666124800304ce1eb401a81a305e633720a3c00702420044001874f02f201e43d680eb024e1bbc2d185a50c9e0fea01ac035000d021601c800308e100e60038003027e395200ccb0d15924a7c8518019007101de03b8aa280fb1d9c11a8db680ef000c51f8ad9253e040404287d51a2a0b1c32540298006001c070874f02f20e340a4807901d60492007c7ad0006001c39d810b00de0e3403b800f0e8a1fcc0a4807902c205f2007c003127a307c02e89091266254c49a8bef177230b48fa8093130e427c014902719da003c0e8807c8127024c54b406f82061d146f9814902c2058c9c5806e8217001c0018df3024603ac085413380062afc71a8a32821f052408741318c8213b4306410f874a0e8c0b0902a810b000c0e48401010a10a41d680c5021501de03b810f028d0386081874f0eba03ac0ad40c18266169202cc05901c2411c3f980c102ad01c63f7812100e1041e00380090262041a0cac741027a03ac7154075869e01d20bed38b011a183a0acc059214a116a0a5c0f903f90426003800300b21f0430b862908d60384a0c8665171e490a037c46b00de309c278817c802b03cc12384f30029035e3ba874121e6176c030824f00e90026003800901ad0396095824f02ad037e0b291151a964aac25580f281b3027c14c400f9c0e003a06bc73f010205241d485ab02b102d639f808102924e2c1d4845b05120d9a054c0031cde0362045c007024202041ce8fc5025501c685b812e80b3104c147819c805b1cfc04a402782fe04f2004c0070006044c3a0873f0102052404a8079074a03ac32281f2800700240018243005e1cac06b811a8007009c0048059000600b406b92fb126a2fbc04587c10e560e6a016c00300b20654379802d004e0024084807100e71c740f740038006002401580df0bed016600180270012001c02c85f725f624d45f787c10f86185c1d680731be64fd400480590bee001c001802725f624d45f787c10c2e1f0c1d6859700e7058407281e7033101660ca80270012001c05380590bd6042402787b302a624d45f787c10c2e01cc38e8afd257219940b940738012029c02c85eb009e009c1588003005a17a405481090f6624d45f787c10c2e052c0e386870c661f0c5dc8073127e2054552910315b60f1421587d5057e02d20cac009032a0552016c7ad005a00240cac0d7001900b63d681ac8007009c0ca80030f82252c61680d725f5000e00181950f5a0024013802d05e21cac06b80a0832b009c00481af0f82252c6168194835f002401691950e3a0bc20cac1090f6500b6004802d01be00b400485f682671904322815b021e01e204dc16f040a026a016c009004e029c02c81950bd5000e0168003004e002409992fb036a4f44049413381ae0024013802d00063e5496a855108424b2a016c009005a06b406fd1610f0100b6099802c8007002401381b3035e16a433580df057a25045958629126a24cc49f837f17722d3440a8c25000506d60048b228367035c0d641af835a00240999161076906b60048154800704641aa84030faa000c0de4001866a000208bc1170001042e3db800081ab042c0004003800603520d5c2970001069e1608000834b06d4000413d827a00020d0c3610001030e0618000826704cc000409d813a00020cfc1a50001067681d8000832b096400041919e0600020c6cf01000106265bd800081230244000418790be000206dc0db0001061679280008303223c000417f8c060002020c041000105f6980800082eb4cf4000416f87b200020b6d3a90001058e8ff800082bb4a84000415ba3d200020acc5570001054e8bd800082a344f40004149a0de00020a3d0710001050e72c8000827f37540004139964e000209bc3cd000104d65948000825f1564000412d87ca0002075c0eb000103a6074800081cb0394000412b96920002093c33300010496197800082470f6c000412187a20002087c22d000104161138000820708ac00040f9843e0002067c3710001029e1bb800080bf0dcc000402d8002009c12c9082801300b400480d70236009c02f871904ba07e202fc007019e0022016c02d000e002406b80270132017c07c92b30f5a1ecc49a80a7019d017e0008009000e1d3c0679393068e00f402f8d3681f300049f880e90e9e41bc25f40d79c020002016c001000e002406b85e90ad2040c01691611c0203e2081c00102f2127c3a7906f00f2039484d815d00021d3c8378179086103e601392b321320af206fc4031281029e1818046805b001c00480d702f200b43f980a681af000400380270012033c70092b322c21ecc49a83030399033e39d802d80021d3c9f8906f00f20584072909b25dd00260168009022102a6000863924e5002601680a90012009c95980cf1a6d002600080e9001203e405ed273000102a6004802d004e) (ReplayFast.packedGroup 6 0x14121802f0e561ca408d81c1020604e400a851d0046056a002c003001a0024000800504ce09dc1b687ad03460d2401481010672003c3d9400980020014006834900123a743d681a2801300240008005001a044409d872303820d2413b800304ce03ec3d681a3067233fc080800f92662d344a987d500fa3452004c005001a000411f4005800204340048001000e003409087890006044409d80130e4609240e080c903e206c40024009801a00040018009028e0664433893d00090026003800d0242000400181110276004c02d82490192001449987ad0095000600180090066009c0f687b3126a2fbc86d80030012009c0f6800d004a00043d9893d183e01744998c2d00221eb4347800f00322a8a013c0030012395401987b3126a2fbc86d800d000e1eb4013805900124fd40008b0c8067000400880091379009e0008009000639543d9893312a624d4008808323ea46c41df4001800200240018e550066003401280270f1200d406a87b3127a307c49f881512662d3437987ad00ed00d600180091caa00943d9893517de004439d80b0804f000401980030012395401287b3126a009c18180348067004400480d2804f001c012873b02420044000818102f200dc1f592ee800300cc01380250e9e001c0a480110012000c0004033801a00cc3d680110006002472a87b3126a24cc5f7895321b604ca01bc00300123954008803c8067009400681790e9e01e400880030012014400387ad006a058429180e4804f1cec0124011804a00240068003000e00443c0874f00f605240928147071900960048c09001217dc00680030f5a0094140802703da03543d980a1127a024c3928909232a465c0784027801200941408003001a17dc3d682ed1caa03543d98085007d009600485f706d200343d682ed0006014400381071caa035c0424009801a000c0038009027e040c09c8d310a3a24d40a4815b17722fbc06287c10c2e00546b6802d0f5a00cc0234023829211fc01183090145008e0038103001a04e428e815b03fe062200ac0070206003409c851d02b6000c0088053022d002600491b90012000c011868709a624d44998bef12a6009486d893312a624d45f78003001a001c0a587ad004e199400a4027922a4ada012d0db000e05640844023801a00242f580030f5a008c0128d311266254c03980c6804b001c006814b012a009c242809109de4362011c007001a1eb40a580090bd6000c03481771a6203cc04889350a022fbc721801580c61f02004c007001204fc0018d31126a2fbc3e081030e9e056c0628b9d02c61cec070830115923df40604009801200e40118015000611c41ee4015804600e400680090f5a000c238804701aa0052011c0371b3600dc01c80030012094426084711a6234dc7018933127a060c60f805d06021a64564863115460f1403380f5004a24040018b4d080624543ea8c25147e008c33f817105ad01ae18788a4806f00dc01cc009000e0e7c035805b0c3e34dc1ad803880b7033c02d8003019e001c006805317aa0374090800b01020e7409583a91c56346c39a8e43037211a408a406b800e0034004839f02420324035861f0f12003400180070f5a0214056807e810b003437987b3044224cc4a980a880d7033c004808b00b7001c0908003026e1e74092403f9266254c49a8bef000e002c08440398006057c51d40098012004c00184711a6d0026004800d00721eb400180130f1200343798d31126609fc89081ee8073185c009800d00061eb400a80fd0ef61e440664015800611c428c840302cd0026009800308e234dc0098003000e003423885850c2e00e402984b71a62380c49e83ad03060f1460f802d00ba05940b080090d32123c281807905f202741228014801300340038013001200b40b2877d0f5a000c13d83fb031e276c34a85431a5606ec0c982f9052900e6009800308e2003400380fb04f6380c1d6802d02ca1df401c85a1024a049c2d284d504d21e7a01cc00d000e03ac01c810501f201e407984ed07e900e6006800702ca1df403580df0e0a0994094402da7160e94613860e802701a4006c013001a07e4388810d04850036009802d007200fc00686530206016c2b9861f255a000c0038745227241ec0ad405b805a00fc009800d020640040018007010a016c04c863b0c7e0524051815a8133001c081800301320524055815a8133121c09c405b8026001c3a3805b04e90216009803f005a194c3358085175500fe01c802d0026000c01f81ed01321cec1ee4099807200fc016800303da34dc00382bd0026185c31492c90226030404c812707d60822060c003000e35b404c817c807f00fc00981030072000c04c8471024e03140608ca500261cec0168ac88183004c01f873b005a474a055cd6d02f900fe009802d007e1cec08180030132049c3788d6d06f6157a04cc00702461d7201fc003005a004c39d8103007234c449a8bb917de2b2401f87c5075a049c05586f0807f00b41804039805a004c003813f001a00fc01a82bd0c3e00e469b403f802600b4003813f057a00e45d592c8805b004c016803f01321fec8004099805a00fc0098003000e038404c894109120edc964807b018218743348cdb147d01ee075875c807f042c009402d8026001c09f819b0131004e03d80d1002600b497e8155007e)) (q (ReplayFast.packedGroup 6 0xe9c128876d0ed6008444b88fd0032039c15c8471011204045dd806b068500660068001029614ac3d6804f014e245400c86650bd205cc31d87f3021e08ec9f391888043000c002800b12964274317905b1b72093200ec00d02ee0244079801d02de081200fc00300020034003801b0a561eb41d38017050a35041d98cfd1d06252c4a287670bea225c5d88bbb07260ae413e804f014e05b439c823116c6054c27880db033e051200dc00d0002000c3d683a700820ae4080801b00b201a429d83850d2234b200dc001001a1eb40208251002e01a41428b47001600041d383850ae20ae408081970eda1dac00a889711fa20dc85f80e7006243ea00ac00b000600144a580fe80231bcc006c00b0002006c0038001001607d42c9808f0e29002e00380010a35001e00083a10e760004003852b002a002c6ae83a6800f000c0008011001a0e1400a861f032e001c1ff85e7003e3bea003c0010742000c0008007002a002c1d3867500221fbc00683850c3e15cc3ba90d31b9214f417a80210572337415288e7002e236403a86010496053c88a8157025500863a0873f017d007e6c0894b0f8e0eb40a087ef000e033c17e826d025e014c0f181a50efa1e7a00ac001003e0054295800b0bba003c0008003074e001c37987890226005c14283b322ce35047418cfd0352251433d84bd17620b0c1c9401f80020054295800d04bd00660008506802b00040cb80110016005400c83ff00a605043f7800d000e033c17e81a51c261e7c3f980cb0ef900660008011000e05341d040158002002c008800700be029400a8055012e064409681b6802b017c99f86671d160232008c001000600341c2853b0c52004415c800b074e17d48578cdc802300040018007001a0e1429d8629083e046402f87ad074e15c44058cc9018a004409081248023000418e400d80020e8439d8001003200342ee800b0505003600080150022003200ec0010bba0074079802c803b05243eb866502621fd200cc001002a003400387ef00320e843ba8075032900660008015000e013400640158002001c29d80150a562e9c0f040158002000c00583a70bea14ec00680070de602ea006c0010006003415c8017003a000400c853d002a005c00682b9000e01b400583a7054a007c1d040198002000c00b800d0572006400ec52b001632b41d3401980d2001a00ac0010a76005c0058008801b00041d0801d0019004e3d68282801b000400a852b0a763344000801300020054295801707fa003200ac00102ba005c20481a1001b1ec4005c7ad000f00041d0873b000200341d38015203600040018197001a0e9c00a8007070a187c0fa82ff0dea385a003c001001a0054005800703ea00641d0401da26602f200cc001074e14ac3c48741003243cc80d8003004218bc3b787710f82000c00286250c4605ec00e402180020e9c33a894b11fa4df40308d4907fd007600083a7139e0d7200cc001074e19d429d8d17000615e430e867509d24544473890512ea43341678d96802b000400580110002001c0068286802703a4021809b01020e82006c0010026003400381f5003200541d04019800214ac0cb86d7070a177448a86790cee41f400180050c3e15cc177801921b5004e009800d8002001c295853b19a2003200cc7791295004e005800100210036000800b000e14ac12f8001016a0e82005c00103ea065c0068001002e001c29581f5032e1b5c009838500320ae40059379074d002e00080070032003c0fa81970026007400582ad069a027a00ec00300020e14295801707661b5c390861f0ae60a7418a83130bde3a0c4a5876f0ee219e46c0895f00ad0066000800300260e14003852b002e07d40cb86d700320e9c2b8804501710066000800300260e1400580070a56005c1d981f5032e1b5c2e982850e421a04156856910a2013c2718463190631c430640138002004c0ea800f001600562e381851c55004e005802b04ea18e42e380d880170004003852b001e07d40cb80b3001a000429d800b0002000c15c852b002e11c487e400b8002065c0d382ac800f002c0038505000201c41d04007800207d40cb800d0002001c009800b03ea00641d38675002900660018001070a15cc30f87ef032e0a1400a86650032434c99c851f010d0066000838528da0ffa00ac001032e10e43b390d30559004e000800700260e9c33a8579001606840fa81970dae1192009c001001607d40cb800d019e0082005c0030002001c0fa853b001e002c0908013070a0aa485440138002065c00680c30329002e000831b000f00040038011000207d40cb800d00020e84000828500160e1400381f5032e1b5c1a68013074e15c400a82b9019604043bb910b21a6126c1ff4015800201041564013819e0d3402486810c1e2024057816902a20492008c1130741002e0778007800214ec0038001001e020400581c50255003e00083a0800f00040fa81970f12005c003842f001a000429d83850982010415c8001000618a42048197207223c43ea87710dee094c16b88d7001e252c4a68d81112e242446f90bf023a047c2ca84750a4d003e0018e070006001401d83bb01e9001e000819703ea001c006c70f0a79001e00080170a76001c004c8c7074d001e00081f5032e0ab400e8094800b000429c400384f2000600380030002) (ReplayFast.packedGroup 4 0xf0002000c2958013074e35740018005000e1d146f98149021e05849c580e30751000e0018001000a048400983a7001219d400583850c3e429c6c088fd19ba0ae402f93850249002e000800900260e9c00280071d3a0fe40ba4009801a00040098005000e01643a285f51a66043a002c00b000600140008017000e004429e828508120024295848b07660ba425890a3072e22c4457827d112e2fbc44f823716de405c6de8c25184603dc11a814f016e0d640c38057070a114404885008013000400480170812000400982828013003400580010012005c00380110a7a1eb41d38019070a305c00a88971e860ae43a28747017d006600380651be50026000853b002e0024009c7ad0019001e00385f700230004001801102061d140478df3002601bc0ad80c501d63df41c2401380020034008808f0bba004c000800300160044047852b002e0ecc12887c319fa459c741894b128a1db43b581a9112e2ec410e808910b221cc0eb828c8023001c2f58001001a004400c8385003614ac6ae81e08037000c006800121b6252c47e804105721eb41d3867519b90066006800100221eb41d3867500d20eba008c0070bd6000400d85dd0faa003400580010022006c2ee801f029600741c2852b0f5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h63 h64 h91 h118 h122 h123 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3993,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1540 27),(R Z2299 u61 61)⟩,⟨⟨(R u7 Z293 7),Z3545,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4079,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1724,Z2409⟩,⟨⟨(R u27 Z484 27),Z3757,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1212,Z4150,Z1212,Z1212⟩,(R Z1903 u69 69),(R u123 Z2637 123)⟩,⟨⟨(R u6 Z651 6),Z3920,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1420,(R u57 Z2083 57),Z2845⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3373,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z4009,Z875,Z875⟩,Z1588,Z2336⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3593,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4096,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z539,Z3824,Z539,Z539⟩,(R Z1291 u58 58),Z1958,(R u52 Z2660 52)⟩,⟨⟨(R u7 Z694 7),Z3936,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1475 u89 89),(R (R Z2166 u105 105) u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z4028,Z921,Z921⟩,Z1630,Z2360⟩,⟨⟨(R u65 Z405 65),Z3645,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4114,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2473⟩,⟨⟨Z570,Z3866,Z570,Z570⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z2000 71),(R u118 Z2783 118)⟩,⟨⟨(R u71 Z730 71),Z3957,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1493,(R u123 Z2206 123),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3472,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z979,Z4046,Z979,Z979⟩,(R u1 Z1659 1),Z2380⟩,⟨⟨Z454,Z3713,Z454,Z454⟩,⟨Z1168,Z4132,Z1168,Z1168⟩,(R Z1850 u116 116),(R Z2511 u53 53)⟩,⟨⟨Z616,Z3902,Z616,Z616⟩,Z1388,Z2045,(R u118 Z2803 118)⟩,⟨⟨Z772,Z3973,Z772,Z772⟩,Z1517,Z2263,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 (R u27 Z1547 27) 63),Z2306⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3564,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,Z1733,Z2415⟩,⟨⟨Z501,Z3762,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4155,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),(R u52 Z2648 52)⟩,⟨⟨(R u70 Z667 70),Z3924,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1424 u91 91),Z2124,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z4015,Z884,Z884⟩,(R Z1610 u64 64),Z2341⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3603,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4100,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3835,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1295 u58 58),(R u7 Z1968 7),(R u52 Z2664 52)⟩,⟨⟨(R u7 Z701 7),Z3943,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),Z2170,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,⟨Z937,Z4034,Z937,Z937⟩,Z1636,Z2365⟩,⟨⟨Z425,Z3660,Z425,Z425⟩,⟨(R u7 Z1130 7),(R Z4118 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u52 Z1805 52),Z2481⟩,⟨⟨Z577,Z3875,Z577,Z577⟩,(R u27 Z1376 27),Z2005,(R u118 Z2787 118)⟩,⟨⟨Z745,Z3961,Z745,Z745⟩,Z1499,Z2251,(R (R (R Z3184 u54 54) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3488,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z4052,Z988,Z988⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2385 63)⟩,⟨⟨Z463,Z3719,Z463,Z463⟩,⟨Z1181,Z4136,Z1181,Z1181⟩,Z1880,Z2551⟩,⟨⟨(R Z627 u69 69),Z3906,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1392,Z2054,(R u63 Z2811 63)⟩,⟨⟨Z781,Z3979,Z781,Z781⟩,Z1522,Z2267,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z4001,Z847,Z847⟩,(R u63 (R u27 Z1553 27) 63),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3570,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4087,Z1048,Z1048⟩,Z1744,(R Z2431 u127 127)⟩,⟨⟨(R Z521 u91 91),Z3776,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4160 u53 53),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1938 70),(R u52 Z2652 52)⟩,⟨⟨(R u70 Z674 70),Z3928,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R (R Z2141 u44 44) u58 58),(R u118 Z2887 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3386,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z4020,Z894,Z894⟩,Z1619,Z2346⟩,⟨⟨(R u1 Z370 1),Z3616,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u118 (R u70 Z1099 70) 118),Z4105,(R u118 (R u70 Z1099 70) 118),(R u118 (R u70 Z1099 70) 118)⟩,Z1780,Z2465⟩,⟨⟨Z555,Z3854,Z555,Z555⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),(R u118 Z2729 118)⟩,⟨⟨(R u71 Z714 71),Z3947,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,Z2188,Z3052⟩⟩,⟨⟨⟨Z188,Z3437,Z188,Z188⟩,⟨Z951,Z4038,Z951,Z951⟩,Z1640,Z2369⟩,⟨⟨Z437,Z3689,Z437,Z437⟩,⟨(R u71 Z1148 71),Z4123,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,Z2485⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,(R u27 Z1380 27),Z2022,(R u118 Z2792 118)⟩,⟨⟨Z755,Z3965,Z755,Z755⟩,Z1508,Z2255,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3501,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4056,Z998,Z998⟩,Z1704,(R u63 Z2390 63)⟩,⟨⟨Z471,Z3735,Z471,Z471⟩,⟨Z1194,Z4141,Z1194,Z1194⟩,Z1886,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1412,(R u57 Z2067 57),(R u63 Z2824 63)⟩,⟨⟨Z789,Z3983,Z789,Z789⟩,Z1528,Z2271,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,(R Z4005 u53 53),Z863,Z863⟩,(R (R Z1583 u91 91) u127 127),Z2330⟩,⟨⟨(R u71 Z312 71),Z3578,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4092,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,Z2435⟩,⟨⟨Z527,Z3787,Z527,Z527⟩,Z1274,(R u118 (R u70 Z1947 70) 118),(R u52 Z2656 52)⟩,⟨⟨Z682,Z3932,Z682,Z682⟩,(R Z1454 u61 61),Z2158,(R u118 Z2900 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3410,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z4024,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1626,Z2356⟩,⟨⟨(R u1 Z383 1),Z3633,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z4109,Z1110,Z1110⟩,Z1795,Z2469⟩,⟨⟨Z566,Z3861,Z566,Z566⟩,(R u27 Z1334 27),(R u71 Z1993 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3953,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R (R Z2195 u44 44) u59 59),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z958 52),Z4042,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u1 Z1650 1),Z2376⟩,⟨⟨Z448,Z3703,Z448,Z448⟩,⟨(R u71 Z1155 71),(R Z4127 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1843,(R u57 Z2496 57)⟩,⟨⟨Z609,Z3898,Z609,Z609⟩,(R u27 Z1384 27),Z2035,(R u118 Z2797 118)⟩,⟨⟨Z763,(R Z3969 u53 53),Z763,Z763⟩,Z1512,Z2259,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3519,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1002 u116 116),Z4060,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1716,(R u63 Z2398 63)⟩,⟨⟨(R u27 Z477 27),Z3749,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1202,Z4145,Z1202,Z1202⟩,Z1895,Z2606⟩,⟨⟨(R u6 Z644 6),Z3916,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,(R u57 Z2076 57),Z2836⟩,⟨⟨(R u1 Z798 1),Z3989,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2276,(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3994,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 (R u27 Z1541 27) 63),(R Z2301 u61 61)⟩,⟨⟨(R u7 Z294 7),Z3546,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4080,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1727,Z2410⟩,⟨⟨(R u27 Z490 27),Z3758,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1213,Z4151,Z1213,Z1213⟩,Z1905,(R u123 Z2638 123)⟩,⟨⟨(R u6 Z653 6),Z3921,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1421,Z2086,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z876,Z4010,Z876,Z876⟩,Z1590,Z2337⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3596,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1079 u54 54),(R Z4097 u53 53),(R Z1079 u54 54),(R Z1079 u54 54)⟩,Z1768,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z548,Z3825,Z548,Z548⟩,(R Z1292 u58 58),(R u7 Z1962 7),(R u52 Z2661 52)⟩,⟨⟨(R u7 Z695 7),Z3940,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z4029,Z925,Z925⟩,Z1633,Z2361⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3651,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z4115,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1800,Z2475⟩,⟨⟨Z574,Z3868,Z574,Z574⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z2002 71),(R u118 Z2784 118)⟩,⟨⟨(R u71 Z732 71),Z3958,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1494,(R u123 Z2216 123),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3473,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z4049,Z980,Z980⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨Z457,Z3715,Z457,Z457⟩,⟨Z1172,Z4133,Z1172,Z1172⟩,(R Z1851 u116 116),Z2541⟩,⟨⟨Z618,Z3903,Z618,Z618⟩,Z1389,Z2048,(R u118 Z2804 118)⟩,⟨⟨Z775,Z3974,Z775,Z775⟩,Z1518,Z2264,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3998,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1549 63),Z2317⟩,⟨⟨(R u71 Z301 71),Z3566,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,Z1736,Z2419⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,⟨(R u57 Z1226 57),Z4156,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z668 70),Z3925,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1425 u91 91),Z2135,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3382,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z4016,Z886,Z886⟩,(R Z1612 u64 64),Z2342⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3613,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u118 (R u70 Z1093 70) 118),Z4102,(R u118 (R u70 Z1093 70) 118),(R u118 (R u70 Z1093 70) 118)⟩,Z1775,Z2462⟩,⟨⟨(R Z552 u44 44),Z3837,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1312,(R u7 Z1971 7),(R u52 Z2665 52)⟩,⟨⟨(R u7 Z703 7),Z3944,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),Z2181,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z163,Z3432,Z163,Z163⟩,⟨(R Z945 u91 91),Z4035,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1637,Z2366⟩,⟨⟨Z431,Z3663,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4119,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1821 u44 44),Z2482⟩,⟨⟨Z578,Z3876,Z578,Z578⟩,(R u27 Z1377 27),Z2011,(R u118 Z2788 118)⟩,⟨⟨Z746,Z3962,Z746,Z746⟩,Z1500,Z2252,(R u118 Z3198 118)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z4053,Z989,Z989⟩,Z1693,Z2387⟩,⟨⟨Z466,Z3722,Z466,Z466⟩,⟨Z1186,Z4137,Z1186,Z1186⟩,Z1881,(R u52 Z2557 52)⟩,⟨⟨(R Z628 u69 69),Z3907,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1393,Z2059,(R u63 Z2814 63)⟩,⟨⟨Z784,Z3980,Z784,Z784⟩,Z1523,Z2268,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z4002,Z854,Z854⟩,Z1562,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3572,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4088,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1745,(R Z2432 u127 127)⟩,⟨⟨(R Z524 u91 91),Z3778,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1234 57),Z4162,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),(R u52 Z2653 52)⟩,⟨⟨(R u70 Z676 70),(R Z3929 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R Z2142 u58 58),(R u118 Z2888 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z4021,Z896,Z896⟩,Z1620,Z2348⟩,⟨⟨(R u1 Z373 1),Z3619,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),Z4106,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2466⟩,⟨⟨Z557,Z3858,Z557,Z557⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),(R u118 Z2730 118)⟩,⟨⟨(R u71 Z717 71),Z3948,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z189,Z3439,Z189,Z189⟩,⟨Z952,Z4039,Z952,Z952⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨Z440,Z3690,Z440,Z440⟩,⟨(R u71 Z1150 71),Z4124,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,Z2486⟩,⟨⟨(R Z601 u5 5),Z3895,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1381 27),Z2025,(R u118 Z2793 118)⟩,⟨⟨Z758,Z3966,Z758,Z758⟩,Z1509,Z2256,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z999 u116 116),Z4057,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1707,(R u63 Z2392 63)⟩,⟨⟨Z472,Z3737,Z472,Z472⟩,⟨Z1196,(R Z4142 u53 53),Z1196,Z1196⟩,Z1889,Z2594⟩,⟨⟨(R u6 Z638 6),Z3913,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1413,(R u57 Z2070 57),(R Z2829 u53 53)⟩,⟨⟨Z790,Z3984,Z790,Z790⟩,Z1531,Z2272,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,(R Z4006 u53 53),Z868,Z868⟩,(R (R Z1585 u91 91) u127 127),Z2331⟩,⟨⟨(R u71 Z313 71),Z3579,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4093,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1754,Z2439⟩,⟨⟨Z528,Z3789,Z528,Z528⟩,Z1281,(R u70 Z1949 70),(R u52 Z2657 52)⟩,⟨⟨Z686,Z3933,Z686,Z686⟩,Z1457,Z2161,(R u118 Z2901 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z907 27),Z4025,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1627,Z2357⟩,⟨⟨Z391,Z3635,Z391,Z391⟩,⟨(R u7 Z1113 7),Z4110,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1796,Z2470⟩,⟨⟨Z567,Z3862,Z567,Z567⟩,(R u27 Z1339 27),(R u71 Z1994 71),(R u118 Z2780 118)⟩,⟨⟨(R u71 Z726 71),Z3954,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R Z2196 u59 59),Z3097⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3469,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z964 52),(R Z4043 u53 53),(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1653 1),Z2377⟩,⟨⟨Z450,Z3707,Z450,Z450⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1846 u116 116),(R u57 Z2497 57)⟩,⟨⟨Z610,Z3899,Z610,Z610⟩,(R u27 Z1385 27),Z2038,(R u118 Z2800 118)⟩,⟨⟨Z768,(R Z3970 u53 53),Z768,Z768⟩,Z1513,Z2260,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3522,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1003 u116 116),Z4061,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1720,(R u63 Z2399 63)⟩,⟨⟨Z478,Z3750,Z478,Z478⟩,⟨Z1204,Z4147,Z1204,Z1204⟩,(R Z1900 u69 69),Z2607⟩,⟨⟨(R u6 Z647 6),Z3917,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1417,(R u57 Z2078 57),Z2838⟩,⟨⟨(R u1 Z802 1),Z3990,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1535 27),Z2280,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3323,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z3995,Z814,Z814⟩,(R u63 Z1543 63),(R Z2302 u61 61)⟩,⟨⟨(R u7 Z295 7),Z3550,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1730,Z2412⟩,⟨⟨(R u27 Z493 27),Z3759,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4153 u53 53),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1909 6),(R u123 Z2640 123)⟩,⟨⟨(R u70 Z661 70),Z3922,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1422 u91 91),Z2117,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3376,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z4011,Z880,Z880⟩,Z1593,Z2339⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3598,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4098,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1769,(R Z2459 u64 64)⟩,⟨⟨(R Z549 u44 44),Z3830,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1293 u58 58),(R u7 Z1965 7),(R u52 Z2662 52)⟩,⟨⟨(R u7 Z697 7),Z3941,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2168 u105 105) u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z4030,Z928,Z928⟩,Z1634,Z2362⟩,⟨⟨Z421,Z3653,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4116,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u52 Z1802 52),Z2479⟩,⟨⟨Z575,Z3873,Z575,Z575⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z2003 71),(R u118 Z2785 118)⟩,⟨⟨Z735,Z3959,Z735,Z735⟩,Z1496,(R Z2218 u105 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3475,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z4050,Z982,Z982⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨Z1174,Z4134,Z1174,Z1174⟩,Z1852,(R u52 Z2544 52)⟩,⟨⟨Z622,Z3904,Z622,Z622⟩,Z1390,Z2049,(R u118 Z2805 118)⟩,⟨⟨Z777,Z3975,Z777,Z777⟩,Z1519,Z2265,Z3305⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3999,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1550 63),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3568,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,(R Z4085 u53 53),Z1043,Z1043⟩,Z1741,Z2421⟩,⟨⟨Z507,Z3767,Z507,Z507⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4158 u53 53),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1923 6),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z670 70),Z3926,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u91 91),(R (R Z2138 u44 44) u58 58),(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3384,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z4018,Z889,Z889⟩,(R Z1613 u64 64),Z2343⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3614,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1777,Z2463⟩,⟨⟨(R Z553 u44 44),Z3840,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1973 7),(R u52 Z2666 52)⟩,⟨⟨(R u7 Z704 7),Z3945,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2183,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z164,Z3433,Z164,Z164⟩,⟨(R Z949 u91 91),Z4036,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1638,Z2367⟩,⟨⟨Z433,Z3666,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1827,Z2483⟩,⟨⟨Z579,Z3878,Z579,Z579⟩,(R u27 Z1378 27),Z2016,(R u118 Z2790 118)⟩,⟨⟨Z749,Z3963,Z749,Z749⟩,Z1502,Z2253,(R u118 Z3204 118)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3498,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z991,Z4054,Z991,Z991⟩,Z1698,(R u63 Z2388 63)⟩,⟨⟨Z468,Z3724,Z468,Z468⟩,⟨Z1187,Z4138,Z1187,Z1187⟩,Z1883,(R (R Z2566 u54 54) u58 58)⟩,⟨⟨(R Z631 u69 69),Z3908,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1394,Z2060,(R u63 Z2815 63)⟩,⟨⟨Z786,Z3981,Z786,Z786⟩,Z1525,Z2269,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z4003,Z856,Z856⟩,Z1563,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3574,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4090,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,(R Z2433 u127 127)⟩,⟨⟨(R Z525 u91 91),Z3780,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1235 57),Z4163,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u118 (R u70 Z1941 70) 118),(R u52 Z2654 52)⟩,⟨⟨(R u70 Z677 70),(R Z3930 u53 53),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R (R Z2143 u44 44) u58 58),(R u118 Z2889 118)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z898,Z4022,Z898,Z898⟩,Z1621,Z2351⟩,⟨⟨(R u1 Z376 1),Z3620,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u118 (R u70 Z1102 70) 118),Z4107,(R u118 (R u70 Z1102 70) 118),(R u118 (R u70 Z1102 70) 118)⟩,Z1786,Z2467⟩,⟨⟨Z560,Z3859,Z560,Z560⟩,(R Z1321 u122 122),(R u7 Z1978 7),(R u118 Z2736 118)⟩,⟨⟨(R u71 Z720 71),Z3951,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,(R (R Z2193 u44 44) u59 59),(R u123 Z3084 123)⟩⟩,⟨⟨⟨Z190,Z3443,Z190,Z190⟩,⟨Z954,Z4040,Z954,Z954⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z442,Z3692,Z442,Z442⟩,⟨(R u71 Z1152 71),Z4125,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1836,Z2487⟩,⟨⟨(R Z602 u5 5),Z3896,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1382 27),Z2028,(R u118 Z2794 118)⟩,⟨⟨Z760,Z3967,Z760,Z760⟩,Z1510,Z2257,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3509,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1000 u116 116),(R Z4058 u53 53),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1710,(R u63 Z2394 63)⟩,⟨⟨Z473,Z3739,Z473,Z473⟩,⟨Z1198,Z4143,Z1198,Z1198⟩,Z1890,(R u52 Z2600 52)⟩,⟨⟨(R u6 Z641 6),Z3914,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1414,(R u57 Z2072 57),Z2833⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,Z1532,Z2273,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z4007,Z872,Z872⟩,(R (R Z1586 u91 91) u127 127),Z2332⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3589,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4094,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1757,Z2444⟩,⟨⟨Z530,Z3820,Z530,Z530⟩,Z1283,(R u118 (R u70 Z1950 70) 118),(R u52 Z2658 52)⟩,⟨⟨(R u7 Z688 7),Z3934,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R (R Z2164 u105 105) u122 122),Z2905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z913 27),Z4026,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1628,Z2358⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4111,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1797,Z2471⟩,⟨⟨Z568,Z3863,Z568,Z568⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z1997 71),(R u118 Z2781 118)⟩,⟨⟨(R u71 Z727 71),Z3955,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2201,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3470,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z4044,Z972,Z972⟩,(R u1 Z1655 1),Z2378⟩,⟨⟨Z451,Z3708,Z451,Z451⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,(R Z1848 u116 116),(R u57 Z2502 57)⟩,⟨⟨Z612,Z3900,Z612,Z612⟩,Z1386,Z2042,(R u118 Z2801 118)⟩,⟨⟨Z769,Z3971,Z769,Z769⟩,Z1514,Z2261,Z3301⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3524,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4077,Z1004,Z1004⟩,Z1721,(R u63 Z2401 63)⟩,⟨⟨(R u27 Z480 27),Z3754,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1207,(R Z4148 u53 53),Z1207,Z1207⟩,(R Z1901 u69 69),Z2613⟩,⟨⟨(R u6 Z648 6),Z3918,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1418,(R u57 Z2080 57),Z2839⟩,⟨⟨(R u1 Z804 1),Z3991,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1538 63),Z2289,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3324,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1544 63),Z2304⟩,⟨⟨(R u7 Z296 7),Z3563,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4082,Z1035,Z1035⟩,Z1731,Z2413⟩,⟨⟨Z496,Z3760,Z496,Z496⟩,⟨(R u57 Z1223 57),Z4154,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u70 Z664 70),Z3923,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u91 91),Z2122,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4012,Z882,Z882⟩,(R Z1609 u64 64),Z2340⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3602,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4099,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3833,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1294 u58 58),(R u7 Z1967 7),(R u52 Z2663 52)⟩,⟨⟨(R u7 Z700 7),Z3942,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),(R Z2169 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,⟨Z931,Z4032,Z931,Z931⟩,Z1635,Z2363⟩,⟨⟨Z424,Z3656,Z424,Z424⟩,⟨(R u7 Z1129 7),Z4117,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1803,Z2480⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,Z1375,(R u71 Z2004 71),(R u118 Z2786 118)⟩,⟨⟨Z739,Z3960,Z739,Z739⟩,Z1497,Z2250,(R (R (R Z3183 u54 54) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3481,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,Z4051,Z983,Z983⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨Z460,Z3718,Z460,Z460⟩,⟨Z1178,(R Z4135 u53 53),Z1178,Z1178⟩,(R (R Z1875 u5 5) u53 53),(R u52 Z2545 52)⟩,⟨⟨Z625,Z3905,Z625,Z625⟩,Z1391,Z2051,Z2806⟩,⟨⟨Z778,Z3976,Z778,Z778⟩,Z1520,Z2266,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z4000,Z845,Z845⟩,(R u63 (R u27 Z1552 27) 63),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3569,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4086,Z1045,Z1045⟩,Z1742,(R Z2429 u127 127)⟩,⟨⟨Z513,Z3773,Z513,Z513⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4159 u53 53),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1935 70),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z673 70),Z3927,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R (R Z2140 u44 44) u58 58),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3385,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4019,Z892,Z892⟩,Z1618,Z2345⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3615,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z4104,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1778,Z2464⟩,⟨⟨Z554,Z3841,Z554,Z554⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1974 7),(R u52 Z2667 52)⟩,⟨⟨(R u7 Z706 7),Z3946,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,Z2185,(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩⟩,⟨⟨⟨Z187,Z3434,Z187,Z187⟩,⟨(R Z950 u91 91),Z4037,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1639,Z2368⟩,⟨⟨Z434,Z3670,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,Z2484⟩,⟨⟨Z580,Z3879,Z580,Z580⟩,(R u27 Z1379 27),Z2019,(R u118 Z2791 118)⟩,⟨⟨Z752,Z3964,Z752,Z752⟩,Z1505,Z2254,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3500,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,Z4055,Z994,Z994⟩,Z1701,Z2389⟩,⟨⟨Z469,Z3733,Z469,Z469⟩,⟨Z1191,Z4140,Z1191,Z1191⟩,Z1884,(R u118 Z2586 118)⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1395,Z2061,(R u63 Z2823 63)⟩,⟨⟨Z787,Z3982,Z787,Z787⟩,Z1526,Z2270,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z4004,Z860,Z860⟩,(R (R Z1582 u91 91) u127 127),Z2329⟩,⟨⟨(R u71 Z311 71),Z3575,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4091,Z1057,Z1057⟩,Z1748,(R Z2434 u127 127)⟩,⟨⟨(R Z526 u91 91),Z3786,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1269,Z4165,Z1269,Z1269⟩,(R u70 Z1944 70),(R u52 Z2655 52)⟩,⟨⟨(R u70 Z679 70),Z3931,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),Z2154,(R u118 Z2899 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3403,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z900 27),Z4023,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1622,Z2353⟩,⟨⟨(R u1 Z379 1),Z3632,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u118 (R u70 Z1103 70) 118),(R Z4108 u53 53),(R u118 (R u70 Z1103 70) 118),(R u118 (R u70 Z1103 70) 118)⟩,Z1794,Z2468⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,(R u27 Z1328 27),(R u71 Z1988 71),Z2742⟩,⟨⟨(R u71 Z721 71),Z3952,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R (R Z2194 u44 44) u59 59),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4041,Z957,Z957⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨Z443,Z3696,Z443,Z443⟩,⟨(R u71 Z1153 71),Z4126,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1838,(R u57 Z2490 57)⟩,⟨⟨Z607,Z3897,Z607,Z607⟩,(R u27 Z1383 27),Z2034,(R u118 Z2796 118)⟩,⟨⟨Z761,Z3968,Z761,Z761⟩,Z1511,Z2258,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1001 u116 116),Z4059,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1715,(R u63 Z2396 63)⟩,⟨⟨Z474,Z3746,Z474,Z474⟩,⟨Z1200,Z4144,Z1200,Z1200⟩,Z1892,(R u52 Z2601 52)⟩,⟨⟨(R u6 Z642 6),Z3915,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1415,(R u57 Z2074 57),Z2835⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,Z2274,(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4008,Z873,Z873⟩,Z1587,Z2335⟩,⟨⟨Z315,Z3591,Z315,Z315⟩,⟨(R u6 Z1071 6),Z4095,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2450⟩,⟨⟨Z533,Z3823,Z533,Z533⟩,Z1286,(R u118 (R u70 Z1951 70) 118),(R u52 Z2659 52)⟩,⟨⟨(R u7 Z691 7),Z3935,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R Z2165 u105 105),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z916 27),(R Z4027 u53 53),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1629,Z2359⟩,⟨⟨(R u65 Z399 65),Z3642,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4113,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1798,Z2472⟩,⟨⟨Z569,Z3864,Z569,Z569⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z1999 71),(R u118 Z2782 118)⟩,⟨⟨(R u71 Z729 71),Z3956,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,(R u123 Z2202 123),Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3471,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z978,Z4045,Z978,Z978⟩,(R u1 Z1656 1),Z2379⟩,⟨⟨Z453,Z3710,Z453,Z453⟩,⟨Z1163,Z4130,Z1163,Z1163⟩,(R Z1849 u116 116),(R u57 Z2503 57)⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,Z1387,Z2043,(R u118 Z2802 118)⟩,⟨⟨Z771,Z3972,Z771,Z771⟩,Z1516,Z2262,Z3302⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3534,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1009,Z4078,Z1009,Z1009⟩,Z1722,Z2404⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,⟨Z1210,Z4149,Z1210,Z1210⟩,(R Z1902 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3919,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,(R u57 Z2081 57),Z2844⟩,⟨⟨(R u1 Z806 1),Z3992,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1539 27),(R Z2297 u61 61),Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
