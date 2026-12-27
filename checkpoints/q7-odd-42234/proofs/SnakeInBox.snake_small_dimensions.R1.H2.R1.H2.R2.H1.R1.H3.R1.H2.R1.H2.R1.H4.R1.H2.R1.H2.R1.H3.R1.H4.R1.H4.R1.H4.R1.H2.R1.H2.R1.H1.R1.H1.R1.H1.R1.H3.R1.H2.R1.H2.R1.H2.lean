import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389361724) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 122060556427418)) (node (node (lf 9961593105864873607174) (lf 3227927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831861283) (lf 13356277955) (lf 6778806307)) (node (node (lf 10256632912558071889926) (lf 11274616837) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3288703017) (lf 12175256455500821782594) (lf 61030211084363)) (node (node (lf 10805813403) (lf 12215001142) (lf 10805813403) (lf 10805813403)) (lf 105015642742935) (lf 132505178595529) (lf 9298240007367613317292))) (node (node (node (lf 1089541) (lf 8523595838) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 128656283091016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971869) (lf 8389369933)) (node (node (lf 1187977) (lf 3244331) (lf 1187977) (lf 1187977)) (lf 1417261) (lf 125907571876035) (lf 8634112179769926238370)) (node (node (lf 2066179465188917542920) (lf 15435874309) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 3691405347) (lf 6241755211) (lf 131407411962059)) (node (node (lf 4228112411) (lf 16107315312) (lf 4228112411) (lf 4228112411)) (lf 3825639449) (lf 414379549934518292) (lf 110620845065368920025317422))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 139652607492186) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 1135028616360984732)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 113812943986883) (lf 129757741613220)) (node (node (lf 7969822190145161560200) (lf 11275395112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 14832738501) (lf 59930565189677)) (node (node (lf 2214846489) (lf 138548666662936) (lf 2214846489) (lf 2214846489)) (lf 101716906541208) (lf 14497136790) (lf 140203773452463))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 97318121824421) (lf 1144019321196232862) (lf 17114587295)) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 119311039013063) (lf 6913040425)) (node (node (lf 120409073868947) (lf 15436144742) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 16040730831) (lf 130307900350669)) (node (node (lf 6644097059) (lf 109963242962996) (lf 6644097059) (lf 6644097059)) (lf 105015911276699) (lf 119311240331416) (lf 1153054011731837136)))) (node (node (node (node (lf 548899) (lf 141304224653501) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 116560715481146) (lf 95119098552483) (lf 95119098552483)) (lf 8389107765) (lf 6241869909)) (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (lf 102816082665643) (lf 15235342531) (lf 7181459523)) (node (node (lf 10268893331) (lf 12214255621) (lf 10268893331) (lf 10268893331)) (lf 97318524526761) (lf 120410282221763) (lf 61030076801099)) (node (node (lf 10805813397) (lf 13422960712) (lf 10805813397) (lf 10805813397)) (lf 855785096552431766) (lf 6107603027) (lf 62129856929871))) (node (node (node (lf 565253) (lf 141304358756543) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 119860995244116) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 105181121517887267174711324)) (node (node (lf 1204243) (lf 3244337) (lf 1204243) (lf 1204243)) (lf 7315234859) (lf 117111747322053) (lf 55531981545509)) (node (node (lf 3246879176145877762056) (lf 16107044869) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12282405043) (lf 7315529805) (lf 1071986469458690250)) (node (node (lf 10805829787) (lf 17046839422) (lf 10805829787) (lf 10805829787)) (lf 3825639449) (lf 121510330671253) (lf 132507192090799))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 138553766936676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672799) (lf 6376087583)) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 127007486189767) (lf 131407143526599)) (node (node (lf 50031738707987) (lf 12214919222) (lf 50031738707987) (lf 50031738707987)) (lf 252230719546621972) (lf 1695823) (lf 62129722662989)) (node (node (lf 2214830105) (lf 102265856147496) (lf 2214830105) (lf 2214830105)) (lf 32439015923739) (lf 729173) (lf 9372022478413690945710))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (lf 101716705222821) (lf 4094042145) (lf 6376103969)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 114912455598217) (lf 843849)) (node (node (lf 981886983818403986) (lf 16107233392) (lf 981886983818403986) (lf 981886983818403986)) (lf 1499191) (lf 14966972615) (lf 139104396091621)) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (lf 855787295844221082) (lf 51133398278219) (lf 1153054011731607728)))) (node (node (node (node (lf 1597573) (lf 140754468831420) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 128655343566906) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 51133398294605)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 46734143692867) (lf 15772459235)) (node (node (lf 100615985488019) (lf 13422362629) (lf 100615985488019) (lf 100615985488019)) (lf 797232803100295312) (lf 129206509461699) (lf 495455339820105770)) (node (node (lf 14832607389) (lf 14630920282) (lf 14832607389) (lf 14832607389)) (lf 31339772813337) (lf 6107586579) (lf 69826572574767))) (node (node (node (lf 1613957) (lf 140754602934462) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 131955623329876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8523341883) (lf 139103053766861)) (node (node (lf 5570207763) (lf 3277117) (lf 5570207763) (lf 5570207763)) (lf 4094009381) (lf 7822338331541218279556) (lf 130307497681093)) (node (node (lf 119309428007063) (lf 17046683653) (lf 119309428007063) (lf 119309428007063)) (lf 12550856883) (lf 3984911095072614334532) (lf 1071985919098699946)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 3825541145) (lf 118761551593620) (lf 140203907735759))) (node (node (node (lf 7379382255801213173892) (lf 3326211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 138553901154406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 69825364451359)) (node (node (lf 29139004497941) (lf 3178845) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 15503777987) (lf 130857387704518)) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995749) (lf 7449747535) (lf 68726792429613)) (node (node (lf 88521290481808) (lf 125355600674856) (lf 88521290481808) (lf 88521290481808)) (lf 279256166205571098) (lf 729161) (lf 508967238280806448))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (lf 828759099802173604) (lf 32989107322912) (lf 51683221241888)) (node (node (lf 117110136348821) (lf 1089543) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 936859236700815496) (lf 7584129097)) (node (node (lf 1946378261) (lf 17046757502) (lf 1946378261) (lf 1946378261)) (lf 279253966913847318) (lf 1712209) (lf 139104396091565)) (node (node (lf 15235080355) (lf 139650057355316) (lf 15235080355) (lf 15235080355)) (lf 1548349) (lf 423388948615282714) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 116561655005256) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021045) (lf 68725718605853)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (lf 129205167022243) (lf 55531042054213) (lf 15504007363)) (node (node (lf 6715326495144419672198) (lf 14630469637) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959857203) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 2214846487) (lf 15436226662) (lf 2214846487) (lf 2214846487)) (lf 466999) (lf 414379549934633028) (lf 69826438324303))) (node (node (node (lf 319495) (lf 141304291885296) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 126458467762266) (lf 127004935774371) (lf 127004935774371)) (lf 8523341871) (lf 1135028616763703500)) (node (node (lf 5570256915) (lf 3227973) (lf 5570256915) (lf 5570256915)) (lf 11879686315) (lf 8412670172896167501956) (lf 129757741859012)) (node (node (lf 7969714099905612644488) (lf 1187975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 15906480331) (lf 62129722712141)) (node (node (lf 14966579351) (lf 125354526933016) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 14966907031) (lf 131407411994799))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 139653681234026) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833759) (lf 14967070879)) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 3246987285079943315464) (lf 130857387475110)) (node (node (lf 120409073885339) (lf 14630838362) (lf 120409073885339) (lf 120409073885339)) (lf 101716973625493) (lf 7449862223) (lf 139104396091627)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 14564368585) (lf 132507191877809))) (node (node (node (lf 385041) (lf 3227925) (lf 385041) (lf 385041)) (lf 828759099802157192) (lf 5570601027) (lf 1859683)) (node (node (lf 1237015) (lf 1089553) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 1663051) (lf 925737)) (node (node (lf 6241394717) (lf 11275477032) (lf 6241394717) (lf 6241394717)) (lf 105015777091735) (lf 7583965261) (lf 9298240007368016167084)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (lf 8389107771) (lf 122610379350219) (lf 2072701))))) (node (node (node (node (node (lf 155655) (lf 68726725247036) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 138550679928886) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 120960977551514)) (node (node (lf 1302673) (lf 3277079) (lf 1302673) (lf 1302673)) (lf 10994520702001000833058) (lf 13624713411) (lf 7181492323)) (node (node (lf 10256632915856606773254) (lf 11275378728) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7583703085) (lf 12175328513094859710530) (lf 61030211084331)) (node (node (lf 10537361557) (lf 12482723857) (lf 10537361557) (lf 10537361557)) (lf 855785096552530086) (lf 132505178579145) (lf 1957999))) (node (node (node (lf 73733) (lf 69826371108926) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (lf 851282596235411612) (lf 8389369885)) (node (node (lf 1319057) (lf 3309867) (lf 1319057) (lf 1319057)) (lf 3288703019) (lf 117111747289283) (lf 1876069)) (node (node (lf 3246879176145877778452) (lf 15436128358) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3691405331) (lf 7315497035) (lf 131407411962027)) (node (node (lf 6375596059) (lf 16912449553) (lf 6375596059) (lf 6375596059)) (lf 466997) (lf 121510599237829) (lf 132507192090855))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 126459138850916) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 1826911)) (node (node (lf 12013723795) (lf 3195211) (lf 12013723795) (lf 12013723795)) (lf 12685025453) (lf 13490512067) (lf 1892455)) (node (node (lf 1269787) (lf 12080021511) (lf 1269787) (lf 1269787)) (lf 33538661720085) (lf 15906480325) (lf 68726792478797)) (node (node (lf 2214846489) (lf 139648178307096) (lf 2214846489) (lf 2214846489)) (lf 1531963) (lf 14899789974) (lf 8855513644349823500462))) (node (node (node (lf 1286289) (lf 3260685) (lf 1286289) (lf 1286289)) (lf 101716168335525) (lf 1144019320927797406) (lf 1144036915530023070)) (node (node (lf 117108257235091) (lf 3309935) (lf 117108257235091) (lf 117108257235091)) (lf 4058562945784431853606) (lf 114912455614601) (lf 925799)) (node (node (lf 837756402579759250) (lf 15704342535) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 13893198023) (lf 130307900350637)) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 1794139) (lf 1153054011731837104)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224522429) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 119859250413626) (lf 99517145063587) (lf 99517145063587)) (lf 8389107757) (lf 6241869901)) (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (lf 129204361732267) (lf 15235375299) (lf 7181459491)) (node (node (lf 100615985504407) (lf 12214902838) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849709) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 14832378013) (lf 14227767313) (lf 14832378013) (lf 14832378013)) (lf 855784546461073558) (lf 5704933443) (lf 62129856929839))) (node (node (node (lf 1122437) (lf 140203773386943) (lf 1122437) (lf 1122437)) (node (lf 30239724199971) (lf 125358553464916) (lf 30239724199971) (lf 30239724199971)) (lf 4228341815) (lf 121510733455565)) (node (node (lf 1543675923) (lf 3260721) (lf 1543675923) (lf 1543675923)) (lf 3288703013) (lf 125907840344261) (lf 7315693637)) (node (node (lf 84122774184073) (lf 16107217008) (lf 84122774184073) (lf 84122774184073)) (lf 12550840499) (lf 6241755205) (lf 1071986469458690218)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 3825541145) (lf 120960776315076) (lf 140203907735783))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 139653278580836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96114251522628260181950494) (lf 8523604047)) (node (node (lf 29138736029715) (lf 3211601) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 15503794375) (lf 131407143526567)) (node (node (lf 10404224882845128286226) (lf 12482723847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270245118056103956) (lf 5436465227) (lf 68727060930637)) (node (node (lf 270365) (lf 109962437656616) (lf 270365) (lf 270365)) (lf 2287666513556575436826) (lf 5973385241) (lf 1974385))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (lf 97318121808009) (lf 34088887451696) (lf 6376005665)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 119310502109321) (lf 843817)) (node (node (lf 981886983952621714) (lf 16912449543) (lf 981886983952621714) (lf 981886983952621714)) (lf 279253966913945638) (lf 16040714439) (lf 132507057823949)) (node (node (lf 15235063971) (lf 128654940913716) (lf 15235063971) (lf 15235063971)) (lf 855787295844155546) (lf 51133398278171) (lf 1153054011597390000)))) (node (node (node (node (lf 1204359) (lf 140754468700348) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 131953878499386) (lf 125906229436579) (lf 125906229436579)) (lf 95509714816837451367415836) (lf 68725718605909)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 46734412128323) (lf 15369789635)) (node (node (lf 10671546515) (lf 13422862408) (lf 10671546515) (lf 10671546515)) (lf 1080961229026328720) (lf 129207314800843) (lf 495455339819909162)) (node (node (lf 8117414157133615939732) (lf 15301640209) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655861) (lf 1744981) (lf 69826438324327))) (node (node (node (lf 1105927) (lf 1153061708313116862) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228309039) (lf 139103053766813)) (node (node (lf 1812127763) (lf 3309887) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 8412634141899923931268) (lf 130307497681061)) (node (node (lf 119307280490633) (lf 17046741118) (lf 119307280490633) (lf 119307280490633)) (lf 12282388643) (lf 14027432139) (lf 1941613)) (node (node (lf 12819095707) (lf 109961363914776) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 120960574849172) (lf 140203907735727))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 12913288357382577569822)) (node (node (lf 46731190542357) (lf 3277149) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 15503843527) (lf 130857387704486)) (node (node (lf 120407194837147) (lf 14227767303) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995733) (lf 6375989323) (lf 110016382146554406048989228)) (node (node (lf 88521156264080) (lf 126455112319016) (lf 88521156264080) (lf 88521156264080)) (lf 270248416591036442) (lf 5973286937) (lf 141303419363565))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (lf 792726454291169416) (lf 1597507) (lf 51683221176352)) (node (node (lf 6641530511650192507012) (lf 1106053) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 972888033719779464) (lf 827465)) (node (node (lf 6241361947) (lf 10200743953) (lf 6241361947) (lf 6241361947)) (lf 279253416822489110) (lf 5436465229) (lf 139104127590605)) (node (node (lf 12013887651) (lf 102266795671606) (lf 12013887651) (lf 12013887651)) (lf 4094124085) (lf 423388948615217178) (lf 6577340466)))) (node (node (node (node (lf 1597587) (lf 69826438225983) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 119860189937736) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 6241820749)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (lf 837765199746654370) (lf 55531042086981) (lf 15504007331)) (node (node (lf 1253401) (lf 14630821978) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 1053962173398221003) (lf 130307900334283)) (node (node (lf 4228128799) (lf 15704342545) (lf 4228128799) (lf 4228128799)) (lf 3825655849) (lf 414379549934632980) (lf 69826438324271))) (node (node (node (lf 581639) (lf 17249059068) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 128657491050586) (lf 100617059377319) (lf 100617059377319)) (lf 8523341855) (lf 995415378645057692)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (lf 11611234469) (lf 1630279) (lf 129757741858980)) (node (node (lf 7969822190145161576596) (lf 10200743943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 6863008549520194945170) (lf 14027432133) (lf 62129722712109)) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (lf 101717040857256) (lf 14899937478) (lf 140203773485263))) (node (node (node (lf 368645) (lf 3260681) (lf 368645) (lf 368645)) (node (lf 3288670245) (lf 138554572243056) (lf 3288670245) (lf 3288670245)) (lf 860289795624386718) (lf 140202699612367)) (node (node (lf 83418980732527781374738436) (lf 3309923) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468971) (lf 114912455614661) (lf 1071983720075411622)) (node (node (lf 102815008776339) (lf 15301640199) (lf 102815008776339) (lf 102815008776339)) (lf 103915996881045) (lf 14027448523) (lf 132507057873101)) (node (node (lf 6644080675) (lf 139649252048936) (lf 6644080675) (lf 6644080675)) (lf 103916399648923) (lf 14564368537) (lf 141303419347121))) (node (node (node (lf 647185) (lf 3277077) (lf 647185) (lf 647185)) (lf 1400875) (lf 6644342851) (lf 6913040483)) (node (node (lf 30238247673875) (lf 1187973) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 58829979623499) (lf 7583899689)) (node (node (lf 4093878293) (lf 12080021521) (lf 4093878293) (lf 4093878293)) (lf 101717107859607) (lf 7583965257) (lf 8855504637150434525356)) (node (node (lf 29139809902627) (lf 125356540198966) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 122610379350171) (lf 68726792364093))))) (node (node (node (node (node (lf 286739) (lf 68726725247036) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (lf 4094074925) (lf 122060489179290)) (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 15235326147) (lf 6913024067)) (node (node (lf 87421443301523) (lf 12080021509) (lf 87421443301523) (lf 87421443301523)) (lf 7583703081) (lf 120410416455883) (lf 59930565173323)) (node (node (lf 12684861595) (lf 12483436602) (lf 12684861595) (lf 12684861595)) (lf 855785096552530070) (lf 941365585509941392) (lf 62129856929895))) (node (node (node (lf 172037) (lf 141304358887647) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 138551887888456) (lf 30239321546787) (lf 30239321546787)) (lf 1135011022429847708) (lf 68725718556749)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (lf 3020251173) (lf 125907840311491) (lf 59930162520133)) (node (node (lf 3246879172297385738248) (lf 15704342533) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959840803) (lf 5436448837) (lf 131407411765419)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 121510599237781) (lf 140203907735787))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 128658162139236) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 6376087631)) (node (node (lf 12013756563) (lf 3244363) (lf 12013756563) (lf 12013756563)) (lf 15906250925) (lf 127007083520195) (lf 61029808365607)) (node (node (lf 50031738724379) (lf 12080701492) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986916) (lf 15906611405) (lf 68726792478765)) (node (node (lf 270367) (lf 98967321215016) (lf 270367) (lf 270367)) (lf 33539064422427) (lf 1777753) (lf 9372026984762365821102))) (node (node (node (lf 1417361) (lf 3293453) (lf 1417361) (lf 1417361)) (lf 92919941079177) (lf 4228358193) (lf 6376104025)) (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 119310502125705) (lf 7584145481)) (node (node (lf 981871590655615122) (lf 15704580202) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 14966972619) (lf 139104127639757)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 102816351084699) (lf 52233044189267) (lf 1085498367919390896)))) (node (node (node (node (lf 1204357) (lf 139104127525053) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 125356808634426) (lf 125905424130211) (lf 125905424130211)) (lf 8389107741) (lf 8389369947)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (lf 102815948431523) (lf 1017924579749298371) (lf 106993846205060452603936802)) (node (node (lf 10671562903) (lf 12482723845) (lf 10671562903) (lf 10671562903)) (lf 132503030849705) (lf 129207314784459) (lf 58830516477995)) (node (node (lf 12684861589) (lf 14228267092) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 5704933395) (lf 69826572574823))) (node (node (node (lf 1220741) (lf 140754603065566) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 126458065109076) (lf 56628540137507) (lf 56628540137507)) (lf 4228341807) (lf 139103053766869)) (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (lf 4094042157) (lf 125908377215173) (lf 7315693605)) (node (node (lf 119307280507029) (lf 16912449541) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 466985) (lf 990910679573102740) (lf 132507192058063))) (node (node (node (lf 110512261243017) (lf 3260675) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 128658296356966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 8523603999)) (node (node (lf 46730922074131) (lf 3244369) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 13893165251) (lf 127008828350631)) (node (node (lf 10404368998033204142098) (lf 12483354682) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524872212) (lf 5436465223) (lf 68727060930605)) (node (node (lf 270361) (lf 116559507521576) (lf 270361) (lf 270361)) (lf 279256166205636650) (lf 5973385289) (lf 62129856946225))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (lf 101716705222793) (lf 34088887451680) (lf 6241787937)) (node (node (lf 117108525703317) (lf 57349) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 972891882211819716) (lf 6912811049)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 279253966913945622) (lf 16040845519) (lf 132507057823917)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (lf 846779546229620890) (lf 52232909905947) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 1153060608667254972) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 138550948364346) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 51133398294557)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361715875) (lf 55531042021443) (lf 15369789603)) (node (node (lf 12282159251) (lf 14227767301) (lf 12282159251) (lf 12282159251)) (lf 1466419) (lf 129207314768067) (lf 486447590205374506)) (node (node (lf 1302559) (lf 15302008932) (lf 1302559) (lf 1302559)) (lf 3825655849) (lf 51132995624981) (lf 61030076833871))) (node (node (node (lf 73735) (lf 140203706269886) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 139652204838996) (lf 96218610196643) (lf 96218610196643)) (lf 4228309023) (lf 139103053717709)) (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 8412670170696942895236) (lf 125909316706469)) (node (node (lf 119309428007061) (lf 1187847) (lf 119309428007061) (lf 119309428007061)) (lf 12282388627) (lf 13758980293) (lf 62129722712165)) (node (node (lf 14966579355) (lf 116558433779736) (lf 14966579355) (lf 14966579355)) (lf 101717107974297) (lf 14967054535) (lf 140203773485287))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 131957099724906) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 14967070927)) (node (node (lf 46732801155093) (lf 3277151) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 8486430125394151096454) (lf 1071983720075411622)) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447589) (lf 7449731147) (lf 110016824881924623227781164)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 279255615845777434) (lf 729113) (lf 141303419363537))) (node (node (node (lf 918828892453732484) (lf 3178773) (lf 918828892453732484) (lf 918828892453732484)) (lf 828755251310133384) (lf 4765294659) (lf 51682952740896)) (node (node (lf 7822122132367603810436) (lf 139269) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 972891882211819656) (lf 827433)) (node (node (lf 2214830101) (lf 10201735192) (lf 2214830101) (lf 2214830101)) (lf 105015777091763) (lf 7583965263) (lf 139104127590573)) (node (node (lf 15235113123) (lf 109963377180726) (lf 15235113123) (lf 15235113123)) (lf 4094124077) (lf 414381199000682522) (lf 1859763)))) (node (node (node (node (lf 1597603) (lf 8523726942) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 125357748158536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021021) (lf 8389369941)) (node (node (lf 401425) (lf 3162411) (lf 401425) (lf 401425)) (lf 1053937981860438178) (lf 97926681079912863791333380) (lf 15772442819)) (node (node (lf 18143619768341) (lf 15301640197) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 1679437) (lf 130307900334251)) (node (node (lf 6375612447) (lf 15704662122) (lf 6375612447) (lf 6375612447)) (lf 3825655833) (lf 396363501956268052) (lf 69826438291535))) (node (node (node (lf 1122439) (lf 17249059056) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 131956025983066) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 1135028616763703452)) (node (node (lf 10403094675) (lf 3260743) (lf 10403094675) (lf 10403094675)) (lf 12684992683) (lf 12027628456416746422278) (lf 125909249589412)) (node (node (lf 7969822186296669536392) (lf 10201653272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 14832771277) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 128653061865496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717040857240) (lf 122060287819926) (lf 140203773485231))) (node (node (node (lf 630789) (lf 3178765) (lf 630789) (lf 630789)) (node (lf 2751766537) (lf 139654083887216) (lf 2751766537) (lf 2751766537)) (lf 1144019321196298414) (lf 140202699612319)) (node (node (lf 83418980840616371454885892) (lf 3309933) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 119310502125765) (lf 7584145509)) (node (node (lf 120407194820755) (lf 15301927012) (lf 120407194820755) (lf 120407194820755)) (lf 6936804533563976614036) (lf 14027448519) (lf 132507057873069)) (node (node (lf 2886000675) (lf 100067638165556) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 14564270233) (lf 132507057660081))) (node (node (node (lf 385031) (lf 3162391) (lf 385031) (lf 385031)) (lf 58827831877675) (lf 5033746499) (lf 7181475939)) (node (node (lf 30238650343447) (lf 10200743941) (lf 30238650343447) (lf 30238650343447)) (lf 3288719401) (lf 58829979639883) (lf 598057)) (node (node (lf 6241361941) (lf 12080783412) (lf 6241361941) (lf 6241361941)) (lf 105015642841239) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 55528894275619) (lf 126456051843126) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 121510733373595) (lf 8389492828))))) (node (node (node (node (node (lf 548883) (lf 141304224653533) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 109963645616186) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094074909) (lf 1810525)) (node (node (lf 1695889) (lf 3195163) (lf 1695889) (lf 1695889)) (lf 96218878664867) (lf 13624729795) (lf 6913024035)) (node (node (lf 100615582834835) (lf 12080685108) (lf 100615582834835) (lf 100615582834835)) (lf 91882494582086001678942224) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 14832345243) (lf 13422362641) (lf 14832345243) (lf 14832345243)) (lf 828762948696850582) (lf 1080978823360118928) (lf 69826572574827))) (node (node (node (lf 303109) (lf 141304358887615) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 139651399532616) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022027194524) (lf 68725718556701)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (lf 4094009387) (lf 125908377182403) (lf 59930162520101)) (node (node (lf 3246879176145877778440) (lf 15704563818) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959840787) (lf 6241787981) (lf 129207851638955)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 3825639465) (lf 119311307415701) (lf 132507192090831))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 131956697071716) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 8523604059)) (node (node (lf 801725406134829203) (lf 3342667) (lf 801725406134829203) (lf 801725406134829203)) (lf 12684992677) (lf 13893181639) (lf 495452590436827174)) (node (node (lf 50031738740763) (lf 12214255623) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524986900) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 2214830105) (lf 100066832859176) (lf 2214830105) (lf 2214830105)) (lf 34638576115739) (lf 5973385289) (lf 9372026984762097385646))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (lf 101716705222823) (lf 4228358177) (lf 6376104017)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 119311039013061) (lf 7584145449)) (node (node (lf 981886983952629915) (lf 16107044871) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 16040714443) (lf 139104127639725)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (lf 855787295844221098) (lf 52233044189211) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335429) (lf 140754468831452) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 126456320278586) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 6241869853)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (lf 129204227498147) (lf 1613893) (lf 15504023779)) (node (node (lf 12282175639) (lf 12483338298) (lf 12282175639) (lf 12282175639)) (lf 132503030833321) (lf 120410416439491) (lf 495455339820105802)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 3825655861) (lf 6107586627) (lf 69826572574799))) (node (node (node (lf 1351813) (lf 140754603065534) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 128657088397396) (lf 56628540203047) (lf 56628540203047)) (lf 4228341791) (lf 121510733455517)) (node (node (lf 3422724115) (lf 3178813) (lf 3422724115) (lf 3422724115)) (lf 7315267629) (lf 125908377247941) (lf 486444291670442020)) (node (node (lf 119307280507017) (lf 16912523388) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 466969) (lf 120960776315028) (lf 132507192058031))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707362447494) (lf 131956831289446) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 69825364451407)) (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 87421711769747) (lf 13422362631) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447603) (lf 6376005711) (lf 68726792429645)) (node (node (lf 88521290514576) (lf 119858042454056) (lf 88521290514576) (lf 88521290514576)) (lf 279256166205636634) (lf 5973385241) (lf 62129856716849))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (lf 6789194545579406164104) (lf 34088618950688) (lf 51683221241936)) (node (node (lf 117110136316053) (lf 1105925) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 7969930299079227113608) (lf 925797)) (node (node (lf 2214830107) (lf 17046683655) (lf 2214830107) (lf 2214830107)) (lf 252231819058266134) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 12013854883) (lf 138550545711156) (lf 12013854883) (lf 12013854883)) (lf 855786745484361882) (lf 423388948615282762) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 139104060407996) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 139650460008506) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 68725718605901)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 46734412161093) (lf 15772475619)) (node (node (lf 12282224791) (lf 14228168788) (lf 12282224791) (lf 12282224791)) (lf 3691421747) (lf 981897982156300482) (lf 495454789460115498)) (node (node (lf 2214846491) (lf 15435874321) (lf 2214846491) (lf 2214846491)) (lf 3825655833) (lf 46734814781461) (lf 61030076833839))) (node (node (node (lf 188423) (lf 141304359002353) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 125358956118106) (lf 100616656707747) (lf 100616656707747)) (lf 8523341879) (lf 139103053717661)) (node (node (lf 3422773267) (lf 3195205) (lf 3422773267) (lf 3422773267)) (lf 3984766962290204688420) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 1105937) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 14832738507) (lf 68727060930667)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 101717107875993) (lf 14967054487) (lf 131407411994831))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 138554169589866) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833775) (lf 17114587355)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 1646665) (lf 127008761233574)) (node (node (lf 120407060603027) (lf 14630469639) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447573) (lf 6375989319) (lf 132507057873125)) (node (node (lf 2617548835) (lf 131952670539816) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 5973286937) (lf 141303419363505))) (node (node (node (lf 253969) (lf 3195157) (lf 253969) (lf 253969)) (lf 828759099802173576) (lf 5033730115) (lf 50583441113120)) (node (node (lf 7822230220957683957892) (lf 1187845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 972891882211803272) (lf 925769)) (node (node (lf 4093911069) (lf 11274616849) (lf 4093911069) (lf 4093911069)) (lf 105015777091751) (lf 5436448841) (lf 9298240007368016167116)) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094124061) (lf 423388398255423514) (lf 1851570)))) (node (node (node (node (lf 873787397950718084) (lf 8523726910) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 126457259802696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 6241820701)) (node (node (lf 663569) (lf 3195179) (lf 663569) (lf 663569)) (lf 1053944578930204834) (lf 117111478853827) (lf 15772442787)) (node (node (lf 48930482233367) (lf 15301910628) (lf 48930482233367) (lf 48930482233367)) (lf 3959873587) (lf 5167996997) (lf 130307900137643)) (node (node (lf 2080595991) (lf 16107044881) (lf 2080595991) (lf 2080595991)) (lf 3825639465) (lf 414377900465750036) (lf 69826438291503))) (node (node (node (lf 1237127) (lf 17249042672) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 138553095848026) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 1135028616763637916)) (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (lf 15906218155) (lf 12027736546106338197510) (lf 1062975421309026468)) (node (node (lf 7969822190145161576584) (lf 11274616839) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834773) (lf 15906513101) (lf 59930565189709)) (node (node (lf 1318945) (lf 131951596797976) (lf 1318945) (lf 1318945)) (lf 101717040758936) (lf 14899937430) (lf 140203773452495))) (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (node (lf 3288670217) (lf 139654889193596) (lf 3288670217) (lf 3288670217)) (lf 1144019321196298398) (lf 17114587343)) (node (node (lf 86321931657363) (lf 3342701) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 110514274869385) (lf 843877)) (node (node (lf 120409073901723) (lf 15435874311) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 14966989007) (lf 139104127639781)) (node (node (lf 3422871587) (lf 102266661453876) (lf 3422871587) (lf 3422871587)) (lf 105015911276715) (lf 119311307448473) (lf 141303419117745))) (node (node (node (lf 385055) (lf 3211543) (lf 385055) (lf 385055)) (lf 58827831894059) (lf 5570617411) (lf 6778806339)) (node (node (lf 10256524826167014998022) (lf 10201636888) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7583703087) (lf 58829979607107) (lf 1925227)) (node (node (lf 6241624093) (lf 12214255633) (lf 6241624093) (lf 6241624093)) (lf 100617327796375) (lf 132505178595533) (lf 9298226494919463764140)) (node (node (lf 29140078370853) (lf 128655075131446) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 122060556427466) (lf 8389492796))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c48280f90b820e8c5be88ed122203e458a86e915f22422333c66711da03e45cb466796fa21cc47e80f911ee03bc09d85af0cce16fa5bec87311fa0e341dc83b7120a2bd658a890891eb0e4c58a48ed91ee03e443988fd0bba0134476813f027a06245be85be91db21cc47e88f5120a009c012838d11d923d643988fd01f217742e0887311fa03e402683b90bba04f4070813f11ea06bc2df48f591ee23bc01084c70986025400f820b046a09d2000c00111ea000457a8b8f874624125c6c237070d2be6490823f09a22be41c34af595ea21cc47e8b8f0bba24445c986f30dee1ba448e8929171a24825c7caf501f22e3c5cbc5c117272444374892109a2244401086f3123a1a3c10c8ad6971f00041c6887311fa03e4026813d01c2170400080f911de0084261801f171e0e644844b8f846e2c025c6c68f04321aec3e986d097031e0c40f4af597022bd44824b818746000257ac0f910e623f42ed85bf00020e3447b80ef0276199c2d748f5875a2402000c001120a23d457a8b5b12292dfe3d686d095eb2dfc0008905162a242443988fd01f2176c2e085bf0ad203e4013802506922c1457a4b7f8002241458a890910e623f41db8b8091eb23d45c14b638f06207247ac0f90b8a16fc5bf890111ea21cc47e88f70ba22444026813f027a06245be48f58002241443988fd004e0094476c3b716262422425c2230db5199e0c58b7c80032e345b180008203249439e891c8003171443988fd01f2000447685dd0bb6244448a8667121204041948385110210a4425886d11e92dae2e186cd0fed23d647a8029004a23b42d08b570dee24b449488371262207c4108559034a19a404082d508dd199e07c8029004a008c2d08b570dee24b4494883712622dec321866716d6170a5c6cb63172624245c680f906520e1c1c282f3171e24545cac8f711de2b8c48c85c10b7e19642b48094971f21cc47e80f901de2e3c09e826506c52e4e5b18b8d01f22e4c48a8ae3123216fc32b864316f624c25c9c87311fa03e4077813b0b5e16fc0df86070c8619c25c8c2c700e92e365b18b8d17062e3e43988fd01f223dc477802101de04f42d885c109be014a5c6cb8310e623f407c80ef027a01342e8891096c721cc47e83b912022d8c43988fd0bba2e2e37e891096c721cc47e83b916c624025c4c437103d2e1e33c8b8584461b4a5b1c0f916c617025c1c5c912292e064808b7f81f22bca5bec1af039d2d6e0148027004a2d6a57ac315121a2bd41c24b7b886e20825bcc2190d752dde582890c96eb10c44104b7391ee0084409880f16cf108420f8b6696e31a443fb4b6f84321a445b6c7570d752bce37586fd15e52dae25d84d890e70ebc2ea88728aa3153c2a84b698d7e16a41b24b678ede01d2579caf312412d961958ab096af00a40128b5696c71bac49086fd09962442439c0250046073409448538102214c4394b6187fe0f3a5afc57b0ce92d763fa872a96b70d243f8859c96b3120426a4b578c3a16825aac76b00e92d4e3ce881c96a312b435c4b3f8ede2cfa5a7c23f0da52d36198845107d12d2e32f8b498f7e20b25a3c4cb0da12d163cf881e96870bcc04a4b418c9619d42a8c55110392cfe3b88074967b1e4c3634b3b895216aa59cc31f06d522164748884966f190c4104b3586560fa2599c025004604a2598c1bb08c52cbe4108559103d2cb632b8600965702040a6886b110f23ac4434b2988320fa2593c35b0d7d2c96257807496470fe44004b218caa144c3024b1f894616aa58ec77500e92c6e321881c96331eac4174b1789a2170a571c029004a2b8a58ac027004a2c4e18b834896230ca43fb4b0f8c8e2082586c6430b7d2c0e5818904961719642e14b09804e00941a64b078cae20c2582c3191607009c012834896030ca41d9838695ff1e3440f4afd8cae170a57dc60d10012be6477802115ef0cd4199801e9133239c44c4af591ee23bc227844d01292bce4888af189962b82577c4ad09ed2bb63af881095d71a3c574c4cb0dad2b9e34187f295cb1e4c40f4ae38b121672570c5d90b812b7e3d587e895bb0c641ff834495b7150403a4ac78a6e2b1a56cc6bd0d76150c3b6807495af1af435d854309612b362b58acc95ab1f042b5809495a70a643984ad18f461cc2567c67d0e7a1c3a566c2f701292b2e34d801e959319f438b4ac78a72203a562c6950fed2b0e3d8883710592b06064859a957f07e41a24abd868a2aee0fc86be957311543308834956f03241a44ab582c21802559c22906d52ac634b87f6955f033c2cd4a958016081454a4aad8c6201d2555c41d15212aa619b8339003d2a9e3958731059614e403a4aa58bba1702551c86b15430184423c84710bd2a7e11e82f8953b21040054a9b8d3a14543974a998d3a1a7c00f4a9780162a56030884111d22172549c86911d22322548c7670eca01d2547c513151b196c2ff4a8b8fea29d2544c441103d2a1e3a38a8588121ffa541c4cb0b7513062608a818a1e123253fc22d045e29f60058081108a23ac4354a7b90d6020253cc48509061ca253bc10f0b8129d611f86d694e71b341c54a7181de16c2537c9e90dc627b2536ca6514ce0e6410c8a6b875a271a534ca2d0dc628c2533c38d06be29961cc83a313b9298e5318a430dc6291a531c6df0dde293a530c02d017a060c0b1808300e9) (ReplayFast.packedGroup 6 0x1f2441b87ea990f1a3c10c86bc990b123c2cc4c838862207a640c319068d21b6436808098ff1a2c3f94c739322018c033863b18e618fa63ec7691809307e05380a5183d31ce2ed8c731352191c4ba8c7b8c0e312263cc793103931de3b487e698eb11044104c738bb231c656f898898df20dc4d0857b18db073433b4adf8dd21bdc4cc8adf134131ae4c0839908522be42df80f906da0c5418b87f712fa31ac2d883650d6a31a2635c083127203bc07481189533019c0318a990c7d2da63488b6386561fda54cc9a50c0e2a645b187f6953326943fa806300ce1904303893911f62a644ce87fd10021cf41f8899516d21a5434983ed02c2007a54cc7f5134a2be4303893911f62a640b086050e4e2ef41f64c478036058460343e5988e2be4033806307ca20dc4d2864118d61e9441a4c6b8c0e2da41f38b6386562d8a5b4c99d0c0e0214032829d03ea07cc0f387fd175a1ccc39e897d16d2265262ec6070ff92aa61b083650e4708641df43e5988e2be4042808300ca018c41a83e507ce0fa4554816500321c8c3fb4aa982c231743fb43e587ca201c5544c678dc62662554c93911f62aa43fa89a118ce31a6377899498cf1ae42508c658dee2622631c0f906d90f9649c88fb15522be4303806700c62694320863f18c6145430283e5175e2a6a631c9a5127223ec55487f51342181c03380650efa315c4ca8c61894e1ae262fc7250a3131760438085127223ec5658a990f85311e40589a507e2181c40047238e460a725ddc7330d752d8e5d6897c95f32d8c4c08c4715f12d8e5dd89a1188e2d8c4d289a90c86181c05380a5103a1ff43c1873310761f9a62dc0a701421bcc60b4c59932a315e3a387fc9777311c5b189a51352190c3038c5706520cc45dd897c98af20745f6878d133a2ac44cc4b6396c6021c041862d0cc5315619987f6988f181c3218c47134231444c48c4716c6029c05085d909ee13d425684cb14c5314e215898495a71a7c5694c518af617443374c4f862e0d12626c0e906c9311e03180670cae18fc05380a5106e311c3f54c4b821e2bca624c5d51831311e03180670cae18fc3b4899515be311636f899898830eec07783be9853308c3fb4b6380ce018c5b186570c752d8e614864316c631044d04c438e460fba620c9a9187f20743c18c3d814e02943f488070fc92d8e4d4806700c618ec2fc8af91302190c5f6899d1352190c0428065187a1a5c3fb833106660a6c5b18730987b26a43218c3913312be657c89a89877132c4cc4c398f1a207261bc5cb183130d606a83489867080c1a24c318eb21f225d9c5cf176530be34b8728985b043c09f4c2b80c623ec087811501e930a603380630c81309e1f983ce984b0c5c3f94c238032006c3504c21891212142784acb927223ec34c8aca983f1fa43f587ab0ed230764cc8c1b8dbe265260cc1cd0ce1305e27b8988982b029c05287a50eb21f9a609c4990b3130463c187e497db1e1c40e4be397c62fb44ba4c0f87e2205a606c2450db5302e12286d6981318242cd4bfd839a2d7a5f1cbfd17c6267433e86af0dbe1bcc247899917be26225fecbfd023617144ce808700ce018c47d87330e7a26940e688170c0e169431d867101ea190c00d80bd180f14643024c05906e2042601c431180307342364bff906e203a5fec3f101922f8c5fe897d07520d325fec35b06ae029405086f504f225e25fdc6a10fed2fe618f836c97ef181c2d94bf588560dac12a846a97e70c9c3f94bf18e7a2a725f7c73d0ffd2f8e5f186f512f12fb62ee8beb8de626225f4c58b0b1a2a5a5f3c42b06d92f96196832f003d2f8e36f899903f20294050808500ca09cc1118239047e0a7413c86a30dde26845ec89a9071a260405380a5010a020c033806508c610dc1b5881f062a0c7c3c189850fca1fa43bf880907cd2f86214838a908b23ac4224bdf814e02845e14bdd839a11c25edc0d10392048a551caa301012f6605380a500ce01943d58adf0efe1f925ebc2b1055611c25eac7170e22148c2804bd38e7a2a125e8c79317112f3e0e2843508dd2f36068834697970fcc2364bc981f2170a5e3c1cd024d2f161d1831907e60d1256fc0a7014a20dc56f4bc3899613c25e0c589177f18242cc485d90ba01825dec3f110012eee4c28bb987fe200254ec61d0ff9210e4218a9c976f26545dac73d0ff92ece06a859a97631bbc4d04baf8e661ff25d6c40910012eae06a834697531cdc3fe4ba781021e8443888d711c5230647488c0974b120c29a84b69747204c4088637167d2e860618118973f08fc13b4b9d8a7e14ec35c4b9b8f5e090c3694b99958e145a5bfc4d316fd2e5e2a084b0972b13445c986d10b861ebc3d6811701292e4e00e84d10da21b5c3d78248971f1ebc3f44b8b8f5626625c1c06500ce029c3bf87ea96fb248c48f8b738d1e1af25adc04702512c5630285ff0b860304319816289c316fc27085c2955b18cc556466789921b42000c0011202199c5c54af38bb61702333c66710e623f42ee8001120203e457986f50df21bac48a891d1252248434784cb0da21ebc5ca48ed89961702333c001120203e45798b828003199c0008b8e8ccf199c2e2887311fa176c48a800116b62412000c87311fa199c2ed89150b8a23b44888001005200945ab85a10dee24b43038b7312512be63218b7a8ccf)) (q (ReplayFast.packedGroup 6 0x12d2029c03d00a5161605385848b0f029c2c340f3805a03ca07ac02d01e903de01680f68623029418841d181460742027c03d009d074e05181d280a300f40284acd80862b3208cc03f0231093e020824e8493010412444b1806212c2189c0a50625073e05181ce849b0104126425180820942125c041049512de01884b6896700c425944b9806212e2110c02f0441087e017821e843b00bc10e4c538a6a314a5d2c0311749210633d86850d0e002c103884111d22232693c331199134960e683a108d9348e0c886411a4301cc2134d1f8f0e207a68ec5130bfd346e26986da8ac31f8c2b087ea9a331bcc50c4d178996170a68ac1b10b853406026814090d715b42b585c290bf34143cc808110d623ac42f8d010e8a1d0c0304d1389561b02688c7610e5214d435c4d0f836a0fa2686c75b0eba01d2685ca911021342614883e690d321a40404d07857e0a72682c6231a0710444004d018ffe1ff4208840f0c42018267fc2e105be0daa67ec44919f719344104cf981a210441a3486580c2235c4324cf78e6e1ffa67ac5e10b7d33ce3068a2899e303e41b74845908a002a423c061108e229a5aecb5d07cd22e647388b899df0b4c168836a99db0a5c1f34ceb87e203241a348b791d622da674c04d026d339e0f781ed07cd33963fa86910d2a338e14e83e699c31ed441a4b1b8f062c6a66fc64718f12a4e2be8a930101337614c83e699b7128435c4cd983f209c266bc4c30b75335632b883499a70fc43ff4cd196e228ba667c60d0ff93336288848c999712ac35c4b5587de0f9c0c28aa68ef31db45aa47778eee01cc3bc4cc9847e0e0a663c31f08820f3a662c2450715330e038806f0ef53306316881308bf18042ff82cb030a2b1c03a445d88be023c22e4cbf8c4620040bb867098171a6c6054cbd839a048a65dc44f159932e6178829c996f18dc31a8074996b18243238c48996701c40398422996306ec2304caf86c60d7c0c680f4995b0fe45084ad795ae32ae01886bc8a7f14fc2c24ca9863e329e215836a99470c543fb4c9f841a1aea5a1c0411685326e3d98453105d324601680310b61171e2e38589182531ae161842298d30c6418b89f298cf1164330883098cb06dc2e14c558cf619f4526486991d221a2629c4830a3130f6016818d167d2d9e48f8b6713cd30ee01680310b6530ae41f882c95ef0c641a24a9988a20e2a1f2c3e515312a0e2ec8a8287cb2bdc1f2898095f30c5c1c9836c87cb314c1f289a1135230f43c18b8895ef0f944d08af91856170c2df8c3b09a22bdc3fb86c9187930ee56f8af91272021c61d85dd09aa122464f4c3b87ca26844cc8c5315be18b404280870bc2130c57b8c3d0fee1f24618c691183530ae56f862d131a172462983e5134223ec49c80f9022a30ac087897518763154618880b075e073409180d512fa0ca46354c3b822a326c61d437f86fe1fda61dc10f15be18b457c85bb0bc2045405380a113321b7c2788995094230ea629c3e513422a6460fc837183d30ee47d8939003e2bdc5624b6b803603046034a99934a181c54c43e587ca30ec2ec89890af6176c4ba85c50c0e31b21f2cb6b15be2be40428083010e019c63283e518a6319c623845a98cf2b2c6334c5398ca1f2c34b869114c50f965b5898118ca0f943e58af918a626a441a8c9118d1314e40f878d0f0e266434b899c87cb329c21483e518a5319665187f715f22dac6328c3a994f10dc4d443e595f20f944184c658b8624e40418ba10bba3192652c39317cd328e63384cb18c932860628162993f121c3028c9f0fed2dae5b58c66993b2bdc3fb4b6b95be2be40438067193a043c2e184d115ee2dac3fb86050d2e146257bc8fb12722bda5b5c10f193e1fdc5b58acb0d1e0e1c0b08995071a0ed41db898512fa25e418c83f31865327e041806306620cd40b14c9d98762be42f084cb0b86045464dcacb0fee0dfc36b4c998d1e2c4264bc01b09a204642e14c9586621fda62ac8fb127213445658c55003d2f9647d893917ca1fda63bc429103d31ae3fb8365091207ac00f4c3f885211ba61dc6f71876262256fcadf132a2ec4635899115f231dc64789a90c8e30fa649c2030691323e41b87ab105931de63b899899130cec3fb4c7795be306a639c64716f530c605380a5010a021c61e8c310fd531c64cc8793133931be11c86d298d7018c033863e95bf018c0338adf0c7d305e5de835e95332a64591898495bf31cc4c88af9182e202c56f89a1106e26a43238c71104130ee05380a10dc630ec27a4adf95be262460b880718e62be405380a100c623ec49c80670c7612b427784ad098616fc2d880bb003e1a5456281e90d7d2b7e60b880b15be31cc57c806300ce181c63b863b0ba220d42df8c6f12ea043c6354c778f9620f460b4c718852020c0318437086226044c2833107d2059406085be982f2b7c639899115f2018c03386070c7631c44d08c1715df029c0508aee98e3029c0528c76982f262441689a90c8e314256fcc89192231cc05380a1010a018c0438067191e1d7c3e2863b18e22b7c60b4c71895a31c2648c085010e1a4434787c2991f1ae4639806700c62be431d88fb1272129c3fb85bf01861aec0f4801e991b0cbc3fb4c898f06264464487a5191932263c1899119121eac646c9a91917191c40e4c898ed2029c0528085010e) (q (ReplayFast.packedGroup 6 0x27bc4f28a7d13ce278c4f286090b12191c2f885ef104220741e387830fe6363c38489ea94fb172430485890c8e17c4410814708860f1c53e4dd58f36207a6e0c7a30da135ce18c8db11b8224c44b789a713b628d452085890c120e9c2e487f30b3219e46b98a4b178a123c0fc86bc9ae7080c6b94dc1863236c46e08b750c8e19343258a291232255c4c78a3f0dea172451b8dd514f621b46eb87f31bb2376c2cc859b08f6033c42481db1789376e30f861b154137661d383fb86320fea6ebca2912ae24642c5858d109207ec5e24dd58886207c3c1879b1b1e28ea5f4c1fb03fe2fa26e9c6090b122eca6e8c58b0b1a210a6e7c61b1b45370618c89d9139a273c2c48647103a1e0c6e089d11b1e27545738bed13a6275c3478b4716fe36646cd4dc18c8e208422184450b92162449f890112ee29f26d8cdc11b6237366e489e49b9716444244db19b8236c46e58d691b9228da6e5cdc1139e37263238b749b8f265c4af8aa29b8b1bf450e4dc19b6237026e1c047178d37064f88a4b1ad2276a6dec5db1b77043c2df4db19b62190c6dd8647139e36f45418dbf8dd628e26dec6fd143536ee6d8864313b636bc5418db49b731a246dbc58f0fe536c65ba89db1b6236d63758a529b670fcc1a34db18d1e367c6d7c9db1b5b1bf45134dab8bb616aa6d4c1f91789369e42e8da58c16368e2bb866e9b4307e43604d9f95062bc45a3856d0372198a6cec6bd0d720b2410e4d9b8ed21f826cccb9d0b09365e182846a9b2b043c1c243fb87f607fc1a24d93860a25426c8c75f1b2232dc4074d918eea1a4440882c7057a1afc395872f094e159c5cc4d8f8d221d7c394880f10222b1c0c8863a9b1b11045594d8b860a0e7c2354d8988820db26c3c145056d3616253848c9b0715742c24d81888a110c5514d7f8fea0e126bec67d0fe50ade06d884d10f5080610083f5060209f415b4d7b82922a5a6bcc09f013619d24c8c991002e004c00a88c28017127400588ba9aef0c643f942b78e820ada6bac88110d935ce18c87f306922bdc33f868101ae033c1fd884310ba35c630d849b0b3135be33d87f294fb18243f9859b0be217bc33f86810cde02b42a58a7c9adb0eb41d189c49ad735ac1cd83a713b935ae4e28393138d35a61f9895c9acf0a2c3964d658b6212042e04d638cbe198400b4d6185322d526afc5790aea2a8a6aec4e70fc9356e4708bef11e50ec66ad89c7076226ba6adc39d073626aa6acc9ff0e7a27ea6abc60d1481355604380830cc5354e52586f513b535463bc8075095e1afa6a7c2f105ea07da6a6c2430db5352e14c8d0d0e55352668687289a8f1cc44aa829a9a8b010c01f85c09a832dd46a04d4394b21cf45254d4196f627ca696cd2d14aa1cf45234cab805e32aa69fca0f13fa0c7c22083cc9a7b00bc01683629a771a7c69cc32d0fed34de34e87f69a6b17442ea89b29a6712a42774d318d321b42697c32d0fee07ac1af40538142014a696c7370e8e2912695c00d001e0cea694c60d146d30ce2d8818f0b552e5608a838497270ae439549718c1a230a4b6c02d006216b24b4c02f005a0d9a4b2c04300821b6a4a6c1e7129925861b18361058e087a4aec319073e30ca4acc42b072a11aa4aac729057e1cc24a8c1cd075611c24a6c2bb0439252618f842b128b0e5455949418d322e5249ec6991725007e495801e9273245c4a2493792162502497c92f1279246e499893891e7249c49b48ef922623ba475c90711d523a647f88e891cf248c47348e1923e238246dc90311b5235e48788d69187246c461409591f6025245ec8fb117922d647c88b4807b00ac01e403391e200ca455c0211155014e0158052809f00ac027405180560142024c0990091012e04c804a809300d4024404b806a012a04ac8f30129005e00b8094802b005404a40138026025200fc969003d25164aa801e9283252400f493d92da007a49cc971003d24de4b2801e91df254400f48eb928a007a474c93d003d239e4b0801e91c3257400f48db9282007a46bc94d003d230e4ac801e917b24e400f48b5926e007a045c08b003d0226044801e8087010c00f40418082007a01ec03d003d00ce019801e915723bc00f408d811a007a01fc03f003d018645a8060801722d4005408191ae0202427c8d7109d218e470886290a32384428484d91c2213244fc8e11179227647088aa90b7238442d484991ce2122448c8e711212206473888090f3239c43c485991ce216244ac8eb1185223e475889e90fb23ac447487791d621da438c8e9113921be474889490cf23a443e468d91b61a32040c8710101218e437808080c3219c030486190c20182428c86300c1002e428800a909f213c005484d909a002a424c84900152e5600b8b949727005c5c94a7f807229fa614c0c51851325e00b8c969083009c4204d118d2234425b3c76916cd2f6e1d08bda970702945c14b3d8d062cf265dc043197533161998cc496530cac5944b9b8d362e6a56ac04315a903fe01b80fe95a31a5c5684307813a0c1a06dc02501b5037601280dc840f009c1034103806e040a119c039046508c601c8230897b00ec25e44bf807612fa24ec0290939012601180488afb027c2be404b8046012a06cc02501b114fe053853e96b3010c5ac4c15906e30525cbc031172d2e8601f8ba089ab010c26a44b58062) (ReplayFast.packedGroup 6 0xc641d38dd9160a217444284311be2000c0a68c2686e737c401b803906e6251a6f8c3a71be139b63af86be979b262c4a98d8e87fb0c641fe8bcc9cd716fc2e184c30bc107fe73680d5074a192c32683191cd601f40ff83489cdb110c325864d1cd703542e583a506323764582834903f6382c01b8035024939a673089cd16ea172449f890112ee0c64326864b0862207c6b683f3155e2f146f483cd03b20a9416d8cc09ccf262c4a98e65874e363a730c4311cc1398e04f809b0ced39861f9839f08d6096c57b4d57874e37a2384cd5713e21c246e64e5f88021ffc15483cc9caf11142218a7a9b130c7c6c447099aae1c244f88def13c6395c5ba4e5d8a522a8a72bc9c50bc625ec4a189050c8619343258b230c42188c72b881f1cb629ec4438aa108021ffc15483d1879a0f44193814c9cb71e7c4f486fd1506278272bc97b128624142218a7b154210043ff87331cad3966220836d01f216fa72bc6f50dd61bf44f389e91ca2278272ac5330b09394e1fc8c009c9f25f40098017002a23aa6f7c61d1645355e3848def1c9e355c5dc4e4f9bde1c2472983a71c9d33ce30e8cf29c9f37bc3848e4f1ca738d44e74e518d1e2d42727cdef0e12393c71a8e2d9232263c7164e4f9c6a0fea726c18b02810fee4c7895712320fea725ca2d0f1a28c271ac60d177137be71a89db074e37ba722c19f016605326f7cdef1c6a276c3848dad9772181c1ff8a351bae292c18c8347019216cc2568dac9c6b37bc38484311c6a27347228e3f1041392600b80131c8f005446d4e3f9ad60ea471f89aa9c8b2084325864d1a0a24fc48089771be70ffc5dc87ff0c420c6457b83cd103e0acc6f94e35874e38d2721c0ad01b538d67208b339666178c5dc86071c6a38b447ac8f512112cce2f18bb90c0e38d44108bb90c8619943348e2d166636f447e4e41931624542f183a71c5b0c641ff8bb91a0a0f3c41086210c9a38b26d1c6211b4538f62ed8e3c9c7f190c6de4e3d821e0e14579838906660cd42d58481008138ee38382849c7312b43604e37821e04f271ac31907fe262c6eb8993068e03242d984ad1c671bf44c343fb977218846828443088a0c641ff8af707f638b40fd8aa110ca0f4c53d88a30c960a1442f881c9c6312b42d54e2f894e16aa716c31907f60d1c42880ad11160532715c3fb154138a6442885c9c4f1c2c1424e25863237a41a380cf029937be3848db58c3a2ee22a8c64b0aa133064348db514f51c263848cc11bde27c2711c67d13d538864f6878d13d1387e4f5878713d9387640988110eea2ab26f7c9ef138a10c437a8dee9c3707344d64e198932384c2cc4e178bba16fc07c810f17f227726f7c97d120e27146b6881f10421e0c3218def1022203c1f88aad08d60b0c18287e313d9382e2e4886914f6376c7058e130b35382e06980cd1b6b2174249884499831c246608db51c16297a70acddb1766384e2c5858d1089384634886ba9c1f21a453d886d109221746ed84929c1b07b414d4e0b93b20e9c4ec85e31c152c3607c8b0c9bef0dac410881f19fa08943258df69c17268c4b584311be307fc5e24db599821c246f88db513b538261f98d249c0f10ac5024db5934e25bc49883190bc60e9c2e48de907f60fcc5e2834703f6033c7028db51bd605341e74e059112222c42488510c36124a6dac3a706320fcc1a380d5138610ac5028dad021e23b46da4e0386660cd448d4df19ada37c2700c10f11d937fe6fe82450b8619546f248ed8bba23b26fec24509a637926fdc1430c0137ce16d8aa2868717246f941ff8b922084325864d103e37a40fd8027063237ec0ff81fb0406009c18c861b1bb62fa44328a7b0fe61e6c3cf82db0d1a11ec1e683430b3937ee5578df70b1616646fcc47b0fe537de4268849111621b40a682db07a937d64348a7b10ba376c24d85a09be721a44368a7b10ba376c2498849155f163455744938b16124c2cc4df19be62dd4321843107e6207c6fa8dd7078637bc031806507ca37c26facdf316ea19343258431103e0f0c408880f0c6631ac6fa4d7586da33fc6ba80fe9beb1e0c1f984310632178c6f48347019e0f3c1e6846d08d6053416d809b060a222c43187e312cd165e2cc8679091e1afa12ec02717d2165c2bb825d09b115462a8866e9be70c642f18977127e10c41f9881f104219343258de9068e0f3c1e680cf165537c621188129bdf37c46f78775155a117a6f7cdf108be18cc59f8dee9be3247c3af8769124e1e1c4954def9522291c3c38a449bdb1a7c147872a9bd70fcc0e2846c8a6315e42984de986320ff46f3c0d7068d33063848cc11ae6297a6f2c017002601026f1c7110a461c5a6b9cd7313b12db63478b6c9bc31a443b186be9bbf1a3c35d4db189a21b6a6b9c3a7134625ac6d84cc18786330449989a913b628d431683a71026203c22f83f10596375c525875f1ae6108a660ccc1139a0e9c4a9898b1b632dd4326864b1b1f0c6421883f31b1d33066d883a71b6218b4409880f05960fc461d83c316ea190c66086010bfe019c0438a611bae16cc4ca875f18a537765f689a09baf080c57b4db18c5a30ec4bc845f0c862dd2595c2db1655363e1a383cf08d6349423680ad02de0bf406d887910d9117e409845f101d35ce0c2818d0c0616cc53ec56518a51c266d88d7313e2278c482894312f6)))) (q (q (ReplayFast.packedGroup 6 0x11d425e4ead8cbe1efc41a4eab83620462754c36d05ba0dba065c0cb063a0d1a592c5af0b6206445924ea7809a13ca6a3c7f51a8d3a962548e729d47005400b803e9d43193c5a94e9f8f461b4a74ec4af0d713a6e327881c9d3316242f84e97817603ca74ac3cd1d27076415282849d231bbc4e84e8f81aa048a746c1db040d2eee0fc8bba9d17185c30c8d809d1305240a280da9d0f0bfc2354e8587422eaa741c48f01921672740c4430f22207a58ec773163939fe03088ce9cfb1a3c5a34e7b8c22166273cc3f31b2d396e310874b0ff938963118e1788062002200c4010e131d343ff41fb83f61fe441d87089c1710043ff4e058e8a1ffa6fbc697168d303e3038c0e9b5b0eac12fc1cd08dd07ee0fd89c50dfa097a1d2c4d30b85097e6b681fb13c227c412f89ad08620e926abc6430bba36ea1d2c8210c86385a12fc1fb13de0e944f185c913e225ec4a18905138a10c465a81cd18062084597846f07ee0fd432682fd1c1621b40028009064a22046fb810304be049a1bfc4cb0d1e1b5c1bf85c2874b35b40fd89c5074a355c26b89f108622dd4597881f0c86191c32689e50c5a17fc6d689ad0bb637662d58dcd890614d42594dad8ba2164c4bd8943008e07346018e5b0252049c1fb8a7b015621dc06e4d5783f627840fd89f11ada10c45ba86430c8e279431686010bb239a470b8838874b07ec4f889c5074a09722cbc60108e720e42d943a59c7618b46e6425d8dfa27820fdc00313b607ec1d38db51b59096e42c886084b3073406d41fb8006276c0fd86f5149507ee0018a5f13b6096451a85c91aae0e9c18c81fb0c8639e43b483f3178a0e941a381f91386096c2cb876903f228d44d3896f0d761a4c34a891b0212170c2df84bb0bba0974513425b8cd2096c23841fb8006276c384883d146a24c418c83a707e60d1c06785c91aae269c6ec896f178a07ec70281f90ed2384452c84730ce219bc0e28e250b2f165c3f94e25978a07ec1f98d571bb20e9c18c858917d238942b983cf085a0d0a6ebc5890b312fd634487f288e7186c2ca88610fe60ff6344884884b3000c4ed83a706320fcc5e283fd0c8609644e18dbd17ea281212cc3f30632276c1d38347178a07ec4b78931023617540e68d2512a2032c1e08429085610bc12c8a05024e03e4081838510fe380c239884487fb000c4ed83fd1386176c4ed83a707e6375c5258319068e03242d785b10c0e12b40298a270ba219c40df81410272043c1dd4527839605f433843fd874e0fcc4d389310632175462481cd178a0d1c33a846d12a2032c293842b085e09641fe812710fe040a73cc83d0e1139de1a38e75819216ca739c5d90b5539c605580fe956f07e455b4e6f8bb616ba734c62d0b5d39062ec85ae9c77176471841e383c638ea1d2c3a5175538fe25685b09abf027c6af4e3d827a04fc0c481ce9c5b1ca4715c8070bfd0ff61d283fd1c55362e1f98d8a9be715742c34d7387e20d1a6b5cd730bfd2cce25689018eae1ae21fdc87901b5000e00183fb074e24046da89cc92030fec00183a71c7e0ea46b5838d1772208421489ab1206181c71e43fb80060fec49f890112ee10c44108b2f0c9a34146f943fb800636d41fd84311c6a390451443fb80062dd43238b3307f638b2599c59308622cca733c3350fed399643882849cb31a3c3b486ba9caf10c47044df18666363e34f87f69b1b0ccc562400380062dd26b9c1b50c052f3633a85270ce1238e12386da9073060c05e80f28007000c2c98d730c8e190c00183191072273c3168601028610c4613483990720ea4325864d0c8e000c2c9843111c6255c4c78d8e91c7190c18c862d0c02050c61348398c86000c41c85d111c627644e08a25074e36f45418a0314a21104530c2291671238e2e885c50c8e190c18c83c314c2273c71f88e294c30e9c5304b2b94362a0c51c4a618c860c641e188e3136e286c6de8a8313f2363451c48e38c5a30ec2d585af0c0217fc0648183017a058c2418535068e024404183f10a322a4440b48398c961934321800306321c24530896b1346276441c89c1074e1f2c6de8a0308822a2467f8d7506da0dac04080b5016608a447187f307aa1c2c3d04a61979a192c32686470b2629844ab898f1be12986303864306320f0c30085ff0286395c1d38b2b12e636f42ed897f0b5616bc6638535019229841f88349102e080c3ba89929caf190c30081430bfe30ec1e18979135636f42ed89c70b5616bc66384830a6a03b407183f102c6205c0488a910a312f36325864d0c8e164c7318bcd12ae37c673289ce979b190c18c8bcd13b227041d38dbd0bb639645014bcd9cc6190c31686010286190c59589ab1b7a271c1f98cc69657190c18c83a7165600dc01c893b06de36f44a34b2b874e192c32685931b1d2c1618c8347079e0f3406781a31655000e0018b750c8e255c4c789cf145210c46f840039cd2000c5ba41ff8ebe205a001c6070632190c00189cd0c02050c49f890112ee192c3268431103e0f541e782a705b6376c53d40038c96193400183a503fe2f321b9c52f154107fe1d286650cd203540ff8099025107fe2f181fe8007192c3268e670cd2178c0018373013a25fc1d3844108dd0dce3258319074e37645828ddb06e611044a38e568007190c0018973021e16fc2ee8e328007186c30f864d0bc6) (q (ReplayFast.packedGroup 6 0x8462488050cee153c72e4f0988122eaa783c79910d11126224836d034a2082782c0ad02953c0e20787089e0300c401786c09dff00c40168ef69dfb191c41085f10852050c1f448b190a222c277dc74f1df318943fe4ef58c3a315a776c5c30bb213525bec031005e1bbc3718b7c9dd719e43f94ee7977a0d924b4c011001e00342c489689d9f00c40158011001e00343728eec9d970044007800d0c0e17fc4b84deb885e37aa67dc44519f53b262ee85be9c6f035c2cd4cc18f1e192c40e4cab826e23fa4b4c65711851f5e1ff87fe8bcf3b24300434f92720b6e2ed8c9082df0044007800d02de007c3fa86ef198105be008800f001a0c54034802d00560d3c4998ee512d238dc48b8cab0bce247c16d890b086e0db407c8ee702de3b3c2c680ab01f616742cd88ff0932182447788c30bba3b2c09c416f869e24cc0b782db121610dc4b4831506d6088c3fa802b005e08941168903124609cc3eb86d29dcf179c48f8e37122e0c542c58edb8cfe1fca767c34f12660b6c485843712d20c5447c88f10042211467e881f165e33fc53d42db9c6e245c006800f00223b941a7893306520cc4475890f07e60b6a2f3c00d001e00442f3892f0fea00c40178eea9beb0814202834499570d3c499816f001a003c00885e7125e32ac46b8331121610dc7728e37122e25a4303832b11d62abc3fa8031005e201c35f891f062a23e447880210aa233f440f8d7519fe2eac06a8407080a37d2655c969069e24cc6418783195538de008800f001a179c497834f126638dc773890706560ca46a04d81926e10c419888d692d30044007800d07460e6476745e79dca34ac1a78933062a23e4478802110021ff476d83f1056a247c3a785510bce193477a890f07fe38944838aa11b0229ec1948969103e242c1c68cfe9deb0d3c4998d2b1dca1ff440082b51db6247c3a785e70c9a1544008800f001a0c5447c88f100420cac19888eb12160e4c6828aa114f63b8e2238cff103d179e2a8881d104223e4478802110360b8465f85e70ce10d3e0b7800d001e004441b892f1a560d3a763c2970e5534ae008800f001a181c30e8c3b12710d3e0b7800d001e004441b892f175a3b1a0b7cef512660044007800d02de24bc771882f105a06ec008800f001a195c32f8971012a2c8c64d88d682df05bc7718ef5126620bc1ba882d0376190c034806d0cae197c04a8c9b1a560d3c40986070c76312464885db11fd3bde31685b29deb3b8c0b7838d19553bce0e688e89de3190c6a0411f837e03e4016802b0b8a047c09c88fe99570c543fa8cab123e1b7c37a892312061b4c5a7822312163bbe21b836a9dc70044007800d1dc624cc3c18c8311ae0cc45c4890a9dc70044006800f0f56239c3fa8ee29ddb13c44774eeb8ed21afa352c6a50ff91aa6354859c9dcb00c401685c50b62172448b4edf8f462d1a352c7f30d4a166276dc7f500620044007800d005e1afc39987690ffa24ba660ccab123d179e0cd8aa282df0044007800d02de23ac2f38939198224cc71bc011001e0034018802d0b66181c71b88d70662242c5d6892f1dce2dea71bc011001e0034018802d0b66181c1f9843110022084773892e998305bc76d8cc11c6e3b763d8865f10593b163b489278ffe24ba2f3c5930022003c006816f11d6179c1f8840907e624bc46b881106621d643b4890b124e247c7628933086e0044007800d0fea1bcc40f8bd111de1e0c5a389229daf06ec76b4ec590221d64409806b001e326c14e8ec5012a11544188ed7836a0faa762c06900da2b0c32d863a9c6f025464d84571a55330622a84591a55179e007800d002205bc47583a3062a179c5d588e88bcf003c006801102de23ac2f3893300d200b40158ed7198204dc7618ec5039d33062db810d1dbe20b22f3c011001e00341d18315175623fc76e89370662243c16d85c51c6d0b6e21883a3062a23e44788021068e0d146f483cd079e207c4108b2f08d6033c0ec82ab05b6068c58285e719813b7618a802d005610dc1b6846d01f206fc09b416f80d601a4016802b06560ca44b4890f12160fc476e8ee5126610946a083991dce245c0b785c50b9e23fc0a08ee9837e11b20b7c399062a23e44788021198e0f3440f8b2f16720db4236846b03460b6c0ee80b302de0a8c53d8aa11982221c3088e449dcf00c40168011001e00342d9862d0c8e230a772cedd0652242c4b483f100d200b40158ee51d860e6460088ff026e16dc76b4ee58022003c00687f5105a1eac4738ee399563b8636f891e9dbf1ecc3d880949dbb0ca4485832b121e10a422089331db720bc41887b30f62198404a4ed98da21b5c3d782489daf01a4016802b1da53b5633f8681108538de016802b1c6d256618289589da7050409e81ab039d3b463ac87289be713cc6f984f69d9f24dc19489069d9b126c24a8a969d8f2c8c7634ecb839e06a476186009d9315943014ec7920e0cac46b4ec5835a20c2761c1af039d1d863b1876100e93b06038806f0efd3afe20f842100e92b6e408880f083e108456d4b919022203c35d819117213af620d841d196e01d42a1880e9d77061c1f64eb987d20af41f7428385ae07741414eb7966a0fb41778d06838f10340e384709d6b1fbc1a24eb388a20f9a54ac1fd1529370634b8dc09d63103c3a887fe9d5f1a0418d87f288eb) (ReplayFast.packedGroup 6 0x3b2e41b8830965b003c006801111d601ac03487f9084e2cb44b88bac965b102416e891f02de0044007800d17de34944798b2d11ae0f9c14b80950a2619547658bac965b01a400683c308622c8c0b189330c0e2cb2787c069005a00ac2ed8ed29a7b05bc69e4f0b8f4e1ca2780c38d02de00b401783a306c6241a779c6850d0e2122773c5ff0ada1ca2762c7bb0cb620d2761c19b033a2082736c2e906252d9e228883492db1ccc542492785e6092a485c1cd1d1d23ee1f88429180121f66798bac85bb0044006800f02de00b401782dd07e20d944758409125e2df43b48f0085bb00c4017887d0e661b02168c2dd05a1077e0ef81d706890b46168846a90fb0044006800f10fa2df247cc6911cd921f6008800f001a3b14780402182de23ec0168011001e00340178021120e242c495887d123e0d941f88f010e662d9c493487d8022003c006896d11f23b0c23686f311de21f4008800f001a17747794ecf864616343f94ec380423866483816f005a00bc6124d2b839a3124631c6770a9e15f2485c96d121623e40108907005a00ac0178e1907e211ac23682fb060a06fc0e6890311fe0ee409b826f01f2088c1b8496d801a0044007890b0856235c01089071b9e24bc0b7802d005e0d946958bbc90fb003400780110042241c485887d063e235c6e7892f18c6181c4b6861d122d3866010890702de00b401783649b9f05bc016802f194b10641b24c638042241c0b7802d005e3b9a612c3f106c92f5e24a859890fb0084483890b02de00b4008800f001a00bc43e842b11ae0d941f88419125e34ac400496999a60d9243ec87d11f30e6448548f18c26200243ec90b06da03e4010890702de00b40158011001e0034017836507e211b40df81391de50d3e33c87f685b71624309859a855710141a28257855611aa036c4070093072c236402192160084487842b07e62f2c0df887c8043242c008800f001a095c47f8bd70b8a0d3c16d89170bba244c047833d00d601a4018806d005e00840d981b50352057c461863b0c1216242cc8499123e012421b8933106220d4478842710121b02478c16f00d6003c1f3829d03fe047e3d2883e8093095c47f8bd7069e043416d89170b8a242c1c78aaf067a00b401581370776094c18b8c5f0bba244c0ca836d00920daa010c25711fe0d3c16d891717ae008422a88f11265012608f8405009100861a7808f067a242c0b7806b00d2003c1f783e9053a0fc42138021086e24cc3308c251061008612b88ff069e0b6c48b890b071e0c5c1a380cf068a065447c802112d20db423581bf01fe0aac08f8ddb10fd309612b88ff069e0044007800d17ae024403685dd0b0a198441a88370f6a007c47384d51d9d2f5e12b88ff069e0434034802d00562eae09c8ec30b7d25a6485838f02de0044007800d08da2f2c1f88baa89b3176c2d8434f84ae23fc008800f001a13641a748f1921610dc12b838f19fa207c597896912160e3c18b8cff086e095c47c88f1004235d453d80cf1bb610141a344d992161364499843704ae0c5c1c788f911e200845eb896919fa208440f8b2f0cd233fc2368a7b080a376a5ebc90b09b224cc21b8069039e095c63188fe92d30c5c47c88f10b8a2abc67e881f165e35d226cc25711fe1364485831702de1fdc33c8bd70bb6245c4b487f297af05bc3fb8031005a16c448b84d912d219e4612890a913f0c5c652485b852e0fba26cc069039e38641f88bd7080e101412b88ff05b6245c4858317071e0cf4016802b005e136417d836d06d603e4111813704e60eea26cc25711fe242c18b838f067a23e4016802b004217241b6836b08de03e40e28139026e17741dd891304a60124002858d019e2abc2ce83490c36126443084bf9122081a024c8f911e2008407f887f1106376c550885b113e15dc6e784970926012442284d9045a155c25f4e199e1601a40e78011001e003443e8429106220dc5becb7d003d21f612b88ff12160c5c1c788f9005a00ac010836d01f204e42ed8917068a0d1c236846b023e0aac05581c51bb621fc07f411f92160e3c23681c508d6095c47f8317067a23c4016802b004203e408f8139026e17742ed83bb1226245c1298aaf01fe21fc1a2836b10fa0aac0eb8e19040d3c2e03481cf04ae23fc19e806b0022003c006892f084e2f5c78585db122e3c3630e8bac9e17095c47f890b18c70c5c1c7802d0056318c09c4bd7921605bc0358011001e0034214842b11ae0f9c5eb88349cbb0bdc2314de7852e114c1f74cf9881211aa62fc4071bcd2f2e1c7842b17952f5e17880950f760a725d5c3e911ad23563038bac84af0044007800d12160cf408d83bd062e0e3c015802f0baa07345eb892f11aa0dac237822305f609bc46d830504ae08a449581291246035449c8eff1876230c3038c490c86191c647893291ab0034007801117ae24bc2ea890b039a10a421b89331756312433b864311aa24e464888310bb220dc489857b003d2356485843311f223c421a8bab189217540e686770a9e218c46a8437176616243294bab801a003c008890b0856235c21b8933086a10cc2148317071e05bc47c88f1004201b43038c3b122e2eac304861b0c3e0fc420288c31542195c1f38a7b0bfe20d42a48c5e97af242c0e68317071e102467c83451a4a2f5c21984351a5607342ea88f911e2))) (q (ReplayFast.packedGroup 6 0x1a3c7b18f5a9ecf30c43fc806500ce1a8c3bf8f65814e029405086df0fca13d436489988e0317bc380881c98631a5c61889989ec7029c05086b109e216d427b4f6180ca019c34b868f0efd316662c87331ec21ff27afc6970d1e2f6262ccc591ebe26825dbcbb7133939fe73f857c98b331647b0c0850106021c32b860d132131665d4899d0d2231627afc0a7014a1f9441287ea9ebb184c3fe4f5b8f921f927acc61d175112de24284b69eaf05843014f5584a209ca7a9c0c902513d4624284b29e9f12146284c93874e324a7a6c57d0ce93d2e07785ae9e930cac1948f4787f227ca7a2c41906560f9a7a1c7350e1d304e2e68c129e830e1c49383849e7f006c07a4f3d85321cba79ac36306be063479a4f3b86560d7c79cc415082e01d279bc32d0d2a0d8c1af86bb0d7a06342a18f35859601d2799c337067224da201c7fd10021d2c201885c9e631a5435f4f2f8cb205743004f2d8a8a064403a4dcb8b1e372a795c4cb15e22d1c36c8d3102121a6c0204f29864a1fca549c6470b92322c2cc849b09323a6441085510cde06841708a929e4f106c4084f259026203c20e8b3e9e472a4421088129e4308f43694f1f930200540098017126d3c764008f1b8cd211b278cc81f165e3b0c16a8a7a994f28546538a029e2f0cbc34b832d12ca0cac6a384870da13c5607783609e233b3c19088489e03018446f875290971104544836b0f06212a772c0e901e20592474c975002a005c00988e89dc30c5c1c7836a9d7f072c30f86708f0b1e144f54ebd938a27a44ee894913bd3a8e1818aa295b71a5c3da8b46801b003456d4e1d801a3af270cc00d1d7d38560068ea2963b003458e4761801a1d82685c00d1a152e460068b90964b0034592445f801a117a6ffc00d1c3937f60068dfc9bcb00346f24d91801a37fa6a8c00d1aa135860068d909a9700346a54d49801a3582045c00d011535160068d4881130034044403f801a00fa046c00d011901060068040808700340214965801a259265bc00d196d1de6006877896ab00345aa4d0d801a3432657c00d195d2e8e0068ba2967f003459f4aad801a2ab256cc00d15b101d60068074954f00345534a91801a2a42555c00d1555215e06a81cd001e3c440948e1510ae012a491c191030e0faa035c00d0fea0104021892311c21b5c0354c518a8612ca491c923126700346a2492392661da4491801e989f177c0794933801a00fc0218933003e313c30385c315c2190c62888ee9b9f177c09c4c4f902e24cc00f8c4f124717144914d818a6a145a675c2c30625241e00687f50082010c3718906989f16bc1f8831501920d4c4758a9587460d1a499c00d007e010c499881717fe0fc448d8a9515e623a4600c3af180130660c28162952b10dc6c04933801a181c01f80430b86351457986430b8a3064474492b895e16ca491c00d007e010c2e18af315c2190c4748bfd11dd247e41585c2921f0aec14d49078dae239a481c5c90b351dc63b8881091ff0e4c62748fb8d2e1ed436d48058eb2007c3af86ef11c11b5634b86da85bb1024402416f8936125454a40698c5a00ae40b8ceb0b650086006804100861b7c47386970f461b52008c00d008200fc18a8317063224dc54c88d6801f07f418d8348801b3b9416e891f00420044007800d00d200ac47f83b70dea236a017c6970f723b1a015c1cd005500b63da882e805701a4010802b120e240c6e7890f1c323c04008800f001a0ecc46d846d08e210c418289331256240c015890702de00b401783651e023b8449187ab11f6309641b882e920700ac483816f005a00bc6128ee112460044007800d125e0b7448f8bef120623ca789c7511dbf102c3ff490382de2ac23ecc2fb04e500c634b8ede80570cf408d80690056094c1e0402b9dc2248c4818021047e0b7448f803100560044007800d005e1bcc37788ef099609cc278892b0fb21b62770c2dd1dc13c46202820506993c3e32c8f0989aa170a77fc10f1b76170c2ee84d49c330fcc70c4d3d881a18644004cab8ca220825fbc11707152df640c81fa922f045c1c2490b8b12230e309859886bb0fc45fb8800812b15c417d87e480d71b7c47340698022003c0068b7d00d2243c007800d002234f447583f306320b7448f88c3122e3c04010816f00d623bc04a835d070a0e0c6b483471206035411d8eff11fd0d76487800f001a004469e88eb07e60b7448f8f01005600bc214895d120609e417d846a812b00c40158caa80d305bc018802d00560044007800d005e01a41ae88eb00d623bc48580951957160426384f09217230c48b8f01004205bc4858384812b0084227844d012901ae16e86f3123d01a61f8806b001e00340088dcf11d6230c48b8f01121600840b78069005a00ac1c28429089e34940e78caa92170084008800f001a03e4087890b11d101ae0b7802d005e01ac0348363084d3bfe085809499231edc68d4c3b8c3a3c243f88bb2922710ec55148c3802200340078f0f11d2244c007800d002234f4475802102de230c1c24913802200340078f0f11d234f44758913118710a4461892f165b102469248c388520084008800f001a3bfc61d88c30c0e306432389331c12114446b491380420034008800f1a7a3c3c08b88e9039a2cb44978eff192230ec46185d90b6e181c48986710cee191c2bd89331256) (q (ReplayFast.packedGroup 6 0x5c00a896480d3018c5a14065802a3792031c087010a020c4d48e4f0746018c18a806880c7021c04280831352393c032834500c6021c04280831352393c1f984b680cf187c2cd406593322654032898900ce07e435e806309423272031c0651312018c050898d0bba025a050c087010a020c4d48e4f13020e3c18b88f7134a01944c48999132a019c2568adf156e1af204bc9a9077a25d404380850106393c4c0838f00c6171418b8999132a019c05280a101aa30d40fc86bd04f2123c04b897880c701944c480a7014213d42658999132a01944c48aef014e028427b848f12fa26040438085010626a4727838f09420c5c05280a300c624d41de88bd0272032407b8349003207e47aa48bd80ce042445e8f8f0fed25f60438085010626a47278981071e26342e489790776025c6aa8b8291ef25f439988f7131a18740438085010626a47cd4935814a028404282771946094247bc065131226644ca806716a1025e0438085010626a47278935012e23dc2ce85a10fe2186c30f8be906912e2e2208b38935301944c48067014e02844d48bd909e126a60328989133226542508be493433a0c35f49858032084c65743e581921682032c06513423e4405380a507ca20ec3f543e593423e4405380a50dd22e2c3f2406593423e4403289a907ca2ffa032c9a11f223e5c03380850106021c7d083e5102e10644c28b751906190c3238783132217fc3008c53090601927d0c0850106021c7d08e4e9f4708a47704fa1933226544d08f9100ce1aec0fc8bc5130a019c1f28c95102e26041f888fe9f3f20f44074f9d866e1fda7cdcbad1c9d3e661a2834d063a036a7cbc999132a019c35c8f9113431bdc4d04f958652043c1da83869f2700640794ab7956e16ca7c8c999132a1ccc3b4897d13493e3e4cc8995014a028410681ef04e53e363258b529f1703bc7c4c3b906c52f960338be49f0f176c0794f85886e3b827c1c1e7043d3e0620c8816916322c42094f7f81de16ca7bec2990e5525f63ff8c1f130a10244be832b00d13dee07783649ef308dc1c14bf988562fe2680c3b90bbe03bc6804f778c1a3122622c46d08e20b4c1834999933231125ecc4c317c92ec61948ab0933326644d48bb10f6a1bcc4c48067168d2ec64cc89a90d462f645d84f75862e0dba7b9c31515610196032872a9ee31eac3694beb803603ca4ccc99918892b2e15782b508e114a629785290ced26664cc878315962faa7b7c2ad060d3db63268f6b88762082565c0670dea2b2a4cccbeb1332207a61dc3a118753a3e0e683af1d1d328e05280a104f2079413b4beb93022fac3c1839919463112032c08300c6019400c829902c501960428065117a058414d4f69890e1352651c0670da6088c6518eee9ecf1d644074f6582f211b2423c847060d3d8630c86171541334e3998cd29eb71034751c6271001377620587ff055e11c26aac0a30142018c0a0813f017603da638c39906e1316e17f8ea298b31a9424e470988161c22618c21306c92d1621c8b4491b3018446c4c1f87f21ffa60ec40b08d5306e3c38c82982b14542ff4beb971226025f1c4f90bfd2f0e3c38b88970703544ba4acb969e25e24ccc431096f261419880698fee019e0348b83132a019c25b8c5b178625d45c18be313322b2c4ca88ed17d52b2e5f1899902122b2a5e1cbe31332019c5c18069096e029c050811b178617825fec363017632ba5f1cb8318351c6e24484d48d570abc23540698d56019c5c180691ea2265405380a109ea132c62246ab80ce2e0c638806987ca39cc03486ab134a2e0c1f285b3132a16ac5f1869f0d3a22f40718975010e171405d89891bba190c6aa8c1517fa2682034c6ab134a2e0c1f285b3132a16ac5f1869f0d3a22f40718975010e021404180e91c9e0ea405e87f50c061c6c3938069102e0c641f8898507de10a46924adf8c5a2b7a5dbc11507152e0e34789990d221aac4d280a7014a021404386e31342307c3b48f5a8d570f94355499d82c20fb2355c99d17061aac2e48c31131a38c45418c1c8d572e0c4ce87f900ce1aac4c685ab176e26547a886df0dde26644d08f611ec92ede2d58485010e1a3c71884d50b751aae35580c9133a0214041808700ce2edc34886930a3217fc62c4bb79706019c2c984b718b62652355c99d170616ec24485bf1ece25d42d7898d0c3a17240428083010e2edc45e80c10c0226442c48f690ffa166435589949ecf26740518b830b5e263430e80a1027204242dd8489117a2ede34a869f176d2ee606482da9707020c0428087133a019c5c186910d2614642ff89910d1e1a5445e8065053a17143fa8f6712ea3da44c685d909aa18342e18801017603041f885b307da1ad44c283651772393a7b4c5890c261a3c4cc87f50b36032406a897d11e20fc41b282190dd625e25c1c7f917053d9e2ee81091e113d8e3a787fc9ebf185c3fe4ddd8d3a1a5c7764c718bb23d4262cc2db13212f7e08a85c29707265437786df1342266434b8f5f10762e0a4cec06718b2267463889951bba1bcc4c485d9096e2f7a6eecc59183a31c64d4864318e220724cec99d131231644d48643103a31c4379899498e31a3c3488c709863262403385cd0bae26344ba85ab0b5e038c2428f510d2a22f24cecc591352190c618899d1bba30c462c80a7014a02140438f67132a) (ReplayFast.packedGroup 6 0x418622b8459002d417e2d88c3301e541762628a8aa0a70edc829504d97be1984826505b866608dc5fb5059802e133460450578e6e2a1282ac5cf1d1d3fb63df8fec923f08fc2658c0b15161b648259019123d414e22c810b0711414639b87d6a09f13440215019822e4062826cbdf0cbe004a825cbf707162edc80c9049a03a36c401f50478b9e17344d94bf788b22fda822c40908d9410e2698cbb089a113c7f5504195de1b5a53ac68f14e940fe578903d822a407281dc2e90fcd246e0098017123540e62b681bb05ee005281bc7e90fc20b14188503591222182819c661022e1b3c2e1503187e22bea817c515053540b619483b3199140ae26884d30026010a68dc2450d3600543df8d1aa0530ca41d98cf8a04f091c6fe85c2a04b02ac08150238df2274a810c21913a537ee59183cf0c0e37ea70ac7b30f623852189c27704ea0b04189501f86520ecc64e501d8d361a6401f501b8da6091c04350198f7e1f046a64c099ac6170a16bc5c918110abe52989db13e2321c52542a583ae0b5c15282aea02b0cbc196891a9e0f1e6c783480d901a405280bc4191f0240561b080eb167d33e611f838690df184c2fa43738c0217fc0ac850d00e90abe119886f040d05e62048cf908da2a145d682af1e3205e41b94d0988363422809c3b306523cd2808c3af073226ba807c3af13793a2e5d18e8b201b204440786351c31402e10686bc9b5b0c146d64f619026203c745c76f1c313a067408f611d161e3e3c78e9a9d1711142008e8b10d2100a7b0ce8108022084597865110d229ec7b084029ccb10ac732500987f233da14ac2950029401e1f681b302c9401640b9003883a400620d80749fff204c407841d16393ff627d8aa29ff73c945d18ff9883632da792c8371e492e9e1af8c4106c91aae40f8b2f174d0ac615a86aa84af0ac412b4ff7872a0c841128eee9feb059403a81b308360a341f34ff39fe627443758a429fe71b7c37a89d29e5b292437a89d880c7018c7964f3580c63cd279dc0631e753c960318f249e6f018c79b400d80c6003270ec0631c3938660318e189c2b018c70a4b1d80c62c723b0c0630ec1342e0318d0a9723018c5c84b2580c62c9222fc06308bd37fe0318dfe9bfb018c6fe4d9180c636426a8c0631aa135860318d609a97018c6a54d4980c635226a2c0631a89005603180148027018c009401780c6005a6b1c0631ac532de0318cb68ef3018c3bc4cbb80c632ea5aac06316a934360318d0c987b018c61e494180c625025d1c06317452cfe0318b3e955b018c5564ad580c62b5256cc06315b1013e031804e80a3018c0284acd80c62b3203ac06300e92a9e0318aa69523018c5484aab80c62aaa7f8c58b0b1a29fa7f7c7ad1fdb132436c4feb80c601940098017002a010c36c4c2d876e30b27f4c7590e593f9e031862f0c5601d20c5c18b0b5d3f9616382209fc70edc6ca40cb8742032a7f0c2c906c93f7e4178aef07153f760318cb70ef93f6e2a185450b653f66031821916f21af42a18f349faf10dc52e4e658732399279cc0631e713f561638fd3832210927e8c2cb05920d9a724c063105e20b45a581bb08ae39227e7c06315221caa7e6c5bb0b86177408c4e4780c6005c7234b7d80c60e1c36b8b7d0da53f2e2b38fc98c0a2bf42ff8fc7830e371a7e2c0bb02313f0e22983e705e220d2687c1bb1a1d3f063fa86d71a623efe17a824885371cbc39482f105353ef603180150026005c46b4fbb8e521cb434f8fb985de0a6a791c0631e46203a7dbc063095a38c435c86bd1866151416480749f6b158c24385169f670074288829c9a9f08346a74fb186720cdc4754faf8f8220d2549cc8b0c1216243c68a929b8f06c46e34fad8e6e27aa7cdc1bb1f353eae0ac83ec9f532bfc4f64fa7898e16ea7d2c79313d53e8609e813e9f3706cc3004f9787f223c2437c86f11193e4622c84571c9d3e3e2058f69860611aa732c3f9063e2c8c60f840116720f3c1e6852f02e61cdc42e82d103ba3992695cd2b01b13c162fa85ef03463c127aac27b05993d3e089808884db018c136804e9e87156c72a4105820a022205bc0b702953cf612386d29e230b1c1f34eb3904220742f782e10aaa2e9a755c9df063e277274ec5370a313a0e0db845a9ca718142ff818702c5383603786409bcb284c3a38a0c9b8f03040b14d8593ba26b44ef8397872e10ac7294d55975a279a6a6c0630026385261dca2d13d230ec4dd478593da1e144f44ca38ab614cc2c34ba5974a18142ff81870a82190264ec23b070504f60e781d10312013409e4be588ae2f925f4c65f0f7620b25f2c7bd105d2f6617b87c2972b018c00a8017002624ba5c1c2e904ed2df60db8acc9687013413b4aef85ea019256fc1170b7d01960318064956f018c3308d63002a004c78f8041007e0e2a425c31f109526a61298b7c80070cf400149a5866a2e5231ec063030601d231cc63900e218f24ccc7ef1e21265612981fa82df009c0b7498d804e2fa2001c819000526264908dc6930319f47a1497d8ed63a724bcc7af1e4125d634d8d4c926b1a7c79e490f86623aca0f1c2a903c523de3498d84917b0bb470644b78ac63da2053c6b11e9d02960f3890e8147030475540a189e6157427b409780c60054009801711cd021e3338082810b018c3df8ad500d21b5a041c0630026))))) (q (q (q (ReplayFast.packedGroup 6 0x18745175149a14e2072860d0c100291f1e394916f0f8d179e8a485e718a646e604890b0a36f285c52989db129228128dac42b13f946ce30e8a5aa363187452851af8f1a320a8d6c80123570fe420489de995b20043fe8cad0e6e46a65918a12a34f282421891109c9339243fb51a5875a27628d1c431140d4686321919f903a208489b8793232d46762b484d48007284c00189eca337030401f4fad9f5a27b2703ce07142d466650a861d1411465e2188a0ea32b285c52f90e3183d464e8a9881e9dcf144c7735191874627c28c7c3a302f1463619483b306bd462e32c8600a31332843fb5187949e2b9c52a518587a6460e1e681a10299460602883bd04dd0a161e983cf05b20a128bfc4d515f945f6009815722ce01d2583c83f160d45ee1dd8136a2f310ac5005177885627da8bac59d02fa16624b2c08312ea25928b9c0bb007d45c61df8960a2df1ca4178872ea2db283454489fa9acf1ef46b3516b841207da8b4c1cf1b9d459e3de828b0e5545960ae8088a0d30cd483451638f8208f436d5161906a455c2ff515f842a0d7a8aed12d1039456e41f882ea2b30cb485251578ace314a8aac2bd06c9454e21b89f2a2a30ffc1e9514f8d3e0a54395514782a605748a38074a29b246c5ba8fbca29717043fb81150d3e00fa8a4c5ff2286180a8a3cded011145161fc895c9d5710ac5014c6998d23aaa8a1c1b52161450650a8441140544fe2188a0ca27b373425985410bfd44ee2188a14a2731e4c64151378862284289ac20313dd44ce009816294c328544ec8a03073610ac53051318122314a897d10510022ed4656512da25a1e343c38a4ca25b293c3c98a54a25344a4413856ea2570bbc17482cca253114c32d8016a24f27ec1c989e6a21344245ca50fd837643f2499c7f706720cdc49951078fea1a7c88351258cae4484566882ca2471e9439551218cae16ea879c32b21e5447e0db8d4ca23b20f46ff511b93fe1cdc50051198fee34ec1978088a1ef006c28a90f6a22f0cb41978932a22b282451a800313c54446517911114692ea64f68ba913d5444e3c186daa2232b94516510f831e06441b250db8766436a886cba911e5442e0db81b301120cd4063510991c2315c00f4b2d965a43fe50a89ef1c122702596d0ff13622cb44ef50ff87f243fa883c0c70111298650a8a0314a229844ec51059646283287cc54121f140ee17b903aa1f3373487c84b2a20719e436d8c54a2030ccc19a808ca1ff200460089c0a1fb02440d98c530c0943ee1be87f6a1f3006c87bc60521eb061c0d9816287bf0f7c3fb50f39e720d92878c04315f943be01f85bc9a3b347400950ed85ee359c7dd50dd956a43742ff4c4d865e3132828ca1720a2297a4d4c9a91429387e70f89f0a1d714d424184b0a1d3283c3c68a12935326a44ec505194b2297482889f0a1cf0ca45fe838691fb28d46f78a1690e721cc47e50e594221cdc50950e394b21cdc52e4c278632309a0a0c13906f20502870c1fb142d437e049845aa1bb314c241808ca1b70ca41b14fa59f4a27a286cca05072627c286bca570f26294286aca0d21a71bbc50950d187720d82867c013003d43361cc89f6a16302f485850cb9a5a1ffa864ca1513de35a66b489d8a18f01c40398424a18b10244f350c38baa270a85ecd2d217a2922860c29303ed42fe2298455002942f652b873514b542ee52590b98dde297285bc2f705de1caa85ac5c9146942ce22c8457002942c60c1816296c30c645b050af8db607bc3fb50ad945e1a0c51650ab8c3a28aa854c81f214f29143c98a4298ab315452286831485429634d87f6a1470d7c1b283b901e9428634a8f9ca13f296c84ec6ef1491426e4f686ef13cd426627390978a7612c284ac6071645424e59188d6a12324e474288e89f570cac395875b1a1a3ce47d5508f836e06c41f7443f85e6118a21ec43d087e29ea846c68f0b8216fc845c5690e35070e0e18671034a049a48dc01512351dc620f8770994b0cac65245e78bce314c3015015a02a0d92844c62d1bfe203c3af8b1d030a0634843c5e70c06314c2d950858fee0cb41978042a1071fd41b150818d1e1b4283fc68f041a2b5a83ec5db1e9541ee2ed907301de16bc2a08cb71c3241e610a8366916716ec2df84d3021a3532225c8b3089541de08485c2a0eb1a3c3694d7b828a35ea6cbc3ad1b2d41ce07784d8a0e3132c36c504b8cc2412a837ca8315e2198432f8d4ca0db1b6c80e8afca0d720dc745504b8cbe01927c8c60d175939e634780869c930cd4199806a9ac706d419883ef1a1e0af414e49079cf2198432f89071052209468d8ab70fea020a68dc6610cbe346c1238d630fea0ccc82786da9ac7091c1c5904b0b7225d268dc3350026091c5db49079cf2197c3308907022a0cd400984571fbd241e73c865f0cc2241c4178e4908a2115c7c890611f7a346c041868f1ad22382483ce790cbe19843e087ab1056358c55b8d1b120e007a73cd06d20d620b43d58e78a0db00645ef906d08ae1164815506d97be0cd441a86cf176d41ae83588352032331482785c2a0d7115c22c88271a3640ac7f5808d0d3241641c086da9cf32d2c41890611ada10a4228845708b23e447de8d1b0026236c73c801ea0d30ccc044506787de0bb41c54c258f6630927d3c5d91f4d41960e68409150e3112831c23b0715) (ReplayFast.packedGroup 6 0x4c261cc89fea1bf024486f530788ae20d2982c0910036143c0b18604a60707fc30082c72603061403a4e459c9e2f147de4e299c52391297fc1131a994bf62158f1e9eab0c645e283f324e607e41e682fb1ea94bee10a918ca5f30fcc4f652f78ad6159c246808ca5eb024404787c2a5e71c6c2e14b6b81822dac30285370c014bc641f88309f9715ac7e552ef9b6a27a2976c2171bc145f68a7917d01154bae48e8993148e283473289fa827f06b40db813e9bcb1ff440083f91bc94ba63e18834a5cf307c50952e588aa485c04452e38eda1de40ac922a9e171a4478552e1945a46c493041818352060489952df8c3a28b28fdd17723f54b7629b8604a3f728248fd8b3913ed4b6e3d2875725a94b6630085b3036642c296ac691216e1cac05286bea46b144c96a9235151d25562898954a5af20dc3d2882ca5ab343478552d3802a005c47052d18b6625841b1820f1fcd474620491d0a59f46ec52b52cd845a0daa603d133002e301a965d20d0a314b2622b882e8403080443052c7a25e466485591bb0e7a307a962c047060d4b0e2298d4901154b069608600a57f004c00b92bea58342c42d94d6b8d3a14546b5521d80de487295fd093125d48a69148a24a57b195c41652bb9292273295cc643256f312447452b5821200fa959c3f110022e520b7c0cf02dd4ac63f88c5e95572aac40952af98f228ba956c5c913694aae2ea89aca553058404652a78bbe16aa952c83d10254a8e3c691939906464a950c3f319014a7e5488816a53b0e8c4f4529b8b0e13ba4aac95506e54a662ea89c0a52f0a640fb52958c421ff292fd25f14914a4e34f81f6a22f296c8d78a1499af335c88b529193622c8c4e0528f8c5a39ca946c0b101b54a2e2c680d8a513177c7a5528781d24a162ec85b097e737445f98842a30b001419281d923094a0e1e9842f02994a0619b83eca4ff0bbc1f4527d85120f9a843c62d17463d9c4078b3f187a0614843527b83f20d3293cc01901e949de4ce892ea4eb308c8ea527387e60e8c23552718c5a16aa7bcc3331ef149be5ba89de86830d042ce5229940e48a4591525b8eba496a936c415042a0cac1af526b811a1462934cdcd0b65499e5249105a1564412932c69f1e16499400a502f803a1a7481752658f52453a909cdc72425498e34e851512a949865918a0ea4bf279c92ed0ab1759496e20a830f05220854166525982be3ae49154d498d3e0cdc6a452178672485a25ec43909790dce7f38372a42b1a7428a9214a4af35e492ac5d512e5494e3ad850d0b0612a43158546a4a3026c04e846ea49f07ec5064e478026391a70bce19102d189e3138e16a49b17244c5524b9e720cac1f483e702b23d92924c0f90245491e325864d14f62a847c1c623081a20027b2c29100e93d8e2068f6510013a8e5568372983b10e440f4be386023072208c4111d45244e3108f628aaf0aec7c144bd9eb6244a23fc55708fe12f2141c2830e2d2b3e5da8be3159d411e82389b50bae2862922ca070b9a2822809d013218e46324d5c3ad075e26aa88eca0f0f2628427cfcf9f163a108488e4f9fa23a38643188f9ea487490c10d8aad03fd490e163875f0d22084c70c850d053549066418a08a47f320c4ef523d8c4e189442e4a718bbe29c291dc107007d48e68968c82a46f03ac1b35235830e1812239d22b1fce11ca90ec0f1243948ce1ff831907992aee55d8348a46307ec4ef522f904220747eb878d239148b6896881ea4573f9c3005229a44e2892912c45508a2114c0099224a44f187450c50f19a9a43c2912c42908a61154912520fa41e2a32912cf1f012e391c7d18e4ea447113c2268014a443057c00a499d8672267290fcf8104362ab290ecfe70b65481e1958161240e2ad290dd1730b61486630085ff02b2142403a4be38c0e2f8a90bc161156a3ae41f486051fce064429b8640989f16cc62785aa89831304046521589861232902c94d240a0872799c3311e653b1e3d48ec69e233c4410e5213896e170a784c0171a9a3c22785c5131e1538162078e04a4230cac00c8161156a03a4903862b043643ca905cbdf2415483e287808ca41b143c00b4e0d80e638328f7c5c923dd48269048a34a417480c2e152099e1a27c2903c6050a6e3ce4475cb3507da0bbc14e48e794a227645018fa313dd109e163842691b723ac49b88e71f46236a902c2c707d5480e3498695007d48065d689f0a3ff005c0af8604a3fb10c4703517b80a645ea8fdc9cd045227da8fccbad13d5479e879832b0576479a755ceab142929e63d28a78a3d347a477350ef808643ba8fbc3f9142d47d65da89eaa3e731244e051f18c3a27da8f7c5d1143147b62158a0ca003205c2519000a3d727ac5178e8f137947a640e88210f2647228f3cf3907cd47964108ee717da3f5a8f1cb7b13f529ae1cc8a6aa3c3157c2b687e69dcf2dec4ff4d6b9ad63b9c8b7801699bb0cdc66e51c1866e47028efc23505f147764e9879313a9476e21b89fea3b3057c1f751d78836205a8eac3390fed474e021803f0b85474652289eb13aa27fc10188fea1830cdc34d90c1048600528e7ca4b239b1b844ed5135a26a27621fec3fd10d9472e40f8fd79fae28028e4c43713f9471e50f8bd113e947168d98a30a38707344dd51c185320fba854c9fb086e42a28dfc4af21e546f63218c78a377)) (q (ReplayFast.packedGroup 6 0x5026047808906724de2a03cb9b002912e62a084b8a80b10dc50154038ad215b43685379a6f20fbaa00c2eb05ce1b4a8ecd1d914614ffe21b843b128e02029fec2910eba1caa623c161188e2ad29fdcd230c0134860388d20a7f3159c2b18c0ca5bb0a341f64c47a5ba311a9fbd3e300d22b3436953f585ee1f129f9c78713014fc60e981bc8083010402186d6a7df17fc300815f27c6121c0214a81899e2a029f6c017002a474a9f5c6990d36474a9f4c093012248342ff53e793ce0c5c4fd50418dae1b4417a87c492cb41044b24fc1898a3f028ecc787145d090e369824303da47647f550dd956a17fc86e8043007a328c27853e593ea1bc44fd53e38dae2bbc36853e18ace158c36853df8da615ac36b53dd8c02056458e86b9102e12ac80153db8c0a05841f083130fed4f662b390a10c0a058418992f6a64b4c9450f53d78ac613b29e3ce5d278e118a9eac2bf13394f4e93f899d066e022a9e8c6930d2a022a189c6930d2a0232128c31304a208346738ceb04f14f3e21b8d58a79b0b0c1f653cb86220ae416183e6a7930b2411053c785d21fa29e2cab505260a2490c808aa7871a4414887610e5d4f069de86b90a7201d236ec9bb137e1b744dc53bf9d8611b29dec6bd05921ae29ddc0f506c947060488ab908aa470497a532196e23b141f08b208f0301c4037878095474c84516499b924a258c4cd8aa2a77324744ad899315450e461c88c34a76f0c3411d8276a5c34b8452853b58fea0e2a93fd27f07d940561f89014a7671fac3f082eb06214ec63198b3ea75f1cf44f553ad822e3532967c8010ffe4b3c39e90aa9b1f0cdc6c7539381aa04a274ec5bb0b7e4e4c2638e9ca75716ec2df84b727214ea63bc86b8a74f2eb44ee53a589ea13cc29d8586a74710dc1b653a195f2278a9a8d351149e274c37d8a1ea73f0a741f54e9d8146172e3028e9d0c010e862e583a0993b07c41c543958662113464e438f871e0e544e2539da67e27b29cdc633155a2e5c58e82170d814e664ee9055135d4e5e3198aad163a4e5610b86baa72716ec2df84872723028c302538f8b7612dc2ff4b8d821e2e327abc80b200614347ab538d807e01041c3538b894a1ae29c4c1590c814e1e1918848a70b07344e15383a586005485f91c0a7031dac665477d80e201bc3be537f8d220cac1099296a6fb01bc10d8ad8a43f0cac79c8f3b06c2086c07580749e3f1a443af921f0d752a6603280171a9a3c7c7998a98a6f710146af53799d720a729bbc43305fe11ba98fc65d1bff115441846c79bfe4c7c801454d8a9a1b1a0e4c1c90ce1308e6118e66a5cb11548e052c3a5860ce40b08de6a383057c8e0808f0cba4b9428a91fea5871ef414b92c30d3a145439853378cb63b1428987bb151a1814706933707c61cb29bac821103a10a43c18d48a6e710dc1c78178a6e305bc1a2536d84323cdc9b6536f955a18029b6c27904ea0b9c12849018d2224029b5c1cd039603629a1c7f3177a4d0a9b4c7e90a7f14fc3f153678026005c9b348ef8026005c00a88eea6cf005449c42b7871e23fc1a381fd056d45a63488757216d44a600d801d06750e7e42e886110862244067834706960e7c103406781ae019a42fc79b10bd100e2008402a20f143c8945089809a45a27fac0191fe9346e22b8d1a9ac706ec6b1507b8d3a441a6b0c3b920f521be2c4886e976f0cd45db4857a1123582177c7b5257a1a5c0168b4b105a198404182ef0e6242dc29c80691f6a1b6a1d0c3a110ad2c162ac8b04a0cb0e8483251e590324792894c45522513c6604e8f18a53700f494d4ff59fea05a2475c32b11d5346e3e08d1aa15f1a6c8574d63811e358a80bc32b202d2ade32f8ab69d6f0cac75b52358cb648d28f3c07323cd179e2d485e6a0ff007483f4fc1803a3f027e4c6571f9136461238d90a5871ef496151518632454287bd0f71829303634d8c0c9fbb15147ee4d4f8d2a353a6fec2471bf9352e34f8d4aa3fb0f0c8fe53198d2a4c627d9c0931f6525f6347897c9f630cac7d84d8189063602031c2cb00c54d9604d809d08e138463af8e10a6c707143384f0b8eae3c2a9b0c0ad0509395e4f08e5713654d26348875f0d724d2435d535f87e623fa9aec6910ebe490c35d535b98aa1fca404c8091a2638629acc2c326af1fac2b08584a6ab22140a653538b7e1a443ab87f70d76030c0f490eea6a34d4437686e513ad4d4651186e713954d3e10c918c9e6f084c79b534d8a821ae291cd23914a54d2e16087eaa69343ac8b7d16f014a1cba9a3d0df10694d160f486ba81eb02f40c180f4a6870c543f88ac106c14d062a2853d0fd54cfe4f3873513d530a6614933d80364c5430240038006297299dc2f304a14ce652d878d14bd4cde2a28780a66b1a5469c5333811202340458c06a537010c046929aa2db45b452550cf802a433a4c2c32d13094cc68b98960a65f1264513532d85820b0c1b252d380264b4a995c1e500814ca62df85bb096e3f1a993cfa513e14c965108793144d4c8e8538a4aa64328bc3c98a349adf0c7c6b7531d905a4c74418531f8ee618c4407531d9f962f627e3c5ff1f8e181298dcc1522ca18020b7c0d702dd4c663ba82110d7d4c5e10d86be9d1f28244ef8e8f13614c562b38518a6272c9c40b53118432436a987c62d25814c365ec8830a61728c44f68e8f137d) (q (ReplayFast.packedGroup 6 0x325c3dd8ebd106243dc0db8f0e9d7b090c8928183192e1eec8bf4c97a38203cca264133949e283c64b89fc81e7090c32b81830c5a18042ff90f90a1a054c98d815d00ea2a4434f881723fe0fc416182c71b9a1fdc6f885b30b560c540f78a6501e604cc73b82731d7947060c1865706e64704892824323ae1eec972917f9a9a005c8bf51d78306195c1b98c2b238318b43b391d6a24b195c0c192c30f7a023c95e883f21f318b49878c15227a12bc9818e10959b3734259872d0a762b327c3d1890dd21bac348875716f2272a70ad0f90e592b3617287e491b30ed41c246538dc6153e3748a228307090c32b86530306153c31688d9261a3e1a46cc83f2639194e2a7832b0fee060c3158f390c5a3f9c32b8243159a2f648e08f5120e64eac2d290f306c208541df454f830618b47f382a10c0e195c12188190bc6385499485c50bb646b449689a3144a27bc50a89c107e60c641d181cd18920d1c06886771bd6153c2bb88d90ca538560c1862d0c563f9c303865704862b348928e1523834b8c850927123a61a4c25393bca24b060c121862d1f0f29443748a2497b311447c34acd907e30ac8e0883108a22f6456691250ace170c2ed9390a61b18ac7f3862f0c0e44bc400937d04361a5434983f125b731349994c118ae23042938c161188e4cf4302855b0fca0ae4161899c976b29345da8a429f0f0da41988b671d721ecc3d8815f1531385640087fd175a4ebc86241838cae090c2ff8601096e060c7c3938f0b86176c06081b11a9a028c70a920f16ce4b046c68dcca4b327a46138a0ea46b50cc4f751ff8d2a084435d51898dbe1ba450e4d5b802a356a7c3c1830486195c2ff84b70c024e3c2e185db018206c46a680a3241e48342b3910118562d9c5628dcd261d255637189549def2c7403a8817058e1aea0c1c2430cae17fc25b860103061ecc9c785c30bb6335422b80a28307024c32b8243030620fc986882c8307024c32b85ff18a6023c3008ef724e24b040c180bd08a64f147a28f869c3b0cdc00a8293217e0f9a68ac3b91fb1325e49089971cca29424aac6f7143d11ce70e88128487195c1218ce108e643dc64b8d1512aa4b6c2d193529a2b090c64b8697246a195c670847321ee1ed489e8d150c5e3f9c3158d0d0b0a1cac87cc2b90fc932266448a149a2b4b646704c978486195c4b2d44912ab338434b8a8f0c0206cc9fb44738f6a1a5c32b941112aa2ae47f542438cae090c34784730f5633545bf941f27ed11ce121868f0cae11cc4b28c971fce18b4a2293bd1f8e168c2df4c978d1e1fdc2ff860122ae50fc06292c1209e34524b2c68f0fee195c850833923a6129c7ee447384864af4a17944719aa1a3c3fb86570bfe1804a1e81b3018a50b47f542438cae090c3d5941f0cae11cc12187ab19aa259487c862b1fce181c8438f2f1fd601a42c28c9708ae0ba434c93eb0fca172c05e82c9059613646269181286d3cbe32b809309a650745ef93f8992f3354034862f0cae1b6c26891890b95259612184730f56335432b85ff1b9a4b62239c2430f56195ca08925915723fac26985c30b76176c64b80a3023248ac00c93d48487195c12189650f7e1f04239862f0c56301c8ff8f2ea63f05742e551ff836606dc99e85cb161600748274f2f88e618b4583447392ca090c32b85ff0c0237349608f2f03624fac58585bf09a2010c2ed931500e61fdc196847292cb090c32b941f12ca503c89e930f1855259632b941f1fd650ec316943c8487195ca0891ff285e1efc62393eb048618b498f87bf15022b544b242438c024fbc0af8242a85f195ca088ab918563fac316942ea89b20fc95e544b8f7e30aaa24c7b5105a511e316883ea88b1a3c9f08c530d721df49e054438dee2872a0fc091283d510634c869b011150fe00e81e9262a14e435f543d8bfe024c0478c53258150ee3e08c2aa873296c52b8981149150de89790c9a1922922843c837210d50d64fa8959139550ce6138a14a3eb03a4a1151d1a18a47448fa51359002280c52489ef226a23fa540c6991502005a98fc83f263d50c619b806aa3ff504489e8dcd281e47faa17c5ff156a50b28e8cbb523a14f5604681610c0a156c2b186d904920c3c3f282cb27a9503e34c940ea4b350441b48b6708a20cc43df925915313f7634790a10d724ef43fb8fdd24320ce4020542da7c21a6c9074acf98561efc6238783282220fc98f8243002e4b4c5ca8acf11e550ae2c287e4a8531bcc37a89caa84f08f483a4d5b972a393c2048d5aa74b311ca13849f007a010c9d254278b5618ac94d8587098a13b26e3cfc70a32172c0388dc6a84b08f436c5423865643cc20a82bb07d950860e689b8a83f20d40d985cb0c0a121c698541d8f7e4d1a9fcce53241a4fe493552a9839a26c232dc65b0f76144c4aa86050d3a4aa2a0dc013002e00f20c5c1cf0312062a9a2c6911f6d4bf697e8fbc86771a440a9815d0ec24d1419d54198036007419d8d369707437c22d80691705505e07185b0991338244f7482b88b620ac0d986050b96006c00e848b19112d2632d8b489e431ee479054158a2a394aa09c7b90e614fee5098b3914014e7e30285ff030e4c1232ec15f08aa19740479379065618049fd8e0d273d090e34d8337002a42fc3e08242a823114c7d7540f8f7e133c368540d955a348aa05c46326f1) (ReplayFast.packedGroup 6 0x39443608b511fce18ac15d8217058e08443fa869317b249c41f3842911b534ce32b80a121fe34cc7f3913d97b23a72699c0f30142195c5b585d91a6543fe32b80f30142177c89e90ff02be1154898860510623cc43ea84eca27b311c0b090f90c0943fe32b80a101e62dac84390fea263115441a50ff9f4e005c6ad4d338bfe180455a815f241a43e400a85190086506c2c18d32a1f316049eb4b6b8142195c0798093011e1ecc2cb862f21f24c1c87f801b16d6172c858910997ba3a7607985d91d392f760e785df17b943fe87c85970c5618bc04780930cae394c28c848b278203cc05087b30b2e023c32b90f91ca618bc0b18f31260e181c84394371d4e046457e4ea78bbe3a9a87cc0a10cae1ecc2298834a1eb013413950ef809a50da86ec21b0d81417e3d586d88483115c120833307153f8609d8dcf009a0eea614d12f085243fa5eed089077604ea54ac6f513ad1f363e6812b97ba26c2050c0f3025612b432b80a114c525960648a9481432594050412b81e604ac9438c289fbb018c7f04c298256195c05080f30bb2485469d90ee8257195c62e8c2901e604ac7d385d925fe16fa627c65b25ca004a567c5df282d04ae0798acf0cae317461480a10c5a18ac07985df189e3eb42c3812a9f5b02442898e52989f0284079865b27064b948bf4c29814218b43de8c2a959f176482f463d877a09c2095c0f30bbe16c427b812b0b7d0dce22b9062814303cc31e84ad0cae02841b98a6301e612b42548acf189e30ac19491570fee17fc3178c28989f03cc25684a9159e50ec24f8c4f0c5e3eb4a0e8c529f5b18147d6815d288234e40444fad8c0a50748994c4fa2c243f422d4acf8bce18b430085ff226243e231ec3730142195c6278acf0c7930a6615943b0f7e1a6436585cb1b8e0e2c0d99132959f03cc567921d266a30a47f3862b04364ef4360869300c64b6a614c60109824b02567d4450d1e4cd46268c8d008118f631e8c5d0c56181c62780a10cae30ac3c192f518522b3c729463d989e02841b9921d01e6195ca1d863d0c0e18ac61587830f7e301c7d68acf89f22b3a7d6c60502ba510462687f7065a4cca31ecc4f0142195c96c92f086e718f40798fad095a02841b94fad81e618f405085e70bb239a231ec65701e618f4136862b1fce02849de86950c5e1a4c9998fad1f4e172a7d6c0bd25093e7634793bc9e63158c24385ca8c7b298c32b863d0c0a13e42cb862d0c0e30ac3c18acfa17a1ff4a1c463d8b2e18b432b943b0c7a0574a2580128c7b165c32b80a10c5a43d4978459781e6195c13644c1a5ea06cc41a426da54e165a050c657159e0284908826d01e612b41958fe70c56086c20a8eb9194613048798e1d002e169494d426d8cae028456780f3095a484419585ff0c0216cc0af826d00e6105465184c1259509b631e853904da0a361098f3084db486486e40a18cae0284136828d0b4644f4531428d81e612a424f85ff0a32159c615426d81e60284254849f0cae18b42ff8fa70a310286567832b01e629c4627877718ba3f9c3158eb901423e740b091f481430cac20a8ca3051a083c00a82cd1e7643cc13685a501413e76567832b18ba3f9c20a8ca31d72181c627865701e63e9c00b91089947114c93e4c5d9ce603ca627d28f01e52b3e32b80f3159e12b4627862d18ba3f7407984ad18560cc422887f727b21f0c90b93d098bb195c56780f3095a3e7462e84c102c2181465193d698bb03cc56784ad1f3a16c40648657189e45543158c4718ba1ccc88d8fad07260c5c55d86950d264a6a8ebc1f9069145fe00b929a9f3b176407944c181e612b41898f9d098131760798657159e12b46278c5d22ab3f743168fe701e612b452891550dd627628aac217277a1b0434a869300c60afc93b4fdd81e612b47ee4c4f8c022ad40ac8c4e9d7311540af8eb8a27b03cca088c2b22ae1efc302922127492b3e5318657227a18b4567513d8cae17fc0798ab50c02056462791259f4e314a3c2c68f0fed1c5e3c28716a1f3385c661877b1942378670b8e191fc114ae29585250cdd351e52b867d14913136262848c86e742f484f909b0fae4352121ccb3102d060e9fe837281e7195c0c180f30f4a37841218c4d1a8e1a443ab8f0b12024df468886bb0e5629e4915917d0149313604891c10c5e3f9c3158d0d1bda16143f282b905860b0454d8c4d0111351e12180f31bc2060c3d28657224a18bc7f38d0d21f237b40498513273e02343968d4701d202948aa50f9a27a03ca121c0f31bc2090c0c187a50cae45fc66a90f723ae135487c81b715f9475e3d28a8f0a2618bc7f38fc91a1a157470a51c1982a17fc300850d02a634348a3517f8d221d5c7858d990d761cac3f280a5061a253289ecde121f3060c32b92d70f4a4494303862f1fce34346f692bf03061e9432b90f91069449660a913d258143e687b82e9227a4b64317862b1a1a50aa787c30f0fc9378612181830cae1e941b9865b16ce01cc3ae93fd0b0a1f943fa82c305820c3c41a8ba724491c8610d8de081e7449407991c10ca6060c32b82431a763c3c87c8721026543e60c18657048634ec7878097107e2fa2787c62d263643e2390c657030630ac1948df11a6e4464044872102ba181275ec6912779196e3dd851315a6196a64bc71b16b21ae2079d1c101e6195c0c18243107e)))) (q (q (ReplayFast.packedGroup 6 0x28cc5048a2f13ee0fe418f83991ec61ffc3a18745079e38a41b64c4f8142195c419845f1b521ecc66a82f30126023c6278dc715fa132c83a92c724521bcc5244bf1942a28445f88a0c88bf20cc32b845f1b523d6464e8a629fcf08541b24fbd811e50540454f598cae117c1368da88de3278437889e69d3b28343788a069b5320cc04780930cae3a747ac930708ae2bbc5db8e5309f2314c6d48a55149e1a0c22b8093011e4c1c5778bb70f061c3c3998fbd14c536a674e8da91fc31b8c5264da98126023c32b88331eb2115c9838aef176e394c62984f90f063a743718a0f1302290c9e88b110d7a36a44f44fbda7a21ae27acc657012620cc74e82cf011e02847ac8a3112ce24a45278a1314aa28048bc8683063e0e644a287f327f60db411680f91ba22bf42df88a51852172c26a81430bba0f2c4df830704bd3d6641986571d3a298c3718a0f236a023c04989fd063e0e641b680f915fa16fc61485cb09aa050c85885dd24b20f3c4dd908507e236b43fa902106c930a600d8c289d7302842e291ef224216fc2618dc69d3b20cc04780930cae3ebc3e082f3189e371c57e84cb20ea3a0e583830a9c2b1bcc5114b078dde510a419c45310661ecc66a48339066114c58348338cae504422f92c30126311c53193d1106537b655692189b9f130c7e64d5b949e29447ac8a4c96d72dac5284d1d95b2085c03a4bbb950a2eec47f445f8f66117a64ec08f01261ef4348875f1a22459c817917d26dd20ce41986530dc61bac64e89d69067293c37b86f9143e32744e9445f906e20cc17487e32762117a680c1eb044132769cb93dc90671ecc41b883287970fd423582a3079531761fa8aa0989f006c34c86db1853121c7294c159c9e2c047234c07802600548864bdd94062f668f88b2297a70e6459c4bb58c3a46b25b5d1b1176929c68c48a1f10571bcc521465b945e28ac5f78a328b2f1bcc50344e9945e28ac4f18bd31465109e18a8317071627f2185ca230de6291a0c1c6530283287c37b8a4e81e7121425a40a189d23f9c05081410f4a18bc6868ded24c6195c079925303060c2c0449147065e03a406381b710690c2e2cb80f3014205043d284e91fce18bc68684270c0e0c2c8438b9516463ef22cbc18301e602840a087a509d23f9c3178d0d084e37b4931830b0cae494c84392e5189e165ca0d80430b521694279418389d23f9c05081410f4a18bc6868ded24c6181c185865701e6421c0c1865b011220d421481ad08b23a0c59685df01c63f8232dc14101e6028432b830b09d2060c84387a51fce18bc68684271bda181c95f44278b02144c70a41839fce02843d2862f1a1a37b4843865b03064b941488feb0fea0194a0d872d106a17f491283ed061e109c13944e98282195c05087a523820c2c5478d1d002a3054878430b8cae03cc05081410f4a023c274862f1fce3434931830b24ca1f942ec85bb0b7e136c90d44e982824b0c04786570c0242c472080f284db023c0498ce10d2e4fda108c7db05ca1caa0e7c12712e505060a0865701e60284108862f1fce18ac13684ad093e16a42cb81cf06522c447ee932d09d21eac8ab87b10d423f1c8598c9c89d302840799307106a1f9487e8581180d073e32b8e9d0cae0504108862f1fce18ac079826d093e16a42cb80a1210e073c3d591570f661ec430281811a024c3453041cf8cae0504108862f1fce18ac079826d093e16a42cb93470cae0504108862f1fce18ac079826d093e16a42cb80a1039e43f441a41cf893e371c2e585a90c563f9c31781cf1942301c6e78fdd061613a43f24597814203cc1958f3917b243cca118eb906c208541078161039e0efc01e803f1b9d09b61088fe70c5e0504050826d0ef24372136c26d01e60504108862b0c5e195c050859710561ecc8aa482b865218ac31780a101e64c1c41a8459180e20ac61180e91fda2b3c1bb92d0905718bc982858114e218ac7f38e5302c64ccc79890f9041e13c42d290db009d165e079814114e220aa136c0f3028229c41088fe70cae44f4050421181e6195c2ff912518b9050607982110952127c25686570142421c2cb85e70282455c3d987b10bfe18147e381810c0e18bc899943721fe43f4999826d105641a411b838a84db01346e741418b2e03cc10884ad0142421c32b826d0c0e050461488348283084413685a30c5e181c2cb85e701e6127c25686570142421c41a90fd039e2dac877814096d7437c6e38bdc8b2f03cc108849f095a195c05090870b2e455c3d987b10c0a311c0af8d5a8b2f03cc108865716ce09b431785a9226244240798cd508a63e9c6a6426d8cae03cc10891250bfd08461088b6b0cae03cc05085970c5e3f9c315826d0ef247fc9de86c10d260b0499990ff0f6216043f250ffa63e301a136c26d0b2e18ac317821116d6195c05080f3105643fc41a91558f62301c56fc5d915bd43fe10885970c0e09b40509087185134ce948912f19112b3e11f8fec9057195c74e426d8b2e18ac7f3862f0422195c07980a104da1de48ff93bd159e1a4c999426d8cae36f407985df0b2e181c1088b6b0cae0284843826d0f6250dc02684f70faa20ac418426d81e6165c315862f0c0e08445b586570142421c13694371d4e33540d988db9e621812136c0f30bbe028460390f9159e394a108c6571a66028407992e304da) (q (ReplayFast.packedGroup 6 0x23428793db04a24d42378c56b0ac64f6c66a445f89a61efc840411381ee195c56181130a262a347e484d314c50ef66118e52869f02842f093aa8227195c07b8ac314c603dc0608ead09a61efc57e8113209a0e0483641138cae03dc26985bb0b8a2bf407c8b491d5a10a40508ac301220304a0e81130232028c5d08fc5156a18145568631101613e4a1183ed069e47ac13d815d27322be49ce871482bb4e844fb411389a616ec57e8091021217741de845e81ef030432b8ad501ee044c0ae8459023d057607b86f10d22057432b80c115aa044c972811f085243dc0db81b315fa180426a90850c0e1b2459647d98baa4ab23eac0a10bc24ca2378c15d01ee1bc43d28a628de30284089865701822b5407b92e502ba4b8432e865701822b5407b8113023e06dc2df92e521ee057457e84d50d92404405081b30c02181c94886050a1a19040c7842909ca38343788b2314c21f541058c888fab2f4c0e6873584461f6423746f1836606dc83d90f708523ee439591190e66307c644465d8dbe28320aec0f70cae030456a811325ca33843da8697010610a487b8c2b1852446487c82231ee1044e07b865701822b5439a815d022643dc0db8f9b15fa16fc55684d509ba3af4378433b839a0bec23741138cae030407b873515aa028466a88310cba1bc43488e1126ba4d2435c87f70d92128425581e920d24c0c8e9833b0c66044c9f846f18cae03dc0ae92d714c51b260868ec88cbb1c647154181877209c20aec657018203dc39a92d715aa028467087b50d2e0bbc21490f7036e3e6c57e8aad0c62202c40384cb0962446496a8bdd02ba3d544f6415d9eaa1bc207bc65701822b540c08cd510621b243e187d30faa045c57e85bf01ee325c26184dd0b9641a4360815d26560e2a07bc65701822b543ea811715fa16fc0c086c9014203dc32e89810986172c0ae804320b63fca4c0d02f17e21784085918925de29423eac65701822b540c08cd510621b243e187d50cba03dc0508eb913023f2458585bb22ae03e408681b10bc2404430084f10c0e01145e392909303178c050865701822b540c080f71062335436487c30cba32743e9898117ce130c6e385cb0b7e057426e80430d824cd41068bb514c12f9e64b8981a5c21b7c93346c98cae030456a818101ee4252121ca13141a28548cc8c56830306dc0d988db15f903de32b80c115aa335476587c301ee40648198afd198a2edc82740f78182335432b8ecb0f86197456a80a11302371c2e58afd0b7e050c0c0815d02a6132c364904f0bc234e407b917b04862f7484d8c2708564f948bc4bdd9d3a284a4c0c0c119aa195c76587c30f06197456a84d10d323f2458584f922ae03e408681b10c0240445568f9d0fee0c5486a8be713fe27ec4c08a0095ab004c9f647359d461d9c148841b133a2a6c56a8cdd23a5197606086570142311c56a873527da057c32e801d0b952b5622a90bf002e474a39ac0c10cae335476587c315aa057c3028f311616045c32b80c119aa3b2c3e18ad502be20c43008807188e4fac30291570b9637b440583eb05761afc13d8f310b761714585810d01f213e40508b290f062f748f5930b0e261cd499f905513712b566a68ad515f92f7632b8c470182335476587c327d602844fb93670732057c3028f310fee2c2c2dd831501f204341b785e104462ba2547d3710b31100e28987bb01423eb454786051c1a055c6868fba8803100491e8402823f20d408f883097a72f4c5ee50f998d22994653836b0c3a3fb2878c1ed049143be4f18e09136943760fc935e810733843da869708b2020a546c7bb105a144c5468ea3100e0a443964c07802e301a852c14d07a5425641a88310f5620fa843c0e12621418622c906100264e32829c69b12c140be9638a32a04308643604fed964627ca64eca0922ee32727dec0ff06e13d662b887e49cab1fdc72a86049d230aec14e4e5582c20c4a714c21907720d7a6fdc3b926d9042e194810a9b9f29d411f88d920a62b5246cc23f20e9042e08588d884871a3c9cb860102a62c741218ef69b530a941e64c4f863e35f25ecca11085627fa54ad1ed13f50ef619b83bd011920ce0648ca488bf0ef4852808c877b02849f484b915010a0e1418a95148d0a0e37c8e9084db006c6e740c1814220cc0608baf05060ef43de845f0cae4c1c66a916904da10a49708e290b9202845ec4baf8b922822060c283077a1ef466a91690cae20cc22f80a105061ef498383bd19aa10a4614826d25c20ba40478093175e38a454e873324ca43b43f28fbd1caa138406090950c012ebe32b87bd19aa028450a9199175e0ba4047809324ca43b43f28fbd1caa15c4270867702124aa2614c0a1146628245eccc2913ed0ef632b82830f7a117c61542839066117c05086571b521ecc9838cd50852313c7ac85e301263ae464e92e105d20bcc1678283077a2f646d488330cae313c3d980a108be335417485e301263ae49838429193a0b3c970828305e63d641de8c29863e0fe46fd43bd811e024c5018a61063e0e641b680f915fa16fc61484d509ca177413b827304320ef2141c90d1296260c50a9199142227cc7ad87fd0d060e6476787330e861d143f2885110ca21742b88883114619dc33781c5039a21a407f87950aa60a0c1b84f5981424b849638e298dbe292264ec9151316) (ReplayFast.packedGroup 6 0x5400988b5115600cc214806b172a0e2449c85890c2623c47ad8bad21261ff42cc83f10816393c54c852d166a21742198435028621a474c855310dd0e260358b951c0e246c0508015002e004c0218d4d15e625c495c8ad480d7381c48d8d4f002a005c00980431a9a01ac1c4893915e62b8456a88e911de190c0e68c4916be181c201cf2508050e26703891b00d62a641cc84291a9e02844028017002a004c0088991115600cc62f86090712119c23286710cee190c5e78ecb08050e26703891b014226442c4806b15320e642148d4f100a18242cc848f0b36005c00a8013002222d40198345151e07e4969838919c63bac35f4ce3963a1dd43af841d19c50e263fa86bc80d710a4703891b04a6353400b801500ca004c46b92fd07120f8c1c583b700220fcc03548059c9e005c00a80131c562ca44028165030e3e02716c0971bda1fca035c06b212138ae00b80150026393c7d8937902ca01bc20b8ce29c1b0ae41394e079c0e206400b801500263534032914d16f620847998be1126d381e3218ad49bdb19e400a80170026010c03286d69b8f005400b80130086019437786e325a6025c6acc68f0dad353e6a785d111dd353e00a80170026010c6a685c915c224e26a1c76917fd008600b801500261bbc01084029a7301bc1488fce979f2f3c9bb937b08e134ce51a861d14bd33561948fd8994f329c50a831f140532269b48c89206d332e0868109280e00fa5c3c6d120ee4faa29fcb8728021ebc29f4c9d8b7206e49f14c59a8064f8c0dc85c086ef0fc447843759f7e1b5a0fbc37706ea10a45e283f3063207e41e6834704f60324885869b03ed2ede53a84d1047e1a3c9ef88d9176e01041998cc51a9e4eb2546c54106ca443c2d4863a9503129c2d980630d7d22ee4c780a1134d001e2c488f10ffa166415a817b0a5a2174428806110f622ec46f8c9d000e036419f8a81151a1fca003c007015e316264ec5890b3214b424c84910ea62a0406c80af015a1fcc382886e950316642968aaf1502210a64bc007015a21bc74c85530a0532262c28073062131765e980a11749311e13f83cc98570fdc62e4c299fde3532611d1f11405306634c84811db130567a38a0297e30fb41f381b31cb92f9e70391fd22a52f766ac8a0297a7350c52f4ba5946e28fc39e8a3a972710dc4fc4b8fa3fa2ce25c3d401171d2dae049831096933fb45014b2d9e7212a48394afd8b8216ec0dc8afc9537400c54d83e896430cdc96e4b15a2be01d257ecfc5023216bc00d8ad38c6a12ca55ac21b00e92ab63b48b5095370ce4a1841c98c1e072254bccf3147e18245194a8d9daa1a243a94a819d5e0c6c63f8752933b018c8064981a7c21462479c075163a332a3f5c7f509191f5640885450c751db632f85ba89e7130c27947178d1e1ae2378c0af02f62a5a273c6570d72024c17584e70fc1195e35c85610fd6139e2738d988b971624520450f82124122164c32b06c23cec07882c900e9141641288270379066e3168647141506660cd819906d913c651a932f149513a63ae8b930fc5117e10d86ba8807005c86743e39a9a019460a408399c2115c04143e18e861d1443043bd88a220c21a7c0170026005447942518e963be20b1c7f3170e0daa098c68f210904be14083cc825b1ecc9644113a0662fda07bc15f0b95028632b80f7022604b47e58cd5025e30ac09880a115fa482c87d40c18eda1f92050c6571f96024406080a1098e158c266855d1ca617fc3028fc7220238345cb81570ef21f94360831104d209841c34131825a195c07b8fcb19aa04bc0898c2b080604c421480a1012203045d2825115fa3f24826810f06f214142ad87d509e2013c0b186010c0e38347e986410efe063c3f2826b06ce34ca0b1c04f028642c460c81631d821f941358367258e48d2128cfcb19aa30ac20181310122158c1de41318122134c79785051f9104be32b80f7069e04b608980f70cae04b4228813116cd04b608980f70cae04b409787bb1e1630aa097c657025a044c07b812f19aa04c641887b1107d04be32b93db2142143c128412d822603dc050812d0f76144c5908ec5266e2b4c0ac816107c602346868a9a825b117c07b812d0f62298a096c65707c216ec57e80f70122117c93a8119025a04c4097811301423354615882d08521bc419b87f703d607c413a836309d2239c30e91d122691bc6050808d241e143c88386050afe4e221f0c45f0142044c07b80c10cae131c2b58563099a157466a8c2b0bfe1814706815902c20f841ec82510c8215143f283110fee07ac85184e923122daa22fc0a10226195c5d280f70122030426987bf150242bc128c0c10cae02840468ab51c1a0a74903940d1339044e07b86570226094422f8fcb105a1bc428986911c591bc632b80f70226094422f8d8d012203043788b15209a1414287926a8de3195c07b811304a2117c3788ac30142131c2b184cd0bfe4e6c9a846f18122134c79785051629117e5b383310ace3952128c11301ee195c1a7932104a10d3e7e590df19a9094608980f70cae2b0c04880c101421b1c850845f0de22bf42dd80f90b8a094413685dd1f9a45cc0518ba1156a18143fb9379155a18c440584f90cf210a4a11899d04f605748f5939915f21c5a128c65701ee044c37885bb15fa0304850845f15860d3c09781310212))) (q (ReplayFast.packedGroup 6 0x86c257807492731a3c29cd40327c50b7634b85391f6a0b72497c7b70f72004a3e2c6d327be1f12423c5c30b7e132c2f047dd83763192272c68f1fb1023651b86ef1479022e27286d881130224046808b00250b7638c86d0808724bc399875914be010c60f8a1682db1ff452f4043925e1d6452f8d0d0eb61ccc4748a050f461a5c1298ccf14820564021816d0e620a5c3ff840913e2492c4cc846282db1d6452f87330eae1a5c3d18a4b0732333c5208d0d02da1f2c4d389310e3e3eac4f8831705ba3ac46778621108d010e4978d0d0eb2297c39986970f4623a45028399199e29040ac875b00861f743f489390e3e3d0c4b885151f5608f49e989f10c7a0fc418b8abe9273297c6678a410e620a5c3ff840913e2492c231893901224da23eec92f1a1a1d6452f873311d2333c52081590eb6010c18687dd12e21ffc20489f124964f1c4ccc1bb0c0925c634b87a30eb2297c68687330e3e25c428981591f56004c4f882dd0c0e462a4b8cccf148124e621481b7035a11ac2378409039a27c44e183b901d633a2497c7a300861f8434b8729168e3d0a021c7a30d2e20ec3ac872b0e5222d43688239090e010c497807323aa22f2497c83b0eb21a5c3d1872b0e5222d4368823912f24f84009892f044623a4502839900ea34e449bcca9142d24be243804300e201bc0a78fb5117a18cc7ab86010672343a48dcb7f002523be268848c91d308fc45a48e18f5e1eb400948d78996458c83748b58d2e3a7a455c65f0cc2132ca12801290df28ac402c6ef146118f687a863c8e0b3eec41a4465876a3652201c7ab168d0f8e5868d88873f07941244389876649b465b8f80835f115c22c8acf002501061dc804d0432345479b936d16e60cbc2508040827b01346dd810f185a06bc09e434f821a2bc2008c6610cbe0042170c03700723dd44a34257903a0b84410422b8d221d7c40786b90a822e420edc459002506762a185aa812f024c231406b893226ca032c32b0832401c7a2403386561064408881315da2c743ba8187221e084c4754017839a174c33b4015883e2042009c013002a005c0358032803f004404b80171c0e246c0098015008601ac00f80a100ca23ec4b88c0680d7381c48d8015002e004c0218011012e019482f403d8c4a00863a187fc802300443758e468023005400b80130086019400892d31ab2008401e8d4f002a005c009819d127201ac703891b008635345708f0915e623bc32188e9039a3824624904516be235c3038403125d00f600892d31c9e08640108015002e004c035803d00ca09d413983b905f6097c474402184a6005c00a801307320e8c1f189368023381c48d80a1132200445ca8ccf00222e5439e8021069d004600b801500260044019cdc7003d004600a80170026067449c8e0712361a8c01e8065106e3a2c5d18fe5002232dc16182728023381c48d8017002a004c0ce8939106e3a2c727801107462e8c1f8806b0142264445580331e4a3d9c46b834f0cfa1fcc6dc8347068a0f3c2c88d2503fa361a0cece07123602844c886091c0e246c05089910b1201ac1298d4f002e005400988b5115600cc6a68065033a08ac49b8a9911ae0f8c58083a300220fcc2cd80d70fe62a3c2cc8e45055617bc23d81db0a3e0e7a115c0170026005411588d7063e381c48d80a113220e640ce858900d6353c45a88ab00661fcc2cc92bf0be217bc33c8ded08f62ce427c851f012e078433d86831af64b4c1a782a10ebe0a6a115c399033a381c48d80a1132216241298d4f002e005400988ab00660f0c115801106460c842cd80c90b32095c2f885ef11c205c423b849913322134421888910f621540a580d9009607040cf81268457005c1158fb11c9e0674703891b014226442c48d4f002a004c2cd80c904ae23841c4892f0832434495b43898b121a9212bc0171f62393c10c8ca525660d92115c22b175a2e52115ce07123602844c885891c5a1fe4703891b07860e640ce80a1132216240358d4f002e005400988b5115600cc62f85990fe617bc23d86870cf60aac28f8465073d06962c48ae6833b381c48d80a11322162403582531a9e005c00a8013007a35340ce89371532235c1f183a300220fcc742859b11d203241db8ee9026d067600a80170026381c48d80a1132216240358d4f116a22ac1cc859b0b32067446b8bf9063e2ce40d280ab0fe637b423d80970c8a29fa0cecd4f0732381c48d80a1132216242cd80c9002a005c0098389125e01ac1e1880508da11ac0ba819d0456095c47f8e4f1f621064382422b9c0e246c05089910b12353c2cc839900d6005c00a8013116a22ac019886f04562174430888510d23c146778477133121be703891b014219144c848058786353c1cc8e07123602844c885890b3603244028d4f1c0e246c05089910b120e642cd817b071201ac00b8015002622d4455803308ca1914115480587e201ac00b8405055a393c7d8846f0e0b43440e688e8845716242cc84930a3e17d478280ad03462224443884914f62664115836a88cb166c0bd8599116a22ac01988b110ba00447708aaf0fe6078423d88428713381c48d80a1132216246a78017002a004c45a88ab00660b6c2cc8f5b21262c8c3fe880115320ad4296885d10c222144608f0508ee154c4cc85030e0a1fca035ce07123602844c88d4f002e) (q (ReplayFast.packedGroup 6 0x40347068c0b06d217446d18bd301422e9483b860d0b862f848978331156d41a611f86d89b47302c2e886cf0ff2383480690770b862f843219069197e095c6d18821174a10ec3068551209141de07c810f1b86401a836c2572091416e8228bd297c3091c9da88e28d9f1fe469687ab17a6238408b878320b6322c5d28b0b103e1b3c5f0505b822e03a42688b0b19162e92605d01d1a5a132c605906d022e416a836c4cb1c02401c57885c3205e190c30e8c4889c708fc7f78165199233e40db801311c20ba49db942509c61f92415d189105541a632c8655002515863f185610f914186521873d149941764458f04a0b7238474f8114a0b313442698117280e045263fc32118fd413e1db904e821317042dd810d021214e2665c4d109a6332a827c10f15172a2c826ccf909a203a2824d049148a1d444cd50498e8a1cf49dc5045961e2e92817ca2f0e7a28aa80eca210e7a2872806d1a5075a3832805d3af13cd401e4de873d13713ff62c087e08caf41d432b839e9fa73f4c0d889849fa7466c0d8801a9f9b083c1b24259816209627e5c4d10a8212ca7b5cb7d070519463288f6a9f93190c5414e678d2e399a7e3cd3b01113f160f2821c9f7f33549888f371f731a4c044499d9d9226747914fb7940e1a3c7d8c6f314193eb62ac82d510d13eae6a78364897b3d6c01e885d097a3c1c40f47918f2230727cfc1cd16813e6e32185b9222620727c3c64d1d8619c2003c00705b53d5e1db8f558bba04f2785c89b046538ae4fd8de98dde280267ac6990d3645ca657c76112e1311e2ec8fb687fb1c4c38a878b0f120ff221ec31f10922114436843d188d00fe01f814f829e031a582cde9160930be3fc8f0a98331fe49634acd903248ba378c0250de11ea63d48acc97bf03a48a54b8f86d22e3a5c6c01d183113060da84c096bf353c998490786d2241a175c5d116bd0846175821086670ccc5c64b9d82b650224d2cf870ca5216e1948b9c88cb0cc442d4335865211920b5c7b5185d059682e80e986660592044c0e9011105560aa8088829f053c044415b82b6022208ac1150111037e06f808881c7038c04440e181c202220b0c161011103160628088817f02fc04440c38186022205ec0bd0111059619a8088815302a4044401b803605920b4c01b02d5006600c8168930b00640b2411980320462189c3290626198432f806913490c4e1948313130a26961c289a524062c424c2c45900d10c4e7a38985065202440498313098e482c5ef8e2b195e0864125431399ea04541898b1099eb33d47a3c32908ca043c7ca845908ae41648259027266a092c84380889e6b131c2ee85bc9e6708341384f318c124d8a797c81d16ea43a2793d40514bd3a8e75189dc9e4b07344e04c8d991a34dc0444f218c8e28e2785cc1f2331399e7338df101113c2679080869df326947bc808882af055c0444eeb9e6e03941b04ee996e2041e19b8106810f004c3db808680cb063c65b862d01d20aec03249038fe2240a76cc7f5070e07c47a04b2d86562cb478a4ec9902618dc685410982124072762c1bb27ed3af60778ed29d73238436c4ea3886e27c2197c7f5065a0cba74fc4d11a613a760c682c706b6108a745c3ed24fe0a7273ccfff196e1dd47934e5d85e6093a035d0471766166403589b89cab1eec3de8012961b2c3451a4e5381924c42574c23915d10cbe194832f209e0dd2727c4fd1ff9393685990609c8f1d643954afd8b76170457e81b91f8a16c2722c4311415031e06380889c47388c4f34e2d905e06ec4164111942e0c644f8403f822200fa2e5c5cb1469195e17a82e70fc5139e32b84e70d7538ae04480131cf2128497b4e0d93aa1cf44e8406b80d626d260dc9d71392306c4ea4e07944628848d18d1e86eb0dd43684e03877248da633c0a11f3d1f563ea881297cb2fa45f28c67002537b60758e4c826313440984dc7894a1afa6dbc4211639139e27382c10621361e18887e49a9f0cb41978088973b03ac1da8360951b2a3440b4045808a04a255ac0a10c750396072808886771dd422f4339973a4eca110c4db212d07de55a835e820f0ce404440bb847e353c70180bb071640f4701838b0da6045c47040bb9a9e380c05d810713e208fc11086d70da64f7c9fb8cbb142e0e340fb42218852353c70180bb020e0edc4e1838d13e208fc34d82211fde0cec009844d1c12285a19dd10b089e03249508a168443353c70180bb020e0e344f88221089e07dc50b42218176353c7018107076e270c1c680510d3610a411f88e10db2088419d8272844308849e4826900e61f942698584820f08fc6648cf9207a2df205dcd4f1c0608fc1d99029205a10a45be901d020e02ec4e1836107e230026a7c23f0d32134436b4d4d8d6a16ca69cc6911b1e2dc46ce8339094e022206ec127025202ac06e4d15803a006499586ba99c71e9c3d4801298cb130c53b40978122025a616c32b07d9301e39585670e5d2f3e416882f193606ec009485b889a216a5cac0ed032216ba5c8c09101261182586c60914812a2e5458cf896030fb41f381b308c52bce22a845300252bb6330801295ab15ec00b40e781ce02221c8c31707212b3e3478b730d76150c79a4abf85324a0254cc79f0886207a547c6851b6d2666256900a84130824706916a835706ac0c944ed893e13b24b8c6bb0d72) (ReplayFast.packedGroup 6 0x1c5c47981f90e66018c0c38345062a393a55ec7f5062a2af2727c6ff07d249fc1f68429053a09ec235846d03aa0bfc18181c51c9e0ff2817ca5d0c0e3ffc80ec6ef14952aae555880ea0172144430888b109211dc782417782ee05ec094500781c616c274dc01d0d3e3a6a7e0c62d102d3ee6163818d00e93ede3238a3c86b31a441ac80e50ec21aea09cc4df0271053e7a7814e9f431a44708875f22de1ae46c084ab0942024c0528e9a9f070ca47e08d4e89df14f42774f778b5e16ac0768a9120013af60e683ab024d3a9e15e872c954f0cac6468299154e2afa74dc72b0e5e159c28b4e7f87ce113c22680129c3f01cc2a293b2916f22dc24e41af835e40b2706c08906c137563fa869b0d3202248294dc391562a0a6d3c6990d3602222e9c6470ba60c045e981c91b4d364699c8a509b0b0cc40878d951e823b6414c92231e6a40e42b287309a9b1e8c3954d2d81ca031a648c6a31aa61b7c0218a52989f10e46ea4bd38ca221a47838e9a964b2a0410d8b250b620d842538d4e95030d8c5408366979f036c00293609707041c3c24a818fea2a046a74b4396862ade65b841f156d2d0e5a18b1d01e210842d986b7094e3eaa5a1cb8316864c4c5e4c6951f712e0e2d98b43895e385a55bc637196e2c7410d8ab706ca1fd46a78ac5894e1afa55bccb7043618dc58e85a9156d24f673c832b127a32dc316880704362a341b28ab78d7e4c647dc493d86563e0458e877301e243cc6a687f68ae7191430585730cdd07be265868f0dae0dd40f78ac4927323b42ee810d127216ea1d2cb370b850e3e49e810684bb1b7c4f34201905a20bc229873c81ef271407b86eb13d103de4ee825d156e08044f78d85135a097410089ef13ba27141c78b43074a03e42ea80f6965b041c3fb43a5a82227145968ab9074a004a07bc9ef168603dca0887b50d2e338455c842900260dc41118c909687190c7bb40f781ee132c6e189e081ef03dc596c7ab159503de4f7908101ee333a100c9c504022b2e37c89ec840309744ee838f138a080455bcc7313e108064d6897b120a250c64787ab106e2d2c58c86430cc20bbc5e7806913d6277c83a8ca913ce08946248c4f0c16183c6e5820084bb27144f280a113e22b2c3c1825d0d2e1bf45a389e084bb1e0c4f280a1138a387c12e80a1168e132c3fa869b0db207ec12489df011e0bb41798ab707dd2b2e40c86cf9d46207a104c239041113d610b8272869f0bdc88f4235936e0354514413f8d32045200fc0f7003e3fca080c613000d007e3fc834f17a602845d28bc9203a34b4306801f0b8a17542e49007205e236c03e810107722eb48054101861a023c0268b43046a4ad47d0407d8e7a3e9c3648012803f1fe41a78bd301422e943068d911792407408086cf1a5a1f2c5d6900b1596401c1dc801f1cfe1924322904900f201f4003912f165a40ba00fc7f9069e2f4c0508ba50c1a007c228912e803f1fe41a78bd301422e943068bad20162b2c80383b91c1a2f2480e804d027e34b45c18453003e160426384f49cff1fe41a78bd301422e943068bad20162b2c80383b917924074400912f07e22cb459a902f02863a62706cacb1c1a401a565c7f9069e2f4c0508ba50c1a31243248aca9c1b2f242ee901c95971fe41a78bd301422e943068d91179204043678d2d0f960ebc0e68c490c8a412403c8677159639fa6c8c7f9069e2f4c0508d3d1749340e1dc8ebc869f0d3c5a286cf1f1a3db468144ed898613b2681cf832091317683e90730fee2f762a08f509793135c07b882a95db10ec9df48e3876a3c5246dc4c3093e3a9a39ec65f15d9116630c8d02869f418407bc7f908b22f741cc86cf0e7a03dc1a78bd3279e33f45bd8f63103e2cbc3219049059e0b7c00f8c7109a62f221a7c7f9014211645ee834f174a183439e8d2d01ee23841cc873311b6190c41a842911c6073423780950ced238e3fc80a1174a236c30688011a5a1cf407b88e107e22eb4805832b0c863f0c7f584d3170e401a46dc73d0ff202841a78ba50c1a2eb4805832b100210341f88d2d01ee2384337867118920714233900711b6007c6c884d3170d236e36782cf24fe41240a1854b0be51cf63fc845917ba0e64897873d0c1a317207bc7f908b22f741a788e3200e04340488d2d18162f4c46d8b7b174a190c58584d101ed238e3fc845917ba0d3c0ca83990d9e34b41cb81cd11c6302c5e993cf16823d8c237881f05aa4122605c7ab15710d3e69685d50b9217446059007205e40741a788e09b473a7c08348db8c8e183465f855111b5302e2ea85c90ba2401c8178f2b20391cf63fc845917ba238c18f84410d863b8c39e4ab791c23a7c0b0869b16fe501a46dc6cf19fa41b2461c5890932230a39ecb2f10421b3c69687cb0c9a412402a8e250e7a236a471ca110e7b1cf450648db92c61aaa367c74f0e86291222cc8e309a203a422c86cf022e0e2c11f8e0d0dfa302a367c45911c613440748d2d1bfa41641c5445991c61fe426986cf003e11645e981b3037610a446d90448d9f1b3c69687330ff2115c174883b0fc5238e3678c0b09ae1fe455b84290fba30342e1864311c6364422b844d17a62dd47db4d918c861fe400f865f10422f4a471c6cf156e30342e187dd08521fe436d88e31b22412c82d4c0d981a04541c086990db52ade3fc86cf20d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc4b942a9992242e20bec69108bd02e6631867081630cf445381fb1c4a094c05880270bce0ffc18c8afb0fae2004159852f10a237e444587f302fa02e400281d92505068636f8a5282fb0ffc40080b124662d840ec85eb017302c43eb82b307fe200429785e7004e21944518861112221444458319040e2fbc14280b9029a01fc0d08e9282e7466c2e140b186320ffc1a5802515ee05cc2f387d7100214bc0be84010d4602c415488511e02222c43d83a90fe61c1c1e683d3034202b425f814c85530ffc400861d06320ffc1a587d705520f4c0568e5f034220040be8af70752036c43a888515f60532058c31907fe0d2c400817d0fae2bdc2f38595016210441548e5f07a606842f5814d111221e42214411816216540be852f004a214443d844288030c641ff834b100205f40128af708021654058841108870ea406d441187fe20043eb852f114e179c18c887510f622144288eb10552397c52583d3088a17ac0a6440187fe2bdc1d483190fe61f5c00f86ff07fe0d2c400817d0a5e10040128af702e6229c2f3833d0822256c5258f01224e0aa472f8d6d11d20f4c52180ad0d0e1a14426884f111621ec4518443097f23c406d441187fe20040be87d70a5e00942f383191d623abc4288865111621ec4518bcf050a184c699440182e60ffc57b83a9137e0c641a587f91002181c0648e6f238905ce2f383ff06321f5c4008cf71e0614bc200859302e618642088af706960094428886510f6228c727441182e60ffc4538cf71e0620043eb852f0bce1864013886511463a342f5889306320cf43f989950d4d05ce453833d132a35ac3eb874707fe20047818cf702e5100656e88a70fae1d1c78183ff19ee20046b58401146a39840b9c41102e6454474681d9097e2282208c0270fae1d1c1ff88010a5e3c0c67b85e7063221444328df91116224c45187f3040e3a3405c8ec4880335ac01387d70e8e0ffc400852f1e0633dc2f3831908221004432888510e2224c7468d33068e0e9c10380051d8b07648c14d3388220ffc40087d70632165406787f3029a06846994d6b87fe229c3fc87cb1002181c3eb852f0e663c0c67b85e706320cf41e18af706960e341d4802502fa35b4428886510c2222c43d88a3179e165406787f31a6610a4221896f20a2290486c8d6b01d233247798a528887110c22281e3214934ce9198b611a66078a56ec3ff114e20043eb852f1e0633dc2f3831911e2186451a891512a62144432886110f6228c7308add15ee0d2c727c3a9179d2b761ff88010c321f5c29785e706322b747274e939d2648ca746c3ff06320f3c8a882d91d25393e6fc87f29c6b1a448914add8bd6372c0ec9150914f0ffc57d83a30142229c682891907fe20043eb852f0bce2b74159885d110a219444981f91a521ccc8c28ddf1b7e081a453c0a10bce0ffc18c8e351232451468287d710023ac45f7852f0c3a2a844328861114e228c43c83a3068e41945e74df9856640d43534db5a8063b12699c07f0299259634b8d4c8bcf0ffc18c89650bcd1ab653c84b28bcf016402a807900f6015c03b85e7277236d44c583ff0fae20043038d330d5a2b722f3cdb5131601ec03c807700b2015402b83ff06320f0c71a898f0fae200439986070bce16cc69984ad15ba261c0fc86bb0d1e1ba44c44d338b5e0ea42ed89728bcf03241a581f90d761b0434885e68d4f1a9c746447988f237e2633cf050b3d249e1948f95124e36525fac49f17d616c2593c21506520d8c69b8088961b200410c83f123192aae37589da917300bc0094815820e0fb23a6ce1907ca0d922e5c33f120513be2ba86450cdd12ae76c87f6893b03e4423411995062bc40dc811888ef17648398e730b6230cc027808900ea130c27742e3a56a031a138c4770a0505b613882e3144e127485c8a4b095612b4699816c8957297c3fe86071ce634ca24ec2e3144e09c452f8a5d0e8e438c525849d0b8a17542e489c3146a12b471890730c0e480224eca5f0e8e292c348874d0e961ccc5138815146a34cc24e8b23142e2eb44f88b7906561ae44ed848f0956166492587f1192a1e142148a05128a294a24ecd33146a297c4d389311482172c400859907f2103442e886105b6221445c8f0508ee127240aca5f0e8e292c3998b5084e309c451382e38dee2972157cab71efd09c6138833d107a297417190b91496205451a8b0d0b9617243718c850df20aba40ac4ad156e16cc5e480f1163a2c9c40a47898c923cc228fc6811e510b8e1388a5d18ce4072138c51f13e2285c5e281f90a3e20f44f890e1232204441388a3514ba40741718b73095a1bdc5134271942e0fcc52e8e8513862f1485c8a4b04e20b8e3718a5284e3285c1f98347019e07e46f5868f04561aec52c873305c609c40eb8b8f209e2812138c93112de1e2413842e385fe0b44216878b04fe0b8a3c4c8451c262fd2138c6c304a6269c4b7889714f608cc2ba8789171e1f4450282fb076e08fc138451f8a3e42ea363caab1ff23b2228fc51f14b220f4115451f907a40bc1e18a5d134e24c44b790b914961b1c73c8033148228d42e589f10b922abc2cd80d70b32393c19f84051b721fcc345900b109a147c82e4e4f9cf228d42e486c70b9600cc8c88599091e27c42cd80d7155e29047ff89a7126225bc37186f714a6289c3478b731f3a) (ReplayFast.packedGroup 6 0xd42ed8dbd1a36015a190c321127e0eb41998321127e00ec4af8e0107390c8601d895f006a0c84625893b073e250c814902d08522e0460643218076257c190902912860e7c49d83b720990e7e1d181268643043c09e4035806a04f609e893a806b00d449f832112de00ec4af8039006e413c1cf8946806b00d437a895b0dfa253c01d84e912bd0cce093893a806b00d401b87d90fad0c86190893f06660e7637e894e866700ec4af84cb074e254c1ce894306660c8405089570b121724449895b0d1e0dd41098c8516e5224e19086f5127d0e9e190893f12a60e9c4a785c90076257c01a80371c021f5e75e893a8f5f132c3478e7d0f7e1b5c81993e2874f0c8437e893e873b0c8449f803b12be0cf41d3890705c10c864a980a112ae182419089430b1200ec4af8bb31276413c12d43218076257c190891f128e0ea449d839d024d0ea626585dd02110c864a983330142255c2c4894f0b9a0c842cc4333814218244ab43218076257c2478499190e256a092c82f105a42dc39e403b827a24ec092803b12de0284190838d07320e8c1d68947128624fc0878329066a0dcc2288e4d0e7a252c5618dbd12d62a5c5914321827a24ec36f895b0666251c1908f570f5d0cce3618039006e0da437486eb1eea253c49f8943009a37ea09ec3af024f00d401b85d5178d04963718966807700ec4a38399007200ec4a38037086e0dc201dc03b0f5d04861db8332807700ec2ee86eb027a24fa01dc321127600e401d812112861b7c092895b0b8a175c2e7894f12a64d140934125875200e401a803700761b7c4ad86e3167a04944b3896301aa1a443ab895316a21ebe374894e824304841d78035006e1b7c0928e5312b504862e789530bce0482343c6bd0d821fd434a86930ef203941b245958ed6344a208c69316210e7e21b8c708697176471f43218dd624fa12dc3a305c1073e10c800d0d81054671c8217196d049e59e896282431b7c4ad409f8d2a1a4c803409d86424e1a04dc329047e40b41d9902916fa33d41b040998d72298a03dc2990522056c0a8850b00e901e604780911cfe2c0203bc6bd09022b5a02cc42919c1015e39e88b280470154011825b0095015602b805900ee01e403d8055013a4ee436f89970de6261c20880990136132c04f898b0b9235e432185bb0b8617740e7409f80ae016403b807900f6015404e93b90de6261c36f899709962a0c2ec86430212495a04ec07b00f201dc02c805500ae049c4cf809d0dc6262204ec127133e027437b8986813b04844bb868f013a2de44bd84110132026c728898b09d20d2a04ec127133e027404f8733073e265c37b89870fa21e0c73e44e9899624e21cfc1270b290d2e4b980d50b9e04a2093c6871176049c1a5898a824f1a1c45d89a7024e25fc27484290856260c850839f024225dc2e285d10baa261c4b984ad11b6401a383c5d9095a30ca353cab70b6612bc2538e191f550e7e6bc839f0c863b2c4d1434b8136027c2e4834a8d0f049c4bf8411086e4942342cbc90b651656371899e89d31044928421d82aa01d2093c12112ee049c2e285d50ba225cc4c3813d876e04f2093c4e912f610440908977013a026404d8d790c86398c9b2846f043a181c1f883f30852268c4c1833107d23f8c41c8973024e04a407c80d5131616cc2d788170fee170c26e80a6839f03e40e744e989d2104404e809b073611ba274c4e9024225dc2088099013625cc34285950de6261a2cac07b00f201dc02c805500ae165436f89888b2b04844bb823f205a40a40db85951fde1bbc4cf468593263d4c98845e787663efa2cac411024216544bb44e989d249522cac013203e10a492844e98b8a04844bb83b30ba204f44c34411874625ec1cc897f075e25cc1c6812112ee01ec03c807700b2015402b8f95047e26243748f55130d0e7e3068e62873710a419a438f87fe03a2090c07700f2015c03d805500b2048437589888697182433b42db8c8e4572090c34b082225ec1cd812105b60e3a090c41112f60e6c090838f93460876204936482431044129812103d20874163839f0fea367435b8c0503f6260c64a838e88230484194897f0656260c1cd809d01361042157c4a7055d1046215846e87ff127c2d5439b82420e9c1cd897b065225fa090c121073f015c02c807700f201ec02a8594824338cc265825302420d2c34786d70da223843d7839f0136027c08b8b0b1c022b84423898f1316190c304867286971be44cf41218dea264c6ef8733024225ec16d8a8513450b6e37c899f00ae01ec02c807900aa01dc72c85948243015c02c807700f201ec02a85e72772104427489a307fe04844cd8bef07e20d7c064809901360e34094897324a203bc1da898b12fe0b6c1a545e787fe0324090809901361a3c567838d0df2267c56c812901d625ca274c3ad07fe048402b807b00b201e402a807709d2165637a93b889d31a3c0648099013604a44b980eb163a1aea25fc68f11e50ffe1d683fe869710dc45d4121875a0ffc1a5898701920484077924c8243026404d89730fb22bc407c8120869717342eb834a88bf181c221c01f0ff9104637c899f0dfa00c44c344018d2e1d5c6a6433b9c22100419d875f0d7245bc7d0853521d632dc70b44019e3e490a172c72b0fc613a4172831087ff0d941f8936487a7127c2d8434b9316)) (q (ReplayFast.packedGroup 6 0x11c6cd8a030c1a333c40081c30ea21d3c0bb88a110fe0eaa6cdc7a5106e1b1c5f48d9b105d38be71785af0b56038c07684af0d2a3bda719c5df1c653c4676e85af0b66076c2ec84b31ea244a43fb4f0ba3c22b0a6ffc88702e1326e76e8c9b00261cf46ff4d9b81421d643d28e2d024a004c34e8b9921d920363d58d9a87a73d84050803308320cac60287d5101a0f4c88783b90aad3c26265905e8caf377c3d58656845f08bc219836a833310d40cc846c845310dc5978b45045225144368323110203fa114c22918e13c1e19a89e29e0b2c1484145778aee19ac4c5846c87f70e6418b834705562be4692886101560fea780c399086e3c6c5bd4ef38baa17444dd8f57143d3bae1298ff29dd31ef439e4c6d862e3aa25c5c5790c1631b2308c4fb0c2217ba112cb8b044a0a9a76bcf8d0f32293276ac2171c71008631080209d9b194475088689d9310dc4fb40d593d603544de4ec59092231272ec69b0d320384829424f81560db2126c24d049e397417a8d488b3f00a4012859e9a37346c39e43e5891e0f920b8c0ad02e2052a387cc7313e903ee07d83f507ee25fa0c4c18903a509f63f9870f0e220c9427f84fb04fa265275ec15b07d13aee3288257116529fe11b8a7e9d6728cc54b85c6814f029c3fb41bb837601a2753c155018d3a6e9888f409d270bb48784e8d83ca092a491c0a108a60a5c491872d0a6e18fa740cdb11265133e267908098631a4c5b144838d26120c35c432d865a30c2732c76b2699398e0c28fd29cc3033c06b89949ca7213c7854e5187322802666cfb70f1a3c82266c4cd1999393e54184cb0cb214e2726c637167d2c8631a8cb70c5a400c7fa8b209c6712b404f8b509c4f18d465b862d051e3a6a681c58309ed0b0602683b91bda340a13bc275058209da712c6470c8628a44db8dbd13f11f1e0c28464890f121c3e34e1384461e0c83a4e0f929a3c423e3c4cd0f8d37ee3ab87290ab61f823f5c7eb020d3276436889904611eb65a38a8315e21eb464e43ab839a0eac75e9025025137e66c190369bb703a408a8f409183230442e4dd19d4e3eea6e5ced70cc53716074838a9af718d465b880b26b135e671d81518e0e2c740a84d758cbe3e9a6b5c0930f62361a657c691195d357e10590da9a9b0ca44714d33877241e2663c0890b5d041608280c68d9b1a6c34c81150fea06cc0da838b0d9a170a648d12b24f932162538106989b1a6462648f789a223da540c0ef077208645404b6ba7664d5c5b5858495bb12bc56e4c638f06236227ac2c509e90dee074837b018d316e03780c105822b62592c0ef076a176c59241db88ae076a617c0f117924c5c03a4c2b9d3a1afa5f9c9db1b9227225eecb7f11c23cf40094bd38d222d425e7d26f13e12f1e0dc8ba0976749242df4b7388de0ab445845ad8bbe16b24e8cd9713a12d865888d7f106a0e2c1d986cb04952c2e4f28f4514152c16349869501c12c0607886a695ef1e0c46c912c95270cc454980128b2b08641d985951e752b763b586c095af02d407f4925926224843c98924959f06845254aa1803e1ffa549c44f26f12a268508ee9173929fe14c929294f73d3c06349a78e8a1d0c42e45f78bee17cc4a3860f10c1268e0e581c526aa21724cfc35b06ae09e24cbc84d111521065598840932b210c42e409d90d2217201ac0350139015602a8f00932700d402a900a820300d402a8100931f00d402a8bd28ba7015401a85d2887b00d402a843c87fb015401a83fc931b015401a8fac800f00d402a8006897b00d402a84bc9317015461546f1806a0154378498780aa00d48c74983806a0154766497f806a015470743e180aa0f824bdc05527fd0ade01a82b6801700d4005497780aa00d49b94973806a015462d496f806a2fca0b7c055006a05ba1d0c03500aa0e824b5c055006a491a355c055006a1aaa4b3c03500aa35ea0bcc055006a05e24b1c0351da9257e01a80551e0d256e02a8e6492af015401a8e8092a701547f8494f806a015475948b180aa22c24a5c055006a2a4a4a3c0351b95250e01a8f18927f00d4709493b806a374249cc0551bb523ce02a803516090d0e01a80550685236e01a80551319232e01a8d5e917700d402a8d74909f00d4427484d806a2132422c0351089212601a8848908700d442148b3806a015453d486d806a0154436486980aa00d44344853806a01544294863806a01544314081806a0154040485180aa2142432c05510c9018602a806090c3015443048a180aa2a8242ec05510b9210601a884090bf015401a885e9127015453f47d7985e1ff2224d4291b8a27421e9c4191d761f521d3ce9f1a9d0e7e34b8f08873b1a6434d8f4e86671bac527413b81c24ad409d42a780aa00d418f8a8918ea11046c48ee3089215646ba8081016a02cc45187f3198e0f541538e26864307ac0708693043d089e113822f13a50b8646580b885af4abc516425b8b120b5a093cd4f0bbe049a09ec733199d049e07783d28213132c1ba403b803e333a01ccd4f1dd500de3478c46806b00d409e894707320b844a18039006e0dbc093893b01de31c421b896f062a00ec4af810912ce1eac83e84d90f0a1fdc7958bdc82131be449f813d128e0e64199825b128600d407783b90076257c1d485db021241cc83e8b251f95096e12d813d864225bc09e803b12be) (q (ReplayFast.packedGroup 6 0x4a2c2d0413b93ca315c3fe86f5139e0ee42058919081a1d3c03088cf10ba17242478499092a286c05c804d037e1a940ea85dd09e604ea352c7fd0e9e24ec35286f10b35008e01186f5139d008e0118c0a977703bc8684023977628fc0438a41010627e43798253112227942c986a31232286c16089b70baa07341cb8ddd14162d9422186230c422184011887901b92eee3518a41010e2794835808c8ccf032407789b70baa32f2043ca41023a282c0438a3f0cce1a8c1d8808c8ccf29043338a39010e28fc51b8bbb147a0e8c51b868f010627e418b8c2509a21be44e78d5922c6088c6788c08984b04745c18a0a97771a3c5d2cc8f1b6a12fa5aec68f18c12b163498ac4932320dc7fd48658d8e201c432487d902e21965ae8291196d199e0438a3f023a282c52086e3147a0ec641b8c9a810f2904204887d0b2621940438bad0ffe188c31086e90e6628ec20487f9023a282c52089191472020c01789f907f610a439e811e810f21f451d84090ff2047450583a3067a286c5428733076228dc5438a3d0f4a2e9451c86970cce05ac01780870da211542628fb51a4226425d2c87d1476286c542873317490c7618e884887630ec45b84ba58dbe398a432c40914822e9451c8bef146e21f41d18919175a2a1468290570c421ccc3a28865115a1ba43758a1b188a38cc6124ba58dfe10243fc808313f22eec5d287fe97771a3c2048bba9df7337432588b299bb217c40e499199ba041c1f483e702b60a5c4c84ec184da4ad2731cbd3146d391633c8c9482e71a7c34e87270aca158c0b98c2c9c171d147054e4386561e12704c6070b562a5a6e7c4d31d7136b64878b67052e1cf2590c637164123ee0c289848107346c04144bf906e2c62041c083047e273c25f8c8f114f1be451e44bf947e020c123823f097e282c45389e5065228fc5918c1f152e1ccc5588a3b174a1cdc01b8a3d0f5625f46ef90810436360c6c34083897e282c6d68a3d0f56323c83a8a3f146e0fe45f78c1f14761ccc04188fb0ac605aa6d6c4bf141604744f28dcf106a10a46d68f95136d36b63e58dad139e23640464dcf823a27943df81db205a162e37c89ce897f50441988b670f7e070608980128247070407e812283bf1b8c37b8a39097e286a0cfc01f183d053621583f3062e317c44f8ca9068e077c1e780cf033e05343f988890b1621226cdc68f1929362e3488c9496b7175c5ad444b86622ac21ffc3ff089533868b98f4101c602241e04c8587fe331a575c3b5165203d465248c19eee038a344ca3918f228ea2a9c3311cfe398c1f74521947a1bdc371808d14362bac51c450180e212bc2d98beb107202fc1f442d9862e3b8a10ec81f05b2140203dc297052201ec00985071f660872280c7110e261a2429085531182140261fca3718171b7c51c4bcb8dfa1bac37a8a1b147200dc51b4b1f963e331a44ec35b0b5d224644883ad139d22465e58891181628dc10c889d0ff22a5c5de918c981722441c687f90d461bcc36f808d143628e41cc89f90652302c271902d205208fc76081b707023fbc67a801306c23f441ca8424913b22745e5c39913f12276448889d1436179c561c6f3146d227644882c1075e26da160c5df05824a22448c3a313c9010610c8f0519aa0102293c435116500b641f802c82eb398c1f3411d86320fcc08e83c302ea3914520842b0a4e27e20cbc5d1032d149e37c8c85139d065e0cb8a1a8387149c0e141978baa3d5c4db417587e60e8c2368319068e05d408e8d8b05562f141e68c2703b2065c056814d111222443778206823b0fcc18c83c3074604745208e4519062dd4236846b1d86263443a834711e6309c0e581cd1c85047651e83c3023a190c61f411d947a0fcc18c83a317962b0c4fc842b03322f141a38ca917f20aac23582d104aa02ac08e889c95872b0c0588a3e979702c451f8bcb158627e2642c7cb0dc61bdc0468a39143600dc6e78a291d0a26da61fca0b07e60e8c18c87cb01622f141a38a3f16ea37ac520812d13f210ac6548bf9055611ac704825505a202ac44ec0ff060e2274441412d906e04b439e8ac39d962b0c0ed4c25839a26da605c6f50dbe273c4748a38807b189401e8bad13c900f63128b2314160cac6058a411df61ff401e8a370e6614b451d85990d222de43f889cf0f0a325451c89f917262512605c62510320cac3fe874f0e86302c5b88a3a981728dc0508a4a8b3b16748ba80d8957b0cdc94b40858d1e36d473e8085036e345a4cccbad146525ce41c8fb907d90e061c08b7c91af1a544cc444b8b5616bc25480e700e900462ec801084fb020422541778fe60c9c13e401193ea004437b8a008023176c4d789f502ee004450180a113f218345d689dd1002110c7a487850dd227f2008c83720d6326c4ee89f31c1210a458c8831184a00444fe457ba0d620dc7fd8c6882ef176c0bb89fd0bb21ba44fa417782ee271c34b88d70af51d466a78c8c8af71a5c4d78177138e02844fc85c5121227d41778751140215ec5c583af039a005c33a860f0c8619143248ce112e630fa3a8c0a113f220dc5bf89791406004c3068c0b1fd90ec66428abc82ef0ec40bb89fb0d2202844fc8d9b0fee280c30688011e924e9a1d8c6f91401070e465867482ef17640bb8a010df627d20bbc253014227e42e289090bb617644d783b113ea) (ReplayFast.packedGroup 6 0xdc208ec7f10239048e2e4859b120604762c688ba807b03744fc839900462e4c19e8919147e048c5148a970b922a7401e8f871ec60474400840b16f62cbc0fb41238106282c195907d20e6150479c8bbb03bd03760418a0b06560ed40cb921f024628fc06e88e301de12bc1ae40dd824628fc1da80831416065c90f851d0d4603744e783ad004624645148a970b922a747c3833508523d6c2a88be3104207de25e896b0f220152091c3b50106282c0cb921f00e60374195802310321064019877302460d8441e8f81064239920cbc0dd139e04ee37a8a3681bb0da408d833d0046037410c8a37027604742c98e250736208208ec11d147d04ee06e8219146e065c1da808314160cac01188190832216c1b088e3019228a43ea883d202e181c24c85a081bb0ed40418a0b06563e2c06e835e823b2a5c09d880081bb020c50583f1083228fc54b88008107008c08e89e501060e641d683af13f2273c4db832916ea190c0878f950b8640a411180dd16e212ec51c8b3d1475037608e89e5021e3d5c814882b143502ce1948e1910b62c52041c083147e04744f28023016617242e885d51452286c4db82c1024e4a244e786351c32238c11289f8816702cc08e89e5010628fc01184310786246406e8a291f0e320c5ba878309e60bec4db82af13f20ca41da8f950cca072c0fb807100e6147445e82a308d60fc41fa836110ba2c144af8fcf14750a8e218894308d2221c45082a307a107de1da83291c32216c0fb466588da11bc33b83f107ea0fdc4c6836110ba032429285a085f71e0c2188919039a300c237867707ea0fdc17d82d50ae2232c51e87690fc913ce0118b75190602cc7c38431123228dc27981cd180611bc33b83f507ee0b544c688cb114a1bd418344f3946e008c5ba86430862320c0598f87023a27940418a3f136e0abc4fc8329021e3e5427983b50cca28e41228961162e0382332c3b51f2a043c3c186c315ca33344938ed9147607b472344f3821e40a460542af965e0c7c1538005117503760598083147e04744f280230862164c7c38c8316ea2cbc06e8a37055e26dc7128d61044a273a157cb750c86320c2188919039a11bc33b82d5116615dc36f8b2a81bb04744f28919156e38ec83e8a1b136e073400b846f0aee0b5445940b3810628fc01184311042021c1fb83f507e2181c08e89e508622464321864d0c9619943348c8308de0b544c688b310ea229449c8a2920fa26dc06e80b3146e1b7c51c8a8309e502ce0ff8e3b1476286c68f92c4810f10c478d8b748107008c218889107f23c744104023810e27940118a37010628fc05982af16462a5c3338bc91621199e0418a3f010e27940118a3701660abc5918a972622077a157c08713ca008c51b8083147e29040598a0b08a20abc4db8667152e200462483f10c86243c5a68b67023e03d48f3832d1971199e50582af136e02cc5208451010e27940118a37010628fc1948b110a422f242d991e70c0e200462483f10c863f0c67242af81662904228808713ca008c51b8083147e0ca44488c25076a0fc479c8385100203e43038a970cce24aa059c08713ca02cc505832b055d02ce4fc8083147e224448c83f90ffe02cc2978b22855f1fdc4fc8083147e22440118a37010e279448c87f50d1e1a4451c8a3b055e28a454b85c91eb62c8c40087fd14160fc44d386b501922c1407a89030b362cd449d842925991ad64f2836504321a1637589ce855f1fd44fc8bc9055e26dc1cb8a0b0a4216cc303880107e22aa2290cbc90d6a46fa157ca8103bf2f2c4e7408d8bbe38fa041c023146e021c4f289190106282c04683f11c3214740ef82ae86a32adc257868486071a543478b0524760ed474d41df9482021c4f28023146e020c505808d083e108409681df14790abe4fc839901670c7c2158bf9079a0f3c236846b054602cc4d140fd8fea353c1a88dc6811b290463e8a3d011a1fd41948d4f055e1be44e7821901fa2c0458e8ac481fb26dc0e685d513f210ac1cc891917f211bc9bb846d01f203f418183f7119619d43218e6a855f31f451e82af0df2273c10c8e03163a205c35f84a515690236520808d136e38a429089ce8de30cd40ed810f0cbe3cd2290ca4118fa229a046cc7d147a0ebc37c89cf043246344fc8ca904461482041c08713ca008c51b8a41006620dc51e808d01061b8c51c458b871630c48cd408d9482021c4f28023146e00cc41b8a3d08320cac04689b71c52162a091c41906560d940758b05163a2a3435f408d804628dc04389e5083224f451489f9065629b45208033106e28f41e187f91232046c0e68123011a0ab42378429166a03d4652872306c1048e0e6811b065629b42368d930852273c59a821927750236046861f0c3622c2046c1cd26ee172433b8ad50aea15e4458817b0b42240c0918479116e22ca011c08d004628a43a489b7039a0ebc2e4808713ca290448c8a3f152e3d6c6ee8c570ffa1bc403088cf0de602e2046c6a314821bcc36f86f5011a286c51c89cf0f5622ac64746a98fda1aa21e9c83707a5309619583b508a2216c5a68fd307091d2637986df14360ea451c46f18e6614743a78749147e28f470c8c048d4b21844c188790b39126624c8f57143513ce3798a1a83ab03e45fc413b823628a42e4891919e6102c20687fd0e9e218443c813b0b32)))) (q (q (ReplayFast.packedGroup 6 0x1cc4e18a5f0d1231ec70b468994a6297c4ed8b3f0dce29720f5c5b106c20d9424281eb042a4ad408a83be851310541448c2c8d0b41cc2a08bbb1f16358479c8fd48ccb08fc0b2868f1ed5101e8d689ee82b73254198824f018e05840ad8013089a0e2c12386631dda16fa041ca5f1386176c0418a05066236f4625810f192a15a4244824f01c6031c734815b0cc5093e19881f124460e2a041ca5f0c3629744e1893107321994525868513e20c5c09d8689019203b46498349001e0d1c59f89db03f20fc42038fc1102e008c65b824f0106296413d867d0fe616444a3820310c21cfc38a468994be270c26c861b14ba19945258689020e127c353c6f3144d1a264e184d90d1212143fb468994be270c7378b2109b218dc31a861b14ba199495a84b3018e2bc40ad8a532112473a342c665065610645dd8d528ccb1994333c419127919961cc83690bb627c418b8665019235cc30f46658ed238cc2ed8e6f09b218d431b84a7020e2c8495a908d018e056c0c58d1d22f5187e06480ed163a205c2d4809f1575186e3e5816c8bef2adc409458d92ce12ea287c0a1004514166a78cd709862f1c57044f38a0a395225dc5f70c1617ca24cc7f51cb9079e0f38e9088d34ad4846443f80a63b4a15bc317056d104e34b8297005e0b74a0943218fea0c821ecc10718862cb20cec54503390f4628b8d810a6e16ca1cdc69f15790dee1988d371b1e0452164cf3905910dc61ec80c686bb02440478a9286431a7438e815507d90bee34e8dda85bf3a8475d425f979200f2101c4ff09f6265203fc31f1b721fcc2c8836b17f2211443f8897046601fc677825f01fd009e01387cb040a07f41018bf301b60b7c5f38b0f142e010c50283f3184e29646f581491b7210f42b9896681b7036c3f9867b14a6465c58740db8b12251c2c7859111522114426887b05f6285c1f98c45068e07340e580da85f7191c587881d232e1e7475d42df8d4608fc05d8647161e207421487830da61fd434d82cd8d320ab608a838a849f106c1488082846b32dc1ff4231918216ba09dc3a31be9020e18782cc80bf303c2cc403d8b661a9c25786b71c2d008e01e89e500be28fc5d6803d13ca0e8c02f8a3f046228ec09d8a37150e28f40418a0b0812008c40c883b1232188c3108f0113f205e45428f131eda10e4399885d12d621a440e879d0f0628e434b88e9005e4ff418887e2846300f44f2805f147e008c48c820788120e8c5d687ff0c4618843a2817911423db421c8efa82771a440418a0b007a279402f8a3f00460e8c48c8c95172605e2094c7570d222d44081c7291e861f8205ac69f1ef9017e05a8a390dbe008c01e89e51eda02d451c8b451f1a21b444c88b3112a21a442a805f0746020c5058a370206190c09d881f08522e4c21b83311b1628ec3418207136e073437581dd167a1ba437184bb1436012c51e920b155a08d409441dd846207740048bd4840f3f8c342413b804628dc081803d13ca3db405a8a39168a3e34436888110d22294446808314160e8c40d878d0f2628ec3488c9513f20c5c7c28af915660aac1168307040e11bc1a481cd1ce1040e05a8a390106282c0118821103a31e461c842917261e0c51d8a3d06624dd43ac86910e563b4403d83e90197344480140b5804602d45c9808314160cc421480cb136e3f8c4e787850275032e01180b5086e10e402f803d13ca3db448c81cd168222cc4368881019641541148aaf0205032e01e89e500463db402f80b5086e10e40e68b4110da2204065886911a22e4c214808314161fe40cb864318922f3431440cb880e2f6c06581028453415449c8103080a032a0cbc331192a2ac434d8699173a0454813838a816b008c01e89e50106282c4108643016a27e409a89b70452065c81e8c94845308945144135821e0cc46dd85c309a2410c6ca838b198a04d41bd815b1bf9089608d81f7893a415205ac023007a279441086430106282c57c80f9016a211c0cbca830b86286c26881070f0a2b0a05ac023007a27947c2822307460c5c1558af905b2207c3c18b2f00da3db40418a0b1232046c45d8005016a0d0c3f98a290cf2176c740405f8baa26dc2e88a1b0b9228a45e589cf075235e461f403d807a26dc0e683af0baa008c48c8f6d00be10e40cb8a3f16823774434811d197e2f3442e4197844a017c214808314162ca419e8b0b0832008c5c9803d0656065c1d981f7194a155c3c28b710d1107de20c832b01ea3b940488d0f022e32540fb85c31b4e1c6a112c05f0852020c5058b29067a2c2c20c8023172600f41958643032e0ecc1128aeb194a03c477281f7192a3f4c04886cd25e508964e785570f0a36fa0fbc0f515be3b920cbc361070a03d40d88ee480bf008c7b6803d136e020c410881f165e065c02f8a3e832f07341d785d50046246478e840b08de0b5408ec96b01bb14a494a405f839a0ebc2ea833d0ff211bc23682d5131a0ab445288af1192104c02f817b02fe19dc3e7857d16b60c1a01ec08314160cac19e80231032046c06e89f9172600f43fc8419023a24f45dd8ba70aae273c5858bf100f2025c21f8dcb1eda08a451c85db22b2143c2df411d8732020c0118919145217247b68b7b103e2cbc08e80490b36187c334861b16e63c02024c19710ea077c06c817b0091077e057824e832f219c4348e7105be) (q (ReplayFast.packedGroup 6 0x467c40e87831da114ce2ff80228a0f0e8c283427782ca33e413b93b71851141e1d789ad1ada29941c6810f1eae278454586e925391386302802284ef08fc0b28b9f04ee39b466444cd93c638cc4f044b5875e26b494e8d6d14ca3d5c37489e0884738cc25685df18661de2203c56b15de1f2417b838a87bb170c2ae84e109a90bee08783b7070d0b363fa869b048e0b3216ec6930d2a045204ac1cd075e19d404a8470857b4ad455242b981e2108a06fd2b501bd068e34b871a816f17bc2fa81a3016d09a630689ee81e7140c2fa40a587ba0b7415e87a50142008c15c84070aa60cac05285330afe17cc69b8fc7137634d452881cd0c1a20041f8836106ca19dc1348f58814b154c3d282dd080e326c15e80f3014a1a7453c84cc81e7028454b832b15722bcc00988351bce190c0a182fb0f1902963d282dd080e02d432f80a50b0215742dd85c3256a1782052c7a505ba101c2a982b901420af431c865f016a0294079876d0b7e131c2b19173096a151c28340f38cbe028415e86390572101c2a9925b0f4a0b7405a80a5165a03cc03a80e50a0f3ce419590f306c209a43f240f38a0e151c2b784dd01e517ce20380a50f4a0b742a982bd231215fe55c80b50bb235d464289230025154e1ee82bd014a0a7405080230aa63e444f445538142008c57d86df2189101e05282bd07ba028401184070dbe114a299c2b905ba029483e82c120e61504356445394a218349304407949228346948b2287a31f647ab91ee877b131c2ee85ba85f72ef41de42b985ba0af43d280a100460ae4049808f229e0bec41a8643080e0a5c395872d0fea1a7427c8de7028602f41e88a970be5101e17d80a100461e9405282bd07ba20d432184530a66101c19a8c492521101e20391ad142a35a452445338142008c05282bd07ba114c299860d219114ce15e80a1152e181c15c809305ba1e94047914f014a0ca469b8cc71f8e17643d485b288a729843068b23082728341ebc6df141d0bee15c809305ba1e940508453216e0ba4876869d0a2e14cc3f242b98f4a1cf441a82fb07ae004c0db82dd01420ae47da80730a66361a15cc7a5106a2bcc1ee82dd0e521cb47dd871b057213843f243d785ba1e942b1855d0e5a1f9415c8d6a85f71e9439e883508520f7416e82bd014a0bec05a8ab916ce2bcc2e184130fea1a748cd9173256a07448b880f711ce154c396856f07ae0a442bf807511aa064a2a9c4130fea0b743d2855b0e4e1f949e68d6a88270b743d2872927fa154a17dc7a50e7a20d420987a5106a0f742e1837906fa1fdc34f82fa8aa7156c6b544138fba116a1eec7a50142104c55c83dc890b0384674441385ba05ac3d286970e56028420988bd00e63ed46e042f581420bd401144138d2e3dc217ad1ab15f50b76050875d05ea104c16e88b5117a2b42211c5af0b6617646284413857a029414e873307bf0284667802285eb1ccc0508023199e0bd21eec69707b90bd63d28ab9057a02940508a4905ea1b7c1ee8a5085eb326c3ed87a51a1a0bd43ad82bd014a1fd434f869d0d2e1c74190815507de3ce40c68fe526763cb4063863d256a46021eec41312350ef639e882919d90bd65b38dad0f8e1cf215ec759180a20dc7b382f50eb20ec43d280a10322108c16182bd1e163f3c34e8b991fd10bd63ac883707621e943b888111e46386441785371f750bc6342907c83cb29445018d6f1491001e5718006814b1e9434881e505e220d41ef87a505e220d48b487570d22079405286ba85e31d5c3d286910e52028432f8d8112010b9e4d882938c1a2c8a0f2c7571c6905d60898451066202840ba808f03ca0e2c12082ed048e0f9c1f78bfb030a006a0f2c1750126044c22880a10aa60bc41498b670c8604540878c950b6e1214704844323e505d619880a108a207940ba87cf03ea1fda0bad3790faa05d20f2c1e5066211441c5823f02260284011803b053b2924131c6df14a1079619884510716044c05081e50eee098c0f6874907de06d45b387d30779098e08981e50eee0cc4228838b04961eac39e8b6683cb0cc4228838b0fee07c412586990d962e745b38feb0abe456c9e587e482271144198873f0716044c673890f05da07943c2824a83cb1cfc19884510716044c673890f05da341c14e807300de0ae40f2826316990796198845107161f8c68e86931512004c3d88b670abe1f92089c33108a21cfc1c5811303da0bb41ee937882270794198845107de1cfc1c5811306e6098e11f84c122b621ac009411383ca1cfc198845107de0e2c05081130e92098c0498ead0495044e19884c102262ae2131c33108a220fc7ef41e5866211441f781850e7e0e2c050877904c60b9c3f1873d003a33140f287490d8202442e185bf09ba1352173c73f04c606143bc833108a20e141c5809304820bd4173885b0fca1b0429d88550b0a136c2e0485b86aa383a42ac53b1aba16123f1c24b0f5642045b385691ac63faa131c1850ef20cc4228838507160dcc11f82630d821cf42df8b670b8613743d88b588e7f1cfc08a869319291f569bc829d00de3f4a3e7d08f0e911e765a680f506591e36050802314662a5c74c474987ce23ec1f7473f8d2a3252391c1071d7901ee395807b0e51037e06f80c68d9b40ac84046b590a623922e7c3af1385034e2e785990b36034c4c1468980de) (ReplayFast.packedGroup 6 0x1636347939485030a042c647bb8a3a1eec6f1482f84322de429086c08cdb18cc336482b82c2031a333c6670832209e1b0835f01ea199223bc5d9095a39cc1468c33156e11dc03985e28f8f12bc879821b16d51efe07787f70a4213623decdbb0b7e1b2476047bb84f6400c1f347458e761ce442e472d8afa19ba38dcac50111104664c84111bb513e627c85328e2b058434987f68e0b207c3cd857a8cdb18c403a4665985a49fc0f3457b9eda2cbc459447d88323d1459480f506c20d941d98556801322cc44a867d15922f54004847d167a1b8464e42899f020cac8ac87f70c6618c434c807502c2197c14480e119ea13cc423455d9eda257c40f453581f24152292c7f70d32456495a919b19ea18048b886330c6238647f3807489e7196432a801289c71a641348115108d13360da8166896b14cc8a18022893329f462991b90c01115e53e85351b9a455c3008e171aba061463544358bbe2cea1f0c69b12650f2664a81970d360b3434c865502c22a4a0e2c1cb038a027214ec33114ee043c5398c948497070414e8a62819b033401441ed88ae407c04780930652143c3de914f0fee1a7408a8ddb07160bb47a2872d0a2e01c429b8167102e0d5c06341d3839a26fa00cc73d0652143c5f280191a6e37c47e38115018e2d842e181b303b61144413856302ce01bc382401997ca0ca428783c90f7639544138bf70216045c1c283b31d1a092c575801d0d3e07b4397851700e2074c00c84f287931cf441a81db16ce0ca46f887f70d3a04542e185bf098e158c2f08dd10e0a1cfc0708d32853b0704052812d003e0a721b7c7bf210215741e442bd83b61efc68d82bc838309c419481c1010a2d2c0ed41c186de07021e4c56b26fa35aa1b7c8271052076c15ec4d3181a170a134c69b0d320ca41da923b19f212620e0c2710652021668d8ead106a3ebc0e0402d93de02dc287808504d200b45d4427187c20dbc05b83c913c209c42878adb0996388c3f9858913c641bc3e0942512ea34c415e80f687c302dc1e489e1123e241a1b7c50f016e0f244f0803713c618241b78c37075226b21b7c3c913c202dc347850704e2190c26587af0dae2774111836f01f2345a1e4c3c90e66143c05b8ccf13de1bdc4f68769106e1dbc4f38b190b8e278c5d18e4d187a1f1a1e4c50f079202dc37b89ed0f560f843218c8f13de0bd401d8ab928221a3c48d43e18dee27b41f080b70f56143c1e485d10cde15c421a89ef05ea00ec3478da30fed10d605b86f713da323c41b8b1920761cf21f0c50f0c0e2ffc13443c9814a1bdc4f6427184e20c5405b878521350c8e3f887ef0e2a0f242fa42718fe202dc482850f014a27ac13889e304b6172430480af0f120c8c6478643189217bc2f88ebf0cde036427f857110ea1c6c442884313ce147c0a543238a1e09c44f18609014a27ac3f789ef199e2c8c17a803b0e661d0c3a281750cca2772138c0b7014a0c54287827113de1e1401d4271825a15ea05bc9e9016e0972116c525038a19b433588b30bde225413841139aea17fc2ec8d8f15e6400c11a876710f902de53780b70a1e044c3b48c7d1a8632cc0c880750c760b1c71c8d7a82270bd44f740b793d229bc05289eb120a143c1e183b113de12d408984e313ba1ccc3a1874504d21334400840d134e0f844508885016e1fc44a3822f045a0dac21a84671166191433840b798fe2b9c1918203016d19963098589099a096c7678c7f0b323d6c3d444e393de143c13487fc899b4aac2e485d109991266347849887070ca4415838707063fbc1be81b70d1e1a6467a801316be0d8422684e30cca1dbc863482b8d3609147b54665876623a433284e31fa201d43bf8421013508f611e8eb8901b143c052803a8fc708fc6e742f39f2a0bcc19a47db87662c9a05bc7f1016d121e26884868a0b176428246118f4e18423eac0731bc101ee05a807a86fb0de41be44cf8f7e133a181c693060518fe03793c28bc7178c31f46638bc6198a31dc5e30c7500662f180188c07178c4c2401b8bc6006a0b4c5e302d1146e2f1851a8a2f178c28b41678bc6059a011c6030045180630080228f9f4594011416182c2008a0abc157004517e62fc80228c5718ac011462f8c5e008a319c633004517f62fe802282a7054c01145fb8bf6008a0acc1590045057e0af80228c5b18b401145098a12008a318c6310045196632c80228a27144c01146558caa008a28ac51500451436286802286eb1a6400e84d106e91f263e58a628f8f326c78847a9804a264a2e9c2fd0ba50e4e6118b4885b30e4c16c47a58fde2102243c69d090d01ae2c9806a8f1b184c64b453f812614fa3bbc7f9259d1db63ec8e8e8a0b049c28247638bc63aca3aece4f1b3d18463488dfa807b2adc01e40a1814230921c0c5890c210df61be83808e930094730403f81d200fa39fc3b5124d14f629e8e1e8e3b1a6c68a40298052260a32fc0732845002e014800a877b197c1de40b3876a02ca181cd4f06051c6e41b880c866f0cdc53f433b8d220cea365c6991b611ab61988e7e89db176427646858d1e375233bc3b319a9171e30485c68c7b10e44bd46398d2e504a020c3b9008118163d590748bff18d475245f3866e2c820bec76302f915fe26b882a8adf1a6c5744043814a010a2b5c68f16f10886240822083773f8c0dd82fa8aa7))) (q (ReplayFast.packedGroup 6 0x112217cc5a5065218dc31685f300ca02241af84890b7617046b1837900362cd20b4c0a7156e18b40b481ab0fa5064e1b2820f032506ae55b8635196e17cc0d54169814e18b455b81690fa508260288da715fa13446a78089041e08245d34169814e18b455b860702d20b248f48c4913850b263238ace83a305b432391e48327064c1b241ab865643cc0c9c21522e105a61958286814f029c0ff87df20fa0be40b4869d162105a6287929f01e207fc17c82c90b661a7424087f70356302404781d102d2064a3efc0a7102e26743ac883c814f029c8358b431d05161e50e8a4728420baa13cc647233d029e2c383291026205c05382788fa717dc3b2c6a7149517de5f38b0e8b0f00f44098817107a09e459f876f0fa637342598e9f159e161c5f3919f161e24aa2c3c8e706a3191c8f4403d8bee00f441e427992ea16ca0f6c0ef04f100661948ab103da0062184c3290bb234dc7e38bdf022a131c0ad80c7099a16fa17cc817253e314407885b2858b353497d804f065217646ba80850b0e37cc61085a91f9a1a8215fce1908321dcc2578351185616ca0f8c3290bfe35d43fb85d90ef6076c64282bf058a0c240f8882505f21cf2284cd371f8e0d9215cc2b90643141469b41ab814606ac5d042c988320cac7c0929f0eca0b2407883bf21e6082c19087f687131d64713899d101632dc195925b174e01948b841eb8bb207ac578435b9aea328c579873d20de4ba2143cda70fed097e40985d9190a097c1df8d2e84bf41ac2ec8c8522b20a1a0f5cda703d500f63b48ab71c2e00f412f881700e201cc1ad8d5084eb142431a882904ea0ca43fb825f070f41ac2ff8e8284df0ca4105826e85d32c3c4e14275930614241c485ff00a220a41c689ab0c6a01c419489810fee097c1c382750ede3d841748d5f0b66128c08a8ef9018e442c0b3454799c63fa2174c32906b609bc17480890916151c3ef899e84eb142431a838d1052260c4d589810bfe20f44078fdb06b609d21c4c9831356142431a8071105210641c485a78b4e204a1bec329199233e46d3837c9307142431a907c8b5b0eb44ed4279895216b213ac05104f209d411d8cea8a1320a4194838d1c3235341b0835f01e201d410a89aa84f3014413c43878c5a20a4194838d1ac201444c084191c3214242d98d5f1b9a128c08a8533070e08ec279450986523a7425a826f0a1202224c0c82906520e341b0897b9026205c4bac0f10b4f2cfc41e426f846e09bc7bc42e98652169c2518b1f1df208dc137c38704de06dc1748460905340446b08a6a8cc3107c6994527a4f61afa219c64911650fee219852687470e8c03683fa850f17642ff85050596386410a8365050e0c22165c77b12dd0a1e6ba85ff0b0e17641438c4109da20a44ba86610596202c4bd466194ca09c406486611aea38749508a0d13921b84507482981123864697428789da0a1a184ca83106e298a143c8250e7a0c244558829050e25d24bdc5ff1c762ffc2d788171c2e03241f8900304e2141c64090d490531cf4414882523be22ac4bac0bf17f525be03a8cb70b5e063440b43c78fe20f1c2f84961961e250a469c49f189918a6314885111a5250e3168819107a2cdc27ac80f10260b2c2998601158e4c0211cc0f10ad6321c25784a700ea022411c84f482131a3c08447198d264f0424180710e32146a4a0cc590b7524f63fa869f0d3a3832397c50d0e5d24ee0118533036a3282499c15911de352c0b048ef8a2a1a74394455f8d3631ba269c4d30abd0e6e9a2802c85371fd434e816107d90a563db850d0536008c29981b50529083610682390735157e2af8b868f6f1a5c3db88ee9257190c299492392461ca2493c72927fa248e2868074923f210442a88d49237176c2c68cb71c5d18e640e8c110cdd0a5600982950c71054e0a9860092331f04a1349078a2614ca481c68f16fd23ee286853291df144c39448e782b2008a46bcfc917d900b601b802c86e7280c0ba8a14805b176446b834b188e1a4c8b985bf0c8645746bc85d911ae0d2c623869322e616fc05e84ad013e2f243fa8e7301921c1c0b6850f005a1cf42f1837300e6151469090111d161b0463491d691cb400c1f448e384320ecc87348d582c21802110c68f169e42049e582210fc923461da921e919f4d2c6ef48cb9e5225ba460c257131d208e34c88ee8e071a3c5ee4447888e21a2327c3cf079a051c0a2870304fe2174411864f10d122de2478716916303a46704477895a143c2ec84771b1a30cc45883c117ea376a458c5d91896130c80348af902e1f0e74e85b28483177408787bd1e6a09043e181db1069229e83984a71a9e176c8398f4b0a82178c88781870426037a44ccc4b233a36f2448c3b51e6e1cfa26dcc5b0fca09847e24085857a02121b7cb5d170509262b5868f1bbe18143d586b904260924840836f28021f9426d8d98911b1a3c5c686b8910b13843008537130122061ba89410cb22f723e2c23f0f8921ae40c8867107a46f42ad485b8bf6058440b86932716400a2adc8550a3205640b0869309061ae468e85410a65146630084e10c6618c42418519262a01d42ad830f01810d5e8508c950d26058419882dd018e1c541ab885b1a451c561988c9521421c5493f8a9309e6482c27084c7096d219e7ff881110b718c480148558d2a327a420c69318c1) (q (ReplayFast.packedGroup 6 0x6d4363883d0eb2008c00785db0c8e1b1c40e8783016a2084118842910162192007c0170a0e06d4363883d0eb2008c1e18d3510e6099412b8821103a4dd4214878310fa0fc4801880b0a3a07fc08380a904ea0dec1c583850782099c31c87e50c1e15c429d86750b66508476180c91c36003c1a6820510a2217444588690296155425d41b5836a176c132882108520a7c64a8dbd14ee0a74845429f8046099413a41b584ca008c69a8821103a10a413a8c95053e0ae40da86630a920afc379858726461f8c22442bf944226cc4608bed18920734464860b1e990ae619883ef03ea358c9bc80938126198a14fc02304ca2074410842904ea065c99286f3214d09d68f186f30e1d09963238022849f32540cb8699089a113c08a902b0b85008e3b280170c5a064c32c84f3004618b43638297107a151c3ac850d2009056e3388bcd0c51008e00b862d0326195432c8643004616bc2d985b71b9a11cc0b988e7107a05a459f841b07b640043fb815b02c2340486091e88047005c31681930c86008c2ed8dab01da05a480184a301c60f8444c91e88047005c31681930c86208421484f30caa20e40b980230b5616dc127826523c5093e1988c950792418c127848b116109963798b7b13e9064e0c986010a66176c41c926884bf20e45f58a9a83ff1a74285872883e3143401181ed9266057c67141d18b66129c35880e90fed06a62d98dcd0045068e3c191928327376429941398c86479209bc5af107204dc0c6841b1f2608d209bd29f157e01bc11a412b907205ca00dc18d030a05cc2d94017802e386431a907d0035049e13281368037005c70c8635057e0e1c00b8e190bfe005c00d8127032609d4439841907e204e40958a27002e386431a82bf0de6292a095c42904f2468c89b8431205a26c409585d317e5064e1948421083237c469b8fc70fee04540d180c6827311b45879384824f005c20c8e1904ea18d415f851d07e201f43b291a30de644fa03ec87308d611b49c28ec3039a072c15189b0807b29742188a128037006c83580171c3218d415f841904ea0fc401e8a950dde01e68bc8a12807b11b40e9846d0dde508200dc01708322f9c1f8801b0bee01f200dc01b002e386420c8be70c6a0fc428685330c86208403e401b802e10645f383f100363004174401b84ea005c20c8e190c6a0afc5f3803d0ede117428e8421083e0fc4027807922b20a7c00d85b308ae05cc251893b0a661f3c8b884f311c20c3454f407990e62f9c03c807d9802270a03cd1e9103e193488e846b08da072c151404f80f216ba01ec16d03a2250a00dc353050d005e00b803d133a064c07785df0036143c0278cb70c6a201c2d8849f077a01f428b8d668037064c00b8127007a03bc1b285df1a9a2674027862d196e18dc31a883d041e16c400d849f256a031c26681670b7a06a409c4193807a2674027880703260064027803d032626744038e270c6e18b418480168327013c55b8cb7002e064c01e804f133a201c7138017064202220f5c5050fed013e01e8817253e07fc3ac80f1009e0ca41b083b3050506ae28b8730809f00f494f881703fe0ae400b403d802e00f48358b43009e03bc2ef81271ef606ac65b820f0b62127c3fb81eb0d4106ae09380ef03da205c3ea877a809f00f45a1906b002e013c19481ab196e18d416287f6809f013c01e8b4320d6005c0f88cb7032714140c9406580ca143a0f8c8170b6612a424f877b1a9e064a027c03d168641ac00b81ab196e18d42d485a5009e07c4531404fa0d64bec0278df283e3143c6d391590fee0224195806511a506ae01e8b4320d6005c409881703e2097a032c51b0aca159c9a3403d802e1fe4032811b01de35342ef812717763dec01e8557035618b465b820f0b62127c10492b515e22c3c04191b6841310a47a28be6835741f4032c01700ca00f40d5862d196e17642d8849f1a9e0d940c9820f022a2b842df80c7098e06d433141ab80ca390400b4173804629f4300406584ea005c07885ff00ea019497d897b0b52013c0b981ab065218b42ec80c90ff21fdc17c827913861a240e685d50c862eca0b9c5d91be5019600b803d12f6181c31681730356315413a806517ce08244988a591386281450b8a5318920c7c32486450fe636e42c882c991260daa104c2790357369c3d640659c9a03c42ff80750bb20cac2f980651922022426184ed0b02004c68785ba82e7005c0b682db0bb2132c6d3894082d34a9459f8816814f25840b640978b4e3e0203cc4b5093216aa00bc0a7156e0de40538cb702d2267455b86350c6e20f400b80ef0cc2014c83985db096614440868baa80370cac68482910cbe01e404b801b0a2e151a00bc169133a029c41e8cb70ece389c31b862d0412005c1948365191a34dc15d8115018e05cc0d1c4cd02ce170c04881a282e70ca403c86ad02e6151a00bc0a702d2082431b899d107a2adc65b862d0c0e09d40d5819317ce0c546a78511032a0b245878873144e270c5028a53142e312400b822f0c8a15dc45942c98f460e9a104c169014e32dc3b38e2701121a7458880a702d232dc2d28d35133a20f455b862d0c0e0e241048be705922c3c9c286708a231a746718d451f9e1444145801282d3029c55b816906f341ac7414169814e2adc65b816901de19842244169814e2adc65b816925f6) (ReplayFast.packedGroup 6 0x256007836f0036025400740a784e2032c0538d3881971a443af881707e2400c25785b30192149a053c6910ebe143c65b8635052218fc9768c07094e145a04ac7730a1e2e0c25384cf0a36208a041c0e916e1006e007801701061da404a801b095a38cc71c88af0c0e054487081fb033631244d8401b812a029c041801b0196030c00b800f0c8e1da42838dc904f235043488553096e312c5b889b1062a03a462484a70c0e00aa065c01b0186005c00d80950c5a003c0418769102e32cc40780cb0c8619642798655233e338c2c2869104221f92065c6010a6606149094095801e020c3b48017012a2d447198e390fea0d2c2ff8d79129a25ca04ac01b012a030e51386e914a50256007808301861da4323881d012a1e0c0658136812b02540618647003620743749324812b030c323800f0036020c0538769143e17447b6881d04ae03dc6d28783066232545b886931dae22644dd81c9012a10144c4411386360c7207bca5323922082068c2ab060d030e053800f01061da400b85070c5a205c1f89003095e16cc064834d03f22b72053c01713e2029c4ef8dc9014e003c04180170ed2006c316881707e2030c25687c31c71030e4f889df086230044d68bcf0c86180429985db1cde42c40d884b70b79029e00780170036029c4f8864718e620744ee8d8b264d029e00b801b13d21ba406889e08037005c007803701061da44be8e5903f2029c061801b178a1a3c50b8647103a1e0c36986d11b06136a061c00f0ed20dba053c00f01061da438b897d002e27c405389df08622c3c00dc7691cb225f4347862d102e3bdc163801b030a25bc4b287a30c0216d445e86d8814f003c01b80171b36400c40b8cb70c6e168c2d4858d01ee0eec21f4083801e05b441e88571cf2020c21880a681072844509878719162074316864309e9013e2168e86804f20dc64787ab16961cf4455830d26d1003e007804f0106009a03fc0bf0556077c3d24027801e013c013812d14c5009e0078593002e143c13880270a0e01fc0278c55141a290c48e8a95017f0fcc18c8a8f0fe62f141a38c27079a16442f681450bd60764624884d10f64a3203fc04f002e141c013800f010609c462a8b7707ae09c41f9895d0632143c2c987f302762f141a385910b1e07f44a3884d10f601fc45480c907e637ac622846d085a21b42ba86450ce6070c30385c50b5d020e0528a6280ff072c12c404f801e036c0274071909e1a32027c017001e09c403f8027141a0fcc027869728322a543fb8071018602fc578815b180226e203fc00f01b6013c00b8027001e01fc287858f0b220294283811304e101fe0278017004e003ca0c8697014a1bfc28382710a1e164c3fb8071015202fc0618af102b634d4634807f0105056e26c8ad31cdd01fe09d8b771d5e1fcc33f8963109e21d4451807f0dee281a041cc691db6020a038cab10d2e1ed428781f3215e3f3c39880710ac6145a03fc3f3050a0d1c4b38b8b1d11013e36180170a0e009c00782710a1e164c06d8c6902b6013c48e8a0d152a29144fd8a4707e6064c4e8816904a61fb4097807e832727ec28385d1143a0754578416987e606641d18c7f1b7215cc1a38af9015610f20adc027002e003c06d8c690a0e09c441b8b190f562e8c5a58e2d08b60fc465980691e121b2c25985851cee393481d41138dde164c041404f8b26143c027827081b7021468d82bd01d220d426890190b85013e2838c69009e163c2c886ef01072ddc5098a0100f24be40368d25056d013e5bb87f31afa19fc50889ff17b20fcc0368d25184e052415b4027801e009c2ff85d91aea400c579804f0d8e044c6c788251caa16ec2618722809f17fc8018d750bb2264428782cb0a360d6c083849f09861faa013c00f13223a0a007c00f0106013c5258017022246444f88a1707e60d1c0648bc503fa04ec0b687cb21c2094c49885d90b5e18b406d80270752430a027c00f0106013c3238821103a35045ba913f0f060f5c265903f0da104fe2f68c26809f04fc0078083009d04ae01889e8809f13cc321862d1ce6127c2ec85af009e20846a0842917be0e3c0958df10b72418c458413f801e18b42ec85af0106005c30090b10d9220e2095cab101d214544694083801e1fe4095808302b6181c09f8c4882b704ac00785ff2006176473985af02d2127c07383e1159d04fe52586431506068209bc821103a10a43c1887c825704ac323800f0bfe400c2ec8017161e20742148783027e21940ad8136827f17fc80185d9002e064c1988c9507ce07d411a806f027e1a846328bf4827f04fc57841938bfe47a48f287ad15e23cac34c80a3153504ae00780d1802e18b4068815b0bb239cc09585ae82b7177c21a85af200603b40b440d18c5a1b1c41e8759102e07c4801400f802e003c0da89f12322044450b8a4b02da289c1f985d1068e2f1409d8027144e174449889f10b261fe431682310326270c32181cd01a2056a0dac00f036a07fc6e48a0683ff003c0da8dc91f6106d60078231002e06d472b8a06836b005c007862d032606d40ff86430cb208c45ba8205136108c63168e6f1b56373425a42058ba218b40e682eb1426338c3ac881707e202520ffc4f30c8618b402785b70b6a467c410881d08521e0c5f041b5802e003c3168ef10325003e00787648047325434d824e801f))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc142429d80460a747008596853b211c07c876c850b099424e939884eb003c40f9241086e008c4fb425f8022003c0338097232504d6361864d0c96190c00887cb001e206c12f850704ea0a1405f89eb05aa0b64112927313fe26f409a8a10850b206c3c1864d0c96190c3cd895f050a008c14e904f1c0207ec2cb429d908e045c74f8bdd0d360452142c8a510ea19f43e586f30dea06c40e581cd0cd203dc4fa83a9135d03de76780f7062e22ea13aca2f0cfa1e6c431888302ba09d45049115209e43ba13ac02302bb278c0ae89f701f20c5c42387f302362b5a12fc011001e019c007809704be0e64808826587521bcc4fa425f801e025c3c18265049e1bcc74f825f13e9099600780970de63a7c503825f9a9e149468b424f9b120abc07c811b108d08ae09d87410fe2044c24a824e81ef3b3c06c8122812f456419484e30fed019e8ac828908322cfc0ac8eb680b33d843b8866c802b18c447d4011907a0044115801514c500ce9588066802b004441e822b002205b40078059002a320c0198a0d16ca279c6418a0d0d2e322c04b833103ee13cc14b87b901ed07de09a81f71371025e5c489fa80671bbc019401580221a5c3c18015012d08b674c8dff1d75025e019816d0f06004441e86ef13f631cc04b89e71f0a088c0e18e82813323d448240979e4618cc3188e191a150166007886e8067004434b816d0066320c5098c95239500ce008878300b200ca031c8ef1ccd016634b801480671e0c52380110066088c0e18e14806739445008fd7002205b49fd8f8516ca27b200acb4f0505004600a816d002244b441e8c8300660b6c12a86e3141d00ce52a8a4f1426337c12a401594c6004602c8033002205b400a87872326026437c8c1a802b00cc008883d02da44dc00a8a1080b300cc008883d02da00f45098015961e208432184f50c6218cc03a8b1d0b1a00540fd4033802200cc0b680590dde291202cc78719064352019c16d14aa00f4410881f0aba190c452879b148e0c2c26585bb0bba26fc0e983af0dea06c2008c83d00223ffc01988112006150438b4033907a00440198fff0c0e05b40078b1d00c618cc04b85c90b12141c2cc816d0ca201643c886470aa22fb4338822d0cdd01662c4816d14aa27b43238efd0a560cc402c4097a3b2322a008c83d001e025c12c8010812f003c661801108320cac04b854500ea3f748ac87f700361a6407040118506004443741978fb20ea48f7401182da097c5238a4500222fb468f86430852065a12fd09b0dde094c494830b0de60ea41d089be84b3106440842559ffe219c3198b1c812f106404b424f8fe60d04357423586320fcc74a8bc48467162430a8e3684631944108cee30d5508168c981ff9c260daa0fec64323d107d61cc8a0483e7297401e922c83b33f5c50089d71f46293a0e7d31104324d3c0c68809163a073a0ccc1991041075620c934e83a3285c19d8e1121ba27c20e4c6f90465070e26586d4836b37dc53141b188de3dbc23641658d2e08fc0b28f6a83374764920419991e6320a0c9c4890d410256195809482d32e244fb415b8f0623ba0a8cd4f0f0905161cc8ca88283112c516413f8b12126c73d41379522248a07bc44d16a902fe35a87a081331a3c46c8bb705ee1f1204ac33508f9016652e89291fae280440f831712be0aac62f885c8057086c419401ba4f203d475b4011948a292c5238bc313f5003e00d800f005612b401b80590022005e3af869101310046007801b0056016401b8011002e09c4283802d069638ec0648cb70eea11dc6348db300ff283c03cc6eb139101666a18c7d0ed232dc1638e38805701644aa8017003600440158f73001e1d7c3da816b0a1e2ac406d80f7225218d428b856321010166007802b0d221d7c00d80a50022005c138850f0a0e164c4948a1306320fcc1a3834503f223e456284af00b2293c3fb80e900f201fc50040598a1e1ed40b5872b0a2e09ec2b28059079900ae01589550129029e21580be812b006c015800f012a029c2a78a4e814f20dc6a18c7d1dba32dc31a82c70586161456287e709aa1ecc39e80130fba3b2a04ac01700360044138850f0a0e003c2c987750ed232dc509831907e60d1c04a80c903a100ae015800f0d1e004400b801b04e2143c28385930fee0c5405380db0dee24445038a2113ea0fcc0978d35123650d2097c42b07e605a40cc83a30b22163c2b9812f087903de007868f002e006c1388507102e0fc41a281f90d75029e007868f00361fdc18a802b0022005c138850f0a0e164c06d8095106e009c32b40959252284c52a8a2300f228041f985d102d20e8c09f8da48057003c3ba8cb70e661a3c0088017003609c428785070b261fdc18a802b01b61bdc4888a07144227d41f9842b1cee123c1d184fb0c1614c2015c00f0d1e006c3fb83150eea32dc3b486c30022005c13885070d46284c97c8e77094e39248bc8a0124e60f3477088ff04aa0a92008c00f012a00443af8bd28023029c007801b132202540168e79002e141c0088cb70c6e18d4405899104e20d2c2ec8d7506b62bcc18a861f04bd00460078037095a005c00d82710a0e205c0158e310b66107418b85df0022032e7c98beb1161029e00780951cf2201c71d4095801e005c00d8507014e006c04a89910196025400d89910dd20502065c653143d) (ReplayFast.packedGroup 6 0x347431985328457004400287690a32045c0f48d8d0fee1a4c16e920b07ba055c3e784070fca0c3c63580750c62205a0f4cd8d0662325434982dd02c207a446a84f3089a419a0f4c25510161c520aec011000a045c007815d2342073e58882dd060636343b485c30b7e17840e784dd08221b041aa821b0cda205a0aec4190e29045e3c2870301d2196408b8b16829b126425a40bd8176001400881e9126228141cc815d017a27c4115814d142d08ae5298a051556060612a87690ab62154279885b0302205c93f86330c621fd468e418187e2202c47f81731b4102f60ae8a050732001405e8a0500221da42798209142e46dc6548bf904324084186822301f209cc0c0805109d6137c2e04209865610647c085fb24fd02f65028011000a1da40ff8a17236e2f9c18f8b790432215428c8693028602f480a83ce83ff00440028769065610647c0855b0c0e18cc3188075043632941af874d077e123c58286be82bb281400880050ed2003c72c868f0e2e07e40ae89f111fe0fc440b86330c6234740f78375172d07a60f481ff0a0e47a4326864b0132001405d80110ed2075c4fe8793232621ac37589c683af10dc7678bd1103e27a43cd83171dc201b415588bb12fe075c1c841ff83d247a40f4864b000a02ec00887690d461f2c3fc81ff13fa1e4c5729193085218f4104832b1f021eec46e827b0c6618c4388807505421d520ffc64d0c9610dc1cc8bd11d9e207c2ae870512421e6c45281ff0fe224fc45d8ff7039a06c20ffc79b12423b3c1cc864d0c9631fc3f98845063e44747c086070c6618c42cd8599092601d424881f7054226220f4c011000a1da472c868f0e2e07fc3c2890303d2314c06286430cb213cc6da8d4111c2509c42d9204818b39640f4868f0ed214cc27086330c62031468e888c83ff00443b4815d8ad603361978784817700140078a35019a27dc05d843707321fbc85681ff103d03360078a35000a033451691a7222231e42148643192a363434982dd1afe0d5c46a40cd801e004472c868f03f22c444f18bc51b36282205dc00f146a00144fb843722222dec7b6881f165e190c3c1879b10c61e1474f88831a9e0572033c6070c6618c42cc859b00ea0a840664005801e001451a85c91496296433e801100ce162430485c7027e1fcc2cc84950b92182452581a11aa6289c49887cb01760ea450289c3006a073446680b883ef072c0bd80b908e211b446482d310d1019e0028a4b0342001403389f10a0e003c51a822b149600440fb85c91d7e24c43f886f3144e0ea44e181cd186a0e845e688da83ef292c52c867d0fe607dc50280bb1aa5019e0028067149600442d68399140a02ec0d04067800a292c0d08011001e00145258d530de602ec5138a0500ce132c1d48a1717f22e3c07c8223108e196475c422d8fe60c9c2ce422b800a292c0d08643000a0044007822b0176025c01190e08457190c0078005146a292c11589f10de6289c26583a90b8614d44e1422b940a0e64321800f0022019c50b8bf901f2345c35341f7862e0c7c4f88067142d02562cd804b82e23a62002c095000a2074007865116ea012c5158a450c1217242c48799045a166a025c0950ca2001400887cb001e012c51785890c12252c4a7404b84ae207400887cb131e1e64464804b070203de30485c90b8e1cb2025cc7916f600443e5800f145a27dc02580f7039a26d48278e01089103de12b898f119220743cc8675179a1bcc2be409581ee00148a4800501ee003c16b91e9233e07dc198836918f2208440e82571eda2484214879910c622cc441809513d2093c7f98fe3137503de002822b23c62dd441080f7141908ae002822b04be2dd4002800f10422074214878304ca0a742798247059a1b2c7cd8dc484cb0ca404b87f7059a13ca12fcee70022003c4108b7b103a095c6a08f6d12121e64033886311663a8c441824f04ca26ba127c229186d08ae002800f16f627dc0078b751042282407bc42907910016323800480971f6470091ee801308fc8384005800a193432580110f96003c0048507026a172407b822b2646290c4f3881f168a10a489f886d066221647f9857f0dd63f8c02589b928424e4a115c00f00221f2c00280090a0e192c326813501ee315412781f7103e1b7c21c886d08521724490919713d20cc401987bb04562622127c50701ee193440d81f70f261e6c4af824e81ef03dc854419397a227ea07bcc5501ee207c36f91c8826b28ac090c6df14590026002864d0c9600443e5800f026a048400481931906207c50684290129064e325864d000a003c09a80110f960484004881f085210c404a83d68013207c8ed8439086e472410489fb04f60022090cc550c9a190c991881b01ee0ca43fb81f70f261e6c4af824f075e0eb44dd91dd021e04840c985c2849f22947f98a710dea3d5c8e181b081ef03dc0fbc6df149903de40d864d0c961e4c3cd895f13fa21d445283990dea06c40e581cd0cd203da09aca2f145a2a8c5c489f715ca10a42188095141100163268643001e04d4522824f0a0e0014641881f141a10dc01189fa800b28ac4f3864d0c96190c40d879b044a26e400281f7209e493a002c5c913ce00cc48e89fb27ce0aac45d80050685093e007801100ce025c506913f13f60e64127916c826b190c007813504be09d4641829d103e)) (q (ReplayFast.packedGroup 6 0x44002802b0d8604dc3ac865d16ea320c3218783002a23bc319863100ea34ec08a83dd1e1e3fca059c1690022001401581370166141c03189e9141e0fcc0cc40638eb21e8c03140b38022001401581370eb21f2c5d88a0f03020eb41d789d3137602cc59b86310eb200520c0c6ff16ea320c5978cfb0c8602fc00a82d50c6234ec23781cd137602cc39f4015802a385a0b4c011000a00ac09b800f1456282409088e9176207ea09bc75903da04dc0a6c63103e104de232833120060fa41f6844f0522004c03a85130c66239a036c0150c02019e31980748057001400887cb001e00ac8f790b50062019c2e4806c80cf003c0158117216a10dc03341178b9227da033c005001e00ac0088067216904461f8927e8057001401580c58552292a025c1cb07ee11b2015c0050dfe00443e5800f0056012c08b8be700da141c634809923263db459780c50f3e22cc32e888f022208d43f989dd12a60daa093c64b0c9a218c0408883115a06c40e686691ce2166a08bc0050022012c03391c9086e1b7c4fd40678eb2207c41087830c8623bc05a88d50c6618c403a892720060a4414d404b8056004400286ff0f961b0c0258be718d2141c8c98f6d0d5633fc16a89f324e62772025c00500221d643d186970e52143447781ed005e02d4493810720060fa4598863311a900ae00880050096350400780110f9600ac002804b00da2f9c37f80c50cba464c3ac8643168a15ec033878311de353c325864d10d2229400a8e191c2e181c31980750542045c4fd89090dc2271c10a8a670542094c10a81b10e9a126c0e241178c9a192c5a28869114a0e644a2830708de073415741118cf61b140a289fa80cf21dc19e87ef0fe20c7c193832513f624244228495002a45d470b8067045903ee3f88bd7006903164fe8a0f07320c7c63a864d042101b64fb8a2d086e0e64504924118ea252454c8cfb0ab20abc434806c80971d640f684191f0230b431986311ec900ae00880050eb21e8c34b87b71da223bc395850d1a9e386470b86330bf217f409b8927051e0aec145845d06ca004c0709173031206f2002c005001e00ac02587d923de42d427485c9022d012e062802b002200143b4800f009603ec51a8a590c1216242cd85990192123c38b8a5315ce04449888aaa81f7012c0158011000a1da400780bd0c1216242cc88b704f102f66e48a088097012c05e8a530056003c51a86090b12296449880c506620f0c00880050ed22b9c2cd85990f12032424780fb13e2172c18d81130a0e374c4e18033024e10a47f18aaa824f11b423581bf024d044e2c485ef012a13fc0898888824f24c4322812713b60c0417e8342824f043c17d83b7024e1b0207dc1d5155502f6015800f009602f451a404b878600ac07d814d009629340aec6090c8e0b7c3288887012b162404a404b8c12191c40e82570f321944459825b110e012a0a6c0c506621e1400240fb8056003c07d81179546322a07dc02b0c8e03141988011000a1da4007868f0e2e2c3c40e84290f063cf411040c58056003c06290b5019b172405d40c5805600440028769001e03142fb8a3514b2281450b85890c120c7c5738a53116e1662062c02b018a296463989fe818b001401580110ed21a8c00780c5146a28142c480bd0c1231fc52985990b361a0c573848f01923b3c18a831713e210647c09021194a19940c389db028618ec2fa851d09fe1bb400540c58056003c05d8351017b162400880050ed21c5c2478bbe817731cc4fb402b800a003c01587d923de13a405d83d1112207a40fd8bae8177003c01590b500561724002800f00561f648f784e900b32a8c0b4402b8056296402c80bb142244dc410815d0c8608ac0fd40bb80b20014008811703d101660158a5900221f2c8ed89ff261201645089193165e3db418f8cff055e21a405f894500db073402fc8a503610166015801114b2003c8ed89ff000a0164526805f13d60c5c0c0894513a9017e0158011001e28bc002876903fe0824279405993fe1da43c28289020e27ac0c0888c8057001400880590cf21a0c015805f022e2c445298a0f03f6465c59b822a80bf00ac72280588057016434187ef0fda0014008802b17ce017c5028a53073201b432c88e102c5017e01580590d0602ec002801100be464c6a0870b0c8601b44f48d3f07e6283a036c7690e2e1e144818c530189017e5f3868b0d061fbc33c80110ed22de45359193165e1e6c38580cd13fa248469f8a0f1eda0a9c07d93a28057016434187ed0176004400287690056141c0368a5300be27c2036c00500221da405d80590fda00ac28380990d161a0c3f780bd23d227f44f491c91eda192c771806d05560d0a05ec0110f0a017c0838ea317023a7a02fc7ed0ed2396438b81f9091e017c75a402b9f02181c31986310056166a02cc0bb000a004405e8247022e07a450b805913e20444870822b07e613cc742830d0476270c5e283b719b101661238005017a004408b81e9142e294c6c6893101761da40078329039e0164588873f0c8613cc2d689db05ba270c16781cd1892181c40b867507e225442368301085210bc49c838b1166088c3ca854c80b301643b4934f26224084405814c805700ac03a4247817a0014008811702ba07a48cf8643045607ec03f422b802200143b4822b0fea03a435c84a50906) (q (ReplayFast.packedGroup 6 0x1b8c5094011949e283c8da81450096004201ac063000a143c00685890052005420c832b186231f4536859b019232941968aa904321994054811b0fee050c33c85890b3600943c4803500cb280437189fc806b00d47f08a54806b31fc2f885f50fe6191427f8035108a21b443f83fb044e3ef2031c00d0052005472180050a1e16242cc848f0f0a353c41180650ee614dc07e8816809f0cb46db828c801b001400a800f13ee0e640278a2d14d220dc3b48063001a282481092ba809f001400789f70d1e390c5048ca917f2088c07c81310b861b6c3e0873c80230c7c6dc8c7f0fe600441fa804f0292051c4b383c504061ce41fe404f8bea1c341ea4029800a143c3048015000a181c6a1800f145e29a400780050a1e27dc1cc860b0c0e350c51889150d86390c5049177063e32a46dc80290bca17ac2f483cb05020f52014c0050a1e0c7c6dc839918fe00441fa898b12ce225c1ea827f039100560028015014a00a41948ab114c500a60028015014a1bfc287800f009e00a448e8a47145627ec54a8a0d0b1218241cc831f04b61fcc0ef859916721e24277807b08f207840384029809e001400a800f017202bc00280a51c5600142878589014a16643c4859b15c61bfc05e80cd09de00a433d80c480530e6424a8589141e05145fc842b0096147c00880ab07ea00a2066ca131ade293a05ec0050a1e162460980a50f6a1bbc05e40c58b12166424a859b15c604fc3f9831f01f62224462817101e502f65098a23028a088c0e140b9809e001400a850f001e1824057c9f714121b7c51681450f6a1a5c5c2407b8fde11ec164404f800a00540528b6514c500ae052886e802b00140078015005604b4194833d0a1e092c03d8a471456291450686090b12166402787f3010a3152027c609064e0c8c19284fb09fe013a03dc07b0dde295203dc86f0a1e162433e87f315c60cf4125832921a6147c19386090f120c8c27f84fd108a22cc13f87110f161e5c0428a4e80570ca4002800f08321144050847c802b0014287800f005620dc0578015152a283451589fb0b120e6418f87f318aa1eac0b14015800a00ac41b80af1ec2181c287800f002a28bc4ff8a110b12304c18f8a210fe619e42018c54802b001441b8f610c0e0cf403d80050a1e1624609867d106e1f2c00a87f30172147c09f85990b3e0c9c3a0849501a61a9442281cb05c102e628785890b3e19f43f983270b3212541928849119a0c8c27e813f182603dc32180b9105a072c3c18176802b1624609867d121a27cc00a859a815f3d8420c832b04b22cfc88781870cc901ee002800f13ee018c504814504461bcc36f8a191e1228b2031c3b1000900ae002850f001e00ac48e8a47145629144fd85890c120e642cd8c7f0b321e242778063152a28340258b3903be0c7c5738db90022211442183f511661d14101878b04fe1c4a031c50f0c120e642c4859b0192291420c832b194a19940a185f51d3213ec27f86431f86079c7a2842903be013e37b800a8057003c002850f067a1bbc4948a3114aa28042c486090cfa096c609801598fe3b3c3f9813f0b3203ec24a88cd109a02e443d936a80230c7c0278959079e05247294005805603140088005001e00548f783d1006207ec5d78d8b07a23fca00ac02b018a005400880050eb2003c0318a350b1218242cc848f00f602b634886b880f728d44f88dd313861624304859904b6033c3c48931149613c40b78bc5142e01ec2c48599092a3abc4cb809480f7190c0118f57239a294a031c00f018a005400880050eb21bfc3e580630d22191c587881d08521e0c688807b02d202f203dc33100f62392031cdc90f961bfc0748a2b024223a437a89cc8057031400a80050022003c0668a350b12182403185ad075e2dbc4e18a4b182600aa031c0c5065200145b88015001e033451a8609216a16242cc825b12620cf400286ff0022292c2788d71092a018c50b851f015e17bc74c866f0a96140c0568ec4815f18242c48599092a35c4609878904b624c43e58645006207dc529867b0fe6232c0578875119234aa031c0cd1496018c00241278c8e16247c38136819b0314194800f019a1f648f783d1076a043c70084aa819b031400a8011000a1d6437f87cb001e19440a6833d0c8e2c3c6e4842914123e043038c491e0e26d2062c005018a0054008800f024e001400a80110dfe1f2c00780cd017605a6328814d8b12191c3048137929e37240ae4127946a42d42c486090b32123c48040e98ca21624323860902ba253a062c0150022001400780c50dfe1f2c323806d16f6045a036c0bb23c616244a586091f0e253a031cb65034100560088005002a018c5b881370d221d64074851522de3842031c00f002200143ac801500c60cec09381fb1c22215410b93490d221ae425093811a3a055c036864316ea074450241278a0e31a45f3800500221f2c0078a1713e62ebc4868a091dde0db41118067141e25141178b7b0167192c3268953024d019e3d1907480c700440028759029a0014008875903da400c55f806300ce2cc414b829b216d019e80183eb0522019c40b40638eb207b4801806d09c20a4428a8814802b001400a80c480573d5c5134015802200140158137002a10c489f806307ad00560088005005604dc37f80b3002a197454c857b111e08d412e40158166) (ReplayFast.packedGroup 6 0x31cc6e48b0f1916280c50a84290f060cc411f8e9f0abe0ab2074cf91149102e632880b881a702a47c880c48173257c60e898e815302a44f889e701421bcc4f089dd1f922dea054c9e70dde00144f889e7120a27bc4f686f50de627144f088e9047e3fbc4f58e23003e3c4c0cf844317de244c4ef817f07e22174054827b0d5902a63888f6d12bd028600280a9146628ac4f180a1150e28c2054c0a913ce001406940a9800a02e405080a90dde47145d640b9800a028484f40a9800a27bc77a89ec8143001405489e3146628ac0588a091a0a3ac448a80a1014a28d448988a112ee3db44c389f7087222cc7c681408153001492f80a901723c3406ac005019b1bcc51240b98de62782054c005017228cc51589e3122a02840528a351d62244c68288a112ee3db44c389f7087202a44b588b316a628b205cc00501720334069d25d1491033605c80cd1e1a001413140cd817203345428031003d033600280b909ae24b4062825307520e844e040c5800a3cb205ec01f153902e600289ef13ce2a7400f86df025502be2878613015b029422140ab82b234340f640a98f461a5c36884c51ccd029e0588a088143001451984090cb50256299851511a9021632587991039014e34b80530996196429c407b892e1682035c2f31d1a3e52032cd571039018e303860080a715bc68b839f01463d3c01ac51509c100ae27989070c02057c00940278b2e2832007c515090e1232006ca310b9a288a005cbed27e6190c27c4005804e0014006800b001e47bc01580338b9229a2015c00b001e1f6427480268017002c0138005001b31f46a18191001a143c007863b076232ca00bc6e91431002e00280270a1e00cc2c486090b32123c03180050a1e00cc2c4802b0016461c371800d000a09c4283850f00661824005802b0b12461c277801704b6033c3c48dd3160629344dd8db90fe61a2c424886d059e1cf40294017801a001413885070a1e00cc2c486090b32123c0058027002e096c06780350dc6293402689fc806b28040268a548067003c0058a688057003400282710a0e002c013850f10320c543f8831706320c6c01a803304b6374c3048ae30f120cfc2cc848f0056019403d84ef00d60b3c17f846b08521b8c52689bb11f2043c7f18e8d084d01ee0138a5500c71d7c056402b800a0034138850f001600d43c48ae30c12374c18c86ff0226190c01580630dc6014c4dd40638c861bfc4df80538482060a015c00b001a00141388035062e01ec500400b804e00143478ba5000a036c002850f001a09c4283802b15c608cc2c480270d46096c3048789019e1664247806300a628044ff84ef00f636e43f9868b108a210c459874505fe1e2c37b87d10af2002a03dc0050a1e003413885070c1213bc2c4859904b6033c3c48ae30466206418a87ef18d20c6418d85cb022601ac17f878b08e211ac33584290fa21eec39d87a880d70d0c13e8f6880a7096c067804d00a5018e013875f0e2d014e12d8a5501aa1bdc1d48a20809b0c5c3c486091ba62b8c2c48db918fe2114424887f111203fc44f8ea9009a0252015c00501b6003c0068005004e014c0158a2e80a7009c002800f0ebe1ed40b58e7d21d61c5a015c27113ee0c5c51889150a0e1a3c287812f14121fdc5c184cf09a21bdc74f8a1909421c643f540278056009c531812d000900ae00280db004f0034002800f004e014c2e4802a80a7029453180a50a1e014c2c4886e80a71ed405282710a1e00ac2838053148e06d4583405380a61fcc18b8de880a71fbc09f813b1d5e19fc3a486a90691009e0068507000a09c4287800f004e3154029811700c6162448a8a2d14c60ec40538bae80c700140068271001e014c08b8317004e4d6a029c0050a1e0034138802700c6162462a87f300f60ec46344027804e003c0cb4027800a143c0318589001a09c403d8837097e1eac64783b1004e3b747168c69077601a478480530fe6440c2da85b91c7a1824035407b8a0e026403d8589010a29144fd8a470c12096c6e987891b7231fc2778aaf10922114436887f1ce231b2042c5890fe61a0433f813f02761d2412d407b862e38aa031c00d0a0e0014138850f001e245451789f714560c5c0978a0907622012027c32f0fed01363228432802b0cac1df88268023028c8b9865f11d50036002800f001a00443ec86f123dd0046006800f00221f648f78015001a003c8f787d9008200a62e48019945a1bac4e6401580823e0c3c24011801a003c08b801500222ebc215831f0b92003400791ef0fb217140028a2d14c6251441b89cd1ec21dc41dc804d1bda01d42a08d028023003400780150fb200445314015801e065c0064011800a003c1e9400d800a005400680110ebe0062008c005002a0034096802900220ca428780630b1218242cd85990192123c0278b110d260b7406384c102ce10840c383650d66205a038c3b304320c4c7ca90e680c70014006812d002200d60078a6880530ca4002800f08321144050890f169a1e743338aeb03ce0bb42c54011801a0ca40428004801b0054006869116c60cea006c03500c60014287800d0b1200a400a8599091e004441b8c7d1a861da4810853d1c3100462c4859b0b322b8c0088a5513fe4c245088bd9149a1e242778ca9063e077c23c889280231624571806507320044573831f0097)))) (q (q (ReplayFast.packedGroup 6 0x4fe0558465027e0642061c5c9039902060108081016748240a440818f96000c01080c30786094c35181fd045e07340c48171029a3e340ae8b451eda22cc040885310c6225444d88bf110602cc0c081cb0d062b940eb8c7903ba10a410a8b3d06621ba423a8fe308fe1664114816a81671f2c1e1815d02fe094c00180ab0c222d141e1815d02e206240c8821502ee208418b836b01662be20c8c33108ca00ac0098191089e0fa20e6c0030d461f2c30e8a9d16ae3e1c4008551056a3c344f48f5b168a12f4434805510ea14b429485990b420734945422f93c6059c48a8a2d045e2a146828f8d0812081c5a28f6d0c4221a402a88751bba0acc0e68f9883fb17241e889e302ce040e20489f71e022002061c253042e029c5da80d0814f029c0b3407f8eae240442084af020500860618021006b2aac5294021818607ec03f800302fe00d40fe8021029a06045e88cdf048e05da010c25f048e026413191c70dd200844f4426393d6476c4c3425f8c8e183440e91f91f4a249442f93250ba23e1a123c331192a428434982dd116220aa0fec4ad0bb20d2c623809f18663e4c74b86930b7e22c40fe403582521e0c40e881f0c86191c21480ab006a0f62073c62f00e900866828a4d13fa3814010824710b900fe073803e818705fc001825f0186278437489e8842f05c44ef91ab010e46b2061c00302fe097c061814d02231ba40a340c3800605fc12f80c3000605fc13180ff0222097c25784a7020609ac12f84af094e040c9ab830f00ea0d4412e4103820e1a443ab81031a3a2154671815501ce29ea088c90123d2190c32381110ef2056431786008223215442086c1020e07e410b811084c7000c0588263142e0cc45d68a850c0e1834399891f10aa21042798115089a418a131c00302fe097c058808306622dc413184af094e0994135c7330ef2333c12e4265866221549ab8115061e01d40738ea684c70cc44b6885510821b040fc82171f220442041d1ab121a1ffc103873314222104041425f895a176471d87070ef23b5471c80751a0609ac9a0425d82b218bc0b942598ef2347442a846884af1ae435e87330ef207e4667862f1cea2c4a088c16102220956317862b00e904462d9891f019213cc088834c813f176c04f8c332751047e5f4820115e63ba408f424f8062092e3d186970205091e67e885f103a207c3258446800b00144534243800a178a120c00508a508f60028eaa846b001494c41e5800a07920bac00502e908ce0028762845f00144cc422d800a1e02115c0052019089e0028fd4844300146c8421d800a3c9210ac0051e4d08460028c14841300146114203800a0e4a0ffc0051a8d07de0028d5a823f001408f41ed800a090a0f4c0051a4104ce002813283cf001484f41e1800a1df20efc00513510756002911683a3001480941cf800a47120e5c00521ad07260029198838b001485e41c3800a29820dfc005232906f60029140836b00148d941b1800a46c20d0c0052275067e00290c6833300146534191800a348a0c4c005125906060028a5682ff001441d4177800a280a0b8c00513dd05be002883e82d700144e04167800a28ca0b1c00514b505360028a508293001452f4147800a28920a2c0050c81050e0028424827700143bf412b800a2922056c00513b102160028a148007000c5318005015a279c5248085014a04aa042c005015a29244f38f91000a02b452490c50006279c0028a49149620040428607010e3c04506813b13f502160028a4914964c8c522801f103a193404240ad800a000c0a1850f0dbe29443068c57015a293a0a1c0030dbe27a4529800514a21024490891310023bac31180871e02261c4e98a0f13fa3ac47b6842908723bcc1988fe313123e7c4dd41418c561d6c0f8413f89e6144c270413b805602ac23240a19d9a34f442e4003800a0284001850f149218346aa40a18dde0282096c005025902860508003026f09c407dcf910a1d028600280030142296c3d580fb018904b63f98d77062e0dca07dc6f31b862892001c0030c36000c05480a101f604b434b875d160d04b65438a450dee235c50e40fb800a427400140d38e963d7a066c44107c62082001c0cd0eca033452e80d3014203a400140cd800a034c05480a1019a292452390c50ffe2eb4399801f010e03ec50640cd800a034c05480cd14b610244008607010e1ffc50987330226007a090c7b711710336002800301a602a405080cd107603a4090812b0d2e1e8c0818d0d0c5e14fc015412b803e2a12090c0a923562a8447480ff97ce02644c340cd800a000c06980a101d20332068c005142a44ec18c83f319062dd49398aed05aa263445280d08007001406980a901fe296c0018409150a2004399801f0c0e044e017802a81ff0014054883b018a2a1407ec733003e1a5c3d182e481f71a5c3d1802f124e03ce317802a81d31eb454184cb15e20e7411e84f2810b001452487ff081e1ff43118621123a021466e885f043a4ee2069c005015203a400280d301e6297c52e8043003e00146678a5e81e7001407980d30152028405880fb1076333c01d87330d2e1e8c3f080f71e861ca207dceb108b224a45098409150a05e432890cb0e661d3c21484391fae00bc45088b3047e0cc42a493ad071503de01887ad0bb22bc42218cf50c0e16ba079c0d3000a) (q (ReplayFast.packedGroup 6 0x8619e80038a0e000c01f89c50042000c565403f80ae000c0108271015227b44f8879102e2241401f8ea3103e3d8c7c78783284e42042af902b032a027a01fc00304e227c402b88d9011e1e0c91f4003807e000c0b3802102c6015c04c81490a1e1bdc0a383a901ad000e0328507000600fc02b80990292143c0418b832142133c25388f715e6146c0f485371b561402032c03f00ca05dc18b85070042058c00180570d461b0c042823d03320fcc4ac8da91789026602b803f00ca05dc2838003086e3e14709881e80cb141c01f800300ae019406d814880cb015c010816300ca023c37c80ac80cb015c04281df18c6320a01fc0b7014e015c04c80650812141c0018801150a415c39980b10a1e184c01f8a2f0f6a00bc05a8ab90d9902c6399860700ae008451a80b121c6184c08940b7813201947868102814f03b404cc0a70042019404c82f5016329744988a0512b6285a04cc099014f141c001805708121e1418a810710020d1c25386071ce902660328c6910322f9c2048507068e00940bc408f91b229d465d8bb680cb3e4402b85070006366c2878409004202c45848a13142e1e4457680a680af019402b80fb016d020e010816f023d019601080fe80af00840b680650106015c047814b013225da02bc021042a015a047c08f004205b42838065010607647818af5245e34143268791013d023e01085070006023c0c14083804227a47518fa880cb0194041802102da03fc0108c3b14de21cc0768aff1872069c0964083804203fc283800300ca00840b6811d03f6032c04189e113da1bec4e240838a0e000c0718083103a191c12340cb9c760d2c0c780ca823b141c0018021011e04744f089e90dca27b208ec0210a0e0194001808f02da02c4071881f103a069c439811d025b1e44053411d9a6a141c0108873149e074c5a28ddd0239038e2838003004244b46c58409150a1f34509406581c6141c010816d025a019407fc14d0dc6058a032c0650042060a032c02101fe388403240ff80ca008407f412d800600846de8643025e04b4110881c825f36f462585690bb6043c44c908d16b200746ce412d8006008471d8607103a20042048e2081db00847868a3081c700840b680e301da0cc47f18429103e088471080ff9e1a392a076c02101da07540a640ed8a0e085a071c0211b7a312c32185691e5e0cc40dd40d3888a32aa03dc62500f5033e73e8b1b06fd029e7818d05013f33044598e5b114102763c780d30139023e2ec839a80af053457f81628043141c010404d846e3cca022cc8b0f2605a201fc8f1014d00860018021008a1814111868f0f5609c4287840316fe3a7c026805702d6374c0b3897d1b322e0c62d819900ea1c0c122803e80af000c01087ab1d3e1a3c59682f4809b000c022868f0042100c13880a50a1e04dc0c081470ba2036c0bb805702ce096c067804c80af000c01087ab2102332c74f868f0806176c02b808f12322e6c0c580e322f501160108271014a143c001809f026e060410e814d046a05ac341812d0b12059c088834b01da032402240ed8bb20d2c2568e3b031e13dc2c18242813f027c09b8190813f03fc0108271014a143c001813702ee06040a68683013e059c2c4812c813f0c5c05281810312143c2c984230bb6027c0a384af094e174412c812f00de03b45ca80851cde041c0c3813e826f04dc01041538ef2344c03a414ba3e22eb209fd0a11d1503fe0108271014a143c0018175021e04fc0c0814d010a0fcc3418319025a0d1c2c480c902ce176c1a580fe827f0084052817505e903fe6b2889881af374c0b540d191c2406a053c0a713c5030e2278916816714b420580548143184c2c488010ffa102c2068b451d42194405088b30a5a148c4438c6681031de468e86910ac101fe50786e9140d008e37586e91395008601080030f96008c03f80b30c8e02040b881670b92096c3048f8701ae033c74c8dc90aa2052c4438eba8103191c30680c3175a3124482810113c501fe011807f02923e444f8407f8006008401b897d004605fc347864700fe31cc40e81770f06236479e8df9210101fe0018021006e25f4011817f0d1e2dfc2c2807f199e1ccc46793b280ff191c0bf868f010200dc4be868f16fe01fc28d88f7170502066a0881d0f062d3a011c081016600840408023000603fc0fd808502fe1a3c5bf80d103de085429f881f0f06322207fc0210102008c001821702fe1a3c5bf80d103de14fc64480ff0f061b3a07fc099150a1ccc12580fe81a31a3c09f87030cb207f2040c0230006008434781cd03ba03444f890e1192a102450288ff010207e207fc20704c503460018021004607ec0eb9231010603fa011c153016600840bf8153045e05c43e5825301a2065c7b6816700061a3c5bf8979002613cc0af80230c0208540bb8607165e207c18b8aaf044a22ea117c0030d1e085c0cb8b7f12f213cc0098023032a057c04c86010c0e1ff440085510e660ad45d689e3097a093c4f54217a35a085c30e80a682a7054c0104229934e3d7c42e41f983f22b620fec15f06ba007444241dd83f6075c0424153800625f43478d1d0c5e2dfc4bc84f302a6004a0ebc68f11022e0a0e6c401129a2db2061d1ef09d21f62040c68f04ba095a010c02101661f2c00186a30042020411780c3032305340aec6eb0159) (ReplayFast.packedGroup 6 0xa067c0910046026e3db809b0006143c34b915902da1d440ad91928137000c34b902d205242dc9d6406980060cd47ca824500d2038488540918046000c3d186971a763a7c3a84053804603b404d803700a6143c0488cad0c2628bc504900914610246001850f0d1e1ed40be8d1120ea1b4445e84c9098a06aa029c00300a6008c04d868f01da132c73e9041012215b41bf826d02a1014e029802301361a3c26586d7019e04a409281088253000c73e892f0d1e321c2509118819f008c04d80ed019e05b2029c0230136000c054878500a60cba04dc129007a026a094c09b01da008c0b782ee813704a460c80ed217604a404d80ed004604e454141298046132c0948697013603b40b681ed1bca212c10440538752014a094c00300461a5c0f5809b813603b46f291050fae1d1c0e7409b8226008a045c00306520ecc1be8cc921b640a411f816501362e449fa81b704ee089c045889c824b04f438e411d9932000a083ca35020e2822089c003065240fc3fb40738d2e01cc3158294820f255c518410380061a3c9be40ff82ae05ca07bc003047e0ecc1c140ed8006008c076850f014a03dc66787330492007a07dc3bf0d0903de0108023038203b607680f70046132c0188c190d1e39f436b87830446080c8c9893681ef03dc0bf8023099600c460c87d70d1e29d439984e7128103de053802281db008c066c03701ed029e81f87ac811f008447886130ffa0ad42c492451eb6166c428806110f6231c3c680d8801b003407640579462184c8d440478c26200a011c023008e03fa011c00301f6011c011850f019a183408187d90fae32b4399869100ae08640474057808e008c287860d0206029c02b86e72351040e00180cd008e008c287860d0ffa1ccc65686910fee21046a740fb808e03ec07f407f810a143c03f81670b12040a03fc003058201fc0e1410380fe079207dc0470306011c0b780cd0046143c04687d70e66183465680030d2217740928ee90f7a084c35d408d800603bc04640ed9252040451840cd808e008c060c0710a1d023e35f848f0526023a038c60d1bc9011e023814d00e20572050c233028d01fe378800280e3000c023814d0046030410e80a1043201fc0288071047a1cd40cc407f814a0604042850f00fa05dc18f80c700fd030600180470046143c1dc80a1008208645408f050d7a059c8f7848f1781028602380648133000c16081670b123d5c0f2407f834a059a02bc9cd1f2e2722023c0230a1e011c149807e808f008c02b80470a1e026405080a68133143c06387d905ce1f5c399809880fb000c19482190bce19dc988934f07662ff40cf818d1afe01d40ed830f0f62160406040578006011c02b80b7043201f2053c0230482143a050c6eb05262722038c0030bce01c204cc0030a1e01c4810848f011e242c1cb89f6811f07246eb8a0880fb0ee47828ad916f2334c70140799fb2000a02ecf470005015e001804700821f2c00180230a1e090408d80051122183402e8b2300ad01762e491fb175d016e571810080af24340808a088097307c7ae8a08808f008c0528023007b007c1ef4023804605340a481d50006008c0a481a100ae00f40e18b6f0396464a01ec149029a2b9405481808047008c0b68023007a011c4908a0f12ae293a023c02300ae1a8c025843115fe24a407d4023807a008c1498a16804700f40238be70046283c4fe831f07f2248402d8a4d10021ffc70586170c9d016e3e586ff0461008e01e80570046016c04787cb0d461bfc02e405b8046016a023c07d007a011c047805b0006011c01e80570bce01e4047c431011e307c5918ea115ca034c54c82b10a5e266a023c7cb007a015c35186ff008e016c02ec43107f2023c4788c1f1646245404c405b807a24340508a08808f015c37f87cb007a1a8c7508651168a214c46f804701f6307c02d805d0ea5011e001886311061d5c3488b5116de0da44e48a07164a26c42eb8047075500f602b80cd007a24c450b8a5d12b6281405481be807b033401e8133019a00f45f380570d462bfc5098929014d00f60668057007a283c0549238807b0334076803d15fe07ca01ec6e3007903b6054805681c7392c92040cd81c623f4071807d01da1bac06689cd1bde2722066cbe700fa05fc02b87d723262b9439980030f062dbc5bc902113fe44743f0869321320332076c07d01c6015c05486e90dd6040c0898107234603b2089cdef1399041e0018219269e4c4402081d10d82067c0c680f5028a05ca081c00303922c344e440fb8862029a071c00300ae038c5298a1701f628145f3831f072e25144e18a8113b503ee00185e7155503b6001807d0dd22694992881e81c701f4011c02317ce05fc02b86a3103e1e0c094911d124a029a03ec07d141d008e00180570bce015c0638022808b059c0a485c9008902a634880a881af408400140cb8666275a063c003188e2f241a540b78046287c37e89d28163000c18180a99622000a053caff1646023c60f8ae501330ac42978054811f10c47b1405780ca015c04786df2209023e96f926080af019420983f915f6015a03ec3f9010e2c8a02bc00307f2015c5f38b230c0e41f460f852f00f9020e3158ea480af015c032c14d0dbe04aa02bcff30826307c00f803f80060ecc1948d370fee37c47e3893d022a1f6c06381850285))) (q (ReplayFast.packedGroup 6 0x29aa013c003004600242878001071a086454080411e0a009c0538167028e4c440e885890b9a2682013c003004601045408219008e009c02580030012143c3098001071a20041f88bb906cd012e01380010b9a0e644fa40478006011c01180411502046c004850f06524d3c1f887ff1002003439b861319a1011e0018023150200041c682191e0a0024287809116f2029c56c87331c060fc40238027a19a0002011c023004e0004040803d81820022013c00100460024052822b07be0202011c0010046029c0138e5125d61d1c00080a707be0022013c0010046007405340238012143c011802701b601c405040278046002428780a501b6009c05040238006002428781af004601c403f4023800600240d7850f003a0264042401d8012029401e800980020e3400489ab14d60074001832900d100760008009003a29aa004c0030002012c808800901160e3410c832917fa173c01186770d2235fc57b8c768013000c000804b2022008c03b902d20522e441a7808f000600040259011004601dc816902917220d3c004408b8006000402590110bce000c000804b2022008c03b902d2052022c04e4077875e1b72025c0030002038c0fa80e9012e012c10c80410d1e01dc0d190808097000407180a70046394407483a925d61d1c04b80271bca012c067809a812f0004071809703e903a600080e303ea008c7288399254627f2071d04f0006036c074821926220c0c0e880c90d7e123c011816d07a2038c2d081c9036a46bc0d840e98046298a06dc003065201ca054c6e32045008e00080a903ea2f9c011817f000603a40008a6b20220e3407684e5190e3cdc6a7848101b60e92076cb8100063a7c2af8d4f01c203b40cf90d081db03ec3f487e1061e03b409d40fb89a61612074c00107524042073cd2d00050286050812a81b7043466592b501a7238469840a980060ca40118001071a02a44d580699b2a0bcc5c88cb1021e2c5c03440a9800603dc8169029013b023c5c8834e8047000401181f50002029c04b809c814f0e640bb409d80020e6410882091001025e0018001202229ac03985db20e6353c2408ef10b7502460018329060601e2040c3ad0159008e011801d800600044d5873f05e60cd400e8b9119623bfa01fc60d182d008e0118001075e05ac0a68f570221008e001809102fe0ca4000838d007e008c03c934f26220c0c471819f031a08ec0a1830f0101008e0008a711eae0ebc0114091807e000404883af136237bc4da409180063d5c1798335021e13cc23085c3036612dc270403f80060ca4000803f00e6403c1d789bb138644e44d8407385e2000a027c5810f4e1f92011c9bb138626e44a589b48003000404b814700461bdc0b1402380460004027807301b602443024097804601cc347804f0002132c3d786d70123088c0cc40738002079c00080850046013c06d8177063e04ac06a80a503fe1fcc00187ab0a1e16240b38f2b1b8603ec5a3404f80020214011804f00e6000c0bb868f029204c4425408f80060ecc11f9029209e1b2c028826f022901ce011811d009f00040f3800102920214011804f00e605dc0de831f040901ce0018c990045013e000812b01aa00040a487cb010a023c027807302cd013e0478001010a008c0278148811f000c0478001029202140118c8316ea1e0c32190710446025c0cc408f8046029c00187ad075203a407d40738b1204ac2e486470c12049c587867d078e1fca029c5890b92191c3048701024d013e32380a718ea05da000c0730042000c047802300a6143c0278733038215ac048911b02124394215831f07f22c8c7b18e5f079a0f3c5fc8b390bd6000416887f310ba21c40f1408f8046013c029806700e70f7c02940678042000c39981c10491014e033809d0152034c47891f70006008c029804f00ce027405480d30c261ff4399856b23521d2c65686ff11e20ad42c4859f12ae01cc04740a980ce1f5c0018023009e019c04e87330ad602a465681bf021243943fd819b0c4e10c460d846b15da11b46cb8929054502a6001804f00461ccc04e816d0152464c3c188ef02a1027603387d70006013c029802302061a3c399856b010f05fc19c8b6a80e7255c4e48791060a071c328809c80cf019c66780030046013c399810680cf021c039806700a606fc97386f71c0d021e039806721c6439465687fb010d01ce001804f00e61ccc3b080f10c5e16cc25386b71a9e25a2039c0030046013c03980e7094e0542033c0030046013c081806712fa01d4078862f0b66129c07f8213065a334c6ef41098e961d0c52a40918f6a0242073c0030e4230bc07385b2820f21040a840678206100445e8066804f007c013404f809e007c0298027983e009a05fc44321561bcc913404f817e01c402740d3922a041a05fc0a5009e014c0848125017e3e5c51a40bf809e014c0848125183e1f2c37f80230d862c8c06986130ff649042188b7508d6156416a80be824b49145038a0911862832084c04f0046014c08487a3199e1ccc0484109800602943d1869716fe22d42af8e9f02fe4da46a7808904ce09841b140ed800634343d1869712f22dfc2af8e9f1e2e004c072814e8123000c34b915917621cac3a88e930d95013e01180911bca013c067c22d0c0e000c34b91590fee1d4428a893a809f008c34b80cf009e) (q (ReplayFast.packedGroup 6 0x11442e18b3702d9009e08d859b02f6018443088c710f21e3403b4021802205bc08d8001007a016c010802702da047c00c85c904b6009408086e303ed009e013803d004201746398066804f016c0998026804300f401380110a1e05b40588021225a017440f843700cd0086000802700b602c412680a10022143c0b6803d159a190c02e8067012a181c04b8cfd0c96008204bc011146228b47648afe80cf00444848a0113ee08247c387090f223d6c04f405d8022045c21b881f0b92392a02dc03d004e00440008079007e0474029804101fa0fc408a80970ffe200439981cf0d7e1cdc87584a5237624d4070403d804e0016000807d000a39bc26c862f0c0e04943fe873301b5008608d8399086e207c0108122804f298c008c011000201e401e805d015a1bac3c2814c8023009c01e850f0022019c6674011800200f40138079027a017428787cb023600642e4805a80070044001414b850e000a00ac0150005006e00d800282871994001413f905e000a09ec7bf000504e62848002826f24f400141339122000a098d34f000504be11c8002825b2aa40014005800a000a094c2490005049e646800280932dbc001402180420122092c521000504767148002822b3c1400140418082000a088cfc70005042e5b28002821313940014107a2b2000a082c32d000503fe2ca800281fb487c00140398072000a07dc687000503c60be800281df2f2400140ed86b2000a075caa7000503a62f3800281cb32bc00140e381ca000a044c08900050386070800281bb19dc00140db92e2000a06ccc2d000503562b5800281a34c4400140cf96c6000a060c65f0005029e9a1800281434dfc001409da4b6000a04dd26d000502664758002812f3e240014091a1e6000a047d02d000502367ca800281173ce4001408796f2000a042cb3500050206643800280ff03c4001407d81de000a03dc365000501e6195800280ef008406c4073882a000a038c417000501be10d800280d7084c00140538432000a023c3b3000501161da8002807f0ee4001403d800600f401380010256143c19586df029a0ea40a38c5d046500f64068027800600fc0a480010656009c02e87cb008e191c022814d0d1e040c01e80870ed6234410a8820807b00fc0138001008e052401e8c7302ed011600180050089011e00180010656009c02e803f015a011c37e8146807f000c01f805300020cac013805d1b5d00fe0008027007e01567218002807f000c02a8053004e1f2c01f8005000f046c8f7860d000e02ea01fc00300020cac02e8003076a0004195806b007d0156001805300020cac013805d00aa1a3c9be808700061d5c3bc841702b203ac1968eb680d32da4001405580060084000832b004e01740588a6b00a61a8c3e5811b02fe01a48f7806f165e207c3c180711546477449293251eb62a747b68be3097a01544ff804900f501c63ab869105c901be7648439087610dc7ad890904122a742a8880110d20ad423380dd10b901a6001800106560174077907320fa1f1c317877880bb000c1dc82191e0a01e2029c027000202343e5811b008e0174013808d0002011c306803d0f96014a023c00302fe010419580690eae1a4402380ab19b60b94070810519c501a6001832b00d21a4c34a8b0502c20b8a034c00327024df479c807502b203ac19688ea807b000c181938111a1009e01380c5004e11240138d53004e1f2c01e806900de1834029c7fd00a602ea037c001000603bc73790730c0e12a42218f39048643cc0378187157e087a034c003000201c4134806880e3183400183b500023614221403d82fe009c000803d1fe603f4036c7fd21561bd454e89cc80d30344227810a807b000c07785df251216c4317862b093e01d4879820f02c2197a013c003004e052401e8b0f08520cd410a4063817208a2013c003007a0ee43e5811b00020cac0138063144e18342e88801000e0fc478a8a3480c7009c01e87cb00c6012c0298a9c80c7000c000832b00e5009e013803c80bb24c451a90b50201009e3e58026809b172402686470dfe01b2013c60d0236009c2e48006807b00f409580d5000600840a4800102360b040b38f57014e08540bb8b7b19fa207c59783a90c8601240e581230156018a025cd19145500f601e805d00d21d9405f800980020024023c0030156011a004c003000202ac1958009185a49fc59a84291662118c40f84e1036e1e0c025406980060ee4000832b1e2a0fc479c81411541017601e8003077200041958a711a4e08fc1348b7c80af000c1058336809b008c221401d80060004055804700060004055832b003a30b493f8b351662118c27081b70e4a012e39385150e3e039c493403d804e02f40018001015600f4023c299157e1a7c79c875b0e5d00f6001800101560b047ab83b90656002493f8b351662118c0d684e1036e1454242402780060b0451586df075228b2011d0ab0dbe06c200ec00300023ce42c1800101561d6c28687e116361382004c00300020fc479c88010eee1d6c30381f08003000c000838d0012143c01189ab20220ca4013801d04324c449a781d1031a0fc40a182c3009a2dc4807803d008e33dc02b404780064c449a7818d1e7e067c10c81d1204201f4258403d8e36000a00ec027003a00f2013c02300020ebc0b5402380120004013802300ba) (ReplayFast.packedGroup 6 0x40028007000600240b181e70df21bdc34780ad028e021c0298081001a150c0078090801300140018007000201e4004850f014a05d4008800b025201040b340118006000400480a502ea05dc00387ab018a04ac37981471e1222ac68b8223106a03e42148c708017000c0038001006e00bc0a386fd01590026003800b000e000c062812b0de6051c0158253029200140b583af0f96087401881810aba313c02f40038006002c00340038006002400f806d0006112414180cd000d00260018449002a0a0a001c007000201e43c280090006001c000850f004200ea001c0070016000a007c08b0942003c0f0801a801f0004029800701aa02042a1809100f2042410680ec801b0004029800701aa02042a18091000a00dc028812e800700240088003017a21ba001c01100123a0c001800d000e0014000807902322bc454180a30372024ca05400d80123a0c08980068007000c00340098012001c347805315b2000406a876b012200bc00280f500e20124081800d20fe0262006c0010012001c06a80530ed602443478ad9010212842b780e2801320340068009001e007c22187ff0c2618642058915146a018c517400f8012001c00680430062012c65a80128013003400480bf0012007c22187ff0c0e0fc400380f7000215bc265800f02be034c0b04009801a001c02188e9001100560188006802700144dc86f31365003600684430023009c003400d8c1a001c0068002801f01e493f808516621802003c001001e00442878007029a1b8c37586e902c602b40a3802f02ce182401240078002004428780050026001c0528175002e00641bb8014802f004c00280010022001c05281750a1e003c03c8023206204b2009c0110a1e003c000807900a6004c00e8a690066162430988f107e2005a00ec183001e007401640138022143c00986130b12003c0008005014a05d401787d900f20162012c0110a1e16240078001000a00bc3ec805300f2015c00bcac100f5004e0008011014a003c017800500a601e400b805700f603d40428af30f62160400987fd0e6621543f2830f1d15004e306850e8023003c0008011029a052437186eb0dd2058c0568147009203fc0e58215103d00460078013000e014c0088a69000a000403c87d90c3a200454e83f10e6601ec1f280d68027004400786a30f9600f405b8019007e16243098013006a00a42cd8801004a10340224013800a000434880f10eae4e0466d8ec70d760c44045807500d6013c0aa80390026021422783be807f00f4008800f007e011c0008019016e003c00280790fb220043fe83f10e66013402a8005000201e406480f50b42050c24780fa808f01a4000403f8c3a006201ec011001e00140008079007e00f482380170b12184c02380598b3603241bb812c808f00fc008803d002e184c2c4800f000a411c06e80470cf2029a00bc017145900f6007800101fe00f201fc00f002200fc01e4057800201cc0388152807f001400080dd01a21a4c07a803e807b001400887d9001e0124029800100f200f402b880107e201ec1f280fa80af004430e803c80ab041403d816100de0262026c69319b50046007801d0022060c01680068023003c000802f0021008e03f80ef0ef2036a00ec00f000a000403c869101ca01c403f812d01d2001c59980b68023031c05b400f94c601940078135015e019400781350046110c5678065001e04d47f987c914e2298c011817f0ffa1ccc008804d003900460008079008e030c1ca8ce31ffa004a007ca63101a003c5388ff314c6015400886df1242294c52691e9189e244c789896a80ab17640008079008e030c04d8395002605fc2c08fa70ada1f840ce813a801f29c47f98a63000202740078d8f0bb2000403c83ff00aa022c03a8187186649fc042849f08c606dc07340558bb212a42c185b109da0222020c77904b601c4020403f826201c43bc8049007d011602a8045145d015605c8229134e3b7a022c61311e23d740598dd680830324096403f81fe035c5cb8172807b016451a402f80a604fc56e877900fe0242015c429011e0852010c50f00f21a5c01087b5024e08b46a480eb08aa180a001c001000a00ac08380cf02262bc404186990116000a013c10b00010036000800d004d00ae03c80cf0296041c34c816100b5009e03c81410156022c06c8557027100465218a4b03262912007c079008e015c64a837b0d3a04dc1c2811106e100360008079013a0504055808b00ea49fc0794005800201e4008800502c6079c00686f9001e02b2010c0790d2e1ed405a8126801b004453181830082001a005c0550001001e05480ca800b002c6678011000205bc0108007000a05b2003cb4b04022bcc3e0873d1061001601e8021001a0014005860d10020ad427480bb000e47bc2c48ae304a21cdc013400d8016333c010801102de00040e2811f02da0ea40058647000a183401e80110236003462b91e2801f00fc084400b8002008403c8785001e1ff400290ab0022073c303850f02da0004010800b021646ea007c0110a1e0004002802100f21ccc0e280450d2e00bc0af802b0cb2043447684b909c2003c286808b028a2afc06f4005800a0084000807d1cde042c22f405b818209540d4403d807a0082022c7330242071201ec0450022000403c808d1b2a043c0618dfd0852)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h52 h58 h59 h60 h61 h64 h96 h105 h107 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z4073,Z858,Z858⟩,Z1490,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3425,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1022,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨(R Z498 u43 43),Z3905,(R Z498 u43 43),(R Z498 u43 43)⟩,(R u32 Z1174 32),(R Z1874 u5 5),Z2703⟩,⟨⟨(R u70 Z661 70),Z3986,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1365,Z2043,Z2805⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z35,Z35⟩,⟨Z896,Z4108,Z896,Z896⟩,Z1526,(R u48 Z2343 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3521,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1057,Z1722,Z2537⟩,⟨⟨(R Z548 u140 140),Z3927,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u57 Z1231 57),(R u6 Z1914 6),Z2738⟩,⟨⟨(R u7 Z700 7),Z4008,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1387 32),(R (R Z2143 u58 58) u170 170),Z2829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4139,Z935,Z935⟩,Z1547,(R Z2381 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),Z1773,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z579,Z3946,Z579,Z579⟩,Z1277,(R u70 Z1949 70),Z2760⟩,⟨⟨(R u32 Z745 32),Z4030,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1427 u96 96) u124 124),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2850⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z978,(R Z1584 u96 96),(R u107 Z2427 107)⟩,⟨⟨Z450,Z3823,Z450,Z450⟩,(R u7 Z1130 7),Z1830,(R u52 Z2651 52)⟩,⟨⟨Z625,Z3968,Z625,Z625⟩,(R Z1318 u122 122),(R u71 Z1994 71),Z2785⟩,⟨⟨(R u1 Z808 1),Z4051,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1466,(R (R Z2275 u112 112) u124 124),(R Z2906 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z4079,Z872,Z872⟩,(R u32 Z1494 32),(R u48 Z2330 48)⟩,⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1032,(R u65 Z1682 65),(R u57 Z2505 57)⟩,⟨⟨(R u107 Z504 107),Z3909,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1190,Z1883,Z2712⟩,⟨⟨(R u70 Z670 70),Z3992,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1373 u123 123),(R u57 Z2070 57),Z2809⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3247,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z4114,Z907,Z907⟩,Z1534,Z2354⟩,⟨⟨Z368,Z3547,Z368,Z368⟩,(R u6 Z1067 6),Z1730,Z2551⟩,⟨⟨(R Z553 u140 140),Z3931,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u121 Z1246 121),(R u6 Z1921 6),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z714 71),Z4014,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1391 60),Z2161,Z2836⟩⟩,⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨Z945,Z4151,Z945,Z945⟩,Z1553,(R u48 Z2386 48)⟩,⟨⟨Z421,Z3689,Z421,Z421⟩,(R u70 Z1102 70),Z1778,Z2632⟩,⟨⟨Z599,Z3950,Z599,Z599⟩,(R (R Z1293 u58 58) u154 154),Z1958,Z2765⟩,⟨⟨(R u48 Z752 48),Z4034,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1445,(R u60 (R u48 Z2235 48) 60),Z2858⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,Z988,(R u32 Z1601 32),(R u48 Z2439 48)⟩,⟨⟨Z457,Z3866,Z457,Z457⟩,(R u71 Z1144 71),Z1838,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨(R Z631 u69 69),Z3972,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1322,(R u71 Z2002 71),Z2790⟩,⟨⟨(R u65 Z826 65),Z4057,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1477 u125 125),Z2281,(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3206 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z4085,Z878,Z878⟩,Z1500,Z2334⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1039,Z1695,(R u121 Z2519 121)⟩,⟨⟨Z512,Z3915,Z512,Z512⟩,(R Z1210 u96 96),Z1890,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u70 Z679 70),Z3998,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1378,(R u57 Z2083 57),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4119,Z919,Z919⟩,(R u32 Z1538 32),Z2363⟩,⟨⟨(R u1 Z377 1),Z3602,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1074 6),Z1741,Z2573⟩,⟨⟨Z563,Z3937,Z563,Z563⟩,(R u121 Z1255 121),(R Z1926 u166 166),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 Z1395 60),(R (R Z2167 u105 105) u122 122),Z2840⟩⟩,⟨⟨⟨Z189,Z3327,Z189,Z189⟩,⟨Z950,Z4156,Z950,Z950⟩,Z1573,Z2398⟩,⟨⟨Z433,Z3742,Z433,Z433⟩,(R u7 Z1116 7),(R u107 Z1786 107),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,Z1300,(R u7 Z1968 7),Z2771⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4041,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R Z1452 u61 61) u157 157),(R u60 (R u48 Z2240 48) 60),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z999 u116 116),(R (R (R u32 Z1613 32) u64 64) u160 160),(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z466,Z3897,Z466,Z466⟩,(R u71 Z1152 71),(R Z1848 u116 116),(R u52 Z2659 52)⟩,⟨⟨(R u6 Z638 6),Z3978,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1347 u59 59) u155 155),Z2011,Z2794⟩,⟨⟨(R u65 Z834 65),Z4062,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1481,(R (R Z2299 u61 61) u173 173),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z4102,Z886,Z886⟩,Z1514,Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1048,Z1707,(R u121 Z2528 121)⟩,⟨⟨Z521,Z3921,Z521,Z521⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2729⟩,⟨⟨(R u7 Z691 7),Z4004,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 (R u32 Z1382 32) 60),(R (R Z2138 u58 58) u170 170),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3311 u112 112) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4134,Z928,Z928⟩,(R u32 Z1543 32),(R Z2376 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3635,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1086 70),Z1745,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z575,Z3942,Z575,Z575⟩,(R u121 Z1261 121),(R u70 Z1941 70),Z2756⟩,⟨⟨(R u71 Z730 71),Z4025,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R u107 Z2214 107),Z2845⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z4161,Z963,Z963⟩,Z1579,(R u107 Z2421 107)⟩,⟨⟨Z442,Z3757,Z442,Z442⟩,(R u7 Z1124 7),(R Z1821 u164 164),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z616,Z3962,Z616,Z616⟩,Z1309,(R u7 Z1978 7),Z2781⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,(R u107 Z2251 107),Z2895⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3415,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1003 u116 116),(R u1 Z1649 1),Z2488⟩,⟨⟨Z474,Z3901,Z474,Z474⟩,Z1158,Z1852,(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨(R u6 Z648 6),Z3982,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1354,(R u48 Z2025 48),Z2801⟩,⟨⟨Z845,Z4068,Z845,Z845⟩,(R u32 Z1485 32),Z2304,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z4075,Z860,Z860⟩,Z1491,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3427,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1025 u5 5),(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨(R Z500 u43 43),Z3906,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u32 Z1178 32),(R Z1875 u5 5),Z2704⟩,⟨⟨(R u70 Z664 70),Z3987,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1370 u123 123),Z2049,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4109,Z898,Z898⟩,(R Z1528 u96 96),(R u48 Z2345 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3524,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1060 6),Z1724,Z2541⟩,⟨⟨(R Z550 u140 140),Z3928,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1232 57),(R u6 Z1915 6),Z2739⟩,⟨⟨(R u7 Z701 7),Z4011,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u60 (R u32 Z1388 32) 60),Z2154,Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z4147,Z937,Z937⟩,Z1549,Z2382⟩,⟨⟨(R u65 Z408 65),Z3663,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1097 70),(R u107 Z1774 107),Z2594⟩,⟨⟨Z580,Z3947,Z580,Z580⟩,Z1286,(R u70 Z1950 70),Z2761⟩,⟨⟨(R u48 Z746 48),Z4031,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1428,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2855⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3376,(R u70 Z271 70),(R u70 Z271 70)⟩,Z979,(R Z1585 u96 96),(R Z2432 u112 112)⟩,⟨⟨Z451,Z3824,Z451,Z451⟩,(R Z1132 u151 151),Z1832,(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R Z627 u69 69),Z3969,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R u71 Z1997 71),Z2786⟩,⟨⟨(R u1 Z811 1),Z4052,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,Z2276,(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3200,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z4081,Z873,Z873⟩,(R u32 Z1496 32),(R u48 Z2331 48)⟩,⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1034,(R u65 Z1685 65),(R u57 Z2506 57)⟩,⟨⟨Z506,Z3910,Z506,Z506⟩,Z1193,Z1884,Z2713⟩,⟨⟨(R u70 Z674 70),Z3993,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1374 u123 123),(R u57 Z2072 57),Z2810⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3257,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z909,Z4116,Z909,Z909⟩,(R u32 Z1535 32),Z2360⟩,⟨⟨(R u1 Z370 1),Z3548,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1069 6),Z1731,(R u52 Z2553 52)⟩,⟨⟨Z555,Z3932,Z555,Z555⟩,(R u121 Z1249 121),(R u6 Z1923 6),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1392 32),(R (R Z2164 u105 105) u122 122),Z2837⟩⟩,⟨⟨⟨Z164,Z3322,Z164,Z164⟩,⟨Z947,Z4152,Z947,Z947⟩,Z1560,(R u48 Z2390 48)⟩,⟨⟨Z424,Z3690,Z424,Z424⟩,(R u70 Z1103 70),(R u107 Z1780 107),Z2633⟩,⟨⟨(R Z601 u5 5),Z3951,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1962 7),Z2767⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4036,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1449 u157 157),(R u48 Z2236 48),Z2859⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,Z989,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u48 Z2444 48)⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,(R u71 Z1146 71),Z1840,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R Z632 u69 69),Z3975,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2003 71),Z2791⟩,⟨⟨(R u65 Z828 65),Z4058,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1478 u125 125),Z2283,(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3207 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z4086,Z880,Z880⟩,Z1506,Z2335⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1041,Z1698,(R u121 Z2522 121)⟩,⟨⟨(R u107 Z513 107),Z3916,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1213 u96 96),Z1892,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,(R u60 Z1379 60),Z2117,Z2817⟩⟩,⟨⟨⟨Z88,(R Z3261 u125 125),Z88,Z88⟩,⟨Z921,Z4121,Z921,Z921⟩,(R u32 Z1539 32),Z2365⟩,⟨⟨(R u1 Z379 1),Z3611,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1076 6),Z1742,Z2574⟩,⟨⟨Z568,Z3938,Z568,Z568⟩,(R u121 Z1257 121),(R u70 Z1935 70),Z2753⟩,⟨⟨(R u71 Z726 71),Z4020,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,(R (R Z2168 u105 105) u122 122),Z2841⟩⟩,⟨⟨⟨Z190,Z3328,Z190,Z190⟩,⟨Z951,Z4157,Z951,Z951⟩,Z1575,(R Z2408 u43 43)⟩,⟨⟨Z434,Z3746,Z434,Z434⟩,(R u7 Z1118 7),(R u107 Z1789 107),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z610,Z3957,Z610,Z610⟩,Z1301,(R u7 Z1973 7),Z2776⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4042,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R Z1453 u61 61) u157 157),(R u48 Z2241 48),Z2887⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1000 u116 116),Z1640,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z468,Z3898,Z468,Z468⟩,(R u71 Z1153 71),(R Z1849 u116 116),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨(R u6 Z642 6),Z3979,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1348 u59 59) u155 155),(R u48 Z2013 48),Z2796⟩,⟨⟨(R u65 Z835 65),Z4063,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1482 32),(R (R Z2300 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z4104,Z889,Z889⟩,Z1516,(R u48 Z2340 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1051 u69 69),Z1710,(R u121 Z2529 121)⟩,⟨⟨Z527,Z3922,Z527,Z527⟩,(R u57 Z1225 57),(R Z1902 u69 69),Z2732⟩,⟨⟨(R u7 Z694 7),Z4005,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1384 60),(R (R Z2140 u58 58) u170 170),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3313 u96 96) u112 112) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z4135,Z929,Z929⟩,(R u32 Z1544 32),(R Z2377 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1089 70),Z1746,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z576,Z3943,Z576,Z576⟩,Z1263,(R u70 Z1944 70),Z2757⟩,⟨⟨(R u71 Z732 71),Z4026,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1423 u96 96) u124 124),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2846⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3355,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u52 Z964 52),Z4163,(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1581 u96 96),Z2422⟩,⟨⟨Z443,Z3773,Z443,Z443⟩,(R u7 Z1126 7),Z1826,(R Z2646 u123 123)⟩,⟨⟨Z618,Z3965,Z618,Z618⟩,Z1312,(R u71 Z1988 71),Z2782⟩,⟨⟨(R u1 Z802 1),Z4047,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1460,(R u107 Z2253 107),Z2900⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3417,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1004,(R u1 Z1650 1),(R u57 Z2490 57)⟩,⟨⟨Z477,Z3902,Z477,Z477⟩,Z1163,Z1860,(R u52 Z2666 52)⟩,⟨⟨(R u6 Z650 6),Z3983,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1356,(R u48 Z2028 48),Z2802⟩,⟨⟨Z847,Z4070,Z847,Z847⟩,Z1486,Z2306,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z4076,Z863,Z863⟩,(R u32 Z1492 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1027 u5 5),(R u65 Z1676 65),(R u57 Z2502 57)⟩,⟨⟨Z501,Z3907,Z501,Z501⟩,(R u32 Z1181 32),Z1880,Z2706⟩,⟨⟨(R u70 Z667 70),Z3988,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1371 u123 123),(R Z2059 u112 112),Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3245,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z4111,Z900,Z900⟩,(R Z1531 u96 96),Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1063 6),Z1725,Z2547⟩,⟨⟨(R Z551 u140 140),Z3929,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2742⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,Z2156,Z2834⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨Z939,Z4148,Z939,Z939⟩,Z1550,(R u48 Z2384 48)⟩,⟨⟨(R u65 Z411 65),Z3665,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1099 70),Z1775,Z2607⟩,⟨⟨Z590,Z3948,Z590,Z590⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1951 70),Z2762⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4032,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1436,Z2223,Z2856⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3378,(R u70 Z272 70),(R u70 Z272 70)⟩,Z980,(R u32 Z1589 32),(R u48 Z2436 48)⟩,⟨⟨Z453,Z3825,Z453,Z453⟩,(R u71 Z1139 71),Z1834,(R u52 Z2653 52)⟩,⟨⟨(R Z628 u69 69),Z3970,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R u71 Z1999 71),Z2787⟩,⟨⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1471,Z2277,(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z4083,Z875,Z875⟩,(R u32 Z1497 32),(R u48 Z2332 48)⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1035,(R Z1687 u105 105),Z2511⟩,⟨⟨(R u107 Z507 107),Z3911,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1196,Z1886,Z2719⟩,⟨⟨(R u70 Z676 70),Z3994,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u57 Z2074 57),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4117,Z913,Z913⟩,(R u32 Z1536 32),Z2361⟩,⟨⟨(R u1 Z373 1),Z3550,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1071 6),Z1733,(R u52 Z2554 52)⟩,⟨⟨Z557,Z3935,Z557,Z557⟩,(R u121 Z1251 121),(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u60 (R u32 Z1393 32) 60),(R Z2165 u105 105),Z2838⟩⟩,⟨⟨⟨Z187,Z3323,Z187,Z187⟩,⟨Z948,Z4153,Z948,Z948⟩,Z1571,(R u48 Z2392 48)⟩,⟨⟨Z425,Z3691,Z425,Z425⟩,Z1105,(R u107 Z1783 107),Z2636⟩,⟨⟨(R Z602 u5 5),Z3952,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1965 7),Z2768⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4037,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R Z1450 u61 61) u157 157),(R u60 Z2237 60),Z2863⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,Z994,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u48 Z2450 48)⟩,⟨⟨Z460,Z3895,Z460,Z460⟩,(R u71 Z1148 71),(R Z1846 u116 116),(R u52 Z2657 52)⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2004 71),Z2792⟩,⟨⟨(R u65 Z830 65),Z4059,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1479 u125 125),Z2289,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3208 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z4088,Z882,Z882⟩,Z1512,Z2336⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1043,Z1701,(R u121 Z2523 121)⟩,⟨⟨(R u107 Z516 107),Z3917,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1216,Z1895,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z686,Z4002,Z686,Z686⟩,(R u32 Z1380 32),Z2124,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z4122,Z925,Z925⟩,(R u32 Z1540 32),Z2372⟩,⟨⟨(R u1 Z383 1),Z3613,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1077 6),Z1743,Z2577⟩,⟨⟨Z569,Z3940,Z569,Z569⟩,(R u121 Z1258 121),(R u70 Z1938 70),Z2754⟩,⟨⟨(R u71 Z727 71),Z4021,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1404,(R u107 Z2201 107),Z2843⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z4158,Z952,Z952⟩,Z1576,(R u107 Z2419 107)⟩,⟨⟨Z437,Z3754,Z437,Z437⟩,(R u7 Z1120 7),Z1795,(R Z2643 u116 116)⟩,⟨⟨Z612,Z3958,Z612,Z612⟩,Z1306,(R u7 Z1974 7),Z2779⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,(R (R Z1454 u61 61) u157 157),(R u60 (R u48 Z2242 48) 60),Z2893⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3412,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1001 u116 116),(R u1 Z1644 1),(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z469,Z3899,Z469,Z469⟩,(R u71 Z1155 71),(R Z1850 u116 116),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R u6 Z644 6),Z3980,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1349,(R u48 Z2019 48),Z2797⟩,⟨⟨(R u65 Z837 65),Z4065,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1483 32),(R (R Z2301 u61 61) u173 173),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z4106,Z892,Z892⟩,Z1517,(R u48 Z2341 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3517,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1053 u69 69),Z1716,(R u121 Z2531 121)⟩,⟨⟨Z528,Z3925,Z528,Z528⟩,(R u57 Z1226 57),Z1905,Z2733⟩,⟨⟨(R u7 Z695 7),Z4006,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 Z1385 60),(R (R Z2141 u58 58) u170 170),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3315 u96 96) u112 112) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z4136,Z931,Z931⟩,Z1545,(R Z2378 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3647,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1091 70),(R Z1768 u43 43),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z577,Z3944,Z577,Z577⟩,Z1269,(R u70 Z1946 70),Z2758⟩,⟨⟨Z735,Z4027,Z735,Z735⟩,(R (R Z1424 u96 96) u124 124),(R u107 (R Z2218 u105 105) 107),Z2847⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3372,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u52 Z967 52),Z4164,(R u52 Z967 52),(R u52 Z967 52)⟩,(R Z1582 u96 96),Z2424⟩,⟨⟨Z446,Z3816,Z446,Z446⟩,(R u7 Z1127 7),Z1827,(R u52 Z2648 52)⟩,⟨⟨Z619,Z3966,Z619,Z619⟩,Z1316,(R u71 Z1991 71),Z2783⟩,⟨⟨(R u1 Z804 1),Z4048,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,(R u107 Z2258 107),Z2901⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3422,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1013,(R u1 Z1653 1),(R u57 Z2493 57)⟩,⟨⟨Z480,Z3903,Z480,Z480⟩,(R u32 Z1168 32),Z1866,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R u6 Z651 6),Z3984,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1360,Z2034,Z2803⟩,⟨⟨Z854,Z4071,Z854,Z854⟩,Z1487,Z2311,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3198,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z4078,Z868,Z868⟩,(R u32 Z1493 32),Z2329⟩,⟨⟨(R u71 Z303 71),Z3443,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1031,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z503,Z3908,Z503,Z503⟩,Z1186,Z1881,Z2707⟩,⟨⟨(R u70 Z668 70),Z3991,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1372 u123 123),(R Z2061 u112 112),Z2808⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3246,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z4112,Z903,Z903⟩,(R Z1533 u96 96),Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1065 6),Z1727,Z2548⟩,⟨⟨(R Z552 u140 140),Z3930,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z2745⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u60 Z1390 60),Z2158,Z2835⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨Z942,Z4149,Z942,Z942⟩,Z1552,(R u48 Z2385 48)⟩,⟨⟨(R Z417 u105 105),Z3670,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1100 70),(R u107 Z1777 107),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z596,Z3949,Z596,Z596⟩,(R (R Z1292 u58 58) u154 154),Z1952,Z2764⟩,⟨⟨(R u32 Z751 32),Z4033,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1440,(R u48 Z2234 48),Z2857⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,Z982,(R u32 Z1590 32),(R u48 Z2437 48)⟩,⟨⟨Z454,Z3854,Z454,Z454⟩,(R u71 Z1142 71),Z1836,(R u52 Z2654 52)⟩,⟨⟨(R Z630 u69 69),Z3971,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2788⟩,⟨⟨(R u65 Z824 65),Z4056,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1476 u125 125),Z2280,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3205 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z4084,Z876,Z876⟩,Z1499,(R u48 Z2333 48)⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1037,Z1693,(R u121 Z2516 121)⟩,⟨⟨(R u107 Z510 107),Z3912,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1202,Z1889,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1376 32),(R u57 Z2081 57),Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4118,Z916,Z916⟩,(R u32 Z1537 32),Z2362⟩,⟨⟨(R u1 Z376 1),Z3598,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1073 6),Z1736,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z562,Z3936,Z562,Z562⟩,(R u121 Z1252 121),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 (R u32 Z1394 32) 60),(R (R Z2166 u105 105) u122 122),Z2839⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z949,Z4154,Z949,Z949⟩,Z1572,Z2396⟩,⟨⟨Z431,Z3696,Z431,Z431⟩,Z1110,Z1784,Z2639⟩,⟨⟨Z607,Z3955,Z607,Z607⟩,Z1296,(R u7 Z1967 7),Z2770⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4039,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R Z1451 u61 61) u157 157),(R u60 Z2239 60),Z2869⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,Z998,(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z463,Z3896,Z463,Z463⟩,(R u71 Z1150 71),Z1847,(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨(R u6 Z635 6),Z3977,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1346 u59 59) u155 155),Z2005,Z2793⟩,⟨⟨(R u65 Z832 65),Z4061,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1480 u125 125),(R (R Z2297 u61 61) u173 173),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3209 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z4089,Z884,Z884⟩,Z1513,Z2337⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,Z1045,Z1704,(R u121 Z2525 121)⟩,⟨⟨(R u107 Z519 107),Z3918,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u57 Z1220 57),(R Z1900 u69 69),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z688 7),Z4003,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1381 32),Z2126,Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3292,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4133,Z926,Z926⟩,(R u32 Z1541 32),Z2374⟩,⟨⟨(R u1 Z385 1),Z3633,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1079 u150 150),Z1744,Z2586⟩,⟨⟨Z574,Z3941,Z574,Z574⟩,(R u121 Z1260 121),(R u70 Z1940 70),Z2755⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1409,(R u107 Z2203 107),Z2844⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z4160,Z957,Z957⟩,Z1578,(R u107 Z2420 107)⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,(R u7 Z1122 7),Z1799,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z613,Z3961,Z613,Z613⟩,Z1307,(R u7 Z1976 7),Z2780⟩,⟨⟨(R u1 Z795 1),Z4044,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,(R u60 Z2243 60),Z2894⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3413,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1002 u116 116),(R u1 Z1647 1),(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z472,Z3900,Z472,Z472⟩,(R u71 Z1156 71),(R Z1851 u116 116),(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨(R u6 Z647 6),Z3981,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1353,(R u48 Z2022 48),Z2800⟩,⟨⟨Z840,Z4066,Z840,Z840⟩,(R u32 Z1484 32),(R (R Z2302 u61 61) u173 173),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4107,Z894,Z894⟩,Z1525,(R u48 Z2342 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3519,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1055 u69 69),Z1721,(R u121 Z2532 121)⟩,⟨⟨Z534,Z3926,Z534,Z534⟩,(R u57 Z1229 57),(R u6 Z1912 6),Z2736⟩,⟨⟨(R u7 Z697 7),Z4007,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1386 32),(R (R Z2142 u58 58) u170 170),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3316 u96 96) u112 112) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z4138,Z933,Z933⟩,Z1546,(R Z2379 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3651,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1093 70),(R Z1772 u43 43),(R Z2592 u122 122)⟩,⟨⟨Z578,Z3945,Z578,Z578⟩,Z1275,(R u70 Z1947 70),Z2759⟩,⟨⟨Z739,Z4028,Z739,Z739⟩,(R (R Z1426 u96 96) u124 124),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2849⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u52 Z970 52),Z4167,(R u52 Z970 52),(R u52 Z970 52)⟩,(R Z1583 u96 96),(R u107 Z2425 107)⟩,⟨⟨Z448,Z3817,Z448,Z448⟩,(R u7 Z1129 7),Z1829,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z622,Z3967,Z622,Z622⟩,(R Z1317 u122 122),(R u71 Z1993 71),Z2784⟩,⟨⟨(R u1 Z806 1),Z4049,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1465,Z2264,Z2905⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3424,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1019,(R u1 Z1655 1),(R u57 Z2496 57)⟩,⟨⟨(R Z496 u43 43),Z3904,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u32 Z1172 32),Z1869,Z2700⟩,⟨⟨(R u6 Z653 6),Z3985,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1362,Z2040,Z2804⟩,⟨⟨Z856,Z4072,Z856,Z856⟩,Z1488,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
