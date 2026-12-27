import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2167779 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 14227767303) (lf 548883) (lf 548883)) (lf 129205167055019) (lf 128107668906183) (lf 9150666052579048063144)) (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (lf 270246767524872212) (lf 7583965261) (lf 132507192058063)) (node (node (lf 102265185861787) (lf 126458065109076) (lf 102265185861787) (lf 102265185861787)) (lf 279256166205571098) (lf 1117012018828214424) (lf 1810621)) (node (lf 55528357437477) (lf 9371806279240076607646) (lf 6308888608) (lf 3309863))) (node (node (node (lf 109961364504713) (lf 12215001142) (lf 109961364504713) (lf 109961364504713)) (lf 15906250925) (lf 120410416455883) (lf 1062978719843958954)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 30790016876566) (lf 6174711828) (lf 62129856946225)) (node (node (lf 12684894365) (lf 136354072559706) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 990912328639266970) (lf 2089153)) (node (lf 1368103) (lf 46734143692867) (lf 125909316706469) (lf 3293509))) (node (node (node (lf 253969) (lf 15436226662) (lf 253969) (lf 253969)) (lf 12819226795) (lf 15906480331) (lf 130307900350669)) (node (node (lf 18143619768341) (lf 109963645616186) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136297) (lf 1761367) (lf 2023603)) (node (node (lf 12819112095) (lf 139654620758136) (lf 12819112095) (lf 12819112095)) (lf 12685058221) (lf 14832804045) (lf 3293449)) (node (lf 127005875364007) (lf 116561924391109) (lf 135805726957799) (lf 3309935))) (node (node (node (lf 401425) (lf 117657945423896) (lf 401425) (lf 401425)) (lf 132504104607913) (lf 14027448519) (lf 62129856929839)) (node (node (lf 119307280490633) (lf 15705047146) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703129) (lf 9076770979996205891734) (lf 2039929)) (node (lf 725166411895472272) (lf 106115691372719) (lf 122610245099727) (lf 3277077)) (node (lf 128105521225897) (lf 118211393167559) (lf 132506789404873) (lf 14362001413)))) (node (node (node (node (lf 303109) (lf 15435874311) (lf 303109) (lf 303109)) (lf 3288703013) (lf 128106595131529) (lf 9150666052578913616040)) (node (node (lf 117108525703317) (lf 136350717116456) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 132505178595529) (lf 131407411994799)) (node (node (lf 1286173) (lf 139652204838996) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 122610379350219) (lf 8523735103)) (node (lf 10773348923201055662084) (lf 12953575601) (lf 1876195) (lf 3244337))) (node (node (node (lf 630801) (lf 1573009) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 119860593524939) (lf 62129722712141)) (node (node (lf 47832447049751) (lf 12886392886) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 119311307530389) (lf 508967238280806448)) (node (node (lf 14832607389) (lf 131956697071716) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 6241869901) (lf 139654621692096)) (node (lf 56628540203047) (lf 55531042021443) (lf 130307497435301) (lf 3227975))) (node (node (node (lf 647215) (lf 16107315312) (lf 647215) (lf 647215)) (lf 16040583343) (lf 14832738501) (lf 16175177957)) (node (node (lf 252219172996694036) (lf 125356808634426) (lf 252219172996694036) (lf 252219172996694036)) (lf 66524279119897) (lf 5839044630) (lf 135255098540210)) (node (lf 14966579355) (lf 34638576148527) (lf 6376087639) (lf 3244301)) (node (lf 22542605918217) (lf 1630279) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 1450129) (lf 128653061865496) (lf 1450129) (lf 1450129)) (lf 8855301943827363070096) (lf 14966972619) (lf 69826572574799)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 136903762043093) (lf 16712016057)) (node (lf 1368229) (lf 105015911309487) (lf 140202699612319) (lf 3326235)) (node (lf 8560118005452542083208) (lf 117661570236615) (lf 128108608430249) (lf 15704342533)))) (node (node (node (node (lf 319495) (lf 17046683655) (lf 319495) (lf 319495)) (lf 7315234853) (lf 7969930299079227113608) (lf 131407546245323)) (node (node (lf 116558702772373) (lf 12886376500) (lf 116558702772373) (lf 116558702772373)) (lf 828761849185206420) (lf 1080978823225868432) (lf 140203773452463)) (node (node (lf 4093878293) (lf 128657222615126) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 121510733373595) (lf 17114783983)) (node (lf 12148121765) (lf 12953559201) (lf 1876069) (lf 3309885))) (node (node (node (lf 9887797121271134814212) (lf 14228267092) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 5436448837) (lf 62129722662989)) (node (node (lf 118208171548823) (lf 119858981978166) (lf 118208171548823) (lf 118208171548823)) (lf 9076653869361651925142) (lf 121510599237781) (lf 132507192107217)) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (lf 12685107381) (lf 6241820749) (lf 3219847)) (node (lf 12282306727) (lf 55531042086981) (lf 1062975421309026468) (lf 3342673))) (node (node (node (lf 1695889) (lf 17046839422) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 1695823) (lf 16175177901)) (node (node (lf 88520954929301) (lf 136351925076026) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974297) (lf 135804653084887) (lf 16712130743)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 6376054863) (lf 3162383)) (node (lf 252224121671548936) (lf 56630151028807) (lf 8781695141208057757862) (lf 1187845))) (node (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 16040845519) (lf 61030076833839)) (node (node (lf 7969822190145161560200) (lf 126457259802696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405433594024) (lf 136903762043033) (lf 1040475)) (node (lf 1400999) (lf 140200551866527) (lf 1144036915530023070) (lf 3277089)) (node (lf 1342104577880981547) (lf 1646665) (lf 136904835899593) (lf 1187847)))) (node (node (node (node (lf 79790579942186610048679940) (lf 11275477032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992683) (lf 8560262142083443753096) (lf 131407411765419)) (node (node (lf 30238247673875) (lf 119858847760436) (lf 30238247673875) (lf 30238247673875)) (lf 34638441930791) (lf 119861130461395) (lf 9372026984762365821102)) (node (node (lf 10537361557) (lf 125358956118106) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 120410684874907) (lf 17114587327)) (node (lf 125905692598437) (lf 4765294659) (lf 6778552356) (lf 3350935))) (node (node (node (lf 1417373) (lf 14630920282) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 7315628109) (lf 16175177963)) (node (node (lf 117658348617879) (lf 131953610063926) (lf 117658348617879) (lf 117658348617879)) (lf 1515577) (lf 990910679573217428) (lf 16175145169)) (node (node (lf 6375858207) (lf 136355146301546) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 14832853205) (lf 3350935)) (node (lf 127005875314855) (lf 117111747322053) (lf 7382818886) (lf 3318163))) (node (node (node (lf 113261375897744) (lf 102264782405656) (lf 113261375897744) (lf 113261375897744)) (lf 106114751783081) (lf 6375989319) (lf 1957999)) (node (node (lf 119307280507017) (lf 14362869846) (lf 119307280507017) (lf 119307280507017)) (lf 101717107875993) (lf 122609976533143) (lf 16577781975)) (node (lf 2214830105) (lf 106115691405495) (lf 8523603999) (lf 3293455)) (node (lf 128105521160359) (lf 56630687948871) (lf 132506789404901) (lf 12482723845))) (node (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 31339638464533) (lf 5436465225) (lf 132507192090855)) (node (node (lf 10404224882845128286226) (lf 139651399532616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9150449853405299277976) (lf 136903761928345) (lf 745531)) (node (lf 1859755) (lf 9371810785588751548590) (lf 6376005665) (lf 3309861)) (node (lf 15772000427) (lf 43985364631560) (lf 136905372803241) (lf 12214255623))))) (node (node (node (node (node (lf 1161964988953313284) (lf 14362001415) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 15772115115) (lf 128106595147913) (lf 8855486620552901755048)) (node (node (lf 83417800140907063963435012) (lf 126455112319016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101716973740197) (lf 7583965257) (lf 140203907735759)) (node (node (lf 119857371906203) (lf 128657088397396) (lf 119857371906203) (lf 119857371906203)) (lf 105016045559979) (lf 1794139) (lf 15839494332)) (node (lf 55528894308389) (lf 106115691421881) (lf 6174670880) (lf 3162411))) (node (node (node (lf 109962438246537) (lf 12482723857) (lf 109962438246537) (lf 109962438246537)) (lf 12684992677) (lf 129206509478091) (lf 1071985919098699946)) (node (node (lf 30238650327059) (lf 136351522422836) (lf 30238650327059) (lf 30238650327059)) (lf 34088551759894) (lf 5704810516) (lf 62129856716849)) (node (node (lf 14832378013) (lf 139652607492186) (lf 14832378013) (lf 14832378013)) (lf 1423171021246398492) (lf 999919527894007962) (lf 2040049)) (node (lf 30239724216359) (lf 55530236715075) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 385041) (lf 15704342545) (lf 385041) (lf 385041)) (lf 16040452267) (lf 14027432133) (lf 130307900350637)) (node (node (lf 13745439023113) (lf 116560715481146) (lf 13745439023113) (lf 13745439023113)) (lf 66524279136281) (lf 52232641372183) (lf 1859795)) (node (lf 14966595743) (lf 12685058205) (lf 14832803997) (lf 3326217)) (node (lf 1035927981531660455) (lf 125358017413317) (lf 131407277777095) (lf 3342703))) (node (node (node (lf 663569) (lf 119856968712216) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 14966989007) (lf 69826572574823)) (node (node (lf 119309428007061) (lf 16107700336) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184565) (lf 9076798002144061472918) (lf 16712130793)) (node (lf 864779649745649808) (lf 106115691372703) (lf 140202699612375) (lf 3211543)) (node (lf 6789194545579406164104) (lf 127007486189767) (lf 132506789404841) (lf 14630469637)))) (node (node (node (node (lf 565253) (lf 15704342535) (lf 565253) (lf 565253)) (lf 4094042157) (lf 128107668971721) (lf 1925227)) (node (node (lf 117110136316053) (lf 139649252048936) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 132505178579145) (lf 140203773485263)) (node (node (lf 2214830101) (lf 119861129461846) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 122610379350171) (lf 8523604031)) (node (lf 11611218085) (lf 12953575585) (lf 15772475619) (lf 3309873))) (node (node (node (lf 368669) (lf 13422362641) (lf 368669) (lf 368669)) (lf 1433647) (lf 128656686547147) (lf 62129722712109)) (node (node (lf 84022336846697872777953286) (lf 109963377180726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135801968320663) (lf 121510330785941) (lf 62129789599792)) (node (node (lf 8117414157133615939732) (lf 136354743648356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953559227) (lf 6241869853) (lf 3162371)) (node (lf 10846928735012546469894) (lf 46734412161093) (lf 1062977070778040516) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 16643981329) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 15906480325) (lf 132507057823949)) (node (node (lf 252215324504653832) (lf 126456320278586) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524279021593) (lf 51682885550102) (lf 17114800375)) (node (lf 12819095703) (lf 34638576148511) (lf 6376087631) (lf 3260685)) (node (lf 26940786663433) (lf 47833655337027) (lf 131407143526599) (lf 3219847))) (node (node (node (lf 1712273) (lf 131951596797976) (lf 1712273) (lf 1712273)) (lf 12282405043) (lf 16040714443) (lf 69826572574767)) (node (node (lf 7969822190145161576596) (lf 117661166649416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 119311441764505) (lf 16711884985)) (node (lf 1400997) (lf 105015911309471) (lf 140202699579599) (lf 3178785)) (node (lf 8560118009301034123400) (lf 126457663258823) (lf 136905372803301) (lf 16107044869)))) (node (node (node (node (lf 581639) (lf 10200743953) (lf 581639) (lf 581639)) (lf 7315365933) (lf 8560226109437932765320) (lf 130307900334283)) (node (node (lf 116560313385109) (lf 109963242962996) (lf 116560313385109) (lf 116560313385109)) (lf 846776247694688404) (lf 14430150867) (lf 9372026984762366017742)) (node (node (lf 6241361941) (lf 131955757547606) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 122610245066955) (lf 17114783967)) (node (lf 15369347237) (lf 12953526449) (lf 59930162274341) (lf 3211583))) (node (node (node (lf 1286289) (lf 14362001425) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 6241787981) (lf 62129722662957)) (node (node (lf 118209782161559) (lf 125356540198966) (lf 118209782161559) (lf 118209782161559)) (lf 9076626847213796245654) (lf 119311307415701) (lf 16175194345)) (node (node (lf 6375612447) (lf 136354877866086) (lf 6375612447) (lf 6375612447)) (lf 12685107373) (lf 6241820701) (lf 3227907)) (node (lf 15503532199) (lf 97926090784102505085681668) (lf 1062977070777794724) (lf 3195229))) (node (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 11215841098488869093392) (lf 5436465223) (lf 15906676941)) (node (node (lf 84122774184073) (lf 139650460008506) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297269) (lf 135804250415303) (lf 17114783975)) (node (lf 1318945) (lf 11732412989545260630046) (lf 8523604055) (lf 3211535)) (node (lf 252227970163589128) (lf 56630687899719) (lf 9076843046387410583718) (lf 10200743941))) (node (node (node (lf 29138736029715) (lf 100066832859176) (lf 29138736029715) (lf 29138736029715)) (lf 1499315) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 1269787) (lf 128656283091016) (lf 1269787) (lf 1269787)) (lf 9150449853405433594008) (lf 136903762026697) (lf 1040443)) (node (lf 1466535) (lf 140200551833775) (lf 1144036915261587614) (lf 3178789)) (node (lf 11745468587) (lf 44535120453701) (lf 136904835899561) (lf 10200743943)))) (node (node (node (node (lf 79791760605864921497911300) (lf 12080021521) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218155) (lf 1663051) (lf 1071986469458690250)) (node (node (lf 47830433718291) (lf 125356405981236) (lf 47830433718291) (lf 47830433718291)) (lf 34638441930775) (lf 1744981) (lf 9372026984762097385646)) (node (node (lf 12684861595) (lf 126458467762266) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 999920078253867210) (lf 1148553160883421374)) (node (lf 125906229469349) (lf 5033730115) (lf 59380406452260) (lf 3178821))) (node (node (node (lf 1679517) (lf 15301640209) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 14027432139) (lf 132507057873101)) (node (node (lf 117659959230615) (lf 136351656640566) (lf 117659959230615) (lf 117659959230615)) (lf 31339772813353) (lf 972894631594852500) (lf 16175145137)) (node (node (lf 3468267126628559306774) (lf 139653681234026) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12953559221) (lf 121510733455517) (lf 3178761)) (node (lf 12282355879) (lf 125907840344261) (lf 7382818854) (lf 3309933))) (node (node (node (lf 1187857) (lf 12886147096) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 7449731143) (lf 62129856929895)) (node (node (lf 119309428007063) (lf 14631305306) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297257) (lf 9076798002144061571270) (lf 16577781943)) (node (lf 10625473221738958618640) (lf 106115691405487) (lf 52232909938767) (lf 3326223)) (node (lf 128104447402121) (lf 98530627489893313900199942) (lf 136904835916005) (lf 1572869))) (node (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 32989107363876) (lf 7583965263) (lf 132507192090831)) (node (node (lf 120407194837147) (lf 117661971955796) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 1117012018962530504) (lf 1702429935492874298)) (node (lf 1017911383730471076) (lf 9371810785588751548574) (lf 6241787937) (lf 3162407)) (node (lf 129205167038635) (lf 43985364615176) (lf 132506789159081) (lf 12482723847))))) (node (node (node (node (node (lf 73733) (lf 14630469639) (lf 73733) (lf 73733)) (lf 1053944579064430763) (lf 128107132035269) (lf 9150634525732254580904)) (node (node (lf 83418980732527781374738436) (lf 128654135607336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996995749) (lf 101553901283135817486237712) (lf 140203773485287)) (node (node (lf 119859250954395) (lf 131955623329876) (lf 119859250954395) (lf 119859250954395)) (lf 105016045559963) (lf 423388948615217178) (lf 2089087)) (node (lf 55528894341157) (lf 12953575613) (lf 15504023779) (lf 3178801))) (node (node (node (lf 237585) (lf 12483436602) (lf 237585) (lf 237585)) (lf 15906218149) (lf 129207314784459) (lf 1941613)) (node (node (lf 47830836371475) (lf 139650057355316) (lf 47830836371475) (lf 47830836371475)) (lf 105015777091735) (lf 50583239688212) (lf 62129789829200)) (node (node (lf 12684861589) (lf 126459138850916) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 1810525) (lf 2040001)) (node (lf 56628003282983) (lf 46734412128323) (lf 130307766132901) (lf 3162439))) (node (node (node (lf 647185) (lf 15704662122) (lf 647185) (lf 647185)) (lf 12819226791) (lf 14832771277) (lf 15906726093)) (node (node (lf 18143619768329) (lf 117660227125306) (lf 18143619768329) (lf 18143619768329)) (lf 31339638497305) (lf 6308945990) (lf 1859763)) (node (lf 10671579287) (lf 7084401006900703232156) (lf 995415378645057692) (lf 3178765)) (node (lf 1384489) (lf 125358554284229) (lf 131407277777063) (lf 3252619))) (node (node (node (lf 1187977) (lf 125354526933016) (lf 1187977) (lf 1187977)) (lf 8855301943827497320592) (lf 16040730831) (lf 62129856897103)) (node (node (lf 119309428007049) (lf 16644571256) (lf 119309428007049) (lf 119309428007049)) (lf 101716973658265) (lf 9076798001593970114710) (lf 16712130777)) (node (lf 864779649745617040) (lf 140200686117047) (lf 122610245099679) (lf 3227927)) (node (lf 8560118009301034123428) (lf 127008023060679) (lf 136904835915977) (lf 15301640197)))) (node (node (node (node (lf 73735) (lf 16107044871) (lf 73735) (lf 73735)) (lf 7315267629) (lf 128107132035209) (lf 7449976939)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571364) (lf 1080978823360118928) (lf 140203773485231)) (node (node (lf 4093911069) (lf 125358687682646) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 121510733439179) (lf 69826438225983)) (node (lf 12148088997) (lf 12953559225) (lf 1892579) (lf 3326257))) (node (node (node (lf 630813) (lf 13422960712) (lf 630813) (lf 630813)) (lf 3288719399) (lf 1679437) (lf 59930565189709)) (node (node (lf 84023517438318590189256710) (lf 116560447045686) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7010591510958326464662) (lf 117112149942421) (lf 62129655382064)) (node (node (lf 1302559) (lf 139653278580836) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 51133398294605) (lf 3187075)) (node (lf 10847144907794660253702) (lf 55530505183301) (lf 1062977070778040484) (lf 3162443))) (node (node (node (lf 1302673) (lf 16644186232) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 15906611405) (lf 132507057823917)) (node (node (lf 252219172996694024) (lf 128655343566906) (lf 252219172996694024) (lf 252219172996694024)) (lf 106115288719541) (lf 119311441748167) (lf 16712130791)) (node (lf 14966579351) (lf 69823216705591) (lf 8523604059) (lf 3293453)) (node (lf 26940786647049) (lf 56629748359235) (lf 9076870068535266394310) (lf 3309947))) (node (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 14966972615) (lf 69826438324327)) (node (node (lf 7969822186296669536392) (lf 119860189937736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 136903762043081) (lf 1121531562716496056)) (node (lf 1466533) (lf 140200551866551) (lf 140202699579551) (lf 3211553)) (node (lf 8560118009301034107016) (lf 126458200129735) (lf 132506789388489) (lf 16643981317)))) (node (node (node (node (lf 1122313) (lf 10201735192) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 8560262138234951729288) (lf 130307900137643)) (node (node (lf 116560313417877) (lf 116560312827956) (lf 116560313417877) (lf 116560313417877)) (lf 846777897163456660) (lf 14698586323) (lf 9372026984762366017710)) (node (node (lf 6241624093) (lf 136353804124246) (lf 6241624093) (lf 6241624093)) (lf 855787295844221082) (lf 122610245066907) (lf 17114718431)) (node (lf 15369412773) (lf 12953460897) (lf 7248584772) (lf 3277119))) (node (node (node (lf 1417361) (lf 14362484822) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 6241755205) (lf 13429734148749316948012)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651826838) (lf 121510330671253) (lf 16175177961)) (node (node (lf 4228112407) (lf 139653412798566) (lf 4228112407) (lf 4228112407)) (lf 12685107357) (lf 12839352759550854397980) (lf 3260675)) (node (lf 100617059377319) (lf 97926681079912863791333380) (lf 1892455) (lf 3277149))) (node (node (node (lf 1695903) (lf 98966247473176) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 6376005711) (lf 15906676909)) (node (node (lf 101715094462613) (lf 13423345736) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719529) (lf 135804250415255) (lf 17114783959)) (node (lf 2214846493) (lf 11732696719070832476190) (lf 6376054815) (lf 3244303)) (node (lf 252227970163572744) (lf 47834057990211) (lf 9076870068535266164902) (lf 12080021509))) (node (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 1532083) (lf 1712209) (lf 69826438291503)) (node (node (lf 32437539397651) (lf 131954818023496) (lf 32437539397651) (lf 32437539397651)) (lf 9150418326558640242840) (lf 119311307448473) (lf 876635)) (node (lf 1859751) (lf 140200551833759) (lf 6376104017) (lf 3195173)) (node (lf 102816082665643) (lf 43985364631620) (lf 128108474212521) (lf 11274616839)))) (node (node (node (node (lf 110512261243017) (lf 12080783412) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 12175256455500821782594) (lf 1071986469458690218)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (lf 34088619008038) (lf 51132995510293) (lf 1974385)) (node (node (lf 14832345243) (lf 128657491050586) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 999920078253867162) (lf 2089209)) (node (lf 125906229502117) (lf 40686628405315) (lf 59380406452260) (lf 3195205))) (node (node (node (lf 1679533) (lf 15302008932) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 13758980293) (lf 132507057873069)) (node (node (lf 117659959279767) (lf 139650191573046) (lf 117659959279767) (lf 117659959279767)) (lf 31339772813337) (lf 990909030104334484) (lf 2023651)) (node (node (lf 10805829787) (lf 136355548954736) (lf 10805829787) (lf 10805829787)) (lf 12953559213) (lf 14832853197) (lf 3211529)) (node (lf 15503581351) (lf 125908377215173) (lf 6912786470) (lf 3342701))) (node (node (node (lf 139273) (lf 109961363914776) (lf 139273) (lf 139273)) (lf 106114751766697) (lf 7449862223) (lf 69826572574827)) (node (node (lf 88520954912905) (lf 15302393956) (lf 88520954912905) (lf 88520954912905)) (lf 136901614297241) (lf 8191327264458147414166) (lf 16577650871)) (node (lf 106113677910169) (lf 106115691405471) (lf 69825364418639) (lf 3195157)) (node (lf 128105521160357) (lf 98531217785703672605851654) (lf 128108608659657) (lf 13422362629))) (node (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 32989107363860) (lf 5436448841) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 119860995244116) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399003) (lf 1117012018962530456) (lf 1941725)) (node (lf 1351717) (lf 9371810785588751483038) (lf 6308986960) (lf 3211559)) (node (lf 12550791339) (lf 128106595147973) (lf 136904835670185) (lf 1572871))))) (node (node (node (node (node (lf 172037) (lf 15301640199) (lf 172037) (lf 172037)) (lf 1417261) (lf 128107668906181) (lf 9150666052579047833768)) (node (node (lf 99516339658901) (lf 131952670539816) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447589) (lf 114912858317001) (lf 131407411994831)) (node (node (lf 119859250970779) (lf 136353669906516) (lf 119859250970779) (lf 119859250970779)) (lf 103916399648939) (lf 122610379350227) (lf 8523735135)) (node (lf 10773132750418941878276) (lf 12953575609) (lf 15772459235) (lf 3211569))) (node (node (node (lf 368657) (lf 1572881) (lf 368657) (lf 368657)) (lf 15906349229) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 47832446984211) (lf 102266795671606) (lf 47832446984211) (lf 47832446984211)) (lf 135802102669479) (lf 50583239688212) (lf 62129789829168)) (node (node (lf 14832345237) (lf 128658162139236) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 6241869909) (lf 1974465)) (node (lf 56628540153895) (lf 55530505150531) (lf 128108474179749) (lf 3211591))) (node (node (node (lf 647199) (lf 16107044881) (lf 647199) (lf 647199)) (lf 16040452263) (lf 15906513101) (lf 15906726061)) (node (node (lf 18143619751945) (lf 119859250413626) (lf 18143619751945) (lf 18143619751945)) (lf 66524279119913) (lf 6308945942) (lf 1728691)) (node (lf 12819095707) (lf 1564735) (lf 1826911) (lf 3195149)) (node (lf 26940786663461) (lf 125358554316997) (lf 135805324288167) (lf 3162491))) (node (node (node (lf 1319057) (lf 126454038577176) (lf 1319057) (lf 1319057)) (lf 8855301943827497287824) (lf 13893198023) (lf 62129856897071)) (node (node (lf 6789122479188201341064) (lf 17047224446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 119311441764553) (lf 16712016089)) (node (lf 864779649611399312) (lf 140200686117023) (lf 140202699612367) (lf 3277079)) (node (lf 8560081976655523119240) (lf 127008023109831) (lf 136904835915945) (lf 15435874309)))) (node (node (node (node (lf 188423) (lf 16643981319) (lf 188423) (lf 188423)) (lf 4094009381) (lf 8560262142083443769540) (lf 495455339819909162)) (node (node (lf 98966516727957) (lf 102266661453876) (lf 98966516727957) (lf 98966516727957)) (lf 846777897163571348) (lf 1080978823360086160) (lf 140203773452495)) (node (node (lf 6241394717) (lf 126458199326806) (lf 6241394717) (lf 6241394717)) (lf 105015911276699) (lf 121510733439131) (lf 69826371108926)) (node (lf 15369314469) (lf 12953559217) (lf 1925347) (lf 3277117))) (node (node (node (lf 630829) (lf 14227767313) (lf 630829) (lf 630829)) (lf 4228259887) (lf 5167996997) (lf 59930565189677)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651925158) (lf 121510599237829) (lf 16175194349)) (node (node (lf 2214846487) (lf 128658296356966) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 51133398294557) (lf 3195139)) (node (lf 11745435815) (lf 55531042054213) (lf 1044961022799544484) (lf 3342667))) (node (node (node (lf 1433745) (lf 17046683665) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 8707854109071898132676) (lf 16175177933)) (node (node (lf 252219172996677640) (lf 131953878499386) (lf 252219172996677640) (lf 252219172996677640)) (lf 101717107974313) (lf 122610110881991) (lf 16712130775)) (node (lf 14966841503) (lf 69823216672815) (lf 6376087583) (lf 3326221)) (node (lf 252227970163589156) (lf 47834058006599) (lf 9076870068535266394278) (lf 3342715))) (node (node (node (lf 14295127719955) (lf 139648178307096) (lf 14295127719955) (lf 14295127719955)) (lf 1482931) (lf 16040714439) (lf 61030076833871)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 119311441666201) (lf 1040491)) (node (lf 1859749) (lf 140200551866543) (lf 1004422578034032798) (lf 3244321)) (node (lf 1400875) (lf 126458200178887) (lf 132506789388457) (lf 17046683653)))) (node (node (node (node (lf 40134926082057) (lf 11274616849) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 8560262142083443769480) (lf 131407411962059)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 10805813403) (lf 139652339056726) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 122610245001371) (lf 17114718399)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 7248584740) (lf 3309887))) (node (node (node (lf 1679505) (lf 14630469649) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 7315497029) (lf 13429720636300764741676)) (node (node (lf 100066162573463) (lf 128655075131446) (lf 100066162573463) (lf 100066162573463)) (lf 9076653868811560468630) (lf 990910679573217476) (lf 16175177937)) (node (node (lf 6375596055) (lf 131957099724906) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 121510733455565) (lf 3318163)) (node (lf 127005338443943) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3342685))) (node (node (node (lf 1695919) (lf 100065759117336) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 5302214727) (lf 8855504637150434525356)) (node (node (lf 119307280507029) (lf 14228652116) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719513) (lf 135804653068487) (lf 17114783927)) (node (lf 2214846489) (lf 11732696719070564040734) (lf 8523604047) (lf 3260687)) (node (lf 101716168335497) (lf 56630687883331) (lf 9076870067985174806694) (lf 12214255621))) (node (node (node (lf 46731190509587) (lf 12886278184) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 5436465229) (lf 110621361574202983892762670)) (node (node (lf 32437673615379) (lf 136352864600136) (lf 32437673615379) (lf 32437673615379)) (lf 9150449853405433495704) (lf 136903762026649) (lf 876603)) (node (lf 1466539) (lf 7084410014100092207262) (lf 6376103969) (lf 3227941)) (node (lf 12550774955) (lf 40136872591368) (lf 136905372803273) (lf 12080021511)))) (node (node (node (node (lf 92369178460297) (lf 12214255633) (lf 92369178460297) (lf 92369178460297)) (lf 12685025453) (lf 12175328519692063703115) (lf 1071986469458493610)) (node (node (lf 47830836387863) (lf 128654940913716) (lf 47830836387863) (lf 47830836387863)) (lf 34088619008022) (lf 6174711876) (lf 62129856946257)) (node (node (lf 10805813397) (lf 131956025983066) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 999920078253801626) (lf 2089201)) (node (lf 1026919682631073957) (lf 1613893) (lf 128108474425541) (lf 3227973))) (node (node (node (lf 112161730035856) (lf 15435874321) (lf 112161730035856) (lf 112161730035856)) (lf 11745452199) (lf 14832738507) (lf 15906726117)) (node (node (lf 1253401) (lf 12886425658) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 990910679573102740) (lf 2023635)) (node (node (lf 10805829783) (lf 139654083887216) (lf 10805829783) (lf 10805829783)) (lf 12953559197) (lf 14832853149) (lf 3227913)) (node (lf 15503646887) (lf 125908377247941) (lf 60480052314150) (lf 3285391))) (node (node (node (lf 270353) (lf 116558433779736) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 14027448523) (lf 62129856929871)) (node (node (lf 101715094446217) (lf 15436611686) (lf 101715094446217) (lf 101715094446217)) (lf 106115288703145) (lf 9076798002144061571222) (lf 9372063017957162926262)) (node (lf 106113677893785) (lf 140200686117051) (lf 69825364418591) (lf 3227925)) (node (lf 128104447385737) (lf 98531217821735768159698950) (lf 128108608659625) (lf 14227767301))) (node (node (node (lf 46732801155093) (lf 119858042454056) (lf 46732801155093) (lf 46732801155093)) (lf 30789882642452) (lf 62127843418185) (lf 140203907735783)) (node (node (lf 120409073901723) (lf 125358553464916) (lf 120409073901723) (lf 120409073901723)) (lf 4228358203) (lf 1117012018962432152) (lf 1941693)) (node (lf 29140078370853) (lf 9371810785588483047582) (lf 6308986912) (lf 3227943)) (node (lf 15772016811) (lf 110514274869385) (lf 9150666052579048063176) (lf 13422362631))))))
set_option maxRecDepth 524288 in
private def p2167779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b643a38a1d05721cb44168a530746120c41886ad0d4a13ac3518661102a06b404c80030efa1cbe3e5872e8e5b01ac03285e907ca104a351c2090b261fc43e8805b14a60eb424188310d4a13ac32f865d0cc22054428829d013a0d1c02587510e5a1d1401881590d4528760be806900ca06cc0f147478b2621040be806900ca28743a381ed0bd220b4529883109d61cc440a4a1d8b2621040e2817d0fe21f44034806500b606840f381e30bd20ae44168a53075a120c41886ad0d4a13ac1048231102a06b43bd872d0e8a1dcc018818700f6056406447378dc221040be806900ca1cdc0d081e703c617a450e84fe8e6f20d4370817d00d2019c0328737012e028440a8a7505720afc0f680e7103a17a404584fa94eb20d40be87370142205404b86e1053a29d450ec2eb10511a8e32c86a3143a1c6a3a9c753009529d61a3806900ce01940f680e70bd201c427d808b103a09f418e839710511cde41a84c70a8e154c42887370e8f0ae415047378da601a403281e303da171438d834705451cc616182a08e57028426443f3908a29ac42486270cb607140be87f10fa201a4032805b0b2a16ec2dc86a50d4e06841cc843107e6114c10481e30e8e0ae440e818705ca0b3c3b987750ef22054410872d0e621cdc53a872b0e7a1e84001801b076601d40654a7f89061a923a3c1c50fe21f44034806500b616ec2dc86a50d4e06841cc843107e6078c15c8a7f0e621cbc3a3879d000600c41d9807704fa04542504a7f845a016c3c3825294fb02a414f4a6b94d6211253dc07b04f929e640a8a7780fe128a53ac7f10fa2016c04c809d12b129ce0d085ba94e305f4312859694df1bbc4224a6d909229ae38f8a5c94d3189c5294a678aa61312532c527093d298e3a2803094c3060c4dc4a5f8e42214252ec6ef10a1296e034806705720afc52cc39706b2208252bc1eb0372208252ac07f0941294e1d7859492d71cb44b54a5187a61312527c07f04f927be24b89ee8f5b1f243d64a4d887a0f1a525c4950a39292616a8a47837207aa4f1c33f13c5291616a82ae8d030f9c3404a4388920f02520c449078d28fe2c285ae947b0b1400b80ce9477148c28d853f020125ee29f897a94730cec1474a3787c6173251ac1b1056528ce13982b08d031a042e64a318342175a517c5490afd28b60d0829c93bf06842e747ed93be1fb250ac6630e1d27fe2c585cc93d30d9415849e589e21bb23f0c15301dd166e04b87d1017e277c3f687e101421f5c2cd82b905921f543ed826b142a1fbc4ff86f30de21bbc3ec87e30fd20cc407e828f12c2288c048459b8fc202843eb80970b361fbc36b89e90fb5166e00480070de61bc437787d90fc61fa44f2800b00120cc44f587df0a721c0c312863f0b361f92515c04b06a628a63ab87bf0f29289e0d085be93d30d944f489fd939e1f524fdc3d30b71272e2c386c88fc3277c3f680970fc2272c15c82c30fae1f6c36e89f513f9272e3f087db13f6002c00386d50fde275437986f10dde1f943ec87e30fd218fc19587030a72272a4fdc7e10fb6002c004800704fe128c3ea87df092627ec37986ef0fb21fa41368a258b1e1b22511c5390e051d6e136832505191ce602587390eb528862418580943f1b1430e4a1d8a8e1602325c64b007d286e12183129433155c3874a17877a16aa328c64f0ca1285636b836513d1284e33185b8942327ac3ef4a0f8cc616ea4fac35913e928360dc85ce941709c41b6831494130f942e64a07848a0162328c651007d281636789b694070ee425b4a018ad601624ffc9ff06ca0d643f786f30fb127fe4fc89fd8fb21bcc4fdc7210fdd27e6138832b062927de198831493eb09c415849f3851616c24f8c6d104d60b4c15849ef8ac2109c29149ed8caa00fa4f5c00b000e128a4f4c26b059a0ac24f3c56509c9279613f87d493c70cf401f49e189060fea4efc7250fb5277617386ec93b70b7c0cd81e493b309bc14649d78fca275600580090b31274e2b184e493a30f442dc49cf8012001c13f49cd87ca26f24e5c4a30fbd27261ec84c508ba16e24e3c3e50ba527163aa89c38f8a1ea24e0c55b07b213124dfc3c90b7126f624984e709c126ee13586d105a60aca4dcc3af0b3126de24984e909bd26d62d785ad08960f024d5c46f135526ce348846f00b126c61018622935f06cc2f385d2935b1b3436449ab849201624d4c0fd01fe07dc0fe803f084201624d3c441043600fa4d2c1fd0635268e0d385ba93431b1c184851c933f07d418b499d873e127a4cdc1f7062526662c486c8932f02a40538958932b07dc18c499380e212824c8c17d0b61263e36a83710ada1c6a4c6c07104fd262e18a814f0a3926261ae8314930f028414f4985875e127a4c1c1a70539260638886c892ff1b4c2c586c892fb06a44aa4967800606144b3497b8a7a00fa4bcc33512c125de13a831892eb18743118227088200fa4b9c9610c391d4e3a98971806225be398874692db196c2dd496b8e56000a4b4c00312cf00c439587c90e89259613a831292c70f2426249618c8e191401f495f884e159c28d495d84da0c9418a495b87ca136a4acc1a912af000c025872f0f961d4a4aac7530095254e16c80ee92a306cc2e9494f8372174a4a6c18d0521252e04584ba92930ae414689479152251615f889092870464080804d007d) (ReplayFast.packedGroup 6 0x131411a899700da1554055c04b01561d5c3df876696630f244148aef0a722c6c14184c10a4a2cb427d84fd0b6a20c4035806700ca1c844288553093e131c1cf80970826128403880e705d61c9c3004b2d907a2cb44184b2f812e1322596c5b5098201ac0328051093e0e7c1d7882d07de1042595c4c5078e2b9a594c71d10a12b9e035806507920f4c5734b2784e20ada592c1690ba52c8e0b485ce9643163c540428385062c7e4268b1b8e4a20a2575c4e715d52c461a38ae0850720d41418ac295d31b240bb861c9547163c55e44d584e62662141caef0a722a8c34e87f100ce019402d804f0fa2014429288311636208414186bd0d821b6426a86d510821a6c42886630dde2114574870f0ab2155c2dc85bb093e12841cc807112b201b403a829f102a0ae40734ae995de0d1c1a6882510520cac4e2c6fd16210a0e5518283138a2ba2582c72106ed27162c7828395de125c14186c9138a2bbc58d8821092e139404b8275104a09bc40e82bf053e0d34576428395de20c424b89c500a200dc1e4828307ca0f0441684830d9209d41fa83af107a2c7c291842b0c7e2c1258fc04d00660402141cb1b15de2a8c24b86c910820f24370805107d613bc200882100d201942de85b90342069c331881910a207ac0f3872105060bca58dcaef15462c6c36e849715792c7603f84a69637163c574c2e315d12c6613886c8962709bc3644b118c36144418a4aa395de125c4e28a9d10a22a8c26e84df07921b645884aa3953a21444e28aef092e14e44188aa30dba136c1e48a1310820f94416848304e60fd44cc83af10792c4650988409547025c54e88510a4a2bbc29c883100d2019c4108b110db2210458c829f068e0d34412882906560e5c58982eb15460a8258cc06700ca0ae41618815162f264c0784b1190422a74428806900ce013c0268b1105720b0415f88291032207419d839707022c560c6875a9623208404b829f1042025c577849700d2019c1a3834d104a20a4195839716262c441504b13809a02da588c2eb1032069c4208b0f8b1a2ad2575c6d915d52c360c1827e961701ac032805107de105a584c0e910292b460d985ce954f2b445538820957f0b7c55f4b07802e0fda582c16d0b612c0e1e98b0189060fd257fc6e30d912bf62a48aae95f71b5426d4af98926136a171c2e310892bde2ef85aa95eb0a7c4cb829c95e71d540254af181420f4c2644aef90721bc4576ca9d10a1295e1658a5710312bae249895a95d3162441e4ae7882220b2572c20306250b8e1718ae38c4e165a570c097053d2b7e101861c95bb080c3104adb834e0a8256cc69b0c352b5e136831495ab0d1c569c31d072d2b46033806505720afc161881d102a13ac04580f0938b2a744e28051009a14e42b84acf8cb616e2566c34705392b2e2c789b0958f01c45634ac985e2022c17b4ac7873e12ea54fc1830b2d271601b8033153e27142b18544938b2714561cac310912b162c7861a95871c9c4144abf833607b24e2ca9f006e00cc2a284970a4a271455f882095831bcc4124abf8dba214437788450de620941388a24957b09cc36449c590a220c42a389c4957718942ca4ab984ea28924e2caaf0de62094377884509821fc402d849f0afa11ec55b88410cc61c3c2dd85b904660d441cc83db138a012a55bc6d90b162ad613a86c8956713b43764ab180fe09fa557c4830af92ab60c1827a955702cc16b80ee954f019c03282b905922a9a554c58b0c352a9e40a8aa5816603ba551c1a710312a860778814953f01440268573153b1c844144a998306166254bc04d0066040a548c0a1098d2a2e04b84c695130ebc2514a5780d2019415c82c314ad2a1e0df85d6950706fc2e94a8194ba211250ec42b0a45274e36a89d28d47120c35643f380d201940dc81e285c721141f988190d460fcc40c82e3030620740be8845143a20540458a96943b0fcc40c8183103a05f44228a9715020fcc40c8a83030620740388a1d01422a2250ec2b90196072441482cd054220823a2c2a10392032a171c2e315020fcc40c8183103a1d14422474781220a4a351c1830d4620723a2c4c102fa13f43a2874701c62872540c3f31032060c40e8845106a2a042758a87106218942c9849f0a4a1a8c3814a8182fa0fcc40c818303020b8c5418a8b006602445404a8f8a4a1c0a540c2e307e620640be8183150620742c88a8f150200dc01a829304d61c0c17b87270cad2a3e1f98819030620740be8a8e9517205441a8819103a2a4417b84e7105a005c249884506762a6425984b115161cdc54dc72710912a2e1d683a315152a664228a978e8a0a4a54ac39f09792a4e3128702952320741668828951f09bc3808292951b069c2de4a8b85721fc43e8805b097a01c40678a8b02b225a2545c2b901960264544c829059a2082543c4ef09d620b45298830950b01c42514a8387e620640c1881d02fa2a04422874505192a0619d882894eb18b4536c3b10b2929ae0488294943b1a8c14942e387e620640c1881d02fa21143a282e30e8f0a34351c3310d450b8e17188288e8b09b4351c6f710490fce0be806900ca0fcc42086a3109a179c37581ec8d471a8c4228a6d0e6f189c2ca46a387e621040be884500d2019453588490d4620840dc81e305aa20a2396c08f09791a8e2c9839f108207143f887d10e6e)) (q (ReplayFast.packedGroup 6 0xc4a3cfc7c50f3d27fe47d8b85072a0ae45a788ad05be22541c683f1038a20bc4008721121227fc37888fd092e2d7450d8b4512020f9450081a10b1a174a5a2ca0f03522d1250dc8fb13fe0fc40e2882f100208ac5a2890107ca06dc2e985d50d8a286a5a2cb4514252d7637888fd092e20c4313890312ca08040fd8b5d12f6146c4d4851c93ff1964331865d1202240c1f289fe970f08bc116829c970b0e5415c8b4f115a0bac42f8b8501420a7c39089090e16131a5c2c5fb120a17a4480839503ba2d3c45682df112a0e341c982eb07e20714417880111f62d1c4848a0f1426198c0d483c90de223f424b8b45170a2d745c384e4972308041894b458b2e165435386a5030a0e64129847b16892e1641886250c4e1c0c481897b040208a25bdc31d162b01c413e479d8f961e723c4c11901290e565bd8395169e22b43c48b85162a2e445c7c01d01cd2c565c786c116f60e3c18a8119162a02525bdcb8f173a1b04418832b16f52e763c487211212154c48488310dde240c195839702a6057c2bf8961151d2e6e1018974972f05cc0b883129723217c5c4c0a117112e3e3c48b8f172e0984482872112122e440d08a0f036624025c8c7211212154c3778903172224042c589630ba52e6600e84f901dd2e5e5c78261120a1e242f48b9112012e560508b5297232d3c5c888ac971f0cac5ca8b4f115a1e241cb81530e4a241c5c781eb0e4224245ab81a1141e24040db8b9710be02843984b979062057402c83e30dde240c2c586870b992e565a788ad0f1217ec48285e912022e4641787df10021c844848a13141e0f641eb899716a52e3e00a801d10be028416180cc970b2e3c1c7878909822d3c5c280bc971f2d3c3c484c106560e5c09f80bc9717085c1894b8996a62ace39089088f132d3c45688fb0f1224041f285e90db22544559858516fa2e2c2e98895120e06840db82bf140320c4150809714012dce32c865d17112ace47d878912020f942f489510db220c45b98259156628062728a0116ba24225c4c9ff1205280638a8a0092a31b64361895095672dcc1c788fb0f12240436c85e907ca2d3c45680971566241c5c4885f058602dc0a283150d8a174c0d082a0971313bc00e8b7f882e105422183c696e723ec3c489010bd20f94390890916e62dfc36c883106562dec36286c70ba613940db8b5c96ff1e244808b73169e0cac5bf839695671b642f48ab296e717a400e8b788f1323ec5b9878910622e24126826104ba0e3c48287211212198c5c74a018daa28025c4c5f516fa22545a788ad1716241c15f8b9117112e4e377890294531994333804b14520d525c8c4ef003a03b40778071072a09fc0be81ec8f131e24390890916ae20c43318b89049a09741c78b8f8d4e18945c74b8990620cac5c44a01931e280438d4b8f8e0625ec5ad4b5d90622d7437880590aca23f25c6c6c715c92e2613a8b7a89bb1afc26e4b7b862a2d941cb478991fe2dcc47d84ef003a03bc1ca8b7b0f112dae13683128f1313bc00e80ef072a2d3c456882f0fbe241439089090cc60fc40e28b6b0c6218cc5078a13034206a41e481e302fa16641cf8399076610443cf84750f8a1aac3c48252970317f43764b7391f62dcc2fa8b4f115a2df444a80971712217c15e82a103422e025c5c6cf15652e265be88950bea13bc00e8b89120e0afc15081a103d607a41ca817d131a03c25c4c6cf0dd92e065c08b87816e2e160a28b8384ea0c525c0c31d071e2e025bec19b0eb52dce3908b7316f92e0613d817d03c92dfe09f80b696fb24241958b4f016e05145ba831696e700745b9890504c22dee2fd8b7983da05a40f54b7391f6007405888ff0e4224244188b730d820cac189831516ee18943138703120604740fd897b02052dde3318b6a96eb1bbc101890296e71c8448488fb0dde1bc448188fd16e3163c5b7c49715692dae2cb86a70b7605f45b54b6d8ac61c6a5b5c24d16d306840f14b67892e1b225b2c13d022e05825b1c66316ad2d8653982ac969f2d3c5abc72712092d3e5ab86d712121b6c480866305aa1b7447d8553169d2d7e353817d049a078a5aec56116b71bc447e4b5991fa1bc44844b5785aa09c45aac1b1055d2d4e2a984c696a30eec2d54b4f8b76131c0d08097055925d618d8313023625d2326c6250d59192e326864a969b14743638b4b84060c6a5a4c25300961d443c24b478e42235a5a2c3db16871e143d2c7c90f492d060dc82ae967f06fc15b49b7807600e432b437b8b0a0f8c2e943798296053c4db42b586f6014c1bc42ad856a1b041564a0d8db62832541c58d0db62a0a59ec5430a8200fa59dc5510b022ce622984c4966f00ec01e8344966b053c1be4b3385220a34092809096630d8c05782b0965f063c2d64b2d892613a425c47a98856147a3a8c7c90ea10b8e41e8b2d16362bbc14185391062130403580650a4a127c171839f075e13f44168411079213142a98aec85c721041418aef0a7220c4035806700ca149424f839f075e0ea441684a100e21ea42a9885105c6104407483c9165d1ea605f87f100b61314263857d0afe114c097810b07ba1ea43e2876f02b50b8e57786d30e3e2124171858b0d0a1bf4574c61b0a1a2ba2596c28315de14e441884c1163620f43f8805b0fa2149459684fd017e2cc424f83a9094216e44e485bd0992) (ReplayFast.packedGroup 6 0x14c423e4c018c6a00c43de43df87320f7a5ffc4830cba1a925fec83f10121d4a5fdc183158f1664563827e97f302cc26f4bf7834a255a3cdc7510f352fd6294847d88fa15f218fc31f02fe09ea5f9c7a50f352fc649b848311e52fbe23783e897db2a4445c4beb877a23e25f4c4f5081d2f9e12786aa97cb1b141584085810a000c3b04be389060fe25f0c06300be160241cc83900b12f7e3798bdd8df2248a5edc15b17b31cd43b84bd78a622f561d8849e97a722642a4889697a3149c2504bcf90ee0b1c4484bcd979a0b04163888c979b21c415f887297971bcc37888c6978f2f1c5e4c54d0aa6242a5e3c9170a92248a5e2c46308da105a5e1c48108f61d4a5e0c08d06720a3a5dfc0a109952ef65de88730596215a5dec2c30582214a5ddc64b007e2ee61df85b0976f090c123817a976b06f42eb4bb3840626a430e4bb188c6123a5d7c14902012a364458935151a22f25d6c4710d362eae02985729753163c5894ba78d661ad430d4ba5829a02e25d1c3b908212e7e13786c902de0a325cec26f051d008e0328022968b04042904b3f90c6028445849f98976049c25b49af811603aa3e7c61d0f9b05ac2d847cb878612da3e4c4f30bca1bb23e3c61b0436188a3e2c1810b2d1efe36d8b3e8f730d644fc47b38d9a26ba3ccc2391689006602e80188037017400d4019801a006200dc00d003500c63cc80308f1b1e643c647438f321d0a3b4c7990ed1012e3dc804a8e831ee43a0474b8f7e1d2a39ac7bf0e69000e3df80028e671f1439947778f8a1dda3b2c7c50ec91d7e3e2875e8e7f1f1439f47838f961eca3bac7cb0ee91d763e5875c8df71f2437d477b8f921e0a3acc7c90ef51bee3e386fa8eaf1f3c37d474f8f9a1bea025c75900951d2e3ab804a80631d3c01847498e9200c239ac74b0061000e39a80028e671ccc0014a298cc628a24cbc00f132d256600889589733196c4fd437b8bba0dea59fc273167d2df61778b9893631b6c4d84b418db62d02598c2d7166127de13689f6939f0afc4e740ad801e02b20adc05f02b50216003808484a7018412941878012061a0c4c009031106b600881ac835700440d543db80260f6a1efc01307bd0f7600983dc876b002c1da43b380160eca4d7c58d135d00660028018890b018c242401b800a006a041c00701050de63678378968b01a45a24b7585be2df24e6c6d91399123e035848e892301ac248448d80d61232131c06904c5099e034826684d301a4134416580ce05920b3c06702cd0586033816084cb01a4132416380ce058a5b2c06716c92dce21e842a96bb17cc3764b45842a09924d8c27116810e4e393839306be2424418835b06ba01644d8839306be1c941c2890516ba1afc35e8359115a2424418835b06ba01642288347038a20bc40089010dbe2dcc33184c111fe2dd45cf8895168a1bbc31286f1173a240c47e81fb1743109c3104b9f90620e4c1ad835d00b20d7c484838716ba1afc3ad8197173b20c437786f1120623f4213897b0ac2146a5c4c3e70bad26c637786f1120623f42c58687084e26c25c2c4270c352dce1c9835f121220c41ad835d170a01625aec727120a0e4c5ae835f121220c41ad835d00b20d1c5b988e909062e2437886a50dde23f43128903171b109c2c586870c352e261c9883106b60d7402c835f12122d745c486590cba06cc481858b0bad2e261e483e714ce23ea5b9c3e30bd22dcc38786ef0aa6240c47d858b0d0e28225c2c8310dde1bc448188fd0b0e18fc21386210e0607ec4bd4b5d8e4e24041c98359115a0d7c484883106b60d7402c8451068e07144178801120a2d744748b758cc6120c35586a5141e1c3c10681a916c715645a44b5d92020e4c1af8909120a198c1ac883106b60d7402c83470e1e2d7437885470aa623f447d849709de0f8405b84e496bb1c3c37885470aa623f447d83e1092e136a5abc01d01e11a0636c868094131b645044b4f8c2a14825a6c6d90d912b960cc85ac956709d45724a8f82920c524d4c63b0c7a00fa4bac6250d4d1dfe0fd83128ea31d44025475588ea16021c9c39316ad0ede1fc83fb07320eda1cac237046a0a721c9cb4f115a26a4175885f15660e4c5ca88fa87272acc1ca88e913520bac42f8b4f115a0e341c9883109061d5437886a511fa18945ae88ff0e0625ec0cc822903f62e4a3aac483057220bc40086590cd6198c334865d1202240c36c8b8d0b1625d40ab804b0eaa1f143bf8a8f0b9e17340d083c9054203141fc4a8f92020ae40e2880103b2175c1e483f9018a06b41504a1f822609f24d4c39511d21c84484832b090626a435286ab0c4a09341cb8153151e160a4d4c32b0cc6240432e89030b1619641ca88e909062e344ba8153072e09343568625040628024bac8310b02160c2a3854d0a4a23f428d8b4d135209d44ba474d80621ee43a649ff81420af4150472f8e5e000a3d0c7b90f410e565a788ad072a0bac42f8b89072a0e3447d89ff0d821b541898b75121127fe4ff8721121223ec47f86f111fa125c5c982751395286e23d86aa93ff0e545a788ad05d6217c5c489ff072a2d3c45682df112a0e341f881c511f61b6436a890114362d5c48488fb105e20045ae8b44943727fc36a89090db22d8c48049ff872a2d3c45682eb10be2e244ff496f84a600c44b7878693ff27fc5ab4a01943e))) (q (q (ReplayFast.packedGroup 6 0x18c02e83fb1055328e39388d6994301fc0654c9f87fa0f0a64ec18315c5326e1cf8a849933060c0e84c9780c6018435549ed8ca627b264acc25030620ea649c013001e13223d8c0310f61314e2c28c52991b09443564c87818e31e637988a4983713bc60d4c6d98da1872626c4b7189710f41e14c418bba3102063c6f3063e031a609c14502012fae1e983f4863f1c94473413791f2294449a40c78de6222c42788110fde250416380c712120c7c6258137125a060c13f80790b2e166421b8993875225a23b3c57d0266160a09bc6f317d61bcc06387670a8e164444589411212312c18f82c710a2213c40887ef0e5224fc4c985250dfa1bdc5ef84a114aa127c49d897b00e221bc1cf8587181a05f40b5827b0c3a188417f865918c61d343dd86371826155409b8917053e313445e4c63890210dc3524993911624fc2a3859118960c7c428884f10221fbc37b8bdf127618fc2c38a1f063a278c21684250e9a188430d851f0f7607bc32c80f30c6e0c0409c8c128ecf1bcc5f587668fc317b41e04767911625044848c6318960c7c16388510e5224fc3f089930a4a149c3b389230dfe278c24b86f71276161c21286210c36146c29082430292158402c499390de213c3f78aaf17b215fc2be88f902a6120427787350ee2056c098829f117a0b5c059899301d51f86394893f111625044848c6310de312c18f82c710a2213c3f78917098e025c5ec85250dee24ec31f8587143e0c744f1838d04f61f840be88f9077616c2631cc87063a29542928766818f1bcc0638beb8e4e239a3cbc3cb09891d9e50f82378dee24ea063c0c70de6250444582c70e5208dc3cb8766810b30e404247978de621bc445893f0f2e2f7a556c3bd06ad1e5e16388510a722ab438186530caa00fc0448c9109d61e5c48b4aad8a72125418e89e3152b09f41df807109791e5e29c849510a2287c381893b0c4a194c32a803f0112324425e84f5073e168c47c848307ea0fec5cc86ad0792072c49a829d150622f211bc6f31116250416382370ecf24b40c1827f00e22f7c24a8a94846f1bcc4a0888b058e24fc5f58237063a1c0437f827b04fa05f403885b10d8612f211bc6f3127e1be411b43578926139c25b423791162fac05f8923092a14e425e8a1f0e06315c32981c994961484234842a818f1bcc4a0888b058e24fc394884f1022031c09c82ff155a09ec13e892d02fa01c4631839f077a23e424183fb07ea2fac0e681c908b21aac11b804b0e961e5c3b383570542130c03680ac98c7321425e84bb0a721bf45e385b30b62139c630c5850c0d2fae1cf83bd18f223e254ac539152a3182190c17d1319031e379888b058e20443f782ff155a09ec13e892d02fa01c41908aaf11f20ef4063886f09ea12fc25d86fd0d8616c2063c31f058e29ec2bf857d02ae031c6418233045e074a190c6f311160b1c17f8aad125a0c7c1908beb0df2126c428884f0fde318c3db842d0866278c64686a497d7222c163832104fa01c418f86f90a4a126c42787ef12461edc24a8435086612f46058bea9923125429c84b8991f125429c8c34991b08dc292886f068e213c40887ef143e24ec32f8c8d0a5225c44aa834b026a22f416b8a33098e245a646c52510de0d1c24d8851109e20443f78c630f6e10b421987030d5a1954126803f02be0e5c16b8c81069622f2645c07101d921e62418878991316b42d885f10781321e1628a4e990b124c24a8bc69907018c5e14c8197c2316c2c04c7f8c3631f637e851a92b713b44ad47c98d9a1f2263dc461091931e62418c0a98ef2ebc2904c75965a315c5254c7388ce10aa62ecc5d0a3531c62d88c6f82d61882636c16b0b5931ae2998c69810212823f0c3f10906008c27d87e10b01319e2ec85850c9216b260cc62518312f662bf857d025e056c2408bd898cb120c557810f0b01318e21c87b688ff11fc31486a498c30b1c5568c07063a2a4a55ec6db0b16125455e4c5f98ae148262ec1490a41316e0ad874b0ee1316621a857c98af046404743df802e0fe41ef83fa97c7004c0068be30ffd315639388b898a717745044a1f8c7e1c0a190c321143d313624b86dd0166137c27284ef08ce008c62683ea98a30f241fc4c4d81660b5c073838b1899313e31f85b094f70c8453d4c4d81661efa625c2c7181d31263358be6988f13d461a4c45903a0162621cbf70b750306060857e9883161450b4c3f892612ea091c12301e130f605986dd056130ee48086631209273e4e787d6987301b42634a338dba02cc51940078ee2056a002c007000a166c0654c37877a16ca61ac3bd096d30ce0ad8b3a97f31b4424b84f117f1116e22d84c498631b342eb4c2f9142198c44e4c2d913e19744504c2b8ea2255460184a1093e0ec41d48a6300ee1cba1fbc3af07ed0e963a889551806128403e807514c60e943974c298b0e16b2613c4ef07ca1382612c05d00c20752611c231046a073a610c75112aa298c60183b1094d307e3a88af312aa298c60183a50e66307603c84a0874b0e9424f4c1b8dba2fe260cc39f0b61305e33188de982b24a432e892698271a9c352824f178530462c781f90c39303e190808104f930362c386430b61302e00b83fa981318c424086a4980f060c2ce47b780621edc29a4c0588d22dca5eac52d17a9300e299853112e10c7e163831e88fb) (ReplayFast.packedGroup 6 0x9bc149494f8bbe253a4c6c1570afd250e15b81d905611f2e54e8b208f6314e457744ad893e20c2242c10b0f6212121e5c4950d91030e533882d0186154c3cb40c396a61fc43e880c300da1ccc2a989428187154c0618b53012e12b442083cb0bbe20644c687cb0fe2019c032804f009a00cc3e880510dde21144a18aa1188a1ccc04d827d102a1bc418e80e910720254584c539143d2a8641080970fe21f44550881501361cca550c06700ca0b44077494396a6025c256884101860f2c2ef88191286263603380651541250e533882d095a210406183cb0bb221242ae87cb0bbe20645a987f100b6250c04f801715e619ac127870f0466074a4a1c821012e019c032881501de0b5c41447cb895a210406183cb0bb221245a98a67105a1fc402d87d10152029c2a987970aba255c219c34f0cd61c3a1e5cb5314ce20b441e82e30796025c0338065075e128c5848071103a03a440a80a1104209ac37989b9104a05f468740c3895a2104061858b14dd030e533882d095a21045a980971286263441e82e30aa6030c1e5c831009e013402880370de220e424a87ca8187025c3f8806700ca016c3e883af098a127c25183c9079601c40898c3901d2205405080c310420fec36d84330ba606840dc88191a6e07424c6c98d0c7e29ba4c6c4ad10822d4c04b8943009e013402885ab0b5a0e7c0be8b2b188a2c24418898d009e01340288c911b252c260338065094601c403f8b08965706542d6494380ce01944a14b0b817a03ba2eac6bd0ba92b9e36d86c894cf154c26384ad14ce2c2c5734aa185720b2c5504b0b812e21042f488190aa620f4035806700ca2c2c40a80e916560e7c4b18410965701c4027804d00a2128c418808b15323112585c0971082154c0358065014220844b184110dde21141fe8b0b0e1e0d1c3df4b0b8db6162c32c8a8695cf154c035806512c6105a533c4ad108201ac03285dd082e0f245334a578a4a127a4a1c2b901de295c40a44ad8fe201ac032805b0fa2154c2568a51105a250c41884c7098a0f241eb83d915ce105c1cf85f50bda128c40c88491872198c3878135188512b617184ac928716d42608b0b0bda0ef44248ae7142512b62a9883d0dc2250c40a8b2b16d2019c0328d5914a2131c573882d012e12b46a74b69994e16646c8817d0b6a1c14260806900ca060c40c84c507a620b458585fb10921ca450782eb16d1250e41e8705098201340288573165636544a1839f15ce13124a1c0bf009e013402885950c4a1bc441c8035006e1c0c52589430662315a595c0371655365625c804f009a014424a8d938de220e26c8c81d1b1f022c25c4d8d8366079a6c5c5bd07a620b450785fb1091362619f89609b0f0cc45b54d8185220a340928d809b0b09b4146832f865a0cbc01f4d8384de1624148828d0b5a16bc092844b1b03089c01f47c38e721f0a6bfc6c1062a0c6c0948219007d35f619480fd025535e62498d789af716242d84d7989d212da6bbc44d025200fa6bac26d199135ce08b81029ae312f42d482929adf06dc2e74d6d95d627346b5c14d016d35a600580090b39359e36d81bf0b9d28c614e86591461333e24a8ccf1495359624085311a71358e36386bf055e0acc0a580b89ac304940474d5f880e290a6aec03500660d941b683449ab70e642624d59809e01340288495098a152441c4d578252047418b4cd399a612826aac44b0785354e27a808e9aa30e7c2ca4d4f89ea03a26a6c21f04c9352e08d81009a9319642eb4d47824e151425a84b10821351615f827a996711546594d438b161b6c2eb4d418b161b4c2eb4d3f84da0e0269dc6d90bad34e62a9857c92cf0ec41d48966984734dc69d8c231a7134f62648459098d34ee3e289689a732fdc4aa81cf041a25c2611c1a5184616ea69bc18112d1293e1648a4e9a6b0b541ac89b09a670b541564d3181420322697c58b0d12337a696c145017134ae0a281029a530f4c693c54909891d563aa84109a4b02d415b4d2387461662690c4750825347e2a484c69a3b109c33d861a995f179c6574d1b8a3611c430d4d198d16159c38d4d178476099268ac2d71a2702cc4fa4d1186da1c6a627c587189d343e19882928b6f1c3c14e85b70989343624186aa9a170dbc1894d0980f201ba61fc4eb187d341e26c84108abb15741e784c49a0b179c3764d038a922a42680c07f161902761a8809d053d33fe29c8cfd892a12f267dc583019e120c00d4cf98646107639a878e87070a441c1829287370e6c20e4cf787b216e267ac0a9098d33ce1af8cf186560c4a677c33b052533b611e826299d714942504a198cd22862674c5251309339e27784de99cb11ec6154ce38752255a670c615062d337e100861c99bb09fc2c984a699b705642c14cd9829e052418b4cd781e203b409f816298f7105463d841899ab17941f44cd3983a0614668c08113270ec44c94ccf88d21482666c14706ed332e0a181628c8706142cb46418c86190401f4cc981160a3a663c3d707b2255a662c341068600fa5dfc551177d330e10d831899830c5410c831a997f0db41894cbd85a60aba65ac01312e232d265dc2e10eb532e636a856b0d1e1c6a65bc145016d32d622c8cb382722552658c29f04660a82657c1b905b607a2656c07304f932ae2fa801d082932a6270846d07d5329e1cf84b6994b)) (q (ReplayFast.packedGroup 6 0xa0c142406b80d60e7c54d8831009e0134028849714ca20e2035c033105a1f2c035806509992a6e2608283006620b40428aad1079134e1a6829c899b106420984d3099a2c4a40ec195010a20f43e585af19360a423f8c195166500ce01988288f6336e453740378daa124c36440338e42214454d8033103a120c01b8285810a20f419d805b943e29ba01bc5251a720a0a019c2770e4e21243908851050a00cc1f8803700b6198c42083c10f621c0c19588251b1a321a02dc033073e120c1fd872110a20a143f8805b0d562b042a9855d098e1c3c2c08c65018a08bc09a8c5a95832144141870306562b02142c625050a36e44248bff10891696039827e8067169441a8d5d10821b643e58085107a00cc2d582851092120c31285af0d4a19645914d5d8f96021441e80330b560a1442484831b7221143128a5d8cb61a922d2c7cb010a20f401985ab1b7221142d2884109820fc452e87cb010a20f42d786d30f960144594c3e9164916960198085107a1f2c2d582851b7221245cc8844806716944268033106a021441e85eb1092176c4208b2915db0f4c50945a5806620d41f88085107a1f2c3708d5d1b76169457688451b7a214406184fb02da05ac30e85c11b4136f63e586851ab12bb63778aec9b773574042883d0bb221243e585b10c4a36e442284830d4a19745764db9810a18fc41e4d5d806620d44208a9715d92b0e36b827106da0aba54bc55314a1297e13586dd01660b44159403380662b0a142c0850c9220f2019c033163d00d60ca85b080671b8434e8db90e52297c6dc862509820a0c042883d0f96013c02680350066014436a87030b620c740be82850d8e125c54b819502d631141a28d4506363574410428582fa0c743e5804f009a00d401980510d920a1462283451a8a2c644104db98d3a13041418085107a013c02887211502287c6db833b06561a6c41285df190d2a063908a8094bf120c3528659105236dc422865d14bd36de042883d0f9618fc3e74db5851a0a4c17480909b6706541484db1812e2d4a524c085107a01a403285df149136be389851a9b5b01fc15e827c9b57022c6d4c2e50521369e36a8ba89b1b021441e85df00d201940c78d8c9b4b066c16f828c9b47063c2d74d918da61b226c5c1730d9135660b5861c9a7f0cc438149bf937e104267dcc830d592f0e27a84b8977f01c414a4b1b83422b345cb4ad581160a4a4e9c49713a52b4e3a6874e95570b9427a808b16ad296e3a883d9177d1f460d585bc8f1b0ecc3d1878d04a51f0e0d687590f431e1412943f38f8619da171c483018f189c35240859052297c028804f009a1e846228705010a031c412881910520cac6d18a9e810b1bcc41281c500a2013c02687a1188a2c6c4268085102a0b244148591006a00dc171832b07e6208404e872710921f44038807f1062368c3818a590cae2aac3538a5b157b0614105827a955719646ac8d5109791f46028804f009a1e846228b1b109a021440a82c9013a1fc402d87d104fe09f40c28da314b2296c35386ad072a2f0c579810d022a1cfc67d4a5b8fe2016c5c38b4894b311ec33486a487e701a403382d506b20e5a042c82900d2019c37988250656021440c82eb07e62962042c051009e01343d08c4516362134379882510520cac52d80851062016c3e88183153e09ec13f859904260204553c43719f10fce58d884d00a2013c02687a1188a0afc414806900ce019456a817d030620640f181a1053a0a841a38097072e2dec073408596362134028804f009a1e846228085057e208455384eb106a154c27a882d0de21bbc41c8a51108a2af44204085954e13ac41a855309ea20b43cb849b017e2aac69f88210aa60144027804d0f423114414870500d2019c04283f31032031c0c1882504f60d64569408580a2013c0268c450fe21f440be808504f50fce034806507e607b40f188410342362a69fcaab00a2013c02687a1188a2c6c426882900d2019c0328ad502fa060c40c81e303420a741508347012e0e5c073831d1b212b56034806700ca351413f831d00e20e5c58880e695572a9c27588350aa62c6c42684f5105a1e5c24d80bf00a2013c02687a1188a20a43f887d105d60b5c40c882103063514042c27f02220212553c051009e01343d08c4516362134414806700ca030c41a828309262aac553882115aa0bac40c818304fe01c425c4ad580d2019c03280ef01e2025c6c88ad5053d1e86414859105c60cec38187a110520cec69f803314e21d1c1368ac09a7f20a419d859105c61c14034806705c20e5c69f828d02fa35d654985969a7f013c026826b1a7d1e86414833b0e0a01a4033804f009a1e841708cc91aea0e5c13583808f432054414833b1b461c9c4248da50f4209bc6d047a189361e846d388408f43198c2cb8a130b761a9c3528c09073208b410481c704a6120c1d987a10f15369e36c86db106a2e544104da590520cec2ca8da38b220b8c5494da18f96013c02680510de21b2424a88389b3f125c36e86c89b3b05f44dc4d9b8c66298a6ccc31d1b2f25d43814d958c721c0a570cae109c9364e601873c9b2301c413e808b10392c6636e8b189ab3014401b849508522b2a252c39f0949353e04a80f0994f0dfc0b8831a98870b545a0445b88ba116a5b4c19505252c861cf85aa95df115422e86a49543) (q (ReplayFast.packedGroup 6 0x16345894e239b7213ac6c74e2189d6386c04584b908922cf46628e1f832e0a5270ec73d0031386e0458c3e9c33175c2e885850c11385e2c285df0b9d385652684129c272bac2b6c56d0ad601926e1c5851b85384605782f880b315ac38c871500b209cc0e082b709b20a126f4cde90f7d383e07f80649c1b02cc705c2d705592a762738a9c9c1306d415b4e07897627e40474e058e42237a701c1b5055938062938a549bff17a41f28a829bd302d46f44d2586ea34926fec36906d601924a7c585129d37ee16a84e29bf30d6418a436186c60d840324df78b1a175a6fac075001137ce344868700c91dde3bb87489be302d41ba87be968309ac1678b408e771d4439d801a9bdf07ac0f4821d04c937b613582cf108937ae16580170195118623083e89bd31a3c34880649bcf008c27d80ec9bcb05cc0b681e69bc7021c14744e383721b6c15944dd89ba138a6f0c339066e00fa6eecddd0a39377e24a8a4b1bbb146c07e8425007d376e36784e915f11dfe199877e9bb3216c16188a89baf1bdc37a88c69bab06c46b149678a4e259a6e9c219040937460c6828c97df173c5f785d283ff07fc0324dcf8d8e06441a082929b9b05c41028057176e372e2eb85cf0bba0fa26e4c1bf0362181a5dccdc906820d0c5dc4dc98d8e0a4c6de84ab1b8f27b43814dc58632051c0814dbd8d8e0234149432986520c9c01f4db99b7a36e26e1c5dd00cd37063818dbf866a0ccc01f4dbd892636ee39088d89b73124c24a8db912152ee6361803f13da2ee26dcc6f1122d36de1468ac90525368635f86c30d1e1c6c23685d69b1b0d641574d8989ea12dc1dc84b90baa02240828101175e015428d8b7312c21c0c19e88909b0b040c01f814713370ccc4cd4b1f963e227a019c0331b1135de0198d769aff00cc6bf4d81806636026c1c0331b0935760198d82998b00cc66249ed806627b2320c0330c812eee0198bba976700cc5d94b9b80662e6a325c0330c9526a601989a88ca300cc32849e38066278a4bdc03312f526ce01989b2934f00cc4d3401f8066007a010c033004126ae01989aa807f00cc01f4961806625824bcc03312f135060c28597042609ea552c2d9154934de31c861e9a0b00cc29d8537007d2536363894c9a0308941494b3d80662cf2197c033065d331e04382e1173932fe01985e50826103c27c801e92e700cc4b94cb389b6139427780b6993700cc19a8333060a00fc4bd84250a3d210601986db0566174c42085ce98b711ac622c4970a46274c28d8c35823a304a613c0b709be124c0484bfd86de0c4c121871a951f053c547447987a211e41fc4bf78a6e14825ecc033077a30d42d585af13f21134112803e976b1b3468240f588ce10a203bc9710e5e01dc07a806e938f17a44e34b6f831e2eda591c6910e352c7e37788a495bb053c56e4b118de22292580c5dd0b9d2b760a3851c958303f418c4a9d87c2136a54dc5fb10712a06161888c94f31bbc44f4a6f8dee223a533c1a7030d292600e84fc869b1bcc44742a3869a0a8a51bc1b303d1281e21f842a92cf15242be48519192060c43a484d82960dda424c8f108bf0ebc580443b88be10ec2464845836a0aba11dc23b03d521060a589aa907b00740f64839803a07aa41ac24700c90166019856d00b120c61628d00905b0af44c346958c5e190a2eac033023200fa2e8c5d50ba11a4e34980570d2920a65f08bd88013002469b48258012259a410c013198d20760088bf69033017c62d48158fce2ff23e5c06319651ec636c8c26850b16345da42838b1e2b72061c6851a8102161388cbe80d7119c1f54069882a118420c4067946e0196019805880b700cc503405182d20aca027c6d70d9101363678b6e80672c7c4148033105a021441e805b103217d40268831050a030a026c085107a00cc416805b103217d44148051009e01340358c4500d20194393884900ce0ae415f872103d6208442881a10372283c42040679052021441e8033105a016c40c85f500a2013c026806b188a1f2c034806500ce1494141817d03da16bc175839f14f10a0e028804f009a01ac6228085107a09ec18e8a1f1501019e042883d006620b42fa8727109201a403280671042292416a88410e4207ac42881a1141d019e042883d006620b42fa8051009e01340358c450f9601a4032806702fa07b42d782eb073e2c7440a406780a2013c026806b188a00cc416806900ce0a0c13f827b102a01c418e82eb171e2c441cb44ad873e16ca141c051009e01340358ab11889030e019882d010a20f43e58a1680b7071441487271092016c412872100d6321a02dc8290e422144195805b018629bc042883d006620b43e58db9143e16ac6208525073e12b2061c69d10a2016c042883d0f96013c028869b0dde21146dc8c6c80b70144027806b038a20a4019882d010a20f42f685dd153a214434d8c87104a0cac061828300b5030e042883d006620b43e586ef018621142038db90f9d0a166dc8a8080d720a4392882900d61c8414244cd859a0d941574285909a021441e8033105a17742f6804f00a2214434d82850dde36dc4224285806620b4428840714ce0a12035c84d105200cc4168085107a01ac41a8a9d10a2030c26683bd106213f413782e110391336042883d0f961ec42d5406b90521f2c137806b0d921b5442884c1050b) (ReplayFast.packedGroup 6 0x17742fa85ed1dee39b2780cc871dff127c4614e8b84d63a2a77ec8c31df71bcc4844ef78a4a3bdc1cf849f1df3240c482890110f63a244564ef78a4a0e7c1b28ef5893e235a148c2d105213bce29c8a409dc7015402982730b1e304477186c8974307e4032858f17413bc65e788e49ddf37841474eed8372175a775c05707013ba660985229dcb3b94773c539026d3b9652081369dc7170434d4ee1865e0a4a74bc4950a3614746258e9b1d2d3b7e13e88a49dbb09245624edb927623e449f89351732245a3e9c8f9111624d448b87d310dd3b664798885125e24443e988689daf139426d84f1196d30b661688a49dab10f41e04ed391a23b4637989409d9f37841494b078de623123e9c3d3160d001600287d29d9b231454888589d97236446a88df1732238a764cc8711a53b1e02b83769d8b1654459429184d60a42761c851111d3b0645e82bf11493afe1fe83e89d7b2324379892c9d7723344648737119d3ae6172828e9d6f1bbc741c8f31d0624ba75ac94711c93a8e1358a389cdb39b474fc6f31cfb1bbc4664e6d846e234a722c17d03c537de36c8df686070ff41e24137826e0c0c75980651cda39f41818e451c6539f609b83031d66019412082491d4616242d3861d16e638cc73e8e9e9d67053c0a38a4a9d4739b418180531d46101c7198e9b19213a8e0298303078600ec0808e329cdb163c7544303826e3a8c18185890b4e3934736806501fe053c28f8b73084a080c1e0861d0bba17b434d4e6d84ea091472bc1fd02f539361b7837100c90c0e7518137073e0f1c52683c5007a39340a7806500b639b40a7806506de07f402d8547050609d41a38d3f1cae05ec0be819f0bf60c0c7564eb1922a22ec548886c86071664181870e9caf1b0c72b4ead925a24ec39b893e9cdb07f413a858d0bd239b40bd4ea78dde24da751cea30d86167c1e38a4d00763a9663b851a9d4704dc7518409080e0e7c75285a70bba17d41dd85f10bda3a9c5b98ea900ca053c7548065028e14747568eb11d1a0ad2758c3630e513ab63638ea900ca05040a583471d3a0d9c0e1817b03f200fc3818cc5063a049444880e91d5a3abe4838a7710d93ab65e7827d11be3ab403f88ad130621ea756c8531306215a755c8d11186293c42c4ea98492090430e4ea79d3e3a9c0a7806500b609040bd86c71cfa1482753c51f01f6019402d824102f61b1c28d4ea5826e0f1c5268ea10076040428f8ea50a42125c2b94ea582021c6428f4ea3878a0f042c485a7007610f474fce9f1d43053c0a3851e9d3f019402d810104821484363817a9d3b0dd41b980649d3704640804e9984e62b9a6e4c18d02f504de6e4813700aa39fc6674e97880e12e274ac59511913a3e44e8897113e2e644494e678d9205ec36b81c29b9304dc02b80551cce16242d38dc90842109c1e085dd0bda3a3c746837c9d27125c36e84da9d1f1c0c390837704e6374c0bd81a11d1d3a4607680ef023e0252747c8e311be25b44704e898cb6268a742c905114229dc4354e81892e2bea6e4c13700ae0154740837d0e4a04dc733805500ae3a041c0837d0b4e16247428e8908e2186c6e483bb1d1b278c3814e8b9bc23a1e166828c9b9309cc1e08dc91d0d3a2602a8e7f0a3d3a1e0bd803d04093a1602a813700ae3a04393837c9d0729444884e81826e015472f8e7f820239f608d87029ccf04dc02b8055149a0f1c01d81011cbe0df41c287029cbf159c28f41379cbe04da725c183110917261708cc88607249c3368924826f04dc18185ed078210f414185c90e4e1a0e73988e68b9317b42b386831cce1722181c137073e0f1c52683c5007a0a0c2f085fb1cae1b0c7258e6d00ae1c0c13a830302f6070c1ac8d3f1cf739cc7344e798dde24e2739c6ef11c139a673488a49c97159c3418e4a9cd716644964e6991162a6449641379cbe04da72dc5531219391e2a9890e942b24fc2a98912935b16344d641379cb6391c1a38e6b0be2176c1e08e69087a151c2b082831ce639e450a8137122d39e649a8e778dde24ba739c913098a39be49883d311e939ae72d8e4704ea0d1c1cf83c7149a0f1401e844305060ff42f285fd1cd6151c72b86c30e4a34fc381819f060605ec0d088e71cde39cc73ac6ef124d39ce5078e718e6e24ba737c931126e19b43874e6d9a7e067a735c2830d2611ca734ce670b4e162472382750782172421e82830a3e1a4c18885c502f5399e2d3858904ea015c24b8b190d92146c28e86d908420c441e0817b0bea070a732c5531229398e4438929153e2282730c25d0451397e7228cce9cbb24e437789409cb7391c72cc70306561ca272bce450a413956146829305ca0242729cb931211394664e887a9c9f243448987371221391e2b38e471c9b391428f43cb8da616341e545c98b4e162413a83c1087a110c28f847306220fb42e4817a9c97146c24a83c7078a110c1fe84729c93228444f87371135391e2108dc09c8b0c143814e43866a00fa720c6d909c138fe4ac829c935309b430e863b13522b061978ac09c7b052c0a2831a9c77051405e4b5d81e22d740114e3986920d2c4aa4e3783360b7c14a4e35834a19c42dd4d0f84da343a719c495199e2dcc2904b15962a12f2718c67b0cfa01926f1c03f1bc2378a717c4491bc138b6342871a9c5716142ef8e29831e26d2713c4971c4b))))) (q (q (q (ReplayFast.packedGroup 6 0x3a445d78f4111ad30e661c8e6f012e131c779c6f7118939be7798064987324442638f3f00c91ef638d8ee10a3d144e35f82050b4e167c09b8d190f7a186c289871a8f7b2d140324761840a125c24a86c70d7e1c0c38f87210b4e167c2c88137073e014c2b48dcd1a9a1c6c3058e2d0cb23d2c1e086071daa10b459b86210a3e05c47908f0b0ec236a4172807103c6128c00a88e913c224123b0c2771bb2001446c876110d622e4737872a8ec332947a1876111d22404578885e8ec3127c3b0820d090615d4548885c8ec3128c08987350f7a1d845488c3901053d2e32c86c70b4e167c1dd861902f606842dd88de841b1aac10686a48f7b325c089849f0a6215d401886a50f7a18da30cc61903f2147c07d803e9e9323dc499891507a616fa6e6c56900a601542d3859f16e6146c35f86c7092a125c38d86970bba17141e0817b007a37327a3c8ab117222d445b8b99115d3d0e45588af09063d0a7a2c2f101cd3d0e4558beb1169045e08b81009e7f025c779c6c70d7e06ec15b4ebb920223ec52888e8968b1b1c5db4ac58d1a0192144ced504860192102cac51de62d1436184950e060f1c1e28a4d063a00ec20384090512015402982050c363aec394869b06760e341c885e9012a03c46438f2d9d56223a75dc28900a62d143618495149a0814310816b02e2186c77983c7078a1024216870306062b1409b839f047e1c843008b371a9a071413b81e305720b94002865911ae044c4718c9711ba16642ca86330eef1ddc0c341138946044c24f4205968a12541e382890d8e1afc3618ac51cda014c01e820500aa04dc1cf85690e361a5c2e2817b02fa3aec2cc86f7124d0a265a28495078e00ec52686c31de60a2430d8f3b0c41393e1678f14851339b45a28495149a3bcc1e3803b0202147c2a383c50812101c3818303092e1b1c35f8ac5026e0e7c2b387210e2a058c59b8f2b1c9e02441448f151615393e3008e4f098e025c0748943175e22a45488f3e9e570a140324b459de62b145a2805518ba2dcc212870313c61ca47798b4518ba29346258407192201c402a8b73084a1c0c18e8409198a15a428e813d028a315c6c480ef057209f2789c0a710413b3645e8c77952221ba5d7cecd114d2d1663b8ef3158a2ebc2ff8407168a0ee46488e971d1a3a6c3948ccf0e2a3c925a2cef316893b96548885a975f31dc7798ac5026e2e347958baf0c123a5c20383fd1e5a08fc2b94c779de63b945628c770bfe101c7898b45878e293401d8b449e073c0c47f4f4194ee3cfe37b886898ef3bcc63b87031a9638ca73fc6ef116d31de73f8ef3158a0e7c1e285e90e061ca4756833b18ed39fe7798ee50ace2dcc73f85209e7b1a441424f3b820207fc238851e8487186c12186209e730afc16488569e6f1bcc4644f358de6233a799c6f311953cc62b480651e5f1a347924bf780a61a6a5d7c5e91e56312c1e18f0917ee00ec5d7423f847e38b63698e2c847f162c5c685690e2a030c30e823f00c93cb62c586d91dee15946f9861d02e2175a795c58b171a2904526862118ba07fa794c065036a0abc15b82d901713c7638d8ee10a353c5e0cb828c9dc311ac5b94c77990e39f2562cf171de63c9c5628ee10bf600ec21e8c771e112b1678b8f1d080e3bcc39387030d662b141dc8c91198a04946088344958b29345624f278d8612545268ba69e4b163c0ff861c9e0b163c7824f2381f6304401f4f21828a05c415b4a258dba289278fc51b1e22148278ecc4b0c0a19e45544f1b9d360a4a78cc8c1118a29444654f178e3e39b25d2c6c70d7e0adc15782d117493c5615781bb00c93c4e7198c911e23052474d4ee58a363b945264f0f8de62342786c6dd09c13c2662583c30892146a783c56900c93b9628d8e9700aa2dca133c2670cc6197449742b5926223d44fd891284cf24c43368936826f04dc2248267056a3b942cf85a71912125413a8afe9e071cdc4814ef78db2136a775c8b3057e226a773c27115cd3b8e0fd862084cf04dc29c82669dc317bc2fd83c29db3154c4884e818db22ad26afc6ef1db12e8665b84dc93ff09d46c849cb8ac63a02257c26d1dc1099e09b84af056a2904521859f0b4e0ff42ee85f50bda3bdc13343839d5207ec1c0c61d0c42109c34d426794820e7c13386c70a1e0c364bd83331329099e1c18ea91abe099c18684270c420c44291430d9d521a6c30e830d13961b7c26e814b00c9099e1ac826707010e0e292849f1ca50e064bd8c9b03f608a215ac13708923b942cf85a71dce3aa478184af1dd6176c2f985f11912008c24a84b51a0a2e8415a8381029605041bc838301d2321c4538875111e232c4628859034e27fa5d0c4950bd63aa47718ba09dd73c0c7738ee50b3e3aa42d3813708920e7c78484950a1a290c30d85dd0bea17b434d8f071dd53c2609b8ee71dca167c7548f0d1a0a3c240a78ba09e1b04dc7818525073e127c77e4d5f8a12186c238869a895f12bc6af4f099e063b9c772859f1d5204dc29c8f0887072ea436083829e1723dc499893d16062452784c5a7089214941cf8a431abe0ff42ee85f50bda3c1c1c0814b09ba3c0436f8ba89e0f14947808e8b0e513c160fc86209e0704dc29c8ef7826e1494390839f1de9260e16089828253049c09482929dd701547754ee79dce3bda747ce8f11413bde77281371486) (ReplayFast.packedGroup 6 0xaac72c44d183620abc0ee817a85571c7c10281db0ec203f407f8275038608fc5c58137073e18042ff840708120ff44e582ab0a8e159c03281fd06260c741998cf3007e058c1dc809509a21b5c79444d19c7639240748eb11d0a3c0c52788690e6e2192155c275054f266c69741c3847e076c1028b8b073e167c2d382750d9227fc2f785ed004636bc3938703063a0ccc19a8bbb1a5e332c76a80950a423174185817b09a2015c2b081c309f60a9c1558e910fa5134613a8f5d0ae60bc426880f11ce625044528909149e21ba6d7c20503b609d4364871304ea146c6978b7303ee015c73349ff840a27fc72c4d2f8a36147421e80fd007d27fe10281db0b3e09d436481371b5e1d8407e8275087a27fa11fc205026e08fc5c68d2f1b4309d410183ed80ca0c0e07f831a847f076c1028b8b07da0c0c2f085e3078a0f0c719803d033e09d42c6823e9abf24e4493889f110a22dc2e2c1831a890c0e0ed8205026e0c0c71980ff0b8a39625aec46d08e2175a4ffc99b007d17163698f1d0ac6159c75f80650d223caa181c3ed03b608145c583c7078a2934181803d0bd2317428d819f1cb21b4c2b385c50d8a27fa2e2c58d1cae171479543ed840a0fb471983bf01fa00fc578c3330e05171e0fb817a87db177410281db0b3e169c76a852104ea08fe36485c70e060c2c0bd41db840a125411f8a4d050608fc24a8b8b03b60f142fe839f07da2a667348e750dde227c54c88848f7b327443943ed8e3a076a11fc49503b608142f88ed505061b0c0ed84950b4e322401d8497047e17c476a85f30bd61b1c35f8b8b026e0e7c392871d0dce1ba41f688f3125e24445f88bea87db025401187bd1e7e3a441f647bd82c62d7405c83ed85621bbc49a88f9122e22f4578886e847f176c2f283c483b712541028b8b073e076c1e28703065608fc38f8f270bf639ea11fc205092a076c5268283040a39641cf8b8b0d7e1b1c0ed823f040a1804381832b063a12541e3803b012a0f142038a4d0d8604dc78387bd02c60c6c28a871b0cb20fb40bd817d03ba2b0c5ab8e491d5e16646a288b287db18040d081d916ae3a142dd8e71124908fe24a81db078a08142f08e59171612541e3803d078a17a40cf8303149a081409b823f07d9076e0ed8407092a125c27d41db9abe076a1f6c6c70d7e1b0c3de83ed172e368472b4d5f840a1c0c24a85dd1daa17642d38137050639641f6c6c70d7e1b0c783831b02f614542e2871a83b7125c24a82050e060cac5c58f61078200ec04a84431daa169c1cf828303b61c7c2f786b300460fb466587d301d2025c2a384c712221bbc48b47d39abe1f4a1f6c023092e125404a83ed0d8e1b0c28f847301fe3d740b180bd01d2125c73987d283b7125476a82050506125c381832b063a2e2c1e0803b012a1b1c35f86c3026e181c72c87bd1e0e058c18d817b0a2a06840ec81db0e3603c432c8f491d1e16ec4808a4f10cd3d861028f59877637025c5c205026e09b47ac8f61089212d4682832f171612ba7b1c26d064a17227acc20504da04dc7b084491eb229027b0cd3f0409134624b84d10a353d7e0b58db48f7b03fc2b487bc9ebb01940dd8e569e0f0c2c0fe87bd1cbe3c1a72bce5700c91d1e136832519761d1a7adc61b04861a6a7acc32f0b4e0c4c56b84af03ee17527aacf3f01712eae02b8baa9e03125478f84b88513198c4d141c183820aba102c289040a1c9477fc8e71df71bcc45f4ecf892a3c7c7198b731bcf015474d4ad98486346c56c42898e3a081610285a7051214e452185f50bda3b3c29c8525073e3c0429c84490a4a0e7c3948de71dfd3b3e144839f0e4214e42928ef49d571bdc4814de79bce01c42538efa9bcf09bc7674c39815e01925d3c1f904510ad643a88cb1346229a144c2b5051239b2268c4d10d910a265d38b8d040a177c2ec82b50e063d5418e859f0e523a3419d833f071a10f41df861b0c420a2464381770b823cfc447809516ce379c7554ba7840a0ad43818f550b3e2e9c2f78c39077e3d4e7a98702974f1c0c7aa859f0c0e1c9c5d3843d198a3d5e64388be9eab0eec2f68f5393c61ca27a8cc130a393d3e49f893b126a222c74488bc9e9b09cc15b4f4b8de623324f3c49713cd3cfe0a68f3e9e8f39944a04f43828a13927a0c6f311853cfe0a2851e9e77022425c4d1b884e346a798c2570451144e0ff85129e17154c4624c17982e238a75dc26b059e0a326e6c5750d5536a615f827c98733b541e0861b0c42090c01d8f3b00aa1a6a289c61d106a05ea15ac205026e1c0c38f8513056a37346a58760928b233c37b89368ec31474290856716e50ad6289895f1e62144c4af82050e060c7438f87210b4e167c2c88137073e1474716851b023610f4609803f198a081c10c821f020225cc096813d0cb21c44364827302e61d8430383eb038a274c61c80bf1e160ad446c8c971e8625146d4827b03121de43a080191c9e27844784e4f992616ec4e481a9009536a64498b03113930e601082f303c51d862038409077a1e2444880e911ae2394527885a8a27081438f87030e42169c09b839f0d7e1b1c24a84970ec2144c6a587bd0a8e159c38a8ebf1e5630e41e08607166e393c75d84a31e8e01c46d48baf0dee39ba790c90f1522219a737c911152221a261cc39f080e10242fa83bb198a30e405e889105e2)) (q (ReplayFast.packedGroup 6 0x182c34e89d504be1bcc7bac8c11186208c21cc3af13722614529811308723dce1088c009edf018c02f858284bf18e46ee833304be2e9a5aac27316a9344e36e8d129edb018c02e883307a60fe27b5c3291e9d3d162c78d1d1e892efe0be8bbe9e8b019433e8f24974f062c5d34ddf80320fea69bcac1084a1882560c26d158200fa67bc6c30a1a3b8a245c727091623925cdc58f04ea2e6a651c67319ed18d61ad835d00c918166828dde89171aec3028daf0c6a122c24a85390c72070c3818f69096e33f427a8d608c771b7468a448b8c76109424583b90a6e113a31acdaf0c161aec302869d194620fc3f38883124a240431c81c31ed61bcc5eb88cb1a6e22740c182c7153e09ec109863499473d1435d8daf0c0a0fc434e863903863dac65187e5107623fc37988c9090a36566df8d94890b149424f857d08623dcc2424ca399461c9c43b4ca38c72070c7b583f11ede328a69bc639198a3da4136897b0d6607ec7b68d369edf18e4305869d13aa2f5c5f08f6f0a4a12142be8f738ce63dc622985b89edf1a747b4872713aa2f3c4488d41030618d454f44858a4a25ec250857f0afa081c2424f6d8a220c627b5c639084a122c29e844e9c873d3c3bf8e429ed333143814f5d8c76395a7a7c315062603f47ae4f458d7636bc30285471e9e3d1472384970fc23cca7a2c5471e8a154c43e84970fc23d9e37988749e8b328c7a28f658e4e209a7a2c1a51eaa0fc47a281810b320ea42a985570ab22bcc4e183db1ec93c56166826b0dba0f841b08f149e8b06947aa89d50aae3d120d2c1a50cea16ea7b2c7070b713d8621c85949ebb07ec01f4f55802600442de4f4f8d761c9c46e47e18c7237740fd83330b1e09d45598d1d0fc20c640a380649bbb25ec6ee4f49884a113a09bc39f157604da7a2c559185518d616386350f761d34798c08104fd382e67e84f518ad356644089a311651aee6ac8e7b1c16161c31f86bb0b6206540c78ec89e4f10947464e0b9cda35647058727127e24d449d865b0d7618944f680fd0f723d3c2fa8f038d4a120c47c4e0b91ce356673d8f030c7e161c2d88d590e5205ac31084251c163a32781cf031cd93c760ce8f1b92f61c0a781c6bb1ab218fc3128f030bea099c3778f07926e29fc4794f038d7627b407e8d590c7e3c0c3dc8e729e07099c3778ed9910a22dc765c9a3125d00d62c380349ab3192435d8e7b1cda19242c38d590b613afe0c785b0929713d424a894a870305c40dd83809d6f139420084de932318944c84eb184a61aaa757c893057e22aa747c895057e22b2644c495011a322240ec07310393a1616382cb10a939ee2d181369ce30ca46fc4e699bba147c363861506310c9e193821b062537e61388df88d77070c35d85870b6235645ff897b143e0cd401f8e57884a0a0a5ffc58704460e0c5ff8a1e9ab3161c3598d588d77162435d4e0b832625ea6f1c6ef12211aee0e185b10d76064c4bd8e588d7716240e185b102fa337c0b58daf114a25040c9816912f61c0c35c86b30d760c7419a8d45007e22f422784211bfa33ca6d7c7271ce535fe75b8d2f8dde3b62679c2750636092c7074cdf9a7e06744bd4c899a0a12f25dbc4951a0a12f46a984b697170b846f14aff8d8e0c6a3f0c67d19bd167e1ac8e0a8a0f12dc25e808b09fd070e0e1853908920f1c0e18539026e11242ee83c0880b23e4686893e840b39d44964137838611245db83c7026e081211fc0231e8904de09b81c312f60ff457f8511047d0ff6363850f198108fe11f87e104ea10141fe81c312f60ccc2cf8507026e2604189847303ea33ca521c48311d11f865db8a42847f169c2cf8bb70386112464487e10b4e167c5db85070386112409b897b0a7e1ca411f83c107fa10145ff869319e62e2c2394cf380ca332e07f8afe8fc32edc0e184490fc11026257826d042e10225ffcb8b1dc52ede29c81c29717144457f4a439486070a5a5c329062d267e43d890311fe327444a47618666267a283c1c3026e0814224850b1afe141c5a583c704ea1d825a5c50b1a0a2bfe13a8cc095330b747aa4a6188e21a624ffc26d0d91266e76588e092cb23cc442889f14c2240a11fc329047e00fa371cd4b1e3517be3138bfe8a2722540c1887a88130cbc1894309864e08fe0fa8f3083b70b0443b41c383b6081438181c3066634ba0e1c703047e070c0ed8205171604dc2a38c050a42317407e830906161c94199871d0dc61b9c374872315fe1d844d681750d260abc204856100ca092c12682690bfa17bc37789350a2623e22f7c93b17e224dc13386aa8a2724fc241865b0d551026199803f073e02f42f783c5012a10242fe80ed1cd21bbc28945ef877225944cd86ef0bde23e24cdceb712692596497893b11e6244413389fa8ec3167c36445139cde22da11fc1db040a08fc3b0851b0a3a37744d080ff0446109c2c785128ec3081409b82aa847f081409b8ab28387070c1028137047e0aae15582828bdb0c2c31042ab8a2e0a9e13a8b4a847f070c10281db1bba07ec28e80ff0a36109c09b89651342088c2c78b9b176e01920e1c5ed047e0aac0ed8205026e0a9c2a38c050a4231740e185fb0e060c2c35986bb0fa601942b08eb70ec11f4e0d7824a8ec323e449a85470bdf294448b41c38556070c5c5839f15310a9e102827503b604dc15345ed840a) (q (ReplayFast.packedGroup 6 0x165c2ca8c970d4e1a946318f551426283c0c2822d08f600c43a683990f461eac3c083b307b61d540d5479184be1aec2ff8601038a3dec20387090c4a25840848777137e04dc2ca8791092a33f41ab8c57024a292c66785210ae6185466c8f348f2318944358597030a0b2440687eb108e258408489051e6a0ec441282fb0e9a32b43c883228eef2284617881b0faa165c3538c0904121dda4dfc5250a7225ec32386748e13097c33987091cb239b2384c673080e3dec29285390ceb29e433a8a55172519d637788688ce7070c35d825f0bfe19cc33a803b084a3d242438f5b0d863964752467584be3d4c339c6bb04be180429e897b0ce61ca2242c88f05922162203c4071cf2101c12f8f7b1146212c40786bb0bfe367c24289150cea1894322896102121c2427a89070de6234407e8e71117616543aac597104a029c5a947099b3e101c242867512c2057c29f86470066189448a86bb04be18042ff8e6505d6007407880ef02321bcc26288d10b2a0f24734839f0822118c0a685728ceb1aec12f86010de6234472c832b1e8a25ea242c6bb04be18042ff8d9f05d6007424b84ef0cea1aec12f85ff09de125c3008d9f05d600744df8b5f04be1aec3008d071b3d101e35d825f0c0217fc6cf8f7b090a227473b893105d602fc3aa840b09ea101c27789011c8e243c2638709012e2d8c312864512c204240af8b8f00e204642518809107e1bcc2cb88cb104a39c405388b496c73d24746475585d600745b18e47121e04dc2638097098a03bc1e481530ea91c263f385250a7225ec48082070e112d8e175801d092e2d8c33ac64512c214fc0af80f101de022408c89ef0ce92d8e24b82eb003a26fc3818b5f8656278c19f84250a423c7c60980ec937f14f44bd867393c63d12242c6bb04be18046cf82eb0bfe007424286730c4a2dda339c673090a198c35d825f0c0217fc6cf82eb003a26fc4ea8c97141e284c0d08b5f0c4e24442a98b5319460f5c3878097132e0d1c69988b6937f007427789bf0e060cac73649bf8cc60714292853d12f6081c64b8f55141e26fc23a848d0d5615f4228822d16c519ce24286bb04be18042ff8d9f05d60074339840b080e283c0d08b5f0c4a341c4f1853d1e91341e7b6870296bf198c5af8596954b191c7a247098aa62d4c250857f021620a2339c6bb04be17fc6cf86730656278c19f80330a7a10940e1844f090e3d6c3618ea48ce7121435d825f0c0217fc00e86730c4a3e0a33ac48d0a4214745268d068ce71c0c24286bb04be18042ff8d9f05d6007429e897b0c8e097450789bf034210ec24681e308ca05ac30f44858d76097c30085ff1b3e3dec75382eb090a0cac4f180330a7a10940e1844f0816121c7ad86c31e3e0e445ab44858fd6211c242867309de285448984c70b720f5c1ec86f3012e233c2dd81a1132e167c45c4673890a0bac00e86730c8a25840af80f101de046404b81370b722d4c1e48913082227bc246467383861c0c29e897b04ba16ec2dc81a10792078c208816b08761234232861e890b228440687eb108e0fc433986750e1213d42778905142a244c2428bd716a61c0c31289610b2e16540848185104a25c405289548e13196445082eb003a3044381896102be03bc04b8b5312262a943848daf117130464bd864718213e1e27a84b6978712545e14f858446087c0f14f838cc61a9423a89bf8cc604dc4df4f8192c21c0a3ccce470e1d1a6e323879904aa25cc310846b0d353dde16f818d1eed3dfe24b8dd49ef71aec12f86011ef6367a7bec70314e21d6c7364f7b86760b7c7bd870314e227627bdc2df067625ec7bcc19713b13dd67ba87030c4a165c0be8f77867627627bac2df067614e44bd853f14d7065c5354f7385be0cec00e8f730e063ae44b0826b010e057c09580f1171e13bc71d4f7386763db64bd86fd1e8b09745d341d980763da41a1828d0526076408c851f0b1e18540bd4eb98e063ae404389609b3f097c3944b339b3e0b3c0b78b329d631f1c3024e2f8096320c3c58eb09c3709bc70d8d371c5e17226d7c2bf053d365608f8121051d363e379885884bf1c9c12f4d3789ea363a3f0c2c910dd1ae61ac8ab28d6b05bc0b58d368d671ad4381425f84be239a2e3c2750b8d122e12083148873040428f41f583ea0c4a12fc25f1b5d0c1e24a84b685571bbc479425f8872122c35d825f05563cdc31c83071cae3652183c97b0a12142c35942ab8bf61f8431c81c305561c9c3818cfd0d7204947a4803f06663bea155c60b0bf61a7415586f30fb23dd2155c7e10c720c1c387834705550c1e32c8307084a2b2a183c639060e390c0a78f44860f1b1430e83070e051f8631c852512f614e4284850b1eee1ace19981fb1dc61b1418c425f8872122c2fd86bb04be24944778a510fc2243212fc5fb1eda097c305869d13aa2f8437986b31182230c1d78a53137211f47b946b38c721c0c3598c9b1735097e292825f1eef1bcc4608985118510e635d848b0872396c2a387e1892e1f8479b44398a8e10e47b6c6390386125429c8a4b0a361c0c67e84250d66175479183331d3510e62fd863903863ddc723860b0bf61a744ea8cf71eda1c1c4fd843911f53dce0898f7299ef154c475425f92f618e467b825e9eef151c31c84971eee14e4525851b096e33f421284eb1ed2315a7bbc547092e) (ReplayFast.packedGroup 6 0x2724615497d8cb21c14465882300ca2314453812d1c9e1d3a30cc4970d7e0b3c6838dd489a301ec30a868b0d1a185c24a84970f8a1b1c35f86c3169e071445f84d11d6a0194096865913fa238c46e88df0ffa209c45488d7112223642dd8d410352303c4e48e2e89a31a2c26889610c22147c07d87171e511346346868b0e061c5c59b80650c3213423e2c97b0a1a191c782461780f6185432c8b4f0bfe1f1428e851b0e22185c21286110d92070c3818f691a96046c0968cd304e600fc4a188bf1d6a27f41038af511be1ff441388a911ae23642dd8c03139225f24a1ce0b060d1f1603d86150f8a1c445d447c58a72149430a87c5117e250c57aceb513fa2bd24a1c07b0e221c5c29f894304e626024a1c6c50c2e3ba44a147c58e02185403d871112f6191c10385390a4a1a343458659169e17fc75b809700ca04b405a80b11d6a2e9c12688bf13fa1d5c14f83490542235c47188dd0022325c67286aa8eaf22b44468a5510ad185603d872100f639c45a785ff0c2a1b0c35f86c70e361f1c3ab87c512c206340ec47c59ed2109430d475787e207143e28eb5092e1b0c5b686250eae25825b6c9fd068e2db409688dd11be1ff441388a911ae224446c8d41053a27240d48c2a999f10d47b047c58d860dd45b6862512c2191c68b8109092e0fc40e2860b0e0a140c3ab82b91baa007466788e311ba237c3fe88270fb61f12667c89b0b2e06c472247578212182c382850313fa238c46e88df0ffa209c46b875711212db630e8b8503fd1f1e361897b0a1a1f1a3e2c75711ad185603d81c51cee1f14608851d12be146c2128f6912c2184c30a80fb00ca06bc66747c580f639c45a785ff07e222fc75a8b6d0f8a1af463f8427084a304428e8ea501f63992752c89113fa182c382850311ae238c60788dd11be1ff441387570c4a3c923e2ceb5117e1c6c3e28377080f101c56e47c5868e27f411588dd11be1ff441388a911ae224446c8d41053e303c5eb87c495eb237446f87fd104e22a446b889111b23bd44e48af496db1b5475b8b6d012e0d1c14f88a89cef39dc03d4e9792f61c0473cc1971d7539de36b871b06ea0dcc73b895f00c939de36b84078dfa101a738c4950a7214745af8e698a3603ec2128e6592c23c8a6fcc05500a61a5a5c2c68b1709316e2378c5a9b93066460649cb87c2272a15ac2b51196233c32d88cc9b3f109c3e34d1187ae265a683c065015e09ac4a14ce18282052c077407780ee18cc2cb82090d4d336603f8cdc99a7125c28e81451d6d333e1378dc899130b7c7774af58752334c15f827b05fe2bd262cc6970e352dde53d8c8296c709741cb4b5f9d2e19ca54ec6d515392d3e38f807a822f04f408b4b49949633f40a38e9a8ce719cc5254ae98b0e1f3a552c4271d6129e636a8b6c8f8b272405487528c5f18bc3e24a1d932e16f24f7c3e1196523a636b8d108fc31bdc78c47d1920223ec4fd88e88e5b040450e46bb86de2e6a339ce9b19f9101e2c78ae884bf00e464441378d820a3a03dc25f00f624fc35d892d126a18040e285ff026e24ec2038909092a14e433987d1136e1f8439b839f0e591f8624a84f5096e0e7c75647d180f619cc45286bb04be18040e28935026e101c4848539092a25042ff81c30e060c1c25e831d09ea01c43f08ede8ce701ec35d825f0c02071449a8d9f026e101c4848539125a0cec16f8f7c880f24fc49d865b125a189c40887ef109e2b8c4df8ead0d4e0ea410482530f0a1e1c4b58775180630740c3413780f61aec496893504be24fc40887ef109e17fc1f88601038a140c3058407114a19cc3128961021214fc3ab8909092a1f442cb8185137e04dc1ab84bd18ae292c6678573025a320c35286ad0cca2d223e8c08917851d5e2cb81850b2a0e941d883a912e200c43be87870f4e1d5c4df82530d4e1ab43328c8301ee342405280a307b61f424dfc6670b7608b435348298a4a29523ccc27f0f23164c25147779052131a3b3c6670d3e1d9c4aa44079b3e01ec35d892d04be180419d82df080e3dd23a1c079104901ee35d807b0e8639d23aac20b041235123a1c07b0d76097c30089251252198c39487430eaa258432386450eee1c3c37983471192390c07e86c7169e2d2a3bbc5471cb6125c6ee8f368eab1aec12f860100f61ca43a186f31cb223223a1c53d12f6278c55244078d76097c2ff86011ee61ca203dc07b080e39e2384c41b0a41101e03d825f080e21b433989610c8e14fc39480331e1e03f47348df90a8e22ec3848a9112291c2624b89ef0a4218d46704675884a3c7a1d2c597104a165203dc07b1cee3dec03d889d080e219c12f89310d7617fc38489bf0c4a25840848a59074a24043a186a7026e19d41ab822f0f311d0e03d825f0e121aec2ff8f7b080e26fc44e88671262189452c83a512022584084866b0ceb227452c87e71012165c09b8595030a0d5c67e8e4718ae292c6678573025a320c62c8814874b191c4b082c912621f9c404883f0de6232c4bc80fd1cd21ca42a38df9116a10cc04e8a4f1562083c1d2407b8d76097c30085ff07e23dec20387090c4a07143bb8a791d4e19d424d87550dde00b4434859514260b240ac807b0732033c1d9801b0e861e8a33ac1c50eaa19d42998b928eef1aec12f86010bfe0fc47bd87090c4a07144b081090eee1e443aac66313aa)))) (q (q (ReplayFast.packedGroup 6 0x18fc66f85f18b62070c2d641438e3a17c448b81430dc23afc3918de30b0e18fc72b870112f607ec77183831e37144418b4e578c7e287c72b8dbe8be317c446f4eef9ab60f726d0c36d173534662c3863f15bd17c60a186e10be23afa0d2c6bb034917c6391871d11ce1bbc2a988e10be22ffe52888d48be318fc2c3871d0be230a42d583bb17fe36fc78d46d18da209c41574c1787ae16e20d2cd191b41050e44888dd11ae1c8c38e88df11b2239c3ed87fd104e238c60b8553028621dc6b2870f153e18cc6358553098a0f644b88eef034a2552777c13516a5050e46c88df0e46238c38e88e7182e154c77786e11d7e1bbc38788e1068e050c42d8a9111521b4413882db0efe390c7bf82b112f610947ba4f8f8a6617ae0ac857e828717f40a185ea9f1b01f42504f8b83e2183a7c4ce4d15653e167be8e4d1f071aec6d04f7d884e1a2c5654f7b81fe0a9a7a8c7211ea139ee31f8195165639ec2d84f759a5a1482701c99712d931b6346863f1e492df616c8e0289f318fc636414389f200742fe8bc50ae605340a18b7c9ee7196c1714f6d983a0e927b0c44709193b4612e819910793b3e1dd803e9d7f3ba44688f510e423b426a6cbd7198e25c46018c68998f18cc32149f39a9a27ca19cc339198d38861728e209c471a747114a878db62a1a71fc29f0152029c71f4e278db2389a6c2cd850209362669b8d88928714e44a14409807a1022751c4b51d9d38862498e20988b158c6224e1b8926386a35dc68d0d75388e2da8ebe83831b6c0e04a878b1a2a1a580c5851601349636a8d249aef13047114b6f8b122dba591c6d31645271e36c89c69767163c5d94d4b8b12352a183c539060d35ce13b8eb4968b1b0c5a2494f859a3a8a217c6db129d0e6e217839a827b04f46b94227844e35da41ec2eb10793d5e63183b4985318fc6144f519dd223927a4c9bf1841107e3328954873b0e742628551083d19c63388f29835216ea790c16d16cd3c662c38d7b8c7e35ea774c69b1dbf1c9477d4b2b8b0e18fc595469b8e3a0c7a2f5c2ef09f21bb435e86bf0bd618fc2d585ad077606644bd840c8bd70bbc27c86ed0d7a1c942f5853f12f61c0437e869b174d3b5e4928931125e0b8c4784ebd8d8626d22f5c4f90dda1afc28d843b0bd534861e48d2097db244c4358a1517d93a5e79088b49cef39c4381811b068939c622086569c8b238417188d493cb1b3c4f247d18fa224b26d9c4410b5535760ca8d5c9af716ac2d68ed518dd2fae30b871a952f1c6c4ddc1470bef147450385228bd72934207846707dd13c608c809083b31e24073403583b200d424a85390dce12e452584b70232070c4b08ece806b076438e8034868723744548877034e326201ac1d9068617c473885eb0be617c401a8edf0bee3b243318c8709e100d673d8e6d0c7e00d23f8ce7b05a609ac0ca87f11b6635ec1c0c08713d90d0e0ec83810d9e39dc1a147d1914a222c418886e87033af40ec83430bfa0e044f88a970cc61f442fc83af09062fac58345f98de623021a1c343087207622fbcc87119510e63928f56870307641c085f91dbd0e060ec83810bee3b7a1c0c1d90e46180a1a1c1d906860e042fe8439137627c21c0c38113e10d0e1a189f191961bcc49a49bb93763af44f88a97922e23e44848a6b87a6117a4f8c6630de613c646289fb118110e60ec82e70bfa1b3c76b8e450a7a14fc4bd84f1198a29aa1a1ce6d07023ba475e81d91d2e0b9c2fe83430de6231454b88c0868709ac48b88f912120f4c2648e4f012e33141a189f1084a10e277acf491ed13bbe33188d513f62362774c1d90da239da21ccea108713996215803b0a7a3d421c0c3811cd9358e5a9891093771c8c76f438183b21c8c4dd87250dd23b7c1c08d6311a621d414488a69ac71bcc47343818e4a1c8c1358e650d860e0432289610dfe36041478169010e358a1bac37500c93b5e36784970a3a146c0358ed69dbf3cd449f4bf780aa2fda763c26f173e1b240ba8f849d7f099c32d893a9d6f125c5d44eb1832a35ea754c49716253a9613787f09ce31b3c7384e778bfa39c63738e44997b0ebc47c49bb892e07643678ba8870309ac3688381137632f40a58ea906f939963688ba89c9f36741464e45892e137c26d806b186938be15d88a2986b146c61a85229c171c8447241d983b21c8403d41d983b223926eac4a10e8702043a1450d8a1a18540324d4b8caa352a6a6c97b0dfa06742d84d4b832616c2683c46b085527ce67e825f13da27cc3814ce593da1c0c2d882230689334e36b84d4985722dc488898710d12db6390899a969f14e43394af58dee22fa0ecc1d900f62606390897d860222fa30cc49d04f9185e02a8ec68c2b1b5c1b9871a8a1b1b5c1ba871a86031bdc47041d9969e0764300863f0b0e01ec73d85b1032a05ac3108721179e05f4180850d09a3287c18e827b1121103650f851d0446046c01f4301969e0764300807b0e42161c31f8e7b0b6205ac30e8659130209cc46f8877134622a20ecc1d91cf608be31f85871d7d076603d872100f61854346868b0cb22d3c2ff860b0a06185c36186c7092a125c3e284d10e2e18644be8065025a06340ec89611caa070c7b4831d1a9a10947a4851f0c4211d420680f303de05c40f182b905ca001418088d711c6325c355820d045e237446f87fd11b2) (ReplayFast.packedGroup 6 0x1b3413a86c90bda180c02b805506fe06fc5c085e70bb617943e8883906220c14287817b0e061ba431282250cae067c22388310cb211cc1e48e5312ca23e4529892c92cb305428c865d1c9e23d2418c8311ca639d43778e4f11e520e6186851e8fa311ac2338a86861b09d418645cf9d26016c4d585ce8c0701342c68461009a1b3413a8dfd135a2d9c2f686e70c06179c2f2802307d23cac618835d01fe052c0a0817106320cd41988afe8c0711840268275135a17b437386cd0b9e016c1ae86028dcf092434c4603809a118413a89ad0d0617b613a8c9b0f8a080c381831901fa2582230c72308c102ee05d816702a1146649b8ebd124d1186392804d08c2125c2c687d088c301342c6851900ae0154594804d0d9a11842f283e300ce11942f687b3148232fa2f6c519009a1b3402b805508c2179403384650d0e0f8c59487b3197e0f1c2258d3f1ce6259449f446188c201343668d7a88c3013428c883916520f142f6846108ce113c28f8ad700aa26dc0b187891362179c01186e70dd203c430149b18d9a2e0437f8b968bdb2b5c28c8055009a20e413a8a99017a26c43d9802316522d14235851f01fa1e242f64b458a3201540268275153202f44d887b3004630c45cb833502c62bfe04a86e701d2390a54cc6cd037e2a1c3df82af08d62a624d8c04d0a322ca41e286cd17023b942e68b9708ca1bfc2274965914a24ec4458c9d125920e63438b9a8d6b174c2e682470d311466026858d009a1b346bd85188bdb058c37380e90c05146641c8b29009a1b342f685190bca2ad436383ed0d3207f45a283130666361c0cf43ed8b9e06f40b883ec8a33013436685ed10722ca424789650d8e0fa41e283030d322bfc0fe8b450a32113c6c386b486071b346188f2b02e20c0a4b2c04d0fa31b3455a46038c06259437787d0907301342c6804d0d9a35ec02689b11b66179c36685ed0366173c34c823d1072390e46c88e711522e5442d49a19cfe22f22f6c9a10d8e390c32284250e0617b428f49a18d9237744d086470e0526c616d89b09b6736cc0264ebd88be23ca749c5d3106a17326d9c3e90f652ca602686cd13ca2ca2592c58507d22c944da4b29809a176c2c286cd1652015402b8b811dca36cc1f18dc308ca06cc65f83bb1d2536ce75e8db29dcb11ac23385cc9d7b14f4749cdbf172d36ce28d81691d792e062e7846f0ba52ca602685db0b0a2ca45c085db0b0a1b346798d7b92f60ff455a4cf396fe03f44f68f590b552e0631f8c2917021c040b58f1b0c412e0631f8a1f0b560eec6df4b29809a176c2c286cd170235ec5944b81809a176c2c2853d12f60f045034b298b0a2dfc07e89ed165216b25bfc51f0f5210f46d948398bfa0bbc41c4ad786622b5a599c8d91dca22a24b2c965124d2b5e1368ad7062603f47af4aff83fa2bfc28e4b19922e22f458c88a48c83161c0fd86410c412c66416886e940f16bc11285aa809b1c7402649e5892e1b42026c725009926a63f4880b10861d4a4cfc7e5100e20ec3a94845857a2ac2418cf03127d096e36784ed170106d612d81b503d50136391804c8917122c18c46d18b122ad2221c85b10ee2374418889086d302d403242dd892e136c26f806b13510b4e20b841508861232134c5871e4230a20bcc2ef13c901360268ee8828709cc159404d85a601340a1817909da395a0bcc2d302861b3c24b82dd02f209a42b280b709c20f247398935127e388c2dc42e98b722492134c49709be32dc05b85230a3a0154503417985ba0134169869302861b3c24b827116320ba40bc8b1d06d21b4426c826911cd180e4cf890484d3050c58e801f04d2180c3748b7e8da305d415b460386d21b440d086ef04ce16ec497426984ce39120bcc497163209c4749817502f2180c1f08dfd19e60c4c10f82688c071b3c24b84df04e2180c33e86ed0e020a9418942e9828609c416e804d05a61b3c16d86ed0bfa211458e8e5305d2337a58ec5610aca0192422c27106d22112174c67d1666149473a86ef113e23cc43483af16390b76169804d02863d7447382dd0d9e125c1748f731ee90ba61748f75840a099c7ba86ef125e268c4424f75911a22dc3de88b8915722ac45b4f7386622e7a7aec2d3009a050c17789e50bfa395a227c703089e36fa72bce7319bd22ae45988b511723dcc4554e4591c636d672288dc9abb22cc45b86271171337e49a892d127e23e47b9893a97f306642d9404d8b1201325b8c4670a4501360268142946b14fc4bd89ed15c926a665b85228d6b08940cf467d892e136c035851a870702cc51a42dd84e22fe416e8c3d0ac237f2169c1430d9e2dc2100ce6f0dde3b320a1c7250e3a080448b8de302861b8475f87230b1e0e0a100c7230e3a1b8475f814304da0cc4169820111cd0b4e29f897b032236d2100c2d302861b8475f8331040209b469f89b71b6a05ac6c383470aa619ee133870e84031b8475f81430d6a09b42c78203040226a433d806501fe0c647ae832e840319f410089a88d6b1b8475f8f850b1e1b8475f81430707080c13683311b0e0c6407e89611b6a0e0c35a4ac19d12214a169c1430dc20b4c75f47f184da0cbc6c1828f033a021c01f42d384da0cc438e8e5705a61fc437e853f19be36d23f8cd3f13da194c32a80fd158227dc0fe837f029e01543d442d385a61fc46ae4e578b0e)) (q (ReplayFast.packedGroup 6 0x75e29c81d68cfb01542138a3a83af19f418583ed092a257c28d851d084a10ec4a5825f06ae00fc4d98e0f169238b42c7826f032207e401a83ef1cce05ec20981d71b023da24d9c0530d7604024a5c67d065a0fb24a1c5f51b451dce1b98e088e833ce454088548cfb158c18583ed092a0c1c27a87210a8e3054599430b86162602215c5dd0b0a281a1e5c4670bed0cb624a8f8716d90c2e4a1830b13660f2c1368d05065a3304665898e879719f4185894307da0ef44d984950a36147467e83cb007a332c21543cb8baa1104758430b976e250c185839f0a721c846538d3e83eb0dbc0fa41fd83fa342a185c71d0cfa250c1e583ed12961254136827705f60fc429c8721066234fc1ab8cff0616146c6ec86251ce20894038841b040e36dc0e288df11ba23842cb81870ee61de43bd8741003622a45338913190221aa533c65b137e3e2a1e5c26d0795250e33e83ed14ce0ef429c89429997015c1f683bd092a1624503819303ee09d42fa8e669287125428e80fd128533061b880ff1981299e29c867d092a0fb428e80fd12860e7c53387211b7e32fe3818ca78c4a165446e4c818142032a606c15719052ede38e8e0a88af0dcc15b439b88ae0e6a33ec5390cf92dc67b48cc51a0119f633e8980969f10d4218857c966f2cdc3814b0f8c02007c2094a6780760ee44a1467d8ad2159c33e80649287125425b8d5319f919f633e83ed1a7e1c0c6df8333066a0ee45db467d86de19f40fe8d868d03196c4b686a70412299a33ec5690ace0fb43398dbf131d19ce24a83b90882250c29043ed8a720fb438e867d12662c3c02a88f70d0212545b889150ce619644fd46738ce61a0424a8e690a392c3e1f68b4f0d0200d4587867297d70674606467d8ce6125433e8da717d5296e05082c31962296a60ac6d715452fae38e86730d0219f45a783ed006a125429c8b2b1e12141a33ecb4f0cf92dc628e83eb028a274a5b6c4950a3a315c67e4b5f8906083468685bb181216e41168a6307a21d4233ec3ed0d0200d433984950a721474390851b161e109407d803f12c21c0c791867d063a1c446258aa3128e2c544484b4f8ce61a043028af18a72191c5784b0f892a14e45a78f09077e10346144ad798ca3202340c7210d012a9616882b08d030fb42a3856311aa237c52888d88617125429c851b0a3a03f418588e906da361c7708c5719fd19ce29c8672895b0674256467f83ee0212339c71f0ce519f62c481930b5919ce33983ed092a19fc28d806b0a3a1a0436a867d09ca13ac0a28065196e11ac13988e91332312c5a74a9793da00fc38182230b590c2e18589a70e0519ce390871f00ae125433f851b16e6014c28e83ed19fe0c1c339811906de07f46c3808f09d6266a33fc71f0cfd26ee0458294931f09d403281fd1c9a0c4a396c7130da11a061f68b6c8cff0fb42b18b6c87db26ec1f6867f0ac61a0429c8e2d0b161b4c24a895f0a3a2d240a38d6f0b9d1a061f689bb0ac619fc24a8ca68cff1a142c585630c062a944c7806487db26ec2b186d3092a0fb42c2872d0cfe176453c8681152e173a396c9bb07da1cb436985630a72161424a86c90a363b8468349b38da62faa396c6d307da161424a86c91376158c58789b30a7614dc39681b31c2d26ce53c84950ac6146c28e8d2d1692051c0328d6f16b90fb629c86d31376158c1f6858d16ce09bc5b843ed93762b5c2b1849516be1a3c2c683ed1a0a26cc1b88cca93671a3c36989b31d250fb636983ec96bf158c3018495131e019429c8c1495af14e44dd85630da6125428d851d18962c3c56b85c31e862d7a56bc56319a926ee65f853913762c3c56b8e2d0d0a162c369849512be2d241f48d6f0b9932fe4dd8b0f092a2b5c653cf091c5a14e45a449bb994e16144dd8ad7161e1b4c38e84950a721c8428d8ce51dca2dca653c539194d2a5e3698055152d329e5878ad70e3a125428d8c4b0a0e2dc624a851b1896147438f8721194e2d3a43cc8791cc526ee29c8cbe8e5b1c7436984950e3626ec0b9872d02022dc470c4cbf997e35bc36984950b0a1b2456b8b0f0a362d2438d8d0782da341c22085b09adf168c0e14ce5892a1474283867301f63392696c4950a36015c0298b730ce532fe38f8cbe937701544dd4cbf8a7232fa66ac6d316921c6a65fc71d092a2b5c28d8c4b0a0e1474587872116be329e73b8055007a10aa31ec6d30c79326e13a8c318b1a364256bc6d315ad2c3e3698b0e982b2d7428d4b0f892a2c3a5aec6d316b92fae24a86d096bb163477243ed8a3a03fc1f64b4581fe17da594caaf11e52bfe7328c3495af159c31ec5690c792a660db85d094831a3c5f540bb81fe02ea43ccf070d4a224446e8c9d10f126c60dc8dee847734b415b405b8c2e0ddc02d823a92cb1a246b7495b8d9a256a418c6890c4518f603283e91e790fb62c6827500ca393434883ec8c070dbc59145ed8e3a067e026858d0e4a1c8c0cf4303898a22ba124c46d08e217320cfc19f009a1b342f68275135a2d9c28a824900a6053c153869907da335418145198a32240a124c6cd00ca07f418d85cf049217941f482848bdb067c02686cd16ba362c02b80550d8e14540df8ca68a1f226c48688b3105a2192239c1fb0c7a1872230c8f50cba23ca223cc151259067e391804d0b1a067a182c627110d067e3928461009a) (q (ReplayFast.packedGroup 6 0x235453488dc83e30dbc06f805b0456014c02b81fd0e421c7c0dd81f1073a0a5c36b88e904e2196441a8ac3056e0ae446c849701661b4400288e305f216ec64b81c503561df446e8d4d11210e760f8871f0e420bcc24b86d50da20dbc53c865901be1aec24b86d500a616e41e48cb31c890bce390805b11b107c606f86031c09038e2aa8cf480b707c402d872101ca25f202dc71f00b61c84471405b89820bcc0dd81f11d7e037c38f8c9313d600d4115805300ae140c2b1860b0d1a1c8430a88df117e209c46e88a914d62f5c4e488d50b9e03841a3898310ee038c2aa87390f5e0e7414f82b900b637621cec5550986029c2de839d12b1038e4f580e28b9f22a441389eb1122251c6a689551c7229f22b1c5cf13d608ac2b18e0483e30bcc38f81bb0456140c35d836f03fa1c8446f88270ffa1f6c47188e103e2196c5cc859113922b3c60b839b0c7b159c26341f183e215a42e7c72111c115a64f585638cb625b40c3872111b9061e64b8ae30c4e29d435381c70412094c4b7878718d61dd40c341f1992627ac41f892f124a22742b181f081cb014c02b8c6c80b7007402d40e182021c6c28a86c10876293421283ef198a142c20784fd01c20394147439d87520e720fec26d066207f22b3c5550e7225543d18f57093e15d41068c028ac720fc497892514ea24bc492889d0aaa154434a8c6b0ea5145638d86bd0d7e31fa285c43b1c290c2e1eb83d90603265c26342f3898208ac02b80df0e0a16d43698b230c061a4438f8721048a09040dd830b11ba209c3fe87db117e238c5eb830107920fa426285550aa2012c4aa87c10dee19dc470858b05e618744b985e90c4a042443b86a704a225c2180c0c3060110563198596861716146e541bb82022d1a06fc5670ad20194390856301be151c18588d9098e025c0dd43ed8c7e30a46b785b08617151c2b18be104560fb446c87db1152237c18584c687db151c2b184c511b1037e2b188d901be1b4c34685470a290f1608088d681bf1c8438f871d01bd06f664e88dc81bf158c06f88d881c7131c18584c481bf238447183ed037a151c06f84c7012e1b5c1358373056e06844b688de81bf0fb4071854717c2037c0de84150dee229c1b7871304da0f144cc4415898a131c4f5841511bd115e26380a701522a4464984c512aa2bcc3ae89c301060f746ad84a2882b2724688896c81c70fb40de81010a8e240432d85b907b20f5c41787df12da06842638097132e038c45640df8ac62364080854707da158c5f081bd0456159c4cd88d713d6131426383c9012e037c497830b116e1b5c1358373056237b4168860109fa007c16940df837a037c3b085690ace0cc44c740df87da04042a381bd11ae131c04b84c513d62f8406f892513920f5c4b68997034222cc071c6d704d6115a06fc3ed0202158c2a381bd11ae131c04b84c5079227ac4cd8be115c61cdc0be839f0752037c07186d704d60dcc158877305a2180427e801f0829038e37b88cb01c6229a06fc0df0379038e4e48e0281bf0dbc136856702020cc44fb83cb1a1e0a3438180fd0122038c06f8f6108210fb634886d30ac6151c1f6851512210fb60de83ed0ac63bcc2a386d30d2214521f6c36f04da0fb2185c0a91e2506f64718563061606f47798910837b0c2c0de81010a16151c4f584c517c223842a384c7012e173c4b683d907ae1bdc4cb81bb114d173e37b88ca8a173aac461430b8202158c0de85030a8e142c185439b812e237c4b683d907ae06844cb839b1151142e1b783c50e590c2e115830b128a18f44708be111ae1f843138ae30e6e327434a8d6911b2324c2638dd518d61bdc601882511961df405381ab12d90c2e115836f11c6224417d8be10e0a0c2c48187e9124e31ac6638bd715a50c2e5f088d706161f944868925098a131c4b683d907ae025c4cb81a111660e6e36b8b26861723640f8cae30c4e35a453a86950e6e0bec64984c5098e1d0c635882514c602943bd87ad184207c432f839a837b142c34886d30616158c2e781bd16011f8637b88c88b9f173c4a247618dee233a2e7c5470d22173c31eca6f113d173e47085cf0bd206dc2e883c9098a3bca2e7c8dd15c61bdc42845178bd22a6228ac4c507920a12285c36f04ea0fb61e28c308617158c2a3830b07da1f84741444f91ea294c49443ed8ace158c31e439b8c1e0e6c2ca430b8e260dbc1e583c506162ad21e5c97b0a161d821e2c6c70a2a2692185c56706de2ec408085690d8a16244c786ff078a113c28b89a485e7014c02b86d31c5a162c2e7421f819a204a0f3c3cb0a45075e00e81e683771b5c1b981bb1e9906d616c801d0369040638f810082e7206c64a881682030fb40eb810107720c2c1f6871d092a14e43908f69198a34dc4b0808d04de3054149828f031a0bda08dc1a102361654775411b8b2a0a8445941018e3a0fb40eb83bd129626cc1dc830b092a14e428e8721020203fc07d8035007e25842c78c150e063c8c18e821f04461c44364817302360bcc0f28ef1112209ec46e818310ed046e24a85390a3a2f0c6c480711ae609f2080c495129614e4390851d03ae0fb41dc83bd073e0c2c080811b197d040601f8af1020126ce1f683b9077a0c2c24a86d30a7238b42c5868512be3acc2e78c9f1e55252e1f6830b03ae15a42b387210e2a0ef41cf8ca71e49) (ReplayFast.packedGroup 6 0x235c46c81d701be048439089eb104e0f1446f88dd1122353463581a3084e1a2c2288d9f170a25ec3128e5f137e0e940798955014a34220d1c6c30cf904863458721084e145430b827300aa0484361824512be148c30f87011d3605060b582928243109c34580551b3e188c4bd816b0dc6397a074c101004601dc34580df034a1c8421385150c2e2e343128a8707c6235c46e8a5311a901de6dd802301be069402d807701d2050438b81010e4203842c38e7b006a30a446b863f1e3216ac1dd8169073e1b5c24f8525143e2a5c206806501f604843638151055e063c708414180ee03a438b802301be016c03b80e1034a03a401a814107de110c13986590e421b5c38f810113f616ec0d082b7015e13f40d1843b149a103c46a41a3986a1f1479f414181be016c0708e0481d3037c28640e186ea38b203bc02301be069408080e10d0a00d403b87210b0e18fc73d8c290b56251c0be839f11ae127c29284d080ef1c84011871f01c21a140d281bb03ae196445489eb01c622fc41388e311be23744e48c170b7606a44cb8bd700ee2552070c1a50046037c07081bb01d200d41f781410b0e13e20a0c7211152040401180df0e3e069401a872100b60ddc666844f068e238c46f88dd14d623544c184c310ed03a6011858b0686008c0dd80df01c21c8402d81a506ee33342278425028221341a388a90b161b4c096872111ba068c14e80e913bd068e4a38dd903b633145d486c70f8e3ae2074c8270fb61ff414e829f130e0684053885b0bae0f241f48401080613142f480e90aa221dc03881a319c6128a227cea10f8e148a1a1c63f15d235bc27c40e18202069401180df0e3e1c84716871b0a2a1af401a83ef11ae13e446f8a4d0876238c46e8a6b11aa104c07084c3002a251c1a18890834b008c7be81a506e2110a0d2c023034a1af435f86c1089e1a2c5c2895f044e2712227cf830045110e02d8064834b069401143fd82d220f21cdc8af057e225a1c0c8b9057e22820fec74914c61ccc0fe80a71961008e39083c5004625f20c3c52512f61bf4256849e80472364080805b030e0db4011869d01be23a434b84510cb2237c64b8c1711ae1ff43ed88e113362e64567839b098e0ff42c883810ace38d443b43fd8ad2237431389be870317d41c04187830e0f1638f88e2830f061c47043b18cb6325c4e48c1712da2e644f580e30352265c4aa84c70eea159c3138ae31a9a1a020c3c8d9004604040c3859114220ec446b41878046040446b89eb11be22a446e865b12da06a40c343b183ae237c41388a91732196c60b896d139206a44cb863c87030ec438d846b070225ec1fe86d08703147c2c4838087631afc35e85f5146a14741c0cb2f01fa27b2011c72100450c6e64186aa85e709ac1794023804625f2188c66117cd0c3e0dc8e1685e702bc55242f18c56094435341fd8ea225ac0538d3c83e316142ef8a3516fe03ec4f68b37152d075e009800f0992200a05dc8931c920ebc44d402381be1c7c080805b004623a41b682710cb21a3c03280ff13ee282c18d8dbf0dfe05ac0b8858d0f7e20e421e8ac3012e02bc2d882f91c8a17a426183c909922362011c6d300b6040405d834706e2075c2c287171b8638ac0f8802311c907c6080826d066206544da8d0f051a35bc17b83810b61008e178802309f623644548891105a36bc42d80971d21075e05d837100b607c438f88e311ca237417980bb03ae0d1c72688e107c60cc413686d315c605f44a481fc85e702ec0eb83471c9a251c1f186d303fb16342eb81a1053a22a20ebc0bb06e2016c0f882f30e3e04040fe88d703ae24a447a83af1372128c0be830d80e2343a0ebc10111ae075c46e86d30b1a17341e4845f11a907f60eb810100b6037c05d837111ae0194186816309f607f401182f11616110a186c0fd0a7e2d7428f41fd86e2019436981dd8b1a06cc5c041d7820213ec05d83710e3e18240eb826d0662235c0ee831902d6343c03881fd12522a2447a41fd83fa23820eec26d01fa058c72a81dd03be0a3c58584f083af037c38f8609020213ec05d8371068e1b4c02d88d7061a075c36186c700ca02f40d985d70792119c41c80fd0f120c440b1817b02fa0774075851915c6143a186c9370c1a113a0ebc0df0176075c186851c84830eac3a941d7861e30c205dc6d301be1c6c34782410d860ec405d85dd19e60ff44bd40bb8762090436386d301be1c6c32c871f00b607c407f8cc1107227dc18d831504ca106c0f7816b02e20c7419a80bb0ac6075c1e245638bd20f161e2893d117224a444385c511410f166af860f0c4e23721d8c2410d8e1b0c36980df0e361a3c02d810107622c946b7806501fe0c6c18a816b0dfe16c21d8c6d301be1c6c32c82f38e3e3912120c6d301be1c6c347805b168a07c6347806481cb240c52180c711fd016e38e8e0b0e3e1c8447181f10e42016c17983c501be1a3453c8241068e1b5424b80e50c2a1c8402980570b1e3c944b9862502122ea446f894713fa08ac3fe882711522374448829f1306165466383a5076225bc0518cfa8987293421d850b1492103a122c61318f9016e06f871f03e21a34390805b02021b4c591858b048a09042eb861d0792189431f88d907ca130c22789048987235c1cec8d508be23721b7c89308be226a0f8c72111c207c43908af483fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b645b382751cd903ee011893b0a8e03ec48b41db8a72125419d89f30e06301471989ed0b522a8407e8f1e81f7008c45e88111d82229407d88f9090631942c080e3098a2a441e788190cc22e1c20240fb8b0a17741de85af064233fa072c6290c561eda04ec14701c2008c04e80e5004608140ed802300f6151c12282670dde240c3f4880b108622dc07d892f0656268c0f38885122215942b080770b7619ec03281a1068e0d4412c82a9113e0b7c13689f7072e07ac51c80dd16c90aa66048cc718d625bc18d4245804624d440888bd1276337c4848e231346189c1f885b907622b8c063847b137e3ab435383a90412094c5a183da83b7008c07281db1cea076c133853900461a4c2a386ef0fd2210c45b892f134622140f389110aca15840328259048a0cec38186251e0e09a62ca839f06ad091629c80230b760684736835b1cb2092c312821b1e0e19cc32b41db8a8e008c49a88bd127624b40ed8e23109e1fbc48b81e78b720f641eb83010b750276070802303ce03941348e7504d2008c2da82450db2027437780fb04da16345b3409d84d2008c2da82450ac215942a386ef120622dc07d8065113e0cac1ad83cb05521c0c44f82bf0456210c40587e90c4a3d8452c809d10d23544171409d956201fc04e81851f1e3082171c3e509de103c2f482dd953e2212154c22b10861fa44798bf116520ebc23e8533152616743568c07041225ba134c0230b6a09142b085650a8e24ec496890900ca2b8c0be8ead01d20f9413488a506760aa4381897b061239b2154c92d12762b8c0be89b70e8e39b2134ca750456189c42787ef0d2a327444585e904b2145c41e865910de1a9c7c7896e848b151c5f082451d3e1bbc1958903116e249c4888d6308662a440548e6f04d2227c170826d151e28e42b9807108a2128c25083af0a66115a134cd650fd231ac134863312e226a43b68c3284d3296432189a8848b204445e893b125a242448b8ead15c6131c766817d014e09144528cbb1cd90916635882483cf079c11fc93700461bbc49f41e783ce39fc2a380e103ce09140f8853900463a7c37784331cb2249c3128a590a72008c72c86251086202c260849b0b6a140c11f8869013a2554579804b0f06270c3c58d6d11e62fc459485810d5a0f7c0ac8253005e14d211fc4eb047d07c60f88e7e848b0b0c15f8e9f0dde21a47b1889e83e314e40118e9f0dde396449389110c4a296407186ef03e208fe6a8830683e310cc737880b017e13d41558bf115ad079e2a38023127624b40d181db8aca1584032822b034b189c011884f10221fbc29c87370b2e0e7c1ab830711f213ac24183ad10de160406386ad02b2055c32f82090ea5068e01188bd0e6e0e7c1838cff03463b04161808b10dd068e48b88bd034622940458c7683471cdc6ad8b4f0c4e22f424d8695193a068c06386a709062e1c3c641a3969e22f442787ef072a068c47c84f51d99068e2418c6512de1ab20a3c0231cb904862b086d907ca1ad208bc01507f5040601180fb1d3e008c37b88d281f73a7c49d40e9921232f449640e59d4e24fa070c0230e51037e18e8b1481b706742d640d99c5a0dcc07040bb90b236b4447405b95de2ce43524035857e35046358bd71392038c3a940238e3a382c011805b006a125c66940358e4200d401180df0176316c30b8a788177016c01186d513c9016e01a80230e3e040402d84271efa1c8462283c907c203ec46b405b8e4225f406f805b006a008c24b88e908d6146c4bd87010cfd016e01a802301be015402d80bb18b62c1453c40bb81d200d402a80230daa125c06f80bb13de1b54080850105b902ee01a8023017613bc4e540bb81be00d401186d50e3e03a408084971156039406c8347022e274c26d809701b6035c6d780bb066209b414741178202037c38f84970792119c28c81db0a362b3c292811681b300d401186d501be1c7c07485ff0e42125c02d8a790cb211ac2378ed70b76146c4e984db134606844bd80d901b6035c2048def10f22214182888081cb240c48089050cb60392074c035004632e41f3868f13a603a41548df681d3008c06f86d5006a1c845208497193500d6011805b00ca00d40a3814b13a60f241b380e90cb20692074c05b0046125c032803501d2304456e403581be008c0748121028e00d436a8269004629e432c8721028e016c36a8065034602d44e983c904e60adc0d085bf11bd076e49888491249068e0a380e901be1c7c0808023092e29e436a81a30cb21c8402d812100ca04b40ed8c4513ce136c21d8a4d012e02c40a28eb70a02376428e8b0f12f61c041038ba713fa238c45f824d0d56237c0d288a900260a840d4885b16ee22420edc147004629e432c8721079206920ddc0b119cd06962dc88de8347184463e414781be016c01180e9092e1b540328e2d0d0a101a08bc8f5130a24a207dc39d11c503a606f802300b6019407484970296051c0f389d281d3016c0118a790e3e1a5c6f4805b004629e406f86d50e3e1a5c390865901d2125c032810115fe17dc4e984df022e03ec1e483e50b9614047548095047e07c40d186f70a31068e46688cf11920b8c4604121892e37741998f8881d3037c02d802300ca03fc24b85f6804706940118ebe80ef199c7944023804601dc07485870c7e2e12074c023034a01dc390810101d2) (ReplayFast.packedGroup 6 0x124c6b58ddb07fe03d401c8543165a358405b805304ca37942a187030d92163c4db40f587960ee46b58ddb01ea00fc65b871d09d2124c04784b90e021bf478283df1cd90f2e1e583cc86fb1c8c2f985fd0bce0df471087250e3a124c36783eb167a35e45968089007e112c72b8ab9166d0fae38e872509d2124c36783eb09c2136c05883fd1cad100631388e087fb00e44b083fd03860c1a1fec03912c215c42348f0487d700f438e84e900d6327c6bc83070dfa3c1466f83e98dde1bc448e43df84ea26521eccbcb07632f74469437d86fa35e459e84e90bfa0ec437484930d9e0084763437d8bce1ba42fe83cd07960f64135837d167a1c0478b437d8d9e13a4249871d0e4a17cc2fe86e90bce0f3405a837d09b609ac596808d07be33141f1cf17007d0f7e22581c31a7e15c45aa805716690df664f83eb0a82112c02b8b551a7e0df21ecc49309d217cc2fe83d5097215041e143d5811e00ec1e143d1992214e462f43cd89d2124c3678ca914090f2e05b8055029a0fac6ed43b18926381a1d2c6311b350e761e683d112ad0dde29585ea86eb1c0c19d872886e71bc449f4367875e2992055c7390f56131c26280ab00020f721aaced11d9d0d0e251890886671614506842f06c626aa18dc03f13da2d42180c09501cd035e06b831b09ea0c0206bc0d705d6021c0af8b8e848b0bac00e82448637035c00e82eb01da022c18d43218ade008c2b943059ec2111438140d781ae0c1470d831b86020bac043830982be2d5a182c30904d60c6c182894f06110c6e06b82eb0116253425d8c89089234da184c3091556057405e4309861202f203dc02300f50c2606b82eb02ba2d5c182c08706030634137833b1ca90b8e0db825903d507c6293854903e1035e17580d7031a0cec14a426184c217ec1fe8a9a84d3378470f803e848b0ff40f5423f85921692100c5850bba16aa0f8c49f1a4e15f41cf8d2083df023401d8cc50dd60a3a0f3c2ed11cd076e7008908839b09b41478d83011a089401f41a5845a08243e141a3835a1df43c0872f009615441ea84c4830f1b043628eec82a31c5438b8150828f12cc08c8c5712c23bd2090c5390a9a231a072c5851699031e063823e81c3189474640c78046268404e8539092a146c07080c701ca249c09085531222051c1ab839f087a2aec7464147892a14e428d8c4b060e13ac5b6833b0e0618947838e2704cd0486493853900463a7c72c8625024209a40f841218a72125428d80231cb218946258f07060e099c2c681f109d61b640a340e58dde031e04e853900462044427893b125a189c5718ead073e0c1c67f807101ca2bbc09083f106ae13d448b886f0aaa0b0c0508d31019615e406386ad0cc2073439d4121804624ec3138aef0a720c1c571849511f2120c06386ad1c461984104893502421b64275858d028f3aa45b64121909e204448b85070aaa22943a88a9f0f410396011892d1d5a0e7c49d853901ca23e41ab81a281cb008c49d884f0fde126c28180e50cc206940d140fb85d62e3a04ec147047e03ec04e80e1004626842a381db03ce0cec0908e9f0dde2dd44798885058208041338eca8243079c19d854703b6008c408893b121223e40f7812100f624d44d185bb0762222c0d0891713b615942b0825900c9048601189090676151c2c285dd02422eac48b8a61098a061c76683c90e060b842e689ed010e04da0f7c02311f224ec42782770cb2388c32f8661126a17746298917030e115c381810913d9079e0f7854703b6008c74f86ef08662f8419589030fd2202c44f88f3057e0804133867b125e0d1c1a881e718d624442b2856100ca0f2c72c86250d4a1a9c3aa8c828403151c01185850bba04845d5891114c213141e48b1b0ba107be2a381db0046204449d89091d82229447c820105c61a4c49a89a30b7619c41d8888b0342245c24b85650ac2019412c81ef0afa15fc23d8a55048907be01185251cda0d6c72c824b0c4a27b40f780fd0e12183a171c0231276151c2c285dd02422eac48b8a61098a0f242e881a1053a0d1c37b88d306562e5a090c02302410aa60718916848b072440c82058102043413e420191f224ec42788110cb2388c32f8661126a1774629891701c613143a583c90f2a17440d0829d0dee0d520edc02307e2076c19d82011d3e1bbc1368b290a4a1c0c4f686550ca603f45c5895d070e3a92100c33b07e22f8449d8909155e120c23e85250a661604381862513da1a943568e230cbe198449a820510de080404382c11c6e222a102c24d10221fbc05f815700421d4453182511116177c55f42019022072440c41db87e2080474f86ef0866240c405889f17e22ca423e82bf0b02149429981c903b639643348625103226a4356820b149d08061f88be10fde204449d89091d822294557848308fa1494299858104021014352820d170e18944b78e59038a3b22100c1c9072a197c40c8751149e2ac41078a62839304c4097829e81f702740e480fa81cb120c55786a50b02043c07241db89061a9474f86251cb107260118539092a3a7c72c89ed0ca603f40e440fb813a151c07d8023126a24ec45e8671004622f449d89351c46268c42787ef03b6080447c84e7191d080655784831a1a11fc2c0820d021e25ba0edc023117a3b6c48b8c8f09ea080207dc02301c202742c281db01f6)) (q (ReplayFast.packedGroup 6 0x10ec0a38a4b0a8e0dd4312863f12c21dec464810904be165c447848504fa06141918b4f08390dd629c8f52838714e473686e1073e1dec1ba870303861dd44478485063a1ca413d89e3071e05f41dc83bf004207b47614761979614e424a88cf0e0a39b43708761097a2f0c25c839f118213ac24188c50aa628841fd84c702a6005404b80e70eea1dee312863f1d291dd6381838d0e511d8629c849501123c7c4b084251ea5117622e87608ee7120c53f86ad15de1d8611887508ebb06545dc47558ab22632199c5df0666310a3a9c6f3114d1d2e7aa8968828f14e40a3474784e6289239dc02315b10e0e13983828a77125429d46b58f8a1ad233bc26b0ced145e24a85168e73124c54e451984d6146239bc68515511cb61f084ef09b91c4e1b689808a5b14b4218849e8e1300744a946f79246247c48d88ed0cc629fa346c6f3118d0546346868b02a20192376c6db1545019e4b280668dd71b745aa46e98de62eba132cd610b95019e032868700cd049e0938b3d0a72085c132434f869e0e543874453898a127c2bf857d1ab6056c229876b0f4a0f72371c087129d0456045894e821b043408a857e8d7723d449884c11a52247c0118a1514a114ee044853b09711ad62a08b3d0c8e3c140fc860f08510aee15d8bfa8d3729c40bd4163856203bc0768ce10112058a34cc08b19ad0dfe1bf88ae89ef13dc1778bb4881b103450445ef91d6243448885ef12251a5e6438e7d1d910d16092822305160d1226cc4d900461c943414241849e090460546958cd60832274ca55093e13a44324693869a22922f9c6f5126d17563458ac487cf3a741f38a8687d302dc26e431391420c4c44d41ef8baa24220f3c5891c5105e60bc869301ea1a6c0268bca82f303d4349804d0be605e40f385870e3a2d6407a804d03de1a5438e86f507d2248a0f3c0f50d2601342f9818f185226d412d871d07d2079a34ac869123a380444f46938f660f9407a8e2a8d2310bc45f468f8c72187205dc8a70176230a276cdd7119a1be448e440d89da17941f2895b08e210321b2c26d0662343c18c811904c90c4e4498a691129098e0df8a5e827b2f3c3938bcf179a0ae41b2813d0046321c43a832b1566008c44586ef110904f61b28721190e21d419587b9027a0856138839704c60854189426384e2098c11c831286cb0d941ac8f67111513a6274885e8d03162c57343ed8c7e161c62783ed07fd19fe2bf8c0d0af919f644b8bd30aa6008c4524123810e048a0a7c14f064119de04382d1051d0ffe1ff870281b7195406d467389e20a3a162c2c5019a032c0ab881c8cc311c4190463d859e2d042c688408c4716345f745a18b4212f230bca831ace11bc34c461580fe18cc251807f0592164c11f8281022a264a309c6651ee21a92308c26d0631183e361860d8c3a11ac31046038d0e2e222fec4c50992152459f45f798ae0c522eac52712450dce1b9891e8b9f1bbc49a41619b2a05822e5c20312ed171636185bf877a250a2d7c13f02551036720840d1ded052e0a5871a8b4b16142ee824984923a4a2b9c6f9118515be1ae83128ad3139426f83e50a010f8e16f8bc11bc20f8a2b3c4bf097a124c27f4563842a098a28cc2d11879145e6828d36885f1bcc37c836991ce008c46d430f8732128a0a1c6d9061e0da40dc842f1356052c0a1451584e23bea287c00f0022143615087f889f317d450b44ab967a12ac6e7416582ca04aa225c44b096d13a61d7885c89c31c3c3788663123d136638e84d387d2248c261c6f5127512ce25b84b9089617520cfc0230a72067a132c26d066209920f7c7250e3a239c0f784b284cb37146c341ef8e4a1c744738723098614e469f849504da136426981ef09e62584132899a89a714e469f87250e3a239c2698c9089b314e469f87250e3a239c59684d3811a258473944d1978a0b4a261c5ed09671bc446d44ad916e29a4459421391de189c479411184fe09ec088821319f111f613d85970b3209fc0888213154d117e16081a709a5115e31f844f8b0e31c2221c5df0b0a174a219c03903f625ca206c6d909b2053474944078c563232202c01f08310da60dc85df0db216145c0830f04e61efc5b7836888071b0435f808d1ae10ffe2248293025212d42a243eb80e2022c250890887ab36e425c43d1924632447518306879720dc011884e86ff154c2a4837d917a008c45843798de222f2132c26d1359077659f890a81eb13a4367837d0dda05e44ee82db01ea35b40ee82650a8213a424983c31c0d09960ee837d02f213a436786ed05b603d46b689dd1af20f5459641dd86fa05e438e84e90d9e1bb416d80f51ada00844ee87250e46124c1bc81dd140a3904236818f0b0a124c61485ad180a19541e880e50ae23794029826483bb02dc0c781dd0366014c61486991c2d03d627486cf06fa1bb416d817901ea0de41de83ca86f30df46bc8b3d0dfa2fe207ac4e90d9e0df44ee81790926381c1be81790d9e13a44ee86ed05b603d41e586cf137a0f8438e8a0506fe15c40a4837907721c941f583fd9b7e2e0a1f5cefb063d0dfe1e583b90e4a1c74274849319220f442b28c57180a0dfc77f43cd8de6233c50988ca86ff09d46df8f4f09160dfa07ac4e90d9e0df437682db13ba05e407a85391ad631d207ac37d02f21b3c27489dd0dda0b6c1e587250e46) (ReplayFast.packedGroup 6 0x5f40c1888b093e18542998c0310de0e943a6877d05d6128c03c827912d61d3c05288bd054236bc65881ad1c720d2c4b7841f1435029600e80970166245c0d884c907ae1ebc0f440a3927e18cc4848097114a18c442787ef1022164c1d480a3014a127430a8533180621bc3d380b3122e131c2a884c90aea155461083dd0cce16ec11686aa814b242442787ef1022307463589928147229442787ef117a3b046a28daf05fe0442016c909012e229442787ef124607bc7008d1f093e21bc48b859301663b045ef847c805724fc00d8729005600b204cc26f147101f60c88aa0805b189419d87030a4a00b443782e107d62e72016c62506761c0c29286331212213c3f78811093e128403e8075132500ae00d86250e520cec381894114461504015849309ce386c437802d0a8e2bac137893507c6222c165809909ba137c1e486dd1519026604b8adb117a1b7405a8f1509b500b670d886f0c4a0cec5118923127e189c49d87030a4a18cc4a085910fde20442be837708ea19fc0168097013222f41618cb08133386c249854104d6253c34080b507c612d478a8b0e805b139c24989cd126a08d403b83c91e1a22f2015c9230a82149448b8bc71a4e347c2bf857d0792025c0a9847500563b34135894f07c6007c6a3402b89ea100a00dc941127e164439485970b2a05f41cf801b021200ac23a848308f623e4051802d114a0cec04c886f02b215fc07b80c7178e14e405240c789ce031a07bc729067602644378f8d1211032636c8568818f09bc14682df003e104420c83e50c0100b60be884f1022060c6ea888b04ee23e4084839f1212031c281802d0926139c1ab84bb167a150412e808f0aee00741e48d46805b140c016884f1022245c5e38d271ab615fc3d983b302aa26fc3cd40c7924614e4183832d09ea151c2f5886e814724fc24188f902120e7c0be89410b22149429585331246242467f8307014a354a015c1090056250449f8595073e165c0be8591109e204435686a50462028c292810f0a5614cc2c089231212151c18380a5114a2db40c184eb04a6245c3c2855508b9029619d87451f02031a051c6a50d5a08c4015859702fa213c40885830afa05640aa8aef10de012c3c58253153e229419d809985c20fac14a401b927e25042cb817d0b2a1ca442787ef1022006c017842d086a0e9c2188c09169e160c3568aef026608c440c8af300961e2c1298a9f0596071c45287331d1622f404c82a08037250449f8595073e165c0be8729109e1fbc40880c903060614445820914c61d244b88475090611ec3d2873f11f2006c0ab890907521d0c41284a10a4e15d42bd80a5122e0f6c05189350bd20f94209801d10de0b2406740a38eb226fc56785bd0ea21bec0d580f71c72028c09d40a5898a131c0528f4907b9055e24188f90fde213c3a4879f073e126c1d98399074601c40ab886f0aee13d412e8307167a248c25b8d271b7115de175801d107a078c2f481a10b7a24d20abc2c902ad0e8e67f89231a4e245c6dc84e70975055e24188f90fde204406580cf012e055c2bc8c831ab626fc48b89cd1269032649f89410b2e05f42ca8729114a0cec0648745117a15dc1d1839904de23e42e4828d10de0b7c5468d6d0e56245a2bbc17d06761d1445e849b109e1fbc408857705720b7c170888b10de0604004874901321e7c15083b3038e1a8a2bbc17d06761d1445e849b109e1fbc408829500e2022c2bb886f0e921e7c1d984830412002404c8dea8e8b09ac743457783023ddc44540c9914a1ca419d893f1282165c0be80c90302222c16f89d88193165448483a914a6164407488a50b2e213c3f787490e7e0cec48487c302fa213c3f784a11542032444582090036035c75d857b10de1dec45e40c9867624243e184a10a4a1c0c0be884f10220024064886f19760ce44b08100819307bc292817d017e0b2c27880c9122e125c29084411d1622f404c87448193026c263857701911f0e0be884f102201c414a82df05c2222c6fa886e84870d6c12184251ed5001e39a8133000d1f062c3818f0be11efe62e83210a351ede04689ec8f670f745f983b28f5f17a449a41c18db6070461c82b08f5b163c16d42238446049401f47a18116332425d83b9065d1e5632c83c9150d1e361cf8c4e8f07161474042db8c3a18842358428813f027c04d8956847b0b6c523823d13610b6e3668caf0f0606e416d8a470d8a0abc10e8d168b432494493865b125112be7118934879b0f34546448b895e122c28e852108d20192257c0ff1315100e17089ae84131a943568209046225ba1b4c5490aa60da21a0cb3d06822cf40ce8aa1167a12d46a543ff84da100c59e85390dfa06741ff8d4a880709b43ae8d3f13da194c0468403095e168436440c18a92030468f44778a9614a423b857c8b4b1b643d884ef0162169477b47878b1a3a0220fc667083d1e0e2f38a0c83771b542b687390376019234cc2e50d3108d62de82350b711e061688cc88ef70b0c067446d88da119c28d476185b21d823bac6d912a2390426d80b10b1a09223b0c0b304e6138a2f2c6bd17c913b642082ae890b223c20688d11b52229a20ec4a1093e3074668440d8e4a22fa12fc5e5092e10320e1cbcb11a5040608084ec828f2f2c29c84950de61f6441187051cda1b843b081c319fe0c1c0388f1f084a))) (q (q (ReplayFast.packedGroup 6 0x336413832b03a62acc42140b3904e09cc1bb805d00be018c1998097019a204c05988331a3e090c1e54333819e205c16a8333109e1b5c4f4433386660ec21d9c5490aa60f2a1d8c727108d0e9e02e8063075e0fea1bbc377104d0e8e37c882286ef033c40b8727108e1c844278333103e0afc7bb881a8667325c32c80cf102e0174031865d0cc6210c41f81b90db6162c2eb8a0d079217a41fc882a865b09cc1994329831a36aa0d5c1ab10550bfe41982458432017c03182438aa616020d6c2711b19033e7b282190082010c0138045004a00a406781ad1029089e0388226846b09ac19d8e86843f025c10f422b8dae09ac2664219909e1c8441342099c0220ba0d6c84702e7198c64b415580fe28f2067c82702aa206c0678725109605cc423816d048505ce0aa881b02e6033c362806100c632540d68c250bba05f43568c191949074e39081d282ab033c0aa826d020105ce067822b058e0b0440d826b103d033e01380450052010c012804102aa26a4067817d02e6267c7b28ae3108d05ce0aa8209019e05f461280cf058e05ca0e9c6ef109d05ce0ca881a819f033c40d821910960b1c01380450052010c012804102aa26a40e2806100ba018c11a8243108e32542c285dd1056074c0d083f9194a0f241cf85b10c4a1aa432c865d02e6386211ac235108e090e1638027008a00a402180250082319c4cf8183184908d61638c950b0a06b2115c84b0433055426c420989b2212a067c22b043201c402e805f019e204c104828d05c2209a115c2b904120a32113c0cf102506b60308063184a05f432685ac82e71b4c42741578de6208a0aac1550b16055c41d8c290c7e05f42d5839f104e1c94425817310360b1c61241738676287c2928341093e20ba0abc157104e162c0b982b905960b041638813103e206c371826b0db6253c19d89611f021b24045828d0f8a05ac2a2843f0c4105ce7b288470b22071403080630d5a05cc31282090e0614947b741ab875e32920aac15502af06b4425415582aa0ae40d5858b05960b0416388271026207c40d833b067209ac1468b3102d606fc0ab85c312e506b6392882682ab05540e28173184a05f40d6826f0433082414941ad80e2309402e8155038a05cc01380290082010c0228025133e017c0678813011620bc3c8806100c6294c41585e10d5a211a0d5c027005201040218045004a05544cf858b038a018403186bf0d821b3436d85c10db2212c40f8833058206b441585e1108e1ab40b98c250c4a164c0be820905261c0c29280710356129c41742098676209a0d6c2c1004e00a40208043008a00944cf81c500ba018c0b98c2507f605f41cf83af105e06ac14984bd044e04a430d861d087e086401f41ab80be01c40458d31102505562ed85d90bba212c41581550db6207c16081ac82ab05542ec88470bb6212c2c5806100ba06ac40d82c703a606846a48c968357177441585d9035a176c42582cb0356204a0d6c8470b16018402e8063184a0fec0be839f0c9a16c20d5c1550bb6212c1608827103e09ac59881bf02af162c6f985d682ab0f242ee882b00ba018c1fc413b84de0f8a099c2df0eb5024e2c7827504860a0c21284270652024c03240fb81fa122a07bc5870be1031e032836b1ef5028e4bd80a31a950296662829300e2129a051c0230a722424292899c812703fc4c4402d8bda250414b85250e52001c195892d143e027472c89ed0ca603f43d4851d0a3e09d423584670d861afc24b831506320d1c1c38389071605ac0b88d7d1b06175c04989351db601ec4c18245111500ae23d854b0af9001e3948525000e0cec38186250035001e4a0893f12122294015802d109e1fbc408801b000e1854437402d9212164407484a280572294484893f109e1fbc03f849d10de006c2cc86330306300c39e8019000e278447c4007800e006c3948941127e0fc401680a2800f242400d86250b221ca4003833b0056253c38180e900e2149425340079212006c4a0893f109e1fbc40888a5000e21bc30a82c919b1001e4528909127e006c3198591109e1fbc05f800711f203a424189b907f6060c00c8d93093d001e39482d7017e2294484893f0036189c49d86310c6618941f8802d014a03dc003852503de2e34213858f04e6188439d81710d7e0aca003c91718d6213c3f78777000e031a07bc7ef127e18cc42789090c4e24ec3128811083a0b5c1b085e50a4a07bc13981c11e4e3d6a063cc6b109e1fbc60e849f0afe0ea45e38b8d0e9624d2052c2d70dba344c1c18ec8814724244528631109e1fbc76080a309de031c0888183014a222a063c8a5190e0296175801d19161e62051c8a5117a3b0405f89090c4e24ec31886330c4a213c3f78811122e0aa463583a50e9a1e645ed807116761d441158077126a10740f78527171a1d3c0328c8702ba03ea04dc37701361d2a016c8f9005624fc00d8627127618944a08729012e00b405180a50e06396419f89e318260ee41ab89171a3e248c24a84250a41029604b85391246347c48b8db90e8d028e394893f0036189c01588a5127618944a08ec10146248c68f89171b72139c563817d0306222c0528b3d0e02097411481fb076102963818b7b07a9028e29c849514460dd418e83b9162900b604b88a511f224fc31386310c66213c3f78811121200b428180a30b32) (ReplayFast.packedGroup 6 0x1cd206ec0250e9900c6012803081a700943a44099804a25c2043c00d004a28a2033c025132d0136366804d013213cc06984d90d960c7c76f86cd009a021c03340d38d7e14dc501409d86d2236204cc4d9013218fc07b81950d9e1b3402680990d7e18fc35e809d1a0a346c3df84250f8200fc36584390c0a03f40a782a6813b026431f819301ed0266366804d0d7e1af439184d90a721b941838c4b0e76148432384b2810f0cd436086bf033e03ea033caf1007d0106192856e803714945574011803624b2007c5e90b16019a003c00709de035c17086e10676010401184970e4e003c00880dd01a21ec403d808704de137414683c9071605ac5b583cc810f13bc26884d7173d004624b833b026e2e7a007c2e101321c9c003849706760b843708087013a09bc146800f00221c0c0a1851b044a39c2008c33b05c209bc008828c813b1c9c19d82e1013a2c740a1896112f6142412b8edd072d0106393826f00820cec00384ef01ae0b843708a39051a037406880d307c21cb40b48bc508c611c420885a71bee1802069c04105c228e4068833b051a057406b80070e4213bc2b884dd07920f941c5816b1b0e0f32020c0410dfa050c067c72109a5010606b80071c361c8419d82e10dc21c0c1378a39051a021c2a2803d088a112421f8041019e05bc7ad84d2819f0cec06b82e10b1a0f9436c816902d6175c3108ced0dce0e5a020c4ef07c205a4207841101a61cb423881950c0205bc69d40078e42001a016c2390ac5001e06780070a2e0cdc02040138216114a003c013019e001c05f8727005a050c292897b040e05e437987d9118a230c2a984a10afe042c3bb88ce82f3064465d414386760ce47c0402d819e0cec009800705c200b448186f3119a09b465d8a3902fa01c404384a1001e14946ba8926805b033c00986ef000f1b841708727000e0404136802d07d628e2003c72706760b8400383eb0131001e2928007143e24b2067c05d019d0456377891c819f0b8419d83d904da28e40388087019e045407ac52501e904567c084d281eb12845ad40cf83de0faa031c6f911a50176170808b0131010613785c880270cec17080131162010451c85c900e22f444564041802609b402088a680871c8445e40418df222c2009c023117a004c136875280270cec39388b905c228e4146808702fa003c4598ae3116e3e04008c19112f5003e4f68f1c801b1ff40068727101900367aa8809001a004c0078c4117c5003e00687fd0c7e202c39086ef102100363fe80130086203c006800f0fea0b2c16382c10fe61fdc08a87f8801f010c4078f55101205e400787f300221fdc15f87f90ec2075a008cf770ff9003e021880f1eaa202416182c90ff201043fb400d900e003c3fb850f0022003402e8c990fe901763fe8f5510121c9c40680630ffe37fc0eb400f801a003c06787f300ba01c4065405d8ffa0044007805c819f1ff40098011001e022c02ec94f0a19004e3fe8013019e201a009c8010086203c07a87f300ba1fd47aa88090022003c0eb80130ffe37fc39887f8819f01743fa8f551012033c0eb82d5028503d63fe88011eaa202402e87f503ae02cc3ff8013100e0bac0a180ce8027003400983f6819f1fe4287805d0fea033c4088043101e004400782a3057e1fec5ba87f680bb075c021880f1eaa202402e82c105960b1c3fc87f304c61fda02ec80103561fe402e87f701ea1fcc3fe8f5510121b6468a87fb019e1bcc408405d819e204402e81ab0ff2003400881d102fa003c0db85190fe60c3406541b786b21ff20d5c011001e0a820bccf551012178c2f48be3101903d6006800f1941033e39087fc816717a41f284ef0ee9010e0eb8723101a3d544048043100a13642c5825f17c5018e1f88be280bf1b7416c838280bb1bcc3fd4045986e066459e40438e3a1bc4408404184d606e431e402986e22aca013c37f0605009617f802500ba212c0678817004e0b9c177881b102603d40268209106d009e02e884b019e205c07a802500ba212c0678817105e013441b802710560d9c0bc883a804f017442580cf04b6205a012c05d10961c8c0598725004e009441740278432033c40b805d1096179c27b80f50f92204c4198021172a08f440f40258166017c031802510660ecc2c04025819e205c02e884b008a010c0208029004a009c0bc825b0356267a059c0cf102e017442582ed104d017641383b1192e19640e9883f036e213c02e870d17c101761bb80b3103e28b402e41b780ba033c40b81b7034202cc40f83770da62b3438d856d05fd074e02e81a1141e08620b9c3e50b49055e27383bd0b8a27e2066c6c317dd0176122805c80c30d0425e83bf198a2a8202ec0cd105601740318c51019a2f842a381571076018c02f85830a4a018437080cf102e110c652839f02e620bc293883700f6079a0b9c83306ee017402f8af91b7213ac11384bc82af20cc066882b00c20ddc02e805f00c60e9c1fc882f07922be46dc84eb043e1392066c0cf102e033441f8245106616344e340cd904e1c9c390884702e6213a030c061019a0e8c1e540cd82ae0186066882706be213c1ad835d00ca02cc37081d30dbe1bc441b83b100c2018c35686ef0c4a2e3442141d38d7a011402180410052009401386d9102a05cc42386ef108638c423986bf17c21bc42a38ddd106d)) (q (ReplayFast.packedGroup 6 0x76e05381d282db2acc48e400380061dc202dc45b00b504e609c84c68107128c0898082814702e41f8890902da076c05185dd0b0a1b6462983e5092e174c1238b1d09ca32dc28e41db917a21bc48b80a1114a01fc18f89410e8216d458c8cb11d9a34f42648139026e270c18783dc82db2294437892303b602e622185dd0b0a02e41de8a3f02da36442ee858501722f6450b89ed077a10ac59e84bd0c7e194c27a8a3f011a05b40b5822318ae0c6434b40b9877a0f9c1d985dd0b0a0ef451f86bf02d2174c05c84f5079212542fe8db881731afc1de85dd147e05a45808585142e1abc363846b07ce1afc2ee85850b8a0ef451f845d02d20dec2498a17080a11cc27982f906c20adc05c80530c7e1c8430b4473877a0eca202c3e7077a13d41d943e78bba161450b85c50d7e0ef451f8169160212a41f383bd0c961ac4044840487cf12a42e283bd0bba161450b83e70ca6007c63d446b8bba161436d81bf09d911761de8195147d110e2c485be887b063c2ef8a36881f103c45b4435841a0262207c0230dea22c2118c4b9096e02241df8589152d00be0178477181218c424085290d5a15f4118854f04a6012c3c543e793da02241d9438d913e01fc43443138626227a1bac1831089034e39f80d281d7054c07543738d0a0f9c716430d8b163b9a122c493154508fe1378b68845f1b1c36189fb07a619642de861d03421a6a049c725012608bc37e863f12c219140a1808d0786159a117c093024e0cec3908a2307b1070e17089ba824f0cec39087250e4e09b418681c31cb22cf40fd877f06ca0e1c0938a38838709b44b08bc1011a0e1c687816b1b0d024e39387250e42070c049823f06560c341ba8525167a0dcc0fd86fd0de223b448d88630fc608bc24186630eaa1aac122824d123208a421881990c0d0dd63938093047e0cac18687210e4a396431286f10ded0c3629c8f8101fa09d4186423f81261c9439381471e1d08be1958e591446149447688630906336a104c38f071a2de2049c1c300421c843928727114a21bc049892302ee0824312863f002108263928721126a23e4393893f09061fbc72c8525167a1504557802b0b06081c0fd854f02b208bc303888b0862302c4968011075a091404c8208845f081c4a08935127e1fbc1f9817d033208fc49680111a4618c411340938e4a1c84393807b086200443128a2301260e3c1c68b791d91070e39087250e4e048411781c311f224d448b8b031a520e7c4918cff092a14e40448961012619d41ba422f8d76244a0e1c727024202fc392822f0386103c47786f1086201ec476440f8e4a1c9c207892b0de210c403d8920881f198c39389fb028e1bc4486832b1612242a0e1c8f11c8e24945578525038508be11787e711e2391c4878483155e2884087855d081e19ac0cf812f098d103e263820d1812103a117c663045e33dc47587dd098e1bcc4e48a0f182e1c3c03382db846604d4177422f8cc61c84392872715da2454378890b0a7229fc3128e59028d070e39287270862287c30389e3077e08ba0bbc72107b10486249872109d60f2c0e1858f087a2cf42a0853905b605dc7648f350a4a321c4608121155d0b6e0fd82da8387124c27583cb0e421c940e1842d1cb1070e27584430e4210d40e1443d89260f2c39087250e0612e472c831d070a0e3403881771466321c242417785d6124c2c78725085a1c0c25b838f13c60efc21e862118de05c40bb81e50d921b642ff4443888610e44b0842d1f020e0c4f144438e42321a21cc08905c910d629c853b1e023e0421289e288631c8439285870c7e30a42d583bf13c60dd416d8a1f042e2cf21efc5430a822cf429c8dbf1b0a0f7a216c541167a14e40fc87ac883f0b1c58643098d8612e2172c2eb0611048e00e82e502461a6220ec1e9043a07aa207c12f013d100e334814e87ef278c50f43f393c639821f5c0dd0f7618da0abc22d043d01162fa8aad02ae27b402243e38ad61ce21e6c26b0f0108ee1b6823b14150f2e37e8f3b12c108a6381822916790ece25f8d4b16790ec604582e5129a34da194c6c706510e9e35f81b30c450e962d88c610b650d161a285b087470ef422b439d811204aa1c5c4f5097d0e0e1dc835686ef22646c388c68267063409943699272227c15f88b6867318b4088404d892a013455c43379e7209ea199c9151e8e15240118920864b2f344448e2f11750c3624a848a8617065465d4307863e1bc404dc72511b50096012809a813f00945ed400d801a009404f4303804a003420e42ff801a00943b94241804a003412042ef801a009451542ed801a009430a42c5804a0b12173c02507490b6600680251ed90b2e006867e85470034012839c851b009423e4263804a00341f9425f804a2872055c00d004a02aa12dc00d004a264a0d1c00d004a068a088c0250221095e012800d14b50916012800d16bd090e012830a83fb003401281fc806b00340128034847b009471f4239804a3532113c0250e95087e012896e843300946004209801a00943b34009801a009400441ef801a009441241e7804a003461141d7801a1f2a0e9c025104107460128cb4836f009460141ab801a009460f419f801a20620bcc00d1905000e006800282df0034397414f801a00944aa4137801a009457940fb804a00343a8404b801a009402540f7804a) (q (ReplayFast.packedGroup 6 0xb2442d8bcf09a60ae402f801d11b20274063807b0bf617d400988e311ba03d44738cc7098e1b5c04b809b09ea09cc0b1409b8fb6235c18c809a818f2f3c26981b111222f3c26982c910b60ae426b81b50566031c03242b385722f3c44882c910b600740f4818f11220b2442d82b909a62f3c270801d09ae12240f4817d083a237413982b30d7e1b5c47386f10b32004c1cf897b08da104a270c05f012e136604e84c711b1135e00e841d03d6017c04e88d91bde345c5458b7c86d7148c00940c78e3e134c164885b015e014c15c88e70de2004c37988bf0dde0dac47085e50c72347406343698dde114a067c58b019d0136026836889a7013475a4325809a0c92199c04d06650e9602683a489a301342b340c9809a0322008c04d002101ee026807a899b013428344a9809a3cb224ec04d1b6d122e0268ed2890b013472c447d809a2b2223dc04d09f50bde02682f685f3013417c4477809a2222239c04d11c911ae026872888bb013427e4453809a24e217ac04d05e9113602688ba8897013449e442b809a23da206c04d09fd101602689148803013428043ff809a241a1f4c04d11450f9e026886c87bf013430343dd809a24ca1ecc04d12550f4e02686088767013430043b1897212f42738d5486f715b438c8b9083a716ec2dc81a903a50dde19883fe834b071c0d24213842623d21b2c02300250d7e20088dc809b1b84026871d043101360268ede86bb008c37c8012865f1bd447041bd90ee06f4470431f91b2340c42d404d809a136218cc52711ad01360268318860f1134225404d8e3a013418341cd865e073218cc71d0bda0c1a187c40d11a1086618f8940842305f462741b798d62f5c52983af137226141088a77030606dc10c873d0906377a177c27507bd0b0e381831d152a36fa129c331047d018625e8061077e16a47b441c38b1e2b7a0bbcceb0e05004e00988da82db09b436b82d106da19dc5058d2b0561037e06f8702821b1c0c50081fb1679033e36c85cc813731ac3bb401382da004a033c32b0d71006e0c1828c802722c439380131132026c49082bf02ee1c84491834f019e242c07186f3118e0cac3f1891f0dde24740e1801b1232019c29287031f021894084864302f2160435286691522067a033c2bf069e038c69c857f08f603ec033817905ce190a033c10d021609f200dc17700ce246c05c8a1f003623b20e1c17701362484009889900ce0afc39089230dde24741a780cf1216038c37988c706561f8c47e8d65152231ac08a81c31232287c2928aaf08a5070e15f86f3030a0a3208ac179013e1602067c721124605b445886f3118e033c08a416d80261c8449181c3190e231c1ac832b02d900b61cb87270059070e033891b1a6a2f2a0bbc72109a61c84491868d17920cac06786b91161033e19580671236026c490801311320afc55986d90b160d1c31a8a2d0c05019e04d8921002622643f181770656070c47e80670982033c1a3835f06b218d449188b108a20afc3778daf053a24740d482530ab204dc63587650356350448c8a1f0a4a307452a80ac84a70d1c39384e082db1bbc0b640cf819e05dc115c32b1565019e393891f00ce1c844918bc709c1019e115890b027205dc17d8087182e27243f18b530b7608cc03382ee8387070c06741dd875e120c4dc85950306061424f83fb05da06dc70e403580ee00d20d6c20d04a5004e009823503ba05a40d641dd80260b3439089230e4e247c4858bc701ea246c36d84c7012e27d41ec40f58cc613842638347012e2d82009c30f123a03d439089230026050c0ee83d90db2162c19d8ab3040618d41b281690c05077648581dd16a5004e187891d0e42149400981270585004e187891d0e4e247c39088b101ea162c2da892304ee23f400986d9063212840388cef02d205ac379860306ee18d4463431984da1a32009c8fd12162f1c25080e315222abc009857e81eb22c439089230e4e247c48d866301ea268c43f40f58e42248c07a891916ea2f2a07ac31900e20b7c187891d0e42248c5e581270eb605f42cb862501ea34fa18cc2df0e42248c19d828f04da2f2a187c6ef04571c8449141ad8dba0b340d6822b0585091e101860e8387091c0e1425f92c21bfc6de41c387b2080c491830f068e097c48d858f01360d7445881c3063236e464285b68633026c2c7830f07b2080c18c835d86b20dac3948e310d1d0c6604d825f12360f642c78ab512460c3c1a386df0632247c27087291426151c1ae8093024e04841e484e707d10c3e123825f061e247c18cc72711b50c3e491869d17962e6c55982a717ee0cd408142c39796248a12fc24704be0d1c491858f05860c3c458831906f6242c36c8ab50d190dee04d858f1246097c1a382c3061e22c418c85b50fc61bcc2a980e3118e261c387820310c6196426284c7072a0a7430e83c9014e068c0d0863f079618e42e881c509ea182218cc6bf1b723214262870f079228c2187ce991b72321426287950e1d0b0e15c81c311621b6c13981bf1d320acc6dc8c851515070e04d892105860b0415f88db10c621fc44c833b031a070a12fc92301361a3413a8b9b040619e46788728848f1c8446d4139826a04e2111c79707a616e4265866504bd058616889f7027f13c46874123859a09ac1b0839702c204fc0b482ac81af035c27a81230761) (ReplayFast.packedGroup 6 0x13bc192801d090e2e8c2088a4d08921bc424a81bf01e901a63a084ef064a007426982b90bea096c65580690792019412c8a2703d502f6226874106fe134c013815f02a602ac09e86ef0afe013404ac5251f01009e226812d070202ac09e8027116a198c04a839b06fe131c3798a0f19460b6c387409583b211343a08325003a0ae427780f1012a113409680ab027a1d0426981210299009e2268741064a02cc05e83c9004d02f62268741064a02cc2f4812d003a0ae405e84f51616015416940bd815611343a08325016604b409e839b0bd2007415c8163017a09845a941d9889a04b43a080ab027a0c9400e84d3057210e40b181d9049e17a4059839b004e02f45a983c904c3104c04b839f150a2e3a127c0ab089a1d042698325087204b41c0813d036a042400e888d05921f5c15c88b506f2198c6638a13141e13a460483c9049e0e6c1bf84c70e1e04d41198114849f13bc24a80f10f12004c526843b08210766055813d0de21bbc02684e9143d072e213861a829b1bbc026412d89a60c94226874105720982055c72109a500c63a0839b09de0c9400e83f10fae223415c8cc7025a02ac2c1845509021284040827905b200c42cc869f0f560ea41ed85b881571d0415c80aa825b15fc055c153162d003e3a0832500f602fc1c08163018e0acc00e84c507921bbc02680bd0cc6116c33580ab025a1bcc07188b5114e17a400784130d7e0e7c24f832b0a4a149c7c08a1f149a03ae07e80128157131426380ab026e0afc053875f13863bbc04140c79aca154c2418c65144228442ae84c7025e027c34a819e817b0c943a0807b057211d421d80bd00aa0574246848f0076111400e80c7029a0c02063c7410982076404b8e3b1a3e031a05ec43b08ea058c1c087410572130405e81cb08c6093c23d82b3092211144b38365018e04f43c4855301d62882127c1cb08c611d421d80bd064a1d0400e81d982c60ae44b38365027a154c69c85810a4a054c0ec80c68397058c23a843b017a0c943a0807b05721304246848f00ca0c84222801d04b22de420580ed0f12259c06340bd898202f2006c2770172110c0a882c7001a189400281cb0c4a1bbc764888b127e24d448b886f095e12141788629182e138468f80258a9200920e5c93b1e961bc42708484801b110c0a880b9039624ec49b8911125e21a444282670aa6305c30986a7098e093c00641cb8b9e0b1c16281ca858f09dc16380ae858b19b425741cb800a1bbc445893f122e21bc30985bb182e1a9c71a800d03960b12288c385056112be257893e8a1f1bc4244450d837234ca15ec2bd07cd14261ee84f9134611da211c3650dea114a1b9c6f506c90d7e2c48b2e85e71bcc18742d18b0a177c57242af89d20aba08ec4f10521039624a80e4820704740818191055f135c01f429182d618420a0c3311b0e27dc2788140850f12540fcc6d91c4906fe265849700c905ee2998f8c82cf03d4788801282c330145b98de709e505461b48218825313d4501405185a209ac25084c700e2025c028829080b3016406c850104d60d9409483730a9205840a882b91a3e349c00281670c4e18cc318892f10d20f5c01241679a3e15242d08927124a219460b862b0c5200920b0c26b05a2054636b83651a3e025c38982b0825317cc1b240d98e3e04a431280530e420362029c05300ae3cba094c71f0a02189439080b501b1041637a892681b30d7c47140b58dae091439086d704d60d9406c868b0baa1c5c69282f3016a0ac40b481610b1e05c431084290076059c082815081b315b436b826b0e363a7460a86c30c1e186c0b581f9084600fc0948f6880b30364389850104d6016406c86250dae14242c681bf1c4a0abc5d284ab16461c0c69f82871ba605ea284c0590dae389424c836486e72444313890c80b3016465c8b231be2019206cc5010c4a162c342861d0dae09ac36483730a123a7406c8171174914263e887368a0f1b546dc8ab88a0719bc4e84247848e3e22280c721112113fe25085251ed10906128824083b70d640ed416d8dae05b227ec03d16e101863ae806088f31b6423c44fb8072190227bc5030a89041628181048207140c08141078a06041a24cc503093110a628184288027148400944f38a3a004a274c53f0025138e288801281fb03f400940ff81fe004a270c5390025135e29e8012899715940094427884e004a24bc561002510862108012884b10940094495892e004a244c495002508ee27a87a0842b126c27441db85ae0852054c0a903b505b6138823a80c30d040304023804605b21b9c05906e50fce01e83f286ab0e643d9400d8b36003212dc5f506a9002e005825a87a30d941e8443989ea10e21d3c493074d01061368040819b1afc06641bb892606ea23cc58b0c0511b62fa8ed084d30b7c13444358b1620c220ec9cf0fd90e0e2a0838287370e6c20242b39d5e10aa0daceeb07b1058e74783fe827b3b0410c40598da60162057c13d08ed01ee5e784d305722244164885b00f6237c0dc805f013a02bc4738ac30d2102be02f88d903721bbc4708163012e02bc6f984cb0792350a0b1c51509c501ee03d88d902c6224203dc1b500f62ffa0dac891013a058e26982c910b6017c5e740f58a36004a063c51f0025026e241815b0eda1dbc39f801908f20fec0cf8b4f0cce10d203dc5b51122))))) (q (q (q (ReplayFast.packedGroup 6 0x9540f9856d0e321c543e9410f807e2cf425c81250e05013601d8961009903de4f1854102521b1c35f82d70a2100ce0e580330656051a019c6f103961384382849b0e06189408c870f0dde03dc0a3803307e2031433d89370b6a02e450c89b7088e043c31a84970399043e06284e10e061224067810f04ea33c2087c21b007e04a41dc8383097a315c0b5875b059a0ae40c740cf8026269c18b40c589c21c0c2448f810c8a03f407584690c6a0ff2019c119028e03dc37884e10e06072c244849b006603147c0864501fa0ff2062c6ef0e1e189433d8461126e1fa45f885b51432288455786ad02a6043c12683970572031445b858d1dcd031633581c9053e0a74067819f018a06943ce83fb0b2e2d3c1db41198de2138438184890a8e154c07a84f3023604646f181b503b227b20dac4e1091213cc07a81cb136e312c4d384b7097a13ac0da8c571b0e051a08cc4e109123e0450f8119189612f208dc4e10e06122427980f502363e040ecc0fd028d046e2208c730c4a12243778147122203f42738aad06ae00fc57c84dd09720e7c11286bd0d821b7404b8cb701aa171c11d811a81ef1bc4270848901ea1c0c220862509e61c1424d870f0dde051c07e89ed1f0200fc2238267126e081c2da8a1901ee0fc457581cd922216542628b4f06a903de49b87e908c22884557810f199e14d407b87b480670d1c37881cb036a138424487050a8e1c3c3778147090a0cac1ac86351ec61894019849708d203ac4f68f81088e118449b87e917e222dc48882230b2e1ab40d2829c83971c1423541b58e0a051c0d6c4e10912121431a835b070e06b420684b9060e073462b84f308d2004a0d6c4e1091206fc07a84f3084203f40e689ed011e0ec20d4c42701e9063e3778c2a82c71b1c6e8414d884a188209ec0fd1765009e2c68ad08003134c393803309a600044f1870309a61c8409e86f109a60c9400084e9007e09744f18033174e0532000c001004e134c0198721090a122a0a4c4ef003a353a013c4d30e42009c09e404d8156109400980f50292013209bc1fb1dc618d42718b4a825b14cc298832301ee1e3a089c53118c6129a069c58515ed03460c781b303c9033e33584028157162c34381ca8033006430d40838de213a2013c6f109ad0066212803e8003000401382bf0a02229401984d30de6223c1958703001f1bc42704001804e0afc068838102c60c9428088a5006602ac00080190cb230b4617858b0c36003c05980cf1daa0f242d5836e8033009c15f84d30a02229406886f3111e0cac0b180010066003c37880830032010c0a64019864a00cc1af8019007d020e280804a803306d42698027057e0c9428088a50de6223c195803301560ae412e8019056633a4381404b89ae121200cc01d016607ac539889c800303440b1800f09820e0401382bf0a02229426986f3111e0cac00c8c2f004e0afc00c889d064a140445280ab017e07140968a190e1e15642dd85b9035204dc025875f13861e2c06983db00020e6404140d3890606b46864019864a009c15f87d5015602fc0e285df0bd206d415983af17ae294c24183fb022618cc0698018825b009c15f87d5064a140445280ab017e134c15c82990b7622742ef85e9036a03c4159400f804e0afc28088a501a2225c33e8b53001e0a6c38740ab804e1d0415e83e8809b01940ff84348067134c39084d3009a04f437786f30de2114c18789610066010a026c027057e140458f8027057e134c4b08033009a02ac021888e8157140463c404d8a022c42021c0fd0b9500c635f80f4804f009c62a84d2804f00c401382b30d3a02ac09e86ef009a18fc0218aaf0de6149424288a6808700c4269888d089a0b2401382b300861a74055813d0dde013437884830b221d043eb83250a8e0dfc24a812102c604c429284e909ae160c096803f021612946e44131943e03d421289e2825b156450c86ef0906160c0ad819f0ed619ac17f820d07d610dc24f409b81fa13ca021c031004e0acc226888d05921f5c19281c509a6120c0218aaf1442043c098815b01361c843b788b5027a1cfc2ef85850dde006402683fb0c7e2c82021c70b008503c61a3812c8063113401382b301a20e0444680ab027a00c40da87410fae134c377804d01e20dfc09081b702c503c637786f10fae2abc51086f30a4a054c0db88a7115a03c47c0412d89061c2c5578a2102a6043c0988397049a1ab435586330c6219ac08a40f181fa0e72068c72709a502f645386f90de60df2034c33f0635009e0138031815604f426986f30656229a013c44d025a0e043a080ab027a0c9400e80bd016613bc45a86630062009c1cf85b9079203442084027825a02ac2268741064a02f4059838109a6009c0ae815f116a04f43318069036a03c40ec88ac81e311343a08325017a02cc45a812d0702134c013815d02be02ac09e866300d206d4446859904f2128a068c305091900c609680ab089a1d0419280bd01660e04269802702ba057c45a813d0cc601a40da84ef098200741f080f1082210ec23184dd01a230fc0b186f10062125429280f481e304b4055844d0e820c9405e80b30702134c013815d02be22d409e866300d206d41cf80f103b304846ae859481e3134c2268741004e057c055813d017a0c9405988b5025a0e040ae866300d20f1c1f080570e82) (ReplayFast.packedGroup 6 0xe41f8800309261b1c35f86c3034a36e402780a904061c7c01b836d1b42021415385d50d1636fc4bc814507de0ee414182b7056210ec0d882f907662fa2054c1a5000636e41b28d27000606f40d286c30d7e00e41f88db90926013c38f89d711c6237c05484d8809f00dc03d820306ca126c2da868512e636845cd81c315960cd41a38e4d0c4a106c23385cb08a2175c07981a10a92349c282852906aa0a747624039800606f41018493034a1c7c35f86c306ca36e469383c90072079446a822f11bd00e6061868503660f4c2e64003834a000c26080390a0e0e0c6df84e70daa1c7c06a8275031500e60d2871f0072000c02781cc814f14ac66d404f8daa2ae201cc7870007069401b800305720004561827102ea013a001c1a50006029c202842307b20ccc01c8c15089900e61b28d27006e140438f83c915220f9c27a83cb17f606445638477167a150c2a0870102fa00740fd80390452105c20881e1096a335a053c8d9006e0694001807b013a0d9437a89fd014e056c4928927021a3054459410d898a0f5c4e082431a0608f42dd8865068e196427a83cb03221c04086415b834a06f460a81bd034a029c01b807b13fa06ec1b2809d098a14040018d1f02b602a645480770151056e26283c91a3e025c74b84f5079606445fd8ac70a4a2cf4380815b110506f60e581a4814f06941b286f5014e23820ddc3c50349056e0be8a2f0afa07ec00e815308ea08a407781e1082d000e0d2871f06ca1bd404e88d911aa238c4708d1f14a21e5c5108c6511be0c3400140a78da62ae2001c12f11b21f6c02c88a9017e029c001815a834b239c0d28efa836b1bcc78541a591ce143c47386f10d06004e270846b0c721c0c0098dbe82cf312c0b3413d82da13cc07a84eb18ae312c2684013884a004c07fc13d01fe38c20cbc40d18ae07cc25b40cd81fa07cc25e84b70112103205ac4b7077202d462b80cc832304a41e58dc082db122462680f482c3109414140d7896e08c41df85a31b8103366df827501aa330c38140b598ae0992047c60d0851022e37c88be80fb1b74122403d8a82122401e81910971018637888f9122e0f3c2ad84c4806f00dc198869080b30c7c454403d8912058425c4037819a00dc04584f504de0184149817d007a12ac25d839f0b32237201ec03701160184066826f052605f427a8703097e18941cf859d11b900ee37888e68073123421d868b0c3d00de01b81d9006e1c0c7c08a1f0c4a023401c826b052605f403e4039834a00de066803b06ca1c7c01e8037011613d41378ad502fa00e425584bb073e1664082403984de022c05a870309fa195a01bc03b007a1c7c01c803704d60a4c0be827700b201f62cb88dc807300dc01d803d0e3e03340dd807d0e0600e425e407d8d8e065a01cc3b900fa195a01bc03b007a1c7c0668037167a150425584b5096200e4047816c80731c7c1358e79009e007c2c681bc806f00ec01e871f019a1c0c01c803701ad00e601d816d007204020b6c03b081e0c7c1b2403b819a05b404584f504de2b5401d817d03ea138425581b5097507d60b680cd04de2b540be808b007613d469b84bf091206d61cf86f11cd505b60b681b5037701f459e41b5819a05b40dd846b00761c0c35986250d6e07d4135828f059e07fc1cf86f1036907fe00f84bd082636e4642896283eb09bc0cb41bb82da00ec2448703097a18941cf826f052605f40dd81b483e7004c60284f2837b0ecc63d416d82da023423586510e050586244816702c212da066c1bd019a076659e8647085906f6066816d85de0402092c5490a9a245a066c125143e05b40ec8365024a287c38186390c4a35dc0de84cd04be0ca40b4817d07a603342cb81e4837b06f409241e591de24346948924837b287c0de41d9824a1c0c31c846a839b238447188df0cb636d2092c12503970cbc1b2414b8f6e0182092c03b0e061894092892d0b2a165c1cf817d0295049601d870308d6194431281251b7a05f40ddc5971ce90496092803b0e0611ac32884cd189606ea0decd550e05049601d870308d6049432783c28377040437880ea836b1654496403b807611aa0a5c12508d613346de8650824b124c25e808d029502d6045812480a7014c05a416d8e063e046aa808d09a100e60b6836d172d00de135838307c600dc27386571d3a0c2410d8221007205d438a824b0ad906be24983b0834b09bc7c0808d032f0a4c147818d05ed06462128166831f1be418740b7996e16bc05b418b87c607d4726856d1c26316206bc4930daa035c17b8b9e81af1c7c06b403d868201842c48377011a27b47b48703077e0d1201dc64906823da403085890e0600ec01e828b1775052e328846a824b0ee41c5411b8d8e1afc0d88a4482331c9c00787050c4a1214080410f81a60b441df8b3d1d1903662d8817d0501035e24984e7070609bc06a8cc5032e0a4c047c08f0071035632b810e811f0e0c39086d50926046423e80d5198a2e7a01cc03907061c7c27386d509262bac26f80d9011e062c06b8cc51d76309c6fc814a81b32bac38f83b309ce1b5424984df09b60f241c183e3091a1c8406a827704de022c6628191173e007c24e82a50832036438d839f0cb2165417440d582361402047c0390daa124c08c84df011e00740dd80d5031606bc12a81e2823706f447141198ada)) (q (ReplayFast.packedGroup 6 0x2952065c00511fe2254289828c80531384021400f8076041c74f8107001e000c17d8393025e154c7538de3001e041c17d8003072604bc2a380290de205d43778b1f0e0e032c493818f125d032e24a80010bd20f940648097196e0dac28580150dde21a41c680ca825f3a9c08ec17500021bbc45b8869113e0d3c5278ab11f1e083c09682ca82172324467888f1196198c0c741078122003c00081750de6232444788c310b202ec1468a55041e04b2048c6f1013900a600780030052024416f8e9f016b000c19d826d0eb6047451c409180520404001800f0de200a4189817508020e4c097810702160c4c05780910a8e02d2097cbed055617bc25685531522031a083c313020e042e2928214820f12541898175012202d42a384f3196e032205ac2131d4e1bbc557892705da21a2048c6ef124e294c47940298de200a400180b50676003c08384e909ae024413441078e06189437988c91186294c46041058db22c4a014c0b5001e00a207cc00304121c0a07ac6f1013a03160da86e880d7125426d84df00d6030665b836a816b003c378809d02ea1bcc46488cf111e230c0ee88c0815f125407a84f300d62e8204ec09d0087000c19580431f010276001832b09d2135c4b08f45007d026e24a8ab68117000c1c1813a801f051c0018133001e021c37884e101161bbc01988b70e1639ba045c49309ce130405a83d4810f000c19586f109c21224062809b1f01003e0a3800f010e022c04e86f100060cac24980c50279027604e8146815b122425b81670971027620686f100060cac27080c502d9022e0018087024e051a043c0870a1e003c2068101090a355425b408780763a7c0078003065612140198347035e09d42fb407b9d0a02ba011c02311fd014e001833b1b4900ee7bb80028047240c44a83931ca1002e456890118761bcc4d188c3072621ea001c47300761c7c011803b0a0201ec00583650006235c18c849f073e014c45486f511c2313c0be827b063a02b404540538006008c01d850100f60d9446b8319093e0e7c471802b183a014c46f800b0dea238431f8c4f02fa09ec0368087011501660b78058810f0d9437a88e105f60c743ed8087013a2362043cd2707ae08f404381d2815b0db4559409d8daa091c3684053800600ec1b281610632127c1cf8053065d01b62a781c90afd01663b1814f015a32c2029c00b0b0a00ec31f86850f9d002e01d871f0076000c1b280230a02014c1ec844b07fe149c1ff8c69198e3074005849e80a7008c03d803b0a020d94001816113d6056c18c88dd17ae307424f82d903de10bc08840518752089a014c3310b96063409f40238076008c1b280290c7e161c02880530115014601d836502c2000c01180290c7e014438f85911656149c5e8849f073e113c627841b03360f7c46c83f11a4e347c4b38549145e0e64097806d0a5a141408583b50df203e43b487a280a71b54198824713fd01462c386d30d0a1cdc30e817116023b5475840298052008c080803b06ca094c0388bd08053000c48183730075008e014802304d600ec0828365013a0164250807100a2014c37f86fd12c20a4c33b81691a4a041c0b2405180b200ec1b2809d0052008c36b86f9094223142a480c100a2216204ec03b06ca149c02cc00300760d9401480230ae500a634888dd020a00ec198826d005217541b28161034a261445488d517a201c4687828f02fa0ae402c86d506f62ff438d8065068e165c1f08625048e2b8202cc1610076041438f836511c62f440d2802b1152016404e88d9028202fc2bf80e311be042c03b819e828300ec1368365000605020d2c1610076149c1b241618006235a0a0c49912fd008e135803b00060cc41b680230281041601d8365020a00ec1b2800302021bd4198890317a201c4687817d0522165c3128d3f02d6040c1b88d8681ff017c0f88916807700ec341846b1dfe18e407f81611b7e172a0c8c4950dba1352058c1bf016213920c7ccc7141e155c2ac8c6b01e60c0c1168dcc831718fc30e861b02d63b546274175883a1f520adc52f18d105160388342821b162c36d85e9037209cc27640f3829e03ec04c82e714d903561ca8262815302a458340c3866a010a054c55f19e900664b08018810b03f46e340378b2e26e4109401381d23ab2001c1a506ca004c0018037084618fc2c383bd0f9a18742ea8711189e05a438b8659010a1134054818e810b02e428440378026000c0d281bd1ea2161c31f8037010a124c36a8ab4810b0f7421584050666294201bc6850385004e0018013006e0ef4061863f0b0e313c27c87cd10ee187432c87110baa1c5c0b48085115202a434840858172268c46f4037806e000c03d801306ca235406a88df1a5236e407988e1010a1a42079caf501aa237c01b80130a0201ec46a850306ca34a446c8db90fb6000c38f88e30906196c4b68acf14ba343423f820d0792189411682c30a4a2abc2c185470a9e2bec0a784eb0132056442d40d58026000c06186851a320d7445f40c391c20dcc00940a984e238f415b40858b0e14040278b3d08661c4455c404f8b0e18fc381831d1b7e0efc25e807101b100e659e854103f6023c27d401391ce3bec47386f10026000c2358649006e01ec27084890585004e00980370d25004e01b88a50de200dc2448013163d000e3488473037a) (q (ReplayFast.packedGroup 6 0xc74558807f008f287c0be8525094a313a007c04309d2003a006c005001a00f61a080030676052c381400d800a00f40238053001a2c7a029c047007a1034378848909c2065c25c4047807a001402982670de21384556804680a7124c01e80050f063a7a01ec005000618fc2c38053007a024c1de87cd0c3a2eb4378848909c204c201ec005000610c42ee840d0de200a4270803d07ed014e00285870c7e000c0298093155a0ef41c183a309c21f3404740538926001400186f109c2287c02689e2807f001401f804984de014a01fc03f00ba01a4697804880d3017401f800508863a7c6bf80050886000c2ef810f074e19544f68b3d0de2033202ec03f01e901160348a1e8083161c31f800309f2043c049403f800a00fc02080450de201242a3805d01060d3202ec49500d601740cc82ae810700fc02280490a8e00043788495000a020c0be8199055e01ac5c98ab11b1d020e01f80450092151c02086f1000a040402ec49500ba17d403586fd06bd01ae001832b010a13ca02ec401015e01ac37e84d70d7a0f042d840498092000a022c03f0082099c0028045008f1bbc00181191e0d010601f80030082011c2a680499d3e1bcc08e8392808f010400080050bbe00fc072804703320abc024827506990126002804702fa125436c858504f609fc18e80710e0627b432980b70192132c1248e9f18e603aa023c4950b0a16b451f865513da0abc0f980fd1d3d010636c8005007e124c3688e9e807f001401f8041008e05f40cc8001000a09ec18e8a1f0de20aba023c005008e161c31f8c4f185217d42008ed51eb6186c238846f0de2137424a80c0808f000c0228092807f18fc2ef80d305a230a40be803f00831bcc378809d111d00fe19b831d143e1124041803e8067321c00d400580663a9c01980050de6002c4674033800a000c019823504d601040b580371e6d01063798005000600cc11a817d129e01c4135833b02d600dc2cb86250de21c0c27084d709fe230a01bc00306b233c2019c0411cea1bcc0208033163e0b1c01b40338082000c0028047020201040198005000618ec377892f1ac6283c04b81a10b3d011e69a8e7c8083010479b800b000901063798041000a00cc005800305ae1f644478047058e3b0c146404791861f6414b80471196198c50782390f26017c78588c50e1e04e41198352808f230c05f805f021a231406388c08083001400581468067001401986f31192002c73a40338066010403d8c87006d010601980050006010413386f10202000c16a832b06b21ee45b280fd072e2d8c01f824d09ae365a020cd35020100ce019800500060104643806700f63b0c77e88591562223a020c03313ae024437984a910b2223c4618a55198e04b2019c0331cea1bc401481468067051c00280030f722d940058041006601ea020c00500061ee40058b6500660bec01b403380060d6419582d51a6a2d8c1cb8267167a09344ba84848017019c001400580163cd4002800b1e6d008e02e8002800b000c002802305c2001c19d800b028e1bcc46188c113722efc54440238016040400580bd001600044ea8033190e008a019c00b0002001405f89d50066182c00182eb0de6223c46181b7051a2f5c63588c1030a00741818525025a18642ca86250e0603e419f83910bd2052408580a9069e0452019c1470017002c753800b125200140018033000e049c65d88f51b3a2412019c00b12521fac17d800111421bc404e801b110d002e0058e750016001400180330082001c65d8f6302fa2b8c47989b91205010617d8001006f27543778b1f1c960a32019c00b000a000c019800719763d8c0be8037072500ce005800500020bec00189d50de200cc1c98b1f051a06141818525025a18642ca8625090900ce00182eb065602fc270848900661c0c377834701e226dc06788f309ea12cc13a83268017002c04886f10186003c09d400b800a002c02080008017024417d800500822754005887300362232020c0030656050c65d816b0082040c308400b800a024417d80bf0006275437880290186003c0058bd701e60a3463580c5030a011c0248557022903ce0998870818b0a346358183030a220c331818f00ee03cc1a8870e801f2584001858b090a02ac26b8137007d00160028101000a3cd400280bd001e001409f80c50de621d43788105051227c2082c4950b16041209fcbbd190e23243ec8023911e21441464005800a39fc0118005001e1bbc434812f0de20a1c5ca8910825f099c76c4023800a0bec0078bbd00461fac4948937110e228473181830671008e0078005004622cc45b87bd1119008e0078005000604bc0118e75163e1bbc442837510d104be007800500060cac58f8e750de2138438186ef0c4a0b72002c087000a1bc4065409b8456000a002c00f010e04fc0078087025e001400780870aa6026c33e8e5b11f621f41ba8860800b003c04386f10196001409fc9291172221c48288a106ea21aa065c003065609b402184e909ae00fc0fd877f0c220e1c3394005810e003c5de800505f604bc065809b028204fc4324141952221f444b8375121904be45988ad111a215c439807f083d026e00780870de22ef400282fb0196026c09d812f027f215400d8852827724943318d58825f04bc1ba8133985e268c44e412f90e23504083cdad025a) (ReplayFast.packedGroup 6 0x1a9a037c24d16f100a600e88d3181e0bac49f892d0fde125427780b3126a00446a080770c6202643cc807116ae03b40148153012e14946d7857f03ae160a014c01d05d602fc07682e5012e304c6d784f30696151c08a400d80c2001449f88a50002000c09080290912138476481c505d60034026c4390252278c7c0400d89c2122445e87ef000623e40498483009a278c3818f810c4a04240af80890256003471d83ad022e039a030c005114a018444580010306321c3f7828c80c3001445280010fde0184484815b17a2149c03c849f03de1be4146406180060bac05f860b000a22f4000893f0242245c0928d1f012e017421c84f5003a03bc0a98391012a15fa02ec91701c604943f788f900c2120c6948c6514422fd406a820d013d0056002892d114a22f4437801500ba222c76483750052242202ec00510de24fc49688a500021fbc02e890900d3004403f82ed19b9017600288a5127e24b4000886f002a02744698a7b038a22f43f784e100ba01a448b8b1901420d2c1a482a100de01cc49a801104ae0b9a039c5b5034501be0398cad05fa01ba034c00307060384008405d89c2122404e8003012602b4206813d0db206fc267868905090056002886f125a229400088bd1a06380448b8909092600544458ec900ba139c15d405d8926000c55b8092802b001449f892d0fde0714017801100c6189400182fb06560444381817d167a07ec1f9400d890629fc3568395157a087a002c005001a005402e80688097000c17087f10ca6012a034c00306163a7a02ec00d00060054170833b000a287c01e85250de2010c1578beb033a0e7c14a8071094e3d0200ac0050de2005475380431e69005600a86f1001a0014001805d00f6020c64380690dde02c47a58f330c7e0242034c54700d23c2a058c66305ae1c3c1a385bb034238341568db11189024616b80ab06c209cc0e04083800a0054378805d00f60034001846d055e00640804069892a306a02ec01501221bc4006800500ba321c03d88c300d2040202ec0150de20014022807b02010116001863f00320abc3808f448033000c31f832d0b0e287c02e89e3067a0cfc1c2842500323d6c5fb8661023606a200ac0451d4e011474f80830122005402286f1001a00140588525055e081c377800102ea22dc44f8903016e154c488849502e604ba05bc57d0afe0d3c0e4820502f102c6001832b01220054643804500021bc40068005090a27b4377815f01fa1fa444f8885120604ac038827d04fe05fc09684a08107011408080150122011404185250162003405f85590aae1bbc000889f110a240c5f88c490b0608140cf40b18dde2ca2041c003065600040488175002a321c02286f1001a0014242862513da1bbc084815f01fa227c442890311e62fc4783812b18921ab4334807104a209f409681ab0ab22aba00ac0451d3e1bc40068003000a005423682af003a17d4175804500020cac24289ed02be03f409580710dde227c13f817d03da07a41c48b96802b011474f8001012205d4001800d05d6011437880050726020c29282af0dfa0b440cc825d07e605c40f180150dde227c60e8267116e23cc5f8892f155e1aac1fc8559170e0a8a041c00301220e4c19582fb000205d40e280450de2003400284850c4a27b4377810902be03f444f88f317e204ac53f86ad00e209f4335820b043e04b41d584a6808b1bc400280431e6a001437880430c7e0004048800d008a321c77e8875111e229c03480af143e1494041899d040102be001831d13c609ec1dd821080d3010c2c380bf0316230478c80c707be231434485c30b8237cc24a80b0808718fc0018043055e135c03440458b0e000c17580af08da17d402240b5855e287a057c09d000618fc2c38f190bf2120c054806b143e3d1415740a9802a077c3c683fa8123003400286f10912138462386f1000a00fc0068e9f011f1384244848501ae27b427580cc807f13840018a1f13c60efc2128456801b003401f80050de201ec79a400d807e0014001800d010f065411a400d807e001400686f11d3e01ee00187b904e200dc07e89ed090a07dc157400d801a00fc002863f0b0e1bc4005802100f6321c77e888f10b201fc043808f1052287a047c003063a278c1dd80d8810f21d4447807f0fb2161c30585910316230432c8155090629fc0898159041a0faa010c58700060b5401085f518520664022c2af0089008631f8587004202160358a1f055e135c1e08dc880d7000c4f1838f029a10940b88c6f03c5017600182d5143e0e1437540498006313c1df83bd04e6278c04986810d6a287a01fc03f1d4e017401f88b910d62fb44828005008e228402488870de2032c14388cf08be24c2023c07f1b5a211418e804680bb00fc75380871e6900fe002800d007e0174378810100060cec05a826d070e0c5427880fd081227b4157848480bb000c01f833b000a287c3788053855e067413783ec807f003401f8c8700a60214697800d007e321c02980850a8e1bc4002849500ba0ad403585251df2023c079888c811f1d5c52a88691582219a042c6ef023a240a02ec6f100a6001407282750201014e01f800d190e000c002863f0de22ef402e82af09ae01a443a88a700a6020e1448f3280d3161c09b842709f5017650f8043063a02ea029cc87001e02ec77e888f10b2)))) (q (q (ReplayFast.packedGroup 6 0x1400a8909125a22f4006888b058200040018013000e21bc00c893b1d5a29d431783a9050e24243f78917055205ec0fe4019800a000c0008013000e21bc0048015121224b445e800d11160b0449f87ef020a245c54880a1130e2f5c0bd84c9196207440c084148027001400a8909001a222c49f8001000603a447c80130906302c4378a57028500260028015121224b445e800d11160b0449f80010fde000c1b3852717a22f5447c849f0056001c1d4886f02f601d40048ae3003224d4008807703ce18cc2a782ca803324ec45e886f1a06245c03880630006026c687863502d211e200ac0050006000419d8019000a22f4006888b127e00040018015126a3a2449d812700c500560028001002a008c4374015800a22f468189171b7207e4000400d800a000c000833b001a005400182df06763de4157401989c20056381862500210036000800305be0014006890917a201c451c826d00c5003600288bd125a000449f8003002a21bc00680110c4e24ec68180930116245a00ac0230001003645e886f1a06245c26186d900060cec16f816317510006002800d00020054764807b002a00040028ec904e200dc0b588a500060cac00680191212149c700849f10de0e7c2c481db0b62057c4f64019802a00040028ec904e200dc0b5800d0092130a00ac001001a00144528003065a005400d801d00f6234c010846d055e006411b4021800a0034000801500060cb400d807b0042040200ec909126a071449f87ef11f20114241893b095e1aac4b6822d0059006e01f844303223b6a00ac005114a0034000801511f217d422189090a4e2954437801d01fd00560028003114a0034000832d126a34a448b801510de18ec0314015927e120c49a81c50fde38040538909008224ec257896d041a1aac23f81568003003400288a5127e1fbc00188bd0002005449d801b004a009c4458c871d920cac74489350b0a00a4484802f0bba00cc03880350e0616b40c982ae806b000c19589ed0dfa057c07e812a806709fc13e817d02fe04b42528a3e805f00140068015003600940138ec9127e24ec44588bd00022294744893500522424001832b017e1fbc47c84830622101c01787030a4a2abc2c181c900660e7c1d583a5013e05f4798403387ea129c22c8081033d00be24184070622000c195862513da1bf453f86ad0212057c07e865f025601c413f81c703560a7409a82a0805302e40474027804a006c0028015127622f400688a5127e1fbc00181c505d6009c4848029126a12bc338896d034200b447c846d0bea007415781e903d605f41268d991a8900b62418d0d08fe0834635821e8053000c00d82eb001a00a400e843c8053009c715800c804f000c00d82eb004a00540068005127e110c47c808f09060f442758edb0bbe043c31286ad049a034200dc005002a24ec45e800d114a24fc3f7886f004a006c4458c871d920bd47448935014623e42418c0b080e0e7c01381071211009e001832b09c212240d68703097a27b462b811f005a0c5a00dc005114a21bc00a88bd001a164449f87ef038a006c4848dad00fe21140be820f004e12bc08981890ef231ac06e402790de2294484807f0bbe28fc1cf8342803707140128005114a21bc00a893b000222f4006893f0fde138422188f90906006c49a84af0ce22974686820d08fe189410f848514f6234a00dc00d0886122427080050006043c4f6801b081a03341e84025800a0054261401b8db200342ef8005088623e449f862514fe19640134015801a0014001863f0b0e006c7648043090a149400a8909093e0e7c627845702d610fc30684f70c6a355a00ac005127e000400d888b001a3b240218015017e182c45e80030242346402e86590172268c49a401b802a02fc00685870c7e001445288bd0002000c02082eb1212006c012846d015e02d2012c63f000a01042c3893f11f23c6424180a90109006e49f87ef17a2149c24f8079005601b41cf85ab0bea23e41d08afd00b1005600685870c7e000400288bd114a21bc0238909007e01046818ec91b7200e4027400d800a24fc4968015000a24b445287ef001a222c64382c700350036002893f125a00a44848003001a009416b88a50fde00bc01988f9003a043449a80110c4a00d4292800305ae1c0c2c7806a806b331c5eb8c6b183a014424f40338c161fbc0db402f817e1fbc0ad852700be245c0928cc70eed00a6002893f125a0054012800d000a000c01484e10912002c76486ed009a024a014c005000600940908917001a349c68f83c9012e00a40338ec88053000c0148093087213d407b8f810e1214940a98a2e804b0014452886f004a2424164893f125a1fbc0344025800a24fc4968015000a229443782c9001a24b449f800300163b2403e802509c2122401780110c4a1c0c06f83b913c500be270840d01590096452886f05921fbc00181c500fa00bc48b8d271a3e0f2404b8029126a35041eb8024805337ec0c3850d06c637ca006c005127e24b400680159276189c008400d800a24b445280010fde0034019888a801b00144968015001a242403080bf0c1624fc45288bd00021fbc00182eb013a234c60781b711f200740148917055200d45eb89350bd20b8c037805b0c4a18cc17380ab013e1e640328b3b00e2057407d8b8f012e32c202dc05b01aa) (ReplayFast.packedGroup 3 0x44002800d111622f41608009127e242400087ef10de007c14389170552117454880a102f6151c2a884c90792004c47c85dd01b60b4c20b82af00aa015c21d84650062370a009c483002e302c120839f0d5a26440ea4011800a0024003800100060cec4848bd100e208fa006c03b00010026003803d0001001e00180010676001449f892d000e253c03880091212004431281768013000c11a817d129e0cec1e6808d15c624ec2c789611f022cf410b821d0c1a048a003c005127e24b40018001067622f4006888b058200544848009000e24d400881a70c4a268c38186a10a4a135c0e7826f02fa164c05240078012)) (q (ReplayFast.packedGroup 2 0x2600480010432122c378800e80130a241ee40078432002c179400584321bc404e82f28003000c39080030002001c0438005127e003444580070006000419d88bd0022002449a8e891276014c50f40098022001400480070002004c025810100060b8419d8a1f055e2fac0ce839f028a0a52009c0070b0a) (q (ReplayFast.packedGroup 1 0x112a005c1510003000c3938000800f000c39380030e42000410c800706d1001600187270002000c002872102a1001600080030e420012003c001000d) (ReplayFast.packedGroup 0 0xc3908001000a11dc003844d0006086400587270012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2167779 : (runProg 6 (evenMask 217) (s2167779,get4 s2167779 0) p2167779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h81 h122 h126 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2167779 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3957,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1045,Z1833,Z2695⟩,⟨⟨Z440,Z4041,Z440,Z440⟩,(R (R Z1295 u58 58) u154 154),(R u48 Z2025 48),Z2838⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4117,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R (R Z1449 u25 25) u157 157),(R Z2275 u112 112),(R u128 (R u126 Z3200 126) 128)⟩,⟨Z858,Z1586,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3986,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u70 Z1099 70),Z1880,(R Z2751 u125 125)⟩,⟨⟨Z484,Z4059,Z484,Z484⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2863⟩,⟨⟨(R u70 Z673 70),Z4137,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,(R Z2327 u125 125),(R u128 (R u126 Z3294 126) 128)⟩,⟨Z898,Z1695,Z2577,Z3639⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4004,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2785⟩,⟨⟨Z528,Z4078,Z528,Z528⟩,Z1384,Z2170,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z720 71),Z4166,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1525 126),(R u126 Z2372 126),Z3357⟩,⟨Z942,(R (R Z1741 u66 66) u97 97),Z2625,Z3824⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4022,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1207,(R u71 Z1991 71),Z2810⟩,⟨⟨Z568,(R Z4097 u32 32),Z568,Z568⟩,Z1413,Z2220,Z3052⟩,⟨(R Z787 u112 112),Z1565,Z2419,Z3417⟩,⟨Z995,Z1777,Z2679,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3967,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),Z1841,Z2699⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,Z1307,Z2043,Z2845⟩,⟨⟨Z633,Z4122,Z633,Z633⟩,Z1460,Z2304,(R u61 Z3226 61)⟩,⟨(R Z868 u17 17),(R u128 Z1622 128),(R u121 (R u81 Z2523 81) 121),Z3547⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3990 u32 32),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,(R (R Z1900 u69 69) u97 97),Z2756⟩,⟨⟨Z493,(R Z4064 u32 32),Z493,Z493⟩,Z1365,Z2147,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u70 Z679 70),Z4149,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,(R u48 Z2331 48),(R u128 (R Z3315 u112 112) 128)⟩,⟨Z916,Z1701,Z2586,Z3645⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4008,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),(R u70 Z1949 70),(R u126 Z2790 126)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4083,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1391,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u71 Z727 71),Z1545,(R u48 Z2383 48),Z3375⟩,⟨Z954,Z1746,Z2630,Z3866⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4027,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1215,(R u71 Z1999 71),Z2814⟩,⟨⟨Z575,Z4102,Z575,Z575⟩,Z1417,Z2252,(R u128 Z3096 128)⟩,⟨(R u81 (R u65 Z821 65) 81),Z1571,Z2424,Z3449⟩,⟨Z1001,(R (R Z1794 u67 67) u97 97),Z2683,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3977,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1076 6),Z1847,Z2729⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R Z4050 u32 32),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1319 u122 122),(R Z2063 u112 112),Z2850⟩,⟨⟨(R u6 Z650 6),Z4127,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,Z2311,(R u128 Z3242 128)⟩,⟨(R u81 Z876 81),(R u128 Z1629 128),Z2541,Z3603⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3994,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),(R u6 Z1918 6),Z2765⟩,⟨⟨Z507,Z4068,Z507,Z507⟩,Z1371,Z2156,Z2888⟩,⟨⟨(R u7 Z694 7),Z4154,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u126 Z1514 126),(R u48 Z2340 48),Z3320⟩,⟨(R u81 Z926 81),Z1710,(R Z2592 u122 122),Z3696⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4014,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1176,Z1958,(R u126 Z2794 126)⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,Z1404,Z2202,(R u121 Z3029 121)⟩,⟨Z735,Z1553,(R u48 Z2387 48),Z3382⟩,⟨(R (R Z975 u52 52) u148 148),Z1752,Z2643,Z3900⟩⟩,⟨⟨⟨Z421,Z4032,Z421,Z421⟩,(R u121 Z1255 121),(R u71 Z2004 71),Z2819⟩,⟨⟨Z579,Z4107,Z579,Z579⟩,Z1423,Z2259,(R u61 (R u57 Z3117 57) 61)⟩,⟨(R u81 (R u65 Z830 65) 81),Z1576,(R Z2432 u112 112),Z3472⟩,⟨(R (R Z1025 u5 5) u17 17),Z1799,Z2687,Z3940⟩⟩⟩,⟨⟨⟨⟨Z162,Z3982,Z162,Z162⟩,(R u70 Z1091 70),Z1851,Z2742⟩,⟨⟨Z477,Z4054,Z477,Z477⟩,Z1327,(R (R Z2112 u73 73) u97 97),Z2856⟩,⟨⟨(R u70 Z664 70),Z4133,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),Z2320,(R u128 Z3247 128)⟩,⟨Z884,(R u1 Z1644 1),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3998,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),(R u6 Z1925 6),(R u126 Z2781 126)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4073,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1375,(R Z2166 u122 122),(R u128 Z2902 128)⟩,⟨⟨(R u7 Z706 7),Z4159,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,(R u126 Z2361 126),Z3328⟩,⟨Z933,Z1730,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4018,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1194,(R u7 Z1976 7),Z2806⟩,⟨⟨Z562,(R Z4092 u32 32),Z562,Z562⟩,Z1409,Z2214,(R u121 Z3039 121)⟩,⟨(R u48 Z752 48),Z1561,(R u48 Z2392 48),Z3388⟩,⟨Z986,Z1763,Z2674,Z3911⟩⟩,⟨⟨⟨Z431,Z4036,Z431,Z431⟩,Z1283,(R u48 Z2016 48),Z2833⟩,⟨⟨(R Z601 u5 5),Z4112,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1427,Z2269,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u81 (R u65 Z837 65) 81),Z1582,(R u48 Z2444 48),Z3495⟩,⟨(R u81 Z1037 81),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2691,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3959,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u81 Z1048 81),Z1835,Z2696⟩,⟨⟨Z442,Z4042,Z442,Z442⟩,Z1297,(R u48 Z2028 48),Z2840⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4118,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1456,Z2276,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z860,Z1614,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3517⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3987,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u70 Z1100 70),Z1881,(R Z2752 u125 125)⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2869⟩,⟨⟨(R u70 Z674 70),Z4139,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1505 u32 32) u62 62),(R Z2328 u125 125),(R u128 (R u126 Z3301 126) 128)⟩,⟨Z903,Z1696,Z2579,Z3641⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4005,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2786⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,Z1385,Z2188,(R u121 Z2942 121)⟩,⟨(R u71 Z721 71),(R u126 Z1526 126),(R u126 Z2374 126),Z3359⟩,⟨(R Z949 u67 67),(R (R Z1742 u66 66) u97 97),Z2626,Z3825⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4023,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,(R u71 Z1993 71),Z2811⟩,⟨⟨Z569,(R Z4098 u32 32),Z569,Z569⟩,Z1414,Z2221,(R u128 Z3083 128)⟩,⟨(R Z789 u112 112),Z1566,Z2420,Z3424⟩,⟨Z998,Z1778,Z2680,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3969,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1071 6),Z1842,Z2700⟩,⟨⟨Z463,Z4047,Z463,Z463⟩,Z1312,Z2049,Z2846⟩,⟨⟨(R u6 Z644 6),Z4123,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,Z2306,(R u61 Z3227 61)⟩,⟨(R u81 Z872 81),(R u128 Z1623 128),(R u121 Z2525 121),Z3550⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3991,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,(R (R Z1901 u69 69) u97 97),Z2757⟩,⟨⟨Z495,Z4065,Z495,Z495⟩,Z1368,Z2150,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z682,Z4150,Z682,Z682⟩,(R u126 Z1511 126),(R u48 Z2333 48),Z3317⟩,⟨(R Z919 u17 17),Z1704,(R Z2588 u122 122),Z3651⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4009,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R u70 Z1950 70),Z2791⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4084,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1395,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3026 121)⟩,⟨(R u71 Z729 71),Z1546,(R u48 Z2384 48),Z3376⟩,⟨Z957,Z1748,Z2632,Z3868⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4028,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1246 121),(R u71 Z2000 71),Z2815⟩,⟨⟨Z576,Z4103,Z576,Z576⟩,Z1418,Z2253,(R u128 Z3097 128)⟩,⟨(R u81 (R u65 Z824 65) 81),Z1572,Z2425,Z3469⟩,⟨Z1002,(R (R Z1795 u67 67) u97 97),Z2684,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),Z1848,Z2732⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z4051,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,(R Z1320 u122 122),(R u121 Z2093 121),Z2853⟩,⟨⟨(R u6 Z651 6),Z4128,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),Z2313,(R u128 Z3243 128)⟩,⟨(R u81 Z878 81),(R u128 Z1631 128),Z2560,Z3608⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3995,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R u6 Z1920 6),Z2766⟩,⟨⟨Z510,Z4070,Z510,Z510⟩,Z1372,Z2158,(R u128 Z2890 128)⟩,⟨⟨(R u7 Z695 7),Z4155,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1516 126),(R u48 Z2342 48),Z3321⟩,⟨(R u81 Z928 81),Z1715,(R Z2593 u122 122),Z3743⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1184 u32 32),(R u7 Z1965 7),(R u126 Z2796 126)⟩,⟨⟨Z555,Z4089,Z555,Z555⟩,Z1405,Z2204,(R u121 Z3036 121)⟩,⟨Z739,(R Z1555 u32 32),(R u48 Z2388 48),Z3384⟩,⟨(R (R Z976 u52 52) u148 148),Z1754,Z2644,Z3903⟩⟩,⟨⟨⟨Z424,Z4033,Z424,Z424⟩,(R u121 (R u81 Z1257 81) 121),Z2005,Z2823⟩,⟨⟨Z580,Z4108,Z580,Z580⟩,Z1424,Z2263,(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u81 (R u65 Z832 65) 81),Z1578,(R Z2433 u112 112),Z3488⟩,⟨(R u81 Z1031 81),Z1800,Z2688,Z3943⟩⟩⟩,⟨⟨⟨⟨Z164,Z3983,Z164,Z164⟩,(R u70 Z1093 70),Z1852,(R Z2747 u125 125)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,Z1328,Z2117,Z2857⟩,⟨⟨(R u70 Z667 70),Z4134,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),(R Z2323 u125 125),(R Z3263 u125 125)⟩,⟨Z886,(R u1 Z1647 1),(R (R (R Z2566 u49 49) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4001,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u70 Z1935 70),Z2782⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4074,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1377,(R Z2167 u122 122),(R u128 Z2903 128)⟩,⟨⟨(R Z709 u143 143),Z4161,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u126 Z1520 126),Z2362,Z3351⟩,⟨(R u81 Z935 81),Z1731,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z315,(R Z4019 u32 32),Z315,Z315⟩,Z1196,(R u7 Z1977 7),Z2807⟩,⟨⟨Z563,(R Z4093 u32 32),Z563,Z563⟩,Z1410,Z2217,(R u121 Z3040 121)⟩,⟨(R Z760 u32 32),Z1562,Z2393,Z3390⟩,⟨Z987,Z1768,Z2675,(R Z3913 u32 32)⟩⟩,⟨⟨⟨Z433,Z4037,Z433,Z433⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u48 Z2019 48),Z2835⟩,⟨⟨Z610,Z4113,Z610,Z610⟩,Z1428,(R Z2270 u112 112),(R (R u61 Z3129 61) u62 62)⟩,⟨(R u81 Z840 81),Z1583,(R u48 Z2450 48),Z3498⟩,⟨Z1039,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2692,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3961,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1054 u69 69),Z1837,Z2697⟩,⟨⟨Z443,Z4043,Z443,Z443⟩,Z1300,Z2034,Z2843⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4119,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1457,(R (R Z2298 u41 41) u173 173),Z3211⟩,⟨Z863,(R u128 Z1617 128),(R u121 Z2516 121),Z3545⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3988,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),Z1886,Z2753⟩,⟨⟨Z487,Z4062,Z487,Z487⟩,Z1354,(R (R (R Z2142 u41 41) u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z676 70),Z4147,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2329,(R u128 (R u126 Z3303 126) 128)⟩,⟨Z905,Z1698,Z2580,Z3642⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4006,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R u70 Z1946 70),(R u126 Z2787 126)⟩,⟨⟨Z532,Z4080,Z532,Z532⟩,Z1389,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨(R u71 Z723 71),Z1528,(R Z2377 u112 112),Z3372⟩,⟨Z951,(R (R Z1743 u66 66) u97 97),Z2627,Z3854⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4025,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1213,(R u71 Z1994 71),Z2812⟩,⟨⟨Z573,(R Z4099 u32 32),Z573,Z573⟩,Z1415,Z2222,(R u128 Z3084 128)⟩,⟨(R Z790 u112 112),Z1567,Z2421,Z3425⟩,⟨Z999,Z1780,Z2681,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3971,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),Z1844,(R u61 Z2702 61)⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,(R Z1317 u122 122),(R Z2061 u112 112),Z2847⟩,⟨⟨(R u6 Z647 6),Z4125,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,Z2307,Z3231⟩,⟨(R u81 Z873 81),(R u128 Z1626 128),(R u121 (R u81 Z2529 81) 121),Z3551⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3992,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),Z1905,Z2759⟩,⟨⟨Z496,Z4066,Z496,Z496⟩,Z1369,Z2152,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z686,Z4152,Z686,Z686⟩,Z1512,Z2334,Z3318⟩,⟨(R Z921 u17 17),Z1705,(R Z2589 u122 122),Z3661⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4010,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R u70 Z1951 70),Z2792⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4085,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1402,Z2198,(R u121 Z3027 121)⟩,⟨(R u71 Z730 71),Z1547,(R u48 Z2385 48),Z3378⟩,⟨Z963,Z1749,Z2641,Z3871⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4029,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1249 121),(R u71 Z2002 71),Z2817⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,Z1419,Z2257,(R Z3102 u122 122)⟩,⟨(R u81 (R u65 Z826 65) 81),Z1573,Z2427,Z3470⟩,⟨Z1003,(R (R Z1796 u67 67) u97 97),Z2685,Z3933⟩⟩⟩,⟨⟨⟨⟨Z141,Z3980,Z141,Z141⟩,(R u70 Z1086 70),Z1849,Z2736⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4052,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R Z1321 u122 122),(R u121 Z2096 121),Z2854⟩,⟨⟨(R u6 Z653 6),Z4129,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1477 u125 125),Z2315,(R u128 Z3245 128)⟩,⟨(R u81 Z880 81),(R u128 Z1633 128),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3996,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u6 Z1923 6),(R Z2777 u62 62)⟩,⟨⟨Z519,Z4071,Z519,Z519⟩,Z1373,Z2161,(R u128 Z2896 128)⟩,⟨⟨(R u7 Z703 7),Z4157,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1517 126),(R Z2354 u62 62),Z3323⟩,⟨Z929,Z1716,Z2594,Z3746⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4016,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1190,(R u7 Z1967 7),(R u126 Z2797 126)⟩,⟨⟨Z556,(R Z4090 u32 32),Z556,Z556⟩,Z1406,Z2206,(R u121 Z3037 121)⟩,⟨(R u48 Z743 48),(R Z1558 u32 32),(R u48 Z2389 48),Z3385⟩,⟨(R (R Z977 u52 52) u148 148),Z1757,Z2645,Z3907⟩⟩,⟨⟨⟨Z425,Z4034,Z425,Z425⟩,(R u121 (R u81 Z1260 81) 121),Z2011,Z2824⟩,⟨⟨Z586,Z4109,Z586,Z586⟩,Z1425,Z2264,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u81 (R u65 Z834 65) 81),Z1579,(R u48 Z2437 48),Z3489⟩,⟨Z1032,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2689,Z3945⟩⟩⟩,⟨⟨⟨⟨Z187,Z3984,Z187,Z187⟩,(R u70 Z1095 70),(R Z1874 u5 5),(R Z2748 u125 125)⟩,⟨⟨Z480,Z4057,Z480,Z480⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2135,Z2859⟩,⟨⟨(R u70 Z668 70),Z4135,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R Z2325 u125 125),(R u128 (R u126 Z3291 126) 128)⟩,⟨Z889,(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4002,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u70 Z1938 70),Z2783⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4076,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1378,(R Z2168 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z714 71),Z4162,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1522 126),(R u126 Z2363 126),Z3352⟩,⟨(R u81 Z937 81),Z1733,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4020,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1200,(R u7 Z1978 7),Z2808⟩,⟨⟨Z564,(R Z4095 u32 32),Z564,Z564⟩,Z1411,Z2218,(R u121 Z3041 121)⟩,⟨Z771,Z1563,Z2399,Z3413⟩,⟨Z992,Z1769,Z2676,Z3915⟩⟩,⟨⟨⟨Z434,Z4038,Z434,Z434⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u48 Z2022 48),Z2836⟩,⟨⟨Z616,Z4114,Z616,Z616⟩,Z1431,(R Z2272 u112 112),(R u128 (R u126 Z3198 126) 128)⟩,⟨Z845,Z1584,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3500⟩,⟨(R u81 Z1041 81),Z1828,Z2693,(R Z3953 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3965,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1057,Z1839,Z2698⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,Z1306,Z2038,Z2844⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z4120,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1459,Z2303,(R u61 Z3225 61)⟩,⟨(R Z866 u17 17),(R u128 Z1620 128),(R u121 Z2519 121),Z3546⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3989 u32 32),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),Z1892,Z2754⟩,⟨⟨Z490,Z4063,Z490,Z490⟩,Z1357,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z677 70),Z4148,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,(R u48 Z2330 48),(R u128 (R u126 Z3305 126) 128)⟩,⟨Z907,Z1699,Z2583,Z3644⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4007,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),(R u70 Z1947 70),(R u126 Z2788 126)⟩,⟨⟨Z538,Z4081,Z538,Z538⟩,Z1390,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨(R u71 Z726 71),Z1534,Z2382,Z3373⟩,⟨Z952,(R (R Z1744 u66 66) u97 97),Z2629,Z3865⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4026,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1214,(R u71 Z1997 71),Z2813⟩,⟨⟨Z574,(R Z4101 u32 32),Z574,Z574⟩,Z1416,Z2251,(R u128 Z3095 128)⟩,⟨(R Z791 u112 112),Z1570,Z2422,Z3427⟩,⟨Z1000,Z1789,Z2682,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3973,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),Z1846,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4049,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R Z1318 u122 122),(R Z2062 u112 112),Z2849⟩,⟨⟨(R u6 Z648 6),Z4126,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1466,Z2309,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u81 Z875 81),(R u128 Z1628 128),(R u121 (R u81 Z2532 81) 121),Z3602⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3993,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),(R u6 Z1912 6),Z2760⟩,⟨⟨Z506,Z4067,Z506,Z506⟩,Z1370,Z2154,(R u128 Z2887 128)⟩,⟨⟨(R u7 Z691 7),Z4153,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,Z2336,Z3319⟩,⟨(R u81 Z925 81),Z1707,(R Z2591 u122 122),Z3670⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4013,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1170,Z1952,(R u126 Z2793 126)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4086,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1403,Z2201,(R u121 Z3028 121)⟩,⟨(R u71 Z732 71),Z1552,(R u48 Z2386 48),Z3380⟩,⟨(R (R Z973 u52 52) u148 148),Z1751,Z2642,Z3872⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4031,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u121 (R u81 Z1251 81) 121),(R u71 Z2003 71),Z2818⟩,⟨⟨Z578,Z4106,Z578,Z578⟩,Z1421,Z2258,(R u61 (R u57 Z3116 57) 61)⟩,⟨(R u81 (R u65 Z828 65) 81),Z1575,(R Z2430 u112 112),Z3471⟩,⟨Z1004,(R (R Z1798 u67 67) u97 97),Z2686,Z3937⟩⟩⟩,⟨⟨⟨⟨Z161,Z3981,Z161,Z161⟩,(R u70 Z1089 70),Z1850,Z2738⟩,⟨⟨Z474,Z4053,Z474,Z474⟩,Z1322,(R u121 Z2102 121),Z2855⟩,⟨⟨(R u70 Z661 70),Z4131,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2317,(R u128 Z3246 128)⟩,⟨Z882,Z1634,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3611⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3997,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R u6 Z1924 6),(R Z2778 u62 62)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4072,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1374,(R Z2164 u122 122),(R u128 Z2899 128)⟩,⟨⟨(R u7 Z704 7),Z4158,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,Z2360,Z3326⟩,⟨Z931,Z1718,Z2613,Z3749⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4017,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1191,(R u7 Z1971 7),Z2802⟩,⟨⟨Z557,(R Z4091 u32 32),Z557,Z557⟩,Z1407,Z2213,(R u121 Z3038 121)⟩,⟨(R u48 Z746 48),(R Z1559 u32 32),(R u48 Z2390 48),Z3386⟩,⟨Z985,Z1760,Z2646,Z3909⟩⟩,⟨⟨⟨Z428,(R Z4035 u32 32),Z428,Z428⟩,Z1269,(R u48 Z2013 48),Z2832⟩,⟨⟨Z592,Z4110,Z592,Z592⟩,Z1426,Z2265,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u81 (R u65 Z835 65) 81),Z1581,(R u48 Z2439 48),Z3491⟩,⟨(R u81 Z1035 81),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2690,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3985,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u70 Z1097 70),(R Z1876 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z481,Z4058,Z481,Z481⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R u70 Z670 70),Z4136,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R Z2326 u125 125),(R u128 (R u126 Z3292 126) 128)⟩,⟨(R Z897 u66 66),Z1693,Z2570,Z3635⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4003,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R u126 Z2784 126)⟩,⟨⟨Z527,(R Z4077 u32 32),Z527,Z527⟩,Z1379,(R Z2169 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z717 71),Z4164,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1523 126),(R u126 Z2365 126),Z3353⟩,⟨(R u81 Z939 81),Z1736,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4021,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,(R u71 Z1988 71),Z2809⟩,⟨⟨Z567,(R Z4096 u32 32),Z567,Z567⟩,Z1412,Z2219,Z3050⟩,⟨Z777,Z1564,Z2401,Z3415⟩,⟨Z993,Z1772,Z2677,Z3917⟩⟩,⟨⟨⟨Z437,Z4039,Z437,Z437⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2023,Z2837⟩,⟨⟨Z622,Z4116,Z622,Z622⟩,(R u61 Z1432 61),(R Z2274 u112 112),(R u128 (R u126 Z3199 126) 128)⟩,⟨Z856,Z1585,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3501⟩,⟨(R u81 Z1043 81),Z1829,Z2694,Z3955⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2167779 ok2167779)
