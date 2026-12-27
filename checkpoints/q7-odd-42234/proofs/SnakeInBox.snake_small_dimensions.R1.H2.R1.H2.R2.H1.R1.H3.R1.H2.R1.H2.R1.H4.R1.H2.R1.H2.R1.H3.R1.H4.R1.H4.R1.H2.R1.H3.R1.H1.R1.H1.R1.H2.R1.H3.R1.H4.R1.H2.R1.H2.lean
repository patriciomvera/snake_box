import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8389501035) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 12214919222) (lf 6644129827) (lf 6644129827)) (lf 35738222026781) (lf 123709085573321)) (node (node (lf 253969) (lf 17249018089) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 100066832859176) (lf 101716168319113) (lf 101716168319113)) (lf 7084410014100092207262) (lf 123709622509721)) (node (node (lf 87421443301523) (lf 3227907) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 128657893703776) (lf 11879702699) (lf 11879702699)) (lf 918844288368394372) (lf 140202699612375)) (node (node (lf 3394471143134332141588) (lf 3293515) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 105015777091735) (lf 129206509478091) (lf 61029808136231))) (node (node (node (lf 873787397950718084) (lf 138554371817644) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 15704580202) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 5973254165)) (node (node (lf 927837191354318982) (lf 68726725247036) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 14631223350) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421873) (lf 121510733373595)) (node (node (lf 31337759301653) (lf 3162383) (lf 31337759301653) (lf 31337759301653)) (lf 3288703017) (lf 98531217821735768159698950) (lf 53332690018337)) (node (node (lf 6375612447) (lf 3342703) (lf 6375612447) (lf 6375612447)) (lf 66524279136297) (lf 7315529805) (lf 130857387475110))) (node (node (node (lf 1237127) (lf 69826438291503) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 12886089792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356211759) (lf 122610110881991)) (node (node (lf 3422740499) (lf 8523726910) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 139650460008506) (lf 3288703019) (lf 3288703019)) (lf 141300197630113) (lf 12839492374438441746460)) (node (node (lf 7969822190145161576596) (lf 3244321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959873587) (lf 1646665) (lf 141302345441489)) (node (node (lf 14966841503) (lf 12214255621) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 5436465227) (lf 7047028777))) (node (node (node (lf 368645) (lf 7449944113) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 16912621692) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 53332287348761)) (node (node (lf 86321931657363) (lf 141304358969569) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 138551887888456) (lf 12684992677) (lf 12684992677)) (lf 3615931174303144902723) (lf 69825498701855)) (node (node (lf 120407194820755) (lf 3326257) (lf 120407194820755) (lf 120407194820755)) (lf 32989107339284) (lf 128106595147913) (lf 7181459523)) (node (node (lf 123708011454623) (lf 15704342533) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205636634) (lf 14966972615) (lf 495455339820105802)))) (node (node (node (node (lf 548883) (lf 7315742797) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 12886007872) (lf 11476983971) (lf 11476983971)) (lf 8389107771) (lf 1008921229322190992)) (node (node (lf 647199) (lf 16712016057) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 136904298930377)) (node (node (lf 118208171548823) (lf 3326211) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 140202699579599)) (node (node (lf 14832345243) (lf 3244369) (lf 14832345243) (lf 14832345243)) (lf 104465954168982) (lf 120410416439491) (lf 468430992672604198))) (node (node (node (lf 303109) (lf 7449960551) (lf 303109) (lf 303109)) (node (lf 94569275629700) (lf 16912539772) (lf 94569275629700) (lf 94569275629700)) (lf 139101174472877) (lf 48384015106068)) (node (node (lf 401425) (lf 17249050813) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 136351656640566) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 122060556427418)) (node (node (lf 3246879172297385738248) (lf 3293455) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 97318524526761) (lf 118211393167559) (lf 436900847076114464)) (node (node (lf 4228112407) (lf 57349) (lf 4228112407) (lf 4228112407)) (lf 8120705081) (lf 14027432139) (lf 7047274569))) (node (node (node (lf 40134926082057) (lf 131407411994799) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 14362484822) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956063) (lf 122060287959238)) (node (node (lf 10403094675) (lf 141304358887647) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 123158187999296) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 1269787) (lf 3227943) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 44535120437257) (lf 8302034753247350751392)) (node (node (lf 35736342749209) (lf 12885426181) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 5302214727) (lf 66527500509225))) (node (node (node (lf 630829) (lf 60480388137008) (lf 630829) (lf 630829)) (node (lf 2066251531580122365960) (lf 100065759117336) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691372719) (lf 6510288969)) (node (node (lf 30238247673875) (lf 141304224751809) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (lf 111063963566275) (lf 12913288357932668928030)) (node (node (lf 981871590655615122) (lf 3162431) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 128107668971721) (lf 7315677253)) (node (node (lf 123708011454617) (lf 16912449541) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 1712209) (lf 486447590205374506)))) (node (node (node (node (lf 1335429) (lf 892973) (lf 1335429) (lf 1335429)) (node (lf 2751766563) (lf 14362402902) (lf 2751766563) (lf 2751766563)) (lf 4362575901) (lf 680003)) (node (node (lf 1433745) (lf 141303956054201) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 128654135607336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356162593) (lf 1117015867454570696)) (node (node (lf 118209782145171) (lf 3227913) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 136355146301546) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 9371954918371161194654)) (node (node (lf 12684861589) (lf 3342685) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 981897982156300482) (lf 131407277777063))) (node (node (node (lf 1351813) (lf 8523735143) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 10201735192) (lf 30239724216359) (lf 30239724216359)) (lf 1135012671898730652) (lf 52232641470535)) (node (node (lf 1450129) (lf 16980484317) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 1810525)) (node (node (lf 119307280507029) (lf 3227927) (lf 119307280507029) (lf 119307280507029)) (lf 797232803100295312) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 10805829783) (lf 139269) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 14027432133) (lf 7047274537))) (node (node (node (lf 110512261243017) (lf 140203773452463) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427555) (lf 15033573472) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 122060220711062)) (node (node (lf 1677893651) (lf 140754603065566) (lf 1677893651) (lf 1677893651)) (node (lf 7315365933) (lf 138551351017536) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 1008927827197264028)) (node (node (lf 1270031589472165906) (lf 3195179) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 4094058533) (lf 3837319128084159971336) (lf 9445746396616225063072)) (node (node (lf 53328528777241) (lf 14362001413) (lf 53328528777241) (lf 53328528777241)) (lf 1116994424628641944) (lf 7449862223) (lf 136904835670185))) (node (node (node (lf 1679505) (lf 59380607877168) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750308872) (lf 117657945423896) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200686117023) (lf 5973286937)) (node (node (lf 47832447000599) (lf 1157564759124410560) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 5167947843) (lf 140202833862875)) (node (node (lf 4093878299) (lf 3162439) (lf 4093878299) (lf 4093878299)) (lf 30239992635415) (lf 8560226109437932765320) (lf 7315431461)) (node (node (lf 8265006124671624741008) (lf 1187847) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 104466222637226) (lf 6510223439) (lf 131407411765419)))) (node (node (node (node (lf 1597575) (lf 8389500973) (lf 1597575) (lf 1597575)) (node (lf 3020234789) (lf 15033491552) (lf 3020234789) (lf 3020234789)) (lf 8389107757) (lf 6241804357)) (node (node (lf 1695879) (lf 8389492828) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (lf 292768064666468384) (lf 9150593986187843141784)) (node (node (lf 7896026205551489900678) (lf 3244301) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (lf 56630687883331) (lf 1843297)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 8120639543) (lf 6241755211) (lf 130857454854310))) (node (node (node (lf 188423) (lf 8523735087) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 12215001142) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244535) (lf 423386749323591750)) (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 126456320278586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728433) (lf 68725987057741)) (node (node (lf 119309428007063) (lf 3244315) (lf 119309428007063) (lf 119309428007063)) (lf 450611) (lf 8486430125394151096454) (lf 141302345474265)) (node (node (lf 12819095707) (lf 10200743941) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 15906480325) (lf 860233))) (node (node (node (lf 237585) (lf 1144045712696787118) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 15704662122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96111964126363120197550110) (lf 8120901719)) (node (node (lf 1946361877) (lf 140203706269886) (lf 1946361877) (lf 1946361877)) (node (lf 15906218155) (lf 123158724870216) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 53332690001999)) (node (node (lf 102814874558611) (lf 3178801) (lf 102814874558611) (lf 102814874558611)) (lf 4094107669) (lf 128107132035271) (lf 811043)) (node (node (lf 87046200935750735069642768) (lf 15033171973) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487979) (lf 16040730831) (lf 136355079848104))) (node (node (node (lf 1417373) (lf 6577340466) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 128653061865496) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 66526963769369)) (node (node (lf 47832447049751) (lf 3162371) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243495) (lf 16644784248) (lf 4228243495) (lf 4228243495)) (lf 5167980613) (lf 123710025162911)) (node (node (lf 6241394717) (lf 3342663) (lf 6241394717) (lf 6241394717)) (lf 252231819058266134) (lf 1663051) (lf 59380607778852)) (node (node (lf 3422855203) (lf 10201653272) (lf 3422855203) (lf 3422855203)) (lf 104466155389082) (lf 6510223433) (lf 129758144315562))))) (node (node (node (node (node (lf 155655) (lf 7315742797) (lf 155655) (lf 155655)) (node (lf 3615787041520735256611) (lf 12482723847) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311931) (lf 123709085556937)) (node (node (lf 385041) (lf 17249018073) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751483038) (lf 136903762043081)) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (lf 109964384813188) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (lf 101717107859607) (lf 120410282221763) (lf 495453140528414790))) (node (node (node (lf 1089541) (lf 130307833036972) (lf 1089541) (lf 1089541)) (node (lf 774711505958748292) (lf 16643981319) (lf 774711505958748292) (lf 774711505958748292)) (lf 139101174472891) (lf 6241689621)) (node (node (lf 1187857) (lf 68726725247036) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 122610245001371)) (node (node (lf 18143619768329) (lf 3211535) (lf 18143619768329) (lf 18143619768329)) (lf 4362477613) (lf 113812943986883) (lf 53332689952801)) (node (node (lf 2080595991) (lf 3252619) (lf 2080595991) (lf 2080595991)) (lf 66524279136281) (lf 6241755205) (lf 1908841))) (node (node (node (lf 1368199) (lf 110621361574202983892762670) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 13422362641) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211743) (lf 122610110881943)) (node (node (lf 5570224147) (lf 8523595838) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 109964048269376) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 123709890977997)) (node (node (lf 7969822186296669536392) (lf 3277089) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405347) (lf 44535120453701) (lf 141302345441441)) (node (node (lf 8191210140627843104918) (lf 12214902838) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 5436465223) (lf 8121032777))) (node (node (node (lf 630789) (lf 7449747505) (lf 630789) (lf 630789)) (node (lf 26940786663433) (lf 17046683665) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405487) (lf 66526426882121)) (node (node (lf 85771907383428) (lf 141304358969537) (lf 85771907383428) (lf 85771907383428)) (node (lf 15906218149) (lf 139651399532616) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 120409073901723) (lf 3178813) (lf 120409073901723) (lf 120409073901723)) (lf 30789681315860) (lf 128107132035269) (lf 7181459491)) (node (node (lf 106113677893785) (lf 15704563818) (lf 106113677893785) (lf 106113677893785)) (lf 279256166205571098) (lf 16040714439) (lf 495455339820105770)))) (node (node (node (node (lf 548899) (lf 7315742765) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 13422362631) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 1008921229322158224)) (node (node (lf 647215) (lf 16711884985) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 14631108648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260913) (lf 123709622395033)) (node (node (lf 118209782161559) (lf 3350935) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 10805813397) (lf 3342673) (lf 10805813397) (lf 10805813397)) (lf 101167352037526) (lf 129206509461699) (lf 495453140528185382))) (node (node (node (lf 565253) (lf 8523735147) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 50583441014804)) (node (node (lf 663569) (lf 141304224653533) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 138550679928886) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 3246879176145877778440) (lf 3326223) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106114751783085) (lf 127007486189767) (lf 436900846807679008)) (node (node (lf 6375596055) (lf 1105925) (lf 6375596055) (lf 6375596055)) (lf 3825541145) (lf 13758980293) (lf 7047274537))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485263) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 1785873) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 122060287959190)) (node (node (lf 10403111059) (lf 141304358887615) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 126456722931776) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 32437673631771) (lf 3309863) (lf 32437673631771) (lf 32437673631771)) (lf 4094107699) (lf 3837319128084159971396) (lf 9445746397716005191840)) (node (node (lf 53328528793625) (lf 12885991488) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 6375989323) (lf 136904835915977))) (node (node (node (lf 9887797121271134814212) (lf 495455339618631728) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750325284) (lf 102264782405656) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691372703) (lf 8120967257)) (node (node (lf 47830433718291) (lf 141304224555201) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 128657222615126) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 12913288357382309134366)) (node (node (lf 1286173) (lf 3277119) (lf 1286173) (lf 1286173)) (lf 34638441930775) (lf 128107668906121) (lf 7315677221)) (node (node (lf 7084274890716363292816) (lf 16912523388) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105016045559963) (lf 5436465229) (lf 495454789460115498)))) (node (node (node (node (lf 1597573) (lf 8389501005) (lf 1597573) (lf 1597573)) (node (lf 3020202019) (lf 1785863) (lf 3020202019) (lf 3020202019)) (lf 8389140541) (lf 679955)) (node (node (lf 1695889) (lf 1153058409375531192) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 136350717116456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221944865) (lf 1008925627905540248)) (node (node (lf 118209782210711) (lf 3260681) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 138554169589866) (lf 16040583343) (lf 16040583343)) (lf 56630687899719) (lf 9371954918371161129118)) (node (node (lf 14832345237) (lf 3162463) (lf 14832345237) (lf 14832345237)) (lf 4362543159) (lf 1053955576194228418) (lf 128108608413863))) (node (node (node (lf 1613957) (lf 7449927759) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 11274616849) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022429847708) (lf 52232641470487)) (node (node (lf 1712273) (lf 16980484285) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171377) (lf 6510321741)) (node (node (lf 101715631349911) (lf 3277079) (lf 101715631349911) (lf 101715631349911)) (lf 864788446912544912) (lf 127008023044291) (lf 141302345490649)) (node (node (lf 12819112095) (lf 1187845) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 14832771277) (lf 66527500755017))) (node (node (node (lf 6198790635083801870468) (lf 1144045712696983758) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298467) (lf 15435874321) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 1777753)) (node (node (lf 1677893651) (lf 140754603065534) (lf 1677893651) (lf 1677893651)) (node (lf 11879686315) (lf 139650862661696) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 1135028616763637916)) (node (node (lf 1270046982769180699) (lf 3244331) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 4094058517) (lf 3837319128084159954952) (lf 843875)) (node (node (lf 53330676293661) (lf 14362386518) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120665752) (lf 14027448523) (lf 136355080093896))) (node (node (node (lf 1286277) (lf 811091) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 14630977560) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 8120901657)) (node (node (lf 30238650327059) (lf 1157564759124213952) (lf 30238650327059) (lf 30238650327059)) (node (lf 3154468903) (lf 15034171488) (lf 3154468903) (lf 3154468903)) (lf 5167947843) (lf 123710025195679)) (node (node (lf 6241361947) (lf 3211591) (lf 6241361947) (lf 6241361947)) (lf 34638307581975) (lf 8560262138234951729288) (lf 59380608024644)) (node (node (lf 1335331) (lf 1105937) (lf 1335331) (lf 1335331)) (lf 104466222637210) (lf 53331750395977) (lf 130857723322570)))) (node (node (node (node (lf 1335443) (lf 139104127639757) (lf 1335443) (lf 1335443)) (node (lf 3020234789) (lf 15435874311) (lf 3020234789) (lf 3020234789)) (lf 8389107741) (lf 6241804309)) (node (node (lf 1433759) (lf 8389492796) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 105565330604086) (lf 58827831861283) (lf 58827831861283)) (lf 292768064398032928) (lf 1117015867454455960)) (node (node (lf 7896026205551422750854) (lf 3260685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3288719401) (lf 139654889193596) (lf 3288719401) (lf 3288719401)) (lf 56630687948871) (lf 53332690051161)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (lf 35737953558569) (lf 7315497035) (lf 1071984270166769830))) (node (node (node (lf 319495) (lf 69826438324327) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 12482723857) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244527) (lf 423386749323591702)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 128655343566906) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728417) (lf 68725987057693)) (node (node (lf 119309428007061) (lf 3277083) (lf 119309428007061) (lf 119309428007061)) (lf 483379) (lf 8486466154191170060422) (lf 123709890961569)) (node (node (lf 14966579355) (lf 10201636888) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 15906611405) (lf 860201))) (node (node (node (lf 368657) (lf 1144045712428351662) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 16643981329) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96114251527134608856825886) (lf 5973401625)) (node (node (lf 1946361877) (lf 141304359002361) (lf 1946361877) (lf 1946361877)) (node (lf 11879686309) (lf 126457259802696) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 69825498701911)) (node (node (lf 120407060603027) (lf 3211569) (lf 120407060603027) (lf 120407060603027)) (lf 3825508373) (lf 114912455614601) (lf 7181492323)) (node (node (lf 87046201075363972919820304) (lf 15033475168) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638576115755) (lf 13893198023) (lf 1925227))) (node (node (node (lf 1679517) (lf 2072825) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 136349643374616) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 66526426767385)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468967) (lf 16913219708) (lf 7449468967) (lf 7449468967)) (lf 598085) (lf 140202833862863)) (node (node (lf 4093878293) (lf 3162443) (lf 4093878293) (lf 4093878293)) (lf 279253966913847318) (lf 1486230763086635074) (lf 1892455)) (node (node (lf 2886000675) (lf 11274616839) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 101553310987325458780586000) (lf 130857655943338))))) (node (node (node (node (node (lf 286727) (lf 7315742765) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 4094124077) (lf 8265082710607389065360)) (node (node (lf 647185) (lf 17249018041) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 105564391079976) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588483047582) (lf 119311441666201)) (node (node (lf 118207768879251) (lf 3260675) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 138553498501216) (lf 12819243183) (lf 12819243183)) (lf 112163408068740) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (lf 105015642742935) (lf 129206375243971) (lf 495453140528414758))) (node (node (node (lf 73733) (lf 138554371571884) (lf 73733) (lf 73733)) (node (lf 92370051022980) (lf 16644104312) (lf 92370051022980) (lf 92370051022980)) (lf 139100906021037) (lf 50583441129540)) (node (node (lf 139273) (lf 17249050861) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 122060556427466)) (node (node (lf 48930482233367) (lf 3244303) (lf 48930482233367) (lf 48930482233367)) (lf 4362477609) (lf 118210990497987) (lf 436900847076180048)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (lf 4362543145) (lf 7315497029) (lf 860263))) (node (node (node (lf 1630343) (lf 140203773485287) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 13422960712) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956087) (lf 119311441649815)) (node (node (lf 3025491222364862709779) (lf 69826371108926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009387) (lf 117660629778496) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545776) (lf 139103322218715)) (node (node (lf 7969822190145161576584) (lf 3162407) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405331) (lf 40136939708425) (lf 141302345375905)) (node (node (lf 1318945) (lf 12482723845) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 6376005711) (lf 8121032745))) (node (node (node (lf 368669) (lf 7315529777) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 17046839422) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405471) (lf 48934106505241)) (node (node (lf 85772108734596) (lf 141304358772929) (lf 85772108734596) (lf 85772108734596)) (node (lf 15906349229) (lf 14631485526) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 120409073868947) (lf 3277117) (lf 120409073868947) (lf 120409073868947)) (lf 32988704571412) (lf 128107668906181) (lf 7047241797)) (node (node (lf 123705863938201) (lf 16643981317) (lf 123705863938201) (lf 123705863938201)) (lf 270248416591036442) (lf 16040845519) (lf 4058770143806306730026)))) (node (node (node (node (lf 9518817198302440767492) (lf 1024109) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 13422878792) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 1008921229187940496)) (node (node (lf 9961593105864873607174) (lf 141303956185305) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 123156577386536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260897) (lf 136904298930329)) (node (node (lf 100615985488019) (lf 3178761) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 56629748359235) (lf 9371954918371161194702)) (node (node (lf 12684894365) (lf 3195229) (lf 12684894365) (lf 12684894365)) (lf 855785096552431766) (lf 129207314800843) (lf 495452590436827174))) (node (node (node (lf 1122437) (lf 7449960527) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 17046757502) (lf 30239321546787) (lf 30239321546787)) (lf 864795044787617948) (lf 1761367)) (node (node (lf 1187977) (lf 141304224653501) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 139650191573046) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 120960977551514)) (node (node (lf 3246879176145877762056) (lf 3162391) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 106114751783081) (lf 127008023060679) (lf 436899747296051232)) (node (node (lf 6375858207) (lf 1089543) (lf 6375858207) (lf 6375858207)) (lf 8120639529) (lf 14832738507) (lf 8121032807))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 1786001) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 118761685827734)) (node (node (lf 84672462880915) (lf 141304358756543) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 128655746220096) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 139103322218701)) (node (node (lf 32437539397651) (lf 3326247) (lf 32437539397651) (lf 32437539397651)) (lf 3825623077) (lf 3246987285079943315464) (lf 9445746397716005126304)) (node (node (lf 53330676293663) (lf 13422362629) (lf 53330676293663) (lf 53330676293663)) (lf 1116998273120780456) (lf 6375989319) (lf 136904835915945))) (node (node (node (lf 1286289) (lf 60480387940400) (lf 1286289) (lf 1286289)) (node (lf 3837174991453258285064) (lf 105563317338136) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200686117047) (lf 6510288921)) (node (node (lf 30238650343447) (lf 141303956119745) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 4899512387) (lf 123710025195735)) (node (node (lf 2214830107) (lf 3309887) (lf 2214830107) (lf 2214830107)) (lf 34638307680295) (lf 8560262142083443769540) (lf 6644342821)) (node (node (lf 8264866511433774596240) (lf 17046683653) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399583387) (lf 53331750412361) (lf 131407546245323)))) (node (node (node (node (lf 1204359) (lf 8389500973) (lf 1204359) (lf 1204359)) (node (lf 3020202019) (lf 1785991) (lf 3020202019) (lf 3020202019)) (lf 68723839311917) (lf 5839151171)) (node (node (lf 1302663) (lf 2072701) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (lf 292768064666533936) (lf 1117015867454570648)) (node (node (lf 6715326495144419672198) (lf 3178765) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715651750) (lf 139653681234026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834057990211) (lf 9371954918370892693662)) (node (node (lf 14832607389) (lf 3211615) (lf 14832607389) (lf 14832607389)) (lf 3825655849) (lf 1679437) (lf 131407143297191))) (node (node (node (lf 1105927) (lf 7449927727) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 11275477032) (lf 56628540153895) (lf 56628540153895)) (lf 1135012671898615964) (lf 47834326425623)) (node (node (lf 1204243) (lf 16980353213) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 14631256122) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728441) (lf 8389402717)) (node (node (lf 119307817394327) (lf 3162395) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912512144) (lf 127008023109831) (lf 141302345490641)) (node (node (lf 14966595743) (lf 1089553) (lf 14966595743) (lf 14966595743)) (lf 66524816023577) (lf 15906513101) (lf 66527500754985))) (node (node (node (lf 7379382255801213173892) (lf 1144045712696983726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 15436226662) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 6510288983)) (node (node (lf 1946329107) (lf 140754602934462) (lf 1946329107) (lf 1946329107)) (node (lf 11611234469) (lf 117661166649416) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 1135030266232406172)) (node (node (lf 102815008792731) (lf 3260715) (lf 102815008792731) (lf 102815008792731)) (lf 3422855189) (lf 128106595147973) (lf 876643)) (node (node (lf 53330676293657) (lf 1785861) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 14027448519) (lf 136355080093864))) (node (node (node (lf 1417349) (lf 811059) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 123155503644696) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309471) (lf 66526963769417)) (node (node (lf 47830836371475) (lf 1157564758855778496) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243499) (lf 15436824678) (lf 4228243499) (lf 4228243499)) (lf 565315) (lf 123710025162959)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (lf 279253966913945638) (lf 8560262142083443769480) (lf 59380608024612)) (node (node (lf 2617548835) (lf 1187975) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 5436448841) (lf 130857723322538)))) (node (node (node (node (lf 1597587) (lf 139104127639725) (lf 1597587) (lf 1597587)) (node (lf 335909) (lf 15436144742) (lf 335909) (lf 335909)) (lf 95509714830349899919622172) (lf 5570600981)) (node (node (lf 1695903) (lf 8389361724) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 109963377180726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292766964886405152) (lf 122610379350219)) (node (node (lf 1253401) (lf 3293453) (lf 1253401) (lf 1253401)) (lf 4362477615) (lf 98530627489893313900199942) (lf 53332690051153)) (node (node (lf 2214846487) (lf 3211631) (lf 2214846487) (lf 2214846487)) (lf 35737953558553) (lf 5436448837) (lf 127558852591782))) (node (node (node (lf 581639) (lf 69826438324303) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 12483436602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244511) (lf 396364601467912214)) (node (node (lf 5570207763) (lf 69826438225983) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197695665) (lf 8389369933)) (node (node (lf 6789122479188201341064) (lf 3178785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417827) (lf 8486466157489772093574) (lf 123709890896033)) (node (node (lf 12819095703) (lf 11274616837) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 8707854109071898132676) (lf 8121032777))) (node (node (node (lf 630801) (lf 7449976913) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 16644186232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96114251527134608588390430) (lf 53332287348809)) (node (node (lf 204821) (lf 141304359002337) (lf 204821) (lf 204821)) (node (lf 12685025453) (lf 128656283091016) (lf 12685025453) (lf 12685025453)) (lf 6644359235) (lf 53332690001951)) (node (node (lf 120409073885339) (lf 3244337) (lf 120409073885339) (lf 120409073885339)) (lf 4093943829) (lf 128107668906183) (lf 6913024067)) (node (node (lf 106113677910169) (lf 15435874309) (lf 106113677910169) (lf 106113677910169)) (lf 2287666513556575436826) (lf 14966972619) (lf 61030211084331))) (node (node (node (lf 1679533) (lf 2064632) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 138548666662936) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833775) (lf 123709622509769)) (node (node (lf 84023517438318590189256710) (lf 3195139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 17047437438) (lf 7449600047) (lf 7449600047)) (lf 630853) (lf 140202833862815)) (node (node (lf 6241361941) (lf 3195211) (lf 6241361941) (lf 6241361941)) (lf 279253416822489110) (lf 1486246156383649867) (lf 61029808365607)) (node (node (lf 3422871587) (lf 11275395112) (lf 3422871587) (lf 3422871587)) (lf 4362575931) (lf 114912858317001) (lf 1941613))))) (node (node (node (node (node (lf 286739) (lf 8389501035) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 12885426183) (lf 11476967587) (lf 11476967587)) (lf 4094124061) (lf 941365585509941392)) (node (node (lf 385055) (lf 16712016089) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 109962437656616) (lf 128104984289417) (lf 128104984289417)) (lf 9371806279240076607646) (lf 136903762043033)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 139653010145376) (lf 16040468655) (lf 16040468655)) (lf 112163609419908) (lf 140202699612319)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (lf 104465954168998) (lf 129207314784459) (lf 4058752127208773959718))) (node (node (node (lf 172037) (lf 1957999) (lf 172037) (lf 172037)) (node (lf 94569074278532) (lf 16912449543) (lf 94569074278532) (lf 94569074278532)) (lf 139100906021021) (lf 50583441129492)) (node (node (lf 270353) (lf 17249050845) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 128655075131446) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 999920078253801626)) (node (node (lf 3246879176145877778452) (lf 3260687) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 91880723694654925561987088) (lf 127007083520195) (lf 436900847076180000)) (node (node (lf 6375596059) (lf 3219847) (lf 6375596059) (lf 6375596059)) (lf 4362543129) (lf 7315628109) (lf 8121032807))) (node (node (node (lf 1122313) (lf 131407411994831) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 14362001425) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956079) (lf 122609976533143)) (node (node (lf 10134659219) (lf 69826371108926) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 14631305280) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 123709890977949)) (node (node (lf 7969822190145161560200) (lf 3211559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840803) (lf 44535120453641) (lf 9445746397716005191888)) (node (node (lf 53328528793629) (lf 12483338298) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184553) (lf 7449747535) (lf 7047028777))) (node (node (node (lf 630813) (lf 60480388137040) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 92369177608216) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117051) (lf 66526426882073)) (node (node (lf 1237015) (lf 141304224751841) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 123159664394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 12913153249393488019486)) (node (node (lf 837756402579759250) (lf 3309885) (lf 837756402579759250) (lf 837756402579759250)) (lf 32989107224596) (lf 128106595131529) (lf 7047241765)) (node (node (lf 123708011454621) (lf 16644087928) (lf 123708011454621) (lf 123708011454621)) (lf 279255615845777434) (lf 8781650092566125297862) (lf 495455339819909162)))) (node (node (node (node (lf 1204357) (lf 893005) (lf 1204357) (lf 1204357)) (node (lf 2751766563) (lf 14362001415) (lf 2751766563) (lf 2751766563)) (lf 4362575917) (lf 712787)) (node (node (lf 1302673) (lf 141303956185273) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 126455112319016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356228145) (lf 136903761928345)) (node (node (lf 118208171532435) (lf 3211529) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 8265145767599913156766)) (node (node (lf 14832378013) (lf 3277149) (lf 14832378013) (lf 14832378013)) (lf 104465886920854) (lf 129207314768067) (lf 131407277777095))) (node (node (node (lf 1220741) (lf 7449960495) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 10200743953) (lf 56627600613411) (lf 56627600613411)) (lf 1135012671898730668) (lf 52232775720983)) (node (node (lf 1319057) (lf 141304224522429) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 105565599039546) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 122060489179290)) (node (node (lf 88520954929301) (lf 3211543) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766697) (lf 118211393151171) (lf 123710025212121)) (node (node (lf 10805829787) (lf 1106053) (lf 10805829787) (lf 10805829787)) (lf 8120639513) (lf 15906480331) (lf 7047274569))) (node (node (node (lf 79791760605864921497911300) (lf 140203773452495) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360931) (lf 15033171985) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 999917878962077846)) (node (node (lf 1220629) (lf 140203773386943) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 136352327729216) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 139103322218653)) (node (node (lf 32437673615379) (lf 3162411) (lf 32437673615379) (lf 32437673615379)) (lf 3825623061) (lf 3837319124235667931144) (lf 9445746397715736690848)) (node (node (lf 35736342732825) (lf 13422862408) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120780440) (lf 7449731143) (lf 128108608430249))) (node (node (node (lf 1417361) (lf 60480119504944) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325256) (lf 109961363914776) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117039) (lf 8120901705)) (node (node (lf 47830836387863) (lf 1157564759124410592) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 4899512387) (lf 123710025195727)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (lf 34638307680279) (lf 7969930299079227113608) (lf 7046996005)) (node (node (lf 8265006124671624773776) (lf 17046741118) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911211163) (lf 5436465225) (lf 130307900137643)))) (node (node (node (node (lf 1335431) (lf 8389501005) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 15033171975) (lf 303139) (lf 303139)) (lf 68723839311901) (lf 5839151123)) (node (node (lf 1433735) (lf 68726792364093) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 139649252048936) (lf 58827831877675) (lf 58827831877675)) (lf 292768064666533920) (lf 1117012018962432152)) (node (node (lf 7895918115861830975622) (lf 3195149) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (lf 56630151012419) (lf 9371950412022486253726)) (node (node (lf 8117414157133615939732) (lf 3277151) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655833) (lf 5167996997) (lf 130857454854342))) (node (node (node (lf 73735) (lf 8523735119) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 12214255633) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 52232641372183)) (node (node (lf 1543675923) (lf 139104127525053) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557105825) (lf 6510321693)) (node (node (lf 119307280507017) (lf 3195163) (lf 119307280507017) (lf 119307280507017)) (lf 864788446778294416) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 10671579287) (lf 1187973) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 14832738501) (lf 991337))) (node (node (node (lf 7379454313395251101828) (lf 1076488969238724782) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6715398561535624495238) (lf 15704342545) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672799) (lf 5973401673)) (node (node (lf 172051) (lf 1153061708313116862) (lf 172051) (lf 172051)) (node (lf 12684992683) (lf 14631370824) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 1826911)) (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (lf 4094107685) (lf 110514274869385) (lf 811075)) (node (node (lf 87045020344130017658339344) (lf 1785989) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399019) (lf 14966989007) (lf 128108541313192))) (node (node (node (lf 1679493) (lf 679987) (lf 1679493) (lf 1679493)) (node (lf 97318121824393) (lf 126454038577176) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866551) (lf 53332287234073)) (node (node (lf 47832446984211) (lf 1157563659344150720) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468971) (lf 15705260138) (lf 7449468971) (lf 7449468971)) (lf 5167980613) (lf 140202833862871)) (node (node (lf 4093911069) (lf 3260743) (lf 4093911069) (lf 4093911069)) (lf 279253966913945622) (lf 8560262142083443753096) (lf 57181181870116)) (node (node (lf 2885984291) (lf 10200743943) (lf 2885984291) (lf 2885984291)) (lf 103366643761306) (lf 6510223437) (lf 1071986469458493610)))) (node (node (node (node (lf 1597603) (lf 138554371817676) (lf 1597603) (lf 1597603)) (node (lf 368677) (lf 15704342535) (lf 368677) (lf 368677)) (lf 106115557187757) (lf 6241853509)) (node (node (lf 1695919) (lf 68726725247036) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 117659958689846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 122610379350171)) (node (node (lf 18143619768341) (lf 3326221) (lf 18143619768341) (lf 18143619768341)) (lf 35737416605737) (lf 98531217785703672605851654) (lf 53332690051105)) (node (node (lf 4228128799) (lf 3285391) (lf 4228128799) (lf 4228128799)) (lf 66524816023607) (lf 6241787981) (lf 1071984270166769830))) (node (node (node (lf 1122439) (lf 69826438291535) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 12885426193) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956091) (lf 423386749323493398)) (node (node (lf 1812127763) (lf 8523726942) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 138550948364346) (lf 1417261) (lf 1417261)) (lf 141300197695649) (lf 8389369885)) (node (node (lf 7969714099905612644488) (lf 3211553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 417811) (lf 8486466157489704943750) (lf 141302345474209)) (node (node (lf 14966579351) (lf 11275378728) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 1695823) (lf 8121032745))) (node (node (node (lf 237573) (lf 7449976881) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 66526963769431)) (node (node (lf 237589) (lf 141304359002305) (lf 237589) (lf 237589)) (node (lf 15906250925) (lf 136352864600136) (lf 15906250925) (lf 15906250925)) (lf 5570650179) (lf 69825498701903)) (node (node (lf 102815008776339) (lf 3309873) (lf 102815008776339) (lf 102815008776339)) (lf 32989107339300) (lf 119310502125705) (lf 6913024035)) (node (node (lf 123705863954585) (lf 15436128358) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205636650) (lf 16040714443) (lf 61030076801067))) (node (node (node (lf 918828892453732484) (lf 2039929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833759) (lf 136904298930391)) (node (node (lf 84023517546408279781031942) (lf 3219847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4058562945784431853606) (lf 126458870415456) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 6241624093) (lf 3244363) (lf 6241624093) (lf 6241624093)) (lf 105015777091751) (lf 120410416455883) (lf 56631493189671)) (node (node (lf 6644097059) (lf 12214255623) (lf 6644097059) (lf 6644097059)) (lf 35738222026797) (lf 123709085573325) (lf 893035))))))
set_option maxRecDepth 524288 in
private def p2178986 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fac4e8866301ce2f1a5f5cb2f139a2fac3298c8f005600a4013862910e61dda638c6d718fd2fae0738beb06d6276459789cd0cea31c4073864d0a12322c1cc8c8899170dac59789cd0cea31c4284836b165e27340738bfd1913322c6444b2f965e2744637836a9923039c5fe89c1189a2f5c4e24b2f98c226e4028836b01ce26cc4d5868518e20514326864b0a5206d40508c9113922cbc649c39917f932464d980e718c226e4342805118e205140a1818b0c9606d42448beb03dd31c61c88c70991f1f0c1b54c8b8f66322a644cc89138132363d1879c991700ac012854e978f2f1c644cc0113b92cbe4e08469165e0e32641c827117d31c663089b90052009c1df8c70990308ac3d04c6f8cb2305a631c5090f4131061158374987f113c6104bc7805600943d98bc6983311144604bdd8cd6318a1b5c9e517ba0dac6418c18985308ac1c54c19872231844dc889310f6194c3468c6e86d72f744f28c3f139223b447488e313b227a44f6836b191227421b5c39118c226e40738687183227041b58c28987f21ec5a389e8983331844dc80e7136626ac3438c3e97bb27945ee8c61137230644e88c811882320e43d89e90f4600ac0148be89883224c3298c16983331844dc80e70052009c3438c83188231c25f4c80d0ef12f764f28be917ba276447688e7139230644f44bdd97ba272447489e9191319546024bdd98322f72603c6db18fd2fa64f28c611372039c4e8868717d2301c6314be993ca274463089b90d0e039c43d864b0c9a27a436b8be90cd2273429689dd190a104c4e488e313da321e41888be990b00a40138366990731844dc8c818052009c1e18c7098ff11144614c7d811a116463dc927133e25aa63cc75b0f5a319e289878298c3319c63089e5075e2fde014802706c621dc5fb4c378b8a30da4c9c9a5132524ae19684c292170234485892a920f249c48389970dcd31de462849b10c61caa63ac40907c131a62fc872a98c331846338c1698c3274463380e718c231a41c88c41072e2702630c9d118ce31a46304c7390ee18a2634c67f180e2762630c9d101ce00a40138c6913923184638cbfb138131be4ec89e9180b00ac0138c0498d3274463380e718d131b62fc8c6b8dae1caa634cc63004e00940ea812c98cf196c07389d10ca6192c3368be997d22762632c16507f1318e5f589d898c30ef46204c5f907e22fa62ec6df1189316e296864c98b311b41c44c578ea621e262ac83118a71d4c3c14c518ea620c4627c7a50f0931362308388989709343cc4c4988ee0fca623c709188b213c4684c438a5a1e5a620c9b3135630fe325864d07160e240e085e1187b0c3c0504c3b8a121e0a61cc6df0e5630de2e388be986b19f43254c338dda192a618c30d07f130be37b88d4985b14b43274c2b86820dd249ac9a5126930a65ff864a984f230c2e888c0984b1c043544937934e24da611c80d0f4a2eda610c6db1185307e31c85cf117d307641b88be98371bbc2c686aa983300a40138c10982f00ac0138c0e982b1eb4609c75b0f0930462098366981f183c3144c0d88062272605c6ff0b1a1aba604c42307e5301e015802710f627a4602c6b50c55300e36b88be980309341c54bff8dae230a5fec029004e2fee19c836297f31c0c3284bf78056009c3144bf587820e2a5f9c58f0d5d2fc6214807e97df2f944ee4bed8bf2154a5f5c64b17d31bb44ea4be7906223025f2c753005600a43bb4be38e0219425f0c5110f052f7e17d88c097bb21ec4f44bdb886e0e3a4d8c2f9118126a64d8800113520234120892517b3268c4a44bd786762f56014802706c52f460468bd112452f4e28d86390ba21e0a5e8c8ff126e05425e7c52d0f392f36014802504e12f2e4928bc9934625d25e3c5130a9d2f16472867d0dee1d3a5e1c02b004a153c2e18552978324ec4aac99f12a92efe19d840906bd2ef63ae861510f12eee19c839506c52ee627d8776976f1d4c3ba4ba98bc62ea25dac8510bc602825d9c2b30ff52ec63aa87ff0fc52ebe12387cd0f392eb63aa88070fc12eae4038b4497530c4c0504ba790522bfa5d2c5af0d592e8e11a87849743177c3524b9f85460fd25cec7ff0ee52e6e07c80f7172d2e6606e8a74972f08e411d8b35966a00325cac15507e52e4e23d870b11b12e460678362971f06541f94b8d82ca1aa25c5c5090bcd2e260788376970f08d41ba4b858b761fca5c1c8a711a12e063298649163d2dfe46783f296fb23f40064b5d801a087c5ae4b7b8d9201fa5bcc47907f12dde2138b4e96eb1fd43fd82e50b5e01fa5b9c30f04152dc6106820a96df248c5b6c06b16d723fc48b4b6990521e125b3c8fb01ae2d9647c800c96c7163c3fc4b6181be2d7e0068b5d80d623e45adc9a512292d663db877496af236c4684b5585b20fc25a9c8db11a52d464bd89a513092d3e40e881b00fd2d362c68b4b8e0a1a925a4c44f11812d1e4068b458826226a5a1c5e10c8e1c525a0c52d0c912cfe27d8ad8967b148c59dc58909d12ce645388d4966f234446c88a707de1aa259ac08d11fa269c4914b3392460232598c4e50fe52cbe12480a1015a02bc5188b2d877e0512595c10b0c992ca6126879c964f2a743318a9e964b0e641d48a9a96471edc3d28b0a963f2c7c590c66b0cb22b9a58fcaed0caa2c0a58ec02f019206140b3808f00fd) (ReplayFast.packedGroup 6 0x2dbe5b7808c99eb142431e4b5b80d62d6c4a24cf3859a0b1c24e4cf181e20de2677c5f910cd33b619c837699d71fac3f1859b0af533a641d8c1899b30734221849a995f02c405783a9073232bc5204cd781b20d82607c0dd181d32ee1fe8496995327c44d980a301d203b45cb49498ca62964654887b14ba32ec5208cd719ba295466c89491469339e3628a4c99b31e9c10e8ce899a70ea419d83fd06bd25263298ca91976290466b8cdd14aa29644148ce7129229943298ca910f6297465d8a410752335c66e8a550f4e29643aa89f1136602c405680a300e201bc03687850f0608ac674820d051233ac66c86d7119a208c3ff88b910d21ac43978a510da21c9c5d8869f09260a5466983f7067628f266cc0b1045602b452c8ca90ca632ec5208cd719ba295443d8a5d0f4e0ea42848ce9041a0a2466c894914ca1d544f889b30146024c04886511492183c5e9851910ae234446e8695077e28e419c8b9b06ed33ae09c8381079d33a63ff8bb699cf194c6548cbb1482335c66e8a5510f629741d487a714b220a44f889b301462ec414a83f1147a0cec1fe8cd299cb2e6c51c4cd98ca632a465d8a4119ae337452a8a59105210dc3298ca910f6297465d8a4119ae337452a87a714b21d544f889b301461e143c1822b19b228e419c8439088621e451e86130c220fc45cb82950b921faa66cc437129229943298ca910f6297465d8a410752335c66e809301220e3c1c380e7027228c406e812703aa294446e8cd89293194c654887b14ba32ec5208cd719ba29543d38a590eaa27c4051809100de20ec3c28783117e230411582f90b9a06b421b8445087e023451c8a3d124a0e3c1c383f1120604e415b894907a607cc12f823c99bb21ec52e87b710f629741d48a590eaa02c40568cdf041a087466e8a3519ca0a343e78a450ffe3302672c09100de08ac123824d056e28e41ba84370872338e1f88a3c99bf1d5466f4ce18c1e1b6c31c4cd7995221ec52e8cbb14820ea452c87550ca627c44d980a307f61edc6698cd719ba337e3ff877499bb0ce451c8877016202b4106821d06aa28d4314824d051a336e27d87cf1489335e65480a3136627c452c865310f629741fd8cbb14820ea43db8cd714ca334c19c8a390eaa295441d8785118208ac21b87ff10d20e1c1c787750922039c09c8355024e28c266bcca910f6297465d8a4107520fec037806d085a1edc52c89f11366028c66b847714720ce46694cd799ae32a445480930122336642b88d299af32a443d8a5d1976290445487b700de01b42168a590eaa02c40568cd7067228e423b88d3104e1ffc4348cc10eea0c94522820d146a1f3c126828c99af32a443d8a5d197629041d483fb0f6e29644f889b30146334a66ac7cf0f2d333e126838e997732a443d8a5d14b227c44d980b1015e028c65d83fb116a22a42118a3d06761edc6678cd30722132c21b8a6506760f840a48a4d11861b5c3544cd38eaa21e41b0835f0c26184430e80df042e087c006877311f2202447d8cd1922a01aa667c755199e33444694ccf867602c40578ccf086e334a667c33b016202bc1f08149199e334e265839106c20d7c06e821d14620f1451a4ccf919e1aa45264cbb94b232a465d887b016202bc6678cd5099a237c6694cd5904e1d542558cd119a720ac5324cd188ce234451e833b10f2293430787011491333e21b8755016202bc4608a6508ce11b451e833b10f2183c52488df099a293438087ff14ba28e43aa8a3d0676293443c860f149202c4056808f0fc233042bc8a450d0a28c406e839706ea0d8c115820d07a20a342ae8bdc99771d5405880af0992229c46f8a650ffe20ac3f088bf0af21b5c65d4ca994b229846548a51199b1ad46624ccb87f62272664c4091139331e23384c8998b201c44c4cc38d6a2262660c7bd193932ee3528a4c995332ec3998ca914b229844008a5901260244038806f11360fec2098409149a290451e86a511ca164c532801f10560adc65fc8c1086e0fc264fc755100e327a65eca650de229325b2c8fb16c932ee65480b3015e1d3436b8a59149a1bc45328cb9905622fa65bc6ed149932d62898638995329843588ca8996728c4658c60f195932be6538a38995b03743134cab8ffa2262654cca51131329e23684ca994b200452c4ca388262272650c0dd06c1327e3dc8c9d89f61dca4bdc9a512f510c627285ab0a0910be2188079085d326e1dc8c99849a0a425f8c42b17e1325e1dc8386992b14b456f4c9183ce1b3c3a54c8f91a223542388ba8991716dc2824c898f721eec5434bfd815e02cc5248a510cfe1d3a5fbc3ab009204b25f5cbeb15b61f045474beb8f521eac5434bdd8d5e1a9432880cb0d96059a5bdc6cb16f52cbe23688d493530f140f4814486d70dac59789bd075a26a25e3c52b0f2d26a64d489c918c226e45fe89c1077632425e1c9b31356214442780a093532f1c1b589cd135227443318c1693532f741b58b2f137a2f1c4e687c90766039c0158029004a09b41388bc30a9e0bb428489d50ca21b5c38089ed118622fc63f81a90f0226a25eecbc7139a19bc1b54bc7978e274460b836b178e19644e84bc786d62cbc4de83b317ee039c63089b90d0a2f741b54b2f81ce32241c8836b0732270459789cd17d627443318bc699132ff44e08c6113720efc1b58b2f139a)) (q (ReplayFast.packedGroup 6 0x21c26f9c6b11819369e05980ad0a12144c6d34df18f4a1dca6f7c06d00e237bc43d86d49bdf29343628dde9ba31ac46c44bfd8d6222625becb7d14ba21ec5fe4dab864a126a5feca6116fa297439786b11b561c645fe88ed1ba137b63a987ab196d37ae21b8da49bd31d6c41d8ba29bcf209c6404de586720e641bb4b7d96fa29226f1c437118137864a486489b5701b403886d49b3f00740658d2698ab28c40858a3896fb2df451c8ddf0e5e02c40578c550ca2039c45388b507320ce41bb843711aa13245328445148135ce2278dab0872299446f8a4098ab29346ef86c514a235cc329850918aa14b452287c31b9d31562848ddf14aa1eb43978c5496fb377c3978b7d14aa1eb46cf850918ab229c62a8a650ea634dc4684d9f8d621cbc5268d731bbe1b145be865310fe1944073810b14621a6c6cf89490ca2042c518858f09d213ac06e862a9b3f29343628a5110fe02cc05880af015a26dc03888a7116a14141d7857101ba1f5409381d514820ee42664b7d949a377c3628a511ae6194c3978b7d0d0a042c52286510f8617e42848dcc96fb29346b9887f1bbe1b1434d8a310ca61ac41d780dd196618ac43b84eb06c62df46cf4ddf8d6236245304ddd803a14cc08a86509bb721144684dd98ea6375e4068c9c9bab209c3fa4d739ae621fc43e4dd389f618aa6e8cca31481364e1e284c29ae7364c532872f149a1b14528866b1ae619242848c5514aa14b45228dcf8bf2373627d854a9b97032c1f94d938e5e29343628a511ae6192432580e71b96042c51c8d9314820e7c19c8377086e2ce26c9c8df11aa32bc6c94dcb81ce1424335808f13ea024c0388a311b9628e408a83a3003a032c35785931b9a290446f88d111aa209c422843714aa0ddc43a87829b9b07546e34dcb81ce19ac6d68a411b9307541da8dc781ba049a6b9c7c31ae629126e2c7a518a935ae32e8d6a9207209c4814d73816602b43d187ad1ae615d26e1c5090c7137062898dbf8bf2152a6dec66f0c4936ee27586249b7310fc4604db7908a25226dac7550ee936ce1bb8b9b06e932be1c88cae924b24940464db18a2618f26d7c0e7027936b646f8b2e9b5702c405784370872132c5204da9803a05946934da78ade29126d2c0e706ed368e40687729b431fc42c94d9f843a28d26cec50901ce18fa6cdc8e3016202bc23683bd0995365e6cb8a349b33039c31d4d97993629526cac4131145364e21b84671a4228f26c8c4091141363e43a87849b1b216c3f94d8b87f6130a6c4c80d1131361e2018a3c9b0b118451e4ca7816202bc46f8ca69b0720a46c0c75b0f0535fe2fc86750e4935f619c835e9af710dc434882711a5353633c8d4c9af308745db473189d615ba397c07100da1cbc39886f70e021b4265bc21d0eed1cc65328731196e01c403686d10d3a1b5c65c8a59116235de64187f29aeb1ff43b94d738a5a29525e5cbcb011935c605980ad0a5a1f2c34185749adf03741b14d6d8cd235ae2fc8724996f32dc3974d69843a0d7a6b3c0af015a359608583bb028932ce3398cac920720ac3f98a5891f7042c0a247318e5e01c403686d50dda1b4a397c093011e1cc439787148e6301c403687310daa1bc436948f982ea1c9a398c08f01261cbc387869f0d3a29245288cb30dae1ac405880ad012201bc4a4887b116222d434886950fe61fe408e884516fe28f415a833b003e07cc10382090e621f5414483bf1472195430789f11366028c31d86390c4a34bc05b80f909a2037c00688f9120223ec481893d127205446b2848903ae1c9a6b2ca39148210e46b1c3fd07c135563078cb48e6302cc056809313ea01c44db853f0a0a15c2397ca490d6202bc056872f0e62355452e86591a5e3586067813f01ba28c26afc0af015a0e441da8d5d828a28c2659ca491aaa297432c87310d6232cc32c80af015a04fc0678d2e9aab29240568731015e35540a28a310cb6356e3588cb09aab1cc452486b1015e02b41c88d57146204fc1e583c9019e28d46aa8a409ab308741b14d578cb632c26aac87b14c2104c6a9c21d06cd3546192826e9a9b075439347318dae1cc46a68a509a9f21ec52e4d4d949219546a4c0e71a891cc60738a490c1e1b5c3988d4914b91cc636b873101ce29243078d4d1462196c31d4d4d815e02b403689b71a9a040c1e180e3028d353607380af015a023c4fa8a3902360ce400d80c70196051c1c883cb079228d4520809100de0de41bb8235086e111421c8a5514ca28f446983f9108a0ada6a5cd471491352632c863a9a8f19646a2c60f0c75350e078863a9a830c944344d3f89f6189269ec3fb06bd34ee378874c9a73183c3124d37904e1e0a69ac0b1015a0f0464c4d33886e230a698c7bd177134be30786269a5b094c3d04d2b84a61e72694c5930d49349e2c986ae9a4b20ec3c14d238db622fa5f6c4fb17d934861a083769a3f09844344d1d8bf221c268dc5130f11346605880ad049a0a2268bc83b0f09345613084949a2718545b24d118dae1a92687c8071141343621c83769a1718a435b8d098c22184c5af48098eaa202427e87729a0f201c44d4d0593e226cc05180d301b62d7a681c34110f1340619c837899ff1d543ff8cfd8f6e1dca2a2c545025133ee0e780d9024d33e6006894719ef269c47e4b7d816602b43e7852d0ae123fe47f84f516f9) (ReplayFast.packedGroup 6 0x2cc306460581661812304c0b30c11181e059860681c700bc071433181620cc219ac0b106690cde058833683d702bc0f541f1815e07c2029c03f00a5015601f805483db02bc0f64ba9808a2ea25a1c1bf168504560208114822f010408b41198082046212dc04304b5095e02182568237010408d40e5805e0392199c0b1066508a6018822883df02bc0f7425d8086097212cc04304b1141601985048a0300cc28045078066141a113c031044d08960188224844700c41114e4f815e393a73fc02f1cfd25d62d58974886300cc2184ee98cfe1922773c6671a853b9616983329dc707541d384969dc3065436a8edf80fa10d276ec05102893b6e29a87a09db31d343a381e90d2d3b5e2c687f29dab078c2664ed3904e3b4662087989d9f31043ce4ecd8b1a211c3f94ecb8b1a179a764c39717113b1e29686509d8b19f43244ec388aa2302760c051028d3afe3f786ac9d7b060c2634ebb83760fca75cc2ab07e12486490808c9d6f1bc446a4d818a26360275ac5e90e553ace0e2872c9d631aec20d889c9d5f0bf417d83749d5b115c755c6e11185036606c841b06c13aa619c839908362274753c17d06c13a9643b8378920f241c0464ea38bb61fca48ec06b13322472750c8730ee539be19c80f11cdd3a7e18b88709d3b14243244e9b8456039c1bc4e99901a219a74bc1e709913a5637686489d2714b466a4e91921e33de67b800c9d1f1ac43524b6b864e01ac5b5895a9d1b092c3ce4e8b85de0bb41ba4e8985620fc2743c3fb07e13a164188d229d070fec06783609d031f4434788929cff03240c280e29cfb14243cd4e7b840e089a73cc051027939de0e284c29ceb08241f84e738a121e5a738c3391cdf0e5c1bc4e6d80a21a3c0a24e6b80a215da734c84511b1399e41388d89ccb08ac1bc4e638bae1922730c2390ebe1e1263dc833106a023463d845a9cbf1f4434188929cbb20ec45f4e5b85660fc272cc5250c99395e0db83f29cab1b5c3244e538e022362728c22b0511393e0d7818303d93936434820d062e0a22725c3fb11353926406889a9c8f20344344e4591da390e3e8889290430fe41f8818716e9207e40f807d104139064ac8971934a25c271fc24d070d38f61268c969c771eec6a04e398682113c1f04e379692230471ac43f153538ce129838e9c6301ec03c88229c5f144c31f4e2d81e218fa715c6bb113a05dc3934e2988ae389e37288c29c4b03c4332863c9c472a345838ab7064a10fc24a4e2188ea2ea270fc6cd0d9e01fa140c283050215da70ec6d90e56386e2e186389c3312d425283869c2f01ec03e842c9c2b17e441487af1002219a709c6551a7138463d387889c1f11ac08383889c1b1d6c43c4e0b9576100c5664e098ea63272703c3411c0710e41ba4c3d808630f2700ca15014137de23f88d49bdf0cec19c8a989bbf11fc38588d499db28940504ce58ea61d545844921934a24824bac4e50b25245e1cf8376922b2364468846711ed23f66ef8121922a1cbc6f78a4d0d8a294452a8b7d0c1e18b458f80b3015a1ac431288fd09d613ec5188695148a15bc2bb85090f1e1f3c313863d0c7228d408f80f102421b6c51c8a651b5a236452084371b5523f652a8b7d149a183c3168def0d8a2c7c52880b3015e02b4358862509d613f427d84f5148a189c06788fd0db62994672856f027e14246fe48fd819e291408e8a5513e202cc05780ad014626cc31c863b0e4a1c9c28480e7016e170c0ce81750ae204f428f87cf072225cc4ba8a35134e268c48b88fd128201ac00681d70432103c19e835e99cb1cbc4a48845170524565be8a4d0c1e18b46f786c5163e294452e872f13e2028c4d986b10f4e1d4c6fb8695023a245431284f50c4e1e0c5e987890c7a18e417d8b9b016e1b74491c08d01f6249c4cf8932922b1ac45be8def149a1b14528862d163e183c3978a5d1bee1a54348850919da29043d3862509fa02b405984eb0ae2189c6728a650a32146c3a9877b13e202c405189b30faa380431d86dd12461e1411580df1c0e0a241068775102201ac48a89a51242023418e886f0e46380a703c9f1014626cc1df8a3901ae2e5a701c22b0ea61e9c4f880b1015a028c4d98289041a1dd4408886500d624544d28921011a0be41d4849a92471e9c4f880a31366209c41a808d1246269c48b8e030e5a21744318bb71c0e037c0354e07859a1264702c43711b1380e05189b30e46074c0358811064621c2700c0cf1bde29343628a5116fa146428d862d163e1cbc4f880af015a028c4d986b101ce18dc05b813d0e4e0e441df81cd14720ce45cb878506ea209c21b88a711ad33960678a5d0a32146c3a987a70ef627c405780ad014626cc36d863b01ce04f43ea8831077e33943c24ced949a37bc5be862d0d8a1ac43978a5d14a22c7c6fb86910d2a1dec30780b3015e02b46768a650db6189431d84eb01ce15c431380cf027a0f143ea4ced94ba1dec05980b1015e02b446f8dfb0c4e189406784eb0ae21f541e284cb027a329c21b80e719da28e26ffc33b06bd37ee46f8cae9bef37dc6fd8a649bfb039c31e4dfb8ea61e9c3bd860f0c5a27c405980ad0146023c03689f51366024c31284eb09f613d46d38a450ade2f4c3c4863d0a7e08ac0738b9b003a139c51c86af02ce37e623b838e9bef183c36d862509d6369c31c4df5864a))) (q (q (ReplayFast.packedGroup 6 0x3f9619d8a3313f62a1421f83fd1182230c37086df1fa20d841f083df01ae2f427f1c0d70c513f8627d87789fbf20c45654bc182a22f0414f4fdd90562b327edc75515d53f66434886706363cea7ebc2a90fe93f561fe8fd3839a125a7e8c33b080e3f3e06f83609f9b006400a804296870e3c5a187a09f971f8c2cd87ea990332041364fc9817205427e3c0490aa53f1640785f710cd3e7610e87531af221047ce4fc3843a37fa7e0c21d0ef12f4617b8bd09f7f17744ba4f699ed22bca7dec82718053eee4158b489f7320c457f4fb789d618a27dac21d1ead3eae18b886e9ed33da47d54fb38d6e1acc5b64fb1875a3e1e19d8f869ed32a2c1d6866b10fe0cec10e87bf1ed23ebe1b18fad90e618743bb4fab9f4a2bea7d4c83116913e9e2848dc49f4b21ec57c4fa38c22184c5b24f918d663e42656c66d19593e863fe8d1c9f3f10fc4614f9d8eee2ccc2d28b6c9f373c1c5404f9994a6286c5b74f978216192a74ece9d0f053e560eb872c9f2708cc1178b349f2317cc3924f8f9ef22a4a7c6c32509293e2e1dd8f8982160e227c3c4051f0b08641af4f8384e209bc0fa82409f0317e456e4f7f92f633427bec6550cae2b627bdc34107360dd27bcc325074a12527bbc44f06ed3dd62f185369ee7114c2288b6e9ee317e42a84f6f807a114445f85cf1796147a7b6c0ab014e1caa7b5c7530eaa2ae44228aba9c0329347004f6993aa284c5258a8b15f208741d68f569ecf1d4c3aa8af5108a2bda7b2c33b10f13d8e48089389ec311444914f5f926224927aec1d71212250a7adc03d0b92147c00689789eb321ec57d4f57867621e41b18dff0eae1d6406f80d7080a2d946688f558d663d4e27e86249ea324044bf4f4f8eb22cd27a6c72718721acc5b74f4b87520eb45424f49875a0e645404a2987fa28a27a3cafd15e63d1636d8ae49e871c2438580189e83175c2f085749e7f0acc4104f3d93ca2c0c5118a5b14f61c9c39281d103963cee2fb85f116dd3ce679c8a81076e29a279cc3a30742299a79bc807154d3cd60dd81689e670c34188820a9e6309443d04f2f95522af47838b189e5b027c2ee87fb143a0ad2795c5e10bba13a2794c0450082193208cc1bf02313c9e2eb860a9e4b178429f4d178eb6345a791c1150c993c3e71a8f0e9e4310fc2278a9a9c6b230c7838e349e2b3c5478fc80716293c767838f1b99722a9a78cc8290fc13c5e0dd81669e2b3c2c58a4f1399ca3c4640387729e1f2abc63f8a989e1b26ac785c7550ee53c2604d87129e0f113c4614f0580921542781c44f07bd3c062f2885b0e23026c38a470d8e2202743864eff8132025438a4efd837e045a77dc1bf02352e9e5d38b0080af02b402b4ef99df22a041ce8a669df30ec41cd8a689def29cc0788aa09ddb3bb4573866714e93bd67788ab49de704441c44ef18812226a777c33105be0b4c3fa4eed8cbe19e45384eeb93f2197c0104ee580f6059a73dc04500861e82604c7f3143a2092111c207044528b610e8bbe94530cec1d28d68944b10e41cd84949443163c2744a1d8fe60b643fd422385aa088a50cc34108720e6c5c34a15873608d4137804d0cc2350a508c6571aa900864e98020940b272c5024a01938628024fec9eb13f927e64ed89f893eb279c4fa49f393de27ca4d5c9e31355269e4e789a6934b26ec4d249a393be268a4cfc9bf133d26664e38998931b275c4c64a0d88c23022050c9b7014126064db898092fb26d44be403f805a00fa01ac9ad006925be011896e941300c473d49af86023b9202bc02d00ad014e016805280ab00b402a404d814a0132025c0a50095013e052804e809b00dc026404b806e012a027c037009d02864d780a0803300640504017802e028200ac015014100865088020940b28240104a01940200824feca29004127e650c802093eb289401049f3945a00824d5ca210041269e5068020934b27e401049a3943a00824cfc9fd004126665028020931b2854010498193ea00824bec9f30041025e04b8020812b02540104045808a0082021c043004100fe01f8020806b00d4010496f9356008204cc09900410106020802080d725bc035400d92de00324b0c96f12c125364b7894c811b266404649779332260248dc99f123524264cf8908920b267c4824969933e25da489c99f122524064d189009263268c4984911934624424a8c9a71319253e4d3897c928b269c4a8492d934a25a2494c9a5129d249e4d28944923f2694496408d9252023248dc927011901ae48f806a923324640354909923601aa006c90900192416482800c920324040064c7b906231ea717c6631c5d38263d48e08973700e45cd4b9780762e5a6ecc7af1bb1377600c8ddc991f01146474e118ea6384267dc3a719f531e64148c789d030f2c7404e21808a3882736c3cb1cd9383e1dd8e0e9af31eac6bc4c9191d632425dac045176903f601c80fc83af029c0eb41db814e076a0ecc0a703b10c9e054832681ff00e407f40fb807203ea11fc03b047d08f601d823c848300ec120451d807a1472290c03d0a41147e01e851e8bf702ac2fd404d804a0132025c0250095013e012804e9cf70b5473d4ee581623b9269ac7cd1a69322e0198c8a8c1702cc305453f808a14fa29bc0450a6d14ee022853a8a7b011429e4539808a14e2281c0330a05015e01f80568c1b) (ReplayFast.packedGroup 6 0x8ac628505d9546102466486b10d7a1afc53a8ac9077a29444ed8a4f13b2285c44d8d0710322c0466889210b7e0e241c38e0f02061c54352858f0082093c00b505b8d1e41663e58892a0af28b45464c1f8dc6307a82ac5cf0c71414e3718c5ea0a341448268a8ca0a31144229904d142e27645278b03209f0eb419d84091992226c7d88dff1fa20d842d3820f01ae186c6688919120221e449a89290ec2054414f83e4a09b1ad466450178776405a7f4c6df1fd1410649090411665036e06d812ca09714242a550498cd624845998fb3206a189c31284fd09ea334406a8cf6a08f13ec2a7504589f640d431250438cd624845998fb3208640d4313504381b6034c820ccd109e233da81fc94f166540f629687a0a0773da443c8777068e23fa7b4c7590eae33da7a7c61301fd09063ac824084d33da41348f4f1609407669785a30c513d3e5838a8d1e9e28a45644f4f90f6087452789d9142e0cec58183ad1f860fec203836301ae037453a8f4f1186230436b85d11ffe2b9c80e8aa31ebe06ac1bb4fff8ba2183c37288790eb21d5c7ff501d9c1e0eec52889db021619441c4838b0a1211a4115901d1c222bfa7abc82b16013d3e58187bf149e276450b843708a6113c2288aa30776131418b826b04560e34073810b163e2b9c307863b0c7a21e437184dd1e9d09a67b48f57152a2c6c134902d14f940e621f9024a06f3ecc65690358c22184c67b5033862e132a818c921166624944808cd11f6613c2816c0dd07560cec6ac4f6184120ad26ccc4531ec109a654a8269075a2c5c1ca8aab074a2b441c88a61205e2bbc610860f0caa1b6c21b8d99071109a654a82691f6b28a45684269952a08746ff8a9504d22c5c1e489e914be289c19d9031205a3084577868711263ed443c86690ea62b843e58b0ca05f0f24343902f112540b64f48a5f144e40b457786551f6940c654a8269162e101c1e48a6113d2297c513833b0c1e18443098aef0d0e224c816902f15560dd446188c11d5a08b436f8ffea05f383c085864b0c9a0e241c586ff0f2611a400b8258a05b10dc2278f89155509a61348ad107af08746694269843a37fc4f48a5f0cd63e1c2448a27023a087449c845108a63f447f586df16663ecc4908cd1121a3fd42278aab077610dc19d83fb07ae21e426281ff062e09a431284f700990f5e3078aef10e612247c38fd1023a27a452f8a27067624e421b8453089e11441eb8feb15561b7c1dd810b1fea0e3411582029eaf3d5c7b4502b81be035c668891916ca40a64889027845e3f96026826c9b771ac46dd4f579eae3f92812c3fd1dc540863078af09fcb2a5c7f2887b1631407e569843915593f961d68a63145627b47fe4f5790f63d5c7f28a931e92407c81088c2a047042c62d5021875e299c33586d70db62a2408586510c9614243428a870f7a13ec2a5871d0c4a18ac439835b1771407e1d78a670cd60e4421b838901ce042c54490198db635127f2cf57072221ec1ca83ad074a0eac5679019155229ec7f288c2a03b406c12986510dfe3f3262dc68518b53f9652e89e70dae1b6c7f28aed08d211ac0858651175223041c5901b1616096441d801704122c442c687faa037094c29a8fcca03329ec55484371fca405c1c480e70216351457650179f122c7a809c90b124a25e449880fb01ae147c7f8c4fb0c513f9636d8f8915d93d5e43d8fe51eae08748098ff09fd719ac7f581d71e9924e619d866b06c6037406b8f871fa22f5446088c30dc21b7c49c8921166624f46688fb3202b075c2fb872c92730bc417b82fb04d20f9c13581510f9224e4488804ca0270cec5ea87bf20123ff4805c037007609b2804c0a5015209c27f8cff1086e114c2278451043a404c45f8837043a404c45f8a5b144624845548a5b13ca3f447c390092016334457684fd1c25404e55486db15da402e19d836301ba3e2c53d4ff1843a0cec8058653163e1954334866d15be29ec46188c10dae1b8436f864b02162aa47f88bbaa01708744608c21201540460a486a89fe32bb452d8a2301ae037453d8f5f0d0a3fc2807c4fb0f8218944398bb8a0172bb4413833b20160d8a806c2f105f609aa805ca5b144627947da88730c3a1ddc3d187c10f562b7c6218b0aa013296c51189e51f0e401e7d9883916653fd63358ff4a007135c43c4fff920a240449d892502a2401a7abc33b146626f44fd8a930cd63ffc1b18f5710e618743db87769fff19ac4fd89bd14660cec10f82171ffe400c36b86e10dbe22f47f686b11f661aa45998149200f0bdc1f34fed842e3f4419d8ff9200a0d747f650058c4e18ac7d184fd19a1400e51989bd13f619ac10f82171ffe3f4424488c308a611447a68feb03ae037441b900192422ccc6688fb309fa18aa7ffc66b1fa222fc46086e10dbe11447fac921124a2ccc6688fb309e23fe44804fe590f63f947fa8acf147e281c4e48ffd8cd60cec10e87bf1f5e3d5a7fdc66b1f0e3f444e48a07147e0cec4608e3708a224844928b33127a33447d984f11ff22404107836301ba29b40eb810b0e5a192c2f9868515853fe630980d70c4d13c630884f10c493fde0a483e09feb0ff46ff821d1fc93fce19d836101ae288c52d8f5f86ee3abc7af80fc9fe33e5c5544fef945e27dc7f6c3e117a20f7a7f5c93d127e24847d98fe9986e1c927f3c0dd1ab1)) (q (ReplayFast.packedGroup 6 0x421c49c8451087e420c48d8fb312864212001c33b04d2001400188c3117e114c228816d146626f44fd8a930d6e20dc59989371f663f241d78ea69f9322fc7838a811466230c228845313f620dc48d89430cd610fc542843714ce075c1dd8f891512183c45f88311186114c7f588789d4f101419d8dff1f920b0c1f2416da05a05b264ac4071d4d05b645f88c3087e114422984371e0e0cec35b816d13ca288c52d8aa914f6405c41b8b331f663254202821915da183c1b280d71b3218ea7f5c6390e5613742fc8f6e82db230c21f845108a610dc78383ad0cd63ec45eb8f6d1fd627fc837816c80071ac419d86d70dc21b7c0018a33137a27ec54986a90292401c53383af01ba0d842028fb32106423a803c9fb137a28cc36f86e1200e423e460908987ce0f8416282f71f662cca803c44f21122a02001d02d00053fee45e908310ce3fce2d38b6c9fdb3e1c7d947c99666251414f471b8216192c34280571ff5000e38d871d0db61b5c19d80031fda029452d8a37145e291c1d6844f06ee30ac073823514a6316c3e486509fdb1b6c36f86e11fda27945118aa9089e0e545a48ff3080a401a7f6c6df06760eb47d88bd71f663fb480ac44f13fe420a001c71b0e3a1b6c36b86b1202a000c0528a2f148e042c32586510d0a1f262848a430f92154280ac33b14f62bb408586a90c96052473f868500ae32547fd8d63159d3fee08583bb027a12c47c44c95886e10fc7c483bb159d000e35986b70e361b6c36f86e10dae0cec1d68fb117ae3ecc6688935192a24e401e800313ee283c0a8810b07c2192c1fe86851ff5325621b843f210605b650389f71f16283a002c3d5000a32547838f2f150228dc335816d1fdd325619d86e10dbe1b6c64a8a33137a27ec5498a810cd63d242278b491ff23d7c6158eaf01ba32b4599836303ea40d264ad02d19293cf614f83e6992b325405580a714b619ac3964c958db61b7c37086d71e7a27945118aa915da113c1ca8b491fe60ff42038405106220e458589211e7624f40eb872d0ca619a464a86489e7b0cec33590871e7a3fb649c803900760df44ff493987ae24e279ec3ad17ae1b7c370844f08a210fc4ff892120c624f480a4005867600147f688c308a611440b68a33137a27ec54983af0cd603747e883610e4a101479d416d8756230c228845302da3e1c336811d1e794236107836282db19b44aa8fe902d93fb619d86e10dbe40b451989bd13f62a4c1d7866b01ba18ac7e8836106c60ff4202908d1fda2302846c6df0dc2114445e908312423cec5b689590b4a0c9c4364cd78676101c66b416d81ba19b41d5833b1f622f5c1b1820f208600e401b8128800b001454a8a33146a26fc4fd8a930cd6423446188bf08a6114421f8827197220dc0b68a90a11b299c4fd8a330dae1b8436f86db1512042c32586510d0a14245439089118219ac2fc87c310722484845c90d00961542844c6db151210dc21f8f8b1509001600288c3087e10dc80b8f6d117e209c461843f08a2114c7f78b1713ce29745118cb9106e2c440b6c921127a0cec39381d702d6101c0b68b4f07ca41ce14a87f49fdf230c21f8453075a3ec48438bd70e4e1c947cac1d7127e17dc5b64061914e1aa2002c6d704d2099c03088c112aa0012030c6d704ce01844aac0ab014e1cb2133c6530cd6422c58f4005904e1b6c36b833b000a101c84383df07c22c5c53d8aed052a052408586a90d5e194445586c909ce176c3fa8592800b1b7c370833b000a29ec4fb8ff912720ff47f740058db61b7c370833b1f2a0ff41d28495092e0f7c1f08319063e1c8c7fc81511276255448d8dff007a001401b803b141e099c14f85511a2e41ca7cac6db1f2a2bb450789389f2b1b7c37086d70216192c32886850a123fec5118adf107217e44908f949ff724e401b8a0b0f923dc249cc3ad043a24e2030cffb00c1405e3358acf202e29ea7fdc6db210e29ec7fd8aeca10f0eb47e84ffb886e3e241c883bb1ff5018636d908700c201a48448aed1642283c1d69062a1131b5c84686d71f62288c53d810b0c961a1421f84510dbe1b84490893d03ae1cb484483ad0bf22b7a844c06900c2418a843c43f08a21b6c36f86e121122bb459089d1141e421a844c6d721124236329866b2117192c0858a7aa113422401580270c55422621f84510dbe1b8484483911ff60eec4fb90869f2b24f47ca4ffb917a10fc36f86e10dae3fec5675089886e42247c489f6a11310fc22886df0dc2421e490893d210b075c79d872ca107114c2288b329eef0d047bb508181ce192a817c4f70aa509a68178af3209a09a20d1c1a3017e054283fc1ad0db22cca83ec7530f561dda83dc017133d41e600b89f49927324c4e050778c7e18e406180faa0eb02dc30b863a98c3009c0128c61025141ce5059023143541c60858142a0c710fc228845320c541be01e80391446197c31f506d9bfe3e1c835c20f16bd41a630b80bf0c75418e7c38b6d16661b7c831506792760542832cf8716d9418e49f8b33186e075c395502f84d240bc830d04d160d41760eb8e1ca05f09a4817904d0fbb0cec204889b07be23043fe87dd052a209c3fa8b008fbf1f7c14f505781be0d92828c6871f2d3f2619d8fd11f920d82817c269086e114c2278451087e41448268a51151a2a8c5649057075629d4817905ca0bf) (q (ReplayFast.packedGroup 6 0x1b94371871b118220e4599860f1fa22db427b8dbd0b4e3f02843c58d0b0e181a842c3ad1f0e1f144f48a5f144e1c64024867b19ae3f247e388c11072419606e8bf70342246c4a181da9f9330dc2e685509f8f22f47b985f510ce16947e3463595c22c5c4f48a5f144e122402b833b0e32230c78388bf08a611445558827106220dc48d8b331266250c0ff8a7d03d20eec31a8aef0d0223ea31acb0d14be289c5708b170cc6183c842887883ff1f141d6833b009219ec66b906503b617d409590870aa23f2431a820f10f207fc13642419ffa090486d901d21570eb41d28acea03b40b487186d7203a2304413883121c229b45658ac50d1614b43d0864f0456042c855501da05a438c46086e30dca40b48718541105620e419d8bd51f1e1f148708a3f140e4072871c6d7087e3c845678a6d075a1f143458fb102da3e5c562416d887e281c51f89c902d943861fe8f8ca1b71b5c4758b17075a1f1486d8c271182209c415883110722c348708a7d0d16438c577852d0f42193c115810b18562aaa871c9e914be289c2a086e5203b2494488804d1666251449b8fb1075a0cec3078fd10cb224e443c8b6d203a0cec1ae80d704da05440ff8f3ca1c30eb486fc33b1fcd437606e8628a1b71b5c2278aab21b629f434590dd1f2e2bba86ecfb10f8a0eb438dc9e914be289c0b6c7190dc60cec7e886590e363fe40b650db917a11442298fb10f8a0eb44f48a5f144e0cec38c8cd721b62c3486e871b1216266c37386671961437661b85cd10de1e2c1308d6ea1b70eb466b88bd1f621f144f48a5f144e1b5c86e871b1ee6436c33390df10ce169469c50df8b3a34e286ec6d70dc6436e57790d78cfa2d02120c24111853e3e56783fd1f1d090621f8451089e114c2a0833b117e436c5678f4b139228fc50387c5106220dc841892512222f647d8821d1f86101c7b990d7101e01343ba824104d9436e45f8451089e114c21b854111d6289c52f8b1715560eb43e28831106e420c492891117b2436453e804d03d20eec7c1831709860fec7e150d98f8a0eb44f48a5f144e0cec83290d7843a203c1b1877501a23da232ec65d0a2643563c188730c71434e41c88c0a1a31ae44098898a19f102c866c8151135432e205889aa1930ec40ea849aa11319ac1a083771ebe184c05b80bf2112189a863c6851f2d43164088868a187084482150c18ebe08bc3c250bf89ca16ac2804ffd800641840018b1b10f63ff285ec80f102242ee4888918a17310ec21e8b349ffb000c54b8a63145627b45838b19075a3ff285bc72503421cb285ac5f70b4a219a859c7611201401e28590969c47074c0be87268fbb1d4c5874269a00e0762001c7dd000609a47118b05216310247244e23951a0f544748ac907fa0e9471150af8c1e370a3eed04d0fb9425e30a8638a11f02ac79d481988123324758889b0d72206466847dd80061f747dac87b15291f76001826910f61f747da4fed8c1e18e23eec48913d2297c51387dd0dae1b8436f86db15de40b453e90970d0e2aac3248395169220e44188f871fa22ccc5868f3b1f66405c296872d0cd22b823eec48913d2297c51388c31e0e22fc21b845308a22aac3ee8827106e20c448d8b0d128642bc57086691fda29f47c4908f15dd42be53089eb0f961e5c3cc85270a56094c12a89fd1f9a04341c450ad92e61472855cc2b153542a681a8878a14f137428f508f8bf21cac84781d6a14b1fcc851c8ab0d493fb61d588bf106e420c7f68d6ca1431a0c5a050658756335c832509f887e42761fe8f78a1371754304509981720f9a84bc6d70db6414457750638bb6164a827d0630d491f761de88e91555000e00187dd209a2c0a3eec003212e285c4ec8a4f151a1f742298451209d425e8268002a12b24a414f50938eaa2c427cac7270e4a06747ca50918cba423e2fc8d6b02f21caa843c04917ee04ac06880fea10b114c2288925179224c483b850909ba1e5c28f85410fb141be1158c62a0c706ec356501783ae401e48d89429ff71cac2cf87269fdf09543d04feb81ce04a27e4c0eb19ee185443c84dd0c713a9e12783869b33173c2a54c95807a00dc7b88a0a85ef08d4615400586763252001c33b00062c145468b03075a001478388c3117e10dc2298451087e2b2441b88311fce2a8c19d8a7507763e245278a1716422b9c30786390c7621e426e9012800b2a341d6833b1fce09a45798a750dae2a341d68a4f13b2285c19d82f7210e3ec400287c5043a0d8c06b861b0c4621e43bc8bd18eb21d5c2d38b5e92730cec1b083e107be035c0d38bd08e37420c7fd859f16d90bde3298b210cde2b647cb8aa3169220c45a08afe800b29d436b8a8d075a293c4ec8a170676421c7d88ff9000a2b2417b88c1184e209c4158839160224e40d386e503560f9c5738377052a2a8c3fa871b115639fc3544939a0822ccc48d8937132e054437383e70c1e080443c42f794ea293c4ec8a17086e113c55183bb02da1b8c7c48ae682db1144227845321063664820892512362db40058bc9132e1b9c307863d10f218943af84f70a3d00167fc8fb1210e0cec21f83fd19a6230461383df07c2083c17b81a72081000e0018005151640b4461816d0d6e1acc4ea8a1314962be41d6866b20c505b657c866b1eda3fba002c6e10dbe27545098a4b15162be4335902d1f62) (ReplayFast.packedGroup 6 0x442e4728c2ea21306dc08a51078b9a44160d68b32a2070ddc17c8378a2031854285863ca1ff09341e0828ea1fb034487dc33f06c12da63ad8b68a1f3005c00c8040a1ef07a40a34e1f875a3f0a4ebc6c5149a275c70f50f583d20eec0a350d98dda4362879c92f127e03fc0ed8126a1e30f7c876c1f705860a7a873c51f0c791f2685887c8a10f02ac05487bb210d427e06e8128a10f203443850858bea219a805c6b119913ed626e8b649e9f19647f647c982da1f247da49eb874e32823e4c16d1ffa1f244f58f4e97ef174c30349eb8dae0cec244887b17ee08744f58aef0c92402c8738a7ca01723b40f483c90e961d3c44985b30ab217543034f878aaa138c28049eb91da12245fb821d14c227a44f58a5f144e1b5c37286e315f63e1c1d58a7d03d21d2c36386c300fe0afc842900b0f7643b27c3c7bb13d2297c5138f87210b2ccc84190d2a02b415c5994bf794be289c38c86530d1a19fc3448a7d15de2b8437286e3205a246c4a180dd07563f440ed8bf69f371eec33d4f6f8d8a275a3e4c16d0f923d3e43d909f15a13cf627385db0a6d26f63a587510bae181a3e4c16d1ffa21ec53089eb11da0f544618f07117e32e421b8aab104e20c458983bd161a0e1c12a8eef099613140f3843305ae2dd233dc21d19bd07fe45f8cb910622c220b6c16d146627ec54981ff150a10fc461902d1182309c415863587fa0cec66983df07c2085c10f81a70f9107fe0b68a93137e28d454a8ffd11d607fc54386350dae13ec67f8a91210e2a2a31aca93150e015c24489fb14661c647cd83690c6a2a2480e8a670cf60ebc66b88c3117e40b422988371242249449e893103b613ec06e81271e9e18a231aca93150e198c45f882710622a3c85790e283ff05b454a8ffd11d62a4c38c83d503fe1b5c31a8a890cfa4364545471b930a17ea31ac9fb137a28cc19d86e50dc6183c32c8879205a2ccc4a88f6901ae3fe431484fd0eda402c36041ff9ffa07fc5448f9b117e19f44df8a35104e20c4547852d0f42095412986490df21bd47e641ff8a8228cc19d860f0cb207fa120c0cf0c5107fe43c87530eae18e446184531edd05b67fe8f3d02da3cf402b81ff06763ff42448241162e2b8431a83ad0dae421453e871b03d22bbc340901d0e961d3c55585b3089e0ddc30380e70baa193a120cffd0482405456f87c7043a43c45888755177143c652e89e70dae421c57c50ef90be09aa7c3cf871fa243b67c78b6ca10f1b1484386a50e9a161c0f38bf1169e22e286dc7ff10cd421e84386a4a02b0eb43e2900921b61f1480a50eb806e00ec10e826ca02b0eb43379014a1b70cec5ea8a0b043a3e3c1b18fad21b621e2874c0ab015221ba872c0af01662df43a6502d88a2434a804c21d2011405610e8fc309f6403c1fd8fc10d621ff445c42419ffa090480a8aed043a015c19d8ffd07aa3cbc80e90e8a02b3ff41208adf0cae183c45f882710622c2c6e190e28483230c45f88370482015c7d883ad06762f543e28fd1043a40b47c7900916da3dcc80a89f7203a283a120c3ad117e20dc41888c308a2114c78387c50676183c32c82411a8a18e401c850b043a40b48049012a0af3da443c472fa0ae02bc059872f0ea1436e3ab87591ffd40760f486811ac93cf67fe8f3d2156407485590e521b62b3a872d0ab21b61f144e48a3f140e3ec446188bf106e3f0c2038f8f1ee53cf60ff833b1ffa3cf48728b170dae2be4362821d21d61a2c87450eb843a1d2c0f490e994f6439e1d58d6ea1cb0eb47d8833b17aa1f142a08fd1043a3e3c804836316da03747d6890f10f201343ab875904da00ec7ff50d999221b1483286a903c2059c0658c32a0af02bc059874ea06700f401c863c9f0720ac4604f3d8a8207fc7fe8f3d144e297c58b83ad0f8a230c78388bf086e114c2288aab106220dc4928b3312222f6486c8a7d009a07a41dd90331f053cf67fe83d5205a3cf453d81e920ad419636286ed0e95415e52e89e7118622fc65c8f2f086e209c58883bb098e132c2158b7506023bba81dc5fb00d6262a805c33b080e415a7ffc33b1f0e3f441b18fc796ce33427c7c4fd101e3f0279ec33b075a1f145ea88c3117e20dc10e900906c63eb406b900b2076420a120c8c308a2114c783860f0cb221e431c84dd0a3e3dbc4bc80a5015225347c141ff9ffa090479e816da15607fc7e38f8f0dae0cec38c87c51f0e05b48708c27118228fc5038ac314da20e47ff8ac50d02241c0d583771f2e2a6a7ffca07147e0cec5ea86630dca2ccc3078fd116da13dc31480d71ffd05b636b843f1e4229b40b68ac51f931a047cb4fc7a1563f1c7c7cacf087e3e3a7e3c33b0e323e1c5ea8cd71f8e309c46090e1107228fc5038ac30cf641927e3c7c5087e28fc5038ac3009219ec7e48fc683ff42ac38c83d521b62b3c4e58a41147e281c56181ff14da230c78388bf1e1e10dc2298451104e20c441b8acb123624cc871850921ca2b14340810b071e095432586f9203543963319076a1c71f643cb50db887e43820ffcf9f139228fc5038ac311863c1c45f845308a220dc841891b1266250c0ff4f3d80ae0cec24488eb144e297c58b8ae1075a3e1c31a908514fa07a438d8aef0d023594555844f06ee30ac5a4822d184e06ac17d882b011a3d7c4ab80bf1e791c6e1d68f870f8a2b844f48a5f144e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f20b6c25f02da27ba8fec44f136a26b40118c211d5623046139088a153004c008800f13ea27bc06e83a3089e0d044da89ad00460d8c78388c1184e0ddc1ba81f503563abc0748b331ed242a28fdc00f0022004c00291f590f627f28a7c3c921ed00164e3845b138600148a751eb8d7a2262002c9ef23d6102422789b5135a33244608f07184e001449c50f7805e00b487b51eb805e00b41c88397073226ec4f3868d21ed453e4e3904d13b5116e0098011001e47ac8fd800f0022004c8fe89fd23d61b5c22d89c311a623944ed91af0e0e1c0438289d31df602848a791f489a7134c2bd514f805e00b40098011001e47fc25d84b5027a453a8ffc6b507e20ac466289e2a3eb003c008801323ea27f28fec45b23d6237c0098011001e47f28b8c8df22e147f646991fb88de11c48aed15d014147ae22d91eaa3f312a43a551ed81f218ea8f5c011001e004c46c88d108ce239446f89c713b6460e82689fca3031ad46c4445b80260044007918308e2027422d802122161c2c4ed88d511be27f48c0898d0026004400786b5199226647dac1631f6a1aba8c0c01300ee47aa22dc9c3230647b422d515f82c61aa27dac7f107f125ae027812888b7004c008800f22be27d4238896b1376116c8c088d488b707743168399067211c445d802f005a004c008800f11ca237c46489db1dd627f422d863b0c72039c07b813d03860f144cf8fb5133247de0b1898c9f6b26d44d68023081237fc43c8819041e3ed222dc1dd07320ce40cc84890026004400786d9131a116c07381c302c647d682689c688b726d44d680232206116c1bb496b80260044007915f13ea0e6419c8471033222ec24489b5135a008c33380f122060ddc8fa88d511ca237c4ed89fd1a861b6422dc91b124225ac40c845aa3eb1b5c773515f88e2004c008800f11c6457a8f6c9c3104e460c0cc918108e202740098011001e235446f89fd23ea47b44d151f5802601dc42291eb93c6164c8f551ed8f4a21dc4d680130022008c00788e511be238c4ed89fd13ea20341cc8d8910ce1aec88b88691d16423a8e5c3391c19460e4e1918308de2144009884d00ee027c2c989e323960ce4009800f002238344d151cba3da004c008800f0c1e472a8f6c0130022003c8f65183814217942ef884b230546a6019802d0026004400787a30f5e46a28f9c46723e3108c1f8518393c6004c008800f2306237c4fe91eba3d633128c1c073001e460a8f7c46711a9460e46a918308ce059a8f6c8d511be27f46c491eb8026004400786b10d4a26328c1c0130022003c8c151e9860e0cc27eac43d1fa94616073810b23093aae2298eaaa3cf0ebc65051e591be323a62ec83718b9478e41b86e311894786017802d03d21a2c09f51df8cb234ba8eec8dd11a1476e18e8eaf10dd47662ce859f1a71475e8ea849702f205d469751d582fe05ec69751d38d0a192a8e8c22b00ea00b401882e9046208ec19989bf13be1f3c14651cf90de124439651cd906e1b7c45f51cba28a00828e4c31d1d5e21a260ec6e31839471e4da80230c1e03c46a183772206444c31e51c5865a0c525fbc1e90e961d343458bf6a387214405051c18bf21cb28dfc24908d20e328dec681237730cc4c651b98fde0fd28dbceaf166546d610f840f06bd46ce22a8eaf118146c615887f4a35f003c0088013131946b66138906824b0714073802f005a194c092813f137546ae2228374a35315c44d3515fa2be23528cdd19b1131469e1c889b5135a004c0088023001e0f144d2911701ba33441b18217234b3e8c8d1c87923431db4314519f9f8208748cec62306c536d63df8db4a33721e43b48624a3330d8c3b8862a9b6b08746da519783d2132a8cac52d13bd464e3df821d0ee9464637e80a0a28745048a181eea31f45bc010518d9186309c49c518b81ce46260e2813ca30f071424b51859a8e274a8c1c6af131946060098011001e457a8b6c21d136a26b40118f8f22da2ee28bfc7570eb22d928bec075005a00c4147829306060cca8bdc6130c222d728bcc6d71b5a27ba8bbc32504d545d611a826aa2e720c4434517191a61c2c384846f014145be017802d20e145b63ab916b8eb22d7a512c325144945a63e589dea2cf443c4d151658a26360a8b1c60f22c3196c6a1509b806600b403b8573213615da8afc70713194576382898ca2b71f2c29b515988ce238c46a515783721aba8aacff9043e085c8a9c0df22a313f427a8b5ea29f26948a6c6552297183c6a15149805e00b40ee81070279451e0dc8480a28b1c044c65143836623528a0c1b503dd44fe10f8db49c4b144c712513d8a32146c59a513b891a049a89cc15d0d5944de36b8638a26b183c32d90dca267138c29f513187e60b5c1fc512f835e1d22896c2f303f60a72895c3250f8a21ba894c7bb1e15449e1bb910308862482892c89b1132105c20a859f2075448e3ba912190ea0d7a88fc1b503d5447623b83f0a237294400b801513f1446635486af032a16b403f4b5d842e2d7288bc419219944563ac833d10f1443e3a987a51062443c3c15113807a4452887c831117e1734889803d1182443c0d687a50ea6203487488671242242c4c289790ee61734268859d0a3a1b6c2fd511596da441a889c8310f4a1d4c40688670a861dca888c17f05922db2887c2f918a14436384884f11b1) (ReplayFast.packedGroup 6 0x26623b3c005091a26ec3168dd3079a004c008800f13ea1edc32c89c3067200144e58393136a26b4011876706be0d8c669840f0822035c5e884fd09ea247448c895712021d643ba920f09f6273a907c75913860ce400289cb072601d401680310ffe483c2f491db0542080c115823913be1f3c3cc828d060e0cca907c033005a004c008800f0ade15dc28487cf134608e47084bd1936a26b40118d390ef22f443bb476793860ce4307876710f14836484898f0d811d9e10b821f000a272c4e183930cb2097c307848d067226d44d68033005a004c0088023001e1db43a987570ed61d9c31489df01be035c67b8b65121e334402591d90aa6269c3e785730a1218f431c91c910ce06ac2e88b329ba700bc016800f0286051c0d8811a891b270c19c800513960e4c0098011001e12348b489fc8dd7440467b448d800a272c4e18393002600440078dd313ea1bac4ed920d01ba19cc9078437088a12344f7812711ba03c46178020a41f270c19c80dd000a272c1c980130022003c6e989f50dd6276c1b1821d137e19cc08e83cf005a00c41bb837501ce03c41158021051e0a243d183170936048c4c686ed1866194433e8509208e273a8d6d1ad1185483619c8ca0a41733dc8835209888a2f9a901c5d901411bae0098011001e374c4fa89c3000a04741e7833913960e4c01680310cf207543758375093608ac18b8289133e098c4cbc0dd02591bae00289cb138611044da89ad0886004c008800f1ba627d49048d4d0cf2075439685c51236265c22292030dd5482600780110026270c00289cb0872266422289ef0886110421b8339072626d44d6802300ee1ac49018ca10d661adc01083fb081e26345b6870107e22ccc35288d90b7e3682903c339072645a2902c0051396270c03980130022003c21b8439088a26644f788db11a6235438087090e1630c679a8c310141480e4e180f10cc200144e581d50726371a8fdc40f2225478609381c50e9545a62098ca09ba700144e5800f0022004c43d89fd0826270c19c83931941116e3388dd2800b004c008800f000a279c8fa800513ce116c4dd8d890d6a276c8a7c68d229d426e347914f213633c6887916888b7270c008800f002600144f3845b13de443c4ef8cf11776267a678c397067200b401883c70f9a0a3c115880d11321ad44ed88ed112619fc67889d29777037410e8bbaa38f095c3d04f0d8026004400789e302db201c78640d984322db2002c9c3000a004c008800f01b205b44cf51b78d6222725b3cc370bf505b61ea816d16ce258c10e87bf07320ce4244836306be05ec20e82c905a209c47e084fb234f243406e804c96cf08743df8399067226b4011836306be469c5b39192a34f05ec24489b5135a008c168841d12ce24742d2877716cf1d643ab8b6685ff115c1bb81ab118505b66c48399043a0ce43df835f112e467a06cc16d05fe47ec4e1845b13de05b417f80d90732194c8e389cf04be0ce44da89ad005e00b401187bd222e1af435f84fb234e2db48db890f1376012c0f486810aa604f44e98c3701ce38a48818b3281b3471c4e780130022003c8fe80d9134946de4da89ad00461af406e836309f6334410b8fa30c51036619c8399240203644da89ad0046445c35e8ca116da225c8f08837236d480622b80ed06ed47fe27c859f0a9547863e189b5135a008c45f88c110ce06b422a85ef0bea2dba8e3c0130022003c8fd91c723fa26948f091678f9e459a8f0c033005a004c008800f0ae614248f080210a5a459a8f0c60f23c2199c31e51fd878a43da8f0c0e701e247844dd51c787320ce40098011001e194c345867d134a274c65086bd0d7e10648e351fb8d6a276a17fcd8902db097c4e1800508b627bc0098011001e27f40b689a5001e004400989fd08460e6419c83d509121edc8fd89db0cf20e6419c89b5004603746508363059a42a417f86b70d663e8217fcead059a3fa417f890d12c647f40e8841ca3fb1cb409685f9009d0bfe4da89ad00463e8c49081f503ee11547458eaf05fd47ee0078011002627f424489b5135a008c475867301ba32841b18f6f059a085c45c87fd215221cc3088613206a33043b98901121e13f448c804f02ee04b2854c0dd0ce626d40118cb30c5205fc2d18fa1883a24244b24c6d8eda21e20b6c0130022003c1e2845b13de05b44ed80050846270c1cc833910fe26d403a8073005e00b40118031215204f40a181c503ba194c6368317095a0cb41f983f1056e02840b485bf0b1a1edc8fd828f1f42268c3e98753106231443c1868513a61b6c28c8b9b1a893e863e78847139e3e843f951fb862e00cc01680130022003c13c825d108e1fcc3fe88710bd217e44d3852b0ae131b6008800f13b6001421189c300ea01cc016807700620a24149822b06ea10dc1f983f102d20c2415b80a104ba16343e788470f26273c3068c6d0bcd42a61e2816d13b6001421189c307320ce403a8073006600b40098011001e00c4073837706f210dc11583f307e20a240db8301023605a415b80a10dfe163435286b10cd642a40e281350e5a17a42fc89a70a5215ba854c423114e131a0b6c005084600bc016800f11d607a487b84c7027a1a04232811a800b270c22d89ef005e00b40098011001e271c1a0844f000a47ec4fa90a9073226ec8fe89db03d205b44df83c51b4a)) (q (ReplayFast.packedGroup 6 0x8c1b091451a5d411606b80c49ba710441b0817d238118160e281ef036606bc6e9454d8822074c24b426584ca001403a807307aa10b44e583fd138610e409289d3091a48744dd426581b2276c0098011001e099443d918284cb00144e589c307260ff46ff812513a610e461581f50456486419c8bd101b2276c32a860f136a26b401680130022008c007803113ea1a4424a8317058e3a2c1308ff5137e1b6414686390f9e146c4d14125800a272c4e18125138e10e41fe8cbb038a4112092c0130022003c13291f7000a272c4e18393067212344dd80d904ca04240098011001e42ec343865313b62f4434289cf033218b4017802d0c0a10dc0e081b306ee0dd409e83cd04be263435486b11ff20494207854c8c0b099404d80051396270c03a801107f20fcc15b83fb2352111430289eea353001424680d904ca272c4e183930672276c1b080d706be066431689b50046374c1bb8495038a03f416381251f6624ba302c005091a26ec06c82650212272c4e183930672004c008800f21761a1c4fa89db17a2027403b86850c0a273c0cc870b11b2070c4138845038a268c29c91a90bf2374c24e8e6123b6488a6e9c0051396270c1c980130022003c24b8cbb07f6374a85dc005091a26ec06c8265021201cc016802f027e45043254265800a272c4e1826513de111406c807303de12344dd8339072600bc016837701ce04fc00289cb1386111406c89db0c5a12341c98ead1182309c85d80051396270c1c983391d5e111406c89db091a26d44d680231ebe2ccc06b8fb3081e0d828a2c40f1f6542ee3168339136a26b43298ff91d5a23046138f5e84cb004c008800f228a09924b4c3f31227236c21a45f38c8e15ba132d21b000a036403981ef240a0fec908921f000a272c208840f091a26ec06c89db13860ce41c989b5005e00b4011887f0cd6244c1bb837501ce099409f813d0d0a0f344e7825f0ca2142427d854b0a9e17cc85d804a922721fc31680d913b612344dd89c3067200144e58393005e00b4335837706ea126c07381cd027e04f434283cd139e097c2a6861301ae3fc22a6c9b5135a008c07e892f12663ecc5b6891312d217cc7c884f709e2012c67b854d0472173429052059386486c00280d900e607bc4ed833913960e4c4d680130022008c0079045086e1104221920511b227d441391c313461edc1af8e6117a2488c434886f059e423a911c66b136a26b4011849106463cec7fa87530e5648862e68782a08b18b406c89db091a270c19c800513960e4c4da802306ee0d7c1b08497092a049416380b7039a3ecc49780fc824b03644ed80051396270c1c98497039a18b424689bb067226b4017802d0046039c092813f0d0a273c7fc80fd125e0d7c1ba81f52089486e00280d913b6272c0098011001e27f48dec6b5194526de19c839306ed036603a8073000a26dc21a91bd13de003c009801101b2008437b848d13764884908921aa387213c8e15211800a272c4e18075002600440078437087226641f8921111b14886340802f005a077c084813ea437003c009801101b2008400289cb091a26ec34089c306720e4c4c68da5186546f600289cb001e004400989b713fa104c24689bb01b2008434089c306720e4c017802d088a0ddc073921a936f00144e589c3136e27bc2228339072636948de521f90f6279a901c3090fe946f624689bb001e004c00880d9237a00827e7cbd9047d30c61898484936f12344dd800f0026004406c80210d021bdc46e88d111aa30c41898fcf136e04cc08492030e9d26de34089b7005e00b409f864f03be2ea27e7c9c3091a26ec0078013002203640108681067200144e58393005e00b46d2814281b3036443d8fce986300144e589c300e6004c008800f086e10e446a88d313321bec37e86f118612de61588b789f9f03647e789ef11c2001403a80730026004400789fd086a487c00289cb138601cc0098011001e10dc21c899911aa0fcc3788f34a43f00144e5841301b23f3c4f788e1001e12344dd862d0d1a270c1c9802f005a125c0e2813f1df6328c358874a9f9f004c008800f091a26ec06c868d000a01d40398fcf13fa10d424689bb138600144e58445082648761c9802f005a483c90dd187027d3f3e43d80d89283110411883748ecf104c24a450b856e0fda06cc9c30e3212344dd8339000a272c1c980130022003c4fa87670d16273c2858bd124323f3c2208e8b0936076449f89411222036290cc3390726110c835c0f906ed3f3e0098011001e27d432c848d13761d9c345850b139e183c4da89ad1f9e2ccc28786390b8a3732817c21920d53f3e00289cb13860e4c19c80130022003c4fa8659091a26ec3b3868b0a162f444e7860f136a26b401180d9121a2444490850f0c7218f42e280f70a9613dc276891919ee103c109835e97a310447e740d98cb2183c4da802301b2103c5b684f70c52035c1ae8bd08a171f0c4e740d98cb20d841af80d7136a26b401180d919ee083c109804b205d03664da802309da142c69c854b0a9e167c06c804aa42f26b4011837303ea1baa132c317045600b401887a304ca0a344df52158dc6143c31c502f96da47648175213838a04fa65dc393087232ea908c30d0142212c15b520f938618b419c800513960e4c0098011001e039c08d81b706ee06f421c8dd387e6) (ReplayFast.packedGroup 6 0x362926c6b51c25492e77e88d4a4930c7484748e98026004400788e911c627f4922d10f13dd48fe002868722dd48b60028461138e276c91f8ffca29f00141c480e70216274c3078db0983700440078013072248b44f38005183627bc8a78a0508da238c1c49249134a0eac4df9245037e2352924c00507220044009800f229e2814236838711c6452492288d3238700448e1918aa48f0014236838911c601d4449813511a647a42655245800a0e440088013001e453c502846d070e238c12488d511a648f62f280a0a29f0044007801307220e941d389bf137648f48c188931d0221ec3468687139e27f44ed89d309f6426e35a8d3898370e4491689e7000a01cc017802d0062426c60d89cb074a0e9c4df89bb247a0a3c1c2813d028606cc34681ee9837426c008800f002648b44f3800500e61184234846b138e059c050887b13fa10246648d070d621ad44d589db1836263284dc011001e004c91689e7248a267c1d283ab043a28144dd91f5229e276c84d86b5201e273a922c005245a279c1c880130022003c71f89a3221e47d2603c02d00620a3c115800522fa3144603523d8026003c00890ff13461f444e7922f9bb247d287fc005005a00c43e690fea45b48bc91689db075e48f44dd52438712001291ec3910022003c00983ad137e00144da89ad004648fc71f923d134621d443b833f067a0d341a787a7176e1ddc31385a709ea490635b89011022246291fc005229201cc0098011001e10dc236846108d227bc0b380a118422304010898d0216302c1c589e3049a20ec4d1523d800a004c008800f1c7e0e244d1810b0ea6274c91dc60f10f148e635a889ca467042c340864ca3130014017802d086e0e148c48498a45b0e4400280130022003c91689df246638fc91c5233a4660e4400280130022003c21b846d08d211ac4f780a11182209c91b824d24730eb44cf5237800a0e2c3d080e70a1214d44e992358c1e18f2919c391000a01d4016803113960ecc4df9231849a38fc90e8288a45b48b4917c3a9139548b643f8391002600440078daf075e26926d7c005005a407487b868b1b5d48ae34590f6a4531d743af8900a44f1a94912c5e50fe5488e425870511b1487e0cf81a1118548761828332a42f0eec909c10b1899484608586811865483e23b88d8a3fb11f423f80a0a3f70e3c1dd8116a3a3026c08b51a9861e09628c8c135022e19fc0f6518b862209628c1c8e322f945161dd81e90985450e115838ea1770cfc43c4d159396004c008800f133e21fc002822b217610dc68a50bb800a0e1c1c78efb82160f4a68ac477138e0ff468a8cd29b5f273c017802d13a61a5c348860f0a2607a46d7863c9dd707843a44c0788da27ba5adc6530026004400789d31dd6199c8fe89ba9387251c11e494185f225024b4c1fd03ea0d7a4aecb5b04792506176849492270d143c6c61310f118165ec895c84cb13ec66088730c510496432849c81b31bec8c84005824a274c06c89db04ca27bc00289cb180e270a26bc33907263102246c32506e717e44374265800a03640078013002209944cc837309ae12344dd802f005a181409f888b027918161b9800f024a274c002807500e6046c77d81bd241e244c46a44d780ea01cc0f781b3035e25a48a14373801e004c0088265000a272c06c89db13ea270c09289d30cbe0e4c3c6860512820ce44da89ad0046183c5e8837306f2351431e91a920fe42ec8c180d71a72485c27b91fb06bd0dce09289d30c1e003c009801104ca266400289cb01b2276c4fa89c30cbe0e4c3c68605086e250490c848d13760ce44da89ad00e600bc016802301ce03dc1b9813f09ae07140f781af1c3a1c9c1f98b3307f645147d946059386036424689bb067200144e5839300e600bc016837701ce181409f4941938612344dd8339000a272c1c9802f005a110474591030936039c909478d938604944e980d913b6004c008800f13ea00144e58393091a26ec19c878d04be0f348c58941000a272c4e18393067204944e980d913b6197c7c28bd12432003c009801104ca26644da89ad00462ccc7fa8fb316da001c11691d906ea0de426b8724a317183c32f802f005a1b6470e918b1a8d3e162078f848f1b049406c8691138600144e5839306721e3422091d106e91e364df80051396270c1c98339024a274c06c89db0026004400789f517a21a4490c8265133201d401680310f1a0ddc1ba80f7045647dc90881f504720d7c4ef83fb0f9e0a344d78333243711e41f852118c1e197c4da89ad00463fd436c8639227a481628a8cf9047d47de207835f23b70b1c24a478d824a03643488541000a272c4e183930672274c4ed80130022003c4fa865f0c1e48641328999136a26b40118437235203dc1b984d70c7214243c689a3227a183c8e0c75f10f11e36019802d0026004403b800f0f9e15c44c6878d0e0e1c148e180a10f3f092c3cf478d91b2213c30444d7886e197c4da89ad00ea004c008800f0dae18dc83f898d230634e426b89df11b2470c428884502c60adc1fc44d7935a008c3c6875f09ae33da3c6ce670f1946a600289cb13860e4c19c812513a603644ed865f17a2183c90c89b5135a008c1bc8d450c7a41fc36c8937124a054c5e49045230634e42688b970a3d460e4da80230e3e3ecc207914599e60d7a85dc65f136a))) (q (q (ReplayFast.packedGroup 6 0x273c3a08c1b000a01d40098011001e267c406910f13be36bc4f38cf1145a26642308c4d070e0954198919111da330c4ed4daf80260044007899f0f76301c4068c1b1b12464c43a919e9b17480c12c4c078e82306c0098011001e27f46d789ef1b16301c4d28e05138e0cec0188fe7133d00c6002802d002600440078031051e09341158f0c9c0b004c008800f0e8236bc4f78c07000a01d42308c4d141a108c1f88387036e0c241158e051c9e130c198824d1e1b31444d14d8b8e8236bc4f78011001e004c4e78c1b000a301c78689db1ede362c21b8461138e3ff43e78be71345362e03981ed1b5e004c0078011134a00141c38fc31b16271a7e1c07508460fc4261830904f20cc26c5c33b1ffa328413c8d8a9edf1d046d789ef000a11ac1c480e7022649426d7c00508da36b46d781bf07113c363a088eb1836301c008800f00260014702846b03c20e1c26384cb07f6108c13c89c71f86267a702c013001e00444d28741139e306c0028e050cfa274c08b860f01ba313431489c7067631b663683629c0b1d044758013001e00444d289cf183600147028f0d0712039c06e8f6f23c13c36475800508d202843008f6f0e8d381636b8d33000a00cc016800f07120e1c08b86470dea15bc05087370606132a603c9cf0e8200148a48daf2456301a6d7c00508da36b446f838711a60c4491e4c0793b61d0400289ef245a0e24073810b24a1273e3a08005005e00b40098011001e273c60387a31c0a27d427d8f0d13a634e46d789db0d2245ec35a89bb13fa050c0739185203245e26d7c9cf09f6004c008800f1c0a27d46038f0d13a634e43588741000a00bc016910b1b5e07a44ef813d230a1b5c4c68005229201cc00791bb23fb059c35451bb800a118471f87d8a217273c27d80130022003c78691fca1e70ad43fa4f0d939e301c3d180130022003c70289f50e8212240028f0d22de269488589ef22f643ca825d04b0c9143ce4ed862d0026004400790f301ce46ea8bdc4fb136a26b401180dd04ca18ac31485a70d6e21cc8bd8bb8a217004c0078011134a0014039846d07120e1c089910b13b607b491789fd11be234c2658279238548be35a80dd08b5442e002846d22153c364e78c070f46004c008800f1c0a27d43a080051e1a0e24073810b134a1a6c38c922f221627ba917c62d0e82122487952038622480a879c4fb183600141b489b500460374132862b0c52049c2d388730c26487c0bc8bb921e6087c5b64f0d939e13ec0098011001e1d040028073086e1184234846b08da059c05089ef11861b5c78689fd131a1aa4362922d0d353c360098011001e3c34605898ca2db23bc2634e05980e273c60d8011001e004c702899f09f61e8c8c58fc101be035c408916ca31708746ac88751771301e4e78c072316279a8fec9a5181e274a8c5c00f0022004c3a0887b13fa38144cf8c1b000a01d48c589df145a26642308c4d070e0954198919111da46044ed519180e6003c44984cb036246428c5c0130022003c4cf80050ef623a443d89fd145a443c4cc89ef08c2234c8c583869c0b004c008800f21fe48bc4d14c07939e001401680130022003c01887bd1c0a26fc1478249049a08ac4d18c511c221d4c60389ef0a261e141c48021104e044c050870911b1381670289cea3eb20ec460519589de1d5c3bb514f935a008c19f8e1f867a2d92702c7bd09f63f0427d8811043a2ee4439862901ae037c8b647418e82453c4e747419396004c008800f23ea27d4918917d133e001470f89ef1c0a274c30787410a1218f492a80e713be0e2429591fc8e83004c008800f064a1edc019802d00ee15c42b985e910e244ac3fe87ff104e26ac8ca91fd0c121d044695195800a01d4008809f0bae174c46c87f708ee0ad2702c0130022003c1928033005a01dc8ca85710ae617a433e86852256276c30489a5104e43242eb8e04a32b00140098011001e1424294852d23fa268c1c3822b1c21387e4e580130022003c8fa89f5246245f44cf92570a12387c6e291950041495e019802d0ae217a4895882710621e5c4ef4e1f8c1e00142848dc50c7a277c073852b071246244e389cb0022003c00983fd246247d44fa8c1b005a00c421b8e1f137e0a4c18b8494a3fb47f40025189800a11d423980a0a29f48c40098011001e47d44fa89cb1836001401680310f7a13ec80789bf051e093414989a3062e1d4c6608bb9042e087c8d380dd06ba26ec8c4914ea4ab001431e8e1101ce30a2928d01913a5490e0ea8126a34f26d44d680230c5218ac43b8fa30b4e2f44668502b89ea13f410e89b5135a008c06e91a720560b2c1385237843a26d44d6802306c63e1406e902aa01f08744da89ad004613ec5dc900f1f8221cc43a87590eae169c3148bd11f0a3f1a918cc1b0026004400791f50f46272c0029231133e1f5410e83250cf628a413589ab133208ac1c3847508e602844239236a463306c0098011001e47d44fa87a3000a48c44d187d324a2490c1c392538ea60014007822b04921e14628882713de236436b81bf230a02843848efca4a3004c00780112462268c4e5800500ea00bc0168031086e4874144822b070a31444f78477138e0cec1fe8ca1092e26ec0e28e78a463001403a802d006248c28fac0130022003c8fa924f968e272a06cc00508ee234c1c388d50622) (ReplayFast.packedGroup 6 0x461dc838c801f03744c740058046194c0098011001e00c41c8800513ce00b44dd807700e6269c4ed90f713960e944df87d122f900b6016865b13a500b600289e70722194c0098011001e48fc4d2807700e60eac1d389a713b626fc7228a04800b0e443298005005e00b40098011001e0ea41d683af140a26fc4dd907116b500c60118653000a00cc017802d00260044007803113ea19bc339866b0cb2269c4dd89db0042042c09f80a113be14b432787370add02860098011001e00c44fa80230ce626ec00286530cb200848b783bf133e0874016866b13b640744e589cf0c4241f2018c0230ca600140098011001e01cc4ed8031137e43fc1e089a300ee269c3e8917d11d2224a039c00500260044007866d0caa26ec01083c3247d00c6011865300260044007803110f627f4039889300ee269c67889ef145a03644cc40778ca600140098011001e19c432b918f137501ce476924e806300140098011001e0f0c1de89a5139603746084023800a004c008800f183600c44b589bb07860efc1dd89f5133e272c10e87bf0046278c3aa919310161ddc03b8fad01be1d0443c4023801e004c0088005006225ac4dd83bf133e08741dd89cb078627d4669899900e6277c011837f2312211c3d087990a561f62011c00f00260044002803112d626ec1df899f043a0eec4e583c313ea306c669899900e6277c5a191af1f0a1ff476683190046028218cc8492361008e03989df000a25ac4dd8013001e004460d80310776272c1e189f5077e267c3df900f134e408c4e98d1513de08746698999136a26b40118199020e058c1c783f3038608ac1fd81c503be36bc135836713b60c6406f86db1e993e163df821d136a26b401187750ef221d43ac87571f0a0d7c1b1841109fa3f1a5a1c00f002600444c686d7002600440078005006225ac4dd83c313ea34541df899f043a0eec4e58c1b0f7e334c4cc807313be2d0c1fd836706be21d48c98777230a037c3a0838f045636ba5a1c21d000a0fc41f982b10376028442386ef168608ac8bb4d15801e004c0088005006225ac4dd83bf133e08741dd89cb078627d460d87bf19a6266423b807313be0c9433d826b135608ac68a88450f420e3c4e988d90a12039c36b863e9f8721144694cfd91ba234a603c1b7022d25ae0188c1b000a004c008800f01ba25ac50283bd077227d44cf87bf043a0d8c1b3887510ee0cec3ba862705a2225c854496b81ba306c7b7896a931f1f048c5496b81ba306c4b5821d00ef26d4011836306ce21dc208862909fa01da4b5c07313be00c460d80050026004400789bf078227d44df80dd136a00cc01680130022008c0078fc306c62f4410b898f09fa13ec27a8b6d134e25ac48787cf0042013c296812d0ae6075433e89da931f18a48d3887319f901ce0188c1b000a004c008800f00e6272c603825f077e269406e8f6f1f860d8c0078013002200140188c0700e6272c1e089f5077e269460d825f01ba3dbc7e18bd122d21e9c3a989b5135a008c10b9005131e469c3b9498f936a008c27e84fb16da2424487898f009e04b40ea86c09f8703744da802310ee18a427e84fb09ea453c4868cd1009e073c096496b936a26b40118cd116da2d9448780eb12d53dbe207821f06cd3cd6381864a9e1b14e43284eb581ce0e3a702ceb50add36be18f821b04d5098e09582630935304610e80130022003c43d8c1113f9301e00280130022003c4cf8073139600c460d8daf13ce0f0c6034daf80260044007899f043a1eac03989cb0ea6306c8c9907d201e273c2d284f52056453c91b4c07934a03744e7c21d1af241f41b3836305a210443a0c9b50046169403bc4f5229e3342039c489002600440078031000a0ef44fa83bb134a0ee44cf821d0ea6306c8c9807700e603741b1836710ee0cec8544073801e004c00887410042306c01880050772267c1de89f50f4e1d4c8c980732489271e089838e80e700140098011001e01cc3808dae80e7087483e85a5002600440078c07043a41f43a98005136a26b40398023001e36b48b88f35104e28343c190c1138e13447ff4741802600440078031000a0ef44fa875318360ee44cf9193043a1e9c1dd862d0e8227bc4c680050026004400789cf0e0e36be6d68c07901a27f24e7c00508da004c008800f133e1d4c08b838f045643bc3c24741802600440078031000a0ef424483bb134a0ee482989cf0e8203bc6a249cf806200141de83b909121b8c37287418026004400789f50ea6267c3d3800506d226d44d6807510621e14460823318f901de16880dd06cd01d645d87c880631d0400280130022003c4e7803113de11b41c4838700ea301c4fa8e0500ee234c46a81bf238501de115800508da00cc0168013002201dc00788e51b5e268c12c8e11013e14247864daf800a00cc016807704aa36bc46c8795109e3c3630485709b5f004c008800f1b5d38163a08005006227bc23680130022003c4e78075180e0e241c387d504aa1e4446c8daf837e4572603c011000a11b41c388e3180e1f2c12c831111a5301e471800508da0e24007924711261a0c9254075800a1d0401889ef08da0e244e7800f00ea279c3e891831d02397c92540758026003c0088741000a00c44f7846d1c7e268c1c383890f4e494a018cc07139e004c008800f00ea459c0184075980e)) (q (ReplayFast.packedGroup 6 0x24a419e82a1040548c63768e00a45f29046068a3c99bb024404780930d6a3374528522d8cc632d28c7c6d7231d45563dc9154a45705943564cc7816202bc663520399ba23424efc9df1c01439652486f721c9470e26584670865361619c833b1b0a28e274dce7504ad32964138845194a21a23b7c87f0c5a0da48f0876f09120f3266ec6f11c011dbe316836923c20e444d88a65078a290474d841314c21dbc52888dd0e5d1dbe4d88a650c5a0da48f083c514820e443b78e9b08262984208840f07f6486419c865f19ba1ff48e14cdd816602b40498cdd108a1e5c3f9843109ce15dc29b51c393e226cc8e4908f10ce21c4413848b1da13a6e19c80b1015e02b44da8361041a033c1468e9b027d1dbe316836923c20ce41c880af015a470c073813f019e1dba6b0c41306c11dbe32c8d610ede0d8a8f0c0af015a023c6ae51c3816602b43e18a450aea46ee28491b18cb248d24d8c6591361464605880ad049a0efc148508d867a42326acc455107223124d8cd591362464452251af93e226cc8d4c0f706de415a8c8c0e709f6358605780ad0c1e35843144d5d828e0514063811a9ab323f48c88d46996f0eb46ac49b1936229544f880b3015a26cc2a088fd2322469c3d187cf146a32dc31f863b117e142443986170c2a20dc2b7851f09d625cc3bb821119ed32de4d88a55234e1f3c51a80af015a039c65b8391076e357265bc0e714aa1f3c51a87a311fa46444f880af015a028c4d98cb7146204fc06791a9147203e407b91af1dfe22fc41c88371666004c67b51af819e46ba8d4c0ad015e04fc06787cf146a1e8c05991a90ade13ac8d7c21d231532de0738a5511fa464405980ad01e203bc0758a39235232dc2b751a98f2634cc1c74cb78f9e28d43d184eb117e27c405189b3107220dc5998f69196d469e05980ad00e2467e2ba857709c614128c8c0b3015e1b5c36d874914a126c6643862d13621dec05980ad01261e8c3d99133148926c636d8a51011e02440498e01015e1b5c05987490c1e19643628a610d621b8c37289f1014626cc31284eb1b4e189c44c889d02f616941688b6d166621044d8878aa31f1a94700518b8eee21d41b151338aea44cc2bb5189811a252c11e518588562d3a8c1c7ff0fc145f63378d3ea2f70e2c8d48388a2f30acc3fc49a1921626828b8c6db117e18e42e7851e96e71fb41718b731041434e17790d2a2df226444e8813081a33428b3c4ed0c460d9c1b082cf03f20cfc5af515d8626121c04e88588ccb199465a51558ffe32728a7c5bb032a01fa8a4c18302d144de1258798a233102420c8459125a3342885c47111a9441646f90ff90a211bc46950f99472005c00a8019140143de4608c27243e0bc459950a995a22afc7018aaa84cb19bc1325097805600a43bc502b8f3240ac3cb50718a4e0112815c52704a6011280dc91306862402807c76b2241379e2278b491bce0dd2806c6551e7d3ffe5188017003200544d24fe78672315a7e6c33907260dd27c2c5f70d660dfa79fc1d30d6e1c9a17bcae905ee2aca728c3fb086e02c40568423093e11b451e8a391bde37fc1ba820d043a08ac1448a3487d310dc05880ad00de01b43fe87ff117229641fd8caf07d228f4216833b1bfe127c236820d043a28e451a8e5106e90fa61f583e90d52233c3fa49df91ba277a794c32316dd3bfe26890969823194c1c8825f0a822d0c5188685077e29246088a3893c702c405689e31dfe29543a987a71c2208ac1468783041a28244138bb70ffa1fd44a44eff8722194c4a4884518861e646258a49045628e419c8375086e2364307913693c714244f18a55129221143cb49e3815a02cc284857109d602c43a987a70eee0834146822b0f0a209c4f14005800a446273dc00521f13916002901a9a7700147e64d15800a3cfa04bc005012d33c60028efe812b001404a4041800a010204cc0050131010e002804298db00147944045800a011260dc0051cf52086002882097e300145f84b7b800a2dea03fc00500fd2dd60028b74969f00145a74b77800a2dda608c3390c1e1f3c62b8a5493c7194c1c8875304be15044f188dd11be29445208b4314621a141df8a4914722d763078b5b867221e25a1c9f1014626cc526c0dd03aa004c7b7812d206e27be487804e93c71d4c048808f01262344469843713c629244f3c7011c01278e329839110fe27c405189b30c5a183c5e989e30a321a541df8a39067236ca4f1c72f0cb2024404780930d1628c465886b113be38024edc509149a277c52886b514c21acc35b860f0cb232bc4f880b3015a028c4d989e30c52291427585710f46276c32c8caf0c1e18a419f8c6c93c7183c7f849df816602bc69d49db93b60fec45c87fd006208cc51a8bb70f9e29524edc9f1014626cc119836693a706540c483f4939f455469749cb8f9e1e724dfc18702cd0b5616a82b492d700144b549bb831e07b24dac3991af926b62e2910492d7209c4188e7b134523a61f3874183f608fa310c6e5089223121bfc6db0e4908ce27e84f516b9036617c920a81432f4c28c857d09c101de31e85cd0c7501ce119900d0f0900ce077863b0342049a018c60f0c52087400984f506c60d9c43a833f23aa1dd448082d1123100be1dc84611c7d00b67b78cd080470014021804106720cec5008df91331004e10b833d06c5) (q (ReplayFast.packedGroup 6 0x356c34584fb1489135e26b8798997b29243408cbc9ab734e4682c69711c229743298659197b02cc0578a4916fa1bdc3a44bdf815e02b432c8da71a5e18f4067899b81ce04fa34bc1c9023a18d453089f1014626cc39790e50ca61a34345860f14ba29144cd87c3198a36f452c84ed0c4e2f7c52a8513196a18f436b81ab016e1a5c51c8cb1104e1e2c7308235172e2d942f7908a99631b5c4684bdf8122023c049884524052d9e3fe87f2933718d453080b3015e1ac466e874c8d2f2354236899a839307246828a310cb602cc05786971ab61d324cdc477245d1a5e65e8a311a0a196c307863514c249d460f81c913e202cc05780a3136632c488b86b10d7e1af45b6874d16661b5c249c839117d098e1ce833924b507260e48a5d11da29040edc63514c22d1431a880d14c1072651881c9076a0e8c5208b671471072643f863514c2404c35e86bf0d6234143078a310cb618b438c89f1016602bc05189b3092628e40788d430c7a01dc36b87490d2e1504937889703b610540358cd11232266c8938875203614640e4808708821ba45ef837a8393028c4f889b319a2449c1a1891d12962db48898b3306f60724131823e83b703c403b871913e2028c52088e514ca49d493982c91d862494485891b1222262c4a185fb03b621c409587c5009d3b0e41c8ec2a4e727c405189b300d62db44c58b330bf620e4869886ca4df03c431e8d430c6a298405189b311360ce48818b89102a444a866c90b132b266c37444939a0a18d45308a310cb621fc04780910126404c70086bd0d7e1ac4307862d016602bc05189b316ce290493789950112022c60f8a650de21d245948697123a2db44b6890f0926104c24a83690676117a249c541064a013c72484930cb6265a6cbc47707112656682863514c228c432d8b67148221fc04780910126404c70086bd0d7e1ac4307862d016602bc05189b31b2e1bc43a486970a822ca45b6890f132a03bc0e4863b025606b46d5804e965310548664995811e02440498e010de222ec31a8a610e3227c40518987132a2ccc2fd86e9063a18e42849273225621bc51a87a30f5a2ca452a5273904e0bf446c8d87892a11dc6c34d978c6a2d9c43f88f096cf21fc31a8a6120261af435f8d050c1e28c432d862d0e3227c405189b311ca29944d88c1f0d2e15046cb9273107249d4599892116da261440a8b6711360b24438527581de1b9431d52738c6a298438c88bf0dca49cc40a889b059221a2939c9f1014626cc938c06b16da262c5998b6721a621ba6cbc0b1015a1e8c3d687c51b2d49be31a8a6122d228c282ac5d120a949b6223926590822302809cd051aae28c2682c0b3015e0244047809314922df46828a5d0cfe4972682cd051461357e92f8e009a0b2924048808f012648c45be8a490c6a298405980af0e9219f4522880d09f61ef46608265113622643bc87570eb21af41668d0499cf2d1452049038806226a375c5c50ba2219a31ac90311ce297446e80af19ce02cc6af86d70e92194c3758a490d0228c433e8a4509f6229431a83fb18e51bae48180af19ce02cc4738a5d11ba357c36b87490ca6299437186e511d6290438c89f1014626cc307926d0c6a0fec1d49013023a1a2c9328a45088e111427d911516662494314893101ae03ec3755013920623ac52088e714ba23746af926d0c6a02bc67380b30dae1d2432983a907f618b44f880a3136628c434b90fd01ba31cc2a0901306cd49b64528902a027404c119526ba34235ba92dc4451711404e8098cfa9943163c3524903816602bc673874d0122023c0498903194146be15a87faa027183c32989f1014626cc522868b146203ac06e8cb10c520d9c00984f50466087467b8179121e277e027812c9207277c532887b14ba240c3fe80b3015e339c3a686d70e5e194c3db925b09ba1dd41a8923a89bb183c31c863b13e2028c4d9875309ba22fc4618839106e06a45998f69235e03ac8094d7b9af61252934c3250939240e6a7890313bf339c048808f0126277a481ca6519ce22e41fd80b3015e1d343db89030dda292492dc72f0ca602cc0578ce70e9a1b5c30786390a1227c405680a31366496c27584fb09fa2914345857114620ebc06e8031146a22fc3e7883114a9496e329860f0c7214246a380e710fe02bc056862918e6033c518813d0d16291465a8a55190632fe3d0879704f61f62481c091011e024c70046358122023c0498e0119ce299492f88b90e6623ac6af8949148218d435486a50b1e36e451e816513020acc65f4635815e339c05986d70e9225243ed88eb148227c405188270ba222f441c89030fea163c3548635147a059492d52678af21a92932c9f10146125424b91d7063a09a26afcd5f14c9497e05980af24be1d22931c7c51a8149866258a34a4bf1bb44d88a48a4bb48c43a44d5f9abe1ccc4758a41118632e452c81210122023c0498437087e28f470086a50d5222a42c7816507e2496e15989809abf048405980af0122023c0498749136232869188a4898ab0e7c6af83b518a90496092872a98e70ebc65080dd18e5496607681cb0255495e42f8498a4ab0b2c24a525392323344480897b014149460bf8360a49f0e3c13d8388a49708ac14652479ca2234a4f3c9e711a149160b283f6a47f19645be523d900e1dd291bc9f1014626cc48c8cd11202) (ReplayFast.packedGroup 6 0x1a660e48a5114ba197c316836913e2028c2a085f90d321cac08e81cd124a24c483b85090f2e1e8412687d8a0271e8c3df926096fb2df48098dc98f6e29725bec1c914a2348c45f81c914a203a4460843f147a404c52e843714922df4048808f01261b5c70086a90d4a059484580e7021628c433c8dc89bc3163c2998de0a1cb1d4c3c2508b8ca20e3c28484e704561e2c4c08e3314a94066114820aa0270724528887b237a298266ec655203103a60748cdc9b4f20446684ce38ea61eac5d140e9904e369c09080e91472024445d808f091212140e480931c02404c3aa8c7f14b21b5c35286a90b1e35443fa88b31ffa338a809cda710f628e40e48da7024203a451a839b088a122445d8a5d11ea0c9424a83fb11723cee3fe91929e5308d47e64da794c220346d34db7905638ea6d3cb4514c1365e05880ad052608141484d5b85260a4410282269aa3023c0368cd500360acc0b34cd5812201bc4c08165056931de273853897bf1ad460640e984be28e422281c914a227c405189b317be29741cf87b718ba335433c81d518ee126c18e892516662f6466e883110be0ce41bb91ab01d208fc7b48d0583ea1dd266ecc19147133562228a5d039229443358cdd14921b6c30789b10c7223143488509104e20c466a8a5499bb097c3168cdd148a230441388311d26295263bc4450dc2073463b4cdd839229443358c5d0f6e17e427d85530a96012c486890f12e233745f3852099bb13ec0e48a510cd6028c4d9875709b646546608625059e3eca5efcbdf19ba28c41e586870d2d337651c8445039229444f880a3136619b40ea839d18fe1b7c370849709360b2418e8b331f661cb42088f3a997b032c3544ca590f629825efca390392294452486db0c1e19545ef8d4314612f7e0e48a51149219543078a39088a0f2c8f0868f148a072452886db118a32d431c882714aa14243e687968edf05e424b472f86720d8231ac9f1014631f22a3c01b02cd13b63fe8e4a893308ac1268a3503b701246a841c983b6072405980af0122023c049860f1949076e2768cbd093229940e4872f0d1a29743408a490c6a29840ed8a410d16291460f8bdf13e2028c4d9876f0d7e1f0c6828cdd1472445c668891f1ab628f423089211072434c460886f05f2365c31e85130a8e295471f8a35075a09ba6cbc11d015e02b403680e701f604f405a80e289db32f40e4872f0d1a297424c8a650d0229242768d5f918606a431d4d5b9366028c5b689f11ee640b446186e51665337660f89f1014626cc66e4d0593e2028c4d983bb147233767148ec3222e2dba3b7c49914ca0724397868114921dbc37186e5093229940e48681149232f45ef81db148218d453089f10162028c4d98899113a0b441fd91d519a22484761902d147228f423091448edf18d45308cbd03921cbc3408a49093229945ef89f1014626cc60e8899113a22fc461863b05a2475441c81a916dd1cbe0ed8a4109322994048808f01261cbc476876f14b932f60ed8a4109322994048808f012632f25efc63514c21af45ef8898997b194c39788ed14ba48fc6af4ca594922df4340925c97bf18d44098a60963b105c49ec6bf113913de35e84f70c491dbe4d88b7d1abd1a5e05780ad00da051c0a280c701c513b624c8a650392024404780930dca29245be8e010d02497a24cc1c9023a18d453080b3015e1a5c47288e1148229746828cbd0c1e1dbc35886bf0d7a33743a4868b148a1f0c2768a55163a351c31e80770a1224f40d681a109320c9451a8d5b0456093451c839f06f5126665284990936365c46c493d917618d453087191b0e1ba4652899311b210dc49e4b1d8d2e341431a8a61039232f44708a5d0ede337435e86bf0c1e2394520811d0e32028c4d98b1d104e415446c843717be361c59489091286076424c849b1b2f100c1cf8a3d08ee28e249ec63514c21c6405189b3127a33440ec84150931361e4f880a31366336e18e8f2897bf10dc07c819d147211dc51e840324ae226a58ec4ed14aa1a5c682863514c2072465e88e114ba02bc3b786b1016633743a4868b148a1f0c35e86bf0c1e239452088bb023a1c6405189b3132a334448c8909132624444a18b1d0c7214242878bdf01f206a40ce8a3919b60c9451a824d1ab736dc3d04cdb90d2225c24c4bdf8c6a298438c89f101460764490831d194a21a446c8897086e126258ec7c3035618dc37485ef0aa244ac0254995902a0c8c43444ed8d2e341431a8a61039232f44708a5d015e1dbc35880b319ba1d243458a450f86183c4728a4111761c644f889b30a2632d431e81ab17be1e0c276875f0eba18a42a580b70b8a00344ca44ed8a261f0c307863d01ce1af435f89f1014626cc2768b1d147203dc7308b65165233425efc9f10146415441a90cc963b1f0c04780910126380466e86bd0d7e1ac44f880a313662c7451a832507662f7c46c882710d2225c8b34bdf886e361a58ec0af015a0efc09e8d9700de01c458e86a88edf1a5c0e48cbd0c1e34144708a5d11ca290431a8a611ab613ac6d3876f17be29523b7c76f1472404c51a8cdb2321404e3b78a390c1e02bc05687c5064a189c067813f028e3294073838318c618f23b7c60f0c5a02bc0568091011e0da43b791e10c4e033c662813f14b2039c08d88450c7a006c28487a104f6095a6d3c1c9197a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23f4047806d012601c488e83f31b9605a408b87d90e021a943cc8de11b41337e67c823c91d328d411580e914ca1cc4520881988da325a398c0e914ca198410d8a450392294433b822b03aa1cc41c780e71b8d1cc60e48a510d3310dc23b9025147919861c883b7076a28d4520846d1c7d086e115821b1472072452880e914ca198452e86790e621a64073838f086e11dc2368a3d204a2902398c0e914ca02cc05687308d3314b4524860f0d3119860748a651b3634d43e58a41146a1e6419287bb104e211440c8a588437086c0748a65045603c4524852d1ae21e743d08a5d0f461f3c4138845146a29643ff8d1f03ad086e0748a65072e08ac0e48a51016602b410d88770cc2297433c86990e631e844228a5912921cc467f46998a1214b431e8a488cc307245288d710f9629243ce866119e913764a4877309d615da10dc0e914ca08ac3bd910306ee10dc34c8a5d09ba1edc10d8a490a5a1e743d087cf104e211451a8a5904c220663ff8868843707d40e48a510cda27c405189b30c1e351c03b86dd124a410c5ec821b047d1a660748a65016602b403887cb0f321e7442285270a0a25242bb44dd81d229940e48a510cf2075c52c884511b21e8436b85090a5a38b452441d78f6e337a074c0e90d323722074c69914ba075c51883af01d228d410e82110d3229740748a35043a075c51883af1ade1a6452e81c914a203a451a821d03ae28c44f880a3136621d419f833d23261ddc2d284f5248232b2108c8771add03a60e48a5101d229044f880a3136608441ea8eab09ba23a468c8a391ace298440c8cd51241359e1dc877b190e04840e48a51016202b4048808f00de01b404986d70db6292470086a90d4a059c00d8111044e192c32882930aba31da68cc69914ba084419d88e90ea621e40e48a5109ba075c51883af19ae3aac4f880a3089e2d241bb8c2b1d5e20ec6548b3309aa24dc4a28777034643b41f348e98392294434c8a5d042213740eb8a31075e335c755833b04be27c40518a551a3228e42278b4906ee30ac7578b33124a24dc5ec81a311d134660748a410392294434c8a5d04221374755833b03ae28c41d789f1016202b4051806f13660ee464d8d190f9e08341138a4506c646540f9902d01a22cd226ec1c9239a2942108c1c914a228f48e681d7146213741084cd59082230417c90e484231a6452e81c914a20ebc53091171d6203a452088bb13e202c405780a3136620346c488ef11361ae41fd8b6d0422132451c8d8524023b0c59944dd84be075c51880e91482108c1088a3901ba137231ac5f1106e219a26ec3390d3229740eb8a31075e0d8c10f801324020724528867901d227c405189b3206e256c26e9043064e17c441b886e89bb0ce46ac88391d1621a4437871d2331084605880af0772118426141d781d2290410884dd149218d408e869914ba072452889f1014626cc6b38a3907323ab466a83c5146a08741b180df01ae3eb443c8f69125e24fc07e81d7220630e45994cd58d3229741cc80e91482084426e8a490c6a02c405780ad19a9359e26e8a490d3207240748a41117602c405780ad00de01b41dd8d67021604f43428c4d01c628f400d8ffd044e34643e982928c6b361419c8f8b1471137634c8a5d0392294407486db0c1e351c61088bf183e13741b781a905fa0cec31a44dd8c1e072452886db09ba21e266accd5041a087451a828904560dd41bc843701ce130c741813c99ab0ce405880af015a26d41b183fb019e130c6f5813c84231a641088a5c98ab0b345b74b7d86723b2234cc1c914a221ec24c45ed83aa31a2074c1c914a203a424cd18114c103a643d80e914aa20c45be426f8b4e168439640e994ba2df4108883901d108460e4866b14a103a61378a4914ba1a6462a80e916fa209c809821111861b5c7cb8649146214b424c8a44842309bc5248a5d0d32315421f8a3d08922df445e81c914a203a4413901313e2028c4d98f3f19aa084452284fb1f2217b44908cd1059e0b1c68e45ed8bda3662108c1c914a203a45be8827202627c405189b30a5a310c3d087cf045628d441b8daf0422412266accd5148a14b462187a10f9e08ac8bb8a3499ab0244047809309f62ee47f088730eaa1ff43148a59019e38043fa87f30566163c4c08cd50222033234cc26f149207245288a5d01d22df4413901313e2028c4d986530d3229148458a310216430c8888437117a112479f8389071e0e441df822b146a36bc10e8f4d092209aa888c4fb039229444f880a313664444132862b0c521adc43988c3184e2ee437082cf2001444627d81c914a203a44f880af015a028c4d980cf027a0efc51a821d01ae1ddc8ca87591186309c48086e11249430e41c8b7ca11729741378a490d32291432980e916fa209c80983b5093141de3708449118512660e48a5103aa03a45be882713e2028c4d98837107217e424c872b0e5a1e8437088bd0a122ccc24d849723fe44424d8c17f16d91a660e48a5101d22df4413901313e2028c4d9852d18861a143d087cf146208ac51a883710720ed419290c91b5e09ac22490c284df07245288a5d01d22df4413862d0db626c441b88390d3209bc08e869484df29140e48a510cbe1b6c0748b7d104e404c05189b30c1e3cfc7c286390a121e5c3d087cf045628d41d983251b5e09bc5b6890f0099) (ReplayFast.packedGroup 6 0x15346c344dd887234821d8ca5d0392294433a85f9024201240748a6513e2028c4d984fb195e154c18d87fd102222e41fd900f1772087410b804b121a243c7d18fb30c490c6e27d804913e226cc6608fc104ca1d643ab804b01ae3a4217dc80d1af102ce35183f2809307245288049093101c651e83fb198d01266a780e914ca01241da8dfb14810126038882700921ff40594049809229543d281c914a243943a98cc110ce21a42f882ed09b902ce0e48a510092295433c80dd00261e943a988270f061424872822b1f8a03a4532812113e2028c4d98811206e243c4a380b307f622e446588c911be29040ea8411024e04b466880e705f640147d18651071e17e4432871d149228e450a804e85f70724528867901ba012452a81d5024e004c3d287530f06439443782ed22561cac5a1823d0b9a143465440b381ba31cc3b8836680e30724528804914aa19e43a989f1014626cc06e801300e2291466084fb08b6203c4088d0a80e30724528804914aa19e4038887f01d229943d28753023a02cc0568091011e024c2a082fb1af21dcc5a184eb148215bc46f89e70d290bee2a081c914a2012433c887f01d2299409080b3015a1ff43ff8a590fe610c42b887d504be2d0c52088df248e22e2038c1c914a2012452a867901d2299409087a50ea6024c03885090f121e0c17d88331052296418d83b10a82149426e87fd0fea210c3f944dd809229540e48a510cf2037400989f1014626cc6bc8bb7043e40dc821890f0396277a1d8ca550ea6024c5228c7716ce330218dca490c1e1424048808f0126292429f863909ce463a10dcea10c4901260248a4504360c6c52e8d7114920ec451a8d351cde28e21d8c31b14ba1cc41d5821d0f7635bc43a8774863703a453283b1108a1f6c06e81c914a219b40248a450436047443f83af09ba1e8c3e78a35043a3e3c8c583671ade09ac27a82c910ea21dc19d833f0636189c35b923689bb072405980ad00e21e5c62185270d2a14142bb43b18092291405980ad14b21d541d88a5d03b628d43e787b70ffe13721d8c0b3015a01c43e58949233d076e3df867a8247237c2404049843623f40748a6500de01c42a087b9009229742778a4103b628d43e6812314c220941d88a590eaa375a1d8c09100de024c03888450fea1fcc3cc879709ce091c7b08537130216440b28c2483b70ec40ed44ef809229743dc866109de28d40748a6511c63f0c33d8a588cc3012452e84ef146a03a45328d9b14720e5c23390df147913be05880ad00de1f341e38d97044e0a4a246cf610fe9048e6a78049839229442fc87b9043603a45328049024629046fd88df091a219c41388d3086e11b42338a39185628f2246c0e914ca23f446f8dfb0ffa1ffc45c8a591ca23f0a091c0e914ca01240e48a510bf219dc048808f0126075439586d702461ff43ff8a59108a1fd446c8437204a28f459b8e008247072452885f903aa19dc3dc872b0dae03a4532821b10ce209c46c843702463f3451c4123839229442fc81d50cee1ee439586d701d2299443388270d322362024c1c914a221fc2fc87b90cee03a45328a61101a012452088f703aa219c3958827196101260918a59091221fc2a080490fb2097c530880d039229442fc87b919fe219c27c882f09de21c2091c87f0a8201243ec8a61101a072452885f90f7203a4532848d1472219c43882f1024512362368e3c82471f6c40681c914a217e43dc821b0ef603a41cb81230392294433b85510b9e49644ce4123872e1f6c0e48a510bf219dc3bd81231a010126530880d00de01c441281c914a217e43dc86770a8223f40748a650126219c438882705e21e5c28485510a96012427c848d091213bc6528a5889df072452880a31366075c66282c70d762daa246c1c914a219dc3dc85f901d22994530880d10ce209c43f8a4111ee0754658872a8437086c52287b9045619843d085090f32123451c83970392294410d8a450cee1dec05189b30bf223a452e87d904be152c27c84ef14b21ffc0eb886710e226c416382fb047e251c4938b6d12b20ce40e88dd3064d13be10d822b01d2299433087a111fa024c03884ef0ffa32963f987f509ce14dc421c5910e02354435444ef843629140e48a510cee17e411586610f4214242468a39072e23a42a584f909de1e643ec825f0ef627c405189b310ce21c417d884303a226c411f894716da33dc16490fc93631d64682499d93e2028c4d0484381d21dec0e48a510436291433b848d147217e41158a650cc21e8428483970aa21f6c43382fb0246152c27c89b11482028c4d9872b0e5a049c36b86eb02fa234446c884311be119c4ce8a61147a432c5b64123839229444f880a301da048c39586eb1343268442149b190e229943ed877b0392294405189b303aa0c8c395872d0dae1bac46c8843086e26744d8849691d30724528821b148a17e411586610f4214243cc86770f9a3c1451a4731901a3292330c0e914ca086c52281c914a2209c4228a590bf2436a246c1c914a2086c52280e914ca198452e8d9b1a6a290451a87c10e62209c2464731843629143308a5d1a6a28d402487c10392294433b822b0f4214247b8466191d21cc4520822b01d2299410e825f0cc2086c52287bd10fe047486f8a3d19ea0fec211912114c233e6406877499eb03a4532846d071e)) (q (ReplayFast.packedGroup 6 0x21fc238847f037a06cc23d8ad106362afc6f783931a162e2453e4d0b8ea6342c57085130f521e0a685ce6d1a0b28a454a4ce790f6339a67ac87b11c22354673c6f115f5331e0248017003200544fe466580921b5c43d8aef0c1e2c341c3838f0782222c44483c300a629f477e8665003a2b8429f8cbd8ae615d42d885049963238461780490cfe1bdc32588d10c9232be0de8ba8995323844684ca7809211fc23e81c9002e006400a8c6d1cf6222c1c54ca58e12235446c88830bc6192263bc70115f531ce0288292987b01441484c3b86220482612c1130c9504860248120982301243858f43002e005487c804300820e3a603c3411bcd29962098a64978f097c03a4b918ffe44a25b3c7db1e252156405913e90a7214c04f885496873db47ca4b3790ea406a532c41b22311f2612f87c894c31ee46774a5d8ce631ca52cc7b91bad2956014902e846700a41194a518f6a2e8a524c03d2279000e45d800284cf19b41334a4580763e4a520c3b522d128f60539016947327747cc4a358eaa460a518c3a722d128963dd8f8e942b13647ad49f18bca3cb24f3c75b1a49278e3aa9154935b02ac4d649df807a441a4edc8450f4126ce1dc91be93030c247b049498bb631da16ac20705a923a60659108908715cc2ea85768d33012400b80150032268a34bc3a5145919ee0248017002a00645024645978e123224cc0cb180d123602480150032005c60d43e9837e0e3a18dcaab10f62aa2117ca93049a2c2a0e4c0491879048600b8d3a81d3113c61540d1872635f2058c0d106c502be3d79164815b1b6c65c40a388ee0e1a049c82910cd024600e8166811f03741cb836080e7100c51240718dbe317a037c4451f9901b616682c904d5012624c887b01d229940388499009228c403980a31472229434b894900de042c0368a4880df024403783890716232c23b848c80db01c40748a6509322974039804914621a5c4a488a9014628e40908091011e01b404980e70206351c70086d70d521a940b3858f1aa24472051c0e914ca01c424c88df148202c421c8a3d086e028c51a832514ba0e7c1b480731b92012451880af015a023c19c821d0cf609ac4da836314b208ac11a83fb019e295409e8147108a1e846e58645023502c60518a3501d22994038849911be290452e839f00e6012451880af015a0ce410e81c8814703a453280710932237c52080a3045629741cf8073009228c405780ad06720de4073813d019e0fa2051c0a3147a01cc52e80b1015a0a241068339045e10dc5048e87136908be05680b100e60a2410680e914ca01c424c88df148229741cf8049146202bc0e4c37701ce2e4409e40a381d22994038849911be290452e839f00e602c40568d7306820dd41158289041a334a039c0e914ca01c424c88df1482012451881c914a202bc056839100e628f40518a39068210e41bb80e7045e28d41fe8cbb06c2074c067813f11d20c6c522422f84be0f32051c04914620efc5148a3480e70e4452e8dc901d22994038849911be29040248a31039229444f880a313661a6451c83bf08ee28d410e83250cf609ac52c822b071e039c0858a490cbe3e3c3078d47006218f436b86dd01ae23644228a550ea601cc117913c8d330da41c88a5d1b9203a453280710932237c5208339079a097c5e88699063629148d387cf14aa2604421499d987615ba4c0c753067203a453280710932237c5208a5d1b922f440248a3113e202bc05680a31366203c40883e91232334406780d7027e039c1bc9127047220cc48088fd8a2e1e0a18dca5d039229443358dc90092028c4d984fb0bf2154c18d90bd00951a6619c80e914ca01c424c88df148229746e4839117a20724528866b06d20f3412f8049014626cc1f48699101e20445b6890f009623a45f68a4491d303a453280710932237c5208a5d0392294460889e28933072424c8a5082630acc3fa407194ba1edc52e813100e10ec60738be280e329844068ce701d229946578a61009228c41d883c500e228d21d8c0b1015e01bc03691c3099901c640680e914ca28b4038889a826329740748a6513e2028c4d98121076229146578131146a08747c788e911fa28e419c89b506c60fec06b80df1172331c3fe8a3d0ef21dd420284f522d523f60248a3101d229941dd8ca691d303a45328caf043a01245188a4111d20c945148a3904d628f41158477071e2354073810b0dae352a098c049146204c41e283bf147223a60748a65195e0ce4520812113e2028c4d98bd111d222e41fd89b506c2087c10b8699101e1dac6688fa310f123a619c8bd10ffa210e1f486998392294433589f1014626cc06b8699043613f427a8233136a1dd4207916a8d33035c0e48a5113e2028c4d986b30c461de43b9821f042e1d5c5af43e997a20724528866b13e2028c4d980131ede0d8c80286b3234a3342098c0e914ca32bc09083e902621a62398c245070d04c60748a65019e012451881c914a21a5c3358685026229241c58d2f0456093452a89db1c211a660678091016202b40368a3906720d8c106829305121f3c330c25d09df006c07143e98126024404781c914a204840248a31015e02b473c814701ce194c3428a490c1e01dc6a286d70dba38041f48cbd02350fa60748a65195e07245288121194e234446a8a41104e10dc1f48fc510d2) (ReplayFast.packedGroup 6 0x1abc5f186a5240706246fd4ebb83823aea8ffc01d0036141403e8226a3c32cdc48c51c9888a23128e2c7f90fe60c3415a50c5864643128e1c049002e005400c8998a37f10e48d3c39f1b65469618582b4a33f176c2738590a3231b1c354458b803e162c15b518f8092161c03f86c702ae1aa20a6c7cd0f3103565b68cf701aa05340624bcf8f9e2f3a8c1c111071d45ae42888d89bf706dc6fd4dcd8cde1ef46e65169886e2ffa8b3c15d07ed455637a8d20a27f07040dc86a8882b10541918494a27b105c3b788a2a25317d427c854aa24f33444908339239144660f4874ea12b100c1a08c0d1206433c61583e107be169c0b9880119a225040fd9094a227014434a511180a215ba884c29505cd441e3aa8878a1df183c68150df83821d32865c10f0129430e0de80cc99571ad4655445188a2499285ec3cb1d81422e4898b96a097113c1a0837ca05f040404a501b910e22043a350178c0e1d1a809c1611c660252802c1bf03820e227d6c249192d3e6634189489f2b043c0b080cc9f2710dc2654f9184aa1e627c7c65519c13e2e0e087990f2e17840e44f71840a47141144f618092163c2c3815d02ca01fc5b980969eb720ec6714f4d84a2082a788c7551e213cb62c785369e27144c6294f058a263b263d48c529d4316b42c94e9187263432716d181159137ae54182fb1571374e10e8a8299cf06f42404ca78d5e1a940c4816698ef21ec324864b1be222046e98d691b3631dc2ed894909ce15dc71688d9037a07246538de106160c14673810500a231b4105822900fa0b8c6f5859299cf012432484e70bb6192c6f88885110221ec673805311d2006c14586a9044e16b4743c0790da93a0e35a889e9c5b21ec324864b1be2374c63b84e70bb6238c33288cb1c5a06dc73dcdd10d5139466ca8aae9c5b3784426830d0b2601ec03e85ad086a1aa41f88dfb8196059a6f8c04911aa32bc4684dd38cca36844718dd29bd723643fa81bd061637826e9c80d1ba5379e56d8dbf8f7213ec3348dbe9bc3012400a8e7a9baf0c2c3fd4dd39b2a2b1a6e5c7531be1368635a8af299cf012473d8c6d19ce04522adc10501c6051a2abc5570ab616f2673cca71d4d31de024864b1102238c43d8d691b361abc35281b7019606243588ee102ce31dc2bb85290a4a372c73d4c7791c619944068c771b2a2b2a63bc80d1bb23654561466590f62c346738b050cca220c3d28c771b422b8433484fb0bf2365c8258aee9b93184410b8b609b4321ec6738665161a31dc440888311c62bec6cd8d690ada15dc6d085db09ce14fc3258dd70d5206dc0658cc7007e374c03d807d02ce10d46e44dd3836e331c0658593109a23646e98479104a01e40b34dd79106192c43d88e315a22c1443f85ad0daa164c03c88251ba6232c42687f113a6331c55f811302120ff418d8a7d08723b8a6e9c8d90fea06f41858cc69b43142458687a515a22c1435786a50d623b840c486d50b7636842f187f31b9f360c5894da19b42192c29281b70196331c0b38dcb807e372623c8daf855a0fc26d0cb0d15de195430780470f4a297c5138cad1a5e384c7fc8a7d01be08cc0288a95064a0e941384d9b9b321abc35281890b661b526ccc5d30b5218226cbc6551b0f1e942898dce9ad310c435786a5031216dc36a4c7790f622144668c770dae21ec5828aef0caa35246b44d8584920e1a6bec0dd074e490a6b4c87f071233d418d41f183de07c40c580510285346602482b11041342e0c8843499eb0ce4652c7532475199643d8b0d19ce2c1467a8d0b155619941e08ca511a623541c38389109606fc61d4ca59a9621ec6528aef086e11fc2368477198e2b4455f884b11a2409436b8a7d1a3e3462332c87b161a339c5828cf51a162aac54a866508da11dc5688a29157d199643d8cf5161a339c5828d0b155632943d288d311aa209c42586651acf08ac8724d4b88fa3542652cd73194e234c4268ca49a1721ec19c8d0b15de359c6a58a95072a35a26b3cd7310f6359c6528cc708e211ec56883fd157d359e4268d6711a62afc23783fd15a1352e43d8d0b15de35cc6be884d1ace234c55f846f1a962b426bec87b194a331c238847b15a2352c55f4d738e1235c642588d0994b21ec46a8ca50e16331a6b3c4791aa321344694d4b8872409453e86871d022b8433484fb0bf2352c2848c770c91352e3d2854a9a171e943a98d4b11aa234421b88270626212c663847108f62b4455f8d0b14fa286454a8e8118ce2b826a5c6550c1e1b5c31c851b0a32352a6a7c3c9098d352e36b8d1f15c2195430787a50ea6297c4f48d431a8a29f45cd8e810f0a2a541ca821d21de35e268fc6551aa933d643d8b0d19ce2c1443f8b130ffe33d446988d50dae179442b83111a3e2bbc332860f0caa0c6c31c851315c2458c53e8e811a7735e454a4d1f98ee235267ac87b16261ffc586882919ce2c1443f8cf50636347c5778a6115c21a0c6928d3518ee234269ac31310ad34963848d218a52192268fc4371a3d342e1c98339171133d621b87ff105211b423b8ad1157e35e45309025152a2b847408a7c99cf012443d8b0d0ea6238467a8ce711a20c4c6858ba9198e212c2ec8b130ffe1e946bc8773152a13ac27d8ae10d121f442b64d1f96fa29f47cd89e3152a34667408ae09a17238467388d1104e10dc43d8cb115de))) (q (q (ReplayFast.packedGroup 6 0x3ff4560910f15714e060c28166a6ff3ff455f537d867631d29bdcabf16264a445865379900221a20c5c143028a062c071537795fe2ae4565902514ed4dd658b8b13152a2aac58688290eb62942955c46d25554dce3078aeaa6e3183c559536f8aca1554324425b84b60274218801b003e141403d936d82ce1ab29b5cb1516ce2c6a9b4c77716ce08745484f159e2a2c6a9b3cb1b26b62c1a99bd33715c14d960ff8f149bdb2c346f68a94a6c72c6c57786db16094d86887935995fe1b6c574534f952e0bec587533795de2c4c0578b0c84b74d3c99b801f0f461414218850300fa16c42aa87cb0fa2096c9ac4b9d973a2c4a12dc6ef22f21ab41f78229013e096a9afcb070caa2bc212dc20b0456096c230887b26762c6c5898d1716194d765888ccd16054d6e35a8624a6b345e442985e6a6af2bb436d8b02a6ab0cbc173534fa66e007c27585050862140c03d85650ace4d3a9a9c1d716254d3e8bc801b0d4a1ab437f86ef07d62c7c9a788b901c623d425884ab028e4d269a48c0f26954d3e99e87a3269d4d463aa8776a69f2c7c9a686b50c4a21cc6d1534d960233fc581534b95da33fc575534994f233fc53d5347a68e195432d8a74a68f2b9c3368a70a68b0ce41ba5343953a2a9c5528e1515454d0619c8b86a67f1a942ef88d0a67b4ccc58b533b901a4ce65a288990d6a2b2299bc705266b10c4352533399fe2c4a998c42700fd4cbe1c88399071643e2996c15d03220fda995cb9706e94ca60de81b707f14c9e1878484a64b06dc065811aa64701ec03e8432a6431e9c872531f8cd6196458386ed15e14c76225844d16654c6e414875b0f5a1e0a969c01725a54c662d885b70ea14c5e1968469099537265dc8ff90c563724312531589fe15c42d484e8a62701443458146a6230d2443c530f8e121c2c87c530d821e1942985c6490c9614d40848de092db243c025445d835a1bac046896d08b94c264b6845ea60f05d451e4f8d87663e32982c30f04ad4c0e2188570a6031c2c3848120a5e711fc37e88d8a5d320046a04f4383760fe475d82d7056d267e4cf87091e8623344648c11257f09541c792e90c8e3cc27a1c99f0e121c2c7a18111002a11f492e4f43933e1c243858f4311a611f42464f43933e1c0438588511e864afc4c6499fa6024bcc4cf530180364b3c980847d08fe4b0a980d2cf11b21e548c152f3a5e623649758e3325da1942979c47d08fe232c95f92c3091a026497990e1870a1e824cfcc47165e235497c8f4b086e11dc23e847f23864afc00a867b21c2267a97fc10b25fb0eec1c652fb8812341a97cc47d08fe006297bc24907194bc61df92f0a4f31f3c93c52f58df64772979c0190a5e4aa2086c47f021a0e3a93cc84f24f14bc623f92ef820e0e32976c53300894bae08992aca5d3271c1c79183255a4b7402052e78ce619bc53749c788fe271a972c413092d4b8e29a8e2108e611d424652e198761e72965c53508d611a496552df9792246296ec5330f414b6e1dc8c00a5b311841f952d797e222e296ac3fd15814b4e00a801913e54b462f281c10626005a0e7d1db063e09c206dc1cf01b54b3e0888650a59b14d4965c01725854b2642488471bc14b1e3858113258b1e5432852c38a6614d4960c01500894afe1298017109e3b6a95ec019002a005c01052bb84aa391432852b9921a013a95bc8f711a94ad660683e120231ac480852b385220a3c16d8332a5630b6c19852af84aa11f41c352ad909e21446f052ab91ee2342954cf430ca11d0e0a1813d030607bc3a188d0a31f1bcc8c752a786060cc2952c3c7098a131c197818f00fd4a8e1dd8c4ca1ef1aa4352815d1fe7161c03f476788261d9c24b8b4519460b2c87b81791fe53ae62128eb8a5432374617529fa53e29b41cf8a68a53f0ed41d18a9aa53b29e41da8acca23f1d4488f8746a5371f1443343e387ce0f8c1a38349081a102c5af529999b2423a94bc83115d13dd63cc8f750f391f2657888c1169210dc54f8c970f922a2284ac43921294a561578016a527214446952918eb63d92947c43f07bd4a36210841f00fd4a2e213842500fd4a262308386a4ab0b4492a51db859a476a943c39b068608b48d55285854e0fc2941c8d311aa0c342f28014a30b0fbc8d24049809246125b9c04916e5453e024914ea3cb01248f2400580920012722c0491c8934560248d14802f012400b40158092005200cc04900313d0e0248f429c430124710482180922082647c049191d2fc60248bf096f701245bd4bb580922ed2029c04900a501560248054975301245d4407f809201fa5bac04916e92d3e0248b4e96ef01245bb52818c22184c5cb527f80920fc41f982ab02ba01fa93ec35f06c61ddc0bd85a5123149ee3d3821f176e0b441af52798a561e6a93bc0490242005400c8017008a1e6a939c7530f4e1dca47dc3bf11f536c63318db0829724640a58924a47b1d5491e526f85c2089a930c3bf1f11497e1d390fca0f3012400c907899db0124382870719d949764698c3b071d496e3238118a12b0e7c84a52598e961d3c2d98606a4af012437b8c2f11a211ec5d48648a48f01243e585710ada1a3c029524388724252920c049169e1fd291fc6490ca21a1408a46ab8092109c21283eb00fe2dec2c386aaa0f7012400c907a995f01241c5879d195e1e6291bc5df245f) (ReplayFast.packedGroup 6 0x503aa3dc1ff272d4f561248387071e0efc9ea547990a2092c3d0547591b251d4352535ba73213ac21886a50de22c7c9ae93330ee63c2c439935b160151de565910f15a142fe85f9396a8eb177c4ba4b9197222a4aa39caaf088a2a62a38d2950fe951be3568f1700364712a35c15702c251ac03f546d958a348c56454678d4a519c356546b9fae0252a34c389070e01041278de0a8cf06ec9c0539b8a3218e285fd39b217e5172a32c255071d518e6fd86aca8c32c0c3368a7aa8bb2afc2278aaaa17f42fc227945ca8bf15942b18746a8bb3c4455d50bf954e3cdc7854501a17e14042db86a4a8b737ec9275459957e10fc5685457957610fc5665447802a059aa07c1211bc20e3a9fac89d198a382a9cecabf160a4fd4568425b906220ac584409184b6511ca07939d012216dc35884eb0f46141c3e5887b2829514637785e6a86f0c2c18282e68a1711cc285539d84b6511c9ce940f89ca1fe49c68b3107de1abc0e0940ea73b02442db85070aca4eaca2384e309ca096c35884eb273a21f4362943728ae214ca28942328b2118c00c86ff0bcd51665bd8425090a0c2c324869f07ed514623994512845515ea249422a86f508ca1b8648a8ab0aac3fc4da39b462c6a9cec1c12739514e474864ea8a311d432486ff289f005c9f2544d8e0251245d488d0a8972df453e4ecb8e0a212c76554498e021922a23cc8b012151169c682ab28871fd43fc858d10b5510615582e6a87f4ffca0c93fb15e150f634e87f30bca216aa1dccc915792e1e1d08b86a83b00742c7941ca8731b1c03f543783821bfc0e4801906261e8270acad515ce2bac70a8ae8a7e333249f88898a86b0cec8f35427813a509aa19cab301e229aaa18c31311a150be58f8ffd26e21892254c4a909561d3aa16c20b012d507e339865914e144664729118a81f179400c425b84b60244a0f869d281e0704645801f13e20062a15cf4b1df22b3aa14d39911324cf2a13c09f090d509655f8aab15a22c3450c8a94a7a31e84672539d813a06e44ba86ae84b7024427584311916007412d939d0d5e21eca1286d727a1509636286b10e0221eca11cb1f282f34e49a5539d8122322c9d48431086e13ac3d19417273a507aa10d3991131507e048843119160074a0ec25b0d5d506e5778b172833183c32c8624a82f007412d86b10f461abc0e088cf0e0a07243d0941599ca4e6444c8b9c84b706240dc81668123096c04884310ff20fbc35653878f96216a12dc09104b64e1aa09cac128230cec1b053c596322c5c8878b0aa70f10c49c3940f278a27c435253c588624f12a07c3130fe54fa65c693e90d49503600a85dd2455502e55e8b1125f62c5a6f4cb1315562c346f48a94a8132c5458d8ae3161e385458354078ca2192434388e8a7e72c449f98b16a80b216424651f9895647e29f1c64b27c61922a01c831157150066fd86a6a7ff2af403a8b1885ef2a7c17b8a88a7fb2afc03a8b1aa7f701d455953f995c6195c57853f795c62bc46aa8b0ea7eb409453e53f395be2c0c70a8b0a937331844dc53f190022aea9f7cac5158602bc5654d638676358a9f6cffd15814fae04f8480a7d325d42728098a7cf0e6455653e58dfe006400a8c6ca7c704449f0c52f00894f7e2aa84e30a6d4f560658116a793201c6da53a5962620ec586534988263de224fc4eb279a42c499e4091886202449e493951102024421893c90d4a4e5446693a5270e096c27593d508c2127c47584b10d5a059473f93df00321bfc9928b1f269205042b28690a7bf140c678856518d94f563529395119a4e1c47a86ef27a94f7611282e6a7b7003c53c53d998da33c29cad39511714f5e3e691c6a79719a457353c984b64e949e48431086e13ac3d193caa7ab006400a907927a733fc4d553c988624e1c27587a31696006400a8cc702da26aa9d3c23516d14e960488431086e13ac23c86a50dae4e9c43d93a4a78f2c945548393159d4e9e27586d7274d024621884eb01224f249e386a50dae21ec9e8c43727494f3e7fe93cd957633fc55e449f8956127c45c53c788624e1c9e353c988624e1c21b84eb0f464f249e5d39d0d494f2621893c796964f163568ee5803200547728504a7872c4c3aa8b9c993f2c545718c9f16354ede19d923a81234edc43d84310d5a4edc35280910dae10dc27593a49c2f061c6fd4091813611bc46688b91c2e061c0488504a7830834144538181924e029dbc30f06264eda9dfc341277b183c70653b789d61e8c9db93bb99ca4ee66d18b9ca6bb4d7458b53b7a7521e829dac0cb11d24e040a353b391864ec65718b1b161e3c7c70453af8cde2b72682cd0515a14eb62818507003a3b929d5c5630b62141a9d4c55509c6140a9d3c7a327354e964619396a747190429b53a195c22c4c5868c7915dd4e664069398a73f0c3c9b6c2ad04152dc623c847b002d096e9b6825b003e13ac21885030aaa1a940e092d1002e3cc45b8539d8dae4e6e4618f14a7331ffc5894b718382005c15681c916e14e5e9c48b18a72b0fac356538999fe2c525b8d17916e24e229c9c8c311824e464189358a71f2af48f38a6aa71b0c4c18587f4a6db007c282843100f64db2723ca9716362c3c58a8ad3064a20a4723538b92062b4a9c4cce50f461dda9b6d36d270f07040dc86a6a6db006c9b6538588fe11f400b5383a6fe)) (q (ReplayFast.packedGroup 6 0x39d41fd842303de0f340a3833706722e4458891e714f12e4667f8b90aa4b4db41288016a7a74f4c4fa5523854e082aa90cf9b1501547e46a88d30e0a3ccc42b551d84ea0c52a8dc21d152936d654a8db51625546604b8099012a5012a8bc82b2a2b2eac569551395961114552551197562b2a934cacd24d22a42a87c2b307f149364fe89f9249a00829dccb1f27721d5484d550d9076348aa85cd2315d5542600b824f26d952464fa809701320254a48550782c61bcc35355059612127c662536da6da005aa66cacd154e111424b54a3a2f202649b2c7f317d2216a3eed4a315510b5e16b887b0fb94d86a6681168e23027c38853379e2a4cdc9b09364aa07025c04c8095292d53f65868a9515564f2e4188ce2a23f09541c34e4785f62a5a3eed3cb05ae140c3e887cb27060b5c28187cb0fa2141403d843119164f2c04884eb0f46391c88f87dd28c7540c03a8deaa23f0ef4a314e4785ae140c3e587d10aca141403d84312756322c9e580911b1a1e8c88f8e4729fa37a288fd11f28c7518c1c45503957e2c347d48aaaaa0320c43c554fd943201d45418ab915822abc55d883125d136365f492271b1928665608b0f152e2b4c50c8aaca23f223c1e1911ea803500432553cba9fa4f2aa7fc7cb0a0553f643d82d6a9f720347e054f9951e28a456554f7959610e455253cb81220b5c75b84eb0a0a140c9d4807b00fa15943e894492796238c46a88d326461c1c8f484c509920f240f653cb9d6e4f2c34bc697156e384c55946978d2e53cc7098aeea7973adca6b86970d6a341234bcb05151a1a5c5644f7d9efa4f2c56a542ba8562bba24fc49f16193ade4708eb6a9eb20c46dc54f3913a1024a78cca3155d37065868aef160a370457054a588125292a77c1071bc153b69f694db1056344445f54eb8dda1a92a74cf9f1fbe22faa73c0f11eed53960d48b32a9c72ac421f8ac2a1372c4c575909b160153860908de10719537e81086289e3b3c7465c8abaa9bb079c6fd86a8a9b701d455d54d98196010280fd01f1581535e55f86b5156d4d9e8109366a9ab2ae421f8acaa99b06fca6654d3888a2abaa68d3571631533e4008902a99b06dc35354cba93e22fa8b6d16d050a1322913c58d244d532615294c786560b9aa62d2952859530e0208043002148962c69224a9832adc36d8ab2a97f0ea45694e178dda1aa470b864ea9170274a4587030d5152f6a5d86f329161aa2a5dc58d0dde1a92a16c7f5187650b442d54b98d521ab43828974a96f14345cb43cf879e0a22a5acae91a8629daa59caeb1a8629e2a58cab715fe4a4458054af951a49a456454ad90de0b2c43354ab95ce303c53a541fa83e2bb432d8a7aa9530f941f082f5053d529e559942b19913f5e00a815b1fad52962098aaea9472a745528aa718f22a7a833c90920cd3af60c38ebca94309e4261549b953a32d45525499849e0e3aa43cb0116d22bfaa3fc07902b6025c15a54779eda293aa37cab7149e27645649243154550ae35a8ae6a7bf131426483c51c9d4f3e314817d0c494d361a08aa8a25f12347988c1a85af322c16b809d209e25d42c385049b4703dc5244bd7917e504a478caed11e22aa216bcbd705ad031e063804097af322c218946f0d490b5e645809109d64cd436b82d70de21bbc37689750d5a2f5c2b1c7d528fa158a5ebc6d709d61414772807b1bf651942b1d3971e3a4f3216bcc8b266a1b5c04884eb05ae1f5421886ad28f613ac382870128fa158a478d16314f5158e6f78ce5097f48ec9a54337954e33fc55442d785ae13ac28187cf279d0b5e16b8c8b266a1b5c04887050e0225d4356946727be13ac3d185050a063b9403d807d0b2a15942b387cf220a21446fd833703de3cc409f82bb062a0954a1593cd097e14065888f9b152512fe58f934b17ae4d347b68cff143e2a4453c80dd0061127e35a8afe85af0b5c645849f0de6140435485650ac644ba24fc49f05ae521c04887a3097e1b5c37788f10faa525c27594990612368c64b87dd28ee3e7ca2fcb47157d2fa63f9830d0ff123c6a3f849e897f127c16b94871916024427587a30a02517c35286a90aca158c478858d0b0e1d240c184bf0976130403f8dfb288e0e2415287f505ce209c424820d17d152561cc83af14d12fa63ee88c117d25172a43cc8b0de22d3428086a50d5215942b185870e9206bc0c194471faf521c03f42d7893e024427587a328fe35a4a4a949b013a026c38181bf036a216c7eb94a3291e23bc3fa82d705a61324a5054a3813643ca7ebc6d709d63f5c3fa8981071e368aa50c7dd168e51daa4dc49f28fe35a4a4a949b1e023b5c38a5499a9321fd2a4dc49f28fe1f4c2aa85651ad2525432686d709d61e8ca4d81111b47368c3ee949f9062527655c8f071549526e24f947f1ad2525437f94970dae13ac3d1809728e252664138da3917e1f763ee8da2a92f331c34c910f25a5524e1529493012d51be6458505086201ec03e946ea92b35a424f947f0fa6158c2aa8ecb0e0e322c282843100f61ab43f9884d288d524e121820aa923331c34c880d24e5523e5778b0d160a3a1458d548d8442082aa45c09b10b651aaa44cb0d163651745f35487909a521615287f4a907058404a54819cd23b347e187071192276c3fa8309091951fe7668c8b0a0a10c403e87f9209e4a548e2547da7aa) (q (ReplayFast.packedGroup 6 0x4e0aa48d39929214fee9fb84e5003a4eac77285650d5a3c5c0c188810ea13b9604d8ee4a7ef1b5c85f93ef27b61f443e681ff193d4fbe37f870300314f6e9f68ffd27f6536c0568ab6a787179442c50bf8dde1bcc00c4b67a7b602cc272904f172212fc04884eb0f462d9c85f87050e0200649e187d10f9a3df499d8dc0a78713ac3d193bb0fae4ece4409292a66f4fbc56650bf96ce4f6c05984e50d5a057482786d7172212fc04890bf266e1f443e693b3078236129d9cc9f27324ecca89910f29214cde04f87152282138c00e84eb0f464cdc9ddc7cb27754cde283805700fa221c444864d01c610d40a383f1022a0c241c350bf89ca413c27587a300321bfc99b86d709ca413c00c85e50dfe1ab40ae9141003e00749fb888711120e241c380e326c209640a387cb00ad2d9e9ed80b309ca1ab40ae904f0dae2e4425f809109d61e8c9e187050e02238c00c9293217e1f447be8dc11c2a183ca8286390a262d9c56e50bf803e08943eb84ff217d4f0e9ed80b309ca413c5c884bf01224f0c4408889267a0fec94684ff2a3b327c9cc8e49292153b635a8aa2a9232c4c570952d160951d635a8b00a7871b5c27587a30032179437f93c3266f1f443e69336a787007c27587a327ee0ef41c3825927861f2c283807d056e4ee29fbc4e3003e13ac3d193d71f7d4f6e05984e51722024425f8eb70dae13ac3d193db0f9a3efa9edd39909d61e8c9adcf0b1f822a4299ec3f1060213128b6cadd27b62a4285fd28d27ee01fa772d3ad0d59159e32b865b14dd12fe05984e5097e1a922b1c3b92942325a25fc0b309c6139400e809109d61b5ca3a90bf0d5a413c5c894671e2e26fc0c188b9275a15942b385630e0a1c0446f88c91dca12fc3d082552a5e4f341fe8acf19fe2b3225fcce50faa51f46f784be8ac713ac82786ad275a158c8b687cf29d945b6275947a8ac71b5c37786ed272e158c3e79490a17f02cc2728b91217e1c043d1935aa17f02cc27286ad28ea2e448278091217e13ac99e93990f46226c7858e0aa17f007478b8183137e1b5c27590bf29224e5a85fc7a3217e23bc8b650bf8dae1bbc00c832d09860ee485f54919972536aa3ac0b309ca1ab40ae887d003a038c5c8904f0dae138c00f809109d651d438287010de20064a8e8851220a51e43d091410fb20894184830304aa15942b384ff2a5e524403f551d8fa61f5427f807f084a0ca445c88c926d151d605984e50d5a21f45c8904f09c6007c04884eb28ea01f427f87d32a3a0fec21195292a3d54c63ff952d90562982a8fc15d22821b5c3ec87d3003a038ca9686ff2a3d54b63ec87d30dae1c5434893a9049a09f4a9755298166138c2728b9128ea13fc3e984eb0dae1f6482786ef2a3f006412593971907320c3d0551d87e2545e15b94ab86120c343d0547581661394356815d10fa2e4482786d709c6133c00f809109d61e8c03f8507057e10942a088b907e20a8c00c85bf0bca1bfc3778b1f282e23d49cb947503fe1dec3e787a104ae4d2ca3b8c6f1a8e183c07386392546147ca558fb312e551d658887ff28e953fe5668b011afa29e2a63d4790fb152461fd82e6a8eb3c2c58853f9883e4fda926ccb924994fde15194c6a7d32aa42228acea6d719bc56c4d5595ba2c2457593af1aa94da6151951d05cd4cd616983f0a50b0a8c1f8524d959a31fc5534b91a09e489c5f48018866f0cb4a3a416da7f24fda059d335066e21ec16b816d01660cdc0488b91249a53fc440951f05c2140c3e88228a49b0cdc05994ff0dae13ac3d18fbf83fe4daa5cecaa715d6458c53c416d81660cdc16b809110f605b49f492852a5905b62758fbf2456413c5ce870502da36bc00b4b9d9f7e413c27587a3172239d41f882ad002e17842f286ff0dde1e8499b8ce50fa24da45ce4b919f7e48ac275816d8f4626ac0b689fc816702cc16b84312a6502ce19b82d7012221ec05995350d4902ce04882d71cb60cdc27580b31d6e1c04a8b924c8167024416b8e5b066e02cc91594ff2a050cde5c8833705ae0244a94953909d654cc2d5928b2a6e54c4a8b9490aa730cdc04882d7172254a4a9b84eb244e54e491593650fe6232445c9490aa73024416b80b32a5154de8bc86a32a1d54d62d5927eaa6354cc351950f0dae0fe415582b100fe0644a9a9531281954d64d18c8713e554ce35683ed0ff154c60df80ccaa2f1c1c0b28b79281951d6121831497230cdca3a82d717220244275951728f71b5ca3d5517aa5a0a9c1f88425083e1f543d1948d04560914a8b547585ae52e40ae81631722006c19b809109d61e8c3ea87d30aca159c2aa944928ea1b5c38286f1002e0ab41f883fb26b647cc0f780e328fa54be992813f11e2297467f8a7897230b5c9f48fbf24562e42a96c6a50d5216ac0ae807eaa2f545c12d88c12a26304ca95caa7088a2b32a8bcb0f162a2c6ca8b8c12a9030104021839107320e34500433785ae024419b8ecd0632520415980172a4f058c1fc5481866e520416b95272a531a942d58504aa4f1b5ca9384312455549e4f9896b117d52067668091290221142aa8e530a6d4f4e5888a91154e08744da53b987e20fec72453a98bc217943d04b9189d64f4a19bc2d7012213ac3d185050a0610c49d4807b00fa15942b387cf2456413c35280e304524f4ca9286ff0dde17949dc87a11a5a) (ReplayFast.packedGroup 6 0x1b0c3018746abc3443c57755df8846118c9ef83f2abbb3344988cfa326222d92aedcc9d15c557661a4834716c9575e003834703ee0f7c1f2843d02a157568b3815d2ba70c2c1f955d18032446aae7d28d08c613227d7cfaf10f157368968ceaab67243cad955cb8292358aae4c3fd07521252ae3c33b1565571619d8ab6ab872b5436d8ad8ab83185c43c55bf8156029452385130aa156f63fe8ef09b9313ec6e44d098c56189406f8d08ab770aac92282a913e956e604c8592ab6f226477894d6ab6b332455b42a984420aa417355b38096154aad8c3c503d21332ad7c58f143956b66068acaab57161c8bc55a98d6a27e2ad3c2172091430ea3d90c30029359e4138d66ab4b240c56755a382ca51ec60583f90e060ac400a55a1a2f2396c2c3928cab3f20fc28d8782ab3b118c2329078ab37303455e55298b1e54a2accc04d04e1565e946927eab2b029c054849aa0f7005483d55938b861e0a998d27f1d724cc2ac8d4770cd6293a137c1d50cf209bc396859d24e5563e75c8b7aa83713f4a0d958d8b4e1dca3b7c3f1055601fa20bc4170ede2272ac5c03d00761e22ac4cb7b21ed561e2c385bcab0b169444c493d883624f2ac1c7a309d635d4282558181ce193aabec6bf2af955fe3709048aafb475444e481789fa205c3b9557b9f66074c39655798b96134a674c83b2642279c8fa8ce90b9a111c0d6808d124a252c5e4823d09b607f443c44db8b9a18c426d851caaef06bc0f5c18303d53e7641f8f9caaeb087491e5573998a52e45d6557182221494022556f96023e044335569aad21a92ab6ca811f1a2a6aab5c6f30d5155a62bc87e0aacf1afc35e8cd0aacb2af4ab1cb491551556e0818040a8871d743c1424f9b16556c1279442a44b48942aec6510aba192a912c11102260104a62858d244a329aab0c32710dd557e1cc8a9caabb056c3544dd587be230414a8dd4aab708246c5555988120cec1ef555791d2555680586a8aaa71b944634a45835a2912aa8ca8307422a62aa7d28d25b155363f783f6aa97230c45f88312a25552612d88c0a6c30e3c1c383bb26c12d5620f8b54a7d34fa458c553faa7e2b82aa3c593245555160ae8434aa871a8caa0c4e9012d54fe35a8ad8a81b50345c64f879f0e2d2aa9ec47508e6005aa9dc3f9062a058c00b5539a71a070483c55359062300aa97c58f09d21fcc2f19364aa5b45e4159820b0b1a1fd4188885aaa53149427455238d521a940ae858300fd2ff65fe86a4aa3f14246c155058d623fe2a5cc6b124cd51ee0b28b8d22620fcc357936b032a16b436a543f852a0fc2a1cc163284744c4a11542f84b6378aa14c41f1cea548aa11c00507e550563a685690e952cf659e8098a0f3005483c53fb8c1e36c29fbd36b21ed4eae1c78a00a6df4e34744536b8d8650e29b4c9490ca13c3600c8de11e194bf623092fc9f0f162404c4ee58b120062743c07d1d0d1556335936a897f2c1c58d91bd15a50b5e170843481671abc0b282a70546011429784e4812302cc2db85050aaa141425f80b30b6e1ac404884eb05ae39a443e86c50a0e4dbca1144e58032058c35742d78a0a02cc9b485b70a0e1f3c3628f8705ae138c36584bf09ca1abc6fd801d02ce2fe47724f8781664da43628b7b097e16dc35884eb1f0e10c428394550aca1924a1153698a0a12fc05985b70d623e1c9b482d7003a139435781891bf6059c5fc84eb0a0e1f3ca1f5369816616dc7c384bf0d6213ac21885070aca19246b4941b0d8e01fca2a94209bd319243408ddc8a0b37a443d80b3097e37a40488b39086202cc2db8505097e37a435786c50d96007428385651f0e1ac427593690c92059c58f809d26ca505a9b4c431016616dc28284bf1bd21abc5bd93ab1f0e0244212945502c61f5442985e700320ca49b44de9897e024443e8de91d6e35a26f4d3f7016616dc283887d0fa2141400f801d0aca4eac21884bf0d62024427587a31ad21abc3638dfb02ce027404d81af26ca09643a7888f11da3c541c693f51bd14fde05985b7086212fc35884eb0f4635a4363807f28aa5052790cf21203d4f6e617873928914eee83c9419257947a626484c503d20f425c7ccc513551a5e02280410c9d15563e58506897f12fc059869f0b6e024434b86ed0e021bfc38191e90aca15543e887cb0c9a37845c7887b27052e3e5c78b9f16f52e3e5c786d4a3d302cc7dfc5b70a0d3c5e2fc8ae096634a341fa4697897e21ec5988091097e3adc059869f0b6e1ac427586d500f2063c0ca85070fa247a41f98696966312fc43d84bf016616dc0488b310e22141428386d5003e1f443e58079287a0adc4e993da96cf132444784c2966312fc059869d0dae16dc27587a3191642fc2838be90f963efa25fcb311e2e1c0404880b30d3e2d9c5bd84bf27de2e7c27184eb28f61b5c9cb8f1d117e209c7f753678e0a1c1c94980189e2f02cc5b386c5163e2cc435884eb282d2e7e2128b9e96cf2cc405986b109d650a2598c4bf01661a742db84eb16622d8c9128be9104e42fc9f780190e0e2d9c9b285070f9e3b9635884eb285d2d9e58f87070dae0aac5bd88bf26cd12fe64580b38166139425f887b0d4a02cc2728b91097e007427587a316ce3b949dd8f16a3d3238c26491e911a53c5ea5c8f1700f6141a772cb67016613945c884bf27ee4fec77287d10f96))))) (q (q (q (ReplayFast.packedGroup 6 0x125a459c18710fa22cc75f88f5030e1f543e9800519ca096c43e8ff715922b343ff8b2d0d0a348c5624ff784be014412d87a30a824c84115803b21d236e47fb8ce904b601445808abb230e1a1457586db19ba23140738437249e54aa8c3d28b1b8a1424048825b10a61e8c4ce85e91b3217f4437939524561ab435284e9062e0fb4a9d93d89fef1b248c6928b0ffe2aea75fc7a30fa615040028ce504b61c647fb8b090ffe3afa7fbc7d30d16061c3ea800504b6014443e94110ffe2b344ce8db90c064a2c55d4187800a096c3e981871fee22fc36b93590d0a3e5ca8988c09fef1f543e9887d000a33940c388f51fee1ff45968685230e4cb65648acd015a2b128c3c7d50f46097c3e98541000a339443e818711ea3fdc3fe825b00a221a418b8775041a31441158289077e0e44ac5932d00b201948c3841102f233a4a66518d8f461ac45bd82bf230e281c51f89c915922b3433581d72ad24a3a8c3c5410f464a3c990886716b2194c342803b015600a48c34ff791721ac43648b7b057e3fdc5298a1b15962bfc58483a90ffe19ac7fc8cff16b208cc06f8bd110ee189a7fbc25f00a21e8c8c68a07147e27245648acd0cd61ffc0eb8ff72ad3086c34289cf1589463612d85410f464c8401d8be521d23fdc3298685230f33a45808aeb0db60dfc3108f3f118a111c8474ff7a51e26743ff85e90c12175c5808d210cd60dfc5754e17852a2ec20c3c7a30fa615040028ce504b61c640c387fd1c2e2c2475fccff10ce22fc2ce85c50bf61f844c2897b09a5385e3fe9410830f21f4362800504b6339445c818716121ffc45f86d72ad1061e3ea87d30d1621f436280511b8a267428487450e6a1aa43248e7f028e04fc1df9324800b21f43e9800516162b3c0c3827516ee10b213ac83104e910b6048928b0d92161cad595872456156427489f4830f00145858831159e21f40c388f503ca2d3c36582af04e907965858831159e21f445c960f04e9061e585883110fa1b140c38b4f103a079413acdb9157907960ae90f70dde1bcc83c82b107ed061e43e86c50fa60244b03952f297652f483c936f1baa2af2002c87d04ea22cc0f2827507f6582c3e987d500a221f49138d8d1b32161c9458ff71c2e417c75f842d031a061c0c880051d8239e40df86850e293afe17082dd0511385e4188051077e267471b8685155e2adc54c8ab30db647220f2c27510fa22cc3e9868b04ea0fecb0587d500a221f43d180912c0e4a2c7fb88311c2e10b40f28191028e04fc1df80e71c6e2abc75f8a989fef294c50d8acb29aa2ae41d4833b06c2037c8c68db89c2f20c43a982dd05c22f948748c511b8a08ac28482891c2e0efc71b8aaf15662a64acf8519088a2e6c6f24275ac1621f413a88f511721ff45a7816b055e4cb456594d515723fdc1d483fd230d4cb63e985410faa097c3d191918ea620c43ba802924e643a443488672b1631446e282c705da16744d885c309a233445b6892712e22d94490895b047a147407a83271d7f11146f24b2da65a1f4a157c15d1d7e459a13ad60b10fa1f4c3ea82752322079415787fd165a50447fbcacb29aa2ae41d483fd06760d840678ff7032d50463e9868b265b1f54028928f90621e8c43385e913392cb60f280790d16014487b86ef0de62cb24cec7a30ea620c4ac1899c855f46440f2807b0d160144048952f297652f459682af077e4a3c5658dd515714a3e418927d9c6e2abc60c8a98855f05140a38de101c2031c157942c965b01ecaea927f1bc22cb42425191969e0244a9794bb1b1a161c03f94bd2c260b9c14a82ab054a470c947867a84eb1f5443e960b0fa61a2c02887a3041a282413a828324fa01e40f28227028e033c99691910ffa2edc5658ab925a30ea41fe9410a32307940a3818500f21fd43fc91910bbe216c8c786ed25a23a9c6ae527d841a2d3c5b18d8d244e49042c3882710b601fc9b7938d057e08841c38097278e37bc05a8bd521d238dc5018ab915321d4c5db927d0eee13d47308900ac1721f43e987d50f462dec36586c5057e5834b0a842505ba585c1c883bf1bde2f54b08960aac2f0144b0b8288ac330ea45655617ac22417c5658db915715856b06887d0d8a2dec40e82bf0d961f4c3ea80510f46583cb08961305520b9cb0a828907220efc6f78bd52c1743a471b8a0315722adc5578a9921ca111473091c90476582ab0ac87d2c1e2dec40e80912a5e1b143e987d50f4608ac021830904ba50f49128103249e10dc87293591189584e40e89af065249043fc85df10b558464138fdf1062490455c8295251f0ff419d928eac1f2dec40e86c9288a4cc26eac43f07fa0cec6ea560d90fa1b145bd881d057e1b2c3ea87a3141209d414182e124821fe441385df0d42216c1fb82e9271a0e1c9e38def17aa38dc8748a0315722adc5578a99088a39848e4960b98ba55fa5e5c8391795499e9338a34ac1315fc2c1853eac0f180cac34ce999d23972b02d52b2a9157aeaf58748aac30234847895f2ac1580e57f865f15d1580657f867914ed57fe43c95fd86aa1ddaafdc6490a4a0ee4afccef30e62540aafbc6ed1d8946264c886c083fb230443c82f903fa4622afaca09051157ce586849f1b1157c6170936eabdf2b44a7a8abeabdb1d1caf5c5590c9157a653594f514d9579e6188c08abcb22643fe9444abc7) (ReplayFast.packedGroup 6 0x3d946ea8631158900b62e68aaf1566470c3108d57181e18dc06e82e91242168c67d802c8e6754bca5e9227117249fc9b79445002e5034ac4803f0e661cd42b749a58042001443e87d30faa269477690898b0e3632776c09117ae54a4a458bf12a6a158e91386a90aba393c4748de1271a158a731cbf1117249fc9b784ab0392511400b940d007e43ca5ebc8eb2c0e19f445c928b21b126963e980912a5221f4010800503d623d445c8d8d1062161ca45928b18062692596ca6b0d3a03745eb49a58d52157406589be83d70244a9496070dda19f4a5e86a903d657aa010c753000a21f43ea87a30d621b245bd86c5057e00845f2958b134a2fc44188dc521d2084445f8eed0b9a2cb45738a7115661b8406e83af205a3f448004b2d9aae1b6c53a421185562d8c10849a58ea61b1436486b12c1e57a46ab918d158a40e455940c99b3218242ec87f2804321f45bd82bf0d8a1b243588091000a1f4c3ea87a30c5a54a40648bf1065e0084329856b1062084445f8c51045620c48748dc50ea6562c5f285cd134a083410b8289077220c4596902d169255fc5514b2d956e2a6411d957e934b37142e6883121d231443a9958b17ca15043bb84d10a3a25cc4bc8ff919ee08dc46081ad1215084619782a905560f3c17389a5041a0ebc1088cb28d3b0ebc53543cf85564912064c0050fa6583441880210ad631441158c0310fa583c3e980912a521b2c5bd87d5244a584c1e7402180421bfc34e936480431f4c01085610c9100863e9887d0d8a1b24731400590fa1f4c3ea8005078a061c0108b0b1062032458881ff0dae53443428b2d1f2e2aa48fa8b49086e2af421192671fef2dec455832f09892cb6596802101923afe5888b0b1c9b20c470bce5d0dae499a702c57914692cb601080c916222c2c3ea87d310fa00140c383c50d922dec5f8832f165a1ffc02887a30d0a2edc72e820d0dae0b9c1448f971a230c24104825c8193001443e8021161603243ea87d3030e4d5c6434bcb88462dec197952f2b7527e67b28abc830b48ac8bc952f13e903263ea87d310fa00140c383c500a21a140c287d50fa621f4002818700422c2c04880c90d0a3fda064d5290d0a20c41e280510d922dec5f8832f055256ec4fa8abd020a050c0a28e7f03ba302c00a89b32ac500863ea87d310fa001401080c91612096c1e285f3133a2dec45b88ab065e50bc26245f38be6267651a8cb90af234422f9c6c916f62fc419781d70a0b083470b82e68193061c57f8a1b14a60f14244811d0a82032432985690aca1a149ac8ae90c1e18ec2f980e70a0a2d3c0f18e79019e18a427a91cd272622fc8b881a9179514161e2958717e2489c282949d0716383c0e4924e8a0b49fc9b784650d3103260c38aff078a0144064935915d2580c4ce85052b062d3c43981e30c76039c0a2499d9a8a183c0738639028a14240e28e048be727743588b7b057e461a064c187078a0144064818590362d3c36581e3028e05140c285f28193061c57f83c500a21e8c0489529019226744d1c42317e210ac2c386ad28ce37ec0a1499d8c5a277450d8a53023a3634913858729161a649c6936f1f122ae4552949d1d560e645a4844f0dbe4222064c3c50d621b245bd8bf1065e19ac15489a3020a050c0a280cf019207743138c0b10e621dc34c94c91366083455283991f5d008601088310ea61f543e9887d000a061c1e280510f4626745f290e918a237141158e4d0ffe2c0457586db19ba567c28c88c501ce2e6c21b8011154d26760c380510d0a27e4418848904be1e8c335928f10222f948748c511b8a267428485e90c9221bc36b82ed064e1c947d9895a93f32c043ff928e80431f543e9887d000a061c1e280510f463afc32985690aca1a14628822b1c9a1ff40108bf10d92561a010c8310f4631441158be50ea627e40104e4d906239345db4021ab0e54bc91388b90f4631441158dc50ea6562c41890e917ca0f14244825f231a008403f816b03c643cc9ca8a09252a0a240cc8157062e1aa443788690dae17c440888c505f255829cac20b0fea09fc42d8313098543ce1138289065a12bc42d933121e5008641883c50912047415f832f05520a2450487f50042216c28d91870db633741748fb329ca23128c6cae72726183c21b8f6526622ada4fcc3c5091204743588b7b057e207419782a9051228245b18021230e27e2010c021248a2acc5a49393153e10dc081838ca30f1b6c66e91df0e4e05d45a149f993f22b9c922860f20cb3d9455b4ebf8faa1f4c0288ebf0ffa4a3a2f9cc0b0c121ab435484310be53afe75f87d50fa621f400281871fef01440488d8d1b323e9c2b74d659aca042c258924e9d7f1f543e9887d000a061c1e280510d922dec40e832f18a226741158d990c120a242ec8a090fed398e6e2899d0a12398c3044d2382ca0262459c5bd115b17f49b24187878a014436288eb03d21a2c4d4941520ca1bbc3798d5d262e3782002c7d3000a061c45688b30d0a2cb69ab81fe916722b40c3800516222c2c72e91f50dae53447cb93e8915b061c0028b11159e2c2c12d87d30faa014443e86c50d1636e472e91f5157a1b5c21b93e92422385c1f8928b0c06578c45680910b7a58242b74187800a096c3e987a3030e0fec75f88b315962bfc58483a90ffe219c45f86d726b21c8c3428f972a26)) (q (ReplayFast.packedGroup 6 0x15ea216cb1510521ffc56987190ea628ac53185410f462d6467f932110ce085c27e84f510d2360c18e85c30bf626144938971124208f490c851c804300145878753163228ac531887d0fa61e8c01087fd169e05ac016c27d067e1e32010cad3297e008453f802d01ba2b041fe941280432b4c58794bf0e3228ac4f68a63112a1e8c08e802115820cec1fe8cd31fa249eca0980d704fa08cc4078b6d00d624fc4c886c128322bc49088aad19763a4413ac19d03b107aea97842d1b19017e47586c50122581c96b402d8d8a0244b0381eb25161ccca9792270a7d008636280912c0e4a2c399927f2a5e489ca5e936f090a484429f40058f461f5443e8021000a29ec016805f0a0a3afc5818b110ffe2c2c4188275159e2dec16c82df115622dc46084371fee4f7c1dc83f52ac91f26269856392ee257a06cc6c50cfa0362282c02110fa1b140168ebe80bf00840168b11161621f43ea87a300be39343648b7b17e20cbc58887ff16161d4c3ba8b11161620c4282405f80421e8c43e8005005a017c5818b110ffe2c2c4188a7b159e385c13aca5b14461ac40f2c66d074e086c5db8cad1ff208cc43b8bd080bf1b1475f402d80422c2c0028a7b10fa1e8c0168b0300be2d3c40e86cb03ca01240b587fd0ea6296c5118275157a3d94309827d8ea61f2213ac66d02ba43dc96c86d7155209d48a58aec84eb302c356959d237107965678275030b2d3c365827c80bf0794048802116161d4c43e87d500be061455e856313391f265db82330ee506160c2858f0f91158e010805f03ca02440168b0b1062001443e87d30faa54a4456807b0856522c6018562915b21f445689a5a1122fc2456c7d3012254a43ea8d8d244e161ca45807f03da158c83c832f2a72532414184c28f930614216c587115907960168021161621f43e988f5159e0794216827480bf00140108091161620c43a9887d0fa61f543648b7b0d96039402f8bf1065e2f2c1548abd16922aa43e4899da76e2bb23e4d52913ea0abe088855d0d3e033202fc021161621f4567960f04e900b60108b0b000a21f43e9802d169e207402f8aed169e05ac3fe86c50e321d4c53d8a5b13ca22543d1860f0f922b3c21582af13f11f263a9877309fa0e9c06e8d571ede483202fc6ed0cfa56246488275159d00b643e86c500422c2c3a980050fa60244b0381eb15da183ca979227297a41e49c6933113f100863d180210ffa017c50d802d19ca096c584877310ce21a451a8cb91182167461b90d309a6253c4d6402d8f46017c0028a770faa1f4c2a0887d004200b44ce8aff169e0ebc4ee8a1b14a6037400987c904fa2ae24cecb4f02d629dc4ee8a1b14a61ff444a87190be70ebc06e867303fa21cc43a926a83fb2d643b9821f03f9017e3d187d50fa6150400280210ffa17cc4ce825b0ea6097c8c8805f0d6e26924cec7a30fa61f542a080210be6096c3fe825f0e32017a06cc6ed2bd9017e3a980d900ca016402f8067176e49cc43488672b163714628821705da170c2fd84d1130a262c493897116ca24844b0823d0a3a0cfc1938735873e110c6d945f38f461f543e9854110fa00843fe825f169e05ac8c8427d96ee0aba06cc83117ca2edc93990e910ce371410f859d01b107f627e823300d646247fc40d98b8640ea016c25f0d622dec362881d19ca26940164021800a21f43ea825f0fa61e8c0108ce504b617cc06c899d161103662a080d904b62674628958b04b62f9453c8b01075e1cd406e801304b643a40ff9549239a1c7437082f9295a410a06cc25b0a8207f41fd80d90846267453c94351575036612d8be521d2562c6e28c5104fa0ebc4b490fd14ba13d40ff80d92a9107f645c88eb04b6267453c8dc518a219cc28495f715d6567c3079275143e295c12d960506d207f22f9c02104b63394002887d0fa615043ea87a30d621b144d28a53143629dc5849601075e32cc2f981d71ff233fc43b8acb17a208ca4d2c25b0e6b2f94874958b1b8a314439a8a7514f219ac3ff8cff176239748fa8ff9136213d4179920a8e6b0ebc06e8cb3002640d40ff897309b509f65368ce914f10086048800510fa1f4c2a087d504be008453b83af005a09f45748667165a1cd457f89dd1436294c4d28ab9067648ec3ac87c8965b581c607860f134a2ae419d8f650eda35ba4d2d28b24fe4e3489f92270d3109f63ea825f0fa6150443e8005004229dc1d7802d13ba286c52980912a52037400981eb15fe1f2455c922726ca161c456827c8f930ebc19d8eab205a335c8e691e71ade0b347fa427d95fe2b2c47a903911724a2c55c41eb81222f5c0f5402d94ee0ebc4ee8a1b14a61ac45bd86c5057e2bfcb0080dd1966004c31590351f4613f44878cd1009e0744096402181221f4c01087350f461f4c3ea825f10fa00140488021134a00b43a98bf1117254bc913941f11d6182429f86950ade09f45f288ad1062371462890e9231a2cb47b287c90c6222fa596ca6b15664dc434e80dd0db633740198013118a03ac17c8a48915b489c5f8927f08ca398a016c02d0e6b161c4569586805b00b447a88b907f64a2c41895e9286a2adc55986db165900b63a9941f2b1600b41fd928b2bd220c462890e9286a2abc5599371271e1884acf833903f900b63a9958b17ca54bc91394bd0a7e1cccaf488311b8a43a41d788bf005a) (q (ReplayFast.packedGroup 6 0x170426982970ac7158c1934b8b805a15ac5c5882727322264358926717ad00b647b856b0fa61f5400287a3230e209c42688cb232227a45138a5f161a2afc5828cc70ea643947e281990f0608ac64b8aab005a0d04730823b24162bbc307851b0a322ccc5cd80d5244f20443ba9225858e21a2016c22b0a12325c3a990890d622c143358abf14be289c9178651192e161c0848aab0daa29f41a0816b074600b406e9198a32342c48c8520b8d5206dc2ae5191a9ae36228c3c8f70ad600148c89186a373460455b4b858b0e2e12693c55d289237ec2928d26a32315ac5c5c7d5000a1e8c5c588d8a31b08841058279055146260dc88d8a30f410c46c514b99ae423a821c46f08e2331a762c32f098526464068990971723dc2378471095e12ac00c80150d32048400b803f0ea64f0467c456b8faa097c3e987a30b7e410c67293990ad63b145c5882722962c34589908926662da45d880eb283628d41b484d303f608f48c2c94d1305452e821856b000a23948c24b8b800a1f4c2b5860111ca410c9cc8ce50f46452c5868b13105228d46c18579171546169cc8ce522974364352857921e6226c5658403157144463299111283d43ce44d8f191c15436635893f49d8b14a4762456ba0864e6467287d5000a15ac86c90f32b6e4222879c8d90bbe1abc5a5818928b54366672939911964aac6d990891132127c85bc8292ae5422655f8aef21de2aaa2b5c8f720864e6404f809d0fa61f54002855d0a5248bc32485df0d0a15ac46c84af255612ac91f88e900361aa412e86b1051222641069352a0870014425858d20863024839c5bb0d49410e2c6800510961fca81dcd5715dd40e623d947b012940de0d78183288d3fde35a94f29fe706ac8664eed8366120275fc57f00fd0e862d686ae85ef0bdc54483a1153d3a4620491c29cc72c2c3a98aed0c1e340c55e4e4d8806240c1ef87fd20e5385e23e90789bab28a45494db395d62aec8778aa69acf0d1caee4d658cb22bba67dca532b7e290a674c78906e221e25ebd47516252f2e9db8ad4972311f44694b778ca62c7ca2487011be2192a596c47f198d269638081bd0372269435749f9a7ea535ca3a88071206333456449a58aba4da24c8c991198d268e1e284ca93233bc48e1492788f2345404b48b79de22d14557478da8fe059a399c58f172107ae00a81ea8be71c04468456988e21c1c46b42af95de50ac5628c0d156507ae4fe8999140a56a46064187820a0102050c8cd230a1aba02fcb652571008619d8ac0800b001458787d504be1e8c0108b0700be12240508b1510521ffc58c8a2b13da298c33581d701d64e5c4348b6909ea0b1c19381f512b2256c5b28fb31ff102860028b0f1456298c43e87a301421ff45a7816b005b1d4c01640eb906a4394176886881430244002805f00422c1c58c8b0f145627b4531887d0fa615043ea825f0f4619ac0508a7f01ba0ebc009818703d62b04a09833b19ae10146b79037041a243ca9792271b1a013c2c38129042209f405a80eb13e62bc4a4594c48423203c1578cd0830f29fc1d780dd002628ac4f68a630d621b245bd8cb30c562fc415f82111f4613f45608cd719a10286048805f0042001458c887d0fa61f540c381eb0142269445c40a1830e02849f392271c1e4b4c9c68fac81432b0419d87a3161e1d4c51589ed14c63f4493d80a10eea49cc10b84fd09ea5772050cb070f462b0419d8b0f24f63f440c3866b012228ac4f68a63101e334415780cf0e660282216c569028d02868108af1161e035c583833b24f6298c4f68fd119a225ec33587db0ea628ac2f9842d0c46085c0508b648e670f1402895290d0a268c0a3814303c613040828dfb13e61ab41548ff2855f004c1b18fa30ee218a20c3c3c50f46024458786c916f62fc415f832f0552061c56082af099a13140ee938d2a5e4b4c24389f30b1a040c50e8d6707150abe58387a30cd61ac47fc811d012212243a98a2b13da298c2f993e70e66189431384f5019e037c1578af117a622b47aa827d16da334436e878d16ca2ccc11b90e4915b2d0c6a2478d906a217485b8b32855f54a415789f28e67014481086851ac917ce583866b1ff228ac4f68a631fa209f4407842d042e1dc4684442d86761d4c7d7418785560f3c5b189f280bf00140108b07161e1d4c58c887d0fa61f543d18ad311ea017c58a87ff105252fc67f8b592642219c275820d042e087c11585e90be221a46c18317063a142451589ed14c6150412f866b2092293453f8051051215bc1df8685155a4864578405f95a62c3c3a98a2b14c61e8ca5f958300be1ff45a7818516b249cc0b58ac107fa504c06cc0d70465017e5838a2b13da298c2a0825f00be29fc33c8a4c80bf014458787db160e1d4c51589ed14c619ac02f88b907f636342bc8d990b0e4a2c560941306763f4466980d724f608cc13e8217101e3424668861b12f62d9405084e115e21424342856e80bf2c3c51589ed14c61ac45bd960f1ff20afc5608fd119a608cc13e82170067203c6844021800a2c3c58c8a2b13da298c43e88950fa61f543d187190042061c4758a7f01b22bc41d78667204203746ab80330026017c58a87ff1052360c5b485f310d205fc17690fd1491017e38c88950f46017c3fe8b4f02d617ca010c005161e2c643e987d504be008421645059ea2) (ReplayFast.packedGroup 6 0x2c7c1fe83410ea63dacab087729ed734bc06b8f6aa09351ac95590789b4b36942ae4f6b9a5e037c13e40d19a5e034406f82331a710ae69dd82b89c2f37445c1cb83000937460168b17101a2af400288d90f1a2d3435481b9120641e42378ace8f1b374458b42b99c2e2362016c005005a1e343e482b89b67334c5664d9fa76e2a22693cd6f14d9349655b8aaf1afa29aa652c5df0b25270e5758b8914f11f9658081d514f11f268ee86c511ba270a15cc7d30faa1e3401680050f460ae43f288df1cf62c7c3e489c38d4a177c69a88d48f93237c6d6848904be1ac45bd941708520cbc15f9447104e46343e487fd11aa34d418985df194e006c15e82e7041a075c6d947c999ca270c3f087e310d2219c2cb85c105321f2419349c380562c2452b8a1f15d6273c5db47e58f1a0ae4a2387d30f461f9465286a90d4a15e42ef89c3163e4122652c7e50f1a0ae4a2387d3005a001435886c90d962ddc58f94171b3e46325bbd2371a4d1f963c682b9288e209c3ea87d3000a1f9435486a50bbe34d442b93d50d4a15e4354855d0216039c6fd807b0b261494a248653146a53fa3f2c36905721f5412f87d30f1a00b400287a30d621f9458f941716ee339419d8f6522360ea41fe861d06c11f964538e7a85731f4c3c6802d000a1e8c46888d911be229c21b913f0d521a940a4857905724fac4e18b1f194a1f941fe8d2519be2b2a4e1c55d1bf6032c03d923f0a4a164a15cc005005a234445386a50af21aa446c913f086e237c3ea825f0f1a33943e987a306d253cc77282b9163e270c6928f650c1e5592692c33b19ca2c2452b8a1f13c22c045668aeb1ed6183c1d48cd323ee2f4c18e8fd52b4d270e4e28ab914762adc55d8b770ffe21540eb8b691f6603ac10b89c285731574085920b01ce04441c28dfb0082349403c86530572082c10681d729fd55a6566839f154d41263f28ce51b66559491d834119be2a923f2cce515722aec3ff8cff03ae20a482482c30fc9559651a956390522ba2824c02b19ca280c55c8a3b156e2aec54c8ab326e21ffc27a88291cc203ac5b48bd320922e6c36e863aa82b48ec5624ca5a78e37bc65293cd282a55863118360994b37bc6524db399ca36ca6cfcdef282e4f1c6cf911b8056446a6cfc3fd1b3d4fae04e93eaa237281c51f911b1599367e67283610c3a3d92693c55d1a4e1a146cf8114a9e711f446c54c98a36360aa0aca03157228ec55b8abb155e1ffc3358ff917a209f29ddc47f11b1446e88d8ac4a31b00ac5018a3b15762acc88dc9cf03ad40de04e801d0b12059c3574f6bab922b3266fc82914692dde4e28a0315722adc55d88290cd61ffc0eb80eb0436085c9908ff909ea337a3c6c78d0fa922d633d8cd323851e3601680050fa61e3446e86c5282a4774425884d206e1aa23c6c7d3005a00143d1878d104e212c42688b511be36b45bb8e7b1bde235421b84711876005400b80191bc21a6488d91c3257a43e4997897d006a25bc990860f1cc208ec6f2875324f63f4407c8bd31fe922d6002878d109a212c3e9802d116a1aa465086a50292161c3f687f11ed637bc9dd94c9227e463445488d4a99319eca798d62a31b055c0b0807f231a0252905c55d241637829ddd1c3241653327b5cf6b187600546f089bf071e232c45c4f6ba27e06dc92748b5805a0014426884b0fa61e8c3588b7b114e22c445a82bf16ee39ec46a8437283a4eeca648f6a994b32941f04f6b904e27145018ab914762adc7b591c3153219ac0cc9321047208ec3c190490be217343924bc1892a125c175819b17814eee46a847f270a005433d93bb23853f5e46f88d08f1b00b400288d111b2229c45290a50d5232845a6913f0fea161c7eb94710f1954e62d1958c994b5334a9c8439159632945625539954a329454f54f38cf610e487c54cd9572329455954c9a2122b2c5628753276d359e27a8d66a2130cec66983fd2b9208341ef83172211531618e8ff4a7774af466993bb12fa00d44b789cea97b2a448958acca0231ac49f84c7586764fc48088c74a8ff2eac557545b8bc6177c2748098a88f027404d8856a85f2394597541b8d020452a09cab915622acc63c8abaa82324fc0ec53df91ca442a9e0cbfd272b4dac3524b5f8e7230ca40ac81510262d7a76bc84b1dad4e4e9b5918f0d494dee57793578c1e4dea91bc5e3246d4d4e0658d9f0d5e16b435453338af23c6295cc52928914aaea388fd7012d3c663ad8f1897fb163450e4917a5562362016c0050f461f543e9825f005a245c586875311a239eca0d8bfd165a4222947c313230b11c48e18699257a43e41a08ca49cf715ac46a4bfd8ea6209c3c1850921ca16fc42585df27322c4c999922f211203ac4d887e106d208f48c284d2965b23541898b2c932316346044917800a00b446a88d10626245c4c881b91cf52e2e28c8b9a922f212c2ef939917f915ae18989a50aba2ea491b8de0805b2e2c5868753000a00b44728ad1157e15ac3e9891715de49ae3078b0d0ea6499e7b28abea37f0d048df4917961a1e8c33e94490c9614240738783104e236421b89a5198e11f45558341122d464603b86e89717001401688e51715461e0d981bd02892e2e8588b47155d0a5e4068902805b1f5412f87a311ee12240168ce527322e2c5868abf162620a4075933310121f843f1886710d2)))) (q (q (ReplayFast.packedGroup 6 0x1ac46c851f9893e37ac476802d0d12224c1e395b71ddb23b4344889307920f1c0298eb7191e4f7c23791f9095215cc3008019191537ae24f802d21622ae48c68ab31d6e2384468882706263c14558868926923bb455c918d11c2224c3a586b11bd6355c1e58a6aabd70a5c56555bfa21e40829b4c3c11c8d4d2624f802d11260f047238eb7086e4d228dccdef10f1003e1d5800e9b9340845718af114fe3894556439d88720d041ce8b88893f3724332936923720f1cadf849f0d6a20346bc8a8cab7f33246f551b9a37237249b488e3005a224c46a846f086e234473d937d02921abc2ef91fd251d4da69b486651b9128c65188a6aa8b32ae456595bf14ed4da67fb8b47159147f63418f0d037206f49b486ae9a1f2abc56684091a1d392e00a8019194e329403d85ad23f937266e493832b3a4e0cac38e4b157e2c6c56894592bd6391a725d3831c8e0f041e58def221e56b26e4d5f3005a561c6e488f3112657dc55f8b1b15a251643a990251c961a1c53e55f7a302561e5828aff221e2c1a9c1c3c727053726af993832c022afc58d95a70ea61e946e4948b96922aaa6e4cabf1c96580c53e866d1636297c51389e92bee52445708a611ad2366c3fe8811101e372465086a52b0e57e42c6948b08d2331a6e4c6b11b91580e01686872bda2d7ab00c6b52bf733248c655f78d06192c32495fb022614a42349496abdb1a3c0288d691b3615daaf5d025079629f2af4cd03154557761c98766abb70e9c3b3559d893e5672ad6d5ad15a556fe19d8a30ab5b28c453f559d957256b45864f5b960e2a345808f5b154550965738d5714e94a6673f813ca0933e6c542455d95123e6c575402d805a21ec2ae4f51822245ea69fcae3204234fa789caeb19ba2c02728d2991be915762ae8b0d21622ae2704cab9161a127c6644dd9958a4ba45754ca991a2212c59649a59bc200540c5455d805a37647048ca9134a1f442ae86830c9237c44719425216237aa4d2c9a5005932a67048def1bb200b465487d11ca22a545558395046a3c4c82490a89e273e6c5894e51805a37bc40687530fa248ec6bc8a889953376401687a31ca22b845778dc11e26209c6544e519c1237bc3a9923b1ea138266ec802d0f4639ec7288e091d6e238421b88d12b3a1f449a48a95165a35e44259398a69342c45419349155d5676413959d104e42c4999cab320173c145584e51805a39442ae86830222044c32485290a4a37c46f08697111e11f47534e51805a4ccc5af888d11aa352c6b9847f1e19382670487d11ca234166828abe9ca3203485894d71ca138263d18dc1101a42c47048ab09e2b443c9dd8ec915c537660168e470fa21e8c6ec8b771e2a480cadf957f20164632adfd01b2976181a78ad57f221e3c526ecc02d1c8e1f443d18dd9110e2d7aa04d409221e5242adbd5b7231956ee3a9910f101a576aab0c6a90d4a2524a034dd9aac237046ec953eab6f518c54b8aad072a28b2723d3fd231a01d472355ab91325242ad3c831163556765708f1315dd563647684c4ab072afc58d8b0514fa2b44a2c9024aaff2b8458d8aef10623c4a81dd03b14f955ce2dd8824aac336246e0551b9aae29faa7cd46316362b045168a96a8d7546c5db543b8662132a9ddc25b10522c52999c02d16be22344fa52ab8b52181a4d2cb5f111a23544fa88d1134a35cc1898f0ca49f13ec5714f1595c613ec78a520ba21e376457152038b0e1b0c352518da21e2b0288dd38d090537065828aef0caa2b8427d8dc0a093238c46a88d11096410a7a8cdd915a939ee4718b2e9cc753e455c4e4ba76e2bba70bc20500852d7e5af864a9ba32bfc5848b83999a2c325bbc67f18662d7e324894904cd2ce634c92bd002e005400c8f05134d27d646889f511a915a6a23856893eb48dc69a42b9a9d62d7c133c6a524061aba068c6b5287500b60168b0b04ce41240168abd01a20ae458587530fa6001446f8dad1cf62aa48778aec84cf034415c802d000a212c426907908e2099c3c6c8df11a9099e0688005005a0ae4425884d20f21f5458b880d04ce328435486a502c2055c2c387ed13ea01fc1978e4b0551099e016878c81a300b40688b110ffe2c2c70b802d157a2b3c0688dd10d961b2400287c90572511c41387d304ce2aa45bb8e6284cf1e8c3588b0316221ffc58587d3144627941338b3915da505c27a84fd1b063c645d8851b09a60a6c7fc8f509673296c51187a30aba042c0f28a7a8ad73284a4186a881a300b456782b9000a21344259079170615ac58587d515da2af456783fd0676213442590790332209c3a98a5b13ca1e8c0688ca10d5244fc0b081b713ea07cc9278aa9278e10e46d28b3914921e0a59cc31d092903465768abd159e0ff419d8a5b14461ac43628b1f16722aa49e384391b4a034259cc84d109641e423f8b388ad70ae43e9802d157a00142b5855d02124a840898a7b16062aa485bc43920492e0e0168acf157a0a5c58b42b9805a001415c8b831fae2c2c824cb17216e2c427b5c0df01b12e0e01682b916221ffc5858b831c2f4ccc3524b83805a2af415c8acf1706374658887ff12062c5a15cc0051ba23f5c15c4da581ee0dda15cc02d000a385c6508b4d0d521a942c39049005a001470b8b4d1ba21ff45678abd23ba0ae4554843906822c2c3e98a5b14461e8c9e38da515da) (ReplayFast.packedGroup 6 0x37e60908de11bf243e2050c0a10ff559862088b6cacbf44c415b565d88820c7424d565b9276054aa21c519288508664868cd1009a08641385659a64a050ab2bc7fd10022c044938ed716f25742b2ac15d07f1594e383847b11a9594635b81d10e4d55ee437831d2ca21b8436f8b332af6336ab28c72b118a124443741e58f4a219c38e81e4a67721ec99d564f863a21a25bcc47b2071249e493816516f140e60b1950f01361c1cb259038ac9b11e423d867aac97163c2724927909a0ac449396498b1e1feab23c7052bdf488c2c6884b16961abc743957307de1fda99dd33b15de2c145868ad113d2289c52f86652b4e2c6c9b1900d218b195430787a50c72146c7c295ef0c4224848628cd0ac8b3a1cab94d0b9d7644c468580ccac87230c45f8437104e3452b20cf6b06bd3c7e5838b1b1e3e330ab1fc1ef031a5752b1ec09b02c61aa435785ad1dc23a1c36a83f70326430cb1e8593003e0adab1ec58f05660252b1dd10f1555368e07c8da2ac731a346ae563785260a3c181825cac3f2e6c5b455bf946a20242bd499d9c122c2c3a9899c81a3034458b53b7877e4bda4cec99d1c1338249db875315714ede43d875321622c32721c3c71c8538267048ae9231b4edc55c4e09ac3e3824378918d10f60cecb0f8e092b7e48ec57755bf8de20cecadf8878ac6b014c89954f195a627ac53f4e09a9e221ec3a98e08ac6721eca6b562f95d6354495e54f1a9e22ae457f904d10f62c32a78d61f0dae53c4b179633190e2bc2b19d62f276e463643d918d157d58be47187070e0a58bc8e1846f11a6213443d963195762afca6b8cc49aa311bc6a8562f90f64edc577942b1991529ea538aee9e831a3c02887d11e821c540df81b51cd958b630d8360ac5720a48fc5629802a006400b89a6ac4b3ffc6a58a78a9e353c4b12887b157d5896b0f94f10dae589443d8ad11f3e2c6ab12c66529e32254b1294f0ac4f3fe413e56259eca183ca534b618d624dac3138ff9057e2d82b11c68b03be1d2ab10c5d10b8a21b2b0fc49f16161d4c24f899d933a2af2b0ec0df0d6e189ab0dcf55265e2db47d980df0c4d4cbe408821f176d3e763d58f9c939f19644e7516fa19e45ba6dbc7ff1b6d3dc66f0932e8cef3dc411345ed8cee17b27a8c01b1ea14f9638193e49ec311f47b056158e32000a7a1c1c11e854e9e3d893a6a08b0cfc8224c47908a17cc7e18c4711a21c2cb0a5617908a238446886f10df6234c0e0961583921e84246830b0ff64e342d7919ea6570ddc07c80f72655449e84b9126842320441084a4d874e2932018cc17006124e62e88938915b195445640d5a06a03527ecd0e91fb11d0e9c08742a2e3197c8b849cf8056273a892c0ab2249581e22295dca187059486155df865a577a997c121265d3dc65048f70a7ab1954b0340eb8f4a03aa6f4c5331bd14cf6231933ca76b06dc9da52bf81364f527b0c851257d3d0e04d8f428fdf1fbc7b04c77996231da608c70918212dce1598b7299ab1e9c66a4f858caa3e1211bc75f046d584e2358c9699f31edc67c51298f7244a26bec66d1af948be380922ea08b184c8224927909a249a9efc6fd27bd4eee3bd93baa83b5074650531787724c5a846c3ad2119391612a8e449e430f547904c0f8dda303ab08c6f123b955e62cb9578a74717849d1458b813e162a269c59709a545260d79148a29f0b948a7560f96da3344599823716c931ce1e28c72a73733447fa8b650dba4e6a679c2c7059e33cc39188709fa710f47e9560d99a60ea47ea833b0f5a0ff41b080df01ae283c52389d12c0623f63d6927b04fa085c4078ff519a220cc47e8b64ac17037c35b91deac13029c054849cac0f037c35b8d2eac0b1b740e68726846f20d411b8784ac0720d44a08784ac0320cc59955f789c218e436c857ca4a72c2c52d8a2316461ffc13e40d981ae183c7aa927b042e036492955ef888e210446255eb9c1a2b32a78d4d729e156ee8268b16893f21ec24f55b7a9c62b64561902514dd55c657f8b0923f22b6aaabcce510f13e663258f990ca153e60788cdca96b52d455254638b5e208a9c5c6830c9655c4324536995922b348fc8ac2a69329fc8128ad29b0f2bc45878b071b0e2b8a8fcc7ff14c13d6e7ad8afe9a27185c68950bd8d1e42f2805c68d1cf53bb62fd886e9cf70f2c4494df19532098c5354deb87fa0cec4f54dc997d20b543fc4b77a7d623622b3ca6d087229a224fc49f0ace2ddc6078ee90a122c346e28b1a96ef159c586849f005a2bbc3078b771b9237ac57087a92afd37ae47687530d12224c1de90889b931d4c73d91b896ef159c5868b772bde2c6a5bbc6650acf127c01685670cfe303c5bb88ed11260e441de83c729f12dde24f85671dd219fc3258b771b91303e33f864b181e3ba26e4cab9231a303e4708df096ef159c24f8b772bd6127c60788e1221e20349c54c0f8ace127c33f864b005a224c65893691c8e3a04aab4567893e37ac476802d0ace2ae48c68ab311a23bb4413900a8acf00b424f8deb251e372457491f914ee159c56d84fb181d4a3e476868d0792224a8fcc8ed005a1a247768893161e0ef41e394629b93127c6f588ed005a37241de88930d1239ec9054dc9893e37ac476802d23f21e946e488932b763adc46884a90bb24a3a6e4c8ed0d1a443c4068dc91d6e234494785df0d4a)) (q (ReplayFast.packedGroup 6 0x29f454a800f15c1513e5648c7f154537b657084fb1bd92fd634183c10c862fd46c28d2127c3044c6f04e5998da045472c537f913a226c4038bd6a693501c35743938672104c1c988792c5a22727ccc2272c6d2fd632183c117ea19447cc8389048a1abc23a81c902ca4f82321c3c11b0a513c1e08d850c8532ae324864b195614a4ad6520b8cd219b45374e478c92192c4a4831a9c6b276450b8a4f15922c145518a75088a576a50ccca3155523ce2ba85730b6218220f2c8f31c8e07949bf8a1891e7391c0f2849f0dae482c4798e352691534e1bb8f7729a54d26560901f26922c1aa4fcab7159229d4a2cc3fd13d538d6a4f8e3528e62312479ce8110f623ca905c87b24164dfe0f2849f0dae391caa5520b961e482c58d533bab6e2ac27a8cad913c62c02723c1e51b0e21ec479964726764dfc7a88e4728b13d46341810b07863d44326856111254cee6c3966b0d0e591c0f2849f0dae4ceab35d64700ae079424f86d71b0e3d4499d564790f623cc6c381e5093e1c0c37f83c12c8e525ca0482490716042c02a838706160c14189938d0ff60a2417186a317493d4608583c31ea2062ab31c12125654cee7fe8ab7155e2ac42f68a6a83cb361c0f2887b26761a0ca04533b90f60794b3193992b0e4cecb33ccc319c556b64748ea18d5e3a84354533b83ca21eca04966311e6361c740933b0dae363458d8aad067256b299dc64b1a424d4c99d566383ca21ec4798d872b0e5024b239399198659865898f9b1529591e1e08e5ea813327ca04825b2ae158be3ff962b1c762a1a3f2cb010fca3e0439546438dfe1c0c321812117e957e64ee8a1b14a62bfc5658a77149b19b452655f1961235e4548544f8dfe1c0ca274d8588e63612a95ca971f362c52a90d521154d50f65538aa5154658ac54e53e58ffe2a9a791cb0f160e2b8cb158b149c2f2a6c5518d7d14d13636b3395132cce3974a954cab8c92192c273831b91d21aba140c47308ea525a0f2c28103ca2254ac38d871b1a1a0c791831b2a06385c6558f230c96348499d81091bc2472cb2286a50fde1aa28e5d52d26de3b8e17082289c2f361c3418ee32c8a57c43258d210d4a1aa408987ef1bc1363614081e5112a561c6c391cb1b1a385ca81888b27ca32ae37f8703002e32aca1e53e59b0e4fbca9693e504523a1cab053efac8a1aa435281630b1a1fbc78653e58566093c8bc87f5070e1634189885a9c2f361c0f291cb1b1a0a0444a95a302ca302c445853927de4d3c70b86d72a95385e6c3816518165584328930d1c2d472e0f288952b0e361c18d91cb27c957c637f87032a12569e1718228a91f19244a486a4863707946c68d868503079444a88f31b0e0c6c3418e811cbe0f046c68f2318da0acc99d86ff0e06005c121948d041650f441285b50b720a02a1ed38d2a6d4cee3258d212c7a0452791d5a302ca302c791870326760052791c1651816192c5c6963d1c2f3b84b22936f1bc10c6e0f288952b0e361c18d80551b1a50f4791888b110e32ac159801b2a5a45e43fa8e170b1a216c8bdc30705213c8e00d8d8722f65914a4795610dfe1c0c29c8f22a91f0acc1e095f9048a54f4a4686ff21ed50f6a8193e52b460594605888b110e4fbcb1b8a0924de49129f7c11108e611d4090838a9b1b22542c78d8d2c8a328435693ef02ba0ac43fd831307e210d61728434a7cb540cad18165181614e4324864d0e06378499dc2b1271a4914828c2e517490c6e0f288952b0e361c34383cb20a20c6c8e5ccab22f70acc8bc87f50b1a252442d83132a6e1922828c58f1b1a591465086ad209e4fbc73f963f0282191c51085b90a0d0c6e8e5950283cb361c0f2887b2b0e2b4458689e91636297c513943d152a1e94ad38d790ffa0c6c53e866d26762b84771cd871b1a3b8c159952d22f21fd4114858d2be2216a771c6832a064e2c9f284732b450c6e828810b07863e2437f953d22f507966c3887f291e21ecac388f315a22c344f48b1b14be289c53e87a52b4e0e9c33681d526762b8472f83c11f8a552c18d86e10dbe1114b2e8b3303ca3b8c92a9660aaf722bc94585872455546e0e4838aa91f0f2c43d88f315a22c344f48b1b14be289c72f87a52b4e2b84ac38669267717e4530880f102255ea8e5c10502ca193460585389b0f21fc4ce933b1b0e472c471846711aa21ecb29870528562bbc662962e831b132c262818d03d9472e6c38af115d221ecaf04e8596b62ab26c3d33b10fe26747428d8711c6119c46a856911a61c1461d88572cd60c3443d860f291e2bfc58091cb1545523e9cc84670cca0fc41fd8e82a29b2aac8b18a7c9d0b4cec43f899d10f6361c471846711aa591c49396532cc61b5ca7e80192ba237846fc80151422453401f96291ffe0f24347818a9b0f4cec43d887f133a561c32a948f0d6a3a146c3934f2cde546a742c87b2b0e3a141de8c4d2337039c66e4e858d6a183c32a8e85154a0ce48cd566f8fa259b67a095ecacd70ef40514f019e021fcab34c4f5166d363e6c7837499c72c6c9d28ce2a16742cc587566784b62312671cb0d152a338c55554fd924e005c5b89038a87b53f458d4ba5904a55cc5d24d8d8b1e3634a978be9287a35a2b32c309051542ce58a8aad274e2a5a1b9c7af06e5080636c86dd124a242c4c184d30fce1f8410090b2acc7249c91190390d31) (q (ReplayFast.packedGroup 6 0x540a77ec07d0d8643da4f9c0510796062a127c0c710f6093c4f9828129761ac4af2936a93e7031c43d818d0a76508c0ae8e7f13e63bf4a5d858d0d864dac93f843528a93bf6a4b82b11a320fc461d9654849f031c43d818d0a761a2412782810c0252ec2c686b10d864dac604944517521ff469d87d10aea014481d424f90f6031c0c6853b284639fc4f98d3b0ffa093c1c78f5b070d27ce34487d1078251f4449838929761cfc85e84988a7721ec063853b0dae1bbc379816d292e552c0ff853d88e634641588c3b18ca0e3c1c383c31df914ee43d8b930a764ec49cc825b168a581a29dc0c710f650244f9853b0a7a40e465049f3a85a472c6eb8e832ce2141c158882505c60b94510939f248a27ca8e5d47b2cca472c5b98e5b1a2a40e461d936ca85b50b46eb8e832ce2141c158882505c60b945109245292550b6a3d966523962dcc1598d1526d640e461d948ca813031c43d818d16e61b1c9b582ab20720a04a04947b086a0b5c994942ca0734dac15586c70d8640e42c69409086a1fe2a9dd54921654e96a9d83f107f20b74aa24f159d9247f478a8b0ea3fb47f4aa44ec996364e945708ec9161951ae3d1946b0ffa51149cc550791da1a24721928f2c691cde3018737251a5584aea807ea853282403f942927f2540cb339496a94755fc9f79163270629f2a35c89928d62c326ebc6c30b0e541c6188dd7090948ae915873329454e4e3ad87e2a2bf2c6c5688a951b6e2c4a741c4850de6058c8af8e83272559c69c69445090a4dac37990f6acdf160c2de544b9636512c555566b8032005c00a867b175626aa3d8c7b11a81481e8878aca9a7734ec5864d879b0e2b42899cad31636481c53f47458d121f44028900b079644cc3a28d5ca8972b44222944aaccf18042918ee528a15446a888b08accb1bcc4795655a8f6027c994809726db4db4b25c2232c93595416b563989320fe2b03cacb158a3c1456155fb9ffe41ec0079628abc30b8c11355cfa50a01faad0d36b2a45561e04d809f061a30ec1fc83f1051a057416b544ba8962bbaabfcaf1155a458c53f556b971a0ab41519523012d558619595ceaa6f23b494783c903d21a346ae87d78fae0a1c2654f99879207a4b1c433780aa4ec44298c9d0f460cdc946807f267a0cbc77282930442540a19bc07d0afe3e64a4b8463055a0cdaa97c8ed03d21a343a54c9d99ca4e648878c9d15b554a61e481e90d1a0502a44c60f153d51a6361928d281211942319497207310dc4c88827118240e2a04d36b079e396c8e553efabc22ba2276cb8d1942540c5c995a109da396a047c339011d4e0e8878a7696e72e3435294bb21ee472c00b8b7326de0b84a9649f393fa28044b78035140a25f4b0389f2a653163c650936b229e51528fed10f2a25472ea81858f19421b0c2838c091442516c29e5039961e2bc47828ae29eb70f0c24c4e83a88a0aac8a783f69b0f096c60c4b93961a1e945c94c77955a58ec5524b93aafe2c32479c5bb02c651eca8780948b77026c04e964a831b058c23a913126d655aa063cd87018e1c0424f870110f631dc2dd88830be6235423c8477175206348fe45bb813a2e4c23d9039288d079604e963c831b177c9a440c79b0e0794063849f0dfe1c0c2dd887b0dae4e0ca4b818d2b0e532c560904d16350636341951b08d20e241c3864704920c0c02988f3110206322ddc87b1b0e031c24f87030dfe07949c19497281216ec2348ef3070e51a418483112c91396610e8fae8b77561ca4486b52bf657ca25dc39706e9031e2dd84bb10f6031c7ad93992ccd1a5e4f08a1f14ae2dba321c04500821942063cd870c861a0c43d84bb03ca031c37f87031cb2525c23182b11a32565c61d807d0b0e08a43fc936d0b7254a49ec40c78d06192432585290a4a031c1599329292e118c8e58d1916aa08a479940c78d2e031cad184632185396638186ff2b46118c00a464390f607946c3952f0c8512ee6c381e510f60f1c2dd93ef0dfe1c0c25d94090d061f44429949708c60cb47418e59055a090ca9d4e599cb2059489883f9044e5992741c05118e60a4450482051cbf49bc1f844bb9b0e4fbc38186ff03ca21ec1e385bb2a6e1f4472f9587292e118c19682b11a320fc4acb83f918760fec25d85871cfe0a2c85e9365041a1ff47419646aa6f361c9f781e510f654be38186ff2b0e525cab084631a3254bca9b53ef90f64fbc3219408a7df361c0f2887b0b761a0c3e88d210c9657b4474942308ca118ca4b464390f607946c3864327de0acc8bc95a10fea1634231885aac8f2aac19c8aab14fa58b61cb8d6eaac3561ca4b84630562568ca81858f16c61feca97c7fd104e330c9bfca6115c1362e04e809b02c6025427282b70b5a2cc2321cd871ad216ec0f295612c8a54bca8195a302ca11942318c0b1e1916ee0f2846110f6361c1de8c4d02263bcc1c385bb0dfe191ca708c3b28d20c2468c83f107f24a3435184e909fe50222ddc64303ca118443d83bd1b0e31340898d8b070e16eca044ea787f64dfa6c5c6832716348475380168b77565c03e858721ee16ec8bc8d8a8c87361c0f283bd189a044c2308ef3070e190c6c287310242530c2c4852f0d5e1a940ae887b0daa16cc2db85e71442214aa8dc10b0786546aaedc9f92b05546ea8d8f88aba7574c1fb55b7953629b45dd8a84ab5b) (ReplayFast.packedGroup 6 0x338644f85090a4e3df464f8ce1198a52425b9c3c704960cb41454b3993a602cc43d947b11e659143e883190f962ce24e9c7ef01662e344e98b73187a546469586a49a7f3a9ca484d3b95aa2b640568adc9a57027c2ef818d0afe176c69687cd251a3a6c3d04caba6c6453457749d38fde21ec5c680b30d4a1aa42bc816313a6501465595190b26549403e82290cee1f340638baf104e57b428493471a5628d458a4d2b946a33865808ce115d532aeab59523083e0fc24e9c6a902c61fbc43d8b8d0166328487b841f1cb6010c0228c1b012e1e749c387448fdf02cc3f78cab10f651ecb228d691a76027429a8ecd0c9219444e98687022a221c6954d3b81661fbc43d947b1ad232acb228d2113a658f47708daf2809274e743951925da13a42d686d52a2e274a690d47b11e60c6467ac019002e190a655cb8d0d4a1aa46558535187a177ca038d2d0c8532ae5c686a910f605740b18cab280a55ac1f882d72a4a338e9768649110e227a655c6a902ba058c3528b8d1942161c321927f17270b5ca9247ef8fde027c04e80b317261f2c29586450bb232ac43d947b19c6007c5d78c8b248d338e6b48b3c99571fbc0598b930f9606343524b938fde02cc43d8b930d6232746074b9390f62e4a64ececd2b1e59125c9c0b30fde2dcc5c94c199fc22b725f5cbeb18324da261ec09f013a3b943524beb953e2a8c36d8f1a96e72e344238ca11a2a02623f7c0b310f651ecb1e8b730f961fbcb228ee10fa20fc4a02889f055a41c23f7c0b316e61f2ca11815d10f658f4a3d87ef280a227cab58527008a0fc416b8f4c96e721ec5f586b12c8a2dcc607d39917eb56ac64f4beb90f61fbc5c9d399193e4ce4a4847d1a8f623cc18c8019002e01143e84b73a8f602cc4798319167300643a2489f8f3a1e5c188885890a71f3474647efa8f602cc4798ca10e8a1f2c3e880450faf345442480168fa34b8489747458a6e44bc4248737aba24604663453d90b24f5a29dcf57160d13b6254882b1a7d12a66df8adc893f1e6412882092a4e49da17dc7cb2056094c17d43938f4244bc104952685f738cc1c3885907864742127cacd1df245b2122cf9b1519090e5518a611539088e3ce8c3b0f2d031e3e68537175e031a0c6c5df0bb61e5a0b6c7990bc61e72063c53700861e72059c0b30cca21ec06386f1093e3adc47088d108ee456460782230d1205b4300884b0bbe1d1c3a786af0d620594992957713e6063456582fb15090636209824282db11ec23c8de1002a05b44f9818c844702cc332887b018e1bc447088d1104e127c75b9159181e088c42585df27321a94b0386b11b29090e9cc88a2844711ec23c8b38831b11ec23c84371bf24af45be8ffe82db11ec23c84372c9a37e434c8f2920f502ce063887f01663824376849e816721ec063816d0dda19fc774864b048a063447680b31a42578c6f0846309d902ce376864b048a523c4a486c326d64a3405983f108c2118c7238f0d03d217543a7418d82da031c33f86ed031a348432582451bc2088c774852510f6090c21b932718620c141278cab2a760a063e883cb1879093e77e93f7288a302403c84350fdd090e63b86ed0c9609146f0947b1eb6190c4298ce5055a4e941218ce321660e4c903424582c606f4a11422390f64e2c5fa81132a7a5424111964b07e106360b680c70dda3ba4284867f10f6523c4a486c3031a1abc0b18f152bce3d6a0c6c0c702da1bb477489490d5e058c33f948f26d602cc358864b10f606341408ba9070a4f8c50e948d2732226469d418d90f61bb477489490cfe523c9b580b30d6214241f88f5b07f64e6444f8ec882db21ec063818d11da091412786d70dde1bcc0b6868918ee525c39b950711124cf494686c30ea207a4a51416d82da118c95e869919ea43e20b6c87b172631dc0b6953727de458c9c1424f831a031c476887b049e1a2472195e309da119423194970c0212a43a388930d6251ac9b544eda51a508ca3d833707e2058c0ae8853103e50a219bcefd2b2d093e0c6887b049e37b45f580c7269e3274a34833708ca13b2127c18d10f6031c127843708ca0cdcaa493b0866f51a45b9424f818e063443d8b93078e0914476942328f6058c0ae9537049e4a3403f832f2b19093e3618efd066e1a92122c0c711da11841de8c4d070e14ec12286ef0de65382122c3bd08c2031c4768245049e07a434595e3251a131a29dc30906060fe426581e90931093e1de8461018e23b4a1182451cfe4a3c0f4868d0fae051a122d42309320e220c6c87b018e14ec0c686d70dde1bcca4b824f1b0e14f463b8745048a44ca6c3c1ff2a5514f61e08d84849f1bcc43d86ef292e14f4158824f1bae59c46189038849f0fc41fc815d0d3e1a8c21a922a831b21ec127818d048a2b4c5a38b1a848b31dc8fe8d86831b093c429853b10f6031c0c68e83086e11cc1409667048a5524a954245818e21ec14086010d121f4481d816507de42f4a8185db048a1a94a46936aa0771aa43578c8b0bb615b2741c0c710f6063412788530a76508ca3d8e83207542f6300868928a210c4350901b0ad940ee43d952b1a764e649038bab2be134ee9cc8d3a9d070f04a3e92bf0e62599ca81424f90f6031c1278efd1eb63a0cb388313207320941728c090fdf1fbcae94f5b9dfa508ca3d815d24fe4ca421a82d72a5a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c35286b11916141c5fac8992b5926ee27d8ad51aae29ba3e8c22903ca26ec3e889f38d4a174c80d47d1845202cc4dd87cd03ca21ec17187d0937702cc0f2822907260b8c43d816d031a091c35286b113751d1629a8ee88a0f18045fa43938166079411482e3013e21ec1c98507103e024417d951902ca51ec35784610bbe1d12283c0b3031a1a9435786c302ca026429884e90f2e1764283928f11da1a242ba8e4300a50e4e059822903ca0b8c43d8393103e024417d951901661f3443d8b8d0fa31ac43e849bba73226ea29ec21d150d0e4e0f2887b016608a4171809d02da063435286af0d621b0c0b280990a7a14c427487970bb21f44358824d0236093428386890aea27cc1c9944b08262e4e5628acd15362dd63aa8b5c87270934028889d28950b8e2c6884727810b5e0b18ea08547007c00d809b08ca21641c94207840a081c3cc8c9d07e108a6151801f03ca21ec17180b327323a840b180172a4a0b5c3e687cb11022224114807d05c2181c99e901b0d6226ee44c915e89cb48f460c42d7803e3a840b1801704a20ab4a92887b113e338424f830707e20b5c17088ed251e08a41e382911126157c02a42d7803e2fac2c986a50d5e1b1c0b18b928547079443d82e301660b5c40f87cd07420894a8c853d09ca568403e93f9083e50140b1954f054514f69768ee889cb139416b42a3874254643e6822510f6207c35786a909ce4dac29e82a3286e0fd2272cb7501661f2c3e6805705c6079444088871112496427289bb1cfe5964abb49bba846574c0d9940489cb13944dd942296eb02cc3e581e510f62fac30383fb05c61f3480d86b116e926ee1c3911f02c60482272cc9d08e606cc24642d785c6079443d80b3113e0e8402289bb09ce149c35886c326d6139404d8ce11836207c16b88ed27f24a34952822485af079443d936b05461b1c35883f101661e6416b87d119c70c1cac3828b0796015260dc2a30606092c40f822505ce4fe41fd8b75913a457a3e8cd892cc110d67cd8a8685c7079405984350fa21f2c43d8b7527ee220444392590366005ca9282e306312dd647987d68fa310d415981e510f602cc9fb80790fa210dc670846502c60fdc1fd8b7505c2209c10582471a411f4647987d105c6549221ac0b3086a1f2c3e687a303ca21ec77e93f70c0e01e46718da901c6306c6c38849259254a4afd4da9971a0f3c00a914f0631361e60d88271092331c33d907b1a5320346a04c1b9836163c6044ce3a7ee01e443d809b0b76599404a90c303660394440868d0e9d10d60f2887b01663bf49fb807919c6026c2dd9665012a430c0de846501ca10d43438c3299c73384a3d89d30b1e00644248c08886b02cc0f2887b1dfa4fdc03c84350556026c2dd9665012a430c21b81bd03660f3c07283fb16ea209c671879d0a6e39b4690c8c115a63de454b4ce3845623045698fcd155910d66718ce10fa210d493f4ce388ea59921d0c16507422e32607c51516c92fae03d8ede96732c1432a8aee8f232b247e68aa28a173a1c36a82b7032a4912276cc9f181e3e0c5eb42818b1a2faa0f2c28110f6142c0f280b31b3613b49cc8ce30f96327c3c88579181e2f5c3aa882b0fc11e4605987cd16721e4c3c885e699c735a46cd80b302da063412386a50d622fd46074beb908e2eca59cc6a50d5e3a1c1f790189433177c2ed8d2c8b5b1b245bd928b054e0fda285c1e5013e0a04059850b08c216b42ef818d0e8b176c9eb45ad83ca21ec27686af02ca2ce2276c4ed0165142e059828103ca21ec04f809d090a13b459c8165171a3a1c770850a89db3b342c696450d490e861d08da883cb0a040f284ed08ca118c00b44ed90f602cc27687cd03ca16b400f80b32c7a5494114807d1d0e34a22d6c0b309da1f340f2887b016658f400b95252b4e0c62276c28110f602cc67084652c790fae54d8aab29da28620f2c28101660794232846319c21d14a0241e590f602cc0f287cb0e8a327c40f8281193a1f3402b82250b5a058c0ae816507d639fca0281c903de546423994370f42221c44495230a124bb40a386b11efa38d42768bea8b5b02cc14081e50e8a327443d86af0d5216b47438ee10b26142c2738b3b0a791d1605987cb10f60a04671816302ca0fbc3a28ca12c8a2d8a671c0b30f9621ec14086af0d5216b42c796450daa4e340c990c3012a1d16321874483cb21ec14080b303ca338611181c917521e6264ec31310b12d9e4158a3496770c3c3d049d3808601143ce49bb8d4a1aa40b1822309ce01123f7cee107e90a0605987ef10f651ec14089bb013a14d432486510d0e04541de8387110e094c6b4945b0f2d26ee05987ef10f60a044dd89d32846058ca029525055a09441f883fb083e08a45e7951c895312a458049d3816621ec140947b19c626eea3d80b31a4259143528ca10fda3454321428181661fbc43d947b13a63a1c140809d013e327459c8ce102da1f343e5833116762d9c4dd83c91a5722042624ce1803e322c43d8e75048e4a342d98b3b17eb14ac9234b3b9a7e327a59cc0b32a3235a417dc53116750a064e980b310f651ec59c8bf5003e0a043e58c9f0a6e34fc1c983f1061a2162140c01f016621ec74393990d62227c24f85370f2a21641838f3305f608a4140889919552fd659c80b310f651ec4e993990d62546467087cb17e9) (ReplayFast.packedGroup 6 0x4fc3e587ef09ca005423c93b28fdf007c00b853710a23cc2272c1e50a061c0408d80b3027e1f2c3e680570f461c143f78479124e4a4c46d888d111e062cad6824f2732278c29e84e48fdf00640909629008a276c4f189aa827f079428187050166127c09f801508f20a9a24fc01716e2214424f413f83ca140c38280b3027e236c59d855788f24a4a09fc2a303ca140c3808b9d02361c140598b3b10a211e449380970f2e234c273879905c6092c02b8557027e2e922abc7ef0d5904fe0ae8e7f027e45042ab4ba5a7324ce4ad64b9d83ca140c38280b313e62cee00c89d293e7214404b85270f2d140e15181e501661c4428585030fae005c4408c448faf02cc3e582a30a1602cc0f287110fae0064ae8848d2c52209c4228891a3f226aa3ebc1e50166213c04c82fb16ae35a2285c0b303ca1c4400d8165171a0054357884f0b1a15fc5ab850a8e2311e48b5450389da005c05981e5109e1e5c29a811b02da091c3228b57050206342818c448aaf224409e413f82ba39fc0f7813e8a074e6402b8883110a1a940c586b117e913b60f280b313a60fb4670916b00310fb642785310f2d0a8e0f280b32c2e23843788eb711a2311443d8479104e2dc4b268cc7003200544d5880105461f3471d907a8547079475b80b30de22384622847916e200644f9422597d63b84aa342078136338a0f2c1e5044a07040b180b3040e06d404d82a30f9a44c4440888928750a8e0f282250e060a8c43d86f3013a1b5c1f685030a6e139c82786b11d0e55cc3f9882709d9140e0f282250de61c0c1f68f7d0382058c151950f016606fc36b8797104e140c04a8c65019a1fc4067904f0d6222fc6978af08a07163c2748fbf209d0fb60f282250e06081c0e081630546543c43d86f3037e1b5c1f68095019a565c89880cf0b0e2e9482787f30d62209c45f8af126be34ba276c8bf15e22c1c6b58ae287db0a8c2c781e5044a02cc10381c1209e149c27485b72b2d0a8e0f282250382058c381809b040e02cc671809b013a216400f82a322b6127a112c22510f607940598daf07da0a0400b43ed81660794103822510f613b42818daf0e6e21ec6d787cd275217742f28ecd17fa095c3fd8eef174a11841de83ed1a55140e1148ce104461c5429986412b4631b46d7801689db02cc43d86ed0dde13b43e687cb1b5e015c0908de12bf64bf47cc44ed8dde338411187d70dde306c60c422590f602cc28187cb0f9a081c0f28225110222242ab809f27521bbc1298c9f1a7e3a6c21b84ec8aaf5014a928ee3267908960598503103e02443e587cd040e07941128c9f2922155ca8c81650e221bfca028ea72ba51c4664f87150e2234fc9d492d904ad155e00e82fb0032155c9768714844b02cc28187cd044a207c3e5820703ca1bb4377940508c64fe459d95190a6e52ac6324b3ba6d6081c05981e50dde5014281881f012200742ab879309ce081c05981e50dde501423186ed0a061f2c3e680570dae4d847cc957f19722e722abc463295613a435185831661140e05981e504523384a0282e318ca1f4411182071676007ca92825107f20fc434f86a3251a207c77183c70522155c06385030dda182c2de4b3b816607941148ce1280a0b8c6328223008a33c429383f10166081c94783fb083e089c5b98e492b591e3e54f94890c710a9e1718c64845317842f28796840f21ec11481e50dae02cc15382070f9a22243c7816303824014a878d868f1f02cc0f28229054e081c3e686d7002e54941568daf1dc60fc4a9e8d86840f081c04d81630382543c42c849e840f338400b9525055a36bcb248206854f02cc11481e5054e1e8c3e68d21167636bc69481631a1602542c7904f2c8a1fcc048878f14412cee69082a703ca207c0488f4301661f2c3e680570452079438a940516761904976864702ca0334444963f2ba606440a280e496772cec0594d2181660a9c3e687a3045207946908da91b5f0c6442482b10ff61a8c82895d29b531bcc694c67b091a331c83d88271a5134860f286f301660a9c3e682290dae501469087931b0e222423983869b0f457c9cc8b45249a2b4a690c2a70166207c0488b3b84520794a558b3b18ca550c1fc4b3b993a2cea678c71525da088a153c2a7045207940598cf11a421c541118ce12b464bb2690ccf1054e02cc0f281630382342c4e9858f209e3b841f94d0b837e07046854cf1854e08a40f280b3113e33c404d871105c6338463292ec99e302cc11481e5280a058c0e08ce3acbe0fe2153c0b304520794379822319c230641538c1b90920ac43fd8c650b1e011260cc6f3217e27ce00a89d2854f02cc11481e50de63384a0282e3054e4ee48af47d1860e0c0c3cc4507962a0e4e4f18ae285c70c241868798854f079405986f3045250146708223049605341868c65008a149c1868e5f19c508a643d80b303ca17942f087970f9a4ea404f809d054e0a04129848504510a9e05981e50bc217943cb85dd0dde027c04e8887054e3b3460496450b72503417d93d8854f1bfc377809f013a207c04882fb19e250347438ee1056e4912114ce7507f64e6444d915e83cb08a40f2850713e602cc28387cd0f96015c3e881e504521d14171887b07264e6404e86b10d864dac94682a707e211847cc8bf48a0f07943e880b3045221ec17183932732007c0b6818d251e)) (q (ReplayFast.packedGroup 6 0x44dc12242a7905a44aa122c75503ae3e6c6cf8dd2831702440c58b111f36214489b8a92831711e404887070e0a062c3d182a683171b5c3808b1f2b2211e442888d311ee024412283290d66062c50f8aeb159a183c31c8509055a2a4415dc7cf0f3d0ab61d4821d064a00c4135862304564f443bb418b8dae1c0435b847910a21c1c382818b093e27cc05a8c6506121e6c28482ad1fda4d2a156c6190c720aea0c5ccff08f2214446984eb08f222a40c592850ab20ab2194cae702ce183c3e7824b1cfa18e2122c47901221c1c3828245054f127c15389f28577283c143c23303ad0916048885108f2234c47b8701163e505c27586d70f9e059c39285e903171a7c452938282cf091458040918e022c7c36b86910bda02444ce905128264cdc6aa936707520ff419d816706c2479c6bf85f9019e188c30d872b0aa64a440e2804715d229dc4cd8d4482cf2b6c3ad8bca81231c0436b80910d623ba408d87a31e1a322208dcb1f282e3d44ac887251f021ffc3aa8d7f192a1dd44e78ad481231c1438088510bda1b5c04888f711a6375c21b830f278e1e8429b84e70d5a0524764940b28de3b8c7708897247102462f6811b0122233438287010e0e40ac29b84e7003a1ab40b389bf1c6222e208dc7011e1a015c38388510d221b5c3cc8e5f04aa007408d83cd031614f412740918e0a1c0438387ef10a217b479386d70fb2092c15d80910f42142429b879309ce59bc19486ad00fe060c14387ff09510aee3ec824b10a21b5c3fe8e3122820a1c18a82d905750a1e3ec87a30d222c7c18b8285050e4abc6ae88f11bde2c9474685030fca3c2c1fe83610c4626ea2f6c2e90e0e1c1438086d708f217b4413885118760c343ee8b1f20761a8c9d0838f1a9238523eec3d5163e0fc41fd928b20762c8c67295710b2a3d4467d933722661e143c183a912d22f9442a8f3f19a224a44bd829d0ffe17263f385c91e151a8e81d87dd06724e8470a860f2a2238346aa45ed88f2234c47b869f0bda1a8a34fcb7b0d3e2e7a351c8f726da1c0447b8f2708f21b5c35188a5239640ec2de84eb19fe35522f6d1c708f2234c47b82e311520fc229ec53d15be2c0c56785ed14f514f64f1853d03ad471e23c91c708f2234c793935f01224e0e8e585bd0d464db645495d2a6cf2bfc56c8a1115cd4d866978ae6a3974a2c8e5535f88f22294469534f825628ba970d2e10d5d4d1e23d88d8a67311f4a4c532988ce565a993cc5316194bf604e858d194d3ca679488d8a5d3393c26152e18bb6139c7504f1ba732226478d4edd878a3b72952c07b0b0602540b3528588f24a1290dd56b24354a0e4da8aaaa4573b9c5555071a0e22ae20e5c1cb211d481e14a85790fd117262e484d2a3fb168c2ce8724a26f1f3c89b51d18eaa2c4a3eac7d500a615c28e5d5d52b9d471e47b88d2a31311bc42688d6a2f72de483c516d91a211c447b515f82c21aba8adcca10d5214e40db8be29f8b17e4a5683730ea64c847e2878305da33442888920a17b2ae485e8aa4a2b3511c8c4444388862e5a8a6c8f713e944ce5758f0515b944c621c8ec8a0a31eb48284e199c324472897c47911a9442e67d8ce513ba286c56d8b0915d22bfc2fc87ff1afe424486d88710e5654e441690c3839a336a156c7050e0e0ab423c95d302ca0fcc1f886a32a820ada156c017055a2dc41f850bd93ba294c5659095161942ce97d8b0ca0e3102458650518f862b6a81dcadf15da2c440578b0a9b5f1c0404f853516ee4b3c6d7503982c23a8281bc471091940aea638222a03706e480cc6af175b15e45d64f5b91b22ddc6704f57813a38d27a6c8d91e9a11f412692770bb61e6a7a6cf0d09013d0e54a8d4115a13cce04e81b908fe3a84357801f09ce471a798c85122d63ca6468846f11ed2eb678d8e49175a382a78dca3516253c569fa8d048f27007427387930d5a0c540b3807905753c3642891369df33bc455b4ee3a7e23b8a774cadf15da35ac5814ee3960a35fc5704ee1916e3b2276fcef1155d3b2655f8d6315a13a9e382870709190bee17d80189d1b2b2468e8ac29b2707746c94e83864a34748c98ade9ceb2c445808d7f15b939b613385931d4201ec6fd4e5f8e0a1c1c5f54e3591b206e475086af1c13139c3cb4df1813623640dc8ea10d5e007c27393d696ef213c5bb4ded88fa51926ebc47d25250af615e93dc9b5f329c7728a192b71126624c838e9b531c1438380189b0f005400c803e9a7f598c61d917a9a572aac21c939c9a1f36546874d298e0a3112690c8e30e0e442a685c229031a1aba60dc849226d3066423899097d714dc1114ba5849a0f046578e3e973b37c45574b3b955e2a0c55d92e9157d1f1e55887c71505223e0c684e704451f5e3e6824d078205343ce8ba91c7d142e2c78ca68a072acc9b88a9922c229aa276c8490ff5139635786a5031240da09fc1e5027e0a8e383822588f650e2103c16308f6081a09fc1e501661394151813f06d211dc28184ed003a05942858c6507e61c149418df911b6249c112450388ee38cc12992ad01461e6444788d289db0794272813f08ee0da405984ed0fae1c146fc92af111e4a4a276c4e5027e0da40f280b309da1c146fc88511f2113960f280b311c6119c43d915925263adc9b38fc30e0a574400b801513563334663413f83ca02cc28187010e0a) (ReplayFast.packedGroup 6 0x367c2e7851b1baa35346ebc39125ee3d2a6a6cf3f06d20ba47ea8b33124635340ea86b31f66336c1ff849c9bab183c05a9075012e18a42758a208b9f351c073803d06d20ba4b0c83fd067637ac7ea836114ee41d49db8923151e17c42e7912a9b3f351c073803d06d256441748aff2b8a146c1d483fd293e0d848f393b720ea52bc0ce892291fb56447f68ae913a2283c21acae71e7e0ea41fe833b19a63f541b080d70ea623f2060c0910e022c7c3ee86d7124e2674ac89371156e27145018aaf15722acc21a863b1e7e14643a9932f1eaa48ec66880c11c3d2e2e36b8091124e1c044ce959105d22d445c58d9f158a272454d8acb0c1e351c1a080f701f247045244d9f97161b5c38082e90122249c4ce959116a2367c5748ae7153e0e7c21c8c2b0efe58326cfc03d0dae1c041748091124e2674ac88b51182e2e7c6cf8db58a3614648df8d471bde2c941fe91e706c23f5483a89229b3f1b5c79f8d47182e0ba4552839f08720d0461580f701f2352601e83fd23ee42744b492051fe92e7e01e8aff1546146c28c91be97171b5c38082e90122249c4ce959116a23fb43c78ae913a2283c5738ac5073e10e46158f3f04720d0421c839f1faa47dc7fa875310661e0a5a8d371138a2ae45598a990c7218ec07b80f914921d7c1a1923a945b1a540298cbc8fbb02443808b1f124e1b5c3ee88f71f860c3c4ed850914591f763ee87010122249c55e8acf163e2d446ea809104aa21343d0850917162c0a5a8c70115da183c4938abd0dae2d425c5cc1b0f9e2e0e6df8ade96a32bb45548639087214244ed947904563dec54947dd81221c0458f884d124e1b5c3ee847d061e276c2848fed086a1e3c5738b8315891f760488701163e21344938fc30fba2b9c5628ab317062a7c12a8b510f412e0e380839f087230ac11589db16a31e642848dbf15aa23e63e783d68fbb024442686d71fda14244ed8309065322943fa411f9506374c8bb40918122047c05988e321fd047e04887010652047c4ce8b9f26b9047e380811f15d62b9c1948ae90122122417495630f5a2da49a587ff03ae436c27a88692726098416185f10ac656fa08fc70106522c7c048846f05d21b5c47c84890fba287c5808b0917ae34bc6a38fed0e4e047c28d819d260d1f763ee87ad17062bfa3eecd471fda56440738c170c1e1f746668b0d0eb62da48a18b0d17162aaa47cc09106521b5c1748701163e2c8c6a380e71a9256447f6860f2066305c6728b5116022c245538bd31eaa085435b88f91a5d2d46048832901ce35245cf8ce516461c0458f8b509a93237c23787070e0a49725a8cf65157214645a84b9f91be11bc21183f1061a234a194c701012244141948b43973e2baa194c091220a4d74048910510a21c0458f84890dae352436b8fed0a120aec6a38c170c1e12249cc8db506521ad4b05911719662d0a6a4cb1f1a9235565eb8e749a9321447a88ccd1fda142430790331a8e0ba457090910bf2143c395819d1fde48ac51e4d41833a047c51e4cfbab3a33ec5808abb209a2c4a67dc75b24ce3fdc8324c899eca2aba5f2cb03159e46f458b4a2d9fda0aba26bc4fb1e150f5e57683d7151110d658f93710c722aca048c091016610d409f8a2d19121e8c5f2885109ad32265f287bb150510d6048813f016610d4516cabb159a21445168c0f152128b619283fd074a28b424a8b13086e236c9494435812204fc21a80b298cb2adc32a8ab2886b214421a87cb18ca2f9426bcf912092322421c84d6991328a45404c658eaa1ffc5f28dd30ee910d65f289e30869303e125814c97cb1f347864b9fa85633145774b8b97a62e2c5b444438c2e21dc1cf84432655085628c80f901ee583c5248811042a1dd25a8cab915322f4cb0f495dab2233947a89337221635545f2860f1fda351c79f880917a614643ff882916d2350443489b117360c8c4ae49f393c62c424dfc5f90a1e3474861872a83172adc3aa8879068237b455140918e022c7c0c5809116222c0c567899d16460f5436b870115da403430782e90c7217263ff8b0b1052296c4f2925310aa2024003806b123a260c4ab829d0b9126ee7d98b6d23b21c924cdcae915ce2bac55988f1958a23363ad960c81231b5c38080910a82062c3cf47e586720e3c55247dd81ce2bfca43851b0a3208ac5cd838f15451e7e58f82e916461a8c06cd59119ca1e7c4f08a1f16022bac5668b09157636ccb0583a907fa0cec06c83608f3f564467287ff03ae33fc7cd8855212e1e7c5078ab3158a3dac968479f842e183c8198d47139e52c4b0e8f651f6608cc55c894701ee08f45b446a385d203d6ac886a313c2287c5808aeb1612582c3078fed1a8e4cbc28d8f550a32334434b80f50f2744545b246a3ab22339434fc7ff19fe2154404909709ea14f45748ae72ac62b146c190db1e7e17c466889710a3914f60eb82170ffe425c404885519fe0f5430790331fda351c7b582452c1608cc66880f5125225ec800829d105a1722122c60f19fe13d44048aff174e2f4cadf90db16a217ea0c5c701031609145888abd067614f22f6c4391f9914f6576849f8c1e441a122c18b01221c0412242ad8eaa3d92122c6d7163e5644428832905d209144f08a1f15d62b3455d8db30c1e582c7f683a907fa0cec10b821f1eaa33445b68fd506c22ccc06b8c0e848b))) (q (q (ReplayFast.packedGroup 6 0x33948c646a3809a18b458f82e9124e1a8c5818b110b932c2c52d8a2313ca183c59185c90dba1b6459c45c987aa183c31c8b232c3a1722351c9270912183c316804d163e0ba45918ce5182e40cc4dd88270d461fbc5e98a5517bf183c52b8b01171f1b7459c4a5599ca305c30790330fde319c5e98a550dba183c8198c1721d22ce6b0d8b3294ab339412247ef94a62c2440487ee937711e44aec06d11b11fbe5848aff0dba1b6442a960b16dd1a8e31682e912ba15043514701a88646fa221cd992605085690d928516f5062e28c851b08862e6c31d404d8c5a2c7c174806d22d61c44428910508fa0c3c307804d159228fc50389c9155e2b3c54d8341042a142431c91b10dba1b6407b9014809b18b4428806d22d60c3c04d87110fba183c23e8b1f05d2062c38086dd0db201344f28a2314b62af45548b3306821fbc05a90568fdf1b6436e82e91446296c599809f0c5a214423e8aa9086e026c04b87ef226e2a4c1cd8a2313ca183c7aa83fe809b1b6436e860f08fa10dc88282e9009a02d41b58a9913fe270451b8b331eaa2c941ffd1d711f90dae36c86dd0c1e0e7c60b903323ae56541b58b3285830ffc24a82c107b923f6aca8cdb16da0ffc24a436b8f6e3d547b48b6d19e620443ba404d813e18b4428830f0c1e11f421b877b05d2026c04b87a119c207cc3f785090f46150489b91b100720dac0268a99146e55b45998f5523aa073e1ff8b6c809b00e4307839f01ee03c48eb9595011a2ccc492894b1222013447e8c2b047e073c7d9904091fb56545418f55039e2db23eec01d0e0a1e82380c62d00da2c7c307916b061e21446e187a08317183c316806d22d611f4185830f086e21444688711163e2c0c5518ab706820e7c1bb80e701f21c0428486390fba062c58087f511934904455955c8fbb01b4388916b061e1c045278a17061621443bd82e90136027c45d8ce10f461c1429b818b226e2c0454687f5064a1ff4b1089a110d11c162738ca68e0321443d0421593b64f4443c4073864a5662036c7050e0e01b46d48121002a005c02280730166276c4d58215198e56a4662421590f601ce03687050e0e01cc34c8ced002e36a400a897d12de00d4ae88de102421c0495e86d7042a0da46fc91c305c619ec236838e85c70cec32a900d07520ff47e991e706c2351c7f680d70a36248c07d843b125e47dc4dd42158e0a1c1c87c87050e0e1c0495e8655002e36a400a897d12de00d430786d71a8e3fb4b0e821381ee146c28c80f9172e1eb432a860f0ea63d5410a883521c901ce03687050e0e574400b8da9002a011409089db00e6331cad480c1802a005c5c7407380e61c1c3828de11d4e2324467925c80e736a43838705002a005c090804513b626ac38092bd21f201cc8e18341093d01ce38387051b52005400b8121008a276c4d58ced007e01cc33d88df08ce234c3db87ff0eaa209c433919319fe47e42f4907b09d658a4048c7cf0ae101ce38387050e024af487c86d70caa0e7c6a380f91e7e36a400a8017024201144ed89ab12fa00d403988270f6e1ffc40490db10d217c4191912680e743e46a380f724ee1e8c0eb89e3101233fcb148eff0f9e295483d406d8e020244493884d00da02cc0608fc311b61f740398f7d18ca2ce43e582e304251f7605980c11f86213412a88810f3101ce3ee86d70e021c143838091124e01b405980c11f86238c46d88fd1c5a02cc2e78bdf00e52e2e01c892280e72a8c0398a8c91fb2adc55994d7215e088c3e58d6b15611f76048806d018202cc7e188db0b9e238c4938d048b9f1f3460d40c18166213438387050e020c3c1858ce113b61fec3e58f2c80db024449387010182083ca5380c10122173c493870100da26742448b1f05d21b5c47e87dd01220304107806d124e49aa47ec20f124e2bfc4ec8a17149e2c1455b8fed1a8e142428c80e7267226cc6ea8ef92b6a2a3440988970d7e0eb483645cf8122249c38080c1041e2c7c42682e90dae173c5738ab328562bbc54f8341141e27447158899219e1c9439387fd211e1fd4226819b052a0f9a2e7c091124e1c04036899d0182083c58f86d70b9e122417484350fbb1ad43078e2b1a5e3fb46a390330e4a1c9c2e18d40886b297c58689e9157e10d455545cf8122249c380806d133a2c7c17486d715fe27645278aa3156e10d61a080d18c1e21e43af8fed1b46351a036c0910182083c493806d01a22c0a036c0c10122083c3808927294e02443808b1f109a1b5c03690af1fdd01b630780910182083c2448701163e213449382e90e0e1c1436b8c171fda351c819850913b6088ca3c822b06121e8c3fa87fd00da10d46618d470c1e2aac54a8d4301f2183c819961d1f62423c7ec872b20aa28f221acef9160901b660b8ab7157e535c54c95511506226c39280f923aa01b48474213ab7a1fd2107c8df1aa103be55594ed181903063ee8b230122249c38087dd133a2c7c17486d72b222e2c1b4847d018210d45648ac5140e2724565860f1fda351c28d833b0a12039c99c8dd71baa03bc5998923149232cc6b782131f6503be6a380e72c163fb428d8a110c1e272450382e9033a03bc7fd8a6d276e2a147d88b6d2736243c1079026886b02445c586d7124e1c044ce959105d223f401e85cf15d2274421a45cf8a1200f423e9591124e305c6a380e72672) (ReplayFast.packedGroup 6 0x4d60368135109a052c79448c988064ad230ec9f91d9114165828b01299e2b2209ac06d013e04d4026814b1686026c7988f29005a453469a8c3b0a0a4bfc8c18ca712ea1874382c09f1cda4ce404b461d9b361c14324869b0ae22064029450585d2052c036804d026a2d0c79488271e6245342449631013e026c6e887ad0a0a33946e1878326a614245f14505a1d227645828aa31602433c6838cc526f24e9c2068d3e829701b409a814b109a2344282809b013e142e45294708a0b142c28245258862366422191130ad9142e42688d911a20c2c464938c8a0b026c2858096865323441858328842b36fc5614181956e36fc558414b813e01b409a82150296149447889f511be060458487ad161253cc4138ce50f0614245f180e7021653fa0c0c09f013601b409a8215029611f4a798c3b2306329c2bc88271469052e09a821500da23c44fa88df0136027c0a58b0115762b34ab48aa7068210e41bb80e717c6192c0c085390d0a409453c414b826a08544788b230295060600e8704829701b44fa88df05d2026c6728d551baa394c21b814b10522f720a5c9dd14a6286c57f8acb154a14141a0839f1226075c67f8809105a21e41ba91db03ea13d430e86191f462404668814b03a610040c04dd580da27d446f8d5519ca026c4138dd517ba14164ee8a1b15fe2b2c5528341073e244c0eb90db19fe202451a837503ea17c427a85049bab53dc5eecd830a1238145ee4d558136027c55c85c11b0614245f19353247d350e55b8aa308722b22292c6530aaa512432585251cd90ec66c183770a120ec2478c215026a026c04f806d22d621448828437061e1f747368ea117c6142429684a9029217046b1871d93c62b0a2e0c9e31561085609a804d00da2b9c5758ab3042a2ba42e08dad11e117065748aeb0f5a1d6cab18a0f13a22a7c1a08e61122621e4308890112fe2ba43d695632aca436c2e095be842b2acc5758a0f148e274404d809f22d62144882843708fa0c3c5628a9f0fba0e7c1a08fdb0f6e1ffc0eb8cff23b613f427a8c2b1d4226c40a4931107c210046684135842a11e4493804d0136027c0368b431ca6235461d830d11ee38646a1821500da11e402689270e3a2d0c46a88f71ca60c1c04f809b1876209ca3d87110f5a19ac8748135154e20563d68e6116262f5c50f89e100da0e6419c8ff91aaa1d7449e8815113135564f087830f0a14245f1923f01ce355456e83770b9a04de0d694b6826b1eb4a3d8ccd1b064dd42848be30c92045409b83c5026a0a24261820d07f64a0a6e1c7ad19ca4e643c188670a1217e491f937f2a7e50826a1c71d08f201b410a8711124e0ba44ec8a4f160a35345518b01174e1d6c46a8a5111ee1224662893d222e4de469fc6bd16d51c7603682150e22249c6e8421588f201b446a88a9042904e623c8e53104e027c036892707421c4404d8ce516461e0c2848be30c9248fc08a943d26d21f4c09b8139174634fcb178a908d3f1eb43ad866b0ffe278c86d827d0d3e1c747fc4b518a4a48fa026c62d009a2d446a1899d124e4d726d4c1a30581368e589875b2111350e5a8806d1a8601346d18da89b6b2adc5518d038ea6340a6d4d5f30c1e33949cc887926ae392444c8bd729ae20a41ec8bb09b4721347944d9f982e475466882d1059a1dd26b5c7ad1ba135363d68afe9a8701b40268b51124e350a6a4cb052cae2c045d38d4927260feca1f4d49960a595c44d4d438c5a2c7c1748b231ba209146a1848919e646045894d4388f24ada1b8c63d06e21e22697c6dd23d92d46026806d1e611a8e4fc820fa3a24222026c62d163e01343078d2f133a01b459190330d460ba45a8884d041e53cc5658aaf15921d4c5e98d4298cb1b743a9860f0c6e03dc3c48c65172d350e54d8341147e305c3078b252c362ccc98e906a96a301b45a88d4115992d46672860f0c5a267460b82e900da350c5a88acb157236b455283412aad350e5648ab71b5a57a26a0c46f0f1934be036804d0d460ba44938d05159e18b458f8b230425341623c878c842733943078c1720661fbc5e9824519e6295c5668bdf1b5a582c31d863904262a9a679cc1716a320a45b48261a1d2075c3ff880910d20984163960b16d509166728b0113c609123f7c60f2066305c6728a5316121fbc4f1853c8f3f183c94842a7873e10e41a08e0306ee21e407b80f90ec21d8c67b8947166608fc2f882a68d470ba43168b1f009a1a8c4ce8b2300da1e7c42694f3112a2d421b5c6d9087246fc004836a99db305c307862d15321d4c7aa94cd12260d0e1a18b371492319627a95f687ff305c1ff8b32973f183c8198c1715fe293c55b8b9f0ea618e48d88bd31fe52d4660b8b8f18ca2d4467680a7146e32ec51d4ced8db21b743079033182e2ce25a8c60f2066122431694770c7236d45a84c6589122c943079033182e293c55b8aa3173e1d4c7e884390f0607f442f95c8971f12245928def0c1e294c57f8ab9154a10e470192191fa236941b58d490c711e7e026862d0d46267424489bb171e2c046cb860f0c5a2c7c5918ce517a640cc60b82e917be1e7a5c7c62d163e0134351899d164612244dd8c171b0620a45b490e9045631943168b1f164620a487480af0c1e33945e99033182e0ba45c7879e98cb18b44ce806d156e2e7c3ff8f1908fa0e3c2bc82669377)) (q (ReplayFast.packedGroup 6 0x1b459180f51596084c0f78a9a81eb2c944e18245049e0ab43ff89e310d20c7452a80f4855b0bf441487ee849f3394aca89e3055a021c36e853c83df20a40b3c23b21c9046e026806d0236237c6d688d5188a119c23892bd21f2470c00b801500320d0424f89aa8237059c08d81ef16222af4567804d14522a4c567824d049e41e49788bdc849f16b447841ef823627cc1d48167023601b458f804d049e07bc0cc847f11b2209c1eb83cd142a56544e1819907fe1edc67f90db146a2ec42f884d3053240fa1ffc9c315ce1edc1ff43cd88fe06641e68a15945237ac5488a79049a4bc21e6c9c311b2209c1e68a14938700f401c9235141d0f364e189d10f6e0cec5e883cc967b03ec03b4a1595ce270e307875517620f6c43c43d7a6e22adc4e28a0314762aec3db87ff1012436c43485f12c3a336a127c167023601b43bd85bf109e236421b83d7049d0ffe8eb8c172b2a1d540eb8cff101248ec8ed8d6687af2c7caca85bf07fe0f5c4f08a1f15d636cc8eb821706763f548fb94c52b910f5e4e18fdb13c60f5c2d68bca938716fc3078c172066143a2d6c24d24f1143eaca833b07fa3f546b195c91eca0d8405c831d0ec21d8c59a43ff8b5a2c02127cb1f2b2a4dc455b89c514062acc55d93cd03ae3d548eb82ad13c613d48ed806b0dba25e428f8fec840324845b280f700ed059e08d806d16ee1dec58f804d02ce27945118a5b160641e45768b11159e2aa455e81990c1e0d043aa87ff08720e747aa89e314f62b7c1ff839107362a4c12780510f9e209c95987e30fc208ac14c829b0af20df407b904f142a1ac47f682011a710ffe1a0843906ee143c07b87e30fc20a6414d8a1507fe1c7636c8fec82cf046c0b3450f868210e43078eaf20aa0ffa156c1d723b61edc3ff90971012565430791d70b822db4417905516650a1e5738ab721de2a8a0b3c06d16ee01346f78b2517aa0a1c413816703de06641568abb159a0ff49e987cf13850ab628782ad1589143e5e8850f23ee1c724e1c9c313e72b1456682ad855a2aba4e1cb251bde2f545e8850f23ee1c7455d8aa7138636ccae48c2b00a2083418b924a8e3b16b43db85010b831ffc86d924910d116b65738ab7055b183c156450f9a861edc28083cd157610e45534501807a00e48d88a0e879b1ffc86d885510d20bbc84741efa57a005400c80172386183c15689aa82cf07bc12181350332059c21c82e78b822aea143c04d00da236421b84810332059c799824f8f9e3d5a0b3cb1f03863d440b381ef8e3a2b320b3cb25192a56540b38aeb157612a456e860f2b92143c7aa831d07fd059e5928def17a256548fb8c9517aa1704ae483fd063a0f7c847829b1fea20b486d411b80da013408d8369241e11dc42794391bf1046e08d847b009a07bc0b3884f002a02420b3c11b08f607bc1278501079a01b408d847b03de093ca90804d086e15743078b1f164a31bc0b382871a5e40cc173960b06724f4c5668a91297a0dd42078231211d0f3608d847b03de093c21b8705079a2c0c5888acf105e1ffc549832515520e6c51189e51ef2103c2088e50879b01b408d847b03de093c58f804d164a10dc14385bf05ce2bac9e98acd154e2a448eb9219081e0ce45128eaf0d2d0b9e19a88d10ffe075c67f820d09d60b9c3aa8b8d02ca22bc357920707ed0b9e2958b3d0f42082446888a5114e22a417386a522ce3afa143c47b16e2005400c907b1f3626aa127c04d0f9e19120f7c11b08f601340f78827109e04d600a813483df16b40f789f315bd07be0e1804d00da046c23d92771a7e07bc3488b1f1ea232541438057079a35741274d3f82ba1b2c0c686a6849f070c12795b70eaa1ffc4f18e83150d0a1e592847b24ee0fb421b8d3f1aaa026435480b50d620a1ca0b4d55848e05b22d6c04d00da046c21b847b0f461f6458f8d3f0d521abc2d686b10d923b94a0b95b9167e224405a8b25192a0a1e27d8ad515ba2b0c52191d7050d34fe23d8165187a34fc83c4c3d91a230f404c82470f42176c6a0c8a70d4930f661e8fbf05f534fe23d8b71003258a44d58d3589f633fa382c7bb0f6e2a4a08dc11b00da236442783a1009a50e4048c84f104e41e433d8bb50032005c6c389ab0ffe33fc71d87b710ce13ac83d85e90121046e03688d9109e209c03683a1009a04d40b186a90d622dec15f811b03871edc3dc8ade82372c7ca0b8b3f005606649b488910236090c38281c50e46070c8e78d0581ce3792121d3e50485224627d8ade8e0b0e6464a872d2cba17e4847960b15a904d6ae88019002e2244b14404d809a02cc036813f026914166618ad08273141455b4135813621448b588d108fa11bc4408f5a809b01b409a8b03009a2c5c09c846f11b22134194cccd162104e609a8acf009a2c0c58b86b500da4adc23c959a809b01b46a0813502722af4036804d15da026c04f8acf065253cc23e884d1876460c653870509ce2f8c0858bdd9bd629ea3eed02514f50ca609a806d009a2bb43ee884d0652394a5a8c8a527191f7609a813900da01345768b031622026c04f87dd16162c8cb158adf12ea39b4a8f8be292eb00745a847dd96221f74478c9e315bd1f7604d809f22d62144296830f17c61f74736413980da11e446a88d9061a04e4454911c827301b43888135009a2c2c6828aed02722c0a0a5c66b156d) (q (ReplayFast.packedGroup 6 0xa1a08dc84b02362342143d22311b23ed495e428186d211dc9118eb9266237e45bd858702c61a9a122c0d9048a212c413806d009a028458f8b23050211ec1538698850301b402680a111aa0a1c14082a7a886305c30795d121f2005400c8017068634bc4be875321164392143c699050316ec0b1950f012a5624abd83ce848b01b49a380d9009a2344122811b0c1e01347f390f8848b4d1c0508699023716345a5958911560aac3fb40a19cd2211423d88d1091a16341408bfd0141036608d80d926b9046e08d80d9009a01b4153824508da236441388570bbe0a1c29e822b04ce0e3a143c11b048a0a9c036846d11b2511c06c947b050e08ac413853c8abb3054589453d99ca2c8c3c28dd0850f11b48fd80a2848b036412294a7054e091406c840d050e2c048268aba840b31cc102825c850f183c14386b5113a41c46f78e0c881b368c586424581b22d0c58f80d902360a9c1228467081a1ad43078c0523be33346e8893d222e22644e1895501ae2a9c19c881310f248a448c440d9a922bfa122ca27160a2c4c58687ad04890a9e153853d0ab9102e40083410c1e48ec44d87610ec610342058cc50d7a127c226906a8abb157435a93f08ad30e6454f455d956e4bec580453d854e01b408d80d9122a213c0368467009a14f435a942302c6030600c80c08a7b013403694392ba113c68fc8ae0854f036408d82a715dd127e48c8cd11202080407b910287ff474443c42a78c1e2c4c153875524cd0a9e036804d08ce2454130c84f2872331a08dc0d917ca036413082af0c1e098408d80d919f5046e06c811b009a01b415388f7188a235497c847f01821ad4ae842a781b2046c03682a687b3052476443d791b211fc7a68b4a854f23dc48b8c451659098608d80d900da11dc95b4207840e058c00f8ea08237036458f811b1ad60984b1882af217a0a9c6d18c1714ae2b3484a8aa684c303645a18b1f01b2046c47b8dd10a02305c1308a5716022f5c5898acd154e55a484d83432c0a0f5c21b91d7082a0f6441a89250d2e13c459b91a687b3510c85a91e1234d0f5e03688d484c3305c4148d8318f2091428d8b051592595c8928866848b33341e68aaa8237036408d86a282a72b3455390951575046e06c88f700da23444138c45009a594c00a80910269036608d806d01b20b8c4ce8ce51b5a054c5238a0f153e2bac9a58ab303ae0e647e889130465054e0268b1f023601b406c8dad19ca237c2b48b2305c626740a985bf005a1224122826116022a9c55d860f1b2e0d046978add11aa10dc5c38a911b5a2a9c1718a5713c2237c8f288d10a4a209ca218785172e02d4653426199ca562c4148b69050e305c1e693e501d60982122caff048a2ae2171c8df23dd054e95e90f90d32574400b80150032562c1e689aa81b3036408d899d163e2c2c5888aed1606127c2e440f590ae483a06cc11b02a6266c08d806d02a603d458f804d13761eb41eb85bf0c1e140460b80d9159a2abc3ad8829288621e41a48347120225fcadf40d9963e046c07a815313760da4036804d07ae16fc29e80d91576295c58f8c170f5a14041d483fd05c63394b018bde801b21e41a483472172003206cc3690b7e14f460b85012c161eb4414824f0ffe170407586dd01b100361a4834719ee00344a3898319d60a641ec83fe8a7b1eb44ec8a17156e2c045d38ac90c1e1d6c43c8349068e2da4a218cf7001a251c4c18ceb05320f641ed83ff9f1a08f21ebc85711b211fc9c292f9238600543cf89aa848b2c243078a1b14a62774aab8cff13c60d241a384f519ee003448089731306147cadf8fed105e1b74492415381ea046c036920f08ee209c0a98ae7158a2bac57487ad182608ac051838f01ce35f453883bf0ab9054e07a811b163e0ffc1228153159a1eb424f8cf282a72c7c08d80f5009a01b4907824507fe209c3d6944321d2215c2df85df02a60f5cb05860f143e27843d68ce5265e3d54b07850f867e48ea0a9cb1f023603d4026847700da483c12283ff104e1eb442b85bf0bbe0f545b4822b071e039c63783d70f5a1d6cac5824f288643a4b0582131006583c668893502a5127e3ff80ea848b0ffc3d6824487ff0134036920f10ae177c4138aff16122b2c1eb8b232c16286c4ee824f0b810f5eb0286b1169503d608d80f515522c4458587a515da183c58f8b032c3a26741ea8d2f0672183c5858a5b13ca494c997880901ee035c484965b01890ab642b934720f1054eb058153208903d608d8b1f01ea2c045758aa72ad22c2415683438a361c72156cb090f5a2b3458082ad068608ec2208d8e8687183c6978a57143e2ccc492894f06850ab6580860f1a5e2c2452b8a1f13c220d41568b328687183c5848a57143e2784672887912263d541a142ad8f5a183cb0d40f582362c7c07a82a715ce2acc56288cd15d10a9e30782ad0f5a35344ee8a5314362ae45658aa529ee0d041cf923b0ec21d8c15380870532440c8eb83e701ee3d8c0a842ad8a020a1c15683cd0f3e2a621e6c82921d2183c3ad8bd316d2305c697823b16710ab660b85010c1e294c55c8acb154a0a9ca7b839f0116143a143caff0eb60a1a07ac11b01ea2a7c57487ad16d208ec562956315d22b9c1cf8a0f148e0ce45e8869e849f0c8c4028868842743a460b886910ce476466d41ef8eb62d7207acb1f0236) (ReplayFast.packedGroup 6 0x209c2b543d381b201b402682450d3e010606c8e53104e01b43c68435009a0914591804102262f8c284844b0a8217041c4838f07a608ac12f878b2bf1010621a820700da2c8c06c8e5311aa1494413878d009a043412281990b924c349178bf90c92163c6cc843101ce04240db80410ca61a6c94f86a91bde1f545bd88af057e0aa45ea949f1a4a0c5c43785bb0ad6385c01e837706f208ec8a585668b9310d4103806d1646036472988270f1a013408682450a12112c2b585c18212474a2b5c56b18a616eea7b93768ad7314c55c444b886a112c10345258fda428a225c0d900da23540268245114e456a21ac06d009a03641038245048739a42e48c46842b0854564420780da013406c824505ee394c42b820700da0364026824505ee090c7298827086a14b49178bf90af206dc35486b11e3510d69cc81c31ea255bc4338ccd1e2d0bde0de81b925c22f8a121c06d009a03641228e5310ae090c97592c717c638cc8c192ec8487013406c8e5300da215c46a88df104e081c17b8e6d1d422f8c0a4852d26d20e846b1843904850e8655b8abb23f22ac217bc04d01b2394c036885711aa09142998bf9036e0182122c01519e90436ac4881d055610949228b63021a396c321420781b2013403683a1040e33d2077c0d900da01341d0810d1ca64adc07781631d421aa400f8e871b15043623d8b710032190a077cde1176a2f8a06cc0d9048a03bc581899d108a04342c68bfd0ff626043d085090a562e0a086c0d9048a01b4077899d16062c7c026810d06d639a483c81b9086e211455e86af0af22aa41a08acf15da183c9e393d51b4a0ff41af836114b6288c4f28f5514522a4c157821f042e3dac3588cd10ad62d948bf824718c61382157d6410c4903be03680d9048a03bc42592230b1a2ff43fd91a500364bf2100d0cf2ace45ba0f5c3411cc2510c689820116ca08ec22580f706f904367348845206d03be086824501b2013403680ef06d607ac23688d9104e14945918b1f2be6140401694430c1e0abc17b904d163e2c8c66393271b824394284822b0b82584c7078a2c85ef183c60b8a4f160a57443a98199219e362440b887917a61afc1a4960e855f0abc55b41eb80da013406c80ef021a091495b941d270a11fc0f540ef821a091402688bb05ee03bc8c2810d086a1496a1585119b122bba21ac2f7021a0914af9860f1b6a460458f8245021a2c8caf9860f1b6a0abc1a18c170a0201b406c87db14be2aac6978f5502ce10d44858b33130631948d885191cce0d0473080d5102248945db4167906a059a157d181157d03be58f82af2b3a183c29280ef1536340c55740ef8a2216ec1cf80ee8b77183c60b80ef13860d0c69783410872380caca91d706ee08ec11c8b3301ee24dc6d490308a4b2a8c3d385ba8a232adc8de8abe85ef043406c804d00da39a4422916d0919074e1048256821b0364086884b00da163485288d0821b043406c806d009a074c1b58ae90f5a36b495e847f11b2209c5628ae721ca08ac1c780e7020e35f453841d3848a04345598a9f0682013495e819901b201b45738a0f148e274458f81d3005a2ba434a843708e2451ca0e82f7158a14fc1cf8e030a222b5429286ae8d2b043403680d9048a2b9c02692bd153e074c574875315661e34b068ac48a231edc6df84fb0a221e0494093cf1f89074e55983411cd22114238941d158a0e7c701822b0f421e6447c8536821b036412281d30d46209c036804d06d636b458f8b230c1e140460b810d086e11fc87491c32ba21a6433d83431eaa0ea47ea960b19b65722086c0d900da01340e9836b16460914351802d11aa1cdc38e853f0ec6209c6d68b1f1e0a4394115810d071e025407381070d2a34941338d990fe210c4105856d041a334c5614763809a503a39bc06d009a0dac34c88d51b5a1cdc55c8acb1cc61cc46f583bf14ed1cde453856a8e3b229c65046a380da01341b5802d11b250749c2847f0a7e005434c8ca72ba2361c2218d972c510dae734884508fe12320e9c0d90d462114413806d048a2c7c0268b23182e074c3c6843708e2507487c91c3002a005cae8869907323794615897d0686510c5cd41d381b201b435188451646013458f82450a0200b441387db11760dac54d8aa3154a2a6487c83431e0a43943a98a9d0f0614240e9843b05da57220e9c06d163e036430785c115463d540cc8a37182e1404599892512422f646cf871d0766074a38eca81047a14940f9915f0129074e1928e3b093a20440e98b6c8b8332846dd8a2086d7305c30785bb1a5e17041a0836b147e2b2c1a18e612886439411d8b9b0ea63d54599922701a90dae60b85bb0b820d043078d2f073e10e4aca836b171e3a2cae445c18c1e34bc51d8ab9155e0d0ca2190e50b822e5c1a291a68b7716ec57f46a392ba01b47eb804d048a120434fc8d10b93229c89f436b873e0d0c60b85c118561c0411d878106d63fb22e0c43908822ccc492894f19d916ee55b8ac91a862e7c1a0839f04760dd2160c34106ee03dc482849f1276054416045adabde45ea1e7c11b20f211ec7da934685030da423b922311e637e2122c24501b201b414082a790962452140c28108f6091402695d108f6331c23391bd2c990a1e5c286d48503091403680d911e601349118736848b0364026806d0502046c12292bd08f6))))) (q (q (q (ReplayFast.packedGroup 6 0xce490c8d6117a2510c730899501ae240424f8a49124a204c37590d483df07bca8842ad8082237438c88e501b20a9c413865905d222ec52f89e9144e2c4c5868ad10f5a1d6c3c1851b0aba4864866818a854f11e402086f111b106be307865924761d743af849f01121cd209cc0410de2331468386b107f6486a09bc8672992449206cc04111ba2394378871110a253cc9cc80d9157a569458b40d981b204d64e88a4715662b145779095153d036630780d881df2afc1a083fe81b34e646f788b707fd01b6307839924f6582c7aa83431a5e2dba030c1dd134501363838df68083010403680b301b2211446888e31cd2018409f804d020a451c67380ef0d52192c09a888d0f3103be020813f009a01b405980d91cd2211446888e300c204148a380ef0f961e6435481359d0e59144c087f4820b0dac2c68ecd20e63062077c04100da02cc06c884511a204fc734941d01de14dc440879681df04fc0598d2911c62dda06cc041016601b407780d9020a018485088271a4204fc09b83a081b3010403680d911a2018407788d5104e04fc690901a81b304d4465882701b2018402080ef1a4204fc059806d1ad2366c0d781390d622eb482742439cfe05020d7c09d035e39b48098ea0835f1f2c2938ba5248d04e6020806d00c2366c6b480d9273203bc690809d027e02cc1538e6d1d4206bc10a8885110639fc0a081390486343c69542a78f96149c441856c8487330c55f42158a0a2b22103c4e70a6d056e3e68ba481b304d44138061008203bc690813f01b2535c09bc139026e4da206cc04100c204d441380ef1a4204fc07a936901b204de9cc890309e22c4a09ac04101de01b4082c8d908fe02740598df11c6903be020813f01660134077813511c6232c0828287091904d6020813f016601340368c450237006400b811a820b03bc02080b3009a232c08287cb0c890416020813f009a03bc471848111960184059806d1ad20bec08286b10d4a04d450c9384820b0104059804d00c201b46b482fb1b3604fc07788e30902232c0828d2d026a046c2f380990afe1a8436a8193019a0e143cd87cd1e29046e00a8ea10236329a09ac81f027e1aa4352811b013215fc0ad807f026e10bc09a4137827e02cc3e683d6826b0cd415e411b802a4a942c94105808204fc03080f5016601340368d6905f64e6407788e30902232c29b92e10bb6099c0828061008204fc059806d1802015c3a18ef12b5904169cc83c307822fd207acd89157d03be02080b3009a01b446c8827109e04d400a8019002e1f2c4e940d99efa2b9c59f8d3880c321ec020c04100c22af458195bb0082018458180d901de03d42c6922f0a1214a45c140f581de01840208b0301b20134036907901ea0dac23f8e53104e044c5f1850916162c8c3a989c704561e1a07ad079157a2aa407a8be3021206f453d878d216e2b3a07ac50901ea2c2c59187531a6e41e434f8e5281eb090c83c40ef8082018455e8b0301b201b410392371ca6234421b88df159e048c0778be302161f72077d2370ad501860208b0301b20134036806101de2c5c140832881df11dc46a920f079e112c907907901ea4b1c4e340618082013403680610b5a018402080d900da2454077809d109e177c2f193f30d5e059491f40ef80da245402680ef10ad01860208b0301b2013403683cf1622046c5f18649026e41e40308b0b2c562b7c34285c880c341e4694810511d2018209bc0e705c62b3c0848d7d14f5046e1e78b1102362c2c156962b0a522b7a08dc5350a660b5c83c404181b201b4020811b026e48dc48b8214850f027429a8daf0afe48ba10ac06d0082036409b9237023608546058b4d25fa056c143421581b201b410a8be301ce04dc08d8041246e394c21b963118ea37945554215826e046c03680d9008248dc72984370a1214d4b188c751ba21eb46e741378236010406c804d00da04dc1408477241e235488685df0bc6176447b86a50d5e2f8c324815d02161b5434d85b7241e209c3ea853d0456206209bc11b008201b4153821501b2010404e806d02360fac233947b247e394c88685df0d4a1ac432486531ba21eb45f180e70d5e052482288270b7e43a421a81372686333440a41378f5a27a45558ae11b9e15746f281371afd10d6582965711310fae06c806d042a2f8c073811b256e10dc6f283ea842b046c020806d0bc62452091d23727d6394a08dc04101b201b4091884b0b1a35cc5a6922302363f5c9178b7b115e22ac21b85090a52060488482148247010406c806d086a048c6d68525246e27d472984371a8215e42ed8be30c92039c085865329fe337c9bb452580da048c02084770a4a483a091c43500820364036809d009a159c91b89f50246394a2b3c4350082027406c806d0ace16ec2948be30b9348fc4748b8d0d5e229c2ef85f28b771a6c7234567808203642b386852571159e02080d9086a50f42b384370b7634145f145bb80da178c2b5c5db1a8223422b3c04101b201b4729852591aa112e2ef8d40886b010406c910d0a6a213c5f190e101b201b4020853517c634a446f809d009a2ddc0828115114e2e32082c5350c922f8c427809d020a1a1461e90e28083010443e43d3836e5552086c6730cd629d2020c06d01b201341228207021a0104a0e8435037a2f8c29c85c10a1211fc2388b2307a6) (ReplayFast.packedGroup 6 0xa9e02088e5001a0f3c15343d780821bc495c8b5e879f02440a98041001a0364378816502c6091415e81ef0bb60f3ca7542bd80821bc415e409180822394006809107ae382c724440d8032005400b89aa87af003404882e3008223944008ede81df1bac70d886681230104472800d012203bc1eb8b09159a0ea457580410f5a23945668a57143e27843788b2906e206bc553920f0bbe3a3c65143eb94220ed49fd4371902647aa0d7cb1d0cb2183c48c81af166e21d428c837087af003407783d707422ba21ebc00d01de02442df804111ca0b8c5658a3f139220043ad87ad10521e0c28c8cc51a0e3c649c986bf0d7a15ec1628f7e876b06ac37442e397560032077c00d05c603bc67f861f1b110b8e048884f00821bc490788e5001a0ed44f08a1f14ae2a9c5758acd2ad2213c02086f111b210dc8eb860f0b7e1c6417188130d7a3652171c41516da24fc17143b58082239400683b517562b121dac00d076a0f3e3588cc4876b01043788091109e483c4728b250122270c06c800d18de0274a068f8703e6183c42780410de2236421b920f11ca341c66291d50d7a2eac51f8a9b05ae03e43079117067248ec3b0849e85c7565416b80f901e2336c0ec849a85af18f4837837a844b1edc7859669220d048e1ea92bd002a006400b8df90cf61a644b7803513561d6c3d688290f062ca41da40918082003406c86f1044a0242077c65915d5024602088e52cd5003606c80410de2048c0068c2f11a20bdc1228ba90bbe513491b8be30d5e1a0423b88e8801b0364091809101de010437882d7081a50bc00642d781b2048c04880ef00821bc48f7800c81df2bbc02086f11a52234446a8cc7165a11ec077409180821bc43e481390082584406c86f11a520244725413980821bc446a81338d8a44fa048c0410de234a446a86c52c220364b2982e3281a2dc400c8091135634d44d3412381b2010437888e511ba2c4c09c8b0d0eb61eb4414800d02a64564663813302461e0c28482d682670104378915902ca04cc15ec477241e177c2f193db29d504ce15e850903dd00365898b0d10521eb43ad8a2713d2297c5688aef0c1e1e0c28d85190f0a04cc55f8701001904ce5898b0d10521d6c3d6878504562b441278aef1aca1e0c28c860f2742289c4f48a5f00821bc41ea83b5155611dc90780a328f6215ca23838f0bb2045c1df868b02662a547a187492182200c5b043b58eb61e1428c851b0c1e21e459b895312fe573209cc04111ba239456880d90de204e455f83b502a60a1c0a48cc705ee06dc0b08be325da38cc8988aaa876b010446e8261957e0cec577860f07fd03be30780ef155504e602088dd01b2098409c815302c60594663853503dd098602088dd0de211dc130920e84d32f440fe4231864a08c4134849a8273010446e8aef1556183c19c83fe826b010437896110626235206cc0410de203641da8335076204e409a8b1115da2c2c55493bf15790ed623e88d4876350c46174329958a240c559413581b201043788719066a0ca444a8139026a11bc46a43a1900201043788cc529723c62194c0410de2036419a813906520e8458680410de227d46d143a1813e2cb4a79433590a22342194c0410de2584442887c88273036402086f1225d036602088e511ba03645888b17159e2004156804111ba036458b81391621054e02086f10d524b8439c864881b3036402088dd11ca026c378815308fa53cc413831123060ca45d68ca685af01045f180e724222afc5688a7d076a0ff416b43298082237406c81530de211f48b594f3104e0c3488e83fb0622028c1c8838f01ce392416bc04124221bc45898a7d161a19cc3ad87ad0f061424324867d15c2297406e854482a7036402088dd11ca0b5c19483350742278452b81528743200485e875b008243cc9fa85790d6253aa19ac3290136027c02086f122d637a421b8ea11cda052461986530d024a7c4dc833514ae2aec553924315990cd64008ee086532c4c55f8aab15a20d0421c839f06522c343d683b086532b445558abf0872026c04f80410de237a41ec8ea085af036402088dd01361bc423c871128f6394c41381ef0a120b5c58487ad19ca1e0a16bc04111ba1bc4388809b01b211e4a3d81ef0a1204e415ecb1326362c320f7c0410de22f8ca0d864881b3010446e88e501b207bc4ce937b054e278450f8a5715762b345758e0b1612183c651833b07523d9444d85a70d7e0d84594875d0ebe3f1a153c8011de251fa0f7c0410de207bca798311061a209c23e80d911ba239488e80a3071e0fe41fd839101ce052495f82a716222c2c58b8acf152620043d842a7854e0af45748a890f5a376215ec2e90cb2183c31e8c6f2a223514822813914ae49a454887ad0342430452442a794be2bbc4f48b13161a2b446b28a950eb61eb43c190450a3614642ae8d45148a3e320f7c04111ba23940f78b11162e2b3c40082a7055b240c55e42a783de2c4402088dd02722c5a0f7c0d900822374472871903de04d609a840d217a0a9c54d8a991e6e240a153c60f0cb231bc1538a571576425456642a78eb63834057834110021eb44148aaf10ce2f4c89241ef808223740f78aeb02722bba0f7c04111ba23940f78aab154e2eac54d41ef8082239406c8659054e209c59289c318de183c17482ad2a2207bc52b8acd0f5a)) (q (ReplayFast.packedGroup 6 0x2b82082c09f00821bc408240d98b1a212c02086f117664fdc35795af1a45035600680d90246010437882a311ba043c0a988e5052e2b445628aaf147e281c4e48acb0cf61eb497988270402510caec8041140e28fc3ed87191176102449e80d48247010437882a302a6048c0898244852f0104378800d01b223740878287052e0ab2160c33b0752140420180410de20a8c3ed8719117630348678b1d2c121ac465082c1033203544e88201126a24a41b0835f01ae575c0a894a881ab433c307865918de0352160d0cf0a02005400b92bd12de183c32c80d581aa0802156c0410de2237408782870546054c5868aef1aca331c3a9804111ba1eb45138a5f055a10ec18e95c8855b0104979882708fe0664307871911762f4c3c290cd04563ad46a342878546054c1b48719138a280c51d8abf15664dc455c91c30cb21eb4143819925e6209c4ca83a923ae0ab443a837117a6319c5b68cdb130e3bb2156c7ad0cb2510c4ca91d70cb2470c0cc8a3b1406271445d837110f233443af899316ca0ab403b86e91a890ab605b8d6085472134a7942879476271445d843711b2209c42691c303321eb44ca8371163a33445b6892d1326261c22f808b063a0fac77641539cd211f41b5410f80821bc4493828081b3003406c804111ca237405086f10122048c133858f021e2aac54d8a9902a637844268c0d12061ac43fe86a928e2032c500415380821bc40db8df30d51043e02088e511ba0284048812301ce043c5688aaf0682054c6f0884d1ca610dc592837682a7010437883d2821f010447288dd0142024409180e7073e137402088e511ba0284048812315720ce41cf80410de2099c2c780e706ee0de421b822b046a394c541884d0fe2470c8c7810f291a190a09cc39f09ba2afa091c0410de230cc5f1867d0e72328429c40918fb61c6445d811b01222a7c54d8a99154a27fc4e08a372912196420190cf04022c746f780d5932624a449a88790eba1d7c5b294a9034641a40a79190812302445628aaf147e281c4e48acb0c1e19641a08879219e08041b8875d0ebe2d9407b91b101aa01dc171409182460d040484123873e02442018439219e380c686841707be0f840fd80bf178102464e28a0314762acc0488ab882372aac5868aef1aca2b4452f89e9144e2afc3d6860f08720e7c1a091d721520ddc11d823901f203dc5248fed219a41543759443058216942d3941881b3003402088e511ba02843788e69086e211406c811b0246010447288dd0142046c3788e69086e211409c8aaf1dbe1ff43fa82952ab104e66f7811b00821bc47348437108a393402086f102360e7c734843706ee039c6198681148229aa08dc0410de239a421b88dd11ca2aac5688abf073e0d0468680e718661ce41ec86a881b3003402088e511ba02843788e69283a10dc422871901b2046c091ca9b153237bc726411b80821c6400688e511ba02843788e69086e507406c884502362abc5928ac50cb2183c1a089c9140e28fca0a820105ae03dc8bf411b867201043788e69086e211408d8e4d1565046e1cf80410de239a4a0e8437108a1c64307865905ae0dd45c480f904563934819959513b6203489e87990a1214dc3d186390f9e1bac1188a8281b321145558aef1aca2b4452f8a27157e0e7c3078341073a42a468691d7045603e44ed87990a1214dc31c87cf152a08c482a85c52255028602086f1124e0284a7e8b79198e00646f080150d3219ec87c897d12de00d40228be301224af2060d1d90bf502465948122801b003458880910182046c58b8d2901b1046e69480410de21f2206cc3a116150306006804111ca2b3c58888dd17562c5a048c00d01b241e40489653157a04e458b8b1100824f7ca678ace81230034588804111ba2c5c40088e5159e0ab400680d9054641e2006c0410de20244060811b001a48dc468400d818201043788091023634a42df800d050e2bac55d8b0902a650bc55383410c1e295c50f89e110f2080486783710eba1d7c5b280f723620354171c77f263a0df2143c00d0122030408d8d29074222548598ab882a7030402086f10122046c00688d121b2054a08dc09101b20104378811b185e0bdc122411b801a030404880d90082046c2068abb009a4f7c5538341050e2b3208dc0d901220b8c15e804102360a9a15ec0410de250bc026867a854f4af49ef8ac48237010406c86f1001a030415393df02350a9e32c8aaf147e281c4e48a9b164a102a143c43903df010437888c8835f0104378811a8183024406c80410de2594c11280c1185e23441228ba9289a177c5f186810635030604880410de203040d791ef159906be060809101b2594c2068d2900821bc41128aa7001a2ca45848aeb14ae287c4f081238f5a0e7c1b881ae81830364006809100821bc4b2980c103de048a112c47711a907be02086f1198a1ac499f415380821bc45d0412390ae048c23388d68183594c02086f11a52234446a92bd1bf2006400a8017178610dc233860f12fa00d4502880101820e7c89e86bd1652089448c4091801a036402086f111ca02440a98149054e07bc55d828722b2091491b8e53086e4df2143cabb159a295c4f080410de20a1c122909505ee06dc0b08aa717c638cc97641ef8082054c378816502c6091415e81ef154e178c2ed8e5329d610dc39c8d050c95) (ReplayFast.packedGroup 6 0xb842664043844e31cc2508051078a06bc080812108ca0ad40de81dd027a033c0dc81c108e20a04740824d03de010c0c985270f2e110c2b888270d4e13ac7a38437118a537a0f7c0cf1bde06e40e0843700fe038c00e81ef10fa49041438f4716f644fa143c8c32042441c58a41ef8f2a110c2b885b9191622e435381ee82030a44147832f044d010e090810100850a0602883c5035e12bc2588c9b052231cc0909187037a119423881c103721a3c3458685027a0b544778227019e083403e807901c600748ff85710f2a49042c98def0d5e0d8c57c839903d6441c5534101878a0384080426991be11c42634205878a0144102829084031c3c006871483fb078c7604005801a00120f7c1eb02a6189a0f5c60f15c906be125832d0521054e6d08afa829f027c04d832d0522072426141018202077473c40b1875e0cfc05841398bb217943a741358c96042412241338266224c43d8b1b026a23b45a38ad2826b0794560887b20c22c6a099c3c1078e2bf41e58aad06722b4c53f81e528b22b02091c13f15f9046e0fa82ed058e08fc3028326821f08cc31440d9847e251c4a58cf7011a185436c85150c7103560598ab4816b003455a40a19de22af2048c00d0dfe190444f404d801a0242020d0211a5e2bc2011c6d7001a013436b800d0046010405a80a109121b5c0ff8b2319ca00345878a2b155a2c545838f23263e4eec52887ff0a821e0c1e681d721b617c4075939710d213d416383271c82147205ac0410de61bbc37687190dae02d44758cb9154e2bac20686590c1e3c74a59842308c607a41f88301099102d600689ed1456298c5568b15263e2bc49f393970eaa1ffc3db81d703fa0ce47b591d506c1028602087b701aa003405a86ff0e061b5c65c80a1081a108c231810f0a5a0362087c4a90a120366a5583f081ab003405a86ff0e061b5c58a8b07263e4b4c0eb820d272e493c296880905d21ffc53189ed091221547cd8a970f9e0cb415d8c73104e29fc434965116d502d624486d7163e564405a8cb916022a9c5758f131ab2183c8b080f701f2183c7c289e12c1603544088b6d0d2e24fc82e40d5943e278431a8b330d2e3da410f8b58816b2c7c5158aad162a2c1c578939703ae351407b960b0465010602086d7001a02d46c68b18816b01045918ce50dae02d43768d8d0dae003458789ed14c62ab4569931f15e24eec3c1818b264102d636b800d016a363455640b596461b5c00680b50c5a363467286d7001a2c3c4f68a63162a2b4c5839389263e4eecb15878321b613f427a85f10a3a093c79f92de816b2c7c6c68b0f14562c5458383cd15e1024637f852d113d021e32c8ac480831b5c00680410f6e0132020c6d7001a0104026c0871621010602087190dae003404886d7197200344f68a2b14c62ab4569931f073e1ffc3aa833904d10106026800d0dae0104050cf1d1629010604387ff19fe010478e92d515a5013636b800d009a02469268b14809b1b5c00680870ffe1d5436b800d19fe2d64020820d07f632e4ac88ebb14562b4c583931f249e3cfc8c98233152e02d43e782292a4a33c2020c04d143e295c5888aa72ad201044da404d809a021e65c8b18809b1d545928b59197256445158aad00833dac3974023963632e4589400d810e003402086f111c202cc6948335027e585c011804d035d021e00680410de223840598d29066a585c09f8d21035d008e020800d027e1bc4059961710f63adc4708335228e23444139018801b0034011808701b22af4020884b2c222c5c37888d111ca043c56740878046021c02086f1001a376c05088d111aa213483c847b1339021e011804111ba021c00686f10122054c091899c8123008c02088dd010e2af4554834111ca2b3c21c81ef162d021e011800d124e45ea011c00d00821bc406a8d71004500b616f82e50991008e00680d500821bc46ed802d0046028408d8135012204cc3ed88d111aa354415393df104e10dca0e860f0cb2470c00a80170d3243e44be896f006a1eb41a088790eba1d7c867820106e224a40f58b65010e053c14f83e2826b352c15e413380821bc46ed80a10236008c568904311a9028602086f1185e0ec412281bd0372028208dc023005a046c24480410de2376c0488d4b009a0a1c16086988237122402086f11bb61c6445d8ca91556046c09c8c2f0762039c8a380a198662f8c357867d129100b601180410de2249c14080a11dfa4ca2011c0410de25844362813511aa04140998015004619ec65392030fda4b5a011c4890fb6010437896110d8a04d44228ca111aa10dc082802d0266470c00a80170902361c01183fd0752479cb1288b51f1a1254106907b062e0efc149413382660102082c1850d5622e206ac00d01aa163406c8041057216fc4728719117604141568ac5155e28fc4e4865905c62b2c100899307d62b0c3008ecb0a1246c41da8fec85c756f476642b980821bc415c410f821e240a16bc6011cd50ab600680d5020a2d14087c7fd1dad041602088e5013e036404e92230902163446e8105021e0f5c39c94ea821f036402088dd055a2afc19d810e855b010446e88e5052f0ea4568410f80822374472809f01b20274378922309022b440828b0d15de00b455f84370f5a0ff44f5835f213a572453e820d152a0c5c3a983bf05260a2c028822b1a36))) (q (q (ReplayFast.packedGroup 6 0x88e11482228ce34b9c53d867115bd19ee04f8847235d17262d7919f0b91193e0df8d5c8c87211c31bc849002918d67a388be8c634694185861f88ca005213fc27f099917ce03f86d1065e56c2139c5f30c3e131419682730f3205b442c461f8366509c67045f3899a131c139915d0f31176e328864b0a5a1a6a04cc8eb03c2437c263409783ae2bda04ac0950132025c00a45c98fda1e5a2d6c5a90fe5164e0f48592842305fc10845938d163b722bfcea30f4115b68419553166515162a28b1a8acf23ac5f884c68313302c2c686ff0d4a06244238ecd143a2d3cab940898c7618e407d80890a3d13de0068ae4891b1eec545440d801a2be21bdc8e521fd0d161698330850b2acc1a08a9e848b3c1c3198f7683e301447cb810b11f606d40f84045a61e1c2c3848044846b197c3934121802a1bec6b84105958e28a454540fd89f629ba01fc831118900d64f18aa680331ffc56e40158b5a005409080170032378407e8699006a041411a4035917600d407e94050d3100d62c988bf0dae091401f8cc7002e005400c91170242164c4608de10cf617cc1428455117e06b421b897d006a1b8c4c68b332b2e25f44b78595127a2db2082c827091900fe082907b0032005c00a85c9007e10342c988c1117e10dc36b8566863f0d8c1af817b05a23e8201fc593118210dc082907b007e41e400a8019002e0eb46f081210f7e1d5410e86311f5d08d62ed88c081fb006400b80151bc204840228a0117b615fc5f392d2808b00fc83c810520f6181433d83b30f6a15b42bf92d3002e006400a804512fa25bc01a8de1046a1114943837b235621d443b834518fe13dc46087890dae18dc0d58841257a2ccc48d864f19ee24cc28684d101fa58a433e95d10c4a432418f8fb28c0b005c00c80150c3e266401f9079020a41ec1d68de1024218149a082848c0b00fc83c810520f61ed400a8019002e0eb46f08121086e1814318c3392755187e01f9079020a41ec3da83ad067618163a98e58850b0a1450045f3820a41ec00c8017002a17265e3899889ef317c41f85cd0f150a16230838e85070b7c19941058b5a13dc33d8019002e00546f081210bb6006400b8015006a25bc4be803f20f213dc33d8105198e0ea43b341059bc2006400b8121002a18145008bdb002e005400c85c92ba213dc0828f83081a263400b8019002a011409087a10d3220c430f4105802e005400c860514021724ae884f70cf622ec6f08121104e216442d8db90be6266436b89d3131a0e3c60086c50d560a141418105114a510487b460589ee181434c92090cf5181627b85c92ba21814246461f8cf6006400b80151b7217cc4cc86d70ad64fda302c8bb06d2121433d8019002e005441388591b7217cc4cc86d7131a3ae49fb45c989ee19ec2e486048acf3ae42b346058032005c00a8de1024231fc4618bdb140117ce33d8de10032005c0908015118a176e21b8445275513de2c984f72ba215fc96988bf0b931b5c36d8245848a4af22c9c57f25a6005c00a801912d513de27b92bd2462091227bc5ad066f0cdc2c99629117618b401f856d002e006400a80451bc204843ce848d25b61e8c413885921f230745a4899909ee27f4211860f09f6189435888eb11721ff443385e9030a22c438b8ed889ef38a427b4593802e006400a80450242272c19bc6990b2610344188019002e005464388c10dae10dc4c694c321f22d2419b4593807e41e43d68019002e00543ad8cb91a2e279c8fa8631086e21e4a61836d21f10cde19b899889ef006400b8015101a226c27b8a01005e3a4227bc80d113615b46c4817f0c1e13dc01f90790032005c00a87bd12fa25bc01a880d1d86226c62a8fe0807f15fc00b8015003200fc43d89d32a0500fe2c988890032005c00a803f10f6525c4d287cb0f9a57ea2c9c8870b2516ee236838c8b5b15fc96945939c02005c00c8015008a04843ce80b28aff0034700456d8ca6005c00c8015007e164c95e865b1ffe26942bf8593257a195cb14865b1ffe15b41c883c907860f2c33d90f920f60c942d687cb0d3208748ba45ad802e006400a8593257a00fc02286530cae32f4b1445938032194c00a801718d915fe00b80150032194c63690790cb24af22b6c56d2c52194c00b8019002a011401f87a3197915b62b687a90d3115b600a8121002e00640228c8c8ad701e415592408acf5624700455d8a2637122a2c00d15f514f633e8c2c832b065436945258d6a2c6a28cc647037e088a28ac6830a5a1f2c3248229044606fc3264505801a2b5a254cafb08bf054c6c4444b90ee0ebc1b0443591da1a24721442f9496003453144178db6102e5568403801a2a82200c00d14e50fae569800d158d0a6614c83de839f10040e743e38c1e2b9a1ecd021001a07aa1ebd01f1e4251ca1e9cc2b28660dea1e7cafb100e2bda1e6cef715c90ed627d8ae086530ca457743b19e4230aa1d0ccdd15650dae12488188637371455c42f791820bb6563844515410b8e8bf82d5901e369a160c87b16350af61268bce8573134428e42ad9f2e0e2c1c486f90dea0722153c879222a0d9c19f8b6508223342143c4e7050306342c941ef921625e43078d450c72248c004851e808701441e281af03de194c342868b008507be2ba91870a4e4b02021c28100a20f140d7810102420774021832f18e6) (ReplayFast.packedGroup 6 0x5342998e6c822b1a0c62140c781661f34026928f10f60034b36804d01661f3494780b3001a21ec0f2815b0123327ca489399111e330c29d8b49156d0136059800d03ca21ec048804d02b64e6445b820e809b024402680b3018e19fc3768c330e8a4d4a063c87b001a0794aed4091809a006c05987cd001a07941e38091018e045408b816d05262dcc02a80150e0642820b6c3c7003602cc3e6926f044e01e40728f9519c207b426140c7878e1f34476843500aa056c0638292822b02cc00681e510f6056c08a4117809a02cc3e686ff0a6a42843a292cf02990246196809111da013405987cd001a079443d815b022e04520a6c00d10f6327ca4880b303ca14d40c6940720221a9a08bc01b022e005496182290429045e381816081230cb41e3804d01661f3400681e510f6224c0ad811701221a4c29283fb029a35a46cd8161002a14ac0b682770ae1024600d809102c200549618215831a4d220b0c01d013a40e20a6c2290e2a07040da84c6822f0f1c3e68893003a003421a867f022e08a49d1889e822f0cbc9b58435003a1f3420486a9031a05845f540c7a4de09ca026c00d03ca02cc02682150f9a09843cb85270a0e05341158def10f6031c53e8aab28ba12ea063c00d03ca01340598261029a092c08b80c7217e08543e687970a4e141c27182fb050221ec9cc83290782146447681e10812455c26543c190f64e6405987cd009a0a040068117018e007c10a8261029a07943cb85270a0e092c85f832900aa0f041498409168a3f72204c32f27290f063e6926f168a3f744768272865300340f2887b078e0ca47788b9c84c30034059804d022e031c10a81e50f9a209c130885304961f4429380550a0e0a441e3927c84c302cc3e68281001a079485f8859013a329a10ac0b30f9a00343eb8c4b013a026c42c4117803e1f3497688cd10a61e741268840818f21ec006804d01661f340f281170a4e327ca48815b018e149208bc79d049a04562928261018f10245358ab729ae4dc4656404d816621ec9cc87cd001a079404a8d55048e2ebc3cc8859060e327404d804d018e045429681171c6614941fd8215078e130c7278ea0842b37bc10a9583081228c208ac87b001a02cc3e68d55048e1e6442c8307104e079464f805529220a441e384f111e251d2063c0b3012a091c3e680c70cfe2f3c6198055022a0f0414840c781661f3404a82470f32209c6aa800d03ca031c08b84350d1238cc2c1c1330a330f5c460404d81661f3404a8d55001a091c3cc88590136327436b804d0dda031c08b84351c664934abf404d8dae02cc3e68d55001a091c3cc885901363274183887b0e2a013428c8c9f00aa38cc14883c724990a060068583050114969cc88f3160e2c6c292889891e74e6478e889b26c523c64f1933a91df2b54573953115d5223e5538aa32a622a72140c88f1c120a02466c5330f2d223e2ef8859194a026c447433591aa311419a88cb88f6005242bc477044a234c2f2944710ae4974186911d07f2109c065816891930ce4af542e381ae0b8a45ac8392959003e5358ab1001e2a0a07ed20b195a03f431248af813a078437c9258915706cc92c488d9096213400a44f1a7ea2c4c2788b0491131ffc580488593c62b5a440c247179d21064208859013a3772420d301278520661858fef040e13b240bc6cd17e120565148a969007200c5504807958e10fc55a40cd819a0252402c8d303822342401ca7317762a2a341c6830f9614b485087ef8bca1a6234aca3b140602322f3c29d12ae25dcabc418fa4b201ec0c79016884323542388014883f0034545410382062a341d78a671e963d241c887ef151600347fe8a831f122a2420f8a95084628340ae81650bce3ae45bd84208bcf003454b80ad152110865a78e5b0e66520220fc10323022a3216ec8df1b5a383c104c79f11a5040e7a583911e920ebc16e88eb152a239454b807515061fbc53381e90fee0fec20f928d0842383c9518387020608240b485e71a0e2a422f3d36b29760e1c00a8c3b1a3108261fc8209061209646719481002a4b2429885810bfe1a542f385b91e551fde2619335254e0e1a16eca6703d21fbc26584c705ba4a9c1c387ef88da118454b807515051f761ad86288f572cbc9ef87aa8fab11b46d693df11a61bec18380148f9307a434587508f6b2b74a718f8283971c9c0e587248f6323ac45c47ab8df600523d4cd731a96377c00a478d8df61e323cfc5e504010cc626384cd060a0cc23c6c6fd00291e1e2f081bf00291dfe1df92ee8ecf007c7ba4763a31e413a3aecf6f06c6004c1b3833f082245421d2c7ab123240a48a842a7874a08743d587531af21ddc7b783630b4a13d443b82a6842319cc06e83af10221d743148a5d10ee08423aec0dd075e004c3b880b106ce05fc8a847438f4a20ccac988668e731d4c3ac823e89e733dc2798b6c8e6f1fd42ef87f88e6b211c76d45918fea1fec2d785908e5f070400a471d864a1eec135470f813a027c241470b8f4a4cba383c87315f6296456b4485886e38fa1fbc3f707e206e424247018e160052378cb3f0c491ba619c962c8da30acc1fb460595463c1c55b431588e211bc3024251802a094494a884906291aae37c8eea8d4714cc34fc6490dea1a6632685190c9106c60d88748821b0434a304695a5921fcc18c85810029)) (q (ReplayFast.packedGroup 6 0x1bb433f88ed29ba1d2a078c91507421a341318aaf120a29ac02a862d01aa2a646f7839701e2222c0078e65018d098e1d0868d14d62ad4006826315810e8648a89c51476280c43d8abf156a00345608917155e2414481426384c60e8248bd28f11da224c1e3800e922b0624557928f086a29ac1d08dd30dd1244e2968e94920b0da41d0490395320f5caee41218242146247fc21710a64452068c659138a28ec54c8def01a123e60f483bb099523ce9088a6a91e354e47a948c5940627148d48c2081df415407748b7878a4c4a44fc86910da1f0c2fd488f8d7a5614a0c4695938a28ec34a8a49129608f47084793874202d45578abd075218b49b88ac1138a28ec50188870f6e19641e091150f562164599879300ce203c27e8fe309e5221e408840f043e44845ac48598892389a3d5c839088e23023c9cb6d17a24f3c19f88fe89cb23841de87ab08da2e4418883868743022454c80f50d622ad4059815b03122abc1de88ed05a2003c344905885a323b4059868d2a5e416c0f486ef00ae051c3a892ab28cd03d643d80f4831321eca2f4089816a022444a82d1157a535c55b8a9915820e8455991bd155e0ef40c48389070e2ad408980b304aa094c8e181110dfe3b942724189886e230c36b8ab50166062496588870c910e865608c21086e355c53583c323360e22171c6d70c8e320a16ec6e1243e1c9a168c08910fe225443e42cb89ea13ec1d28853138a28ec50182cb222a4542165c2d105960d7c70f8218821f0efc34281f081132afc55b887b157a19ac54c89c51476280c3db808915060b74087887310ee184c9b88853156a087c10b800d1f462b044b182e3155e2f4411982d50ee50b8e55f887b09120ee417180e7021629ac9c780dd083a05dc09342dd956e0224541887b157a2a6434e83a9155e0e84560836b08da237c5978c1105b90e8643d8abd07522abc34e839105c6039c08583a085c74b6c1c5905f1571043e55f887b157a19acb0e8a8305c6043c19f80d72345043e51d8abf10f62af4335961d138a3d54171821f19a2280c8bf810f06aa21e2171cabf10f62af43db89c51476280c1718b590eee0b5427a8793074b0cfc06b836285c721ec55e87b7138a28ec50188750ea60d8c6b78ab901ae29ac126917f077e0b541c38fe1195e1f3c558408990f62af43db866b1532271451d8a03043a0eb451280b51582214cb0e885705c62acc01886db19ba035c0448f69239a308424994e4811328941d6821d0f6e464c698877710220b5427a83a5123e25c4044485390e621dc7d742e3875a08743db866b138a28ec501961d10ae29ac4298ab11fc2263c1718bb890af0eb410e8d6f196621d4108919290a7042c34290230c9a2106284831a8faf23740908d4b0fa31e3446a411f957e0ce443d8abd075a097c3828dd3138a28ec50187d1144a0d8c374817b01ae047c5ac8fc11fc21d648bf91510592086208fcabf04be374c43d8abd075a0ce41b180d70e0a1f440bd8a25138a28ec501831f10220b5408f917f045a45443bb47d19ba626d23d2c0b5158113ce7b487750ee6085c279439b8cfa1a7a118c39b04611d9eac5960e80db196403647639fa224e23a1c7a52c351cfe00688568a5718b429547338ea61d0a38ac753189d0ec61b483b08d271edc86d466d86d2267a32ac67518d10d0e32a834282cf19b4b2841658f4a059a0acc00d1ecd02560ac809482bf057c04a411182220252070c0e10129038e0b28094803b00740714169803a05a200dc01b02d11a3e33990dc8d0723946a587aa8c8b01d455a461d917e53a4a01461983ce26f229fc01f0a7d160e06780e7028514aea5a949b0c7632d40788a6e8243352c23f81208a4b238428c847b08f2048228cc8e111aa234c426878c89e320c45d14243899a090c26344ed98360ca225dd36b0ec5105e32586510cfa14e200bc017252a13b2204d5d300290f063078659183d0cce0f4868b0e910ca600a88470c890ab643b866b0c4d032e23091f1141a108c99e84c5098e3af41a282d300fe313439880cb012a0adc8a4881b2b1e1cca141c873113218643b9428188aa3abc462427392e2147a130c46d05b9090e18292b0842b042c156420f814611dc47088d511a61bf437d8c3a83db1a341e4928f03d21f2c3e690ff27be015c3d58d5c83cb1f2c2968ece82db0f0c3438f9716560794779816c83cb1a1c59585351f2e0704a8d4189a59611ac3ce8223070a4aea0b6d2ed0c8e38ca0b0c1c119c10536059814d009a06242e7801482670a4c14789af06060ccc141807d0ff2467c22140c78ece0402048caa3082e2a7a026c0b3009a02440638827181e0582063c0b30f9a0134048800d0d1e04cc0ad80c703ca49f20b0c7cd022a003432287990f2e091c293809502c21bcc7a0409181661f340488c0f189600340f280b30f9a013406381ed002a083c43d800d1a1605240b6420f8f9a0f2c346900b0dde063468586a504ce4e0439f814083db01341e580b30f9a003404e81ed0d1a077c379889f25c206dc12141ed801a01340a680c703ca21ec0068f1f1e1e27e49b1416d87ae1872048c8270121053634381091e69045e0838c00812302cc0ad80c7009a02cc3e6800d03ca02443468582812300340f2887b0121031e02680b30f9a00340f2928f018e1a1c099815b022a3c7436b86490c96) (q (ReplayFast.packedGroup 6 0xc4c0d980150bb220343a386b1168e581c8f78d91001d06ce04e88aa82430ce43f28a9d1e0a2a7a029c121041e014c3c68851001a199409ccb47158d048610780530f1a21344288ce51962003445d84e507b22d6c5504053841e048447080af1c86003443d88d527be323c18980150c0204e43a3911903ce014c36985b70add048665888bb08060f6409083350a4a11dc3328b471596232454d4121841e100c18980af11c20484240884f002a06cc3a586b110f64e64007833b117632c41ec83ff294a22821ffc87b07fd1206090800f067622ec65883d92aad04861078403062602bc47081212c2e120433281b3294a46dc3a5440391c22352107c403041e32c400688bb07b2315c57a420f91c213dc1078dee89ef234c46884790f19083e107833b001d11fe4688b910f1911f697a880517220052201c40311c2003446988d11f161f345454403801a585c1e1cf9b15ed083e4708477041e08944698c2f07861bf43c686fb061a1f1a057c5050a322384057847d08fe1e346228014815f02bc28c840309ee1a241cb852a8d131a34200452b9bde10dc5c445058cfe0034572850511c20484344800d0f4914160068af5001a19fc346868911760f6432988e10a561b5c4688ad7104e3c12057c689066a19fc28c847911c21e344688525104e003405787d115a902be34483350cfe1464292800d0d1a22ec1ec84770a0a02bc3c98b08815f02bc57a47d195ea1ebc5728d8115ed1f1eb1c925c8a3313dc28c8689001a155c3d2cad70f722bd48b28af68a0b1a24282479395ba29e47128aa68aaf23842ab478981ba29ca2abd2930fa113de33f84f6866b238419a85570f191db63e68c4a8e8b0bd42f341f1877e07c2384c6f918491c060068af68d2b1c243804561867246ca1cdc6f50df200521b8c1930da90cde38186ff00290b5e1fd91e685970efc10a42638c9a19240848222842b042c600418f8dca357a0c4c46908d600520b4c78d11ad006e0b481b7003505a6a6c81b702d105fe29a8648823f334416a821f0ef103d662f883f244102266578386806302240188ab1001e2af43de84fb043e20443bc4089940628ec4e280311562003c55e866f01121ef427d80d10c4a1a3c31480d701e233448bf95fe81e301a42d3859f09e63f04ad940d189f61ef433788730eee330410e821f042e3e8c4868cd10b4e1684315855301ba012a05ac681042902260078abd00622ac433784fb01a202d404440d181be0e6419c92510c5502d60078031156213ec06f8abd0cde2a64314862b26e205fc55a844b11e5017e1cc833905fd00c6018805f016a2ae43e78a830f46003c55e89c51476280c6e983ad10fa214c44a8857023e29ac8118a988063017c05a8ab90f9e2a0c3d1800f157a271451d8a0315664dc432c8dd3075a3e6c5128857006221f455d8a6b019e225408f8a9901121e4c1dd8e0f0d1607a487a8141008e15849648c80816b003c02f877b000a2ad202fc189156603d455c800f157a28ec50193710ea61e9c32c826300be03c46bc821d0eee13f401880df0595017e0078abd01ea2ae405a8ac1031e2afc0c48ab304c633549b887530cb221e419f833d16b61e4c54c905301a21504541805f0d2a0b5c93a868b14d5017e0078abd138a280c0e281e914d60374347812d09ea017a16bc3b911d64c5c16b91c3200a11ac3a786030acd0b5e30095350e9d098e0c78abf001e2af40c48ab301ea2ae4068875326e22d6c3c988eb1532196443c80b515821a741d6834f0d16383c0f48a830c524c5c27582d7066d063e068854101ea2ae40c48719016a2b04559800f157a271451d8a030f5a20c48298c870dca445c49e837124e103460c48ab301ea2ae43d2800f157a2adc04483690db6124c068418981ea2ae42a0800f157a271451d8a030c5a02d4560818f156e02241b481890f4e37bc3a98ead00e221e447f8611250240d48568788842b0eec10a418f8cfa03d405a8ac1157220c445f86d710821922022c315008a235207ac0f503da063c3d241ed988614b43f78b40831f03d40c78c430a5a1e7411588270d0a02240078abd14d60e8c45f86d70bb6039c680418f8a5a0e6a0c4c00f07322af207acab3001e2af432c81ed01ea063c1b48ab3001e2af44e28a3b14061edc0c48895023e37bc9b88a8307322d7447f91071576306c19481e104c60b441d08629226a033c45b8a6a87431db48ce42d1a3be18947fc915284c70afc25d8ab483db02d407a818f09122b0455b800f157a2acc36d8d590cbe38a451d8a0326e258746a39163118a24fc82e8b32831f0da46f780b5001e2af4557839f06d22b041eb8ed324f903d654c8ab3001e2af43c980d501ea374c0eb8aba81eb003c55e8ab30cb22a6407a8e0f07760ca4234911e81eb2acc9b88a9901aa03d45414189801e21f207aca6b001e2af451d8a030d3a03c63df80dd0c4e44d42d1803081ab093471e83b9195d003e07a800f0e3258ca007cab70d62035407887cd0f96015c0c7800f03121a34476952f03d20f240f681450ea20b440df85d70e2d063e06a80f10f962adc358867f031223b455a86ed0e8a1d1c0c786070b5250020c4c189155d03c655b86b101aa271451d8a03122a03c4559867f196221ec3518ac1157e2ad46198263155e240c06a81110226094c5d287990f8e209c9648b3a84c7) (ReplayFast.packedGroup 6 0x21022bfc05b00ba0204041808500b210dc2368a630afe2f9c51c48418ce628ba2bfc46d14c6062421b87bb146602a4055824d0f6e43a44388f83104e1ff42bf8a56825704ac4508a62885f265c517412b8256293c3dd8a3311ca0dac3c691ef1b5a28ec8588a5e825719ac28b80a5014e02ac46480e7025628bc0858a47108210ba464c66b0f7628cc1dc80850106020402e805900b6300451c87a710ae316453148c59eda22de36d842e9157029405584fb0f7a154a450c7b710ad145e28b8a4f073228dc3db866b085e215e45090e88a2f215c28b48a397fe1d3242bc857075e28ba42bc8570f7628cc1d48a3f03d21edc87488271142298c472846d262e05a2450c8270f7628cc05280ab1062294c12687a1189614243e785511485222e53187d714ad215e42b83a9147d215e42b866f1485215e28b8659148e1eec51983af145e014480e48418db61caa41fc86f106210ba2dcc4132c110bee1f882b11cb649fc071816305f600542dc8ecc8f771eec8438a5e80373af400d47bb8f761fbe43d8a5a8f770eb43dd90088227044c96447e58f424b241c5467b943a19ea3e8c8c1117e06b43e88a1314962cca3e8c6e315c91f1e86983268f4b19ac58347938de61bbc00a4701865e01fa30dc61b10f11bf601490668df723946a887928da71bdc47291890e011a3628c88e525f61a34369878d0df62cbc38086fc8f2723942a293df10960052380c8e51ae64f7c00a46fd9de22efc0068aa115ca1dac5ae46fba5f61c02369d2fb001a2bdc28c88e51aa11a364728391075a0ebc081868d0f1a11bc19684cb03d229e46a594948d1b0e64472800d165e2a82344ca2313ca2cd22a2c8d311a211bc3c64519801a1462114c22902c1146644a81531991145e1cc8a3689ab0034509435389aa400a119c66b1ff21894b0e9150838f048c54b83ad163104b61a982ac80cb2c643db8023160e2d643b9823300ca17a42fc86b715c613ac58c8b0714c627b4515821d042e2a5c27a960b1ed63fe467b8af115fa243c027812d14fe014428b412d83a204b2032cb190d6e1edc433887105e201942448a6314561cb439281c70dd602344af9193064d08ce58c87b70ee613f458c87b70ee62d6453189ed1456085c10f8cd104663e8c85d412d875e04b228bc6850ade15dc2968004897f106c35d88a28047008c25f43478eb20d1c43c43b18be202be41686928047008c58c8b0727da52fc0108ac115a60ff458c91e714fe0d8406b8ad315822c647ea8fd119a619ac12f83fd14c627b451587b7110e085c119939700661ac43598fb315fa33444a38b6522fe1dcc3fe8519015e2c3c2a283bf076102beb0180af0f06145c7fa454584be2b4c3bd8e3f07632ab41d88941047d146689f911a80472b4c47a8b19160e298c4f68a2b00461edca5f866b110e14643128033042e214a28ccb0716322b4ca5f8519110e19ac7fc87b714c627b451588ff22a1146606f82ad17a100ce019821a830b21dc19e91510c49008e58c86b107aa2b4c5318a2b15fa52fc35b85191172061458a939703ae008c2a245199632298c51583fb2516146458a939703ae151631190fb046501ce10e87c5075a01cc0d982c922fe0862039c91d1232259c4888073083914662c3881b0d9254ca1c4d11f29de0e2223ac6810e1105de0bb817b02590b86170819100fd0b066d58a8882470b04406812308073bc4007439387e211d42398014824314640908053162a1514a8a85190242014c58a8393086a54aa090c1210a321a240268afc8243151436981210806209c00685190d191b4e00685248d131464344800d027e4fb2344c6890806146409088270d1b2bf42ec8ac68d132d1c2a2c5190a8919965ab816116a5151643d85448bb3238c2dbc8d31f1623422abc5e116ad107e20f8a968a571e5c29a864b11b206f467044038a3213940068af50a32139400684028a4b2eac57b45199056149428c94da8a4b20ac0268af68a3304fc240c82b15ed048628c81211056120428c87cd027e003c00680751629146657b84810f9a14167cd8a8a8903096c272800d090113969dd8b0e89032bd4201c82915ed048600693bb161e1f2c3d1800d009a2a5c43d924f02410a1e5518b070a762d22011c00d249e13f427d84eb0ffe1d543ed848910fe0fec53189ed1456225420784112326008c5ac8cd1152e15e411989290902100c58388f51b322c3c3358a4d0f9e3fe453f86b100a222e42b885af050d008e44a800d249e13f427d87ff0eaa1f6c244887f07f6298c4f68a2b081e10448c98cd1152e2d6410b835d06a208cc7d184e5160e23d43358a4d1ff229fc35888b91c621a9435691410046052473f83bf018a039c73c44e5912a003453189ed0e321b14a75920d23be2bc2240c7190ffe1d543ed800d14c627b4515841119a248345ac8929042e0d742018fa323be189c5878af10ca6244a201c7ff27764c8489687e687ff1f3c64c42c790ce21c416382f116d50cd636d83ea841f1f3c62541b390222d62090d4fb163504668878af4815f20d4b00405380a6083c05788e10232214442785570f1a06cc00a4119841e23840068665066a1e3446783070272139408c84cb07920f1c4014119841e1e344268ce50622233c45d8cb107b2014c41384e503d204640908878866b32c43328053041e209c05788e111aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c296868504c500ee3de9046807300e40b68a0f0076099c50b403b82da283c0298a2b0202286c0b08a0b0f9600ec4e1865b13ee284c947813f140e280c03789ff02b601d20b0c16d02c2283a133ccdd04cd05b60808a1b02da02040268a1282db27ec0808a1b0a2a282c3e0816d13ee0eac875416d8202286c17b803b007205b434389ff06720ca44fd839506f10ca63e68e7a85ef21ec17b8a172302289a17bc8e711da289c5a38a06852727dc33983af006e00e484f410184ce0404511803b007a1eb4a80410189aa0404515426789aa28aa0f8c35911390406887810082c318b432b89c2820321ec51340e58cb22a7a063c0591a8e03dc1e088c309260dbc80a40a98e1e120c1898818814f19643378ad4812b11ec1f882ab07e6055403f80851d76025423d8e5b02be05545a787f311aa237446d8827036e39a4006809b0f6e029c274850918a62bd2053c7b70b2a133c00684eb09c64aa45c081eb0c524f3c57a8059004e140493987150ea61ddc16781f51f8d025623d8ebb11aa236c206408585660aac0af81550b0a01fa040c0810246173c3e6887b02b602540548085086a0ca4053888302c2209c3cb87990a12149c1238195018e0394080813f2906033492d82670d52161c36a40c7812a02143e685cf0652029c441808110f6056c0548161104e1e5c2938799048e065403d8079104a031a0cac1dd205e3b720b0c4350246058421a86350245029e04a8085086a02040ad80a902461f3405381950f2d029e3e68095078e224c0428e81086a02040ad80a90246157c0538195904e07c2053c0850a1202a404a843510f602043e685cf06520f1c0918799048e029c149832f018e55cc41285af209e04060a98ae51f1e5092063c7cd0f32091c04285270152025421a887b0102173c194809d02b61fd43188981027e057c0a983f307f6227465540858f9a02541e382f711da4a3c02a80a910f6173c06380850f260dc2042c085001d031e0638095078e02a43e682f7251e23b4449865302b604fc57283cd1a89031e04a83c701521f3417b928f00aa031c115815b020204fc1e68aa11ce229ca080c6d7012a0f1c05487cd05ee4a3c02a80c7048e23b4040887b0246173c1b88101108e063433d410180aa031c123801503c206544138797020214dc2738a1c832b065499183b4832b181c3a68195076b378c2634371818e091c9018371108e00540f084bb065e1334937829286e31e5c4c8820718110bde054887b01020bdc9b18f4705f7203409f840285ef21ec040812302b602a43e681f1104e1e5c28488c305ee003c858945c85ef3df409f81eb02a618e428841f18c6a058609f800f029b2d2408ac091117d02a604a83c710f6020409185cf0f9a0454054928f0d0e098c0a68535002a04240ee864b028a1b5c0b088bf02a6209c3cc82771b260fec383889d160a2b841da86690c4902a63e68115012a056c43d80810246173c05485330a6a00540f8813f0e060bdc17d83cb104e1e6412394830d5e1aa4066858706e10f2e43d800f291642c400742fb812a1f3408a8055015214d42e7801502b607c4381887b027e003c29983c711d2432c35482470d620a3c1068cc92c8d0bde0f082f683e307c40f086f905ef19fc476925883e321ec254410182020ad43ca87fb0b921fd2099c4b902570a44149824724dd02a63e6811510f6056c2e78baf0f2e211c00a86990ca619fc05481530e0e03f437840a997f21c0c4748bf3219502560ad80810f9a02543cc822b015102ae048878e815321ec052813f001e42c456885ed1555025609188270129029609c8afa812b0bdc09f927c81031f34422809501020292053ca092bc21fd2052c00f001a02168588afa810302943e68845079602542e785d90f32091c0428053001a16dc441808115f63df40068ae511760f640068153108a1e5c28486390dae39a4406847b002a06341f687fb07de029c0678dfd0199029e6ca833526c1020602883290102461c5048820814b10043e688450eda1e6411585cf010a00345728e6f154102563cb85570cc902164228695188e220c29540838d2a4c2a040c0510265017635e8f52804b0164012803716dd016602e8a5f00b2296c525813f0afd01763f780598f6e02a4055808510e2209c3fe87ff101a295c52f80a514a602545318081147e145c02c8a37010608ac53180e91476108c053805d07e5029e041822b00b228dc28b84372689025604187bb1466092c1158059146e145c05480a7012a10dc24d8c2b147e119c51d40958106234c46c88dd2602025452740a5810a209c04180590ef634443fa40938f5a024a041c083148619bc4554095948e197c46240838106209c042c7b721d1020e3dd8a330106294c3e787988103016451b84450101020e05480ab0f5a20fa040c5172b29017617d8a4a80b7025403f40598a2e02a4053812b147e10bc24d843700b21eec51980a5014e0e1c1c783bf11410166040808300b6021402c805d0f7628cc1268a39045604ac51f8517085e16e452f81f10f5a215c5b4888a885f232442081f12422292a0f8c12b0f7628cc527842f0ca619e433a865f145e290c0f88a46885f04ac51f85170f7628cc05480a5014e3db445b8a47093610dc930842e9143039c9a7457fa16228ea095c12b0afe2284464c659148d22863dd8a3324c2) (ReplayFast.packedGroup 6 0x120c46c88270c7a127438f87230f6e473a31ecab50876014c57c83a907fa2bcc7e9862d16420c8c248960b13aa133c29b872c87bb014c57c83a906760ff41b08cd30a9a47dc24a831d07ba02e46b143dd876a24ec19d805315f227540a8851103ee0f721b3c36703f229ca1b3c11d13aa18f4314835506cd18f635f86bd0c460d8419e833f11360b3c4558335125e10042688eff0c7a06ac07d411982322bf2471c6bd283216946ca4283a1ae2b5a02ec05315f21edc32c957d101a0a0c02e80ef16520e7c3db85d10672238607c837711b706b46a3488f983e223c0634385870a32ba0d8c1bf0361235e15880149197023498448b7899e1caa153c4fd09ea0a9c38583c8841308245974441847611041ba48ab93aa1af41a2487f8c3635821b3c8790ed6226a0fcc05315f219cc06e86290c4e1afc35e89d503f213d41b341f980a62be433980dd13aa18a427a80dd0ce6189c35f86bd075e445c19a887f06c243f40fc840090ff19cc06e83af0c4e18a41a88419874221e21b3c3af01ba35bc0588367067a100420c833490070d14a08403b8d0207a401d43a394e62ad41d194e7089e0d04900876c8037006c58547cb811a257a3dcc3c51da91e4e3d3925523b62eda29cc0dd14f1081e201897e831b063410344d7816e0dda0efc1df020e05120a0c1c5028112a67b08694877b2354802820885f724dc1f7413f85f6014a026c053027e0ef402693fc891b057c1f9408189260fba026c01b0102013200dc3bd00350c262fd806b131502ce6018f96803702cc00d41d38612074a22fc94507dd0f2606b80df0f250ef6006805280c311c4030439594e62ad41d78cd686e314e42f187f285b71edca6841fd878a07f20f2d27315fd056e1b8895e82430a3c16d829080a73d6400d805300af225422f401b8036048c09086448037006c1fd88ab1c922bea00dc8ab15f6056c5798b47158e23b402b83bd189a118400d92d880af056c57988ab15f62d1c5638057086e0794090880283cb23b40f48d4e80af22ac57d812115160874091880d091a2a841ca8339221e2bd402b81e51fc22b5a02bc8ab15f604840918aa102b62bcc5a38ac711da443c57a8ae516fa29cc94781e907921f2c263805708ca3e6221ac83707dd056e43f8fa50e3212a2090c87f1f4a22dc57d815311962bd44068121086a2b5c04087b909ae2bda090c8b702a6014c4658af50246056c09048cb916e054c0298123221e2bea464c91107d923163d5876c824302041768121118122de43d8d8915f514be273852e8453376c1148fc2915721fc7d2452f8a5e4d92450c09f01360802449c3ed17b208f23d8cbf10f61222e5f8935491072f241f6438392f60cd2066c38301991c6e1e5871a90af20c437588be909720c486988689083192429a92588fdf04843f7483f813e0ee40c4892a90332c441cc8aa68ff72c649908b0e8fdf20ac58847df906a593a3e6d1dd2542213442588ca881b1034a6847c19e922a4c1ca8aa88f7739842bf8c528f2b1d4c574479388020cd237ecfbb15d5031e1e58334806f00dc063405980b21bf2344c0590d1108ce01b805904651e3e02c8f5c8067016401b8032830b016401b818480e7016401b807281a300dc02c80d081e300dc02c80f0858f0164163411f80b2047a3b6c03700b246b2168c059006e0b42279c059006e13ca3b3c03700b231f20e7c059039d084601b805904210b5602c82d48ec700dc02c9626839700dc0e5456d80b200dc2b642a7806e0164153475d80b200dc3ae474380b200dc4d041ef806e01640f7470f806e01648a840d9806e016406c431f80b20c7a0c5c0590315127e01b8059093d1c1e01b88fc8463016401b8230855f016401b82ae8de3016401b89be80db00dc02c806c842700dc10946d580b22e2a34cc0590e851a1e02c87668cff01645b5467b806e0164862421980b20862332c03700b2336a32dc059006e3daa31bc059241909f602c803704f918d601b8059149918c602c8037120d17b602c80371a11117601b805908b9176601b917e8ba3016401b91268b9f016494045c980b229922dcc059006e273a2dbc0371359161602c89de8aff0164524455f806e40d22abc0371f4514de02c8fb28a5700dc7b4451780b200dc3b1451580b200dc7ce4511806e01647fa450180b200dc80044ed806e016484144e380b200dc7b944d5806e28f2267c037211d12ee01b80591ebd120e01b805920fd10be01b8cf6880700dc4804401806e2d921f7c03700b22cca1f6c03700b224921e5c059006e24821e3c03700b2242a1dac03700b2246a046c03700b202321bcc05912110dc602c891c80d70164035436f80b224621a2c05916d90cd602c8cd0866300dc02c8c7a865301645cb430195920cd456242f7a69a2af216fd49d161d0196587875300c9007e00f94ab03a5007e3fd85dd0e26164404d801f04ad0b163e784ec85271cd431b428583ba04240a24267a55a1e820b8c059006e0d045a48f07089e3ddc8d982ff0ba23d7c04680c3017e255c43c8e3907ce0b143ef416d86020d120b0c28505fd04061ef83e702e2068a01ec4cd05be0cc201dc8e50dee1d2a01cc7c319dd00de01c8a230526040450d816113f605b40378a0b0072288c3378037007a00ea0b0c16100721f14511416d8072140451141618072288c1d690ea80df)) (q (ReplayFast.packedGroup 6 0x22c76184930dae1b9c307865903f20d9c539835f074a0ccc19e840101f6440456b445989120fbc2df8837184e00543e884590d56023c3408a7288eb0ac4155805315f2066402f8015154216042c5805b2a9d0e0e24487191136226416b8831106e20e457a86bd07f6014c57c89d5066a0f2c02f8aa1005e0fc4545816d228a29cc3c481f9211a155a16bc05315f2275445f88c10d7a0d1416b89870116434c44f42d380a62be424489d515ee20040b48481222e341c6628f831972106c16982f50d7a0b5e0d68335068a0f2c4ad85b72c424a6c3e342d38fc61f9c3b085990b9607861c1857a82d3031c57e88e511a504660298af9091217a40b48afb03c22bf488b811915ee12044008d07198a21b494d841b0f8e22ac4ad411982d22bec0f090b1156a046406382d311360fec16b876f0b6a16b216bc16915f6078406390b1156a0464169889b07f601ec16b85d318110b5e5ca8e8900290b4e3fe83190fe61fd42e985a9055600549468b9500fd07860298af902d22bec472868d09ee2ad20b4c8eb0a8a05a4550833900a62be40638afd094e29cc0f082d700a62be447585e90b3e13240f3873d00fe22e440e8af709021a4a0f0c5e911d60b4c2f4816908ea0cb45f884b303c1129e2f4816908ea2a8447580c703d20f1425084c70b6a16a42118ab50fe63eec57b447580a623ac063864508460b4c8f4416991d617a40638169151611f457e86450846167c1698f9b09922bdc0f38eb900fd05a623a88eb018e0ee4250860300aa129c0b481e115f9129e1dc84a100fa0cb41248677051112864758bf10ace13140f3870083c3014c57c88eb0bd2031c2ff86030b6a16a400a8ad703c21f0c3f984cb09023eaa23ac8eb018e014c57c83bb03d223e426385670faa108c2ff86030b6a16a457e8ab515ae01d419680150fe61dfc57b824d15ea11d463c8ae4818f014c57c80c70722066c1cc83ad075e2bec5508a8b14e623ac234818903d20f740b785e90c0217fc56b8bf10f621f0c26687fd1d3d0f7647586cf13ae1b3421485f282df07a41ee874c818f014c57c84a115fa031c57d84370e3227548588ab5222e2304461846110722a8419c82ff1bca1db4319862f1d52223a063c0c709422bf421b816f09472f9c57a88eb03463e0c4618af70dae0bec4eb856b143a2ad4322919f0f42301c1268aa085f723ac45c874d03ce2d3a0d1c07b0d9a22e45a78f8315ed05be475843717e2128c36688a2818f128457e80c7086e014c57c84a703122a8419c8463156a12b41fd83611c720bfc8168c271bca05bc17d81a2895b23ac256859f8d9a16d445c44ad97ce181c2568af488c7118c30f44ad86720dd411587990ab21e82253c8eb00a62be430085d30baa17fc56b8bf11f062bdc50e87f309f601fc3fe927303ce2bd465f84cc894323942a240c7895e151457e80c70bd2128425782d3862e014c57c87b710e221bc3fe880d09022bec45c87f505a6275a063c4ad0942129c18284af062e10dc0298af913aa1edc30d8afb101a3bd4434887108c2119c2e38aa115fa362488b805f06723aa48d9859f018d186e30d863d8a8a2bf230dcf8315ee3bbc19789d70e9a026436b8015007e178457a87a104f21e5a2f5c78d22d22bf224ecae51542014c57c8a73079a3a94773449195fa0dee472837b27be1514427801489071b5c86b447f8b9a18c21d1cab500a62be41d18341236510ee1bc89428873180c3e442f18bf2203474c8d1d05e20c9a1efc35711350f7636b878d15fa22fc4618437106238f457a419b80a62be41d78a7307322a841d48ac70722066c909839485d70e6c7e4419b85d60e440298af907522b1c1d68a8b07322a841d78a7315ca42c40cd8ab508c238fc57a8e4900a62be43d681e907f6225c263914511ca0c5c8b98afc872b42c455a42eb912a054c572805315f2066e44e835923bd05d64068cc5247a3c2c3aa882f0b460cd4494897b09a61fa40fb829c820b21a485a867e81730da45458789077e498471f8ae515ea20c43a987852b3e02e2057c8dd0fae13dc39f88d510a21e3202cc48900a62be41ea90b119a62bec0578437087a201c21c843b15fa2a8424180590fae23749508af708fe2354572878d0c7a21441928af51b062da428d80b983ea224a02cc33b07fa0f5424480af100e2bf421c8aa1090610ec21e843700a62be41d4836119a62754579805909220c94191810515161b5c1ee88d915ca209c05c81750bf2133c56b810f072905d60ba886681732bcc0298af90cea02e20bac72d0ed6186a02ccaf307fa0f5424480af100e2bf4241843700a62be41d4849d00b21b5c390871f0e46236441391ce820b1244192832303362a2a02ccaf3015e10e4550843b087a014c57c83a906760ff41b08cd3091227540828217043e066c0ba8491099e21c416a880f0ed624a443c87ff295202f402c419b95e612240298af913aa19540cd80b981722b5a0cdce23116d02e6579805315f22c8433c810f14e502be1fe805315f20ea424b833b06c205d424a91f719a627541ef8d6303ee066c05c82eb1782054449d8379076a17ac05746bf9b72145c7cf463d87aa12244038afd07fa0cec0298af90752120c8588afb11ba334c6bd876b2475120e02987b715f10f7631686d7156a0ff40298af907522bcc5908f471fa61b641ee84370876) (ReplayFast.packedGroup 6 0x1edc04b87bb1bb62bd208cc0b900a62be4572865903d60214563871913aa066c8eb841502322a844db88e303f24b9421d827482330abc05c819b010a2b1c572841515fa21643d58118855f0abc05c819b010a2b1c0298af915ca196420a91d703d6017438c89d521622ad4907888d0332238c0fc880325c90abe0428525158d02e60428ac701722d1c57d41858352236a05cc085158e061446e8afd0892111c222889500a62be457282d30cb207ac38c89d50172221c40783a3068a18dc49783ef1aae3fe459e40b9810a061446e8afd158e112422382ed00a62be457282d3086e19640f589d50f6e221c07780b907de4754245834523b221c20c2c2d3086e01741c48395070604e457d805315f202145638ae5086e19640f5871913aa0bb42238449100e4a2c3db8595110e02e480783a3060e0c2c8ef8ff9030a0aba1d1d3cf01be1dc43ae40b980a62be40428ac715ca19640f589d501710e561c1813915f6014c57c8085158e2b9421b865903d601744ea8395117223543fe8afd05da111c22487b7017303bc1e583ed2246085c10e80b904a90e5609c8afb086e01741ca438382722bec21b805d07f60e0c1cac9d711aa10dc0428afd100e0fc475c829515ee12045d8438395ca014c57c8085158e0e0ca0c848b07f604e457d84370cb207ac02e871911721ff446a8afd088e11243db84fb09fa03bc38d8870870710dc02e83830713235457e438387f604e457d86b111721ff40428ac70916014c57c8ae50cb247540f5871913aa111c22487b701de21c41e591d90616047a09cc08502710ca62248630864f10dc930430fabfa18a2185c6231ede18da183c62505df1ddc10f863684ab19648ef8f6f0c52168c27a833508060cfc5e8418b906230742898c670f161d7c449415980b22b1a09bc2ed17cd04660298af915ca27540f58659163a223a02ec11915ee01740ac8afd010a2b1c09b8059156a02bc5d58afa8233056457e805d0f1a04dc08c87d715f634641ca405d9542095457d818b15ca021402e8ac684ab056457e8137023233f20acc1592a6a2bd20acc085158e05640298af9010a2b1c0c58ae502321b5c7a7850904aa1e84115824d15160b8e10e871c84ab31fc550418b83162a840428ac70dee2bf41cd813702321b5c02c8ab51a322bdc45f883b15ea519412a82e28317021456386f718e22bf209bc1190dae02145638437038217ac04f830f0616062c57e8717026e2a848e4803f09022bd496e8590831717ac23c808505ae2b1a09bc085158e11cc7cf8ab48233179408c88270dae0214563871900a62be44ea8fbd15fa1bdc3c68ae510a2213457a8af70f5a062c57d880118f204da0c5c05315f21eb43ad8085158e2b944ea87ff18f238ec56b8a8b00b22ad40578aa119fe1a4c990878309d617a4284911103150b5e02c8ab485a702140d1cac702b3014c1d48af882330c4c397408582b22bf40428fbd0231056608c86d7010a209c0298af90e321bdc3c68ae505d221444268af515ee1eb40d18a730cce435428d805315f212247cd81588347021408c878d10a22bd44268af70eb6014c57c8307119e239441381e911f2132c55083c514a22a2a0acc7ff0f5a1c2c67f8f1909a6165c4c1897b12c22614193886b0a8617ea08cc05315f2068c57a87ad02322bf40428827091227540ac932118a6079c57b86d30d0622345728aa10332510c28d83392b820ca20f3c70b0f5a3e6c3ff8cff0fc221a439980eb0ac6134a0d1c119092105a61dd8388823305a457d880d023105a60b4805315f223ac0d181e914e6079c45c83fb084650d455a41e780a62be40d181e914e60ebc0e286b10e761e24339862703d6420409341a391d605a404281a31516191421188b913ae3e6c57b8eb928aa177c23141a391d6021441381a313ae10a41978de30991068e475816900a62be404288270e3222e43d8874d084617a43018ad70f860b4c43788c1062e3e4a0b4c7fd02322bec0298af9010a209c244816903ce2d3c57b87b71f3632e47c1885510d21bac0d682ef02df1f2c3e341698ffa046457d88eb00a62be4042882702d21d342f487b710cd05a647586cf13ae2d3c0168af7086e3e0a08cc085104e122438c8899222e226c20d82d6818f0c4c0e085e50029022e02d87f2810b014c57c8119010a2bec475808b15ee031c1ea84230a8a2bf43aa87ff090205a45ac8cff117e085c10f84a3146a1d145d840c7818e05a60428afb11d604640298af907320eb41d78aa1151629cc0f483dd262e05ba063c08b15ee14140428afb11d618f4063871905a5031e55a833b01162bdc0428afb11d6031c0298af913aa12842ca816909020e0c34988bf07f6101420385c509c6068a1c1caf700a62be43aa87ff19fe0d9e1b0865b16b1022e0428afb11d6031c38c854515fa022c55a864506760b4c250807b00fa1b3440d924111720a544c083fb192e3c0c55042d387220ee41e283a31541022e0298af9010a2bec4758119018e108c68c856b07e6275c45c82fb169e1b5c1cd81e71d7a2b942648d471dde0ee41e283cc810b022c57e893d222e0212045c6fb05a502161698119018e42c455a8d1507061ff43f987f5056211d4045889d07f60fcc02dc2b10556021400a85810b16016a045c9d510260cd44c9892d123e0d140298af903361c64358889708b2))) (q (q (ReplayFast.packedGroup 6 0x311421040038dae00fc57a805d0006099c7a340038dae00fc57a805d04ce2bf4130812715422ad4096800284cf237c6ed4261807e2bd436b805d15e62bf411d8ab5180e14242968dbf15ad068e02e8af300a619ac57c412d849a1cd40c48e3c824f00fc57a805d15e63d1436b805315f208ec550802f0346485c5458a73075a176c3c480e7024e32dc6a9871f025908ee211803f15ea014c57c83390732011411d85350a6604da11dc3990ca2039c680822b0f42395c14941379cb60fcc1f8815f05623802022c43708c6310439a403f80a62be402e8af313aa04dc3358045086e119c230846315fa2a842df833907320dd411c823b007e1b842e7961d24f6144201fc437007d082657b875b04c1011602b8afb0412014c57c805d15e604dc1ea877b091227543d6804515ee1d6c4148c1304ce2bf465c954900e21b8417c87670672173c43c426791be234c8f78695061a47ca022c05715f608240228afd190e2bf436b883100ba2bcc0298af90f5a19ac4ea81f91b8a2b5c28486490ca21a140738a730f120ebc093871f0e460ab48cc886684c32bf402e8af30dbe2bdc41d88c11f961fac4f38c1305f213642bd894f0b09082602e813700ae2bec104823515fa3d1c01f42358846237c23391ef11a61e7c0dd8b7e8413014c57c8ae500ba2bcc1a187ad03d619ac09b83d5091227540c2833121ca1a6417c83ee826f04dc27d805d15e6014c57c86750ea61e9c55a89d51772087c10b8209121a243c2ab85370c4908263d387531772087427d820900960ebc347822599ae0342104c7a70ea62ee410b821f198213ec33a85530a9e168428685ed07921adc068862883f313ec33a87530f4e17e46989273043a087c10b80330aa6084429b896c80db05940364137956a0cec3a9813703d621e209bc05d15e6082457b8753156a015c57d804515fa07e47b2404591be04dc6b98d51008907e664384511d5601c40fc8dc484131d4c55a833b10f2014c57c805d15e61f6c3d389d50c22184c04b88290762085c10395be83f3220c26d41d985f21d9a0dbc975030d068e02e8af300a62be433c8b21242e29ca02bc05d00ad04e622a9264816f02dc217413791be1ea208cd11d241e0ac434a40b995ee1d5402e8af313aa2bec1e7889b07f638ac1f88cc5052a0adc35c87e9057e0cd44bd857b09be136431c40a580a6017457d8af915e6275468a8af7079e1d548c98a8b048e1e643db87cf168e36245ac8ad70d761ae42fc82c6810b3c4457b408380ba02140a980828147445c10e83350162176467c408380a62be40518ab508ee029402e80830952021457d8ae50dae2bcc11a81c50172355c53940b99c7a0eec66587f6814b021405240a380ba021428c8afa810b020c2548085158e11b446f8fc315ee028c12685048147017446f846d07d20822042c08300ba12a445080a3010a0e3c0df878704cd02161268a8b0456014c57c80850f8a02be192821d04d5028e23b82d6810b020c254805d07220214545824d034611b446f85bb037e0822042c05d00a62be41d983b7158e0984539408381062ad40428dad02b1021602e8afb0106146455a408380ba014c3888477044a483c42780150106028c1c781b7189212d445488f68107093454584771cd20f0a02ec05315f20214563805d0172016455a8119015e020c90784770cda4bac6674083810a2b1c02c8ab5023201740578711017204dc5398681010502be0578aa1010a2b1c0298af90752017405c8059156a046409b8a730d0204e457d841306722bd43a9887f113904e63e692a123ba511c21b8ba92b0226da09bcaa10672014c57c8085158e016455a8119017201745208afb0f9a237457b92570cfa2212057c11900a62be40428ac700b22ad405c805d08ee02bc57d84131f9229cc3c4844b03f1046609b811915e904de09c80b900ba435a08cc0b9027219f457e811900ba20c474e805315f2017405c8137154204e457e8c351f9229cc339887503b22f9a09cc139010a2b1c0298af915ae0b4c183c66f07522f4406f88771fe10b4e4ea805315f21c640428ac702322b5c157c3a9110e0a0a0ecc05315f2021456383a90172039c0858a730f1244ec8f3413795fa014c57c8085158e0ea41b48339088a2f441bb80e703b204dc57a41d98172017486b81d915ad0a0e33784fb01a21a3c3148dbd01ae03c431b41d980a62be405c805d13aa192c34084fb01a21a3c539419ba43e126a08cc0b900ba014c57c87ad0f860a0c57a40b983360214563805315f20ea405c8ae50cb2475c08c81eb0e3227544438637222a0b420cdc19b15420214563805315f20ea405c8ae50cb2475c0f589d500d247643db8a25101e13f488a8a8b10ce00cc34792730c52209c57a80d7189603c43e78ad683370214563805315f20ea405c8ae50cb2475c38c89b716fa0ce407b91f70336076413a82af127d07660298af9010a2b1c0cd8ae5075202e419c91f7136e03dc90c865923ae59740ec8afd23c60fbc157c05315f227543db880f09e507660298af9010a2b1c57283a90cb2066c8ec80b9136e03dc90c91d703d622ec3db880f101209f4077874310cd066e0298af9010a2b1c57283a901720ce48fb89b701ee2df490c865923ae046457d81eb00ba1c644ea83450c6e24fc8ef81d90936125cb2e866506ba478c82a8afd11ba) (ReplayFast.packedGroup 6 0x2bcc02c8ab500ae2bec57b87ad007e0ea43ef89d5251616540408827111a219c43481990be219942a688cb06722f42040cafd1152234a01fc05715fa000c563805315f201745798059156a0ea44ea87ad007e020421b847908f611dc2a68495092e49547008aa1063a217c0e685bf1cc21442040c03f00a62be40018ac707521eb457b8afb13aa02040428827111a06640518875067a0cfc19c96030f0a1e0c550822b0afe271c57240a380062b1c0298af900b22ad457d928b0b2a0ea44ea835f008b0b3c5e883350ea6085c022408595f62bdc01f8081010a236401f805315f201745798003158e0ea41af82cf06c2016455a8afb2516165457b89d50dae028c5728b21177a41d4711836f042e100a051c003158e016455a84270d2a0ac4920408580062b1c0298af900b22ad41d487ad10ea21dc19e833f0672580c550920f0dae021468c8694810b000c563805d15e6014c57c89d515ca2c8431c8125039a15fa040c003158e1ff4040403f80062b1c3fe8af715f6016455a83fb007e0182040c059156a018672d83f307e2025402d888d0fe500fe0018ac70822103c0298af90752016455a89d5086e11dc55083391f9a26dc2208239007e169c19a8753008b155c43c403f88f211ec70085bf08ee2a8402e8af300062b1c4ea880f068a0fbc0d581cd19b22194394401f867e100a001c05d15e6000c57d8045007e2bd400f800315f642c455a808500062bec02e8af321a200fc57a805d01023d1c5798afd0dc2000c57d805315f2445c8e68eb121622ad44ea834507de3b0c0304081800601740d18af315fa02040a982dc810301740018afb03462bf4249911715e63ac44ea8081099e0d1435c8724810b119c734408180ba2bcc57e91cd010101166668af6803f000c57d90b1156a007c406889b07f63aea00fc6d700ba007c0228afd0e2616fc01f8af500a601740018afb15f22bcc4ea88c3117e0bf4858911721a23ac455a834507de3ab4030caa1005e485c54580a314e501160018afb216200fc57a801f0d2a214423782e900a601740018afb15f2122457989d5156a1edc40684bf1a322bdc04293c910aa04144168174803f1b5c029805d00062bec01f8af515f2122457989d515ca2c8438688a10f3e08042df85e10bba42c455a8467014a1edc00f9117101a097c25f80b9058a302456b859502b60bc200fc05315f200fc57a8a8b0f8a119c041800315f60294aba825713b62bda001c03f15ea017411d806115ca025c001809f1e11000e01f8af504760184572809715fa01740018a8b0c8a108c7cd8af7008a1c4c29a85e50bba4ea477787f3003e2d3c2308a0d030622942644045807e2bd4001823b00c22b9404b8afd01b21912001c03f15ea08ec0308ae5012e2bf4001805315f2046c4138481025a2a8419c83991e0e2ad421180451cb609a404e81b5018e04da134c03f15ea0174579805315f21c4c96182c504464ea456b8cbf04f239dc32a411b80c22b9401f8af50476025c57e8003117d03662118eba818f14cc3d088cd04f6528204bd1050d29018611d8003007e2bd40298af900ba18b438688df018e10dc4698fc3104e1e7c57b80d9012e1ffc03087b710d10186545805315f200fc57a808315420e6424483170236018424e40d980ba08ec316870d11be00fc57a80c7086e0362063c05315f2017401f8af5047618b4386808315420e6419c83750456031c23893a90401031e063805d007e2bd411d862d0e1a237c06ccfc30785031e01f8af500ba08ec316870d01062a840298af915e6197c1cc8de5079a03dc07c833906ea237c00189d515160f1406388d31f861e7c57b81dd04d20fec2118969156a0a6406c40c7807e2bd402e862d0e1a020c550805315f22bcc32f839906720dd41158de501f22df424489d508e2031c10085e124f21e6c4ed8ad70f462bdc67f8855212219548fe878e84c310dc71e423b84c20da411d8ae5007e2bd40938afd0346000c244805d15e60a4c43b833b1842124c0c78c1f0ecd0a4e01f8af50346098411d8ae5024e2bf40018cb915ee0a4c2118461141a0fc472d805b1aee014c57c803f15ea098400181a3024e2bf411d8ae5052600bc5458cb915ee118421183f1056228344ea87fd169e055465b9193002a41d443985bf0a56124c0c783ee852700fc57a805d15e6191445f8c21049a209c21b87a11b3a0042130c2611541099e267878f0e55098601f8af5024e2bf411d8ae500a62be4714800313aa07ac01b423b807e2bd40938afd0346000c0298af90526099c5508f07156a08ec57b88bf00be20f4130426780ba00fc57a8053024e000c57e82671ffa2ad490b8a0d1c9e11848f8842302da32e42648af71cb6016c45285db02261fca133c03f15ea0af41338ad6800700fc57a805d0dae049c7a38003052700fc57a805315f20e641d683af15422a2c539824d02164bfc965865084cf00fc57a805d15e6014c57c812d15ee12042fc869282031d040804003807e2bd436b81a300ba049c7a38af315fa1b7c370800315ee09860298af9007e2bd402e8af313aa1d54130826715162a8419c91b310f20fbc2af8217002634c43c4806f15ad099e0298af9007e2bd402e8af313aa1d541308a8b005e0af455a8ad71fa203447b242618eaa08743df88530eee0e9447f88552c3a1c3a093c8df220a)) (q (ReplayFast.packedGroup 6 0x29b41248051022e0e441c38305000a0a4210ac1172c321eb46c18acc822f0ebc5368f4b04f20e441988ac3072209e47a583af14da045c1c882791e960034a5f82151fba1214460421587220ebc53682150a8200341268373155e38fc6c28c010fca3dc47108f3d0a622eccaad437387aa02a471f413d9e9609e41c883a9075e2b24536813d15960cc45618675042a0c041f58215158a09340568acd1802039c08392c918c618fa198c051066104f61d48ac906e62b0c1d78a6d04f20ddc085813d0dae19442848dbe861f1a94001413d84f20ea41d78a6d06e62b0c1bb810b159217e433a87b30ef63d2c1c886551afe0714358830f0a1225242a8804711f604f43208e7f06bb1a9c001430f87520dcc5618f4b075e0ddc536827906ba0c3a1bbcac90f662b141808e2f0cba424432a88351066067426a4005800a000a1b9c3a91e9609e41d78a6d021e0c0464383ea86631f3c198435d9e9609e4124810b0ca20cde19b800286a31abc0014331849a0ffc090921d1c7d0c467e4839b04920c3a14bc29702bd0c3e08583bf07150bf60f0801b06e6056a17bc7ad0f090bc60428dc500350136026881885db01343e042db809a0b6a171c04d0e090b5e02687fa85a701342064023809a008a163c04d05ed0a8602685da853b01343444299809a3cba032c04d00c90a4e026909284ff0134338410d809a0432050c04d014109f60268890838701340e14005809a001213dc04d27d109e602693c684df0134a0b4269809a4f1212bc04d272d090e02693cc84770134a0f4239809a4ffa119c04d269508be026822e841301348554203809a1a420f5c04d152507860268b0283a701344f241cd809a2b3a0dac04d11e9068e0268b10831b01341e84183809a2aa20bac04d10f9057e0268b1682b7013456f4159809a2bb20a9c04d163d04fe026869a8277013453d4137809a1f4a092c04d0fb1048e0268b22823726cc7fe4119a0ee124c1e54105831a1e5a07fc78d285d022e04587f481e714cc29740e388da038a04bc097024d038e1de88d501c60e1c188869481c723445c88694809b21ec09f804c81b309fc12140cd88be0a72063c00d0109030e5428f9b159902f60e9930507e902ee07b852a801b003400140b9a272000a051c0e30005003e0078abc810b048c58c4081a6de1fe43fa83f70bbe0e4a02ec3a92369014e494897b053a134c3f34009905e593a003c21d232632dc1af817b05a9000e0298af900062b1c1d48081001201745799077000e2bd4038926d07de25143a980850fb6028c05c833d042e080c93d82a0817300240298af900062b1c05189d500ba2bcc83b800715ea49b43a98e110f4e01c41f781a3017221e419f842f09a20c3a05cc9d50abd0296287857e8147001c57a8009190e014c57c800715ea1e9c0018ac7075223fc02e8af300121b6c45d8f4700a62be40038af50f4e1d4c0018ac720ee49b403883ed17b20fbc1e583a913aa028c052854d11820cd43c085152a7208f41378339136e33a406184ba814b08ac0018ac700a601745798009000e2bd4936807120ee10dc176844511260e3c1c3825f1df5028e3d38753075249ec3c9821f067e22f43bb842f09a2314a042c05315f2001c57a87a700ba2bcc0018ac7001241dc936807107de251404088bb15ee397442a8d17225a0822005c23d03f6002c6754007801222ec02e80851e8e2b940018ac7000e1114223805315f22bcc83b83a913aa351c0f583c1222a0f2c1f682551262035c06e80fa810b000c004800705da10dc0298af9158e0ea40428a73021649841c78a8b04560b8a042c62d0012000c5638007088a111c0d1805d15e641dc4ea81d518720fbc1f689311afa02147fc80fe810b35f429b80ff081e497a003c05d15e600240408ab51842230c57286d7000e2a8404a8a7300062b1c02e8af300a6021204ac10b1f2e194429992e31f120e3c719813b019a057c7224085823a35f407385da800f014c004805d15e6000c56388c30dae308457289b701ce176c004805315f2000c56383a900ba2bcc19c91f70ac230844608c270a9a41dc4ea811d0976001c28840838176135a040c00302b10186613834102e2001c25d40598eae148202bc873234100fe294801480132bf40048af501062a840298af90f6e000c563805d15e6275419c83a917a2221c02b88ff007e155c16a405787522f443db888711fe00fc43986130e1e1dca01fc8ff0cd621e47aa82330eae0e841e48628801300fc3ff805315f2017457989d500120cfc02b400980062b1c0298af900ba2bcc1d489d50f5a3834414809300ae17dc2f88009017a0d8478c824f0822078202bc75b0f5a20a404985f70be23c643f18d8316d213642bd81fb040d00fe0018ac700a62be402e8af300b22ad41d48afd13aa00fc3d687df00ae10dc23b854d15420ce44db8fcd23ee09f43d680c301e621e4267877d10cd015e57e8003158e014c57c805715f62bdc3d6803f0102018420887530eea0d4443c861304f90186042805d00062b1c0298af915e6016455a87ad07521f7c4ea806110ee0cf419f83391542483c08c86d715ca2c8431c863b0afe07340d4849680c3014c57c8003158e0ea43d6836100c2035c13e406180062b1c02c8ab502d62d3c030408580062b1c02c8ab5012a2232040c05d15fa000c563805315f2) (q (ReplayFast.packedGroup 6 0xedc3e780510722522404e819119b9051e0c19495003a2a8c006838905da01441c8866b028e1f3c03783b7291202ac04e8cdd0a1206462b880e709d6090473c4147801a060ca4a801d05da0e240288391154a31dc4188dc508ea142408a81218d0a051c73f8003086236642b7411788421fca06cc7ad22e500761768051030609e41c881e90d1600740a380d90c06128408b8aad11ca03ec263832f03224a3421941178306007430080d905da014413c868b135207a41c8811700de04245528015065a080a08bc8bb022e060c17682790722036400e8603094204844e58c7682430bb4028868b04f20edc0c189a901ce46ea08bc2ed04f20e440c180d9003a180c250860100a21a2c4d48117002a042409081950a7e0972090c2ed00a209e434589a903060074300839103d2036430184a1022e00540848147019e064c3e781210ae5064e1768279030600741c880d90c06128463b412181ca52247db4117849631da00ed49501b20bb413c868b03d20e4408b838902420074196824b09960724552401d80a21a2c4d481e9003a06fc1cd8d5c803b1a2c02881e9028e007419981930cc2065634581e900a201bc1238527032a3572090c68b00a207a44d482e1154a1f3c03781211aba10ec0d84117a92a09e408b878d22310b8634581e904060cbcb1d829191d6275c3a8420389960726475963a81b31a2c1c882ed00a209e40f48147135206f46ae806f154a080c1488bc50ade00741c486f5073658ec0e4832d11d64c6406c429185da09e41c886030c02005418a832d0712072406cc29105120b84b1d88eb01b100763458051066615bc0c9801d1915080e17680510d160e4413c81e9135206f46ae806f154a14a4323801503920c54196838905221564b1d88eb0e9d01ae3a99495076e1a1417680510a822704335870b1ff2080c1d6872d0bd217142fb848b01be0d6c3b1806b0eee21744bc84f50a3a314a245c62b09d600342b78fa707110eb63359495072207140d08147019e189c308800d07123fa41aec18b1b89080e643840a833b0b1455241419f0a1b6c32f87c30bf2424432a8249183a35140ce878f116a135204ed4950e3204f40a081dd05da027430580511b3218242d982030376000a101d4950c5a080c992835c84070e4424841418e323664a4a83910c5a0eb424585d7093a080c1c5860d0b6600341ae83891cfe1b6c0a08654893b122c2eb85e90e3236641d682ed292a197c0288391001a0e2436d837f0e561ac40e28491a5320d72245c7190c1216cc31682011b320c3a1d6c65f0c5a1c64073839901223512081c3ad02051216220830e890336e4007444b814611ea21dc43b089601fa23ec45f00290046126801088ef0d3400a446f88b21d2a1cbc39702751176858800e881b139c83143eb8dae11ea1e1c47500fd0e4e13d88c0871b4ef40ac40cd85ea03320dbcf970c9617040db4119983e04621a7c579061d0d360b183f2862303741d38bd11ade004c19a82a38ee20a5e2ab8628846f1ffc56642158ffe068a0efc7ff15d5062e28e897312f210bc11b83c6822f0bb4472846f065a03ee1c8919729290226129808881e321a42d0886e817f0acc00a4005875e29b408b8acb04f204f40028ac3017e14242899233158902fe1d78a6d1e9609e409e80bf06222b1205fc391027a09e41cc8f4b04120ebc08b8acb000a2b0c05f82e90f5a0854078922d1b621b5c0d582a303162b4a05fc7ad14da0bac562866301e248b46d881df002a02fc37183ea817f06ac53680fb121a012c2a880bf18ce1e2c3af822b11264bc417c88c115a5077e07381ab0b7e03ec486804b0aa202fc614878a817f06ac36b8827106220d442e8ad308ba1b5490783c3017e3b8207dc0e7123e0f2c07d8835067e02fc3c5822b05e60be41c683e711822abc23b8ad281e321cc3c1800d10622b4a002c3af14da3d2c13c8117027a0e44078800503be0bac56241df8d1601440ef80150c5a0a5c275834d010e46c42c18628869b18b4439834c852f18b43008acb0ade178c2918f250ea60a5c1a6c87728290a5e5658753052e2b4c9078c88852f371456540f1822e2b2c3a98279027a0ebc53680f10a1248cca0a40f1822e2b2c13c8f4b027a0ebc53685092466021c562860f0d160e4402881df06760d341a78aaf0c5213ac2b78c2303ae180c3008297159a4a2c00a82b10725018e03180f0870b1b6c20642a780560a9a045c13101150e061c0838480071ab4001447b8d52000a23cc589000511d6365800288e31a84001415782ae000a0aec15d0005058e0b1800288db1b2400144698e06000a233c6f30005117e377800288b31bb4001444b8d8e000a220c6c5000510ee36180028843163400144158dfe000a209c58f0005103e2c3800281e3168c078440d906219ea10ccbcd043104ce25a813287ff425c27940438f9e010a1fbc3d529950fd603d861887d30ea444343dd80fa222a1e4c02707910f46015870e879f11a47d64169831205a206ac7cf01a90ace33e915480b70acc02d43cd9926074a072c0e503050f0e46e847c877b1edc04243b78ad20562043c0870399052e0a5800e8743586400d43958d3a003a1c7d56903450e2eaaf815a87134f9c0424383a75e068a1bbd4bf01090dce94e81a2860b2c9c0c14103820607aa124cc6f03a5001613c8f4b075e) (ReplayFast.packedGroup 6 0x740ac8ec3183a38a413c8099001a0e2424482ed04be007406281590256070c19c87fd07220f2c1f78959032606543ba8871043e1f1a0cac11d04be0fb45ec83ef02b2074c24482930a561ce45a7881b01ee05ac26a8195094210dc1be419583c20b4c7be872a8327026406281c302b6074c3fe85f504fa1dcc1498b4f02d63f8410f834482571ff40af8e291d860f7c60e81c30ffa1de40af815b0ffa13e488b83cb03a604ac19a40c5801a0bb4028809904f20e44062868b01f605140c98268828b07a44758b4f00921ee44588c91065a0e6c0a240fb83d203ec40f40c58712026400e82ed032a0314026829316b61ff40b7c1d30c1e184c308815900de006c42b8dcb0eea2d9c10b820709a5031613c82ed003a02641c480c507222d3c024847503c6014407081970d0a05bc09093b5033f191c23d4197801e078461f8158832b0bb404c80c5024601bc0ca8196833b078c23a80e0832f0bb4091806f02b2007419c8279072221e41498765169e01240f181531a7218a435880cf1cf24c940cb41958c1e0562062c0c503c1064e037805103d21a2c2c98d5d230e06fc0c9914f1d8a55ca0c9c7cf0e961d2409986031d8a209207dc8eb01f6208c2da829081c30574368819701c2104c001419193ae23ac14883f50b6a01fa0c5d0b1069a003a0bcc46308b905ce79e830e821304240b7c6851db9051e2da860681f70cbc17295b0818b1ff4661815e813b1084187409987320072019c42108be0c3a00ec01d0716060ca4a827907221ef4019800d071203ec0f48099086e131c26188eb062e2aac4069117013a22f4434409d955620340c187bd138221c42fa809d09260d641ab834b083617243ba8335034a06a443980c50bb102660c1949504f203ec0f48033003a0e2c3de82ed0722051c47595b1062e0cbc19689d711721ff443885e9013211f43a64147801a0e2446186d703062aac406800d18ee03ec1c48033292a09e47c1804d028e066437283b71de21a046f48a990c92192c0c3853508c6396a0a3c183001a0e2400e838b1556445c4e082ed04be09e424488c11072309c1e5895907de20343de87c710e217d41a2812b8836226a07dc183001a0e24019801d07160ebc4e082ed04be09e41c88aa3025610dc07d412b830600741c58aa30bf219d400683890f7a0ebc176825f18ba230c37084fb0aa623040258839119103ee2fc86750f7a122404d8d7f0caa07140bc819f09860c5c438886f1022203c41c826681371b8436f88bd10de52b4869816e8077103c187403380660fec00e838b03061ef41d782ed04be09e409b877b00762a8c33a85f9013a108c6f78a99013618b404b8389239a3aac81683cb07da24345e4804b0aa615441a9852081372a640c1801d07162a8c1d7827909120edc04886552122102c8e68eab205a135201dc033003a04dc1fd827900762fc42148423102e0dec6f78a990712026c07d41158dae3c7207dc01d07160c14a448ff1068e0d6c0c5409b84f223ac0c1949503d200741768681052222bc3a585ff002a1b5c1968d3301f500ee1fd809c80670fec019809d154a00741c589c1030609e42118def0076205c08a403b954a1d4c00e838b0306270404d83b7007604560fc8aa2807709e4475803a813721e431694888077060ca4a827903d21a0401d874b2a6a0e22019c183292a09e408a803303d2026a019c1150066026e551801d0716060c33a80470f7a2fb2019c18305da09e41c88033065a092c145926f013604ac07d409b8136027c670412b84f20bb4196809b013e0fec47584a515560944683804c80670fec13c803311d60272019c01d0306525413c80330ca60c1413188af259900ce1fd809d003a060c13c8115292a0bb45f8842908460dec0198227028e0ad40b980fb04ee04aa0b9c389086e121c7c181c1009a103c242412b84f20dec1c48183003a0e2c3de82ed07220a2c18b812b009a4f944158868825701243fc8f3d0f3900ce13c8423153237bc00e838b03061ef41fd89c105da07cc123818b041a0d6c10f820b052a0f9427d8ff1006605cc068411587f60bb413c8391035e04cc0958317065e12dc04e84231bde04540f98247051e08340c5c01d0716060c3de89c1232a0d9406f80d71fc2100416a411584f20fec0c1809d084610ac00e838b0f7a0ad408a8aa30bf221c49f2886f104e490208ac27907f6060c04e8423153237bc5f8801d292a205c08a8147076e52240c5874d0b5212120c5c01d0716270436b878d07123fc443c88c3183a035c29584ec828b0514327874a828f0e6c3408840822b194c182839b0e9502767248aaa80d720c43d6878310f2321c308860f0c261734370818a803b060ca4a801d154600341c482ed00a202740e2811500de1a1455287ad10621d4c03584eb0f0614240a3856e80d7060ca4a82ed022a01bc552801d15461d4c3d6862d138219ac035877724e61adc1ad8217052e0b520a3d4950d0a17a43358c6b0c9104560c19495003a02441db8279013a0774551800d07120bb4056804d190e067204ec183292a00740068389013a2a944188115028e060ca4a82ed00a209e41c88685029f156c76e40ab8d0a3b740848051029e081400a832f108614a403f85b10ae902760c19495003a0bb40378b21013a1424055409d801a060ca4a801d05da01bc5908aa30712))))) (q (q (q (ReplayFast.packedGroup 6 0x47341e5407b846e1dca026cf8315d5010e16988be8007026400180c6803b07740844003809a1ac402186d70132007445d812b05da000c13c826900de0b4c2c9932508f5010e04c800302560bb4021806f190e006a021c099003a057c45d812b05da000c02882790722010c0f4868b0b2635740de81bf009a1ac4b1182690f9e04cc0c5404d813200740af880d0132007444c815e808702640f08159003a057c0a9860f0d6a07c4313401d82560bb400180510132007406282790722005c03d8bf1008622e446f8389009a01f404f8159015606a414c80e100fe3b14155873708c502ae00b81e10136028661f800e813f1a14028809f03c607f476e81211cfe067a04fc68500de014403f8131065e053c154812f0ff2050c209818680fb014436b82d3061e11ec3428285084239fc0db801503fa4dbc2a3404d84f2031403d8bf1008622e446f838905da04ac0018099009a085414981470c1e05bc0ac806f0245010e006838904f201ec176812b018a000c028839108ea01fc197804300de1a140a783dd044201f436b81b680fb0bb403d847500fe09e41c8812b00060144197804300de053c3428285018a09e445d8099032a0a6403e87370029010e13c82ed00f611d403f832f11762fc409580c50006005c028809907220b4c0ca82a900860a640a7808b8e6e069203ec47500fe027c0d2404380a21f3c0d78117019200540218d9280f704ac04c800305da01ec0378279018a005c16987cf0116237c1c480510722065403e809b081e028203dc46d04f20264176812b018a000c00b8051003601ec36b82d30d0a0c3c6cc85ab081e15dc2b7804d0f46547a03dc09908da09e404588df071204ac176800300a200740628391015606e403d84ff0b56159465c81a90346357476e829922f240ba0dcc01b11be0ce403d81590c1e38340d1840f116506a613c88df01320bb41c884b10982053c8f8829880f701ec0288131096213040a791f11e0e003a0a7cd112be904be097864d0a120bc2098c68500a2053a055c2790116237c04c801b00fa01ec176812b018a000c00b8051003a0ce41c88d5b095e12e426080ab02b2054c3078639071a0a6428481a307e6396c98a80a2811711b413c80c51172108c03e807b05da04ac001805101320e4404584eb0b5604c400d8123035237243fc91c51a2213bc14782890aca12dc76041a98ea6026410a877282630264176812b018a014400e833907221f3c03781590c1e028414988788117022c04c80c505da04ac00185bd026201bc0ac860f081e051e00e8339220e0132098c0c5011616f42bc80990036103c02682151e31022e03e827905da04ac0628003002e36642fe808b0262077400a8be9013209e40628147003904c6001827905da04ac06280171b32026403e801d0722022c0988147809a006c41488b90846003c5a480c6826322e4211807d00f601446e487f9238a3444277842d051d022e13c82ed0256031400180171b3222e4211805107221f3c04580a19b921fe44c0828e811704ac176800304f2031400b800d009a026409582ed000601bc0ac81e1015a0e2200bc8eb0352205c3e4860317e1000e04c80a1011604c40f0827905da04ac06281a9084610a45f888170132070c13e8003042a0a4c3b94003822e103c8e28003061e06ec00b4131801a0e2404c808b0142056c098814704f20bb404c847508da01fc1978bf1018a04ac1c88117034a003c0dc82a5002a077445384cc83730074920882716910696155945508c611c4598413181321c64045800d07120284062812b003a0bb413c8391034a026c08b81310c1622e45f8840f00060c3c2de81bb2759069600683890132056c0a3c04d0fde47e2098c09b001e113c454811702620cb44248b51290a2fa4261840f03c601fa098c01503ba051c0dd815703720c3c76281a48137108c0988319108e118c23b408b801a0e24050809902b6031413c801b039223ac0f08203001e108c04d962b0aba068c0ac936f066e0c3c23d842110b6022a04dc5f910621ebc176825f04f212243588d6d01362302102c6b70d6610741bc89648407026400d8fa90039072604c801b001a0e24050801d04f2072421181f2839300341c48099003600740e481f39f52003a0e4c09902b609e4176812b018a02840d481e111721ac40068389003620c41c881372c5619a40d181c908c61cdc6888a0905160c5c17e41c982b607842fc8eb3098d02860068099018a09e41c481c9104e1fbc418801b02be203409880a08393070c1c4809902be0074406886702be20340ad81d30bea072444d841b068a3b0c45f85b71181072688b815e82630c6409887f30842104c2078463002a4a3424641c1907210d208bc847022d06c60d287f2835323acad888b9065e275a0d2c40f00fd04d61cd8134832b32e4026419191d6110445c4179878238a41f7414787d6230a062c0c502570074a4a8396818b031404c827d032a031404c815b034a1d4c00d812b0cd20782095c1950ca604ac062809905da09e41c881e90322057c0bf814702f255cc22c874882ff1bd40bf41a5818a070c6ba4195818a070c04c87fd032a21cc0cbc27d0ee506460f48681032203ea0cac099018a070c0ad87fd04fa06520bcc32f05ca05e42614191903a06420cac7dd1fc1064e07c80f7053904ae04c800d0712) (ReplayFast.packedGroup 6 0x27420984250556058c00a80a307e20c4ca3840b7903a083202cc0a90002073405b800f0882116402c40b782be0654054c00102b6056404280a90aba006a054c00102be02140e1827d0132003c11c8bc70152203c408815b02b2195c30781d30e32225431480df0c6e1892054c773013207340ac8085226a04ec05b824d077e30040548386816f307405b818281db018c08f40b78eae1d6400788590f560fb40c98bd90e72412a04cc4410131000605b80ed07ae000438c81ab034103b600080b715822b8c56987190342078c1cf84dd01ce381c1a0866f13da110422c847b0ca2192c0a485090d020f841f38dcd225229fc0e782f30bde03b41f741e3955a06ae5608ad308b23f2401083fd29e106869278ae30cde2b4c1ec93cf15c61f0c4f68895055d031e1cf83411d5e23843a140b78002493c569815f016e031c0ca81a0818f2b8c33787c313da2c3c063875318a61c54408880f1a621434183833503ea155c1e48ff0832b11640ca41a1816e2b8c1ec8af122fa3c143588b0f0133082c04c40b795c6493c1198af1016e2c3c063851310ba373205bc827013315ac0ca81b108ce117c213815d081100060af80011586272438c8895034202641eb8aaf08a602dc0f18ac503562aba0f1d02d09f619bc3e1860f183a34e42b693cf0796254436082d5210902de22989c9117a070405b8ac5035713ec3e189c90e32225422c8fc914da001452e8fd1080a0a0a05bc66f0c1e401c6a28ff1068e02da04cc1a1086e026475c81ab117e1b5c0f881e28357209c120409983421f0c54d845508ae06ac45f86d703e21b5c38c8631032a0264a8941f19e0a065456541ab9536115c4e48827117a15ac0d581e3841a2b120d5c60f006d068633781e3118220e40f888c30dae2b1438c876d1f9206ac0d08a6d000a371a0f8ca9b0e32017c3b641e389f619bc3e189c90fb6183c60e8ff1279e2304461818f1fbe20e40e086d7079625140ca82d503c62aba000c001087e057c018843703e2094675c820c83e3070c2228447087e112405381f104a22acc4e2824b15610946053825104ba273456a860f0882082c56d875317a6510c1f6801f24750976053825c84172124423820b02e1097638c88bf0dae06545f7824b0c620264574424b89f6183c125425184a2090454e4251814e090454f89c1291213ec125cc1d279e0f2c123c2d50425082e233801483e3029c4138837117a07041e5820b04822acc4e28ab126e207c2105c0a7153e2a744e0948903e313ec7f893cf20ea0b541234001800223020d3c2130cca20440cdc30910dd065622081710ad6082a0b8c849108e034e00a816308f500060af800103290166ae5847a800318b441381c303e2069c22c844108f6052490f80011f9209fc069812b093626e402c40d39ac62ac202cc83710620162000c827034e3c3c0d5800300022ac47bb8a9c800319bc90f862d106e20c4000849b00b301644b9897101a50166431885f1b9a016466040018c5a00044e08c6102e22712069c90d033613ec337886310be0c942a98cc104ca012c069852a84631c643b641f190721c64316876c83930934092419582be070c0f888270392090442c8195156507260f88839106e209c3ed8719112a070412083a90eda25141e580a70492183c8eb82d5055e2ac41a3870700d213f414f862903921dca0f8c7db0e3209440f8816184620e7c0b0423190b22a7a0b0c0f902c107c60538839106e07041f68bd903e22ac456a8a9d06820e741cf8e072476475c118873883e3092c1cf8a9f153227040f8424b87961db4124824b03e22a6207cc6e501f2351a128c8270ad62ffc105424b8492183c8eb8ff105aa020c123c52b198106560ca8f9e83632d3c0d842418ad6082c233845f002a0ac423988208467209c2b5820c84430dd443c8ed10e72097c092420d88b2082e2208485081e104c945807f0896057436841a783321164220819f08f60274207815d002a2d3ca42807e82bf1c640af81a7162a2b7455d838328ae55240d18acd0f5627840f8820b041a2a441d9832503362312106caeb034623044138acd049a0b2c1b988c5243e126c431885f1b9a330428493d084170e3c553820786820bfc3b642038a5621e20f8c4fb184e1eac3e1860f10b24f3c314808d07de0f2c16a895703c73f8466090ed039321d484c852a837f06f478c41a782be141c4f187b4832b069c6b1415f832a057a0dec579033f11642424195832a2b743e18acd13c21c6444a819e832b05bc4158195037711642208e05061d06e65ac821f042e03320dbc0d7085d06561ea8719112a057c0ca816e8353062c43c80191a620d547f84195838604ac0ca88750eaa2f545668add033f0c1c1574195814e062c11b80191a6213ec01482cf046609bc30785a7074618da0c5c1c30eea087c10b80cd19822b72066ccb91f0620ac37581ad0199061e01a8a9c82df493c9c4415f8346051e4f1815a82672ae4a6a8d631f3e05241f5401f867a007a098c9db108a091c0928796825f05741f9412182422b22083c3bf066102a608380a882570ea400240cd819a2ec2090cb07087e2ada084cab70a7636e2070cf9f1fba22fa064caeb153e11147c140c7a4e62c3a062ccb9010902ae09b8d110519027e71f8c010f9e0e0204cc75310662f8203ec33b06c2101c16a8eab205a)) (q (ReplayFast.packedGroup 6 0x1edc71d8325033502ee04287b70cb227b42a087191fa2021e0d3880f0425019e0428af10cb20f6456987db000241540338ac1010e2c3c3a98af1014b008491d4087904e083c40a40679582021432c8ad313da0f5c55691d70682031c4708eaf0f26090200fc00506ee001456980590002019c04c8b0f05ae02143db8af10cb21c2c3a983d917a627b42a08719003e0c744a0841101e1019e04c8b0f106a1d4c04287b715e219641ec905507d2007e0428af10cb20f644f6923b222a06acafe94de800b029400281cd001e36e40028159014a20c400d8827000208cc41c88371062209c307801f003600041078238803f060c163800f068e21e4a698757032500160528059000202ec00f89c9158a021c557860f0f6e0f041a388c124fa40b40c7843707960014565875318a615fc1a49414800b2434043800500ea150412f8107199e013c0ca8a6c803f1f6c0338123003e2acca7a8ae8803f09246dc88590f56307400f8ab880cf019c6dc8ab280cf150438c8db910b222fc4608659138a1b8c22387b7079624344c2824700ce17ec895886f1506013c24780db039d02ee41380a5000203845628087155e3f7c307818f038203ac54d8005017503ae107807481772b144e483411eee02eca0a40e1814a038494b824910b2187441883a101531b8c41c83cb117a19648eb82d50151038641380a50002038407583b3073e2a241078a9e81d72acc21f8839104e08c4559843f02c2487c10782c081c3092442c883710720f2c09586590c1e038405440a581d6056411e80a483b307341d382790412076409d419b902203c2052c1cd00b2026409187db03a60264052801a81e303c40cd424187de0f2c1a282d509fa372a052c6210f56307400fc3ef129e0fb43a9860f222a21e4052801f09ea13843b9859b0af908f607580591062026400d423384f2082410781ea83b3041c0f540eb87aa01640758ac5010e1edc119809915961d4c990959f0c1e23040c78b5d03b108ce04c8fde837b16942d38d38808b1964a2186210c1e0f043d583ef07da007c43c8bd10ebe084c21783a51ff2169c02240eb81d601640de812b0f6e23043d588ff0892111404c8ae90f2a4c8407a8893043a0a9c83e41bd8002150438c82490c42183c32c87b707821eac1e583ed130a091c03393cf0bf613d44338769003e21e2075c059107220dc418809915d227741d086590c1e216405483cb01c30e8c16a40598002016407580e1034602140de8b6681c303845698b1515821ffc3aa802106ee0ff41b39388841714b415d81e38736435a070c7b701c23f745668237155e150438c8f83205a114c10640e18a821c640f18abb28ae0384241954883c71ffc415823281d70164000871901d62c541ec8021220d03ae07581cd0fde1202075c7b70a82078c566823701d5078e0f18abb28ae04ac1fe86be83c715043ff80ea839f49f46dc810714d503ae41588bf19fe219c2e2859d0bf626145b3897b2af1016600085410e32016431680eb010a2c543db87ff0eaa464c9c48a9709fa078c2728b0f10ce1e0c39981ce81d7000402c820b024603ac10a823717de1ffc5848dc52412142455381b9246629e20dcc80f102219cc108831110ee32ca075c00100b2082c09183d50a8203ac0d1801b10ae073412d862d0e32230465c87ab065103ae0fa825f04b6048c672862d03722b345848b592642085c07587731b8a1ccc90484f50a3a08f44a689788373048c672825b03721c6412d823391821eac224820d90ce33fc61b84fd0e35082e33e83d50a5a078c17181f5042a08dc7a587ff152220444078325043a1c74138822b008e1e84413912b0bd215bc275877723161d643ab83c883eb0b8c061c0c3039a068c6db81ea81873d2c0618acd15224d6c1f49193043a289427a88750eb20f241b140c3905621a4061832303e323fc06641e38a5a19f486b88810f9e1be41cd86a30c9a0aeca6c8111061a30c41fc41cf857217ec5e4898881271d545ac405980021c6444a800903be01643ff8b1480b3225438c8001001208540958237042a092430786590ffe204440783a300a70f043d588590d2d00261ea8541001233940918053039a02140ac81a30c1e1fbc00d885703a618843d583ed10f23c2c27a801e80a7048c6728059162a0f6457884e5161e19649c4809326422d6407784fd03ea087c07585fb00a6261202cc12304b601645628ae910ae2f9c45f884b0651016612d8ce500b22b340dcc1e7159500261ea8009039a068c04287ef02b236dc0f58f83037209ec083823a837307ac3078085039a3e0c310827b020e06e409d84f521b906e63bd85411f061eac60e843707da333c5e480e721cd068688a8855019900260d089ed15a62c541ec8af106ee1d5432c87b727122d6427e865b01de087c10b91df001206ac5e8830a835713d432c833f003e0f441f6818523ad06860d08aeb1fb61edc0dc41a183422b34307910703ae1edc19e821f019906862a08058832b03747f540598f6e065432c860f10d2219c310831d23b201620cac249025602a20afc6370b7102a63db83e90c1e20e441b88ff10b207041f683cb04aa037c06b83fe80b303bc38d4001800202140e6815f0152016421b843f04a2003a02cc0a9000202140e6815f00b202de00d88311b72003c051c0b70882067c106845908f6) (q (ReplayFast.packedGroup 6 0x74c16986e1117a02940e0800f07fa125424b854d0e0e218442f87210e3e13f410d4005804a0004011800513922b247ef8acb005722fc014c1f918a21d4c37086df118201ac1b682f906761d9a002c0010046009409e800502462fbc064400582462fbc57f8fb90f561d4c5f380f5117e001419440258002008c01288bf0002008c0278029004a0024015813d28da1b5c36f8081155e020e05280951092211c9f082a081031edc8168080804b00ac027800100521edc0048023104e20dc41c8025027a02a4040c9c91d56585419d8fd111fe0b2c288821f1a4d00960148001004620e441b88270056013c3db866b06022b143078fed1f0a14243d0822b049a2a1409e960b043a09ac136818f06420092015c00100520024011802b1c6e2abca3680a51092211c00a833702c605c41a8846d0fda1fc49458080805700a454d804f000227240048023104e00ac056813d010502b678380a9955e02962b581b108ea109c0ae847b010f574c19b4083867220e441b88270f6e1b5c37088bd0382023447f8de51296157c073822118b60a82015c0290002008c4e48301158a183c71480368053013c00080230f6e04f405d80278056009c014918a80bb09244e8404f8002008c56489d90012013c46088bf0242111436b8aa3010601740dc809514e90176931805d151a0af456c4083918210dc75c88bf0dae11243d587b713b22c84573824b0782021c0b581b100fe11b40b8404f904e00043db8ac90046013c04180a5167e155456c805d10ba152c28487a103921e5a052c7b7207a083c1158a8d076602ba02ec7b70cde13ec10d8cc104ca21cc43a87590eae05f402e868f0792035c0314083907220dc41389d90ef62c841f18ae710b20f1c1f783cb12f2262c04182d5279e13ec27a8b3f0a3e083c7f68a8d076602a2041c7b701062b641078a8d018237d2041c9d9198201ee7f880d70a55013e00080231072209c56489d91546513c222839f009e020c11587a1207a142456c8dcd10ba01ea041c0010f2101ee2a082651982020c43988750a56251c110404f873e276459083e315ce063c05440098002008c00481cd00f602940d181e10fde47e40ad801b042a048c42b83931b721eac83b83cb121a36dc061804f021e04ec08681d5074e265a052c1a300360784a86815880f700240d1800103c2008c3f791f902b60734056839302b201ec007843f2046409409d407b801200040f08023034602b40ac87ef072647e40ad821507aa0af40fa40098012339409180010046096c0528acd046e2b2c03d80eb03fe2ec451a81d710960bdc1ea81fb0586179a052c001004600240918bef014a02ee335813d0175031e0638cfe814b096c6dc812316022224a43824f13620332004c0090002008c0758109239a41dc3d583ef128a02948e680da81d727245648fdd159a2abc1d88bb11d5640b446083db05360fbc2af9106814b515c0528aba81b741dc3d583ef129e20ac6dc8243018f134c5b3400980120004011813d018e222433582370ffe278405d40c98cd602ea063c3d5004607d4063810d00de1552063c3d5027a008c0638acd03ae1edc10f81f0818f0fa43db909700a602ee3db83e90f5641dc8e688ff07de14442af961c80a707c458040098002225400486b108ea11b403f82bf1642008c3bd80c71112077c0de8e1306fe0924b0586db09f613d406d833504e63d3a004c001036a225406488b907f64a2c2ca8b21027a02ec0118c85001222240ef860f2c1603ac1f4805281d71b6c40581190669032600088950ffa031e00480bba65a008a004c023027a2c8406383d503ea097c05d85410012041c4dc863514f202b453840bb838623bc84b80ba818f008c590800317260f34064860f017600247aa960b07d21edc05680ef154e38a42e840bb8c1e2c847a881c31a763d54b058dbf0db61bc205bc2ab0101029619d83fd21e2334a03bc5570669016642a8334808b2bc45568b751629007e33e852d01c100163d680448003029404281cd00020164002801f00ee02da00fc0a5010a0004002827b0306007c00780bb1f52006a05dc0851182209c1058238814b04ac0008059000a019c3168719014a2b4c05d807715963f7c3a980a3155e40b4a7488c101ea114c31840bb814a2b4c02c80051536031c5a480ba818f029454d8ad3000201640028fdf0a5a301c05dc0a3155d02960008059000a019c33e80a5017601dc58780c718a61424070c4590c91031e0008059000a02ec33e8827088211640cf847b0e1202747cb864b082655dc088850b0e9501de03b80c710920e6a05dc001000a007c0528ac1155a137407384591869029600f800100b2001405287ab0c5a1c6405d8db9117e230436b8449018e11fc18d40c780ee044c29e40bb904e20c403b8441026502961eb8f0f0dae2f9c3d5862d0e32435c55c8207154901de2968fef03c5019e33e87a3024614b434f401f800a028c02c4005800a0ddc00f8005010a1edc578865907b22b4c02c80010e32019c05280ef00ee204440780bb01b644ac54b80c7161e1d4c5e940db8b8617147a740c7810a2b4c4f68107037229fa05dcac1010a196456989ed07ae2ab48eb839d068a24fc13a8cba814b0164002801f00ce2b040428af10cb22b4c4f680010a821c6405d8199087a475c0638a97058a2c3c3a980a4818f) (ReplayFast.packedGroup 6 0x23ac2118461019647c445c83b902da018a051c0010882028c056803301b200c207bc0b711ad03b600088eb0882067c22c803308f6103c2098bf711d2105a075c04500f6017206dc4fb1fe2035e08f80d70bb1019e03381c280f70004220819f08b200cc20790d70c0e2fc417d405d808a017458a807b09ca06ea040c1c7075e036c53f407b8102017602e80450f6e01ec6728bef03fe55242208459086e06b40788fc901d62c2453c80310e16114407a83af19ae090203dc0ed00f6110422c80f11f92435c4f08abb14f22b741d7822481db03b422c8fc921ae14e47f88adc81db20ac0eb8cff16ce3e0c65c8bb1220e07dc17a82c307b6179a06dc1e9262e0baa02ec04500ba2c543ff80db037e2c3a06dc05d01032c5402282571f36493c54b867d0f9e07b202ec08102462fbc02287190006036c43b81ff2a9210dc0d680eb00ba110405480f1154d03ae0008423033e06441f882d928c5036e0408ce523720204672812307aa036c5ad8aa681830004244889501ae0e941b082cd0839020600183cd008a1c64040887700f63c7436b90d7030e02a4173408180060f3438c80811bde441c55380a915750206022807b8002108c4758441033e11640c880f121ae1ff42d78add04ca2fdc29c405d8f6e2aec54c882b0ffe278c761820c808b000447580450246017403d83d9161e03ac04080210192071c1d783cf018229fa064c753000223ac22080ad006600541e7841f043a35e4064877681d71d4c742407b80ba011403d800111d602040188001088202b401980d980ea0f3c00a40c19c1e02ee00a8033888200ca040c0010846118450680cb23e2396c1dd83b90562096424c407b8002048c0018bef0e3201ec43b9489015211049b8842303222d3c0ae808080f700040918bef091201ec54f879515d205947d488f110621c2c5598ba3084606443fe8b4f01b205ac33f407b8246000c5f780c10ea60f045528ec3017601ec0bc40c180021c6444a8f6511e200c421181910ffa2d3c3b9877502d6087c0af405d808a00044758ce500ba0f6458a8e8500023d947cd8ac1152e0ee4065405d808a01746728123000223ac060860f15d6110407840c180023d9406d8b09157631442308a0d019608ac1dd8498813303ec00b405d808a110409180c101ee0ce4aab4045800223ac022805d15e20f6407580990722071c1d7824d013e38f453f846b031207a432187e50bc2175479e874d143a275a04cc0010f6e27b44758719112a110404c80ad1582008407c8fd1083e08745128fb1074a18dc19a94190bb203243ba40eb80022c5404ac7551eca3e6c560802f152d018e74b8b4e80bb0114076805d0882000405680f90205017600088eb008a110407b80eb10f2017404a80631fb503b62208045000203b404c80ad006201d407cc3b9049a4b6c71e83cf0fca06243c3809c81db110407680f7a6e603c665c8b670dae0d3a076c7b7004e011400088eb01d6441c04a806315d50256000910701aa025454880cb196e0eec29c40eb8f6e000443a833b01b62aec211802f11723cec54840db8ffe0682031c7b700c6441c43c8add09f645f47f8913501874f3c06b85d901d9018e43a833b03510116220800300c601140618aad15e20f641de89ed0a821c6444a809915823f4405682c5083e08745128fb10dd218dc1b782d1045a24447f240ad815a0002064c7fd0ee234f445c40c3808a000c1e68719013237bc018902d0152522454f83c12476063c1f7852b01ae015c1d240a9a05a0bfc2278f0716923ddc3b681c101ee18cc101404580c615043bd800111d601143db80a901832a9ca4493e50eaa3d940d040a980060f340548def01824dc412286fc818321e47ed8c1d017502a63db8001084622e43fe80a915d6183c07780bb867203e43db923b1d8623fc3ab83ed1792100c85380f7236102de000842308ca22e41f98155169d02b6233803b08f61ec40ab8b4e80c71c6444a81c3015a27b457883d9249e2b8c69c8629226a05f406b8063023e176417740ad815a070c00180991bde00c481680af29122a7c54e923b031e30741f783cd000623fc7f88757036d02be7838c070dae05ca056c50700060f340568f1d030e1b5c018830f1e7a301a056c00111d6108c45c87fd01522a9c5758add0c1e03e490a8ff11982445476183ed01ae1d5c20140a999723e0c36b8437061e2d54a31409580ea020ea6d8dd303ad0006006800080c33abc3a140599d760802027c03b078611ea012c7530f4e01c447f88790abe0fba011cf65001d002600488550eaa23fc2ab8879067e0f44314835526a100264048058800b3ddc03080e7023a0a82000c095000a009400081cd004612040278009000206d405280a92516020c23a80b90fda22e2054c81b081e00ec20a936481074a2c0048b4f010500ee236803a812b0014027801b000207840e681d300460564169900d0709013e0128001004622fc01280010046013c4604083816e01fa027c001000a008c16986d7039a002413d843f0106003a012c0050002008c4138831004a006c0f081cd0006076410483a702b607ac117813b0cd21e84165850902b20b4c7f640258002008c0048005039a00940274081aa9a02e2027c009000a00040118827039a013c21b843f001e15ac0d88427025d013e00088c30045009641b882703c2)))) (q (q (ReplayFast.packedGroup 6 0x17c10e8cb7079626d40bd8963083a0b2416a806904e221c47e085490431001601a8005005a3ce46f78ffd156e271454c8a8314d6374c90080b1239a3b0c1e5800707dd00d600280352a42001401a83d51e720b8c03c8a91177629e201ac02d000a043401a8f39137200dc5348a8101ba32dc023c2ad10ea01161089192806f00dc0168005006a1b6c0228a89177629c2022c00505c63ce40228a67043a018c4298080808b3b0c5dd8037005a001408680350dc23ce44dc8339004a018c5474037805a04340028f3905c626e401a8047008a014c538860f1d5a00da029d16317762a22023cf3914d22a0406e821d02ce32dc00980b1231621d40d983d0808b00b40028001084601140c69643117e230c6438827086e011c81e8a8f043a1ba453b40479d360c0c97480bc808b00d409f80750d6235b45378bbb150d00d65518a7517762a32003c52b000d00a67d480e91eee0d042278100800b001401683cd006a014c78e80450dae1b6c014804701562bac7dd809080533c74000848904b6339402c8b490052079c5524053806a00b4086800307aa014c03386db010e2bac16d8078810f00b40868003006a0f5402980670dae00141e680470246096c01480798ffe21540f84029800212240148b08808f000c08687cf0a5a0a8407388e906a215e4221804716ce29e429c812880cf0f3400180010912225465c8aa714f20ce414091e71ade059c16682050395014e58088890f6e21540294035805a043400183cd000a150412f80311bde029c01a80ab205a053475591cd10620fb45ec8bc900ce0b6c04888bd07a623fc11f4067815229a454f9489226a3bfc8b84035805a043400183cd006237bc00280a70fb600d436b86e10dbe013c02c902d00ce0ed47e88149127611eca82815080cf00b400183cd1bde029c02c81230dbe1b840008489205a02344ab806700522d245524067917a145c1f3840511fe0a7a02cc00109122ae44188028809f220476382c511d2432c2098350806b00c400294cb117e209c7494031805a0066000842300ce021c9b78019066e3aec3cf804f0ad606c200cc09d01a5001601680311ea204fc00180191e3a1b5c37086db030e23bc002825b16920b9a002c649000a14240c04019800200b401883cd1ea204fc24483d5006a022c00c86b101fa0294051401980f2016436b8018806b3d4469d88ef006a1b6c8b18140811700b41e68f51027e022c358846d01fa028c36b82a10c9223a42068350814721cc00c818a81170f347a8805900321b5c23d88e90541006600c8cb91afe084453c405981e22b7429c826480ab2cfc0f24031805a043402a81c304be000c1e680591bde022c05180310d6202ac0a6902d014e473416e885d07960dfc3968a7103a20b52055d4c10a0500c6016805500b2022c0578031029a4e441fb40a3814602ac4188fa9266502be016808b00aa01641e680030386097c3bd80ab006202bc5348a9f0422355a055cdef0006028c05494c10dd640b407482ff07da26c47e740a99e0e140a045c02d00aa01646f7810d079a000c0e1808b0d6211d4236807f057e00c405382dd1fd240b447f8fd10a21029636b80a4814f2a8c0548ab6814b1924325894911d20d42045c02d00aa016408683cd0006022c018805d1d5600145348a9d01ba3fc47e880d0800b18b47838b49089e1b5c00240a394d22a7406e826481170f3409f80790dae18141fb82df03f22ac203cc30f08f62524a2940598002108c03380871172026c02c84ab095e118c0a7873680b304dc00084231cb63ae48f882272c6e12f4055404f8002108c03c815d0172013c2108058810f019c00088a5169e577c05b80b90842005203ac0010846018c03a8b4f26de0cdc3248949061d01d6000842300f20574043804e80cf000423a846d169e01fc155808a80c70004031847508da22c403f81170349018e000809b114a02dc32180a480bb043453a8ad9167e2e64315821104c901161438ab6805b00b402280010ce6196453f8af1016a00b4022865915e200043398a7f0cde2b8c0f4865311d60174159813500c6205c4eb88b106564e342644063800207a4475846e80bb00b402286530ce629fc3378ae3002e2a5c0ed8b14802f00041e28051002e051407d402d805a0114000805d00c601d405a827f05660362031c0010ca60f3c03181e9016a029c00b88b100cd018e329823b014609fa02ec0450ca600b402e806300e9028e38480be80eb011400088eb04760eec065807480cf00041dc88eb0e961d4430185d703121282016c0a3005a03b4033408194ee3f9c534402d8146048c022802d0102039432c879515d213c454440a3808a194c0518067019205fc06cc09900e9032600080450ca6029c11d81e9019201d603a80308193000404c88470c0215ac1484067808a019c016c0450ca6000447580a7047607a4220802d022a1d2a016c001084607a44758441032210e43e488230c02118c01640a3808a017403d80808133000447584631d7247c44eb80f68103000432980a70476014400b83c502890176022805d00cf194c031c00111d611040cf845901c21d1c2d4840c80bb194c00080a7013208ea022c00111d6011402e8067014603ac58780d901021104031802101910366075805d01da011206bc0d70c51028e075804500ba028c07640638002) (ReplayFast.packedGroup 6 0x4c58a87ff1f362a5c01487a502de0024032960b00de2bc2014c00500262c543db802d0ffe024c10b8f9b00062ab458389ed14fe19e44f1808f001258740bb855f13dd004e00287b7005a2ab419c800313da2254014811d0f4a004c54b8ffd043a32dc512835f074a214c06f8034802700b400280290f4a04743ed87b7155a0ce40018b0713da000424483c500322b047e8802b15c6014401c8af107b201040368f55161e1f3c0d7803b007e1ff440882d5022e1e3c00980151c3a033c0ee83cb1cf2039c881403f81de0184434403b84be0c5c7458d5b057e19fa01cc05115823f441e28339160e27b4342806f161e019493d8165101e0b541a28013019e3b040a18039038a039c3588de50e4e16dc396401397f6004c151403980a20f1408e8489028607f40738dfb1bca11ec22686d704cd00ae3db80d110f23d5406d4029800a2ab453f802917762a5a014c02d000a2c1c53f86790f6e2ab419c800313da00645608cd7011e03746b784050026015c003802700ca1dcc00884f509fa2bc41ec8041093d009e06e82112331004602787cf0a5a002e2348222800f27b49278ae301a21a3a002c0270022001c0028369005a00040148ffd04be00ac12d8ce5007240b475591cd03fe0fb41e386db26b22f644c18aeb0016314201cc10b136600c619b803a80570b2c1308c21009900a60138011000e001400080290106118490b803123e2096c015403180020eec016921702d24a8c94480e704a6556c298847909d213ac67f8f128053009c0088001000a001c016802904b600c455d87ff00722ac445f86d7218e5302018c01104b6009c00380050002118490b91f100570a545d8950a805300bc1658abb298232e2013c011000e00140168b010a7622243aa9193151a009c55b95c500520b2c059868500a900a64ec8ae703ae441c10b86150c2e10bc60e84ed1181009e0008461005e47c457f8295272500460038005005a000401380291ffa00440a98555003b042c018801d136600fa008c0110f6e04741b4848917de40b475591cd0056011436d93590f2a0cec0fc806a808b321c574814103dd00ae01d86d7005500ee0858f970ca21a14284806880570c9c461401184be1edc1dd811d0596027c590902d1d5647341e5890d009600445f695c28023093446188bf086e209c00887a101ce14246a28dbf15a900a60168005000e009c0128001077612244e2802900562ae402c8c86805747340a5811d06d212243bd802b29822acc4618493028206140f7402b821600ac4238643031211a496292fe8057408c0928e73030100a64e2802900562ae2018c685165500a608e82cb013e2acc0a08ab0804f001c002802d0002009455b8ffd004e194c0a9812d1f7202ca013c3bb004e2bfc7dc875318a223047b2822b086e4bfc1f140278f6e276408e82cb013e0f8c56c8b3f1eca3fc4061917c804b00ec0004007805a009400380291ffa1edc08180270002122444a80790a722a4465b8d53043a21d415681b3040900a60168025000e00140008029008e4734aa48031072a13b44a78044806300b408687b7004a000400280070052011c0ff8bef00620162023c0010772108c2308a0d1c9e47c441f8ec50e620ada014c10d0f6e00bc8e68029205a3aac1f7894f006201161d780c714f100c63db8eab239a40b40138fd100e6002453c4029872a01e455d4007821a1edc4ec8b0114ea00c41d78006804b00b43db8005000200940818ffd004e00a4022803b88c2283475c91f10562016c0b1815d002a2d3c03f87f30bca00ea022c1031ba62a0c5358d6f01ba011a014c7b70206009c53a8a8d01ba087465b885310ea01146594025800200b400287b70772017400c80670a82017c5f78025072a0ebc19d8a770ea601aa012c02d000a00041dc805d021a1edc8e6801900be2fbc01486e100b240b419d802514ee01ce19d8fd101ba479c2028500805304343db91cd00be230c643802909da29dc19d80dd11fe157c65684190c51019e3db83b900ba017c5f780690a1204fc02f80670db61b8472a94c126b229c4ae3902d075e0092033c05f190e019c1d78a7680d337146f3406780be230c643802914ee2b6c06e807d04c9017e1dc809f025a00bc02f86db2982570c53880dd04ca27441d7807c80bf0984461405d84be1edc1b489d914ea0ebc47f805d013e2bfc7dc875317ce4c8464380f505f206b44494029a39a0da424482611572314464382f90dc21d9a003cfd1001100160168007000637bc3db8027014e001454c8fd1205a3aac8e688ff0a22101410f8dfe800b00b4002811d000e000c6f787b7004e029c44a80291ffa374c541814b136a214c1d28f552c3a00d643c80db00e500a60168007000637bc3db8027014e097c3db8027239a3b0c17f83cb07de0fb44b1893717b200a40a58034800f1edc00383d50006017c03c8aa680bf00b41ea805f00631edc580853b111221545d8809303ee0332003c00300621edc002802d00021224003802700ce00dc0298aa5005720c40154067805a0014018800707aa017e3db8027239a3b0c75683cb07de19ac4b1803480a72d3c04d8000806f0004211819c806b0ce447f855f2c3a21e4060852a800f1edc1ea811d0002122444a8aa313b22a3419c821d000e20dc61b8867101e0c7a003cec30f6e000424488950672)) (q (ReplayFast.packedGroup 5 0x1e0058005000e006c4188043001600140ac860f000e006c000801907721d4c47580cb004500660058005000e060c00d8753004d005e002801b02b2056c2ae8085001207841698d1e800f005c005800700020ee404f8f7d03860014017800f03c205640e9827d0c1e0cec0104007800a002c00b82d3000e068c00680c4800f00140c18017000e021400281e10016056400c80a0802f000400b80d5000a070c00b8029049a000464b80330311005e00e801f0d16005a00fc0050386007c014c2150526065a00fc001003a0f140f488eb088200cc0568015065a133426580492719007600281830016007400f8293004f2d740ac401f858a1104056401d800a056409d827d2269002e005801d00f60004005801d003e0f3c22080ad0175007e00580ed003b0074002800b0346007c0a3401d800a006c00581a3042a06fa005c00d000a021400887ef034607848fc815b0c5a074c000800b057a007400d8123008e003c19d80288017001404280110fde068c0f091f902b60a4c10a80030306002c00d81230272215c5ad86130c2232e447f86e10539002e002808500de1f3c296800b054223a41a8857916cd00460088027000a00960128238804f001400881eb010a060c013802ba796006a013c0050022018c11c4011800a021400881e1000204b4012800f004e042c08d8030804f001400881e1010a0004096801b004a003c19d81230c5a074c01385410053315c309861100e23aac1ae4027800a07840428011000204b400d883102b604fc53087fd079e0cdc324894901e60dc2008c005030600440028085003600640f94011800600140c1833903c2074c008806f02b609f40e186690032003c47f80211fa221cc2ab82d50ee5008643c8f552c3a035a008c00503c2074c09d810d01ba004400c815b04fa070c00788ff2316116c3148fd1043e1acc03b4005801a0012009c00111be0ee407140098df60002003c001024e025c882837b11be21141148235100a1f3c00a85e1026227c2002c005005a000400480070f4a004c58a82570ffe3e6c9278065152e00741ec8094802700140168009002600949f64013800a00b458387a50002002400383bb023a27b424480250042004c571801d013e2bc41ec8b0f00ca1ff401386b11c1e0f3c00a84211e020272013c7b706861c2c3a98f552c163fe431288ad09ea1b74343401393da00040fc802b161e582c0968af0800f0024002802d160e000453f8679000e2c540b787ff1f36019454b8095057a0f62003c02d000a2c1c53f83af0cf200244f68001004a2b049f6802119ae0ee40138007013e0192004c0050f6e00b458389ed0006) (q (ReplayFast.packedGroup 3 0x190c08291c48013004c002800b0032060c004860f02b201ec0764009800a002c0198099001e0cec22080ad002a0ba4004808518ae006c03d815916b61d643ab80111eee1b8c0c94019801600cc22080ad002a0004475818900320eec47c8303070d00660058033000a0264007833b000e07ac10e8d6f0275004622788c71eee20e441b8192801b0004458881711d6001c0f483bb099a131c0b687370311002e006800503c2001c0f5800b03060214009801102b208e4a7c813b006e014c0154013800a001c0d18f9b03d5002e0068005000e07ac0058f9b0345002e0028025000f00140008019000e0214009836b01fd) (ReplayFast.packedGroup 1 0x5d4000800b11d6001c00281eb002600241c88003075604ec0f4800d009200f2006c0011c1e02d400688eb0196001c45c87b1085210e409280170112))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2178986 : (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) p2178986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h45 h50 h56 h58 h59 h61 h64 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z2755 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3950,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1484,Z2042⟩,⟨⟨(R u7 Z285 7),(R u122 Z3089 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z4033,Z991,Z991⟩,Z1581,Z2256⟩,⟨⟨Z501,Z3321,Z501,Z501⟩,⟨(R u71 Z1139 71),Z4142,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u114 114),Z2420⟩,⟨⟨(R Z656 u142 142),Z3668,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1354,Z1881,Z2613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2801 u114 114) u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3970,Z872,Z872⟩,Z1510,(R u42 Z2132 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),(R Z4068 u45 45),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1615,Z2311⟩,⟨⟨Z530,Z3382,Z530,Z530⟩,(R u56 Z1176 56),Z1772,Z2442⟩,⟨⟨(R u7 Z695 7),Z3825,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1384,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z3990,Z924,Z924⟩,Z1539,Z2201⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),Z4089,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1633,(R Z2353 u45 45)⟩,⟨⟨Z576,Z3471,Z576,Z576⟩,(R u57 Z1229 57),Z1799,Z2478⟩,⟨⟨(R u71 Z732 71),Z3909,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u7 Z1962 7),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u56 Z2866 56),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z4012,Z952,Z952⟩,Z1561,Z2230⟩,⟨⟨Z448,Z3296,Z448,Z448⟩,⟨(R u70 Z1100 70),Z4111,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1661 u161 161),Z2392⟩,⟨⟨Z619,Z3551,Z619,Z619⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1835,(R u57 Z2505 57)⟩,⟨⟨Z775,Z3929,Z775,Z775⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2002 71),(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u50 Z2759 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3954,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1488 26),(R Z2061 u120 120)⟩,⟨⟨(R u7 Z296 7),(R u122 Z3093 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4038,Z998,Z998⟩,Z1587,Z2266⟩,⟨⟨Z507,Z3327,Z507,Z507⟩,⟨(R u71 Z1148 71),Z4153,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2425⟩,⟨⟨(R u70 Z668 70),Z3691,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1371 u89 89) u123 123),Z1889,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u56 Z2807 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z897 u90 90) u114 114),Z3976,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1522,(R (R (R u42 Z2141 42) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3197 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4074,Z1037,Z1037⟩,Z1619,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z551 u140 140),Z3388,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1190,Z1777,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z703 7),Z3895,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1388 26),(R u70 Z1935 70),(R u50 Z2650 50)⟩⟩,⟨⟨⟨Z161,Z2845,Z161,Z161⟩,⟨Z929,Z3996,Z929,Z929⟩,Z1544,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3245,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4094,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1637,Z2363⟩,⟨⟨Z580,Z3501,Z580,Z580⟩,(R u57 Z1235 57),Z1812,Z2483⟩,⟨⟨Z745,Z3913,Z745,Z745⟩,Z1420,(R u7 Z1971 7),Z2667⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z972 u148 148),Z4017,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1565,(R u42 Z2234 42)⟩,⟨⟨Z477,Z3303,Z477,Z477⟩,⟨Z1110,Z4126,Z1110,Z1110⟩,(R (R Z1687 u105 105) u113 113),(R Z2406 u45 45)⟩,⟨⟨(R Z628 u69 69),Z3606,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,Z1842,(R u50 Z2547 50)⟩,⟨⟨Z784,Z3935,Z784,Z784⟩,Z1456,Z2011,(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 (R u50 Z2766 50) 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z849 50),Z3960,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u26 Z1493 26),(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u71 Z302 71),Z3097,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4043,Z1002,Z1002⟩,Z1595,(R Z2270 u106 106)⟩,⟨⟨Z516,Z3353,Z516,Z516⟩,⟨(R u71 Z1155 71),Z4159,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,Z2431⟩,⟨⟨(R u70 Z676 70),Z3749,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R Z1900 u69 69),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u56 Z2811 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z3980,Z903,Z903⟩,(R Z1530 u90 90),Z2181⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 Z3201 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4078,Z1045,Z1045⟩,Z1623,Z2329⟩,⟨⟨Z557,Z3425,Z557,Z557⟩,(R Z1212 u120 120),Z1784,Z2464⟩,⟨⟨(R u71 Z717 71),Z3899,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R u70 Z1944 70),(R u56 Z2654 56)⟩⟩,⟨⟨⟨Z187,Z2850,Z187,Z187⟩,⟨Z937,Z4000,Z937,Z937⟩,Z1549,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u26 Z424 26),(R (R Z3258 u123 123) u125 125),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1077 6),Z4100,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),(R Z2377 u106 106)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3519,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u26 Z1274 26),(R Z1824 u164 164),Z2487⟩,⟨⟨Z752,Z3919,Z752,Z752⟩,(R Z1425 u90 90),(R u7 Z1978 7),Z2693⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z977 u148 148),Z4022,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1570,(R u42 Z2238 42)⟩,⟨⟨Z484,(R Z3312 u120 120),Z484,Z484⟩,⟨(R u7 Z1120 7),Z4131,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u42 Z1698 42),Z2411⟩,⟨⟨(R u6 Z641 6),Z3642,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1336,Z1848,(R u50 Z2560 50)⟩,⟨⟨Z790,Z3940,Z790,Z790⟩,(R (R Z1476 u89 89) u125 125),(R u56 Z2019 56),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u50 Z2771 50),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z856 26),Z3964,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1499 26),(R u42 Z2122 42)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4063,Z1019,Z1019⟩,(R (R Z1611 u64 64) u160 160),Z2274⟩,⟨⟨Z525,Z3375,Z525,Z525⟩,⟨Z1168,Z4166,Z1168,Z1168⟩,Z1760,Z2435⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,(R u26 Z1379 26),(R u6 Z1914 6),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z2815 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3986,Z913,Z913⟩,Z1535,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R Z3208 u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z4084,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1628,Z2343⟩,⟨⟨Z563,Z3445,Z563,Z563⟩,(R u57 (R u26 Z1220 26) 57),Z1795,Z2473⟩,⟨⟨(R u71 Z726 71),Z3903,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,(R u70 Z1950 70),(R u56 (R u50 Z2659 50) 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2856 u120 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z4006,Z947,Z947⟩,Z1555,(R u42 Z2226 42)⟩,⟨⟨(R u26 Z433 26),(R (R Z3263 u123 123) u125 125),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1093 70),Z4105,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),Z2387⟩,⟨⟨Z612,Z3545,Z612,Z612⟩,(R u26 Z1281 26),Z1831,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z761,Z3923,Z761,Z761⟩,Z1433,(R u71 Z1994 71),(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z4027,Z984,Z984⟩,Z1575,Z2242⟩,⟨⟨Z493,Z3317,Z493,Z493⟩,⟨(R u7 Z1127 7),(R Z4137 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u50 Z1705 50),Z2415⟩,⟨⟨(R u6 Z648 6),Z3651,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1346 u59 59) u155 155),Z1852,(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u1 Z800 1),Z3944,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1480 u89 89) u125 125),(R u56 Z2028 56),(R (R Z2751 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z2756 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z814 u145 145),Z3951,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1485,Z2048⟩,⟨⟨(R u7 Z286 7),(R u122 Z3090 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z4034,Z992,Z992⟩,Z1584,Z2257⟩,⟨⟨Z503,Z3322,Z503,Z503⟩,⟨(R u71 Z1142 71),Z4144,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1743 u106 106) u114 114),Z2421⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1356,Z1883,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨Z35,(R (R Z2802 u114 114) u120 120),Z35,Z35⟩,⟨(R Z892 u90 90),Z3973,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1511,(R u42 Z2135 42)⟩,⟨⟨Z315,(R (R (R Z3184 u58 58) u64 64) u190 190),Z315,Z315⟩,⟨Z1032,Z4069,Z1032,Z1032⟩,Z1616,Z2317⟩,⟨⟨Z532,Z3384,Z532,Z532⟩,(R u56 Z1178 56),Z1773,Z2444⟩,⟨⟨(R u7 Z697 7),Z3854,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1385,(R u6 Z1923 6),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3991,Z925,Z925⟩,Z1540,Z2203⟩,⟨⟨(R u1 Z383 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4090,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2357⟩,⟨⟨Z577,Z3472,Z577,Z577⟩,(R u57 Z1231 57),Z1800,Z2480⟩,⟨⟨Z735,Z3910,Z735,Z735⟩,Z1411,(R u7 Z1965 7),(R u56 Z2664 56)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u56 Z2869 56),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z957,Z4013,Z957,Z957⟩,Z1562,Z2231⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3297,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u70 Z1102 70),Z4112,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z622,Z3598,Z622,Z622⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1837,(R u57 Z2506 57)⟩,⟨⟨Z777,Z3930,Z777,Z777⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2003 71),(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u50 Z2760 50),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3955,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,(R Z2062 u120 120)⟩,⟨⟨(R u7 Z297 7),(R u122 Z3094 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,(R Z4039 u45 45),Z999,Z999⟩,Z1589,Z2267⟩,⟨⟨Z510,Z3328,Z510,Z510⟩,⟨(R u71 Z1150 71),Z4155,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2427⟩,⟨⟨(R u70 Z670 70),Z3696,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1372 u89 89) u123 123),Z1890,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u56 Z2808 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3977,Z898,Z898⟩,Z1523,(R (R (R u42 Z2143 42) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3198,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4075,Z1039,Z1039⟩,Z1620,(R Z2326 u125 125)⟩,⟨⟨(R Z552 u140 140),Z3390,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1191,Z1778,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z704 7),Z3896,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1389 26),(R u70 Z1938 70),(R u50 Z2651 50)⟩⟩,⟨⟨⟨Z162,Z2846,Z162,Z162⟩,⟨Z931,(R Z3997 u45 45),Z931,Z931⟩,Z1545,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3246,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4096,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,Z2365⟩,⟨⟨Z583,Z3505,Z583,Z583⟩,(R u26 Z1270 26),(R Z1820 u164 164),Z2484⟩,⟨⟨Z746,Z3914,Z746,Z746⟩,Z1421,(R u7 Z1973 7),Z2681⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R u56 Z2882 56) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u148 148),Z4018,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1566,(R u42 Z2235 42)⟩,⟨⟨Z478,Z3306,Z478,Z478⟩,⟨(R u7 Z1113 7),Z4127,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,(R Z2408 u45 45)⟩,⟨⟨Z633,Z3610,Z633,Z633⟩,Z1328,Z1845,(R u50 Z2548 50)⟩,⟨⟨Z786,Z3936,Z786,Z786⟩,Z1457,(R u56 Z2014 56),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2767 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z850 26),(R Z3961 u45 45),(R u26 Z850 26),(R u26 Z850 26)⟩,(R u26 Z1494 26),(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u71 Z303 71),(R Z3103 u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4045,Z1003,Z1003⟩,Z1601,(R Z2271 u106 106)⟩,⟨⟨Z519,Z3355,Z519,Z519⟩,⟨(R u71 Z1156 71),Z4160,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1754,Z2432⟩,⟨⟨(R u70 Z677 70),Z3750,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1376 26),(R Z1901 u69 69),Z2630⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u56 Z2812 56),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3981,Z905,Z905⟩,(R Z1532 u90 90),Z2183⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3202 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,Z1624,(R u42 Z2340 42)⟩,⟨⟨Z559,Z3427,Z559,Z559⟩,(R Z1213 u120 120),Z1786,Z2467⟩,⟨⟨(R u71 Z720 71),Z3900,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,(R u70 Z1946 70),Z2655⟩⟩,⟨⟨⟨Z188,(R Z2853 u120 120),Z188,Z188⟩,⟨Z939,Z4003,Z939,Z939⟩,Z1550,Z2223⟩,⟨⟨(R u42 Z425 42),(R (R Z3259 u123 123) u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1086 70),Z4101,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),(R Z2380 u106 106)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3521,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u26 Z1275 26),(R Z1825 u164 164),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z755,Z3920,Z755,Z755⟩,(R Z1427 u90 90),(R u71 Z1988 71),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2926 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,(R Z4023 u45 45),Z978,Z978⟩,Z1571,(R u42 Z2239 42)⟩,⟨⟨Z486,(R Z3314 u120 120),Z486,Z486⟩,⟨(R u7 Z1122 7),(R Z4132 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u50 Z1699 50),Z2412⟩,⟨⟨(R u6 Z642 6),Z3644,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1339,Z1849,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨Z792,Z3941,Z792,Z792⟩,(R (R Z1477 u89 89) u125 125),Z2022,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z858 50),Z3967,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u26 Z1500 26),(R u42 Z2124 42)⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4064,Z1022,Z1022⟩,(R (R Z1612 u64 64) u160 160),(R Z2275 u106 106)⟩,⟨⟨Z526,Z3376,Z526,Z526⟩,⟨(R u56 Z1170 56),Z4167,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1763,Z2436⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1380,(R u6 Z1915 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2817,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3987,Z916,Z916⟩,Z1536,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z4085,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1629,Z2345⟩,⟨⟨Z569,Z3446,Z569,Z569⟩,(R u57 (R u26 Z1223 26) 57),Z1796,Z2474⟩,⟨⟨(R u71 Z727 71),Z3904,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,(R u70 Z1951 70),(R u56 (R u50 Z2660 50) 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2857 u120 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z4009,Z949,Z949⟩,Z1558,(R u42 Z2227 42)⟩,⟨⟨(R u42 Z434 42),Z3291,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1095 70),Z4107,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),Z2388⟩,⟨⟨Z613,Z3546,Z613,Z613⟩,(R u26 Z1283 26),Z1832,(R u57 Z2499 57)⟩,⟨⟨Z763,Z3924,Z763,Z763⟩,Z1439,(R u71 Z1997 71),Z2700⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 (R u121 Z2973 121) 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4029,Z986,Z986⟩,Z1576,Z2243⟩,⟨⟨Z495,Z3318,Z495,Z495⟩,⟨(R u7 Z1129 7),(R Z4138 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u50 (R u42 Z1707 42) 50),Z2416⟩,⟨⟨(R u6 Z650 6),Z3661,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1347 u59 59) u155 155),(R (R Z1874 u5 5) u45 45),Z2594⟩,⟨⟨(R u1 Z804 1),Z3945,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2033,(R (R Z2752 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z2757 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1486 26),Z2059⟩,⟨⟨(R u7 Z287 7),(R u122 Z3091 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,Z4035,Z995,Z995⟩,Z1585,Z2258⟩,⟨⟨Z504,Z3323,Z504,Z504⟩,⟨(R u71 Z1144 71),Z4145,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1744 u106 106) u114 114),Z2422⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1365,Z1884,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2805 u114 114) u120 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z895 u90 90) u114 114),Z3974,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1516,(R (R (R u42 Z2138 42) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3195 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4071,Z1034,Z1034⟩,Z1617,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z534,Z3385,Z534,Z534⟩,(R u56 Z1181 56),Z1774,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1386 26),(R u6 Z1924 6),(R u56 (R u50 Z2648 50) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2843,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z3992,Z926,Z926⟩,Z1541,Z2205⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1065 6),Z4092,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1635,Z2358⟩,⟨⟨Z578,Z3498,Z578,Z578⟩,(R u57 Z1232 57),Z1803,Z2481⟩,⟨⟨Z739,Z3911,Z739,Z739⟩,Z1418,(R u7 Z1967 7),(R u56 Z2665 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u56 Z2875 56),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,Z4014,Z958,Z958⟩,Z1563,Z2232⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3300,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u70 Z1103 70),(R Z4123 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z625,Z3602,Z625,Z625⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1839,(R u50 Z2544 50)⟩,⟨⟨Z778,Z3933,Z778,Z778⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2004 71),(R Z2723 u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 (R u50 Z2764 50) 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3956,Z845,Z845⟩,Z1491,(R Z2063 u120 120)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3095,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z4040,Z1000,Z1000⟩,Z1590,Z2268⟩,⟨⟨Z512,Z3351,Z512,Z512⟩,⟨(R u71 Z1152 71),Z4156,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1749,Z2429⟩,⟨⟨(R u70 Z673 70),Z3743,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1373 u123 123),Z1892,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u56 Z2809 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3978,Z900,Z900⟩,(R Z1528 u90 90),Z2170⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3199,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4076,Z1041,Z1041⟩,Z1621,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z553 u140 140),Z3422,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1194,Z1780,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3897,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1390 26),(R u70 Z1940 70),(R u56 Z2652 56)⟩⟩,⟨⟨⟨Z163,Z2847,Z163,Z163⟩,⟨Z933,(R Z3998 u45 45),Z933,Z933⟩,Z1546,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3247,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4097,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,Z2369⟩,⟨⟨Z586,Z3506,Z586,Z586⟩,(R u26 Z1271 26),(R Z1821 u164 164),Z2485⟩,⟨⟨Z749,Z3915,Z749,Z749⟩,(R Z1423 u90 90),(R u7 Z1976 7),Z2682⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z975 u148 148),Z4019,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1567,(R u42 Z2236 42)⟩,⟨⟨Z480,Z3309,Z480,Z480⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u42 Z1695 42),Z2409⟩,⟨⟨(R u6 Z635 6),Z3611,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1333,Z1846,(R u50 Z2551 50)⟩,⟨⟨Z787,Z3937,Z787,Z787⟩,Z1462,Z2016,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z2768 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z852 50),(R Z3962 u45 45),(R u50 Z852 50),(R u50 Z852 50)⟩,Z1496,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z308 71),Z3158,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4046,Z1004,Z1004⟩,(R (R Z1609 u64 64) u160 160),(R Z2272 u106 106)⟩,⟨⟨Z521,Z3372,Z521,Z521⟩,⟨Z1158,Z4161,Z1158,Z1158⟩,Z1757,Z2433⟩,⟨⟨(R u70 Z679 70),Z3752,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1377 26),Z1905,Z2639⟩⟩,⟨⟨⟨Z88,(R u56 Z2813 56),Z88,Z88⟩,⟨Z907,Z3982,Z907,Z907⟩,(R Z1533 u90 90),Z2185⟩,⟨⟨Z368,(R u122 Z3203 122),Z368,Z368⟩,⟨(R Z1051 u69 69),(R Z4081 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1626,(R u42 Z2341 42)⟩,⟨⟨Z560,Z3441,Z560,Z560⟩,(R Z1214 u120 120),Z1789,Z2469⟩,⟨⟨(R u71 Z721 71),Z3901,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1394,(R u70 Z1947 70),Z2656⟩⟩,⟨⟨⟨Z189,(R Z2854 u120 120),Z189,Z189⟩,⟨Z942,Z4004,Z942,Z942⟩,Z1552,(R u42 Z2224 42)⟩,⟨⟨(R u42 Z428 42),(R (R Z3260 u123 123) u125 125),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1089 70),Z4103,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),(R Z2381 u106 106)⟩,⟨⟨Z609,Z3522,Z609,Z609⟩,(R u26 Z1277 26),Z1828,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z758,(R Z3921 u45 45),Z758,Z758⟩,Z1428,(R u71 Z1991 71),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2927 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z4024,Z981,Z981⟩,Z1572,Z2240⟩,⟨⟨Z487,(R Z3315 u120 120),Z487,Z487⟩,⟨(R u7 Z1124 7),(R Z4134 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u50 (R u42 Z1701 42) 50),Z2413⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1344 u59 59) u155 155),Z1850,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3942,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R u56 Z2023 56),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2788,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 (R u26 Z860 26) 50),Z3968,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,Z1505,(R u42 Z2126 42)⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4065,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1613 u64 64) u160 160),Z2304⟩,⟨⟨Z527,Z3378,Z527,Z527⟩,(R u56 Z1172 56),Z1768,Z2437⟩,⟨⟨(R u7 Z691 7),Z3820,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1381,(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2820,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z3988,Z919,Z919⟩,Z1537,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),Z3231,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z4087,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1631,(R u42 Z2346 42)⟩,⟨⟨Z574,Z3469,Z574,Z574⟩,(R u57 (R u26 Z1225 26) 57),Z1797,Z2476⟩,⟨⟨(R u71 Z729 71),Z3905,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,Z1952,(R u50 Z2661 50)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u56 Z2862 56),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z4010,Z950,Z950⟩,Z1559,Z2228⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3293,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u70 Z1097 70),Z4108,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1656 1),Z2389⟩,⟨⟨Z616,Z3547,Z616,Z616⟩,(R u26 Z1286 26),Z1833,(R u57 Z2502 57)⟩,⟨⟨Z771,Z3927,Z771,Z771⟩,(R Z1449 u157 157),(R u71 Z1999 71),Z2704⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z4030,Z987,Z987⟩,Z1578,Z2254⟩,⟨⟨Z496,Z3319,Z496,Z496⟩,⟨(R u7 Z1130 7),(R Z4139 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u50 (R u42 Z1710 42) 50),Z2418⟩,⟨⟨(R u6 Z651 6),Z3663,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1348 u59 59) u155 155),(R (R Z1876 u5 5) u45 45),Z2607⟩,⟨⟨(R u1 Z806 1),Z3946,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1482 26),Z2038,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u50 Z2758 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3953,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1487 26),(R Z2060 u120 120)⟩,⟨⟨(R u7 Z295 7),(R u122 Z3092 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z996,Z4036,Z996,Z996⟩,Z1586,Z2259⟩,⟨⟨Z506,Z3324,Z506,Z506⟩,⟨(R u71 Z1146 71),Z4146,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1745 u106 106) u114 114),Z2424⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1370 u89 89) u123 123),Z1886,(R Z2617 u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2806,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z896 u90 90) u114 114),Z3975,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1517,(R (R (R u42 Z2140 42) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3196 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4072,Z1035,Z1035⟩,Z1618,(R Z2324 u105 105)⟩,⟨⟨(R Z550 u140 140),Z3386,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1184,Z1775,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3868,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1387 26),(R u6 Z1925 6),(R u50 Z2649 50)⟩⟩,⟨⟨⟨Z141,Z2844,Z141,Z141⟩,⟨Z928,Z3995,Z928,Z928⟩,Z1543,Z2214⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),(R Z4093 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,Z2359⟩,⟨⟨Z579,Z3500,Z579,Z579⟩,(R u57 Z1234 57),Z1806,Z2482⟩,⟨⟨Z743,Z3912,Z743,Z743⟩,Z1419,(R u7 Z1968 7),(R u56 Z2666 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,Z4015,Z964,Z964⟩,Z1564,Z2233⟩,⟨⟨Z474,Z3302,Z474,Z474⟩,⟨Z1105,Z4124,Z1105,Z1105⟩,(R u65 Z1679 65),(R Z2404 u45 45)⟩,⟨⟨(R Z627 u69 69),Z3603,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1841,(R u50 Z2545 50)⟩,⟨⟨Z781,Z3934,Z781,Z781⟩,(R (R Z1454 u61 61) u157 157),Z2005,(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 (R u50 Z2765 50) 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z847 26),Z3959,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1492 26),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u71 Z301 71),Z3096,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4042,Z1001,Z1001⟩,Z1592,Z2269⟩,⟨⟨Z513,Z3352,Z513,Z513⟩,⟨(R u71 Z1153 71),Z4157,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,Z2430⟩,⟨⟨(R u70 Z674 70),Z3746,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1374 u89 89) u123 123),Z1895,Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u56 Z2810 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3979,Z902,Z902⟩,(R Z1529 u90 90),Z2177⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3200,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4077,Z1043,Z1043⟩,Z1622,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z554,Z3424,Z554,Z554⟩,Z1200,Z1783,Z2462⟩,⟨⟨(R u71 Z714 71),Z3898,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1391 26),(R u70 Z1941 70),(R u56 Z2653 56)⟩⟩,⟨⟨⟨Z164,Z2849,Z164,Z164⟩,⟨Z935,Z3999,Z935,Z935⟩,Z1547,(R Z2221 u123 123)⟩,⟨⟨Z421,Z3257,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4099,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2371⟩,⟨⟨Z592,Z3517,Z592,Z592⟩,(R u26 Z1272 26),(R Z1823 u164 164),Z2486⟩,⟨⟨Z751,Z3916,Z751,Z751⟩,(R Z1424 u90 90),(R u7 Z1977 7),Z2683⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z976 u148 148),Z4020,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1569,(R u42 Z2237 42)⟩,⟨⟨Z481,(R Z3311 u120 120),Z481,Z481⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u50 Z1696 50),Z2410⟩,⟨⟨(R u6 Z638 6),Z3613,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1334,Z1847,(R u50 Z2557 50)⟩,⟨⟨Z789,Z3938,Z789,Z789⟩,Z1468,(R u56 Z2017 56),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u50 Z2770 50),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u50 (R u26 Z854 26) 50),Z3963,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1497,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z309 71),Z3178,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4047,Z1013,Z1013⟩,(R (R Z1610 u64 64) u160 160),(R Z2273 u106 106)⟩,⟨⟨Z522,Z3373,Z522,Z522⟩,⟨Z1163,Z4165,Z1163,Z1163⟩,Z1758,Z2434⟩,⟨⟨Z682,Z3754,Z682,Z682⟩,(R u26 Z1378 26),(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z2814 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z3985,Z911,Z911⟩,Z1534,Z2188⟩,⟨⟨(R u1 Z370 1),Z3204,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1627,(R u42 Z2342 42)⟩,⟨⟨Z562,Z3443,Z562,Z562⟩,(R Z1215 u120 120),Z1794,Z2470⟩,⟨⟨(R u71 Z723 71),Z3902,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R u70 Z1949 70),(R u56 (R u50 Z2658 50) 56)⟩⟩,⟨⟨⟨Z190,(R Z2855 u120 120),Z190,Z190⟩,⟨Z945,Z4005,Z945,Z945⟩,Z1553,(R u42 Z2225 42)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R Z3261 u125 125),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1091 70),(R Z4104 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z610,Z3524,Z610,Z610⟩,(R u26 Z1280 26),Z1829,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z760,(R Z3922 u45 45),Z760,Z760⟩,Z1430,(R u71 Z1993 71),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2928 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z983,Z4026,Z983,Z983⟩,Z1573,Z2241⟩,⟨⟨Z490,(R Z3316 u120 120),Z490,Z490⟩,⟨(R u7 Z1126 7),(R Z4135 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u42 Z1704 42),Z2414⟩,⟨⟨(R u6 Z647 6),Z3647,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1345 u59 59) u155 155),Z1851,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R u1 Z798 1),Z3943,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1479 u89 89) u125 125),(R u56 Z2025 56),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2800 u114 114) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 (R u26 Z863 26) 50),Z3969,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1509,(R u42 Z2128 42)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4067,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,Z2306⟩,⟨⟨Z528,Z3380,Z528,Z528⟩,Z1174,Z1769,Z2439⟩,⟨⟨(R u7 Z694 7),Z3823,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1382,(R u6 Z1920 6),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z3989,Z921,Z921⟩,Z1538,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4088,Z1057,Z1057⟩,Z1632,(R u42 Z2348 42)⟩,⟨⟨Z575,Z3470,Z575,Z575⟩,(R u57 (R u26 Z1226 26) 57),Z1798,Z2477⟩,⟨⟨(R u71 Z730 71),Z3906,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,Z1958,(R u50 Z2662 50)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u56 Z2863 56),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z4011,Z951,Z951⟩,Z1560,Z2229⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3294,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u70 Z1099 70),Z4110,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1658 1),Z2390⟩,⟨⟨Z618,Z3550,Z618,Z618⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1834,(R u57 Z2503 57)⟩,⟨⟨Z772,Z3928,Z772,Z772⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2000 71),Z2713⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3052,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z4031,Z990,Z990⟩,Z1579,Z2255⟩,⟨⟨Z500,Z3320,Z500,Z500⟩,⟨(R Z1132 u151 151),Z4141,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1720,Z2419⟩,⟨⟨(R u6 Z653 6),Z3665,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1353,Z1880,Z2610⟩,⟨⟨(R u1 Z808 1),Z3949,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1483,Z2039,(R u56 (R u50 Z2754 50) 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2178986 ok2178986)
