import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2472860 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12080021509) (lf 155655) (lf 155655)) (lf 128104447402149) (lf 7315497035) (lf 9445818464106941382832)) (node (node (lf 1695919) (lf 16912621692) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 2040025) (lf 69826975227999)) (node (node (lf 7969822190145161576584) (lf 138554572243056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642841239) (lf 7181459523) (lf 3309863)) (node (lf 2885984291) (lf 8523341879) (lf 62129722662989) (lf 3375457))) (node (node (node (lf 73733) (lf 1032197) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 1695823) (lf 2039929)) (node (node (lf 1812127763) (lf 11274879016) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328720) (lf 122610379350219) (lf 3227907)) (node (lf 4093878299) (lf 136901614280857) (lf 16040927431) (lf 3375413)) (node (lf 55528894275619) (lf 1597507) (lf 139104127639725) (lf 3342701))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 16040714439) (lf 8389615723)) (node (node (lf 10268876947) (lf 12080627764) (lf 10268876947) (lf 10268876947)) (lf 12282388643) (lf 12839492372788972978204) (lf 3293453)) (node (lf 1302559) (lf 499741) (lf 136904835899561) (lf 3375425)) (node (lf 125906229502117) (lf 11953832472922519257092) (lf 62129856929871) (lf 3375481))) (node (node (node (lf 1679533) (lf 12080783412) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 14832836757) (lf 1711436586065690684)) (node (node (lf 12282175639) (lf 125358956118106) (lf 12282175639) (lf 12282175639)) (lf 828761849185206420) (lf 69825364451359) (lf 3408153)) (node (lf 14966579351) (lf 103915929829532) (lf 1126030764565946570) (lf 3490121)) (node (lf 11745419427) (lf 1477224663142137864) (lf 1080995317913600174) (lf 3359103)))) (node (node (node (node (lf 9518817198302440767492) (lf 589829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521225897) (lf 6241755205) (lf 974931)) (node (node (lf 270353) (lf 98966247473176) (lf 270353) (lf 270353)) (lf 1450033) (lf 1794139) (lf 14093884496544902529086)) (node (node (lf 6107160603) (lf 16912466044) (lf 6107160603) (lf 6107160603)) (lf 855785096552530070) (lf 1603340847750594628) (lf 3457321)) (node (lf 3422871587) (lf 69823216672799) (lf 68726792429645) (lf 3490145))) (node (node (node (lf 1122437) (lf 1105937) (lf 1122437) (lf 1122437)) (lf 128654404575394) (lf 6375989319) (lf 25233924214)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 999920078253801626) (lf 3350935)) (node (lf 6241394717) (lf 1116994424628641944) (lf 15973810342) (lf 3506485)) (node (lf 55528894341157) (lf 5570617411) (lf 139104396091597) (lf 3342703))) (node (node (node (lf 756683911430455428) (lf 16107233392) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992683) (lf 5436465225) (lf 8523833435)) (node (node (lf 10537345173) (lf 128655075131446) (lf 10537345173) (lf 10537345173)) (lf 1387141674136125476) (lf 139103053766861) (lf 3244303)) (node (lf 2080595991) (lf 8389107765) (lf 61030211084363) (lf 3506497)) (node (lf 8412526040113757855876) (lf 15369609413) (lf 69826438324303) (lf 3473785))) (node (node (node (lf 647185) (lf 1187912) (lf 647185) (lf 647185)) (lf 7449468971) (lf 120960776175764) (lf 141304224768237)) (node (node (lf 12282224791) (lf 138553095848026) (lf 12282224791) (lf 12282224791)) (lf 34638307581975) (lf 6376104017) (lf 3522841)) (node (lf 2214846493) (lf 1564735) (lf 1126030764498567338) (lf 3440973)) (node (lf 1384489) (lf 58829979607107) (lf 62129856716849) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 15301640197) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 13758980293) (lf 811059)) (node (node (lf 1319057) (lf 125354526933016) (lf 1319057) (lf 1319057)) (lf 3288703017) (lf 51133398278171) (lf 141304224751857)) (node (lf 120407194837147) (lf 101717107974313) (lf 130307766132933) (lf 3244331)) (node (lf 12013838499) (lf 105015575691422) (lf 132507057873125) (lf 3391845))) (node (node (node (lf 73735) (lf 11274616839) (lf 73735) (lf 73735)) (lf 3020251173) (lf 14027448523) (lf 141303956054201)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (lf 450611) (lf 1810525) (lf 3514795)) (node (lf 10537361557) (lf 11585104751533025017898) (lf 16175145189) (lf 3424567)) (node (lf 99517145063587) (lf 13356277955) (lf 9298240007368016167116) (lf 3457393))) (node (node (node (lf 368669) (lf 16912539772) (lf 368669) (lf 368669)) (lf 15906250925) (lf 7583965261) (lf 1007707)) (node (node (lf 1237015) (lf 12214845494) (lf 1237015) (lf 1237015)) (lf 101716973740197) (lf 1135028616763637916) (lf 3178773)) (node (lf 6375596055) (lf 4094074909) (lf 61030076801067) (lf 3178821)) (node (lf 10846892702916925472774) (lf 1468216364241534982) (lf 13503584176538449985582) (lf 3219847))) (node (node (node (lf 1302673) (lf 15302008932) (lf 1302673) (lf 1302673)) (lf 91277957943850287122169894) (lf 14967054535) (lf 141304224653533)) (node (node (lf 1261021641035644936) (lf 136354743648356) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11437512780695877238806) (lf 193520355475536) (lf 3277083)) (node (lf 2214830105) (lf 1040447) (lf 62129722712141) (lf 3162451)) (node (lf 10920688686960707141640) (lf 129206509461699) (lf 1657386792661942320) (lf 139269)))) (node (node (node (node (lf 1597587) (lf 16643981317) (lf 1597587) (lf 1597587)) (lf 7181033515) (lf 15906513101) (lf 2048178)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 104576584825608357357961290) (lf 3162371)) (node (lf 119857371906203) (lf 136901614297257) (lf 129757943210148) (lf 3440943)) (node (lf 801734203301724323) (lf 175926021685296) (lf 139104127639781) (lf 3539301))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 4094042157) (lf 13893198023) (lf 140754200232120)) (node (node (lf 29139004497941) (lf 128654940913716) (lf 29139004497941) (lf 29139004497941)) (lf 417811) (lf 68725718605901) (lf 3178765)) (node (lf 14832378013) (lf 11585104751532353863706) (lf 16175145129) (lf 3440955)) (node (lf 125906229436579) (lf 1613893) (lf 9298226494919463764140) (lf 3359091))) (node (node (node (lf 1417361) (lf 10201735192) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 6107586627) (lf 138555311341786)) (node (node (lf 10256632915856606773254) (lf 16107044936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 101716973625493) (lf 6376087583) (lf 3162391)) (node (lf 10671579287) (lf 68723570810925) (lf 109412288167125515646877738) (lf 3342663)) (node (lf 11342766243) (lf 1477224663142154308) (lf 16175194319) (lf 3441021))) (node (node (node (lf 1433735) (lf 16107315312) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 14899937478) (lf 1153060609606910140)) (node (node (lf 101715631349909) (lf 136355146301546) (lf 101715631349909) (lf 101715631349909)) (lf 101717107957911) (lf 193520221159456) (lf 3309861)) (node (lf 88521290514576) (lf 8523341871) (lf 59930565189677) (lf 3490139)) (node (lf 1333091880732508168) (lf 1053955576194228418) (lf 9445818464107210014928) (lf 10200743941))))) (node (node (node (node (node (lf 548871) (lf 12080685108) (lf 548871) (lf 548871)) (lf 128105521160359) (lf 5436448837) (lf 9445818463007429755056)) (node (node (lf 927837191354318982) (lf 1032209) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 1777817) (lf 69826975227967)) (node (node (lf 7969822190145161560200) (lf 16107159664) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100617327796375) (lf 1876069) (lf 3375401)) (node (lf 3422855203) (lf 8523341871) (lf 62129722662957) (lf 3408225))) (node (node (node (lf 172037) (lf 1089662) (lf 172037) (lf 172037)) (lf 129204361715875) (lf 6376005711) (lf 25233924214)) (node (node (lf 5570224147) (lf 119858042454056) (lf 5570224147) (lf 5570224147)) (lf 1080961229026295952) (lf 138003676373211) (lf 3252619)) (node (lf 6241361947) (lf 136901614182553) (lf 15637995687) (lf 3391797)) (node (lf 29140078370853) (lf 4765294659) (lf 139104396091621) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307651620) (lf 16040845519) (lf 8389615707)) (node (node (lf 99516339626131) (lf 12214403126) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 14832853197) (lf 3326221)) (node (lf 2214846491) (lf 1024061) (lf 136905372803241) (lf 3408193)) (node (lf 6641602578041397330052) (lf 11953940561512599404548) (lf 62129856929839) (lf 3408249))) (node (node (node (lf 918828892453732484) (lf 12214255633) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 14564237461) (lf 1711436586065559612)) (node (node (lf 100615985488019) (lf 128657491050586) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 14967070927) (lf 3424537)) (node (lf 14966841503) (lf 138551150149804) (lf 1126030764565946538) (lf 3539273)) (node (lf 12282290339) (lf 1663051) (lf 1974385) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 1089608) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 7315628109) (lf 974899)) (node (node (lf 401425) (lf 100065759117336) (lf 401425) (lf 401425)) (lf 3288719401) (lf 52233044189267) (lf 14093884496544902398014)) (node (lf 6107127827) (lf 828762948696850582) (lf 1603340847750594596) (lf 3506473)) (node (lf 87650737709102135901454371) (lf 12819284142) (lf 68726792429613) (lf 3514795))) (node (node (node (lf 1220741) (lf 1187975) (lf 1220741) (lf 1220741)) (lf 128654538793122) (lf 7449731143) (lf 3080313)) (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (lf 434227) (lf 1126021967399051418) (lf 3416479)) (node (lf 4093878293) (lf 1116994424494424216) (lf 15570878630) (lf 3522869)) (node (lf 88253503491431971867082756) (lf 6644359235) (lf 139104396091565) (lf 3375473))) (node (node (node (lf 237585) (lf 16643981319) (lf 237585) (lf 237585)) (lf 15906218155) (lf 7583965263) (lf 1040507)) (node (node (lf 12147957909) (lf 131953610063926) (lf 12147957909) (lf 12147957909)) (lf 1387141674136125460) (lf 139103053766813) (lf 3260687)) (node (lf 4228112411) (lf 8389107757) (lf 61030211084331) (lf 3522881)) (node (lf 1368103) (lf 1026932878448541828) (lf 69826438324271) (lf 3506553))) (node (node (node (lf 385055) (lf 14630469649) (lf 385055) (lf 385055)) (lf 4228243495) (lf 14765719700) (lf 141304224768221)) (node (node (lf 6715326495144419672198) (lf 14630764634) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579116744491030) (lf 6376103969) (lf 3162395)) (node (lf 2214846489) (lf 516151) (lf 1941613) (lf 3490125)) (node (lf 26940786663461) (lf 12175256455500821782594) (lf 1657386792662171728) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 15704342533) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 14832738507) (lf 679987)) (node (node (lf 1450129) (lf 128653061865496) (lf 1450129) (lf 1450129)) (lf 62125695672361) (lf 51133398212635) (lf 17249042680)) (node (lf 120407060603027) (lf 101717107974297) (lf 128108474179749) (lf 3260715)) (node (lf 11476983971) (lf 4228259873) (lf 139104396091627) (lf 3424613))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (lf 4094009387) (lf 14027448519) (lf 136904835801273)) (node (node (lf 801725406134829203) (lf 12080185396) (lf 801725406134829203) (lf 801725406134829203)) (lf 3691405347) (lf 6241869901) (lf 3547567)) (node (lf 12684861595) (lf 11585104751533025017882) (lf 16712016101) (lf 3506487)) (node (lf 125905424130211) (lf 13624713411) (lf 9298240007368016167084) (lf 3482023))) (node (node (node (lf 630829) (lf 1032199) (lf 630829) (lf 630829)) (lf 12684992677) (lf 7583965257) (lf 16980599019)) (node (node (lf 30238247673875) (lf 14630469704) (lf 30238247673875) (lf 30238247673875)) (lf 103915996995733) (lf 1826911) (lf 3195157)) (node (lf 6375858207) (lf 8389107765) (lf 61030076604459) (lf 3227973)) (node (lf 10846928735012546469894) (lf 1630403) (lf 16175194347) (lf 3375485))) (node (node (node (lf 1433745) (lf 15704342545) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 14967054487) (lf 141304224522429)) (node (node (lf 1261025489527685128) (lf 138553766936676) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11437512784544503480342) (lf 193520355475488) (lf 3391779)) (node (lf 2214830105) (lf 4228309039) (lf 62129722712109) (lf 3227987)) (node (lf 1333091880732508196) (lf 129207314800843) (lf 1657386792527724592) (lf 1187845)))) (node (node (node (node (lf 1597603) (lf 16644087928) (lf 1597603) (lf 1597603)) (lf 7181000739) (lf 14832738501) (lf 8523817079)) (node (node (lf 1812111379) (lf 10201579544) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 104576584825608357357961242) (lf 3187075)) (node (lf 1286173) (lf 136901614297241) (lf 127558718357668) (lf 3178801)) (node (lf 1351717) (lf 175926021685280) (lf 130307900350669) (lf 3391851))) (node (node (node (lf 1237127) (lf 589831) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 14966972619) (lf 136904768684216)) (node (node (lf 10182728842672787832836) (lf 131953475846196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282405043) (lf 68725718605853) (lf 3195149)) (node (lf 12684861589) (lf 1548349) (lf 16712016041) (lf 3506491)) (node (lf 99517413531813) (lf 55530236715075) (lf 9298240007367613317292) (lf 3391859))) (node (node (node (lf 1679505) (lf 11274616849) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 6107586579) (lf 2072701)) (node (node (lf 10268893331) (lf 16643981384) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 8523604047) (lf 3211543)) (node (lf 12819095707) (lf 68723570810909) (lf 109412288176132714901618730) (lf 3408201)) (node (lf 100617059377319) (lf 12101424440460528091144) (lf 16175194287) (lf 3473789))) (node (node (node (lf 1695879) (lf 16643981329) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 14899937430) (lf 1153060609606779068)) (node (node (lf 119307817394325) (lf 138554169589866) (lf 119307817394325) (lf 119307817394325)) (lf 105015777091751) (lf 7181475939) (lf 3162407)) (node (lf 88521156264080) (lf 8523341855) (lf 68726792478797) (lf 3277149)) (node (lf 1333091880732491784) (lf 1053962173398221003) (lf 9445818464107210014896) (lf 10201636888))))) (node (node (node (node (node (lf 286739) (lf 12214255621) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 6241787981) (lf 1007735)) (node (node (lf 1187857) (lf 1187966) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 16711884953) (lf 69826438225983)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 59930162520101) (lf 3408169)) (node (lf 6644080675) (lf 8523341855) (lf 68727060930637) (lf 3440993))) (node (node (node (lf 303109) (lf 139271) (lf 303109) (lf 303109)) (lf 95669055742114) (lf 7449747535) (lf 25233924214)) (node (node (lf 5570256915) (lf 125355600674856) (lf 5570256915) (lf 5570256915)) (lf 1080961228892078224) (lf 138003676356763) (lf 3260675)) (node (lf 2214830101) (lf 833265998702641304) (lf 16040648871) (lf 3424565)) (node (lf 55528357437477) (lf 5033730115) (lf 132507057823949) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 15704342535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686315) (lf 1712209) (lf 1024123)) (node (node (lf 10537312403) (lf 119858981978166) (lf 10537312403) (lf 10537312403)) (lf 819754100241744018) (lf 16980353243) (lf 3162383)) (node (lf 4228128799) (lf 4094074925) (lf 1117024664621449384) (lf 3440961)) (node (lf 8412490009117514285188) (lf 13758931139) (lf 69826572574799) (lf 3424633))) (node (node (node (lf 253969) (lf 12215001142) (lf 253969) (lf 253969)) (lf 3154468903) (lf 14832672917) (lf 14020088513050138345532)) (node (node (lf 10671546515) (lf 131956025983066) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 14967070879) (lf 3473689)) (node (lf 8191210140627843104918) (lf 138551150149788) (lf 1071986469458493610) (lf 3162443)) (node (lf 12282355879) (lf 58829979623499) (lf 62129856946257) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 14630469637) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 100344827939109294114947140) (lf 1007715)) (node (node (lf 663569) (lf 10201137176) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 52233044189259) (lf 14093884496544365527102)) (node (lf 10404368998033204142098) (lf 855785096552431766) (lf 1603336999258325028) (lf 3522857)) (node (lf 11208532131) (lf 12819284126) (lf 110016382146554406048989228) (lf 3539297))) (node (node (node (lf 1351813) (lf 10200743943) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 7449862223) (lf 141303956185305)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 1126020867820175514) (lf 3449251)) (node (lf 6241361941) (lf 4093992987) (lf 130857454583974) (lf 3359031)) (node (lf 88255274378863047984037892) (lf 6644392003) (lf 139104127590605) (lf 3408241))) (node (node (node (lf 368657) (lf 16644104312) (lf 368657) (lf 368657)) (lf 11879686309) (lf 5436448841) (lf 8255266907)) (node (node (lf 12147990677) (lf 136351656640566) (lf 12147990677) (lf 12147990677)) (lf 1387137825643986964) (lf 16980353229) (lf 3293455)) (node (lf 6375596059) (lf 8389107741) (lf 59930565173291) (lf 3547567)) (node (lf 30239321546787) (lf 1630279) (lf 13503521126143666798638) (lf 3539321))) (node (node (node (lf 647199) (lf 14630920282) (lf 647199) (lf 647199)) (lf 7449468967) (lf 14497120404) (lf 141304224768189)) (node (node (lf 1253401) (lf 128658162139236) (lf 1253401) (lf 1253401)) (lf 11437512784544503578662) (lf 6376005665) (lf 3195163)) (node (lf 2214846489) (lf 516143) (lf 62129722712165) (lf 3408207)) (node (lf 26940786663433) (lf 113813212455107) (lf 1657386792662171696) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 16107044869) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 15906480331) (lf 13651140118577370775602)) (node (node (lf 1712273) (lf 131951596797976) (lf 1712273) (lf 1712273)) (lf 7583703085) (lf 52232909905947) (lf 17249042672)) (node (lf 120407194820755) (lf 136901614297269) (lf 130307497435301) (lf 3309867)) (node (lf 12013854883) (lf 4094042145) (lf 132507057873101) (lf 3457381))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (lf 7315234859) (lf 14966989007) (lf 140754200363224)) (node (node (lf 1220629) (lf 119858847760436) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 8389369947) (lf 3383707)) (node (lf 14832345243) (lf 11585104751533024952346) (lf 15638241449) (lf 3359035)) (node (lf 99517413499043) (lf 13624729795) (lf 8855504637150434525356) (lf 3506545))) (node (node (node (lf 9887797121271134814212) (lf 1106046) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 101553901283135817486237712) (lf 16980599003)) (node (node (lf 30238650343447) (lf 15301640264) (lf 30238650343447) (lf 30238650343447)) (lf 99517816152213) (lf 6376087631) (lf 3227925)) (node (lf 10805829783) (lf 8389107757) (lf 109412288176133265261609034) (lf 3342661)) (node (lf 10846928735012479320070) (lf 1695943) (lf 132507192090831) (lf 3391869))) (node (node (node (lf 1695889) (lf 15704662122) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 14564253847) (lf 139104127525053)) (node (node (lf 1261025489527668744) (lf 15301853284) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 93696104730988573316399126) (lf 1585318752055590944) (lf 3178789)) (node (lf 270365) (lf 4228309023) (lf 68726792478821) (lf 3359067)) (node (lf 10920688686960707141640) (lf 129207314768067) (lf 141303419363565) (lf 1089553)))) (node (node (node (node (lf 873787397950718084) (lf 16912449541) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 15906480325) (lf 8121147447)) (node (node (lf 3422724115) (lf 98967321215016) (lf 3422724115) (lf 3422724115)) (lf 132503030833321) (lf 104576584825608357357895706) (lf 3195139)) (node (lf 2214830107) (lf 101716973658265) (lf 129757741613220) (lf 3211569)) (node (lf 29139809902627) (lf 175926021586976) (lf 130307900350637) (lf 3457387))) (node (node (node (lf 1368199) (lf 1105992) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 16040714443) (lf 2056315)) (node (node (lf 10182836931262867980292) (lf 136351522422836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148170915) (lf 8389369933) (lf 3244301)) (node (lf 14832345237) (lf 499765) (lf 136905372803301) (lf 3522875)) (node (lf 125905692598437) (lf 55530505150531) (lf 1957999) (lf 3424627))) (node (node (node (lf 1417373) (lf 11275477032) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 1522266157645053970) (lf 68726792364093)) (node (node (lf 100615985504407) (lf 16912449608) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 8523603999) (lf 3227927)) (node (lf 14966579355) (lf 139100905971885) (lf 131407546245323) (lf 3424585)) (node (lf 11745435815) (lf 1477220814650114056) (lf 16040943823) (lf 3506557))) (node (node (node (lf 1433759) (lf 16644186232) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 14497136790) (lf 1139548160517701820)) (node (node (lf 7969714099905612644488) (lf 15704506474) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 6778806339) (lf 3211559)) (node (lf 1335331) (lf 4228309039) (lf 68726792478765) (lf 3342685)) (node (lf 97318121824421) (lf 1679437) (lf 8892402629997261095088) (lf 11274616837))))) (node (node (node (node (node (lf 548899) (lf 12214902838) (lf 548899) (lf 548899)) (lf 128105521160357) (lf 7315529805) (lf 974947)) (node (node (lf 139273) (lf 92369177608216) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 16711884953) (lf 14093884496544902529118)) (node (node (lf 6107144219) (lf 16644030584) (lf 6107144219) (lf 6107144219)) (lf 855785096552530086) (lf 59930162274341) (lf 3424553)) (node (lf 2886000675) (lf 69823216672815) (lf 68727060930605) (lf 3473761))) (node (node (node (lf 565253) (lf 1187847) (lf 565253) (lf 565253)) (lf 128654538801323) (lf 6375989323) (lf 25233924214)) (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 1126021967399051466) (lf 3326211)) (node (lf 4093911069) (lf 1116994424628740264) (lf 15973810374) (lf 3473717)) (node (lf 55528894308389) (lf 5570601027) (lf 132507057823917) (lf 3309935))) (node (node (node (lf 684626317392527492) (lf 16107044871) (lf 684626317392527492) (lf 684626317392527492)) (lf 11611234469) (lf 5436465229) (lf 8523833451)) (node (node (lf 12147925139) (lf 125356540198966) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 14832853149) (lf 3211535)) (node (lf 6375612447) (lf 4094074909) (lf 1925227) (lf 3473729)) (node (lf 8412526040113556504708) (lf 15369543875) (lf 69826572574767) (lf 3449251))) (node (node (node (lf 385041) (lf 589841) (lf 385041) (lf 385041)) (lf 4228243499) (lf 14765719748) (lf 1711436585126035516)) (node (node (lf 12282159251) (lf 136354072559706) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 122610177917086) (lf 3490073)) (node (lf 1318945) (lf 138551150084252) (lf 1126029664986939562) (lf 3195211)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 62129856946225) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 14630821978) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 14027432139) (lf 1007667)) (node (node (lf 1187977) (lf 119856968712216) (lf 1187977) (lf 1187977)) (lf 7583703087) (lf 51133398278219) (lf 14093884494345342271550)) (node (lf 87421711769747) (lf 855784546461073558) (lf 1603340847750348836) (lf 3162411)) (node (lf 11476967587) (lf 12819218590) (lf 110016824881924623227781164) (lf 3375461))) (node (node (node (lf 1613957) (lf 10201653272) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 100949364644900102929465414) (lf 141303956185273)) (node (node (lf 12013723795) (lf 11275321384) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 1126021967331803290) (lf 3482023)) (node (lf 6241624093) (lf 3422904347) (lf 15973531814) (lf 3408183)) (node (lf 95119098552483) (lf 97322144410151951708749891) (lf 139104127590573) (lf 3441009))) (node (node (node (lf 630801) (lf 16912449543) (lf 630801) (lf 630801)) (lf 12685025453) (lf 62127843418185) (lf 1007723)) (node (node (lf 6641530511650192507012) (lf 138550679928886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 16980353181) (lf 3326223)) (node (lf 4228112407) (lf 4094074925) (lf 59930564976683) (lf 3424579)) (node (lf 30239724216359) (lf 43435608825923) (lf 13503584177088541343790) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 15301640209) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 14765555860) (lf 139105067180221)) (node (node (lf 1261025489527685140) (lf 131956697071716) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11437512784544503578646) (lf 6241787937) (lf 3244315)) (node (lf 270367) (lf 516127) (lf 68727060930667) (lf 3211601)) (node (lf 26940786647049) (lf 129207314784459) (lf 13577312605488510795824) (lf 1105925)))) (node (node (node (node (lf 1335443) (lf 16107217008) (lf 1335443) (lf 1335443)) (lf 7181017131) (lf 14027432133) (lf 2056371)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (lf 7583703081) (lf 50033349713947) (lf 17249009904)) (node (lf 86871888846994) (lf 101717107875993) (lf 129757943210180) (lf 3457325)) (node (lf 12013887651) (lf 1441185969645944864) (lf 132507057873069) (lf 3506533))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 3288703013) (lf 16040730831) (lf 140754200363192)) (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 417827) (lf 6241869853) (lf 3178761)) (node (lf 10805813397) (lf 11585104750432842235930) (lf 16712081641) (lf 3391803)) (node (lf 125905692565667) (lf 111063963566275) (lf 9298240007368015970476) (lf 3539313))) (node (node (node (lf 1286289) (lf 10200743953) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 114912791199888) (lf 16846250203)) (node (node (lf 10256524826167014998022) (lf 15704342600) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916265447573) (lf 8523604059) (lf 3277077)) (node (lf 14966595743) (lf 8389107741) (lf 109412288176133265261609002) (lf 3227975)) (node (lf 100616656707747) (lf 44535120453641) (lf 132507192090799) (lf 3416479))) (node (node (node (lf 1302663) (lf 16107044881) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 14966907031) (lf 1153060609606910172)) (node (node (lf 101715094462613) (lf 131957099724906) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091763) (lf 193520355377184) (lf 3227941)) (node (lf 270361) (lf 8523341879) (lf 59930565189709) (lf 3391835)) (node (lf 1333088032240467976) (lf 981897982156300482) (lf 141303419347177) (lf 1187973)))) (node (node (node (node (lf 1089541) (lf 16912523388) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 15906611405) (lf 8523800631)) (node (node (lf 5570207763) (lf 100066832859176) (lf 5570207763) (lf 5570207763)) (lf 797232803100295312) (lf 104576584825607806998102042) (lf 3219847)) (node (lf 1946378261) (lf 136901614280873) (lf 1062977070777794724) (lf 3309873)) (node (lf 55528088969251) (lf 175925887369248) (lf 139104127639757) (lf 3309933))) (node (node (node (lf 1630343) (lf 14630469639) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 14966972615) (lf 8523849851)) (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 8389369885) (lf 3260685)) (node (lf 14832607389) (lf 499757) (lf 132506789388457) (lf 3350935)) (node (lf 125906229469349) (lf 55530505183301) (lf 69826572574827) (lf 3252619))) (node (node (node (lf 1679517) (lf 12080021521) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 14832836805) (lf 1711436586065690716)) (node (node (lf 10671562903) (lf 1032264) (lf 10671562903) (lf 10671562903)) (lf 846777897163571348) (lf 69825364451407) (lf 3375385)) (node (lf 12819095703) (lf 139100905971869) (lf 131407411765419) (lf 3457353)) (node (lf 12282306727) (lf 1477224663142154248) (lf 16040943791) (lf 3539325))) (node (node (node (lf 1695903) (lf 16912449553) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 14899789974) (lf 1153060608667254972)) (node (node (lf 7969822186296669536392) (lf 136355548954736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 6778806307) (lf 3227943)) (node (lf 2617548835) (lf 4228309023) (lf 68727060930661) (lf 3318163)) (node (lf 101716168335525) (lf 5167996997) (lf 9445818464107209818288) (lf 11275378728))))))
set_option maxRecDepth 524288 in
private def p2472860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77c44288650c3a189c3e086b50e5a26b252dc4fb0ada142215ac4fb0a7214242b68878812f066c43a8093011e0ee42838a5b10f20ad443281df04160c4418b88690c5621841dd87c50f96068435686b10f0a1ebc373809694c70da4187409790b2209c3f9808500ae1fdc22981770be617ac27c84f7051e1704258846f016a033c077809702a2247a15ac50703d2209c3f9861d0c461f1435687af14c621a41dd84530bd6120c15a85c310b205fc0e880d300121bf434ec7d10d390ad630e86230f8a1ab43d787c10d6a1cb428383bb08a617ac24185c10b8621641b582b494c7187431187cb0d621b9c3e286ad0f5e1f0435a872d14c60ac41784a638a0e07a441387f3010a05fc43483bf08a617cc2f58483046e098c42c81d10df61a6c35c86f500aa06ac530c0b902e603ba52ec1750d771aec0374a5b8336024c0478539041a077c432862b0c3a1f0435a872d0fc221d444281cb012a024c52d8a5d0b7a17f43008a5f8cd20ddc17682a70c312976323892494b721d43238503012a024c02d80590b7217f42de892494b308f411b839e94af0aa41774a5582de0dd41ce4213863e084a529c0b90595294619e839a856b209c3f9808505da0bcc0c182b501aa247a527c2ab067a0b22526c36b05d9292e35c8054923324643e2492d8d3624b2524c3530cc51e9e28489190f25173603785cd0d9a1dfc3d34a47842e086c24d8499020e042c1f483e5125129164b9850a94870dc43464765834e0b321b2c7cf0ec90d8e1b2805d06c5290633d8679099e270a108c1df042128fe20c84170a2d28f62ed81e10a5128ee49d83f6944b0f545124a39822212a251bc3d3146a149c23f85db0bb203a40414a3580360f4c293852b0bb6079a519c5db0c0128c602180f4945f195448384d711cd132626584c8945b186c3114a2b890611f2514c0d113c525e64bc8804944f19244f9475f8f661d7a512c5d90a4d288e4bd868694431f043124a1f839614ba50ec2630739286e0e5852894330c8431c4a1783960c2a50ac96f0fa5284e242863a92bb145c33884668e0f206438388010d5e1fe40688485004e008423e83cd10120f744ae875a93e7187c367470790421abc3fc8321090a18ec0688707100a27cc4a7470786ee1abc3fc848501a21fcc3f780250042007c29d87fd0a6e205414b81fb0e0e1ab43a2839d0092059c0804a118e46283e35589e18f8618aa4bcc0250046187415489788d5f1abc4f08818884b108c21246cf87021a2a354c06f0d521b3a2f4c68f073a17a427b4a0d86920cca505c45309ed28264fa8686940f0af430c49c7938e0f82502c4ef07c1280e32b86188d5f12043574a01852e07ea4ffc3150c751abe0688023004211f41e688090d5e27f60bb80f48d5f009c01086e50d5e1d7c1ee49fb8b4a018a4fcc7cd03ee1c36359870c93ef1f1c38349f592de1e3a4f9c52308f927c64f5866293df14ec4ba49ed89b61a3a4e1c5a9138527ae48b872493d3077c29449e78a1a27964e2870493c305dc4f049e383be25da4f0c023004203d44efc6e70d621f2c31549dd92de1e024edc0250046008407a89d9859e275e4e486e093ab0a0404149d38d5a1e124e8c6ab0e860e6a4e7c5370c69273618a8638939727243a14425884a1a1a4e4c7d70e4526a64d48720938f1d6c4e2c7d70f21270e2d580628e07168438149c18f9626fe3c586e6937b1cb43f1874093771ab43e246eb8f9e1baa4dcc7c50f8e1d124dbc6ad0f8a18924dac61d0c4d26ce345842d0d1126c61b5839a935f187c4d6c37713051b1e037810d0d8e1bb63e886ec87db0fb41db49ab8c4e25c434549a98d6a1f8434549a785b614724d2c3c900c5268e15d8315061126861a186628e131abc384499f878a119a4cec5af00c5266e1e9847e93331f0c4cbc7d70fa92656299852692bb1aac391895c9327120431d493d927a1f824c8c481131f14cc31d498d8b421c824c5c6550955262626b868a930f134c23d49858e0a07da4c1c2b105d925964b287089303139423f497f8e5a1ad43e0862a92fb16f4294472b8d661caa4bdc9710c4d25e631487c30fae1c8c166497785760c441854975863e18ea4b9c7950e4d25c63e0896f8fc61f824b6c50d127218a24b5c7c512d31f1c3d74967896a198a4b2c7b30f91258e16189618582007237fc7bf0dfd257e19887358d6a1cd24aec2ab12b7009401182cc92b31d8438549578902255629986348ec31ac43b049538ebe1abc3e4862a8eaf1efc3ab49518c5224de49b8722929f0aec18a830a8e271e94389494d85560d24164494b827e1344209841f0acd24ee209893a9293120423d49478a36146420e85a700c524fe220893e928b13ec2b685569287174c2b449418c361a2249fc285010524f63f187029277105433b49398f2224de3eb87c2923f247c0044935816a0b323cac6af0f2924ce35587230595132626480629263066c0cc46bb8d8e1a7e02a869f0d7524be0ee8286925b1a64004492b87ea159a494c00900aa1a643e786b8924f1f042d0c7e30e59167e2d0859f00c5249630f83810d11248e2bf892186a6198248fc06f0d3a1f44363491d8d8e01ba48dc105016a02ca48cc65f122f1ab43ec491587661582489c0e108f924460ef852a921f06e415f82d5003a0f1c236490d819611b2485c02b015204c408b807100c5) (q (ReplayFast.packedGroup 6 0x21d427d89cf10f215b42df886908a617ac3d687ab0fae1f8c3bb879b0fc2155c3438609148d1d2e58b896115da12c43a589cf10f12c6e06889488e9721b426b864916360cec3a5886506ee27cc3f087e30e8218e41cd839902ee0a5c42c832310b91d2e31c831b0632216442e8177052e0e7c3a5874d0f1a13ca58dc86d09ae192433c856b06e218d429d886910ba0a5c53287ab0f621f8c3d987e10e8e27cc1ce886502ee2b1c42c4961962e243c4388aed0d56015c3fb805b0cd619c4348888510f225244b0847907a60f2c23680a701ee2b1418a80ce92c31fdc415894906e211e431d8b1b0c3e21941e980e712c12c6e43684d70c9201d402d868b0fd21ecc3d883d30a4214ec43483f70ac2217443a82970ada299258cc095012615ac2ba85fd0ba621d258bc05700b6134258ac1d90a512c4e56c8b11933218aa487c05700b6243c2684b0d95ea2b6a57ec7d70faa2b62575c5330a51243e57e890f10f214c4557490f921e178c34b890f10fa2bf443684b1161a2bac43c8869110a135c5544b0f8b7e2b5c5464aeb812a024c5754b0d8c362212487c533121d2c2e3f485f116071ecc3d8490f95fa2bb402c87f7105618ec31a866b0ce214a428c861903fe065448781c29603114c1ec4afd95da01cc02c807500b62bf4581887d16162c3432985330a2e146458083c707ee08942b34b0d80e601d42f04b0b8ce22552584c453160f17ac582cabf0f5d2c0e57e88790b7a21b4442861b0c9212c426b86870fc21f8c3c08aa510d12c0603a805b0036063c1fb856695fb174c57e4aff8b46025404986910a7a180a57ec5a30b7a21b404a809310ea19342988603110a1a4443e861b09ae288a57dc1bf0a6a146a57cc3710d112bde2b68a7e8d931b2403749199232188a57ac9990c452bce298851695db21b42418aed0e592bc6229817709f12bb644288590c36135c5764aef89621e145534aed89622a624eec9dd09e52bae2d185fe95d305dc56084f28f131e2c3c44ae78c8215bc32f4ae58ada142a571c0d105dd2b8628b8521076d2b7e048808f0642121c54f4add85c6066c2854adb8c8a292256cc64513412b16038882b01ee029c07546b58cc6069c3ef872b05911aae3558ac509a612c435a4ad78bd62b363f087e30f551ad64408865110a18fc4f987e10d6a1f4c4d04a9f8196040a356ca150cc51aae35586ad10fa2b3431246ab953e21e456288810d5a221431f8acd09a612c404a80930f821f0c35a86ab0fc21f54343865f0b7a15ac56ac6930bfd2b4e1e9847c953f1ab443e8acd09a612c455e46ad910a2b144408acd09a612c42408ac710b22a7c31d86390d2a18fc2a1885d10d2010c0bb84f30f021e0c3c286b50d561ab43f087d50dc61a2c33180f306d20d4c06889a310c12a7e4428ac5110218fc56684d309620c5443083530cc62a7c3e94acd958a221426984b10c0a186c30f887d10ca12044348ac710b2220456685370c760c54430817715a30d4c2798663159f265c3c14acd910221e422984f10f061aac3ea865f0afe21c4565c53315931a5431a4ac78122023c070831b02012b1603a8071098a139a4b0c9610c312b0e5528ac18f0a2afe35687c50c552af6554886895770aa41644ab9816a2aca358c6b10f112ade0708a2a956b0c9c065832895670ee42364ab1890a2862557c0950126180433885fc955b025404986910a6e1802555c64b0d0d2a363238a8c8d9f188c36787c095532a944e986228d9f1ad43f086ce954f05dc2794aa588a613c2551c37713e60bb4550c7e70e631f1c3984a2194422a7e35a87e1153b0dc43454a9b844a15a2358ca650d621ed254cc1770c4e13cc4e9c9d30f892a5e14b81f8952b0a5c2f64a938b7a17f2548c98d05dd2a3e049808f06320842546c5bf0d0d2a2e26284a6941313ec2b685bf1412142a544c31f0c6d2a1e0f1852e950b078c2954a838fc21ad43c7850a950305dc50547918c4e1f0c35587910a1529fe27d850a94fb19544368a7b86e2262253cc37114ef05dc1cd4a0f941e1e42359c6b30e9529d60bb8a3094e7114c4344917922e1e4a538c31505760b72537c4530bd529b614b8a6588a617ca04bc72d141e025a373c2ed03d60e6235cc5770d330efc28445b586d60bba04bc4830b6a120404b885d034e066c42c885d10fa21a431587c50f961ab435887450f0a1b9c34c83288d4712c41dc846e8d3719042ba86608d33010c43088270fe6021417382bb02ee03d407980b501320b8c19d839b073e053c14580d90db21b7434d86a30da21b2405e806f025a112427c45b5812e2174240887d034e21840cf81a50faa1e440cd887509f6209c3f980850b6a220432085750a120ee4241885910d2010c1df83bb14ca18ac32f866100aa1f2c258833b0d721ac423782dd0d361b9c05a82bb0d3203c443280d3001116d62da8a69890621622dac09710ba120443e81a710c2066c28185b5067629a405a817705c218ac15d87c510ca1ab41b58745073516d6039882b00b6016416e82e50c2e0af415d84610cf6079c33e85b50bea17dc2944a69867629a2535c2bd057e0072534c1770c561f143e586ad0d621d14373839f03de03d2533c5370d2218da532c4bf0cbd25a64b486e2812f025c396c48110f90ad617687310d5a1f9c34440978f22066c43a8093011e025c15a820d0396) (ReplayFast.packedGroup 6 0x237c40dc45300860f7a014c08f0051205e0148102901715bc2bf88ec900f11b409e846690070afc30c47fb81ce0c223dec017057e1ef23fbc64515b6197c2bf88b68feb0d24322857f0f8e27ac33047ef858a00ec01e830c8fc700fc01e852e8eff063c3bf47d786420c5444a88cb02ee26c23e8c889063622c23e7c5630a32065c3bf47c7834e25323dfc8c7063622423dec0c70f770b8416f825303891ee615587b3834e0b223d8c36b07311e961fa83b68497158412585688f1705dc1cf477f848e070a3bcc7b10be51dde1548b88803b205c00e4775900e1dfa3b9c81f0ef11dc640d87768edb208c3ba476b90161dca3b4c8030ee11d9e3fd876c8e7f203c3b540838fee1da201cc7f50ecd007e00f873e805300a401c40478052011a022c0870062011200ac0150105004e009808280230044041401d909200723bfc83900391de6428801c8eef213400e477590aa00723b9c83d00391dc641a801c8edb20bc00e476b908200723b4c82b00391d9e414801c80f301e400e407780ee007201fc03f003900f601e801c8e7f1fbc00e407b80f6007201dc03b0039015639f805480131cfc004406f8efe01ba35fc7a50d7d1a9e3d286a68d4b1e9435246cb8f7e1b2a350c7bf0d411bde3df86f68dbb1efc36e46d58f7e1b523a7c7d10ecd1b4e3e886d288bb1f3c22e470f8f9e1c3a37dc7cf0df51b663e786d88c2b1f1c30a43af8f8e0eba3a6c7d70f75062e3eb818a8e7b1f5c3bb47378fae1cda366c7e30d991c663f187748e2f1d3439e46e98e9a1ba2206c78b08191bce3c5877884871ecc12146158f7a1852366c7b90c2911763b8845c8d971dcc22e442f8eda10ba206c76b08191b0e3b4840c875f1d3c1d742718e3209c2121c7170485062e379818a80df1b3403746bf8d9601ba02ac6c300a91af635e80548d4f1afc02a40098d4e0022352c6a500111a863508008948f193c52347658c3e1d92504c64714112a8e30f8aa2946f005451b4a7d8c7a29f251ac01514692c7630d8b1c955f00545574b758c3e2dd25c6c64b14852d4e1608b5281af00cc06b429981160a6205dc023017502f601180bc924b192c49241ab804a06aa0d6c0250359036601980d883a300d40e841d3806a074a0eac03503a90f4601b83d08783009c1e043c3804e0f0a022c021008911560468454958f18fc4904a8f8c7e250220cc095083124fe2428ac6809314ec54740398072012222bc09508ad033e01580ce853f024c14f42a381260a8a152c093054905ee048817a808f00e402342a1807e24fa075c03b01d5079e01e81e68393024c150402d805a07220bcc09102f124ae32b892a879700bc1e541c7805a071a0e2c02d0389070e01681c2966b104459a4b8b8a8218ea5c4c611056606ac2854b878fce2bba5c2cacd0d1110de2fd84370c052e0e1f985dd0ac12e061d8852a8f3b1ecc3ce47d58faa189a5bfc1cb079a14aa5bec2c90e4b1f1c392479b8fae1e6a3eac7d50f8516562ca859700c51b16362806e96f70f7c1f083a307852de625f835b86b6198a5bbc26f04da0bb25bac38916e713743454b7181720d6c1654b6f825a0b2a360c0550efe1b025b6c64116d715bc3304b6989ee1ec63d887b30f0d2d9e31f86608d3b1a7400447538f7e1d4a5b2c26104be0bb25b1c0b505952d861e6852696bf2b342f64b5d8c8612d432f47d58fae1f543304b1d89ae2c725adc5ed0cc227ee4cb87ac8b6715ac2f945a78b4e27ea2d8c5b100c216ca5acc6570ac52d5e0ef830696ab0ac41c0833296a7078c1874b51898a19ec5a7c4ab094e095c099893b00c50e360af816312910e2e1c6807d07152d363ec8785097e198c09384f295af2b5c4924b4b82ee03ba5a4c627126e0b225a3c4cf099a018a5a2c05f00c20d825a1c163071d106620c84568f771eec30a49d5807a27525a0ca41167f00ac017846c93af275c1654b3d890211aa59dc15f08fd2ce600c801b15c52cde09984ac8d8b1f3c3624b3587660fe2599c02b0276270a598c02b005e11ba594c2ab05912c5e32085750cbd1e4e31f865e8e5b0a5c2f947238f8e1e4a371c7c70dc51aae39184c50d562c5c39649bd87020bba355c4b111022ca435589bd10ca2184154847b01a2221430f838105de1cbc597c7d70faa2b6a4decb1710fa1aac5948adf10b22214432838108f6034444088650c3e05dc1a182b1073626f41774b2d82ee0a5c1ce4b2185522c845244b2b85560b2a594cb1710fa12c4442888109022b1c42c8b2782ee2b641a1837113a327443ea4b2587be1f643aec7c70eb92c5e58f8b1696470254049856b0bfe180c2e9853110ea15d44384b218fb21cc41774b1f898a1c8a58bc8810c561f0c3eb87d509622b62577c6470d112bb60388057157b02c408b49638fee20ac4b149198c7e2462557c01907a603ac23f4a6b85761862487c5bd0bd51f163fb882b14d618623b2c2ef0c1e25023a5c2b10b691c8e258886d0e9621f43918879110a135c30d8abc8e47243c438874b10fa2c5c576886d0d561fdc02d88850c36135c23c847b07a60f2c23680b5163a188c2de87c30f8a2abc3eb87c70a721c8c577885d10b20384065886510c20aa43b24b1d8c92288a571c2c50c312586571847a8e971d2c44247e196061d1a3a5c961162e243c4388aed10da209c04287f30962192426b874b0ca6))) (q (q (ReplayFast.packedGroup 6 0xccc1cc8a770736026c08e828b01761b543644b4f8caa19ec5a78676978f026c5e34bfd8b3e19e25eec655098a19ec5ee8676966f1954262867b0cee095c5988b51166e16642d6806317f704cc09d84ad08de2fbe21d8b34966f1954262867b0cee095c5988b51166e04ec031893b095a02a441c4b3784ae1314598865508de10741e5806307662cda5eec257167a04ec1b04bb794f622d25dac5d30a4d2d062df892496370aac5ee4a09890a2552121c75f0dc9067e2698b1a8317090c5d38bfd0316227445b88bf116a135c0cf88b90ca60dc434587e90fda2c0c3598bef090218e450481770fa2273c45988bb052e1ec419d86790ad62992504c48110c20e741cd829706762d0445d419f89ae22740cf8bee8f7f116c350419f89ae120431c8c07033e301c5048bb4833f135c5db87e917520dc43f686b30fce1f940cf82b10fa205dc1ce82971769067e0cf873109f6217c41988010c2a2fe422d86a10f7e0e641cd81eb02ee0bb43e847bf8f361cf427d83410d7a15dc25983e50ab20cb424e418b97fa090c5d3818b0f7e2fec4708c0589ae2882587c6c90dba03623dfcba7161e238447884d709022a7431c87e70fda1c9439886b306e20cf453b839916521efc0f58982961f301415584d309ae239c2408639129203441b887b9067a1c844e485a10e860bbc53b88c50636223a367c0430d920f7c1f0875708bb0e8c1e8418b83160aac5fe8243174e229445184d706e20cf434587e70fca1fb4392873113761cdc3598333066229dc083810b110e120c22e862511551176443833d055618e418d839916520b2c44f823716ca068405d821d0e261b5a0c5cbfd04862e9c22e88a51146135c0c588ab0902273c45088a903a715b42298b0e8317135c41887fd10b61b3c1738b1d0c46302c2e586ff03a61f0c27d82ab0e9a2fe422d86a10342086c0c546cf8d9e227a605c4d7163a188c2e585c90f821b244b78bf1870a1a2a22ecbfd04860aac22e8bf109ae238447384fb034e120455c87ad139e234c472856d1813114c2df85ea980f120431a4c05974e26a25f8cba708ba26a44788481153a1fa458188d5139e23bc22985bf052e17c222ec2ab174e2fc426b88e1101a21ac27d81a70c4a1f0c4e289c90e9a142c28682c9059a027c2bb8579074e0d1c22e8a4a97fb090c5fe4c03808630060bb80f297fb230445788f517fa241c24086390f720cf44e4874317fe0a5c4e7890297ff1e2c3d8889b0636234255cc9c51392143455c82cc97fb23d44578bfb8c4a2f8e3e18bd393921ee2436c483101f038423d42438486255c5fd84d709ba136c45188b511d2239c407886d1476238c435883f101a140c46986270f861f244e48b030ebe2f8c5e988e497c7114c2df8be297f7090c4ab8ba71046241c442890911d6230451d84d509b223f415586270f861f244e48b030ebe2fe45fd890317a714c45e94bfb915e237c44188531042140c2298be30b861b1435487510eb20f441ec8297078615c45324bf98a0211643a64be3855617c42f58293051a15c4362875114962dec1a381ef0591090e4ab8be3120e242412188c097ef02d45fac33d05952fce0b686c50ea1090e4118885147623ac31287cb0f121f243af8b030f86272445788fd0486220c429882111be2f4c4818aa908a612c425b84b309ee2fcc1e6852b0a4e0a0c2de85e10be210842218293051a11e452584830d8a05b444d4bf391be114c1ec881f07722f66241846697a7168c28c83458336293a121c2ab1106208428185310c4a240c46f87c30f921f2c554845313921d7c3c484b1096e12cc5e984831136010c5ec875500aa0d140d18293042e15cc1214be392ae2f8c4828bf1974e28825f1cba717c62fbe51088bc97db292c5f5c4b317c92fa607080ce97cb11342784be3974e2f941b8868b0fce1fb439289bb0d66189419e8be30b462ca40cd851897cf146c28b8255038528fe51f845697cb2e9c1b8833d0d161f9c3f689bb0d6614c43128be391562f2c47f4bd397a611aa5f0c0e106112f7e53b889697bb0d140d182c897b707ec0fc817f03a92f6627884b316f528ee329859914762d1c33b4bd788b61164084891e97ab23dc22988d6947716bc329867904a6092428e85630ace0f1c21e8a3a97a7119c05a851105960cec33f4bd18772066c28d4bcf8d661fb25e6c53d0a312f2e14b839897930b2c1998a770736047404d8143178f043405d86d50ddd2f163f2868697870f1c1db4bc18866115a5dfc38507061aea5dec6a50dad2ea60d2833f0522085c5d44bbb890e2ee618d8638976f2a345dac53711752ece085892897631b5435e4baf88a60f7a5d6c08d011213da5d5c86d002a0044009873e975315e41214ba78c9619444754ba58dba1b225d1c9f30e9a1f92004c0090eb126a61b889a90f730cf43dc4ba18c962a725cfc46d076211f25cec4b511cd2e6e1b5834307312e66228844b0d752e5e4648575118d2e5602181fa972712d44754b918b4e018c1e4851c971f09fc14181989713078429749b18b2a158242ac0810876092e2b4824b0449214621f843b076d213601f803b08f9212625a88e2906b20d4420c8fd0aea23d241ec9f311962a34464483982ba045a41ac8fd105223d2417c5750a1120ae47e88f506861a6a414c4fb0a11202e40588f70aea23ba40fc89b115e) (ReplayFast.packedGroup 6 0x241c1a48adb12661c9c394875f137e256c44d848112bd053e0a7814501e5257e258846b08ce02d41dc88df008628124adc487177230fa499c4b10e270aac383c6af05951bbe0a58c5a87572bd41a4864515b62de433084b1097a25441a482ab136e1ce44418853104219145948b1b0596067435e86c1016a1b5438a846f0772189c46f87c30f921d7c37780bb18c2010c1ee83ab07521d32377c09b013e0cdc3a6826718d11b2e39287388d8f26ec51640038912062c322837100061ff442d82ab06921dbc363868b0fce1f9439289970e6e2ca41658adb06660cc41188181013612f435e86c10d4e1bdc38a86f1035a043434d806b04391b1e3b7883110b60aac1a484dd09b61b2c3ec87d30e4a1cd44b782cb06660cc4344809b0d8d1b2e26d84dd09a61dbc41887fd10b60aac1a48adb0cc212c425e84e90d96189c4558481167a119c23c80b507720f3416588a10e4e1d7c1ec46cb85561f0c3e089c90e6e25bc59483310d1208fc61940038c8a000a2a8c09b01751156009877080db233463588968007122415583490ede115400087d90fa61c9439a896f12b62ca458d82cb0f8e0ccc19886890d16067404d826909ba043437786f10daa1c4c05d821d0aa21854365800318f2255c43740018ede0aac1a48adb0cc212f44af80010d161f9c3f287eb0dc61c9439b878912b62ca416583330662067404d8bad0d3e1af4360806c80032b6c258862105560d244eb87070002218c2408b3d188202d449947078e0e256c5488804800313741a4866112be2b6c25e876f055631d43538001006620dc37882ef021a1cbc39b833293af2b6c27584d309620aac1a489db183e021c4368b3d1292215c05a80d113ae03ca60fcadb09d6137426983490cc2257c25e876f055631d43538001006600c4378886d021a20b419980f30dc61ce23b7c2ab0692307a22ac48905560d2463e84550fb21f4c39289bb0e6a25bc4ad8b2916360b2c19983310d121a2c0ce809b04d2137408686ef0de21b5438980bb043a154430a86cb000631e4314887a88ab1224155834915b6198425884bd12be319463d845480db316c3b786d50e2a01b263dcc7b12f2206263ec48905560d241738c7d0fb21f4c37187250e6a25bc4ad8b2916360b2c19983310d121a2c0ce809b04d2137408686ef0de21b5436e87130176036410e85510c2a1b2c0018c790112021c0794c7d89120aac1a48adb0cc212c425e895f18ca31f422ac68b0fce1f943f586e30e4a1cdc3c4895b16520b2c19983310d3e292c353819d0136316c3b7870f0dae01b6035806d0292050c05d821d0ade13dc079804308a931f656d834909a613ac63d89db93b621b43fc4c7b98e231d4313884a983f2de43ec87d30e4a1cd460f4b7196f227ac5b84c7989b61374155834918ea1f643e987250e6a25bc165833306621a2463bc0b70d8d31d626d84dd05560d2456d8661097a257c34f86c1123a1e7c63a86890fce1f94392873718b60cca63ac2ab0692172c13485c70662163439c87250f8d257e155895e98e72f243454c7185560d243e187c1132e272439b896f15b62de4199868b097a137462d4c6f8fba1e242794be5897a2f92636c44909ed31ae269886c98d3153410e46af816a2cf2010c02300421abc0784c6787de115a207c40f08ad3196155834910f6021c04686270f861f244e4875f059602d423783b918c70f844334c6196522c6c62fc19d125131761e3846698b70aac58d82cb0d4e026c378810c98b32d8c2354c579412226a4afcb1b046a257c3904c558aa20872617c485101d2d3e26d8c2e8317062c5a78861166e22fa629c4fb1171314645c85bf117510de21b8456989f072c5754c4d8caa19ec33c85af0991312e131826d03f2010c4594c4989fe13f434e4c4781420362502ca05146131160c9822498871c844e4896f0d16134c242847b188203844674c418e5e1f94177868b130f03444c34c3f86d6234261ec2c105861db261dcc3903c611fc2718c209873078c1ea8c20986f021c04581fa986b098c13681f2986709a435d46e78f821f342d086b30dcd2e961778b77174a035a618c3b90a3930be21284f0985b219449f885895db12ac576861898571f9c3928b28985323bc2df88ec984f069c2854c2593960b2a611c59f183b08845ac4bdd867a05bc1cd4b4f83162d3c3258885166e24225a7c18b17ba2d3c60e890898430054008803c96a322b45a88904983f0b2c08f8332983b2414456848916a1306e04d810c983316446064c178b3a147260ac44d1823010c1f04c0d8a6214625fdc3d30a5d2d4643f884f06e22f244a0868b085a13746064b4f8caa2d444118885115e241c262867b0cee2d3c19d8257182223d42cc8bfb06c1304e2c084510bd530363128c0b8f861f344e487370d6604761558371067a04725a8cc0b0caa131433d867704ae0cec5988c0d153a134c5a884ab094e016c03a887d1216304423788710b322cd2608c1a712a22ca2607c1a70a1d30362448bc8981722ac4bd84c5166221745a784d315392f760c58bdd115a242460584d30902301c4a480d1181a14cc4794c0d8c720aac1b887b9067a1c844e485a10e860bbc53b88cf06362262605cc0b12ae23ca5e4c7ed0d661f9439b87e70e4a0aac1b8833d1791302e4d488ac8efb01543be84c08d8f09a4363411d8596)) (q (ReplayFast.packedGroup 6 0x2ca41658b1b06620ccc6418399033a041c085828b18292cc61218b1b0d3d29ee4d480030d222cc453d87e70fca1fb439286b3184631de1b88c43867a2f2a611c7370c960aac4728847102a0dc419e839b07320b2c594833306622c6c0ba828b0136067460ac0bb0da21c3c4968bf9043929ee598800313521a4432582ab14f60dc419e82970d160e6426984d70e8a223c4a4873110da034417788c494f7192c53d88e49663000c4d48c850d220dc432582ab0d161a244d984d709ba20fc43588e5067a320c60a85c70e8a1afc39286f104860b2c05b810c823b26a4244837116622f2443f884f0c960aac34589b309a61374240894901a2308c44c886d119e0bbc6208c430b421cdc3a0811c9847192c34584dd13661a2443f884f09120aac19e8c83182a1d143a187250e6e090c1658c7706612cc61b884890c962cc45e48688966326a4244864b0b7a2f242628b310caa1a2c2698481094e12ac235846708220ecc5db80c90182242c08b805900fe01dc6118b34991b120459e8467176e033c1d884ab0952017c32b843907f1315e62b84a69353000c4d4865b0d2531f62c8851696a30b0c30c49a996a226a426b8bc893532d4463e89a912093226387821c935322ac3f387250c96322419e89a9165223c40cd8c8b8a62168c28c4c898d2e000a638c4b718e1321e47c84fb11e132163f686b319070dc4640c33d14ed31fe21f84e698fb25ec5a84c7b89122f263258bc898f3113c2b885ea98eb0b0430c4c71820e126a22ec3df08ba3042633c04307b931960ae80b298b72edc2564c5782ba12b2619c4f7080a13ca60fc1e50a5d306e1dc8c1096a3192c5a88a9c976f04c405480ce96a3192c15584d309ae2d4448288e7145e1314255810506e22edc60ac2ab067a29dc1998c0b8e6e1d0a5dbc4d711ce134c036889709062edc4e48c4096a3135c3258b510c4e1f0c39b84d709a6192c1558c0b1146195426284ab020a0dc43774c0b8c4e1f0c26d84dd09ae192c1b88c15107e21ac6054bb980862ee260ac73709a6192c1558655098a12ac08286ee97730f7c22e83e0975f00dc0188baf10752ede32a84c51662119c23584ab094e02d409880a9022e0ecc20882cb00fe01c419d83f90b3e19f25b8c2ab068d2dbe2cc867c868f0d1c5b74ad3936e1ce23fbc6850fee17ac529c40b0d3d28261e683de940b0f341ef886693a71d041cd46ef867a0cca274c5990a39090e155834714a5062e10a8b588007062c32280031182090c45a84b50dde2edc27487e48ddf22f4377881f8d8e1f9a377c8bd15ea22d426b88bd096a217c41988010cc60d3451689d31411090e001818b0c8a2304244881f04861f9c3f287ed0e62265c39b84e9140a22c425f84bd07020ac442f8801180e1bbc525834305de1bac4998b54940b1acc5dd895111111fde1c2838312391bbe1a586610b16161c45b853d117513a64cb8481180e273c29987f71175090e001818b0c8a230440f86ef153a12c426984eb09d212044a48b3d08f218e423380d1016a0f3407b83b9111222cc077824307b11bbe3778b27111126f615889bc92a30dc44ad46ef977622c41c089f3124a134c377899712a1207e00188c1103e1f9c4dd8a2d1179207e00188bd031619144608a05103e2a72504c68b07060e14331865f09e22d3c1a584070d75207e44e86270f921c243e18737132e122442f88331002137426d881f097a12fc504868918962474376869f0696198411a8a9186620cd415c810c9413217c41988010706247434f834b0cc208ec11f8b951165281644488bd153a2586269848310da22c415883810c4e1f042d0896093b729ec4ebcafd0fc91bbe331865f06960d34377495f92a222244adc34314ed2546617848511620ac462047cf90c2004400a80130ed11bbe26d84dd0ad6217c41988010b7a1bbc48e869f0b1216142bd88b7117622e429e86570f9e1862377c5bd0b96171c45c88bb0cae14dc377481f8c462bf43e146ef8ac217e45128c668007062c00186ef115e2e4c56d87dd0f121f644dd875d0e4a1f1c47a8625120e207c5538c56903f134c5048481180e11e429e83cd103d1fbe070830905820b0c56987ee8ddf000c0c586450dde228c1b883a88ddf000c0c5864506e21dbc1d4880d107e21ac6388a2d11ce1bbc390872b12de1f7c63a868a8ddf0ea4435883f101a1dbc3e388e11412223c63c868b0fca265c00043a9896a135c56d8a150d15000e00188af1106208424482ab03160d2432283a90ede050c48386ef0e421ca439585a10e6a26fc3ef833306622b6c3308235097a1a9c378893305de23445dd889b11be010c07980f102da306a499c14901420432377c143120e19143b782ab06920b2c37787d90fa61f7c39887350d660ccc53b809b113602ec2438bb90da2234437582ef02920432377c34905560b2c05a86d595b614062588b3c82872544586834905560b2c58d86450ede220c41084bd136e1af439c86d50666189c46f8c5b01361f2c0a48143017626fc02180f28753000c45784890556062c1a486450756241c49987d90fa61c943ae873505961f1c47a895b1136257c5b882ab0e4a0b2c44d80b7115e2ca40ce8b1b0eba220c42988210dde1b0463083370e2a099c10e85010c2a0ea4603853d103f207c481495f816a120423683b9182a237a499c8af0756) (ReplayFast.packedGroup 6 0x11e45cc80f7191907b61b883430c96227434587e70fca1fb4398875d132e1acc56c84b111662544444848708ce0ee464687d107360e644c184ef03da0f821d5c2a5069a292c25e85850cbd0d3625f834d0cc5000e00180ef0cb61a52152c34b033b161c330419781de196c349800281df0104460864b113a000c45f80ef0d2222ec1b88297033a134c26b84dd09b622d44598453032e2c2c34441978d2222ec229889d0caa0a5c42f8833118216f42e385bf0d5222e43ac8a7b0c320fcc1fa83ab111230bc242838b08f602bc06f87690f9e065c0ca82870ac6094415243ab8286010c3a2875d08b906761b8864b0d161fb435987e91606227414b885f106620041cc839d06820cfc0b788b308a629942f8856b0b7a171c2df85c51172247432985630d3e1dfc2c0844b116d050e0bb839c81df010445f8041117a227407781430c461f3435987cb137e1f044b787c90e1223043258371144226cc4a084d309ae137445a8655098a129c0ce888909060a4e23381ef876610441e5419d90be20cc021817714f2312c07a80f30682247404c86d30179050e02088b281df010445e889d0006050c45986270f861cdc0ce88890d2e23043258a2109a6135c45a886d098a262c45880ef020a0cec5aa419d8c4e1f3435987c90ebe2304076819d1176114c5548c1109a6135c1dc88b5098a262c5db846e833b192c5108a7909ae0cec45a84c501dd050e02088bd1182192c44e81431112288402089611181050e46086270f9a1acc53c84b10f8225bc45987c91606192c42f883310020cec09783a9117203bc45d8a8d0b7e114c26d86890be20a4c3fb40ef8c96168c33e8a210caa135c45a40418006000402088af0286241c1a486451106208415581ef11ea1fd40d387c712061c9c39087290e5627243ca8735137e1f7c3a18adb16f2198441587ef0ad61bac387819d01de226a0cecb930cae12c44118487033a119c06085d30c3224542b181970fc503be0bb895b06da12042c584b5096219140ce8467016a0ee407789330a1a0cdc27f8c6883df22bc0a18907069219140f787290e5626fc3ef8adb0cc212c42b5888510460eac44d8487033a119c06080c9078e0f243b68063036e112a1d5c8af0902237c0ce80b514e907be1d588af0286241c32d86950a7a12044a6834905560b2c05a88df115e220c4298821033a11b456d83b90fb21f7c3ae86b3075a0a2c0f783dd07c210a4276844d07360dac1b788d1123a2cc431d831b11350eae4578143120e0d2415582cb11be2c6c24080b5069222bc44188531042067456d87ff0fba1f7c22684490f121acc59784f3075a1a7c0b7828b12390676258846a82872c3425a83ab02850106000800312121b9c457869112060a5c19e8401067a0aac16580b500821a440ce8902889714cc28c419d89a622bc14b848108f20eb423683cd0e8a0ee43ae8b0111bd0106457869112060a5c19e819d11ea069c3dc872713921c243a181fb0f621e2c1cf8bff00822344649889a880327243a187b10f160e7c5ff88d11136059c0148c90875b22143c5839f17fe226c0b38816833b22bc3488903052e0cf40ce89c90e861e2c5ff8acf11350676457869112060a5c19e888310a6208415582cb016a2cf425884c5174e23ac0ce8175165e0e7c359878c833b2c6c14b833d033a0eb43c0874109e213cc1cc844b08a205bc1b686ba875b0aac38c84990d9a126c1d6810b18c21144200877909e1067619e8b29033a0aac165829708b6116463086a508a21b5c27880bb0f1a1acc3c54a99833630c2373c001115e241c155833d0c4a1f0c3e587cd139226fc3598a4f1532134c5b7889b10da23441b586e696df0cf415588af0596293c0ce8853104203b40bb8a770f1602dc195836906d60dbc0f788d101e6034406c83090db630f41d0869c9533000445789070c4a1f0c4e48a991136120c483833d05560b2c05a862508d61f2c2588789005213cc0b3810301fa03841934b2f82ea04b42794a99867a220c41082ab0c522a640bb87c30f961f344e489bf0f121acc52782cb09ee0e6c3c580b7080a0dac1b781ef166203cc36d80d89643026406b4935833624d24e9c48308d526a6262846a8753194c5b7411d83362532000c001023a0d244d4864b05560dc41d488a317921a2c269894901a22cbc4438c6b113e0bbc59085a109d6274a597c48108f203b44ad8b990e8612c45974bc793d62b6a3b7c9eb0595000608e83491352192c1558c7309ae13741b88c970ede00043ec87d30e4a1cd41658bc70665325e26b864b00021f7c359895a992b121c18d8c8d8a6e18ea639c64b06e20ea46394c7f8a6e264a63dc7250595305604585f09733252459e80a719192b3e243898e8fff2b6c56784f08ffb02345cc47ef86922b6c5bc8661097a162c5254501816a140208ec9a9023a22b43f784d309ae228c32a84c509022524255846b02b202b45db80c9022d1fbe08e89a906e220c43ff87fd0c961a2c3f387e50fda1c943598c83110e121c63d88a3182a227c18d886d0fde038423e838d18fd3056155864b067a0dc439b83330216041c1988aa316520b2c132818704623052649c167192303842428100991f114c2f84c238e8a320a53dc6550ac219c4253411d8c960aac08e8a7b109e207447484d706e20cf434587e70fca1fb439287370d66)))) (q (q (q (ReplayFast.packedGroup 6 0x28060218a009a332c443304d178c8a34561a186608847108c21685ea9a270fd42534d118b8e2472687c535122134360d387ce82db05b42794d0b8ad6179c33e833b0731342618782030611341e2ba850a8dd7186c37547a78afe1e9a682c17713b904061a98ca88123024404783130201340e2558baa9a03032c2354c218a6a3082522c1a7148a1ee267fc543063218da67ec56d0aa91ec61b582b10f6233ee60583308f530b8416e813b0f5133e615e82e105ba146428d813b083a1ea612b80628d531aa43d44cf789ca04542554cf58902119a679c41f027e018a3dfc4590f7d339e329859f06be19ea626c67b0cfe185c237851505c5184639187250c22143257ac53903ba14a234cc5890d311dd64328013002200543ba49b795ea198c27589b698771a244d9814504c62472526ca4d119d30e615f82bd0fc60aec125841507660ed4293852f03ce2bec610c5390b75009e01380250a1d24e6312893914b530561c0892505da287e2de8a1e97fb30542554b9185520bb25bcc2950d75002e0058b7892c3002c4b041ed801607b25a3c00b17f903be00580ee933b002c4ce4a8180163132520c00b187128ee0058c209387002c61d49b180162e424a3c00b147501e60058078921f002c4d84077801601da01dc00b007501ee005807a807b002c01e403f801600fa3b5c00b168d169e00585a68b2b002c2ca47678016290233ac00b1385132600584c88c4f002c4a340638016018a2cfc00b0b3d00be005803d007e14ac4268a810cea00bc30b8627090e18b459987670cf5189e30b8675121e19ec540802f0ad6020c3b586268ecf11bc09d8766966710741e5476b8b522ccc1e5846e8c4f002c3b58771007a00fc00e84530a5e18ac2de86270f91243e0058771005e15ac01e803f0bee18ac00e87c916061dac229890f0a5d2a065408c6b0ee12a0601785a3150200723b3c2d3019d19d63b5800b005e020c33886170cea290400e84b1001600ec01f847f18d6134c5618770805f002c01d803f0ece007467384b118d61dc431587cb0f1211fc269802e98d7002c6354ce78ece185c6738676950318ac3e58789150133c620883f6909b002c4264ce780161a5c635c48110991d9e0058617007600fc67386770cfa1a4419d876d0ee2186c1b88a2b18d61d9a677c133022d339e005807b098a01dc01d803f19cd2a06005803b007e11fc51584d30ece2a043b547e380161f8a676c24704492d2630e82a9169133ae16f82e3063e0712674c45315ad339e273847e99cb16f42974ce386220712670c18703a1199e1a9866699bf12c45e3cbc71299337631587c31392293a306c6610c1a142a66dc645124133660748cd789ca11ea66ac0e9061d334e22282890bf9285e0688a1698471b8c6114cd194ee333e55f8744999b18ac3e686b31901083e29d820e9997077c1854cc9894e110c2b04145828a051c3454cc7852e0d4c5ad4cc58732330e3308cc1932e1d0a65fcb0314dd32f6322866084d709ac65e4189831205fc1644cbd84be0e6265dc691139d323e14b8c8e99730d3c1648cb7846e0e625ffc0fd17fe11ea65ac6f7035932ce34f86da99631bfc0e84caf8ca6186262fc3530731068e0d18c5e995b26e41cd416782ce03f2528c36b14a132ae2df8aee99531dbc33043898b921b121acc61f07120bbc0a8868a833b0d640ce40d58c3e0e2406a82ee880b0efc20283d8994f13142374ca58a7618ea651c3a507d5328631286cd0f812f761b78bdc96e7192c1c2c38516e527b62e289ec824f0e740938398992705d41a0839a87271f2c3c487c9160617c41c984f896ef192c4f94b3f8c961a2a411cb110cbd1cfe1a487d4805f2a943b5402b83520d3c164400f870e2ddc4a0400d96222922005c00f001a002c59f87710056186c411402b9046003c006800b19261f044b787c3132e00bc0158ba108de1cfc2588ad90ee5327e1bb82ec993b1f044b78af98c962be264dc5310a35326631f8a48992f13ec3c84c93801e00340058b3f0c4a1dc2648ca1105951cfe017802b001e0034005846f098a135c39f4c73957e1f9a635c177136f0e6c4db874498d31d843a44c638a4e14ac2ed81e698c31214625c3230c7130c61a982ca985f0a5c3d84155820603fc0aa8178982b10ec2564b3f89022cfa5ffc15702f129fe0d48a7e97fb16742cd80629793032c16f4b7986ba0d7c0314b6f837e1462598c353034e2c02597c4fb0b7e142458dca95161b27143d64b0b86ae05c41cf4b018e461c9428586118c220b2257bc3590b161982554c315060d10a601b869f085129ee09782390d3d29d60ac80ea885310a40a9891c841f077c18c820e944302dc15782ca934b0eec494499d88d611b409f89a48497185c12549618026005401d495f8ba614a249bc3c915e52456046808718c520ae26f8686902f0b243ffc19b18191fde3f783308c5318a449b82ca8fdf0604118821c830b06140d6478d8e8631da3c0c57f0be51de62bf85ea8e2f1c5c3ef475987620f2a387c1a715ed1bae52d86e793ea2a32313cb030bd511760188035108611460d381f68803023460a43ad8c960e0e1c185c70d1107b62d6899c832f30dc0d3886e81df194c5fe40418772296a001c0411182192c077819700060dc40f684d309ae22d41d68ad90fbe265c359895e875b12c42408b3d1292) (ReplayFast.packedGroup 6 0x345430d8785104e02143f98b4d09ee1a1c34f81451a21345630d84db0b8a1a1a686c7af08a617cc0228871052e3472080c6450201342e1a18c2e9a070c8450942138a8231b2047c04510e21504049808f042532ee3558cf494d301cc038807509a6135c3558d0290b3221431f8859008a21c429a8093011e29a443e804910ca2b144f987e5132e24844308213837e084a64ec3430fa9325e59e80a7129131b624383230c752b1635584d3167a120431d8ac51291216642c887d110a29a630d8a68986b06540f34adf839625f242cc85d15be216260dc61f00052c663ae8c1b19e92166442885d10d22164021817716321b8c5c2c74512a12c6635586af8d5e03d256fc6ab008a21c4039807100ea2b7c24387cf163221e429e8885158e0d4c3ec87250c760c6c432846b0552349a58cc07500e601c456f87cf090e21a4355845306a61cb43d787ad0e4a265c490860f1a4e11aa022c0451109092e1da824a961f069c607897316512ab6322892295070f4c5154a7b819611ba534c62514bf1f0c4cb8d16943b075c183426187360e7c1308298927f0aa4178460d86aa296430646a98d4e1b5c05e45d189fe05fc28545838d521742048c019022d01160488045127e1aac2c1850300ae2cf42408a1d019e0aec18a89cd0c32323443c86950b7e194c43a4a1d8d5633d402d8019079524d60218177052e114c27b87850f0e27dc3ae8b0303f630442838a648eef121c6464239847609041cf40978816101c27c409190fa186c2c185bd008a01cc03880750c4a1f243e687090d66025c11c83790b8e172c131887910ea0e7449a81770a72216442e80e1186a0244686423990fa025c30d80450c4a1f3435987cb0f1226fc3e0896f0f921d7c3848827010a0dc4325868b1366134c26e806f0e3e203c23d885901a205dc0798869073a0e6c021877704720a6204bca6910fa21a430d80450b0616f431287cd0d661f2c3c489bf0f8225bc3e4875f0e120b9c0bb877710f2025c29c885d008603d4079809916e629cc52f8379143929ce26d8c6c94bf209c0428b0e8eef05dc02285830b7a209c04287f30b8a171c2298d1f09ee13e429784dd0d0a0f3448e839d0736101453d409790fa025404985fd126a15ac43a8097192d160e022807300e2160c303860b0c3621f43558a5f071e1dda52fc93f00ae0b0c15d80cf16791dde02282e7185a21a4024885d008605dc281805914be034407986e30e8a1ddc6418a7905fe078c430833b038a0b7252fc04300e601c403a89a3061e1f3c0e581a703ee1c142408ab88b070dc42c1481f89ae2eaa3bbc07300e20e3c64188610ecb0aec5544583808a160c42e804910fa327431246b7903e2a3a2c1caf90fce1f944dd89970c4a21f42c188810c7e34542bf88790a6e2c622c1caf90fce26ec312887d008a2be43f686b305ce297c43c8297028630b2022c8650c3e1d9402286b689df160c52540458eca13bc022885d10ca187c1bb8a5f10f21ddc31e8653170a15b443a4a5f812a024c55685370d2232ec2e98603012e21d42b584fb15062bba3bbc765008a217414b87770e8e2c0c53985f08eef011442e82970eca13bc35588650c3e0ddc1cc833b0cfa15ac3258b848ecb13bc432861f0b7a1d943f389bb0c4a21f455688790b7e21d432984ef10ca187c022885d0eca1f9c4dd862510fa1fb435987e9160616f43558377155a21e414b8d0b14ca21a23b2c86509de1aac30f8a7d0c9601c4039807512f61d945d544ef812a024c440877709de15fc2ba88791a4221d2277c777110218fc022885d10ca187c1bb84ef10ea34ac43c8a5f0d121f944cb8d1494bf025404985bd14bd34ae2df8b8489df01c4039807510ca22045138bab0eee18fc022885d0c3e0ddc32b8d2b10f21aac5c285bd0ac6282427789f309a612aa277c2970fca1fa43f6899716061acc3c9872d09de0e725c2cb85152934ae3bb8095012634862e98a5f8bfa1e462ff85370d251dde440850300b2016c2dc88650d5601c403980750ad6289c5d586570c7e0d0c33087d312de1d964f984d315d901164328503012a024c039807100b201d402d804510f21ddc2de879110fa150c30085fd0d2215ac2dc88810eca218461c8a2714062eaa513c4b512f628543c947658c3e0ddc3b287d9158d1e46432861f008a21e43bb85bd0c4a1f042d086210f21282603880571a4201cc02c822492f7135c5134935812a024c30085fd0b261a4a3c8c61f012a024c29c85290c0217f40e58a5f0d251dde432861f1a561ade43e897b0d6d1d9639887250d56024c04782a91722072c1068935167917a62a185e7890225d2022c1e910ca187c1bb8827010a1fcc695887d0c4a1f0c3e087cb0f9a27144b785a10f121acc4f6804502ee17a41cd839d04720a3c36286c9123a1bd437f86b70bce1ddc1778c9f01a60744624817f0f211ade4928864808b187c43e86250f8216844b787c90ebe0ddc42c80450eca1a3c06884d3090611ea022c8590c3e0ddc4f681e9104e02142e384830c9621a45ba89f308a61b1426986b708f2011450445e98c3e0ddc26e816f0bd134ae28186ab00b633d42408b3d07960ec423e8ac5194934a6094839a9a4f02d416580cb10c1349656f88589a470aa41654d21802e045a68fc1cb03be21740218a969a3b14d442e4b79851e2de268dc1b905c5)) (q (ReplayFast.packedGroup 6 0x230457d88f4846305fc132823104752b1e0ca8191041929d615f82bd0ed90e262e5838894a72cf467a813b083a018a0f5c35304d60e641648cb903d608ee0e88a75035904a61a9863f0e8a1f643f38c5f07362b1c524823b187604a45294d218732347e4e582c89a23120423c4cf38ece33cc686c6790cee133400547c78e1e25cc3e34d078492089a67ec1b105b933e633d867719e716a400542a586d60a92676c223002532de1f286ba956b0b7455a82e28b9b186c4a089b30b9908f611e8cb699cf0acc0e687c499771f9439b818e92cf19144b34045808a33ca64fc04519f1002e022800a83db01140f64b47808a2d1a077c04501dd2676022899c950301145404b37808a2cda520c0451481270e02289c2936301144d84947808a251a487c045121d004e0228012802301140084015808a00523b5c0450ed5169e02285a68b2b01142ca4a37808a28da3b3c0450ecd19d60228674899301142644627808a189a023c045008d0a8602282a080c70114031459f808a167a644c045098e130c0314c71890611b2623c0cb027304e42354c458caa23aa0eac61d03a930b627d8d0698570114023820a982b182c3d94455808a005422a4c05887e110c5434bf98cae15823d4c045037e2dbc28d841d0f510a9630e82a50c492fce12b825505c92eae4a88cc11a2d2e16022859f0ac52186022830b0a5621842944a3b9476256a5c1c47b16f7029c0754b6196f62fcc27b42838506079a5aac2c3002e253c18a80a70f752cbe26184ac96472c8c484864311d52c8e31f864911d108962b3856104fe0892369c6d30db52c7e32888e496130114673867695ff10e41da83f695eb039c1874aed83662e3a43cc15910f12b1629a800294ff14c42944a7d89a62cfa53ac6fb0de929a61aa82950731113e22783bf07b10a963e686b30f8216843e18737132e19141a182b115b2345c152898306660cc420581230ade292c13581871911297607280769477330456c44318862103a17ac38105620bd250bc245053d28260b787fc93ab181c30287a693172be450a8d1692c31c8c284493783ca14a2442cd17110328545d0482f89f620ba43ec2b11161104e20983f890f302b408b487591622224438c36b12b521a6022801112c1219606f847a83b7076c1834773808a004c00a80110ee521860af82a090bb0a0c02bc04500ad209e1588826875719141d548598ada2cba000c2c7000121562bc8a7e8ff70b0c3fd48278c3e305240fc1e900051cfe322873e8fe7192c41e47cf89f633f23e2c61f193d0d36322834c8d8f169449b42a58c8a0a9235bc65118e11aae3268bf88b0f110c42a43938bb62bd20c7c64b16a9052632b8b82812b0524623409384f63112047c18f19d902160568a7481070114008801500261f8a039c1df115501c602289d480af004c51d4045808a21a2024c6550c310116022887100ae34440418881010a21f429e851903362214038886500922184047831505762174039817700862e1403ac6e313ee03cc50b81f680e7021443e807118590126041888106a601c4432808510fa015c688804510e214f428c819b0d5601cc0498c2d0c1605dc1648729009226fc59e885d016a28c2039c08311020d4c042887d00ae344402288710a7a14640cd8c2a80e3021443e80571a22221402288710a7a14640cd8083110201cc03880750c3e024c3f38725012a1f3c1a98aba812b0254442861f01260e4c3f24095810a21f4442861f01261fb435983770106220442c865d073605dc6924093810a21f402b8d11110a024c04a804510e214f42fe85bd15f10e4e0418afd1101021604188810c42216402b86931645020e4428083008a21c402b8aff10fa3444576807300e201d430d86250f8225bc355864b153a2be426984d70b7a2eac253898b166a28242b14083808a21c402b8aff10fa01cc03880750c7a19544428bab0c36301202dc53f16dd015e02b805b10f9015e02b888510f2114c041888110b21b1c40f40838c3631cc53e405b80ae01144388aed078e016c039807100ea1aac299851907261a5432986550bc2139c294818d192e020a02cc66d0d29015e022887115da0f1c02d805900ae021458f87c50cf9021643c8881197621d442c85870b0a1a54442805b08a602142de8563141229a41c9887d145a26ec413408591021a54042887d072701144ab8870810b21e442c85870b0a22142298aed077202143f98a2d0d6e1f244dd837907261d7c41384bf08520f624b1c16f14b9016e43c845315da0ee402288710a22016c43e862b0f922c243af85bd16c1016e02c805b1a1a16dc68f88850cd221e4022887115da0f1c68688750c8e14442b5861912c6219456289f30fd22c0c60447c58f8a0d8268fc04510e22bb42888c06997715bc42c4b6196c20f62584c56b1a222c2443c4aed808a21c457685171a2221e465d887d08a6343443a856b0c561f2458185eb0b7e2212686c04510e215ac2cc8d0c95db01144388aed0a6221e268ec2bb01c20c4c1854d11808a21c42b585a31a192bb6022887115da14cc43e4aed957e2bb2686c85911012bb631084530bc61aac686856b103e221434b8677110216142c38aec903f22143f3807300e201d430d8a7d110215bc2c2858710ea209c32b881e95db1aac039807100ea209c26984d715da2eaa413c7e70c7e) (ReplayFast.packedGroup 6 0x1aa43b6434581ce03a4180862b0f8627241a2857308f10d161ea83d3068a1db21e1ca11078517ae1a9839a8787186c182847b08fa0f4c61e83c3061e058c1ea804111820d143b685eb157e1ce21a2c01304fa0d140cc45eb86d2182c302833d0596246c19943c38c360c1423e83d3187a11ec020862103ca077c0f18a410eda058c0ae83090166030419543058082186c4608621060a0f4c23a8c3d078618ac3e189c90bda07940f18a410eda1bec2f583088df70f4c61e860b02b62fdc05945ed87a630f423a8621061617ae241832a8787186c18283d3187a11d402088c103be332c187831706d2333444d43058c360c1406880e101d2226c1e188af03be343c295852f11be23d429c85bd1a8a18ac48188fd0f9215b465f43c38c363502182c61b060a23d423f80411182214c44188210c1618ac3e187c913922c0c1e188af03be244429c89030bd60b0461e852f0efa0e842de830d067a293c18b82cb034206a444d80b9016e24b46098a4a8bd7186c18288f5078622bc23f81df061e15ce29781fb812a07ea1e1c0410c3623045f1862a860b28ac30d8d0f08fe01043108305120618ac3e487090786237a234c5350a550f0e44d88af06560a5c02181f903960c2c297830d058207ea182c5310a562a1429381df03f60cac3fd876d078e2f9a146c52f0bb2176c00942658c3630f41e983a10082230444d89031106208407483030a5614bc2de8d4511fa237c31587c30f92114c4e48b030ebe17ac1218c790ae615b435e88f50ea614d41e18c11115d08de3ab86bc8257181c1dc83c711ea069c4f381f68083186c132889b0082134c09583cd08e211dc4f188df115e010c0bb8ae90c5612c43e487cb0ebe26fc1ee80f5077202d4234412b8c3604ac02084d304ca0aec163828d1a6622bc182876d046e2bd2182c61b02560a3469988af0082099444d82bb0c3a0c14068816111be17b4434843b088614bc17f8bc30f76226c05a89c08bdb34cc457804301a2220c410825b03ca14bc2de8d431a8a240c47e82970c561f243e58b030e1226fc63c85ed17b603cc2b986fb02e305c452546a987720f8c1db43058c360a3469988af0082134c13282bb058e0c3c11bc1cb113605dc31587c90f961c244df88df0086317c0fc80f501e608dc04c86a8851b186c132804102c624c4038830503ca270c47581df05f604ac0fd82bb08fa149c30d84210396134c31087bd0c561f243e587090ebe1e2448188af10a6220c410889b11be1514021845317d6140c0fc828d16c11ef629887bd0f761db423188509263186c020812b0efb07ec29746a9913618ac3e58789137e220c410817715d203d4619812d0d51100e45788f509a6220c410889b11be010c31587c90f961f345d489bf0f121acc273817712b62ba424480f5186604b43be41fb82c6110c14281d5802200543b6412b8082078c09589e31a6611dc04a852e8257186c0f1804104ca226c15d8621115e237c021812b079a0f542388477061e0c2c0b1801304fa06640cd81b905b223d40ea87970ec22acc1ee41d58c0e2acc286412b83c60aec542852f088602545a9816110d2350c5c781b90a8902562218163050a004a020c61b0082237c132889b1a5e0f540958c2b115e010c0f183cd06d2220c41082bb0c3a182c302862b0f861f243e689c50e6e1c243af86b31a7e0f741ef893101a2100c222830b1a4e05040ea8199042a0ce41988095024232ca0eac62b0f921c24021817d0c36214c441819b18be07ec12f81d50e0211240374d278772186c1ea86210c0e0a84009852904ee09f40cc819b037206d416c88f50a8a142c2b5846f0bfe1dac3494c2b83c60c444f181b102be21a413b8c2a926308f414881fa8257186c132889b1a5e010446f83d3079a0da43b680e713c622bc021862b0f921f2c3e6875f137e1e2435983dd07be0ee4201804310a6220c41080c708de05dc0a18449096203cc07a84f307360a44145815102561aea020cd2f06d2186c132889b1a9624c43b6847f01a2057c17e83051a9214bc2958903050a3514693886911fa18ac47a843d0f860edc4e28040926311fc30d8a8504ca226c6978369057603440af82fd1a92240c69388f512622782693c535115e349c46f4d4b81ce11fa498c79b138a181c30281e3061614bc2de8d4511fa15b44a2850b042a24c26a4c3051a8f350c2974d2f857634bc30c4d458bbe17744344d438bb2176c4344d2f8c36099444d8d33115e0aec697830f01a2350646f8d3f808634f631587cb137e3002697c89b1a7a34cc45782bb039634bc17f8d3f05c2066c62f88de9a7f0344457889b016a270446f4d3d9a6622bc15d80e9061e11fc0e583cd0a46149469e88de84a318042fc8251053d34f602186210c561f24384875f03f20f7c1448297088a240c30085fd0cd21a4a69dc6f70d7934e62d385fc9a6b0d0c69a4d3787ea089269ac62b133326644b34d3385760c445ab4b5b852e2d6a698c3d307aa004401f4d2f83ca290423f40d981320362696c34312b61d0c4cb89669a4f18ac3e686b30f921c240218297138207ec1cc80b503360cec17241db85760c440ed49c1808618ac4e080f09a4b1ba43ef4c5f808627e64fc862a95f718ac3e18a83932e2d72132c31305762f8468e80e103ca078c132803d017e02cc0ad838e84cb0384541423b915e))) (q (q (ReplayFast.packedGroup 6 0x350466d4ac5958a309e0208cbf120d2f7e2f080829457000445f46eb98a22302132c8f911fe22f4155856f04c9129643c84a8815b24144568041103d01265ef838b071e020459a80ad0caa19f42568133022e0b0c0244101917a0aac19940ad815a2f7c1c786eb04ee09f41c581010a260f1c1e4807912ee11ac1618619094a11cc0594977818e03141b1825900c51fe602080028fab030c05940ad97be0e3c0408b350dd609dc13e8281050a0e2c080851306d2129c25486170caa0414054846b078e0f2459e8079015a044c185806304b20cec1b1897706261f52010c0210ff11f5632783b908fe28ac1e68c2718d218ac3e4875f0faa0cae19588dc8fab193c3ea4c6991b622ac47f889700862cb463483dc8fab18ac3ea87c112de35044db8ba09a8323f42b78902984f010469f890697bf01fc59a8c268ddf0aac37744038c3212ac25380b1166a0ecc03d410198120da408086550cfa269433b833b020a02a409989a9022e21e4316801903de0f2c2538b4509a6193c1c7838b01020a042418977080634fc34587e70fda26ec359862b17bd34fe3058041112e302e1998c0b14f1100e47e8403120d34be303861f0a12231a674cd0108d62dec063805708f9282615d82e090b334fc254479189c634c4434847c820330243758369071e0e2c142828114121e4434a8b05077234bc59e8481139a14ec05a810111e623ec48488ad10b22402080c0031016181c3058ce90a12040445b4ce98f2a1f6c1a18ce89a5f34bc238852e9a5f0ee42698a61101634ba69fc0a908d534be26983b90a5e11ac1d8803f016a031c417860b0082040445e479198120e3c13b82850102344c3c84ad591ea224456a8ba0981301fc6044a098dd6020403e828505022cd42548d2f1a7d1cfe405873f141134fe054836907162cf408283b90a8a14bc1d8803f015a278c5084ae595ca32fc0014d2f80fa02a42358277050a0204515cd130bfe18b43494a11960a28441558a2b10160992693c31d05bd344e20b8456985707bc2534ae591ea23f427d8ae4905f2c1461588350d161f9c4dd8625105d2f8e27180148c9f192c32788fc94b723d447e8a5b120502a60548be299d3202c3304ccd8caa24244208835122e345a660c0410c4520d641a890886cf017c030836697ef14246604bb391ea23044818835122e248a375cbb31812004c13e828500e21bac2898b59180a2fdc59a84a708e22e22604c16302b612ac254865716691bae375865718f12fde00b8c0517ee26925fec56f19b52b565e789508dd72ecc59a8281050a01f400d801706d20ee41e5805f00c2105c5fe811703362694254863d0caa134c5c4847708e211ac37585370a7600b44a780cb15aa3024659c80b196623ca604cb490a1e23bc46388ed11aa16fc6744b498f1e27144b787ad0d16187c46188c91812232a56ac8f511fa237c48488af1136240c6168453138f010c4e346eb8caa18f40c8819b05020da456a85450362081c1858b49197e1a2c3f387e50e46265c666890511e623ec3758900999b202c2878cc18cc20d2445b4b498caa241c468890911820d245a44ad584ee0a1456a4cbf8082187c4664cb391f615b44804b05950a2c1263cc28504fa158a582cb05121130ae3c7879512de1f243458625120d2ff65fe8c2782c6056c2544bfd802601c45fe8c1384fa301630b819897fb005c08b84ac97ef11ac5f1c131022d2ece03f808107222ecc2898bda97332e646884bdb8582020403f80170292078c0cc8c05044e017408b84a9087210f45434bb380fe006c00b83cb00be104408b84e309512d864798b61120128361558a0c96c3296c47d4b1b91ee23bc48088a90aea2c3e1a48b0e905f23e4478882f12092c1631f864711f52b964608907115e23d402081a712d92afe18f82dc950b18fc32088fc950313ec4b64a619202242448288fb0dd623ca515ca2b1209284650888bc9457010448088fb127223ca508c041141322ec45c8939116d0bd630f82f493cf131c59e437f8cae344a1bec37d06fe24720eac01303a926965fe8b35095918a6020846f016a18a2498c4c5150219dc2cc81ed026604ec5fe84ad166a11ba48dc619057a0afc01f446983b211a2428c5270a5e14d40f3481b81ca11fa3dec4830c36032c235841b0ed6002c3bec1bb05c91d4e2418d008df728241ce46a98a6a14a230ec1071765186e0658c708bdb2c1453240418c36187402088d08ae7181c613444f85860b0401743c38e1e15b458d43459982310a195c8ad1132206c4804305858600440f28af484cb0d2466d82238e2e0cca104c2c100ed05f62368807019d04ae52f862a80af0f4c01f40418082186c46083050786038407480e7113605f40e581e503be078c5208057115e1db423c885111be010c095417d8c36237c1e1861b01ce038444d80e901a20c1402088c10c42181c1a2826507aa0f4c4348c3d0eda0c1c1958393120618ac3e187c90f9627144e4875f137e29840be85291a8a2e3c57688fd03362b9447a417d82fa0f344298883104214841048535050e23d4111844f11fa0cf442a8a5b14422692132c61b0082230418283c3068a0384074852f1a8618ac3e189c50f36099430d83c301d2039c2978d4312060c1423c844310d2351447e85bd0a56038402086210c0a0c1c1958d0f040e23d45c78a5b0f9e) (ReplayFast.packedGroup 6 0x2edc25484e509c60c12056c1ef0796017c20d85370a760ee424080ad08d634040638d650cae093c27284e3109a134c5ef81e115520452312ccb311ea240c45788df113623f422989c71051045632b8cb30c7a113c3b881150c491dc669783711691189648088ad1aaa34ac47d411599661fcc56a87e70fda1c8c3598829022902b630b80ac8a432c6c45d44a58fe608ac3f387231052000445b444f8cae3332058c8f51212240c45780b111810d16299801c850f35944d28b35015301fc054424f894a11ea058c57f161d02b62568c571579007600e84c5003a117c05885130a6214d42328c89015a23fc48388ab120a12c41b8824f1ab20d1445e424f98260b8c17086190492195c2278858815b02c400e846508be144c02480410a6a12c40568c8918260b8c30c824f0492128c23d84790a4614841ea82871ada1f8c0728082889f304c53584a308f6039c17f81990ee1100e4408ad8815b18943e1899715b202b200ec0b10a62007432a8a0e82b3113c30c401d816214c400e411591f62544449401d822a007405881590a2614d420142a5854a241a201cc27160a216415280030ea60ca431587c112de2a74269840305c2118c5c144038c2e0af42014859984e23e44558905120e23fc46685bf15f22f3c68542a59106208448182a51211056608a801d0162144c024815901ce00ec1608bdb166a2f7c5c78b8908ee11d442c415982b2270c5ef8d49061d1da60208c9c8547000445d422b800222e20accb5303ca01e4161830e822b02c429880b10a6a04520a4c161029104560588049003a01fc59a8c57079201f42f08513054608ac61384e5095228e408a815900c601dc23f847b0a46118c6b680028457185c115852319a908ae30b807d150e35ac115811501c625dc059414982b212a200ec0b10a6202c42898be30ed214d40a4801c9a9f2dc456d401d984e195c001801d1569332632b8cc89a1303242354cc987e633223b4c657016214d4535876883ab2e840ea4c6985760c4416e4be398d2195c1b181490c32007615e82bf17c60072152c2a511a1007603c801c8ed3186416082c30ed201043b84769987a0b0416180010ed131a632b8a6b06c530ae19887758296043201cc3370666099c10e401f8c8a359a00ec45500261dcc3ba801d003e00e415241ab9a7606aa5fbc29711492fa615888cc9713020c5c487e2965f029c01d420786521eea058c207098a19540588a0f8d2e19da13fc56104fe159a103ca0f040d2b4e0d78198958b23d41b88ac49423045403b420985860822507c657029207bc1e58d4f17f22cbc02f85df02ba2b4a4fac5090c47245c66d447399662c1431187c3138a265c5fb8b60840f02c40248d6f1a96081c61589a502ba0f2c02f8abd0c31081e30b83b9079620d450884d317d2118c2398a61184e27d41038a0f0c452fa641a846b09a6017c27284e317d220be613882e941f1f0c5078c6897d334cc684830517d128461e5805f077220d40f784a910f211ec23181050c2e081c1b88a10840f0d9c16f820705c535be05885449adb185c0da819904920b8a6b5ca870fc535a60208a229acf0d2419b4d6399da2d62058cd6301613596253828d0959358e0f785d317f1358605482e29abf0dac467487d855621f2572cbcf14f10a360ae80a881630a342628ae50caa07bc1e584ad00be20e4058861895cb195461549f591e223e448288cd0aea2ddc4fa8828941f2714507428d95ca012414684d3077207bc1e5805f165e20e443c815d0162357418781e513850a3657280490519342630b8d08851b0ee4269828d1abb309c41a882f9aba23341c0882e9abb309c31187c3105e27145078d558702233a507c3811aa90a3614684738c2e138c2728473060a0c3c5a9803c851b138c2728305109a078c5a98477051920d64838a0f1069356e47a88fd121220d448b8b169aab231c4648b9710512b965728d4f83de0f2c20d84a695cb0ee402481ef0796017c20d8367095221e423d84631a9e120c29c861715ca0ca416f4d4f8c2e07bc1e5805f083612a443c847f0a460c3a604c1a7117d2b4e0088116958b23c445b8ad30ddd161e45f8c8111310c06688830108f90e4647888f909f63022180c4e310d107ae0af8868809301246a783010cae31e40f58533072107ae32b801b03d6161c0b1801487230c0432b8d4f18f201242328d5507222f8c5624d558cae31e453585350292355400887f908a91c5e32283430e2e2b6a6accadb11792f8e30c8a07057e01da0f5c65700320fd40f543019ab20ec45f183009ab3353c2988049098a322418081630946144c271807117be0a1413e82770a5e096448d836298270af415f884c8603353c1e38300827b04f409f82e28603353c180804894130c4450443018716117c289847908f60f54291815f0602039c01d8869182618626abc3131411355632b8c751aa7057c0ad8077058602ca38bc7170661354622f84789a9f353c0b1804908be106c3ac84e300e211f443482850eb214ba6a3c7591a8e11f26a7c04908be106c3ac84789a9b1a544e64d4b88360f2a6a4c2c1058601ea0f5c1eb095d302647889050f4e23fa5f1c16317c60a04142852e83d704d40ad811680933024024865718f20e3a0c4c18903d52ff647c890511fe2ff445e4c69960a1f0c3e0899712de1a2c628c9091182)) (q (ReplayFast.packedGroup 6 0x21cc35d4c7b9022210c43786ba8b6f107c2db4c6f807e00ec23f4be381c20c6c5f18be098d3150c63646038c0617e413c829e988315d445c486981d221a261dc99716bd2f564a780711345104e25784130955115622a847e9387270c5ea84f6981f23dc46b8893126a229a3c8c4e309ca004c3c84c098ada2a5228fc1bd0a3d2fe626584c903da2fce0de851897c701c4185476f8ede198a55fc1bf157d2f7e02f805d0b6d2f6e02e81c10c4d1ea62a0831f0f512eee28e801d0a3105ce0b984f29767191432589089747192c1588ba2971f24cc0c74b8982ee31ba5c2c8f50b3223f25c1c601083310642fd4a15942a2dda5b5c01900360b125b3c36f0ddd16d630f85b4936f01044db4b1b8ada2c6a3c8c4e50f21262602089888f7b0c743de426587ea0992529c04514a52c263298b0895eb0b0c57a49479262251a507c64b141d18362c5860c96bf187c62045b586ee16d25adc6051a7d2d260208ca09663022c61d4b1b8c8e34aa1bfc64506fd1c5e155871695af192c56b4a8180822a02000c041000125b6020896c961f0b1c40f47f38c821fca143c465050d262632489889273010449c401f8556007a506c6451419294e12b8a5295ef194c5c249bd8c3e26f2520c1e514811286262846687ff0ffc25049318caa24c2571c3b319e1011612b804495ab0224045839e958b166428c444f8caa16642278518886f10dc3014aa9837e31a2530c1b9193d290e126860284ff1c343db408f84fe023c2b345b5856216d231bc3150c6d288e158895b111516d609487310b69287663d8128941f05dc1b887450f0a1f9c53c839d169e13e45b98af9067e0d04131844d0d7527d63ec8b6693ab00640754223856219141a18d1706d6088a4e3c1c10a39270e0bb8892894704cc03144098812128a4bbc1bb18d124ae19e88ba848f091c49543918c8a0e420c5c3430c8a265c39b8d17066215ac0c5497380860a6248cc0db0075107626286550cf619dc005841d082a245e6b2846e91032fcc64448598b0a12f43c947758cf617dc33e43378eea0cda139c2730bfd20e62868973157520d619e8398905f0b0450e462586aa18923f9c855122e2bda3b8c4bd0b121e4a024c0490ee2004a3f1c657003634da3b8c5d71ac509660d7822104b113d60a284f48e7f0224045839c8dcf002c33e4625869a2efa1aac58b06aa2d9a251c40b0a110d5e3e686b30f86265c1ab8d290cc512862138ca288e7069c616445581a203ca227c44f038213241d4444f84a616640dc800b07de089221ac79d0fd10dfe1a18b5a82a305441bf439186920aac198437f828e03ca180c7f3120d0be664484aa815b004422a404987e617545fc401d815a012400e83b11aa10a961a988bc82930dc461f41178492159a056c049098a117c08b84e5054a128425184d3083612c41dc837f0eb20f2c180847d003218640a4853b0d2a2c1431c82f901d60c846ad80ad107a1f8c30f88cb13aa233a1bfc533022d0a9629b8117822e007402484d309620ee41e384c5160a0dfc1c8804105490dfe02484c508be00741e381170762006c00c84a309a6106c1dc84e506fe29ac6ae437f95c611f430c83031a8d0a96659883514c2246437341c596621f6208bc01d009212840a4837e8093007400c83b3022e10d402483b11a2102c62438d008093071400e83b304ca045c024837f09a60ec41d9801b00320ee41e382a50c2e14ec240847d00fa2c1405880e103ca18942978aa90b7a02b452140b199d232cc22780b086ff138c2728014860313942408300854b12b46b289e7107102b665987e70fca1c8c4cb82a511e602b447742a5854a20a445c40ad91da02b445b42a59052303c45342658cae1dc20e2c537022d052632b827e822f007402482a5022e0ecc25386550952041431e837f00320ec41dc83c7106a1514417847f08f2052424180eb1a662b140e284730e7e13ec47d41c584ca241208bc01d054a0ecc25386550c2e006c1bf84a900320ec4298853910b20ee408b805d038a220400186070082241447c88f1117a15d44fa49518c2e0c4416f488199de358242cc14913010a9600e83b300320a9421ac655095a315c677867c854b007402482a50c7a195c21a83c70772134c1d88545106a138c272801503ba14bc2de8859105f32cc3038041184e23c46998509122e2ff221ac01d054a14c41dc8657106a134c1d884e309ca00542ed852f03ca20ba152c01d076612b43b8810518ae01241e384350772134c5308b050762151415284e3002a077429785bd10b201046138d3304c921661dc8a230dcd0a965828859054910d600e83b318ae12b400c883900ba0ec429c8693086a02042ed8d13110109961b88264910317fc13a852e8dcf23e447888ff0ada1b9a42ccd3317651b9e47c88f111fe1b9c41447f386ee23323f1c9f3118d10d600a829f086a110c2ff47c793e623223b8cc57199209fc00a462386ee2322290ca8d0b7e2d7a252c43f088614ba1a2cc091159045648085bf121102b61a98b6a803b0d140568655098a19f400e8b450795007600e80ad0caa131433b862d0cfa002c2088d65135102b61a2801d00920ee429b853b03de0f2c02f841b015a120408a444f894a187c69788cf0c4622c208ac46b1aca195c34a844f0006187c08a8521113e233c46388b10f8e232208acbbb019e) (ReplayFast.packedGroup 6 0x34c1d180088cdf0ec463142d7810614dc533869119f2200c1ae82d70cde002c301841708dd200e3488cf90c2e19fc2d586750b5203342378ceb00360f2a3eac4d708051ea626b89dd12f51cce5cb88ce8ccb2104484463791c223a42ba88e2827b0ddc4624083810606e429b8627057a04f40668b3c8107020c31b83d3132918de31b80830bea263231bc0830a6e18dc5448a348b4b05244c142f384ea28ca16cc081053d03966b185d91619020e29b803d057e289440182d901ca328c008885d04ea351c2b585a30b4e16442d280c3157e2e0c041863108ea0b7c09980b2810714dc061885d1482072c31e8d03057e1ea406884770cb2020c25887d51036187c1bb82f30e5e1ccc3988997137e1d1439f8665109e237444c8021141d19961a186649037242444d8c3f14750bd630f8af90fce1cc417a47d591a2233c593888a8f5302cc23d811309cd039629b8a25057e1ea45ed807d01ca0a7c40d87d5147e34e216cc537007a14a429585db1a6203943ea85a705b11f5615f810f0fa90b6629b848105b2323240dc0e50a4a079c43a881a931b14dc28b85db0bb22dbc1d880150a56079c51b80e910eb058c4d142d99826303451281b905b200f43e380110bb609d46a347c781ca319423d45818a8625d228fc2a9067a35f20e4c9f306ee295c3f340eb8c7e03ac269894901a2147c56c84b1167a2e6405a81c90b02161e26b88c4839335ec4c681c88a3f1f643e387de81d718fc240851f016a11ac25889a113ae1f7c30f86b31af1029e4848899119e22fc2c08c8280331204053846b08da106c1e5801907622e7c075816108f1029e240858709a634444a480a702fa033c1d8805f0795161e05780b510fa147c44d88c1187e24241a98c2512b5147e43e864b0a3e1d142c0872517ea22c228fc64b1af2187c54e87e70e4a07241b88586839321f46188874815f12046ba853b18da25d428f81c9099a131433584810c3202bc67484e702c211f41e983cb08da02ac0be40af890234444a483d3015e0f2c0be45818e8225bc3a287310c3e2a740ffc19f1379072628f853b18da120431d8319008e25d466f8cf5167a0ee40f78c5b03fe17841d883d50796017c03080cf192e02ac26984e700fa072410681cb0c3218f43298ac711ea226c46088d111fa05dc52885810e892b1e43e86a90fce1fb439886b30f8a35e23e3c7310d6635ea354c83d0f8e187c46585bf1719178623e847902c235ca0ffc1ff0bc22e041e545e180be01840678017038d147e29d8c6d1aea120431d8319008e25d466f851f07920f1c3548b3d0bc2252423e843f158e06f40d98063018a2132563c3c7158a14645f781ed0b5e19a462d80c50c32139c4268ac700fa0722354c76b0ce22fca2f0cb2f16f606cc6ae81d900fa2b142f086a88a3f14ec6ba8cf50ed619c428f4d7d984a29426bdc9bd1af322c4641888a9aef12c467a4c5b9352131432a8c5a9aeb14ec6034d7396f603ac2358019099a0f2a66fc54312c31a446034581920615b427d896089df16042774abb8b4e27660db8062826b0f2409a88c10a2618f40cd8063090218ec4ec831b0192234423583530962198c4f58aba93b312041e48063026a230432d819b1136337c46f8909079204d4460819b078e11ac05a80c50eda06cc457817706a627645184135826a07040314d718ff2241a6a1c1a70afe2c020b9c4b702e528761a98a1c988f01146864a39959a2be2041c4a91472044c04181e100792d5e1da8abf99420fe20fec1fd0a5529d630b8b5703be2182222c28b06da050a09ac0cd00ba237c623889b14ea12046b882e3157e06e4457804308d612c43b5813502ee201c1e385130a2a1db431a80b30d2a034407986e30f0a13cc27c84d3088a11e40728d431a6209d42fe4d71819a04fc59e4a7594ea0f1c2408806988f084c0148103819a0c842438c4702051d9e3b385f50cf9275e4eb8a9c9adf1cc409447e38c2e120467a81ef1a5d06560ca8617088214a42ef855d18ae004a143c655050d091e12387e29adb070428c4d6b8a6a2dba6b3c1bd0c4d286e50d82ec9acb0dac1754d638a62149a637c01118dd064e0c981e68df7049c37d4d6183be1aa26aec1d90881356e31381bd00c5356619f869e961b14cc65144af961a2992209c413095d10e642f819710b500be055802e882710e41da84129aa323ec27d88f2982f070460b43ab8d8a0eaa6a4c6130665351e51f85fc88ab04ec5ef43d7879a0f5c22a4a93888a2a4a0dbc1b70a312f7e0f680630cfa094c28c441599422cd428b8bdf08291446288801c9a7f23e44788575120907760ee86a89a6f18bc00e8b370b61340668988f2993b069c19e82ab1a4124361a98c9c827305e409b81389103121c68080cb064222042438321121a007431d4d2f9aca11aa695c1df063234a64308b568ad3177c2b44d13915a237449a889899e327ec3964a578e62295a677ca3d00251ab631f86ad0d0d33a621f84430a4d09e62df894484eb09e413a852899ab23642df88d6999b30a447a4cc9994601c41508528886b0a142f0403f8b7e191c2b684fb0aaa10d4577403d807a00fc2954c6f802a004c6374ca38a5621742934ca1887a10e429344418a521104295441584aa145c20a8062993f05141cd42558a36095428b4c9d85521dba2ddc05f00ba16ea35dc813108a))))) (q (q (q (ReplayFast.packedGroup 6 0x34823adc92306a6350c3ec45d59886221a168c90111322bc446e42bf8a6600be2cc8653015e2b1415f84810c7632bc1688191005e26a42ea42bf8b320f1c28b428385760afc02b82828d9f1f943ad845313da1b3a438c3e7196d218629b89608bc311e423e85e102c22dec23647b38f72272c64140b3816601da3cecd7911a11db662988b681c70aac460403b81c600ea39cc8c912f6238a393c8b1118e1ecc44f46b1913a323c45946158ee624722ebc8a70aea2292009c653002516ce2df8ad685070a0c293448d960616ca0a1c371041a2f3c0a144558d622bc2220c3d31235023e0478ca115c510be6828ba088270af41d9c2bf00ed030e061807685ef16bc6b6422795e205dc24684f684270c7c5c541fb8b222f320e1ca39191d01d60cd8074837b1bcc39d415b8a72077c0de815b187a0c3c29480e90bb1056e0de8c3d0386084c18c8907062e23d446085db11fa13ec0ef853906d214ac2948441072633242de81fb02b6193c155833d05ee0ecc2098a4f0596066c05a8d530332089c023801488270f3447e84fb1106214c41087270e421c943ce87350fb20ccc198869b0436085c10c8909085e23ac6228412885f2f5c22c8495092e10bc30e84070aa90ece19e82ab06d2010430a86cd0e721c841988a4f059608540cd83b28427077c29c8d28838706f461e81df0a720c444308d32837b14e40ef83d30a5506ce2a1805d8632264a00bc5030a8e18d400b8b850b221a5200bc1b3058e145c1e480171212194c2ea84c5135211541d440178692191432d8519033606cc15582c9178e1c9425887d908d6198400b805d0eda02ac501824e802f146428b82c7002e070a0d9c2130a2e14641e483c7033606f40d9806300ee031423584b1099e2f1c48442138a06151c2b58b851212336c3ef86b31212084c2eb84811715175e44d831910e223422eac5170a32023c3bf813595c610f42b1413181e603d404c80bc809317542eb8010802f15ac258865b058e093c00e80170cae19940db8519026a06cc6b840178ad6007432d8049002e04c42568619032214640f740498ad6007433289a5079206dc48540178ad6007400b84630eda23d42bf89030092315c1f780630ba6307227fc4ff03a10ef634e83bd0d3d18c6318847a93b30f546748d108edb119c62e83c9168e27643b64a3780fe02041c74245852e1cb42b58244946b2bc448143ab818a01da0d7c4dd075500560d7801515a5213623e884d08f128ce28c851703820f240314a23913616fc44940d39136034c4474a158102177454d49f589ae2852102c53b18d907f610281fc8bbf17742ef801080f7015c297807102c62cea03cc5bf11fd01de03b807b00f200420c5c18b0ad6164c4848a5f081f18ac483418b881e176c29c85d30bf60a244fa890911a20524158834317361d0c4cb818b141f259c47549f58ba614e420785f90ca610c42b0440f8a72174c34986530b26158c4af840f00c2024a207c5390d26164c2e986530ac615844af8ca113ea018c14e840f0bf927d602e80928bb7077c29c895e8bb3176c2ec801093e70c4c5f049dd8f8225bc4c449d799d2213202dc5a300b5079e0c681e69347358401e81df1a1e0a840af830b07a608224d0c5411a1e34ac4c6c2c30582015a48bcc89122d24fe0198035127e20da137c68704de1a2a4c3c7090ebe2a5c5bf83dc9307117c28b468f819a167a346c68f0c0a1a3243ac57f16b909165ca8a991821083626b8ba083ab23542b688d6815b15ec3c94015848a0832008c01503aa1f9c4dd80110c5602b20eac011015a01040ea401589a631ba009c59f0cf9004600a8013002231aa20cc37705522872069c6491ad1029e3258a9d130e1d2a004c8cf014e002429b8c8d0832034c2354009915a22644848377109e20744808695165a25543a288dd1a02114c26d8008814f329419180a690bb11b420d8b3c8833120431d80a708320c9451a846d0106352a20cc0d3014f0c7c484864b014d034e46789090c3e22b444c80b510fe213c40e832501a605dc46e804301ea1b8c50742f3949a0ac446740db81be036c677803a84eb0bcc13a85db0831213623b81611945212624083210206032c0aa48418a760aec69542fb932a0a0e141852a85ef0bec17b873713920da4527833d0556066c19882cb042a0ece05a81991aa500f668783d303be14d42208d6115ea00f41608b5315da21a208bc31917150116022813f08360ecc08b806290370f1c23780450a39179e58089f4853f09445c1845700c20a7a20bc8410bce134c40d8c7f063e105c45781771292237c068804301e62bf437045e7882e179c420c81b18fe0c8444d481b98fe0c54190881b082e2b6240dc1490c7e1f7c4cb86b31446206c2408b5f1115206e0a4895a90070864198477386823562348c90909ae23a22f3cb8915b1105e29b80d305af12044ff424f97262422069c5370bce12c416b80830a6e12046468321049e226445688cf121205dc51a8b3d19ea02d406380cd109a28f446e81ef144a1dcc02180d301ea23a436f83a392de25ea127c4b1090212d429b82d7010628d459e8cf5018e03341dc884d147a2ccc0f783cb144a018420b8cef053e17f42de85d301a623144708637109220a439188eb027a187c5c340d389ca093a004c04302ee1b8c398875d01e6339c1ef8c111772) (q (ReplayFast.packedGroup 6 0x26044ff85fb061618c434949819016196c4c085371a7d26060208a2d0f861f043e68357132e25bc3598ad9136619742058c9f13e518de32d8665150a0da4269880b0cb618dc4a0c041135509be405865b04de18de18c8d3e84df196c40585250c6e09bc33246378a72077c296426f93ce010431f85250cb6175c51687c10f9626ec4b789bf0f12250423f8c1f09a628e45a6826f17ca1a2c31b837b096a27ec4f9494181a2038460188928a4b196c405866514aa34fc2ec80e9150a16f452b8a2d163a1f0431b896f130225042928a6294af03a406383d313022c7431b4a5590160c6650a831913b929461cc828b13e528e627284e300210c6618c853710150c6632d866506320b1c001861f0e660d2415584810c760c6c4498c83164e1d1425887250e0d0c6640585430cb6120431d8665063203aa50ac31518fd27fe1e983d501d233bc0734911862e244206dc3d307aa036a488c0e1122226364c68cca93f72b045a749f393e223b42c586ba93e315f42ba8c7a93cf235c2ba88d493bb310445b4893912615d4448498793ba33024b1c4f109e6101c4b14841886217f2007c041001d13862708bf082f321040e34103833609f207fc9290f0d037618a8205090e032c01480ff02062a7c06e8178930b281c03b492b88261862494c0430e12261c5e88a008b0303bc6238b0881d712044308c690b0203aa48bc487074a19541438013098a12844d48d2f0b3e248c00e8ac503dd07160e2892091df10b4477491388a629bc2f9842311df098c362489588260b8a37dc4dd028a13ca0b6c4dd02d90ef6624850b0a1206841de4127852e295409386fb0d8a13bc3964851819207b428b83c9078e203e40780629007146451981c1019a11ac2678c890cb11a8603b846e86fb0ac4350869d0d920df4401480f836e030217ec1611a8900ee01d810f821e02ca011c02305f9106630f8418856b187c15a45a585ce1692337c01b0cdd1fee30f8ba2858b0aac6b242c3857a0b12160c2bb13e5031e16082c280ef031c03b410f821e01da073c0e700ed03060608076817f02fc03b40ab815601da161c2c300ed17562ea88948d6b2b34537459d846e22522cdca39116111a644f8a6d118510fe4fd8a648767032424380fc85f30dac69642c5837206620cac4d7111d0316062859d0cae10fc089c6571406281c1d940c58226167423487c71912195c5a385330c32065416280c513cd044e2ce84690f8e309c001859d1912195c2cd85991842044c0ca8618822716742348c890cae2d1c35a80770226031417c846b08e233dc65147c78cae1cae5a88c7500ed1ad632b83f3142914363fd882f00ed1296089807688ef298406182de88d3195c21fc3f5078e245a00bc017118110862348850874b0324263846a860b032c6ab42ff9ade2e420bec2a902f90bf624d8499023e0e9449440ef8cf6133c0774013890e0a1c26289a90192004a0bec1a702f90bee1a982a90d6908de242823713de0a86014884884fb27c41644237920600b410282a282fb04a41a98b7c819f00bc14340959492140420c407b805a0a8a038c01b07a60bea02bc31b090a203c48980570ff601c202bc48512260f54407816317c60a8416082c300f500b6481861f1196010447f8481012a14cc182802d10da344429180570eca05f43ac805f0836033c23540579206010447f802d1a22187c4658949012a0c1402b8c7509020bf431c823719ea19ac34a4237812a240c02088ff005a3444291861f11960c1402b8c7507aa2524074801104fa30140cd886d112a034429988ef0902181c1dc87590a1a106c3cb846b137e02d45a5402d92060254182804111fe14cc477853b1152120430f88cb11b221dc40a84d3005a108422184a507aa10ec2718a87039611f455b88e500ee034417f8303112a0e841db83c500860ee421f88bb0f7602d40668063045a03c437286e30ebe1e141ee817317d608dc1e8443f8c16181c0d38ab9130900b64818095060a010447f85330a76120430f88cb005a01c423e80e91206187c4658095060a010447f853b0a6600b40388ab7090223bc454860b0c0e00440f287651176069c0be83b90a1a1e64395892b059101c602b847716a500b6240816300e20044142827d0a5e01ec1e9847718ea0b045ea8c0517c600b40be4305808223fc29988ef0a7622a4240861f1196182c30380e7058611f42918b55061622ec18d81a7157222543a18c82812b240c02088ff0902187c465809501ce11f44a4843f058618ec18c88a911b20c6c44a804313fe22ec52683050f8e02d40bb8c2301e929360b18cc8812b240c02088ff0902187c46589d9109a015c0f18529149a252404a8b52949b240c30f88cb008223fc240863b063627fc18c88a911b2225402188bb01a205dc61180f2805b0f2c030802c93d712d4302c60506a629244f58c148eab02bc51d47518ea21d54362892d00aa136422d86b6947f05d427b4a3b8d2a301a00cc481003128e61bb88c08423230433289208033329418c89ef040a0062107c48501be335a0e3c53b063229d463a8047041e084412681c685070af414149ed915e29b446f49a5863232924b0c3d30a4d248e09d825305b60d82143c4c512460a1c59e4923898a33d20e4c61f039112be14b856d095e1c3a0b3c0b502cd246e0d3833d02923482485c2a906ee) (ReplayFast.packedGroup 6 0x167411b8877102a211c32789930eaa0c9441e87e70fd61fb466a87310f121acc5f582b10fae035430a417381fe05b4480828706b600b42ce81730dd6067e642820c82e7016416b416d8cb6049a0b5c37b02d617aa07fc0ff024f1a5402c8c0681ff16fc02c85bd050e049c511816d080e0164143812706b6135c2df88a7144633546078c2901fe270a0b6c7390c461fb43598b2d0eaa229a093c28706b6016426b85c50b8e16fc2de864f1426081418d8321114e23243758127055230a46278aa280b3067c29d822b0b7e22a42ce8cd5008600b40b6828706b6193c26b817700b220f43f387eb0dc61e2407a850109e501d63c287e702e501660cf822b0b7e167466a853b1152010c016816d050e0d6c151848102ee273418a8a6b0576016410682dd00ea1f9a115c19f0a66333429d822b0c3e1a044648057181d08ae0cf853b02da0a1c2998ccd00520cac424822a824f069c14b88731026211439c88c90c461fa43f6890b16061acc1a7812682e7135c14884e102e62fb21adc8e50b7e238a195c8e309ae303a168c4870272030407e41a5867a34820cfc8fd120614cc666856d11be14ec457802908a6067c44d89ed052e11543d784b11631067e424819e82e3237c2b688af02e2067e25788c082e3120446f8453115e00a4424889b0bc2010c1e683df0eba1ebc4f6416d8a66067c4498533033e33340b6811509f616c400e8cb30a76193c2df85cb0b92211c40a88770b3a2364454804305a211cc616869911760694240846d1056142405a88cb0dc21f945ba80f50d8a05c2168c16d0a66067c08a85b1003a32cc3ca87db1aee1e4a0b6c19f0a66333447d853b11ae16c400e8cb31aee23dc47e85c7114e21cc422864f0cbe1f744cb878905a2288c552816d0d0a1a0436742d18c9e197c3ec872311fa229c44088b90ae608aa0cfc533196614ec0cf88f711f623b446b88a71242238a0cfc533196614ec327819f05a20cac45688a31142229444e84b516ba13ec3d387db0fba0ee4581878915e2221c02b8c7108d202d4486432b865610a41ad84b511c212bc45a432b852e0cac214c8f311ba12bc45f432b86b610fc573419f8b3a240446c88a911ca05dc0218b5d096a1f643ee86e30f1203cc0cf84f285a314cc29d85c300520b4445688a31142229425a88750fba21243c48af1110d0b4665980290c1a207443f88e911e62374229872d0f5e1ed43db884913ee1d743c486b31a26226450082d1165a069425b84b308520caa306c2c700521e2c25a84bf097a2124435880d11a6238444784530e5a05dc02187af0f5a1edc39186e3132e1acc3068bb102611e2e14b82a1111a115441d88d31012235443a87d90fb61f7c3918b030d6630b43968b2d0f162c2c0cd81a506761ff4538837508d12236448888f111a248643a845319e1224e44982870b62007467a48939206333447e8019050e242465984b1162e1f6c58189ec90570a1c6a640718a6601c240dc5330a2d202e51a88de8fa3174c2b14179934205e23e7c6470b7e1f3a270c4e10d8a0e2441547338e6607044ce846d05be0f1c209473385c21ccc17244df8c92171426f8d68831b2f9c28d8517031a17d4575477793922532399c81b082519963b5835d099e1dac0f681c10cca0b8c20983c70a3919963b581c1099e07b4232851c8c6f1354259844709e118c644f8c8f11850ece29986c707662aec06041d99182306c458401583b200522fdc90911ea240c3ad88ae84f3240413c88fa8baf2dec4ea83cb08d907ae14281ea884b15fc68b44078a7627a212dc40718fe109412d4509938a265c284865f0a4b0ee46bb442598fe101c4458837100a218c46488c70bc6193c09281e9063e22c41a981770fe624843ec87df0e461c943598a2104c21c7412183bc880f325446388c909f603b4092877706460c8444f8a450fa10d6e46a88a1038a22ca1a6c91917fd0c661bd8c9e84df0c4c5e4415193a2198a0a7c4bb06b50496405865b029e34fc29b812502a2120431d801904b7105c19241518cb6053c69f880b0cca0494399861f0a6e081450983210005053e32d81250e6626d43e0896f0c9e199432d81250e660ac41c08cc10f861f044cb85a1001e193c02089b30d16053c26e834d13e5053e2c4857b11d9049632d866504de0f4c06385fb024a03a418781df0bae148c1e6852513ce202c18c80c701d20c3c0e5880b0ad6196c69f8041145a1f24384875f029e224c1608b0f13b9053e02181f919a60f7a092c1510c7e17ec13783d3018e0f541e689e71016196c5208011061e096c06889ff01c214dc29c88931a7e175c0218041145a27043e487c10f961d7c4b789bf07be03cc0a78407084a04920a8c63f0bf609bc1e980c707aa0f344f3880b0cb618c45208011061e096c06889ff01c214dc29c88931a7e175c0218041145a27043e487c10f961d7c4b789bf07be26cc34580f3080e0544092c12513e518c640583190cb634fc020863f04de0f4c06385fb01d20c3c0ef85d7145a1f044b789b302821f3435987c3132e2b641ab865d081629422fdc80b0cb60da43328a850bf614dc29c8d3f0bae2604516828b0f861f344cb86b315b219741cc45fb84de196c1ea85fb0a4a202c31881df053e0c6434946318a4a14a22fdc26f06d20f4c0638525101615ac32d825b03ca09dc3328a850c6e))) (q (q (ReplayFast.packedGroup 6 0x265c2588ad9121108462998531008907b608186550996084c0f6821114d6206c11d410391a212c413580450a620844484824511820aa41a984c71766040c313426b802e15041358c89098e359a135c0170a822fe40588acb048f03144c14245808a14c45ed8c888477241c29a87f884271444108c4c917f20bdc00b8d7083e7194c535411d998225ac2f9404591be01144848907120633043e18997042223d4109856b023a23040f98bbb049e2b620f9ccc10f921d7c3848b0308a6066c0df81c1115e0a5c647824503e609b444d823b121215bc441885311d6093c56184d909aa160a11dcc890ea504764838cc10f862724484811d120e33043e1899712120d4c5dd81908427241c0228cc10f86265c68b89088423241c022890319821f0c4cb84251211011648388df12061a5c022823b0c561f2c3c487c916061f0c4e28503083a034c47588fd14b615b41df89ed0422240c46f8a65052a220c410885302ee202c10984b709b2244c525423b91ea091c47a8453058e08ec31587c916061c243af8245113609563328a7a848f19941e4800b045719fc62680cd03d908463de889a81a7194c2c0404591be1a5c460890701c6240c66087c31392293c0cd80d3128e194c0778b450a8e0cf416580b50f9a1acc5ee87cb0f121f243af8b031106214c022821108de12c440584831135084622983b908be0f6433b856b0bda29bc147842b0b050116235846d008a0f2a069c8fd0c9e1a5c4608d71120e038c19e80411206220c4108853045623d466081a1127215b427d8c910f861f243e587cd04220ee43a680b516061e243598629013e0e9c6538bdd096211b434e891d0906202c2e0842301a508ae47e88831042214c49888eb0a6a146c28c83b90ad607b446f811b08a617b46608b07051e0a543e689bb0b821acc5ee887116f212cc36142118f9a1acc4dd828f04d60db42e1821904e10646591824f0cc624220b3c8a3161e22d20b0c0c108d904d600d80f68157094c09d8062803b195c5dd8247090218640c880ab135211b434a801d0c69043e56285990efe145c09a856681f3297408740f197a61c12072c16d0e15005e0728057005203940788909115e218448182970162212446088d10552121448d801681e300a407288491182234415488af06a6000c30380f111ea069c3028525107103c60a4865b090a2644299895500e21a544ec884d01b603c42588b3d01f20eca078c65b17660d4c078816702a1055e05a815701f903c65d983490edd039645788df1136010c24080f102c211f468880d101d2134c0bb8c010dc21b8c4cb87850426218448480e5142a14dc5da864f0421084e505890282c303c40b083b1018e0ee41e68481115e226c1ea821310c2285429b88c113fe05dc23d84d312121864526863d061e07943c8824f15a1084e06388df008602c43e3861907ba194c3af824f0f0e202a0b0c3cd01e2120445788df1136010c67a880707a6031c0b0890301621f1c30c88eb0ca624242688255083e206c47a4161890211b405a8cf5096203c445788df1136010c4308a1512122ecc460817701ea349452440f181e212044aa816101620afc34a4161931e020c19240f1890203c41098d1108fa05845bd885c842703c445788f51136234446f8043079a08ac1098cf5099a130c4848b2311d6095448182fb082e230212ac453164a21d2109c3cd11be226c1dc841b07ba2cf43b180b5042508ae1e688df113612c467a8b3d077202d41ee876304271ba44fe40f183ce03c4258875919e9079e2408d1108fa05842eb40f1915e226c24088df00860f340f3890308a60f7c3b1875f0dd21e1c1e983cb08da02d407880d108f6134c55241e783c20c9463f41e190c2105c484401791ea14cc00b40f78ac6159c21e83f6816303dc47e8903121215bc05887db1606016446f8a6f120505ce2408212816303dc058889b02e607840f388df120622bc229804300b223f4484856f14de1ebc3ae83df079a0f841dc8533082a146c40d8255178606e42db86a083cf15043aa41e181ee31420b9c0b11136240c02c801902e622ba058c8fd120603dc484856f00b2081445788df14de1ebc39181e111ea2c5c38784b1016223020f0c64f00b2240c07b890911fa15bc10288af159e0c8466388c081ef240c07b88df0a6623d429d8029115e23f402c84af118221240f040f7850e23f402c8755115e03dc07f81e19136240c0b9c8df191e05c60b687b481ef22bc4818c0701ee340c0a4889b165a237c0b6874881ef264c24088af11820c941e188f5005201c44ec8171123203dc2358671036e1daa0b8c4811292139c0ab885101f905b6021817708a626fc3b0878901ea304457880b50d4503fe18d8a1280b3016407f8992824f0dac15882eb0e621d1459640ff824e07840b9816d01fe01642de822b062a0c7c44d81e702e23332115c5bd00b203fc0f0817302da230444d81e7199a237c2578755115d079e0578995115e14a446f83cd0396010c22983df12b22a5a0f0c17300b216f44b0816d01fe015c1918321090a08ac14386351182237c45784af11ea265429483d503c201f461a81e70c3219a428c41e189ce00444a481e1123108ae2428321064603fc32788c1159617ea0b9c0ff11f905b648180ff81fe05b4480828706b6016426b8173119623dc2e485cb005a) (ReplayFast.packedGroup 6 0x9ac660819b0f92123428c41b3830a21ec122887f0116023466087c9160606cc3c088768367022c0c2887b010e02940d94185848a21fc0c2841710ee09641a18ad4830b091443f808b00d2019c032804f0096023402681f510ee0a3c63d857f0be6091443f885f030a1eb2147c1f510ee0a3c42f824510fe0294045808d0a3215ac00087ad0be507d614781f5183221ba0fac85f048a21fc14881cb03ea061438241f5834e022c04381f4852302944af428f8336091443f885f011602241a9826b073e21ec11d874284e3164463e826d8ba62d642b2841115fe2ed2135ccc112ca30da047c5990a2e2b14329844f011d091612288770116022412c839d06e2220a12cc0a50116021c3a2874713ee2c0c12c40b186d602c212cc40115be07e2122c86110f602940458087036733043e4870903f2072c4af4117879a287a058ca7110c50296026804f00ca019c034804b014a31ec0f480b110be03c421c40b1836621ec29b88770116021c05881cb03f21c2c38489f70f121d1c3d7808b01120e742008bad0d0a005a058c1b310f6219c29b8877010e0234058870b13ee1d843d783df079a045a058c1b310f6219c29b8877009a013c032806700d2012c0528c7b03d2022c04381f9186e066c058886304b209ac0cd824505c509ae29b8877082609ac3ae87af04da21fc069862d029509b6045808d0f0109ae4338087011a24541ef8507079a14bc00b85bd15ad0966433819b0162218c043808d0676096430b841305a609ac48a83df07720f343d2852f076e11bc236855d0abe18b4686894a84d70cec3b186b3011602241b5839684b3219c0cd80b110c614dc43b808b010e022412282e1064218cc42b82590ec61ba435980f305d20e5a12ccab312290916433808b010e022404680b5048a24541ef8507079a14bc15085bd10ae17bc127c96901e9091605a808701121d8c37481e181ea032c42b40b18116021c044808d057629c43b28315129e0cec1b4815f01620f341ef87630d660e5a0d9c0a503d2022c043862119821f24384875f03f2072c2a28087011a174c502852e832333044dc8ad482970f4c297847905fa11f2052c0a50a6221dc299887b0116021c66087c916061c240fc81cb022f339420040b18a5e351418540a590ce14cc1e6887b010e02344a983de80d7005c0c54045802e011201cc017081d007e00089e0802f005c0818017040a005c24089ef0902226c0bb88c1003e02c423580b50071007e00b889b036623441548861121212041a98177003e23f458285e303d22084429888311d6093c052806b0322054413e80b90fba1f7c1b983750d660e7c52c846d053221c41dc871b0e3a1b1434f84470af6103200fc01710c2242400f8b23049e045c44d81e102ee23040d983530292054208bc205002d029605a806b90c2093c59180171212078446081b3121a234200fc017090202c432b846b016a34bc1f783f5003e226c0bb803913de230201cc0170366147c468401f90c222041d280c106c61654031829d04b100161da85f507622b82000c23b058e000448380410006007c0f4823b0002241c0208777004a061439b89970c8a0d24155896719b6198c11f840b0d4e0914378874d00d600e40028181066d007e4e489971a9d00060528001003d02964cb86450692198c4e481e916e2007c020899719b619141a4866308161ddc0128185055609143a6837100d7265c32283490cc61ddc39b8391141a06042488038803f265c66d86450692198c2058777047e009400f81850e6e0aac1b88391141a060409186c10f3e01ac052874d09222c3c01c40a5814a08ec00f88ff132e336c2b587770cb6309c2ec826b115635842ed8d3e814b1ddc4cb823b19b619141a4866308161cdc1b8823f030a009450681230d4e1bc44e48141014a225c510810d09122e72052c01f0eee265c11d8cdb0c8a0d24331840b0e6e0dc411f8185004a283409186a70de223fc425856b173a122408b89330b6a09ac4668911115501ae11f85050a9a163201cc777132e336c11f86450692198c2058185004a1b0438a86bd0dee1a9c3788737055606b434d8039014a0434035814b04d909ae0cd81a7181a23c208bc1170a7222aa08bc1a70a6223c200fc9c906922ca400f8489132e19141a4823b0cc6045c0208b9c822f007c39b899706922db4322819d0cc6336c205818509760094360871504d6124437c82ab058e1d3440f8116803f265c32283490476196c2f186630962336c2b582c704e2207c3bb82c70cb6265c11d85e319b615ac2bf86450692198c2588271033a2db439b801e84e3010461388e717fa099613287c6803f09c4091801f04d6060465a871084e300944cb8cdb0afe19141a48663081606745b681850e6e0aac35386c1048a1bc437c87150e9a06b413580a5030230aa136c7ef072109ae322834905560ccc00f82670fdd091e4258819123d091611f8d3b022d08ee11d8211132e0d24507423b842202c44e483490e25084e32b87d0842327244cb8349055632642588706830b061405a821110f6265c36a418593920612108c9c906920aac5b189970c8a0d2433184b108de07b61dc8cc10f921d7c48a418586922caa08bc5050309040e29d8754816302c400c80168163040c10881ed002e045c10982470161084e0d9801683db07b44838cc10f86)) (q (ReplayFast.packedGroup 6 0x12c30e41298096006409442118032012c1c4420380321efa100c019166107e60258019177d07d600c87fc83e300640258ba483db006435241e180321a720d9c0191259065e00c804b1239064600c804b0d91061602580190d89049e00c804b0d7d01be00c804b00dd048602586a6823b012c360405580960152089c04b0d7903ce025869e81e3012c52540bd8032012c52340b1898a1b9c34789a8814b16f434640a3922e1e7204fc1250cbd023620982bb0a5e258461a820304020b92044c04b00321cdc02082b1124a2ddc1c089bd001e0d642168ba500de028c05087150e9a063c19c823318a901960b18864806f0cc419c8121126500d631f88d0806700043e14031882611da00cc0890032212c0188837008200cc3a540318032212c0188033006a34f441640358032212c0328831006a00c401b808d107618ac04f87c903361c243af8a9707ba211c1dc8c9a813f00644258035006227e2046c019109600d40188cc10f921c2422e81f71066066c18240658032212c0328ab70119019604f8065105a0c5c4c6406580320194425409f8032212c070808d80ca20b2044c01912fe212a00cc089105a02344188019107600d40188481139e211c0728a96811b00646ba4089803212146258019156220cc0448843106203c422e4019806a00c4019801910c2211c429808d107e0a1c50182a7013e015c10288371062187c54b870305e1027e00c8861108e00c4019882d02ee2ebc3b186e901e5023641d801910a621844238035006202344168057040a20dc418897b127a2a5a046c01910a6135c43088470112210c49a80af10610066044884f011a211c04f80191061027e42980891086105c4198035006207b4228408d8bc61a52044c089011a0c544198057105a26844188533107600c40198c010dc21b94494884710c208ec427408d811a20fc41b809f1066214c30f893f0e621f9c4bd409f811200d4019808306420c7c423882d024e20c2046c837006a00cc429809f011a0bd204fc533019e213c41b88530c3e20cc49f823b0e5d023629985bd12c2020c0898058811302245d78c7f108d02262998a13105a00c401987630dd23002032c031006634f2026c8e510c2239a025c883011a21fc31f804b10b6019443d853b0112027c4d2897510c6217c1548377009a0d4c3a281510e4a12c462c409f80ca120443d408d80ca21ec430804b10b60194081887a811714ec4c9406580ca027a043c66508de0f241e3800b1129019608e80870c56022c04487cd0d6601941ce408790ae012c42d8087011218ac3e589bf145203ca034c3111345019e323868a80cb0da4160404f8496031a026c35315a9012e034806700ca013c025804d014a1aec05882a7011a217c0c2887b0c9e02f4430887f06a606cc56a81910e8a066c5be40bd830a21ec0528877011a217c12780bd0f6d0616046811d90be33043e680bd8d660cf456a408d8162029415d8863011a02f443d832118fe21dc02c808b01120dac20087e1073902f605882bb013f02f4431408d814a02c415d886310ae023443f809f10f602f6045808906d6333c1ce409f81160a1c43588830c3e050a046c04d00d2013c033804b00ca029435d808b011a027c20b887700b215bc0c2409f90ae0134034804f00ce012c03280a50d7621ec04f811d10ed027e43d80b108260e84052864f058e0a9c0268069009e019c02580650d7607a4412808b010e1fc41358cc10f921c240fc817f050614c463d84fb1692078404f8bbd017906162f780b10576218c1b588570f6e1acc59640b18162065c43d40b1814a0134027806500ce01a4025818518f602c40cd804d00d2013c033804b00ca1aec045808d186e1c144fb89c50f5e30b443f886110ee01642b685ee830b02c40cd80a5032e21ec0f8887700b2061461b41f1832e21ec058819b0106217c0fa853310ce022c04381f103962bac29583cd0902020c42f886110fe14cc043808d0c6a17d428b835307722b543a2875d07b507d6441886110fe07b61088704832f0914058418584fe1002058c04d00d2013c033804b00ca029435d80b110be065c43f81ed030a21ba0f6c1a708e6279461b4185809a01a402780670096019405286bb030a21ec0cb887f023a21dc298851b030a07b443d411d8116023408e41978162217c0c2887b009a01a402780670096019405286bb0116021c04681f510ee065c4338cc10f922c0c384875f03f2072c1ef8915079a0ee428e856b19ca17ba0fac04d00d2013c033804b00ca322c63d81a704d5065e034806700ca013c025804d18f6065c4f2870e830b07d443f886110ee0294058885f009a01a402780670096019435d824f0f5e1c8c3ae870f10de14cc0c2851a83eb029432780b110be0134034804f00ce012c03286bb032206ce1a98cc315a90646034806700ca013c025856b089627c2058c0a5032221ec0fa82e306762b54058874710fe2c0c20b824f10ed02c60c8887b014a218443b824f0f6e1acc39f81b3016107d60c8887b014a07d4127887710c2105c43f424f8bc6016420041f58196215c05a80870112093a0f0c9df010e022407a411d8ade04720c8c191016a021c0448cc10f9626fc0f041b386762b520c8c2e3067606420c2c3b912290296052818510f606cc43781f510ee16446068245833609aa0fac08b011a) (ReplayFast.packedGroup 6 0x4c4308537119e105c192402391a2008c465886101d6233a011c53b0bc61d52009c013004622c2009c2a10146004c31784871949008e05180130c5e121c65280a3002618bc243898f113e004c4638023119e00d429b88ca8027121c009863a8047227c43088c7058e232c14b8022806b00d43ad40a39186121c50c88b118c2227c31a80a3119e218459b88cb0a66231c25788c90ca603bc52980f6814700d42438a191162318444f86350a6e08dc299875b118d008e0d388b1029221f40d24013890e18d400988cf01b61a5405184b100460c844588487074a169c3ff8bc681b7004c06d84871591004e009810f090e18d44308621064222c4191889f11a2231c10481fb02c2121c31a8673067621844658323113e0c8445881a711a233d41dc86110e8a31da0b0c8d10c420c844588323113e218446382090ca619f409a84cd090e18645b583cb02c1082646588c900f20f0a0fdc48706e5043e462848711a219242c380db119618d419183210c42068c335810f00f218c43d5896f0d51068e428846a8147121c31a83a508d6119c0098695004631742d383c9101d008e01188c680270c8c1908861050e004c19d887d014600744e5872681b721844678c69113e231401a8a13064223444588587096a036c3e98719178e068c0d388c68347066c43088cf06a600d440281fb11923034313856b02362214304860b1952126c24c809b07d20f940d1402390c2233c509832111620d4c4688c69113e00d40d385e70b16162410488c50b0e12d406d827d0fb21f4c30982ad055e1c94308871900460b3a104c861119e2344509832111620d4c634889f034e179c2b5850304b6257c06e8212839f0f2412a4193889a13b4147839a82f713ac17841798f961e243e0896f0df502263e085a112de1f0c4d681cd011102b625e80ac82af026417741378ac6285c2ff410d80ae05e2072c10d0dda065a06dca491161020e09b817a80e3171c0e782b48013002406d88ac807708440784009801201c401d85e9038e020a06dc00900e2226401d88f31212036c4678a150f6622fa06dc2e7010701c41244009801214ec51d4009890201c40048901007622b42408071113223cc46e869501ca27341a24071840a015c46782a10325001669589e91a1e0014063403b844201c429e803b0902002466c82fa80770884038853d144a09ec2408009109a0bec1e980e9071a0824395819516a60c3c2d383ab007501c61108083117e09ec0148909090a015c4e788cf055201c40268b230d2225ec19581c90fce072c068872514fe17642fa8c0d03360b340ab894880e3015c03884850a7a2894014820f109a33bc06d82d084f7088463489a104931204004422189022b2a0c9cc1b1211037613d8192818b0af468d401d818a007206cc043088a037406c417d952a29bc450413d8e56309a09ac4cd0ed6131432982210269047608e871e81bb1b740c8409589ae134c447886d1189022e0208ba080bb15fc14b8cc4809b005c02e88a3012a238431080dd009a23a40be88b5027a1ecc045417d8c42037402688e9082e239209ec09511c20174451880d118a04f430f817c82cf17140cb40e5852e03945ca40dd82ce231400b837100ba228c14b809511c2037464e88b481bb017445180dd111e0924596416780ba005c451861f06ee0d84596888f0542059a1b0c7450e820c7e398896f03fd0a462408d4c8117015c447405d80ba022c45a405d80ba12c40578481167a23a405a880d134a2314135801680bb022c45a829110c2150c474801706a632643ef86b318da223c53b805d02790a4614880af11d10a4604588b506c21f743c48205111e0a44472408b863e022a1b0c09511c223942bf8666812b025400b429195e2234a124c74902da234a0b9c1cb0b7a29fa09fc61f052102560b9813f11d22c8c4ab86950a7a020c45a818d012a0f1c39581950b2219620cac72b010630343bf82710cb105ce2a0805d027e23a4591809502e622d204ac8c50c3e04f440682a9090230ec04a413f86e22184310804d015e228c469813f057e016209fcc8f03861eac3db861f12de1acc4628b8d165a015c0ca40f78cee19e409f8b4506c2092459c80f684e314c413840d982ee300406c80f48723086410b82d684a32f0412841ff83fe2dda113c453044d0e260d88a0884df0aec137431d863a1df21bec07708d50dd6057832486e719c4684859e86db0a0c30c4325864a264a1b1c371190617521adc4d309ae28bc54588e686931d3c0cb433787a62f0a16cc603086e0b6422b432b92f62a843e2431b81960c4c2418732862b03344e38062860b19943a942ff9246147217ec20d115d0bee51285d9126e004217bcba111810bd60b7824e85e332b4315407980b201e2175c5bd1ac101e603c88f885d3185c07c403b8c2e00ec52042e5893e127410184b7022506ce0d980f0848f0614078404b8096091a00cc0190096258a03ac04b003201d2170c01900961d4216ec01900960df216bc04b003221c2151c04b00320ef214ac04b003223ba011c0190096008a0bec04b003205f2148c01900960bfa04ac01900960252147c04b0ee509fe02584ee835f006402581ae8347012c00c81a284d70064025841884b300640258a1c8357012c0d5424f8032012c5bc424b809600643124245809600642e6423b8032)))) (q (q (q (ReplayFast.packedGroup 6 0x358421041ab80822c3a012c025035508060d68ba083ff06b457c40f7862e03da0fdc97902e105e6254803481ef03840ef8ccb061a031c1e98bfb01ee11fa017c0cd005d00160028178827b001409e41ed800a0d6a0f0c005040d07660028be88097001402541d5800a321a0e3c0051a7d06de0028300835f001415241ad800a32fa0d2c005184d04060028100834300145ad4195800a2ad2039c00500e501b6002806c83270014517418d800a0ca20bec005115505c6002881882a3001434b414b800a23e2086c005064d042e00288cc8207001447f40ff800a1a4a067c005120902c600288da815f001445e407b800a225a02cc00511e1015e0028544805f2ccc237402d800a24146968896803b192424f4017800a206447c810b020e05ea009c6650455002626d81ae800b005c02b85030902007401689550a66276442683d3005e00d40028009015e0dd44ae81a3005211943b584cf0ce206dc1a640058ca20074009833d06d600b443e8005000212d417c81510e5e1d0c486827d0e2e16740b78c2f14d2060411881ad058a1bd436c8b20805f00140678694802f015c2408005005a22ec45989550a6601ec44e8695003a004c002802f00b2005c30f81c280f700143aa4057800a015c081802d003a076202ec6450686017202bc02d003a21f419e8057059602d403d4057803a004c310872112de168402b407b89020074009802d0c42068423683cb16d60f4c5cf86191a22034431e84d30392062202bc1ff0311007603d801709020014016810d00ae00740048695068625540f080010e860d8a00ec00500ae0434240802d003a03fc02c80b1002e00d426b8017000a0d8c0a1cbcf171903fe24086530c321cac1e9814b060611f200ec005005a0a1c62d84a1003a07ba03dc005005a043403d801681d708ec04740b1913a22cc44488bb02e21ac2002c02d000a000c00b861f0026001429b8861001200b407f80eb016222241b88d2d164e2eac01a84b1024a1f8c50140b1805a001400b861f00262184004853701fe03ac0008743190602c444340eb890214dc6038861031a0bec0e383c700fa03a4395894916a61e440d381950b2a1962058c607112227ac5228605006a15ac09284b104c9001629b802d0162064c0028cfe8163005c43080eb001101d60ba82f4805b08140f6802d10c2016432982bf034900b60f680750059023e17284b3093901d6299808f090208046038669100500b60f6886102fa167440a817711b202bc24088a9008602c401a8b1f03aa23dc00b802d0286135c1458075085e1b8c25886ae834b12045038a6b034a17841e9807683ab1204058803503f6194c53581cb0c32004c153832b002d02c61438655098a02c450380ee82fb07b40578481040a05f40fd865314d618642f08523050505f60f68017015e21841028287006a135c0be87ab12de2e320bec17d03aa114c2f88bf70ada303a104c557072215520f6c1ed052208240f68009002e1a54107821315b212c424086390a6633d43f18a031a6d084e00987d9063e1f4a107c013002e187c3228035096a276a104c1ed1475081610282a0840314cc332861902ae104c16a83c70a3507ee240814b0ca624aa0f6c4170011079e084833483c3191444e88b706e201720e3c9d9071a33220d9c4d715062f120d3c3ab05d1069624081a108da0f2c1d881e681af1b4c06b41a1890221720c9c205038d062e0b7837b0735062600b890682f70fa41f281b2827313ec3e587890f861e6c3d181130c6e15dc1f285cf0aa903f60208003058e1f2c4df87c10b421f0c45782b10e961aac3a6845b03c207b436d86d711be00a407e804302ee33441a0813081fb034444d80d70196120c07e8141027105e666087cd0d661f2c3c487c112de1f0c39b8025008206a40d081a705fa05e40a489890316234419e86ef11fa2f7408586ab05ba18dc11d41798f8225bc281804103be14e40ad84d712fa1a1a0b6cc3309e60d1c0784035974e00d20b0c2d30c31055e237808707921454373409d986603c204ac09d02ad02261b88201072a1bb4079822f152101360f187bb133602fa01ac16d02c223a402688e7006a22d44758371008233043e0817912de2e844d9817b111e02543de8089114505ee02688e700821f044b78ba115f21f3435987cb0f120dc44068177073a13e413181970326234a0b6c16111d2013447388eb06e201044d5804d11ce058c1a0833f067612c401a88b506e2010440684dd09b613ac66087c30f921f043e587cd138a1d7c4b789bf0d662be41ce8263052a0644368871b01e21d5c3a9888f026205b447088d30812101427e83d082db013447380410752238c4698cab12e5058e1b8804118e605ec5d0416191d60dc402688e700820d0c4db89aa828b338401b413f9082158209ac57d06963462090c599026a06e437383c909d1047e27d86b8821f0d4c09f82a9031103de142816308860042077c99f06f90396658819081b7174415982ec814704843bd84c0806b0cf4155804d11ce01044758ba706e231cc57c8ba11366026c1cd8399028a0a5436880350f86272439b82cb0dde05d40bb855081370cf415587450e861c9439b82cb06621bbc134814d0136047c0724035809a33044734023810e118c28e40139186008c44f80351196004c445816d0e92052459640358046) (ReplayFast.packedGroup 6 0x5445a28c8b0156274a032c24b01da120c4e98ab710da038462e80c107aa2d4c03282a281db092c0c98617060a02bc19e83710c8e042c100832b0fca072c39b8331042a120c4e98c5d08ce068c06085130331015606480cf002e01642b580ed00aa02bc33281c102a235ac64586c70a6206e4373800b0a2e28cc1e38031031a069c17d40558296005c02c80c9019e015408081030c8e025c2b58c8306e20cf43a187410e6e25bc19886c70a62152c28b8a250d1a0f1c1fc81ec8203320c3a4878915e202c202ac0c9019e005c0a58647012e15ac258816b015e01540a880790cee064c0a18c8280ab005c04b814b0c8e03240b580af081605dc0b885e3051e040402a823f1a3e08e2080c14b0c8e048c0578c8306e21d0c39b810082d7102c25880cf00b215ac1b881c102a205ac091812f181505ae2f1817102d6090402a41c18026002c1e489a708dd05ae1b881710bc6015453c823519f5032600b8059012e052c0b8856b0cb6093c2be857b01fe0704258865d097e03c4064816b026202ba0b5c0b1102e05dc39489c90f121d0c539816b14ee0de40c240c980b201ec32d80ff0d8e14c46068437049a018c06489d28383052c127801700b2025c2b581c1015e06bc32387ff04f9070632d80ff026335ac0e04097802e0a3403d8189050205f4153813106e205dc305860f02e22c9c0ec80cf055a1fac3f687890d66025c13242ad8d16064c5354131854e0b1c146807b050205f40c4860b002e052c0b8840b06e209940988043016109960bb8239165a256c1cd834100a904c60bb87450e821b8c4b780f504ca04b4368813083833034363853103810a9e140860b00050a3e1a7835100a90a06140801700b215ac6b5428d83b2005c14680588383070416c405580aa1e842c7428d85560c6c0574281855602ba13fc53114650996323838504221a2212ecd3313c614e40ef8a3701d207ac6778bfb01cd08ee13a82650021013615d83130582097468e80e1168601320bdc07b01ee05f200bc503038e09fc2b580170123062412582790cfa052c3238503012204ec08980a908ce05ec145887903cf120c23f8bb707a626120bdc33b0312134c21d82750bb20044241847100f6307c572820e82270a44146803481532fbc59a80a9051502460c48371049609e433e833b029611bc23581ef052200d4082815d0266024408984830341044e1258371020e0564085410784f2092c01a81ed020a32ec033401d815e348c08540178312135c0a586470af215dc0b88371002e1f94106868d0c12182c2e485cb0a96152411d801986620ce414781e6802f06241b884d70a06071c0a586470af215dc27d81710ad61cdc39e801d0032041c2a782ad0226126c00b833106760a02089c4b1092619f419d8334820f06241b884d702e2052c2bb8579003a1a343f3879b0e7a1cdc32384fb0225007639e873709ae191c2e485cb0a96152408384b701e6065c084801d0c260ce200cc79b0e7a1cdc0c4837109ae052c32385790aee13ec0b8868d0fce0064089c55b054e086c25b808f065e0cb408980b08033140c0e380190cda1cf439b818906e2135c0a586470af213ec0b8854f055a1adc140849306720ae415b817a8503062426b814b0c8e0dc439b82ad0ff6042c34687eb0f121cf424d801706620cf4057826f037b2a9c03d4019829606243238503038e15e42bb84fb02e215ac140819304960dc40de867f09621dac00c87370e7a1e6c083868d0fda1acc153854f055a1fec24d86b70216042400b82d706620cf4057897704de05f4222807a855b184c24b8338854f156c24c821b08b203aa083c6470b92172c2a4849d0212041c123401983120dc42bc8171003106f60c483710496064c32385790aee05c419d81bd0fca083434686090c1617242e5854b0a920cc411dc73b0de61adc00e80f303cf04240cb41bd86e2191c2bc857702e21cdc10c80f103ce06f434641e78c8e152c0f38210837b1f9c0b8864706e208640de80b084331cf439b86b7020e35220dec79b0e7a1cdc323857909f6044c30982b9056e05ec2ad832f0039044e2bb8579022603cc27d83310666153c10c821b021208ec101819707760f3c1d740bd85560dc432380bd0fca083434686090a96152419881bd09310a0628181c702960624323827f0af215dc0b8856b0cf233cc33b833b015e12c413c84d706e202f400cc7830fca1a342e485cb003102f615587370e7a0cc437780bd0436116411d4017856e005a13fc14b020615b402c424f829615bc081422f824a345a0b7c4b3049d01d62298a0b00ea28fc0b7818504fe29920b4c4531416122c27c414786de0424326833506660e641cd822f0436184c15c8169028e05ec24f424f896e093a03ac45309ee2fac03a425d9a3a0a04160423784ba08da102c1dd04090a9624486588547122427342a189120fea08cc489023100d625680348523129c01a428b895600d2143ca1100690a1625280348507130c01a427b898e00d2088c111006909e6262803484eb139401a426987e600d2132c4e30069096e1fa803484ab0fbc01a424b8caa00d2124c657006908de11782e08457069420142098c9a0822038c38700e1009e01382a28103020413a42218ee2092a0d9c643036504d6320813484272ecc13c420f835a2a72103c53f1ab5055e3328156840b)) (q (ReplayFast.packedGroup 6 0x118406981510cca0052021c6530092243c57b83f1043e0042011c0130cca1dac13c80190046032c13782010c360ee4660864f029201043e0896f0b42262441088fd11ea234427d85a501fa05fc5404023802600643b5802312ee18ac173827909621f3435987cb137e1f044b7804105fa010c46f889b15d2136426a80d88047004c33284cd00ca117c01183ca80cb004c33284cd0ed609e4032803f00ce104a01fc2e3036a00fa033c0bd054201fc21d8aae80cb006400982790cca016c3b58461002b011c2f083d3082601dc0da81950a72005202dc0450c5619243e0896f09ae1aa201fc2e303760782009c0130ca619f42c9805a8027006400982bb04de00fc1258065008a226c46f88fd02ee019c55485a3115e18ac3e487cb0ebe26fc6018a3101a202d404380c508de066c28983b9078e317c5198c1118ce0ba40e583d7061e28dc151406791be09bc44d82bb11ea13ec03380b508de0b8c1dc819b12d9019e31587cb137e1f044b78177008228c40ad82fc80cb00fc125801900bf18ac021c7c112de0104106403f94d6004a011c3b10bc1004e00c87530082004c011863d0496052401888d111ea226c41088df11fa13ec0bb862b056233443e087cb0f9a2d241a0833f0b421e2435985a5073a05a412f87c10b421f0c4e281390406036c0e68577023a0a62018c149130d008e3a980130cf619f40a880230b5217dc2fa89610795004e009815100be168c30b8065012d008e23780cd02cd006601181f300460aec00b8019096209e43b5835d0cca01640ea826f12ee05f403d81770312135c03d80b1008613cc3c287230dc603d405a8adc8037002c2d683c905fe11ba00cc753003201ec00d8189005f0cec03c8a790e8225bc5c684d70331006e00c807b02ee005c0c4815100f219ec0c9803e8033052c0c4864700f605dc0b880b100320cec00583fd0b520dc453c87430e821d2439b896f0f121b1c53980590122135c10c820d0d1a182c0d085cb066204240c2821701e10066018805900460aec00c85ab0cea033401782e305be006c6714019804602c40a581890c8e01ec0bb801702e219f4125819306e2021405a807302fa010c07a86e10dca1b7c37189c50e6e1cf45d4896f0e8a1e14033868d088a30cc539860b003220a42a9821b077603aa039c2bb03d20c4403940858162062403d80170576254423782e302fa0ee40cd80430a1e1e3c3cb879912de1d84386868d18ce045c0fb40318046168c0188065819a09fa018c05f0b46021c23780c50a260f1c51981a70155008e011803100b7054406940238062194c011859300b6174c2b081ef0c35016e0db81890062164c085807b02ee016c25887a904f1016e08586530dce19f40ec833b0c9629e43a187410e6e25bc199897b020a095401a40318062062201fc1030162114c5b48a6e806300c403c802300b2040c0a5864702160ddc0d68cab0fca1e6c4a287ed0d661fac3c4873d0fce1cc43918b1b02fa00fc1f1801703aa05c40a8805b010a19ec13c876b00ca01ec065831c80cb0fa41f383e502ee089c1ce80651051021603c81030296191c65587e50f36251439e87e70e621c8c00b803f02e2092c0c983e507ce0fa4414852103a6019606d82370781016e1bb817106760e6c0c581750412041a018c03104f2042c4bd87e70e46008c00b814b00b2016c30d83b91051016e085803104f225ec3f5878909ae12c40de403180b6052c323810b06ee008c0ea801702e21d4c03d81770062092c0c981d9041e1f9c3f287eb0fda1cc43cd87890d6603541cd833f06820824108809c80631d4c0858377035a052c018806712f607b4145808508f607bc0df405b8296191c0858377035a008c0ea801702e2134c03387e70fca1fb4398873d0f361acc02d824b03b20cac3a9807b02ee035453c839d067e0d045b282d70ab2061c196808e80b7042c1bb81ad0296134c033802300631fb4359875300f605dc1cd833b0cfa1dd43b3867512c200ba011c665031200c432983a90b32055c090800b1246008c0774031829600c4081810b035a0ddc65587ed0d660544009833b001629e40e7807a8063168c02f805b0a620c14098806514660634336803080bf168c33286e702ae19f402f806105b626c20d8c2bb0362075a0edc2bb0612076c0748011105e03bc03b846308ea0fb20f5c89b09ae250208cc05f05760e2423783c501ce14340598d530231059e33a815080e7059c4f18073060e28dc0f58bfa83af075c417830b0416057c13b838e84030d7418e40bb812a02ea0f3c0630ed611ac09d867c833309e42698151033107064c481a2837f079c23741a384f201040a88a7d0333092c33b867b04ae0a44145893b094505ae2ac85570b920faa0b3c41319fa01da0aac617006a0a440ae8abc8287092412d856081c3032412a8225006a0a440ae80e08247171c0b340c98bba0322086c4330a4d04063438a9309e103b622985b281c300446768568819309a42b040c18a62290c60640bd87a60eda055c53105f5025e16f82e3037e063200bc01703110196298866f0a2d015607b807a802f015403d80c9019e005c02c809702960c1405781710ad60cf403284b10ed6133413c84cf045a135c05e85710206322c2988207049a145c21b8029078e119422f866b02aa05640864065860a15ac03286770cfa) (ReplayFast.packedGroup 6 0x357a016c005005901c601c807081a700142dd4037807200da067c0050229032e01c827c817b00e40e240bb800a3542006c039001902d600281c68163001451540a980720d5a053c0051aa902960028366814700e468a409f800a30e204ec0390f61026e00282f2813300e4654409780720d62048c0390339023e01c8d18811b00e44d9408b800a2072044c0390931021e00288fa810b001407f407f800a233a03ec005019d01d600288be80e70014480406b800a2422033c00511b9019601c833880ab00e41984025800a16e2010c00511e5007600288ac801f135c00e4009800a001c0078025007201540048007008233043e187c1138a272439b879b12de016c2a38d1507060e1403787150041016e00288f30bc623ec5b082130f9e2a346558267084e0ffc0a98348804300e41b8802080ab0024003805b007233043e18997029e067443a803919821f2c3c487c112de1f0c02a8041102203cc25a84d7163a2a0c09185e509e9016e0028009103a23cc6608b1d09be135c3e487cb0b8e2c0c3c4807511b9015601c85850972208a029c5a112de029a004c0050012009448440098012009600f8006801300240f48025000e00fe0028039103a01041b882ab067a31cc57c8ba11366026c41a803f0736098c14a871b053201440298cb90d960222027c377021d01262b581250492174c2b18561086209cc09b404380720e044d789b301b60392012c0050012017c484890300d604940028afb1211007601c87cb0f121f044b787c3132e2d7425a856b0201003e00f89088013001c00f8007000a06ac4564007800a00e445f88b7000e15fc3b440078ff2001c46081e9000a00e445888b7100222fc66087c30f82265c004865f0cc204bc25e8355007233043e085a112de1f0c4e2804101e61bf41588381135e003c06d81d08013001401c85a112de22c445b88bf0aea21f41c083590039001e46088b7000e33043e187c1132e25bc0028039117e200402083ad001234541108b3e800f001401c88bb118222dc40088bf008233043e187c1138a265c3cd83550ff207a42ed88b90eda049404f8c2d0d36102409780f1004a0d94003818303021b340b5848f0ab100fe18c8039800a2eca01ac0ed016100c60cb81910dda1bfc32589af137a0ac41c08144805f174c53f402b998200643e040298af208f4285402383f62002010c2ab067a1fdc527401d801e091200cc96f0b4207fc0b982ec802b28dc21a40138b7a050a005c2ed0e9a286c27f81e900ad001601081890016001400a894702a2004c26b85990ca6062405785d3191614c42b0819b0862008a009c005002a251c0098150802b00840c4800b000a005426b8371015e02c400c801d0d8e322c298819b144a115c011c371067a0aac1648d210e420a244b780a50bf9007600b810300f21ad4346401989ae0dc419e82ab0b5e168c3b5810300f21a343f387e50fd61fb439287370f121acc1658019016a274c00e401580420624002824b04f20054009848302a201ec017867a804300140108c8b033633740028021001623041b88987002714c42d18af319161b1c12582790cfa2f7c12980130266079c13685d3051611c4049852c804301141b88c730045007603d817702e202c401f817715e205bc1cf40198ca204245b3400580160074460818901c623d4022833d00721f0c3e58c9113921e24527802b0032194400240199042230432d824b04f200a400c889b09a605dc05c8020803b00d402480590016007405780310fce1fb439286b30f72320c0bd40318016007402a84d706e202bc34685bd00b6194c027803102fa07943d98043156e01ea02dc60709ae0dc4155833d02e2005c0a58a4502fa03dc03d81a102ee320c08487450e92084439187250f1221540b64055815e067c02a8002803b135c1b880af067a19240d2820f021600740cf87e70fca1fb40e4873104321acc04c80bb17ba035a027c65303be00c2024c05f0069010e63a804f0c3100d6005865b049609e400c84d3005200d403d8171015e01640bb833d19061d143a487250f12090c59481a9004100d60058cc10f8225bc12582790032134c045403197f60562014c2790496274c5ec81ef022500862798c330145006600c828b0522120c5db81ef08dd007600e810b07461c8200dc5bd03fd00661498290802704ec099802908dd002e009800b099a1d4c009801b006a07cc00c800b099a18ac3e589bf00421f3435987890f8225bc3e1873d0e6e0b9c19d804100620da41b8889b11be23f40bb8147007e036417e831103b6046201fc44909aa13da018c7c10f9a25bc359839b131200c201ac01b0576092c30c403182ee226a00dc01302920cec00c801b0062334444d401b8036034c0a880130016194c266835f04aa0a4401a815d0092243a00dc0130c9e052419d8019003633440f5401b8032004c00584cd0036052401f838b06be0d741258a070452058423781ef00520f140aa8291050e078411d85d9053624ba00ac01508d500fe022805b0c5625c40d14029806a2fbc14540238382011200ac24b022602a4233401380261dac01180d30cca13342678151002a032c10080290c36120c1e5804301be2ffa00ac0230ca629ac0098023002a133c06981510cca1dac01f8413008601f420985d307a6023200ac0230ca629ac00980230ed6))) (q (q (ReplayFast.packedGroup 6 0x1c0ec810b00b2002c0f4842513161f643e985c70e461cc44b780428017002401e80070ad615fc0128058801300140038102800b001c01e8005036e069408581890016002400b81d900321f4c68b40098026002a002c00b0a620024363801d000218640078591000a00a4005c007007a0624006807b001602141b88bab005a0122005c03d000e0624006807b0016042c17c8bab004e02d2006c007007a062400d81a5001a00f40038011003606940858189010a012468b80230fa5006e01d8011807a0d0c00887e5132e08bc4b380268023001c0c480850016006c008403d800e01f2000c069000100ee026800080730c6c000403780ee0002019c2c3000100be2098000804b35ac000402193c6000200fcd330001007615d80008023000429c8961162a104c05f8011014a349a008c539003a18042fc829d0022009200ec10d08ad002e12e8000800f001c035801f00e6002c053801d130e01aa00ecc73000201fc03580411956021c12484410c56249c413400b800e01ac02f8001000e002c034801d003e019c039806b0082000c04380cf0385002e003801f00e601ac0458041004228b43e187c10e6e25bc2d083ad005e01fc05382b116822ddc49289af137a025c04685bd024e01bc0c886f10e021c54019800b092a080c0c3806480670ac401b8187043a08cc0288b8e805f0104003806b145a1f044b7820d000e007c039806b145a1f044b787c30f362714020800300b500ae000831103be278c07b8bfb008e06c4073401f800e007c0358041005e01fc05382b1005500be000801f000e14c4035804100d233043e0896f15f216f449b8531010a289414f40298002004c29880090d8e018c066827b08de0f1c01981e3018a28f468382c2803f001c020806b00ce33043e0896f0f9a1acc3e189c506e201ac0468ba10042022c26b8b731926009c04380bb0052047c07881f904222bba003c12b1982001c4cc865d1625003e04282d8800f2c4468b80070072350466087c3132e2b6432e8162800f0004007801f0ad62d1c066827b08de0f1c28a8413000e0b8a00fc0010492003c00f802f078e24aa01cc001001e14c400480130d8e018c066827b08de0f1c66087c3132e00cc0dc80c5181a0cec2b58cbc80670004209828501662afc4eb8178805f000460b8315012a11ba009c531001209c4049802e801f003c092812a801f34d400740118002165c2ca85d30a720e4c5128b1512c2027c00880c301f1003e0198cc10f86265c56c800f01a612c400082490c3224ac12d8154801f00cc124800f0002015c1b6400f806633043e0896f001e092401c800104920114495801303fd00e60008d3313c631e44344033806633043e18997010a012468b40338bb60e2c00085390ba6149c4b08393162a34c4209823b14ba0a1c23d8165016603ec04140278002174c124800312562fec4b0825b0a7203744a1401f8492018414180e0801f0924064400997b60002001c2490005001e19d808e800729ac000c0070312000c0038103015e05c403e8001035a042c0db8027055209ac09485030e4a1cc402787430e82265c4b78cdb15b602441d6808d012e161409682468003001c013800902fa000c0038103015e01f4000878c8013001c057807d01ee00f403d836900021d0c4ad4007801233043e087cd12de1acc003889d0012230400188bb00ea010417b8af906861a145e540078012000c0038535008222ec4608cc10f8225bc1d687cd0d661f0c4cb80751002007c2cd8a8f015229a42de81dd040a2c546988141001d007e00488c1008200ca004c01f007201fc154800300e6002466087cd0d661f042d087c30e6e2724281804101aa026c19e8c2f149e08c402a4039803e002466087c112de010403580b100670bac57c40238906014a007c0a3032e21640794003804e000c304860b008201f40578189001e12d426b81af15b6032c3e9819b0e3202241f183371832001409e400f8006069401380ab01d201040c4827508fe0f4c063807d10da186403d8249002e2eaa006c4b50fa9000e0018189007202ba001c003001e01ac46084b50019003e01386c70006021429884d7001e33043e0896f12f62aac03f85bd1ac224dc1288d62801f009c3638003010a14c4512808108ae003c14f85bd036615ac0608602801f12d426b8531068608ac35685bd13d1000e001800f00d6007c460400f83d2178c007803f00e9003e01386c7040e09ec2988a25072608ec0088111051605e41248b3516ae146c68781fd1982046c0138531001e01b466087c112de1f0c4cb8023006622c445c8b73124a04d4056803a80db14c42e9806c807301f400087e50071025613d806280db1644124813e8087025c0214027801202bc02c807d02e206240d78027020615fc55687f50fb21f6c3ef817d0e4a2c0c359818b00da182c0d28099059203dc0d4807b14ee02e4341837903ea1de2036c00900b2009c057810300fa062455687d312de00e2013c5e3010a002403e81af015e016404a87430fca01b430581a5017a07a42ed80f7002e052c03d8cdb01321fcc0bb80b70fb202e41308723004e1c7205ec05900fa05f44f5804901790256000807c80db00240c480af00732dcc03e81710556000457c837117421cbc3a1842d19020964036809503e1002e01c800a800b001415240d5800a) (ReplayFast.packedGroup 3 0x3600180070295002e001803d000a001c1274003801200f4003800d001605f40c48003021606940ec838106860a5c6858071013a1d143a18741042a1cc439b896f19ce1d2c3e2818f011a025c06881cb020a0284019804b074200bc01b80b28007001c0c48007007a000c25a800d00722c9c03d400d807a0024003818900b2002c0be837100b9002e01e8007001a000408581890016289c003803d001200341a18001034a042c0c4800b03d232f44c58223110a1f643e985c70b8a0534398873500610036003800d00b20624007810b001200f44fa8874801f008400f815f0bbe00aa006c0070312000c0d2803d0012)) (q (ReplayFast.packedGroup 1 0x42a000c0030012002c01e8007000a062403c800f00020dfc0be400f807a00340048007000a000c02c818900f210943ed8b03181205f400f80150055) (ReplayFast.packedGroup 0 0x3800d0012002c0c48001006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472860 : (runProg 6 (evenMask 217) (s2472860,get4 s2472860 0) p2472860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h32 h44 h48 h52 h58 h64 h100 h106 h107 h112 h113 h115 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2472860 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3907,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,(R u6 Z1915 6),Z2910⟩,⟨⟨(R u71 Z313 71),Z4012,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u107 (R u106 Z2252 106) 107),Z3228⟩,⟨⟨Z578,Z4163,Z578,Z578⟩,Z1360,(R u57 Z2505 57),Z3505⟩,⟨(R u1 Z798 1),(R u29 Z1547 29),Z2765,Z3758⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3937 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z1958,Z3052⟩,⟨⟨(R u1 Z379 1),(R Z4036 u100 100),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1213 u96 96),Z2304,Z3321⟩,⟨(R u6 Z641 6),Z1417,(R u115 Z2626 115),Z3563⟩,⟨Z854,Z1640,Z2788,Z3817⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u6 Z1077 6),(R u71 Z2003 71),(R u57 Z3110 57)⟩,⟨⟨(R u106 Z451 106),(R Z4062 u127 127),(R u106 Z451 106),(R u106 Z451 106)⟩,(R u121 Z1257 121),(R Z2354 u42 42),Z3378⟩,⟨Z686,(R u32 (R u29 Z1484 29) 32),Z2688,Z3614⟩,⟨Z889,(R Z1715 u42 42),Z2809,Z3858⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3984,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R u106 Z2156 106),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u107 Z510 107),Z4133,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1319 u122 122),Z2398,Z3433⟩,⟨(R u71 Z730 71),(R (R Z1528 u93 93) u96 96),(R Z2747 u113 113),Z3658⟩,⟨(R u115 Z937 115),(R (R Z1825 u44 44) u52 52),(R Z2856 u127 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3915 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,(R u6 Z1923 6),(R u57 Z2921 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4016,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,Z2276,(R Z3233 u64 64)⟩,⟨⟨(R u29 Z596 29),(R Z4167 u127 127),(R u29 Z596 29),(R u29 Z596 29)⟩,(R Z1371 u123 123),(R (R Z2562 u52 52) u58 58),Z3512⟩,⟨(R u1 Z806 1),Z1553,Z2770,Z3762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3941,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1055 u69 69) u93 93),(R u7 Z1976 7),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),(R Z2324 u105 105),Z3328⟩,⟨(R u6 Z648 6),(R Z1426 u96 96),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3569⟩,⟨Z863,(R u1 Z1655 1),Z2793,Z3825⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3972,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1091 70),(R u48 Z2016 48),(R u57 Z3117 57)⟩,⟨⟨(R u106 Z460 106),Z4072,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1291 u28 28) u58 58),Z2363,Z3385⟩,⟨(R u7 Z697 7),(R u29 Z1488 29),Z2703,Z3618⟩,⟨Z897,(R u106 Z1736 106),Z2820,Z3862⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3992 u100 100),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u106 (R Z2165 u105 105) 106),Z3186⟩,⟨⟨(R u107 Z519 107),Z4138,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1339,(R u48 Z2437 48),Z3439⟩,⟨(R u32 Z742 32),Z1534,(R Z2752 u113 113),Z3674⟩,⟨Z951,Z1869,Z2869,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,(R u70 Z1938 70),(R u57 Z2927 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4025,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1174 32),Z2283,Z3301⟩,⟨Z610,Z1403,Z2579,Z3521⟩,⟨(R u65 Z826 65),(R (R Z1586 u93 93) u127 127),Z2780,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),(R u71 Z1988 71),Z3097⟩,⟨⟨(R u65 Z411 65),Z4048,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 (R u29 Z1229 29) 57),Z2329,Z3337⟩,⟨(R u70 Z664 70),(R u29 Z1450 29),(R u115 Z2674 115),Z3575⟩,⟨Z873,(R u65 Z1670 65),Z2800,Z3829⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3976,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),(R u48 Z2025 48),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z474,(R Z4076 u127 127),Z474,Z474⟩,Z1297,(R Z2379 u112 112),Z3412⟩,⟨(R u7 Z704 7),(R u32 Z1493 32),Z2713,Z3632⟩,⟨(R Z921 u51 51),(R (R Z1772 u43 43) u51 51),(R Z2832 u51 51),Z3868⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4002,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1132,(R u107 Z2201 107),Z3198⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4150,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1346 u28 28),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3446⟩,⟨(R u32 Z751 32),(R u32 (R u29 Z1538 29) 32),Z2756,Z3697⟩,⟨(R Z972 u28 28),Z1890,(R (R Z2884 u52 52) u64 64),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3933,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1019 29),(R u70 Z1947 70),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z370 1),Z4030,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1186,Z2297,Z3317⟩,⟨(R (R Z630 u69 69) u93 93),Z1410,(R (R Z2589 u113 113) u122 122),Z3539⟩,⟨(R Z840 u113 113),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2784,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1071 6),(R u71 Z1997 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z433,Z4058,Z433,Z433⟩,(R u57 (R u29 Z1235 29) 57),Z2337,Z3372⟩,⟨(R u70 Z674 70),(R u29 Z1454 29),(R u115 Z2680 115),Z3593⟩,⟨Z880,Z1693,Z2804,Z3833⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3980,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,(R u57 Z2081 57),(R (R Z3155 u93 93) u127 127)⟩,⟨⟨(R Z500 u43 43),(R Z4109 u100 100),(R Z500 u43 43),(R Z500 u43 43)⟩,Z1309,(R u48 Z2386 48),Z3422⟩,⟨(R u71 Z723 71),Z1499,Z2725,Z3651⟩,⟨(R u115 Z928 115),(R (R Z1820 u44 44) u52 52),(R u115 Z2838 115),Z3876⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4008,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z3206 u122 122)⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,Z1351,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3495⟩,⟨(R (R Z789 u96 96) u112 112),(R u32 Z1543 32),Z2760,Z3739⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1901 u69 69),Z2906,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3908,(R u1 Z11 1),(R u1 Z11 1)⟩,Z986,(R u6 Z1918 6),Z2911⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4013 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u107 (R u106 Z2253 106) 107),Z3229⟩,⟨⟨Z579,(R Z4164 u127 127),Z579,Z579⟩,Z1362,Z2541,Z3508⟩,⟨(R u1 Z800 1),(R u29 Z1549 29),Z2766,Z3759⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3938 u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1043,(R u7 Z1967 7),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4039,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1214 u96 96),Z2305,Z3322⟩,⟨(R u6 Z642 6),Z1421,(R u115 Z2630 115),Z3564⟩,⟨Z856,(R u1 Z1644 1),Z2790,Z3821⟩⟩,⟨⟨⟨Z161,Z3965,Z161,Z161⟩,Z1079,(R u71 Z2004 71),(R u57 Z3111 57)⟩,⟨⟨Z453,(R Z4065 u100 100),Z453,Z453⟩,(R u121 Z1258 121),(R u106 Z2360 106),Z3380⟩,⟨(R u7 Z688 7),(R u32 (R u29 Z1485 29) 32),Z2691,Z3615⟩,⟨Z892,(R Z1718 u42 42),Z2810,Z3859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3985,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),(R u106 Z2158 106),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R Z1320 u122 122),(R u107 Z2419 107),Z3434⟩,⟨(R u71 Z732 71),(R (R Z1529 u93 93) u96 96),(R Z2748 u113 113),Z3660⟩,⟨(R u115 Z939 115),Z1852,Z2859,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3916 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,(R u6 Z1925 6),(R u57 Z2922 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4017,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1168 32),Z2277,(R Z3234 u64 64)⟩,⟨(R u29 Z599 29),(R Z1372 u123 123),(R (R Z2563 u52 52) u58 58),Z3514⟩,⟨Z814,(R (R (R Z1582 u93 93) u96 96) u127 127),Z2771,Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3942,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1056 u69 69) u93 93),(R u7 Z1977 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z402 65),Z4045,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 (R u29 Z1223 29) 57),(R Z2325 u105 105),Z3331⟩,⟨(R u6 Z650 6),(R Z1427 u96 96),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3570⟩,⟨Z866,(R u1 Z1656 1),Z2794,Z3826⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3973,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u48 Z2019 48),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u106 Z463 106),Z4073,(R u106 Z463 106),(R u106 Z463 106)⟩,(R (R Z1292 u28 28) u58 58),Z2365,Z3386⟩,⟨(R u7 Z700 7),(R u29 Z1490 29),Z2704,Z3619⟩,⟨Z898,(R Z1742 u100 100),Z2821,Z3863⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3997,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3187⟩,⟨⟨Z521,(R Z4139 u127 127),Z521,Z521⟩,(R Z1343 u28 28),(R u48 Z2439 48),Z3441⟩,⟨(R u32 Z745 32),(R u32 (R u29 Z1535 29) 32),Z2753,Z3677⟩,⟨Z952,(R Z1874 u5 5),(R (R Z2880 u52 52) u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1003,(R u70 Z1940 70),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4027,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1176,Z2285,(R (R (R Z3313 u96 96) u112 112) u127 127)⟩,⟨Z613,Z1404,Z2583,Z3522⟩,⟨(R u65 Z830 65),(R u32 Z1595 32),Z2781,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1065 6),(R u71 Z1991 71),Z3098⟩,⟨⟨(R Z417 u105 105),(R Z4051 u100 100),(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1231 57),(R u48 Z2331 48),Z3339⟩,⟨(R u70 Z667 70),(R u29 Z1451 29),(R u115 Z2675 115),Z3578⟩,⟨Z875,(R u65 Z1673 65),Z2801,Z3830⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3977 u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),(R u48 Z2028 48),(R u121 Z3136 121)⟩,⟨⟨Z477,(R Z4104 u100 100),Z477,Z477⟩,Z1301,Z2382,Z3413⟩,⟨(R u7 Z706 7),(R u32 Z1494 32),Z2716,Z3635⟩,⟨(R Z923 u51 51),(R u115 (R u107 Z1786 107) 115),(R u115 Z2833 115),Z3873⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4005,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),(R u107 Z2203 107),Z3200⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4151,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1347 u28 28),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3479⟩,⟨(R u48 Z752 48),(R u32 Z1539 32),Z2757,Z3701⟩,⟨(R (R Z973 u28 28) u52 52),Z1892,(R (R Z2885 u52 52) u64 64),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3934,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u29 Z1022 29),(R u70 Z1949 70),(R u57 Z3000 57)⟩,⟨⟨(R u1 Z373 1),(R Z4031 u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1196,Z2299,Z3318⟩,⟨Z633,Z1411,(R (R Z2591 u113 113) u122 122),Z3545⟩,⟨Z845,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2785,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3955 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),(R u71 Z1999 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z443 u42 42),Z4059,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u121 Z1246 121),Z2339,Z3373⟩,⟨(R u70 Z676 70),Z1481,(R u115 Z2682 115),Z3595⟩,⟨Z882,Z1696,Z2805,Z3835⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3981,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R u57 Z2083 57),Z3158⟩,⟨⟨(R u107 Z504 107),(R Z4110 u100 100),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1312,(R u48 Z2390 48),Z3424⟩,⟨(R u71 Z726 71),Z1500,Z2726,Z3653⟩,⟨Z929,(R Z1821 u44 44),(R u115 Z2839 115),Z3877⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4009,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z3207 u122 122)⟩,⟨⟨Z566,Z4160,Z566,Z566⟩,Z1353,(R u57 Z2493 57),Z3498⟩,⟨(R (R Z791 u96 96) u112 112),(R u32 Z1544 32),Z2761,Z3746⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1902 u69 69),Z2907,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R u6 Z1920 6),(R u57 Z2919 57)⟩,⟨⟨Z315,(R Z4014 u127 127),Z315,Z315⟩,(R u71 Z1156 71),(R u107 Z2259 107),Z3231⟩,⟨⟨Z580,Z4165,Z580,Z580⟩,Z1365,Z2548,Z3509⟩,⟨(R u1 Z802 1),(R u29 Z1550 29),Z2767,Z3760⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3939,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1051 u69 69) u93 93),(R u7 Z1968 7),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z386 1),Z4041,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1215 u96 96),Z2318,Z3323⟩,⟨(R u6 Z644 6),(R Z1422 u96 96),(R u115 Z2639 115),Z3566⟩,⟨Z858,(R u1 Z1647 1),Z2791,Z3823⟩⟩,⟨⟨⟨Z162,Z3969,Z162,Z162⟩,(R u70 Z1086 70),Z2011,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u106 Z454 106),Z4068,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1263 u93 93),(R u106 Z2361 106),Z3382⟩,⟨(R u7 Z694 7),(R u29 Z1486 29),(R Z2699 u100 100),Z3616⟩,⟨Z894,(R u106 Z1724 106),Z2814,Z3860⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3986,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),(R u106 Z2161 106),(R Z3182 u64 64)⟩,⟨⟨(R u107 Z513 107),Z4136,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1321 u122 122),(R u107 Z2421 107),Z3436⟩,⟨Z735,(R (R Z1530 u93 93) u96 96),(R Z2749 u113 113),Z3661⟩,⟨(R u115 Z942 115),Z1860,Z2862,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3921,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,Z1926,(R u57 Z2923 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4020 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,Z2278,(R Z3235 u64 64)⟩,⟨(R Z602 u5 5),(R Z1373 u123 123),(R (R Z2565 u52 52) u58 58),Z3515⟩,⟨(R u65 Z821 65),(R (R (R Z1583 u93 93) u96 96) u127 127),Z2776,Z3764⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3943,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u7 Z1978 7),Z3095⟩,⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),(R Z2327 u105 105),Z3333⟩,⟨(R u6 Z651 6),(R u29 Z1436 29),(R (R u115 Z2645 115) u123 123),Z3572⟩,⟨Z868,(R u1 Z1659 1),Z2796,Z3827⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3974,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u48 Z2022 48),(R u57 Z3122 57)⟩,⟨⟨(R u106 Z466 106),Z4074,(R u106 Z466 106),(R u106 Z466 106)⟩,(R (R Z1293 u28 28) u58 58),(R u106 Z2372 106),Z3388⟩,⟨(R u7 Z701 7),(R u29 Z1491 29),Z2707,Z3620⟩,⟨Z900,Z1746,(R Z2829 u51 51),Z3864⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3998,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3188⟩,⟨⟨Z527,Z4148,Z527,Z527⟩,(R Z1344 u28 28),(R u48 Z2444 48),Z3443⟩,⟨(R u48 Z746 48),(R u32 (R u29 Z1536 29) 32),Z2754,Z3682⟩,⟨Z957,Z1879,(R (R Z2881 u52 52) u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1004,(R u70 Z1941 70),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4028,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1178 32),Z2289,(R (R (R Z3314 u96 96) u112 112) u127 127)⟩,⟨Z619,Z1405,Z2586,Z3524⟩,⟨(R u65 Z832 65),(R u32 Z1601 32),Z2782,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1067 6),(R u71 Z1993 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z421,Z4054,Z421,Z421⟩,(R u57 Z1232 57),(R u48 Z2332 48),Z3341⟩,⟨(R u70 Z668 70),(R u29 Z1452 29),(R u115 Z2677 115),Z3589⟩,⟨Z876,(R u65 Z1679 65),Z2802,Z3831⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3978 u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),Z2034,(R u121 Z3137 121)⟩,⟨⟨Z480,(R Z4106 u100 100),Z480,Z480⟩,Z1303,(R u48 Z2384 48),Z3415⟩,⟨(R u71 Z717 71),(R u32 Z1496 32),Z2721,Z3641⟩,⟨(R Z924 u51 51),(R u115 (R u107 Z1789 107) 115),Z2835,Z3874⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4006,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),(R u107 Z2205 107),Z3204⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z4152 u127 127),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1348,(R (R u48 Z2459 48) u64 64),Z3488⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1540 32),Z2758,Z3733⟩,⟨(R Z974 u52 52),Z1895,Z2887,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1027 u5 5),(R u70 Z1950 70),(R u57 Z3003 57)⟩,⟨⟨(R u1 Z376 1),Z4032,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1202,Z2300,Z3319⟩,⟨(R u6 Z635 6),Z1415,(R (R Z2592 u113 113) u122 122),Z3546⟩,⟨Z847,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2786,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3956 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),(R u71 Z2000 71),Z3105⟩,⟨⟨(R Z446 u42 42),Z4060,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u121 Z1251 121),(R u48 Z2343 48),Z3375⟩,⟨(R u70 Z677 70),(R u32 (R u29 Z1482 29) 32),Z2684,Z3596⟩,⟨Z884,Z1699,Z2806,Z3837⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3982,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R (R Z2086 u42 42) u43 43),Z3178⟩,⟨⟨Z506,(R Z4111 u100 100),Z506,Z506⟩,(R Z1317 u122 122),(R u48 Z2392 48),Z3425⟩,⟨(R u71 Z727 71),Z1525,Z2729,Z3654⟩,⟨(R u115 Z931 115),(R (R Z1823 u44 44) u52 52),(R u115 Z2844 115),Z3878⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4010,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z3209 u122 122)⟩,⟨⟨Z575,(R Z4161 u127 127),Z575,Z575⟩,Z1354,(R u57 Z2496 57),Z3500⟩,⟨Z792,(R u29 Z1545 29),Z2762,Z3749⟩,⟨Z978,Z1905,Z2908,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3910,(R u1 Z17 1),(R u1 Z17 1)⟩,Z992,(R u6 Z1921 6),(R u57 Z2920 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4015,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u106 Z2265 106),(R Z3232 u64 64)⟩,⟨⟨(R u29 Z590 29),(R Z4166 u127 127),(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1370 u123 123),Z2560,Z3510⟩,⟨(R u1 Z804 1),Z1552,Z2768,Z3761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3940,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1054 u69 69) u93 93),(R u7 Z1973 7),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1216,(R Z2323 u105 105),Z3327⟩,⟨(R u6 Z647 6),(R Z1423 u96 96),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3568⟩,⟨Z860,(R u1 Z1649 1),Z2792,Z3824⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3971,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1089 70),(R u48 Z2013 48),(R u57 Z3116 57)⟩,⟨⟨(R u106 Z457 106),Z4070,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1269,(R u106 Z2362 106),Z3384⟩,⟨(R u7 Z695 7),(R u29 Z1487 29),Z2700,Z3617⟩,⟨Z896,(R u106 Z1727 106),Z2815,Z3861⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3991 u100 100),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u107 Z516 107),Z4137,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1322,(R (R Z2432 u112 112) u127 127),Z3437⟩,⟨Z739,(R (R Z1531 u93 93) u96 96),(R Z2751 u113 113),Z3663⟩,⟨Z945,Z1866,Z2863,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3922,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,(R u70 Z1935 70),(R u57 Z2925 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4023,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1172 32),Z2281,(R Z3236 u64 64)⟩,⟨Z607,(R Z1374 u123 123),(R (R Z2567 u52 52) u58 58),Z3517⟩,⟨(R u65 Z824 65),(R (R (R Z1584 u93 93) u96 96) u127 127),Z2779,Z3775⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3944,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),Z1979,Z3096⟩,⟨⟨(R u65 Z408 65),(R Z4047 u127 127),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1226 57),(R Z2328 u105 105),Z3335⟩,⟨(R u6 Z653 6),(R u29 Z1445 29),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3574⟩,⟨Z872,Z1661,Z2797,Z3828⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3975,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),Z2023,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z468,Z4075,Z468,Z468⟩,(R (R Z1295 u28 28) u58 58),(R u106 Z2374 106),Z3390⟩,⟨(R u7 Z703 7),(R u32 Z1492 32),Z2710,Z3625⟩,⟨Z903,Z1747,(R Z2831 u51 51),Z3866⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4001,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1130 7),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3193⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4149,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1345 u28 28),(R u48 Z2450 48),Z3445⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 (R u29 Z1537 29) 32),Z2755,Z3690⟩,⟨Z963,Z1886,(R Z2882 u52 52),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1013 29),(R u70 Z1944 70),(R u121 Z2941 121)⟩,⟨⟨Z368,Z4029,Z368,Z368⟩,(R u32 Z1181 32),Z2294,(R (R (R Z3315 u96 96) u112 112) u127 127)⟩,⟨(R (R Z627 u69 69) u93 93),Z1409,(R (R Z2588 u113 113) u122 122),Z3531⟩,⟨(R u65 Z835 65),(R u32 (R Z1608 u28 28) 32),Z2783,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),(R u71 Z1994 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z424,Z4056,Z424,Z424⟩,(R u57 (R u29 Z1234 29) 57),(R u48 Z2333 48),Z3351⟩,⟨(R u70 Z670 70),(R u29 Z1453 29),(R u115 Z2678 115),Z3591⟩,⟨Z878,(R (R Z1687 u105 105) u113 113),Z2803,Z3832⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3979,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R (R Z2059 u100 100) u112 112),(R u121 Z3148 121)⟩,⟨⟨(R Z496 u43 43),(R Z4108 u100 100),(R Z496 u43 43),(R Z496 u43 43)⟩,Z1307,(R u48 Z2385 48),Z3417⟩,⟨(R u71 Z721 71),(R u32 Z1497 32),Z2722,Z3645⟩,⟨Z926,Z1806,Z2836,Z3875⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4007,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u107 Z2214 107),(R Z3205 u122 122)⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,Z1349,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3491⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1541 32),Z2759,Z3735⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1900 u69 69),Z2896,Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,Z1034,(R u70 Z1951 70),(R u57 Z3012 57)⟩,⟨⟨(R u1 Z377 1),Z4033,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1210 u96 96),Z2302,Z3320⟩,⟨(R u6 Z638 6),Z1416,(R Z2593 u122 122),Z3550⟩,⟨Z849,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2787,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),(R u71 Z2002 71),(R u57 Z3106 57)⟩,⟨⟨Z450,Z4061,Z450,Z450⟩,(R u121 Z1252 121),(R u48 Z2345 48),Z3376⟩,⟨(R u70 Z679 70),(R u32 (R u29 Z1483 29) 32),Z2686,Z3613⟩,⟨Z886,Z1705,Z2808,Z3854⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3983,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R u106 Z2154 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u107 Z507 107),(R (R Z4112 u100 100) u127 127),(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1318 u122 122),Z2396,Z3432⟩,⟨(R u71 Z729 71),Z1526,Z2742,Z3656⟩,⟨(R u115 Z933 115),(R (R Z1824 u44 44) u52 52),(R u115 Z2845 115),Z3879⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4011,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z3210 u122 122)⟩,⟨⟨Z577,Z4162,Z577,Z577⟩,Z1356,(R u57 Z2497 57),Z3501⟩,⟨(R u1 Z795 1),(R u29 Z1546 29),Z2764,Z3756⟩,⟨Z979,(R u6 Z1912 6),Z2909,Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472860 ok2472860)
