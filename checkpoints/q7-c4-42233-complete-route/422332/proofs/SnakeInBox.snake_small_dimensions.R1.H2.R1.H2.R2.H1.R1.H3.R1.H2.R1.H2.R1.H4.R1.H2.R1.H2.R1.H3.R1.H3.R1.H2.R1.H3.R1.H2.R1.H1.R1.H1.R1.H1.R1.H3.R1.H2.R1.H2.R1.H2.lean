import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 1679437) (lf 1859795)) (node (node (lf 1695903) (lf 12080783412) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 122060287819926) (lf 141304358985967)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 833265998702641304) (lf 59930162520133) (lf 3178789)) (node (lf 6644097059) (lf 1441185969645944864) (lf 68726792478821) (lf 3375445))) (node (node (node (lf 565253) (lf 12080021509) (lf 565253) (lf 565253)) (lf 4094042157) (lf 7449747535) (lf 136904835801273)) (node (node (lf 1812127763) (lf 17046839422) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 8191345281055680184474) (lf 17249059064)) (node (lf 4093878293) (lf 1024061) (lf 1044961022799544484) (lf 3260715)) (node (lf 55528357437477) (lf 15235375299) (lf 139104127639757) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 17046683653) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 5436448841) (lf 17114833147)) (node (node (lf 3557007381) (lf 128654135607336) (lf 3557007381) (lf 3557007381)) (lf 846776247694688404) (lf 8523603999) (lf 3383707)) (node (lf 4228128799) (lf 138551150149804) (lf 16712016101) (lf 3359035)) (node (lf 6641602578041397330052) (lf 1026932878448541828) (lf 13503584176538449985582) (lf 3211631))) (node (node (node (lf 1417373) (lf 14630838362) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 22817685572) (lf 141304224522429)) (node (node (lf 12282175639) (lf 136351656640566) (lf 12282175639) (lf 12282175639)) (lf 105015642742935) (lf 7181475939) (lf 3326223)) (node (lf 14966841503) (lf 8523341871) (lf 109412288176133265261412394) (lf 3227975)) (node (lf 1384489) (lf 43435877294147) (lf 202317522141232) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 7181033515) (lf 5436448837) (lf 8523817079)) (node (node (lf 139273) (lf 1187912) (lf 139273) (lf 139273)) (lf 3557187603) (lf 1794139) (lf 141304358887615)) (node (node (lf 6107160603) (lf 139653681234026) (lf 6107160603) (lf 6107160603)) (lf 4094058523) (lf 1603340847750594628) (lf 3162407)) (node (lf 12013838499) (lf 5033730115) (lf 68726792478765) (lf 3490133))) (node (node (node (lf 1613957) (lf 589829) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 7449731143) (lf 136904768684216)) (node (node (lf 12013707411) (lf 10201137176) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 9224371956382669815962) (lf 3195139)) (node (lf 12684861595) (lf 8389107757) (lf 15638225095) (lf 3375413)) (node (lf 88255274378863047984037892) (lf 4899512387) (lf 1067481769849749676) (lf 3539297))) (node (node (node (lf 237585) (lf 1187975) (lf 237585) (lf 237585)) (lf 7449485359) (lf 1728595) (lf 17114816731)) (node (node (lf 702645114753925252) (lf 100067638165556) (lf 702645114753925252) (lf 702645114753925252)) (lf 34638307581975) (lf 14967070879) (lf 3260681)) (node (lf 6375596055) (lf 1564735) (lf 136355080077480) (lf 3522875)) (node (lf 30239321546787) (lf 1630279) (lf 140203773485231) (lf 3408241))) (node (node (node (lf 253969) (lf 15704580202) (lf 253969) (lf 253969)) (lf 16040583343) (lf 14967054547) (lf 1139548160517701820)) (node (node (lf 12282224791) (lf 15301640264) (lf 12282224791) (lf 12282224791)) (lf 855785096552431766) (lf 7181459491) (lf 3277079)) (node (lf 270367) (lf 140200551833775) (lf 131407546245323) (lf 3408201)) (node (lf 1333088032240467976) (lf 58829979607107) (lf 974931) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 1106053) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 13758980293) (lf 25233924214)) (node (node (lf 1187977) (lf 15302008932) (lf 1187977) (lf 1187977)) (lf 417827) (lf 12765696389844702937114) (lf 140204578693311)) (node (lf 120407060603027) (lf 11585104751533025017882) (lf 1603340847750348836) (lf 3375401)) (node (lf 12013887651) (lf 6644392003) (lf 8389501005) (lf 3440987))) (node (node (node (lf 319495) (lf 15301640197) (lf 319495) (lf 319495)) (lf 15906218155) (lf 16040714443) (lf 8389615707)) (node (node (lf 12013756563) (lf 136349643374616) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 121510666272924) (lf 3293443)) (node (lf 14832378013) (lf 8389107765) (lf 16040878279) (lf 3506485)) (node (lf 125905424130211) (lf 6778560579) (lf 1957999) (lf 3424613))) (node (node (node (lf 630829) (lf 11275395112) (lf 630829) (lf 630829)) (lf 4228243495) (lf 6107586627) (lf 1711436586065690684)) (node (node (lf 30238650343447) (lf 128654940913716) (lf 30238650343447) (lf 30238650343447)) (lf 11437512780695877238806) (lf 1144036915530023070) (lf 3260685)) (node (lf 10805829783) (lf 1040447) (lf 61030211084331) (lf 3440961)) (node (lf 100616656707747) (lf 1630403) (lf 7449976913) (lf 3506545))) (node (node (node (lf 9961593105864873607174) (lf 16912539772) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719401) (lf 14564253847) (lf 69826975227999)) (node (node (lf 1261025489527685140) (lf 17046683720) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614297269) (lf 15369789635) (lf 3490073)) (node (lf 270361) (lf 139650796011678) (lf 9224444023324234301610) (lf 3539273)) (node (lf 128105521160359) (lf 120410282221763) (lf 1007667) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 10200743941) (lf 1089541) (lf 1089541)) (lf 3288703019) (lf 15906480325) (lf 3080313)) (node (node (lf 1543675923) (lf 16644186232) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 138003676373211) (lf 1153061708313116862)) (node (lf 1946378261) (lf 1548349) (lf 130307766132933) (lf 3506473)) (node (lf 29139809902627) (lf 15235326147) (lf 110016824868412175078228012) (lf 3277151))) (node (node (node (lf 1368199) (lf 16643981317) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 5436465229) (lf 1040507)) (node (node (lf 1946329107) (lf 100066832859176) (lf 1946329107) (lf 1946329107)) (lf 103915996881045) (lf 6376087631) (lf 3449251)) (node (lf 8117414157133615939732) (lf 68723570810909) (lf 130857454813350) (lf 3424567)) (node (lf 99517413531813) (lf 6778626117) (lf 8523735119) (lf 3359083))) (node (node (node (lf 1679505) (lf 12214919222) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 1728659) (lf 141304224768237)) (node (node (lf 100615582834835) (lf 12214403126) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091735) (lf 193520355377184) (lf 3211535)) (node (lf 12819095707) (lf 8523341855) (lf 58830516477995) (lf 3547567)) (node (lf 11745419427) (lf 1477220814650114056) (lf 202317522370640) (lf 3424627))) (node (node (node (lf 1302663) (lf 10201735192) (lf 1302663) (lf 1302663)) (lf 401453) (lf 14966907031) (lf 14093884496544902529086)) (node (node (lf 6789122479188201341064) (lf 138553095848026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 1859747) (lf 3244315)) (node (lf 2885984291) (lf 4094042145) (lf 7315742821) (lf 3391821)) (node (lf 8560118009301034123428) (lf 129207314768067) (lf 13651140118577370775602) (lf 3473789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 5436448843) (lf 1859763)) (node (node (lf 1695919) (lf 12214255633) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 122059885166742) (lf 141304358985951)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 1116994424628740264) (lf 59930162520101) (lf 3195173)) (node (lf 6644129827) (lf 175926021586976) (lf 59930565189709) (lf 3391829))) (node (node (node (lf 1122437) (lf 12080685108) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 5302214727) (lf 140754200363224)) (node (node (lf 5570224147) (lf 92369177608216) (lf 5570224147) (lf 5570224147)) (lf 29140480991253) (lf 9224371956933029675162) (lf 17249042680)) (node (lf 10478020867438799962132) (lf 4094074925) (lf 1062975421309026468) (lf 3309867)) (node (lf 55528894308389) (lf 8338874188302428700867) (lf 139104127639725) (lf 3473761))) (node (node (node (lf 79791760605864921497911300) (lf 17046741118) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719403) (lf 5436448841) (lf 16980599019)) (node (node (lf 83417800140907063963435012) (lf 136350717116456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 12913288357382577569822) (lf 3178761)) (node (lf 6375612447) (lf 138551150149788) (lf 15638241449) (lf 3391803)) (node (lf 8412490009117514285188) (lf 125357547602052) (lf 17114718443) (lf 3285391))) (node (node (node (lf 1679517) (lf 15301640199) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 22817685524) (lf 1153060609606910172)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530086) (lf 6778806339) (lf 3277077)) (node (lf 8191210140627843104918) (lf 8523341855) (lf 109412288167125515646877738) (lf 3260743)) (node (lf 26940786663461) (lf 50032947060803) (lf 202317387923504) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 7181000739) (lf 7315529805) (lf 8121147447)) (node (node (lf 270353) (lf 14630469649) (lf 270353) (lf 270353)) (lf 450611) (lf 52232909905947) (lf 141304358756543)) (node (node (lf 6107127827) (lf 138555109113976) (lf 6107127827) (lf 6107127827)) (lf 4093992987) (lf 1603340847750594596) (lf 3211559)) (node (lf 15235063971) (lf 5570601027) (lf 8389501029) (lf 3539285))) (node (node (node (lf 1105927) (lf 1089608) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 7449862223) (lf 2056315)) (node (node (lf 14161191059) (lf 119856968712216) (lf 14161191059) (lf 14161191059)) (lf 11363464594523139899412) (lf 139103053766861) (lf 3219847)) (node (lf 14832345243) (lf 8389107741) (lf 15638225063) (lf 3391797)) (node (lf 88255274414894044026257412) (lf 55530236715075) (lf 1135037413930401964) (lf 3309923))) (node (node (node (lf 368657) (lf 10200743943) (lf 368657) (lf 368657)) (lf 3154468903) (lf 745555) (lf 16846250203)) (node (node (lf 810733704834072708) (lf 12080185396) (lf 810733704834072708) (lf 810733704834072708)) (lf 11437260579116744491030) (lf 140202699612367) (lf 3178765)) (node (lf 6375858207) (lf 516151) (lf 1925227) (lf 3350935)) (node (lf 30239724216359) (lf 1468216364241534982) (lf 17114718415) (lf 3441009))) (node (node (node (lf 385041) (lf 16643981319) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 14564352199) (lf 2089087)) (node (node (lf 6715326495144419672198) (lf 15704342600) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 13060772240729089523746) (lf 3408153)) (node (lf 2214830105) (lf 140200551833759) (lf 9224444023324234498250) (lf 3424585)) (node (lf 1333091880732508168) (lf 12175256455500821782594) (lf 974899) (lf 3539321)))) (node (node (node (node (lf 1597587) (lf 1187845) (lf 1597587) (lf 1597587)) (lf 95669055742114) (lf 14832738507) (lf 25233924214)) (node (node (lf 1319057) (lf 15704342545) (lf 1319057) (lf 1319057)) (lf 417811) (lf 12765696388194831515674) (lf 1153061709118554334)) (node (lf 120407194820755) (lf 11585104751533024952346) (lf 130307766132963) (lf 3408169)) (node (lf 15235113123) (lf 13356277955) (lf 8389500973) (lf 3490139))) (node (node (node (lf 581639) (lf 15301910628) (lf 581639) (lf 581639)) (lf 11879686309) (lf 14966972615) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996995733) (lf 138553297944732) (lf 3326211)) (node (lf 12684861589) (lf 8389107757) (lf 15235342503) (lf 3522869)) (node (lf 99517413499043) (lf 5167980613) (lf 8523735147) (lf 3457381))) (node (node (node (lf 9887797121271134814212) (lf 12080021511) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 6107586579) (lf 208915598884924)) (node (node (lf 30238650327059) (lf 136351522422836) (lf 30238650327059) (lf 30238650327059)) (lf 93696104730988573316399126) (lf 6376005665) (lf 3293453)) (node (lf 12819112095) (lf 4228309039) (lf 59930565173323) (lf 3473729)) (node (lf 11342766243) (lf 1695943) (lf 7449976881) (lf 3539313))) (node (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (lf 401455) (lf 14967005383) (lf 69826975096895)) (node (node (lf 1261021641035644936) (lf 125358956118106) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107875993) (lf 15369789603) (lf 3522841)) (node (lf 88521290514576) (lf 139650795946142) (lf 9224435015574619766954) (lf 3162443)) (node (lf 128104447402121) (lf 129207314784459) (lf 811091) (lf 3391869)))) (node (node (node (node (lf 73733) (lf 10201636888) (lf 73733) (lf 73733)) (lf 3020251173) (lf 15906611405) (lf 141303956185305)) (node (node (lf 1812111379) (lf 16912449553) (lf 1812111379) (lf 1812111379)) (lf 12282388643) (lf 121510733439179) (lf 1148555359906676926)) (node (lf 4093878299) (lf 499765) (lf 128108474179749) (lf 3522857)) (node (lf 55528088969251) (lf 13624729795) (lf 139104127639781) (lf 3318163))) (node (node (node (lf 1630343) (lf 16644087928) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 5436465225) (lf 8255266907)) (node (node (lf 3556941843) (lf 11274879016) (lf 3556941843) (lf 3556941843)) (lf 846777897163571364) (lf 8523604059) (lf 3482023)) (node (lf 1302559) (lf 139100905971885) (lf 127558517047462) (lf 3473719)) (node (lf 125905692598437) (lf 97926681079912863791333380) (lf 8523735087) (lf 3391851))) (node (node (node (lf 1286277) (lf 589831) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 14698569923) (lf 141304224768189)) (node (node (lf 10268893331) (lf 119858981978166) (lf 10268893331) (lf 10268893331)) (lf 101717107859607) (lf 193520355377184) (lf 3244303)) (node (lf 14966579355) (lf 4228309039) (lf 109412288176133265261609034) (lf 3342661)) (node (lf 12282290339) (lf 1477224663142154248) (lf 202317522370608) (lf 3539315))) (node (node (node (lf 1433735) (lf 11274616849) (lf 1433735) (lf 1433735)) (lf 401449) (lf 122060287918278) (lf 14093884496544902398014)) (node (node (lf 7969714099905612644488) (lf 139652607492186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 15772442819) (lf 3277083)) (node (lf 6644080675) (lf 1441185969645944864) (lf 8389501035) (lf 3440973)) (node (lf 8560081976655523119240) (lf 981897982156300482) (lf 2056419) (lf 3506557))))) (node (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 3154485291) (lf 5167996997) (lf 1728691)) (node (node (lf 927837191354318982) (lf 12215001142) (lf 927837191354318982) (lf 927837191354318982)) (lf 434227) (lf 16711884953) (lf 141304358985919)) (node (node (lf 2080612379) (lf 136355146301546) (lf 2080612379) (lf 2080612379)) (lf 1116994424494424216) (lf 55531981545509) (lf 3227941)) (node (lf 11208532131) (lf 175925887369248) (lf 59930565189677) (lf 3424597))) (node (node (node (lf 1220741) (lf 12214255621) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 6375989323) (lf 140754200363192)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125476) (lf 9224371956933029609626) (lf 3162371)) (node (lf 10805813403) (lf 4094074909) (lf 1062977070777794724) (lf 3440943)) (node (lf 55528894341157) (lf 1613893) (lf 139104127590605) (lf 3490145))) (node (node (node (lf 684626317392527492) (lf 1187847) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288719399) (lf 663629) (lf 16980599003)) (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 14967070927) (lf 3211529)) (node (lf 2080595991) (lf 138551150084252) (lf 16712016041) (lf 3440955)) (node (lf 8412526040113556504708) (lf 1026932878448541828) (lf 16040943823) (lf 3342703))) (node (node (node (lf 1679533) (lf 15301927012) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 186922480205844) (lf 1153060609606910140)) (node (node (lf 10671546515) (lf 139650191573046) (lf 10671546515) (lf 10671546515)) (lf 855785096552530070) (lf 6778806307) (lf 3211543)) (node (lf 1318945) (lf 69823216672815) (lf 109412288176132714901618730) (lf 3342663)) (node (lf 22542605918217) (lf 58829979623499) (lf 1007735) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 1105925) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 7315497029) (lf 8523800631)) (node (node (lf 401425) (lf 14630920282) (lf 401425) (lf 401425)) (lf 3691405347) (lf 12765696389844703002698) (lf 140204578824415)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455200006170) (lf 1603336999258325028) (lf 3227943)) (node (lf 11476983971) (lf 6644342851) (lf 7315693645) (lf 3359067))) (node (node (node (lf 73735) (lf 14630469637) (lf 73735) (lf 73735)) (lf 11611234469) (lf 13893198023) (lf 8523849851)) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 139103053766813) (lf 3227907)) (node (lf 10805813397) (lf 4094074925) (lf 16040927431) (lf 3424565)) (node (lf 95119098552483) (lf 5167947843) (lf 9298226494919463764140) (lf 3375461))) (node (node (node (lf 630801) (lf 10201653272) (lf 630801) (lf 630801)) (lf 4228243499) (lf 680003) (lf 2072701)) (node (node (lf 1237015) (lf 119858847760436) (lf 1237015) (lf 1237015)) (lf 11437512784544503578662) (lf 17114587343) (lf 3195149)) (node (lf 86441664369572614550798358) (lf 516143) (lf 61030211084387) (lf 3375425)) (node (lf 10846892702916925472774) (lf 13893165251) (lf 17114718383) (lf 3457393))) (node (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (lf 1450033) (lf 14967054535) (lf 69827243663455)) (node (node (lf 1253401) (lf 16643981384) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 1876195) (lf 3424537)) (node (lf 2214830105) (lf 105015575691422) (lf 9224444023324234498218) (lf 3457353)) (node (lf 1333091880732491784) (lf 12175328513094859710530) (lf 1007715) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 1089553) (lf 1597603) (lf 1597603)) (lf 128654538801323) (lf 15906480331) (lf 25233924214)) (node (node (lf 1450129) (lf 15704662122) (lf 1450129) (lf 1450129)) (lf 12282405043) (lf 122610379350227) (lf 1153061709118554302)) (node (lf 86871888846994) (lf 11585104750432842235930) (lf 128108474425541) (lf 3424553)) (node (lf 8338730055520019054755) (lf 13624713411) (lf 68726792429645) (lf 3211615))) (node (node (node (lf 1122439) (lf 15704342533) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 16040714439) (lf 8523833451)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 99517816152213) (lf 138553297830044) (lf 3350935)) (node (lf 14832345237) (lf 8389107741) (lf 16040648871) (lf 3359031)) (node (lf 125905692565667) (lf 55530505183301) (lf 7449960527) (lf 3506533))) (node (node (node (lf 1286289) (lf 12080701492) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 1794259) (lf 1711436586065690684)) (node (node (lf 10256524826167014998022) (lf 138550545711156) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105015777091763) (lf 23623090256) (lf 3326221)) (node (lf 14966595743) (lf 4228309023) (lf 61030076801067) (lf 3506497)) (node (lf 11745435815) (lf 1477224663142154308) (lf 7449747505) (lf 3359091))) (node (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (lf 3288703017) (lf 14967005335) (lf 69826438225983)) (node (node (lf 1261025489527685128) (lf 128657491050586) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614297257) (lf 1925347) (lf 3162395)) (node (lf 1335331) (lf 1144019320927797406) (lf 9224444022773874507946) (lf 3195211)) (node (lf 128105521160357) (lf 120410416439491) (lf 811059) (lf 3416479)))) (node (node (node (node (lf 172037) (lf 11274616837) (lf 172037) (lf 172037)) (lf 4094009387) (lf 5436465227) (lf 141303956185273)) (node (node (lf 3422724115) (lf 16912621692) (lf 3422724115) (lf 3422724115)) (lf 12282388627) (lf 138003676356763) (lf 141304359002361)) (node (lf 2214830101) (lf 499757) (lf 1062977070778040516) (lf 3162411)) (node (lf 55528894275619) (lf 15235342531) (lf 130307900350669) (lf 3375457))) (node (node (node (lf 1122313) (lf 16912449541) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 5436465225) (lf 1007723)) (node (node (lf 1946361877) (lf 119858042454056) (lf 1946361877) (lf 1946361877)) (lf 846777897163571348) (lf 6376087583) (lf 3514795)) (node (lf 2214846491) (lf 139100905971869) (lf 130857454583974) (lf 3506487)) (node (lf 125906229469349) (lf 125907840311491) (lf 69826438324303) (lf 3457387))) (node (node (node (lf 1417349) (lf 1105992) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 14698569875) (lf 141304224653533)) (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841239) (lf 23622975520) (lf 3260687)) (node (lf 12819095703) (lf 4228309023) (lf 109412288176133265261609002) (lf 3162439)) (node (lf 12282355879) (lf 1477224663142137864) (lf 1657385143260282928) (lf 3252619))) (node (node (node (lf 1695879) (lf 11275477032) (lf 1695879) (lf 1695879)) (lf 97318457409680) (lf 122060287918230) (lf 14093884496544365527102)) (node (node (lf 7969822186296669536392) (lf 128658162139236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 15772442787) (lf 3490077)) (node (lf 2886000675) (lf 175926021685296) (lf 7315742797) (lf 3457357)) (node (lf 8560118005452542083208) (lf 1053955576194228418) (lf 2056403) (lf 3539325))))) (node (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (lf 7181017131) (lf 7315497035) (lf 137454121795762)) (node (node (lf 1187857) (lf 589841) (lf 1187857) (lf 1187857)) (lf 3557187619) (lf 16644776088) (lf 141304358887647)) (node (node (lf 6107144219) (lf 138554169589866) (lf 6107144219) (lf 6107144219)) (lf 4228358171) (lf 59930162274341) (lf 3309861)) (node (lf 11476967587) (lf 4765294659) (lf 68726792478797) (lf 3473749))) (node (node (node (lf 1351813) (lf 12214902838) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 6375989319) (lf 140754200232120)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125460) (lf 9224362949183415074970) (lf 3187075)) (node (lf 10537361557) (lf 8389107765) (lf 16040927459) (lf 3457327)) (node (lf 88253503491431971867082756) (lf 42336097181763) (lf 139104127590573) (lf 3514795))) (node (node (node (lf 756683911430455428) (lf 1105937) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 663625) (lf 17114816747)) (node (node (lf 99516339658901) (lf 139649252048936) (lf 99516339658901) (lf 99516339658901)) (lf 34638307680295) (lf 17114587355) (lf 3227913)) (node (lf 6375596059) (lf 1135011022027194524) (lf 136904835899561) (lf 3506491)) (node (lf 1368103) (lf 125358017388676) (lf 16040943791) (lf 3375473))) (node (node (node (lf 918828892453732484) (lf 15704342535) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 22817570836) (lf 1153060609606779068)) (node (node (lf 12282159251) (lf 14630469704) (lf 12282159251) (lf 12282159251)) (lf 828762948696850582) (lf 7181459523) (lf 3227927)) (node (lf 2214846489) (lf 69823216672799) (lf 131407546245347) (lf 3375433)) (node (lf 1333091880732508196) (lf 58829979639883) (lf 974947) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 1089543) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 12249124497688531386436) (lf 2039929)) (node (node (lf 663569) (lf 15301640209) (lf 663569) (lf 663569)) (lf 3691405331) (lf 12765696389844703002650) (lf 140204578824383)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 11585104751533025017898) (lf 13134568224772871192612) (lf 3309863)) (node (lf 12013854883) (lf 5570617411) (lf 7315693613) (lf 3391835))) (node (node (node (lf 188423) (lf 14630821978) (lf 188423) (lf 188423)) (lf 12684992683) (lf 14966972619) (lf 8389615723)) (node (node (lf 12013723795) (lf 128653061865496) (lf 12013723795) (lf 12013723795)) (lf 103916265447603) (lf 138553297944780) (lf 3260675)) (node (lf 12684894365) (lf 4094074909) (lf 15637995687) (lf 3473717)) (node (lf 99517145063587) (lf 55530505150531) (lf 1135037413527748780) (lf 3391845))) (node (node (node (lf 368669) (lf 11274616839) (lf 368669) (lf 368669)) (lf 7449468971) (lf 679955) (lf 208915598884972)) (node (node (lf 30238247673875) (lf 125356405981236) (lf 30238247673875) (lf 30238247673875)) (lf 11437512784544503578646) (lf 17114587295) (lf 3244301)) (node (lf 10805829787) (lf 516127) (lf 61030211084363) (lf 3408193)) (node (lf 10846928735012479320070) (lf 13893165251) (lf 1144045712696787118) (lf 3482023))) (node (node (node (lf 385055) (lf 16912449543) (lf 385055) (lf 385055)) (lf 3288719401) (lf 14967054487) (lf 69827243663423)) (node (node (lf 18143619751945) (lf 16912449608) (lf 18143619751945) (lf 18143619751945)) (lf 101717107974297) (lf 15772459235) (lf 3473689)) (node (lf 270365) (lf 139650796011694) (lf 8781713157805590528170) (lf 3490121)) (node (lf 101716168335525) (lf 120410416455883) (lf 1007699) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 1187973) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 14832738501) (lf 25233924214)) (node (node (lf 1204243) (lf 16643981329) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 122610379350219) (lf 1153061709118423230)) (node (lf 1286173) (lf 11585104751532353863706) (lf 130307497681061) (lf 3457321)) (node (lf 1351717) (lf 14161584323) (lf 68726792429613) (lf 3244383))) (node (node (node (lf 1237127) (lf 15704563818) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 16040845519) (lf 8523833435)) (node (node (lf 1677893651) (lf 98967321215016) (lf 1677893651) (lf 1677893651)) (lf 103916265447589) (lf 1826911) (lf 3416479)) (node (lf 14832607389) (lf 68723570810925) (lf 130857454813382) (lf 3408183)) (node (lf 125906229436579) (lf 6778593349) (lf 7449960495) (lf 3539301))) (node (node (node (lf 1417361) (lf 12214255623) (lf 1417361) (lf 1417361)) (lf 91277957943850287122169894) (lf 1728707) (lf 208915598770236)) (node (node (lf 10256632915856606773254) (lf 139650057355316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 105015777091751) (lf 23623090208) (lf 3162383)) (node (lf 10671579287) (lf 8523341879) (lf 61030076604459) (lf 3522881)) (node (lf 12282306727) (lf 12101424440460528091144) (lf 7315529777) (lf 3391859))) (node (node (node (lf 1695889) (lf 10200743953) (lf 1695889) (lf 1695889)) (lf 3288703017) (lf 14161600663) (lf 14093884496544902529118)) (node (node (lf 1261025489527668744) (lf 136354072559706) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297241) (lf 1859779) (lf 3195163)) (node (lf 2617548835) (lf 4228259873) (lf 1941613) (lf 3342667)) (node (lf 6789194545579406164104) (lf 129207314800843) (lf 679987) (lf 3441021)))) (node (node (node (node (lf 303109) (lf 11275378728) (lf 303109) (lf 303109)) (lf 3288703013) (lf 6376005711) (lf 141303956054201)) (node (node (lf 5570207763) (lf 17046683665) (lf 5570207763) (lf 5570207763)) (lf 819754100241744018) (lf 9224371956933029675210) (lf 17249059068)) (node (lf 4093911069) (lf 499741) (lf 1062977070778040484) (lf 3195179)) (node (lf 29140078370853) (lf 14161633475) (lf 130307900350637) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 16912523388) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 663631) (lf 1007707)) (node (node (lf 3556974613) (lf 125355600674856) (lf 3556974613) (lf 3556974613)) (lf 828761849185206420) (lf 8523604047) (lf 3547567)) (node (lf 2214846487) (lf 103915929829532) (lf 130857051930790) (lf 3522871)) (node (lf 125906229502117) (lf 112163408068740) (lf 69826438324271) (lf 3309933))) (node (node (node (lf 1679493) (lf 14630469639) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 5570600981) (lf 141304224653501)) (node (node (lf 10671562903) (lf 128655075131446) (lf 10671562903) (lf 10671562903)) (lf 100617327796375) (lf 1859683) (lf 3293455)) (node (lf 14966579351) (lf 8523341879) (lf 109411845445267746617638954) (lf 3211591)) (node (lf 6715398561535624495238) (lf 1663051) (lf 1657385143260282928) (lf 3375481))) (node (node (node (lf 1433759) (lf 12080021521) (lf 1433759) (lf 1433759)) (lf 97318323159184) (lf 118761350283414) (lf 14093884494345342271550)) (node (node (lf 7969822190145161576584) (lf 136354743648356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 1876069) (lf 3522847)) (node (lf 3422871587) (lf 175926021685280) (lf 7315742765) (lf 3490125)) (node (lf 8560118009301034123400) (lf 1053962173398221003) (lf 2056371) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80417d82ff110221e455086a6958f15e4562c889157e2b0e2a2887c9583111c2ec4abf84f62af622385e2957728e454f4ab9812a02440eb81f6956f0b3455ac1e306f92ace1a582ce956318bc2c0864e955f15dc3344aad8c5e16043284aab889a113c4994aa98c2e24bc1674aa7852e0a6400b458389c2160c1dc8508954b0c6415d4aa38d3a198a54fc89509c215e454f8aa1876e222254fc7af0a112a7616687390d72201433c4a9b89c215e428446a98fde1aa254cc16f0d9b1b340384a97844a087c1c24a9585060b3a549c16906aa0e0a548c2fb04012a3e18d837e951b0a1418d82a4951715e45424a8986960b32365c6cb00a5246e48d87e2950f02fc2314a85876e1422353c0bf13361422352c6a70d492a0e3f4899d08c52a06198865294ff02fc1534a7d8a12246c3d84a7b8a1229e64cc84609383192c22a89c094df181c1cf8a6f0936198a53bc2070416123c246810702160fa41f289328ee70d4433e43c58fda1dca1a1c39508220f121a0c34300c20d0253ac18505b60afa539c0af01d529c60eb81fe94df251c1fd4a6d882e0efa535c4ed0a4129a601f80f694cf1904322890d097623da532c4550952127c24180ad095a045249dc4ad1275298e304861094c3292c2324a5f819a27d24d0c9a11049297631b891694b707441734a598f9e1db252bc5770a3929562d88a53931219da528c7df0c25293e0e3853e949b076c1734a4b948e1862524c4830a66181a523c9930fc1291611c8066941f137c0e385388f130bf4313472b8e621af43c484648e2b20e438a85ed0e56283c2f78a1f804200742324a0f8042007c3c386bb0f661434507472b8e56287c41c4a4389ea14da395c8390e2a17c450c8819003e007400d82fd05fe208440e82a90e561adc38989c6948312143134a3f8c9e28f64c387f0943f286440c8a15890a18a24c2c7f50e251c5641c87151042285435b87690042006c4c24a158042007c00e8a1e922f183437047159432206417e84850c52189c00f801b0e2a210434e883d146a1e0c3c286b70d721c4c3fb864f0b1620c42a38a148e2b286440c82fd090a18a4066880d00321c54412891712c51c561ab8a19103212140668813101a007c00d80190a8a207413d81ed0e2a1ae43a88383008e059407f4a3b8e5628e635b8a378fc218624d0c01f003a182c14189a093c3107c4f04a358042007423346e186be19ea35ac0710d6a1b82519c67f14630e0c2ea84da945f0c9c1884a2d888e136a515c8010ecd28a614b8a2789f2181a512c9db07b927b64f6846694471e0c3fa879e944327a43b54a1f8e561e0c15485f708c92876325860694370a0c1544a198042007400d817101ee1bac50bc6b70f06119a4c2c985105128564e3881c942705c407b4a118fd607a438dc6bf0e35283e2a08830941b1f9438a4a0b930e1eb2504c26506e5245e29781db122e11fa503ca010ca528162a28990940712fc33f4a0192321cb24ffc9190f0927f60eb853893f7276438949f9899a27de2e5869293eb075c4cf49f38cee27c64c3879c93df099404249ed8f0a27ae26e89e98d721e824f3c6b70e9e0dfa4f2c2f10c4d278e4ef874e93c3108433b49df8fea1caa4eec9870cf1276e3b489d98fea1eba388c92d0e21275e3f486f18f4e1bc24eac73510021d324e9c6b90fc51bd63f686f493a31f8c3f28750939f182c30a49cd8cf610ac33c49cb8c1a0d5c4d349c98bfa11f236cc071021a1b6437bc7ef0ded271e13d81ec938b0a5417882e493870c8432947178d761c5a4e0c4c507ee12a24dfc5a700cd26f61e8848293771f844dcc7f50fe526de27685410a6d259e010801d12cd26d62a0862893671da41ee49b1859a26be4968728935b191425149ab897619ea4d4c4b708f9269e14582cc92f725ec38b49a58992120a4d1c5b10a711cce35f87329313262430a49a18c2e1f843fa872b0551267e14a82ed05cd267635e8788933711944ccc7b30f9e1e1a4cbc2a9132b1e243d3873093271fd43c1499185f618a24c7c93f0e5d26363208664931725bc1ec49898fbe261e40087fe930b111c1ee49838a1a250c30b49818fc61f943e5497f898e120a4bec76d12f71f3c3f34979853a0a6c00b470d8fba1c323a0c6c10e8125de00f801d055125d64b8871892e7150431149718d7a1dba4b7c76d0d7625b63f3861892d7166c321866492d301c41e586db0ec31f743b04967889611924b2c617128325043954963852a0bc417349618df61c863e1872092bf0a144aec3270549256e20b806692b30edc28649478826251a4abc5210a3e10641df494b886a252a4aac5cd086a02124a9c4e10af215724a8c1d30a8a14ea4a7c6090cf1253627085810ab51ee640087b8929709a4042494989f2005a4a3c4150cc52516279860692871ebc4a0c7f50fc124864908002927f1aec3d9493d89ea181a498c003034a24c249dc4ab00cd24e60cb81948d9b1b64355c0530d561b3249bc6a701761a963528002926b13ec1fc85729267000c498c0530d4a1fb4365492f8fbe24b640087348b43168c2d080669257180c48949298c1a0d7c33c49278b162496198865092470fd41d1492180e21aa43f786d8923f1b64038491d820602d4059491b8c9e246635c87f6922f115c22c8016922b038423f491383ae14ea488c025014e049c08a807300cd) (ReplayFast.packedGroup 6 0x111c39f8b930b36224455083d513d61daa39fc889088e01dc1cd805907fa0f242d8852d0b8615a4450851d0c7222444948aa10ffe28ac1ea45718e6a226457d8b730c8a115435b807500e611f42b8869d0d2e189c16c836c8ae32dcc22a86b708f611f457d86450ae2039c39e8b1a8ddb1f94376473d970e1cfc4bc457191421adc5b9873511322bec22a847b08fa1914049809100e6015c02a88171092016444283570e7a19742b88629161a02bc539810101960a5c48880170e7f0e6c25445719142221430680cd0c3a1cfc16783c9102e01641e88889077e111c2b8473f851622122b8c73b0e7e1f3c3ac876d10160f545c583b70ae11cf644286b716e6115439a889915f611f423d83c90c1a0d5c06686450c4614a42a088890c0e224422383b705020f54167873d0edd2e6e1af82ce95b713d456d4b9982e2279e13d83828fe7279c3f94b978fca1daa5cac7590e7d2e4e303856d0322084a5c8c0cd09052b6e00980ad15b52e3e5b187e0971b18d433c47358e6a2aee276889109ea2aea5c5caa70c7219e2553c5b30fc713d444a473596e62bec3228455154e181c35b8b730fc6221430586110fbe200439a888508aa120c06682810c162aca553c7e3110a182c5b98afb0c8a115435b881700ee01641e483d1077e222422386110fce181c3e7876d07aa0edc4488aa7171212a41fe859b0a3a148c2a18af8971301cc02a8a49816204523f1cb7315f6191422a86b700ee01643f180e11112120c1e889791492181c25484f507f925e640b884912f129260708455170e181c52484df09da0b9c44882ef05e6220443e828506362c025c3c07300aa0a7408a47e38fc62e1630784869707115424180e70c8a0a6c53283f9002d2e0603a80770c0e0b7c16e853f0d2e173a5bfc4ed16e92dde00983d101d6120a5bac2950c0d2a9e40b8849154e181a3f1c6b716e6115430c87e30fca1e845bb87df10021cd423e80cd16ea03844428b7d85162aca5bdc5c30d252de656784dc96ef182c23e888501c22dd64448b4110f12dce02a805909612dc614f860696df1f343a947578eae1d643d484d696db15145b5c1d30a712da65998b67937618625b2cb4516692d8e3fa87f316652d862a0853896bf19043494b5d900e17843e6c7cf0f992d6e276851c96b3111c1ea4b57888e2d562ec8b538d721f2a523c611148e11825a8c4ed037a150c2904b4f9496118a5a6c3510cf12d2e2bc8adc9693150c28e46db8db601c25a3cb3b168b26ec3084b43816a033407c4b41888e2cfe0b884dc967b27c426b4b0396060b3a4f5c17113d52c760b88b1d09ad1e963d387a4967718bc59cc57b0c9d2cde2bc850a930b26143f94b358c662a02599c63313852cc62f78652965f1764596c7ff10021f1a595c54111212ca626b8653164f26e43cf4b258a821a7c3114b23812602440708b2185ee03fa58fcb07163b1e8435cc6b90fc6186258dc9490c0d2c6614182a48d771f3435d87a309a91af635e87a4962b0d2458a85da962f0d2458ac5b10d292c4e2768606961b14a430346b780b2015435b84c709612bb624288788f5f12143c446e193121b0235bc8a115f6016402a84b108aa125c24c86e1110a12dc35b88888f0718e433b46c18c6a2bb235bcb070f3a1e7c36086b70ffe1e0c3d78b13161a2262589c60913d12c3658688950c6a16cc33b85e908c20e941db889109da15043038aef14d60a5457c4b0d8c722c3444883b708c217a42f986770a1216c42bb8afe961b01d402b859b09de15cc303829b04251b8645084b7161a1b82588c4ef161f150428e4b0d8c7222824f4cb0713d21842370c60d11122c1c3ce86c10ffe1b82585c17109ad2c2605f82a8960f111c26a4b0586ae245c1668b03900a1ce63f287389603068c152898f12b12a0e404899d08c1185e541861694a3294436087ff15f92bfe27a856a95fb0d4433d4afb80b2015425a46bd957a1af43e84af980ae205c0c481c08e7b1e9c39e49499092205c27b894895ef05c430a84d713d327a43f14af584f607aa537c0b5017e0af444045718a3a2242055c055102e02ac06541938c8e01dc03a80570d26198c2b882130322064c537856a8ae301dc02c85710ada125c1d083fa95e709ec2ed4af1876e1182577c09501220bd45384aed8b6619da575c45d02292ba617a82e695cf0bec3124ae58bf62b8e0ed853e95c3076c29d4adf8c2a1f8435b87af0a152b76270850a95b70ff42544ad98c8a223456bc35113552b561a88ad382e20dfa568c6410cc528e651c87ae95972a141db899a953f02d40f2889509c22a8435f850f0f671ecc35d878708cd1afe2bc88948d4f1afc3ab41e5953e1adc37587370e9e2aec44c86a703ca065c565887d0346220456880b5090a222443c817114d12b460cb809301220afc1618281052a0c64442834b059e0b3406681e301f20dec0b8887883cb1a9c55d8899153e1adc3b4874f0e6e1bac0cb862115a2220417d82f105fa21f4442887906960a2c16681c703c60794550888907b205c41e4837b01ee14ec18c80b50c060b02568c621032e025404881a310fa0bd40fd8885038e0a0c5444acf888e2222566c28b059d2b2e04a8091158f1514100491992321ec2353cabb11322a7c35b87c9032e22542708579158e1a9c43e8abf11112b26178829505751a9e2f480950122)) (q (ReplayFast.packedGroup 6 0xee42304c058dee247a601c84f103a21ec304867b06c60d8430887e10fd2264c3bc877b0f4a118c247848d09c6139426a809b083a2482408c31b1021300631c8afc97ff1334267800e97fb2fac1ce847e97f70d2c190837c97f3111421f86cc97ef0d2c1884bf5807e07b25f9c26304ce06525f8c1d90a7d2fbe041842f0aea08c41094bed886610bc1d14beb807600dc23f4be797ce24242c0890297d3245c36088de97cf24245f1890297cb2a7c4484be389c214225b8c02716e12f860138025057d2f7e27e8bdd852e181a5e8c4f70a6d2dde14b860703160aea4eac2bd05860a5c0e140478122011a43ac047020121c62bd858b11f921b60028007053d21a6319864e90cb039c17248618c662cd4327858b119d21762a4853890b30c9c319858b107e2804328485580c60452428c027004a0b0a426c03b007214fa424c56b046216ba3f2c1870fc9211e45282f7119120fe0d1895e905f0afc15e823903852046142880d83460a92400c34b06f91fd646c829b053a1eaa3f7c3f9074508c62b582310ae91fb60b883848fcb08b40e047dd93aa0df23edc28317a11f6622b8b76802f209c00b47d7907e1f5a3eac83b0fa91f3e42187ce8f8720dc3e147ab90561eaa3d3c8230f4d1e6e40d879a8f2720cc3c9478f903e1e3a3c6c82f0f19021640b80848eff205c3bf477d902a1df201ac023006900ae407802a8e9700643a540478046011a022c023008901060448040808702240214041805a0102021c02d008502164088084801f003c042400d801a0212005c00b0109005e42c80168faf21c400b47d590da005a3e7c875002d1f0e43480168f57217400b47a790aa005a3cdc84d002d1e4e43280168f1f214400b478d90c2005a3bfc849002d1df6423801680f701ec00b407980f2005a01dc03b002d00e601c8016806b00d400b402b8056005a3a5c80d002d01f603e8016806f00dc00b40538e96014a001c74b000501c63cd80708d631e6c35846d18f861b42359c7c30d651abe3e186ae8ec71f0c3b146c98f861b22356c7dd0d591c163ee87048dcf1f7437346c78fba1b1a3bac7ef0ee91c7e3f7871e8e071fbc381471d8fda1c72384c7ed0e111c963f287248ef71fd43eb46fd8fea1bf23bcc7f50f1d1d0e3fa87428dff200437f475990021e320a6c75902991d263ac87488de71d6437946df8f4e1b7a091c7a702451c9e3d38792881f1f3c20742578f9e095a2fcc7db0bf11c963ec85f88dff1f542fc44eb8f5613aa207c77d081d1bf63bc840e8dbf1dfc20746dd8ef6103a12bc72704ad1b563928256829b1bfc0a641238dfa048a038c6df00e11b4636e807080a71b5402946cf8d9e014a359c6d100a5000e35980028d631ac400146af8d5e000a356c6ad000529de31e8a76960b18345824ad98c562b62532c64514c92dde0078b76978318345e04bc589de2f1253ac29b14e92f6e31c877283271a740c94b8b85362e2a5ecc64716f5255601d895481ab00bc06a49298c7224a20d5c01f0355069e00f81a68353007c0d440d7805e035a0e6c0310399073e01881ce879700cc1e543bb80420eea4a8c4f912a1010600d80408087006c02140c3803a030a5ebc64712792f56316894e929b18bc4a64b23890a2c8a536c02914d92bbe2a28aee878700a41e14047806a011a064c0250191032e01280ca84ff025413f4045806a01124a5c03b129503ae01b80ea83bf00e40ef43bf80520efa13ec09504f905ce0498172926b192c49a43c180520f021e3c029078d071601381c48387009c0e141c1804e07025dac0251769276e20889da868700a41a14bd38a8e18a25e8c5f5051a069c2854bcf87a614fa5e6cb2d0cf12f2e1fb84f50b8a15aa5e4c45508f51ef63e787bc978f071c1e4853a8e5b1f9439647bb8fea1eea5e2c59d0ad6104428e46d78dae01c25e1c25504a60b325e0c367177f130433d46d380a61e6c3694bbd8be614225ddc57b0ca12ee636286a98d52000a5dbc247048a0b325dac0a7024e032a5d9c3c90a6d2ec6318864e975f065c1524bad898e1a6a5d5c4550c0d2ea60b284da974f151c3124ba58bb619445d1c9b90f912e8631789528ebb1fb43ae4b9f8c9615b25cec1d705c52e4e145835f06212e2e0ed82ea970f018c03085a886e3127c11e8129128e019a1b7c37100fe0dba5c1c7f70f42194c08f84d6965f2cbc4944ae189f22b824a0c5e50be218544a082a49703018c032833e96e70afc15d81330191255e4ab8b718052148258dc28b151129ee2258a7a8faf1f5c2fc4b0d876e239a57dc1b10a3d27be01c89ee95b7112c5784aa188aa128a539c15d090528ae009801516e10e7e25184a5073e0ff236bc7ed0dad27ae4c782a493b70e541fe4949850a0a92488c461133214323ffc69d16bd1ec6316864e8f0b15dc3b7c27b0bc51db624d86068ed7162c1db873f8c9e27fc230473d8fca1e1239ac7e50f6115c65b986b700e6205c42484550e6a226457d86450ae2121439e84830e7e181c53982df170614ec30d8b808e7f1adc5b984550e7a120c57d864500ee016456d89488e7b22241e4873d09be13d427688951122111c550857907aa276c284473d95f62dcc32284550d6e181c39e8b8909511cf635b8b7308aa2bec32287351132181c39e8885079215c4444848510f201d402b881700ee01641cd83fd077e) (ReplayFast.packedGroup 6 0xe94291445f803e31d422f844107a932ae2448ca515f927864f084d4994b20143968c7f19160a144bb880b0d4e200c3a189d306a20c6c37e837d06220c3c4a482a704de05e405d8611021a21ac37c86fb0d5a1c84602820c86470a14244887b109e230c1a8831b0646185433c867b0fc2130425f89df0e86322c1538311061e02ec36c4c998f3e2c1a64ac885164621e25c4c4a31712181a1f0c3e1192a3294655867519321d4462d49af935e2522655c3e1194a32644028afc99530edc2884ca598c2068c3228afd096e329c2608c931949329e02a80570ae2328619f86669927328c65085a71276324a650cca308aa0dc42568ca0994b191433283190cea26bc32286650632067c0cc82850912322c15380bb04f616cc2dd837d0e9e1d0c188830f12c304344b0820c994720cc2cd85b3106d32862d08c9f8b6623f264ecac10f55326e1db846699331cb45464c95992a2d3264bc5411065325663083e0992711541b84c918d4e316a647cb0711d1301622684e70e490f8643e881f180a12dc22a8371127612b4255828507c216c433a831b041e228c646c0bf15a6278c153420f88aa1914242847d08f6037c06d8115095210b41cd83fd17d6168427e820f173d0f8643e881f180a12dc22a83711276085c260884f103a21ec244835107c219e2602c3510cf60c8e40586a710061d0c402872d06360d44427881d10f612244a486fd06460f8237ec31b02d20dfa191c323050a086c1a8830e87c320143968c8b10061d0c142835106363014188830f12920a9c04d8179021a1be437d87050d5a1acc0d483b107c2163422286fc99170a14644c32501820a9a602c80b0d4e200c3a188050e5a0a141a8831b06220c3c153837d013604341218c04990f003c0058038990b1bdc38f820d062a026c0864c83807e0f72640c3d10a7d31f62c684450bb125960d189651291308e0d185108db3093c36c43718c8a199c33183710945300e2d0866494a310bc4ed43bb98220eec46b88cd0976294456bcad71199294640487a5160e232a201c3b711950f162d9892887770a1460883bb108221cc44f88c7121e23ec2258403121a18543f087e70fd2264c4ef87790ef61f343d2846308c231fc26f80c101760e341e284b9097a29444818a8d074a227c4398841032e066429186a50d5a15dc2cd86cb0db6242420485b70bb129460d18c08878b0e3424684d5080a107436583c50d4a13a41f644038896231c44f887310820a14528890318ee22d405f8997150e100c0cb87810f1612dc37f86f309be23c401f80f3019a1504290895708ae0e4c241440388960a144cb8a870332067c3c089930eb21bfc3cf848f091a1354083810b0722100c4994a51850a068c4cb88b5090a189c17b88e50696204418d89af93be1d3c60c43bb850a304460189af14a212ec26084bf105a217c44588f9077623cc30a87e10fbe264c4ef898718461b6c63e877b08c2118c1c680bb0d5a05ec5464c7f850a30ba63ec85f105a113422786ad03322a3263dc44111cd0eee30a87e113be2764307828503460eec63cc2a918e317cc22f850c935f30444d788f90976318457e49af850a30446308c710976130425f882d10be222c47b89af11e6308c48f86db0dae1b9c63b88ab017e31e44cb8a87033e1e1c3c58a590e660a9c19286cb11ce00fc1d9844107b931e626084bb089a113c42f882d0d52066437b888b050a02fc15487290e621d044ce86f111ce119c534803f076605b407986ab021a035c1918b9298470d8433c85b10b7e308c47a4c77890a25ca63ac199033e2aaa4d7c4bb1116217c41684bf09820a140d189af132e22ac242862705ee236c5a6835110220c6c394892d0e821bfc1678bc30622138c272891f01421aa24d7c4bb096e0a142248c7511561214313847d05ee033446d8351059e26bc4084c75834602fc1548731133a2c342334c73931e0aa2638cc1115f931be4ca846698db0edc635c73d08c1265e05f8997150d31a6396881098cf0e94632c54114d5318e226844f0d4931864058c5f8d4e31761a88c5b86363062601c285118a22f425d8c5b1186262433b85b1180622fc61186c11181300e25d844b1805316e45e844b0976213c40e828506a20c6c33d88051006202c39c87250e861de43538311061e1234569810b0212060c1c888a30d521214372862701aa0bdc16788b898b3232c13d880118af0c6433285771579315622986ac98a7111c4654387870e0f2a628c6131185313e2bc8c4d888e16cc2ec4c4b84f61782624c17101e9311e3f68801116a0bdc4724c458fc2310e4ef88109883038423e4c3f89ce11443bd4c3d86360a9a61dc197151930e622084d4986f0e9461ac5210a3a08ec0e04c339832230a618c0e105c930be191819f054930b60f681eb02ee073a615c27b0fd930a622388ea984f288c2304c258f4a1352611c4ef0c86166c2b586630cca251c60e47918e8a1e44610ca77061d307e1d2819714d5307609b84b098371a9c4054c1984f60df2138c2710bc1305e1b183610d99305617b86269827042c499488d888e0f6a3adc88d001e002c006878c877720b442f888b117a23dc0d1861518121f82001c3bb00061d6a608c6390c7e23ea607c6e70db5303648b8c0b8ef6200a604c2851326277c3bd82a91292138c27280c101760c8c35286cb180f))) (q (q (ReplayFast.packedGroup 6 0xcc016888d10b51b6614282a706220c3c05d81470db133ae2cd866899d30c6c1884ce7817e1f844ef8c3c997b13d42cd852297370d4456bc28519790c8e243847c86131a84107c20f0c660c8c18488d68aa716ec138440786c60d8448f439185162e6a189c30f06260a4c086430990fe208467388cd0976112c56b8805100620244dc87790f4a21a4329848f091a08a4203832b0612014c39287770722154c1f6841d09a92d8e5b1880286530ca43294ce793ba234c1a88b330fe21ff44dc89870d4e19ec25b8ce399c62294672c32115a5338e22a8721090a232414589a8971f2204005800f001a1e9a4eecb8f0c2120fe55584608647083c41f8323041e18cc142832706a2338c42f888b166a1fc43a08987061e19e433d89cd049e13044ee4ce389762cd451e867a99c30514050810c99bf1fdc4e98a6299bb003c0058cdb801a1e3a66cc00d0fa933563a18310999f1fec3d284d698b3038407e4c5387ba221a628c7310de203ca602c94918fe279e0cc89328647083c191883f918e2cd43fb89d30e5a0a141938611054e20fc48680bf120631dc45a49e1876623c2191c20f0c660d4419149dd864e1b4437d8b3507770a143fb87f10e5a1d044ee831086470a141938b350fe21d044c3830f0cf219ec12783bb064515562aa820c87772cd43f889870cf612fc2608679064e0a143a0830f049e0c443fd87a50fee1cb439e89b9091228d42d183bb10f6213c368891f0df6043406082ab08c605e4665472188aa121462043bb8e7a168c33d84c1096e19e4127872d09120a144a48c8b18fe0a9c4ee8199017e1be437d83bb0e421154242820d135211f460280e110ae1ab2191c4c1166a1fdc4e9832318a127761428c8b054e02ec08645a3889e02ec2314323966a1fdc39e8a350ff61e943f8898713a61cb414283270c2225246458c7f054e21ac44b819901760c8a1ddc87710960c8e6608253897e2782107c3bb0646235c46a88b704a6234c1a886450c72083c33d88071012202c3e687a50d4e168c58588a48b47305462c88c8841f191431c8881104612dc22a83711276083c452817113ce1d344ee85a30cca0c641bf87550f4a314c26e45a38b462c0e2d988d0841f2204411845506e224ec25684ab182a121410788c908fa16c41458929019a2c0a658c0bd01ed324e32286670cca169c49d42538c72235443f8853104222dc1a88c930c221f843f387df0fd6264c52c892d130e1a9c33c867b085612dc26084551962066c0d08ccf04de094c1c189a709a6232466a8cd782e2229266ac0e11196120c669c3b719a30f241ea4ccf8dae247c665861708c20ee41d886cb01721aa2658ccb1119533361db8ccb148d324e3228881116e18543ef87eb130e1a9c33c867b096e324c332831918311abe27284e30d510c8e14283bb0646243c35788b306a232f2665c44d089e1aa2664c0a101ad329e398899d0e5e24fc6534cc789de147a662c4ed136e330e1e8895699831b5c36d86ad07c21b2a65fc56d0a7232e60c682128d5f18e4462828509121abc48583511972204463b890099731ca44ef89870cf612dc22a848508fa26a407088e293531cdc40182cf0cf624d606689a88d5f18e444d886f0c2a1f844ef83510d5e2a32191c3bb064618e431e8909118e17b418d82851086228432288f11602240c4b5859b09de2e04331893b045e08e449a845f877e148a191c323050a32e422f88b5197b0c6c646445f918e117c486831b18ee121448186271022277c3a7827b188d32ee1a588e49973231c22f890d050a0c6c1a588e5182a22d405f8171054e1cc43788a6911e130562428c1488bf227c4398841050a122430a87e10fd6264c4ef87430d4e322c63f831b151a0a9c0cc80bb156e117c37e810d06212ade37c86fb0d5a0f84359445f8c2a1f844ef8285113e21cc4208ab712060c6c1538a8d033231fc64587e90f4a1f9c52c834d069e302422f88f108761352657c29b053a1f3a22fc455032e228444f8873108612dc20f842706e224ec47885a708be0f54657877a996f115465a81db090613146434cb583b60f4c6434cb193b2264c6534cab811202340f64ca7876e11842f98958994b092412981e6981318543f0899318111abe30a87df130e19ec25f84c10cf21f844ef8c8b0e86264c0cc801f050a26bc357844d08c230ce1c6877a8d5f1abc35686fb0db60434127831698131b5c36d86cb07c226bc3564ab793be276414281a318f230224d7c44f0176185a1f0c44d075a1182191c3e1064632ac25b8489194a0d4418d8679135e2adc4b2881113be1d3c6194ab78c8a329c64949af86a20c6c1f08323135e12241f083231956130425f8351194a19e455b8197096e32c255bc2850636323455b8611050a21ac44b8cb50e5224b43a082cf181e02841884cb5850a322c15380bb19692ade3ef87eb125a1a9c55b4cb590d6225c6078cb50e6d303e1678bc3181e0352658c28506a20c6c6468cb70e661fac30a88b11962238265bc28506a20c6c646848919160a9c05d8cb91962238442b8883196d32e64588877109632de30a87e1196b1d0c18886d9061d32c618d835119621ccc4ef87eb0e9e18546194cb186360d441428c8b054e32c4659c751183132c60d1873d172e274c30a886b112e23fc22a80e109060f24476845f0e4a1184657c4df195b) (ReplayFast.packedGroup 6 0x15144f54d75890a315e17f862693d720ac0028007001220343eb85ff05021e3c0d1827b13d61edc4ec87330f92315c15249eb876e0a842ff805d00b6308c2bb833f0cc920360048007000a1eac1988d7510660edc40682810012001c002858b0a8a1e3c0d189eb184535d62a0880c98b300940118c589ae717cc232480d901a1cb43fb8b329ae3138c2728932901b180c5b888330502002400380051ae202fc40d84850c520bfc3c78331101935c61408331054d35be3e68abc9adb09ec4004d6b8ea20df26b4c10101fa05440b94d679446135a6b2c3b7034624426b1c3b9076224ca6b0c27b0f1d35762bb858b0a4620ca6adc5ff0c0a05cc0a78155094521b60048007000a21b41578d5b1aba1e6a6afc15906d93576436882710a20c641a58d5d02e212dc4158b071a720dfa6aec69d0c4a181432087ff0d2e09a41b6815d0a5a120a6adc69d148105560aa81729ab305cc07c4add834a2b726abc59f0b3a019a6aac33b067a019a4adc6650cc60cec19e895a948b1994331851f026e29122fcc2cf172a17e26a9c5d91302184a6a8c1bd0a3d353e19881a31a9535364ec87c8866b0cd40b583849a7b0b3c69e83550dad352e39a872d1a93142c2fa82a4926306744984597866e165c3284d4789ca0a1c3bd4d4585e20b8a69fc0330d5634fa6a1c327132b0a9c4ca84629a8313342e5869a81d7055c0754d3f884e052c48f4d3d859e09441684d3b83ae0bd40fe4d31801a003c01b4c53811e02246294d2f88da14da68dc44b091d34561878d1382f2086c106417b82f606a2628c74f18b91c5600e801b0e2a25dc62888189a23162c2f147498e921ff2685c27306f9338e11e833e9697068c5a54c479536282e50586c0980700b40188863034607a25d4c08f1a352d7631c8ab786c227862dd8678937f16944df49379956068c44748758c86300a3b2c9370d950eee1dc858d18450c261d28a9a841f0eec46b8639041e0c241a88765096e12ec4668b330ffa26e43538ce28ecb0d4431c8b630cf51c8619483870d96164432743878656194a13fc485136909de13b85e2841f0eec46b8639116e083c46a830906a209ec43a84b70976130425f88cd1196111c13f8b5d0cf109fe22388b708aa191413d887f10a6235c2d885bb0b661ad4468876509ea342c30383f707f20e1c4528721090a0dbc23e80af01be1e9c5c78191031e09ac2b6823704fd0e1e20e803f0ea22e5c1c3487586a218e433d880b0d4e201c3e688b704f621fc429882106fa0e0c18f831d02d2232c2238abd0bc215dc2d885bb0b6616e4468891f0c8613d42b686ab0fca163469788ce883b05c41c143bb8db221d45008b65121a2cd43fb8739050a0c9c4638a7f116a18cc1dd84b71a2a1cf414282a70176322c44f887310821184392838d13c230121ddc841118e257c0cc8b350fee1cf4645889f18fe21cc1938285054e02ec55b87fd0d4e18cc68c8ba902d20eec1be834d198210ec47843bb8fe21d643fb873d04de0ddc66083bb083a112c2464ba9999e2cd243ac6d9118e083c4878309063609ec62388c704f60c6c5d4831b1292065c14282a7016a21d425b8a7f116a344c3a8874d0e72345468889090b3613bc697c5410a3d344639e82851292065c31e86ff08c2137c1d28d109a2b112422588fb090a1c8423e88e5019a2aca689c8c704f634ea43ac8c704f60c6c43a8c479206068c408872f13be1c5c3a781ed10021fb41c28c47007a239468a88b498eb16342c78c678d8e1b3a43ac8c704f60c6c43a8ba993be1d3c40087ed070a311c47288b502ca011c6894875918e0c6c4a48197050a0a9c05a8a7f116a09ec63389090b3613bc28f861b0c3a21d402388f10eaa040422387a51751319e4638c8b06360a14153894914fe22d463a8199032e02ec63f863d18ce1e746984c67913e21cc4208d2f0f421cf463384609a77121443a4c75816a231c13d831b113e21cc4208c75088a121426a8d3910eb22843f68385188e22d40b288749a731a9c3d44d37887e11140b4834d0d9934d6222840d0bb132b60cb8cac9a67112c2304d31960e23c2697c4d5088a1b2c63186a51a5b139c37f4d2b89ce1ab2694c31b14fd349e0b784d69a4b13b42914ceb8c8633aa691c327050a3482500ca011669348605f8d1f966a347650082a69a3702342f04d19966a2c9c26a4d17811e2fe236cc3090c720a14630887b109e0d4418d8d17096e12ec25f88bd08aa2b5c45184850e4211f445c80cd13520b3c4ef8743172a322c36c880b0cf1345e1a886390cf620243d28b07117534462a08520990b00fc1c34c618c720a146308351063609ec1be87510e9e1d343968743130e0a9c4a48c7f062219ec33c89cd023206640a384bb0b7616cc42f888b190a247a630cc611a2134560b28d1381c2121407f4b2181c212145904d11891218e41428c0109820d4418d827b0cf20df42dd85b30ea21d3c396874318fe0a9c4a48311061e026c08c819912c1343e22385e0998b15046624d0d8ea233ea685c6450ad6197424f4cf199e2127a684c5a31981341e1e887d49a0b111426a4d0388ba0a743034d01888e320a67fc90509c223fa67ec6a719f70d4467cc31b15a533de221857d0bb133d614d84fd0c0d251614d894499e7041c247438787b60e1c6414cf182b6129a677c1dd0a7d33b63a1874e911b)) (q (ReplayFast.packedGroup 6 0xd9e3068367059e052433d4d378c1a0d9c06882ce993b150c5354af78a8a18a2569c38907d520fe225883e955f17f434948518c162d9241fc0bf1a8502162e680848c2f184c37f87de88bf0024003800508963632042c5cb01090b763018029004e35a43f387cd05ba117c41985230aee2b04415445f8012001c0028d6905ba1f9c3e68c9d000e00140048617002e0a543d38d690fc2277c54681a508be067416e87e70f9a31f43f487a51326205440780190a0e175c26e816f107d117e00380050012185c00b82950f4e0c6c16e8d690fd61a9c3f387cd102a203c00c83850bc20df40b78d3685bb16c46ac8009000e001430b8017052a1e9c16e885110850b760048007000a117c3ea8d690fc2277c30b8017052a1e9c546831b00ba016c19f85b1155e1fac35387e90f4a35742ff8603101e00a400c802715a6206c16e869b0d2a12dc32e8d2709aa135c2918d8f02d220cc41b81a50b6e345a16ec0050012001c30b801705aa0b72569cad31b322bda6accd690fd61a9c0028009000e185c00b82950f4e117c3ea85ff0c12210c18d8d590f362b4c58e8d99869234a26acc0050012001c22f87d50c12210c30b80171ad21fa43d285ff01c2356441582d51b032c1c694c4b70d352abe694881b000a00240038617002e360442180e1155e16c46b487e113be001400480070c2e005c14a87a719161fac35387e70f9a35742ff880f00ba016c00c833f0cd215dc2ec85db04e609e468b86fd869e1bf2557cd690fc2277c0028009000e185c00b82950f4e322c694881b1aba17fc02e805b067e2abc6b487eb0d4e1f9c3e687e113be001400480070c2e005c14a87a7101e00646ac82f30f1e09ec62d8c7f0bc60d341a78d169ab317fc02d802500460b7407c81550d350b760028009000e185c00b805b004a008c1b582dd1ab136060048007000a185c6c080169b2f18e45df4d299ad21f844ef8009000e001430b8017052a1e9c1408d28977f0d8c5df4a038b72280a6a9c383023e0df25dbc9871251185e0048007000a185c22387aa96e305bc18f837e8c2f0024003800508be1f543058b710fd21e946cb82810fbe24b41a582cf019a0b343f089df1326185c3018815101e00a401280230032009c26e84d502ca050c0b8816f103603e46cd8bb704f60de440f82f90f4e0a940bb8cc10856354c06a85771b321b926cdc009000e001422f87d50c162dc43ef892d0fce1f341408603102a203c0148019004e17842f18bc3085615dc48f8d998a461aac2c688329b2f0d2c0048007000a117c3ea860b16e21fac35382791b2b0c741be4d938fd21e943f387cd0bc20ddc26e4d918c72245a6c7cd5d0bfe180c004805f0cca19a4343856b085e125c1fd4d8d898e1e326c5c2731786176a6aec009000e00143eb86331aba0024003800508be1f546c4cb670c9d185e0048007000a117c3ea86190fc2277c30b8017052a1e9c140831b1b0f02ec1534d8581c203e230bc009000e001422f87d51b0a0264051860b0c2d36161408009000e001422f87d50c162dc43ef892d156535763018029004e35726c1c009000e00141db87aa9b030a543d38851863621426bfc1a5065a0a921b2c3651786253a6bec357059935ee3ef8987169b18e45a64d7993261dec28084609ad30024003800508be328e30c87d4992f18b45404b718012001c002845f13d7184c3ea486d817e28ec15348518c720d440048007000a117c3ea86090502205440780190c2a1f843ef87eb1326277c3a189870d4e0a9c1528c8b061e0c444a7867b139a0df405d8179043e093c0a38cc08f671ae4402445f8f66117c40f85451af1069e6318701034d117e22f8823052a209c3d9885100b601741a2886d1086183431c834b06320a0440a880f04f60df43a8874f0e9a1ce45cb8743130e0b3c1888929139a2f045ae80a1181e1b6c3b0882b088e32123d9c45f10460a5441386030012001c00282fd05f61e6c3c7834b0f6618844158b7110660edc13d8447083a320c406c9710ea91ece0048005000e117c41182fd0f3605c43d9861d052a209c1a582fb0f1e09ec1c1875112e62e5c419882b088e0edc64147b38c062dc4419845f10460a54413834b0012001c00282fb0f1e0bf43cd827b10561074223803f076e1d445cb83dc88bf1ecc22f881b090a24d430e880d105524d602d8025004635a2406c005000e002440687d70f66111c22f881b090a1a7442182810c0620544078b710c5220cc17f82f70f1e209c0d1827b0c1a0d5c49a80bb018227ac152832d192e1eb43db89d9125a1a9c3e482cf0706178409f85b9181d325e0d18815101e00641dd8d7112b131ce27184e50d4927ae30682810c0a1cbc4ef893f135217b44ac493583460a046398c9688bf00140038009101a1f5c3d98171017e1a7442186030052017c013882b088e27ac419845f0a4215dc651861b0bb224d43e849eb8502001400380090f6602fc41589eb0c3e186c6bc878f194f068c65382a89af3017401180271aef07f4100825904f927ae0028007001220343eb87b3017e05c441584470d3a210c49a875519f524d630286f10f4a03c449a84da8f6727ac3118009000a001c242879b0c4a180c5b88833017e20ac1db87b3192e207c15082f5053d325e41582810e57068c39549eb93d6325a395c3b712b20aa42f9872a93d7) (ReplayFast.packedGroup 6 0x2fc01488330012001c0028019065a0eac4ef874f0fc200943c782750fd9006601488330032010c3c587331021010e05f80190d8a010c232405d876e266c02e46c5805220cc0d185f705521cbc49f872b1055010e0148d831065006640f80250fc21fa43788018804b0024003800500b6008c17a8ca2803302fc0148833102a00644c989df004a322450b83b9076e1aac36280431425009605f80291066205400c85f708ca0ee41db83b1004a1b0c365804302d603da1d5c32d034a0ab216ec4c908f90536084834f02990a1e07482ea80bb068c39585f512b1009e1d584e30a190096407801905120a1c352402385ba00940138bc10012001c00288430faa18643f089df005220cc01188110f1d008e02d82dd00ba008c01386c89087210c62c881a908732744218007000a00245f087a700b60b7405f8171199a0b9406680f10dd6264c63487d70d3a1904313846f0d2d3276003800500122f843d3805b05ba31643cd8c9d05ca33361a48ad6993b05c405f80cd01e21bb46864c699a4217dc5434c678d721d42632c6190fd61a9c67c4c5980b6121462c4be185ba2f82610c5451a752f0615f8822972b075c17346c983ae2e7436481f69553127c21b856a93d705040a1867a90770b8424146c984b609f2014c6c9107600a40138c6493d326e43a749358f9a2b02364c4ed004e00a429185771056002400380050d921e3c428c619106f1f9c3e68abe904f16cc5a64817800e001400482dd004a009c18c82c106361e9a3b1c6330ca11c0e128870282ff05fc0bb82a48e0709141be46c98052009c64e428f851e113c3bd4657875224ca30ac3b71ae62a1202dc009000e001430a87d51ad2016c41182dd004a009c15f82c10c320c643f586a706fa0dfc13d8171103e0be440d4615904e0d2c0048007000a016c41182dd004a009c15f82fd0f360b0418c882b0bf305c4223837f0eaa117e3d284dc888318c432944278896118a10fc27b1a1d055619682a500bf087c1be405b9b1a206c4138009000e001402d84850faa182c30a87eb0d4e0d2c18d8a8f02ca1c0a02dcd8d1036017c06f8827004a008c07d8165151e017c6c6881b01be008c01280fb02a6016c0aa89c9084e210c34b80050012001c41387510e9e274c4dc8b350fae1a744e787d4884f363440d805f01be0014004800700b6008c01280fb02aa11f422a878d02ca209c31b84bb1b3a245a042c0fb02aa11f202fc05f108618e4413805f10860d5c6c68085000a001c004882700be210c1ab860d00b605cc6c6881b0506009401180fb019a0b3c5ca87eb13d6363440d89351086209c30682a105fe1b62042c60d10360a0c40a880f0012001c00284850faa18544d787df130e24b45e08679139a303a02fc827050620544078009000e0064002805f096e131c3c680850c56190432387d7106e0cc4540834b0fe2117c3a08759184102166c6881b00be00140048007096e209c04284850faa20ac30589e8810b0b746c6881b00b605cc02f80850c0e00140048007098e1e3425b88270506205440780250046006449a80fb019a117c21385e50c1620ec17f8bd709da1e3c41b883306960c6c6348790884f0014004800700be131c3c6845f09be209c141834b0c7e17e2042c025004611a423a80fa80bf363440d8657104e0214428805b02e6205c02f8aa9063235a4213883b090a1a743ff86970cce252c5e484b0884f0cbc1968d8d1036209c14182a1004a008c0048007000a009c30784410c2a09b41bc87df125a0b3c16680cd038e03e4181882b03c207ec213878d08aa1b22374cc670081109e30a87e90f4a1f9c52c87e1132626bc26b84bd084d1b2606682dd0c0e14a424144418c1e363440d882705060a8401280230c2a1f843f387df0fd21fac4c98a59125a1e9435382cf070603340b480f9060620ac0f089af084f205400c80d50dca1ba435586c90ec6110461c83b307c201041eb842707952aa64138657010a016c0b98d690e07363440d8827050600940118009000e001455482cf019a03ec24287d50c2a1fac35387029553002400380050e722e543a887eb06fa27ac0048007000a121449a82ff1ac10216305883b010a1ffa381c82706fe05a41be8d8d10360a0c150880f004a008c00480070032001406680fb01f2121418187d5105607843058615135e1f843ef80d513be24b437282a5059a1c0c10f8177199a06a232bc05b02e6363440d8827050620540048007003200143eb83311ad22aa424287d51056182c4e787e10fbe1fac4d789931372277c49686a71502195c1528c89059e0dfc2f7822702d2118406a83b319671aac3724aa99b1a206c4138283004a008c0048007000a24d407d80cd19661f543058aa899670cc46c6881b104e0a0c0048007000a0bfc3c78ab515021794167873919652ad614187f70ffa1cb439c86a7054a2ad4165485180b605cc6c6881b104e0a0c01280230012001c002862b0c821f5c1988d6910a22a0441d87f70ffa121439687390d4e24d407d82a506fa0bfc066878f03c60b2a6cfc74f13722a026cec80b0d4e2a3a6cdc33106ae0a0c402880b0e5a1ce435382a5059a078c6ccc33106f9279e0cf89e6951f0d2c5474d8f8b662e32690c3311a41363656b8d698696209a6aec58b0cad329e05f8ca69ab334743284d4383be14fa2dec5bd0dad)))) (q (q (q (ReplayFast.packedGroup 6 0x343406680f50dda1d445bc8cfb15aa0b6c0ed88810632070c15d4d0d80ea01cc03b89c5194e2e3a35fc3510d7d2e2625d875a96f319ac03a807306e633ec4408acf852a351235fc0cf0d7e21f457788991af6184a51fc50b0632065c15d46bf969a20144e986131132033c5a6880b0d4e0b1413d841d192916b62c786ca819f28fc2d680cf10fa22143068357159e18ac32186bf16f12b3e51f80cf10fa09ec5c487530f9a2b3c2f04b89819e21f413d8a3f0b5a15c4442860d06ae0df418c86690aee18e45bc4a3f8b5a16cc44a86430b5a2214067887d147e202c35388070f9a15c41ab827b14fa2b3655e8888954311545c44a3f910a16b42b8860d15b218e4039807500ee0e3c566875a8b5b22742c5889d0c5a033c43e88850c1a0d5c2d6875d11291f6e51f86788ebb16cc5bc45ad80e601d403b8885113a28cc3ad85ad0c5a033c43e860d06ae0794325857116f216c42b6875d0fb6245c25b8aa096f32f3457945ad913a13fc02b80590b5a22142b8807300ea01dc2bb8a330eb6192c31683210ca21fc44c38acd922e12dc22a8d0c94bb117422d877e94670e3c3edca3d0f611d7603980551ae601d402b8212871f12ec52e4221961221e2067c1e1110a18341ab8845010e204c56688990c261f843ef87e90fd627644c3892d0f4a1a9c501838f02e21d741bf8383044209cc36b86db123e1c043868a330ba61f6c1678d7d019e0734357817715bd28ce4948884871f0d5c44c860d03c20e3c444475d8c1a0d5c260816914650e3e30987df130e280c3f38a590fc2264c22383b707ba0f5402086c30eba0f2c1db838f08c12b36566887905fe12145028d68959b2214306835700ea01cc03b81711a6e12dc25d875b159a1e845bc4acd88aa221439c8b971112111c1db83d50792120c0668acc9a6f05c40f08357010e204c6c888051012202c39a87390f4a1a9c69384db06fe0e0c222843f0442175c6ab86cf1a6e1c143ed4d8385060a9a6b9c011022935be1d984609ad3024c0488055020203fc05280ca9ac3150c43e4d57908a021c409895b84e6256a6aac5410c4934ee0db82c0938f00fc4e34d31900a200c39e89b908c2193c52bc3a514ad343e4ff84269a1b07945c44c47883e10ac2ec4be587f2127a58ac5bb123d244e2a18912856f2c541be42af856e0abc2908957072e181a59bc373138907c607c853f0a6e07c42a44abb8c122d32370c6090dc107960f28abb11312bb62bc8a3915092ab615f80a51055059e0b384d6954f088c1be4a7d8aee174c334831906f921662c0850a8f6f1824623473f8b163622362c58b14f907960f28858868f15ec39f41e58f6e220427f83470ae2180c2fd84df00ae016444484f509f222542d48be503ca15e4362893f0ace0c643fc8aa7155a2284551889c8f6f0d1c26f87b709ea079644a81e5166d1ede444834715da0d1c1db87b70e661ed44ce80bf08ca17dc27a831b03ca0aaa42cc4ed11211f8e0b88b3c868f13b4448834709be1f8c44483b70a1224fc3fc84f5112a159c55388a10d3a2cec44e47e389da22442bc87e2868f13b42b885fb00ae01641a3889d0cc613d42d44567888e0edc2ec8d4d0a110d1e1a388a1154e224426f858b09ea225444484470a2717646a68a8a868f13b41a38513113a189c2b3888105f60bf443e887904f605c443e88910b16180c02b8889007e2af427c87cb0d8a1bb405a80f68acf2244289889d0c4e216443e82f505fe221443c8527850634821a3c5130c4617ec1a385270d290d1e18c889d0c4e015c02a8349068e0bec17e887d10f209ec20e874f13722cec6ae889509de2242289c6270c4615c42fd807500e6015c02c86630a2616a42b386951a1a0bc41b64d0d8ae217ec58bcb170ccd33b62bd8894996f0cc46ac4cb583a607ea651c50d0bea0aa21d5c647075527862bc855a90030d2c145880119da0c3a3e2c2bf057604cc11e80668d6b1ad43e24247848e278264ec26906ea02042e74c9389e6148a62ac45118a9321e225861698b3190c2d0833d0ccd2ff60ea853897d72214006800b001e005a5a2cb450ca52f8633c89cd13d6092448f4a899512238a288c021003e14424a1c61312862a6a527c35f12520b342d88a4e978321e4006800f00161e6a5b9c28305992c5e02b8055067d256e13c86cc808706940214005800a256a522c0051aa9285e0028d30937f00144df4a13800a355a43ac00510e928060028a4486e300141b84941800a324a49dc005196924c60028c86909b001465b407b800a01ea03cc00500f100de002803680fb001403e4039800a00e2421c00517d500ee002803a906700145fe482b800a2dca411c0051275019e00280668b4300142d046b78bfe181425386b70951207e20883fa846b08d413e481b8252045240bc5b10a7d20563008482901f001442647d5845a084a395c005007200ec03d807d0b9e14fa364c4f50b8614fa362c2bd05820bec0e1405b9ade1d4a014c17d0399008e1dc83b1126100660d0819b1265002605f805c800f28044af4005800a002400380291066016c011801910360bbc3d382f30f1e068c17b87d50c321f844ef8a8c803305c400c43ab8b861a5219bc27b15e62c5c1be40198046016c00c8823102e0024003800505e21f54176878f0c321fac353827b0709010e2cb83371281009631989248033) (ReplayFast.packedGroup 6 0x1fda16fc0ab02421ebc43c42b980ee01d403982b9171e009c45086410ae2199c18c82b305be21f40d18d4b0ea21f2c19b42df815604846ba8878857307c401388a101560794320860708920acc090887905fa22241db82b9057e065c53c8ca8857302ac0908879004e22844448447076e0bf40f881e50c82181c22482b3016a11946ce8787056b21f43e6876e856715c401388a10aee0acc2c58ad0856702ac01388a10d3a0ad20f8c5710bfe0b7c44082b303e215dc33482b58b1622720f8c1f105be220415a82b910fa221401388a10156048443c89790f121a7444e8a9f864221a44f48d6c92f3048443c848501552206090887901560b7c17e809301221e1624281008c2b068c611898f12910b7e2ff82df015615c401388a10d3a2c5a16fc89d0b1601dc03a807305be2e3a15cc0ab024221e404a809105710b7e19882810156048443c8095012221a43fb872d10220a9443e819705730bfc56341f18bfe02ac2b8812110f213fc04a809100ea01cc02b805500ee0bdc14a829b053a2e3c19f81c503e20b7c0fb887d1aae1cb43fb82b90cce2cd444e42b98156009c450869d113a18cc49341f1824221e4049809100aa032c07c40ab824221e401388a109fe0794049809100aa226455c80ab0c16221407082b90c0a25e414a829d07a2120c065868703e10ae60908879113202ac305888500ea01cc03b82b905de0bcc30c8b8f188a21f215cc12110f22264055860b110a038455c8027114213fc0f28093012203fc07c82e505ce2a7c34481d70a9214dc2358bd6815722044428615024221e404980911b0a009c4508da5113201dc03a807305722e3c30987e113be19040f280b50f0a02ac3034785850230f215cc0271142220444286151132369430987e1132619040f282950c0e112415c82bf016a118a15cc7851102221409088790c2a024c04882b91b091e166d28027114222044428641052a226430a86130fc2264c4ec8571057a19a405a878491030d2c4404b43830e070a440c88110fa226430a86130fbe24b43f089df024221e4049809100ea01cc03b8bbd171e0a0c0d182cf16860aa25dec0271142369444c86130fd61a9c440887d04f60df418c8a930c2a1f7c49687e70f9a1f844c9864109fe15c40908845010e015c4ea8669016a15dc3b78af30842118c2fb844f181d220601388a11b4a226430a86130fbe24b43f089df132627643208571024221e404a809301220d2c14582cd059e071c06681f701f2065c05a8a8d11020ae433487858aee2ef230ac899004e22846d286130fd61a9c3ef892d0fc2277c3208571024221e403a807300ee31d4442828b06960b343c2887d05f22e3c547816f0c2a22223c2c8850fd61a9c3f387cd108a021c4098d6d04f6072c18c831d063e2a4c3348bf90f0931d6090887900ea01cc03b82ef05e62e3c408887c8c2b1f9c52c87e113262764090808710260edc22383dd0c2a31d40204da5913a2da444c4ab991322ae46d2889c92ff11544bf4da58c32162c3f089b910d12ae655c8888966f264c4ec8b36977307441714ab99132009c45086410ae2111c3318577157221f45a9876e9573226451c812110f2009c450864109fe15c433185771772220417c805700b216a403a80731952065c1d58ab906d92ee61db84470c321f843f389d9132629641ee8615876e04844228813150a308c30a84e509c6010405d8bb89b4705c414a88850c660c841a587f30ca136762a286249b1b00446c64121824222226c6c185105532fe22c84570efd064e14182d08243064c27f80271142015c02c8d8d1132048443e85451b3a22742d78cbf112a13843178da1876e1b1265fc1e500ea015c32385c3197d36766c688990326048443e854509fe15c401388a103ca015c02c869d0c82188c33185a90b8634bc5af412182e2111c0438813007e09ec68681eb0e321c5c50686f112e21d4c3e580f719060f6c3f6841d0bc6178409083b50452095469f4d8d888e117e0b8861908be1fa20c9c889088e071c0f28d8d0a7e0f240c988990c321f9c52c83b707a92b1627281770a151ad635a85c0832736743e58889038e07946c6853f079214e42a2887d1b422b1401388a10aee162c0c9889c958b071c0f28ac50a713686223803f07b61da44ec889509c215e42f181e30a1536764448447038e07946c6853f079214e45cb89d307b6186401f8ac31131363601388a1111216c42e188950a27111c27085790a252b46568889c9af70e4c29f4d5780ea01cc03b829510222e3a6a2c34919f134de270857915bd2ef630a8888966f2ef423040cf8bce2c02013c0cf004e2bbc43e80cf058a009c64a8889007e0edc68080cf058a009c64a81710cd601d403987710de603dc07a80bf019a2cdc4404d0d807e05c413d844709b61e843d18a0d172e1f340f68c830a0e2af235fc40b09b9009e44c80cf1112343443c80e10d7e0d441db86090c261f844c98467076e182430987df130e1f844ec80cf108a024c048808700ea01cc4098077016a03e417782f3171e21f40d180bb1306009c2f684e50cf6273435684c10db51afe2dd86be9a1b226444486090c261fa45bcc7a516811afe06782c50cd601d403986bf0bd6182444c8c951a1a0dcc5bc4d0d80ea01cc03b829517362e3a5bcc0cf058a32544448aef10fa00fc0b884ff00ae)) (q (ReplayFast.packedGroup 6 0x20da36cc2a10db121163068d9a8b0b161456e44b3853a2192257c4af00c612ca41fc60d149d20de335820e868f18bc1a34019803e0062011c01f004520ce150820e8db319ac36c48138c722fa23eac285107d1e2627089e08eff18346be46b78c660e1a32ac63f19e515c631d8c3e8adf10dc5f743978c0220ca19fc4e115150b7e27c8bf0856b18e45c942af8c962f2a110c1451991079612f8cb8830f061c3ea40eb815a03aa04ac76b11b1024e013800b001e00344074091804e27ba043c00d126101de30c87e1132626e45988460804f009c44440758382148a039c31b163101660cb800680af19145d54055802206dc4154027804e2284223809100aa0e9403a807300ee016444e8095112a192c02b405980ea01cc03b864500af015c3ad4055812201641df8395072e004c01388a1088e0e940f2807500e601dc02b875b0c0e01cc02a81150d6d015e25d844b184e1352013c057004e225404880590b8615bc1df402780ae025444e8641004e15c4334402780ae025444e82211132024c2be857f0c82111c18c8845010e204c30c87e70fd61f34353802710fa09ec62583850b6e16d40b48a98804f009c44881e505be150c65f8a3f0a3d088632085711545024e2238027112218641578543056a1f9a02bc44701220e94013889103ca146402b88990c321f9c0498a590b620882157c09100b20efc1c984470c321f9c3e685d90b622f4202bc65500ae01642d58091004e224403a8077055e1a743bf42af8ae2015c02c86550b56009c44880910a321e2432086250cce024401388910a32079402b8055055e0cfa3c4c65500b20244013889100ea01dc3bfc5cf077e0e4c4db40958af602522b7c395002a079403a8057042615ba2c9c4bb09a908865d983d4812715dc5ab40918b26009c44881e50a3a15dc3c4889901222d4430c883710f902460f280271122164c28e87891132111c02b80590caa16ac44a85770a42065c049809100ea01cc03b8b8f0c321f843f389df0f9a17642d885b30a6e14e445083d1030a19043bf8cbf186a181c0f78281015e02a407c82208f1315c402b805903ca009c44885930a3a19542d58521032e01d403980770f122e3c4e78aef110a297445085cf0a7207bc31488950b660a0c2428879017e0aa45db872894bb015c02a86410d3a32824e7c05700b2079401388910a3a19542d5852100ea01dc61a8af9030a14ec29c85cf0c821a74303895f88d6188a3c4c1e5004e22442c9851d0aee14840cb8b5110fa09ec55e87cb141a2fd43c44655804e22442bb859b0ca919de14a80e105de0b9a2c9c0271122164c2a088988b271ae42c94655812a22722c9c60f088e15c432a85770cee273c45086a10cc622742c8859312bd273e22386550cee15dc2b880271122079402b8055139e19a42918a3f197e06dc19f4a3f83ca015c02a860705620cfa4e7c6550f42183c44e86a30af6225458384b717b119de33b88a10c82191c676889c8cef201403a807300ee182456c889d0af616442c988950cee192c5c4495f8ae2079403a807300ee19dc25b84bb15421d6a33bc8050c5a246c30487a1108a021c4098b8309b619dc35589eb1629246e30484bf0b7219da32ac7cb088e178c013889104f6358215cccdf0f61025643487f713a6025430c8898812b21a43fb86ed0caa0254326891b110a0bc415c887d00ae015464a888902e200fc07b834514dd246e32a88690ffa1a9c15c897910f9195648d889900ee01d40398b8f012a079404980910c660c9c14286550fee1cf439682a7016a02fc43c89cf12be1124225875b090a181c080864905fe1b6445049cf8bd2257e1428327054e02ec4af81971916009c44881e5108a021c4098461074a14842a3888910fa35bc1d48c04923701dc03a8073139d025603b807500e6025444c891b139f2e3c4d1c63316ce249248dc295110a18cc48d89ce910318cc65b4095850201d40398077012a004400980a9015e0a645c78633064e19543fb872d110229fc43c4881804e22440f280930122015c07c80fb05fe18840e08956812b009c4488541110202524bcc3211ad922066d1878990f20cde17e8a14812b0254013889103ca01d40398077171e2be419b8879017e1e2429083a518de0cdc43c807700ea01cc5c78281064e29fa3c4c02716550cde02a80cb012a01dc03a8073171e21f4049809116460cc40128337090a03ea19bc885019a0d2c55a40958c660252155c0bf064e0aaa04ac07700ea01cc15c8b8f004e22442a38281066224943fb872d012a0bfc6908878812b0a0404a8091175e080215cc0271122151c04a809105710b7e01388910a86025404881b119690ae60de8a9085670d5c5b9418f831e077a0f8c1c713450486306820e81570bfc57b4027815625e4090887905be0bf43148ac3024221e405582df05fa009c45082b90d3a227427f805700b216bc15981f103ca01d40398077066e24fc4ec87f90f92193c6ae8ab115e618ac3188319112a16c4303875b057615b40c38a5c866f02ac16f802711420ae434e889d024221e417e82b303e20cdc3e489b90c9e35742f68a3e866f09ec1598acc85bf009c45080ab05721a7444e89790566048443c807500e601dc19b8b8e85730ae444e80ab12f201dc03a807305be2e3c159812110f20cde6b482ff10fa0cc401281a31a96) (ReplayFast.packedGroup 6 0x57444e825b179509d6013827503d90c2630487010e120b6c1e8860f0f9e039c22c832282d705ac65842db83560d2430487090e0222d420582db0f9e13dc22b8483019a057416c82e10a7e14ec1348da7127222744848619120610c43f083a313b20c2216dc70105b62e1424042db8c121c245708701116a06ac1a48295019a057416c893912060b6c51b49398a86231c66d88f08817039c22c848285b71eec4ec85e70bca076c27c82e70a7e16c46d389090af2254c2858203127106ae30487090e0222d414a82db131636ac0738cbf0c0e039c65f80e9019a357446382a108ae1f3c0ed853f0b62369c484827b0c321f9c3e68c4b0bb6102c0d54dab9716120c6d4c45908ae1f3a4c5cd5d118e0f241e888f1007e36a45c587cf08b22dfc4c589029b530a540738477197e181a4c5c3b71315369e2e385c5113906ae13d86190fce1c5c44f88410afe15e4478803f01e62fd40f580bd02ee06aa16dc6090e121c0445a8d5d118e0a5416d82eb019a368e4788d9b807e18643f486f118910b6e45a8d9b0bfa35744638295038e355c16d8da3057e065c50888f09b47033446388b5016a03cc4784d9b9aba231c14a80e905d6071c478803f0c321f9c38b8af48e130a54384836b01d20bac6cd8da2835706ac6d2c7050d9d368e1b584cf0c1e361435186989b370a541b580e905d6133c320869b1b0b133c074836b00fe2e2c29a8c6f0906116403c4b8386422e0a6b4c3f90425357614a82ed17392e9613d8ba4979f0f441e9800b0075275e0ed84f9001a172c5e747099aba0da44eb8d690d121a2c40a83d318de120c30084590e1214fa40acbf1012614a440a4d6993ae35741b483490e0235a44cf8d851afa172c0058b3119da2f026c2cd5d06d21c0425b84cd163a2f026bec693155e17ec24183d3012535a604885cb099a2abc6ab4d5d852a275c1758d5d03ba358626680869abb0a544eb82eb03ba021c2e5869b0bfa355e0ee893b0905035e04c80d699e70c7c68b4bad8c922eb2676cc671731337e1908ce50e9e26e42204cdd826a032266dc6190fd61a9c3f38717007e09ec07981ed06fa02d40cb8319058507f60ff81fd046609f24ebc0e70c1e27cc4eb8cbf0a7e0f4c23c889d06d22ad434c8cd98c821a8a664c60f0a9132fe27c84f7006d275e4f980e705c2077450b8d41099a190465f8698905720ac0648061038503ce01f861913ae03ca65fc60f0d45284601f8a110c3132e62fd853e8e0303843804cb583ba0da417149f38b96173444e470193e61c04177829505ce0b940ee81db06d600e40488ca1879e31ba64ac6a30d2531d64c9846298df2fe422b848293e70bbc14a80d905ce0b94380836b01220da44f94bed81f204940b949f388b224ec26684828e030bbc14a8c310cee03840ee81db0e0200e422c80c5016605641b947018c1203842f484f707a2115c24188f1096e05840488bed074a11844c98c988497231c46b8b511205086e0bb824b04361c022dfc9f309b116f62df85bc83c70cc4381837d054a05540f18701839a1c040d44c598c5a1fdc54049e386fa278c1524c3f86d2077455a85ff05c530f62ce8541136e14e4566818d0ae9309e108800c980b05941bf4bff8b9a1a52553c3e50d99017e1148aa6804f089402f4005804e0012522c0271489285e0138a16937f009c4df4a13804e284a43ac02710e928060138a0086e3009c1b84941804e250249dc02712752136013884c801b009c006400b804e002a007c027001d2fe60138bfe9047009c4114955804e2552022c0270089252e013894a80cf009c03345a1804e16825f8c027010e002c007800d007614f25f7c6410c8a23ea0e7c60b039d041636781050db5216627088589797009c02281f6977b0bcc6184bb7804e2914332823b05812ece013800f19b12b96219843715c92ebe325856a975712dc34b4ba18d2a21f417547c5804e06f46a8852108321f124eec60b13b92e4e11e823b05852e264f4886897072d9c2204b59804e1a5434989f902c20da466e4b57804e16842b64b31804e003c66d4885804e0b9c29d88850a712cae5d185d896471154254897f093e2c5e09589e0962b099c0ef4af9853a00444b182f1014a20ba577caef121e18c447d4aef8c5a18dc47c4adf8bda179456f42138ae615ac131821295bb09841094ad9804e12ac2568a4510e92b460138c590cc52b36216839b07f52b1e2a285389587039c1754ab983622fca55ac5cd0d3527860ab89e0954715ec4684aa18a86083a54cc16102b226b2384c1db00f91c063848700929b0dac1b48b8e86670ccc13c837c847f080c11f458189c2185a169c35f05160b4a1f5c1691a2d0cae5a68a3d10d1048e55887f90f7a2e844a687f10eb21f343fb87350ff61604270862f0d8a160c28585d90bb60ec40bc821b087e090c68b891f0eea332c35483eb021602e432a832b09a6048a548c869147a300253ccb370ed129be14588c894bb104c1fe4a4f82ba0db251fc4a9093e04ac08a49ef80c212d24f0c0ad0229273e46488a512630d2c67248a1876e2d6244ec0270016285a44cc1711ace2a1a44ac027001a003c00587d6912315dc2b588709113096c0ff488582ba252a43ec267010d21e669088a6810f009c0434865804e133c5ff800d00162fac01c803705d520fe145883e8e4318cc390483783c2))) (q (q (ReplayFast.packedGroup 6 0x277c52c86a707aa0e945b385431172316c4648299052e262a5b3c4ed0a7214840c78197037a2a34464496d879213b42d8852d12da295e3e68a590bb2295c1ea445f888e183c5b38beb099e120c06f845f114d2d9e2e584cd16a6293c2414b5988f611f41e980df11391ba60b781710dd1103630581ab0c12239430785cd081a23642238b53096e186461287e896a71a6466c869a931b191c34d43eb87d60e0a206c6090c1606ac47285cd0482215c44188250c1e0d24132898d117209ec46c8af10792111c30c87e70fd21fac3e68a590f4a1a9c3b78c4b07aa0e0c6a9805f081a05a436586d708562c1a578c53f0a7a13b42a4498d8c1606ac46c81ab0c16182447285cd131a09943428aed11ba09841db8a390c1606ac2f38509153615dc46f84f50ad92bb627685430a71285e0838c12931b182c0d5860911ca09941a485cd142e14e429f860b03562364223860911ca18643f387eb0f9a29643538aed11ba150c45c827b0ede0df42bb8319064226344714aed8c1606ac46c8a3b888e334a50bc60b035613d427688df11ba236430c87e113b20cfa4a6cb53157924e613281de8d23133c6b0468f8c321f844c985358bd22bc2143c53f197e25fa0fac19712ad07b64f48c5a835707d40f681ab0c160b6c2fd85fd0bfe14d434887f506d20dac3478d7d13ae0b8414347f58d3224d41758d851aad1a462fd84cf099a1a443468745012514d60f6860b035607d416d85ff0c1e1a1434185350fea077461f82eb01c20c1229ac1ed0c1606ac0fa82db0d06192432085ff0bfa17ec0748221090614bc1e88535127218643f089df151a23140cb81a312ae240249ccb67035607b40fa860b05b619043248b350a691fd630581ab03da07d416d86830bfa275c5e7848308f603845c24535919a2e0c46a42db85b6133c26685350d161a1c3a288650c06024a3a2c4cf099a1fd40ee87450c060a6c4c5853e8e8b0774175874508f20b7a3fac29d00160774561453585b61334267853501ce0a740058369174114d616d84cd099e14d434a8b5906d225343fa89d7012613b449c87928a6b0b6c26784b70b9a2fe44eb86190fd21e9458387aa85b714d450b82da8a6b0044205853506d20dac5e7453588160a7434d85351585285e50b869b156a24d45c5898b090631bc302803905d5285e1b4836b0d12275c5e78a1700fa13dc51d82e10a7d285e50b881485b727e434b87f506920da41b5894d13ae002c16d878e95c30c9c0128a8b8e920c4248ec29b00f11fd61b4836b001d08461798210850f08843a283690d1e2b820fac1ed0c1e075c3fa81f509f20a1c3a241f583da06ac0fa87f503ae088446585e7123a18644eb87e106d217344ec8b8b13fa14fc2a18477119e2f5c54588d095c32f3c29f47f5835607d430581ed053a0a6c3d383d10fe9244e20584cf122528ee650800e942317ac2f2857b196d1f3e1b580e305d50a1e1b5836913ae2f3c48986030f9d08461b580dd05d107d60f6891d03ae0a6c11089d706d217345d684f90a7e0bac23c8ab50c8214e465a81f5032a08442a18bbd0bd6179414388f311ea23e445585790636266e05f8d58850f0a1c48ec1ed0c16247414e87f513170f4401d47f5853a180c0eb85e70e121b2429f85b10b9a24d463787f50f261f0c49dc5790acd24d607489f2923b075c0f6860f0bce08843a28369179e1c2436489130f9e14fc2e5800f0f561e4c57687c29227102c266800a8f9f13dc30081d7197e210c17382f3090d1d1611082eb158627cc65f8c81006d0a1e0eb81ed053613e411089d706d20bac5de85cd0a7e11e455a86190c821f844dc89df063617ac22082a7017e22ca110c36b050d07b60d586090bd617a446b81ed0c0a36a40ed822105ce0c6c3a288c705e622d405f89948e8b06ac30488d703da36a40ed860504420bac1a482db8c3232443f542218c1223c430481ed1b52076c23b86010356235c07088b5017e14fc066822112061c2407988c683db18240d588d703da038445a85eb19ce18620f6ca3b0c1207b423e847f07a232bc16d82eb02c20f4c0d588d7123a1f3c48986b90e89247627c800d04c230ec0ca4913869217ac2f2831b054e247418842db8c1207b423f83d1195e11f40ee81db12761f3c0ad80b30c3202d43f0899305b507b60d5860911ae244c1e88935118e18643f089df131614cc297881103da2a324c5c8d7118e18643f586a707a232bc23882eb0692316a49ac60912260f4465784710356235c0eb8b9505d60bcc1a48c651169244e3048913019a038407480e7116a32fc4c588c703ae1c2429f88f1120616c46d3861912121f9c2bc8934931718246d14939988a1862489c609090612dc58f88f08e1313b448947018a8614ea184c7610d9d0b6e2f4846284eb039c65f4221876e17a407080e91b4e22d448480bf13360cfa0f6c19712ae240a0d5c6090e021c2445a81ab096e2c720e7c00b001e1f3a0d5c7090c120b6c4788701116a06ac1e983091272231c01f84f903b60f241a4889f10820a5430585eb0bca18643f087e70fd61d0c38b8a590d4e366c1ec83db04ea10244c5813b039e06541018317061e088408d8cb2839f18643f38717007e05d43048873113e065c50881ed048a073c387843b00e1262e30484f911e20f4c0068261032a06dc1db89029273076c17689f5035e) (ReplayFast.packedGroup 6 0x25dc4104dcf860603e26e6c4551b99078e41b81e31b8e00326e6c649098e20dc24f4dcb84f622fa407c28b11c10b7e04982df101d372635086629b8f15ac13185729b8b24a446e4dc3835a06526e0c11300f1247614e891c9b7f24640124dbd8862276a0adc49f02b6129a6ddcb85058136e61a588e294df0a14537415b82b62e126d8c1dd10992f9e1af88e29473243451c8be69563240c484890f17ce24645584da380160452362c8ff120a1384362456f91d6320c45743438af6237a03bc0771b4614541a1864b187636c432580151b5615bc0b0800e8e9318cc1908749166936ae22d8daa9b6f181c5ef829900f136ae325801307f236aa65fc8d7113222d21bac9f1160d0d0e6d18db107260d0c28a8cbe8687368c03b8db10026005422d8395072615041a184a90c920dd264ecb35167623421bac515090605746db8c9d06ea024429f4db7893a120a6dac4b51b6704d409b82c086eb02041ba4db194da01da6d7c2ef19651d263a4830e93cb1a7c4f2437581060dd26d6c29b053a01f26d5c34309511b1647f86c5121532fe0b08cbf04ca09a429f4da380ee0f0620b83c6868704ac0ac811480ef01dc32583430a2a30ec1e08da302c215bc00781e29b4701dc32583430a2a0f041ae81e29b37056403c845d0945078e41b83bf00ca084a0bfc17f03c53566482890b18ca234a6a1c48308f612140754ca19942243a684cbc91541339e2bd8c4c994324245a3890c979306ac5ec890c9743173c0494b03921e2b8636c88d494232c0c46b483788220e541df46e1920a234c142857b15c1127607080e7006e121c1c98bc886df243c48588c5035620da182c90d0db2234a03bcd59068614541e08ba106de0dcc0418ca113b601dc3228669094e04a408a829d00ad0b664698285062101de1a1854100ed0b5646a8ad7116501de03b8ba11a1212dc1e0834305aa241c48786e112150b566ac83731942096c132826906de146c28a83a505aa0b6407082e7053a339a16cc04503ee350a16ac36f0a2a0b5416c8607093a0c14179853f131602cc05a8d7d120a234c508820e9afb06ac10743058a860c1203bcba1078235641b98ca104ca0d0c28d836f069219dc6bd82ed00ee242c4628ced116535ee14a8aad05cd01de1b78349074a0b64176848708fe0f246bd832100ed34266ac8ba106e6020c4ed83c11942127c3228d089433286440c4d7b91da230c458803f173220341ec4d618af624225d0c4c71741356604089db17c934262ff8ba106de0d0c1e08373010609944ed84a1170a342400980ad1ab20b9a674c28519d135662ff851b074a11f431083bf068a150c1608d43841e26362f481ab131a242a684c37304ca09a428a8ce79af601ea5d0c3c10c922e84673845b08ba328403c836c99cf128c24f815913b63366041836c974319241a1851507820dac66d845b08ba33645d04cdb8c0e128c24f80b119b3276c1ca807c99a7179c306850911b932ce14a82be8ca30c843284c918a8a350a1a1c34302b221521a1cc91068632cc2504cbf898a003a65cc903121223c44878cb789c23682659c161098a003c1e14cb18c7218f44844a9b92062a6c4844c9199220f046584b85814e2e12658cca100fe0d0c42a84a6995f18cc31e8906994b0a145704ca188b6117403d4c9184ca09a46488cb88ca321c43284611835618425f3cbe7121d21561e183c7002621521a2c06300ca0d12648c393078531be48188d717ce24644934c658af600925c1c87117062402622c8d9189a237a512c03f14492f660d5860d11c12e0e2bc89068c5f18bc5c143c187822f6261dc26904c215b2609c455094d2e0e5c1890e97f315ec5484bd9802a0f0c1df84f30a36018c2088bd917cb05840ac84a1894217f42524bd9801a02445ec82610bfe06525ecc011001a024408a8261094e18140ca4bcb86d60da40064b85824e0452572c29b0106020400882af03b6181c0ca8ae5042a018408a84a1085a10c457146158c2a2402517c285145d185654d890689970c9c30a43c1802a0f041f783be81fb03f407f812d01950f061e080830102132c5c28374977b00540088ba188aa128408a8063077d2e1614d851b09e6020c00a82af03b60efc0ca80650429132e32484cb08aa127a1e0c08301020d0c00880150782018c08a8b8506ea2e8426284a4974317f457284a0970b192426584a4970718b431a890696cf0bec15d462f8c5a18bc48447b7921e242c48387b7120126361a389048a5f14bc0ca496d91a606ac4688943119d0b4e30682d28e0304045e9804686bb192c22d8be486b70d6c1ae891e839f00340e7468f8b862632305c607052e0a6401d460989da074c380445f89da14dc29f854303bd103605f88c88357182c0d5840d11b1039622c80e50905103630581ab10ae220c412860911ca183c2f484470d1e2374276840d08b2115c00b8175036222e442886190aee1f843f387e90fd6264c3e687170f4a1a9c23084631896137458383a5023a16c40b484b70856148c5a98197036e0d2465288c900be34220d8c4ed0a8606c44ab440d8356182c34788dd088e103430488e50c1e179422f83c907a62fac267896d11c61a8c5ec88df0af6214445c86190fc21f9c4dc8a59124a0f5446483a516a125b61e98beb099e0f24276860f0c82181c4b68b53069218643f087e70fd6)) (q (ReplayFast.packedGroup 6 0x322634c9ff18d134ae0d189e297f3233c2bc88d0928319144a08bf91489342646b88f1118e329c45a4cef919e240c5cd88ac99d7111c05f817113d92e4e11d8b93057602a406447dd8fba2dca66dc19d12c1336648788b317362352652c41b0b5d2f762798bdc994337144814a498256292202ac29700a931e61db88f096572cac32744fd801613f2637c18500712fe62d284ab0cc52c5e24f8b1709512fa61a58ad695170a2c319832110d20d2c5454be388620ff25dcc171115d0fd60408cd8822b020400983f5022a12a25d9c239174b04a4033496186fa0dfc121813d12c12e864648a87114d0fce4c683f30ad5126e3008823093608c242ac34b17d508fe1428a8d06362aac0cb830f04da08fa27dc3f906ba215427d4b7f94262ce2424c3f710912d1e3198ca4894b018c20d84a49687082c6604125829e04946d147738c661dca59cc4ef187615b40c3852295cb18f4572476d85161dea27ec00d001e1e4a0c8c4fd173e2ebc0c8876c9663192426386928fdf116c3f74afd81b600da56cc64515b22b42097c5910f6104b6096812f05792bae59988b295cb0a1437f44a5893e2bac2524ad393b2277c63c877a95570c6c1be4aa9811e022c26e4a5585362ee2505c46708c2030455549f180fa0ff227dc64b002a13ec6b449ef811602341c149a580162cc24c6ca450cd11fbe27d87ee870f1f844dc838686730ce4329422d845a2d0a2cac3b90b2a14224c4c42515a5246648c81bf104633aa48cc2390b3613bc0db8a4507e6084a42ac4a90256284a3dbc3211749036606c80368d8b031c16141118222128a0a4c1490d891dce1938285061d1b160a180f48a37336c48641e380162eca0e1c3f5001d055e03289ee80ef055c20b83c700ee070c0f1868f0c921a6c6de852d1645078e0ab851b03c60e4c256864508b6070c1ca84a913c2004c362451b82ae1dcc2ff864b07820e944c685430a36105c6508db5060a0dbc5a38dd68ee7070c0ab8417106e0efc009845b072612a409589e10d8b14bc08a45158662234a24cc351197512560238dce8387070c0ab8417078f15041e3439995fa23a20e1c4c702ae12640e181e314a6125425b8417078e0e641c980150026150c28a86c5053e33bc2d8820f035623b44868b070dc327c45ed46c58d420012309c26304be14fa0e1c1c302ae126424a84b7074a131c317861317061b146c487b68c2718bc1d2898d1942150c1078b7f1026201440189d31372184c4858b39120912766a787f68387078c1cc8157092e1274529415783c6004c22d83950726055c48c81c3094215044c488548997282c46a41c3898e12dc0f1839507321b840ab8393002a004c5298541074a0f1c031884d0a8a32bc65c806500c6070c1a28a3d099626940ee853f0b621dca4eecb8313b9132e5c18ae50995294e26284c9001d28e621b85ce941723bc4628901194e22ca4eec90711de34ac48049a59706201440187351372206c4d289009037206c5f188d0934b23f45d088ce90372f8c61188c08dc3192c554449d8c96371a0abc1e30dc20e5422d84a107261274241815710a912761ca845b093e19242ff80150942004c1c9851b090612740ab8d09103636ea4c4c1570a5d1b860f1839508b6004c37089198c8a129c678881b0cd11b860f180770dc218ac324864b13120e9425b83990726152451c84c50992003c0ea853f0b62282c5c185e703562f2447f8d5d0a1224646ac49898c96192431584b707260e942a1898d19421314264800f1312242c5fc8904931332844c481dd14aa2bc24c4cca113122fa2370c4c703c60e5422d84a707322aa40818cf100ee27741d284b70f6e32bc1cc83930a922694262800f03aa14fc2d88a0b03562f246ae86e094170e945298a0a934b32bc63789a493bb004c1ca845b094e32bc678881b02060e6428d85431bb227745bf8d7d06de1b861a886e09b5b15e4695c4e10b66159a505c90511fe15e45054c6f9aba31ba505c90511fe282c5f14cdb86ae2382669c91711b9306e48b88de9553116c6788aa91b8e003a28ac5150c0d2fce1ab88de977b34ac36d4bbb8b66243a5d0c33117752b96572860d19a6238c6df88c895fb313447e484d8bfe2132572c8131bae201439a8be30db2233a171c1dd05c5132e481890f118e132c46b43c398b622e20f1c1e30a820f0a265c58b0995062e14a82f11966181c0c5882e947b0b0415d82fd0191213630284a719e229220f1ca6d03c508565998a3d1699078e6e681e30c8a37220f1c21503c637341e1884d15c926964d2890c95cb0efc22a851b0a2a0d142a189dd906e2f2465789dd1bb2083c30987df130e2bf425b84a11b7617fc14b8cda93bb2f2448288c31216243447085b3169a306c4bc49a593ba243a426c21503c637341e184550a36145403b884d01ce00dc14d8ae513b62e845f982df08f22ef2426c9a5109a2e846d682ea9bb332bc486890f1ac236226ebc6d911a126965c581dd00f60a74175452f88aa26920abc15f02ad08561e181e30429055e0ab84a0842b02044ed851b0a2a0efc03f8065042a115467885ff09921284089815700f214bc24141e38786145415781e29bab04945244aa98c960fdc5544dd39802073a6e8c29505da0aea0f1c64b106e078c22a8cf093bb277447242238bc2088c2ec4315862a0c44126820c92ef) (ReplayFast.packedGroup 6 0x160c188831f110e250c1d881a69cab1f844ec863d0fce29643a18103088e0cfc1ed88dd007a0a2c5f6831705f2154472a4e818c221f844ec87430c7a33a473fc8cb067e233a73eccf71bed044622e81109cf70c741be8219061936564f7895b1b2a1aaa73cc31d0d5528fe00984f7147e14fa088c4f50ada207c32e8110947f116c1cd8a3e97fb15042768e22933f2e3c4cf89a496ab13d42a28bfc885310a45aa4e778af20cfc13d8e759a9a2af2147c2f1052a32d20d3c9d903560a2c1a5828f0ef60b340138019158a069a205c6670816198a739c07f01061a3c27a8e329927324c2544e7190fe24dc43d4e6f915a372c3f64e6d8c92340a649c42d073629722b0c1b71925157e2af85609cd7241c27089009cd32e043344e6789ee13e403d4e658c923252731c6d70e41398617782e4836b13cc0da851e99c726fc03386690472147a205cb8719c5070e263864901060f4c6b4840b0385157e2f6855e93b713b46e289db0a3a38043ed4e5f89ee13e403c451995e6231203bc51900ed39762e68c94995f32bc4dc87bb0ca2241c3c489009cb723646b688ba9cb315e45aa492389ee248c0074e57957a232a71fc4f71c7d07560ea8aec9cab23fc4748851117d263e408898f16952c5e58b83fd14ba018c4f04e5383aa14f2728c16f06fd38de324869b02b229742548e1f87362f42648c07f0c921a6c0ac8a5d0952005427b839b192135a62e58d689c2313dc30349f18536289a0e1ca3f038638dc4f84e0586d21a6a444c3311c3d21f6708887d1c090db61fa836d012222224aeca6f0fee1ff439686a712ba273a727c27b02e237d2726c2990c0d2ff62e38bfc9093192c2e288489c97255c61a81c100ca0efa724c1d705ea22145ce4e479b8a0e6c711425d84ba01da415c82b105d391622d83f9147d390e2bb851d170505ce2e38574807300ec01c807b1c5e14f427a85ce825b04b40b94e4197461dba71fc5cb079e14da49dc8a9127622ba54ac7391529254e2238b2a883310cc21b8536878f16cc4a9425d88320f1a12cc25d04b214e271ec903067e23c2131c25f04c614e271dc5b311d538e664f89029c6f10c42168ab89c6b116c22e8e2e9c67388c048894b0a7138c613485ce9c5f00e401d853a9c4b389447e4923879e248a716c00f001a1e6a715c8cf05062372714c8f111ae231c45a80091205099e29d853704ce173a713c54503aa14ea49dc5b31275159e46c88df11ba13842b34e25914223aa711c53b10fa14da6e2c431085a14da21ac539086a14ea208cc6f0a750e7e250839f08223712710c4f109e601f211ac23504011f6e11d851d082a019a290c62d0fb508ee290823b0a39387e1418d1c9c3b0bfc5e947ab906a219c44986cc8f4f20c4431888f0d9916ae20d85aa8f3700ec01b84828f1f1e3c3d58793002e1e6c70d87a69c072354471828311aa2c2445943a181c20bdc7018c30873b0e841ce8d429c370a0c65344cb9166132c46a8901118a23bc2fb80089c33036c23f4e1781d222726a1c4551a8612a264bcc69192d32ee65d8dcc9c2b0bfc50a4e1386361d443d086fd06fa30e4693895a9c23021c0fe4ba785ea2e9a52ec4a914ba128a707cbb91852136a706c8eb115e34344604e0b8af22bca704c8dd0af2237a703c4ad104626fc0ddc1bb0a3d381612e81fe94b7038452d4e0381220b9a68ecd1d0ca5380603180610b5537fe2a382fb0f8937f629180770a3d348648788b5066234842f886529bf70cc46154df986a609cc1c14df7888e256c2f04df58bb62dbc1c24df384e6176a6f8c157194937be3198639121d303631c828b181937b667082b49bd72c9c5834ccf82e2333a6f4c1c7159d29fe53f88ac9bcf166c6638187173d3796005800f001a1eaa6f1c5e1185e345a6f0c31b050a29fc40888a2853f004c00a829e9bbf10ac20f85de9b0f1b2c6c386a49bab0d3c6744dab8182118a604c1ab18112d160d58b448ebb15e43ae46e981161ba23a2c3690e8926ae0d589aa9647192459147cf853a1f3a568c64315a12b0e14e8ac29663170c59884f50c8e0eac4fc8693099e024429f809304c215d461d841515991e4631d879097db2e145f649a98c1a26a230bc1ab0c2d30f627c8c3c990f06ac6434be1811a2f823aec6350eb9366e31987b68e930a143a44cb98c5e32e2597c639165d0fce32183f2834f007c0d346e980361ba23a2c5cd0e89205644e8814976f01945db4865899a21924c1c1ab130526be0d589ae948f06ac5234d3782c2366a0d8c015036126ae31b89aa9647131c5914881850a2202559c28315652d960d58d36928706ac4a14965835625925abc1ab16c9126e321849a86bb36ac1ae4a2f8c6628ba571c44b150d2ae627c8ae2931313cc55c481f8c862d5a1c8c60d072110162028988829f053c6ea4395872a207a6eec08b011a0e12663c59b198d376e0b484d69bb30d444658ad71151375e0c4829e9b4713bc2cd851d1b46147a48cc64509de166c48c851e9b9f10542d44dcd916a2b5c46b4d099a12240a6e4c8fd11d62c044604dc78dea0432691c8d7121e348c45a4dc5882a14726dfc4170a3936f606282bc9b771c6c3e94db5836e255a6d1c8370ae7371c0c385729b13345c26e4d6987ea1a6a6acc34b114d353e1788624976736842f9876a868b049c15e82bf068a2eca093c0a7024e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f439986a70f3e32246fc8a971b110e7e198827b1b3e0df21cec73918b10d7601288c885ab1a1c3448162842713bc5098523037e06dc109841300cd050603b84c508da099a09fc141027e0b3a11fcc79120506464348d9b0fee230445f88bb0e6a0cfa0acc1bf0a3d055e44e8087133d053e2a18d50824b003c005800d0f85044e3bd8a0f05990446276860a80ef1924263811100ee044c092868f0b8613d41a4835d029e15044db8bc502b2379c5278455198a182c23e83bf032e121428e857705aa2574434414f80ee192426381250b861a4c27a868f022604440a78d5f149e1154251847d02ae186c29c415782ae37c40f28b9e829f13d434786491bce0dac1fb82af094a2122092c649098e01dc08981250a8213b44ed84550c0e127c254814f1491056627685411c7e10d40c889571cda31ba0a7c077022604942a089db09da131c324849f0952055c2d5810f1b7e019a092c077098e049422a8159029e0e7c03b84c7024a11540a78113170616c42b3864902b21a5c040823f06960a2c0818a5d192612a41ce897f08f60f7c066861b195e14ec39b81c705950fbe2a28ae686db36cc51e428786960b2a11fcb8306da2a2c0e1cce3120d053e324869b06d602046488e36824b04442638125029e1a2424a8814829f0444263864913ee1a4c2d885c8824b044426386490d3616c42e585c8822701dc26386490d3a1ffc34b85c302b2044c03b84c70ffe170c2d886490d3a27dc088800b17fa0982089c077098e1ffc2e186490d3a1a5c0ac895480ef044c03b86a31661044e089812516460fbc0408455038504961e98113898e044409281e302b2053c03bc113047e044c0928111098e379c470828b03c61154324868f0b8613d41a4815d15320d7403b897f095a13fc1e4881f1b6e0c0c476820311a6228418d876913261d0c23085ef061d044e2638287024a044426381e302b22eb408980e91b0a25fc5c587cf1a0d044e09284c70222078c0ac8bad0b62241422a891311fe13b402b81131c5a25fa089c4ed02b22eb422a86490a5a0f4452e89570c16044c6eb49138a2623b23cdcd85044114c63dd855e892b020422a83d303860fbc5914287810211541e981c307de299211fc3f707a62c8a092c125022219246a083d30b9625fc11f891305c20a1a11fc4c7024a06463248d68824b049426381910b8639920d3cbdf123d06462638111024a1154704813b0c92122434785c309ea2cc41a4835d02ba2a644bf8823095a12ac330865d03220f2440f83bf00ae36dc59c879b04060a0404b86110fc21f9c3f487eb13be1d0c52c87a50d4e125430887eb0d4e27bc3f089df12ee1f9c52c87cd0e86264c10b81a70636322c11f830d0bde043423086fb1a6a1aca24ac9ef034e223418d8c8b15560c3413985d5021a135437d842b0da10496263811108aa38240ac8125029f19240a7415988aa19240ae8159192625fa092c4c7022211547048bad024a0e7e49a8d8512fe2e2c561898a824b04445d684c70c9216c422a8e091c8a2c5c52e897f08fa040c0928113021e0f24298898b090e39540658611092a1f843f3874314b20e7c4b68e250c7a33a41a5836c9cab0a5c02b4e458222131c22a8e0907a214bc716c47b01be121a704c00b1c5901de03b88fe9c0f06340ef4de78d1e170c27a836b012501de2cd8b3900ee379a702c28b11bd16060d5858099c723bc2898900987713e441743eb9aa60faa5f6c1bd05f20aea5efcd531b29037614a80dc84e316dc13842118e12075c5c2821112a92e160eb8aec81bb0374730439f89da150c703839f021e26fc7348ce2947f0d2c46f4a2f869623724b6c8cb12da0edc467494382e222a22e4c00b04c116be37483dc86db38242b3430391da0edc47f4261801e00346f284fd0a261f0a088c4c70c92044455a85cd04c21ffc3498455060613d47398c3b0aea150430d8df1082a16bc23e84a300c22782181c111098e1154324807f0b9a2ad41328a3f0d261ffc1b4834901062c5c52e847d02062e1430d84850c3e38cc022860309da13e41b6882f09962ccc3f887fd0e821a9c51789ce8223044432484c71cb9053e35186968223131c32481110b9a3812088c649060617245d6811109de166c61d4111829e0c0c26388e106960a2c47f85c9175a098413286490d26115427a81110d92207c61d8943079212b42bb8bdf11da128c46983b71142040c18d876913b21d0c28485ed06210c0e0a784c71c8a115403f80830c922ad42e684ed04ca14fc51f8aed162e29743058303008e11f45f684869c8b23fc482845500fe020c3248ab50b9a09944768a3f067e2c5c3da897f12e228ea0a7c4c70c92053c72e494380fe391403d414f8c92131c0a785c904822ad427a8b5f06920994130835d0a7e207c5cf811100f60f2408b84ad0aee166c0ba845500ae2f7c2518281020618443f089df12ee1fac35387e90f4a1f9c52c87cd0e8627bc73d888d034e1bf46048d17188e13520d3c8cb1142233a0a7c45500fe020c2638649156a17341a4836904ca28fc58b8a5d12fe11f45c283c9090e053c30887e714b2069c712414f89da2bb4303860b029e12520d3c6190fc227643f586a70fbe24b43f38a590f9a040c74082a1111a069c223833f1caa0f6c10f803d117e0be45f641a78c7a1d0c4ec88d911d20a2c270857916ca) (ReplayFast.packedGroup 6 0x301407c40ff8266073c03b875b089600e40f181ab0c221f8431f828b01fe1dea115c039069207840f1889d010e2154174815705e60a1418d886d178104d611581fa826704cc09a880513a6095601c861903c504d601c81e30cd606ac6e94133801e003400584b709761e3422a8e0881ff137c006800f001600ec04386c90a7604942a184e10f2500e6006800b001e00ec04380ff090a37945e0844702662fac09a803917fa15143c9878f134a0edc512882b1906049430287670d9238244c381cf096e364209ac0ff0c4200e6005800d001e00ec043803917fa14f42e185b104c104ce44e808712c62e3c07f8485178204cc66682e8826703fc2428bc1001a003c005889d010e258c5c780bf1bca111c3be874b05ea26940b8827b007e29a437786ed0f9a29643a887a1157a087c1ed87ed1732136c35f822904aa0cbc69f40ff801a003c005803b113a021c42184810c0a134407f8133002e21944b183a106922e3c56b8bc081ff0034007800b0076227424084d1108611543ad84b70c0a00d4313869d112a04d426b816502e203fc5e041358c621e843cf873d1372109c2208a81016a0c6415e8b8e82670034007800b0076227404381330c3a0e5a099c00d001e002c01d889d0902210c25b84490266315c17d8bc111322e3a099c2c5001a003c005803b113a120442184b7006a269454187d715122e3c180813301f605943ab8a8e826717f406581350266199a547c165151d2a26006800b001e00ec44e8481096e1ebc5e0817109ae1ea4353885517312a0e006800b001e210c01d889d0902134422a875b096e17f43a5802b0c622a0c5c787af16722f02541c27b05060e7c540833106920d541a987f70ff2347434a872d0f9a03042d88de289a3003c005800d1086115401d889d09a212023b2c44b15060e3a1cbc3970a751d7e66c8a051166243c462869f12e623bc4808a9517e11c9654a8d3311f10eee544828b11c50c2646583bb090a22a459080771662239c475844b15c618ec44c878b0e7a1a9c3fb8a8111de19041848bab11760d245cc43bb92e623a43af88cb11e22c8424286230a8a305446c860d0db1072613d81a30c1a0d5c48b8283160a20144f181c90e6a1cb4392832d065e0eec15484e30ec92c866ec88f08ebf232c3af8b31131e23aa3afc8cb11760c262a28d9d1c2a0bd44548be911b109de5c3864882db23a42238019166223f41f788bf0f5e22b418487690f3e1f246418c8f09ba09dc13883b3097a12e40b687a6861323a42238019166223f41f788bf0f5e22b4447883113261de43af84b916422cfc3d087a3172e1f346418c8504ee0ecc1844b218f5e22b42258b208ebf18ec01f844708962c1c24687a10f460f941f386ed172e1f34642875f04ee05ac35542778afe09da00cc44b0f5e0fbc00c8831111e23a448188ad117e111c31b84bb007e2c1c3d0879f0f461cf45cb87790f9a320c1ed848d07660ea421183cb0ebe1dd41f68c4d0afe1aac590c0bd08c5006622587af00320edc5908461116a264c25d8c9880331ebc45488f1117612ec00c8b0a97f7076c0524019897618dc42d888708961e843ce87a90e7a28344c386a708c2118c60383b1017a02dc00c827b122e2e640f388d9069237a2590c44b076e111c2308787132629643cf8c831442231a512c3b7088e289419f412d85fa0a545908c3102a604b25f8c4471a1a320c3b88b970d4e1f2c5cc8675043d0e0647c8aef176509d62a2829513ea09d4724405b86a2280c6cb8b5d12b61b5c365831d0b1e016c1c04b8997122fea58ac4ed136e2b0e58a853a93131c241e881d70a8613b421a8b85158638bc14d8b8b1312385a5efc88b00ee227a5d7cc2510112eb64db83d109da1504662818503de392a57fc64715fd2e7e104830e973b0c7c73c4b3d921e12ec47c4b39999e2cca596c4f91cbe399c03e8bf0814b20bc052882a964717245ca846f09452aae402873907212a5e1c7844b152d2a6659e838e952f31b44024a9591de0edc4804a6586ae236a527c499134d0b4e3068b4d100a1ce41694a49922e0d5c54a8804947b12ec46d4a2189762c1a507cc1b0b662f6a505c8c919f6229a4acc6350c6e23d235cc9590d7224324fbcc730b5b16342d6495992061cf44ac81a3118e129424288b5017e326a4acc73d120608fc4fb873512b127de2f98460933f1634505499781c203f20dfc1bf00cd25fe6be890c92db068c2c58d4a9227233c479844b11312216274877a909313d440ac5451c911f3e5968b4c8f8738e465047859b8a0ff2349c6030c0a0e8a324c41b096117262ff85fb173a075c442426f84de0d3420e4567889623ea296c8f1088e19a4481823f0b1a163c29688c707e622d40b88c8314421372296c1e105f614b42338461016a112c16188fb0372208a296c787132629643cf83dd0dd213721f9c23f07e614b447d43f3808e231c481823f11e2111c17e83f309371e8c3c3846709ba02d40b2878487e70abc27a87cd14b2087c45085b107920fcc5cf8baf0a7e126c30983f91b6e021a296c643118e23c4481844b088e11845238787132624343e68a590f3e087c4508c83160e16c41e488b5096e121423d86011b5215b40c6853e898f068c488805d017603046b844a595ee0bfc17a82fb1975125646b8283116a21cc420817115c632fc4cb878b1326)) (q (ReplayFast.packedGroup 6 0x14b42fe89f9179606b4180862708d22cc455785b108aa06b418086250a8232142fe830903de09de2058277178d07be2658b8312a506b6296854512be25420a6cae3115a0cfc45440e594462d0204bc8af11ea2b8c468407389da151c70a80730a7626dc713870912a2071c296804517d6080451c8a6f0906025c03c895701ca02bc0cb89f300ae126424a4097853e1f6430380810c82099a039c5471c2a13b41e88957032e06f40f783d316c201140d682f514de2fac2d881b100f2025c296872900e62c2446488cb0696053403b86451b9a24ac494414d94de2c24464834b088e05c4466873109ba12f4068814d0f5101ce453807311491cc62238c8514de25dc0b88b09194a21fc42988c9119a234426e85f90f421e7c3d4831d063e1cf43bc86a708c20e0c6fc83b3154e256c25c848c8e531cc43d28a6f0b622e8432089550d3a133c34b834900ee219464289df0e9e0c6c6ee86fd0e6228644ce87290e821cb467c89e306fe0c3c42588ab195a22bc139827902de082c3c88bd3897233025d0c9df0e9e1ca44c384991b9a24a464c41ef89da151c1e88957037a065c0d8852d00f20f4c70a81c703ae07bc6ce8bd30d3a11b43ed8ba10c8a1264537849497431a7430382810162126452e8495892a264c4ef8dcd1bb2111c5d088ab119a215446d4ba1889630743bfc60d1741125639b874f19321dfc2b3849511f528e63488a3899770a5414c898b15852a9e1f38aa6995f22b4451881111492f1e3328b81178d32b622588aa8013232445c88a700122362653c8db11e6239c45e88cd1c3622aa652c44b119932861428ca6816702cc03c4a2b894e128c21783fd09ee28aa64cca0b11c92d7e34a816116bd244e3be891281c70a1446b403781c600da648c8b71736228a647c5e90c1a38a2642c63d0c7e23d263cc8df071e23d2638c2fb0579095612a86629257201c3e6860718e223244f8829d131624ac45b821f119524ae2a2892a98e320243d288d70c1a083c3b3886498db09ec72b4aab91be2aac60d4347917622fc46288c1076e0d1a50ec455143930c61a6834f063a33ca613c5b3165d2b0e56185368a4b147c29285fb09e229b433446bd8d7a2d02362c2f90d891cee1e8860a834f0d2c39d87390f9a1d4455e8a930afa069a324c6670c92199253eca7d043d2ebe5d78c00983b005c25d8bae846f1a74598420189da0bec0de814f040208dc60e4c25941a2e5c3e6803a983b06f46bb4c0587a204425ffc01509e636d25fec3bd0a450e562b98dc507292fd619e89be8fc71f8c6004beb8c86368a5e3c663183a19925e0c29717570a6403c4b8f818e0bbc15e421380ee12c2002c6430b362b444b58005026e084a0acc5a702b12d96276852d08ae36d259cc5770ab92a3e17d8bd2837f06fc15d4a898fca15b23e7c7cf043d1f6e32185411b451d1e2a087da8e4f1c9c3a34a83990622d253fc52d162529ce27281cc90fb180422b845507f715b42ba841507f514b622c845700f1126e26284c908da21f4729800a87e702040418372846b23c446b8447046a0bf419b85450a82231c0238903047e126c49f87cd067e1dbc48485770c860fca11ac44711ae011445a8b410f421e7c3d187350e7a28345cb87cd14e6240c11f833f1936320c59b8adb08c2242463888c70aee2fbc5aa852d032e151417d823494e7235c2a084ed0076231c0a782fb037a169c100825904f900ee13d876f0aee00ea534c92b172928065c9800e938317bc2f9844b11f2239c6d088f287030e0447949a5922626945904913922622b24d2c9a5025a23324d2c3b7134a04b445549a5817e05c46b38466913b27e434b8bff112b133c0054865914a2d04465485585062c2232bc4c11cc5171e225842708c235bc05e80b70cad06b60fe807f10f904d60d681351b8509ae00581d9184e171c1354843916a16cc45747d78832388a3c9c4f50b861674364478f888e239a3c6c4bb11e11df648184bb11e51d9e2a28e148eb71444418474b961a23ca157c98b0a7e0abc048472b81c227d22d0c539086a173a157c16114e501f6301829705321caa03dc8f316ca23d203cc07900fa01ec005412b93820fdc32584c508aa127c09585c509ea0abc11885a1194919fe1778c308cfb1f7c4c389aa8bcb06140ef459d83ca15d227ecb851312075c384894b02ba0b9c1e8891c89a3191c03b84d10ada15ac56e80651599134632380770b3a167c5668add0ae9105e2a3870909da39241f5c29d0536262a0c9c02f0062064c42b43978e2e296457a8bc707b10986277859b0c86198c28e8255882e2802115c36b001507ce18d8de114fd078e1db88a8839f0bc415e415795ee26d411641338cfe179433e412d960e04965118ada81ff237c19f88dc8127162c5d8403b97ea32b4641402b866e04b433b81f3008d005e25d8c00801f0cec332400d91d215e4475400b80160034007803b002e269401584fd09da0b7c2d88de504aa1f9c043c7cd043d00ae00b89a5001a003c005803b010e04cc0e786c9024a15e4270803903c618443f089d90a1606843f586a70fce1f343a5802b04f62bcc3b785b10b6e024c30183eb010e22741a482eb10a900d62a184ed0a75005e09981cf00ee1d6c225803903c608ac0f0800f001a002c01a889d01fe005c0ab8285063621b45a78611178202d43f582f30d4e) (ReplayFast.packedGroup 6 0x4423785b30c1a0cfc3a3407f80121d9c02380770932121422a864508b2242447e88df118223ac03f860d0f9e0edc4d4820f0b7216ec4ec89930e860bf406480a50ef6119426f80b500ae356c08040a5906a224c43384590be6113422785090a1a15dc2c7858d033619a43568319020a2fda03fce050516004646e8dad11b100262058011140a0bec2a280ad00ee19140048371002601f4052845d1c9a0a84022849b135a120c08180a7079214cc63881ff063209b424c823500fe1f0c6b58b971c4a22846c7860d11b101fe40288030e6a1d0c15a80fe802302b4322800900fe0dc42058077002601f4052845d1c9a137c00884590eba187c417815b024e26b425b842f07fa105433483190252283c40586a71cde2b5449d475d80ee137c2d4c129093211bc2d4860d08fa237445c88a7096e34322d4c5a91c721d1e3e788be8b5324ec2538dad1181129e1db8bf088df23a447588d9117618343ae40ad8c8a00241b8840b00ee004c03e80a508ba116406680ad135a12dc2378a050252283c40287350e720e4407fc0ff11b1029622e801300220bc425380a5015a15145918990894f01dc4e289631a6e2822205c3710012117403b864519de102c2538cf1093e02c4056860709be16a46d88ae9041e17ac6848dd912760edc5f88c908c6f0bd457b45a9896e01dc24c8dcd19de1164507880710121f343d28b21189e383a205c00908ba004c322840b07fa10bc21689ad015a120a205c4151cd10dc6004845d0c8a13b46818e4d0c0e02c425389ad14562944031874680ff0024322807f0a8213b44a086251a0601cc180407f80ee0024322840b07de11743318667047a373c0ad84a70206062c1b884b70632116403f8129921222d44788903144a231a03fca0f1006202c3a186a7056a2b544534009801201fc094801507e2150402b818912ad04a62a083f10c8a01e471a8cf1093e0f443eb407f8012191403f8b870cd204a460943f189ee13e403c40c980c62e1c4c6407f80121914426807f00f2116c708407f8012213427c8056801301dc004807f07e201e427c86450b5219a45c0807d00ad002632285a90cd20c6403b85450a8200240648cef041e2fe42f385eb0af23722064c6450b52198c30e85410a8a19a403b80c8801319142d486630c3618742a085450cd201dc00480c9931a0cf41f880c900fa30ec02b45a98c8a01dc2bb841500fe15142a085a9170e08f4333861d0c362e4c004c0770c8a33bc10785e9191e38a40048dd9076e115440d89f10f6a27644c587a50f9211ec25b8c4d1c1d01fe03f8e1f165a1e122e7c3d117a101fe21885cf17c601fc7338e468b8f18345244459990a01dc658445784f615e473a8b4a83931ccc22a845908ae14b422486010d3a05d434f81c90a82255c5f58c6f16c210d429d85b10b9e0f2412085c711ae231c47288fb11e22104439889f050609ec2238a570f0e1cbc3a987a31b56168c6178a9317a62c1a2e3c54117d625642a0895718de2d842d886370b8e22f446d8a65043e18345e64637824223622e3c4bb160e1e8c3ce87cd130e087c1c788b8839320540e488d911b628f409688dc8393072447488f30efa0dd41c741c98b8e07244668a971195171e45d8a97117907262e3885b1052221c473878d0c6e07222e3c1a304f6171c19783b718d601743b289110f96007405d885f111627dc55e481591ae231c478884110e6227c11f89030d7209ec0d187cb00ba244455e80c1017627da3b5c90f11e21dac4814733835a14b430282f70e66296c02347dd86ae09ec3068283066221146cc85c70fba273433c8751032e00c42d88a0d0e5a1ce46628937054e0d9c05d8c0e8e67121422c82f7132d171e141835713c50ca6493833112da1fda156c52d12a211ac57b41ad826a14b40ba84550c0206b445288cd1196235c1948447102a2d0403987a10f46309445b41ad826a11542248b210e6606b44898815076e22ac05f846519fa1e2a0d6c44908aa04d459081ad00e60ab20d6c5c715de06b425d8b3d192e22aa0d6c1ad1bd62a02495cb271501205625d89a4855b115c30087db055a15044ab42ad826a2c8422a8449032e0ab4399c8fb116a039457142ad888e0ab405f88ab1146210c25d86bb043d0ab6231878b0e660c6c15647d98f3e2d023dbcd0f1501171e45a8d2113fe2a1a194caef10fe214c41088a5119a232c46b88d509762c2c3d0879f0e7a26e419485c68f232a1c230873183c622b2394c19713c5189e30286011029133e67c849598b6228a239c7a10fee2ccc13e446988c6118405f83a503c62dfc4564411919a219446a8321068f2c9c22042df950e22ca13ec8b3168223ba110c8b311c62fa446a41c38c62254a0d6c8b31132235209ac52d0c0a17f40d6889d1a8209f455a800b026a076c11041358bfa06b444e8d4104fa04d434e845508b2115c22486010602070c2a089b512ae11ac208427d88b2115c3008473099e1a1c16f41c3994e132c318869b0d1e16c41a38b830f6d04d62fe81ad113a1a74022852d0c0a18042a281b112a2074c724813508e62b1c55a868f0b6209f40fd8197038607be4ae8b32835b14b430081ad0d120c245b681ee86132f2c1e98ab883df06b434481ef08aa1a7418089b50996329c31989c30fee1fec39687a510ca1f5465741ef8c02186c2358536835b))) (q (q (ReplayFast.packedGroup 6 0xb1416d41b58b8606d20efc285050d077614d8a5a82630a5c09841c5852a2e3a080c45b124503ce14a867e81cf170c57f40818536020203cc0e700f103160628078815302a403c4081853a01e202ac29500aa32d43484055852a015404082e501d230fc005408186d6024202ac081038a015414a810100ee077c06680e7155a01e47108197037a0f345ba864113e626dc07980b5057a0c640ee88f7118622c4476890b088226144e341dd8c221f843f389b90e2e077459988c5138e23ba0eec8ab088222ca079c1dd0c221f844dc8b331166231407988ee83bb242c19081dc83bf02040808d5683bb23dc4858d0f0881071614a81010cfe038433b836b06d21a446ab41018c0a040407484750bfa07144f9869a838b14b41b489d68373112c1d98a46836f22d40d8c8a9015e2c1a064c0c91191065645c8abf11b105ce5d18abc82c705c44594131836e0652087c979114502be25d88aa804b00942cf84550c9613bc05283f909f60f44529861302e5029632584ef143a2f745d540398c96340c67a8078804b01dc2cd8def0aee06e401280391216234c4588327050a266a01cc02500ee166c66c857700ee009405287b10fee1cf42bb80770b36009401c820f0bd213bc2a080af0c96115423089f1186d02be05780a502420d7410787f70e7a0712052c8b5014a235a057c90f1606183447140398aee166c03b802509de167c2a081dd1bde192c5098b550072043c0d88455143a132414084fb0952128c4ab8079123a15a40988197015e2b1c0b181c70692077c48788e31c0618344d841df8c9e1fdc39681df03de22d442a88d683df193c3fb87390e7a071416641df91920aac45341c58bd21dfa052c0bf1101009601281b900ee166c6f78577014a242c486830511a6071447640a5804a192c2cf84ef0a8202940ee8e330072098c12c817304d60fe472541dd8c960fdc2e2859d086907162238b2b0ce23462012c1b90b36071401280cb1215009603b802501962432012c5770b3601dc6f780250ff61e943f887410ff21f343fb873d0912284c08b80cb10d6225c4768447160e168c26084bf03ba16ec1b085df04861dca0eec91f0dee0d440868ce8838b032c46941b980ee166c2bb81b911ae0ae446a41b980ee166c30781b906de071466c82f309f9071648781ab1bde2f9c47186110fbe261c4968679134e16c40e38aec837315dc4d141b589ea08c43c941b38c12117a0c5c39d16e5056e247848d02320e244994159867a2752093c69d0c45045650382a4820b2fac0044103802a0f4458a40fd85ee038407e86050203293429640fd85ee1214620891507a603f40b081010c060e8207ec4b301f90406242891507a631040b083a112960a6c14e82ae81ff03dc63a86ea81fb262c23c8b8a81d7058471940db876e29ea065c4851c3a0294009812b16aa002a064c35711ad029622a848501be0b72009c76700ee004c22a808509320024052826d19b22ccc3fe86a71b32273a052c045014a01dc0098455010a151400481fb032e07bc66c40a580ee004c22a8085093229bc00481c71a46336459987f70ffa1ce43538a0b0c1a0b32042c54505ea17244f88045184229c411981c480ff00245c180771a46336459987f90f9a2c8422385d91422325c421407d8a8a1a7c57340138a8a2b9c004801180ee1a7a004c0091046004403f807d0676004c0dc82fb16ce0b0c14c8cdc80270024411807f00fa0cec0428011095a191400980c9014a032c23e847b01d6324a065c33b0c42186c50040c985e20a544f8882b0c0e14ac57c401380fe01f400980b18c06029e14b8cba8027004c0528009104601fc03e833b010a191451380a701060f4c0ef8d43086214f2053c05707e213dc26f8013014a0024411807f00fa0cec04280770022191458b8a5d0b52029c5db861f1875004e0528009104601fc03e833b010a004403b864505e20a540c589f1105612cc093801307e62972052c009104601fc03e833b010a004403b864508b212dc26484c50016029417881dd15f20a544f8882a814b04a450788090f4a0294707407f801212ac256882300ee19142a084ed0b4e14740da8e350c0e01fc20c8267072629b203fce3500ee01fc1c9811504cd01fe71a878500f202c4254407d802201f403b88b511e2235c11f8cea80fb004403b8cef06a201f42d985131bb101f64578ad711a1004603f80091046004419d807d0c0636f41f8407d8012208c008833b00fe19140428b7700ee181c726807d01920f04242898b08f6125c34940c98a820562042c60508b611741b681b300f10046064807f00ee1d9c1078485136a0214306801111bd0216052890880ff0024076807705fe0bdc17e849914de083c242807f0cc2197430e80851212231c46b80a504f60c6c3948524810b183446f884711b222e42d983c316de087a03fc2fd05ee0bfc00484ad08b225cc311845500fe0fc42948e1880ff1154023864500ae01fc06d80a9010901fe03b8455008e032c04289e100fe324c23d407f819a12dc0528aab1211002603f800901930bdc3228455090a1d9c07089150056285402380fd0a52340a03fc0090c8a11543b3807f0a8213b45898337053e255c0c48e4a80ff01dc004876700fe029605284990f5a27644c387c90f8615e405680110c1a363a056c8c7157e23c2052c4991c7a) (ReplayFast.packedGroup 6 0x22e445b844718ca1d245a383fd17121fe43f88557041604f4085810712b61d0414383a7081d07b62bd827b03da0df45b78c6c86530d2c45c835d070223620d0c03b02da116448481a101fa0bfc17e8485118223440938907147e0e7a0d0c03b121216c422c88af0652234424d890704ce06846a24329915e0bc417d88c104f6068451f841c83430ca4457417398d22a0201dc5b30342230401d80ed02e6241c335816d08b20cdc07e8a110fba237a0d0c03b02da385201dc66b108616cc0b9866b02da1a7c0d088c1007628446a78bf317320ca63aa87a518522cfa01dc5b3034223040b9890708b20ca46fd8c9f0ea21d4c2768a0d172e1f3471d8c290075068633581730d3e16cc48383ef192e28420b9c00902e6068425d85b301fa31e41ba8e3a834300240b9844b0b6619ac22c8843177212ec26b88990f3a1ea450889870d4e306c1a88275173223020b9c5b311e905b60d0816d0cd6150471c8173001219c42d988f5025a23aa0d0c17302da00242d988f5097630a45d7416d82e616c40d0826706921ffc25b869d0a8a15040b688eb117623a44c788cb0f5e22a40b88757173105b60b985b103421ffc34e84230a8200242a287af096e109c096816c884f22f44798d0d1155108e0b981a10a820cd634e8641001209da123c8f511ce22f473b88f2834324242a08e3909c215e447881730012036c47d41738a8205cc12385b302e601dc2a08e39120e23ac22c8bb282e715045c1854502e6241c47e88eb1182108c47a41738a822e0c2a28459066a068413d8173120223bc22b88d482e70cf40b98b3a866b15042a2826b8b6e065622c81950343231445d8cb7117d06565c18459032a23e44808e6b01b623ba0cac27b04d6109c35e885b11ce20a447480930fee1fe43fe87350f9a1a9c42c876f17321fb419a819703420c6468b8ac906aa0652213c8ad115622a4211c0930703111c720426b84f6193c3fb87f90e6a1cf43e68abd11ce23a442c8197084e02d46d78b890329091e03b823b801232e2081c541020505062428459116a23c46b0864f16f21fea077c077090a13b420b80ef16661fdc3fc87f10ff61cf45cb87cd0f7a261c3d2826b048d03be029863316661fec3d287f1130e1fe43de87cd0fee2e5c39e87350c9a1214077854109da0504276854106e2276c11d8e010b560e042508c3513c22e2c5f28d728703150425940ef9552193465c887107321d6c44680ef03c6059c1db88eb0b66048a1b8c54116b5091e31983a501df2aa41b880ef10b620a447888a902ce16cc23084670be617a422780bd0aba094c5ae8207168503be554844709aa13740a18381109e231c45185b3097e118423385df0bd21134077824712d20f5a1c0c447189a2a0a1b8c8c1185215ba135c64d0aee15ec5c188c1185223ac4578541007e0dc428e405380a60e0459d826b11ea1e8427d438180a6239c47d87f90ff61f343d284fb19ce23d2135c05311ce22f42238485115600fc5cb83dd074a19341c08aef0c9e2cec2bb8b1111e9014e3268aef090a12a429583a500a622d405781e3160e22b43cf826b137222bc32784ef0aee2c3a029c485095214ac3268aef00a6108c3d08b408847231c39e8a0d15c6109c46b80b5052a0bc415f8197138d014e22384bb0b261e843cf873d172e26e43bc86530c9e2cec114859108960c64010848f091a046c1c4844715c6109c05a81cf10fe22dc029803f0eee0f6c21183ec89531934577878d11522c2c3d0879f0e7a26e457184270ca6232c05a84a88a57112c2308787132629643cf81b71442340446344fb890a06dc55488bd11f620b442f88e7088e2c1c25f84fb19061da45cb89b90f96154c32b44fb91ce19341c083a509de193457785410a3a15dc32787f70e7a1fec3d28485036e13ec178864d0d3e3552292cb4111e113ee10785e9150e235c4668a21119513364e08462899315046a744c587f2083a12ec25d00720f443f743f989ea28745e080a707f20f4412e869289671a7c6a744a98632073a042c4170109127631a85b30f11126e45788eb11a224ac5a044798a822d920e7c295039d01d603285a500e90b2646488b7114a232c01f817110ca1e843d486ed141a1a9c07a8af505922e6223ac90f12060ca446343c7878e241a237c9e912f1117645b8d9b11a907b60f68c6488b722dc45e87d5114510d647388cb0faa22a2218c0bf115510562c58868881715144fe433d91d222ec19e88ca87fb1fcc32943f7899a2252170cab900f20b8427b853e8123024429e40ff817e03fa1f8c28d11090fae17980e114d20fac5ca43cd8cfa184219cc61113760ce21e1c28306cd0d960d5836487830cc4220408584ea02121d0cbad16c10e765a0839786da1e8a01cc4f500710dc61d283dc86db00fc2768717072e307c4e3436b8ae637f219ec49d12490a760ce829d1a8d0cee2f783b9148d0926215824885ef111c56085e3188e092612486d685bb0edc2c78279166e1f2455e42db8b1e068465442c38896291a15cc58f065a06946a442af898227ac26b41678982059a155c3b7166d0a7e0c6856c853b17bc2f985f715a50a6e38781cc8533157c2b185b70b6a2ef2143c28b0d5a1aa436d835b173d057e0af8da684d715ec2d981c284cf1a74320869482b700740ad42598c1a2a72119c2c5149d07fe3068c0c83df)) (q (ReplayFast.packedGroup 6 0x844455417b844e36940bd40eb883203aa119c9b9166905ee281817a83f30e2c61941ed8c321f844c985a3148e36ac6b141cd86422d120e4c0770aee0094317864e834f151c70a41a1887e12e426a419b896e0c8a0c2c295127905de1c483ec82db18444c085e28047008c4878b691219008e350890d004623c40b684ff0c321f844ec823f15360b0c56c88fa82db240c002894108b224240b688fb088e0a840d5889f108221cc12588510c3215f42bf87e10fce1f7c3bc87cd189615342a7856705861bfc24983a90522285a0b6c94111f60e94161416b897a376a0a6c4e505221bfa071c5b51cb1008e46b86a112fe038c18d890d0356186443687e1116a277c54682a70176008c481831b0fc2277c15380bb032e1fac35386fd0fbe24b43f387cd09da150c130851f08b224242bb816d029a05dc11983eb11c90536496884110e605ac0a6416d8fd61a9c4e982730e060d342db82090da905ae3548ccb1a5905360f0889f10e61c2c48f81cd087e16d411985df11ca09b417981d703f1008e48686190fc2277c6458a8d13b2227c4208873057206740118993133e2cda0a4c8bd18c223320a0c0810c0d04a62968606815b310c3894059828203f40568129121e15042768103066e255c02c88d6825302b411f8ab1121e23c4094856715de1daa094c3f911ae2cd435c87f6815b04a43ed812911e2240c11f80ad08c214d42628566815b0504478890305ba08fc4638485113e2104439878713261f3452c879f015a2284583858d079212dc23d8449098e08d20a0c8c7116a05c4478803f113e21044398129088e05043ed8903047e343464187690ee22e5c4ec89930de61c6c35387cb05b605ac62480f702922bd44e38b99043e0264128819b085633020a0c27b121e1af42c58903026b15041ce412991e20534004814111ae04a43fb8735121205b44638b4b1206150409a416d829a01cc09487f70e6a242419f8902829b2424487857b02521fe43e6803b158223c20a0c141118e04a43fc87cd0076087c4784141829a2a3c0b68009028105b60a68547026a053454781418282243a0a6c1290fee1cd471e8908825324240a6812902da04d62b389090076061448188f100e604d447884ed0ece0cdc24280fd118e25cc081821f0392392c4ab87cb0312289c39e8659032b11841d28370830b144c478416d9676243a094c909167604a20a6c541047624242a088fb120613842bc80db11e104a603b8009121d04463ff82670d3a0da40b0862500160b5c219853c80ff13b46a8403b807605b42d8811100fe2854094809100e623c409ac8b5073a231a094c11100fe05b450a80451aaa1a7c03b812911f222cc13e88ef08961e841ce873d118a0b7c1008410825305b42d885cf022201fc6aa869f09da14e46628185032e28540228b330ff61e9404b857b026a392c5e08055025104d65c2820112b904a63fe86a70ff21f34276895d06421f1419a8e5b157e228a04bc8eb168222ba03fc16d0222116450a862502521a745c1807f0f6a24fc3d287f904d501fe22c816d022201fc50a8625025201dc34e8b83083a04d404b84df029a23f44758da1120d053620e860313821c94231864f016a1fec15f87a5032e053442c88e8829b2ecc5a088ac812f2e0c0d38e7f012d04d65c18422825304440b68629007632e4004819480ff05b4088807f0c5102ce29b83d308fa1a6c0ae8e3280ff05b42d8853708e2121408881290b9e116431280b300fe065434e814d170602040d3841d044204d42084195890a00ec48488b51c720d740ca414d8c0e05b431284590c821a145c1841105ca069c20e8221026b025c440814d086102ce088816d0b6214dc23885cf090a14e4094845905422f043038d8d032a19041a280b3016a04d20cac03b046a32e209ac0770c822e0c20e84cc8253180429b846b0c5104460b685b1034216dc0f68129065201dc08886010a5a14e40e98185026a33140ca411182da16c4088828702220ca4094807703da068422c8b83034e39fc211c41d13821e4220ec9930e7a1e7c3fb826b8c9e09f20d3c7b5127e26743fc864f11f2235457188b282230ca409481ed034216d42db816d0b6209ac17d82f10b9e13b44db8cc5022214e42f28265034e1a0c2368622834f13b429c81c705f60bc434c861f066a11f406681a684d70bec1948077025209ac0d043818702231445d88b906420d2c2fc438184f60b2c47183430d7a2362165c34b05160b2c39c87511731069e43b8819109622a445388a31ab20a2c13d81a705950cd619a88ef073a231219ac57b064221a43fd87fd0f4a1a9c5a08e5a865304a40f681a1007622d44878b3b164e1492094c1ed007605b42d8833505f6024445a83290251024609386410d3a1ffc1338b5f13f211b4048433582da00242d883810c821a743ff8267178e27e407583350a2e33121c0c5b102da00ec0f680090342235c45a83291c720d762bc84e111e2159c05f8aca865301cc27689b7118e14e447883c9038e00fc22383db12ea2bd20f6c1a102da16c401d82ff05fa12140f6812711ae23c44638457050e240a0f6c48505fa0bfc01d845903da235c592847483db16c417f82fd034205b40f688ef11aa231422b8901050f13b45d6853883db06842bd807705fa0bfc07e85b508b20c8419481ed103a21ec42788bd1176) (ReplayFast.packedGroup 6 0x440248406835b01240088c16832700440248cc082db004468b415f80220124607415380221ac209cc0110d5104b600886ac8237004435240ff8022012448f40f58022012436d40b38092004436b40ad8022012436840718022012403840a980921aca052c0490da5028e02486ce812b0124355408f80921b2a046c011009229da045c575085e0fea019cbc1057500c602480110e8606ac14589291b220d7c1c8836506ce10ac607807101460284391877b056a0c5c10e8554805f0c3c18b811b19c100b62258b4e80230044045886a802300b40178033011e218c42d801110960edc04683d8802300442428c5700221ebc429808f10c6213c0568c02802300c4016802f00221a74439809510be002427a8a1d0502029407e876710ae213c3068af50e220b42052c02d005e212c0b8888d0ee21bcc07a409590b6004434e88730976023c09688628023004442f885b10de18c40478bb310c5023e04780fd1096105c427854110b600b40178c4906da1bba047c54109da00c4016808f10de01cc427810312ae065c446897503d102462bd81c2811f215c048885f0c62023c4298031005e2a043fb873903bd023e0478031005e0bf417d884b0596213a048c857006200bc03b8873012a024416940958a820414437885700ee21cc3068853032608cc39b40918a8216c42e78455014a00ea047c88d0a822854425802d005e02363b886f31891022e30c897d1119022617981dc80db123c183867a80d718cc31f88f880d301a4471404d89ea2d542a285c3081614e40e9804c80d3025446e404d89ea170c29b864700ee02442e7852d07ee2f3c34780b31abe054c24281291b6e12bc1108633050202a4190841108e60d0409c8d1d0e7a11a4225843080970fdc5ac401b8092006c01686cc8093023c024889b0c5a057c43d8089112e1514045804b0c6e2644441887f06ae0cc41fe404b9136023c3358089112e057c43d848510ee01f464b887e8093023c0af887b0112225c046806d00d601a4026808b0092012c1a880730f4e221c1db8c53101a0e0a047c15f10f6022444b8545113e2f7c047889b0d3a35d4573887701fe21fa047cbdf0c62022c04784dd0f3e26e44e14089835a07c40448619011a022c3f586a702da0e0a044c87702be21ec044808b0c321fa43788a5f01e907ae17684fc82db0d2407940ff8112022c22580fe82bf08d444b815f02da21fc13381eb0fa508d60b681f190fe18443f581eb8d4e0c6c6ee416d82da057c14a888303d6225c01d808d01160d2c5d48b6f070507ae0b68295035b220c046808b0696319c1c1416d82da065c0af81eb112e00ec0d68caa83d707c40b641ad9b762ea20b6c16d10fe06b444b804b00da0134035804900d2057c3d581e1011a0224047823509da221c30887e70f9a1c5c52c81eb038e0f6c62983c9074a148c2bb85dd0b622bc211ac06d00d601a4026804900961e9c49b89fb169506b60af816d10fe012c036804d00d6012403487ab04ce1f2c39a8b971696223c2a0823514d505b60b6889702be099c3e986a713de0a1c0d6426780762ea20b6c2671136012c036804d00d60124034815f0f560234047857b02d9099e13380b5009601b4026806b009201a40af87ab011a0224045827d0f4e138430887e70fd21fac38b86f10d4e07ac07b8877050e0aec177888313de0b1c1ab8bdf0c76321a143c3191bb909f627680b50112022c30c87e70fd2296437880f710ee031c4df82350a4509ae225876c84cf0b0418c8266846b0e9462941f1832e08d20afc15f113607c41908ddc84a308cc3a742358c2225ec655415f82be08d45f5888e8497166c28e8cc70c8624641ca42358496225c321808d011608d40f883831bba0d4418c825117bd07c60af84f5011a02243a88753141a1f340f84251811a022c04782510aee178c3e587d3141a1a9c6558383032e06b61a581ac84a3022c04786650d3a016425d835109b234e44f7423589fe078411a424b82be13d404680890c221f9c3e6871703e32ea40f881ea835b2b24441415f80960134034806b00da01240d687a703c2057c11ac87f015a39c20afc88700960134034806b00da01240d687a7011a02240af81c703d61c644b8827c82bf221c27a8089011e057c38c8a0d12e21f2c1ed83c90495057e1358897110e012c026806900d601b402481ad0f4e32ac0cb823511060a1c0af819704a20b020afc8870c0a17fc5e082910ed22e5c3e582bf11360aac30d815e855719942bb82aa857f02340478d108523221c27a8089011e314c1ed8507079214fc36480590b622cba143c887032e08d4441827d06321dc4353808d01160d2c1bd4251910e13d4128827d876e314a128c0b50ed2264c1db8250846b0234044808b011e0a545648acf05e2258c18c834902ba08d41e483db0ee21a9c1bd426b835a078466442678c2227446ee415f89ea0f4429f847b02be11fa128c4650892112c303864b111506b60d68541112e13d404680890c221f9c3e6871703d6071c125c817175108d627a853f1b4e0b9a0d6c8870a820f2444b8089011e25bc1ed4023804601660d684a500b106b60d6824b0f3e26e411a8b33121d06b624281ac8497121429288b4835b016415081ad04960214472424b97d222d20bdc01f0d661b3c0bd86fb0d5a1dec228810c847721ac41c8920844f)))) (q (q (q (ReplayFast.packedGroup 6 0x23bc03e88c511662a540ba802b15b61e1c52c8d0080fb069c0ba807d0441069e24280ab834e0a7c05588c4853f0a7c0f08175121e238c3068832853f078409a8175121e235414f88f905a70fe44ee429f82ea23bc09a890109120496092829e834f05d43af41358a8204d420b8e15034e088209ac175026a1214592429f967a2c1a12fc25f1c0d05d64778175085e2404459844700ee1c9454a8787127e296419f8c83120e0134462417591de05d44628423009a2404483803b0a2505d64778077088e078421884d5096e03f40ba89010e4a2a543c3893f0f9a296419f876f043e0f5448385770b620f2427a86c90d1e191c14f893882eb238c477844700ee10c426a84b709ba05bc057816b03420784225883d09da1504213823102062354483803b1c960a0c16981750f961cf4396846308c230bc1d983a904dd10c6057844b0f421e8c39e87cd08c21c943b783a50aee0dc2217c423026b231447781351165109e2a08423118a23bc1ce83371165108e21181a711a9108e2a38e151166105c4718077015e112c05f828308330c6c4ca43cf879e366c45b43cf84661f24123436b802a0f3c22f4297852e34ea14dc0250c960daa03fc54113b613b403f8dff16a238045e083bd096a2132118c4ef0c8e15042e1868f136e2f14566856b046215d461e8adc84df02ec060817a81af054c14d40bd807e09bc05e80d6848f2bcc56088ba828305045e440bd8dce03d2057c0af017a091c0158419046e23e215bcd4b0ea21f2c15b43e78cca2e1c32443d98f921f1c4dc898704ce365c05941498b7203fa015c0590c720164211802b11b618340a48427089210bc32183d9090a0cdc47383e7088e11ec25b8bae885f02bc47988f50076144c47344278056236c02c835f0516183405788f3084e23d42708c0b1b1d109e01588db00b202bc47984f511ce0edc23087810f0e261c4968a59147620fa0a4c059017a00ac0a4442391f2106631980af11e62ecc473417380a62792015c05902e600ac1ecc8ab017a22f405788f3094e239a0b9c8cd11ce02f445e80af11e6328407e88aa81d71dbc6a68c22817b02f43b388aa817b03ac466817311f202bc479882d07de1a7402c88e700b705c41db8447168227b43d0879f0f3a02f439e8b37130e14d42c6805a82e7239c05788f3076e162c59b87d881d702fc05788f311ce039464d40af91ce02bc46681a7117a03ac09a88aa81d715040578337119902be07580af00b21a7403580eb015e01641ec88ab090a387445e827b02e6236c141869d11f20cc44168a81022a22241cf87f70ff21fec3fe81970332067c05a80c101760d4c1aa873d0f9a1e94353819302da0e1426a81651bbe1c042bb857b0c3a147c27788f4881716c469443d9815e0164075869d11f205cc29388da82e702bc02c80eb0d3a23e407e8173115502be057866b0d3e03aa0c5c60d0315069e0d380450703151c10040af86a201cc45e88e7015e1f6c01d40af843e1f3c3e387d30c1a261c35388db17b62e6407e80ae86db087c62f87d281d7150463b88ab01d601641c083570c1a239c1ec807317d622f447a836d100e363a1ecc0eb0a82239c6aa8c771156016447c8c97119a0bec1ce88bc8703236c26488db182a22ac075805917362332075cc77070223d4075864111f215ec01d88ab07b2236c49887530f9a2b0447343d982e203ac32088f906420e0447a857b00762e9c45e827b1be903ae4b9848501d61a5c6aa854109da0d244558ad7119a0bec23c83d8870313bc323854107022dea075c54112e613b4075889d0d1a11b44db438181d60eaa0a4c8db0c1a052206bc1711892035c07b436586ca30b21a2c209040e0d12087c40b0702043c459440b8702229a203caa308b90fb605287bf0b310fae0b7816905a50f9e294873a87b3029c3034395888e1aec560438b8eea03fa115c369045507ee2a181fa87131f2c3d08a2d06c62af21bdcc0111ad0dd63a283f686c705a416141d38076074a1b0c4f109e60312111c5b11709074e2d98904835b193c35b85890b0e023a08fc11f0c82243453388f7107218ac3dd855d11da15fc1ba81ac823f19044868a670bce139c27486c110061de408f88ec835b1eec3bc87830266179c2f4836306c2159432a8344823f23dc3158447035a242c320890d03a6047c67b857d07ca14c43e441d38afe088c3e487c70f76261c2ae85e70f0506b62bd8b2a823f20e43158641121a0aec24883e7035a19542f485f708a61b042df81391006047c0e98cd4835b023c0d6811b02660a4c4018743062d0d9638680f486bb2bf423e435b82de05a46e3808e865f0cbc728417b8236023a024c0b3011d0046008804902f508ee024823a83db004402481ec85ef004402482f6853301240088298868b01240088aa684930124008824882b70044024815a868301245ce4335802230c2194c0490b590c1e024801113cd0b9602480110d69016e024801100b50b7e00880491ac50b6e0088d9485a700440248e7c85a300440248e12859700440248d86858f00440248df68007004400142c3802201244ad42bf809200441ad42bb8022012450b42b5802231ca155c011009216f2091c0490022048a148c01118a90a1e0088be084fb01240088d3c84cf012439042358022332a0f8c01118c507a600886ae83bb00440248c0883a7) (ReplayFast.packedGroup 6 0x1dc057804b166225cc01d80de8097012c1e883d3005601b4023808b00ee18a418080a701f6191c2e183fb17ae14e40c6852c81f700ac0368047011618a418080a70c9a01dc057803b01be11e459986070ffa1a0434189c90d4e14e406681c7021d037e31881ac8097012c045c02b00ee02bc31884f509da00ec0d6404b80da011c3148301005614dc56185b10b862ffc4388190808f00ac02386470bfa17ec03b80af0c62121402581430b9a188c29c85cf0d0607641ae404782b601b40158077015e18c422580470a8215140a185c309ea1a3c59984b70fee1fc43fd873d0eb21e940d3848d160e0f7c45d8891153d011e015815b00ee011c2e184f50d1e173c1fb82630115011e70a803b005601dc0578631008e0cdc50a819509da0e82023c02b02e6172c2e686870016011c0a8803b005601dc0578631090a0cdc02584810c02037c661819481bf00ec3268197000e101a023c02b0b9a172c005804702e6121419b80df01f62ed416a417382b62274015415b82e638540b9802b02b61a2c344868500da01dc0578631031e00ec0cf853909da06b63288ba302cd067e015815b00da1a14344868b02e6063c01d8077015e18c413285e5198a0cdc0cac87103860cf20c7c4f51ce614dc29c8939031e289c0c683d310f905ce015806d00ee02bc2a0854516661fdc3fe873d0d4e069c19089791cb62b6c45f4167848e162c474821f117d050e2a28541007619445d185410285056e6ba802b090a2cc43d7897310e200ec1e7406d81fa01b20a1c871048d01b6015812300a60b1403b806d015d048e14783f7028608ac2e5812282870bc414a8053138a2b3c02a8bfa824708ac08ac30907a614b4080c2e1090503be2e18bd70d1e0c24296407f868e2c1a036c45b086a0c842258b330fee1fec3fe873d0dda1e94353806d146a11846b7816b09720ea405e88a5000e168c6d5830680db18c40368cd7165101b6142863108960f0419888990f6e1fdc3f88115114622a405d873d0eb2067c0cc8d6f02b61182029c62701fa0212015c06d00a6193413a802b02e601b407e864d04ea01646f783f9007603bc32888710ff21fec1ca87cd0f4a0e6441488a911d6059c091402b80da1934029827500b237bc25d802b07f203bc32887f702021cf42f4807e820300ec10a805881df03bc0ca407f946a09d41fc803b098212fc25d82f1052a118423183a5016a073c18c86530fe2261c3a0807f0cf20d244e28acf05c603a453a810100f101fe2f58673061e0c4408c809b021a1bec37a80ad041208144758d6f011d014e036805900fe014c3fb87fb0e7a1e9407e820f0bd2118c0498b070ce6219403680fd0c9a118c6f78791017e050a049c8cb017e22a2029c07f00da024c0298861032b19345924093993a0094430407f80da1ccc04280fd00db01643268def012601b4015802500fe183446c803b0686254a03fc09300da00ac01284ed0a820164326803b00fe0dc472181c90a421fe41af87cd188901fe049806d0056009401d854100b20e9403f820f193a38543fb87f10e7a261c2338929081a229a03fc059032a12fc25b809300da00ac012803b0a8219344ed8def00fe2ffc0818b15077e29b41e98401094237040058241035a24a441288d911be0d0c1ec8c4c835b130425f80b3100a200c39e89b9146a1ec432986b7035a08a43d54195812601b4015802500b22d8c409402589da0092036c0930c9a37bc225806d0a8213b4698406d812601b422581b70aee06520dbc05909762ec43fd87a51b22016425d81b680db016425d844b0c9a37bc3c089930e7a1d643cf87f70ca601b430681b7960e23620d3c8d915b62372049c0590c9a37bc049802b034e12643fe89b90d4e094c0db88dd051624c422a823f1159094e24c80590c9a37bc46c828b12621154454823f890a26a20dbc0590126069c3fd87a50fe21d043fb873d093206dc3268def0a6a0edc1298b4d1b2e118423385f7089e0c84188830f0232093c110c10d0dee03fa049c1b700b219346f784bb19a6088456d873d0fee024a110c38f11b106de40189b9034f19346f789c2826b06341fd4025804a0a6c41b8370816f18fc1628489069604d40d38cdf15ae01f416487db014622ec5cc874d0eaa15044c387a5020613b45ff8b15071e149429686410c15028e01d834b0c7e112c5a085f90f421e7c3d1879d06320c7418f873d0f761f344c3846108c6259c10f838f07520ecc05b88c100b2028c34e8641025a199410584e91671069e1a588a91146111c13d8143114a069c03e846f15d5069e16287db007617842a081030fa22ffc5e087a50a5a2c4c32081b68287228c454839f092a01f43a987db0f9a00ec10f413586960a2c31f844b008a05d440c88a90702111c452831b132a0304039807d08e6346411983fd0e7a050c25c874f1ade04d20bac34b19be01f4039834b19be01f40b88ad701ca05d41f7869d00b21e3454c41758696337c03e844b16821e843ce873d130e11841c7823f0d3a0fba072c8a51196233c0728ada826b0b0c1be4125915e0cfc45640ab8b62290c01d407d91de05d403e802b026a0494480407d82ea04d403e81a7015603f426541a785ea1a7c6ce40ab80fa0a540ba8135121e277442483f880fb02ac2428135120223bc471807d118a22cc70d88d502ea243c16981351202)) (q (ReplayFast.packedGroup 6 0x18443ef87e90fd624b43d286a716fa0e0c6fc837f019a034413c831f02da066c26d40c3818622f40de86c5137e19a429183bd0425030e05788f7069606ac416827b0c221f9c3ef87eb0f9a24b43538b1b1ada2a4c6a981c703960c740b68c4b0b623202054c0af11ee186447d8bef015222ac5f688bd11ce23ec3f586a70fd21e943f38a590f9a1f844c98bef105a111c10f85b109ba13540b4816f096e10ac34d84c306921e543cb82db0ec20f841d983cb07a902a605788f7035605c405488bd037a0b046e880b511b60d2c06f87df0fd21fac49686f10d4e2c6c07b8383038e00f413681fa815302bc47b86190fd61a9c3f487a50fce1f340b880af11ee20b46768c2b06920cd426d840b1895026e05788f7013622ac30887eb0d4e1fa43d287df125a05c400888cd035602a414a88db06962c6c5be8383048a034458584dd083e0462054c0af11ee026c45586110fd61a9c0b888fb01520c641bf834b018502a605788f7013622ac30887eb0d4e1fa43d28171105a02a426e85d7070a0cd41c140a9815e23dc04d88ab0c221fa43788171002223340548197058202d407880cd169e11240cd8b1c81db17cc2828a60815302bc47b86110fc2276465488e6813702a405788f701da18443f586a70fbe24b43f0874313b223ec41680c303560a2c1a58b7d06fe0df4188830f013605bc050821912c2160c1ad40ed8b1a02bc47b81ab0c221f8407685f30bea35e2076c0a9015e23dc30887e10fd61a9c076844f0bee1d0c00888cd105a04941bf805f06b60c42092c34901e60d2c46d40ed815e23dc30887e111f606ac3bd807b0516236a054c0af11ee18643f0899313b20c7c0548c070be6239c2c68a84815302bc47b86190fc20044076882d161a02a2061c07b11b502a64c989d908c2119c2f9844f01861b8c05482250452143a014c029005d046626180ad0f3103765c8839080f70dd403d81d7117a071c057801104f6233414a80df0fce1fac06e87170d4e2d4c0f3834905ae065c5528c1880f702bc00888cd01be03745a98369045601ec32384f516f61b2464a8539085a039c2ba859b0cbe061c6e8854880f702bc00888cd0fd61a9c06e8b53069201ec33b88aa80f702bc47b8011119a05c45cc837f117a0c645c28dd1032e01ea06ec7eb0d4e1f9c3e680af11ee0044466882d0b62172c2e6822b0016357406e88bd1156312c67683351855043e30887e113be322406085f7169d043653082a30a19038e198818b050605fa04fc26902c210dc005408b96ba022a04dcac5051a0b32008c09b01be1fa43d2801106ee1e3c26e40118636026c1a888fb0692037c3f586a7015e0e1400884b709a62d4c2d88d928023037c3f0823311f2004404d834b11b60d445f788fb015e23dc18d87eb0d4e0a840f7838502e2089a008c0e301360d341a780af11ee0a1418d80df0fc2277c1538a8d0fd21e943f387cd0e8606ac41688f312ca06740d2810d023a0ddc0b685e306521634281871d0ef615e418a809f0021038e04d835111f6037c1a487e90f4a1164071868f096e043651688e681c7026c1bb80df0fc208cc47c835117de23ec1a487e90f4a1f9c3e688e7088e17842d88d808137037c3f089df151a065c11988f9050a0c6c15387eb0d4e1d0c4ec815506fe0df462d88bd01c609cc2f6863d08b2026c4798543198d026e08e831b050a20b40ce810f1a260c3409e809b021a1be437d86f5025a02a419483af0a11043e41687230e3a02941948509076a239a071c31b015e23dc06f87eb0d4e0dfc14287e113be0a9c08e8c5b06fa05545468743105a0c3c6748179027a026c1218961021a1be437d8705015202b40d4843901c503ee18d82850ea21d3c3968743054e0c3c674824f028e026c08c822081bf02bc30888f6819716dc07f40b7863a05b426e40258196237401588e3016e22e401288a711b2289425388df046e2392065c025016e22e44538541073a236205bc0cb016e2394026803b11b2237c039851311b9032e01588e2816f00ac471807311ba0094453882500b62362012c025148200ac471869d11ca02dc46c84470196236c51e84d51446069a065c02b11b2238c34e80b711ba002406583f9117223241078a6f0636033a05bc27f004b00ac47180b70d3a009463b88dc804b00ac47180b70c821a7401282ff117209ec17e88c903460c6c15b8577178d02de01282ff05fa239451e80b711b1009601588e305fe22e413d82fd119201dc01240b791ca02dc46440258012009424c8a6f11ba0c6c69540b791722c1c62f87a8813318644854097837a26fc52286c481231fac35387df125a0d5409f837e811702cc133406d87ca1232034c7e90f4a1f7c4c382ae809713e427b80c51875011e04c82ce805700ac025804d00d221c4023806d00ee02bc318864d083a19440d387f70e6a05d409288a880d3012c2a28047008a0804036802b00ee02bc326841114de02dc43c404b805601dc057804b0076037c2a08090809700ac036804700ee02bc335804b0a82152c3268631089601a459987f70ff21fec3fe873d0f9a1e94353846102ce06840b582e51bf205c4398404b8056170c323806d0116012c29b846d031e1a3a048c04b0056022c03b80910b8634bc1184091805601b4023803b00ee02bc04880b711b102460488097115e0e5c460404b8056) (ReplayFast.packedGroup 6 0x240a040e58012047a06fc009101d03460048322818f002411d40c5801233fa057c009060502ae004851a8153002428a40a780122f62051c0091791027600482d8813700241b7409380120c12042c00916a501f60048a6680f700244614077801220e2039c0090d4101ae004890480d3002447040658012242a02ec0090d45016e00488ec80b3002424340578012234a029c0091161013600488fe807700242a4403987ee14b441d869a80570edc5234013802601aa012c0090d460eaa009c0771bdd00360048839120a042c08380108013004c0158485001200e42a0812700f500260048025001a01a201cc03916621a7403d403980ee003401c807a805700340098009059229bc012834b0636133c3a8872d03e62c642a084ed020607d2009c00d00760164015807d0ece01cc67780131042232c02d88a480270034004802514de00ec02c8499005601f43b3807319de183431c85450c1e0c6c38a8ad71152078c3b28001002604ac2a58b55001604ec02688051006202c3968743053a1a9c1538c8902aa33a418780bb12c1013600480250eca183431c8b4d180227345ae80ab01f602cc1e4832f065229e4450403b809a01ec03b800d00e600e634e864104ed002602980fd001a183c01d8009119622dc46788a501ca129c0008077008d002607e80530076183c1428715001222b445188a903c60c6c2238b0101d617cc27184e50b1a163c137805c80130a140068733005601f405f803900120004225841880130974004403980760034399802b00fa015c000800909ea00e409583d11c4603a4297405781fa014c015807d0c1e112c02b88990b6212ec0888046807703f4029802b00fa15040828001005601f43ed803b0a82003402b88cb116e0e74452405788960034142831b00ae26543e580bf0126087c451405786360a1439e872d08c207cc60f82a4806701dc000401982de0d8a006c07b001a16c401d84f500ae1514032854105fa1ebc07e869d0032009424c80590002304430684bb1802200c3a18033103e0184063815880670094145820304be08b41878c81063200ca032c07b001a015c2a2803b0fb6027434e807b001a015c2d8803b09ea1f6c3218545013a186c30e80190002016431c84bb089601943d0879f0f3a1cf43bc898708c612346c880b507be009465981570ae9015e2d8803b09ea190c05585cf0a720f4c5e08057026a04a2006c07b001a01cc2a084ed066e092c053800900022ffc53f864100b212ec04285e90c1a00946a7865b0cb2073c1b880b5074a026c4028bda81371cf42324085800212ec3c188090f4a1f8c0d8401987f20022006c07b00321ebc3b380fd0d3a009402c8929100a200c40388090e7a1de43e687a5048e00341fc8001097618e42258b071a3607fc50f865511d2042c15a8328801b00240068a210001006603d860f01520024000808501360064023864102460f9c0128319014622a445d800d1c9d028e0048001014622b428988ae803319ac00c409b8012000434e809b00b1021603d80a90012000417d83ef055a021434e802500b224a425d88090f4a0192054c07b008a13d432180a905f615141568085009a2d543038025093201640fe82810c72071c12c40a980f60fe4000809d0d3a016425d86e100c902761fc80011662006204dc4bb01361f1c4c38bda8137091c00684470bc2372c2bc8e0c812315741a2855a80f700ac03e404b8c06012a034c12100b1019626a84d7088e250a031c2c3070a37e41968048808f0164486401187d20f940bd400180020044466403d8b6e37ca000c063007a22f403288db00d202bc47b86190fbe24b4335804711f200040d5845901522c6c0e384f50b862172032c07b00c500f6031807b015e23dc00085ef11b618643f089930696118405788f711b618643f586a70fbe24b43f38a5900ca011c47c80010be206ac41682cf019a026c18c8a4501220dfc1be863d080205940b8816f11560be407c88e7007a09e416183b7088e0f6c1f684288137018c335804711f202a43a54065816a0192034c0af11ee18643f586a7063235b2032c0af11ee00042f78b4e80c7304400040478c660002018c09d008d000605788f70022233406888f901360d440d5882d0c221f843ef87e90fd601a44c98743130e24b43d286a7169a30042d88031018a22ac00088db052a0bbc33b80df02de03c403180650802079407b837d06320c7415e808f06c20aac40f88f481ef0d4414383790dee025410c831281e30bbc14a8a45038a06fa06fc37f0706137418c831d063e092415e808f016a102423340c586a220b40b88ad50706137418e831f049231ec0474031815e23dc0d5809b0c221f7c4c38c01169a1fac35387e90f4a01a43f08351105a23cc018817115aa0e0c18e831f0492023c1dc86bf166d00c604d80af11ee06ac30887df130e300425b8351169a24b403487e100222334455800111b60a5407086770e560bbc0ed882f0a5a26f406240018356273414580310002057a04dc09b11f2034605781cd11ed026e47d8011119a026c47980a9148a100418c80af11ee06ac416807b11b61864145834b0fc21f7c3f58743125a1a9c5be830f06220dfc1be821901420d6a061c60317820ac45fe40a997de23ec05486030c0a0a545e088db018622ac0b880af11ee236c1a581ab105a))) (q (q (ReplayFast.packedGroup 6 0x144c02d404b8096015a007c0a301562e32000c6110fbe261c067845900e6008c1a881ab135619ec0918125096e0004093812900ce26fc0a1800f041d033e3d98101146e008c22c81ab12362efc55b80ff0e3e01cc4ef8743019e0d440a889ab11a2048c3328663024e2912080c7b3004601cc30887eb0d4e1f8422c891b03562efc55b80ff170e15dc413883511fa0d4408e867b024a12dc000841b166e019c1dc8217068204020a9c9d913be0ae44c981ab156e2efc48d829d01fe077411a8daa82a30a1418d8d15151905262c2808e828b112c6d5413d87e638c2067c5b31575024e02b831b050a024c067807a826b2f042b08a7e82670b0c19485da823b112c30887eb0d4e1f844c9813106820b6c1bf811d169d04c62258c0682270b343bd811314e6078401d412b83562c6c145827b189635b40e58383087a0d0409f80fe821713b42a18b85131209a40ab40a18142051414c410980ea2a22074c63f02123752048c34d1a1501be03785b7012103960a984ea8103002c1ba80ef01021a6c1e889350905035e08580d681c310ec25c84da81bb00cc09a83f51a81036630c87df130e06ac00b4087852a06bc043409f852a002a043c1d114aa0b9c0fb815d04b60dca000c1230cc6199c11e80010262251c5d2408589f22daa03ac4ed169101b62dd814880c3111c61340599582016a00ac01509ee0f4429683a2806f139c27481068037006c042804d09da0164023803300d615dc06580650afe15f4320806d006e021c291809b031201d40e08061047204f4334409b8c82002a043c03700f601ac02d8447010d002e077800a810f0e94019844b08c21e1c4c987cd0f3e00cc03b82710342020e02484dc806f13b42a18151170a075c384851d0b960e4c4aa822b010200dc175406d80360214026806b00d201b42bb854300ae13b428e834b074a147c0cb81e10afa15fc02d84470636252439789df14b21d3c1ee86e906fd01b600d806900b2011c035805b00f6015c019863b04f60d2c18d8c5b10021d4c2a880868037021402684ed00b2011c019806b0aee0a8401c8069019601b4032857f0afa18142ff8bc10106006c29182b10cd20f441d184130269006e04e807b04f60e941de898d027a016c2258117088e11843c3878b13261f3452c86a70f3e09c41ee8a930342006a036c059008e0a8401c8069010a013406580650c820d2c2768607089229fc2bb809d00f600542b083a508c21e1c3c5805b14da1f343538a7c80b30214026806b0aee19ac0ac807b00b2015c04d806d002a158406581d300ca016c53680d903b601cc04f821f0cc6080c07287c881b319ac05187ce813701ac02c8057052a2f04034835f0cd6028c3028d8f100a202439c87a5013612dc1e880dc80db0214035804d0196074c032813314fe048c225806d0f3e026e583805a80db048c03b8779011a039202cc085009a056433586d9014617a4150807b09da15dc03681250196074c04d805b024625140748b1307a203641d28d250d26070411c8669025611ec24180e100b1036623080870f0d01b6035857f0976036403687790f3e30e402d40d980ee01ac25d80d882b3021402684ed0cd601ac03b8577013a150c02b80cb00ca15fc2be851d00e6095403e812301b30c6c06c415783ae16820a8c4f315f5050e2768543037504ce03e8a7e822b15fc2be808e81830304192899480970a5402540d195ae2044029808900f5012e25b81250c0e28a427b804b00f20342088c0571b0601a2080c37f009305bc0b4804881b30a141a8863501b2200c00b81330bd215442a7830f0e4e123206cc2850e861de41878ce9011a082c22882ba810b13fc06c403980320a5401c85fd01de044434080ef06ea0212077c22b0b960dd408a40d980d615e4026403980320a5401c800b13f208aa01cc0ef0d1203641b4822b07a60c2401c40d98d121a2c115860107a60402025c4f909ee0a5417780d9172a012a077c019052a002e1ba8d410d362ad43cd800a819715ec035405f852a03ba01cc0390a7d0066465805f11a2015c0198b1f00ae18643f487a50fce29643e68447104212f425c80cb10a20bdc01e86c301ea1d845a0801900820f9436f83db074e0f2a065c4b9097a015c30c87e90f4a1f9c3e68447104213742bf857d02de0fac04a80ca80bf015c41080330cd6152c22386190fc21fa43f589930f4a1a9c598805d0c9a050c25b84bd09721a3c1a4815100be2b6c0dc84dd02de0fb20a8c6190fce1f344a68ac1029f09cc1724143963e015a00cc447003225320a0c40902d2134c07f848d0eea05da00cc01909b9012e276804a80db18ec03640838b96020a082c1d5020904f624484b0826b12241ff4001893e0002098c4a3000104ae24b8000825312b4000412789560002092c4550001048e32280008243192c00040918c760242072c64501c9047e00983c6823313bc268411186ea1fd2036c44b00d903be1ba80ee8107020c1b54107803a09ba082cb850365040e01082de8007008400140fd89ee320207cc60d056503de32381b481e317f443e408985e60222075c9a100ed027e2798130813b13b40a7408981c2022429681d7172a0ba4301808107a2320404f8482813329bc02b80690c72300418d85c7160a200c40587430d4e0274187832f06fa028410c817d12c10026004809881d3) (ReplayFast.packedGroup 6 0x16dc4a685df088a000a00dc00d14dd005601680bb0c221f844c981450fd21e943ef892d03560a0c00a801a803f0014276800d000219042cd85c3021232f200dc6110fc2264c22584610fd21e940b589670fbe24b43f387cd0356068401e8d35058e23aa00ac28302d6264c5718967089618ec2b883f102721b9406a8ab2801f0014276800d0002166c2e180e7106e01d400f40058002003c00680190c82005439b874f0ed21e7c3e4800500170204302800a800b00cc2258069050603040348033034205ac225804d0cd600142f3801b0a96009c222858d18fa053c2f1402780ee018c02d83b71aca111c16e85ae8037012c03540058506013403b80330cd600142a5803d18fa0b1c02d40058506112c0268077003601ac0628d8b0c7602cc37f87ad00090056019804d13260122007c00f001a000400c86410066005401680bf115a02240f7401580021904007800d004e006401986110fc2277c4ec82b90c7e18443f08993028a27640d580151a8e185c1448103021901461518a60804f1124040400f801a0004007803308960064019866b0c7e18443f08993028a1fac35387e90f4a1f7c49687790fce01642a581ab004e38ac46e816b0ef626bc23081a1007a0e343e68d3505860b1c03185e1000605040c0818306a6095a01ecbc305c9009e30887e113be27640d58d4700430ae40f640158bea18443f089df132606ac0988d7f1a8e138c008c10701da0aa2006c0010c82027c02880010c8200f4008800100a2037c0348033089600543c087870f16264c01387b9125a1d043ac87cd0d4e1e7c03d816b06962dc4035801b0c7e01dc6b6831d00aa179c274802116fa0c2c00680a080ab01dc037816d0edd009e008800100a200cc4c9879f02d61e2c3538069069601dc04e8027137e014c08b817106fe37e405b40518002190404f80110002190402885c300aa00ec27a80b10a6e14e430383d304be03c202ac1e10066013402d80af15b6111c16e878713261cf452c879f11420f7426e83c90dd203dc2c683df0db90146008804d000200cc00d80c501b6016a025c05b15b6266419f402b85da06f402a86771af50046008829501360002008c00100221904015803d8b3600c627785c301ce02742b6825f0d920e6c41b8134805700445258014804f02742d28096802b0004019844b0c82118423183a5016a009c53f8bc1002a03742d28413018619a2013c29717ea1582010c63b0926156418b40118002004402f80010022152c0d58033004220c446e8a2f0c32112c31f828b0fc21f7c016877b132624b40188461134e07e40c080e4804300440008033089600ac46c86190fc21fa43d287df125a1f9c3e68001006605ac225899308c611844b3813113b2152c0d5866b0342009c13585f50a0214146c5802101660b9405c8132804f18fc01940218a1617d40f4802680230004320809f001f06ac0008033004220c447e88dd0c32112c31d87e10fbe1fa43f58b4f0e861eec1f8892d0f4a1a9c0b581a1145e2dc44d38031051615c4007813902360c7407f8115002216dc104855e80430004019863f000200cc30887e90f4a1f7c49687e70f9a1f844c981ab0896259c0a681a10042237c51f816b051604746bc80279b1603fa010c44b148e0ec40d085790b020a4c096803d02d603d2007c28b012235b406b8310800b160c0a440018042003c00080730046009c002826100ae150c02d836d00f5009e03388050e7a003c0268049004e019c402872d001e012c02680010a96015c011835101a20262013c0230c72003c01184bb00fa019c40586a710061d0c402872d0096015c02680010a960cbc0288285063633a40888155054a0c3c05d8cda8043000403985b10042009a033c04b004e003c026802300fa18e4033407d86a2008a033c679014e014602b8ad700a60224049805a8097009c007804d000201cc0258051004601cc000804b09762f6a013c00f009a008c2dc802700ce02ac40283510e7a003c024800f00ae00042a5802300fa026605180988157008c007863900ae019c01185b906a2003c011891700d201f6007807701a21cb4168805a80cf015c2dd85b900ee12ec33884c10cda19d403680b30d860c6c56b8c6101f601041be832f05b617542e983b900b62cdc4d940278002003c011804d00e6012c0138051900a1cf4024cadb00b5009e02585b10c860e3c034818509ea14b40ed8ab90a7211dc4fa803a8043190c2cd866312d604dc277856d0ad608bc4a38066801f06ac0008073001e00145508260803f166c321856d0ad61f9441b8cbc801f1ecc0d58023169a00040d5854b00e6008c30c87e113be1d0c03e800f119e30042dd84c10cda19d4036871f02a1003e30c87e90f4a1f844ef89d90b7616e4007858f0b1a1744041801d8042007400f8ca31041003e30c87e90f4a1f844ec89d30b7616e428880491a4e009c1ac866f0166054c00780510712232a024c6190fc22764288866d02a6100c59b40278c321fac35387e90f4a16ec2dc81ab0cf60cec56f8027009101f60d5807c80930124518407d802e012a02cc0eb1041012e5688129024e291443a400f9a4e34140474001804600040e9800f100e1f3400d8058801f02ac011800103a601ac00d800f021601ec13d85db0fa61a9c5ed8c5d00fa12ec02540ab800201ac01181d3009a)) (q (ReplayFast.packedGroup 6 0x32a002c001003a003403d827b000a001c323800b171201a2002c021000e15dc0028008800f007400f8001001a01ec023800700d2028c06f835f12f21d443a7874d0e7226e44c38a0300ba022a003c001003a011c010805b0642001c25d807e801b00342e180210a86041404281190049003600e80010042006c0348047002e28cc000801d00420c8400d80a300d2011c00b81e10ec60cac5458a910fee1fc42dd85b9028e1ce43a0800c80430074000805b00fa013200bc01d000215dc2c580170099007e0008076803b000402140038056000a00dc1eb000500160028038803303cc0014017813a000a00acd5d0005004e0de80028003005c27f801300662da402881ab00520054024828b0c321f9c3ef87eb0f9a24b43538019003e06e402f800104f635b40e5812b0706354c18e8341027e03fc2da843d07da1dba00cc00316d2004c00b86190fbe24b400a84ed0356150c0de8cc30a76071c02f401796d200a430887e10026264c0108adb0065005630887e90fd61bc43d286a7005200cc1ba80ef001617f40018d5d003e03cc01a803f052a0b140398c4901c2033405e82eb0276355a009cb69005a004c00a8063002e0f3401640178f66000c092804909da00b40d58d8f009604846028619125e20fa00acb69005a03640018b69002607ac00f8029005a06ac003804b00ea1f3a009cb69005a01440d5802114c61f843ef8743130e24b45ae80150092018c14583c51b2224a44e5839100ba280c2d880ad00e203d437d870f0e46005c009848b052205f40134017851600bc0be820d043a013c6f6401583562da40168a630fbe261c00b8b69005200b453187df130e1f9c52c87e10f76276401081ab003a13d45a685b1002200ec51d85368023000c17681d713ea022407e8045010e01e2004c0030c8e00c2003c12509de04845ba8002800b0a84001c005001201a402b804304660d2c3a78333000e1d240bc8002801300240028011008e00cc02180a900ae11043fb808d000e1cb405f8053042201ec63f81990007001402b804304661e7c3a78011008e00cc01e8b310196000a008c00500ae010c00880690012316427f872d04a2006a008c0050012004403d800500ae010c1198c508023001402b804301122624029834904661d3c6724005800a18443ef87eb130e1a9c00888b7000a006446b804103560dec5a683210cea3062008c005003200442a181ab11ae18443ef898716ba1fac35387e113720104410801501922f5403283330b6207540828085179e04ec0304015800a006446b81ab012100165ab8055005a00cc225800500920a0c028800909fe06ac30887e10fce1f7c4ef80590f9a24b464480290372008c617808f00ce139c04180370236286c00a85b5087a312a00ac08f002a034c13e406780a202543e081e107da362c037876f08421702011c0050c221f7c49687e10e86277c5ab80490506002427f81ab0002017c18d802280ab2d5c002804906ae0a0c028800909da18443f087e70fbe1fac4ef8a59130e24b43538c8902aa020402a80f90b6201b40e380950a7e00a41d9844319a100165ab8051001206ac30880670fc200b44ef8033001603bc2258647005226240258005021e06e400f84e709d217d418d8c7f0595019e5ab8009035618443ef898700cd008e546821b0045019e033809184462d32046c285064e347a030c06101fe04bc04a40138026044a000c0011b71009600080248107004c1f8402f802600ba040c013078501f60098bb280eb00045dd40738002058a037c0010a31019e0008ae080cb004c1c3406380022f9a030c0131235017e00083ba80bb004c1b3405980261dea02ac013129d0146000883c8097000448340498002238a021c00100c9010600088d4807b000402e4035800222ca016c001121d00a600088ee804f004c18b402380260c3a010c0011201007e00088c4800b00040028906803b000448089070c2a047c24e86c11b1e0934212840502960e2a00dc35701c50046000801311aa1cfc46740098002004c004804d00ca2ecc02d40098012233c000801e80130024008801a8013004c00080090fbe261c3f0883d0036007401981530045007600981ab053a277c4ec844b0041006e00080130e7e2352008c6110fc2264c4ef89b9008600444ec801d003500462fa8010803f2d5c480401b802618443f081ab053a006a008c5f309ca138c60380108037004c30887e11372165c4ec83390b2a023c0f886170512040c028898280270004009400f80c2016a006c0ff01ea1bdc386863913960e44145835f0051001657287de80070684001831b050a112c03b80c1132a024405d816d0326031c041878707c60012001c16b01d21d043ce40018002000c320800a800b0eb42074003801e000400680190066000c22580690506030403b800500d60c6c1a58995191a02ec00d87370e9e1da43cf86fd1ada02441be81a100f603d413c82c30d8e1b9c0b6804101aa077c0e3803500b60f241d983d680370c6c31d844b13261d0c3bc80e9061e081c1058209011a12e40c94015812a029415f80ff0e0e0b340e581a880070004320800b000200cc00680190c221f844c98967028a112c3f487a50fce1f340d5800509fe19ac016816b017611841d2801f002a237c0d0863b003615c43bd84e90272046c07f811504e6) (q (ReplayFast.packedGroup 2 0x43fe86a70fee283402d8021058a000c077807b00320c8413d8053183200fc1a78364801700cc002c0010012001c0238005001e01a2002c005000e0074000804703a6002c00d8d9b00f5002e00e800900020014026804703a610543fc87cd1c1601ec00a813d00210026002800100d5001e002801d0002) (ReplayFast.packedGroup 1 0x3801d0016000402d81c30012007400380011676008427685b10b6a16dc0018069153e01ec2a180130b9e255a001c005003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h32 h42 h44 h46 h48 h52 h56 h58 h64 h100 h106 h107 h112 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,Z1905,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z312 71),Z3984,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1216,(R (R u107 Z2221 107) u123 123),Z3239⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,(R Z1422 u96 96),Z2547,Z3488⟩,⟨(R u1 Z808 1),(R (R u32 Z1611 32) u64 64),Z2758,Z3707⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3907,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1071 6),(R u7 Z1968 7),Z3098⟩,⟨⟨(R u1 Z379 1),Z4014,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,Z2324,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R u6 Z650 6),(R u32 (R u29 Z1485 29) 32),(R Z2591 u122 122),Z3522⟩,⟨Z858,(R u65 Z1685 65),Z2787,Z3760⟩⟩,⟨⟨⟨Z162,Z3937,Z162,Z162⟩,Z1110,(R u48 Z2022 48),(R u121 Z3132 121)⟩,⟨⟨(R u42 Z440 42),Z4043,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1320 u122 122),(R u48 Z2392 48),Z3341⟩,⟨(R u7 Z694 7),(R (R Z1529 u93 93) u96 96),(R u115 Z2675 115),Z3589⟩,⟨Z892,(R Z1742 u100 100),(R Z2832 u51 51),Z3820⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3962,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3200⟩,⟨⟨(R u107 Z510 107),Z4074,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1365,(R u57 Z2493 57),Z3390⟩,⟨(R u71 Z732 71),(R u29 Z1549 29),Z2724,Z3645⟩,⟨Z951,Z1853,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u29 Z1019 29),(R u6 Z1918 6),(R u57 Z3000 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3992 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1226 57),Z2276,Z3246⟩,⟨⟨(R u29 Z596 29),Z4161,(R u29 Z596 29),(R u29 Z596 29)⟩,(R u29 Z1434 29),(R (R Z2562 u52 52) u58 58),Z3498⟩,⟨(R u65 Z826 65),(R u1 Z1647 1),Z2762,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3915 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),(R u7 Z1977 7),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z402 65),(R Z4020 u100 100),(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1293 u28 28) u58 58),Z2328,Z3319⟩,⟨(R u70 Z667 70),(R u29 Z1490 29),(R u115 Z2623 115),Z3563⟩,⟨Z868,(R u42 Z1695 42),(R Z2802 u120 120),Z3764⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3942,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1120 7),Z2064,(R u121 Z3143 121)⟩,⟨⟨(R Z469 u106 106),Z4048,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1339,(R u107 Z2421 107),Z3355⟩,⟨(R u7 Z704 7),Z1534,(R (R Z2699 u100 100) u120 120),Z3596⟩,⟨Z900,Z1746,Z2847,Z3827⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3970,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R u107 Z2197 107),(R Z3209 u122 122)⟩,⟨⟨(R u107 Z519 107),(R Z4106 u100 100),(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1373 u123 123),(R u57 Z2506 57),Z3427⟩,⟨(R u48 (R u32 Z749 32) 48),Z1578,Z2729,Z3653⟩,⟨(R (R Z975 u28 28) u52 52),Z1869,(R u57 Z2921 57),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R u70 Z1938 70),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4002,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 (R u29 Z1234 29) 57),(R Z2300 u46 46),Z3253⟩,⟨Z613,(R u29 Z1451 29),(R (R Z2567 u52 52) u58 58),Z3508⟩,⟨(R u65 Z835 65),(R u1 Z1659 1),(R u56 Z2767 56),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),(R u71 Z2000 71),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z411 65),Z4029,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1300,(R (R Z2377 u106 106) u112 112),Z3325⟩,⟨(R u70 Z674 70),(R u32 Z1494 32),(R u115 Z2632 115),Z3569⟩,⟨Z875,(R u42 Z1701 42),Z2806,Z3778⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3946,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1127 7),(R u57 Z2081 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z480,Z4058,Z480,Z480⟩,(R Z1346 u28 28),(R Z2432 u112 112),Z3376⟩,⟨(R u71 Z717 71),(R u32 (R u29 Z1538 29) 32),Z2704,Z3616⟩,⟨Z926,(R u115 (R u107 Z1786 107) 115),(R u56 Z2862 56),Z3831⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3976,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u56 Z1170 56),(R u107 Z2205 107),Z3228⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4112 u100 100),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1405,(R u121 Z2522 121),Z3437⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1583 u93 93) u96 96),Z2750,Z3660⟩,⟨Z986,Z1883,(R u57 Z2925 57),Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,(R u6 Z1060 6),(R u70 Z1950 70),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4010,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1252 121),Z2305,(R Z3262 u123 123)⟩,⟨(R u6 Z638 6),Z1481,Z2579,Z3514⟩,⟨Z847,(R u65 Z1676 65),Z2778,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3933,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),(R u56 Z2014 56),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u42 Z428 42),Z4033,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1312,(R u48 Z2384 48),Z3333⟩,⟨Z682,Z1500,(R (R u115 Z2642 115) u123 123),Z3575⟩,⟨Z882,(R u42 Z1710 42),(R u56 Z2814 56),Z3801⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3950,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R u121 (R u107 Z2106 107) 121),Z3186⟩,⟨⟨Z503,(R Z4065 u100 100),Z503,Z503⟩,Z1354,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3384⟩,⟨(R u71 Z726 71),(R u32 Z1544 32),Z2719,Z3620⟩,⟨(R u115 Z937 115),(R (R Z1823 u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3837⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3980,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u56 (R u32 Z1178 32) 56),(R u107 Z2214 107),(R Z3233 u64 64)⟩,⟨⟨Z574,Z4138,Z574,Z574⟩,Z1415,(R u121 (R u115 Z2529 115) 121),Z3445⟩,⟨(R u1 Z798 1),(R u32 Z1601 32),(R u56 Z2754 56),Z3672⟩,⟨Z999,Z1895,(R (R u57 Z2929 57) u58 58),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,(R u6 Z1909 6),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z313 71),Z3985,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1220 57),(R (R u107 Z2222 107) u123 123),Z3240⟩,⟨⟨Z580,Z4152,Z580,Z580⟩,(R Z1423 u96 96),Z2548,Z3489⟩,⟨(R u1 Z811 1),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2759,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),(R u7 Z1971 7),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z383 1),Z4015,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1277,Z2325,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨(R Z656 u46 46),(R u29 Z1486 29),(R Z2592 u122 122),Z3524⟩,⟨Z860,Z1687,Z2788,Z3761⟩⟩,⟨⟨⟨Z164,Z3938,Z164,Z164⟩,(R u7 Z1113 7),(R u56 Z2023 56),(R u121 Z3136 121)⟩,⟨⟨Z442,Z4045,Z442,Z442⟩,(R Z1321 u122 122),(R Z2408 u43 43),Z3351⟩,⟨(R u7 Z695 7),(R (R Z1530 u93 93) u96 96),(R u115 Z2677 115),Z3591⟩,⟨Z894,(R (R Z1743 u100 100) u106 106),(R u115 Z2843 115),Z3823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3965,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R Z3205 u122 122)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,(R Z1370 u123 123),(R u57 Z2496 57),Z3417⟩,⟨Z735,(R u29 Z1550 29),Z2725,Z3647⟩,⟨Z952,Z1857,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1022 29),(R u6 Z1921 6),(R u57 Z3003 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3997,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 (R u29 Z1229 29) 57),Z2289,Z3247⟩,⟨⟨(R u29 Z599 29),Z4165,(R u29 Z599 29),(R u29 Z599 29)⟩,(R u29 Z1436 29),(R (R Z2563 u52 52) u58 58),Z3500⟩,⟨(R u65 Z828 65),(R u1 Z1649 1),(R u56 Z2764 56),Z3715⟩⟩,⟨⟨⟨Z88,(R Z3916 u100 100),Z88,Z88⟩,(R u70 Z1086 70),(R u7 Z1978 7),Z3105⟩,⟨⟨(R u65 Z403 65),Z4023,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1294 u58 58),Z2363,Z3320⟩,⟨(R u70 Z668 70),(R u29 Z1491 29),(R u115 Z2624 115),Z3564⟩,⟨Z870,Z1696,(R Z2803 u120 120),Z3773⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3943,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1122 7),(R u57 (R u42 Z2070 42) 57),(R u121 Z3148 121)⟩,⟨⟨(R Z472 u106 106),(R Z4051 u100 100),(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1343 u28 28),Z2422,Z3372⟩,⟨(R u7 Z706 7),(R u32 (R u29 Z1535 29) 32),Z2700,Z3613⟩,⟨Z903,(R (R Z1772 u43 43) u51 51),(R u115 Z2849 115),Z3828⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3973,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,(R u107 Z2198 107),Z3211⟩,⟨⟨Z521,(R Z4108 u100 100),Z521,Z521⟩,(R Z1374 u123 123),(R Z2511 u51 51),Z3433⟩,⟨(R u32 Z751 32),Z1579,Z2747,Z3654⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1874 u5 5),(R u57 Z2922 57),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1051 u69 69) u93 93),(R u70 Z1940 70),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4005,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 (R u29 Z1235 29) 57),(R Z2301 u46 46),(R Z3258 u123 123)⟩,⟨Z619,(R u29 Z1452 29),Z2568,Z3509⟩,⟨(R u65 Z837 65),(R u65 Z1670 65),(R u56 Z2768 56),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),(R u71 Z2002 71),(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z417,Z4030,Z417,Z417⟩,Z1301,(R (R Z2378 u106 106) u112 112),Z3327⟩,⟨(R u70 Z676 70),(R u32 Z1496 32),(R u115 Z2636 115),Z3570⟩,⟨Z876,(R u42 Z1704 42),(R u56 Z2808 56),Z3780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3947,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R u57 Z2083 57),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,Z1348,(R u48 Z2444 48),Z3378⟩,⟨(R u71 Z720 71),(R u32 Z1539 32),Z2706,Z3617⟩,⟨(R u115 Z928 115),(R u115 (R u107 Z1789 107) 115),(R u56 Z2863 56),Z3832⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3977,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u56 (R u32 Z1172 32) 56),(R u107 Z2207 107),Z3230⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4133,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1409,(R u121 Z2523 121),Z3439⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1584 u93 93) u96 96),Z2751,Z3661⟩,⟨Z987,Z1886,(R u57 Z2926 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3904,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),(R u70 Z1951 70),Z3095⟩,⟨⟨(R u1 Z373 1),Z4011,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1257 121),Z2307,(R Z3263 u123 123)⟩,⟨(R u6 Z641 6),(R u32 (R u29 Z1482 29) 32),Z2583,Z3515⟩,⟨Z849,(R u65 Z1679 65),Z2784,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3934,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),(R u48 Z2016 48),(R u57 Z3122 57)⟩,⟨⟨(R u42 Z431 42),(R Z4036 u100 100),(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1317 u122 122),(R u48 Z2385 48),Z3335⟩,⟨Z686,Z1525,(R (R u115 Z2644 115) u123 123),Z3577⟩,⟨Z884,Z1716,(R u56 Z2815 56),Z3803⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3955 u100 100),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),(R u121 Z2107 121),Z3188⟩,⟨⟨(R u107 Z504 107),Z4068,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1356,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3385⟩,⟨(R u71 Z727 71),(R u29 Z1545 29),Z2721,Z3641⟩,⟨(R u115 Z939 115),(R (R Z1824 u44 44) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3841⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3981,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u56 (R u32 Z1181 32) 56),(R (R u107 Z2217 107) u123 123),(R Z3234 u64 64)⟩,⟨⟨Z575,Z4139,Z575,Z575⟩,Z1416,(R u121 Z2531 121),Z3446⟩,⟨(R u1 Z802 1),(R u32 (R Z1608 u28 28) 32),(R u56 Z2755 56),Z3674⟩,⟨Z1000,(R Z1900 u69 69),(R u121 Z2939 121),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1006 29),(R u6 Z1912 6),(R u121 Z2944 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3986,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u29 Z1223 29) 57),(R u107 Z2259 107),Z3241⟩,⟨⟨(R u29 Z583 29),Z4159,(R u29 Z583 29),(R u29 Z583 29)⟩,(R Z1427 u96 96),Z2551,Z3491⟩,⟨(R u65 Z821 65),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2760,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3909,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),(R u7 Z1973 7),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z396 65),Z4016,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1291 u28 28) u58 58),Z2326,Z3317⟩,⟨(R u70 Z661 70),(R u29 Z1487 29),(R Z2593 u122 122),Z3539⟩,⟨Z863,Z1693,Z2796,Z3762⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3940,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1116 7),(R u56 (R u48 Z2025 48) 56),(R u121 Z3137 121)⟩,⟨⟨Z450,Z4046,Z450,Z450⟩,Z1322,(R u107 Z2419 107),Z3352⟩,⟨(R u7 Z697 7),(R (R Z1531 u93 93) u96 96),(R u115 Z2682 115),Z3593⟩,⟨Z896,(R Z1744 u106 106),(R u115 Z2844 115),Z3825⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3966,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3206 u122 122)⟩,⟨⟨(R u107 Z513 107),Z4076,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1371 u123 123),(R u57 Z2497 57),Z3424⟩,⟨Z739,Z1552,Z2726,Z3651⟩,⟨Z954,Z1860,(R u57 Z2919 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1027 u5 5),(R u6 Z1924 6),(R u57 Z3012 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3998,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1231 57),(R Z2297 u46 46),Z3251⟩,⟨⟨(R Z602 u5 5),Z4166,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u29 Z1449 29),(R (R Z2565 u52 52) u58 58),Z3501⟩,⟨(R u65 Z830 65),(R u1 Z1650 1),(R u56 Z2765 56),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),(R u71 Z1997 71),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z405 65),Z4025,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1295 u28 28) u58 58),Z2365,Z3321⟩,⟨(R u70 Z670 70),(R u32 Z1492 32),(R u115 Z2626 115),Z3566⟩,⟨Z872,(R u42 Z1698 42),Z2804,Z3775⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3944,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1124 7),(R u57 (R u42 Z2072 42) 57),Z3158⟩,⟨⟨Z474,Z4054,Z474,Z474⟩,(R Z1344 u28 28),(R u107 Z2425 107),Z3373⟩,⟨Z709,(R u32 (R u29 Z1536 29) 32),Z2701,Z3614⟩,⟨(R Z921 u51 51),(R u107 Z1783 107),(R u115 Z2850 115),Z3829⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3974,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,(R u107 Z2201 107),Z3225⟩,⟨⟨Z527,(R Z4110 u100 100),Z527,Z527⟩,Z1403,(R u121 (R u115 Z2516 115) 121),Z3434⟩,⟨(R u48 Z752 48),(R (R Z1581 u93 93) u96 96),Z2748,Z3656⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1875 u5 5),(R u57 Z2923 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1054 u69 69) u93 93),(R u70 Z1941 70),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4006,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1246 121),Z2303,(R Z3259 u123 123)⟩,⟨(R (R Z627 u69 69) u93 93),(R u29 Z1453 29),Z2570,Z3510⟩,⟨Z840,(R u65 Z1673 65),Z2770,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3929,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),(R u71 Z2003 71),(R u57 Z3116 57)⟩,⟨⟨Z421,Z4031,Z421,Z421⟩,Z1303,(R (R Z2381 u106 106) u112 112),Z3328⟩,⟨(R u70 Z677 70),(R u32 Z1497 32),(R u115 Z2639 115),Z3572⟩,⟨Z878,Z1705,(R u56 Z2809 56),Z3782⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3948,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u121 (R u107 Z2102 107) 121),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R Z496 u43 43),Z4061,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1349,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3380⟩,⟨(R u71 Z721 71),(R u32 Z1540 32),Z2713,Z3618⟩,⟨(R u115 Z931 115),(R (R Z1820 u44 44) u52 52),(R u56 Z2869 56),Z3833⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3978,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1174 32),(R u107 Z2209 107),Z3231⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4135,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1410,(R u121 (R u115 Z2525 115) 121),Z3441⟩,⟨Z792,(R Z1586 u93 93),Z2752,Z3663⟩,⟨Z992,Z1889,(R u57 Z2927 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3905,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1065 6),(R u7 Z1962 7),Z3096⟩,⟨⟨(R u1 Z376 1),Z4012,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1258 121),Z2318,Z3291⟩,⟨(R u6 Z644 6),(R u32 (R u29 Z1483 29) 32),(R Z2588 u122 122),Z3517⟩,⟨Z854,(R u65 Z1682 65),Z2785,Z3758⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,(R u70 Z1103 70),(R u56 Z2017 56),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u42 Z434 42),Z4039,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1318 u122 122),(R u48 Z2386 48),Z3337⟩,⟨(R u7 Z688 7),Z1526,(R (R u115 Z2645 115) u123 123),Z3578⟩,⟨Z886,Z1725,Z2820,Z3806⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3956 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),(R u121 Z2109 121),Z3198⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,Z1360,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3386⟩,⟨(R u71 Z729 71),(R u29 Z1546 29),Z2722,Z3642⟩,⟨(R u115 Z942 115),(R (R Z1825 u44 44) u52 52),(R u56 (R Z2882 u52 52) 56),Z3854⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3982,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1213 u96 96) u120 120),(R (R u107 Z2219 107) u123 123),(R Z3235 u64 64)⟩,⟨⟨Z577,Z4148,Z577,Z577⟩,Z1417,(R u121 Z2532 121),Z3456⟩,⟨(R u1 Z804 1),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u56 Z2756 56),Z3675⟩,⟨Z1001,(R Z1901 u69 69),(R u121 Z2940 121),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u29 Z1013 29),(R u6 Z1915 6),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z315,(R Z3991 u100 100),Z315,Z315⟩,(R u57 Z1225 57),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3245⟩,⟨⟨(R u29 Z590 29),Z4160,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u29 Z1431 29),Z2560,Z3495⟩,⟨(R u65 Z824 65),(R u1 Z1644 1),Z2761,Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),(R u7 Z1976 7),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z399 65),Z4017,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1292 u28 28) u58 58),Z2327,Z3318⟩,⟨(R u70 Z664 70),(R u29 Z1488 29),(R u115 Z2621 115),Z3540⟩,⟨Z866,Z1694,Z2797,Z3763⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3941,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1118 7),(R u56 (R u48 Z2028 48) 56),(R u121 Z3142 121)⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,Z1333,(R u107 Z2420 107),Z3353⟩,⟨(R u7 Z701 7),(R Z1533 u96 96),Z2688,Z3595⟩,⟨Z898,(R (R Z1745 u100 100) u106 106),(R u115 Z2845 115),Z3826⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3969,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R Z3207 u122 122)⟩,⟨⟨(R u107 Z516 107),(R Z4104 u100 100),(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1372 u123 123),(R u57 Z2505 57),Z3425⟩,⟨(R u48 Z746 48),Z1553,Z2727,Z3652⟩,⟨(R (R Z973 u28 28) u52 52),Z1866,(R u57 Z2920 57),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3897,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R Z1926 u46 46),Z3052⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4001,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1232 57),(R Z2299 u46 46),Z3252⟩,⟨⟨Z610,Z4167,Z610,Z610⟩,(R u29 Z1450 29),(R Z2566 u58 58),Z3505⟩,⟨(R u65 Z832 65),(R u1 Z1655 1),(R u56 Z2766 56),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),(R u71 Z1999 71),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z408 65),Z4027,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1296,(R (R Z2376 u106 106) u112 112),Z3323⟩,⟨(R u70 Z673 70),(R u32 Z1493 32),(R u115 Z2630 115),Z3568⟩,⟨Z873,Z1699,(R Z2805 u120 120),Z3776⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3945,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1126 7),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R Z1345 u28 28),(R u107 Z2427 107),Z3375⟩,⟨(R u71 Z714 71),(R u32 (R u29 Z1537 29) 32),Z2703,Z3615⟩,⟨(R Z924 u51 51),(R u115 Z1784 115),(R Z2856 u120 120),Z3830⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3975,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1168 32),(R u107 Z2203 107),Z3226⟩,⟨⟨Z538,(R Z4111 u100 100),Z538,Z538⟩,Z1404,(R u121 Z2519 121),Z3436⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1582 u93 93) u96 96),Z2749,Z3658⟩,⟨Z979,Z1880,(R u57 Z2924 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,(R u70 Z1949 70),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z368,Z4009,Z368,Z368⟩,(R u121 Z1251 121),Z2304,(R Z3260 u123 123)⟩,⟨Z633,(R u29 Z1454 29),Z2574,Z3512⟩,⟨Z845,(R u65 Z1675 65),Z2771,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),(R u71 Z2004 71),(R u57 Z3117 57)⟩,⟨⟨(R u42 Z425 42),Z4032,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1306,Z2382,Z3331⟩,⟨(R u70 Z679 70),Z1499,(R (R u115 Z2641 115) u123 123),Z3574⟩,⟨Z880,(R u42 Z1707 42),(R u56 Z2810 56),Z3783⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3949,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1132,(R u121 (R u107 Z2104 107) 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z500 u43 43),Z4062,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1353,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3382⟩,⟨(R u71 Z723 71),(R u32 Z1541 32),Z2716,Z3619⟩,⟨(R u115 Z933 115),(R Z1821 u44 44),(R u56 Z2875 56),Z3835⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3979,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u56 Z1176 56),(R u107 Z2211 107),(R Z3232 u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4137,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1411,(R u121 (R u115 Z2528 115) 121),Z3443⟩,⟨(R u1 Z795 1),(R u32 Z1595 32),Z2753,Z3670⟩,⟨Z998,Z1892,(R u57 Z2928 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3906,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),(R u7 Z1967 7),Z3097⟩,⟨⟨(R u1 Z377 1),Z4013,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1263 u93 93),Z2323,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨(R u6 Z647 6),(R u32 (R u29 Z1484 29) 32),(R Z2589 u122 122),Z3519⟩,⟨Z856,(R u65 Z1684 65),Z2786,Z3759⟩⟩,⟨⟨⟨Z161,Z3936,Z161,Z161⟩,Z1105,(R u56 (R u48 Z2019 48) 56),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u42 Z437 42),Z4041,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1319 u122 122),(R u48 Z2390 48),Z3339⟩,⟨(R u7 Z691 7),(R (R Z1528 u93 93) u96 96),(R (R u115 Z2646 115) u123 123),Z3579⟩,⟨Z889,(R (R Z1741 u100 100) u106 106),Z2821,Z3816⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3961,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),(R u42 Z2126 42),Z3199⟩,⟨⟨(R u107 Z507 107),Z4072,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1362,Z2488,Z3388⟩,⟨(R u71 Z730 71),(R u29 Z1547 29),Z2723,Z3644⟩,⟨Z945,Z1852,(R (R u56 Z2883 56) u64 64),Z3858⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3983,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1215 u96 96) u120 120),(R (R u107 Z2220 107) u123 123),(R Z3236 u64 64)⟩,⟨⟨Z578,Z4150,Z578,Z578⟩,Z1421,Z2541,Z3467⟩,⟨(R u1 Z806 1),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u56 Z2757 56),Z3677⟩,⟨Z1002,(R Z1902 u69 69),(R u121 Z2941 121),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
