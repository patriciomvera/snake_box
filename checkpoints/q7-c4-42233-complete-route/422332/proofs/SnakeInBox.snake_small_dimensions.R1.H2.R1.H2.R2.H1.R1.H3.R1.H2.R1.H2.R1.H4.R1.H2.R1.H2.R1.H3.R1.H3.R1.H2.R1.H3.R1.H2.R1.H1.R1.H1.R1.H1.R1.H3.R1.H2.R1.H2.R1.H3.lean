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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 2064456) (lf 155655) (lf 155655)) (lf 11879686309) (lf 17114587355) (lf 3260687)) (node (lf 270353) (lf 103916265447573) (lf 1925227) (lf 3195205)) (node (lf 120407194837147) (lf 8523341855) (lf 62129722499121) (lf 3441023)) (node (lf 125906229436579) (lf 1053955576194228418) (lf 141304224768189) (lf 11275477032))) (node (node (node (lf 303109) (lf 139653681234026) (lf 303109) (lf 303109)) (lf 91277957943850287122169894) (lf 7181459491) (lf 3195163)) (node (lf 10403094675) (lf 105015777091751) (lf 1639370194860933164) (lf 3539285)) (node (lf 4228112411) (lf 175926021685296) (lf 9445818463007429755056) (lf 12214255621)) (node (lf 11745435815) (lf 16040730831) (lf 14093884494345342271550) (lf 16644186232))) (node (node (lf 79790579942186610048679940) (lf 7583703081) (lf 1603336999258325028) (lf 3162411)) (node (lf 702645114753925252) (lf 101716973658265) (lf 9298240007368015970476) (lf 3539307)) (node (lf 270367) (lf 14161633475) (lf 1859763) (lf 17046683653)) (node (lf 101716168335525) (lf 1728707) (lf 141304359002361) (lf 98967321215016))) (node (node (lf 253969) (lf 417811) (lf 130857454813382) (lf 3408183)) (node (lf 6715326495144419672198) (lf 499757) (lf 17114734831) (lf 3424627)) (node (lf 12013854883) (lf 1630403) (lf 140754200363224) (lf 1785991)) (node (lf 129204361715875) (lf 122060287918230) (lf 3482023) (lf 136351522422836)))) (node (node (node (node (lf 1335429) (lf 16107913328) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 17114587295) (lf 3277077)) (node (lf 1319057) (lf 846777897163571348) (lf 109412288176133265261609002) (lf 3375433)) (node (lf 10805813403) (lf 69823216672815) (lf 13577312605488510795824) (lf 1105925)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 140754468946108) (lf 12215001142))) (node (node (node (lf 1351813) (lf 16913465464) (lf 1351813) (lf 1351813)) (lf 11745452199) (lf 15369789635) (lf 3178789)) (node (lf 12013723795) (lf 105015642742935) (lf 139104127639781) (lf 3473761)) (node (lf 10805829787) (lf 175925887369248) (lf 974899) (lf 1785861)) (node (lf 12282355879) (lf 14966972615) (lf 141304358887647) (lf 17046839422))) (node (node (lf 368657) (lf 797232803100295312) (lf 130307497681061) (lf 3440943)) (node (lf 30238650343447) (lf 833265998702641304) (lf 69826572574827) (lf 3285391)) (node (lf 1335331) (lf 6778560579) (lf 8121147447) (lf 1187975)) (node (lf 101716705222821) (lf 680005) (lf 141304291885304) (lf 125355600674856))) (node (node (lf 1302673) (lf 12282388643) (lf 130857051930790) (lf 3359035)) (node (lf 1261021641035644936) (lf 139100905971869) (lf 140203907735727) (lf 3408249)) (node (lf 29139809902627) (lf 1477220814650114056) (lf 2056315) (lf 15704580202)) (node (lf 3288703019) (lf 16711884953) (lf 3178761) (lf 14631223350)))) (node (node (node (node (lf 1597575) (lf 128658162139236) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 6376005665) (lf 3277079)) (node (lf 1543675923) (lf 1499191) (lf 9224435015574619766954) (lf 3490121)) (node (lf 12684894365) (lf 105015575691422) (lf 141303419363561) (lf 1089553)) (node (lf 30239321546787) (lf 6376005711) (lf 69827243663455) (lf 1786001))) (node (node (lf 319495) (lf 16040452263) (lf 1859747) (lf 3227943)) (node (lf 29138736029715) (lf 855785096552431766) (lf 139104396091621) (lf 3375461)) (node (lf 10671579287) (lf 6644342851) (lf 811091) (lf 15704342533)) (node (lf 22542605918217) (lf 5436465225) (lf 140204578824383) (lf 10201137176))) (node (node (lf 1679505) (lf 3691421747) (lf 1044961022799544484) (lf 3309873)) (node (lf 10268893331) (lf 11584834534455200006170) (lf 69826572574767) (lf 3408241)) (node (lf 2886000675) (lf 112163408068740) (lf 25233924214) (lf 11275395112)) (node (lf 8560118005452542083208) (lf 186922480205844) (lf 3162371) (lf 16912810024))) (node (node (lf 1433735) (lf 29140480991253) (lf 16712081641) (lf 3350935)) (node (lf 6789122479188201341064) (lf 516151) (lf 140203773485231) (lf 3506553)) (node (lf 55528357437477) (lf 181424653688898) (lf 17114833147) (lf 16644104312)) (node (lf 4094042157) (lf 1126021967331868826) (lf 3195149) (lf 136351656640566)))) (node (node (node (node (lf 873787397950718084) (lf 139653278580836) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468971) (lf 7181475939) (lf 3473689)) (node (lf 1812127763) (lf 11437512784544503480342) (lf 62129722712109) (lf 3391829)) (node (lf 2214846487) (lf 1144019320927797406) (lf 9445818464107210014896) (lf 11274616837)) (node (lf 10846928735012546469894) (lf 7449862223) (lf 14093884496544902529118) (lf 15704662122))) (node (node (lf 1368199) (lf 3288719401) (lf 59930162520101) (lf 3424553)) (node (lf 10182836929063844724740) (lf 136901614297269) (lf 139104396091565) (lf 3506533)) (node (lf 14966579351) (lf 14161584323) (lf 2056419) (lf 16643981317)) (node (lf 1333088032240467976) (lf 1728595) (lf 1153061709118554302) (lf 131951596797976))) (node (node (lf 1417373) (lf 450611) (lf 15637995687) (lf 3473717)) (node (lf 100615985488019) (lf 11585104750432842235930) (lf 13503584176538449985582) (lf 3506545)) (node (lf 11476967587) (lf 125358017388676) (lf 141303956185305) (lf 12214919222)) (node (lf 7181017131) (lf 14564253847) (lf 3227907) (lf 14631206964))) (node (node (lf 1695919) (lf 1387137825643986964) (lf 132506789388457) (lf 3473729)) (node (lf 7969822190145161560200) (lf 4228309039) (lf 1974385) (lf 3416479)) (node (lf 88255274378863047984037892) (lf 120410416439491) (lf 17114816731) (lf 17046757502)) (node (lf 7315365933) (lf 1826911) (lf 3326221) (lf 15301640264))))) (node (node (node (node (node (lf 286739) (lf 17046683720) (lf 286739) (lf 286739)) (lf 15906250925) (lf 14967070879) (lf 3293455)) (node (lf 401425) (lf 101716973625493) (lf 61030211084331) (lf 3162439)) (node (lf 120407060603027) (lf 8523341879) (lf 1657386792662171728) (lf 3473791)) (node (lf 99517413531813) (lf 14027432139) (lf 141304224653501) (lf 12080021521))) (node (node (node (lf 565253) (lf 136355548954736) (lf 565253) (lf 565253)) (lf 11879702695) (lf 13060772240729089523746) (lf 3244315)) (node (lf 12013707411) (lf 105015777091735) (lf 1639371844329701420) (lf 3318163)) (node (lf 6375596059) (lf 175926021685280) (lf 1007735) (lf 12214902838)) (node (lf 12282306727) (lf 13893198023) (lf 115457101795695841518534718) (lf 2064401))) (node (node (lf 79791760605864921497911300) (lf 91882494582086001678942224) (lf 13134568224772871192612) (lf 3195179)) (node (lf 810733704834072708) (lf 136901614280873) (lf 9298226494919463764140) (lf 3309933)) (node (lf 270361) (lf 8338874188302428700867) (lf 1728691) (lf 17046741118)) (node (lf 101716705222823) (lf 1728659) (lf 141304359002353) (lf 100066832859176))) (node (node (lf 385041) (lf 12282405043) (lf 130857454813350) (lf 3424567)) (node (lf 1253401) (lf 4094074925) (lf 16175194319) (lf 3539315)) (node (lf 12013887651) (lf 1695943) (lf 140754200363192) (lf 15301640199)) (node (lf 95669055742114) (lf 118761350283414) (lf 3514795) (lf 16912908340)))) (node (node (node (node (lf 1597573) (lf 16644784248) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 1144036915530023070) (lf 3162391)) (node (lf 1450129) (lf 828761849185206420) (lf 109412288176132714901618730) (lf 3408201)) (node (lf 10537361557) (lf 69823216672799) (lf 1657386792661942320) (lf 1089543)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 139105000063164) (lf 589841))) (node (node (node (lf 1613957) (lf 139654620758136) (lf 1613957) (lf 1613957)) (lf 12819226795) (lf 15369789603) (lf 3227941)) (node (lf 12013756563) (lf 855785096552530086) (lf 130307900350637) (lf 3490145)) (node (lf 10805829783) (lf 1597507) (lf 1007715) (lf 1785989)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 141304358887615) (lf 92369177608216))) (node (node (lf 147337511043076) (lf 1080961229026328720) (lf 128108474179749) (lf 3178801)) (node (lf 10256524826167014998022) (lf 1116994424628740264) (lf 62129856929871) (lf 3309935)) (node (lf 2617548835) (lf 6778593349) (lf 8523800631) (lf 10200743943)) (node (lf 6789194545579406164104) (lf 679957) (lf 141304291885296) (lf 128654135607336))) (node (node (lf 1433745) (lf 12282388627) (lf 16175145189) (lf 3391803)) (node (lf 1261025489527685128) (lf 103915929829532) (lf 17114718443) (lf 3424633)) (node (lf 55528088969251) (lf 1477224663142154248) (lf 8523833451) (lf 16107044871)) (node (lf 3020251173) (lf 16644776088) (lf 3211529) (lf 125356540198966)))) (node (node (node (node (lf 1335443) (lf 131956697071716) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 663585) (lf 3375385)) (node (lf 1812111379) (lf 11437512784544503578662) (lf 9224444022773874507946) (lf 3539273)) (node (lf 12684861589) (lf 139650796011694) (lf 141303419363505) (lf 1187973)) (node (lf 30239724216359) (lf 6375989323) (lf 69827243663423) (lf 15301640209))) (node (node (lf 581639) (lf 16040583343) (lf 15772442819) (lf 3309863)) (node (lf 1677893651) (lf 855784546461073558) (lf 132507057823949) (lf 3391845)) (node (lf 12819095707) (lf 6644359235) (lf 811059) (lf 15704563818)) (node (lf 26940786663433) (lf 7583965263) (lf 140204578693311) (lf 14630977560))) (node (node (lf 1286277) (lf 434227) (lf 1062975421309026468) (lf 3375413)) (node (lf 100615985504407) (lf 11585104751533025017898) (lf 69826438324303) (lf 3441009)) (node (lf 3422871587) (lf 1026932878448541828) (lf 25233924214) (lf 12080021511)) (node (lf 8560118009301034123400) (lf 14564352199) (lf 3187075) (lf 139649252048936))) (node (node (lf 1695879) (lf 33538661720085) (lf 16175145129) (lf 3375425)) (node (lf 7969714099905612644488) (lf 516143) (lf 17114718415) (lf 3539321)) (node (lf 55528894308389) (lf 120410416455883) (lf 16980599019) (lf 2064391)) (node (lf 7315267629) (lf 1126021967331803290) (lf 3244301) (lf 16912924726)))) (node (node (node (node (lf 1089541) (lf 131957099724906) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 6778806339) (lf 3490073)) (node (lf 5570224147) (lf 93696104730988573316399126) (lf 59930565189677) (lf 3424597)) (node (lf 4228128799) (lf 4228259873) (lf 8892402629997261095088) (lf 11275378728)) (node (lf 10846928735012479320070) (lf 14027448523) (lf 14093884496544902529086) (lf 16107044881))) (node (node (lf 1630343) (lf 7583703087) (lf 59930162274341) (lf 3457321)) (node (lf 99516071190675) (lf 101717107875993) (lf 139104127590605) (lf 3539301)) (node (lf 14966841503) (lf 15235326147) (lf 2056403) (lf 16644087928)) (node (lf 1333091880732508168) (lf 680003) (lf 1153061709118423230) (lf 136349643374616))) (node (node (lf 1679517) (lf 3691405347) (lf 16040878279) (lf 3506485)) (node (lf 10671546515) (lf 11585104751532353863706) (lf 16175194347) (lf 3539313)) (node (lf 12013838499) (lf 1630279) (lf 141303956185273) (lf 589831)) (node (lf 7181033515) (lf 14161600663) (lf 3350935) (lf 125356405981236))) (node (node (lf 927837191354318982) (lf 1387141674136010772) (lf 136904835899561) (lf 3506497)) (node (lf 1269787) (lf 4228309023) (lf 62129856946257) (lf 3359103)) (node (lf 88255274414894044026257412) (lf 129207314800843) (lf 16846250203) (lf 10200743953)) (node (lf 11611234469) (lf 8523604047) (lf 3162383) (lf 15704342600))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302606948) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 140202699612367) (lf 3326223)) (node (lf 663569) (lf 103915996881045) (lf 61030076801067) (lf 3227975)) (node (lf 120407194820755) (lf 8523341871) (lf 1657386792662171696) (lf 3506559)) (node (lf 125906229469349) (lf 13758980293) (lf 140754468946156) (lf 12080783412))) (node (node (node (lf 1122437) (lf 16913399920) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 1876195) (lf 3277083)) (node (lf 14161191059) (lf 101717107859607) (lf 132507057873125) (lf 3375457)) (node (lf 6375596055) (lf 1441185969645944864) (lf 974947) (lf 589829)) (node (lf 11745419427) (lf 14966972619) (lf 141304358985951) (lf 2064529))) (node (node (lf 684626317392527492) (lf 132503030849705) (lf 1603340847750348836) (lf 3260715)) (node (lf 1237015) (lf 136901614280857) (lf 9298240007367613317292) (lf 3342701)) (node (lf 88521290514576) (lf 1613893) (lf 137454121795762) (lf 1187847)) (node (lf 128105521160359) (lf 14698569923) (lf 141304358969585) (lf 11274879016))) (node (node (lf 647185) (lf 12148170915) (lf 127558517047462) (lf 3473719)) (node (lf 18143619768341) (lf 4094074925) (lf 16175194287) (lf 3252619)) (node (lf 8338730055520019054755) (lf 1477224663142154308) (lf 140754200232120) (lf 15301927012)) (node (lf 128654538801323) (lf 122060287819926) (lf 3547567) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 2064602) (lf 1204359) (lf 1204359)) (lf 3288719403) (lf 778321) (lf 3211543)) (node (lf 1712273) (lf 846776247694688404) (lf 9224444023324234498250) (lf 3424585)) (node (lf 12684861595) (lf 140200551833775) (lf 1657386792527724592) (lf 1106053)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 140754468831420) (lf 1187912))) (node (node (node (lf 73735) (lf 17047715966) (lf 73735) (lf 73735)) (lf 16040452267) (lf 1925347) (lf 3162407)) (node (lf 7748434236364146507923) (lf 855785096552530070) (lf 139104127639757) (lf 3514795)) (node (lf 12819112095) (lf 4765294659) (lf 1007699) (lf 15301640197)) (node (lf 1384489) (lf 16040845519) (lf 141304358756543) (lf 98966247473176))) (node (node (lf 1286289) (lf 1080961228892078224) (lf 1062977070778040516) (lf 3211569)) (node (lf 10256632915856606773254) (lf 1116994424628641944) (lf 62129856929839) (lf 3342703)) (node (lf 2885984291) (lf 11953940559313576148996) (lf 2039929) (lf 10201653272)) (node (lf 8560118009301034123428) (lf 5570600981) (lf 141304291852528) (lf 131952670539816))) (node (node (lf 1695889) (lf 819754100241744018) (lf 16712016101) (lf 3440955)) (node (lf 1261025489527668744) (lf 138551150084252) (lf 16040943823) (lf 3449251)) (node (lf 55528894275619) (lf 1477224663142137864) (lf 1040507) (lf 16107233392)) (node (lf 4094009387) (lf 1126021967331868874) (lf 3227913) (lf 128655075131446)))) (node (node (node (node (lf 1597587) (lf 136354743648356) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 193520355377184) (lf 3408153)) (node (lf 3422724115) (lf 11437512784544503578646) (lf 1941613) (lf 3195211)) (node (lf 1302559) (lf 139650796011678) (lf 141303419347177) (lf 10200743941)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 69826975096895) (lf 15302008932))) (node (node (lf 1122439) (lf 8781505959783715651750) (lf 15772442787) (lf 3375401)) (node (lf 3556941843) (lf 101717107974313) (lf 132507057823917) (lf 3424613)) (node (lf 14966579355) (lf 13356277955) (lf 679987) (lf 16107044869)) (node (lf 26940786647049) (lf 7583965257) (lf 140203773386943) (lf 125354526933016))) (node (node (lf 1417349) (lf 3557187619) (lf 15638225095) (lf 3391797)) (node (lf 10671562903) (lf 11585104751533025017882) (lf 69826438324271) (lf 3457393)) (node (lf 87650737709102135901454371) (lf 125357547602052) (lf 25233924214) (lf 12080701492)) (node (lf 8560118009301034107016) (lf 14967054535) (lf 3195139) (lf 100067638165556))) (node (node (lf 1433759) (lf 1387141674136125476) (lf 16712016041) (lf 3408193)) (node (lf 7969822186296669536392) (lf 516127) (lf 17114718383) (lf 3187075)) (node (lf 55528894341157) (lf 120410282221763) (lf 16980599003) (lf 2064519)) (node (lf 4094009381) (lf 1126020317460381850) (lf 3260685) (lf 139650191573046)))) (node (node (node (node (lf 73733) (lf 136355146301546) (lf 73733) (lf 73733)) (lf 7449468967) (lf 6778806307) (lf 3522841)) (node (lf 5570256915) (lf 105015777091763) (lf 62129722662957) (lf 3473749)) (node (lf 6375612447) (lf 4094042145) (lf 9445818464107209818288) (lf 12080021509)) (node (lf 100616656707747) (lf 14027448519) (lf 14093884496544902398014) (lf 16107315312))) (node (node (lf 1122313) (lf 3288703017) (lf 1603340847750594628) (lf 3506473)) (node (lf 99516339626131) (lf 136901614297257) (lf 139104127590573) (lf 3391851)) (node (lf 8191210140627843104918) (lf 13624729795) (lf 2056371) (lf 2064389)) (node (lf 1333091880732491784) (lf 679955) (lf 1153061708313116862) (lf 16912678936))) (node (node (lf 1679533) (lf 3691405331) (lf 15235342503) (lf 3522869)) (node (lf 12282159251) (lf 1548349) (lf 140203907735787) (lf 3359091)) (node (lf 15235063971) (lf 1468216364241534982) (lf 141303956054201) (lf 1105992)) (node (lf 7181000739) (lf 14966907031) (lf 3416479) (lf 128654940913716))) (node (node (lf 1187857) (lf 103916265447603) (lf 136905372803241) (lf 3522881)) (node (lf 155033153003538) (lf 8523341879) (lf 62129856946225) (lf 3383707)) (node (lf 99517145063587) (lf 129207314768067) (lf 1144052860663447770) (lf 10201735192)) (node (lf 12684992683) (lf 8523603999) (lf 3211535) (lf 16107044936))))) (node (node (node (node (node (lf 1204357) (lf 15705260138) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 17114587343) (lf 3227925)) (node (lf 1187977) (lf 846777897163571364) (lf 109412288176133265261609034) (lf 3342663)) (node (lf 86871888846994) (lf 8523341855) (lf 13577312605488510795824) (lf 3539327)) (node (lf 125906229502117) (lf 15906480331) (lf 1153060609606910140) (lf 12214255633))) (node (node (node (lf 1220741) (lf 139654083887216) (lf 1220741) (lf 1220741)) (lf 16040468655) (lf 15772459235) (lf 3457315)) (node (lf 10403111059) (lf 105015642841239) (lf 139104396091627) (lf 3440993)) (node (lf 6375858207) (lf 175926021586976) (lf 974931) (lf 1089608)) (node (lf 12282290339) (lf 16040714443) (lf 141304358985919) (lf 17046683665))) (node (node (lf 756683911430455428) (lf 132503030833321) (lf 128108474425541) (lf 3309867)) (node (lf 30238247673875) (lf 136901614182553) (lf 1957999) (lf 3211631)) (node (lf 88521156264080) (lf 55530236715075) (lf 8523817079) (lf 1105937)) (node (lf 128104447402121) (lf 14698569875) (lf 141304224751857) (lf 14631108648))) (node (node (lf 9961593105864873607174) (lf 12148170899) (lf 130857454583974) (lf 3522871)) (node (lf 1261025489527685140) (lf 139100905971885) (lf 140203907735759) (lf 3375481)) (node (lf 1351717) (lf 12101424440460528091144) (lf 136904768684216) (lf 15704342535)) (node (lf 1417261) (lf 122059885166742) (lf 3383707) (lf 12214403126)))) (node (node (node (node (lf 1335431) (lf 17047437438) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 778273) (lf 3227927)) (node (lf 1204243) (lf 846777897163456660) (lf 9224444023324234498218) (lf 3457353)) (node (lf 10805813397) (lf 140200551833759) (lf 141303419363565) (lf 1187845)) (node (lf 1368103) (lf 5436465223) (lf 2089087) (lf 1785873))) (node (node (lf 188423) (lf 12819226791) (lf 1859779) (lf 3211559)) (node (lf 1220629) (lf 828762948696850582) (lf 139104127639725) (lf 3309923)) (node (lf 14966595743) (lf 5033730115) (lf 1007667) (lf 15301910628)) (node (lf 26940786663461) (lf 1712209) (lf 140204578824415) (lf 100065759117336))) (node (node (lf 1417361) (lf 1466419) (lf 1062977070778040484) (lf 3260721)) (node (lf 100615582834835) (lf 1116994424494424216) (lf 69826572574799) (lf 3375473)) (node (lf 6644080675) (lf 125907840311491) (lf 25233924214) (lf 11274616839)) (node (lf 8560081976655523119240) (lf 565269) (lf 141304157634800) (lf 136350717116456))) (node (node (lf 1302663) (lf 1482805) (lf 15638241449) (lf 3522875)) (node (lf 119307280490633) (lf 1564735) (lf 16040943791) (lf 3473785)) (node (lf 29140078370853) (lf 1663051) (lf 1007723) (lf 16643981319)) (node (lf 3288703013) (lf 999919527894007962) (lf 3178765) (lf 131953610063926)))) (node (node (node (node (lf 1597603) (lf 16913301604) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 1859683) (lf 3424537)) (node (lf 5570207763) (lf 11437512780695877238806) (lf 62129722712165) (lf 3342667)) (node (lf 2214846491) (lf 139650795946142) (lf 9445818464107210014928) (lf 10201636888)) (node (lf 10846892702916925472774) (lf 7449731143) (lf 69826438225983) (lf 15704342545))) (node (node (lf 1237127) (lf 1450033) (lf 1876069) (lf 3408169)) (node (lf 3556974613) (lf 101717107974297) (lf 139104396091597) (lf 3457381)) (node (lf 12819095703) (lf 13624713411) (lf 13651140118577370775602) (lf 16107217008)) (node (lf 1333091880732508196) (lf 114912791199888) (lf 1153061709118554334) (lf 128653061865496))) (node (node (lf 1679493) (lf 3557187603) (lf 16040927431) (lf 3424565)) (node (lf 12282175639) (lf 11585104751533024952346) (lf 13503521126143666798638) (lf 3482023)) (node (lf 11208532131) (lf 1026932878448541828) (lf 3080313) (lf 12214255623)) (node (lf 1400875) (lf 14967054487) (lf 3219847) (lf 12080185396))) (node (node (lf 1695903) (lf 1387141674136125460) (lf 136905372803301) (lf 3440961)) (node (lf 7969822190145161576584) (lf 1040447) (lf 9372026984762365821102) (lf 3219847)) (node (lf 88253503491431971867082756) (lf 129207314784459) (lf 17114816747) (lf 17046683655)) (node (lf 7315234853) (lf 9224371956382669815962) (lf 3293453) (lf 1785928)))) (node (node (node (node (lf 172037) (lf 16913350762) (lf 172037) (lf 172037)) (lf 7449600047) (lf 7181459523) (lf 3162395)) (node (lf 10134659219) (lf 101717107957927) (lf 1639371844329750572) (lf 3490133)) (node (lf 2080595991) (lf 1441185969645944864) (lf 9445818464106941382832) (lf 12080685108)) (node (lf 11342766243) (lf 14966989007) (lf 14093884496544365527102) (lf 16643981329))) (node (node (lf 40134926082057) (lf 7583703085) (lf 1603340847750594596) (lf 3522857)) (node (lf 99516339658901) (lf 136901614297241) (lf 8855504637150434525356) (lf 3441003)) (node (lf 1318945) (lf 15235342531) (lf 1859795) (lf 2064517)) (node (lf 97318121824421) (lf 1794259) (lf 1148555359906676926) (lf 139648178307096))) (node (node (lf 918828892453732484) (lf 417827) (lf 16040648871) (lf 3359031)) (node (lf 12282224791) (lf 499765) (lf 132507192090799) (lf 3391859)) (node (lf 11476983971) (lf 13893165251) (lf 136904835801273) (lf 1785863)) (node (lf 10994736874783114616866) (lf 122060287918278) (lf 3449251) (lf 131953475846196))) (node (node (lf 139273) (lf 103915996995749) (lf 1117024664621449384) (lf 3547567)) (node (lf 87421711769747) (lf 8523341871) (lf 62129856716849) (lf 3408255)) (node (lf 125905424130211) (lf 981897982156300482) (lf 141304224768237) (lf 11274616849)) (node (lf 15906218155) (lf 14967070927) (lf 3244303) (lf 16643981384))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df43c287450e1e01f42ab86eb0de2177c2f186770c36261c16e8985059a02cc0a1829100960c8c19485ef05ea06d42e980eb0c1603324c3c28d04c60b324c1c4950b151a6632f878112fa1e840b9878502d605c434c81670e8a1c3c03e89830efa1e341a58987015e262e1e8898987760ef442349878112021c078828b018a035c12787890a920bc42aa88430529260e32f878112fa260c3d0498585ba26124c1c0e302e61e140b5817102ce260c16e898512ff1d2438980af12fe0a2c195826504ce00624c2c1430aae1bac37885df0bc619dc30d8329036a03b24c1c04d0e260a1c1478267018125f63598799083225ec21e8495092e1e944be879c930311c42e3856292ab02340458495092e25524bfc7450e1e01f4059884692fb023404585c708e214824bbc2dd050d25ce2e085848cbf059c3cc84190116021c32f87a108ea073c0ea818f0346157416187890f0a09444b9879d092e25dc4bdc34b0f1925de359843c92e71e6421b808d011621d428f87a9098e15ac2a582fd118f0a4c33185df0e02166a32fc6b302ce1e64045808712e625dc0e7818f03461e6421b86b312ee25e43ce88750f521e242a485530dce179c32f88c692f3106424b843c92ef1064239843d092e1e724b9c6b312e61e624bac0050c5e175637b85d492e7106421d897192b61e32425c84b00cd21d6046808b00a2013c27088750987130c28d496f83ea07bc194496d84a20a524b5c371091525a60a082fb064d259e16f832292cb094c4b1c2df04e921d6046808b0b8621d24b0c49712b5257e178829292bb17bc025495987f225624adc34b087925661f6879092af02dc451843c8ba3174c2e849558a421e724a9c0b704ed19a603384d70c061a8c365409d8dba19a416a8537013a03f24a6c52502e625344a8c899087d253e17b859e929b14a405b817304f10d5e19b838506ad252e0d181d292930e2c1c4844c928f13940d28462925b0d8c496494582020fba4a1c3c106c2250423083e709ca138c06f807a9283005c1b0846108ca13940d5493f89ca147a49ec42508a124ee01f80ec927315d44054937877e0fb249ac4e108c124ce2a3854e923b24741e84931818a23aa454c8a90e4124be0ce82ae8d1f1b5c347492d89c61182495c495089924a6263892791561662492c6e70aa1248e0c784689243069c157491d923a155a48fc213064d247644f86e89237105c0c7846292330b142b2469f8cb6178c34f83d0922f0b142b14915885a1182489c3e90ac924461f485668c0b152c302490f884e1512486c2790cab1954485c5dd11d31ba42ab48a98042007c2a4825111510d9e1b388e90e711816181859c8bb7019c2ed86049213168427fc32709fe1052483c3b50829241613288df88621512466c8df06d922b6209836c86cf0d9c46682ef120a1d0439e87290ae222b2482c36705ee233600f801d028603b430b85df0cee0c8c16e88cd0e791c962bd854486cf0314011801f003a1c940a180ed0c2e18642ef85e10d4e1a3c39e87290b8e0efc39a83b5082a0d9c1fc835b07cd240e12081bc92030ae42b348ff828603b247ec4b300bd23ee37981b90c7f179431f46398dda18e247cc8910d6123de117831691eb11d444e48f387f6168225cc4b7097123c646e863691df101c476c4f30b6d23a60a188e891d7068c45348e9803e0074076861b0bc61bc42ab48e7845e01ea472c4710ac1238e33a88e18df21952462c8c50ca5237e34588dd8df21aca25cc4b900bd18d6420863491b71bc446cc6ad0c35235e2ef86ea91ab1bd430f48d38dd61bb433b48d18bbe1bac2a848cf8b3a0e642cd48cd8e52232e2ba85889193152c463c2fd1165188629d83e08bfb1bdc31045d780ce17f42eb862101f9224e2a988930b3923162f386fb0b39230e13182b9055918ee2f0863a897b12f402f48c189c216e245fc36107cd22f6212846d08c122ee4488652917311b42b348b78aea0fc245ac3f907c122ce12c82929113222431d48b188060f9a457c4c708c519762f2865c915b10042dd48ab9126154a454c5550dd21be432a8278914f098c15a82ae914b178c34f48a387a21adc36b869c91431a7c356865a913f1be434c489d8586159a44dc279088222664288658912f15c42c3489590f60da2449c6e711231bf437d488f888221542aa488d8dd61bb4369488b88020f9a444c6d70ddd221e1358269003118c63728630910b179c334488384a62206010801f04f121fe348863c90fb11b42b046918bc61a4243dc68f0bc221e6377855690ef12a42b985868d0b1b94342487589c2147a439c55510a7214c32a487184c60ae4157486f8c4a1916364864490db0d2c220486b88a2113c1c684b500bd21a6228844f071a0d4242fc3ab10bd219e27a83ab00f5122620c8497091121960cf847508c9218e26d849290c3151c2cd485f846601ea42ec5c50b6d216e218801890b30e1c2c2485789ce170c2db48558d66214e37c86e8907320e400248518bc21ada427c42d0a8921160028175108921360b38164909717f42f8c04b0bae17c2424c5d3016a17462e88004908f0014422c04b0ba21bd42f748438dce210637e865e907f12bc256805e907b1504417483b8a960c0c2cd483980ce175437b85fc906f17f4033483581f602bc056483386760cdc246483181ae0f8a417c1a308c9) (q (ReplayFast.packedGroup 6 0x287a4a3c431128d219e01d8866819700bc0654863885a218a121c083048520ee2b6883a82f700840bd4177804205da0bcc02102f1033601780cc832f00c40cb4195806206520ccc0310331066e018819a86bb00cc1ae434d80460d3242bc57110ad21962188864808300740204043803a010a05cc01f017126fe2bb884e871702341c5499d87d226fa26ec5c309b90d5623a899c808f00ac1aa4035806a011a1dbc08d076d030601380c08187009c061424981160922126c08b0499051e0448146808b00d4022485f8076217a070c03701c106ae01c81aa86a300ac1a8424b8116092a0a2c08902890d4e015835286b300ac1ac418d805206320c5c02903150626014818894070e14501435780560d5a522c47b0acd290e299825b02ee10fa520c36308d128fe367859a874314641d08520947b0dec21684ed091928ee216846894730efc1ef4a37831e0d6c23246578dda195a35ec6f90d7917ee2fd8066946b087c10e829294670c2c518c3fd0b3917de02586a30bed28be2f585d58baa0012516c211041e0a4a340c6f70d0128ae263835b08c128a611b818f03a5289e20085be91fb0efc2a244b5896a23f2341c6f50d0528962bd848e9447068c1554a2184b20c0c16a4a1f834e0aca50ec05b00b212fa18ac3ed0412043442c805e86270c5403a8312932710c44c94a1b8286039a50cc05b00ba0baa50bc13b062d2856145828702260302434c869142700ac228438b87160eda508c25912bd283e23e89988dbf1b7c29b4a0d86961fda505c17f089d281e5058a070ae2171427089dd11ca11c42dc840907aa119c473c03911cd282e2b8840710ad28261df83f0940f13844d94a05826e0f9a4edc015002e276a1a0c3f107e60d041c045fb8dea17ea501c33707012806129827493ff17044e949fd892a27ee120850c8d371bb434d46b58dda1ad230bc6ed0c2d27e6181829493ef050c12083268d1b1bb434646678cfe199a4fac56b0b3527ce26489f1885a1e624f7c069009a27b60558106910f1c4c3a4888693d70b7c49249e98a9a0faa4f3c42513c5279600a836101c20f9a4f1c2630a89278612c85d293bf13ac2db49dd8b8613844e949db84da15124ecc6d50cf1275e0cf846293ab11b423149d38ae216da4e8c7030a161b5636b86d4939f109422649cd876a0d924e5c5031393177c36949c7884a06142378450938b0bdc2cd49c3892e26322ffc5ff00cd255e235844c8df712c44ab46ad89c216da355c6ad0d551b3e37d86fd0d9d270623685cb0ac126fe044808701ae1bae15f80f68bbf177c3758556937b094413a49b985de26e428249bb85de26e626385b8936f10942a249b587d224624a6c08d0116151c2a587a10f12171c23885610ac614844ce83e90572125425887810efa1e144a687949367023404585c7136311c428f49af915625562b58954935b02dc13c49ab85fa181414987010cc71bb4331492582e609d444c886c8bcf24942f386fb134d26a6216848c934f0bdc2ce49a5809e1c4c0ad818890b71d24389842f10b5268e12081ba814b013438980a5018526862bb858489bb023404584dd094e14722f0c4970bc21e724cfc2410a0926760458087057a252a4aac4c90b311ade1e381068d670af415745e192aa17762e387a4816702cc3be83e90f421e6404e80af08321e341a5886d0d661adc2ee85e10dd21a741e885270a9d266e16e858a93330b0c2b149978a7226560d384689327069c23249918df6179c358843e931f154c37485dd0d6610fa4c6c419087d25ee1c083f692af15c42e1858692170bdc33ec1430645186e2b885c30b0918562b885848bdf242c35940b381c601b4028804d0e26030400a80a501420e043c880b30f4917962f2867c813b02742ee86150cc219d42f787a10c3625ec0b389570f0205cc3c2898d015e0fa43c6877d028624ea4c6c1670112021c145828f049e098c16e878905e20a5414980c5035e03c418f81430ef925ee30d85ef0f4202742ee868b0cea198430a81670abe26343c282c305720b143c087890efa0bc412c8293031e06bc0d8897b0f1a0da40a1835b063e03b423282dd015e1504146498d8abe059c045808702e61e0415e81cf0f12063c128895e930f0ed43c6497f84b20a524abc08b010e11d40ea461b8bde1e8404e85dd0da2059c3cc84190c361e7424b897f12ae1e0432f878c930b0ae4131828692af149c045808703aa0b0c16387850efa25ec4ab497f892e25f63c6865f12e311d43c04699876a140a32fc2410c3f0ed4286461b8bde1e8404e85dd0c2a059c1f4878d0efa050c30d847d0abe1e040b9817102d600fc3c2897f01d9186e2f787a1086e0fa43be81430f1a02742ee861502ce186c3c4861f0f0205cc0b8816b007e1e1407682b912fd187e0458087057a075230dc54b10ea1ea22f7c90b0139178e04580870346072a2e9c2f1052902ce2ba83f4813b197c3c0897d0f4205cc3c281710d661e6420c870f00fa1a6405982b712e21e2424a84970aae15243d2879d0dce179c37d8791009615d42f7858b0b0a174c16e85c30c3e1ea42b7825905e218141fe809c81671e94359865f0f0205cc0b8816b0d321e143cc804d0e2602cc14080c1011e1d14387807d0bc6182e1a488468bc7106421e84950b160b362ba8790816725f43d0865f0f02059c0b981710d32) (ReplayFast.packedGroup 6 0x2af655e81730aea269c1fc8ad515862b3256ac04d009e2b26175858895871ccc561486f81fa21bc0ef4abd95920c1c55e47338e5e12a4258873309921cda567c81309922042564cac907f62b3a565cacb138a1c04569c65712c92b2e56589c495a311b43974acb95722b2c1fd83fd159f0bdc0b98acd0e0e179416f8323064202041208a590ec612c43b54acd8aea1612565c5990e0e1794565830715752b2e55c859915931c0437f86270e0e179432b82531102198c17b82df118a19f41908a0104ee0b541698241047208f40d78169016a03f445986230c4a19140ef8ac7000a1d5c3a587630ed60afc23b8562958f0eec20f860095731e0438d8ab9158b0fe4561c3bf06292b0605b867d11c609da55cc2f70b3a0b8e38385e50dfe189c380865705be0bdc38c877f14022aec1718ab8957f0bdc55c859c957b1c1c2f28abb85be050419142e385c6094c0f582f705a52ae638086570dfe189c12982f705be0b5413b8093156f03f455ac5d90c49296638385e50dfe189c380865704a60bdc16f82d505a609dc190809301fa083452c4ab38022003401c4ab18bfa190c0ef82d9012603f2557c03f06d92ab6212846b089d2aae1b08468955305cc4398a00954b05cc2224aa38432175a18ac5750b12161418a83f094cb0e94501434d869a1f62452c4db08c1226e264883a869b0d344074681848211c4413434d94c61f1c1a685e707fa0fec394875f0f1e203434088050aa61ba437388e111222aa441b85f10d37094c53e46818aa61ba447088dd0a9a094c0b98a65079b09e429883cd08810d364068a630d362a8c1fe83fb0e521d7c3c7880b1136201455488370bf61a0455387b3154a02dc129840f12ba0b8c0b7827b0ca6196c2fc88a511b20f4449d833106992a961298aa495530c142cd84d514ea201a552c78f0ebe1ca420783cb14b62a943d98aa787d221f2552c2790cb61fdc46c893a94b705a40b789889137226c0b9878f0ebe1ca42078a5b05ee19d44b3489b84a614c40b983cb0792226a44cc89904f12a8e53189a68d37202c380869b1546201423686170ac20fa43d987f7016e103c49d4aa38e02195c39f469b918a20143c7875f0e521c0432b869b04a621f41f487b3016e09e40b3816902de257454f83d1068a2a86236893c953f0eec1de85d0953b23943eb87df04821cac54dc2dd0b0e125430f460f8bfe183c066449f893e012c362432d865a0d7254cc497152f0ed42648502952b09042854a93807e2a460a180ea951f1c2439587bf057e1fd2546c6e91517238439f4a8981ae0f82543c2df04ed2a160b38964950711442268207031125264a483b695031f3c536882294ff035c1564a7d85c605bc13a4a7b837a06ec0a5819a94f309043844a7790360ed43fd4a758ae629ce254858494e30d140b3893c94df17943834a6d84820c821cec39d076d29ae238856294d30afc2b24a67876a0daa3c8c79100220034007869494cb1ca43af878f0f8e202c0b9855314b61ba2531c56d101d298630785fe94bf181432486fe94bb12542c24a5b84a6238432482791402106c20e80b505c6211a462c2f7118a1cfa52cc5fd106d1cfe16f873e94af15b44d34a55880e10240084a538766212a528c03f0379293e116823102c929360d2846883ff01e41d2849303fe078a525c3a9074a0d0a521c03b006e0f8a509c6050fde25543f649e5826a041a4a1c0b30f29250620c843c8ef300a450947758052009c1454771886a1db613285448ed310bc230476585120a3c132818a806b021c01a4665806a03e20aac259083206440b581dd052e05543324761800e0024136475d81ba0ab23acc47f08c51d5602d81068ea300a4013828e8e9b00ec01c84688e9312340ff84c48e8f0a2c144820503151cfe129817304e91cae17883208e271f9c134826b0db91c361be834283ff12340ff84928e13050c19446fd84a2290a37cc42f12851bde21789408deb0f044f240198e6e0062376c7230dd91b9639f86e48dc71cec37146e18e861b8236fc7330dbd1b7639386dc8daf1c7c36b46c98e2e1b22357c72f0d5d1a8e38d86a28d2b1cac34a407b8e2601ea33fc7130cfd19c638886708cdf006c3374035804a00d2022c0250089010603f8040808701fc0214041805a0102021c02d008501ee386807a8023004403d400f801e01ea006c00d00f500663b680188ddb1d6400c46e58eea0062371c77100311b863bc80188dbf1da400c46dd8eba006236bc75500311b263a680188d5f1d9400c46a38ea2006234ac761003119fe3a480188ce31d1c00c407180e20062037c06f003100ee01d8018807300e400c466f8e120062039c073003100de01b8018809719c402540678d46019a2fac6c90be9176636485d88c9f1b2432740058dca0012315c6e50c55183e372860e8c0f1b9430345ed8dca17b2335c6f70d29190e37b86428c831bd4320462d8dea18b2300c6ed0c01192637c86de8c4f1be433545f98dfa17e230ec67f0cdd180e33f861c82ab1b5c0aa45378dc614da300c6e10a6d17e636e853688471abc21142218c9208820aac62702a9019e30180668beb1804033404b8bf2012a2f9c5f3009517662fa804a800b176400249ab8a9626aa4a1c011128529262ba8936928300444a049e580222792519c54b1465291e2b6894e934317044d04a1f84d2))) (q (ReplayFast.packedGroup 6 0x195c5008abb03d62afa171c0010ada094c10e82e30ee61e8c2e582f705be2be43de88c507fa0fec4068ac7077e2bc41f487f314b220ec5928a72918b0bdc57c87bd05be15b4462859d102e1c0438384770cae198c2f28a01064206bc45987f3057e2442558c03f06590b8e2b682530b8e0b8c40482f705be090419086770cea19cc32b8627112209dc500869b05aa16742cd88cf02d2048c26884c90ebe1e3c558883685c72bec59387010dfe1c1c31385e5163a0b8a594c13f0dd7035c1f480f68c47035c1f486ea85c7195c2b682530ed61cd417b82df15760c8413b8a0105aa0b4c34d8239012605a431182e2964f15b41298b2714ae0ff417b82df0482166c19084d1099219dc33a86570c4e1a6c13b8a0105aa0b4c049816910dd2c9e2b682530ed61e6c3dc82f705be16742cd88cf07f20efc1a683e90fde29cc4708b258c4e05ba591c3b50a152b662368ad8964319dc5884b1f8aea0fb258ec2f715e70b7c536464595e60fb2000c00111561f3c2b6864496370d843714b19878e09ac2a24b1788d61094258844e962b207420c881496271794588c2f7161f0b7c33e4b0d84d210d42a24b0b85ba260a196c36b065a2aba583c03f06d12c0e09a80ac95e704d41fa4aa38c4e19d2533c033005a299c3ad416f84a609dc16a82d3016a048c551400180021d7c3c787c710160bdc0b740018ada00044d34acb8952162a000c25307f200043e887cf0aea0efc1f880fb0e9e1c643bf83fb07fa15b417b859b11062344336488385b60b540f682191095000657d840d07f2094c000888300fe1e7c3c3855306060efc37786e70d1e210414a80c51615220e1fd83fd0ada2b2c1fd825310e6154c37486e711c2210444185f116060c0c3ab8af28003103420783f9160e154c00086ef00fe1dec34783bf01ae2c2e1f38b0986b60dac3c54b078ada094c4148575077e0fc407d82f705be0b544428673064500061fe856d04a621cc2a986e911c2189c441895d11aa0bdc0b7800101fa2c1616f82d495971fc4181883b05be2b2a581c16f005e00c414d875682df154c37488e10ada05ba580c0b70dd223845434aff885a2bf6254845295f70bdc57cc2530d012bde1f583e095eb0efc5444af3860e0c1441b49f984b227e216bc2d305ae098407e4af187f20d32577c785001a004400786d695db047c04c80fc95d7195c3364ae980220034573c00f0d452b9600786e295c7189c16a43678762105200ec01f003a0d9c074438387060eda561c0d701e92a761b6878a90e721cc34d4485890a077a1a6c3bf07d22a22171c25304ee02d407e421d869a0b8c3f287e30f8208743f082f70aea15b4561859d0e061c1c36a85e5153a1eb40a18abd06452b1620c87dc953b296c1f48a9d0fa92b0e3c2871f158908762b687e30f061d4c38e87c105ee2b0c2a786e90dde1b9c379863b0d1e210444885e50b3616741cc83f907fa0efc3658171109608e410e8327116610443ea8ae102861eb2570c0d70fae0f9c4bdc34b06b60d92365c7830ea61c74198883700ce1b2c4bd87d695bf0d2c1b44ac38aea1e142a986e71122166c2ce83f915861612534c41d08361752171c253069a0b8c4168a690f7a0bdc3404add87760ef42ea40cd8132033232dc65b11b2196434780b7007e0d2c456893a95b7109c2274ad9884a22f4569c36110d12b360af81e294d315b43e8825314d220a417b8ac70e7e2a9c40b4ac78ca62384448859d07f20efc1f483e114e6035c3f94a738cc21bfc14a859d116b031445a4a698ada1e8c3b985530dd2238417b816f82de2592171c34d05c615b42b788210fa614ac16f82530aea200c4928a7310310cce1a8845285c70b8c1298a6906661efc340c2df15810cce3e9833310560b7c55383e90ac220642b2873f11c219d43408a8e956b0bc43fa4a698fa60ccc415825305be0bc43fa8a5b0f7e02dc0a182770cb6236449d880294b70fa453443338f4e1d0412985530dd21bcc47086270bca1a6c16f8277016a2ad41998abb01fa0b52199c5530dd2238412987a70eee1d0416f8277016a25940b4869b0dde1a3c17982f51096200c1d88a5b12ba19242e883cf06660d9255cc26904d61b82554c3bf1502069c1f383ff15652a060d38363156525ee1a588dd10da111420c85f1093a135a211c07f010606f2198c213043a06da0b7c5530dce22442ce83fb07fa166c3748627113e05bc0b481730042094c2f88a5b0bee20dc32484d50432108c19882d304e60f42171cab905c62b1c1fd83fd07f219142ba825305ee0b7c2cd8ac1159a2b4c554873f0f762b2c3f8865311c20efc06b88850cea0f9c16a8a8106c20d8c07d84a7096e25ea569c57515aa2b0a565c2530ede1e7c56586531082221414a8a6101320b52565c25304ee02d43b7879f14c22b2c3304a61852a28d453080ca9597189c16a8aa305a52b1e32289a6957b0b742c446458e02195c34d825311021c1c2f286ff0c4e235c17b82df15760c8416a82d3140209dc11c814d016a153c07e876f0c47188c31280050c8a2b1c0ef42e384a61dfc3a787cf05ee0b7c17185530b36167437483fd07f62384313827705aa0b4c05a8aa2933b1e244ce877c93df0fc44f7854495732ae45658abd0aea094c56c83f90b2e2b4c336858905ba0b5407d8a0895b32ae455e8ad30e02269a56bc34b0889) (q (ReplayFast.packedGroup 6 0x19d433986630d1a189c448829505aa20ec4678a330bce026453085ff0d0a1c9c1da8ab08db30ccc38f82630e4615040058009000e0b1416186c90d460bc436c855f0e4e1de4397834b116a006412083b50b022abc55ec6910cf522d636c87270a82157c3bc872f0696002c004800706661c7c16186a3058a1b2401f855d04c61c8c02a8057125a0edc45a835b06d21a244488abd0a3e118c1118248957b131c270883b0e8522d62a0873388c2119427281aa8db31b645a5800b000e0024199871f058a1b240a186d90ab6098c39182f105861a8c12083270cee21f4346872f0e4e0ed41a58aae8db315043bc872f0ac20ccc38f82630e460bc40058009000e0b0c35182c50d921b642e386e48db3002c0048007003209043938581076a161e01f834b0cee1a341b643338b0e0ccc38b83e90256156c36c87268257014c013802502551b66003800900161b942c385c700320ed4199871707d217043a1824f0a821c4438587790ace1cbc16382bf0d461c8c0b982410a960bf436c80b50e6609d417288b50d621aec46e88410bca1b4414a83270a1604642678a60916b05cc388870b00362d144364899883610742e847338a96093c2a1865911c22144539852b10d91b660b9824f11322b42199c0070012002c3728587028602dc2e087430b8e00642a0802b00ae00a439383b5157a1cbc1998451092a1ccc2ac8503116a1b6255ec24f000e002400586e50b0e171c05b8727157a15742ac8b4f0d46196e0b9865b04f12d3e02a802500522d360e881d50446092a55ec0070012002c3728587016e050c2e380190e4e0ed42e08743116a19ec58848b58a86236435580e7116a10522c3c5870ac2002c003800907d21b242b185410ef21cbc05b86e5157a2b4438d826f057a09b2568c727049e1a7e0b9869e8b0f161c568469f869621b413c85310d3d161e2c38b4b88e21cda2c3c4750b0d2af629e824f0d76197455e827696930fa454dc2c70ac9161e39380070012002c372853d049e1a8c0b982410b0e1aec46e865d0da22a6c13a4587869609bc29e805500a62a9424a82eb0b0d2b0e013802515852d1e29883d0968b106c20e88468e5709043954b438cee0c82095c0f901ea04ac0a24b41894e123259fc2410d452cf629e8543028a04a409783f0966f1d8413e8b36967704cc1884b37966e002c00480071673100434a4b378b82158c2a1857113fe16ec1198311026e115c1f34b35825a16ea097c12f02892cce0a280f0931b05d44c64b3185ce0ba402f4b2f8cce14da596c503111a1542595c185089d2ca646e86d0964f1ad432b8b25887e14cc13a484582da2112452c42d11492c7e20e82550c912bc615c82aa872b00cc2f8839495c307c42f84acb880e13cc2df40e1826203821cac395024e20da563c29504360a5a54ec1a3057a0742547c0b104ae09da52cc00f002200da500c4db08c52746042807f1539270e1ea8460910707ac1694853816e1554429827683d705340f581de829f053c0bc487384120baa424c173138520ce4bc871991f22552343c02d00621d8c0b981b88ccb021438c45e78ada0c1618284d10b3512f625d84bc8843108c0b98792869b10642fc432d90922572126c34512f108761f488b882d305a43f2856d0f8208743f184210b8e1f7c17b82410bce0fe41fe83fb0fb21f5c1da824d13a2166a126c5c70fbe0ed43e083bf0aea09043c187530fca131c26884c90bb61f74343842d163e15141bd837d065a1eb41a683e906260f8405480d50dae2bbc0b18161046a123c101824c865b160401f86770d1a0cb22f3c2f70ada167438385e50e061b543e082410f061d4c38e8321064e0b840a087d7076a142c26884cf109516060a18326884305a43f187e50ada1e0c3a9871d0f8208743f084210a9e1ba437786e70de6189c31d868f108222442f285cd05ee179c467886107fa1f641df85750b021eb436586650fa91b2e12c829514c202644414665898e0fe438f80d707ce0d6c1b086650fb60d2c3658ae106d210440da83268ccb1094235854508c609a413580388b030bdc0a1890b064e0b8411c884a88431f5c0b4c0010fa6087441681690b8e209c16f824110661f4c2e3882704820b7c33287d305be28040b3825304ee02bc2e388270f4e1ddc3a089530f7e16043398421104212a4213846d089d10861298277016a1a6c2b784208b031f4c1208580906720640b9873f0cb2238431d8675037a1cac3848329151e00f43fa8b290f7d1bae24e85ed8bda17ca332c8e10cea1cac3848329151e1fd43df813f006a1baa2c0c3e90f521c241948a8f0f7e04fc332416980021f4c41585510dd223840b4873f103105a60008169105910861e58ac7084217e20b4c0010fa620ac2a886e911c21b9c10e85cd12ca059c25881690ad215bc2c58821143220ca0b4c74104a60b7c13b80b50f4e21cc3bb896502d2059c2588a590b0228645658833884e114c227851110660d4252cc7a70eee1d0452c8acb958e208220fc41f0bf12b1e1e585f30bf2107c0024abf85be254a52cc5731595231623885668e33020c28542e3810a294a000c0010ada094c171877f0e9e0bdc16f871907f20fec3e383bf15f21eac1f4834d07c21f0c0628a73052a2384313866702de1c1c2cd47198e321dfc12982df0ada0bdc2ce86ff0c4e0b4c38385e50e02) (ReplayFast.packedGroup 6 0x2cfc14a80c501e60fa437185530dd21bcc47085e504ea09dc191832103de02440a08b4b8be218340654b3f8016002400386630cce19dc37983210db2002c004800707d2281c0958019058e2cfa03dc5490e7601ec4ff4b458be21832599c00b0012001c2b886e4965b15cc4274b0b91a60c8a4b3c2f112cd2b4626489f4957f2be432dc2f10e45134e05b865a8617134c2fd41258a960c2c14a81250b392aee2a5830b01920a52365c56d0606152c388870b0036154c37486e70c4e22444208a310b36233c3654a2d88de24f2356c473039d0dc623a8566865f0cbc1b842a78a7616da03dc4f509e601ea14fc3f90b7d015e5168717000e002c00480570dda1ab43a180d7054e131c5a280070016002402b86ed04c61b5c37985e50dde1b54289829f003214f4385805500a6006c175858b092a140c282823b047e0b8c34dc2f515750a9e003800b0012015c3768263145a1c5c289853d00aa014c1758983168a1bcc2f286ef0daa1ba447080070016002402b86ed04c61b5c14f80190e16006c15382bb0d460904579869b0a1a0bcc17a82e2854f14f40298027004a0a9c078812f0b7d0a9e003800b0012015c3768053004e009418782a716651ab60058009000e015c35686ec946315b41834a2d968a1ba4470800b0012001c02b86ed04c61b5c1278abe860f0c1c51848f3899e23ca199c8911075015e0058009000e0a7c00c8057076a1b7202bc2f10016002400383330dc6152456886f30bca1bbc36a8513053e006429e80570a1a2c2c1904057800e002c00483330dc6152456886f10d561c4400d8b4b0be218343738841049e0bc414a8057145a2cb420a81410286032a596c00b0012001c19986e30a922b44388801b169617c412786e710820bc414a86f30bca144c14f80190a7a1c2c092840f106e0c8c1cc82dd13062cb25a5c2f10016002400383330dc6152456886f30bca0a7c00c823f15fb0b8419047618ada1812342c23b146a1412289c00b0012001c37240578016002400383330dc6155c37488e100ae1bb413186d7049e0b7c05a827684fb035c07840578d0a031c38b8091018a015c0058009000e0ccc371854915a21ba4470853d049e014c01380250d2a1b942c482dd04ee2cf438f827d01e1015e0058009000e0ccc37186850122026c06285490a7a150c2a0802b00ae00a42898ad10e861ba444f83d10d2a1b9420083e707da0e8c1c0872706962bf43974685849e002c004800706661b8c2a48ad10dce21042e945138666163c14f85cc869b002c00480070a250a7e0058009000e0ccc371824f0ec21a143a185530dd21b9c44f8841069a1cbc5a7872305fa0a545a9829f16960ef404883d10a270d2c36e429f8d0a1d0c14f80070012002c5a7872305fa1d8419986e30aa61b9c420824f0526063c2a080250052064438d8473039e144c2314b53869a1cbc3b0800b0012001c19986e30aa61b9c3428743049e0eec20d856d0bf12d2e3428743000e00240058b4f0e460bf43b083330dc6154c37388411122093c388870b003617545a58a3310c2233c51a8836969f001c004800b0d0a1d0c356c2630dae0b7c3564b4b8d0a15b43a1485382ea0b9413a4309861228d44304685853e001c004800b0d091d8614f800b0012001c19986e30a8e1d0c342c5c30dc90a7e0058009000e0ccc371853d0d0a2d4c14f85470a921d0c376829d0b710a7e0058009000e1b943428b530a7a0a7c3a185b9053a1d8413e8588869b1504015802916950a7e2a0802b00522d3c3428ad10dce210444886e911c2093c388870b053e214c39182fd052a15b452b883b119e049451a88370bb61b344208a35052613e4385800b0012006c00384730d46064426b8add0699214e0058009000e0ccc371824f04c61b5c16f873f0e36214c15d8716853f1a1456886e710820a7c5a9854108c50a7e127818f053e1c8c5aac2fd05252d4e0058009000e0ccc37184e10e86151c2a8800b0012001c19986e309c21d0c2a384c716a31b9c44889c58ada27125a7c72f169711ac2284b45801600240038333166f155c37144e789ce101c2db4b358832263a568c00b0012001c19986d98aa21b8a342c00b0012001c34286d705be0024003800b0d0a1b5c19986e3049e1b643648751816e195413b46d98012001c00586850dae1ab43a1853d00a6009c012812b0db203c40978b3502891b6629e83d701aa1b642db46ad8ada0bdc0058009000e0ccc37185470e221c2c2a986e90dce2384313889110c21674467816e8d0b098c3a8872305ba1a14356874315a2002c004800706661b8c2b68549049e1c44385801b0aa61ba437386f30c4e22442f28a2105a621844678321024608640f4884a95a3002c004800706661b8c3918ab18a92234652b88b58bbe1c02356c6850016002400383330dc6098c39185490ea20b740298027004a1ab409788b50e2e03c41eb812a916b002c004800706661b8c0a1832311a219da356c53d0d591b6627484e700f51a1613187230a7a2b42199c3330e3e1b643a88685156222d2568c2ef06061d0c2dc85bb09d2139c204807a9563015402985c705d922d634286d914d51a1636c800b0012001c00c86850e3611d45a74779953e18a40bb468586661c7c13187230db21d44029805505da2cdc3a1854b0ada0bc416e824f0e221c2c12083210cee)))) (q (q (ReplayFast.packedGroup 6 0xea25ac00709690d360038a1484f7001c25c425d800e21aa02fc00700bd07f6003883e83f714f42a183f483df07f40f1416b821a041a03dc4c708d1015e29f83e680ab001c3a6405383f6078a021c007007200ec038807309ee11a2015c42d09d611a2012c3491089006e0b8800b82d6211a004c0b704a9001e003800b001200ac397807b004a006c38b82b70dae0aec3518173057e1b8c2ab86e911c2259200dc143003500a627585b8804f09044cf89bb0641006e012807b00361c7c12e800b0012001c15c86e3056a1a8c2ab86f30bca0c8c19482f704821d0c39b80430ae2006c38f8057004e00a4146800b0012001c012807b05721b8c2ab86f30bca13840f785c30b71010e00d80530e3d006e05b802b0e5e002c004800700360b9413d88e10cea1ba402186a3047a1c2200dc02b0e5e006c02a86a10cba1cfa02ac0b700360d3402a83d084ab0d2c4518254869b00ac39781730a6a09e432c88510d3e1c9a02ac02b069a1cba00dc71b00861ba437888d90035010e0058009000e01ec01282bd166d006e05b802b0e5e1c4400d889f11c2015413c816d0e760d2c2f885eb008623fa02ac0b700561cbc388801b0a6a0f441a4805512b909ee172817504f5196e20183e08acb2374436432d81be0aca12ac1730d3e14cc43641b3868e106c22040558e16006c12b82550ba1009602b802700521c9c36c80550016002400385650dc601ec01280290aae1ba446e889f11c20cb40d9871a80ab015c01380290db2002c00480070aca1b8c2ab86e911c2227c46e80550e6e196c239871a8e77227c388870b0036262a32dc00b0012001c36e832d80561cbc0b987110e16006c1a5886d0a6214cc20e841b07a229f419640558016002400385650dc6155c37488e100561cbc02a873f0d45015627c807b00ae015401280290cb515962b287750e2d159655087430012001c005873b0dae01ec02b8abf055a1b942e085710aca0f5c2dd4aa18012001c005873b0dae01ec02b87750d922a841568abf85de2be2550c143016e0314073861716412a762ef8676945b155c37985e5161d22b62b885c30b751dd603d83e915851cee02b87748e4711d454e46d985161c7a365c1a3055d196e0d18a230cb6072a356c3ed075a123208ec11b023a167232dc225049506ce0d181d0805706cc39d802b00522a82326c6d50d3106ce2128029005624f422984950e4e002c004800708d600640d986a30a27155c1c7c6ef0daa197a12ec009000e002c02b802700520b7414682df0dad07be16e82ef0cf906d610d81b482a7054c0a58274836b083c19041b3805600a4516407b80f61cbc2898737005600a4235893c80f7002c004800700f61b720bbc25d077a192203dc07b0016002400381ef0dc61b2c36c818f0cb61c8c2a485530de6179419082370a261cdc0128029047a1ab438d407b8cb61c8c0058009000e07bc37185490aa61bcc2f286cb064201ec36c820f0dd223742898711003617c43268243035e2b5a03dc00b0012001c0f786e30cb61c8c2a485530de61794365832306421b9c42086ef0d1e1ba446e807b0e221c2c00d81f30be6257431581b305320a4c08c853304ba096c0028347088205dc0da823906da0da41c785fa83671c4400d865b0e46002c004800703de1b8c2a485530de61794365832103e60c8c2f8864d0dde1a3c289820f048606cc1a588ac8db31c8c0058009000e07bc37185490aa61b9c420865b11651b2e03d871f00ae009c01482dd0519014e02b805500a6009c01482ed0519175e1a58b4712b5144e0058009000e07bc371865b00f61c7c02b802700520a2c146855705ba1bcc2f28321064609040a1871b05821c5a0f7c72305e2002c004800703de006403d871f00ae009c014828b058a1b2416186a3051a0b743938143007e0ed419186770c2e1a3407683cf06d907be0f7874300f61c7c02b802700520a340038009001615b4391825905fa152c14582c50d920b0c35182dd0e221c2c3938143007e242c33b86750ce6185c3318627112203ac459812505aa233c06381930bad07be00580070012281c37241798b8e2392097c241164504ae172827501e707bc190407b957e1c5c391800b0012001c03d83e90dc615242a986f30bca0bc416f86cb12ce1d0c09f8b3f0dc901ee55f871700f60354003800b0012014c012802701e604bc1f083bf0d2901ee03d87430ada1c8c03d874305fa152c55f871704a21c44385800b0012006c003812b07d21b8c2a986e70de6224442085e5146616742cd88cf081e28d4191883705ca17c2095c0070012002c391807b0e860bf42a58053028a2afc38b8251004e009407980c5052a199c37986d9157e1c5c09587430e46152c13782c7000101ee0058009000e2ce4289872300f62ccc0298145169e0b7432d81790e7617042c4417985ca2afc38b872304a209bc01380250016002400380290a9a05e42a982370dce210414a8293018a063c07882cb039e1a541df8b4a96a717b40204b4b818a015c2a2845507cd05e62a68abf0e2e1c8c128826f0e22009c012801b0aa61ba437386f3113e238442085e5052a0c9c062814101e20b2c39381ad1696000c1de80b507a209e41a585f30c5605e25a5c71100362d2a5a7c7230a2601ec02981450cb62cfe55f87170e4609443888027004a002c004801b000e) (q (ReplayFast.packedGroup 6 0x14ac20e859d119e00141fe85fe813b183c3be87a10a8e0d740bc84c70aa21bcc2f286ef0c76163c17f84d104261e7404e84730f021404198832102ce05cc16e8785056e0a1a307c7a10f1a151c1ae8179098e154437985e50de21aac46c86e711220a442c7814312121e7404e84730f0200fc07680eb012228c41b3860f05fe247a1b3c3fb06cd183e3a2807d0c1d24260a181790e8a01f438784cf09a20ed420a83fd0b2e20dc1938ae1064502763d0808d0116146c34184950f32027459a417986ba0a442c7806b00d205e429485470f4226744bf8317121125fe035806900da098c57d8aee92130d74148899d0f1a0d543c0803f028610dc027897f018a03ac30b867712122c4448582a5034e1e1416e818b050d25fe035806900da230c2698aee82f30bdc0bc49098b1e01ac034831716221e1438fc26315e105e61ae81790f020d543d086fd96a215420bcc1790f4918a60ab818a82f3271438088d70aa21e841ae89c50e0e179414881790f3a09042c0899c8a03098c0b4435d8f12152c280835d0c51177624e895c86bb14043d2835d0f021e242a582fd02f21e7437e85690ae6177424b879882f3023404589b308e2171c0bc84db0a4202743cc8495083226444fa46fd8a020d743c082410dfa19e436a89870a151bf61ae8781048214043d287890a960bf419082dd0b1612542b685dc8a031e943c4854b098e140438088d70aa21e844d9879d09921e642b987a50f12152c1ae87810a021c0446b85510f421c1c2f287030daa131c17e89b30f3a090442d861f0f1914063c487a5059a15b4034806b00da14043c846318992177651f899e8a0318141fc83bf13dd0d76046808b06ba1e7428084c70c621e8423e85dd0a3d18c63c4854b06ba1e7428084c70aa21b9c420854d0c611a0e046808b0a3e146c25385c88c63152c2c780d1011a022c239846308c2147c28d818f033e0d842e4857f16aa19fc12783c30a8914063c4854b0a0218a63d088ab0d0514061ae879d0f12152c17e850113ea166c3cc85690f4a171c2f4c4a70b0914061ae879d0f121c0423e854b05fa01ac034806d0bd2140457745e98bba283a280c6630cae022c04382510e3e063c0e781d302ce0b1c27ec9ad0ef90d760d687890a960bf43a2807d0e1e14043d085510dd21b9c37886f311ba224442086ab0bca23cc1ae81430bd20c8c19381f1047617ec2ff88370c5218c434184fd0dfa0a545aa80c7032e29a40a5898e8d0720ec3c4435d85fa1e842a581ad06ba1e322f4c54b05fa0ff40a0890886bb1544373889111e61bbc34786e911ba0ed41a5836d06ca01042f485eb0d060d7403e870f083606cc4ad81f70be11406280877d058e0fa447a8a588a031e242a582fd0e8a01f403580690e1e01b40a1850107f20fec1fe879112fe19dc191832703e208ec425497f877e1e24331868d0f1a0ed41a5836506b60f9c062897e8a03050c0d682fd00fa1c3c3b087010e0a1c1c35a86630d56179420a8323064e0ecc0f8850113e617cc55d862b0df92a06128827694b30224043804d01f203dc04f80c2942b11bc3c049f38e8a01f4387871184761c424d8c08d011613844d849f188da158a481c03f120524ae1a2892a93df03444f7439187220e6428149b986fa0fb2417c46f105d26be4dc832092e70c5c46141c581e211a423081c508fd25660b98aee8987151c4d740d1884a1e543c6834b01a2130c3d0842d0f321e9420b874500fa1c3c4ac879d0aae1ba437388dd112210f424a849b0c361ea42a3856b0b3a16644ae82ff06020c2a4acc4c30f4210943ca878d085a1e6420b8943892e0cfe2f7895a81a3034419f45538696223a068c425085a250c3ca84c30f42105c044808700d601a403689590efa034407885530a5215243c482bb056e1e0457789eb0f19154e212842d0f2a027426187a1082e154c37488dd10da1e324acc4c301c60faa4a6c28b013e0d3243ac1f30641216e24a84fd0b160b7419040d181a2216a2f0c5471065130e50a89730f3a10dc4f8841700da0144216842f08e21e6404e887509860e042f087a9098e15ac21f86b1112225642cc894d0f49130e046808b009e01444d984c292e713e421b8539082e013c028878d085a1e6425f8497137627cc3d489730f492856212879493e328544f885dd0f3927c62128795142a105c4f8878d137627cc521c7a9086b17043d2433f8a7e14e4035806900da01441fc83df07c2256419f879107020fc421a80a70cfd27c62128795092e27c24acc53f0a72256250ac4250a72013c02888e50f4a161421684be93770ed41a58503165210f24c5c50312bf2ca44b049518112021c15b80f692471104299827891ff05cc4a8873e914711f415e8562805315dc0144487892e121a435c28b050e044c104805e90ab0f1c201810507e121162b981fd05d2162241fc4730eeb0684231474d8f12003c00680110dd91d0e2cd88cf023a084c41b473b92be1fca222c0230042111239bc55110aa25e2397c30310760a4c26389228e4f1df40078011001a1b2238fc25105251c6e0a185570de6179438bc99b06451c4611f884a800f001c598470b800e296225ec00709790c5600383148dc7001c54046d9800e2aca34fc007155101c6003807080df001c0374037800e00da039c00700e500e600380388973001c521403b800e) (ReplayFast.packedGroup 6 0x8fc2f640b38116054c3be80050f521e341da834b058a029406885710a8a0ee404680af07a20e4434e87810daa27ea046c0050f5212540468198814b029400287a90116054c3be80b3086a2462059c1530efa0fa404540a58a7a1e9404580050f52170456a408d81160014521408b82a61df400287a9086e03440448087009a1e8404687a50b86022c2a4878901ae02942a1888704c609ac1b083e7018616a40e240a582a61df43d0808b0a921e24035806900da029415b82bb0aae2bbc5468780814b054c3be87a1011615243c480d7011a00143d487a50b8610dc0688089010e03dc07882ad055e02cc2d581a308fe11841e989be8117022c3c4833f02a61df4044808704fa00143d487a50f4201b4035806909ba2bbc2a886e911c215c406880af0aaa02942a24555849e2a1a26ec0050f52022c3c487a50ae20344035806900da098c2a281b3877e1e42045c2f1000a1ea404687a50f42154437985e50b861e74045878104820c8416e83270dde1b542b8858b092a104c4fd408b800a1ea43d287a1067e154437388410dd2238444f88dd0ae2054c3be808b0112021c178825905260a540c780c5039603c40b380af12ca1e14142858b092a06ca19fc7a1000a1ea404687a50aa21b9c42086e911c2170c3ce857102a61df4035806900da13743c4825905e20a4c2aa878105822bbc19f878c8aab1e2437985e50dde1b543a2807d0e1e1cac120819305ba0b844b4858b14a627f226ec1530efa01ac034806d056e0aec577873f0f010cfe377868f0dd2227c46e808d000a1ea43d285c30f3a054c03e870f06960ed41b6833f0dd60102046c08d0f4910ee1df888a811b02343c64395833a0aaa046c7a1011a1e7400287a90ae20ed42c28495072a1e044e489fa872b1e842f781530efa02343ce80050f5215c421b8585092a0e543c282c1009e014425f806b00d22b5c0b380290bc60c421cac34b076a155c37486ef11ba227c347836d067f0d2c0a987450e1e256c55285d7083a106c02080b5145d023600287a90f1a022c04684e10a3a125426e879908320cfa108c32306520844121439188ea158a0a9c1530f190cc61e183c10cfd054e3d283910f42054c198879d072a1e0423a8437000a1ea4068804f00a217042b885610b0a12fc27589c313a50e561da807d0e1e00fc120809d037618f431d86390d2219e4369836b0e121604286850b043f07e410f8394872300143d487a50ae20cc43ce83b50286155c37886ab082a0fe41c88495092e1e6427585bf05de1c6a1c8c3310f3a0ed40a185570de21aac20a83f9000a1ea43d285710dde1b5428184c70b7e0bbc286823b086e013c028871b072212fa198c0050f520cc42e187a4866300143d483310f4217bc045808d000a1ea4270851d092a256c00287a908321e6426e87a4866317144d8415382a61e243c6818f01a20cc4234846306b610ec23984710f021e840c88193007e15242aa86ef0de21a3c46c836b06d20ec41a38a910e8a01f438780c9018e20e221dc78d0f3a0ed40c780d1066211a41ad843b0f42155c377868f0a030d2c1b244d9883a052c21f43918a1a120403e870f028608fc20a839109b217c4363443b8f3a10ec369878d031e0344198846906b6118c23a87810a0217fc00287a9092a26843d245ff831e03444be84628a031e741da803f06d61a2c46e87990832125c28681af087d10ee3c683b5031e0344198846906b6118c34688d706d6155c01f89710f410cc600287a90f1a131c27084eb0f3a1e6410dc3b50832125c4c541998c2a1e920a9c78d000a1ea40a987a106aa1e040cc84c709c213ac3ce8799076a090420c895f0a1506663c681530f420d543c080050f52063c068846308e21e7404e83f913fe1e920cac33508d1054e3c68153007e00143d4818f0286155c37486f10de6238446c85e501d603140ca82b305de0c8c19382dd04821e943ce85710b8616220cac06b00d201b4131873f15dd054e148874500d601a4387806d0332098c4438aef06560b7c2ab86e90de623842f28a8f02a606d44ba8194833301b403580690f020cc4577829100fa1c3c0a185570dd21bcc47085e5161e086c0cc862f12ca25bc2f8435d85de2c3a198c18f114e0ad406282ab05de155c0a186f10de623642f280e7064602bc16e828885ff106424b898e8367175c3c641798a4a2492002c35d000a0d543c0835d052200144ce8179098e03443c6803f069606cc5578369076a0d6c3ce847108c106ce1ae8291000a26740a1858f00d601a4349860301da03ac05b80c512e61e1204ec03f028609041da84150d4e1aa431c868d0daa06f4557843b0c3d00163d0854702f2131c1ae858f00d601a403685510dde1bcc31d85e5000a027417f84d109aa084c3ce8799064e1a0c0a184730efa1e0406b833112a2256204ec7a1000a151c1ae85510de6179437886ab11b21b9c448874500fa01ac034806d05ee15b42ce88cf07f20ff403387910ca20efc57a83e10efa03140a180eb0f1a0c9c191803f121207c412140058f420d743c6860f0efa035c04e82f70696151c2a886e711221ba444f88dd0e8a01f438780050bae0f4429685310b3a233c43683fd03ee212a002c34b0a8e154437388910dd223741ae87450112021c03e806b00d21c3c03680af01e20adc15d8aef0f0205cc05a888f0366))) (q (ReplayFast.packedGroup 6 0x15fc2e4462184c619fc18780df056618844c5898c82f705ec315c62b0be5263618784090a9a261c2e785bc9317098c18780df056610242b885bf130f102406f830f00ea287c22f890907ce0f0c037497f896a146a310c67f11c60c3c20480df0a9a13842df83eb0c4125f613182b5144525ce1b08363001a00ea46dc1a70862003c2798a408cff25cc18688db12fa16ac2d6805706c624241f3853f078619fc234405790d601ac22a805692fb236c4b9830d05de238c4be88a712fe0a9c42f84f309c224240068785001e1c9c4af801892ff25cc186840708021e42153c5b7054e14e41f3836300d525f603484f3080e0a9c4b8497384c6236c1598973035225d6203805092e7098c46d82b30352014427985bf0a7625c60d486e307cd25862bc8a2692bf2a744fb424b8aae1bcc2f286ef0c7600fc12080e9037a0c84057816705ba0a3a0e8c1d303a2080412548db81ba031447188e711b62564234836307ba13f4155830d0db20ad42b885570de2236440087d115261ef24acc431085e00da46dc8e701ba03144718263054a0aa40d481a3034e1c2c37180371596101c2b885bd12b21d1c05788da869b0d3406080590315236e3e887bd100203a601f855711b603a24acc7690a9a11ac2e748fb807e23ec2ab49518a7211a2471c0d711c5239e27984f509f9238e47388e3056e098c15782ad0352069c187803900d2247e1af89089233173c2db4909910e0f041f348e7856e098c06782af055a238c1878069061a239a47ec0f102120512473c3c30dc6101c1f348e3856e098c53f827d01ae06a40d388e300720f0c05d80ad02660c5a471c5470352035c1b083c107ce04ec34f880e915f099c13286e086171354185488b8642238c13a42ab861a06a436c853d055521d62c485850cd312dc00241e183c2003a12dc4f50b7107d62a38861119e19a20c8c1f910e903ce0fa80f2800f096c0c88162800b0014003470b800a1c2a25ec00509790c5600283148dc70014371469f800a1a7a007c005001d0036002800c802300140084887800a295225ac00509691be600286f884f7001413d4867800a219a12ec00504b90116002804490bf001442f405f800a017a0fec00503f921ae0028051001a0044007803b08cd21162b88575101d066e2a4819a907f001402281ca8f5300140088ae48f4b0ea41d689968f4316e41aa82b28f3b00140c28b2b08a20e34435479985fa209a3cac209040e0a3a3c6c0050b7216dc477813b061a2ba23c4c00503fa123a3c2c00500222b9a1c7c005055e11941c784628f0308c40d5477d8a56148c4c7475d8922123411681e28e8b15a4397c005108a161238dc3a3067a0dfa387c47508c51bae06e82b28dcb05fc52746d989ea16fa2b3c1310acd1b1e23781688d530ff441b468382761a0a34ec46b08c51a0e09988b68cff069c039460f861e0c34577439b87360e0a14dc30304b20a6a2ffc4e110b9067e0cf81d08bdb06a423145e384b21f522ccc1370621159e05381068aab0d2c4e644fd800a003438544dd816e286a243c005001e004400686e4886b08940e9438f826e217a1aac23100a300140284339800a102452a800f001a1d3401c8037056507fe12c81fe866706b40fd400184de0002198c49b13190b36135875c83ff152c39741fb8b1e05a200dc02100350096010802483df09bc0b440018b1e00020e2c56d1425066620c848682c7152c5aa4159875a07fa0a9c41912c1047e272883e81c310c452640d18ada2882066c57b147902ce08f80cc811308a4566408782c607ba029c15900a501b605380e080d700140068011001e0152034c00511cd014600786d8800b00143c6404f85be26f2026c57511f900160cc800500a20d4419b8339002a0344035806900da1e442a28069009a041c0fd400582a600143ca80d1089a12540e2879d01661e8402789c70aae0e3c3c0404f81a200143ca8153089a07143ce80b30f420ed40278051059a13043cc849508a2059c044808700d601a40368aef0aae1ba437788e10daa140c26384c908c2118c3d4836102ae15c433f8331150615140e0824f0152028c07884fc8167013c02880d1000a1e540a9844d038a0b34260879d08a2059c035806900da02cc577843506aa1e2426e87a909ee118c0e085670f32132412883e90efa02dc13c83330ca51376027804d0ae217045644435809e014406880050f2a11340e282cd09821144035806d150626940ab846508c613dc2b885c10a8a0cfe1e9856081670344002879502a611340e2879d092a11440b389c70f02090430f86d30c72294405942cd800a1e5425487a482a700143ca815308d61e7213ec26301ae0adc15741c5800a1e5425887a482a700143ca815308da1e820a9c5df02a6066424a80050f2a0344027804d0f4a162c22981c50662060417541c581a2013c026854504fe0baa0ccc2cd0f4905862a383fb099e16620a9c6d3076a1434002879504822852059c77d014b0b14488408d82c206aa045c18f115d01f62a58168804f0b1c1b84005800a1ea404584350f4a022c00287a9140e01b403580690f3a01f457780050f5215c42c482dd011a02943c08173164e19dc3698026814b022c0a98b490ef901f6052808b011a054c3be807d0e1e0b143c6834b076a02cc145816715ae1ae446e86910da20db44fd861f0082) (q (ReplayFast.packedGroup 6 0xf942df86d904f2287c1a383e71212150c01c82b287cb0c3418785ab11b625cc3268073085e0f9415484688c9b1c2c02b463391de16ec31082ef061a0c3c30788db001a1a8c00c8a9d15e518b6134806e8c430c34187801087630aec1d845df8ae2173a2bfc1bd041e0c342d8897308d1092e426840904950f9648f801087b70c3c06c82b287630c3c06982b0847b03a411e81a304d206f446d830d09ea2584218846905660f7436c832d8ae2203211ec0e90a9208f4135832d068f0d8401d432d84d615040d18525049a00ac41e846908e6131c27a827912121c4c35786df00320a9624b89ba84f3037c473423d834603a42a68525037a083c1868973049a00ac125823d08ca11a423984f300221b7435786df12860062125c84d080e003211ec42f0a7e068c4ac84b9055e0aec1f5420f837a0acc37588e712b22aac01b41bd861e0cb2074c54701d20efc40740e98a8e02cc3f280e901ae1efc2948b010aad03a632a854701d20f841f18361157206f4159813b06c602cc3f2823d0dc2083c2ef866c847b10c4007822b150a0592107c2ef0a52148c16f8277106a0b520dec54701d20f8c1b08ab907c202cc3f281a9034e1b8c3708135011e02b42ab80af0dd2227c470823c81d302cc2a387e5037a0d8412587d30aae1ba4470820f08ba116439f80e912c9083e3f287d30aae1bcc2f286e911c20d8455c83d905660bbc39f8af312ca20644138167041d092e2a381bd06c22ae41ec80b30fca068c36582b305760bbc51687be837b151c0de80c501ae037c06e87bf12b2092c3e981a3049a11942348803103211cc26389970aae209c41086ef092e1932125c547131d06f62a388030a8e09e440c83e701661f943bb87a70e8214a42ab86e911c20a943e981a3037a09ac1348ab904960cac15882df12ca0aec13b816d02ea1efc0588846837b151c13c8819054a1f4c1f383b108e6209c0d180b30fca155c37985e50dd2238446e87770f4e1d04294852505660bbc0958115147611a44108431092e25e4125843f068e023c0b68846822b04540de43b18346264c233883d037a0aca152c0b30a8e1f94151ca8d0aad09e62a383e707f202cc3f287770f4e1d042948437084a09343e988030aae1ba437786f111c21b543558a7d12ba17dc3618279104e11ac496846105460d5423242a38806203a13cc241076a187c54a84150942132c26681410bf50936212882e84971b8421781bd08d108f63bb87a70a52149c1e88279004a20b44078819084a0132107c42508d621a20bdc0dd12b103a60b38869103102ce2a388e30c421efc05980e906b60f7447588030fa600fc0a185570dde1bc434788d906d20f3c07640e98a8e18840bd889511c608f4310854702f62254125897d0fa602cc47187bf04c61524217820f018a04e4401824d09fa0eb452584690ed20a9415187470f7e02bc07442a388962532126c97d0fa600fc3d38741041606a423484c71322265c41388210482155c37786d50c76141453d84990c5a2572107c5470c4205ec44a88e3041d092e471824b0552083a125c5470c4202cc0bd81bd11c611a429f842f047b1b8406e820f93d20f8a0dec13b075a08cc0cdc00d00221b820bdc0b3034e10c40bd88eb12fa0f7408a846882f7151c3108431034e02cc47187bf04c615343e98803007e05ec1ad836307ba0acc09d800f045605940b381811032066c35c869115bd066e292886c82f710c40d38263132611a41d68115143e04e427e8991149e060423f4115875a04ec119800e816718842a3824b1006238c3df817b06c6093415187d3007e10c40d3835b05de1e9c3a082630a9214a429185570dd21bbc37986270c761a3c2f2898d06d20dac11e83db022a066c0b281d705b62d14059419b8aae1bbc31d803f0292151c3bb87a702ce23ec0de820f033618cc1d8806687b7151c218880306c6003c115816503020d2c40c42a3834e0ad4475817d026e13f4112883e847b03cc11e81bc849b151c471862104960d842a686e101ba0f0c57b424b82f60bbc2a3862111c61efc42683e50dc210bc1e083e7018a04dc15182a907b611a423288270466265c12584fd1042155c40c83a70dd20d0c46e824c87cb238c2bf89e907c915fe2a386211326238c3df817b05de098c062813705460f6c413824b103215fc474424b88de1f4c1258802909b03741e183e68aff1af446e85250a46069c21882af08d2131c4cb8821092e122421f81d710990f6e06e82a913222564234417b8a8e188447187bf04c615fc1ed899d01ba25642a280dd12b2037c4be87d304de0f0437081a708d2131c4c88997104e208412085570dde1b540bd8504933b287c1f3889587860f0437043db92fa1f4c1ad8361100600fc1ed8a1f0dc20f0c4f3889510310f6e13180dd07b625642a24895869622524cbc4ef09da13f20bdc2410aae1bbc31d87a70e82126424b8803007e29440dd814b02f5264627184e509f915fe2a3862111c61efc4be87d304c615fc15980c5131f200c4c6c03f1317155c37888d9152115fe3df857f0a7625f43e98263031e25c4152898b0516059c47d8802931703143e987bf015e03a4401457f8a7625f43e9826301be0acc1f3818f06b6116422f857f100519fe28f8517040609222bfc03f0a9a155c377863b0d1e06ec1b5823704820ebc413851f0a36) (ReplayFast.packedGroup 6 0xad441f4195826e04cc037826b01590566134826b00e503de0ca857b06ae111c37180f711f604ec0ac80110eb923ee0ca857b06ae111c07b85490eb923a6099806f078e0fc23aec7a106a201743ae406d87ce0f7c1f4806c8d8f1b1c471c08d0e1620aa46dc4f700d51e861c2833706a1195606b80dd006e0fac19a8a388bdf20ac00087e0832b19541ab844701ee17bc189831700f21e8450181950aea162c1fa810d020e09ac02648cd8fc2094c16a419586ae11b40ca44c38fc62be43de41958bde06541fc8655062e089411980790712172428e881f105a20a42618824912b02340b44715817a02b20cac6550bde0c5c03c8a0301ee1e841f685750329007600e87148bdf10042f7465580ee280c32a41958a7a17bc189835701ee0c5c03c822f14060fbc2f08195002a029c44a82ae912f094c58248958a7a112c1f0855f06a20bb4237828d110f05a443cc08d1051065618b822f0466111c0ca80708bdf03dc2bc85ef10f20f141e387a100de0c4243cc3f107da04cc501884780f20c422f7c57906ae111c07b830f10b60f141e388470bdd216e2a283f107da02ac423ca03066e01ca41fc26305151e36160828887130e241db45df8bbe20b42ce870111ae1544414435786ae04cc3aa43578f1a0d5c1f7813b07fe004402348358ada15bc410482f903220844bc88268f1b1e3407b882e8bc302842f0482f8f4201d41ab875507e91e962b7881e8f430f141e380708f1b08bc119878d12a1153e046854e8eab011c1ac80150ea90bb602d805d05d91e3619a80468c9b193440b47178d62237444886d10b3a152c3f387ed152e1fba389c03f11991c2e046854b0fe1193640f8497104903de07b864c8dc708cc115848e8dc30efc1fa45df8bbe20b2326c017008e0d44215844b00b60e143268655827604cc1f7c3ef0a760fca326c00f00d21934115853d02c91936009800f00d2041c11583f50a860592319c30f061a003a2f0c10b020d1016134807900ee004c06681a70a8a05943d281e500b2041c1f783a3074e265218cc817104a25e440f40f7802e0c641b9835081eb03d407b810f01850d4e3ef8af90f710c661a9807900ee10142f083188c43005c00985ef877e0fbc083805b06a11786134844b085601e400b80cd034e0d440b2805d03c910162bc8405126d0d4e03c807706ae004c00b835300b6041c2f083190bde0ffc1f945ef8a761e941f745e18af210141f945df8ad6207a2d9c419111d16c6412882d1052207c2f0881688b311640b245ad8fc202343ef87dd0e6e1f6a2d4c38906a10a6e2a5829a8aff14e423889348a9315ec2a3c3c51371066e007819a833f05f40cf450384c217e2167c4eb0afd02ce2a2826504ce00ea046c549016602343f3423d8786036c1f3408d8a9202cc04683bf0fd105fe212846f02fe21a2046c0b30a9216a43f5823d0fde0ed416785470fea16b43f983630e9a10241ad84250fde15342b885450a06169c17785570dd21bbc37988e10d1e17941b28345011a11bc3e18af30faa099c1328346811b10942318451011a059c0c289650fa9140e1ad8425098e115c43c86d50d1e140c49583648b5b15342d6874d08120f9c09887f3116e1fa22d6c4f3080e169c2cc83e6854f0efc1b183610e9a2154153876d0dd916a61a58549016608f43f785570de61794377868f0dd2237421b83b5059e1e1c39085470fea1534292843d12f20d941b68495093a1fb41ad87f30aee10b4275802b08c20aac23f85bf035a0bbc38b814316a50b3e2a480b30a8e1fd427a82cf12c21fa22d3c5bd0bbe16fa2bfc5770b7d0b3e2a3854901661fd411e87ef05de0b3c2d3857f0f861f9c3f983b50aae1bbc37986d50bca27ec42d8a948b4b11a4233842508fd15fe2a480b30fce02cc2a485470fea13d4167822f0b4e0f943f5822b069617bc2a480b3047a1fbc292843d12f212543f6842d091d0f96212846f08c50b3e2a480b30a8e1fd411782ef09ea0b3c23184690a9202cc3f3823d0fde0ed42a387f50aae1bbc37986d50d1e17941f287eb08de1f0c12089fb0642125416e88970fe50f962a480b3047a1fbc3f38339876a25ea167c549016610b421287ed0fd61f9c2a480b3047a1fbc2ab86e911ba054a155c40912e908f62a38549016608f43fa42a7886210bc376423d8fd210044ee87f2837b11a44ac843a81d3059c43440b3847a03a40598549054614e429d853d037a0aac167830d061e16c415388db055215fa167c5bd04f20acc4c38970855714e420484070b6616bc107806a837b03a42a480b3047a0a8c29e854d0b4e16940de833903520aac15980d7059d06f60748549016608f415185a50af215c429e853b0a72037c0de83e708b20d843ec85570dd223844b287d102ce05cc43488168673152405980e9047a0a8c2d2853b11b625cc1f383df01ae27a2151c3e50812101c15185ad0b52083c19c854100d5083e20484070c1e06a4107854104d20d1c234420f83520acc10783dd01c1183e135800d03521baa151c3e5080e102415180dd04d6003418687a085470f9420384090c6616e43c6830d0c1e188446d806b084a0a8c357463387ca101c20484c709ea138444388db0032155c37786d50dba0ed42818a5d090d0f9632683e50b6e1384319464d80262134326830d061e25ca326c84d04d616fc22f86ea87cb))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb406849f392a61efa4f7c9530f69147e28f8519871614624cfc00d0022003c36e498d85be094c4a9873f0f551cbe2e3847d131909b600a801704d918c624b8630841f0c34107471b8af2267a1edc26b07b51bae2b9872e8d8f09ac375402989d61b1c2168577005223bc2db840900d211a4035822b09261b8c1c3871a82df0e640b748fd8bc223f24f6c54b14e51d0e04187428c6315ac318477980421de22d9c08d0b65083e27a820e93d30234000405789fa015a447c08d111d0cce137833291d304ec474417f802e05fa4cfc401126d174e12885d285ff023417f4737811a1cda2a9c08d0aa517a62b985e8932b10c44ca46e588561b923c4c5730f1116d62a589f8825304a44cf41158b6a0452208c411064d279e0408083065127962548ada8d5317c435449cd85ee1f5c57c87b09393056c136498f884e12a4226898f089d270e1c384be937f0bdc1a949b98f7e2be43f249b390261f7c3dc87fd09a61f324a7c94f1031249640887fb124a1f2a340c7d50d021eba4d8c8d501f926961c3844c8c7f18fc36d49a1830221a24c7c7a112b325640298490931b0b1c2b149758f5216fa3ccc2b90ac50bb6085828905160bb43cc410b8142042c060495182e6222a465c7db092e1f7225dc575119612ec002494f8fca200c3e984d30f7d250e3ed881915f61ed2051c2070f2a028c14349298aea171c43a46698cd21622051c0a30181249e0b6820c923f224446d48fb905a1ef457d87e28edb10ac3b648db92a22062455c34b10051c66006871890f3055c01c45658aca1a2a25dc4bb0b0921be1788af890b70e9c1c0484782861eda3d4c077108d1e661028785821a017a106c3210646083408b886e8eab0bc43a6450383ba140a3a4c37b0e910fce02d83f2821304a4084891e8d5b15bc3564719801e0044357470d861a16e2363c579080216da1cfc3c5073d1ade2ba872e821f043c08882888a0725740a6ca9f0a061742090c00304be053409046ad84a617e21f9c3ed0d6e0fca1e6c8dd11c20f34324469f85be0c821cac269072909c613883d08c9b01cc1c045df8102020c193451d801a1e12202c0050b150e7e219870c865f0e4c19740cf819e00da147c0bf051d0e2608183f086f30c2c4ae43598d3e20aa19dc00d0f510cde1bc8010838b0bdc55a418b806a263a098c46d06b103de116822908d1011e0238015078a0cdc19a80f7071204c41f7846d073e1d520b5c5df0fc504c6200813107f2011c19b833b02d603dc19a8017002a1954236834506b2016c0f284750f4a20b402e805b03160bb420281c50a3a06a423484c7129d16c632685b11049071632681c5105919561ff8403002118861d684f68bbf20043e8881709a61ef22d8c81f10021e6440b451d8c9a1c0435a88170897112c4a087dc8897250455287ca82d715ec310413188e203de02380f7066e0f141f7833502d60f9c098875482d70cdc1e283ed0af214f400b83ef002a0cd422583e70caa04c4363816b12850e7e09882d881ef011c19b83c5002a03dc1c4c57507ea19140b5858a81ef011c07b85690af215ec1c4851d07f20cec19a847f105a0ffc2018011034211a42638879073d14762bd85790ad20fe419a846f10f20ffc2018011105220b428e81a91252169228ec82d11561ab21c4c04701ee15ec2bc882d07f20cec19a83ff0806004427284690352177a07bc401008e0cdc19d862101ee0e241a283f90b610e7e1a289270e310e2602383c5066e191419d83f5002a279402c833508e617241cf807909ca0e2428e40f7802a0cdc1e283f50c8a05ac19d844b08de03dc4f38886907f125c3ccc419099226ea28ec51d044611a238cc81d102a208c24b881d102a208c38c89408d5b16743148955088d1a7e17e87f0873f0044124839f075a1472314c6050fd918861e286450d5a2564008455185fa1fb222cc825099220b2223c7990fdd07160e2854b0fe5079629e81e4838b07144d087010d6a250400087da80ab18a41768286808f0154236804682bb098c15c883f0a8a05743a34405851a0a1c16280c083cb150c1fa864513d905662a188fa80ab011c235898d00aa15d44ba4055808e11ac02a40cd80a213f4158405583ca03344c6804700aa0d441df844b088e0bb423780f78f42238c3d28829105a05a42a886e71122269c1fc83ef128614f4132885a80ab0794066898d008e0efc225844701ee056406e803704d2101450188db149e01541ee862082b3116434f88db02b20aca4d0c0010fb922c6053803688b3287c0d4807104d60aca16cc3bf116104c609c813083cb011c06681e4826304c41f741e580ee280c225844706a201d402e81e5077e191429e840307de0414098806f08b20f9a066c047088e033416c499f821227b2356c57b06f61ab24ceca5703351d7613182b5050d0b662bd87a10eba0efc322412185b20b4c09080fc932714ac44b499185b20b5410b81de9103220438e498f859603c24c6c3bf13191d763d0875d12b2003a4c6c57908021e841f6497b85e21fba4bcc2410f91038612c87f080ab01ac070805492eb17342c24959891a08b4248495190761faa4a6c10500dd18b6135862c826b0fb409a83f49287178414645e384a6178a09ac1350bc124d60d4869e8bbf238c2ef892b86061fca48fc00d020d242609b84fc91f7099413384b886af) (q (ReplayFast.packedGroup 6 0xf7c06a83ea8b5b00343644567859e13ac216830f00d5151e12c87ec8a2b200410d881689e316fc2dd84e10b9d13662188746898b0614160828681a7098c06943b1849a068c15683b110cd0ab60d183e481a7034c1564341884a11bc1a08101097a2b84439438985e21fb219ec7d70b5a0d2c3ed4311801a0522165c34b123908ae51e8a7283631ffc1a5881482930044007899f0e321b7c10d8018825310042bc81290db213d4115885d13fe16dc1df8149085a2bc4371849308da15641c384c507c20fc402c8566829304a420083bf0af201d427a86d9045e0cf42db89ff061a01e456183f107c217842ac83e90aba2a340228541084a10c4188874702d504a60948829080215e40a484f50f5105262bc81b109e225840a4842709521b8a0a4c129036210043f882f104b22774411881509e22584115822f0af20efc216838900561b8c0a4835b092a1dc43ff83f10fc20d2c2aa80fb05be1a2c46e8627087a14ac16a41b1825210044ee81b1077e01d403c85790db213d4212822f08d20cf41f28ac307e202cc165803507c223f41f541b19046205440e83bf00f215e436c84f5045e1ffc19e815315861ae421d8691067104a62008579025213c426c89610b6e10b457885150dc504a62bc8401025213642748961045e0bbc3d48079077e0cf456183f1087603ec1ad85030f4a02342a786e90dde1b9c37986270d1e21042f288010ee61fcc40b889715ca0d2c12c8b290aa619241b4873b029606c43bc4503884a1a7226cc4010af204a456641498a8e01c2094c5790802277409484f10902082c36c842d05de08bc115854908d228941c4807106b612542548149077e01343b883f1049e153c07d86e911ba189c26c87df13262bd226cc54f0dd2238444086f30bca1bbc34786270bbe2ca426c82df05a2077c2fb864689b31f5c2aa87da82530efc046807500f210042bc86d909ea0bbc186822f067a2b0c1f8843b07c203ec2f0835b07d604a426c88130f361dac39a881b0fde1ff420c85530ade09642a786e90dce1bcc31386490bca0b6c1dd80f30a0513662a786ef0d1e136452f4129884a0f942a280b30252062a26cc5570dd2237437985e50dce2104377868f0daa03ec598826f14ce13641da815315920dac097803d0f920b0447e44d98ade1f9c3fc8419092e0bfc3c5873706921362564c6e911ba15bc377868f0c4e03ec1da815306d61fac01e825911fa0b6c160848315912cc62a786e911ba189c2b788970fae054c3ed4389878e0e22594c2e1064207a41684afd8bbe1c4457e85f08f130b842f8433d885e0cf42344389885a0e243c4433d878a0cf41f64b2388da10944d24775885a11d43ba4b21872e272a582c49702a60904580cb290c3d136646e808d04b20bc40bb8649052603cc00d84d90ef12bd63fe895b102521362c4884d0b092bc603a8079059e10b45464ae98f0610843bf497990261ed44bc870895cf15e458c410780b60dd4037810695cb207c20c881695c328642c54adb885e10c40384ad59292146a156c2b70559060e123818303a921ce25e805f0b160814227479d85821e72426ca1d10e50cde200857900f20d8c4ba884d066d097621283ab1406113412e8450959f10bc218806e959b13d448c435f885e0d7a564c8150ff2144c3e44ac387da0e041f8805b0acd06860d0846694d70cf43b44a418af216fc51dc13307e125d62798974932b171453548df885e1512326c26911bd0cde1f68337132a19323d4c30d0b7d10d6520835514750c463d4831100d210d23d8c4710f612ad613385448eeb13bc3ba47498af613b43a44a8390d22a0c0c4805d06a12ace0d182bd071e288a098c3ab067a2692023c131008d0d361a68746954313bc2494039807600e40388a8708ce10b427b47b189c221aa0a2caa10fb5043e087814486bf13cc1af8460854b1ec415287b69553198c4b64947928e003a1d4c3a9075a1182244c4c9091104c61c681308447089c1118462845b20640a98802845308a41168462954b204c3dc87cd00121ff2550ca7d13dd2a4e5678818950b14fc5424995874e0e8c4ca4a8f878a0f1c5434a8d934a01a442f8462950f00e401d846494bf206c52f88108d93004400786c8950b10bc21886c894fb1f6c12887ea94f7200c3f287d30f7e002440c423188ca118411884f694ef11d40d08464854b13241524a738fce1fb43f589bb883226ea52fc5550ff52696232835508c10eae1d383a308c10e1623183ab08c90d061f78341070a2692103c20703191146228844d070e017a52cc11d06451146228820708991bb64cf851d0e4e2bbc26987188dbb1cc43b3879710951b5e39687630f26212a364c03b006e0f9a351c6a30dba1abc37686c914a61b5a51cc0d7057e28e453f40cd862e033223ec47d149529562908517044e0922529c25109a505ae3de816b0fc6205c3e888010a6a0022528c0df09f9293e55a89b8949b242c3d64a4b858e2442521c2df0cee1a6c3888320948301440e84a3f8fca094c4a74847908e29dc20a48cb91961f7a51ec7eb0fda125c3f74a3b844e074a497c0d7125d28e603482ae945f1714507425d80b60164260418780b2061c12e4a2d88f60b0c3ce4a2788a6011c22742f985f208ec1934a21876a1c442854a1b8282105250ac56d105927f62b6825914bd19a6334861a93f3) (ReplayFast.packedGroup 6 0x22ec4a940bd8022003c00680bd0d5e033401d851d00aa1ccc57785e3082e27aa05ec00f0022003401d80bc819b1ec406682bd09fa014443883670a3a2bbc393800f0022003405b803b017a1abc4cf82550a6a1bb21b3c2bf0f6203320f8c36705fa0c8c19381f105f20ed4354841481b723ec47a88fb0f7a20b43e880db104a172c43e8801102e056417640ff81fe088c272851886ab2734401435186960ed43898152821f0b14131862314fe04b408742ed876a027455786930d1a179436989f70b2e04ba14ec47504c623ac0bd8ab283af109445e81958f0211920b2c2a1053a189c47082ef12ca0b7c129816705a609dc0eb80af032a10c40b242e7849a0d840d1846f084a0e1415686c7150e09a450f86e514a10a0e3c780c30f4d055e45e8361084a11b456c815703822a0a12ec67f0a3e0edc02e8248830f15dc4d4405788622b3c56d807310d5015602b847112020fa402b82b9130220341318471120201541eb8403126a0aba02ac47100ae240415c82631302203417683bf030601ac1f883ef0a7215ec1d58187055e069c1a680150622017402a418784c60ae40358471013e251c0d381370e3d027e3a3809f0699060e13c86cb07ae0fc202bc25d0586260423887f3101a09645178a15038a292c0228183077e1e8c39e87730f7a20b40a1854b05ce18142cd8a3307f2131c02b818f01120a4c3318283103e15ec0c3837d10c5015e23881d30e1e119c1228539150a0d8c42a805685cf1c0438386630bca1cec5148326850719dc380890b0b360b841bc425d80d611c412e80db014a24a42e385e9100a21d429c892d0506163416e82e714aa0ebc40787b30f8e1fdc2c3890a850712541c580ff0cfe131c40787e90fee201c1a5894111f220ea12ec0c30b8a20342b88668830f11c4452842d0af61dc455a803a81b711c405280db0c2e1a34238806b014a1ef43e887f3105a050c2a5880102b200fc1b4836d01da0d6c20683cb114a2b944fe40db942a071433b87010fe620b43de87d104ba1dcc39e87a301b6152c51982e1119e212a0acc8010696205a0a3c2fd0fd101ae212847100d6060400b886880d701ac0a383611179051e0a3806b0a1e10ea0a3c06b08e21e644cc86f68207071445940ff844624fa06dc90b0f7902f612584e3164501ae2388425150e099c49683c3156a051c06d89a5001a0d541118ad5096212d425284b3017a0c4428f85c500d615741ec8289021a02b2035c471017a0d5413380ff07ba01ac2be40ff878602b41f081030815036e1e18471084a24b41338a2d030e01d406d8249050603fc4a4897e828f11c42128a870786118c23284e109ca25cc06d887101fe12d4189814681ff099c07f8714828f1094238844d125a02941338a2d030e252452a85c7028e0564462414781b6099c2ae83d506a2016c0a382ed02790a0e06d845f03560a0c11e443b884a11c422684e509c62cac19a801108ca06ac37c80df050704ec461415982b21094556892d03020a0c543843b001a13941118ad488770f0c06d8b0307c1100630282fd15521c021f9ca130c52152c3f784c9148d0f6e3ea8b110f5d0e861e880b70f7e1cbc416437381ae03d21afc89510550d0e216834188ea2aca19ec6cf13890cde54988da80d70fbc29d8539128a040c03581a5150d0c461d58380855315042a1834284f314f429c8a2303460e3a12ec23905e61602113c22b00f2089c4a4851684570e844a4852082370dc416382bd0586293a08cc11b02320a520c5c8ab103104a62378b2a82130044006800f0dbd0416324891b052502ce21280b2820313a438640c38af2100409480c30202041416784eb085a0bbc2a4818b117a04242b38599077e02cc1f083e90985062e06185790802041416785ff020204a40c58b3b1411062e21682cf0af2159c187837b07e61d22082c5790802030c2ff8101020a11b412e893682131094236835f070a062c4348ae710f104162008105077e29042708101098e04220dec475133104264128515103d04160948401020a04242d5827900ad04260618129080215e447685b70f62131c188410787e20fb40068107070104160618129080215e42dd85bf0b8a131c27983108203030c20085790b8216ec0808105018610044ff84eb098e15e42e088ed13ba04a40068b2302910416061840113fe15e42e085bb0202219a061c0c3105204140de8105018604a4200833b077e0422082c4010456030c0948401067604044b0810501be261c21d8a1f07b62c6a082c0c3080204a419d810112c222b441184c7103a0efc1548815084a013408285cf08750416212810112c20efc2bc845706c20fc443480b3020a2722154c21b0ffd09e603b83bf066e0dcc38d424b884a11ac230422b80ee0efc19b8373149106f61bd871a8187030c094857915960d8c279843b0456092c15481bc84571004061818b8af225d2061c0c3080204a41df85ad0af228ec16741098d060b3a061c40102520efc2d68101018615e42784101877e15e451d40c3880204a41df85ad12c2030c13c89870876287c3638346818704a44b08401115a15e426383bf0b5a178456183f108760f8407d8109020a04041ad845b068e0fac34e80c30a9e062c37486ef0c4e1a3c1a0833d14be15bc44b82f1045625ea34ec265009917860948401077e16b41b082d90b9f))) (q (ReplayFast.packedGroup 6 0x292c088804f08ca22f453b824d10ca063c1b28045049207540e485e307ce01dc0378869047a02a40b388e7009a058a03bc26d0dea151403b85710461013e088847b149610941b0886902ce06140e0836313aa01140f082bd0bc6131c0bf8365046a013c4d687df0faa0bc411380c30aea26e40f8883a809f1ebc02787ac846b131c11a857110ce170420485bb05de030c3ec88e10cea2c3c3d9423591c219d43298891038a26e441d83da8383109423d836110d206140b3817f06ca01bc525818f034607041c88a450b820f5411a85750bc6058a11ac5c10a8a093c05583f102c7058c47087b3044f1f6411a87e882c7198433a83db02c6203a0e4c2ab0c4106561318267068e0652088c471022100263ea87c30f5e00243f3414584f61fa2088c5c70ac20fa402a85c7022215d42b881c9028a089a13dc8050fee1f1c3ec8a530f65089e40287f70f8e1f6410a87b2828b228c3d981c515f21f62088c5c70ac2044443a814507d207245038a3e828b171c2b08111044e162416e8875094e12540e4858f07d227340a28942842b094c26941458696112c35d865d0bca2634526411182220ee4113827b0b8e16244518a07038a129c39788750bc6043416e84b7027a1f6456087b2815b02b4037413d87ea0fc41d28381085e276a088c22704f6171c2c488a3140e071418984a7106a158439788750bc606b4088810d05ba07241d084570a96085420b892d023e00340a2865310820a5414980c5031e04f41ea8464828b11440a2841912a61eda22bc5e30d010e863f2818b13e622841d04215838a178c30085370cda19dc33383db052a0a4c16a82d302a208540cb862f0bfa2bb21edc3db0fe9114656287da887716e409d89d281b3094c3f2403781b200da21ac7c115f61eaa205c5270a9629ea144c56f100d08ae1618288844f171c2c241c98b8e12c40e485390b09072611584770962113c2e385630392089a115c4250962171c23b822a844f08ac113844e83e31c0c36a854503e21f54326826b068e102c3e0812f0fad102e23a883c83e31c1c2f287050d561f9438e87530f06152c0b4833b0f5a050c0f887d687df0efc39243d985e60bd417082e2807315cc01c4195832a1182147c2c1051d080e2e0802883ab1094161818502520754101818516990e762b9890e81670d84059434f869e114a1c7c425030a04a425e8583051d09262b9898e844f089c1008248867b10944ab424584ca081e133806e82f710941b283c11341059619e812e826715cc236898e822b11b4228405d88e6068c1ec8ab900ba0acc0bd8ab90566118c06f821e80bb0f6455c83ef071e0af441582bb10321f9412a88210832068c239805d08c60e145468115026620d40b2882d101e21141f8416585be094c04683b90bf2194c4f9405d8a7e0f6455c83ef071e0af441587e504aa153c374805d106a059202ec3ef07b22ae41c782bb008a10c40d18473043e119c02e81cf048a0c5a02ec473031a081c0e4805d073a146a1c7c1a308e6288c1c786ca87df0f6455c81a308e60ad4475897d071f05ec1c743d988e6068c217836108c90ede1b289b6875f10740cb43ab84b22cbc459437f891e124c1c3837e86cb0f0c1e0806e833f203c3f28845077e13e423a82c3113a0a744018045076a067c0d088b700da042c1ad8361068e22bc55a828b082e059c05988031032062c2b2836483430ffc20183d5086a0684006407980ee01e418b438b907a1b2a12dc8ef0b76096c1c1c409001908d612889ac83c3074403a8434834b00340d281e109de08d21bcc3a913490d9e21684eb033600aa1a6c3b50fed0cee23a8a4a861f28344024089868e11a4044806885ff118c1c284f6811304ec50240438a820994133804280e713244114071900a201c17f880880df01bc03980710019016602c84a71059017e2ab882a80b320b426d847300b2145c21685730736123202cc47309b610b42e48573094e123c0e3805900ba022202cc4730b92129c21684db0ae6123c24681c70756016402f82470706146a02cc059011109560d18473038d087e27284e3001907f61bd857b07fe24da0e3c42d140106ce15b8a7e833702242494149855a0b9c0d1824d10be04dc15783610c59043e23d824d084a2acc084c26b04d20d1a083c63b0d1e268c51b8368819b0c3c00640bd85be26344f740518b42148c2cf403b8fda054c3f54011814a043c13e81c70069003e237842508c90036006819b01861e42006c00d001e1c0446b80190aae0cea007c0190676163c046899c801b0044007800d07f21a541df85ac807307f42c54019801e003400880bd003200ec02880cd07d2267c39383b5020e1d340a48039164611d435786a30a3a0d2c1a8834d155e04242a18689005616b4448819b07f21d820a4c0cd0abe00e6006800f002202f401d805100722c8c23384eb098e0522083c4fd00a221c457780cd07d21c9c0838abf0561041e06683e90e4e003c008800d09fa01444388aef016e02f400c899f076a19c433782bd0a3a050c120803f1276186430b86d50d1e19dc353861f025e0dac38489f7043e1052066c00f002200340d984b8817b267c23880bd0b8e121a05ec0bd0f22003c008800d019a1d3401d80510186066c23388a508ca1d5441a854b141e131c29c853f04b22bbc2b1810705be0b1c1fc87270b46) (q (ReplayFast.packedGroup 6 0x57624e82e502ea2c920adc52d0a6214d41e641398272265a0a9c5c10ae216e209ec54b118d040e1488102826b152c4fe411585220a8a085c269125d03e613181b281ef13ac0c340dd84d203da037c0dd00dd02ee05d806e81ef09ac03740b7816e247207ac08d0531006600c83bf0af6109c07a837d0a920d8432a80f7154103d62bd842707de1db410340d58af62c64586806e8033006406184a911f5006606a84a9105203d42bd84ab084e11b403a80f9151a00641148223154206941be8a8281f315ec1bd84ed03360e1207ac0d50952023c41440d5818612a42a6888701aa23ec15d814881ab20b40468a1512561fcc2a786e7112221042cd88b3098e063c1f240c1879210f2055c0091011029e0618808814b17042b04017802e0d840eb40a18e02198c4f04089857e035c044854312420d92044c2bf07d22a244188363014204ec04485411471028616680a081130fa44188363151204ec51c885f04d209ac04440a1868e0f7450f409f82762a32047c075007607f43ba800c80af11d415e805680eb0efc1f480d50cb500ee19d80c30076002447d405b88ea0af413c864d008a015e391894b04020632021c05508ea172c4cc403b88ea266402a80090186172a00ac541002709940ca400b937e209a004c00b00120afc2ba83bf07d20cec06b88310022244401a80f508aa2c62005c0090aea0efc19d800b08da10944db80a504da21a40ad8a828017030c00481c502220cec1f483bf044e002c009876b0f36209c3fe88130fde1f3400a834b0832152c4f688dd0c9205dc0ae8440802700ec0e286b111ba22443688337092e010c009854b15a1010e3e9865f100500ee0e2822d00260304264854b02a604f2005c11100120cec01a80c3038a0fa41df8575044e208440887ed0f961fec00a854b069627b40b488dd113e0b1403a800b0c920f4420b80af009a2cf407c400b8e621e5c3b38111103614c41dd83bd087a110424e800a802b151c12c80138fd61fbc41f87e680130444055801311ea0b0c23a80a7018615d4004805b002a010c04f81c5078e2ad41378045034222dc1f380fb01420d6c22e822b03a60b7411b803b104e1ee43f7814301a22a8c192403b838a04440cf803b066e2d0c3468a5f0aaa2b442a587e680771c0437f86b50c4e034401d4013814e15d4088800900ae016c05580c3002a010c04f83c7156a105c0478013044e04542ae8747026a042c45b83f9074a0e041c3858b05ba028c1f987070bca25e448582a50f71045606184170222089c0e280a3022a1dac3cd87fd10261fbc3e6854b04b227b446e864910da05761dd801a822b028c0e280c1022a152c1f087eb0f861ebc1fc809c822b0454549813d82ca1f2208ac2a5021a20fc3e5410d86960bb2060c7f90ff61f9c3e2854b0c61029e2ba81110012016c05580c3002a010c04f83c7044e031405388b707f20f5c47a80a307e61c0435a86630b6a1fbc01dc03b0fcd028e41080a3104d027e1e3801500260ae4060809f014e11d40c1889c8183030c461887111d223da055c05b00120f1c08880c30aea250c06083f50c8a0fb405580a70a8a105c08683ff126a183c35982ef02d20d4c294894f139a0a941a582ed086904361fc8111018607144dc81c506a6250c11383f30e061c1436a86ab06aa2a6442340c180120f1c00a857501820e041d283a3116e029c1f340c1870e2b8202dc009078e15d42128b19156a151405583f5116e04f4532805b0229015e004857500ae11b421284bb0ac62c6402782c880af044406180090aea21340de83c70b0a162410489c3026a2ad41fa80fb02ba0c541fc849505ba089c0e2841700ae209c3fe88130e2e256a02bc0571042028e3df880310320d443e9405787e61bfc38386270bca034448587ae8013002402b80c1002e028c236804d02b621a2060c46d014615d40378a8f0c8a0fb41b0837880af0444004857500ae28742c5810d0dc1028e217843100dd01d602d8a1d0809015e004857503ca015c03783c511bd015e00481e508620132004c1110186002402b837500de10c42ba80750b162864021804c801315d403a858b05ba030c088847508da0024051894302d2232c29285270a52249424b8aa4814715d403a85850ab6044423684750b16030c05140098aea01d42c285590ab6044423684750b16030c00480a3880a0ba41ba80c1008613640264075822215d40618495070e015c23a846d097e287410485890ab6156405180098222030c2ba894302d2149c294840b14f600244e6834b077e112c32686b911ba0d1c35586d107be0fe44d98a97108d015e03a8a6b00ae0c42098c3610ed101d61d384f710b601d456d81308227044c102828505d508c62a58400844f0a24061883483e3090424b8b011091078603b83650a860afc0f0892f006907861f483c3057e0dca0e4c36510ca0f4c1b84077877e1f6403b83bf07720d5440781c9100a0d2c3d980b707a22c4c35041c9877e203402783c10a7e04cc0e4846d10d1072603b81c906aa0efc0b3880f1012201c26487b30f8e04bc31f890283930efc0e0c111101905fe2a1853f0681058e5878af30f5505163de87f310de1f8a03bc53b00ee051412d407780ee05161df80a98b82203203bc3650a7623bc31983bf00ee0b242b1846d028901de1b28475067e2192027c42508f6) (ReplayFast.packedGroup 6 0x2af4193407f811604e403f85570106020437985e5010a0c9a03fc77b00f61dfc03f80810aae1bc446c893101d5052615a8148823715ac2ce408585de03e203dc19f0f3e09b40cf879f00f61e6c042878304ce046c36d419f810a04e63c1854f0de6046e2f282df13cd03664ec8326811703643c3408580f6021413187870f46022c3cf80d9810602041788a9d064d022e004878e810b02140b3807b01b21e7c08d879b007e022c211411b81b209b43cf40d982360212045c63f0cc902163d180d90f0604e43cf804900ca018c030807b0dba06b4041807f010a022c3cd819f084a1e2c2a786ef0daa18ec34781bb031e0dac4e8835b068a114c24a8507098e1692045c04900ca018c0308b170dae05cc045419f80ca018c03080490dae1084478884882731e8c088879b00f603643c1804900ca018c03086dd04ce1b4c35a868d10921e4c2368139127903663d1819f0f3e01ec088879b04ce1b6c2f285df038e0362136c1110f45099e27c803f0cc9067e0cf80af00fe02042a786f10de623642f280ed0ef6071c14382b70f0e177c17e8282838f0b744f3419f851a0b741334139868a274208dc167011501ee03d87a28117153c444842280f7046c3cd8083010201ec19382f7050501ee03d842d010601fc33b86790c721b5404540d985e20362045c665011606ea08dc1110f3e01ec041807f0a9e1bbc31d81bb031e071a06cc9850f0d01ee024806100c6019406c86d7035a01ec3c1815715d101ee3c5804900c2018c03280d90dae020c03f807b031e06ec31e869104f501ee136879f0f1611c43cd842d00fe021408d863d0c721a44369836b06b601ea08dc26d0f3e0124030806300ca036436b8423023604e40b3819f051904e62a1853d048a1e8c2c485590271046e3c5816702361e1c13d82dd0d261794041808105e20c7a0cfc78b085a067c13dc34b13a1067e057868b113e0d2c0cf411b810601fc040808504c6261438f82b910e20b74177813702360d6c1b586930bca0c7a136c0d9035a020c03f854d0a9e1bbc31d868f0376063c23f842d00fe021426d8b0908d1099e2a788d313cd04e6216836108d20f7c09c83e2833f0f441dc85450af61e3a06cc0d908d61e6c236879f085a020c03f854f0dde1b5431d81bb031e01ee03d8664823710b42348997055d03663c5846d06b61e7c03f808510f60daa02cc07700b1029e03b80d880bf017c03bc0770236029a03bc19f07d201da0cfc3e90fca029c0218055033e209a03bc0a704de01dc133805b0fe9099e43787be84cb008455b423d8ede1ce441c422d87621eca0a7c1f70c56053a04fc3a9013d053e21c814e8443029c1af41cd87f22bda0cbc263109d052e2a7888d0a19036641685cd105603640a584370aae1ba446e818b105e1adc407414b903212ec4074103883a097c2fc40d98fca17341af80d905be20ac04688270aae1d4437487bf11c2259413b80b5045a206416f86e911c209dc05a81670de6179434d86e710821bbc36a842508de29d422782271042125411081970296040c08487f4832f21043a08777039a065a110c6f30bca235c11d81b505e613340ed8220839b175456e841e832f06b43d387770c5e20dc0cb83b30996040c28487f5046e0aec0d181cc845b20ac2ab86e911c2259446e88270f4e1d043bb843702ba0094417857312ba226452e843c83e31f1c19987d883670d942a24157951618da053c82d10061f4c053880f040e036409987e502d20b7c0bc8818814f08b4407409d884a2caa01fc09d007e158c05380ab818602a2053c0ab04cd028e061880c807f028c061803f1019028e01f80ab105900fe0ab80a70156027426381f10586054c3df803f0145054e05285710b8227fc0a9843b11de0f540d941f1813a131c0f885710b8227fc0a9858511de027c135844915b107c60558264807f013c21288bd0fa6118c401835b031e00fc1da836b10fe268a0abc23d013a131c05380ab058e0b141f4826d014a1f9440187d303e2055c40c426d898e0b1c162823d013a029c40087e30fa207c440b8157884a055c231423d81560274410823d07d2029440f423d8156208426387b704da1f7440f8153047a0d72136c7b7014e0ae416187cb048208f41c48580847b19ec355881f0156208426389ff07f2211a053c0ab014e209a055c23d0156209211ec4c9103e02ae004826d1011027611e8009100e027411e84c9015509b62648806813b08f400487f7047a131c13389ff0b8211b423a83f9001209b44da88090f8e201404e87b284db08f4133846d04d717042b8884c84d3201c3fb87c7160a2012133c23d04cb0024407423d903e20340618458846b2214358422d801220b200bc46d002d08ae1a58940845311b44e7422388da1e62023c04701aa0d841cf4207885a0fbc122801306fa0d8402382a880b7043c02d41998ad613240cc417b88da05ea102c207040a1f92103c0c30fb108163ea858f00f908064128489103d0796119890883af0c0452c41d3880e0e0a0dec21f036701a423341a588060ffc00641098576035c1c581090d9506861a58531111e05d40b68988833709440924195811a0c2202dc29d00b5035621680d4831b0ff450d4187876a1c44510850d09a217ec2ee4107807e109431d810714e2240a0c1c959144d056e0b6815b163d05de1cc82130bf5)))) (q (q (ReplayFast.packedGroup 6 0x2404782070f861f540b485e305be05e2031c21d00331fcc00c85c100c62a9c3f540638fe600642b885c102221fbc16387c304820b143ea817305be297403140198fe60b1c16281110fde1f0c12087d50fd2002400c81c50bc61fac16f895081a31bcc2f286e710820bec08c83228147103c142408984a22b1a041c431085e02ec26c407581220a52028c89100a10066212801880ab03f42fe809c8087057c1bf4019803203443d08228804f131c48a803e802320340518011004e0154021808902d5015615e803b072209542e54043804e098c02a80a3002220b42d88343040d009e01383e90022205c40087f300861f443de8a530105010e03a80a30086051203ac3e9004f01d406d80270fa1036e06d81ad014620b43f9854b03dd036e0d680110107028c41687e300aa203410385b080eb028c06d406b82ae00ca008c08300d600443de87e301462bec4164011810603fc05180110112005c23b8425125a01ac03a8947150503fe041847d00d6043c0a2408388da03fc0878a4b0106051207fc0a301fe0fa44e040ff904a1f443de846d1002028c41681070cf20bdc4fb40d98b8a11c4270899511ca036407f853910ba139c20483d5037903fe496846301fe147c0e1825c81b3171427088e5118216f41ea857e81a300642bd8182817f02d4068409f82e6243202bc2bb019e0aba009c01300ae070440482690022080c4064063964e19dc36989ae8073133c04e401180ee015c3e38013100a153439480110fd22034031856d01b20c0c04f8573025e27dc39587b305ba0b142c58039095e02fc3b2412f848204bc181854b0cf219cc36a88910ec20c14479840d0136099c4fd412f8a960c1c537896881b3015c0f8409f8a9a018c0888013100a201c01f821b0fed00464068077013e00442a680630f66015c3e38013100a04343fb409f8fb21fdc02b87c70026201410a809e80af1fdc2a6880d00c60444009880500ae1704030812f100e00fc4dd405788ea004c525804501b20af414e817f04f2193402b40d988ea203452587b3028601dc2a6806300262014394814702660fec1fe819f01b2061a099c0770fd2152c0a38475101a292c3d981430a9a018c1da8013100a0d2c4198415100e1a9c352842d0d1a22442aa8a2b00a104be24a86151019020e0998083008902a6263829e802704bc03b80a9002504be097880c82f7063c2638502826711ec0ea412f85ee04442a68063009e1f1c3fb812f026600fa097c12f02ca1b6c2a585e50fd227dc04fc0890f65004e2368aa70f66004c03b809f05fa152c2a687f7101a018c02782490f8e201c083870315a1027e3f482230fd2296c3d9801300ee2bec3ec4013865a21f41f4809f0b7627c4236842505de1ecc57c87d9058605ec009409f88da21f4212809f04b616bc1ea88bc83e31fa42a581f0853701fc36184a0853305f41ab40138026151214bc27b01390a46335809c80f7181c03d40cd861a03320e7c46f039d0a26496821f0bda0032143c6d30d4e241c143861e841f083c0e942878282067a142cb0b0aad01ce01f80728507131c156407380e62072132c141047b26c401940d181a200ca024c04904c90686024823c829f01240a7402d805a01240d04187805a01240c34177809200b40bb427b80921e22136c02d07b1099e02485dc83eb00b4024860a838f00b457e41bb805a012452141b98092127a0cfc02d00921c420a6c02d02990656016877882df012401681f482af00b4024830a82a700b43a1401b805a012400d4025805a01240124139805a2b72096c02d153d042e0168a6882130124016816e81eb00b4024884a81df00b417140eb805a012453040d1805a174204ec02d009220da04dc049005a17ea045c02d0092176a042c02d009217d2033c02d0092019a040c0490bb101fe02485f680970124025407b809217ca01ac0490be100ce024895c806301240168627011a096441d8761060616d40ca812507322984033809b0132191c32480d105b607b4242402f95da0b6a016c07f0ede00b403d874a805b020401a874f010a1ddc03f876f006200bc37786e70d1e21043ad802d0ec611bc084875705fa03d2016c02d00662b7a040c07f0a9e1dba01ac07f0ede153c0d680350ea602143bb807f13d21dba01ac0850eee15b404587570de22364373889100fe1dbc04682f70b3a0fe40d6875f077e020413e80d701f20adc0d383e712e204b401a8361017603c2040c02d005e0202045c0310dce21040428777005e0a6a042c0c30ebd020e16288b908da245c03584250f3a07544e3809d030a0e3c29e80ef0f420e343ca8ad30b960d9c260407f805a00bc01980830ec61d6c042874b069601fc1b44085810a0fa454d8085136a1d4c04187630e9e055c3434085806200b40178773022217043b587770ebe002421683ef049e0214044833b0eae1d3c2a589a30c6a0a5a042c77302221dac016802f0e96050c53386930c0603aa041c08301121d2c087874f08da1d6c016802f15221864083876b02221dca041c46d084a00c401687730222013c3b5874f002e21a40b38a6710fe06e2040ca910e9501fe3498603152101ee016802f1315019615d810a80c72024088880a80c311d427580c302a62032024c7a3050601ec3bf807f0f3e020c032806300c2020402482f7009e1b5c3c5834b13a2) (q (ReplayFast.packedGroup 6 0x105417c890b07660a5a024c541010500f603e8076805701dc4154013885e01bc1594005800a01243ec4005812e00143e3802b0fd2026c01e80131016155c37388410b1e2034029808d044e01b4508818f085a13ac3ac402b8056025a01ec097101a014c2e18745044d001604b802b012e004c405880d04de014c296808d0e521fa42ab86e90dce1bcc44f88410bca0bc401e83d100ea028c16e800506460c8430d8143101202e411f807a8147014c009880b0fd2155c37482f1007a237440685690a56162c1138495095210f4402403d8026202c3f485570de6179437388410dde1a3c04b80a3101a014c297808d0e520a5406280a905ba03441918321044e15bc09f81430e8a1ecc2e182c101e220243fb803d047e067c1a583b506d60a6c59040a9812e163c406806d061d001600284ad044d028e02980af0026202c29685570dd2227c1e8880d068a0c3c2b480a30b16089c0898afe814712a4113409b8026202c2ab86f30bca203402982dd044e1cac3a285c31011025e5318052812b050c33e832705ca025a03ac09500e9024e17b8153063a17f401a81e905ad00c60d3874706ca22fc05d4003811a233c12c8031000603aa029c0131016014c17b808d1126004c405809305c20bdc046872907fa0fec207854f0dce1bcc44885e5138a0c9c04bc21301e9024e17b808d116a028c52b4053901a203c02487d900a6201403682dd0026202c046872900561fa42ab825905e21ba437386f30c4e21042f2809280e31504122827f069d01b6422880f0df6202403685410a86098c12287e900e21ecc0a1801310161fa4178808d0e52153c37386f10de6210435585e513c20c9c17c80c5019208fc07781cd082901c637d880900e21f1c0c2828f097a162a038c0131016023439482410a9e1bbc37386f30daa21042f28a110e5625a40c7819305c203bc54a84c7155501b6407884500da1ecc26287c70fee203c009880b0df6202442289830a2501b637d88090026202c046814300e21f1c0c2828d0eba02bc3f482f100da1b9c37886f3108223642f28a1101da0c9c0c7803d046e073a038c0131016155c37985e50de21aac37786d50286004c405872912be29e4177826d082a02a454a405380e2004c405854f0de6179437388410dd2189c407872900a6023412c82f101272784191832105aa0b4c04c81e904c901c617080131016203c406884505ba16242e188090b1612542ab86e911ba1b9c0468729006601c4081841d018101c632088d50026202c2ab86e710821bbc36a86e90c4e2374046872900e210f41a4814c80e3004c405808d0a66106401587e905e2278434281df005d014e3f4802b841e00ac0d187c7031e004c40689dd1012012412087d904c601b437786f3012618ec2f285a7036e0bbc150816712ee29b2015c02b10122774406402b802601243ec84f900da024c2d3830d019a01c42bb842d13be00ac48c8463074603dc24984a90b06014c3ae847e80e3004c02487d909f21bcc2f280930b4e0bbc038827d0f6501c6009880b00921f6427c814313ee0c8c3e382dd055a1d740b3807081271bcc2f286ef0daa004c40580490fb21ca426384f309ea0334006897d01a61f1c3d98a9512be09b453c4091811a2342047c23302760eb4006404984a60b7c047809105ee203c04982ef002601b437488e104ee259437886ab09f20124120809707f2169c263834d0026202c4e5801310160234394814f07961922024c2df00da1bcc2f28329081e012204bc31b01350126036880d0092024417887e905ee2114407801310160b7c37985e504de0454194814304590126049809105e60bd4009880b04a60b7c03686e911c209dc4b286f10d561bbc36a8627011e0234394880502da05d404d831b01de143413384390c82192424b8991012e0122049c09105ee203c03682ef0de21aac047822701260b3c1fc809b920e1fda049c091063601b437488e10ade0bcc17a89650dde1a3c36a808f0fee1ca430f83b503ee142c019807f01361b0c1cb85010941024603686e911c2259412982df04ee1bcc2f28627011e04ac1918321012608ec2b782df04a61ca406c81eb01220b4206cc72900fe191a049c2df00da1bcc2f2832304a61ba447082770256189c39488970123045c049823c811f0b7c009880b011a023c4078a6305ee22d44e28a5700da1ba447086270211015616f82530cee19d432b862704ee0b4c44b82190246024c02a408f9012023c1fc80d8811f202416f82530026202c04680ff011e1fa4178806d0dd21b9c37980d111c221042f2896504ee28444f0812b064206d40d7809101ca036a047c08f101903fe009880b0a9e1bcc2f2880d12ce023c3f440d98026202c2a7801310160b7c12984f9011a1ba437386f311c2224442085e512ca09dc4068a570d36203c06c87e905e228444f0812b06422c3c0d781b50122036e06582430c9e184206cc5c30ae204040e9808f915a215c066406d8026153c405406381720f4200cc08f0fd601b43f987ef00c61f0c00c87af0fce0d4408687ed04061fd2047c7f308da092400487e880c71fcc03187f500c2036401f87ef0fce1fb4027821b0fd501b608887f280c7163c3f980630faa0b0c0e487e90aea00243ba81a5054e01b445b406380321ebc0e28af88033006448987e90fce1fcc2e080630fd6) (ReplayFast.packedGroup 6 0x109423782ad05ce08cc02b40b18162031c07340f18dd21b9c37886f30c4e224446c85e5003a0c8419180f102861efa078c08d023a024a077c26302fa06741ca82af039604dc1128316815b03642c285890412001407888590f09023e06a80e508661232038c43113ad00e6268803880971a6401e4047884a24b2018c42508d60a22007c01908f203e4227853f0a8210a40564001808e00c400080290b1e006424a804301b210142c5858500e201845568181076d000600780310032163c077805b00da1254000808b011e010c02580d90b0a13e4030408f84de10940f381f303ee07e424c8043009e2c5c23582890312037c50f82ef1115003e2c78495001e03da02bc1a305fd003e0188019092a11bc212805b001e015c23181bf162e010a02bc237003202e4014858f098e015c045809b13ea1c1c2f2869e80af0bdc01bcaf900ca009a007c4950062006405c802908de109402d856b0b1e03bc07e84c7043e003c290804d162e03e42268167011e068c126833501ba00dc02b82b3157e009a047c019092a02e4014858f0116026c4fa87010cae258a007c019098e11bc212858f089a023c1268053013604f40c7800e81fb11bc212851b089a023c12540f98856282a07bc0610212010a077c24f0062006402180d781b2036c4db404b80961b1425140cf8ad627d426a8307119e027204cc06d006615ac18381570b3501ae01380ab018a1372018c43700b600fc015856b019e010c24d841900da1254087803107f201ec1fe83fb01ae00a417b806b0cae026401a809d03b603bc3008115011503be20c83bd0776012c04086970c4a25ac07e81070d81026626a80ee80d7036c02d856b00da19b435f80f700d6026207bc05b00da076c07a409985b6122c07d836f013103be03680f481af016c050c02b05ee036c1fd83fd00f60fe42b5890500a2022c02980d7048a0d841f380c501de131c050859a81df0d84195805308321da40608473031e06ac03b83ab041605541de80a881af036c482806d0a8a10bc03c80ab07ce02ec05680ef12e6082c07a407981b615142178905116203c2028c263022100c624a805b086e010c067803f021e044c0288029006225f44758473034601e406f81e5128e0304037403180560bdc131856b092a00c401380d901b61514482842f00de02ac00681a9055e162c16e8281121602b433a80fb15c5003607680e9001900c613182b701f203dc13e80d7142e00c2028c1130056014417b81150ad6194c44282df05a5045e329811480a300ac17b8483022600ac028811595f21cfc013806500ed01460288652822700ac029856b0936106424a811303ba0c0c06c87610dfe189c4cd82d28227014c09a806d025a00ca087c05b04a600a412f800904c214a4127802b01b2043c38385e50226012406d8544822700ac013858b05ba242a088c3f901b61514482810d885e0432087c2f70ad6295c4e28307119e0fe426a80a901b60cac2a28905021b012403780aa821303642c241078c3a0b6a080c0291502014a07fc14101e9033e02d804f092e0062024c431085e098c15b80cf0d96109402440f784fa08bc07c400587da0012078c3f1000903be4a6800481db100c00240e987fe0012072c37d000903861bb800481b70efc00240d98aea001206ac57b0009034e005820081a3025c4d340bf803e02fa02bc0dd00ad033601181f48193025c4e240c38ae62d02060c42f1555019615d8064817b22a40364059807e016205cc4250251023e19a85a880cb035c032836503461b2c158854101ba0d84555808f07cd02661fb80048027150421881a90025020e2f1802900a615b452b82df046226ac37f87070c4e179404182d3064202640f481510419002600480e08157002457b40a980120682052c0091629028e00481b0813700241ac409780121c2a045c00911c5020e00488cc80fb00242f7407b801224e203bc0090f9d01b6004873880c300242e6405b80122072029c0090fe1013e0048822809b00242e44043801220a201ec0090ffd00ee00483ea805300243f0402780121eea00cc0091029005e004847e8017002c406401181161b32005c0c314290026005801707d20024014846d014a0042004c0090032009c01e4029807602ac014403b8086009c1358010802f009c0058009040a178c00c804305e20b7c1a981630cee195c05e89bd08da109400b80e88017009c00480190bc6013403b80110676010c005804f128615b401d871d0fae1eb402983fb07fa061c4ec806c8077009c00480190bc6013403b81c500220cec02789430a9615b416f80050076120402d87010dfe1c1c32b862702b6179413b812b112e0b4c05a820c80b7002400c854b0ada271452b88cf00aa103c4b3404d80c200440218027009e09aa023c005018600aa004c02703c200440268005008e0022026c02703c200440028009085a03540fe8361134a037c16c40438222004201fc0c30009009e008805b004e11d403d4027898e044401f842d0ae6009c098846306c609140268043036501ee03d801080b7004402d833b00f701ec03e405b8022016c03ec0090009016e0088111008a10b42b9807b058611d40e4805b00c21dd42a28019038a01dc0e8824f0ada063c09e407b840e0012036c14305f20a5c48540538286181438087050e0e198c35585e51576))) (q (ReplayFast.packedGroup 6 0x4c2ab86e911c2007c00084b1162e11ac0b38007018d004e2b5801f000212c4235833d0a9e1b9c44880db008e280c00283f901a1001606c8004801b007c258846b000f02e400a80d68003004c052805b0002006c2938007001a00a401582f7006e05a2006c0290a6a149c015801900da026c006811b0e021c1c35a86570bca04ac0518443006605b4096400d80a6026c1de85350a4e0ee400c802b07f20fec1fe800d01c6028c00e816d08861ac4448884101d6046200ec3bd0776149c03681390152183406780cb0e02198c044400d80d602ac30980c5108225b2003c0130036149c00c80a500b60004015800d000e295c38086b50049001e029809b01b20ee448285350a4e00ac2b5801900da007c1fc801d0cc21bfc08c80cf098e04e40ee800700ee11cc098824500f202ac16080bb014600843c6816705ba110c11a82d2804b028c4a04021848a02ec145401b80260064052805b000200ac00d8097001a00a400e86750042019447f8076804300a45888026803b006446e801c801b036c06c80190042003413189050a8a03a4076842f009201a40378027114e01dc01e80a3007608ac1f186b906b61a44583401b8026000402d801b0056006452b87010d6a007200dc0d90026006402d800100560fe406d801b012e16540108029022a1964428801c8037004c00c80a500b600ac00d8029004a0bdc3568116804b00a4015856b0136014c12886490bf219d437f86530256026200dc01301b60fe406c802b00b615ac00c80a500da007c00d80210dfe026c00480cf0c0219b4050827b03b20b4a00ec22b0079006e06c802b00b615ac028808b00121922009c01d00be007400d87e50dd22064410801f0026012c40c86e90e8223842978853006a17ac03f86510de61794377868f083213e402b87d300ba1fd401280411006062c2a982cb06da09cc2098210804b1bc446c86e911c2050c05889ad004a02da009c7410025012e46e8819104210640468b1f0c92096412b87f500ba013c3e9401b844e007c00e826f01b21ba431388dd1032208420c87410036200c0c5855312b6125424d803301022354304804b025a266c090404b913e0234324826100c5006e37488dd1042206413780d90de61794313874101c6050c02583bb077a0f242d9894112de006c24a8033032a162c46a82dd0241012e37488dd1042206406c86e708320234324810304b209843fa805d001a1f4c177804b01e2043c4cd40578a5e027c0b983cf0b65012e20c849b0095013e1988173019a16ca009c02d1005003606d80d904c600842a280130019012e0b8843e803b02441fe83f9011a0074408804b0aae1b9c44889c50aae1bcc2f287db0e5a0ff41fd808d0b2e135404a87b500ae155c37487db11c21bcc2f2872d14fa04ac07a404b902215ac06d80d900420bdc3f585570dce000c48f401d811a1bf41fe83fb07f2007c27c85910b2e012c2ab86f30bca007400887dd04261a7a00ec5570de6179437888d90dce224437488dd0b2e0234067804f003a015e0328168803b106400e8022809f10642ab86f30bca1ba446e80730045012e06d80d90042013c02587ec809f135404e841901b6036401085570dd21bcc46e85e500061c84011404b8a9e000e37486e7112221042da8003018a038c0554023806a126c079843e80432414131810d0a89007e025806114ea029c2b6801f00ea008c38385e50dfe189c3808657004200a400c804b0902013c12982df112e0404095827505a602d449340238042008c00f8019014e01d42b6805680eb0bdc05340578b36025c027c02915f2009c032807d0079008e00f8019009e029c267802100460bdc00f80290096120405380570116020a02bc01f009e01b408a86570375008e014804f099e01b41fe85910b2e00e402a81c68043012c03086ea803f012c0308a75116a023405389c500ae012c046848100c2029c2ab86e911c2189c375801f0fb6295c26883fd0b22165c01c86430221007e2ab86f10d561ba447088dd00ea127427d818d007200d4011801f0042248c38e40758aae1ba446e88d7099e111403d80750b26044c14387d680f7155c37486f30bca0ff42cb803900f608fc208814a80f72374222803480eb155c37985e50de21aac26884cf011a16743be80f301fe13fa039c0bd0e39015e45a808d014e271402584c70a9e1ba402b87fd01b601cc24a808f01f101ce44f88dd1026256c56b85d7083a106c05780fd0fbe05d405f40578a9e1bcc2f286e710821ba439a804b0902111c3f787fd00ae06440dc405791ba131c409873512b6039c295889f11ba02342eb895b00ea14c4299810b0c5e03da025c0a7015a01cc02b87030daa0004025804e80af048c05380ad00e6016c000804f0232015c03b82410a0a1b6c2f28a47163a01ec08e4123815a013c02d80a700e6006410d803c823b014401441198116026c4fa40ad916a029c0308227011a0bdc2ce80db07f202b2089c8dd11c205740468305060e058407a411184a60b7c4418964821f1254066843c8213224442080c902f60a4a03ec02905be094c03e810782f201da082c8dd113e1924138886c81fb10b42b9819706ca069c14c801708c503e606e8b2c81ef0a4c3248105075e06b400b40e7811a28d429988130ffa1cd42a98af501e606e2008c01109ad031e4b287e480af) (q (ReplayFast.packedGroup 5 0xcc12c889b119216d4016802b010a019c312864704b200140a881df03da27e2005c0030036005400c89330dce2244377868f0dd21af446e800b011a003c21689c5098e003400b833908c1003600382b5034623ac03280c1008a03bc037400380060064046800d003e00cc12c8010801b001c001846b084a006404681490a9e1b9c44889c5098e17b42358021008e0972001c01905ee023400c854f0dce224437985e50dd2237400580271462036c001801f001a009401b8023019d00360468a3114ae13e424082550062004c11c840f064d002606d842701aa278c003c01d001200bc003801f05fa0944006801b004e153c37486e70de6238444888410bca04ac01d8029006a00e2003c007005f00fc00c4007800e02342a786e7112207ec14189c4801b00fc006808d0039003600e81690032002427c81ad00190016002802e807700140cd40018002116201bc00115c900ce000892a806300140b7402d800a0492015c005119d00a60028860804f000439e40258002207a010c0010099007e00087f2803b0004021401b8002209200cc001105900560008800802700043e8400f8002205c27c881f0632034c0cc895515a2085c1c9832f024e0a42006c001000a1cf404682f704a60b7c45a89c514ae233c02a869f001a0c8c10981770c96090c0958aeb0125003600281d68017000440b40078002010c000881700120004002854f0dd22384046873d100205640ad802d0596001c299841b10a602fa004c0010fc5001e08280058002002a001c56d0dce2244558883b06060fe40014001807e000400f8005001a001c06d839c800f109c253857301ba023c07284df0922256404389e50a2221da002c001003e002400c800d000e00a416f803d04a609540838004801b001c045801f0002129c2b984db085a123c246839b02d211cc08f80710a36091c0f14009803e0004004808d000b129c2b984db085a0954246800502d100260048001003e016400382208013001c2a786f30bca1b9c4208891003e000424084f9038a15b42f1808d01920c1c0b78a3504261a7c3ea4007803e0004253857309b610b4061800581c21012000c01f0002004c003805b005615ac00f8001096210dc045809b00a6001438086ff0cae198c3138009001a00a40b482df112e174c13a827701f603140b380af001d00360068000800b001c029805b005615ac000801f000a1812008c54f02121b9a003c015000e2084046801f09f215443f685570dce224442082270192233c1838259146a0042002c3f901b612c4235833d008e280c0024007800e005600f80010027036c06b803101ba03b406f88be800f) (ReplayFast.packedGroup 2 0x1d007e0064001801b000a000401988b5000e036c00f842500320234568802501aa02cc2ab884303fd000600380050292004c0018015003600640468009004a00040b240058006006c00c808d12661ba43738627112221042f3800b003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  intro h28 h29 h32 h42 h44 h46 h48 h52 h58 h64 h100 h106 h107 h112 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
  have u45 := (R u48 (R u46 (R u42 Z2330 42) 46) 48)
  have u38 := (R u48 (R u46 (R u42 Z2340 42) 46) 48)
  have u62 := (R u48 (R u46 (R u42 Z2341 42) 46) 48)
  have u14 := (R u48 (R u46 (R u42 Z2342 42) 46) 48)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4111 u62 62) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u70 Z1095 70),(R u107 Z2420 107),Z3386⟩,⟨(R u7 (R u6 Z317 6) 7),Z1307,Z2700,Z3633⟩,⟨Z610,(R u32 Z1544 32),Z2875,Z3883⟩,⟨Z880,(R Z1901 u69 69),Z3188,Z3982⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4161,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1132,(R u57 Z2506 57),Z3443⟩,⟨(R u65 Z399 65),Z1353,(R (R Z2778 u38 38) u62 62),Z3715⟩,⟨(R u7 Z700 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2911,Z3909⟩,⟨(R u115 Z931 115),(R u71 Z1994 71),(R Z3236 u64 64),Z4010⟩⟩,⟨⟨Z162,(R u32 Z1181 32),(R (R Z2565 u52 52) u58 58),Z3517⟩,⟨(R Z469 u106 106),Z1415,Z2803,Z3809⟩,⟨(R u48 (R u32 Z749 32) 48),(R u65 Z1684 65),(R u121 Z2943 121),Z3937⟩,⟨Z979,(R u121 (R u107 Z2104 107) 121),Z3291,Z4032⟩⟩,⟨⟨(R u7 Z285 7),(R u57 (R u29 Z1235 29) 57),(R (R u115 Z2641 115) u123 123),Z3574⟩,⟨Z521,(R u32 (R u29 Z1483 29) 32),(R u115 Z2837 115),Z3837⟩,⟨(R u65 Z832 65),(R u115 (R u107 Z1786 107) 115),(R (R Z3099 u122 122) u123 123),(R Z3962 u45 45)⟩,⟨Z1043,(R (R u107 Z2219 107) u123 123),Z3335,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u45 45),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1103 70),(R u107 Z2427 107),Z3417⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1318 u122 122),Z2722,Z3652⟩,⟨(R u70 Z661 70),Z1552,(R Z2883 u64 64),Z3896⟩,⟨Z892,(R u70 Z1944 70),(R (R Z3207 u110 110) u122 122),Z3986⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4165 u62 62),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1148 71),(R u121 Z2522 121),Z3488⟩,⟨(R u65 Z408 65),Z1365,Z2784,Z3761⟩,⟨(R u71 Z714 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2922 57),(R Z3921 u45 45)⟩,⟨(R u115 Z942 115),(R u71 Z2002 71),Z3245,Z4014⟩⟩,⟨⟨(R u6 Z256 6),(R Z1210 u96 96),Z2574,Z3539⟩,⟨Z480,(R Z1422 u96 96),Z2808,Z3823⟩,⟨Z792,(R u42 Z1701 42),(R u57 Z3003 57),Z3942⟩,⟨Z988,(R u46 (R u42 Z2122 42) 46),(R (R Z3313 u96 96) u112 112),Z4041⟩⟩,⟨⟨(R u71 Z301 71),(R u121 Z1257 121),(R (R u115 Z2646 115) u123 123),Z3589⟩,⟨(R (R Z551 u28 28) u44 44),Z1526,Z2841,Z3859⟩,⟨Z847,(R (R Z1823 u44 44) u52 52),Z3105,Z3970⟩,⟨(R u6 Z1060 6),(R u107 Z2259 107),Z3351,(R Z4068 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1118 7),(R u48 Z2444 48),Z3427⟩,⟨(R u1 Z370 1),Z1322,Z2751,Z3658⟩,⟨(R u70 Z673 70),(R (R Z1581 u93 93) u96 96),Z2890,Z3901⟩,⟨Z900,(R u7 Z1967 7),Z3225,(R Z3998 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1155 71),(R u121 (R u115 Z2529 115) 121),Z3501⟩,⟨Z424,(R Z1373 u123 123),Z2790,Z3775⟩,⟨(R u71 Z723 71),(R u1 Z1650 1),(R u57 Z2926 57),Z3929⟩,⟨Z954,(R u48 Z2016 48),Z3252,(R Z4020 u100 100)⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1220 57),(R Z2591 u122 122),Z3550⟩,⟨(R u107 Z504 107),(R u29 Z1449 29),Z2815,Z3827⟩,⟨(R u1 Z804 1),(R (R Z1741 u100 100) u106 106),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3946⟩,⟨Z1001,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3317,(R Z4046 u62 62)⟩⟩,⟨⟨(R u71 Z309 71),Z1277,(R u115 Z2678 115),Z3613⟩,⟨Z574,(R u32 (R u29 Z1535 29) 32),Z2847,Z3863⟩,⟨Z858,(R (R (R Z1874 u5 5) u38 38) u45 45),(R u121 Z3132 121),Z3974⟩,⟨(R u6 Z1071 6),(R Z2325 u110 110),Z3373,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4152,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1126 7),(R u57 Z2493 57),Z3436⟩,⟨(R u1 Z379 1),(R Z1347 u28 28),Z2757,Z3708⟩,⟨(R u7 Z691 7),(R Z1586 u93 93),Z2907,Z3905⟩,⟨(R Z923 u51 51),(R u7 Z1978 7),(R Z3232 u64 64),Z4006⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1168 32),Z2548,Z3510⟩,⟨(R Z442 u14 14),Z1405,Z2794,Z3782⟩,⟨(R u71 Z730 71),(R u65 Z1675 65),(R u121 Z2939 121),Z3933⟩,⟨(R (R Z975 u28 28) u52 52),Z2064,(R Z3259 u123 123),Z4028⟩⟩,⟨⟨(R u70 Z277 70),(R u57 (R u29 Z1229 29) 57),(R u115 Z2630 115),Z3568⟩,⟨Z512,(R u29 Z1453 29),(R Z2832 u51 51),Z3831⟩,⟨(R u65 Z824 65),(R (R Z1745 u100 100) u106 106),Z3095,Z3950⟩,⟨(R u29 Z1013 29),(R u107 Z2205 107),Z3321,(R Z4054 u45 45)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1293 u28 28) u58 58),Z2686,Z3617⟩,⟨Z579,(R u32 Z1539 32),Z2859,Z3875⟩,⟨Z868,Z1889,(R u121 Z3143 121),Z3978⟩,⟨(R u6 Z1077 6),Z2382,Z3380,(R Z4106 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4112 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1099 70),(R u107 Z2421 107),Z3388⟩,⟨(R u7 (R u6 Z318 6) 7),Z1309,Z2704,Z3642⟩,⟨Z613,(R u29 Z1547 29),(R (R Z2880 u52 52) u64 64),Z3884⟩,⟨Z882,(R u70 Z1935 70),Z3199,Z3983⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4162,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1142 71),(R Z2511 u51 51),Z3445⟩,⟨(R u65 Z402 65),Z1354,(R (R Z2779 u38 38) u62 62),Z3756⟩,⟨(R u7 Z701 7),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2919 57),Z3910⟩,⟨(R u115 Z933 115),(R u71 Z1997 71),Z3237,(R Z4011 u62 62)⟩⟩,⟨⟨Z164,Z1186,(R Z2566 u58 58),Z3519⟩,⟨(R Z472 u106 106),Z1416,Z2804,Z3816⟩,⟨(R u48 (R u32 Z758 32) 48),Z1687,(R u121 Z2944 121),Z3938⟩,⟨Z982,(R u121 (R u107 Z2106 107) 121),Z3292,Z4033⟩⟩,⟨⟨(R u7 Z286 7),(R u121 Z1246 121),(R (R u115 Z2642 115) u123 123),Z3575⟩,⟨Z527,(R u29 Z1486 29),(R u115 Z2838 115),Z3841⟩,⟨(R u65 Z835 65),(R u115 (R u107 Z1789 107) 115),(R (R Z3100 u122 122) u123 123),Z3965⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R u107 Z2220 107) u123 123),Z3337,(R Z4061 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4137 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1110,(R Z2432 u112 112),Z3422⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1319 u122 122),Z2726,Z3653⟩,⟨(R u70 Z664 70),Z1553,(R (R Z2884 u52 52) u64 64),Z3897⟩,⟨Z894,(R u70 Z1947 70),(R (R Z3209 u110 110) u122 122),(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4166,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1150 71),(R u121 Z2523 121),Z3491⟩,⟨(R u65 Z411 65),(R Z1370 u123 123),Z2786,Z3762⟩,⟨(R u71 Z717 71),Z1640,(R u57 Z2923 57),(R Z3922 u45 45)⟩,⟨Z945,(R u71 Z2003 71),Z3246,Z4015⟩⟩,⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),(R Z1213 u96 96),Z2583,Z3545⟩,⟨(R Z496 u43 43),(R Z1423 u96 96),Z2809,Z3824⟩,⟨(R u1 Z795 1),(R u42 Z1707 42),(R u57 Z3012 57),Z3943⟩,⟨Z998,(R u46 (R u42 Z2124 42) 46),(R (R Z3314 u96 96) u112 112),Z4043⟩⟩,⟨⟨(R u71 Z302 71),(R u121 Z1258 121),(R u115 Z2674 115),Z3591⟩,⟨(R (R Z552 u28 28) u44 44),(R (R Z1528 u93 93) u96 96),(R u115 Z2843 115),Z3860⟩,⟨Z849,(R (R Z1824 u44 44) u52 52),(R u57 Z3116 57),Z3971⟩,⟨(R u6 Z1063 6),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3352,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1120 7),(R u48 (R u46 Z2450 46) 48),Z3432⟩,⟨(R u1 Z373 1),(R Z1344 u28 28),Z2752,Z3660⟩,⟨(R u70 Z676 70),(R (R Z1582 u93 93) u96 96),Z2894,Z3902⟩,⟨Z903,(R u7 Z1973 7),Z3226,Z4001⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1156 71),(R u121 Z2531 121),Z3505⟩,⟨(R u42 Z425 42),(R Z1374 u123 123),Z2791,Z3776⟩,⟨(R u71 Z726 71),(R u1 Z1656 1),(R u57 Z2927 57),Z3930⟩,⟨Z957,(R u48 Z2019 48),Z3253,(R Z4023 u45 45)⟩⟩,⟨⟨(R u70 Z274 70),(R u57 (R u29 Z1223 29) 57),(R Z2592 u122 122),Z3563⟩,⟨Z506,(R u29 Z1450 29),Z2820,Z3828⟩,⟨(R u1 Z806 1),(R Z1742 u100 100),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3947⟩,⟨Z1002,(R u107 Z2198 107),Z3318,Z4047⟩⟩,⟨⟨(R u71 Z310 71),Z1286,(R u115 Z2680 115),Z3614⟩,⟨Z575,(R u32 (R u29 Z1536 29) 32),(R u115 Z2849 115),Z3864⟩,⟨Z860,Z1880,(R u121 Z3136 121),(R Z3975 u62 62)⟩,⟨(R u6 Z1073 6),(R Z2326 u110 110),Z3375,(R Z4075 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4158,Z35,Z35⟩,(R u7 Z1127 7),(R u57 Z2496 57),Z3437⟩,⟨(R u1 Z383 1),Z1348,Z2760,Z3710⟩,⟨(R u7 Z694 7),(R u32 Z1595 32),Z2908,Z3906⟩,⟨(R Z924 u51 51),(R u71 Z1988 71),(R Z3233 u64 64),Z4007⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1172 32),Z2560,Z3512⟩,⟨Z450,Z1409,Z2796,Z3783⟩,⟨(R u71 Z732 71),(R u65 Z1676 65),(R u121 Z2940 121),Z3934⟩,⟨(R (R Z976 u28 28) u52 52),(R u57 (R u42 Z2072 42) 57),(R Z3260 u123 123),Z4029⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1231 57),(R u115 Z2632 115),Z3569⟩,⟨(R u107 Z513 107),(R u29 Z1454 29),(R u115 Z2833 115),Z3832⟩,⟨(R u65 Z826 65),Z1746,Z3096,(R Z3955 u100 100)⟩,⟨(R u29 Z1019 29),(R u107 Z2211 107),Z3328,Z4056⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1295 u28 28) u58 58),Z2688,Z3618⟩,⟨Z580,(R u32 Z1540 32),Z2862,Z3880⟩,⟨Z870,Z1892,(R u121 Z3148 121),Z3979⟩,⟨(R u70 Z1089 70),(R u48 Z2390 48),Z3382,(R Z4108 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4133 u45 45),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1100 70),Z2422,Z3390⟩,⟨(R u7 (R u6 Z319 6) 7),Z1312,Z2713,Z3645⟩,⟨Z619,(R u29 Z1549 29),(R (R Z2881 u52 52) u64 64),Z3885⟩,⟨Z886,(R u70 Z1938 70),(R (R Z3205 u110 110) u122 122),Z3984⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4163 u62 62),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1144 71),(R u121 (R u115 Z2516 115) 121),Z3446⟩,⟨(R u65 Z403 65),Z1356,Z2780,Z3758⟩,⟨(R u7 Z704 7),(R (R u32 Z1611 32) u64 64),(R u57 Z2920 57),(R Z3915 u100 100)⟩,⟨(R u115 Z937 115),(R u71 Z1999 71),Z3240,(R Z4012 u62 62)⟩⟩,⟨⟨(R Z189 u100 100),Z1196,(R (R Z2567 u52 52) u58 58),Z3522⟩,⟨Z474,Z1417,Z2805,Z3817⟩,⟨(R (R Z789 u96 96) u112 112),Z1693,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3940⟩,⟨Z986,(R u121 Z2107 121),Z3295,(R Z4036 u100 100)⟩⟩,⟨⟨(R u7 Z287 7),(R u121 Z1251 121),(R (R u115 Z2644 115) u123 123),Z3577⟩,⟨Z528,(R u32 Z1492 32),(R u115 Z2839 115),Z3854⟩,⟨Z840,(R (R Z1820 u44 44) u52 52),(R (R Z3101 u122 122) u123 123),Z3966⟩,⟨(R (R Z1054 u69 69) u93 93),(R (R u107 Z2221 107) u123 123),Z3339,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4138 u45 45) u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1113 7),(R u48 (R u46 Z2437 46) 48),Z3424⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1320 u122 122),Z2747,Z3654⟩,⟨(R u70 Z667 70),Z1578,(R (R Z2885 u52 52) u64 64),Z3898⟩,⟨Z896,(R u70 Z1950 70),(R (R Z3210 u110 110) u122 122),(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4167 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u121 (R u115 Z2525 115) 121),Z3498⟩,⟨Z417,(R Z1371 u123 123),Z2787,Z3763⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),(R u57 Z2924 57),Z3925⟩,⟨Z951,(R u71 Z2004 71),Z3247,Z4016⟩⟩,⟨⟨(R u70 Z271 70),(R Z1215 u96 96),(R Z2588 u122 122),Z3546⟩,⟨(R Z500 u43 43),(R Z1426 u96 96),Z2810,Z3825⟩,⟨(R u1 Z798 1),(R Z1716 u38 38),Z3052,Z3944⟩,⟨Z999,(R u42 Z2126 42),(R (R Z3315 u96 96) u112 112),Z4044⟩⟩,⟨⟨(R u71 Z303 71),(R Z1263 u93 93),(R u115 Z2675 115),Z3593⟩,⟨(R (R Z553 u28 28) u44 44),(R (R Z1531 u93 93) u96 96),(R u115 Z2844 115),Z3861⟩,⟨Z854,(R (R Z1825 u44 44) u52 52),(R u57 (R u29 Z3118 29) 57),Z3972⟩,⟨(R u6 Z1065 6),(R Z2323 u110 110),Z3353,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1122 7),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3433⟩,⟨(R u1 Z376 1),(R Z1345 u28 28),Z2753,Z3663⟩,⟨Z686,(R (R Z1583 u93 93) u96 96),Z2896,Z3903⟩,⟨Z919,(R u7 Z1976 7),Z3230,Z4002⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1158,(R u121 Z2532 121),Z3508⟩,⟨(R u42 Z431 42),Z1403,Z2792,Z3778⟩,⟨(R u71 Z727 71),(R u65 Z1670 65),(R u57 Z2928 57),Z3931⟩,⟨Z963,(R u48 Z2028 48),Z3257,Z4025⟩⟩,⟨⟨(R u70 Z275 70),(R u57 Z1225 57),(R u115 Z2623 115),Z3564⟩,⟨(R u107 Z507 107),(R u29 Z1451 29),Z2821,Z3829⟩,⟨Z814,(R (R Z1743 u100 100) u106 106),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3948⟩,⟨Z1003,(R u107 Z2201 107),Z3319,Z4048⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1291 u28 28) u58 58),(R u115 Z2682 115),Z3615⟩,⟨Z577,(R u32 (R u29 Z1537 29) 32),(R u115 Z2850 115),Z3866⟩,⟨Z863,Z1883,(R u121 Z3137 121),(R Z3976 u62 62)⟩,⟨(R u6 Z1074 6),(R Z2327 u110 110),Z3376,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4159,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1129 7),(R u57 Z2497 57),Z3439⟩,⟨(R u1 Z386 1),Z1349,Z2766,Z3712⟩,⟨(R u7 Z695 7),(R u32 Z1601 32),Z2909,Z3907⟩,⟨Z926,(R u71 Z1991 71),(R Z3234 u64 64),Z4008⟩⟩,⟨⟨Z141,(R u32 Z1174 32),(R (R Z2562 u52 52) u58 58),Z3514⟩,⟨Z453,Z1410,Z2797,Z3803⟩,⟨Z735,(R u65 Z1679 65),(R u121 Z2941 121),(R Z3935 u62 62)⟩,⟨(R (R Z977 u28 28) u52 52),(R u57 (R u42 Z2074 42) 57),(R Z3262 u123 123),(R Z4030 u62 62)⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1232 57),(R u115 Z2636 115),Z3570⟩,⟨(R u107 Z516 107),Z1481,Z2834,Z3833⟩,⟨(R u65 Z828 65),(R (R Z1772 u43 43) u51 51),Z3097,(R Z3956 u100 100)⟩,⟨(R u29 Z1022 29),(R u107 Z2214 107),Z3331,Z4058⟩⟩,⟨⟨Z315,Z1296,Z2691,Z3619⟩,⟨(R (R (R Z602 u5 5) u14 14) u45 45),(R u32 Z1541 32),Z2863,Z3881⟩,⟨Z873,Z1895,(R Z3155 u93 93),Z3980⟩,⟨(R u70 Z1091 70),(R u48 Z2392 48),Z3384,(R Z4109 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4135 u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1102 70),(R u107 Z2425 107),Z3415⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1317 u122 122),Z2721,Z3651⟩,⟨(R (R Z627 u69 69) u93 93),(R u29 Z1550 29),(R Z2882 u52 52),Z3886⟩,⟨Z889,(R u70 Z1941 70),(R Z3206 u122 122),Z3985⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4164,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1146 71),(R u121 Z2519 121),Z3483⟩,⟨(R u65 Z405 65),Z1360,Z2781,Z3760⟩,⟨(R u7 Z706 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2921 57),(R Z3916 u100 100)⟩,⟨(R u115 Z939 115),(R u71 Z2000 71),Z3241,Z4013⟩⟩,⟨⟨(R Z190 u100 100),Z1202,Z2570,Z3524⟩,⟨Z477,Z1421,Z2806,Z3820⟩,⟨(R (R Z791 u96 96) u112 112),Z1696,(R u57 Z3000 57),Z3941⟩,⟨Z987,(R u121 Z2109 121),Z3301,(R Z4039 u45 45)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z1252 121),(R (R u115 Z2645 115) u123 123),Z3579⟩,⟨(R (R Z550 u28 28) u44 44),Z1525,Z2840,Z3858⟩,⟨Z845,(R Z1821 u44 44),(R (R Z3102 u122 122) u123 123),Z3969⟩,⟨Z1057,(R (R u107 Z2222 107) u123 123),Z3341,(R Z4065 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4139 u45 45),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1116 7),(R u48 (R u46 Z2439 46) 48),Z3425⟩,⟨Z368,(R Z1321 u122 122),Z2748,Z3656⟩,⟨(R u70 Z670 70),Z1579,Z2887,Z3900⟩,⟨Z898,(R u7 Z1965 7),Z3211,(R Z3997 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1153 71),(R u121 (R u115 Z2528 115) 121),Z3500⟩,⟨Z421,(R Z1372 u123 123),Z2788,Z3773⟩,⟨(R u71 Z721 71),(R u1 Z1647 1),(R u57 Z2925 57),Z3926⟩,⟨Z952,Z2011,Z3251,Z4017⟩⟩,⟨⟨(R u70 Z272 70),Z1216,(R Z2589 u122 122),Z3548⟩,⟨Z503,(R Z1427 u96 96),Z2814,Z3826⟩,⟨(R u1 Z802 1),Z1725,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3945⟩,⟨Z1000,(R u46 (R u42 Z2135 42) 46),(R (R Z3316 u96 96) u112 112),Z4045⟩⟩,⟨⟨(R u71 Z308 71),Z1269,(R u115 Z2677 115),Z3596⟩,⟨Z568,Z1534,(R u115 Z2845 115),Z3862⟩,⟨Z856,Z1852,(R u57 (R u29 Z3123 29) 57),Z3973⟩,⟨(R u6 Z1069 6),(R Z2324 u110 110),Z3372,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4151 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),Z2488,Z3434⟩,⟨(R u1 Z377 1),(R Z1346 u28 28),Z2754,Z3670⟩,⟨(R u7 Z688 7),(R (R Z1584 u93 93) u96 96),Z2906,Z3904⟩,⟨(R Z921 u51 51),(R u7 Z1977 7),Z3231,Z4005⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1163,Z2541,Z3509⟩,⟨(R u42 Z437 42),Z1404,Z2793,Z3780⟩,⟨(R u71 Z729 71),(R u65 Z1673 65),(R (R u57 Z2929 57) u58 58),Z3932⟩,⟨(R (R Z973 u28 28) u52 52),(R (R Z2059 u100 100) u112 112),(R Z3258 u123 123),Z4027⟩⟩,⟨⟨(R u70 Z276 70),(R u57 Z1226 57),(R u115 Z2626 115),Z3566⟩,⟨(R u107 Z510 107),(R u29 Z1452 29),(R Z2829 u51 51),Z3830⟩,⟨(R u65 Z821 65),(R Z1744 u106 106),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3949⟩,⟨Z1004,(R u107 Z2203 107),Z3320,(R Z4051 u100 100)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1292 u28 28) u58 58),Z2684,Z3616⟩,⟨Z578,(R u32 (R u29 Z1538 29) 32),Z2856,Z3868⟩,⟨Z866,Z1886,(R u121 Z3142 121),Z3977⟩,⟨(R u6 Z1076 6),Z2328,Z3378,(R (R Z4104 u45 45) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4160 u62 62),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1130 7),(R u57 Z2505 57),Z3441⟩,⟨(R u65 Z396 65),Z1350,(R (R Z2777 u38 38) u62 62),Z3713⟩,⟨(R u7 Z697 7),(R u32 (R Z1608 u28 28) 32),Z2910,Z3908⟩,⟨(R u115 Z928 115),(R u71 Z1993 71),(R Z3235 u64 64),Z4009⟩⟩,⟨⟨Z161,(R u32 Z1178 32),(R (R Z2563 u52 52) u58 58),Z3515⟩,⟨Z459,Z1411,Z2802,Z3805⟩,⟨Z739,(R u65 Z1682 65),(R u121 Z2942 121),(R Z3936 u62 62)⟩,⟨Z978,(R u121 (R u107 Z2102 107) 121),(R Z3263 u123 123),Z4031⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 (R u29 Z1234 29) 57),(R u115 Z2639 115),Z3572⟩,⟨(R u107 Z519 107),(R u32 (R u29 Z1482 29) 32),Z2836,Z3835⟩,⟨(R u65 Z830 65),(R u115 Z1784 115),Z3098,(R Z3961 u45 45)⟩,⟨(R Z1027 u5 5),(R (R u107 Z2217 107) u123 123),Z3333,Z4059⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1300,(R Z2699 u100 100),Z3620⟩,⟨Z607,(R u32 Z1543 32),Z2869,Z3882⟩,⟨Z875,(R Z1900 u69 69),Z3186,Z3981⟩,⟨(R u70 Z1093 70),(R u107 Z2419 107),Z3385,(R Z4110 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
