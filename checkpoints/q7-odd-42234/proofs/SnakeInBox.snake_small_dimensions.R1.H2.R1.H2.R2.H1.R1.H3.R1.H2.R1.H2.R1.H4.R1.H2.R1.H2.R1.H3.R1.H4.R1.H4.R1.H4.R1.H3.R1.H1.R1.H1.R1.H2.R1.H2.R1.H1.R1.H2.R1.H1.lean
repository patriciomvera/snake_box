import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2307655 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 136901614280857) (lf 14832853149) (lf 3522875)) (node (lf 7969822190145161576596) (lf 140200686117039) (lf 15504007363) (lf 117659824472116)) (node (lf 6912532515) (lf 120410282221763) (lf 7584129101) (lf 119861129461846)) (node (lf 3691421747) (lf 119311307415701) (lf 8389615707) (lf 3691421747))) (node (node (lf 82814444134824463330082835) (lf 855787295844221098) (lf 69825364451415) (lf 3375461)) (node (lf 10805813403) (lf 106115691421881) (lf 127558718357668) (lf 126456051843126)) (node (lf 58827831894059) (lf 14027432133) (lf 132507192090799) (lf 128658162139236)) (node (lf 11363464596172608782372) (lf 122609976631495) (lf 14093884496544365527102) (lf 11363464596172608782372))) (node (node (lf 46732801155093) (lf 139101174472891) (lf 140202699579599) (lf 3252619)) (node (lf 12819095707) (lf 13624729795) (lf 62129454243941) (lf 138550948364346)) (node (lf 4094042157) (lf 16040845519) (lf 9372026984762365821102) (lf 139654083887216)) (node (lf 11437233557518980268054) (lf 14564384921) (lf 3162371) (lf 11437233557518980268054))) (node (node (lf 47832447049751) (lf 9298010295745849426076) (lf 122060287901856) (lf 1245208)) (node (lf 15235063971) (lf 125358554316997) (lf 1925227) (lf 1867876)) (node (lf 12819243183) (lf 14698586323) (lf 811059) (lf 12819243183)) (node (lf 3825655833) (lf 122610245001371) (lf 3162411) (lf 3825655833)))) (node (node (node (lf 13020446866) (lf 1531963) (lf 139103053766861) (lf 3195211)) (node (lf 1269787) (lf 140200551866551) (lf 1876069) (lf 128654940913716)) (node (lf 56628540203047) (lf 129206509461699) (lf 13429788193593710182444) (lf 131955757547606)) (node (lf 3959873587) (lf 972894631594852500) (lf 8523833403) (lf 3959873587))) (node (node (lf 14161191059) (lf 855786745484361882) (lf 14967070927) (lf 3539301)) (node (lf 10805813397) (lf 106115557171361) (lf 13208337187768711561254) (lf 138550679928886)) (node (lf 129204361732267) (lf 1695823) (lf 140203907735759) (lf 139653278580836)) (node (lf 101716973740197) (lf 999917878962176150) (lf 140203706269886) (lf 101716973740197))) (node (node (lf 117110136283283) (lf 139100906021037) (lf 14967087265) (lf 3473785)) (node (lf 14966841503) (lf 8338874188302428700867) (lf 7584161895) (lf 117660629778496)) (node (lf 12684992683) (lf 16174948559) (lf 132507192074449) (lf 12684992683)) (node (lf 855785096552530086) (lf 136903762026649) (lf 3416479) (lf 855785096552530086))) (node (node (lf 118208171532435) (lf 69823350956091) (lf 7181475939) (lf 125354526933016)) (node (lf 1351717) (lf 118211393151171) (lf 129207851638955) (lf 2031736)) (node (lf 16040452267) (lf 14430134467) (lf 1859763) (lf 16040452267)) (node (lf 66524816023605) (lf 999920078253867162) (lf 3424565) (lf 66524816023605)))) (node (node (node (lf 1679533) (lf 105016045559979) (lf 14832803997) (lf 3359063)) (node (lf 102814874558611) (lf 140200551833759) (lf 13134550210374361710628) (lf 139650057355316)) (node (lf 127005875364007) (lf 1053955576194228418) (lf 69826572574823) (lf 125358956118106)) (node (lf 12148170899) (lf 48934106488855) (lf 2072701) (lf 12148170899))) (node (node (lf 12013756563) (lf 33539064504365) (lf 17114587351) (lf 3342701)) (node (lf 14832345237) (lf 869299194305118368) (lf 128108608413863) (lf 116560715481146)) (node (lf 102816082649251) (lf 14027448519) (lf 131407411994799) (lf 138553901154406)) (node (lf 846777897163571364) (lf 1777753) (lf 8523849793) (lf 846777897163571364))) (node (node (lf 954848893111279762) (lf 139101174472877) (lf 14832836817) (lf 3359103)) (node (lf 12953329821) (lf 117111747289283) (lf 8121032805) (lf 128655746220096)) (node (lf 846773498580123812) (lf 5839167571) (lf 132507124957392) (lf 846773498580123812)) (node (lf 1515577) (lf 52232909905947) (lf 3178765) (lf 1515577))) (node (node (lf 963857191877664914) (lf 69823216705591) (lf 6913024067) (lf 136349643374616)) (node (lf 125905692565667) (lf 126457663250626) (lf 129207784521898) (lf 119860995244116)) (node (lf 8781505959783715651750) (lf 8043744303020015894674) (lf 1693419987324829752) (lf 8781505959783715651750)) (node (lf 8120705081) (lf 1810525) (lf 3359031) (lf 8120705081)))) (node (node (node (lf 1695903) (lf 105015911276715) (lf 139103053717661) (lf 3359067)) (node (lf 837756402579759250) (lf 9371810785588751483038) (lf 127558718603460) (lf 116560447045686)) (node (lf 126456052433063) (lf 761933) (lf 69826438291503) (lf 136354072559706)) (node (lf 12550824099) (lf 12617996333166656897046) (lf 16980345020) (lf 12550824099))) (node (node (lf 46730922074131) (lf 95509714830349899919622172) (lf 122610245099727) (lf 3424627)) (node (lf 10805829783) (lf 13356277955) (lf 1044962122311188646) (lf 126456320278586)) (node (lf 837765199746654370) (lf 14966972619) (lf 140203773452463) (lf 138554169589866)) (node (lf 1499191) (lf 66526426865689) (lf 8389599345) (lf 1499191))) (node (node (lf 30238650343447) (lf 7084401006900703232156) (lf 122060556402896) (lf 98966247473176)) (node (lf 2885984291) (lf 116561924366530) (lf 136905372803301) (lf 139650862661696)) (node (lf 7449468971) (lf 5839151123) (lf 1085498367650955440) (lf 7449468971)) (node (lf 66524279136309) (lf 121510733439131) (lf 3211535) (lf 66524279136309))) (node (node (lf 101715094462613) (lf 140200686117051) (lf 15772459235) (lf 102266661453876)) (node (lf 125355869642914) (lf 58829979607107) (lf 8389484645) (lf 131955623329876)) (node (lf 132504104607919) (lf 12544200349672429731908) (lf 16711876792) (lf 132504104607919)) (node (lf 136902151184567) (lf 12839492372788972978204) (lf 3506487) (lf 136902151184567))))) (node (node (node (node (lf 1335443) (lf 136902151184537) (lf 121510733455565) (lf 3178813)) (node (lf 972878684850667668) (lf 140200686117023) (lf 15504007331) (lf 119858847760436)) (node (lf 6912598055) (lf 129206375243971) (lf 7584129069) (lf 125358687682646)) (node (lf 3959857203) (lf 121510330671253) (lf 8389615675) (lf 3959857203))) (node (node (lf 10134659219) (lf 855787295844221082) (lf 69825364418639) (lf 3391845)) (node (lf 10537361557) (lf 106115691389089) (lf 1892455) (lf 128655075131446)) (node (lf 58827831861283) (lf 14832771277) (lf 140203907735783) (lf 131956697071716)) (node (lf 11363464596172608782356) (lf 122609976631447) (lf 17114710238) (lf 11363464596172608782356))) (node (node (lf 46732801187861) (lf 103916399665325) (lf 140202699579551) (lf 3375481)) (node (lf 14966579355) (lf 14161600707) (lf 66527500755045) (lf 139650460008506)) (node (lf 368677) (lf 8781650092566125297862) (lf 9372026984762097385646) (lf 138555109113976)) (node (lf 11437260579666835849238) (lf 136903762043033) (lf 3195139) (lf 11437260579666835849238))) (node (node (lf 100615582834835) (lf 9298023808193998979228) (lf 120960776274080) (lf 116558433779736)) (node (lf 11476983971) (lf 1630279) (lf 7181459499) (lf 1884262)) (node (lf 16040468655) (lf 14295916739) (lf 679987) (lf 16040468655)) (node (lf 8120639543) (lf 120410684874907) (lf 3244331) (lf 8120639543)))) (node (node (node (lf 147339658756124) (lf 94905178124558541550665770) (lf 139103053766813) (lf 3375445)) (node (lf 50031738724379) (lf 140200551866543) (lf 6778806309) (lf 131953475846196)) (node (lf 100617059360931) (lf 129207314800843) (lf 1957999) (lf 136353804124246)) (node (lf 12282405043) (lf 990909030104334484) (lf 8255266907) (lf 12282405043))) (node (node (lf 10403111059) (lf 1548349) (lf 17114587355) (lf 3359079)) (node (lf 12684894365) (lf 106115288670369) (lf 13208364209366475784230) (lf 139650191573046)) (node (lf 102815948431523) (lf 7449731143) (lf 140203907735727) (lf 128658296356966)) (node (lf 103916265447589) (lf 972895731106496662) (lf 140203706269886) (lf 103916265447589))) (node (node (lf 117110136316053) (lf 139100906021021) (lf 14967054545) (lf 3187075)) (node (lf 8191210140627843104918) (lf 1613893) (lf 8121032807) (lf 119859653066816)) (node (lf 11879686309) (lf 16174948557) (lf 132507192074417) (lf 11879686309)) (node (lf 855785096552530070) (lf 16711884953) (lf 3482023) (lf 855785096552530070))) (node (node (lf 118209782145171) (lf 69823350956087) (lf 6778806339) (lf 126454038577176)) (node (lf 3557072931) (lf 127008023044291) (lf 130857656139978) (lf 2064508)) (node (lf 12819226791) (lf 14430134419) (lf 1728691) (lf 12819226791)) (node (lf 3825639449) (lf 999920078253801626) (lf 3473717) (lf 3825639449)))) (node (node (node (lf 13691617436) (lf 105016045559963) (lf 16980353229) (lf 3408215)) (node (lf 120409073885339) (lf 7084410014100092207262) (lf 128108474425541) (lf 102266795671606)) (node (lf 100067236438178) (lf 1679437) (lf 62129856897071) (lf 126458467762266)) (node (lf 12550856883) (lf 47834326425623) (lf 2072796) (lf 12550856883))) (node (node (lf 7748434236364146507923) (lf 33539064504349) (lf 14967038111) (lf 3482023)) (node (lf 14832607389) (lf 869299194305052832) (lf 131407143526599) (lf 117660227125306)) (node (lf 129204361715875) (lf 14966989007) (lf 140203773485263) (lf 139653412798566)) (node (lf 846777897163571348) (lf 66526426882133) (lf 8523817073) (lf 846777897163571348))) (node (node (lf 954862087519248530) (lf 139101174472861) (lf 14832836769) (lf 3383707)) (node (lf 12953329817) (lf 125907840311491) (lf 132506789404901) (lf 131954281152576)) (node (lf 7449485359) (lf 6107603027) (lf 132507124957360) (lf 7449485359)) (node (lf 35737953558581) (lf 104576584825608357357961290) (lf 3195149) (lf 35737953558581))) (node (node (lf 963870386017198226) (lf 106115691405495) (lf 7181459523) (lf 138548666662936)) (node (lf 125906229436579) (lf 126458200121538) (lf 1071985919098699946) (lf 125358553464916)) (node (lf 7583834161) (lf 1744981) (lf 136904835801273) (lf 7583834161)) (node (lf 106115288719541) (lf 51133398294605) (lf 3408183) (lf 106115288719541)))) (node (node (node (lf 1695919) (lf 105015911276699) (lf 9298154428528259072156) (lf 3440987)) (node (lf 981871590655615122) (lf 9371810785588483047582) (lf 127558718603428) (lf 117659958689846)) (node (lf 10920940896786848202788) (lf 14027432139) (lf 132507192090855) (lf 138553095848026)) (node (lf 12550824083) (lf 12617996333166656798742) (lf 16980345020) (lf 12550824083))) (node (node (lf 46732801122323) (lf 106115557187765) (lf 140202699612375) (lf 3473779)) (node (lf 12819112095) (lf 13624713411) (lf 1071984270166769830) (lf 128655343566906)) (node (lf 1053937981860438178) (lf 16040714443) (lf 9372026984762366017742) (lf 139653681234026)) (node (lf 34638307680279) (lf 14564384981) (lf 8389599297) (lf 34638307680279))) (node (node (lf 47830836387863) (lf 9298023808194401697964) (lf 999920078052524192) (lf 100065759117336)) (node (lf 11208532131) (lf 125358017388738) (lf 131957033582820) (lf 1736788)) (node (lf 7449468967) (lf 6107586627) (lf 132506722107568) (lf 7449468967)) (node (lf 4362543159) (lf 121510733373595) (lf 3490067) (lf 4362543159))) (node (node (lf 101715631349911) (lf 106115691372719) (lf 15369789635) (lf 105565196386356)) (node (lf 125356406513826) (lf 12175328513094859710530) (lf 8389484621) (lf 136353669906516)) (node (lf 132504104607917) (lf 12544200349672429731860) (lf 136904768684216) (lf 132504104607917)) (node (lf 136901614297241) (lf 14832853205) (lf 3522871) (lf 136901614297241))))) (node (node (node (node (lf 1597587) (lf 864792845495992472) (lf 139103053766869) (lf 3350935)) (node (lf 972878685320454294) (lf 105015911309487) (lf 15772442819) (lf 125356405981236)) (node (lf 6912663591) (lf 129207314784459) (lf 8389435469) (lf 126458199326806)) (node (lf 3557187619) (lf 990910679573217476) (lf 8523833451) (lf 3557187619))) (node (node (lf 10403094675) (lf 855787295844155546) (lf 69825364418591) (lf 3424613)) (node (lf 12684861595) (lf 106115691323553) (lf 13208364209916567371846) (lf 131953610063926)) (node (lf 10994736874783114616866) (lf 14832738501) (lf 132507192058063) (lf 136354743648356)) (node (lf 11363446580124630417428) (lf 118211661586583) (lf 17114710206) (lf 11363446580124630417428))) (node (node (lf 117108257235091) (lf 103916399665309) (lf 14967087321) (lf 3408249)) (node (lf 12819095703) (lf 15235342531) (lf 7047274597) (lf 1572928)) (node (lf 11879686315) (lf 14027448525) (lf 9372022478413690945710) (lf 139654620758136)) (node (lf 11437260579116744491030) (lf 16711885013) (lf 3219847) (lf 11437260579116744491030))) (node (node (lf 118208171548823) (lf 1564735) (lf 1859683) (lf 117657945423896)) (node (lf 12013854883) (lf 56630687883331) (lf 131407411962027) (lf 1917034)) (node (lf 11745452199) (lf 14295916691) (lf 1666398938913718322) (lf 11745452199)) (node (lf 4362543157) (lf 999920078253867210) (lf 3375413) (lf 4362543157)))) (node (node (node (lf 1417373) (lf 94905178124558541550665754) (lf 14832804045) (lf 3391829)) (node (lf 50031738707987) (lf 140200551866527) (lf 55531981545509) (lf 136351522422836)) (node (lf 127005338427555) (lf 129207314768067) (lf 62129856929895) (lf 138552827412566)) (node (lf 12550840499) (lf 990910679573102740) (lf 8255266875) (lf 12550840499))) (node (node (lf 12013723795) (lf 35738222026805) (lf 14967070879) (lf 3408231)) (node (lf 14832378013) (lf 7121298999747529801888) (lf 131407277777095) (lf 105565599039546)) (node (lf 129204227498147) (lf 7449862223) (lf 140203773485287) (lf 131956831289446)) (node (lf 103916265447573) (lf 999917878962077846) (lf 8523849849) (lf 103916265447573))) (node (node (lf 117110136348821) (lf 106115557138605) (lf 14967054497) (lf 3219847)) (node (lf 10805829785) (lf 55531042021443) (lf 66528037642341) (lf 125357211287616)) (node (lf 12685025453) (lf 131955422773452) (lf 132507191877809) (lf 12685025453)) (node (lf 828762948696850582) (lf 1117012018962530456) (lf 3547567) (lf 828762948696850582))) (node (node (lf 118209782210711) (lf 34638576148527) (lf 6778806307) (lf 128653061865496)) (node (lf 3557138469) (lf 127008023109831) (lf 130857656139946) (lf 2080894)) (node (lf 16040452263) (lf 14698569923) (lf 15168323762) (lf 16040452263)) (node (lf 8120639541) (lf 990912328639266970) (lf 3506485) (lf 8120639541)))) (node (node (node (lf 148439304618014) (lf 103916399648923) (lf 16980353181) (lf 3424599)) (node (lf 120409073901723) (lf 9371810785588751548590) (lf 128108474425509) (lf 105565330604086)) (node (lf 126455515504802) (lf 6241755205) (lf 69826438324327) (lf 128657491050586)) (node (lf 12282388643) (lf 52232641372183) (lf 2072764) (lf 12282388643))) (node (node (lf 1220629) (lf 68723570860085) (lf 17114587343) (lf 3359091)) (node (lf 4228112407) (lf 869299194036617376) (lf 1071984270166999238) (lf 119859250413626)) (node (lf 129205167055019) (lf 16040730831) (lf 140203773485231) (lf 131957099724906)) (node (lf 828761849185206420) (lf 48934106603545) (lf 8523817025) (lf 828761849185206420))) (node (node (lf 954862087519273109) (lf 139100905971885) (lf 14832771233) (lf 3408255)) (node (lf 864779649745649816) (lf 125908377182403) (lf 136904835916005) (lf 136352327729216)) (node (lf 3154468903) (lf 6107619411) (lf 1085498367650955440) (lf 3154468903)) (node (lf 3825655861) (lf 104576584825608357357961242) (lf 3326221) (lf 3825655861))) (node (node (lf 963870386419859607) (lf 106115691405487) (lf 7181459491) (lf 139648178307096)) (node (lf 125906229502117) (lf 126458200178887) (lf 7584178277) (lf 126458065109076)) (node (lf 106114751783085) (lf 46734814781461) (lf 16712007896) (lf 106114751783085)) (node (lf 136901614297269) (lf 68725718605909) (lf 3424567) (lf 136901614297269)))) (node (node (node (lf 13825851550) (lf 105015911211163) (lf 1826911) (lf 3342685)) (node (lf 1946378261) (lf 9371806279240076607646) (lf 1044961022799544484) (lf 119858981978166)) (node (lf 1400875) (lf 13758980293) (lf 140203907735787) (lf 139652607492186)) (node (lf 6863008549520194945170) (lf 122610110882003) (lf 16980345020) (lf 6863008549520194945170))) (node (node (lf 29139004497941) (lf 106115557187757) (lf 140202699612367) (lf 3506547)) (node (lf 14966595743) (lf 14161584323) (lf 1071983720075411622) (lf 131953878499386)) (node (lf 1053944579064422562) (lf 14966972615) (lf 9372026984762366017710) (lf 136355548954736)) (node (lf 11437260579666835947558) (lf 136903762043093) (lf 8389533761) (lf 11437260579666835947558))) (node (node (lf 47832447000599) (lf 9298023808194401697948) (lf 122060556402848) (lf 102264782405656)) (node (lf 11476967587) (lf 125358554259650) (lf 136355080093924) (lf 1753174)) (node (lf 11879702699) (lf 6107586579) (lf 1007715) (lf 11879702699)) (node (lf 35737953558553) (lf 122610245066955) (lf 3375401) (lf 35737953558553))) (node (node (lf 101715631349909) (lf 106115691372703) (lf 15369789603) (lf 1474612)) (node (lf 125356406571173) (lf 113813212455107) (lf 8389484589) (lf 138552693194836)) (node (lf 105564995961004) (lf 12544182333624451366932) (lf 8523849851) (lf 105564995961004)) (node (lf 106115288703129) (lf 14832853197) (lf 3391803) (lf 106115288703129))))) (node (node (node (node (lf 1597603) (lf 1116994424628740248) (lf 121510733455517) (lf 3547567)) (node (lf 972878685320454292) (lf 105015911309471) (lf 15772442787) (lf 126455917625396)) (node (lf 56628540137507) (lf 120410416439491) (lf 8389435437) (lf 128657222615126)) (node (lf 3557187603) (lf 990910679573217428) (lf 8523833435) (lf 3557187603))) (node (node (lf 12013707411) (lf 846779546229620890) (lf 14967070935) (lf 3457381)) (node (lf 14832345243) (lf 106115557171377) (lf 13208364209916567371814) (lf 136351656640566)) (node (lf 102816082665643) (lf 990906280989769924) (lf 132507192058031) (lf 138553766936676)) (node (lf 11363464594523139899412) (lf 999917878962176198) (lf 17114579134) (lf 11363464594523139899412))) (node (node (lf 117108525670547) (lf 139100906021045) (lf 14967087313) (lf 3449251)) (node (lf 14966579351) (lf 14161633475) (lf 66528037642343) (lf 116561118134336)) (node (lf 11611234469) (lf 132505178595533) (lf 1974385) (lf 139654889193596)) (node (lf 105015777091735) (lf 14564368537) (lf 3227907) (lf 105015777091735))) (node (node (lf 118209782161559) (lf 35738356244535) (lf 6913040483) (lf 119856968712216)) (node (lf 8338730055520019054755) (lf 56630687948871) (lf 131407411765419) (lf 1966192)) (node (lf 12819226795) (lf 14698602707) (lf 1859795) (lf 12819226795)) (node (lf 35737953542169) (lf 8191345281055680184474) (lf 3391797) (lf 35737953542169)))) (node (node (node (lf 1679517) (lf 94905178115550791936065562) (lf 16980353237) (lf 3490133)) (node (lf 120407194837147) (lf 140200551833775) (lf 7047258149) (lf 138550545711156)) (node (lf 127005875298467) (lf 981897982156300482) (lf 69826572574827) (lf 139652339056726)) (node (lf 12148170915) (lf 52232775720983) (lf 8255135803) (lf 12148170915))) (node (node (lf 14161207443) (lf 68723839311931) (lf 14967038159) (lf 3457383)) (node (lf 12684861589) (lf 869299194305118384) (lf 131407277777063) (lf 1523770)) (node (lf 129205167038635) (lf 14027448523) (lf 131407411994831) (lf 136354877866086)) (node (lf 101716973625493) (lf 999917328870719638) (lf 8523849841) (lf 101716973625493))) (node (node (lf 810733705035423890) (lf 106115557138589) (lf 14966988961) (lf 3416479)) (node (lf 12953329823) (lf 55531042086981) (lf 7584161893) (lf 126456722931776)) (node (lf 12684992677) (lf 1728595) (lf 132506789224625) (lf 12684992677)) (node (lf 855784546461073558) (lf 1794139) (lf 3383707) (lf 855784546461073558))) (node (node (lf 819742003801809042) (lf 34638576148511) (lf 7181492323) (lf 131951596797976)) (node (lf 6778429477) (lf 117661570228418) (lf 130857655943338) (lf 117661971955796)) (node (lf 16040583343) (lf 14698569875) (lf 2039929) (lf 16040583343)) (node (lf 4362543129) (lf 999919527894007962) (lf 3522869) (lf 4362543129)))) (node (node (node (lf 1433759) (lf 103916399583387) (lf 139103053717709) (lf 3490135)) (node (lf 120409073868947) (lf 9371810785588751548574) (lf 128108474179749) (lf 1490998)) (node (lf 126456052375714) (lf 630853) (lf 69826438291535) (lf 131956025983066)) (node (lf 12282388627) (lf 12617996333166656897094) (lf 16980345020) (lf 12282388627))) (node (node (lf 29138736029715) (lf 68723839311925) (lf 17114587295) (lf 3391859)) (node (lf 10805829787) (lf 869298094524989600) (lf 1071984270166999206) (lf 125356808634426)) (node (lf 129205167022243) (lf 13893198023) (lf 140203773452495) (lf 136355146301546)) (node (lf 846776247694688404) (lf 66526426882073) (lf 8523751489) (lf 846776247694688404))) (node (node (lf 1237015) (lf 139100905971869) (lf 14564335777) (lf 3441023)) (node (lf 1335331) (lf 125908377247941) (lf 136905372803303) (lf 138551351017536)) (node (lf 4228243499) (lf 5839151171) (lf 132507124760752) (lf 4228243499)) (node (lf 31339772813337) (lf 122610379350219) (lf 3162383) (lf 31339772813337))) (node (node (lf 963870386419851410) (lf 106115691405471) (lf 15504023779) (lf 100067638165556)) (node (lf 98967590576290) (lf 58829979623499) (lf 8389533803) (lf 128657088397396)) (node (lf 132503030849709) (lf 51133264076821) (lf 16712007864) (lf 132503030849709)) (node (lf 106115288719513) (lf 51133398294557) (lf 3473719) (lf 106115288719513)))) (node (node (node (lf 1812111379) (lf 102816351084699) (lf 52232909938767) (lf 3514795)) (node (lf 4093878293) (lf 35738356260913) (lf 125909249589412) (lf 125356540198966)) (node (lf 58827831877675) (lf 14832738507) (lf 132507192090831) (lf 126459138850916)) (node (lf 1482805) (lf 122610110881991) (lf 2089087) (lf 1482805))) (node (node (lf 46731190542357) (lf 106115557187741) (lf 140202699612319) (lf 3539315)) (node (lf 10671579287) (lf 15235326147) (lf 1908841) (lf 136351925076026)) (node (lf 3020251173) (lf 16040714439) (lf 8855513644349823500462) (lf 138554572243056)) (node (lf 11437260579666835947542) (lf 16711885015) (lf 8121098305) (lf 11437260579666835947542))) (node (node (lf 47832446984211) (lf 9298023808194401632412) (lf 122060556337312) (lf 105563317338136)) (node (lf 12013838499) (lf 1026937276964839618) (lf 136355549880550) (lf 1785946)) (node (lf 11879702695) (lf 14430150867) (lf 811091) (lf 11879702695)) (node (lf 66524816023607) (lf 122610245066907) (lf 3522857) (lf 66524816023607))) (node (node (lf 119309428007061) (lf 140200686117047) (lf 15772475619) (lf 116560312827956)) (node (lf 1368103) (lf 120410416455883) (lf 8389533797) (lf 139652204838996)) (node (lf 1466419) (lf 121510599237829) (lf 8389615723) (lf 1466419)) (node (lf 136902151184565) (lf 16980353243) (lf 3440955) (lf 136902151184565))))))
set_option maxRecDepth 524288 in
private def p2307655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2405883848ca706441b2856c8c9f16042c186b48c7b000c0c8863c8c9b13fc342464b801e02621c9c61909520e4c0e0460581ba1812323c0ef0ef9190634f81fb0cd118fe1eb84ea8c7b012431dc1b50366053c07c46398306079407781a08c3f0c341644605828e03da005c6050015000632080008c13193430445e18c9617822edc6470bb51866327885e8bfb193c2fe45d58ca61752303c6530c31180630386008043187c01046178c3e185a2b2c63f0ac918d631e85648bb718e42b245d58c6a15922e3c63b0ac900862ed80208017175400540018b8e00022eec4870bb9047e2c6811e90130dbc404410f832a043a3ffc4830ffd222e0ff87ce90870c7442148898022098a3c1c30b07c90f3622f845901a60f3231bc64f0c6e1e0a443c30b09d52216185847f0a5e13aa441c1d70ec5220643686f88bd3191c2f4487f81420ac22ebc31d093100562eb801490fb10ac2d3445788ae156a3e6c7cd044121ee09a822090f30394071822090ef01743314875828e0882439c4f90ded21c609b822090df0d9c2b640cf819e0254065486d89ee1bda433c6f910ce1bf2435c3550de121a60b284ec872b0e540e0486789fe1bca432c18904e20832087c10f039d0a5e06280c90eed0a5614b80170529202e241880a8833106420b801290c7104c20a801284b3003c008825890c306d40d880af00a1076e0ed818904ce06f242fc6370ac9217628e885090b714ac42cc28b0b49215e220876a8f4f2144294852b0a46007422185a7017603143d348558b4e0a0c00e48538522169a428c4310b45213e0c181810d2521361af83bd070d212e00e87710886169a424c0c5075d211e002800703390b1e1f483eb058e0c42422c46708d21caa2ebc64b0bad210e15d83109083060c0d0483f8326073a41ec13709e120ee29685a28c4b191c312483988de145440d45fb8c0e17ea41bc031013120d60c9856c833b06742b64833831a1f52418c4950ad9037e06f849e905f0b8c1cb4633832215b2307c35f074d17b630785ed03451836319860c905b19142b84809800a025c404482b89aa11dc24d4829878a15e2413c54309d520960c68222904706040d0482184ca16923dcc7b90341207e2728228903b01040d2481b820a129a2e4c1050aca129c2e486369033195c2fac6470be9205e30b861f0bf1184602e83988b9f182c02e85cf0c220e62408c811034520561f8845e90270d441bc48118fba1792407c36f01311d3e2b2874f0ae1203608784bc9017043c25c480986220fba403c189037d201602e8267037d200e26b8576900310142c947b780ba07022e8c181037d00f601e81a287ab01043db41e983d2060c11681a085f3174400542f786a201041bd41238082068a08fc11f02460f541e9808b011a0be417b85c084bb0aec18e82de84b70974006825a8f570d841f442538b2a1eac12947998696156a129c2530f311ffe293810d096d1fee3fd87fd8826164a3fdc5930b2a10543cc47e985da1fa23fcc32505b11fde25a87f58972149c08947f3877e1b72267c6e7099e1b823f8c5270ab109462c9859504a2102a3f7c4c50dc5174e05c80c50565102e20585d28fdb09fc2d346338c6615c23f5c47d09351fa629284b48fcf0b5424c47e581e6126a3f1c14f00251f8610085768fbf14742d147dd8ca618423edc2010ef11f6610087d7878615e23eac4790ad91f4e1ff85988fa30d3c1d747cf831a08ec0d847cd8ad213b23dfc3670f7d1f2e15c82f0848f091c2cd45df812e08a22e6c5cd0bbd1f2623384a48f8f119c25447bb84e61eea3e2c4410f8714dc2d1460382d6007211cc60304711f060ff85788bcf193c2f347bf884e0ea2311c64f0c451ef61a4855a8f77064c0e547b9845616523dbc35106f91ed60c581f503951ece2b285e50ca618d23d8c4310b4d1ebe12085948f5b148c2d247ab882e164a3d4c1f50af11e9e1df843108c20ea41d6836906620bc23d2c3bf0af117262e4862c8f470d7c1dd87a188620ea23cfc2470b291e761b083fb07d117be2e685ee8f37148c2d1479984a2004a3cbc60f0bdb187c2f645eb8c9e18322e5c5cb0bd5194632986508f2b10ec1d74793878a15d23c8c1f90aed1e3e0fc85788f1b13542ba478b881e164a196c2e7072e0cb425246158c2a191c32b478983fe15da3c3c3bf0ae91e1621984608f0711bc2b2441f86aa107c17383968f03190c2b8477f89ae15d23bec183046a0682315c6530c551dee19280128ef30f2c2bc424f849e0934009477786be0ef41d44775867e15722eec13709e515760b7801c82e7074c260855d02e6041407784a7023618ac32985dc8ee70fac10985968ee30a343b7c28b00391db623e856c8ed714a42d146338c9e19122fbc5f70c5f18cc31747698676168a3b3c31f0b25140e2e885028ecb088c06483e88c4f025c1f445cb8b96189a3b1c05d037d1d8608281bc8a07140c005475f8b92179c0d1475d88fe15b23adc0f7093d174e20480128b8b002c2e285d28eb314342534757890a0c3427845c18002002c2e0864b0ba117c632985f08eab09242cd4753861610f41f245d9831a08ec1114107820e04242e1c001002a170c32685d88ea3176400a474f8c6a194c321474d857e0aec275474b83e21a523a4c7490e4a1cbc260873c8e931d2438f84c70e451d2626184cd0e59) (ReplayFast.packedGroup 6 0x16824f7c4ff0d1d27b634585af0d2127ae33c81890ced27a618f831093cf031414949e5805602624eac5a713aa168a4f1c0af04c5278611480e30229277e0b384ec93bb0a3c4ec49db888225c24ecc5350b49275e0b7853e8ebf1d7c3b149d5818a1dd24e9c16d003926ce03683a8923713e427f87070a3a1c2245bc8b70e4d172626485c88f2f0d4c3cb42fd890a0bf22e0c1810b8114f605180128a7714ec00d853c8f2f060c3cb42fd85fa246a4a4c183129117060eb85c091a7162c46948a38682228a086c483021921962c48864907b121c41e497f8a5a25fa48fc3bb123d260e19b89b292f303744c1492f805624ba326c64d0d1522de45b87388b3300ac4bc4241848216624e8c1f50aed273e00180f310c1208e0e98822939b06642b649cb81b612e24e4c193051207224d5c18b10c226ac00181cc938f13643c449c58082075c0d149c381ca044a4e0c0dd01f11e561b38794900f099c40349bf83020702441c181110526f645c87c1009d26ee002804e93731e3c3eb806e936f119c25347cf83161f3a4dac19310dd26ce16082f0936313542bb405b80b610941cc462786de189a4d7c051036d26b618683e4935706d4011886093530b1417849a7812e089a4d2c2bf05bd268e04b83ec93430afc16d48f7831223da4cfc619133b17cc3b1499b86c215b203bc087010a008c03b496b80960e1a48dc2d309d60cfc16449158e9a24522afc6930d8620e435d41cd839a25ac0e5439b831a06c4122c243048a004a1cbc19906b3066c00441018c561f7448d83970736145c2af835706b2040248dc62b0fba246a17bc3b505ed266623e849e932f0dbc4cac36d0011264e2c98863049216524c8c98f0dae16d43a3498f8b5a16ec36c493d86c224f43d5402f805e22424c6c56b039207340628070931702bc0274989923206f40df810500ba19aa48cc70512321aca4c3c0b3014e08924c2c31d061d260e0a38138930302a4159497f88fe12f24bec0f9036d054e0818153094d22fe1e588be928711fc298894292f714b42d24979817e01c24bbc15f056925d61aa8421073125ce1a4855092e314cc2d1496f87ca0d04275496d8082257a4b5c16b02290ab60fb80d3055925a621a85a292cf15fc31b4965876a18424b1c2f10759258626c857492bf0d4c1fa837a92bb04d4114495b82de0a6a47dc135051608a2076c0ed11f5256605c807692af162c23786348bdb01041da85ed05ed255610285788b9f0d4c1da82f70842173a499c1051265254e08984bc92a30d841c5494986a625224a7c2a308b92536101877892970a0c21b85a6929301043cb49478506169a2e4c50d08de17224a2c27910f9250e09a84ec928309ac0de493f886a1daa408c3bf0f8117061a883b50082204430842cf84f2169a080c4a900b60402166c2cf059a170249ec33907d924ee0608292927302ec2d3408d8776023212bc25504ae004a3bdc5950b26095412b877a8c37092430d4937837e24d62fd8564923b0d441da891c86fb0d441da80410bda0df2499c62d094d1d7e3af85f29263088c0a482288ac315840d048d9817a0352236c47f11b1061623681850c311f3e0fa81c88f2f08d41fa81a30f2e0dea0fec1fd0f9d24be05f806e830f12042418008806f00dc0c381a28eb311bc3ac492d8a3612da495c3ab067a1f2a47fc3c50f1d172e0d285cb11fd24a62108702924f05ec2ab413f81b204fc092492589ee1cda040c0d303ee0202091c1e7024521364268389081a0ae416d492386c20fec1c34921881a0b6a48fc40f011b0d7c1c3403b87fe164a010c353030600ec046802091f3060c11988f8923b01041be491b894a157c1cb4919820a22aa48bc2bb122b0c7416d491388ee137a488c1eb0245233e27f86688b8b07ac01e88cf0b89241648283e4921f127c486c60509e1242e1b781970ad92426243856c920f06543b6490581860fb2481c0a3004a013a480c0a3071500f60c18233007923160c488c491ff119c262849091fb13643c848fb81d6170247cc043034d23561b383c311a923de31785c691eb11a434448f38d12143c34548f185b2127a477c3510e1d23b636c82670d55056e176801c82a7054c0ad811a91d70de423282cb093d23a6391850f0e41239e368850f0da52396234870691c7080c0fc865a8faf080c3eb48e186a20e6246fc479093d237623b84d30935236e19c884291b3146c25a48cf8306233a46bc1a506eb157c1ba84908103019c04048d580ce0ea2469c47306b70d6c30c4101820604042e148d185961262467c23101da068230dc4190b25047e2ff861b023e082a466c11301b6126a465c4d9093523261388760918f080c2bd48c584e206fa461c57903f207ec32f48c1879222fe0fd8578917b02342e048b9879222e245dc1830c3122e61018578916f13d439f48b583f615da459c6190ca922c61f8859283e307c40f6867a915f078c0f686768c7308b431c48ad8b12161c35a48ab831206f2094c12909dd22a635184f90d3d229e0b4816d01cd043608684bc914b04dc27648a3867213aa450c5830afe1aea44fc4f70cdd22762c0857f0e2909a613482710d29226e061809891331cec27c8728911f223c39a84f90e45225e243818f0ad922562c1857d0d85224e1b184850ad922460638070911f13dc27f8720911b1a7c323867690bf)) (q (ReplayFast.packedGroup 6 0xae41774ab788562ad62cd8ab386c2245c1f24a8981f605422cdc59b04ba2a0c16e836d151200723acc1050eb12abe214801c8b37164c2cd4aa9955216242c286ba95531b0c2c6873a8b37166c44744b1804a12c2300c6010ac92a6e45086c10b1a1ce2546c18914b70d442e44907924a1d0a45bc5790546118a2cdc16f02c2166c2ab464b85ba0b84002864a8b370c84170425f801e004412f43e787ce2a34558801d120e22dc54d859a916f11f424b8aa88b37241c1f38a8d156200741458a770426166c13a816102de001c52d88b6955b1d1c39f85b70dad296e2ab832105b5241e1f38a8d156200740b3816f06c22ab423e849709da2abc4218a7707ca241c052859b078a00740b781610856112c2ab85b38dd216cc2d68a5a8b671d1c2d9873e873f0e7c1774ab1819203043d54aad95362ab2557c36100060e1c2588a76955b005c546800700060b6c007809914ed2aae0b0816f0aad2a6e2438aa0951b0f9c0038a9b151a11f424b8aa9003a025406483eb10860c1416c4aa9833205ac553c13101cd2a96146801c916f2a2c45b87738b5e288a2bfc57f0ee52a6e1f38a9a954722542c486c0954305bc4ef4a9f8e8e2a7654e87288ee71dcc3a34a9d89fe1d0254dc00705ba0b6423e8497001e0c74483c9071507032406083ea920f000c00e86030132059c1f6856b01cd1db636086b709f21aea258c0a301310f9e2588a830eda0f9c1b080190036241c14e43e7803212c43b68361000e000c16d800f063a02641f34a8395061db2072c4bd01ca15b23b6c0070eda0bfc16c4a9989ee1d0a54bc083010a02a402944a788de129a54ac6f906a21c22549c4f706a21c1a548c24f03e606c2547c6b306a21ac23b6c0190962001c00182d9001e02643b649918132003c16c498f887a0faa3b6c42907d50f9e21483e68963066425883610eda12c400382db063a0d8454446258c4a1b8449ec8450923124427c80ef0d111dce2be85850e7112c649e80070962136416e44b1885224f454684b1000e0b6418e84d3092e11f40cc801b0ee60fac10e80e7023209cc437c98f132112c621e852910de12c2546c00705b92a2e44c8746951310a41f2409f8e4e1cc4354868f0302027a543c4830ad9227e44f866c94ff04640734845908a1c84237871e94471d042d886d28aff15f42bf873a927b066449e847d133610a45114925924a1cf2511c93d10de125c23e8a230332001c16c84b1063a20f41f5853b043a12bc073486f88fa0664437493d951224f41098a7f06162a1a53fca89127a084c2cd8a7e9513097441e8593111d2a1e2cd888e95031bcc37b84f50df1288e21e8a810ee71dcc17f8a2295032a0424b847d087a0a240cc801b0f860464073821d0ed20faa542c73f0dae16fc3a144b1892e11f40cc800705b20c7419083eb0686087417984b101cd2a065408a83887a0d843b483e49503097453fc83d111d29f61b082dc911f223c45b4a7b86420b62083c107037926b606280bf045109be1b689ac84db09b4137875094f30c84192846294ef0d8449e884307d905162ab815d0289263e4c786d50b621d12096c12d09e129d629685aa832306440044a7389ea1a9245ec6a509fe1aa2045c08b117922a645486a894e310c43cd4a6f8d7613dc35e4a6d832a0022535c06707820eb43d885a305221dd2534c52b0b49299e148801c94cb0e2442f804e90e71bf443986f294431c2451087028f2f010435687970dad298e175800894c30ee43304a5f84e6088a52ec34d08c5296e2dc874094b3112c2ab4a57888a164a52ac3410192157213ec27d04f60072529c91f081e06b42ce4a5189f21c7a055c0ab01a9293e2dd8730949b13fc3984a4b90c2014400680f8949313e43724a478dca13dc3734a4586620bba521c0f30369290607a849e947f130c0ec8570947b0fa41f28093060a004a51dc36f0011183e1de860e91b3118c46c84588d6b16342c586b4947313dc3844a3783fe20a251ac11d09d928ce31c84670f6528c64fd852b0a5228be4a5801c945b1c34515c5bb0d9104ce099801c93f7168c2d280c9086a27ea514c5390b49289e27b8706944b08fc11e80129447166c125c24b0492004a510c4ff0e19287e2b384ec8833164c2ca82490831287627c87069437159c29b85ab067a12f250cc51f0a42007250bc4d109961c7a50ac4070806004a509c0a50135284623d847d001118a612b85948b9b10f4254c43f00390cae2d289d3039d0a7e22e846106460d3211cc4310f62168c1468775074e0eb41b5806e82a70cec1b383ef0f2a0f940a0c0a713c9046e2dc85bb0da502d6011806e813f075408284c508ce03bc24886210c5218ac2f885cd0bde26dc25481bd0382054c08d81a1034a0cac05a8141053e027c00a8238941f05b408947a1877e1e82206c40d0822004a38ec40307d9161e2c387470b021c722c3c57d0b0e1c6a506c73f0afa1d0209cc4f109d605a409c4a0b8b26165412a8862941313ac277848702ce04e24c8c9910e85281e29c85aa93cb02fc4f24a0589a612da501c12f09d915560b0855493df27bc3454a018a2a1a224f7c9ef0d0927fe148828f0039178627b868885f3178417c474f88d21d3a4fec28313f70a0400e49f9818a00ca0e2c271031207124fbc34d08b105160a2817c93eb113c2ab49f3877e0e9a4f8c6190caa) (q (ReplayFast.packedGroup 6 0x21bc0fec18d047607f44d74a93907a0022436ca95152621b22a1c4eb14da150a579c2d90642280621584588a7b063418e825d048a125c11088251412025c29e812b1401206640c8b19078a248c5808af306c2245c4f54b1985ba2c06580880116021fe42c94b01903213645808acc904f29b44b78826962f08d44884b1595921baa31cc3cb0f8106d638f86cf0c721a1a070c18b03ea06d42b680e10c752c4e36782670d412c460db81b10402014240cc8191619076e08281da961b164c5864b0f8a9e0ad24b5c3c712d52c365808ac496170cf4178402b80560022476c8ed0d852c2605f83ae91df23bc37f4aff885a0fac05b845e92df0c2c4b7467182ea0542130c14d04c10ee600e8aff00110ede2d58af907d5055e0ab870b0df60ed4338415787721bbc1db8662824b083c106815702492c1e0b085a6960b14742d4487f814a21fa581c6b30d361b2413389189603058443e4aff8ad6042c0e74981815e260257ec6d304ce1a9257dc01d021a0022539c69f14e61a8a45ec8bd0d3d29b6275816909e10f5638686fd0d1e0f543394197832e29b257cc33b108509ae356826b0d252bbe0118008955b121c09984ec825b121c0964047808e00224f5c3e5155a0fb2427c84f13d52b9e0e480090216007256cc2710d312ab606184b0853b21bc5578527053925663818a1d0e1918f636082710d51020e043863d12b2020a555c91705b60c941f24a838a560a760bc855684b7099c3664161853a0c9412d8aab15b20db415d82bf15de2ac4541849709b22b9c5728161003a10a4556424984921444287872a84931cb428a873482c309d40b0824914452bde0ff81b295eb10a41a14af3864a0fec16f40fb831a03ea578c4d905b52aae12d829d08162b6412d836d15de2ac415f82bb15562b9c2d9416182ce05840a84ae786da2bb45564aab9506125c12d8ad906da2bbc55882b905760a74192840100262b9c1b683ef043a084c0a8854f15551016202888e95df0afc15d836d09e22a843a6821d158f0fbc0648ac695db0a2c21e801c95d704bc2784aad955a0fba574c6ff0e1e0ee43064aab82a22aac2a5834300392ac60648ab091cb239438140fb833203ea504c18d14112b8e550812f09da13c418585429147031400e440b88161f4e12487d284b70a74541849304b62a8456c88a307cd2b861eb84eb0682150a40cc3fb0ff10f9e1b683e6832315b444b819087cf001418683e684b72a0c24b829d064a0994570841d01922b6416a8ae315522ba426c84d5084e10a4200844907fe111400e801302ce05840a88aeb04b609ec1508a5b0dce01dc2d7881895d71ea4127829495d32b8c570829d07fe16cc0648ae78852111c555801c95cb10040094ae388562b8614e8ad9000a0db415d83e695b30a741fd8ad895bf13dc35d4add8d66017432e4adb82de168a56cc7f905392b5e15184609523062c54843b987720ecc332460d8c1a204a3b4c76910852a16542811b82361cf42de86d495ab046c36b85bf0e7d2b4e37e822f0d8d07ce0c581f295a308d4117867a956b00cc0044a83853a0fec5414ab388ca12f442243e787ce0fba558c0190182210c1f74a83853a245619282e08f0702ec23043e7814e030404c429d853a1e0c1f38493154224545588aaf06c21eac10d87d4922b2454064829d07ce124c5508aae922b1e0c14e8abd1229282612281b687cf1e0c1f3829d122e295455a43e795661e0c14e83e704ba2a0c4d1891514122ad4563c34100392ad627584ef0ace08741f64a0982de1d34004491587ca0fac2b3821d09e11e0e48a8a0905aa0f9c558829d09262a845578aa10f060022504c29d122a124c5508a0911470324451801c94130a7448a849307ce09bc504478386de1e0c00e4a09957a2b1c16c491587ce0a745048ab3122a0f9c14e8a0915622aba48ac29d02de245455a4a0984ba2a0c55a801d132e0f944518341134a00445044ac7802204e255ac16f02522822556c21b0ad9166e00e842913210a761f3829d092e166c5568ab5155e189c4ca89918c4e2642556c01b02ce05844cb884313460fb4004821301260b4c55649a386de268a2cdc5930b360a745638acf89b22b363758acb8dda2b262d786e695272a4c54a4a5b8d861cec37f87410d221ccc38786ab0306296a344c6810d1619e433b86890cfe2a343434ac78b362b163748ac38dd616b4376455f8abe1ae2560c4d30b652afe1d986da91e723cc3484abd863a0aec16c499194020f922cdc29d07ce26441b0829d09260f9c2cd4991956a124c4c8859a9233246434d499186da0dbc500842b13212ab60a8801294472ab451187730b7a1b6255bc4f70e79166e215859a956b00644218a8294b31cec27b87409337006c149499193220faa2cdc56d07d20f940188a00853b166c14e83e714ee025c10d8009057e266a500c2bb00110a762c9829d111d06d60c581b4927b2804343429d8b362ac455b893d053a05bc55e816114b22ad240cc7390d521a3c38687310ce6145444188190b412ad61b08a7709620e1a49ec93d0b362ac413d8aaf156907ce0f9863a927b223c2cd8ab1156e0a6455e841d02c205bc14a8a9b04ca0b2c25f8a59157e135c3d486eb127a1b342d88728927b24f43108651113216c42d086d10a2a1b3a55fcab710dd2af62cd836100362aee42183e49573) (ReplayFast.packedGroup 6 0xfbc053801305ae1f4c10a804d064a2af415f82d906da0fbc053849300260fc40b082cb097e21bc0bd8a25040e0abc4da82ad03a2055c03e86e90b5a1bf4306870c8f6f041434c47598b621b42103c17b144a0acc15780d3040d18860978756870728240c6814707050b7e0bd8a2502a10afe0268325057e085416f83d789aa0b8216fc16110fa013419282bf042a1d540b08621134a0f5c16f4621857e013419282150eaa0584249849711e20f5e00383d707fe111420084290892186c51180130a8614ec310475589b20b823a2c14909e1192e399873b0db21aac36187590bee076a312ca25044918860ba878f0566045c0a4817085a71abc371869703b61b1215fc04d07fe10ac562421587f6013203ecae90e890136026836d0576164c03e83e481f70f1422e407d82c221f410a807d009a0aec15f825d161a0584447861b00360aec1b6800505a60d3451183ed113603ec050857308c5186e2148491885a007216eca490dc1085602682bb06da0fb4049890500fa0afc12e816110fa10a400e82151445098e0c6823b03fe098a10ac215111d098e110815d055d085624b82d3144a0b7400940fb90fe226a04fc21501f6054203ec593009a0aec15f842d085200745368161161a13641b6809f00fa192c1f6407d90fa13641b68005078a0e1c03e84630a9e098c54587550dd501f61b68005070e15e405489bd00fa0352131c9811379027e02682bb057e10b4214801d14da109c0b08b0d10fa135c26c836d000e001416584bf07da024c30d844d0f6e0b8400880f9013e06ee376874b0dd5027e22782090afe10740bc80d31116155c448850b13a62a2c41f8845013e189432b85a110c21b8424882630c4218ac3ee81bb0dba20661da866083771b940dd881884c7098c37b4861908a1b8424886210c561754372826306a2206638288390d351ede10482bf000a0b2c1c38835137a03544b5809f15161d562d888608c370aec1b683ed041210b443e84d709b20afc16588350ada2a2c0c68215013e186c3a5c5b10d8906ee47081bb0d2d19c634c87b70cc5096e12d86b68c3710a415981790039166e077867e876f08542b64383848a0882190c0fb04410b760938670853b078c3a5426389f21bf212ec36d120a25bc10bca6d003901360b088190642085c2c9804d0c4e0f9443a85a704ba2644421891703322a1c095801b092e0eda12ec819063a2bc40b08a23001208f426e404d90320c842c9825d11b6268c0048199009a0a74447404d90320c8410b804d0b26097446d89a3001206641f68093120a058426c8af105ba00442cd82210706098a2cdc131155d0ede24983b687c31a8c38385c10cd90ede41a8a7e870722e402783c5070d09760b088190eaa14f448b816110321d5419083590fa9085e190881902c20edc10b825d070628f42cd823d150909762ce887d0b65085e1db8321103205841f08217147a166c11e8b0510dd085e0b08819076e0f843aa82170a7a0c7412e861b144a10ac437421782c2206419083b707c2124c2c9842b042e21bc18e8a2487c313741f0862700110f8626e853d09ba0f841ac82228eab20f41f081fc89bb0664438421787da085c27841fd833207f21dbc755076e13723aac4930eaa206419089cc90eb0f941f4831d0126004a3aac3211032264446d853d934600221dbc81902c20edc44289430a7a066409b801d012a08a229ec3b708fe0c8440c853d0011166e19088190eaa28f229ec19b0ad90ede1908819076e245c4d18009079b120c4e643b78642206424983b7079a29da26fc12b01cd0f3604b856d033200221dbc32109a62af41f283838856164c2d9432186c20b741b0836f10322af454985930ace0e0c1b0849711e20c841b383b705e62af426c856b069e2064026816114760f3429d8aff15ea042c257c6eb095e1cd42d7873a895f27b41ef857f162a12a63a086ab030217221efc72d0b5e1cca1e6c4d9092e15ac2b385a70b4a10f4453853e876f135416e438394fa0dbc004838306de002440c849706c229ec55e83670b2626bc2b5856702c2137c43e8b19079a21ba1c1c59306c22af426984971032058441e85b30ad6159c1db838310f2286c55343838ad6159c254822901ce0f7c25785aa83fb04dc114404d903205840c681fd009a0c941c18a15048a21d45044247831a15b2026c1fd048e0f14491804d02c20d844b5881905ae245c16d8aab120a004419084290a7a03e444588d88a7b063400e8131044208ec46c42d7831a0a76249856c848f07f41b0853d10320e0416b8aab05b60c8448b8905048e166c21585b308560a72430c6cd09f21b422cdc1fd103214f41c084dd05af125c16b8a088a7b07f41b08387009220640b0853d0b36245c5558905001210a458d459b86c20e1c26e853d809a0d840c682d7048a004c1108825024e04ac04a859a83fb1fe44c782dd092e20640b0853d134606340fe8573079621820fec161103214f44d182dd05b2003c24b81fd048e21f44374b1988522c624c7c98f05b90ede04a843f076d2c6e0c68483003a04c411483df0ad92c6600e8aa7114e057c2ab410b803a042c5534af387be08a24d7c095085a0faa4c7c81902c2125c4d784d915e512a610b8131076e263c2544af39116091c43e8a22954f2a9c00e49af9032058429e8247092e0b640078af31346)))) (q (q (ReplayFast.packedGroup 6 0x62c3bc89ab139e265c41843d98dd60f640418a5084031af439a846f040129465648a5893ab13dc37243d98c7201f404183d88c1b07fc2aec18f139d0f6623c849f07b203cc30642bf8b4e2b142d182bf13b615724dec9d5074d052e0a5814d036d24ce27f86e68c73020c26d44b18b4e1d542d142018d4a29fc49941c58a660072041c0830dc503862d886ce810729443ef86ed0dd60e4c25880e08097012c10083c90105038652887df154616c4362839309b21b841c987bf0d5e119c30f84d9038a038431c86db137a19f433085e503062c5a0e2c467131a0712548c6170c69263610180d3079602142308077018a2c3a31cc1f901a60f2c042808708ba018c2008052838b198436d86dd0d2e01741a88189020a24d40e241cd81a60f2c0428077018a0ac2070c1ff01c22a4431c836f06da263406d800881c307d444b818b01c215b40e6848515dd2c1e1b083fb078a01341c24b058b621b3256cc00500dd2a3626c8a5e89630d841fd879d078a03ec258838694bf0b7437548f795b21ac23dfc3bf06ce1efc1d38983028120e64228a9b0dda1b9436d86af0d2e0d4447b883894a31bac1c984d905b924f649e86908a2b1bdc28a86fe85ff006400783fd05fe203a524c1891151268e3958a510e610b4e2b285fb05a50e4e01d83928eab14cc4fe43938eaa0e4c4d18971134f2a144fe887c93470e4c3ef8754872700ec4d1875514be0e4a4d1c6e30dca1abc3aa86e90726268c4d38a9b097e1b7434b846f03121b6c1a883b30baa190c5824495892a16a21c9c6e915361d5425f8a8514922b143f68af115fe2c041c985b90e1a1bf454686a887271c2435283930df20ecc582c1e30ae12c0635e85b90d812bfe39a85b90e71236e56088da95e31cb42dc873094bf01f42d1854914bd1a360ea868c958b2b142d14a498eaa01f424a8a49158216a20a0c3e502820fba574c0f1093d266e19d8310860f00644cd409980320014183809907dd2b96369822d0d152b160a989d70f610b2619f833b05920022560c019002e14fa524c3fb120912561fd8a4882a70cfc0a941b18ad212540d84aaf81e600221c9c7090e6a0e4c3524aa78b4e05bc5334a958a66223a53fca9513ea1a9253ec52b050216a253dc28f0b4d29de1f4845f14c302dc00e4a5f87f61e744a8845f096302dc258439388de0e4a526c0bb05251ede18f83ee8ce31bd43db86709477147451d45b38b0616ca524c7ab12a203042584905920a1eaa51dc479154213b44bc849e94370a4414789f9895200722c6c58d113527d60c486188727190c2f886490c5e19140f1810503120e4a4e0c2890b4d26f636d86dd0cfa0d4444d49af8032006c29482930b51269e1b3843b11c212a42d3852b057e00724d1c4a9134508360c4820c934b0a3c2d249a38b46169c2958a66857f10ec06280c1057e0fba4c7c6cd03b61a7a4b5c42b0802034422f4915907e0022482c4b112a10976242830d04b9238621d85a291b70a0c21f85a88a330db428c48bb89ea19b2249c12f092518a604b80088c3b162445d45d1861a0022204c593081218a228bc51700110fe6005861d07f107660ec85d091b31cb4526871e89bf066426f48718332089a2c2c1810b0a119c07781d5107221c431648d782ce088a44dc1830ba922460c185ec910b05e429089f4901f0f9440783ea90f717cc0de487985fe0c9a094c521025121d65128275056521c631185e711ae1862412ca251049187e1a5861e90c30c1441e4161833605844fc801c907f121c4524517907a13741828a24894b066c0b042e78a2e0b9c252482584460884049883e8c3f01344124519890a187a081c1030a3226da41fc12f0025209618283fd064d051e0a389c08fa702dc050c0a101a91d5e53086da8eab00ec5624633803210b4163460d932e18cc00445b3846a060c105454b8326297a254c43d0ed5102e2058592850f0a1c142801c892f041441c81810bee2502249c19b134d0f661b6830d059213ac19f854287af0db41f483e501260c040094161812e189c49882d681ef127c302816101ed0ba6550887a85af0ff457242bf93060eba157c307003909a6412822702ce04ea10ac5b10e7104ae1b383ef012e04ac093800905d207da0b0c14f0449013603e8161009a0c941fd83d6833b13544474161857e05842d3819c83ef0db400e809507dd067602683ff042a0674560807d842a01f40cec915009904f629585a880fb01341ff816110fa013419282bf042a01f4580836d057604f43aa800502c20fbc05380990026006405b8a23053e15cc158814d056904f602683ff0279055e13488ec827b0afc583813c82a31c14383869b020a129a09ec5b300fa2c0415d836d057e0fbc002804d014e026405b8215064a004c15c8007092e124c0b084bf027a1d343ab854b02920acc437413d87de029c04c80b7002e00641928013059604f42a282af10de05ec15a815103a2093c37686e9033a07dc0ab85710c8a17ac2d683d4855f0c94053801313ca0eb4228892710dd01f615f81610b4e01f2103c56b07b224c203ec07d092e124c10a82bf009a0c9410388f1157a00141b682b9106a0fbc053801315d60ab41ff857f13e61b9c37585af07be1cec34888ef09510ab6122818d1621081e02683ff0b6601f615f816109b2169c10a82bf009a0c9455e82d906da) (ReplayFast.packedGroup 6 0x21635685b10d81018e01d853f0dd610b4214842b1596067c0dd86db00a6160c11a81830dba0d442ea880f0cc1014e0698203079601dc043808500c60074029817904f6260231cc6c90b621c322f0c6cd024619a21f0c739046a0f822e2c28113b1170e45885ec8b5711e4550453f806e1ba21bdc04306f509262a38248820f218c2c940618a5a168c23f84350b4a0324550801c80bf06fc030805f020d047e2c5811e82c3025c0b04515931a0afa24bc1e5092d09a60c6826881cb120c072451193fa2b52131c27504c5040e262810285bf004416f438380220e0a085c1950215132629a89148493128c12443e787ce09ba258c0c915d91096241880c8847130c2b84081878202021fcc43114d50f561b0871c82af08240ab43b588fa2ba21d1c59f0ee50e7e19e839e86fb063c521402f874600ba18ac2bb130909b639984c90c9508ce37786c70cc6077434c4037807600da118c1a30b1a17920c8c22d0b1a1794091415190ee1bba01bc0830f0e00da090c4c90dcd038607987ea806f020c0a88789006d03661928498806f0544041879102a2038404183cf109e0afc01b86c10e621bf4386868f0d5219cc1a883b503ae017409087470c7a231406c85f3046208cc2f582f707aa0c541fc412186fa12c439f403781060afc4278121006e1bbc35987090d361a0433282350082075c0d185e50be206442d7870e832321f41328918806f04840c8803704da1b0c151c5af0d7909b64f68083057e108c4278235054611e415f88d104d9108e37f83578b5e1be201bc12114de064444a812101060afc01b8a5b0f7e020c15f884f046a0a8e2d786a506ae19ba01bc0370dfd06460908083057e21f42d18577054607443aa86af0b06275c3448335102a08d40c886da8243020c15f884f065a0f6409086ef0d661a6c340870f0cca09c411a804103ae068c2f285f11231048604182bf109e048435c8a8f0cf21a4c35d865d12ce075c02e85f3020a26fa090c083057e0cb4376884f006e048434386a10cd608d41abc27101b1048604182bf065a1bb401b8895109e19f41a88083057e08d4090865b0d4611bc4184121846a020c15f82710cc2036602081d70ebd00de44a884f0dea19fc34c88f70dee145433182351106075c2f985f50bce17f44b38657006e1df42d983570b4203640908423084a170a196c32d10f912c62588a9b0b921ce21bec5a7065b12a44fe426d8dfe1a44355826d0ce90856421849882a31bac0708151042a0bfe4b586c4842b020c43e85a313a205bc17f832d0525054610a8a2301c2020c2bb821505fe15d443e85a302de0a441e581d106fa0544384801d0a66289a1bec6bd14a22b7a0a8c2910b46273c56889d7066a0cec440889f01420fc40a888910bc1028622f80a107d50bfe041887d0b4605bc17f84790932126c55e837c842b038404185110a7e22d41ec85ab0b8a1b1410a85b10d85085610a885487b311e424c849b157a243210ac35115a222541ec8a1b0306048c2f285d508de085439d453f810614fa2e2cac50d9d16ae52486c88a7f15dc2ba83cb04091446041887d0aea15dc25483cb13fe081224ec4790932126c55e80f501e604e21bec97909e10dbe18385aa865b169c04185770b4614a43ef832d0ace0dbc1b687e500110cb60608ab107d20fbc18f831108f615b40d4849c81c3038437542bf8796231a136c189046a075c1be40e181c218e20eec18903ba2012070c083057e074436d80e103f207fc10187870dc2213c37186af0dba119c2c187ef06a220642ea86190cc21794309862d126e1414446832d04da171433e40e181061e1c35786e3057e03840fa8ad10b0606e436d85110d9a1904381868506a2060c48885e515461752288c2bf01c207d40fd86db03a214fc288867b143716c4348453f943621f2070c6af0a7e038439987df13452b162d887328a7f14fc3704aa38b6221143ef87288a7f14fc48d4a498b621c3a48dc0830ae914fe15f86db0a7e1b2448d896b8b621bb248dc91b0b4514fe2c183cb0cc214fc0e8887d0fbe0994524893786a2119c30c85f30ec61a5a42ac5b10dfd20c62ea880f8bca24422fbc57b07961b8c29fc6e10b06119c37686db0fe6198434b8351031209c402e81e1126d144656886c508ce060c2c183d90082068c2f285d50b6223ba1ecc5b10ce90e4e0c4893503b5028e01280a300a10afe2bb80838076020a0c8c18310a9054635e868b0da62b940f2818307b1020e1c9807d03621bac041839310620afc0c88aa3109e21f42d1816f0a16099425f851115360bfc29f8ac1129a0cec19a896b101e0fc43448aaf02a22b1411a86ae82a305442fb8918958b2abc36d88558bda1982288c6e710fa168c299816f10aa1442557c1d503d6196a551c6eb0fda296628886e694a3169c2d189cf93ba0a440e2483190621baa499c3cb01a6080c14f801900ed20c60418aca8f7f16bc345434385e60d0a15fc367057d18e637589330dc114462de86c48a1b1cfc288874682e305d40b843d98e121be42f6866e85ff169c2d1830713ad0926124850d0e7506461c98b07032106c61b083fb078a0e120c8c3d9072618e403e80831062064443e85a313ae0cd418382ff12d607fc1278013036229020c8c3d9072618e403e84790f7e168c29982f50a32064424f836f155d20c61c9863903ea)) (q (ReplayFast.packedGroup 6 0x159c4cb80f109bd06ce19d847d07de025c50882c882570cc4230409f80220ff451e405380a6109c1df809f0fae1e3c286409f80a6109c01b840b1446109c1b383bf075227cc2ba85790992260c26c82d707de04ac0d9850d00f611841a4854f1352027c2b641b3884e0d9c4f9898307de0efc4da843913521f4c1a48460834b2b5c2bc418b865e19ca08bc95b0aaa0a6a06ec40b111d03460c088b2819f1a542db86a480ef10b434440638336177a029c56f01ba014c03182a30cfa093c0c586ae80a703740dd8053031a222c11d81ff036601dc13989c7039a028c0a3822680ef08ec2ec82b101a6028a029c1bb01ba014c13b827304ea01dc00e861b0db6045c28f82e100e101de26c826f003901c61a484290ab205ec15282d708bd014e06e81bb00ee006c00b8053019e01c436d80d10a42045e08b82f30dd9045e3f786e081a303740dd8077019e05e42ab834b144a21d4068844f08aa004c08b82de80e307e410387bb094a01c2067c17909b21e6443a84570ae901de06e8993037601dc17e82ad0dd6186c0d2801d0a3e033c25f86db05e6226216fc32105bd033e06e80770376186c0d2801d0692033a179c2f30cf90bf626c83d90a8a09be1a48429019f1ef40bd82d708be0aac2bb407781ba06ec13782ad00ee186c2528073019e0b8400e42f38dc61a5c37285850dc10b861a48927009a0b5c22f80d110f2004a03bc515085a01da156c19303f222fc3dd81c90b322782137c2bf0f22186c2528073019e25cc00e42698b3208a2131c4510ae909460af85528377264c0dd41a580321a242a2417585ae0f5a093c34b08a218ca08bc6270262049c1eb800881bb03742b780630546094456640dd81ba10a42168691022e11241fe82d7003a05d443a411781ba10a42168691040e10741208117003a219c45e82630dd62a742be8a2106a209a419789650c2617ac2f3864d123a060402081d70c32069424686e084d3136c15f41178d22090406e8429085a081c134861b04c6045a03bc20301a601da134c47901ba09a41ee830d0ada11f41ac426988f210a42a141cd84060732103c78f04e607e422682b50812057c00e41cf89b615d20b8c5e510450376205826f111e09bc348840b01ba0ff40b882731266045c0ff855d04d105c606e82d708020ff4205826f094a081c15686fd022f1bac43684ae81bb1a44137840b01ba09dc13982751266045c1a789970c1a12ba08bc62708fa0f94157800881bb189c348826f0a76102c0e780dd08fa0e6c08b40dd92660d3c2b5899701ba028c25781ff06f9045e313847d0ada0fa41f28991022e063404a8093043e0b84009800902e20aba170c0110eb5073e313819303f21bf40e784090f760db400480e3135909be34882fd04de0ff416b8a2509260bcc5718567090e0b82179c2d70926137410382e084df1a44313826f0a2e09dc13a82f30039145e313826f0a2d0d160c089c4865f233c33742fd8d220cbc1a2830b05fa1acc2b588250c4b09dc13a801c868b09bc3138a92865f0bf423c82d7025e2b8c57583db0c490ab607a82ac85eb0b5c51e42e180121214186826f07fa0b84275851905920bd2179c30b152503761f58229157a03720e7c36d05e6189c0e7809307c626541978af5068a004c16c83b4865f15ac57383b903f616620e7c56b0c4e0fac11489970262038c00e81cf08120cbc038807b08bd1bf623e839b10691ace137862708fa0022348c40b1445037606e89988d13199404a84a503fa0022332c017003209f232ec28b0b4d192e0eb881c8c7b0b6424c447d88fa273230fc8d7044d05f62ad855102c605f22fbc199121114361b383a70752260c28645c187de27a41f44497892e1cd229fc2b90931143649783ee89930d9c1d3898307c90ba60a782e888730f0c1b388d500ce26d421c89a907551276185899707d90bf6430899705f90e6e23d800884d30634122839b036603d4051826885fb11e41828a6d0a86209c57082fd07de025c549413b926204ea204c19303910ade21f828d0b4d09ee13d819b012e23ea13ec30d03ed09ee29a81350992121418684f2839f064c4f081ce849f00dc21481ff085613642bd849d089a112c1278179056a05bc2ac424f8a8a09ea0c5c037085a10a40c582510856107412788d904a209f451088bd04e2062443383e106a22b2c393850d08ce27c213ec251153d093e1288037085a10a40ff827d003a093c4d1427d806e10b421482b7031707fc3c7818b04fa0724226897700390ade01b842904a207fc21684090e1a1c0c00e8a1d049f05e42908885056e093c30f8552881309440ff8037085610a421686eb003a17dc0bc84bf1072221430f824f056d01de1e5807685470a8c2048037085606ea1f0c5830b121d1a0edc5f303b50a8e01b842b0d220a8c01d868e854716c433d427b89b21542043c28f14d1018e29f819f0856018c04386b90d86119c23786b70d7600ec360863d0545021e2158429085a1074043825107c21cc411a83df003a1c1437a841d033e014c0bc866b0b821a840fc88fd04f6211444282b487c30944233846f0db61bb458a819f00a61b8447e84d907b20f82320c5af0e45021e01d842b010e1ccc36785b10e61021e215819f08ce11bc5118641010e13641ec87590e711906394873b0c7b13641ec4087960a1c9a031c0630d5d) (q (ReplayFast.packedGroup 6 0x3042d3408f949e1b3a026c0df0a522be45308a77120a0d2c2a6808f0506004c159824d0099037e1b083fb07ca12542d480711085029e3b48904812f1e7404a836107f60f9403f834b06920c44157828b027901fe3ce83fb1402117c1e387d2809b20041b083e90b5214a4530890512a20e14047890300fe0ac413082b48063025c018843b107500c60868477012e10ec1b080a70a6e14e407b8031009a013c24c814106fe0ea2018c47706c215b41f283e915f2037c018890514c62c2207bc47706c215b423e819b01ed029e4708097812e20ec04b843d0b9a14b423f80a7061a0bbc434897e814f11fc053816712f5025e086847706c215b4026842b012e039402783e507de101c41b849900320b5455c8197138612e2027c47701420852026c3fb021a01341b084770ada10ac04b83e507d200c44828951070a023c06f80090602004c1e38a41009d0436215879b0375039629c85a2812f025c23f852d04f617344438aa514e9025e04b85230b46025c25887ac812f0d8404b811101ca11dc23e856d0336168c29b80f780120d842b6818d08fa0b5400e828d012a03da072c405012e04441b083e9012a02662d185370039025e21f843d022e0072016c1130975009e0fb8361004e10ec3bb860f05da0bac04b80990a5a1d7453a802d00120a5c556409982820c442e0800f13c9025e0fb843b0c1e0bac1768361079a065404b8008804f07dc0c383610132057423f852d032a039421e843f004e007455c816d09d90396296847f14ea06c41f382ef12fe03940b58952804f05740ca81f706c21d74296847f087a10fc31f810d071627ac01385d0832b07dc1b0875d0bee09ec0cd82630012173413e415d813207dc0c38361032a11dc26a856d039a126416a824f03622ae40ae84b9002e270a127c43d087e05720e6c36103ee11dc2b684d5079a066c1514195813207dc0c381cd0376135c29185750366168c2d2843f052605ac0ca824e839b07dc0dd84a90a460adc42c801c836314dc1b74195897612041cf409986c207dc0ca882903f607d404c847712160734004409983ee0d840d882b9013210f421f826f0039026648b8aab013227fc2d342b9922e0d840fb8195106a12044d084030a790a8e3f3800884df0a3c5144195832a2a1a131c361087a14cc185888707de121431441f790fa07dc13184b10b4614cc3b84263878a10ac48d4207922e13ba0fbc1f7087a0d842d1833b07f60f920dac1b50d7107de1b083fb036210ac55d41cd85aa12642b98a648377200444741b3887a1f0a0c3c3fb078a10ac43e894f105105d621f894682bb0bbc078412783ba19ca06eca4b0c75029e29884f281330fbc1f280a70131018e03182b701b90436003801d05de14e40864117851628a2088c28b140d03760318037085621f43e1876e80c700dc02a81270902120c23f8063012a03240ba406380c600dc06e84d7024e120402a84270852186c1778527022212ea031c03701ba135c02a8063040e186a031c03700aa037426b81610852045c0c3801d00c605743f84187806e061c09340dd824e037401b4199853604ea0bac0170012066c09d4127806e015409384d7033205d41038490824f01542168055024e00dc21481ba824f06643d78037033a015401b8175003a093c09381b30ad62bca0d9c037079a00dc02a8175049e0074093806302c603c40cc8009058206cc159844d0ae906ce0cc8a2507fa0edc1f64199806e0154348842d09ae05d400e852702ef058c2a94175867a0d0425a416d82ca05a425e413b827608a20b1c16302be12da0b0c44b0ae9049e0b28169096d015601b8055024e11fc2b38161012e061a093c03700aa037623f847701b9015601b8055024e058626b852512e5049e01b80550816049c0ce8161006e0154093840b00fa036c24d888e8233046437c4161806e0154093816102da00da0b0c03700aa265c00d807d106a044a093c52f110d015601b805509ae05840ba800703321ffc00e80950b820d9c2bb85750796049c17784b91016038c1138229054202ec102845f07fa09120bac03700aa135c0b08997012e00240ba81cd02ee07dc16081b282ef135c0bb82630fe106ce01b805509ae265c25a84b90a4e15b40c989c282c3135c28d846d14060bd40ba836705dd015601b816100aa05b6205819c82c306cc01b836702c2001c02a82ef02d906ce1518161881600dc02a819d00aa00dc4cb816d012e002415c849901b9027e373850f0dc901de474872880ab00dc02a8003000e0f341b382ef00ee00742988afa80ef00dc02a840b00ee09dc51140778d1206ca02ac997006e027c1a681bb05ea003412380170cca01dc0048161017601541e58460812f025c1378626855b003c44442a5917619ba151c199150e00da137c7b71011093e07886030eea12da103c1790a4e154a0e6c3e507d2025407882c1001106ee4a1801c82db12e425a816d0a8106ce41f85310039046628786f681e312e44e984b481430cec19b84b480fb12dc19f84b880a70fac2eb82c6806f014c215803710fa0a3414589f900a610ac01b840b00fa168c43e8a950ee101f6029842b006e21f414682cf0b4601f41e5877106760cd405082d701e20db44cb87f9076903c61f78097043628442b6407d885621f4144828b0b4615d403e81190ee20cd422c82d70366) (ReplayFast.packedGroup 6 0x3bc20780a3070a00d416585ca819f033c355414193261ec421881410ff60c1c526829e8247048c1a286948297164c431859502920ffc28e893f028d01fe2fa85db08ce01fa0a3c59309da13bc2098485061d04ee18385a50682169a093c01b0535044e21881408213162c31b40f988f2243a079c5eb11d6186206ec801006d036e0c18a32819713643c940a3881e0e1a050c0b30835022627f871a80e7283c25c406988b2118402ac0ad01a90146207891f13161672019c0b3090a127c19282bb0e8a004a011c0db0c76008c06e403188d21b42016ca0b09ae27440168007090200cc28d8030809f23bc0138084806701a452f4031896e05dc089402d89ae1e1c019802d0062120c4e5403189ae01a44e887890f0e15d4019802d009e148c2858577035e06a40d5814708da07441e283b10fc203e43fb8011029611942b3899b0ab6282c0b084510afe0f94028807300aa028c01886ae80e7089c11080c112b50146132822102ad013e25a84bb090601ca019c2ef148a056a016c4d70aea0f141d889d10f0e1f84034878908da01443fb85670ad2282c0278063005a15fc044850b0a4e028409d819904ca03140048033006a028c0c381750c1619440cd8a8a81471a6437786ff02a21bc44ba8615033502860518162811312ec039c251022500b626b852310b600b2027c4d713a2282c3c4804f0a46168c2d284bb086e05ac149404f89ae274402887f708ca11b42bb81d10aea0f143c387e100d21e2402a876d15a600c60ab8aa9009e08bc35487470e1a0d44018404f8d920d44027405580d2135c236876d00d2135c3c38575078a11b44e8878911522a2c3f0857703a2015404487f70ace119401880730976044c00d815f0fe205842e080858212046c37740738a4a149c439811b003a10b42e0403182ae2aa401881890aca17ec039863880ab22a40ab81ad01fe12e42328a8b155201542f98639010a08cc432818906a21802039c5b1024d01562fe88650ed9014626b846d0aee07442ba83c513a21e1c3f080690f12000c0c7848300e612d425c85230a4a274c07f80f3033a10b402a829500a206dc115825f0142032c04481b302af23b40ab826a835b15fc0d685f30bfa08343b641b3951622a40d685f30bfa219404240cb885a0fac22980ca835b22ac56e81c280a3028c02880a90195067626b8575078a000c0c7878706e22a1a0cdc5a1084218e20c3c7110e3613e438a417592be1baa0b1c1b71412090c0b140f381e606dc12a825702c70d2c0be40f3835a0144058859c80d301a407988dc82b714942a84109823621aa034c06908ee135c4e8853f021101a623b84d700d227440848a4505de056c089807c82b7058c3f8410988ee1fd4084406989ae11dc00487e902b601a400e89d302ed01a61b5806882b7135c23b800906d612dc25c852702b601a60348433077e0ea20b6c93113c6088a063c3bd02a6031c0aec3bd06be24ac3bb40c7877a0d7c0ae8019018e1f2c307415d816a01bc1c38005082e0b6a0a9c35f0712299401180050eee2c2c1d5413d8a02140a033c067152d0286050831082731c4427f871682370d4c1a8870082230cd41a08460821b079c11b83f50bd903d6299852d05e1020e23c849f01ea03cc09c8053863e004a026c6c907661b1a018c6950cbe0784027402780a600c421585a3004e00dc0d98aa70099014e018842b004e00dc0d980e502ea0072027c6950d9a197c0c4810c809b00c443e842b004e00dc0728063127606cc030803b0f3606744478477009e014c1f783fd06da18f2018c04d085625c40268083085600c45174083809a10ac01d87df150901c64b3887a809b01c4041873d09520132041c071030e1cda026c11108560074041804d0f61020e038811b01060cb436a408380e2044400e82b70d7e04f435381890076009c37d870b06a21cdc041872f0e86259c0ed411b80e200ec483408380e200ec3a187370856168c2918ab680e310ac0ae819b00e2054c2d1407182ba10ac0cd81b3010605b408d81bb00e207362c88afe8377046c0d8816c82370574215819b0366020c0dd8071023628e40b641bb823628ac0b6411b82ba10ac0cd81b30106046c0dd80718a5201c42d441bb8856046c3f6815d033606cc0b685911536009c2dc8af116021a942378a7f0c8a078c01386f90766065208dc19b023605b20d8c5bb0da1066e088819b145e1b1208dc4a90235066e2dd816c832f138c105415d8076044415b801d095210ac1678a84822310ac0ae8737030e044439e418780762a620aec42b02da16ec0ae8a7d0d89057621580e502da16442dc818702ba22840138a7b0282006c28885a90a16132c1004195899615c20c3c72d14fa023a0b6c03b0dd50576215865c82832b6c3d8413d887e214a088c52b0b45043636486d10ec611a449a410988ee134c25a404d86ce0314060804d0f2903de28980f681c7038c08940f7821226da078c4771409037e26a847701e1029e234858c812f2ae424c404d809a0fba03fc98f0d6d013619b82c10b8100c614085350b51009e21580310fbe2004018802706c20fec3a989a6806310ac018807f012e0d841fd83e50f3a29f44a280830099025e21583fb00fe0d841f2803111b62514053407f86c210ac1fd83e50f3a20040138a8500fe025c1a583490622210c24a852b055e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c60c080ef0baa05c2033c067004e15fc554880100c5019e033806c80df169c3e180e5154901b644e81ad0e71019e4c9824280cb264c427402f805e1f5c033806f00da128c01783c306be0194025868b0da6048405c80a3092e1d02032c06d00ce01bc01783c306d20d3c032868b0da61cfc0c081d30b6204143a084310ef21ec42d18265018e01c439a4065805e0f0c3c384d90af21b1425180650142286c34740a186ce128c032858703a20d3c0c080a1019e28642a480cd0f09033e1a781d1094601941b38587030202840db883f01b5028608284a3108a18642f98941151501961b4893f0862044c178801d00ca0eb2033c06f00ce00bc05086950d4a1aa43c384d90b621aac42e88a880cf019c01740a1809622fc352406f805e151c0378067014202e4067406f80de06e41af854700da128c01783c306ce0d3c05c80a31326090c427826d0b6e172436840a38aea03e426d406f80da151c251802f07860da42bc806f0862169c2d180c713ae044419f80a2818f10c44ed80f5053e028e03d83ac80df151c511406d80da01bc02586e70172028c36240b980960502051c5b70dd901be036806e81431a542de86a880df00bc05180a1017201bc51140b98d9e16f439840a382d61b8a050c6d30e5a1cfc03785b10e81019e1e1835f06d607ec033406f82d60f0c2ba84310ef208dc3e2807b053d01b63eb802f818e0d9c1b58369036e15ac1a783bf005e1e1c3c784bf0af20744051804b09ae13642c386ed0dd601bc17880a1083a10cc00e806d109e02e407480fd00220c3c094884504be15942f9862d0bde157c3be888d11921a1a05cc84f003a0d9c0db856b069e159c453813304be211431686550bb615942af85ff0bde223413881c30b4203fc49e80e7023a16ca050c04b0f0e0efc1af836706d60eb44dc80b908ba11841a5854f0142174a037c36b003210bc1a4806f075a118419f82ab0aad028e01787fb018e2b32036c13104ea08a45098220805f1e1c0a6842f086600bc1df80c706ce0dac1b4834f00da012c26b84d90b0e25541dc828701b501b606e84db014601b206ec14d085e10cc01783a106d60da40db8afb14aa043c06e414d877e00344aa406d818e288a006c3bf018e00343c3806d029a0a1c17681c680db135c0db83bf021e0e94036842500ab02b4088833500a9053626b83bf035e042e05680d581760a7a055c0ab0cbe079432c40ab83d607bc33d400d877e0da40a683ad00da02ac056804b069e031c1af83bf0aea0da40a683ad00da02ac05684d906ce06dc2b3858701aa003407e810b01b5035606a845d08c20d2c20d40ad853e08cc06a40ab877e031c056845908ba0d240558597144502b61df8575018e0d7c1b380ad01aa11841a4832309b6028c20d40ad882a02b42308349144505361788331003201a2063c369018e05340ae83bf0862044c2d181f713fe0cfc0e341f7886208e44f3830712c5071e1d681c70af106b62c5871a82bb05742d3417d8d8e197c33d87970d9505760ae80c7073a2552099c1b70266287a0aec36b06d2169c2218441005e0ee20a9c5330a6a00720a6c1ad0f8a27fc06380dd840a1e92063c36b12961ec41df843113f626e40fb40a38ace0d7c1b485930b2a104c431814f11e1020e04180f880971fec025405184ce070a025c993029a135c06e86df009605f4357858f1416036a025c0dd00960142035c71306a61bd2028c6df06a61b6a025c04b1182053426b80a3077a1ea40a9815d00d60142051c04b01460f143d440a3878a158c1a780dd029a135c0be857903a2031c1aa87110d06028c38940c78ac60d3c381870501461a02025c17d04a6031c131804b04ad098e3ec8256818f053426b817d01ba098436e80c7077a294c2bc426186aa1b7a12fc8450486186212bc17d029a135c12b87a70dc219f436286970dc61bb40c080ef03aa04144a085f30bce1ee212bc78b132603740a684d702fa1abc04286df0b1e036e370867d0d5e1b1406d86e284ab1bcc35886f50cfe036c36340dd829a135c06e42158d461aec10a866c810f24fc12a808714cd0956534825183ba169a127c8f50d0909362d280c90b45090e35a86bb0b1e1c520dac9290e2101fe42785e900fe06d20a6c5930b2a02cc2ba841300260534228855a82fb136412185770b261654059814d054e004c191817c848713642ad857508a2164a11bc4310b4612b41d64233853e003c05689f684030a04141893f003901ce03984b482830efc1008140842b01740f08611102e231207cc0f903c50836318850881071e7c2c985950ef602cc04141dd886a0772100c7b1077e10c414885790b46071c0fbc7750759079e23c88ca83c711e42ca85930166004c0a7803311e103e62c98767064a03e20eec437003901f603e8097097102f62a48463017a1162093c019024d076e0c682268387062449a88aa8377159c276833b09e106de1b58369001106ce142895c835f006400d82988113022438b41ad8f8a169c5148443003906ae333865b0cd619b40c0895683530604325419d826e21c20cdc47106b506662088386831f19d4287866c830f1d5c3744177819221220b5c3cb0efd058e23f892c82c31ae436786a103ba19aa0afc4310b5100c601886cc80ab015422c415b8b12163c36c80270d95055e4a585c502a3007421a89708147) (ReplayFast.packedGroup 6 0x842bc820312c2037406d847902762a8403f401b88620e9c095829e801b0084011800d02ae1fec4b0810c801b008c0108961001a037406d80e108f20c1c55081dd0215003601180210f1a258403e8431003600340a08ac100a900362188023004215e44b081f5001a051c4f980ad066201a200dc021003608e204cc4f70dd501f636286dd00fa019c011802112c2009c37286df0cc21b9c1aa84f70dd6264c505878b0d5e19f436d8183045a20c203ec15d0042008c3c686e28047008c010807d0a4614e429b811700ff077400e80198032035203ec023004215d403e85a702de01fc29485490f06007203fc021039d01f601085750046077429584da80f305bc4514073886214ac2948549003a24e4230402390a201cc01080230f521a5a039c02300e6282c3754073804202ac01187c10dc215d42bc802703a201e403986e280f31abc25184db0d8a012c375864f08ce014413086dc8047026403c802310a21c12011c027013201e4389835501421a8405586af0d0e008c367822d16261b8403e80210aea136c03f804b00e217fc3988465108a025e51a85b28047026403c80210aea136c025809700461cc203cc0210af207442ba80df013202ac35786e1004e01e426d804b012e036c0af80670cfa256423382610baa179432386ea80f301e433e41418b520c1c08540798dc200842bc81d10aea028406f80990156009c26d82050282009c05586df004215e41a7835306aa1b7421887a1074e26bc03c87cb07121b6a0a0c46709b6012c375864f0d5e17542f2864681bf02ac050884e815716942d1828b03b902864b4824d134a007204cc0610dc2026402586e709ea1b9204cc06100421dfc447409785020a0c00e81dd00420d240d2401b851202844e085a50f6207ec21b81dd086a05a400d408382a20504294877080fb019c2c780dd025101ce03082dc8047036c16e40218042282c011808300c20084016888e8047020c01080df00460efc4d884d508ee07d40ff8073060e025a010c0830046008402ec28f0522077404c402180fa037c0418061004609942cf83bf078a013c013805d0d2e213c03380210d5d01761e5866080431b7c0f086dd00ba1b943b1899f0be617e4127846908e617ac2f386f305ee00f40d4802107e603b203ec08300460efc1e589b1040a11dc26a828100f9020e1df86dd0046020c0b080e104fe037c357859f077e0f1402783cb14161b6c05586610d8a1b9433e846f03060642055c3c501be1abc041802302c2282c36d827f079602ac33586cf0d0e060c11685c282c3008c041828f052200740ee827f0ed6053652c86ea8107037c0118265077e0f2c04185f30d2e1abc0c4898903c21982041c6970dc6053406f86af0046167c1df83c5009e058423c815715421b140ee87df0dce16f404186ea82c30624033861902bb11bc372414d8dc20efc06f86af004609942cf83c5009e0f2c01386e308ce053436f86970b1e27d20a6c5f30cc21a5c0c481e10ec5037e06f89930dd5037e011828d051600740ee85a30a521b9c06e89d480470efc1e283cb0762036c3f9802300de16940a885a71582077421a844502d2006c06f879f021b291c37540df8b4e107406f85930dd5037e2cf804f01ce184c2f586170db6009c33e81ab05ee0fd436f401b832609a4195401780fa006c00b80de80fb233403e4023821a008c06d89d4821b053437540df812e037a011c6e701b61b943d686af07960f141d88027021a1c4c0ae868702c205fc0c486a113a207d43e787b5004626aa0b0c7ad07620efc1e283cb0fe61abc013871302ba1a1c025873101b6019c2cf804f02d61b3c11782dd09b227440b08b130be617f40cb861882d7012c39889c705b9057633586f500961cc40f58948821b012c35787f301b6019c2cf83bf078a013c1e583b1004e11bc0ae816b03a207d40fc817d0cfa060c2c6822d0bca068c0b8810d0dd505c633380410de1043636d810d0cc105ae06d804b151a15da011c4d9004505761d8846f00961abc2cf804f02ba1a5c08281890c6a171c30b862f01ce10742d4850b0aee12fc253415d88de128c357859f009e009c0e8815d03fe213c2ea86350b8e159430586170c5e17ec0738671083a16a4285816b0d5219dc471896d0d3905ae082839509550576362846f0d2e0146082805082a3216c128414d94ae169a08bca2904a101be037811703b9051e21989b28283216c0ee85a2817f07742d44005800a02fc0014005805602fc0024133878a1dfa098c897001104a609881290243048412141318d820334013864e82531fec35681310d86052c0708a0b0d7a1a4c33c859300c204a4209840f0d72142c0f181730d6d04c601d88ac8253009c32786c10b2a009c083814912d2051a090c0271551038607289dd04a101ce0708072822301242b640f7898203da04dc193036501261b1809a80130124004409181220022022c045001100a6014800881370d940044025804a0022002c0050135000e001809a821f16fc36740ff8b7e1be207ec6f90b7e1b1a07cc3970fa903d636583530d8d039e34b839900ba1982072c9dd0522054206ec0db051a0a2c0a840db8b4e169429a81dc819f194c4498008819b0f8444a86c0818f07f452a85dc817313443a740a38e7e160450680270e2d02864e482890b4e169421b843513a5)) (q (ReplayFast.packedGroup 6 0xf4c17280be800b003437685b1000a253436240058cfa003437685910b5e1b9c04d83730dc616c403186e106e600dc36f835308ce198436281eb01de00143d9881c800b00dc0bf818303021abc00286968137200c00686ed0b5e1b9c00f851b08fe135c0fc816301c613b200fc00d05fd00160fc8273003e072c0e4823f000a07f404d81148233216c42b884a821b19f402086608097043400686ed0b6e1bac02586e6821b1b143fd86ea821718bc07a40e382ca038a07ac2e30f9103c63228643033617c402f40ed8d8a16d437640eb8a3a1692072c567070d037e0e083910f8d02ae055858681bb00440bd812f019e2a2200fc1f90f7609cc00f854a802b005409e40d383c21d82065c18d026e044205fc0bf05f500260048386817f18243a840a1893e244c250400b8016083204ec8af0d1a1a9a017c02f0e0902260448a20812f1344370408d907a0c7c067407780ee1cba045c51d13ba039405f4085881a023203bc6bf0daa0e4c353406b801e01da033c69907661a6a01ec1290c9e163c38d4023957e1b7200fc87f0009006e1e283888003006c37685ad00021ba200dc0010b22007c5428001003e006c39e84f70002006c0ab87368037008c00d89fb1296071200dc01f00360732011c01f003616442e28afe803707b400f823509ee009c38b85e70efa060c469858309f6008c30c834f06aa0d741a987090df20eec00d80d30cde00f407640238b0611d427e8022805f119c381401f804e00040c1801f005e148c035872f00ce259c01387190a520d4c37d87a300f21ec2035c02f0a5214ac00e8523003e009c00081830b76022c03c82830d9e02144b387a300d5022e017852b04a101ae03583550d91019e0338718810b1b3c07a896680d71c642dd86ca805f007c00085830306082442880a113f6009c03585bb0d961b241aa89670c321b3c23487ad005e1b32035c0270e321c2c1aa89670c321cbc23487ad0e4a00be2d1813b0192180c078401f804e000411a8183003e01ac28e8851005e1c6438586d506aa028400085fd0b06060c353861904ce119404b402f8a3a21442c185fd004e16ec36586c906aa1864232802f09d901ae0d88736803f007c16e80558a3a27ea00fc0010bce08d40cf801f01d221040358054810311e428e84ec80ab07b439b401f8402169c2cf85e70b0608d40c18431086a07742958a8302f2111c225844f056a07440d1803500aa127c1c68465003d015601385fd0b0608d40c1831500aa1b92035c4790a3a181427640678e161cbc1aa8966804717f446984e300450156277802f823a208410540238116083a00fc04f0c3100060178ac9004616c4000801f01961b3200fc0230b6200041e285e70c8e07ac0ea88c30d2900060118133078a17f42f38583046a060c0cf88ff11722abc3be81a301d200d4491864701961c4400f888d10ca09c400085b2803f066c469871f03ce1caa000c5e711fe22e455781a3003e0274075803501d203b400083130bc613ec09f815502b206f42fa86570b420f4430c846511960f1449188ff117206d4033805480471d2c011803700d60204379801789aa11dc3c88787002d0206035874b004600dc2f384ff0df2135c15f866303d6191a035c74b004600dc04084ff0bce01ac2bb84d70dcd02063a58023006e179c03589b10102135c3204081936208d40c182bf122219a2035c23503060744101877d0346191c0748041105619a2011c5b100d6020407a86cb0d8e008c06f80dd08ee1b32040c06b0bce02040e8877d01d2191c41586e0810301ac04289b10dc213fc40186f90102037a042c5e7010a080c15f89b109ae04e2042c6f1046a060c086406b8b62179c11a818300d6021437887110d96042c086c9110ccd042e15f84d90b5e1c5a042c06b0b62179c0c1810b0d8e1bcc37a835709b223f434c82bf0f0e198c04281d702121df437b80e903cd042e1a985af0c3a119437380dd86a60fd437082350bce17ac26c849909360b2c074837910820ec40e8857a80d7037437a871300d6037e27c85050a0e17f42f38583046a060c30e818508d6122c045812511f20be206ec5b10b0608d40c184670c3203d404086f10bce188c07784c506ea069a040c0850bce08d40c1819f06a6166c42081a703aa07ac01a86990102198a06dc3fb012a10b43d540d5808a0e22067c007090e01da044c1b508420222031c58700c6033205ac3970ad902b616a80f8813f01141c340998182000a03fc18d114a033a03bc4ed09e20cec187403b8dce143c01d807f0e7100ee04c803b013e143c2cf80770aee1e243c88575040623cc1d8818f015a046405a87870e0d02d61a986a30842173c10a83f1048102b603b8792813f1c5c287871480ef027c03b40998b6e239a03ec35503ae06044cf4077801a1d0439d807d09aa13d403b407f8b5e003439d407d84921cca03dc07b0c3e0fa41f68339003901ee04a876480d3132c084882c80471644011406786be0efc426405586be0efc4f983ab086602d456c82db071100be00686ec804700345114021815e0892006c021004625842bc800d0fb6015401787a100f6006a02ac05500ce008c00688bf0042258437387db0af2080c3c6806900fa1b8c427859f08de01fc3c5809880ff013c169407d80d2008401189611326026437340698dca0156011800d117e) (q (ReplayFast.packedGroup 6 0x1eb4010800d004e00a436f4021800200aa00ec001003a147402a80210057023c397402188fe20ec4ef81dc803b000402a851d10a2022c00d80270dbe128c00e87710296003401080298e161c941aa846700ed008602a801d0ee2052c01086c10b761ab2010c51d00aa052c4288a2d0036022c02a82650296009c36f8355001a00840c480290d9a119c30c85f3053a1d82014c00d03be16ec393802588ce0142010c0350d51007e2dd86c4803b14744b4401b8a3a27ec23c851d09d60204013814506920c5407585ab003a0a3451d400f80022492006c00d00da009c2bf400d8002003436f85810b0e003c3a1851d0146054c2df894b0dad003e00680ab0079003601380cd001e006c3148137090e13b40078027019a006c3148397012a024c006883d07c6121c430896f0026007417488a68037003c006825c801f009c066800f0c42003c1b6830d05ae0fb2007c027019a0e5c0078227033a04bc4cb82d700f5003e0008027019a003c4378a25060a17741fe853c801f000401380cd072e003c18584e704521894437400f804e033400783ef107a265a007c027019a0e5c00780c705ae14f2007c12f126205bc2788567158d003601380cd07b6003c314848509d6009c066800f0c5212141ed8095042e009c066800f0c5212141ed8093067e0032007c3db004e20f4066400d8a320c9457580128013159c03c83af058a12cc1784003831224d44034001805a003437680090dba007c00186af009623fc40888b90d2e213c33e866104e200042f980d30b5e1b8c09986e68013007c00186af001a012c47f88b9146e0f1437686970af21984427867d04e20744000899c800b009c36f40038096000c16e804b005a1e4c2c8800d159d000e02580050db600a4004804903fa0d8426e80a5000602dc022803701f500260048029007617dc007801b072e03e405a802509ca0884010840d047a0e0c01f40218bee006c0078025005602d200dc00f0052224c242821f09e20aec00d89871201006e0078893043e121427882bb031a0f140238388801f00a400480531126003c02d801b05a20084009405b80520024029800f11260634023c9bb1172007e00f804a801f00a4004800f00b602bc05880a9044a04d4023838100c6007452e80bd0f25018e1a0833508b5016e1e2819880a70e5c40f80b4804315a41cb82bb15d500260108009072e15a441f812f009213ac3a683030026011e1e2885e801300a441f8049112604443ea80470446016c1e28009070a268420c82ad00a629e202dc021025e1032029c2a90af1011e010812f081a20fc0888893004a00ae1e280e4804300a441f802b0042224c01282288043011c0158029107e01242b4818d072e13cc15d8385079226ec4818020808f00ac0148053107e1f342768245049628942b48485004a05b2015c0470056014e18f84ee805700a40238987005628943e64047907e01241c580ad040d00ae41f8049005602d43a6801a805700a40098383107e00ec2428479007d00a601d802b005200340934029805600ec014821d0436224c02380490c520094060809b09de0c3c18a831f071500ae014821b008e044423288930c5201243ea80910056009410e821300761a5c129862504f22bdc02d8acd040e037427780530715016e12985870dda1b7c132850b14aa147c3bb8089144227bc2d0835501a1011e014821b112608742fb848706c201ac04c402980b600a42fb8487026e0114067883d107e2a840dd831b14aa007405d809e808b04dc046402988321bac014801e807f01241e28955007e248406a4029808a00a41508828808b1894449848506120864278402980761a5c13c805b04a609dc312804900520e5c07c80b5044e119423f812f09d213940228ab51172021403a40458b0e1b7c132804715de01140098063066610341938381116d018e3bb806313de062c03e8a2080c70d1c1a14029831a224c031823b15ee0674014813080c7016c01d80630ace0124065819d048a01fc52a809b0176023441e831b013f0f1422d4063831a224c01d85f7048e20cc0988ab5018a018c04d84ef025e08444be409b82a6256a031c4e903b6091418f831d0715016e01d802706c2036c2fb80630536016c0b381db048a0c141ea406386c2189424e830b080628541f78a25025e29541138569110d016e1b085f700760fec1f6830d007e0f144aa403f80920f2404f403b809600b447f801e805b00b437580050db500e632185f10c8a06040ec861900ae1f4201bc4dd03fa030c05280028013012400440358b761a52016c5910095005e2c585db023d001600282dd000a003437685af06e6005c1df89610af215d43c683a300761cd41ef81f903fe12fc01b846f0d4a1a2c36f881b03020d4c084862c802f003437685b10d8a00343768373002e00dc36f802d12c2271c47e83b107961b7408d842101ce184c2f5810d12bd00b60068aca800b003437685af000a00b400f89c70dcd00b6002800d0dda16bc01684d90dcd00b6002837307b10016270800d0dda16bc0028035005a1b9a01ac6e106e600dc36f801f1022046c0068789097e1f041d881ff0fb6164403186ed0cc21b8c3f9842108ce0fd42c885070a0a016c305817506f200d401c803f059a035c0f9863b01ce05fc548405b8842119c31587dd0c0e040408182e700b6) (ReplayFast.packedGroup 5 0x19c01787b110a2026c28580310c320d3c1a981770de603d437a403180ee119c018872c805f006c2b886450c861f742f8804f00ba190c3ee86450c3200bc018869f0e3e096c20f80f08063119c08740158032282c022867d03e200143c58845007e10c43d8885104ca142c00a884f024200e41a980308073211434c86f30dea130c51f8649021600e200ac045007e1ec41328851086200644228a0b0cfa07c4002878b02321dc400d8329067e15c432286490c8617ac31785f100720d4c03680630c32162c39a86a30e421cac0df80f7002a015c02c83ad078219b201cc6f70d32162c01c403f80322114505804503e2167c3c5804f1326213c09080318c32191450b85708033011408b806f00620ec401f811314e20064149403f8062282c022806f00920ecc002835300c20484357867d0f1600f401f870311ca08b40384049808a1e2c363804914e203fa024c78b004500c6022806100de04843578a0b109e045c33e81f1000a01e41a98049022629c414984cf003215c41e086450bce1864018822d02460a942f04049808a001403c835300c201bc09086af1416213c08b830703e20124291879b049a107430180970ae2191432186190fba23944178ab2809300141a9867d03e201ac36886cd0da611a426680490f0101ae0f880770cfa00141a985bf024201d403586450bca15c424781e880f30114030806f1416213c2cf878b00f2013c5388a8080f31e2c379804500c21bdc0378121141607c405c4037808a1e2c1fc803680ef1b342df872280eb1cd4352846913e9004e2c98595016611e427684eb02921d9c009406d86a60fdc1bd403389e2011c0a7803280bf0c5c18c881280bb1af4384872d0d4a01742c7841f0336017a035c6bd014e1cd2033c58f0251018e0c08a7280bb2bf435e405b937a0ea202ac3ad05860bc2029c0b309a6237406c87e28077015400e40118b2a041c0a7801108ee00ec02982d880ab11bc1c94053857a211a028c3f106f1013602e81168097060c118404982b6226a023c3cf061d00660648018808b03b4013403f80ce00aa01ec04d00690006000809c8077000405040378002061a01ac0010da900b6000873680570004353402980021d0a013c0010dd10096000870a8043000437d401d80021cba00dc0010e910036000801b0a3a009c36f808b10a201540a5800d003a020c3d68021004a1b5435686cd0d2a1b240c4846709860d5430c85f30c5a191414e8423020a037a012c51d0036022c42880550296007404187ad0042003401386df005200ac360870d0d521c9c1aa81df004900ae2dd80298002147400d808b10a201540a5801d0106)))) (q (q (ReplayFast.packedGroup 4 0x12fc24d84a108f61fe200bc78b0db5002e00a8a0b008a19f40f88007000a1e2c00586c70d9e1b4c1a989930b2a131c03386ad045615c40c186450c3204242f585e70ac21b44074801a801701140198015141619f40f88007091200142c889930b2a038411586af0306005c1a985bf0e5a1cd4237858d0096182c2f280430082068433783f902861c2402f800a80670054505804503e2001c00289930b2a213c12c80170b7e00dc39a801388f2004c2c981070a66052401940378e5a00961a980688037237c2c982cb00a1005e3c580fc802b001c23b8595002a014c2c94015808a001c4c98a0b009a00463c58010800f001c0134003845a162c015818106a60094001804b071e0ddc00b4007808a282c3c581f1000e021c026801b002a15c400cc037005d00560228a0b0cfa001c07089930d5e060c0268845010e0484002878b0c8a18641a98a80800f0114002878b002a0ec400c800d005e10c43d8885113b6016c04d81b701761ff4003845d008e04b44314019802a0ec400c8045132600e421887b1022604ec02d89e700a900e600c801513260484505884f108a01140f8859f0f16013c30c85f304aa0ecc5814031927e0112017c03d01fa0ecc2df8708802b0064505804503e200142cf878b002a003400d85710c8a19243178993109e) (ReplayFast.packedGroup 3 0x1e2c0108a0b0002002c33e8005005a11bc00a8002802f264c0038a0b008a00142ca82590026264c008804500161e2c01780158f62214409d89d68023282c00880068017009c0228a0b0cfa00143c581f1002a002c006801b002e1a5436386cf0da2060401240178016005c00dc0870089005e022800b001a282c0f88005002e0d4c00d8033006e01a43514037802e006c50581f1006e19140ca40378066005c022800506a6001c2c983f10b2a08ac505867d0bce208c074899300ce03ca019ca0b00c9006e022800506a6001c00585950b260fc40068015141619f40f8878b0e561a842c5818110c6053c07986450ae2)) (q (ReplayFast.packedGroup 2 0x1140028007000200342ca85930036264c03386af10c6000c0a78035004200ac01688dd06a600ea001c007008a00042ca859300160ec43c588630062053c01184310f622144004807309350006013800100161e2c00c4001800e282c02280050b2a264c12c8013002e00ac01a89930d5e099c008801d008a) (q (ReplayFast.packedGroup 1 0x40028009000e003c0ab8002800b00142dc86e70013009c002801f1462000a000c0010299001e0008028800b00043754003804e2b0c000c7fb0f16) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307655 : (runProg 6 (evenMask 217) (s2307655,get4 s2307655 0) p2307655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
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
  intro h20 h36 h54 h58 h59 h64 h84 h100 h112 h122 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have good : Claims4 f s2307655 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1417,(R u112 Z2359 112),Z3596⟩,⟨Z576,Z1569,(R u121 Z2528 121),Z4053⟩,⟨(R u20 Z902 20),Z1883,(R u54 Z2765 54),Z4123⟩,⟨(R u57 Z1220 57),Z2158,(R u57 Z3111 57),(R u57 Z1220 57)⟩⟩,⟨⟨Z391,(R Z1476 u125 125),Z2394,Z3775⟩,⟨(R u70 Z661 70),Z1614,(R (R Z2593 u118 118) u122 122),Z4071⟩,⟨Z1019,(R u70 Z1944 70),Z2836,Z4148⟩,⟨(R Z1291 u58 58),Z2207,(R Z3237 u59 59),(R Z1291 u58 58)⟩⟩,⟨⟨Z437,Z1511,Z2425,Z3854⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),Z2648,Z4088⟩,⟨(R u6 Z1071 6),(R u71 Z2004 71),Z2856,Z4164⟩,⟨(R Z1346 u59 59),(R u112 Z2256 112),Z3317,(R Z1346 u59 59)⟩⟩,⟨⟨Z493,Z1532,(R (R u112 Z2486 112) u128 128),(R (R Z4020 u36 36) u100 100)⟩,⟨(R u65 Z828 65),(R (R Z1745 u66 66) u100 100),Z2700,(R (R Z4106 u36 36) u100 100)⟩,⟨(R u71 Z1144 71),(R u121 Z2096 121),(R u57 Z2927 57),(R u71 Z1144 71)⟩,⟨(R u20 Z1383 20),Z2317,Z3517,(R u20 Z1383 20)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1428,Z2363,Z3663⟩,⟨Z580,Z1573,Z2541,Z4058⟩,⟨Z916,Z1890,(R u54 Z2779 54),Z4128⟩,⟨(R u57 Z1229 57),(R Z2167 u122 122),(R u57 Z3118 57),(R u57 Z1229 57)⟩⟩,⟨⟨(R u65 Z403 65),(R Z1480 u125 125),(R u112 Z2410 112),Z3783⟩,⟨(R u70 Z670 70),Z1625,(R Z2618 u59 59),Z4075⟩,⟨Z1034,Z1958,Z2840,Z4152⟩,⟨Z1297,(R Z2219 u123 123),(R (R Z3262 u123 123) u128 128),Z1297⟩⟩,⟨⟨Z457,Z1516,(R u112 Z2465 112),Z3862⟩,⟨(R u71 Z732 71),Z1687,(R u20 Z2654 20),Z4092⟩,⟨(R u70 Z1091 70),(R u112 Z2045 112),Z2891,(R u70 Z1091 70)⟩,⟨(R Z1370 u123 123),Z2265,Z3331,(R Z1370 u123 123)⟩⟩,⟨⟨Z513,Z1538,(R u57 Z2493 57),Z4025⟩,⟨Z845,Z1783,Z2745,(R (R Z4110 u36 36) u100 100)⟩,⟨(R u71 Z1152 71),(R u121 Z2104 121),(R u121 Z2943 121),(R u71 Z1152 71)⟩,⟨Z1388,(R Z2325 u125 125),Z3566,Z1388⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1456,(R u112 Z2368 112),Z3716⟩,⟨Z612,Z1579,(R Z2565 u58 58),Z4062⟩,⟨Z942,(R Z1901 u69 69),Z2811,Z4133⟩,⟨(R u121 Z1252 121),Z2179,Z3158,(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z411 65),Z1486,(R u112 Z2414 112),Z3817⟩,⟨(R u70 Z677 70),(R Z1636 u128 128),Z2630,Z4079⟩,⟨Z1041,(R u71 Z1991 71),Z2845,Z4156⟩,⟨(R Z1317 u122 122),Z2223,(R u64 Z3268 64),(R Z1317 u122 122)⟩⟩,⟨⟨(R Z469 u66 66),Z1522,(R u112 Z2472 112),Z3880⟩,⟨(R u112 Z781 112),Z1724,(R u20 Z2662 20),Z4097⟩,⟨(R Z1105 u118 118),(R u57 Z2067 57),(R (R Z2906 u118 118) u128 128),(R Z1105 u118 118)⟩,⟨Z1375,Z2289,Z3372,Z1375⟩⟩,⟨⟨(R Z522 u67 67),Z1547,(R u57 Z2502 57),Z4029⟩,⟨Z878,(R (R Z1795 u67 67) u100 100),(R (R Z2751 u118 118) u125 125),Z4114⟩,⟨Z1158,Z2112,(R (R Z3076 u58 58) u59 59),Z1158⟩,⟨(R u20 Z1393 20),Z2329,Z3572,(R u20 Z1393 20)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1465,Z2374,Z3733⟩,⟨(R Z627 u69 69),Z1584,(R (R Z2588 u118 118) u122 122),Z4066⟩,⟨(R (R Z949 u67 67) u84 84),(R u54 (R u6 Z1925 6) 54),Z2824,Z4137⟩,⟨(R u121 Z1260 121),(R Z2193 u59 59),(R (R (R Z3208 u118 118) u125 125) u128 128),(R u121 Z1260 121)⟩⟩,⟨⟨Z425,Z1505,Z2419,Z3837⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),(R Z2644 u123 123),Z4084⟩,⟨(R Z1051 u69 69),(R u71 Z1999 71),Z2850,Z4160⟩,⟨Z1322,Z2239,(R u64 Z3275 64),Z1322⟩⟩,⟨⟨Z480,Z1528,(R (R u112 Z2482 112) u128 128),Z4016⟩,⟨(R u1 Z798 1),(R (R Z1741 u66 66) u100 100),Z2684,Z4101⟩,⟨(R u7 Z1126 7),(R u57 Z2080 57),(R Z2910 u128 128),(R u7 Z1126 7)⟩,⟨Z1379,Z2309,Z3384,Z1379⟩⟩,⟨⟨Z556,Z1564,(R u121 Z2519 121),Z4049⟩,⟨(R (R Z894 u66 66) u84 84),Z1869,(R u54 Z2758 54),Z4119⟩,⟨Z1198,(R Z2138 u58 58),(R (R (R Z3101 u122 122) u123 123) u128 128),Z1198⟩,⟨Z1408,(R Z2353 u48 48),Z3578,Z1408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1420,Z2360,Z3598⟩,⟨(R Z577 u68 68),Z1570,(R u121 Z2529 121),Z4054⟩,⟨(R u20 Z905 20),Z1884,(R u54 Z2766 54),Z4125⟩,⟨(R u57 Z1223 57),Z2161,(R u57 Z3112 57),(R u57 Z1223 57)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1477 u125 125),Z2399,Z3776⟩,⟨(R u70 Z664 70),Z1619,Z2594,Z4072⟩,⟨Z1022,(R u70 Z1946 70),Z2837,Z4149⟩,⟨(R Z1292 u58 58),Z2209,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z1292 u58 58)⟩⟩,⟨⟨Z440,Z1512,Z2427,Z3858⟩,⟨(R u71 Z727 71),(R u65 Z1681 65),Z2649,Z4089⟩,⟨(R u54 (R u6 Z1076 6) 54),Z2005,Z2857,Z4165⟩,⟨(R Z1347 u59 59),Z2259,Z3319,(R Z1347 u59 59)⟩⟩,⟨⟨Z503,Z1533,(R (R u112 Z2487 112) u128 128),Z4021⟩,⟨(R u65 Z830 65),Z1746,(R u54 Z2707 54),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u71 Z1146 71),(R u121 Z2098 121),(R u57 Z2928 57),(R u71 Z1146 71)⟩,⟨(R u20 Z1384 20),Z2320,Z3521,(R u20 Z1384 20)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1450,Z2365,Z3707⟩,⟨Z590,Z1575,(R u54 Z2548 54),Z4059⟩,⟨Z935,Z1892,Z2806,Z4129⟩,⟨(R u121 Z1246 121),(R Z2168 u122 122),(R u57 Z3122 57),(R u121 Z1246 121)⟩⟩,⟨⟨(R u65 Z405 65),Z1481,(R u112 Z2411 112),Z3784⟩,⟨(R u70 Z673 70),Z1630,(R Z2620 u59 59),Z4076⟩,⟨Z1035,(R u7 Z1977 7),Z2841,Z4153⟩,⟨Z1306,(R Z2220 u123 123),(R (R Z3263 u123 123) u125 125),Z1306⟩⟩,⟨⟨Z463,Z1517,(R u112 Z2466 112),Z3866⟩,⟨Z735,Z1693,(R u20 Z2656 20),Z4093⟩,⟨(R u70 Z1095 70),(R u112 Z2051 112),Z2892,(R u70 Z1095 70)⟩,⟨(R Z1371 u123 123),(R u112 Z2268 112),Z3335,(R Z1371 u123 123)⟩⟩,⟨⟨Z516,Z1541,(R u57 Z2496 57),Z4026⟩,⟨(R u20 Z847 20),Z1786,(R (R Z2747 u118 118) u125 125),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u71 Z1153 71),(R u121 Z2106 121),(R u121 Z2944 121),(R u71 Z1153 71)⟩,⟨(R u20 Z1389 20),(R Z2326 u125 125),Z3568,(R u20 Z1389 20)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1457,(R u112 Z2369 112),Z3718⟩,⟨Z616,Z1581,Z2570,Z4063⟩,⟨(R (R Z945 u67 67) u84 84),Z1905,Z2813,Z4134⟩,⟨(R u121 Z1255 121),Z2185,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R u121 Z1255 121)⟩⟩,⟨⟨Z417,Z1487,(R u112 Z2415 112),Z3830⟩,⟨(R u70 Z679 70),(R Z1637 u128 128),Z2632,Z4080⟩,⟨Z1043,(R u71 Z1993 71),Z2846,Z4157⟩,⟨(R Z1318 u122 122),Z2226,(R u64 Z3269 64),(R Z1318 u122 122)⟩⟩,⟨⟨(R Z472 u66 66),Z1523,(R u112 Z2474 112),Z3881⟩,⟨(R u112 Z784 112),Z1725,Z2674,Z4098⟩,⟨(R u7 Z1120 7),(R u57 Z2070 57),(R (R Z2907 u118 118) u128 128),(R u7 Z1120 7)⟩,⟨Z1376,Z2297,Z3373,Z1376⟩⟩,⟨⟨(R Z524 u67 67),Z1561,(R u57 Z2505 57),Z4030⟩,⟨Z880,(R (R Z1796 u67 67) u100 100),(R Z2752 u125 125),Z4116⟩,⟨(R u20 Z1181 20),Z2117,Z3098,(R u20 Z1181 20)⟩,⟨Z1402,Z2334,Z3574,Z1402⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1466,Z2380,Z3737⟩,⟨(R Z628 u69 69),Z1585,(R (R Z2589 u118 118) u122 122),Z4067⟩,⟨(R u20 Z973 20),(R u70 Z1935 70),Z2833,Z4138⟩,⟨(R u121 Z1261 121),(R Z2195 u59 59),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u121 Z1261 121)⟩⟩,⟨⟨Z431,Z1508,Z2420,Z3839⟩,⟨(R u71 Z720 71),(R u65 Z1673 65),(R Z2645 u123 123),Z4085⟩,⟨(R Z1053 u69 69),(R u71 Z2000 71),Z2853,Z4161⟩,⟨Z1334,(R u112 Z2250 112),(R u64 Z3277 64),Z1334⟩⟩,⟨⟨Z481,Z1529,(R u112 Z2483 112),Z4017⟩,⟨(R u65 Z821 65),(R (R Z1742 u66 66) u100 100),(R (R Z2696 u84 84) u100 100),(R (R Z4102 u36 36) u100 100)⟩,⟨(R u7 Z1129 7),(R u57 Z2081 57),(R (R Z2911 u118 118) u128 128),(R u7 Z1129 7)⟩,⟨(R u20 Z1380 20),Z2311,Z3408,(R u20 Z1380 20)⟩⟩,⟨⟨Z559,Z1565,(R u121 Z2522 121),Z4050⟩,⟨(R (R Z895 u66 66) u84 84),(R Z1875 u5 5),(R u54 Z2761 54),Z4120⟩,⟨Z1204,(R Z2140 u58 58),(R (R Z3104 u122 122) u128 128),Z1204⟩,⟨Z1411,(R u112 Z2356 112),Z3579,Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1422 u84 84),Z2361,Z3613⟩,⟨(R Z578 u68 68),Z1571,(R u121 Z2531 121),Z4056⟩,⟨(R u20 Z907 20),Z1886,(R u54 Z2770 54),Z4126⟩,⟨(R u57 Z1225 57),(R Z2164 u122 122),(R u57 Z3116 57),(R u57 Z1225 57)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1478 u125 125),Z2401,Z3778⟩,⟨(R u70 Z667 70),Z1621,(R Z2615 u59 59),Z4073⟩,⟨(R Z1027 u5 5),(R u70 Z1949 70),Z2838,Z4150⟩,⟨(R Z1293 u58 58),Z2211,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z1293 u58 58)⟩⟩,⟨⟨Z451,Z1513,(R u112 Z2462 112),Z3859⟩,⟨(R u71 Z729 71),(R u65 Z1682 65),(R u20 Z2651 20),(R (R Z4090 u36 36) u100 100)⟩,⟨(R u70 Z1086 70),(R u112 Z2039 112),Z2858,Z4166⟩,⟨(R Z1348 u59 59),(R u112 Z2261 112),Z3320,(R Z1348 u59 59)⟩⟩,⟨⟨Z507,Z1534,Z2488,Z4022⟩,⟨(R u65 Z832 65),Z1760,Z2739,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u71 Z1148 71),(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 Z1148 71)⟩,⟨(R u20 Z1386 20),(R Z2323 u125 125),Z3563,(R u20 Z1386 20)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1451,(R u112 Z2366 112),Z3708⟩,⟨Z599,Z1576,Z2551,Z4060⟩,⟨Z937,Z1895,Z2807,Z4130⟩,⟨(R u121 Z1249 121),(R Z2169 u122 122),(R u57 Z3123 57),(R u121 Z1249 121)⟩⟩,⟨⟨(R u65 Z408 65),Z1482,(R u112 Z2412 112),Z3786⟩,⟨(R u70 Z674 70),Z1634,Z2626,Z4077⟩,⟨Z1037,(R u7 Z1978 7),Z2843,Z4154⟩,⟨Z1307,(R Z2221 u123 123),(R u64 Z3265 64),Z1307⟩⟩,⟨⟨Z466,Z1518,(R u112 Z2468 112),Z3868⟩,⟨(R u112 Z772 112),Z1701,Z2658,Z4095⟩,⟨(R u70 Z1097 70),(R (R Z2060 u72 72) u100 100),Z2895,(R u70 Z1097 70)⟩,⟨(R Z1372 u123 123),(R Z2273 u100 100),Z3339,(R Z1372 u123 123)⟩⟩,⟨⟨Z519,Z1545,(R u57 Z2497 57),Z4027⟩,⟨(R u20 Z856 20),Z1789,(R (R Z2748 u118 118) u125 125),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u71 Z1155 71),(R u121 Z2107 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z1155 71)⟩,⟨(R u20 Z1390 20),(R Z2327 u125 125),Z3569,(R u20 Z1390 20)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1460,(R u112 Z2371 112),Z3719⟩,⟨Z622,Z1582,Z2571,Z4064⟩,⟨(R (R Z947 u67 67) u84 84),(R u6 Z1923 6),Z2817,Z4135⟩,⟨(R u121 Z1257 121),Z2188,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),(R u121 Z1257 121)⟩⟩,⟨⟨Z421,Z1488,(R u112 Z2416 112),Z3833⟩,⟨(R u7 Z703 7),(R Z1638 u128 128),(R Z2641 u123 123),Z4081⟩,⟨Z1045,(R u71 Z1994 71),Z2847,Z4158⟩,⟨(R Z1319 u122 122),Z2227,(R u64 Z3271 64),(R Z1319 u122 122)⟩⟩,⟨⟨(R Z473 u66 66),Z1525,(R u112 Z2476 112),Z3882⟩,⟨(R Z786 u72 72),Z1727,Z2675,Z4099⟩,⟨(R u7 Z1122 7),(R u57 Z2076 57),(R Z2908 u118 118),(R u7 Z1122 7)⟩,⟨(R u20 Z1377 20),Z2299,Z3380,(R u20 Z1377 20)⟩⟩,⟨⟨(R Z525 u67 67),Z1562,(R u57 Z2506 57),Z4031⟩,⟨Z889,(R (R Z1797 u67 67) u100 100),(R u54 Z2754 54),Z4117⟩,⟨Z1191,Z2126,(R (R (R Z3099 u122 122) u123 123) u128 128),Z1191⟩,⟨Z1405,Z2335,Z3575,Z1405⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1468,Z2382,Z3749⟩,⟨(R u6 Z638 6),Z1586,(R Z2591 u122 122),Z4068⟩,⟨Z1004,(R u70 Z1938 70),Z2834,Z4139⟩,⟨Z1263,Z2197,(R (R (R Z3210 u118 118) u122 122) u128 128),Z1263⟩⟩,⟨⟨Z433,Z1509,Z2422,Z3840⟩,⟨(R u71 Z721 71),(R u65 Z1675 65),(R Z2646 u123 123),Z4086⟩,⟨(R Z1056 u69 69),(R u71 Z2002 71),Z2854,Z4162⟩,⟨(R Z1344 u59 59),Z2252,(R u64 Z3279 64),(R Z1344 u59 59)⟩⟩,⟨⟨Z484,Z1530,(R (R u112 Z2484 112) u128 128),Z4018⟩,⟨(R u65 Z824 65),(R (R Z1743 u66 66) u100 100),(R (R Z2697 u84 84) u100 100),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u71 Z1139 71),(R u57 Z2083 57),(R u57 Z2923 57),(R u71 Z1139 71)⟩,⟨Z1381,Z2313,Z3508,Z1381⟩⟩,⟨⟨Z565,Z1566,(R u121 Z2523 121),(R (R Z4051 u36 36) u100 100)⟩,⟨(R (R Z897 u66 66) u84 84),Z1879,(R u54 Z2762 54),Z4121⟩,⟨(R (R Z1210 u72 72) u84 84),(R Z2141 u58 58),(R u57 Z3106 57),(R (R Z1210 u72 72) u84 84)⟩,⟨Z1413,(R u112 Z2357 112),Z3591,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1425 u84 84),Z2362,Z3620⟩,⟨(R Z579 u68 68),Z1572,(R u121 Z2532 121),Z4057⟩,⟨Z913,Z1889,(R u54 Z2771 54),Z4127⟩,⟨(R u57 Z1226 57),(R Z2166 u122 122),(R u57 Z3117 57),(R u57 Z1226 57)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1479 u125 125),(R u112 Z2409 112),Z3780⟩,⟨(R u70 Z668 70),Z1624,(R Z2616 u59 59),Z4074⟩,⟨Z1032,(R Z1952 u118 118),Z2839,Z4151⟩,⟨(R Z1294 u58 58),(R Z2217 u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z1294 u58 58)⟩⟩,⟨⟨Z454,Z1514,(R u112 Z2463 112),Z3861⟩,⟨(R u71 Z730 71),(R u65 Z1684 65),Z2652,Z4091⟩,⟨(R u70 Z1089 70),Z2040,Z2859,Z4167⟩,⟨Z1354,(R u112 Z2262 112),Z3321,Z1354⟩⟩,⟨⟨Z510,Z1535,(R u57 Z2490 57),Z4023⟩,⟨Z840,Z1763,Z2742,(R (R Z4109 u36 36) u100 100)⟩,⟨(R u71 Z1150 71),(R u121 Z2102 121),(R u121 Z2942 121),(R u71 Z1150 71)⟩,⟨Z1387,Z2324,Z3564,Z1387⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1453,(R u112 Z2367 112),Z3713⟩,⟨Z610,Z1578,(R u54 Z2554 54),Z4061⟩,⟨Z939,(R Z1900 u69 69),Z2808,Z4131⟩,⟨(R u121 Z1251 121),Z2177,(R u57 Z3124 57),(R u121 Z1251 121)⟩⟩,⟨⟨(R u65 Z409 65),Z1485,(R u112 Z2413 112),Z3789⟩,⟨(R u70 Z676 70),(R Z1635 u128 128),Z2627,(R (R Z4078 u36 36) u100 100)⟩,⟨Z1039,(R u71 Z1988 71),Z2844,Z4155⟩,⟨Z1309,(R Z2222 u123 123),(R u64 Z3266 64),Z1309⟩⟩,⟨⟨(R Z468 u66 66),Z1519,(R u112 Z2470 112),Z3875⟩,⟨(R u112 Z775 112),Z1710,(R u20 Z2660 20),Z4096⟩,⟨(R u70 Z1100 70),Z2064,Z2904,(R u70 Z1100 70)⟩,⟨(R Z1374 u123 123),Z2276,Z3341,(R Z1374 u123 123)⟩⟩,⟨⟨(R Z521 u67 67),Z1546,(R u57 Z2499 57),Z4028⟩,⟨(R u20 Z860 20),(R (R Z1794 u67 67) u100 100),(R (R Z2750 u118 118) u125 125),Z4113⟩,⟨(R u71 Z1156 71),(R u121 Z2109 121),Z3052,(R u71 Z1156 71)⟩,⟨(R u20 Z1392 20),(R Z2328 u125 125),Z3570,(R u20 Z1392 20)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1462,Z2372,Z3722⟩,⟨Z625,Z1583,Z2583,(R (R Z4065 u36 36) u100 100)⟩,⟨(R (R Z948 u67 67) u84 84),(R u54 (R u6 Z1924 6) 54),Z2823,Z4136⟩,⟨(R u121 Z1258 121),(R Z2191 u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u121 Z1258 121)⟩⟩,⟨⟨Z424,Z1494,(R u112 Z2418 112),Z3835⟩,⟨(R u71 Z714 71),(R Z1639 u128 128),(R Z2642 u123 123),Z4083⟩,⟨Z1048,(R u71 Z1997 71),Z2849,Z4159⟩,⟨(R Z1320 u122 122),Z2233,(R u64 Z3273 64),(R Z1320 u122 122)⟩⟩,⟨⟨Z474,Z1526,(R u112 Z2479 112),Z3883⟩,⟨Z792,Z1736,Z2678,Z4100⟩,⟨(R u7 Z1124 7),(R u57 Z2078 57),(R (R Z2909 u118 118) u128 128),(R u7 Z1124 7)⟩,⟨Z1378,Z2304,Z3382,Z1378⟩⟩,⟨⟨(R Z526 u67 67),Z1563,(R u121 Z2516 121),Z4048⟩,⟨(R (R Z892 u66 66) u84 84),Z1860,(R u54 Z2755 54),Z4118⟩,⟨Z1193,Z2130,(R (R (R Z3100 u122 122) u123 123) u128 128),Z1193⟩,⟨Z1407,Z2336,Z3577,Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z373 1),Z1471,Z2393,Z3763⟩,⟨(R u6 Z650 6),Z1589,(R (R Z2592 u118 118) u122 122),Z4070⟩,⟨Z1013,(R u70 Z1940 70),Z2835,Z4147⟩,⟨Z1269,Z2201,Z3211,Z1269⟩⟩,⟨⟨Z434,Z1510,Z2424,Z3841⟩,⟨(R u71 Z723 71),(R u65 Z1676 65),Z2647,Z4087⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),Z2855,Z4163⟩,⟨(R Z1345 u59 59),(R u112 Z2255 112),(R u64 Z3282 64),(R Z1345 u59 59)⟩⟩,⟨⟨Z490,Z1531,(R (R u112 Z2485 112) u128 128),Z4019⟩,⟨(R u65 Z826 65),(R Z1744 u66 66),(R (R Z2698 u84 84) u100 100),(R (R Z4104 u36 36) u100 100)⟩,⟨(R u71 Z1142 71),(R u121 Z2093 121),(R u57 Z2926 57),(R u71 Z1142 71)⟩,⟨Z1382,Z2315,Z3515,Z1382⟩⟩,⟨⟨Z569,Z1567,(R u121 Z2525 121),Z4052⟩,⟨Z898,Z1880,(R u54 Z2764 54),Z4122⟩,⟨Z1216,Z2154,(R u57 Z3110 57),Z1216⟩,⟨Z1414,(R u112 Z2358 112),Z3593,Z1414⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307655 ok2307655)
