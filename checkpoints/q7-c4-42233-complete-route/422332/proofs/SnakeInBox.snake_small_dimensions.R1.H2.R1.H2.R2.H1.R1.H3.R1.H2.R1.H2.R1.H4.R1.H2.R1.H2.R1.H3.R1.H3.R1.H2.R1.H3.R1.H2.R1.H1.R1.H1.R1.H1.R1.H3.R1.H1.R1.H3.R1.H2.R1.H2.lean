import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2474097 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138553766936676) (lf 155655) (lf 155655)) (lf 8560118009301034107016) (lf 14497259716) (lf 3178785)) (node (lf 1695879) (lf 101716973625493) (lf 7181459491) (lf 3391835)) (node (lf 1261025489527685140) (lf 1564735) (lf 130307900350637) (lf 11275378728)) (node (lf 10805813401) (lf 1630403) (lf 140754468831420) (lf 15704662122))) (node (node (lf 873787397950718084) (lf 4094009381) (lf 136354006204568) (lf 3195179)) (node (lf 5570207763) (lf 104465954168998) (lf 129757741613220) (lf 3359083)) (node (lf 6107127827) (lf 17248542909) (lf 69826438324271) (lf 16644087928)) (node (lf 55528894308389) (lf 120410282221763) (lf 1153061708313116862) (lf 139648178307096))) (node (node (lf 1368199) (lf 4228243495) (lf 6107602973) (lf 3424567)) (node (lf 83418980840616371454885892) (lf 16711622837) (lf 61030211084331) (lf 3252619)) (node (lf 10805813403) (lf 5570601027) (lf 974899) (lf 1105992)) (node (lf 8412526040113757855876) (lf 7449747535) (lf 3547567) (lf 128654940913716))) (node (node (lf 1417373) (lf 11879702697) (lf 69825364451359) (lf 3227975)) (node (lf 30238650343447) (lf 1414163271698956314) (lf 7315742797) (lf 3539325)) (node (lf 10805829787) (lf 97926681079912863791333380) (lf 140754200363224) (lf 10201735192)) (node (lf 26940786663433) (lf 5436448841) (lf 3391763) (lf 16643981384)))) (node (node (node (node (lf 548883) (lf 139653681234026) (lf 548883) (lf 548883)) (lf 7181000739) (lf 14967054535) (lf 3227941)) (node (lf 927837191354318982) (lf 101167217803412) (lf 59930162274341) (lf 3408225)) (node (lf 88520954929301) (lf 8523341871) (lf 139104127590573) (lf 12214902838)) (node (lf 2885984291) (lf 12101424440460528091144) (lf 69826438225983) (lf 16912621692))) (node (node (lf 303109) (lf 11611234469) (lf 6107586635) (lf 3457325)) (node (lf 82814444134824463330082835) (lf 104465886920854) (lf 16040648871) (lf 3285391)) (node (lf 120407060603027) (lf 17248542881) (lf 16040943791) (lf 17046741118)) (node (lf 99517145063587) (lf 630859) (lf 141304291885304) (lf 116559507521576))) (node (node (lf 684626317392527492) (lf 12819243183) (lf 1024085) (lf 3506491)) (node (lf 117108525670547) (lf 12416524441) (lf 61030076801067) (lf 3449251)) (node (lf 12684894365) (lf 97322144410151951708749891) (lf 1666396739890462770) (lf 14630838362)) (node (lf 10846892702916925472774) (lf 7449862223) (lf 3195149) (lf 12214403126))) (node (node (lf 253969) (lf 434227) (lf 17114587343) (lf 3424585)) (node (lf 100615985504407) (lf 4094074909) (lf 59930565189677) (lf 3441023)) (node (lf 10671579287) (lf 125908377182403) (lf 2089213) (lf 12080783412)) (node (lf 1333091880732508168) (lf 6107603027) (lf 3211543) (lf 125358553464916)))) (node (node (node (lf 1335429) (lf 1417261) (lf 14899937478) (lf 3309863)) (node (lf 401425) (lf 11437260579116744491030) (lf 1603340847750348836) (lf 3195235)) (node (lf 6789122479188201341064) (lf 11732696719070564040734) (lf 1135037413930401964) (lf 14228168788)) (node (lf 11476967587) (lf 1663051) (lf 1720444884026638398) (lf 98966247473176))) (node (node (lf 1351813) (lf 15906218149) (lf 52232909905947) (lf 3375413)) (node (lf 84672462880915) (lf 136901614297269) (lf 15973531814) (lf 3441009)) (node (lf 1286173) (lf 1153025970829459632) (lf 7449976913) (lf 10201653272)) (node (lf 125906229436579) (lf 7315497029) (lf 3219847) (lf 136350717116456))) (node (node (lf 630801) (lf 12819226791) (lf 12839492371139302883356) (lf 3547567)) (node (lf 117110136316053) (lf 4228358187) (lf 13355938164705535279146) (lf 3187075)) (node (lf 2214846487) (lf 111063963566275) (lf 2039929) (lf 15704580202)) (node (lf 12282306727) (lf 16040714443) (lf 3326221) (lf 128655075131446))) (node (node (lf 647175) (lf 417811) (lf 778273) (lf 3195211)) (node (lf 12282159251) (lf 68723570810925) (lf 7315693645) (lf 1105925)) (node (lf 14966841503) (lf 1026937276495052932) (lf 2089179) (lf 1187912)) (node (lf 128105521160359) (lf 6107586579) (lf 3424537) (lf 139652204838996)))) (node (node (node (lf 1597575) (lf 7315234859) (lf 16711885013) (lf 3457321)) (node (lf 1450129) (lf 93696104730988573316399126) (lf 130307497435301) (lf 3424613)) (node (lf 7969822190145161560200) (lf 140200551833775) (lf 7449960495) (lf 15301910628)) (node (lf 55528088969251) (lf 58829979639883) (lf 141304358887647) (lf 125354526933016))) (node (node (lf 319495) (lf 4228259887) (lf 745549) (lf 3506485)) (node (lf 29139004497941) (lf 136901614297257) (lf 136904835899561) (lf 3359091)) (node (lf 270365) (lf 1153024871049330848) (lf 1657385143260282928) (lf 12080701492)) (node (lf 125906229502117) (lf 14027432133) (lf 3416479) (lf 12080185396))) (node (node (lf 1417361) (lf 1450033) (lf 6376087583) (lf 3227973)) (node (lf 7822230220957683957892) (lf 3422904347) (lf 1071986469458493610) (lf 3416479)) (node (lf 4228112411) (lf 46734412161093) (lf 25233924214) (lf 16912539772)) (node (lf 6715398561535624495238) (lf 8781650092566125297862) (lf 3260687) (lf 14227767368))) (node (node (lf 1433745) (lf 1387141674136125460) (lf 7181475939) (lf 3391829)) (node (lf 18143619768341) (lf 16980091061) (lf 68726792429645) (lf 1187973)) (node (lf 2214830105) (lf 43435608825923) (lf 8389500989) (lf 14630920282)) (node (lf 6789194545579406164104) (lf 5704933397) (lf 3162395) (lf 138553095848026))))) (node (node (node (node (node (lf 286727) (lf 139653278580836) (lf 286727) (lf 286727)) (lf 1400875) (lf 14497259668) (lf 3211553)) (node (lf 1433759) (lf 103915996881045) (lf 13060772240729089523746) (lf 3178845)) (node (lf 1261021641035644936) (lf 4228309039) (lf 139104127639757) (lf 12080021509)) (node (lf 725166411895472272) (lf 1695943) (lf 2089087) (lf 16643981329))) (node (node (lf 1089541) (lf 7315234853) (lf 1794139) (lf 3244331)) (node (lf 1812127763) (lf 104465954168982) (lf 16040927431) (lf 3391851)) (node (lf 10404368998033204142098) (lf 12819308705) (lf 13503584176538449985582) (lf 16912449541)) (node (lf 55528894341157) (lf 1053955576194228418) (lf 17249067261) (lf 98967321215016))) (node (node (lf 1630343) (lf 7449468967) (lf 8389353549) (lf 3359035)) (node (lf 99516071190675) (lf 101716973658265) (lf 59930565173323) (lf 3375481)) (node (lf 10537361557) (lf 6644342851) (lf 811091) (lf 14227767303)) (node (lf 1368103) (lf 6375989323) (lf 3383707) (lf 136351522422836))) (node (node (lf 1679517) (lf 11879686313) (lf 14967070927) (lf 3342663)) (node (lf 10256524826167014998022) (lf 1414164371210584090) (lf 7315742765) (lf 3359103)) (node (lf 10805829783) (lf 97926681115943859833552900) (lf 140754200363192) (lf 11274616849)) (node (lf 26940786647049) (lf 5436448841) (lf 3227925) (lf 16912449608)))) (node (node (node (node (lf 548899) (lf 138555109113976) (lf 548899) (lf 548899)) (lf 10994736874783114616866) (lf 14967054487) (lf 3309861)) (node (lf 1187857) (lf 103366241058964) (lf 1603340847750594628) (lf 3440993)) (node (lf 101715094462613) (lf 8523341855) (lf 1135037413930598604) (lf 589829)) (node (lf 6644080675) (lf 1477220814650114056) (lf 1720444884563640414) (lf 17046683665))) (node (node (lf 565253) (lf 12684992683) (lf 6107586587) (lf 3178801)) (node (lf 10134659219) (lf 12416639157) (lf 15973810374) (lf 3342703)) (node (lf 120407194820755) (lf 17248526513) (lf 17114718415) (lf 1187847)) (node (lf 125905424130211) (lf 7315497035) (lf 3162371) (lf 119858042454056))) (node (node (lf 756683911430455428) (lf 16040468655) (lf 696349) (lf 3522875)) (node (lf 117110136283283) (lf 16711622825) (lf 58830516477995) (lf 3473785)) (node (lf 12684861589) (lf 13356277955) (lf 8523817079) (lf 15301640199)) (node (lf 10846928735012479320070) (lf 100949364644900102929465414) (lf 3244301) (lf 116560447045686))) (node (node (lf 385041) (lf 450611) (lf 17114587295) (lf 3457353)) (node (lf 10671562903) (lf 8389107765) (lf 68726792478797) (lf 3473791)) (node (lf 12819095707) (lf 125908377247941) (lf 2072811) (lf 12214255633)) (node (lf 1333091880732491784) (lf 5704933443) (lf 3227927) (lf 128657088397396)))) (node (node (node (lf 1597573) (lf 3288703019) (lf 14899937430) (lf 3375401)) (node (lf 663569) (lf 11437512784544503578662) (lf 130307766132933) (lf 3309923)) (node (lf 7969714099905612644488) (lf 12819292335) (lf 1957999) (lf 14630469637)) (node (lf 93469629776035) (lf 58829040083011) (lf 17249067247) (lf 100065759117336))) (node (node (lf 1613957) (lf 15906349229) (lf 12765570287405265141786) (lf 3391797)) (node (lf 1220629) (lf 12416639145) (lf 16712016101) (lf 3457393)) (node (lf 4093878299) (lf 1153025970829459616) (lf 202317522370640) (lf 11274616839)) (node (lf 99517413531813) (lf 893005) (lf 3227907) (lf 138549740404776))) (node (node (lf 368669) (lf 16040452263) (lf 1826911) (lf 3424579)) (node (lf 117110136348821) (lf 4228358171) (lf 13355929156955920744490) (lf 3219847)) (node (lf 4228128799) (lf 1613893) (lf 25233924214) (lf 16643981319)) (node (lf 11745419427) (lf 14966972615) (lf 3162383) (lf 136351656640566))) (node (node (lf 385055) (lf 1482805) (lf 6376005665) (lf 3457359)) (node (lf 12282224791) (lf 68723570810909) (lf 7315693613) (lf 1089543)) (node (lf 8191210140627843104918) (lf 8412670172895966150788) (lf 1925339) (lf 14227767313)) (node (lf 128104984289445) (lf 12470404363979179180050) (lf 3473689) (lf 125358956118106)))) (node (node (node (lf 1335443) (lf 3288703013) (lf 14564368537) (lf 3506473)) (node (lf 1204243) (lf 105015777091735) (lf 129757943210180) (lf 3457381)) (node (lf 1269787) (lf 140200551833759) (lf 8523735119) (lf 15704342533)) (node (lf 55528894275619) (lf 58829979607107) (lf 17114718431) (lf 128653061865496))) (node (node (lf 581639) (lf 7449485359) (lf 1024091) (lf 3522869)) (node (lf 46732801155093) (lf 136901614297241) (lf 136355080077480) (lf 3391859)) (node (lf 4093878293) (lf 1597507) (lf 202317522141232) (lf 12214255623)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 3449251) (lf 116560312827956))) (node (node (lf 1679505) (lf 3288719401) (lf 8523604047) (lf 3342661)) (node (lf 7822230220957885309060) (lf 1414164371881738282) (lf 1941613) (lf 3441021)) (node (lf 4228112407) (lf 55530505183301) (lf 3080313) (lf 17046683655)) (node (lf 1384489) (lf 5436465225) (lf 3293455) (lf 14630469704))) (node (node (lf 1695889) (lf 1387137825643986964) (lf 6778806339) (lf 3424597)) (node (lf 13745439023113) (lf 16980091053) (lf 68726792429613) (lf 10200743941)) (node (lf 10625473221738958618640) (lf 1468216364241534982) (lf 208915598770236) (lf 15301640209)) (node (lf 8560081976655523119240) (lf 46734814781461) (lf 3195163) (lf 139652607492186))))) (node (node (node (node (node (lf 548871) (lf 136355146301546) (lf 548871) (lf 548871)) (lf 7181017131) (lf 118761551593620) (lf 3277089)) (node (lf 1695903) (lf 103366442524836) (lf 1876069) (lf 3342685)) (node (lf 1261025489527685128) (lf 4228309023) (lf 139104127639725) (lf 12080685108)) (node (lf 1335331) (lf 1477224663142154308) (lf 69826975227999) (lf 16644186232))) (node (node (lf 73733) (lf 90673421238059478307651620) (lf 6376087635) (lf 3260715)) (node (lf 5570224147) (lf 101167352037526) (lf 16040927399) (lf 3441003)) (node (lf 87421711769747) (lf 17248542905) (lf 17114718443) (lf 16912523388)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 17249067257) (lf 100066832859176))) (node (node (lf 40134926082057) (lf 7449600047) (lf 8389353501) (lf 3391803)) (node (lf 117108257235091) (lf 136901614280873) (lf 59930565173291) (lf 3408249)) (node (lf 12684861595) (lf 5570617411) (lf 811059) (lf 14228185172)) (node (lf 30239321546787) (lf 6375989319) (lf 3227913) (lf 138550545711156))) (node (node (lf 1679533) (lf 797232803100295312) (lf 17114587355) (lf 3375433)) (node (lf 10256632915856606773254) (lf 1548349) (lf 68726792478821) (lf 3383707)) (node (lf 12819112095) (lf 117111747289283) (lf 140754200232120) (lf 11275477032)) (node (lf 1333091880732508196) (lf 663629) (lf 3277077) (lf 17046683720)))) (node (node (node (node (lf 9518817198302440767492) (lf 139654620758136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128654538801323) (lf 14564253847) (lf 3162407)) (node (lf 139273) (lf 846777897163456660) (lf 1603340847750594596) (lf 3490145)) (node (lf 119307817394325) (lf 69823216672815) (lf 1135037413930598572) (lf 1089608)) (node (lf 2886000675) (lf 1477224663142154248) (lf 1720444884563640382) (lf 17046839422))) (node (node (lf 1122437) (lf 11879686309) (lf 6107521051) (lf 3211569)) (node (lf 10403094675) (lf 101717107974313) (lf 15973810342) (lf 3375473)) (node (lf 86871888846994) (lf 17248428193) (lf 17114718383) (lf 1187975)) (node (lf 99517413499043) (lf 663629) (lf 3187075) (lf 125355600674856))) (node (node (lf 237585) (lf 12819226795) (lf 1024077) (lf 3309887)) (node (lf 99516339658901) (lf 16711622809) (lf 13355938164705535475786) (lf 3506553)) (node (lf 846764701413228692) (lf 13624713411) (lf 8121147447) (lf 15301927012)) (node (lf 11342766243) (lf 13893198023) (lf 3260685) (lf 119858981978166))) (node (node (lf 647185) (lf 3691405347) (lf 1144036915530023070) (lf 3490121)) (node (lf 12282175639) (lf 8389107757) (lf 68726792478765) (lf 3506559)) (node (lf 12819095703) (lf 954875284410613892) (lf 2072795) (lf 12215001142)) (node (lf 97318121824421) (lf 5704933395) (lf 3277079) (lf 136353669906516)))) (node (node (node (lf 1204359) (lf 3020251173) (lf 14497136790) (lf 3408169)) (node (lf 1187977) (lf 11437512784544503578646) (lf 130307766132901) (lf 3375461)) (node (lf 7969822186296669536392) (lf 12819292319) (lf 8523735147) (lf 14630821978)) (node (lf 1351717) (lf 58829979623499) (lf 17249067231) (lf 116558433779736))) (node (node (lf 73735) (lf 1433647) (lf 122060489179290) (lf 3424565)) (node (lf 29138736029715) (lf 12416639129) (lf 15638241449) (lf 3482023)) (node (lf 237595) (lf 1153025970829394080) (lf 202317522370608) (lf 11275395112)) (node (lf 125905692598437) (lf 13758980293) (lf 3293443) (lf 139649252048936))) (node (node (lf 9887797121271134814212) (lf 16040583343) (lf 6376087631) (lf 3178821)) (node (lf 6641530511650192507012) (lf 4228276267) (lf 13355938164155175485482) (lf 3375485)) (node (lf 6375612447) (lf 46734143692867) (lf 25233924214) (lf 16644104312)) (node (lf 12282290339) (lf 16040714439) (lf 3211535) (lf 138550679928886))) (node (node (lf 9961593105864873607174) (lf 33538661720085) (lf 663585) (lf 3162451)) (node (lf 6715326495144419672198) (lf 12685058221) (lf 8389501005) (lf 1187845)) (node (lf 1318945) (lf 1026937276964839556) (lf 139654890078426) (lf 14228267092)) (node (lf 128105521160357) (lf 1744981) (lf 3490073) (lf 128657491050586)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 16711884953) (lf 3522857)) (node (lf 1543675923) (lf 101717107859607) (lf 129757943210148) (lf 3506533)) (node (lf 6107144219) (lf 1144019320927797406) (lf 8523735087) (lf 15704563818)) (node (lf 29140078370853) (lf 12175256455500821782594) (lf 17114718399) (lf 136349643374616))) (node (node (lf 1122439) (lf 4228243499) (lf 745501) (lf 3359031)) (node (lf 46732801187861) (lf 12416622761) (lf 1925227) (lf 3424627)) (node (lf 237589) (lf 4765294659) (lf 202317387923504) (lf 12214919222)) (node (lf 8412490009117514285188) (lf 1695823) (lf 3482023) (lf 119858847760436))) (node (node (lf 1417349) (lf 3288703017) (lf 8523603999) (lf 3162439)) (node (lf 1237015) (lf 1414164371881738266) (lf 7315742821) (lf 3473789)) (node (lf 6375596055) (lf 55531042054213) (lf 141303956185305) (lf 17046757502)) (node (lf 26940786663461) (lf 5436465225) (lf 3326223) (lf 15301640264))) (node (node (lf 1302663) (lf 11363464594523139899412) (lf 6778806307) (lf 3473749)) (node (lf 18143619768329) (lf 16980091037) (lf 139104127639781) (lf 10201636888)) (node (lf 10805829789) (lf 13893165251) (lf 17249050861) (lf 15302008932)) (node (lf 8560118005452542083208) (lf 1531270608053633044) (lf 3244315) (lf 128658162139236))))) (node (node (node (node (node (lf 286739) (lf 138554169589866) (lf 286739) (lf 286739)) (lf 7181033515) (lf 14295793812) (lf 3178789)) (node (lf 1695919) (lf 103366442524820) (lf 59930162520101) (lf 3318163)) (node (lf 1261025489527668744) (lf 8523341879) (lf 139104127590605) (lf 12214255621)) (node (lf 2617548835) (lf 12101424440460528091144) (lf 69826975227967) (lf 16912449553))) (node (node (lf 172037) (lf 11879686315) (lf 6376087627) (lf 3309867)) (node (lf 5570256915) (lf 855785096552431766) (lf 15637995687) (lf 3457387)) (node (lf 120407194837147) (lf 17248542897) (lf 16040943823) (lf 17046683653)) (node (lf 88255274378863047984037892) (lf 5167996997) (lf 17249050873) (lf 11274879016))) (node (node (lf 79791760533807327459983364) (lf 11879702695) (lf 696397) (lf 3440955)) (node (lf 99516339626131) (lf 136901614280857) (lf 59930564976683) (lf 3424633)) (node (lf 10805813397) (lf 6644359235) (lf 679987) (lf 14630469639)) (node (lf 30239724216359) (lf 7449731143) (lf 3178765) (lf 139650057355316))) (node (node (lf 918828892453732484) (lf 3691421747) (lf 14967070879) (lf 3408201)) (node (lf 100615582834835) (lf 4094074925) (lf 59930565189709) (lf 3408255)) (node (lf 14966595743) (lf 125907840311491) (lf 136904768684216) (lf 12080021521)) (node (lf 1333088032240467976) (lf 663625) (lf 3162391) (lf 119860995244116)))) (node (node (node (node (lf 1204357) (lf 139654889193596) (lf 1204357) (lf 1204357)) (lf 128654404575394) (lf 14966907031) (lf 3227943)) (node (lf 270353) (lf 1499191) (lf 1603336999258325028) (lf 3514795)) (node (lf 119309428007061) (lf 69823216672799) (lf 1067481769849749676) (lf 14227767301)) (node (lf 11208532131) (lf 1477224663142137864) (lf 1720444884563509310) (lf 92369177608216))) (node (node (lf 1220741) (lf 12684992677) (lf 52232909905995) (lf 3309873)) (node (lf 10403111059) (lf 101717107974297) (lf 15570878630) (lf 3408241)) (node (lf 119857371906203) (lf 855787295642878112) (lf 1144045712696787118) (lf 10200743943)) (node (lf 125905692565667) (lf 630853) (lf 3195139) (lf 128654135607336))) (node (node (lf 368657) (lf 16040452267) (lf 1024029) (lf 3350935)) (node (lf 117108525703317) (lf 136901614182553) (lf 13355938164705535475754) (lf 3539321)) (node (lf 2214846491) (lf 13624729795) (lf 8523800631) (lf 15704342535)) (node (lf 11745435815) (lf 14966972619) (lf 3293453) (lf 125356540198966))) (node (node (lf 385031) (lf 417827) (lf 778321) (lf 3539273)) (node (lf 10671546515) (lf 8389107741) (lf 8389501029) (lf 3539327)) (node (lf 14966579351) (lf 1026932878448541828) (lf 2089195) (lf 589841)) (node (lf 101716168335525) (lf 6107586627) (lf 3408153) (lf 138552693194836)))) (node (node (node (lf 1335431) (lf 4094009387) (lf 14899789974) (lf 3424553)) (node (lf 1319057) (lf 11437512780695877238806) (lf 128108474179749) (lf 3391845)) (node (lf 7969822190145161576584) (lf 17114325175) (lf 7449960527) (lf 15301640197)) (node (lf 29139809902627) (lf 58829174300739) (lf 17249067199) (lf 119856968712216))) (node (node (lf 188423) (lf 3288719399) (lf 745557) (lf 3473717)) (node (lf 46732801122323) (lf 16711622839) (lf 16712016041) (lf 3539313)) (node (lf 4093911069) (lf 1153025970560958624) (lf 1657385143260282928) (lf 12080021511)) (node (lf 125906229469349) (lf 15906480331) (lf 3350935) (lf 100067638165556))) (node (node (lf 1286289) (lf 8781505959783715651750) (lf 8523604059) (lf 3195205)) (node (lf 7822122132367603810436) (lf 4228210715) (lf 15906726059) (lf 3391869)) (node (lf 2080595991) (lf 55530236715075) (lf 25233924214) (lf 16912449543)) (node (lf 12282355879) (lf 16040845519) (lf 3244303) (lf 139650191573046))) (node (node (lf 1302673) (lf 1387141674136125476) (lf 193520355377184) (lf 3227987)) (node (lf 1253401) (lf 12685058205) (lf 8389500973) (lf 1089553)) (node (lf 2214846489) (lf 1630279) (lf 2072701) (lf 14630469649)) (node (lf 128105521225897) (lf 5704933445) (lf 3522841) (lf 136354072559706)))) (node (node (node (lf 1597603) (lf 7315267629) (lf 136903762026649) (lf 3162411)) (node (lf 1812111379) (lf 105015642742935) (lf 127558718357668) (lf 3539301)) (node (lf 6107160603) (lf 12819341497) (lf 69826438324303) (lf 16643981317)) (node (lf 55528357437477) (lf 113813212455107) (lf 17114587327) (lf 138548666662936))) (node (node (lf 1237127) (lf 7449468971) (lf 8389353557) (lf 3408183)) (node (lf 83418980732527781374738436) (lf 12416622745) (lf 61030211084387) (lf 3473779)) (node (lf 499741) (lf 5033730115) (lf 974947) (lf 589831)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 3514795) (lf 125356405981236))) (node (node (lf 1679493) (lf 11215841098488869093392) (lf 69825364451407) (lf 3211591)) (node (lf 30238247673875) (lf 1414164371881672730) (lf 8389501035) (lf 3506557)) (node (lf 6375858207) (lf 97926090784102505085681668) (lf 141303956185273) (lf 10200743953)) (node (lf 22542605918217) (lf 663631) (lf 3358995) (lf 15704342600))) (node (node (lf 1433735) (lf 1387141674136010772) (lf 7181459523) (lf 3490133)) (node (lf 18143619751945) (lf 1135011022027194524) (lf 130307900350669) (lf 11274616837)) (node (lf 10805829785) (lf 13893165251) (lf 16980484285) (lf 15704342545)) (node (lf 8560118009301034123400) (lf 119311307415701) (lf 3277083) (lf 136354743648356))))))
set_option maxRecDepth 524288 in
private def p2474097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16fe3b087650f0a1da43b880450f02252c14583ff0b860d6c1ab85be92970b9417c8789129313942bd45f585f20a2a2dfc72b0dea022c20380b30ab61b342df85f5020e25240bc88229293040c15580df0ed9171e244876503421da436b81950f02171c3c484e5128f15ec4a2c2e50509250e1f583ed1045171e244876503421da40ca82f9050916b634b878108f2171c2d6494181660a22437c4190ee918f643785f08913065404c809509121e14303c4b7059608022e3c4190ee20d743ba448989121e0434b85c388f216b626e848a891306543c08099012a12243b681d1056607e2244c48903b61a5c2a685530d8e16ec35885c30ee20f9c2d6853c8b5f1b4c2d745ad843615342a986c70b761ac424484790e56022c49a83e70eea14cc20d85170a321d8407080750ba616b4315825e8b8715342a986cd0b7e17d436385bb0d621b0c2e1863d0d2e11e42e3826b052d171e24481db0e561bd404581870ee224d41ad83e70eea14f4299841b043608ec3b081c90c1a16b42e3860700aa069405c81790201209e4138074927f0b14100493d817209e249dc4dd126924e62e38054926f0744494493586ba122a499c2eb0af516ae2d685aa9263150405d892f834209ea1b9c34d076a0dca496c5c30dc62072495c1d103fd222e17e888a92530acc1504127824e10d2493c045020d249620c87f0924715a42b6880d1243115c3fb491f85f20a1a43ac54b0aa518ce43a8632923b106c20a491392260ff22dec5bd0e0d246e2a6888c8cd71ad433549199112162a48bc1c3096124560ea82a49227156c33c86c49223070c256490f883a2436166856492170b1c2b24909883a1592483c1c30549241643b86d491e710742b348758db21852378c6f10e3d11ce378871f08e600a401388750a8209ec458c633111f16e4443c6c50ab521d644788b08b7b00a4013854d04ce221a239c6f10e3e21d438380dd0e06226418b87270a960c0401380250aae1b0c36586cd0b8616f42df86e30cd617d42c78473020d0f061df83c090eb1bc438f88d110ea1b2a2eec3070b1d11ce015802508a611cc20b837711e516de03a85b70bb9237e17582dc90cb0f9c23b485991fe162a385c8df071d1bc637884190e1e112421b87230ada1c4a378c6f101ba1c2a426c475071d1c2e472870310ba1c1c133870b0b7a18dc42c470b882a0ddc015802510991bc637884190e1e169c22487228de31c2c06e85a70e46241c2d287270b4e1c8c37a86f1107a10541e9843b0e26119c04483070e0e075c432470b81ba169c2d287230e4e1c2c20c89068e171c2c482890788921c3a482c3e70056009441e841508a60ddc1c386650b861b8c2c8851508761c6c2b987129207099c13d461d8d9e079c2e0c5c10c39240625987168c2f1b2430b48ff90ee1a5243fc4b710fd23f633e884291f70c5c44c48f9902e18d247bc1d1095923d646e861491e70e1c385488583a22212478c029004e0094083827f11df238c2f748ed84a20222475c5bb0d1523a622d88e788ee0f061e0858a91cb0b042b248e38db218ca43ac5bd0cd61c2c015802510e92166014802710b21592470c2c11155237e33388dd8db21a5a46dc557020e236636688d78d1e17d246ac5bb0d8d17e636885f891a716ec363855491a315342ab48cf80ea048c2ea85fb8da617ea466c61b071d232e1cf83509193155c43c858e918f0be41558332918b0ac415146198b7a1862461c3650801142628480669183169445fc4b7117b0b2c2b148bb8bf61b4c2f448b985660a9a45bc6c5116b1b6436b48b3896612aa458c63310c522be43b8630915b10642b348ab88321592454c4190596159a453c419114b12cc2b348938c7a170c44948a38582158a450c5050c61227e2d28562913b115c2c7489b88a6104a44bc8970c65226615582a2912f16e430a81e6912b09ac149486b90d61862449c61303cd22462338416911f16e4446c6c50aad18ee2e0863a91170bec033488990f2155a443c5590d8a1b64319827a910b0ab4152467f8b7e19fa34dc5a70ac919f61fe869b0d6a19f2441c67f0d1e18e233cc6d90cf1220643b866490ff0b142b3487d84f6123c43dc82d0c6d21e636188778dca1b8a43ac3e7071d21ce24788310ab121c6363886f8d921ac2436c66b10d71ad4365460f8d82183a434c2b70ac5219e16d86438b86190a432c6f50de20adc153831506260222431c26910c300a4013827a90bf169c42ec2b70ac9186e336861a90b7106425982c10acd2166160827b0e05215e20c885589661582429c51b0b1919b62df866c90a319ac2de86cb0ab519863608660909f0aac424484d8cd60e2c385484b8ab220be417863290930be419c484785620a92312c6a90c49211613482eb04ed210e1ae848e90830dac1ff828b05ee0bd4033483f87d2152241ec419082520ee07c82949073127c24e83bb06d920ce1ea8832906f11e426e84ce906b152c2c646a18dca1a82419c255011120c634b882f8db21b1240dc81b001920b62de869a905716e43198278904300340d18820905306540c948278baa209602a85b18b6217222d5c5ab0019208e006882180aa16ac36885c6903f1b0c282c6e50c79140e282850300cd20762a783070b19206e03a85af0da6175240cc5d500e9205e2dd86da902b03b420a481383a212ba408c1a90511) (ReplayFast.packedGroup 6 0x1cd634386730e6311e4245472d806226da2eec54f0bb91c563d087b50fca1c061f38045071900f604a803c8df3137c27787fc8dcb1b4c277843b0fe51b6607882a28da715ec17586d188761ef2364c43b0c9d1b0617584ef0d7623e42bd46bf80c604b235ec043008212c235dc1a1108908be1448287045e06f235cc36f0801008638880208d6b1c2435c46a98e4a1ad2349c7210d511a4639486928d0f1c7434846818e1a1a1a33bc7050d0119d637e86768ce71c6433a46718e0219ca327c7150ce1022637c864e807b00b401e4049805a0122023c08d006a011a00cc0190111005e00b8088802b005404440218e8a008235cc73d00411ad63ac80208d531d5401046938eba0082348c75100411a1e3a080208d031ce401046778e62008233ac74d004119ce39a80208ce31d24010464f8e5a008203fc07f004101f603e80208087010c010404180820082040c081004100fe01f802080ab193c02a40758d0e01d2006c6870019173635485cc8b6b1aa42da45d98d8217622d9c6c10b65182636086088bd71b042f545e38d82178a2e2c6c10b89120e36984828ca71b4c33846218da618821f9c6d107e5187e368861e8c1b1b4430645e78da2179a2a4c6c90a910d2636483488ca31b6435d40a98db202a2325c6d90d01191636c86448bc31b942f045d18dca1742314c6510c9517de32885f687971ad41e542258d6a08922a4c6bd0a91178635c85488bbf1afc2a444838d22120a2edc69309050fce33a83f28bb319dc1f943cb8ce60f2a1a4c6530691089631482248153178405445d18bbe02a203ac5db00e917362ec807480ab174402a45cb8b9601522dac5cd00a900362da800c8b6716cc006483f88f220fa420c033108123a62a588e89393152c4e4499d80322672495c54f13b9213e17c884e917b12e445e40e9856a03a2071c03701c505ee047817a817f009c05f40c1804e030212fc09104bd069601481a4834f00a40d340e5806e03920e4c0390391072e01c81ca86f700ec1bd436180560d821afc02b06bd0d8e0158362808f009402348498b4e2122363c41d0d8d0dc625b892a809700cc1b8403d807a012a06ac02f01a9035e01780d681b300bc06c426581320992024c03d0091060e04b81829067010c41940f5807e03d20ecc04103b10db6019836c81b700bc06d41c1806207021b7c03306dd0dd60198374837f00c40df41bd806206f20ddc0310375271e04b89c693570ed44d5437380660dca4f2c4b90acd1a9e1c184b08d471ad435346358dae155a2eac6c90c69172636c86a285e7113c28f80750baa1b4c2e482f309da13ac02a46d78dae1b124f1c0b50201174e2e9807493c30e341c7833d06c50bce2bd82f305e2113402a49df848a090c14949dd861e276e22e858e93b302e41798278827b04f413c45cf80aa1a1c2e749d789be15ea4e2c43b0fcd18b64e285328b5f16bc00645b184be01542d8862c8cb31b0432c49d5847208dc14949d385ca274605982788caf1b4c32b49cf89ba1faa4e6c51313970ddc25546d78db21b5c2bd49c988ae24624e3c1610282060a4e2c57b116a1aba286c1c301ba0a9a285c50b00ca143232ec6d10cb9270e0e882a0938309ac18382dc937f075415449bd80c60184287497792ee20724ddc557105e09da4dcc289050a052c06b40e9862a03a41514839907226de019849e8d771aec2a449b583561272476c04111d926ce0178033080923be477827893631064201483f86ba20fc245882d0d7d26be0b68416935b23d40f345d38da2174a4d5c34d074526a60178033080d269e13482768cf71b2433d46998d921a622f8c6c90be126962d2856493470c1c14a49a184d209e2334c6c90cd125fe180897e933f21b41c2499d803a0e0407a8416933725fc209495d8132025c180830712ba0cda4ccc0dd1079265e0e684ac932b22dc2ad49938a2a25dc4af49918dd614ec359c6b50d65263e1f38384931b0f9c4c5c5330b761ac24c4c1b7130f12d424f498589ba2552424c099012e0b044244983896a126a2ebc5d700e9260645b85528d1f15a43c6468d8d1e1a324bfc0dd052925ce04b8095058e107c4b9497d8b4a026404b8317056e0cda4bdc0dd016125e603b872d021602ac07a49778a661b8e37186e50d5925d618082e5065d25ce06881188d8f025c04a80ed0576045a2ddc5bb0d8e156a4b6c0b312d925c6065828a92df03b448e496d86a61012485c41d121525ae444895e92d312cc24d4967817609ea320c6c90c8125960d0827710f6210a4b1c3350602163a4b0c0ed056a045a427c099012e01e403b884f063a0cd2427c099012e213a475c8eb0d8d228645082949257026404a82b91255257e28a858a90b311e426e851510b212324aec2b70ed9256e162856292b321d43c2495783aa12c234bc1d5095d16e62ab86c50b721a5c246495588f212324a9c48d111f223c34b495187ce1dc2303c26b052912262448785032a026404a89510ed20684303876492a30b0420c82850eea0be44a64817902e1a624a7c4b70ec9252e1f385328b8f0f9c29e4489911e12222dfc099012a07440fc45ad86b6122a244c4890eca06843b485c7057e171c2d684890eca06640cf81a10dae1a5c0ca85bf0eea252c4a6c4490f11252e0ca86970dae12243b281a1033e06642d685c70b7e1dd421b856d0ef1)) (q (ReplayFast.packedGroup 6 0x1ba42ea826910c21bb434689f50dce28d432086eb0fd21d0c3ca87d91402152424084b310d2285c3e54a018e861bb434689f50dd21904375826907e212cc43487cb060e0a5450a889493ff158421b84b30fd10fce1f981a104d227fc37485d504d209ec43086ed0d1a1b9c2a18a05083a27d44cc80bb140128162a186e90baa09a413d88610dce15944cc80bb059a1d7c500c72f13dd27fe373865107d226662b587ea932715ac4af87ae92d71eac21b87a8868311f42d9422588a6266207cc225147603e43df87c50f7a286c22b87a3068225ac3e1485987e216ca1a0c4570ece1cdc38184190aca257c37486e70dd6190442c8199121a0adc3c887b704d60c1c14a8895146a037407080df038e16cc20a85d706ee0e6428f83cb07ce1ee207cca3b044a03e41a08993148228140d082690aaa1b1447186cd0d1a235c36188770d9618642c785dd06020c2c1848a010ff229243c3875704d209dc172886308361e7c3f1875d04b20cd40ba88e908ee20642e983e113fd28060d088e304ee0b9413d8a49083627d45098a01008a1d7405a81e704b200e419a817511d204142eb85eb01c929264718a4784f602cc201499393262906400856b0ff9264e4c98a0588ae1fe44fbc56b0fe9264e0d082691326202c20c8565056e1f542ee86e90baa29024c9ca05034209a420c856513261b9c2c782b713ed291619e837a9327238c520434181f21ecc2b587ae81f328ec11280f90f5a1eac22b87a709ba0f9c4c940f99476089407c87f91002115c1f940f984d20d0407c84570fe61fdc23c81a1083228f435787db09ba290e1f385150a65282620c856081f30d0407c83f38342216207cc7ff0832282437486eb0dda175432086b30d1a1f742b2826907ce145429d82b7121a1f3c3cc8307112a0a540ee847701f209ea1a0c26907ea25ac22b87f30e261ddc23c81a10aaa1b1446e88e30ca21234247827704f6028427384e906820ba41f98938947708943e3880f0f6a200c51d880d13f60684134847909ba123434f863b148309ec51fc0b3136128f646e88e3091e25b413d4a3b84d2200c3da81a10aaa1b1446e88e304ee27ec1728479091a136c2c04a3988361cb60768412844b089442b8a3908ae117422d87ab0f7a1fe43fb856b0fea1ddc3a38713090a0fd43ed85570d8a1b2c47186b30cd60f9c28a872c9473089442b880d101e1fec3e3856b08aa116440482690aae1b1436588e30d6619ac510ca350f6a1f943c5875b0e4e12141fa83e70e5a14642db8663144128d623f83ef0ca128861bd8a208e5b09a429d853304ba096c27085d30caa24e44f082e903c609da112c8570e5a203440782250f8d28a60bb85d30ca908962b587fb0aaa1b3434686cb0cd61acc3da8809044a1e2c3ad87270fca0f9c21e843908ee28841bb84af0956094c289852f0a760ef41eb825d04b6104449c841b0ba605dc3d04a218fca0f9c1c2871506a6106c200422584d21e2c393848507ea15543f286c50d960f9c471866b087a10e4510841b0f420114514865b00aa0b9c0ce825d040a138c112472d90ae1cb43d9880b0ff20fd451a4a378e021e7a51ac7230f0e1d5c24285550fc61b2c36186cd07ce19ac43b868d087a11dc4e4858f0a3a146c18585d30c0219540bd804514511cb639687c30ad625ac3e04a3381da0352508c9a7032a1272396ca1114661ba437588d50d661cb42a987850fc2281428a83e70a66136c51a849a946728442c7858b141a144c25584ad06ee257c50989f707ce07542a986cb0cd60e14516c353144f127c24d8231037528465138a11145a1ba446a8553140928b61348a0d0aa61b144718a219442100a508ca2d144e26cc5088a330dd21bac46a86b30aa61e143f083e70a2a14cc26d8401146b16041b5888a946712f42c78741060203b415a8415094e0a9a518c2b5145f03b41514a278836289c5088a2d92d61fda508ca2d14221ec2516c48507ea257c37486eb0dda19a446a86b30d1a154c4fa871f0f3a1f8402283e70a2a28a4299843d0872196c271805494570b9c0ce827693ff10f4412819d13fd28a621c89e0944f12141fa856b100a1c6c3fa87af0fbe288c3cd855313920114365851b087219ac1c6838f13c20cf41bd865d0ca9289615b87c894470f9c3ef4a21880202cc2498279143f0b942c04a1d8bba21a43ea4a1b8ad61f0250cc95f0fd5285607081c3038a285250bc307052a0a4c07080df038628560e385b3095a12bc2eb851306ee0e641ed83ca942715ac3ef4a118a2a2722507c36906a128364af8a049417096c29d4a098ad6257c3fe4a0786160c244134a058ad62012501c41f05761592090c1211045243620f890c940315ac3cd49ff887a10e449c82e7134d27f612c8175066d27ee2b5880893f30f9c1c649f7860e15ac3e849f58126023c23b47798ef2006400a80170c9d27ce2f585d693e305ec2da860493df09a4471865104f6269c23d847d017a02dc17385ab088e24e24f6c8e9088e209a4f5c43b0fed27a6234846b0031279e1f283df104d277606982f7050d26de3e884e50f9d23e62a9854b0a9a1f5a3aec04503d51d6621d87fa849f093c12981928eab074c258475187a60f3c1a8474d808600fc20a47498bba1e4a3a2c43b0fe91cf639e880909ca200a3a0c5dd12be1f4239ec8090e62200a39cc4e50915) (q (ReplayFast.packedGroup 6 0x1b3c2ab8a998ae6201254bc7d30f96155c20d86c511c62a564e88402951f1ba43458603151e2062549c3090616114c22d8a3910321fb44128a9190962802300c6e90d1617fc2fc85cd0c02116c547c3c102f611da433ca010432219c3184a8d8992082a53ec41d0e5929e61348a3b04f202dc0914927889203e2286c301145d03e607c850d124d29b628a87c0943b08ec12181e9008a1ee2303c6070f6d249e2b687c4907711f423d85ae8a1b20ec53c87b3101e29f43cf8a6d101602ec39187870eae09a428682790c62190c43b8927034206744008a1d08ba116c50b881906120b6c11f858c93fb0fac1f685ae924f02ec1348a6d1016143413c863911ae18c443b86370c3227f42c78471124e1f8a545c0a301c927f618083070faa0adc3f18045124e27f40f54a858c72235c31b866b017601141ae884d909a249a286c0bb05d214340d08801150a068440084b3032a1c8c3c3875707ea2a1c545858d0dd219ec1fe8353093d2a2e2898a8991660e0441c4a87888e17ca542c30714c61f52286c0bb04d209ec31c88d70c6221dc28286370c320b9c17287230f0e1d5c286858f0b1a117422d8a850faa277c4f74a85856e1f8c022892703d605d412c83388a1b0c0418387d5056e0cc4199825902ea0794286810094db02ec39187870eae09a42ac86c511c6280413d8a6f14da0c2c184851b13dd2a0e31888e310ee163c229841d082629fc540c0ed0fa929f63d98a7d121e202a53fc63f0dce0a542c7889b81ba226a53ec7230f0e155c36288e314021d5c07b8a7b14e60c2418586c310ee1b343468a3b13d929ee2ab86c511c6280451d86cd0d1a1b0c43b8a6f06160c244f64a798ada03e253bca6703aa105c2318a4a94cf07541c18a4a93db299c0bd89ec94e709a42ab86c511c6280443086c310ee1b2c30c88350b1e117422d8a7313dd29d6046809103d529ce11d824303c929c611f88268bb7285c52043438ca20ff41a185da94df155c36188770b1e116c22e858d0d8a238c51d86450cf206740cb81a1005209a42238a170be6173c40c86510a4208fc2ed834305b609d41fe4a6d8aae1b0c43b858b0b1a117422d830913df285c40c499991c6237413481a1133227ba535c2690ea61e0c53586310a0a190c14a89f301460b72535c269147609e405b87530f0627cc535863e93e70a544ef89f301c529ae32282dd06c20b6a534c3530941299e50b86028d8f1db4363876094cb243c3cd4a63896621a2530c5150ff9297e16682b70f25297629a853304b6279a52dc1a1091928ee13482e9017a09e241dc0f9107615b451d880e94b30ad43cf4a5782ce0cd2525c019002a010251dca570153116c22e845301521c9628a8a4a81531ecc40587ef0aaa1b144718a010d8621dc2e4864508461c8c3c3875704d2163440e83090faa206451c879f015209dc13c8197016a02e452985af104a0e4c23f84e1099902a640e87d50fde28e43cf87870eae1634184881906021ecc40588e314021724391826905d20b4c1688825015209ec05a8a4b075611fc51d40a9901609a413a8a4b103a1f542e487230e4a1e1c3ab83ab0a8611fc51d809b0152037420b89bf0702010a1d5c4cf0756135248bc91703cd295e40585550d8621dc5274a558a362062529c5fb0c42082c1708a51813e048a527c95f14950f861f08a4d808a0e3a525c573100d29261c084b0919f0684248483b81f215b43f787b3101e20ec229845d08b61064504883d0aca03744678a4909662002524c5650e461e1c3ab82690342243415b879f0faa0c1c40e82950c7e238c51e827b08f611f405a85af1483147440c48cf84d21ba432082b713461f5241dc83b119e200250ec4b31439233e42b87ee90771ecc41d87ee8d0b01543428450907706841348419121a15943cf82b70faa177418387e30dd21bb41f385d50c821a3423b883b04f50d8611f88ce81f303e41b087bb086e1ef251dc4810b5e206418485211069250e28a881c86c303e41b087f110fb10dc3fd436181f225ac1b0887d08ae117422d87e70e261d1c3bb87f90aae1b1436188e310ee250c515c8191433280450bc44b088e2092500c269145521f643e85570d8621dc21b8a190ff1266613d83fb8a860fec247487d8fde15543618877133119fe21c882486c30d841fbc7ef07e710dc3fc436187e6285c22b845d08b61f9c38987470eee1fdc1fb87f3128620642e9865710aa1e5c43e80bb04d211c4225844712720b9c0ce827f0c6218e42f0867f11ae0ff4493834306c121f622b826910f9250e184858d0a4227da43ec7770e8e1c4c23883f90896111c2f9887d0f2e215620e885490fb09ec31c87db11ae249a2f9c197033a250a2f7c66b0be50fde1fb845708e228040d087770e8e1c4c05d89ef0bde249c3ed43f784d2150c0d083f907ee21f250dc87b04f5285e50b8a1992be27da50bc4371333266425e8a1887e70fcc3f689ff886e1fda1f9c6e907e6115c3f389ff0fe612cc2f88561083a1e5c3ed8a05817611c449343f387e61f9c4ff87f30eee1d1c38986e90baa19ec1348855083a1e5c05d827b04f206540cb819d05d2111c49c8a0507fa28561a98a138966127a502c3eb07da16aa4ffc26913fe11e44fb4a01921e1e5a4ffc1a10dd21b9c32885d50d32123c1fd827a87e70fcc4ff8437133127fe4ff841d086e) (ReplayFast.packedGroup 6 0x16342c78197013e08fc22e81230bfa17fc2f18625017e082c26485490bb2001452a88570ef51b3e227826905d615ec22688670002163c37486e70dda1754322868d10c2269c16e82db032e27d42f5c5cf154900062a8826905d617ac36780010ed610644d88a7f016620aa367c6f110c22284383400188ba0bac2bd8867089a113c13489e30b6a000401b873b0bfe0a54091863f0c8a0b722f5c47108a609a41758aab0bd6023451c89b1107a1d7c05980dd11de04122f5c47108ba114c175857b10ce1134227826913c616d40008037006a17fc51c81230e5e0b7408285f10c8d16f6211826905d617ac2de86db0daa175446a864310ee21844d38a0104f20b7416d858d0b1e065c04f823f08ba048c2fe85ff0bc6189405f820b099215242ec800514aa15643c145bd884609a4175857b089a219c36785bd15612a9654b8627155d16f655285bd0e3d17ae211826905d60a3c55686db0daa17c42ea864310ee21844d38a0104f20b7416d858d0b1e065c04f823f08ba048c2fe85ff0bc617ac31280bf01ca082c26485490bb2001452a808f011a0412556c42304d20bac2bd844d10ce1b3c5568ab18b1e1ba437385d50c8a21844d382dd05b624e40cb8a970c3e2abe03984df04152ab6175845308e22a94555c8f114721bea552c8e713c6155c3a94a6594ca2762545c7730e1e108c13482eb1516163c37486e70baa1904322829505ba055c2268a9695171d0c3b9870f084609a44f18a55116a1e5420e8a7e94cb1d0c3b9870f084609a41758aab089e29542c786e90dce17c42ea864505ba113454b8157029e041402287d894ab116c22e826905d6278c36d86d50baa190c43b827905ba0b6c2c680b506c1278e22d845d04d20bac2bd844d10ce209440c851d0b1a1ba437385d50c8a2a5c16e486784d2219a4ecc7730e1e108c3f6887511cf09a417586c50d86238c3228877089e0b742c7844d08ba2a5a179c92701f20c1c17987a90f4a239c54787b091cf108c377c7330dfe1d8c184830b05d61bbc2ab86c50d861b3445a88e30c8a21dc46b844f0af6269c226822313c6209452a858a8ddf1ccc37f876305d6155c36286c30d9a22d447188770d1a113c2bd89a7089a088c32442f3924e0bcc07c46a3816609f2324c82515162062300c19d04f90f6e301881902f60f6c23b44eb82fe04421c9c45314710bce001830705e61dcc547876a85e70c1c18084230c0217c430b864905e600dc01a80390e76041415b8175066e09640f442f385d609a42ea8279016a27644d3819714022184184830b05e61b7436a86a30c8621dc1c9858b089a2a5c49c82e10c3e2a942e9439386120c2c13482eb08b616242eb88190b662094529839309d611fc26642f385d609a42ea8279016a27640598a01134e2184184830b0af6113454b8939153e174c22d82f305c218a437783cb8a36162a179c5d510c2276422689390ba6116c30f8197098a082c2a482f3098e0d142c586eb07960f6c4d887d88c93108c532844f0c921b7c34686d510ee1754500826910c20c2418588e71517116c1e0844d13e211da473c5d504d228044308819089a2092324c2eb0baa269c0cb826904f2280443083090616113c2bd844d152e24e441285b50c3e180c2f2817b017e000405085d30a92116c26282e10c9218a434686ef11cd1316262820a8c03108c32386db0dd20e1c318863911ae18045458037006a1d0c51f81029517009422682eb0af6113c21189e315150096013802508e6040a545c58b0846146c5454a8f88322172545c3090616173440c85ff1559278e1848307061609a422d84710b9a206447885ff0bda209410c82e102462a2c4f146018c0229963a1890d0e5d180621183870c621b6c22682eb0af6113c374864706120c2c3008a65151e162c5558aad121a1bea556c44d05d615ec2278309061609a441282f3043213ec1708123014e001c00484830bc12aae487879494cb0c24185845b10322aac41284ed0ae62992555c90f0df52aa63e58a7d0f290e1e36d82eb04d2218413c8aa1016626c43a1400380061b6c2ea88d50cd20e1a553c0ed02292a9628f820a870f09a418385570fa60e1c4ec8aa38f3a2a4e15a850c870f11341c34003889e113436780030baa19a446a83878d9e09a44308a0105d609e4059882506120c2c2ab87ed0ea62064201840706a61f841ed8a93016a011454f8379070d2a4e3f6841b0f391b3e13482eb0f061dcc04680930aae1b1436588e30cd609e4059840706a613061c7876e800709a45498003004e009423988610c72235c081400395261ba4323844d05d615ec22783090616108c13486cf006e000c01a87530aae1b1436688e311ae280454b81050b9e0b8423886270b16130410546cf88462a8431d86cf0dd20bac2bd844d089e0c2418585571546162c1798a9895370c241858a9a95470c24185845b103220942768a9895431ba4323844d089e0c24185826905d6269c5008a97032e20942e782e11032189c22d820b05e6162a549c44d089e2a4c3ce872f0df62a76184830b15392a7e4d38a01032e208a54ec5570d8a238c50088251032116c5474a93860e0c0454e8a9314621cea54eca310e0d2a6e4128a54952f09a450082790b6a027c2ff812295270c1c13482eb152e0c2c184844f0dd21134549858b151e0bcc4128a010c76)))) (q (q (ReplayFast.packedGroup 6 0x234083810508a202d434185e701c904f601d82f2801301bc00285a908b6117422b845304d215b43a387770f561e5c51c841b0aae1f3420186c50d860c1c40e80b311c614144f9829504f6277c0038009014a068440c86510a2a120a085c269027901c651c873a80df0d0c037896b0b1e162c08580710e1e1dcc3a187ed0fce156454886c511c6146c49e867f0bdd01c621b87f70896111c038410b8b1e162c085870f0ee61d0c3f687e70a3621d42f786c511c6280421e867e8217163c21b844b088e1c4c3a387770fee155c46a8a9c80df115c22d87130e8e1ddc3d587e70fee01bc548810b142e17ba1a1c423072e163c2c5830b06120d0c3b186ff0e661ec43d4851b103217ec50b8559105e0b9c1348557134e29e436282150c8a0b821a1c5db0bf2112c223807112be2a62038c0bb0b1e0c24185858b04d2156454886c50d9a19e4471868d10c609ec4fa81a1032e187c2e780710a3e17cc1a145db8b1e0c042ee85db0f2a28c43e5413d85d204f246dc17b13ce11da2edc58f0bba112c2ed8aa30fa5176e2c7830906160c042ee8a910aae1b1436688e30d1a218c4fa89ed0af31cec518872e872f0e5c2b687b2847f0b8c16e8217047e27ba1cbc3970bf211c405d8579011a236c3c1457980de15e21cbc5f908de114c2118269072e176c04687830ed6155c18386cb0d8619ac282829501ba29924fcc3770719176e22d845d13f21c7c3a987d3060e207453582e70bb527e622d82691522155c36286c311c614144318a1713f20c1c39d85ee872f11bc22985790aae0e5c365808d0ebe19ac0768a65882e0ddc1c6876e872f116c54885570d8a238c4318a1714ca042c01d839694cb17bc51dc56d0ead01be22d845d0c3e0c2403749f9821600dc01c82990e75042e2ab86c511c6218c085493d84d20ba449e406f8176116c22e82690ab2187c362806f11c629bc13d48558842104a30fc0bb0ab22a4436286cd11c6235c43189ef006e00d408145f98ada1fba2bcc56d10150e5e2ab86c50d96238c335886302160bce01a89f90e7d042e53d8a7281f3155c4178a3a800b03e4002810b0da10b7e17986e88217001407c87c708921d9c39b87030f46108c16f810b0dd21b9c32088b50c8a1724226844f14ca1edc13583070432209449c85f90c3e215414a889501c2037c0ab81c5038e0b7417185ab103215e4105847f0a3e0e5c266421985da15ec10c82da94cb2a3c3dd4a518a3a282a2f7c30b06122062085c00501f21f1c22487bb05be042c52843c187820f1c1c6410b88a611c42378419107a26c4208856508020374059837702160d4c3c887b9020217bc1c24a518bba29424d1c26b1345294620c885d0f6d0b7e00287c705be1ba446a8a1d90ea1f0a16fc0050f8603e43e387670e6e1c0c3d18a510aae1b1436588b50c320b7c2c7844f06160c242268a6507961f1a16fc7a30aae1b2c30c86c50c8a22d421187670e6e1c0c22e845b089a113c538858d143a20642fd882505da15ec10c82db05be09c40914a718ece1cdc381830914cb206441282ed0af6087c111875d0f7129463c887c308921eec4cd85dd0b1e2a4c3db499b88a6106c51c87b704d60c1c2ab86c30a0a266a51fc45314f9280e53e841d0f6e09ac53f49e38ed2005400c80170ced260627a8a5c90ab243c3c8400581f200143ac800501f22154493c43b0f55215600280f9124e113c21d87130e8e1ddc47388750fee2154318863b10ee1b844f1858e90ab10ec3bb87470e26113c42686bb0fe621543cb8a550b1e1b9c45a86ce924f2134183884b08762a3c3e6484b88760d863fb83610eee1d1c389884b05e62a82490c4490fcd23be36d86d511aa21dc2a989210b1d213622489c4800b249c00287f10f6a1e2c393842304d203e4175884d089e053c40688ef0c6218e431d85050c86235c37082dd05b615ec10c844d0b6a17fc0ab82950fae280c3d087e5008a0414081817714a1055e0ab80a3024523be3f8814f11432034415c2eb1055053e42582eb04d209e4500844f0f161c9c22688d30b96191c2f182dd0aae1f9454b809f0d9a055c0a780bf11ae0114082484d924e001442680f887c30f843f2484d8fe21ed4050880d05d620ac31b86390cd6235c3f8890f0f422494426486782b6054c082484d8806100405983530fca0114426482b84d2131651f8278868b056454b40a193020bac227857b089a212c17587f104d2234c323878b0eb61c9c4d38a0104f2065c2e585cf0166178c313840706a6155c3f286c50d9619ac05080bf153e01141c58347068a1942050c09f01420b84328823d098918ce09a82dc83d70674500821f0c6607aa1b0c6db05e7235443a4005924e108c07c82f3000a0d843d446f1802e19c21b0c6ff0ec609a4175844f06c2163c37486e70baa22d432289a704f20b7416d82150312027c22685cb0b9e16d430486270bfe069c091894900e6082a1b0c44f0e661d8c13482eb08ba116c37886db0daa1754321887704f20b7416d858d013e0d82378c45b08ba114c22787330dfe1d8c13482eb0af6113423785fd0aae1ec420c89b108021044059835306ee09e43d386370cd60e122fec2690d8a1b0c471864510ee269c16d858d044629c22ecc0170d250016532842304d20bac22785bd0d9e1b6c36a85d50c8621dc43089a7140209e435d82dd05b6) (ReplayFast.packedGroup 6 0xb6c05a8197024617fc31288770b1a147428a820a8be3024429d43598b120c1c22780f708b6114c175844d08e211bc47883590a7217f439d45398bde281c377839784ba13dc31b86b30a710d662fe876a86ab20f44d880ab072d044e072800306aa044c1ac85f10dce22d4372843b0f2e107c45245f18b1e177400180e506aa044c1ac830108761e5c51787cc87e7113c369844d087613dc3898777140d0d66166843b0f2d044e175826906b20fd42c7858b0a36044c0e3c43b0e8d044e08985f10baa009421d8777038d044e21d811286ab000c072842306aa180437388b50c3e108c3678301060e0fca31cc09313cd187e52f83070d9d18062c785dd0602297c300872f145e1cea300c5dd14be163c180858b0a3610641f986db0baa18043af8a2f0ed5180618085ef089e13122f9c2e1032e082a262c44d08060f6c05982e710490fce20c856705d615ec27784b30f3228bc3e743db8e0e28bc37d438793ea17e423b435580060394175826906aa0d6637485d509890d5600180e50bba0d5439d86c1056e1064452874a86ab000c072842306aa15cc3a043558b16146c360858f07ea0adc08985f10baa00940e388a70ef507ae25987dc838f17bc22686ee82270c24185844f05d61a2c36d89f50af6174c1c3844d09ee18e449c88d700490396001800501ca169c3d940e58006001407285a70fde0fcc39187870eae044c37485f103d61f8c502879f147e071c3ea41eb8dda1a3437586b30dd2190439187870eae09a40f5879f059a1c9401e87e307ce111c29d84770896096c12e8175104a0f6c1858151083a045c076860083d71ba42ea867b0e461e1c3ab8269017624f413d819503420e2450a880082271c8c3c3875704d2044c22e845b03d61e7c51f87d5060e2074541851d145507ae22d845d0e461e1c3ab81eb0b1a147440c85b70cc61f8c1f383550cce238c50c4355808a0d520f5c45b0e461e1c3ab85890bde1f8c1f3835882271c8c3c387570b1e177418087d502261f8c0f58a2f0f3d1796076841d022d16f64fe86508a1b12cc5444355949a0e341aa837a86b30d641f386b10a76097450b41eb87ce01142c5851b0bde07ac1acc5d50cd21bbc1ac8a4c83d70f9c3588a1704ba07ac29e40e58a1a17cc3fc800307ea00142de879f083e0b3430f86e90baa190401e83290ace1f5418384b301ca1e7c391878704d2280413d85e501660a5454081148c3f000c28685f30ff216f43cf82cd08ae187a2dec7230f0e09a42de86e90baa24f450088630fc516f622b87230f0e1d5c1fa858f0b160c2c18485130a3616dc2f7865b0fc601141f384390dde18dc30c866b071a16f44f046ef927a280441245e584d209ec4d3809d05d202fc2f284390b6918ce0bb88268b7b0ddc0d089168a1b14342f986ef0dce1bac35986450e461e1c21183f504d21c942de87e307ce14cc3ca82e90c651bbe392858c8c030a543ea45f38006169c00245bd84ba14ec1f387e285cf09a417386008a1b001400185bd0dd61acc37486690baa0c1c2d38113084617cc3cf83070a1a1f522f9c7870eae2804134886106160fd449e85f30f2a29722f9c7870eae0c2418589e70a3617bc41285f30fc516f618386ef0b7a114c2d387d514fa1e7a377c3070b7a114c07b85a70faa17f620c883d082203c41cbc419136210041cb80d5069610d40318573079a0e8a2dec5a7149d044e15b80098b4e1f52001c0090006044c1b0c4490fd9044e3d885bd13d5000e16f80090006249c39986ff0ec6108c377858f10a6117443a844f05d61b1445a857b089a17f2001c0090892044c001843b13b21f9a001c84d0892000a089c0090226115c2de836110ea1c4c3bb88e68b7b113c1fa80030b79044e1fa858f0006212a004c113001222243f6881f13fd071e22d845d0baa28043208269060e0a4c0e389ee87132a1c1fe416787ce2932089c009103e20bc497879d0f621bac35986e90cd219042ea8269000a106c01e87e107ce0ca43e9830705260a5406e8413082a0ddc1e9846d02ce044c059827b032a06840ee81df0ffe14f41c484db14d10ca620d82b501da28bc1948116925f1ec437485d5140224f43fb87830e3e09a43f0886387ea1ba433485d5008a0f9c21c8a4d0b960d4c32c840713c202cc497482f9112002240fc0090dd223542b6855510151e561d986848d07207c2aa467f87c6138429940a9871a29145264009801202a4506880a8c3f17743ea850d0b1d02a605485798b520012228c045071502a600489930012163c18085dd08a2155436286cd11c61a344318a010af227d405445f982f6173430243c1808a0f022f9c3af1499179e0eb84b088a3156436288e3127a218c366868d0d9619ac548858b0b1e257c28d856d08a1176e06e810289071d7c51c876a80e301c43974451827a27d42f78825087227da1cbc143015a0352054c58b0a36163c184830b0b9a042c30288da80130024491880a80df238c53f400988ae01bc1fa800901521fe2072c1a11001002622b80090ada1eaa004c0090aae1b14471893d10c61b2c335845b08ba115c0378a9101ca16342b687470eee14744f385d70cc21f6c1a1c04505e70e34522838e81cb2a442ab86c511c624f443186cb0d66116c22e845707ea0c1c2c480e50ada1d1c2f7882514ba13844fb40e58aae1b3446b808f00a2)) (q (ReplayFast.packedGroup 6 0x266c3e340a18b1e162c23b830b0612146c09c838680df12141fa87c70ece1cdc2ab86cb0d861b34335887711ae1ee402283e7071a293419e8353075e0d8c32b84070166041c238858f0b160f042f740038002000c3da806f0d82200a037c7b501422034175814f0c6e18ec33586e10af611243f884db0f1a1ca403787a1083e100c20080c5019e0da41b5869100ce06bc07c406f88921ed449284490fe201bc200414f829e056e22487f0829f1ed445080a1889210ec050814e80070004002880f0b4e000a07cc4b30939000e00087b50f161d6c393880d00061fc42aa86c501f2266440140f98002000c40685550d861b1447186790fe2001440787b501f22a443c5875b0e4e09a42be856b1012077c05b815a83bf09ec0ca8a690711056e1fc815b090217820b3c37b0719056e22383f90b96178405fc47f0b65000e0018001101a02fc2aa86c511c61b2c33586c300021e8428287b504d2001420d8403080202cc1a9803d0fca09ec19483e7071e1f5c0ef8292817f00043da880d101e02fc40185550d8a238c13481a104f602cc46e840706a615ac085c5c3101103960598406817f00043da880d0aaa1b144718a0102261c9c3c583f50d9619ac36288e3127a12143f283e708720114023c5cb0cb22782001c001101a1ed42aa86c30a0a1b2c33586b30d8a238c3c5875b04d2011c0af800304ee09e4059840706a61f941f3838f070a01bc0f181df078a14ec12280750b9a19342f68311052e0274071406f86a6059c3f240038002203402382e902be00043da85550d8a238c13480030f4201bc40181a104f602cc04fc41b080501be0af85550d8a238c365866b0d66203c134856b101201bc089400380021ed42aa86c511c6280446e86c307ea1e2c3ad872704d2000c40181a106aa09ec21c8425016a172c2f0847b0681000e00087b50aaa1b144718a010d9619ac359880f04d215ac404800300df1154510404780021ed42aa86c511c609a40238277032e09e450086c30d9619ac359864b0c8a0fd43c58727021601bc07284390b96173c2f18627017e0fc404f85e105c210cc11e84cb041503961fa878b0e4e1e5434283ad04fa14ca037c8e30f6a042c134827914021e2c3ad872701ee02d40018439153e0fbc2f083470e29011e000806f0f6a155436288e314021b2c30c86b30d860fd4407878b0eb61c9c1ac89fb05a20b4c17485c904d20e4c21c80e5146a172c21485c50c1e178424084c30b6629742998073060a056c1f381cb0ba2011c13a81e687271e5434283a909a10d66000806f05d21ed42aa86c511c6280413e43558f2a1a141d788ce84fb09143d08301101e1e2c3ad87270ad6202428b81130872209440c830514621f5a089c80f00e315b43fd406f85a20b4c17487b50aaa1b144718a010d9a235c36186cb0d66203c3c5872704d201bc21c86ef0f161c9c21c85cb0eb615ac4048a3500e2039421485e10902130c2d98a5d016a056c2e840e58b92192c219854309a901c63c5875b048a145c40c8867008a1f92037c2e90aaa1b144718a010d9619ac001c3f50f161c9c34283af07c100060728001000611243d4400380020394001807108761eac089858d0a2a01ba089c6ff0ec60bac13486e90dce175445a8645089e15ec16e82db0432113426f84ef0b9616d42e786090bfe189c0898123000e027c0d3827c822701cc10589b103121a8a038c00101ca0bac18387a502261e3c1c980708227000400180e501ee044c22984570f560d1620c83550821044e175807186120c2c39986ff0ec61134227843b0f5601c437386eb116a1acc2bd84f7140e18e42e7851b0c5e097c29d407192be01be2b987ae80030394001800100de1124038811308a610ec3f38aa9089e2a2a089c2eb0b1e1b9c45a857b0892213426f85730fd501c621d80710b1e1124173844f08761c3c3a18a5480e30b9c134844f05d61ba437385d5116a19142628845140215ec16e82db032e11342f5406f860e01bc229807108922aa2038c2e7068a113c2c4845b089a1124237870f0a7101be037807105ce1b5443b86db0baa2804089834588921d0a173c4490ee5044e227858b04d20bac2ea84c5089a2a6a038c30906160bac227857b089a112438787730e8613dc50385b50a3618142c586ed0d1a236a037c30906160bac134844f00de1b6c36a85d50c8621dc262884504f228042c5819701761dcc3a1895f0a3617bc503844314a501be134844f06120bac2bd844d089210ec38787730e86137c27b8a070b9e146c313858b0dd21b9c2ea8645108a0d142f940018006039417582690226114c22b8001083201c43cb8a3908061f34059830700de09e2038c4570eee1d1c389845b08ba113c52a858907e617bc36d86dd0baa1acc3778a011301000622e845705d609a41ac839700e2000422786db0daa1754320864304f20a5416e809f01c622ec0ab407194be106422980710906116c22e82eb04d21134227840301660b9c2c686e90baa09e2173c2eb04d2147440c85670bfa15ec36d86d50dbe175443b868d098a0b9c32445fd89ee13bc4808824872f1064229830714be01c41cb44c5804e00a413e43db89ea14ca1cbc30706020f6c237844f089a114c241858908b617bc503839709890d6622e845705d609a4227835900021b6c36a85d50c8609e44228a0105ba) (q (ReplayFast.packedGroup 6 0xfaa007c02d0046003c1558704801f004c008800f004600b415b8693005e1c6415986710ab61b1446e81a104d202842a1848d072613bc2f240a1802600440078023005a0adc34982b30ce2156c36288dd087e14e422580a10e52152c328444b801e004400986a9005e112c38c4539801e004c00886a9005e1c640d0848d089711e42b58686887f004c008800f004600b415b8693005e1c6415986710ab61b141fec8e30d750fae1ae867d07110bc607982a8814300bc38c80130022003c2b785690e3a139435440238e1a26a438880130022003c29c8693005a02842e28675005e1c641ae855b0d8a19e446e86f70de6004c0088023001e112435486050cee02ec2bc83fd0766112c2a183eb108502864d48539005a028415180ed0841028601787190e1a1c441ae80130022003c349802d062e1ca42a582f10d521814050842085e3156c36288dd005e004c008800f05e215cc21f864e8c0f16a4199438983420e242a2884288f70d5c23d848e8bcb1a1c2b586a88aff037448341fd838607f2050c011001e004c33b80a1000505562d38562814300b402fc0ed00bb0744152403382a605542c74031853e105a017c02f0e4200cc0188a12805f00cc01884a10c0e00bc02e85690afe1ca4145854b00090176019803109420174009801100be003c3548511014215bc39440a1814200cc01884a109b61b5c43a40a1806200cc38680130022003c250802f05ca0a2c33b86250d0e02842f2462589b6017402f84bd0a22156c36586b3129614542b487288c0f00cc01889868af30d742bc89348ba318240d345bd8c1e07222acc5150b190fb605d83ec861f145441b42f18e32004c008800f0e3a139439a41df8a3e174a08ac54f061e0a540ae858e81f30bc40ef40e181c20a52016c7090c4a174429c85590dfa1ca40098011001e1a4c354802d060e153c37b86f30046155c36286c30c8a21dc28285f30b1a214c07c402d8022003c00986050cee1ca4183826b0a9e00bc016802100020b242de829501ba106c08a45bd8e52153c3414559802600440078607001e004400986a90c0a004c008800f0d2619dc394854f006600c42ac8005130e1c622acc0bb060e09ac2a786f70de6008c2ac86c50d86238c43b850504f617742c68853052a0a4c0c3815d13be037c40c883b0b7914e60078011002618cc21b8539004118ce0078011002617443548011001e004c2b6864e873b12dc2b3431f85120c7c145433f867e0e72314c5690d5118960098011001e15a42b886c90d51187e2aa85e10d85181e4d480208c0b00bc01885f48c030b0414445fd849609922f9c30b13b517c64ea853a84af098412b45ed85d618d22f5c30d13be20d22f2c2eb0d5117464d484490e2113062dd86e887db0684542827a871306841c443eb87da0fac260438986ba210c13d85430711159616785648b8b00bc0168aa68af3150c1fe455d883a0b342b34539883226ca280c1a312a913fe28084ff00cd142606882868a0f10143f844cb8a6621c42aa44c5836e1272261c8dd0d5d13060cd882089070ac415044478b4a243a214c16901e9090614a8241052d0fe600b8019007d0fce1a9840087c3024c04684c0878b0684523421583120854105418b8316069a1d6c4ef0a650ea62218445140d0e5e31486e0872706844c2438991060ff21c3c5c306b323fc4af4355806a00e43a581a103cd0d1e04985f086130c24188c51d0b1909f62838508815329d40d0877a814313f40188033094101be1a985c2800b053c03780030f8e1d9c39b87030f460014050845308ba116c3dc83e704fa02a42e985b702ea198c36d88b50cd20d0c50187908153147412d80a884fb0f9c22d845d08a61d9c39b8703060e0c242c487b70ba629f43c8804502ea1b6c36e86690d6629341c6853306a60ddc26d84ef08221efc2ae849a82eb08fc13e40a180de000c0a787c70ece1c0c3d187b907ce00f4050858f0dd21b9c3758669116a1acc11f81750a6613d427787bf06221e441a0c2cd083a22920bac58f0dce22d411f86ed0d1a1ba432087b907ce1d9c39b87030a3a146c1948791059a1e443b3873708ee113c0ba85f90bca0544303432987ce113423b844f0c65028600187c70f4601bc0a787b907ce1d9c3818301060e1edc15b80a10b161ba437386eb0cd222d4359823f0a6613d42778311145e1e42188c3e7008a29341c6833d089e11241b186590b95028600187c7060e1edc184830b06021e8c037814f0f720f9c3b387370a3616dc33183290f22011418880a10db50ca615b8a2e862308fc18487370ece0c2c28d85d30e0609f2174c25d0a790b4e2278a0684fb113c2268938847f0bb40efc4f70af5053e03785770af101be00180050f8a169c03740a993221632050c669015101be00187c50f8e01bc05081de81f309ac14a89f3014608fa050c7c30f761e8c3b387370e06053c1f385530d9a1a3436188770d96186435984470b1e162c22580a10a36281c12e875d044614f2037c0030f861e8c03781df0aa61b0c43b86cb0cd612ec1f380f907ce1f1c022838d06ee053c2c58513095509d62008245869a0ed41b741df80061ee207cc0030aa61b3434686c310ee1e4439b87c701f202820a7c4570ada1ef2037c0030f861f1c39b87a300de1e443dc85570d861b3443b868d01f20f9c05040f98006) (ReplayFast.packedGroup 6 0x169404c809700f201dc03d856f066e1e0416089e3034226b41c940e382321e14244876500061e344be876d0b4a02dc04c80970602090c3c4829101c61da4160833905ca15ec36d86170789122600188c10f190f16001878d02321e142d280b7008a038c0f3876911ca15bc244429184d60f9c395808b0dea18dc31885d5105a1acc28286db0b8e14cc44a8291089e08ec29f80df089a19f4246848b06ae004a121c0030f1a04643c280b700f201dc03d88491182278c3b280450342225c071411980061e342b484850aa2090c25d80030f1a04643b68325862e24da08cc3c50f0212142a882430976076c3c484ef07ce1534468867509961b2c1ad85190d66046429e42438f1213bc1f380030f1a156c36586b30cd614cc29e8513047612ac1bb838d070a01141ad876511ee1db42a6811902f715bc3c0411981161bd4016821b089e16c205bc1c3023212b405b876d0ee212141f3817b0d620c943c284bb0a9a156c0ed86c511ba0f143c084dd005a132c29e83fb0436090c23dc1c90c1a112e315825e87f711f40c3848c879716dc291432582f61ac43b881c3023212c41bb84ad096e1d9419283c5800615bc3c6432587ce01141c6866711ba1e0423c84dd0a7a0774246417b8ee20f9c0e1811909620ddc256866911aa0e342ad8045129e1e1208cc0030f1a02dc3b884850a2614943c083e708f2137429986b10d32235408c893b0ab61d943ba87090f09046623c83e70d3219a446a893b149a156c3ba83530d261e1205bc0030f1a02dc4be8784816f221c05b807b00f201dc0e180030f1a0c5c15082ab13c6238c071c0030f1a1aec2b48788816f1d940e180030f1a0c5c494402d88f213742dc40038bb61e1403d807900ee0c944f1854b0b06000c2ed87850a96155c361887701b202dc3b086c511c601ec03c8077064a278c49e85f304d2076c28286450e56022c071876d060e177440e8295112a115c4ef88190bae17ec30781570059038e2ed87850a96155c361887701b217cc03d807900ee0c944f18269016e1d8436288e311ba1214395808b00b21bd415985bf032a06fc3b8827b08f6061418480b51035036622d83ca817b152c1ef851b099502de03d807900ee0c944f1811904d21dd407b85570d9a1a34361850510ee1b1447188dd0bb61e142a5872b01161bd406c876d12560f141648765034209ec05e80b707f6194441d85e90c06038c0bd824111d220621e2c5db0f0a01ec03c8077064a278c13485570d86141436288e30a96026404b8095078a06540d0876503f2070c14982970602037419789d30221036619285db0f0a152c2c18485012e025402c8057056a03b408880d90036053c0df85be8233106c08c43c584ce026404b8095089609ec17280b3065e25fc08841198aae1b0c28286c511c601ec03c8077064a278c2ed87850a96025c04a89610eda099c08c82c9078a1d9208cc099012e025408b811901ba1c144ba8294864b176c3c2854b111a01dc03c807b064a1e2421d87790ae60c943c4878109ca11e435c877511ba176c3c2854b0b72122c24483f28d730c944a645f788ae15cc3bc45578bb62562192c5db0f0a152c04c809705f20c9419782ab0aae1db436188770ad6250c3c043258b0617dc2ed878505f2152c2c0856b064a1e04142847909ba06542dc466f857e14222fbc57d109d176e3878775090a015c02d87190d72100c38885a70bb61e24277807b00f201dc4f1805b090a1ae404b809500ae26c434980b301aa0d4c07b89610d8e1c2413387650342286c46745db8ee20f9c02d84850e1e1dd438c82c112e6159c3b084b70eca01144d8869301660d4c1b78a4d070219bc20a85f70bb51c66387886e8e2b224c14b4711921a239406a46b9803a1ae2387c94d0b4e22fc3b2807b00f201dc42489e30b06026404b870f067209a41728771000a14fc4b2470f856e0b343b6876104ce0fb43b8470d89ca11e44a4848d05ca065414244f389e624e2384c05b0d2610644d8836f069610544bc839c8e0b02cc13c80d10ed1110e222844310491bf625985628def147418688348de706c414546ef932a15ea1dfc3bf079214ca376c4b510251b961ae88728dc30a24055864c83e30aa40f882a28daf139424643878a960e1a261c3e706ba14cc261848a8da7034420141fb839a07ea2a2c48f0a8a09ea367c4dd09991af600e80d684670a24142814b04651aae1448285093a127c0a583bb046708cc03345b78b6e1aaa11cc23906211a8e12a831d010a14ba349c41908011a161f78858828310d40b0814102591a0e2c0840709320a2a27cc4f90b5919f6227844d047e16c233dc76d002e005400c86b48cf300ac01484908ceb155441885c287f31d8400b8019002a19d2007c00f07f109f6007827c89ff003c27f4671801e299a331c00f1495193e0078a7680ff003c03f407d801e01f201fc00f007d020600780808083003c0204043801e010a326c00f13711926007888a80cf003c0334503801e140a312c00f0c4918ce007874c8c4b10643a64605828a04b22f2c00f0d791716007803f0086105a2bcc513096110fe007807f010215ac2b4843e86470be41918147050d14e60a383348897153413389ba887f14bc35e43eb8a4a12c2050c28705160b140de402f87ce25da016c2e3004706340e44013833e066441140118176))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1436188b510ee110c1d4851b08be05ea1d4c23f0751110e361887706121b1445a823f0b1e214c2308443103108ce1ca88268007000c11946ab80061aaa007c003001d09f6001827c89ff000c27f4671800619c2327c0030c9d005e0018016802b000c00a40198006006235cc00313d1192600186488d1f000c42040498006012233ec0031065019e00180668a07000c281466384ee09ec247813b0762172a202c41b080901c62b480708c9b11e436b4631815600fc208835107fe0dd403180d683f3000c02481f88bb3000c00c85d88c2f0f4c1eb89568c1b000c0db84c5093e0eec11946038006006437844cb80060a9425784cb095917e605580f48bef278451484768bd3094c0ec45db81e20aa22dfc1ab049d02be0b480ae8b7712d400245b788f2187a077c0ef00f91666373881c85330c1c13582988ac703bc09580b08ac30f4c045455783ae0adc150452588f21ce2291c26b0f6d02be057812c8a030d744c744fd8006005400744f58006005c00c80150d51132e0b688328913094c044c00301110dc60ed8370800309cc000446f89d21402214c1db00090dc62c18004802700a400941fb84e60012000c5830001079604785f882f7152c2c5414f88f21b3a06ac479127502660578428812f000c00a8019002e179204ac0c50161022e00188ec8113005c331400380061dc203dc8b104ed01e6072827a80b70aac18b82a080b30c1c44a4057803606c43264003812e000c3be805900b6022c0a7836d00ae07ec249851100ef169c5044057812e016c0a7836d01321e34045835300061df403c807700f60f9c02b87810a2a02543c485a712ba15b445e890d0ef21d943b084570b2222045264057812e016c0a7836d00061df404584b3093a05ec001877d0966015c04481b1083226c42b382cd01a905ee04c809700b6053c1b6808b00ee01ec2b9846d03c9053e0bd80970696026404580030efa01e403d81fb029d05ee001877d012e0da43ba808b02f6169c4a6417b803e000c3be808b00b212cc2b1849d058222fc0dd414f8a5e22ca04cc5690ade1e243c0809589be0252045c14f0f12025404c808a829f15a4045c78d0f0a152c03c807700f60f9c43a86c311aa21dc0a78789012a137c27a84f70f0217dc045409989be05ea04bc0030efa026424d83710f0a0f9c02c805b03f614443c084db0ab61b2c35980970a650dc6349877500061df404c849b03f6127c0ca807900ee01ec23789e309120dc43b688c10f1a14bc25681ef0ace1e0428a8267083a1d8405d827b125a18c2244c05900b6000c3be849b03f6144424f807900f6289c0c784ad0ad214ba237c05900b6000c3be8099093607ec424851083f7000c3be84db09fa07ea1fec0ed055e0a921e2c01b01a90266001877d013212cc3c240998b7602620fdc0950f11026604c86e907ce01e403b807b03f61e2426f84f509ee1e042b785730f1a1de422b808b8dd203642a5868b0e56022c37a844f08ee162c4128033148103662a580d883f715a43c6854b029f15ac2b4878d00f201dc03d878112be115c2b6877881331ac41f380950a661e242b58781012f14543474095812a11243ba4095812e000c3be8095003a0da44c480570802101c20d80d4812b025c0a7809903a21db404a808900061df425a83c50f0a15340fd83fd09550f160f28595141107ee04b814f01320ddc0e8876d0ee2000c3be84b50aee016402d88d10d9619ac1f3838506a6126c2b7851081330254044877100061df425a857700b2016c25684af0a4a0ddc28883e709360d4c04c8785133e156a04cc1e50b32282204ac0030efa12d404c8095035607ea0a7c78d012e000c3be84b5013202541e2878506e21db40a785dd0dce22d44998769036e24fa1e2c54b012e000c3be86350bda0b943b481b704430af414241e5936202ac41e414f88a626c420c856712f220f205ec221043a079204bc3c5017a1e143958099012e022c37a846f0ae215cc3c687810a96053c2a986c50d8622d443b857b089e17cc17282ed089a2094155832f060220d44298521103111be03c807700f610ec3bc43fd8a26254426540bd80f202f43c6807700f610ec2b88778817b0f143c287650eda15342aa86c310ee1b2c35986c5116a15dc3958099012e022c37a8583125615ec226844f05ca16a405e86f71032209412e853d08de258a1e2c41900061df445280030efa12cc1e285a50ac10f1616082b70eda1e3419bc54f0009046616688a4816f1694486400380061e3408c85a5016d0a46167839c816f046405b8761059a046405b89090ec1090e0d088cf10f6269a0c8c19103790466001878d0232168c05b876100f201dc03d87890486278c14882c90d821d92148c07b00f201dc12189e30f1213bc3c280030f1a026404b805900ae0bfc17583c5065d090e3c484ef0f0a02dc3b082bf0486154c36288b50521090e05b876100061e342a6876d01da23ea08cc785016e1d84001878d0132025c08c878909de090c15f8339066e0b941e2c3170af61db436d854d11a50a4605b87610af60b9422485090ee9090e03d807900ee278c3c480b70ec2090c16482b50eca1db41fe891a8487026404b805900ae0bfc19c411980061a3a05bc0b70ee1038e1338296816f04643c280b709121d94022829101c613bc1218788852312243b280030f1a) (ReplayFast.packedGroup 6 0x20e41a98a3903f30e2c022879e80f7265400180470ad215c42b7859501e6105c0cb8179094e1504175893309b61be424e819500f502f600180470b2616542cb85710ad21c7404b872103f20ef410c84170822070c02080dd01da02f40cbc7bd01cb10ec3e240bd808e0c942b88569017a1eac21d87b2817b15042ad86c511c62184365866b0c32237419d80470ae215a42a880bd0d7210841b480e50eae1e7c1f383430e0a1c2432f8197016a16ba072c54105d6039413c40bd815202f43f9843b100102f62a088610a7e068413b81e7091e123405e83b10cc619641af86bb0f3d0d7e498804506bd17de0eb82a903f2103c3aa4507802a075c2ed43e385d624cc1cb82dc879f0bac4eb4325864a011a1bfc17903f20c642ce872109610bd61c0804285e31374261429d81e60dfa10cc2ef08d200520fcc1790552176c1bf8a49007d05e618d82f082cf12d425740e781e60c54154407987060bd2023c0030a961f1c14e8167003603c4073805d0fca1ed402383770e4203a418a87a10552156c02281c3094e1b2c382866b03420e2c5168802808f000c2a587c70f6a03c43f283f50f161c9c2a082ef123a114c3d0855b008a1b1436586cd07ce238c335868d071e11dc1a98179075e011c03c41678006152c3e3829d04321e841fa875b0f161c9c2a083cf02ce105c02e87e508a61ed42ad80450d8a1b2c36683e711c61864335868d149a0e3423b833d02f20ebc023870504ee09ec3ae81c3043a02d415489390a0e06142d54047833a06840234167879e000c2a587c7053a08643d0875b0f161c9c06e80f303f21a4419d800f0386075c0e880890f6a0ef43f287090ab6011438280b9016a1b2c0cb819d0b5616bc33589390cbe0f8c0b3400f81ba08643d084af001e1ed42a887e5097601be384836901c9003e07984b10a5220242578937096a0c4c401800f00de156a0fcc54b01e60f3c001829d04321e840ea86970bee0acc25a81f88bef152c25885291012144c06e87c70f161c9c29f87b50bee093c0c9800f04060ef43f2855b0e121b1436583e701721724359866b0a76133c1d58343043e18c633085ca8bef152c3da85510fca12ec384849701c90f3e2a5829d04321e841bb838307021a443f281d50ab61b2c33582f512520aa43da80dd081a0114384896d07150bd618a83130cfa025a10cc0ed123a0ad410c429d8a961fc4089c449086e044a10cc381122a1a4202fc2b500bd039e0eb83130bb50176159805c8063132c49b40038062000c1c18735081e2262001c54b0006086417a80e70d2203c444c40e78006152c10c82f50e4a1ed401880e70bee03740b787e50c6213f41e783d70ea212c4255829d0d4208bc3d080b30e111a8650784970dc118c60eb872a8bef226417ac54b01ce000c01881710c62022c14f81d70c9e1fec0e8821905ea1054255854b077a070c22985510ab61b2c36686190cd61a343da875b0f161c9c3d087e50976108402283e7087212141fa81e904b617da318c54b000600c410c850789620bd60b883d704aa0a0600a80190d21086601881d505022214392840f043212c2140c54b0006075401880e70f4215443da87e5008a0bd41bb83830812103c15482a502e2005c1268193032a06c414088030c621a74336838b06a60d7428346318a7e123c42183530a0d0bd60ea869709620f5c10c89bf02de13f412781b1097508661eb817104aa005a018c72900620e0c39a406f87a21b141a888dd00dd07e64018219110d00c62a5800305de1ca407387a105560c54189873503f200c431887e50d421a440ea81b1054a12c40c982850a520bd410646a18062105c06e829f0e1212c405983d10512125c1a840318062132a318c1f903b61c3a177c0f1082d08662e488dd0a7e075415284b10a2614a440484dd106e1234101882883f3000c2a5872905560c5439a83130602039c3da81d1110a03c426584b1096a144c29483d11012086404081a903f2064c131820c8433152c40184dd0fca1e2c3938541003e0d443188353123e170c4078695105a237435086430dba1abc41b82190af619fc29a820705de16c239ac31501160aac18984fd054914a6294852709f91ca62a5800301ce1ca4395c2ab05411ca63d087290e4a1ed40e186c7053a1cac14481950e0a1f92395c0dd0f6a1e8405987090fc91ca607988988007000c07988fa8c1318242e544a988d603cc25484168e4b0ab44e1472187020e0c00a80428e3b075400b852b0d4d000e00188fa8e33105c1c180968e2311a404446c783ae19c420b400386fe000c258838309fa0aac363400386fe03c4073829d03ae07440ea800f0ce200fc25580030e1f154425d4709808a156c46c8102800711a42088551084227745078369073e000c0334705808a187630e855a8d731f8c21d87da87fb08b413240e781da039a1bfc52b0a5a13f2073c0e707fa0abc15282a303ae075418d804101160dfc35c40038372000c25046b98d72105a073c2af01ce0a9415183fd0636022c18c867108d2105a1fec2af145e0ff407681d703a207543828041018602c401e816b0222193c0c0812e8e0b152c0eb80ed0702247420b87f102e2193c43e4247848e09920efc52103bd1bd617b82f500cd1bc620c84108daf0e4c43d86ba8d9f08ac10646c78632110e0eb82a08753136c4a5417b8a96)) (q (ReplayFast.packedGroup 6 0x102252c80d111e16e21ecc7cf0fa226dc39843b9848a0dbc21a8063077202bc15489bf094e12940eb804107b204ac00a470f83421f121f1c4df0fa10dfe27a800486bf1fc400087ba838302140e0431d8dea0d7a128c2ab050d0706043831c812b169c487400f8ae615b400784b3001e02541b583690ae2094424b81c106020dfc18e84f500fe1a541f184530b76185c2c786e7116a15541e7c80510160f3c3e1461789ea185a1f1c00f092e02541b581c106d215c4128837f063a01fc34a8087135613d418083e308690dfe128837f06260da4128848f01021c8417746958dea25c204ac00f0966025233bc44913ae1faa04cc4170822107404c45bb8d8a1b0c45a88770b1e0c7e34a880e82b713d42dd4095801e15c404a831f08a613d4180815b101e202c2fb88790e81056e27a815b0b1e1ba437588d50d6623e440287e10b2f137c521431f89ea094418e80871356125c18084350b3e0c7c1f1c11b096a0f8a27ac0030cea203204ac00f096615c412881c106fe0252247c52f012d0dfe22983130602118c00c801509ea176439a867705d6000c1bf855287c70f8c40780010f890f8e1f1848f0aa61b1432285970e1729b43e34095801e0704189857101290ed61da834d06d90f8e40287c304d2137c1f1436181da03c401f84210696104214dc0af086902561288497060212d439082ef082e025414f829b01da10d425883610236144c24786fb901e202c350c7b300060dc2247c48f0d42154c370c80d00021f0a350c6c50d8622d443b858d0d2b20241e787c6891f000c24784df1009179e37a828a86ff1b1436188b510ee15ec2c7825486fb000c00243618dc20a92012c0250df5095626f880884a302144d585e682d7000c1b0880a812b26ac1a68080801f15b40b5837f038215c4007831d04aa0dfc007837d063a0944351830106a626c42cf841908a6198c25b84b10d76103c17a80950d421a5400286d18a7e153c24587ce8d43200c3da86a103421f1a1bec453001e0d4c180837d0cea093235dc6d3080617e4065863585ea10521bec80d021620c447c400f801e0dfc1be440589221f7452187fc86fb0c4c31a4373880a10d2007c31306fe0c041be8721083212ec122841705de0acc0e8843509fa02bc04084b1023627742898373001e163437486e711aa22d42a987ff100a202c3e184dd1265003e007880c86e71504001880b06e61f0a31ac5ed0626118c20c8019002a13d439a89e30ce6176434382eb0006139431a45ed88c61c8427e841486fb104c20884fd01e20df402144058b3e100a1bfc085080909562b8816b0602021c0418313135610d42cf89b102360d4c25d82df0df2197c247837f04aa1f0a1bfc6f90bda0dfa32fc2bd050e0a2417281950cbd0b7e16f880a8cbf1be435c86db0d32235424888f90ffd123e2a0800307c61f0a1b9c6f907c5093632f85b90b1e1ba446a8555091d05ae126816b0b35093612683730d7610d235fc7f10892203a35dc17108c60064025410b8216200a2cfc0ad0b3d095613483e2849b094412a824d09611ae637c857a8bef000c2a945b98e7a203a2cdc04b06ea007435f424d8696012a0e0c59b080a005c126808b0382125c0c9440582e205ac21a8573135507062b9859b135615c41288255010617dc00f801b06020d4c1b7806300ca16e40968195086a15b42298755081e10242018405096e070442380d10d421ae4331c6f90cc6200235cc69509221f3c3fe87dd005f145401746958d2a237443b86af0b1e153c3e48a430fa11a8640188090fca203c3da87a10c9a0f9c348c0450e1510162b6819506020c4c20286750b1e232437487ff100a202c34c864c8ceb000c2a787d2880b200c40484790809198e26e88068bef166c2fb465f8d2a20b443b86cb0b1e185e2aa880c8bef007c025836d092e0ed42dcc5b90bcf05c40b584348b73005c045824d032516862a680d3035a019a2cfc1430259166e04280870ae20c742cd84970b3b021c042801b0ae607540c98617041a01840968435079a0f444ab459b810a007c00d836f00c60ed40968463086916562ca88008b2f09a446f45958b86201a121c2eb0485153637a854b85560a12292c01f003610d4096806306d912a622487e8891f20143ff8525101510164068003101a21cc40143bd858a0a12161c28505160b0c06b4387901e202c403838710010ec6253819286ff1f0433a87be8533153c14c42df8ae2203c2b988070a2a000c16f8571101e163440e8301126e1f5217fc06300ca0bfa181c303060a20621afc1b7057a0a32140c01705010c9600184ef0b71059e0e68166853b12ac25884b503b109e62088413070603ac27e421988361b4a001c54d0006152c3eb85690faa000c2a6854b0fae15c421d87cc824312d4256411d823a04820cbc0d1080905e62358710808f14fc52d4003808e000c03d80bd06320c6c2ce87190e3a0a7c1bf40bd8b420a7415484a90d8d01ee23584690b3e166c2fb80968007011c00183250ae215a42cb859300f602f40eb85e705520ddc20680ed0ab61ae436286cb11c619ac0bc8a370f6505e62b8854102f20bac54a884c82f315c4368407b808e000c19285950b2e15c42b480f302f226fc15184170386129c1bb8381032e01ec3d987e30ab61b2c33582190e0a296210cc7e30f6606540d08801144e) (q (ReplayFast.packedGroup 6 0xf341a7848885e311e417843d787a60f5c25546058a2a1f7a301ca61100517b6244808b0cfa12b2020c041008612ba2f2c5a7117d178600c80170b89094e25784ab04a614ba2ecc4b7039e12ba2e0c5150fd51226257848909550f361e883cd09550f5625683d5095d16ee02482008b3f167424d83b700cd167624f82310935166e38d874f0efe209a2abc7170e961dec41345078f8a1f5413387c512ce1e7a1f6c0ed0576155c517416984ce0fb2008c7ef0f3e05a43e288010f661f8c2a3801089fb03cc27e42cf859e23ca233c46308ce005c28341b5836a12721bac3bb06e9155e04582a4807f00fc02082a48aab018c03085108aa712e4162860c8a73055c4e04525802a006400b86808783000c1e0450788ce17b227dc003113913962a78a7e8987000c30f437184e60dc20f8c08103e100b6001802c894b000c37242e184d20b82247c54f13450e9e0eb867085ff0e9c17f44658556247a19fc3a7067d11461db850e88170cac1004405836e05621ecc1b10d5507f62e086b6828706540fe40ad815a050c06b43b9801e10021dac2c11349095e12b8802845f0b7c11743b186ba1f921d7c35d050e0a14059819511f90dfe46e88b50e19007600e80f486cf06e4250436187a20e8a114c3af04510d66131832e8293049c4034147828e0524143434d82e2295a1a5c2690bc10b4e16984fb05da15ea19ac0150c0508a61d9848a832308a40c842ff87860cfa14dc0cb080d07c603e807f055607c2123c2eb04d20b6a115c4490fb105ae00a85d882830f9c3ec404b866a157c197400f80960d341a581410ada003c21a822b096605ac2cd422b86961bc2096c12d0b3e181403080a082d305a43e2420d883e1b4a007c46508a6012c2b98141003e00740078247053612cc1a98375096e019403181bd0d7e052c33185570456083416082e505fd052e331814a85ff0bfc35c87410db61a64368429b848e114c00f835306d212dc20c80830aae0a6a153c8dd0d5e252a14dc6bb0457198c153822a848f118c233801883ef0f5c29741698fc61fbc3d9880107da1e7a0adc4490f95052e40387e30fde0d6440041418096003c0a5834d0ae215b42d48435003a05041a5815b0976105c0b4860503ed056e1a68571003e10d400e834b092e0da420b836102d2091c0ad424f916a0c7a123c6050e2105ae0b48890829715b4025800f0ae215cc0a5835308a60d2c25d84a508c6119c00c81cf0962144c14d86630a7e000c27a87ff0e4a122c40b83ce829715cc2b8849706d20d9c25a816b0d7e0d2c233814b0a9a00120a5c5a906fe093c2f38061048e052a14dc35312320a6a123c5fd048e12c21b7c4dd06b311e428a84c285531eec0d087a8853720143ff84dd100a1ffc1ac8730848b0f4c1eb84b084871c3c3d940bf817e175a0fcc515101d049e22487ea809715b414d8571024e003c1a9804b096e09141b7806303f2106420185730cc60aa4115824308a60a9e153854f0da21f5410787b685530adc15182a103aa0b7a0fcc24506de018c25b83530832100c36980cb0ae6198c121846708c618cc229848f03a6120c07a841506ee0b0415483b10dd20bfc33487e303f21eca1d8c7490e821b442a7869d0f4a1f24336845085ff1ba437386eb0d3222d43598405032a251a154c66310061ed43f287a110120f9c3488730854f1d0411386e90d321cc400087be8457200c40787b504561f1a025c04b053712cc09342438536104a115c4ef048508361458285058e035a093c56d024d07c604484fd054d049e09385730ae207c410682a902b60dac24b822b09ea125c1a983b1076a20143f0880b0fa60f9c28a82fe876b0dac34a821901ea156c36188770e82114c3478412876320343da87e504320f9c3d088f906e721b452642ff89be25da154c497096a0db403184f50d7e0014127c24f08a61d0437486eb11aa1acc2aa88050fc2165c405424f876a10d42cf80af08260a2415f842084571bd4110420d824e15cc2b881f1092e003c10680f1007e16744d5848f049e0bfc207840d06e61492106c20d0c9e0aa2113c0010f8108360eb82a882d305bc1d841278ae602144d5800f03e215c4106836b092e119c21a8127025605a4033807d082e129c2d482270456064a1d8c1690869083604289ab092e0db40418065041a119c21a812b02d201f41d88416844f10d4093812b02c2019c03e8335044e064a0fbc60703ee0cd21c3c03f008222e20acc2ad0509048e16d81590245087e29d821f0a65052e0a58538834b18240d242ff812e1d542f241f18ada07c216fc0ab007d095e40e87ce83e315cc0f8424d89de24ca107c817126507c600781f1097507d60d9828483e3012c2b8835306de12940fa845303e20ffc205838709ea139432f820f0aa507c6252840308a6018c233846303e213d4126420f8d8a0f642dd41f18e4a07c42838a3283eb0dbc03183530ae209142d4804b077210d4057841307fe018c0578065082e129c251838305be197c17f81f50e3a006c0958015041e095a38ec12d05ea020c106819283eb07cc0fa83308e33000c48c42e185d60b82388c59f0515148e134852289cb1ffc402880b0fa613942ee88ff0e610f6646e83d8849b1c443e9830704991c4627a85530d8a093446e83d90b730c1c3ea43d9860e0f62205c46308ce102c28382a9137e) (ReplayFast.packedGroup 6 0xcb41938063096e15c4398839d0762020c1298015081a04ac0b9408387060f3404c843480c715c4031801f096e0bd41b085d9095e07440bc406380fa15c425b86b7039a12b4297824b00920b2c0ff4017896e21fc1d8801700c6021421a4063896e15c404180a100c6035c0554085802e02b404280ab869e01f2042c017096e15c400f812d010a0bd412940a18ae20e8404140178ada15c435f81b30036046c05080ab110a15b40a585710892005a08dc56d0ae212dc4ad81f50cc60b14172828306560c8439286bf0092052c0ff857b03861b6c36a86410c860dbc4e08299023625ea0fac3bd009207d20d9c06503661bd41de436f86de1f4200bc01707450dbe3e787cb06de1f221e8c7f110121e843f288030b7e1ed21d1c7f102821f2c2e08976869f0b14408408381060d3c1d14361870212aa041c3d10a5e0d8404186068087153c02143eb802e14ca0bcc1790a5e02144ce417982f207da119c39904650f7622b87e687af23843de43d58f9a1fcc3ed87ab0f7a1e5c0b487e6816302c403e41638546231c0b18220876f21d4475886485730ae425543af88ae257a1bac5a7117909961998339049209921acc7550aee03062b9876a813b0414083809d01810d4623e81c88593149c35342c387060f5c37841198fe2107c08c428788d60052064c0c900f908c622e859e8443051c0c141ed882a17a420841b9893a126c0dc836b00cd07063d085150f3506961eb848882db12d4306415981160a6c2b983f6819b12dc16740c78cf21c5a045c56b057a0be4143829b018e033413e837501860b0c03e81590b460af404582f506a20edc1ac82c9021a1052045c0c302da1a8c0e082f509620fac045416d81da22120acc2bd018e0be42b4816d03a22214392846502b2042426581f3067105b60b684b5057a031c17c891f050a030c11881a900fa143c22883bb075d05b60b682f9044105b617c82bd02da0694198826103da0d3625683d50a5d06960b281c10bd905b619c833303da1a8c25640c785360af406381d1110a1c94232807900fe03c40b580d70962149c4de40c787ba0a6c06381a5084205b20d2c29b05f20af42b582870c1a10fa063c57d07ba0be414d82bd09b6247c14280c70156140c2b481a5069a021c04182610bda0cc21a6c85507ae07dc00a84ad03da0d320d2c56d07ba13d40db819505f20af40ed81f306620c040d285f70d8a1b0c46e887704ae254c24884790fbe0d743f541a584e61e0c38f87ff0fa620143fb87ed0fc211e413581a482db0be415e816d050a06a431a416d85f20af407a816d02c60cbc0f98284888310dc3e6443f937a035a1f5c171135d0f7625b840a85370af404083bb076e0a6c1f582f9050a06a41ee440b8b4e228a1fcc7f3005a1fd21f5c08107760a6c4c483eb039a06a40c984d70a150fae04083bb076e0f761d7807c83eb0af425b840b114501fe39a872480fb01f403f4081857a277437a81f480ff020403f8014875f0bd41a843878ab6203219ac5a510d10c6e26085dc85030abc51740e184d614cc29a83dd13aa0c0c070881883e31b0c43b84fa83df226c24741a587d220fc1d785df0a92139c27482e5105a191c16d8441108606240d2416b8d7607bc0e886ed0cfa05b41524031897200c204bc0370072038c39d4043896e0002020c31b002900fe160869a80430eec200401985620a1a00bc9cf0fd1005600b8019002a008402086a8804300640108281002a005c2b886c8804300840b5803f066a000c00c8017002a010c1808371060e278c0f886b4808700840b585f70d8621dc2e240418032005c00a843e807f00840b5803f050217dc3618877008619ec020881c808700840b5803f0502006400b8015070e0c042e240418a26025a01fc571002e006400a86c90c51008600b80150032010c0448625004218cc20e852507f20f9c01f867b00821a5425b8673066a0d742df8a4d0d0e19941f585e110ee0a0422985dc8083005400b8019008100fe00b8019002a0adc01f46338032005400b86328b8b000c00c8017002a163c22985c48bd3103c0b784888bb7153c00042e989c60ba22dfc35d07ce1a4406a450d91660ae62f484ae83df1bb41c081d1096a0f5435d85db008226fc2df84fc831f22cc1c084b30a1a063c0f782b88ed71d644074769878e087a3b2c4570f991d862d38760844b089424745f9882a10440b785f883eb07d40334761896e28222fcc5f9080513ce27884f28eab15ac407474d8372019a3a4c37d10190fde42683f68e7b10dc3f7473989021942398c4b70061095e301825687470f341d1472991ee1bb418a867c85930b24066810906b10b0e0d482f905850d6637a835900cd1c760e7826103fd1c4616089dc88f7061c11b821b08f51c3e49987bc881324cc3db43b18ae2118c204825282a3054c0a882948217156c36288dd02161fc41d888028e1b12d426246878032005400b86868dcb2444149469783aa1a5c2af82a08da7172426845e1802a17822dbc0030b6d1b4628c8a0a8d77074409046b7839a0f5234ac4b309111a0627787b28ce306c4250465f900e11e4400459f8ba605d20d7c1af09390a36068828c8aab0f344d5849b0aaa167a327c807005a200230fc4dd131517f62fe832e86db073c090434f869e12aa15cc839144e06ec032836c8063074415c80308c0f)))) (q (q (ReplayFast.packedGroup 6 0x20343c5872707ce17dc36286cb116a1acc33585c7129608ec0ad80650af60b9410e85b10b96076c32c89e1008a1e84087810d04c9056e406880f080217dc36586b30b8e0f9c203844d089e11242b98259101a17dc365866b0d8a22d4401880f0f161c9c0ad84b50af61ed4172821d0b9619644f080450f42043c086833882b7126c2ce8510827720341a9876b001e1f941f385f70d961acc335894b139a0e1209bc5810d06034c13e411987be145c30f4113826e04ec08340cb8f560dc43de40778db61a64023401980322292031c35900c615b403b40639012203c26f80630dba1acc008894b0fc902e626f894a80ef21f403b406382261fc403b80b90f42018c08c815b0fca1ed41f380450022202440784df12961ac4334838d06ee0e3c1a987f10966155424f8a0f0362032a0adc4b9115104660898077063d018e404811300ee203c008880308761fec03187b50fca137c4a586b10d5e1a641c987c705820dfa05cc809022601dc40784df0fe2004405c87b50fca252c35886990232200c1c9820d0f8d046608981188173044c04187f080ef15b43fd87f10f161c9c3ad8809002201dc25b84b30f6a1f9440183e709ba169c48687a1008a056c35286b1029e14dc12c825b04ba058c3e383930d3a235c33680b9071a03741bb89250829058e2d382c105f20cc419c81650646060a0adc7b50d320e4c3e38925007d00460b38163031e093c16082cb002228242d285a70c06203c3e386c10f69004612782cd056e063c16582c102ce056c1e883d50ad210ec008424f82c622b40aa81670659063e0b1855d0a26058c15a88b306ee059c0c78a09115a169416082cb0fca1e843da83e7008a0e341278666831f144c0b182b5095a059c0c7832d913e1afa0c7c2c1031d0ad625685a702aa102c504818e83830b0444f416782c6059c0e085c103ff0b340ff41c18a2a0fd415a41678b0614540b38807065a1c2c0e0868b0d1219a445a89330a2a059c403851309b61be4298896911660d4c1bb83850c09070628a81670292160c196870b038214540b38807068a1ebc1a786c10c050d3e2c1870b0a2a1ebc0b388070efe1c6c3a7851b0a3a144c45983770c0a288c022838d0cce22d422780f906521174226859a868b058c454432d82c60b04456832c8667097427b85c6865b145415ac14902cf15b418a8167044f10dc2e0416780ee058e0b1851502ce058c15a841910be1f442a78419096e00fc11343158a2a1fd215ac1630b82058c0b3856d0a2a10dc3fa416382ce15a40b1417987ce0e4c34e869f0cda18ec526834314020cb20b1c17902ce15b43fd8437124a217a081c16302060c541104179901212cc30184b702ce15b43fd84370fe21f941f387b5083205e43e383930d3a19b404a87a10bf201144fc4179883200fa0b3c17902ce14540bc8807001e1a4c093417982f21d144034179896612dc15a87f90cbe1f8c0fc851707ce10dc3f7832b0d6202dc3cf87b310021e1c39182e908320ed40bc87c50486148c1c98a3d0d3e199c31d8a4d06860cb649e835b0c610cae3d988010d320e4c19387c4856b12dc49382b50b4a12cc21d87f30dae0f5c1fb432788320ed215ac5150eb1059e007869302b715c42b686be81af12cc06b40ad8ae2006620c8019089202b200bc577109a005c35f873102b60c1c2a7811b024e137c2ac890502cd046e2b9884c802f154c2b98016815b21342b9812709be0e8a00cc57708321afc426822b02360ac400c84a909de15cc093837f0d5e290a00cc4490832107442681410aee15cc25983b1024e15542e084df086a18b405682e50031046e22485770d7e21343dd82eb0ae6049c0a085c109be18b2082c515029d026615a896f14720f4c129809882070be408d82848173040c08280b902ee08ca190c3f314990bd628d845f0e310bbe4718844858b1c242bf8704855f0c3c403429f8b061efc27782af058a0a7c19b8408858b160c1be87c2855f1b6c46a82af14390aee1298a2e855f160c15783370f6d0abe05587910dbe1a3436e86b30db61a643df87a309de160c3b387370e06001429f87b9091a252c0cf851d0a361614194429f81561efc27782b70876059c3de83450832118c233825308850a7622986f08537237424583530d250a661578508850f11a4143429180062322141c29f09610986136873884a70c4c18a801483e307c42fb424b89960a82124c0030bd5091e0ca894083ff107c2b341f5896a1ca449b41bf8c220722067c4ff03710316067827d09360dac1b480c500cd06be4998397048d04961dd8510817f134426985190a2e02fa065c07d080d03160d780c480fb032c03e40f5824a01f2078c0f100f90316062807c8187030c03e409b813601f200dc01b01e906ce3d987050fc506963cf87b30e121f8a0bcc5a510b905ce0d8819282370ce408d833282cf24cc22487ba825b070c0904129825201f2095c1670539046e12483fc811712d404584c481b70a6c38640d7803e0e0428640ab8576107439688150156026636c80988157107440a83830e5a05c41f640a180f20c5425781a5053e1b1a04cc2f5081e26fa031c063010b12dc4544083883e0a42031c0cd002f018c25b82cb010a020c2dd82cb0036005c25b81bf00c2036c024871d0ac60052041c063096e118c1c182ef010502161658261117e) (q (ReplayFast.packedGroup 6 0x2e42d383f70966106405c85a500c6062c2b382c1056e058205cc7db04ba12cc0e087bd04be1fe42b7823b0d5e1fd400880b884bf15a412ec06304ba22f425988a3000909762a78a630f9907ce26e82a7072505863e6854f019504be0b0812e8313081c1028188814b082405241038562023c2d3816303e6040a12dc661012d0956022838d049f199443b8505044b08942ee423380aa196a0b8c413108e231420a81710ac108c603e8402842b194c05141fd8702283a0f4c74d0a99010618c804083cb034c1b3806683bf15cc0e3c0110a2a20120d3c1c70ad2203449187f70e3e191432585c9099e0eac26a87e109c60e6c1cc81a704de10f421680d705c5071e2b4880d124614fc23f848112be1b9c32587e1034f1fdc1f389eb101615a440681c7034e19fc27083950da61aba0e3c4e3043e1abc35685c910ee133c29f858a834f1c7c2b4880d023a06841cc843d00d6035c052859104e21b9c32282e2834310cc0c7c14d087a02320bcc8af04fd013602689f0817f01340bc4035809a00d405f4189809a00d41194183809a13ca0bec035009a08c2070c04d006a03820bdc04d006a0f2a0bac04d0b6105a6026803505a5056e02680350605047601a804d0239055e01a804d03bd0556026803502f5053601a8684802700d40268012827b01340ba4133806a013419440f5806a01342f740d7809a00d450340d5806a0792068c0350c71032601a804d13e5003601a800c817700d42d740ad806a16ca052c0350b55028e01a804d1031025e01a804d0bad024e02680350ba5024601a804d0b9901d601a804d00e901560268054811b01342e5406d809a2092035c04d127101a63e583dd0bb90146001858b103a1d9201dc04d006a1914001826b103a1774183848f049204541e489f300ea029405186270ca227041718217151900e616d82e30266055a01bc17d019203d40a64035806a01443a9403580d622fc39f80690e9600d401d8733006e10643a1835d0716199c46e80d50e9e15cc21b8746806f01ac39f80690e9601b439788e50e6e0d5430a88dd006e1cec15b88ab0e8602ec1c4403780d21cfc3a5806d0e5e0d5430985050c2a068401c803704ce05a414b87430a7e28f2036c06b0e7e01a43a58039006a00dc055841d12161cec39b82670aca1ccc1aa81a10c2a1c5448688dd0a7e210c3a1406b8b4e1cfc3ab80690e9613bc21d8747027a19a4358894b0ae60042034c069056e12cc01c803500d61d5c1ba873301ae01b45048839032a04f430d81e680db01ac2d3875680d7071c03482c10ada1d5c39d85710eb6153c39b8097030618fa034c0690e8e22940568a3a80d312cc45684370e8501462ad886d0279013e1438278809b013c3c3808d0ec601343c184b7059622b4173404f811a1d8c0268783096e05540468763009a0b2c3c1404d809e0144034806b00da013406885570bee1b2c3598091012614f426e84ef034e1dfa068c76f011a1d8c2fb86cb0d660d1c28984b51396056a054c2ad02d5023e17c854a811b02340ca818901521e0c008808f14e902a610a808c811f07f41a3408d811e1d9c0688783009e01b4028806b009a01a40c4859b0122023404980a90ede17dc36586b30c3219ac0f481c3071a0f841bb83530942136c2bc8536815301b4035806900a201340278557015223d41c940d18312023c3b3804f00da0144035804d00d2166c06886b10d3219a41c9877b0966093c24f408f84aa1e0c30082550f06062404780d180220d1a047c0d10ebe02cc046808f031d03460c482550f06013c036805100d60134034859b0122024c16380d10ede1dcc008853b0d621a6406a877b09661aaa12ac2550f0e013c036805100d6013403481890b36024404984df0275095612a80b3011a023c2fb86cd11ae041c3af82f9057e0a1212ac18904aa17d43c34255809e01b4028806b009a01a42cd85f70d8a22d414582e513ad06262b5878708760622127c35307c108560ca85f710d629d20d3c56b0f0d063e31e8106831315cc3bb4167896214a4152415b811a024c428838c826b08e412f40c180c60302091c0a7110d03e61b9855a814f238c17589a7014e108c0c180f9000627aa07cc0a70c8a22d4175823b13ae03e449983b302ce111401485cf0c4e0854215860b04d209cc328842902b5029e45a8183047615dc139812308520bbc1398577116a060c49984ef05d6048c07c89d70c8a029a091c0030fee15cc1e740a7814e04d417082150312174431140a7805222d449984ef05d60ecc07c89d702ce191413485b50b9e063c2ff860b0c4e19440d38215014e0624091421585d609a416e82e1047a085211dc8b51266137c2b8843b0ade1fd2111c3e713c1063e111860902b5062e16589e48307060c471882a8307112445a824d116a0bac49984db11c61fa42598a1082cf059c05984490ee6060c4d8878282cf238c0b3418391c60bac13489d108921dcc20383530bee1b2c33583e082cf0bac4d0415b890e062a087c0630e91030640780c109de0e1c36586b3101a1f944a585c70d8a22d421d87fb0cd6237408784790ae62022087c23b07ce203c277878b0e4e0c9424584f904360d5c22781750b6219740f1838d078e0dea060c80f021e030412a410f821e1f9209dc5f710e214f2087c6bf02761dac2008407101e113422784490b52) (ReplayFast.packedGroup 6 0x874135813d02660a540af8092811302e43fb80e700061c4c07587f90112137c09281c30d961b0c227844d0d6614140e787db0f560ccc4a5806d0a2e056c44a40eb81ce05bc0384089807a039c0b787fb0a5a12c201ec0e7007a05bc3fd403d807a08d438985690ff2049426f86c50d9622d4359866b07ee113c22682190f2e1f6c09e823f07ce252c2e3865d02ea145c1a1403d8fb602241c18779007a03bc3d582bd01d503be05c87f701120ddc2ad86cb0cd604bc075c0b90fee12f406180eb05f20a140ca83f8818706c40b986cf050900f61c087db01de04443d5803d022e0afc06184ea822f02e43fb83770ab61b2c3358116825f0afc08b4111857a05b43f980eb08f204ba075c0b90fee1fe42fb86c506fe1fca044c37701ce02e43fb83830702129c3ed8111011203ac3d582bd039a18343f984790ab61b14097837f0ff104be05c87f705f2247c142807d032a12943f340eb8fb6039c14781db03b200f405c87f70ab61b2c33580eb022f1c043cb40eb81721fdc2ad86cb0cd60afc0bf80eb07b2045c3f9841b0a021f9a088c0b90fee1f6c0e18003039e074c3d5803d0ab61b2c361866b0a0a09ac14b80dd0e021e5c15f80c3022202c40c0812e81cf039c25e87cd01721fdc001817103a2075c3fd8167011e0be41fe80f3037f0c04260855881e70aac1408899065e03cc110416782e215d2073c7cd00b70aac02d87fb01721fdc39582530602039c00181250d8621dc2ac87f50706059a0c5c26b060e02e43fb80030e260c6c47785f708b61b0c43b8505049205f20c2c31b0f9905c62b480b90fee221c3fc817103a208ec3de8083124105c605c87f70ad2016c3fc81230f790276022809c82df02e43fb887510f2250a083c6c50249020e04182190f2d020e3d587db020e065404186f504a202cc0b7408381721fdc3d587db008a041c0ca861d089e17dc36586190eba0aac147808306d6101c05982c481070e94032823701721fdc38987f3037a061427786ef043a020a083c04501721fdc2fb86cd11ae1b0c43b86cb0cd61b1445a82ab00061c4c14282890a9a0b9405983a50af61c2408384db01ba11d423888fb149a1fec1a9858f0b160f040b484a10fe505be05c87f705560b120a7c8c30461052e2de8096828b0fec1368292828705d429d4125817217dc3fb4009801203163e584490faa15b42204009818a1e943e481250f6e050c00486c10f9d00263e4812502861edc06287a500121e4c02284b307ce106416181ed06ee0e34053866682871edc06287a50f921f542d3856b0fa200440f988570f9d049616080c50f4a00243c987070832229c4d2869b0f9e1f5c3ea84ef0876097c05c837f0ae61f42062c4b711521f2c22485e50fa90026004841f018a04942af839d018a050c3db8009016e04942af841f0d361f543d284b30f9e13bc0fd80770811050e1068008824b07fc00440c5921a002616689090f96112400440bf818a100a057c55b1015020e0e5860f011901e61338240809701d4317403187060a0c20b401989660adc19a8018803b007401880bf101e012c3fc85730295012e00e842307ed0076042801d056e22b40258079094e0a82025c0bf0062020c00e8015056e22b420c885d0f3e1f8c1f38801082210540b7804b0d2e03c405783b908d902be3d98045048a1d440e18353119a079a025c3130506012c1294015856e10640b880f3044202bc208801506260a0c39a804b8a4e07da00ac41901e602bc2088711056e22b442e84430d2e0054078875106ca153437a8067045a012a057c079074e120a00ec03101061f8c1f387b308321e7c05f880f0faa0074160801b06ee095200dc411082a05bc00d401d803a1f52041c08301561f54106801c8063053c0578031017e203c0a285b90faa153c25982cf00921fbc2a888bf024a0b2c0a186e903be16320a1c7d50baa19042838143112905160a783f6815f12cc2ae87e30f660f9c3cf8045015e1acc3358a37071e0ddc1a988b312d2144c1d440af829e12cc37583f7028a1f5405085730aaa02ba0a2c0bf101e15440ef881c815f12cc15b85670ae60ec421a89c70546103405788b300c205142fe414f8fc610640c584b3115a07fc15b87d5017e1ecc20c880f058607b41bb824f146d007605f8337101d006e00d801d045d02fe2b78011100e08043f181c10f3e06fc46087b3100215c405c872306561a940a7839908320ed405f87c483cf1ecc12181e6840315c41fb41c18ae202dc1fb41bf8ae202e439e84b30b4a2822006c00d037d06de15f828c8173070405c85690ff102e60e0856f00221fd405c87f3036e08043f341b7838206dc19387bc836f1fd405c87f309de06dc3d5820f0725070605c87f304ba1fe42778063036e1eac0e087bd019601dc38741c18fb6018c12e87f903821f9c1f380b90fe613bc0db87ab0e2610641068797008a097c45a829b047e113c29f844d00da05842008353071e199433488770d6217cc4a582638a36028a12fc04507ce199c34486af071a252c1998a5106ee0f1c14e813284bb07043f385a70ad61fd400888e1036e1eac05c87f30f7a07cc3ed41c1838215ac05c87f30fea0044100c2f10fb507061fa83f6836f179404283f682b30c3418841258582169c25c81b7059e01241008263131213140ac812482c3294437183088173))) (q (ReplayFast.packedGroup 6 0x113c22688b502ea08742bd40ed92960082075c52d06d9012e22e845b0b1214ec10f8239009604d2065c44309fa0a8a005c00b007605a42b4803e8017002c00d8449086e04dc01f401d8822105c076801c814b16441cc80d6810b07441a6400b801605aa020c3690935002e0318583010a010426d81c70042138c27083e7026e115c0b883530016029403b80cb0cce1b9c0bc858a8197138427180ef098e03aa052c00b0082004426d8063010a071c27184e102e20dac1b4813708ae07d425a816f01a2127403386e7035604c404d80a48017010400884db00c602140e384e309c205c41b58353026e115c010806900160fbc23f839b02e6058403b81f502de034403386e90dce04c41a4864b01de05b41bc80cb040e047c049416180420f9c2c1806902c205e604c8a4d002905ce1cd800b08ae01a433386650c9603bc43b80cb05ae16420b0c39b08fe0fbc005845707ce138c2c581610dd21b9c1a4864b06f2032c21e811f012605b20b8c0110b0604dc22b817100420f9c24d84a1080e12d40ca80b300ee05cc00b809500420fd40348099002a011421e827b00aa18dc32d866b13c105ce008849b096a01dc203802107ce0fd4034866f0ce2005403e8045067607f41c880eb0cce278421e823281d701a432580eb01dd05c62c182e505f20bec32482fd002e0dac24d84a1080e12d40ca80b303760f1404c81790b15029603480ef014a05b204cc099019905be25a81b481d70824075416d89c613840354085810a05ae0b4803e810b15042a380630ad200ec0428137038e257c373864b01de131c16c8432808312140b54031808214ac03d803082d7018c26e8010824b04943cf416989be018a0b3c42510c90396073856901c904a60ea824a815f0db4057403d825200f20b1c3a100790506231803c826f15b401e412f8ae600f200fc01f07020ae2077c56d01dd04ae2268168824b06cc01f411b834a00fa081c64f007d02f603d80bc81a303443a040af8d7604aa02cc54f00b1002600480ae81df00240d340d1801219d2066c00909e902de00486168157002437d409580121b82042c009124501de00487b080d3002438f406380122012023c0090fa5010e00485a8807f0024405402180121f8200ec0090841006e00487ec802f00243e1401580121e72008c0090ffd003e25d8009802e004420c83b500c60b0401f88ad001e0834453887f002a00244d8801b060e177406984a30702129c373807d0c8a03440c981ad00ce008400e857504ea136200ec011002e106416083b91159003e00880170582106445683b500c6115c01e800f0d25006617c81368023006404a8019003a010c22487e909de05042238063015600244bb811b0021010e1a0801981de154400c803b0ae200f421d80b68033050400b8019003a15b420581630206096403486eb0d6614ec2b580108033271400c86eb0d66010c2b985970fd500660218017058215cc00887eb103a137c0048a4300321abc1bf84a8802f0214021812500c6005c2b685a70bca00f4002854f00120adc37e83e7086e1eec3d487e90552011c358856b00220faa023c5410d321754023827709b6287a00bc01d010a049403b80cd002d01de042801d08921eec092806306be1ea42a7800900ee00643f441258ae202dc042884c822f077423d40b984662782042c419010a00743b0885f001215a405c4085810a041e2b8843b00790216031810700860214002854f001202ac14f80a70cce0f9c08b8077024a1e6203bc24d09de01da092c4190642010a08bc04307ce029c35786890aee1bfc3c787ad075a1a0428e85850b0e146c0d7853d042604ca083c4b310ae169403188a711520adc19b80088087010c3ec80ef889200742b68437007902de2b4801c8087106402189a505961e9c2b787df0b4a28241da85690f72007436b81ea8087041c0318043058222b420c803f003a216c25b80b70fba0054004826b060e03bc272411188b605f2083c0630086153c00480ab0029010e3dc81070b4e007408888ad0086002425987310fba1b043d341118f72041c2d3801d014e1b9c31f82251449041e3dc841910ba22ac00482cb0bb503be21d837f007a15cc3ef40b7816e083400240eb823a032a073c57100790346004826b040606444a282da819710e40d040c9899e062426640b9866e018a056c0a70c7d014604680df015900ee031880c800f000c429826b0076001c064403d80a21fe401e87bd014e041a026c0d1009a11da028c5690ff6014405c87f7030a02e43fb803d0ad21fec0018005056605ac3ed80e70fe501462b487fb01721fdc01e80030fb601443f980cb0f9a0014073c0b90fee020c3fa831507ce187a065c0b90fee00f43de85f70d86141443b86c50c8a15a43fd845b08ba000c1338001060e0164247824903b6028c04b85fb0c1e008e011803880a302e43fb85f70d8621dc06585690ff602e43fb80510ad60c52065c5690ff602e43fb803d000607d4065408383a20b24129893680b70f941ed403d807a1fd42b780e70ff2016c3e6818b0ff5016e07387f901d6020c0e8805a81d70fdc073c03d13ed022627682ed0ddd00f6073816f011201c405c87f7007a039c00187130ff2137c092816f0d8a1b2c36186cd0ff60fdc45a86b30a0a1a34143821913ae105c3cb80dd0fb6252c2e385170a32) (q (ReplayFast.packedGroup 6 0x13621b8072809700cc2ad86c30a0a1b2c33586b30d8a039c2428267015e000c1fa841b009e08d407580270096114c0b6856f0826104432b80a501ba0ddc51a80e3070a0e341b181e109c214f2025c55b0d9a1a3436185050d8a238c07b8267000610e4432843d02a2027c02680b3033a240a017c0c1000a023c014809b04ce002c001802f0116002436586c30d6619ac43b850501b20564495809701261984315803307ce0d0c17980270202144c09081c301c60a4c07e804b076d00be0608029000a05f404d4029800a00a42ad800b0d9619ac01780e7086e01cc0198317011601ec0fa8027017a02fc2c9837712ae105c06e806f01e100be002800b03ea02aa014c10300510016017800482070c5c518400580060014060800b03ea048c38187b70bee1b1436188b510ee24ac06c86f7012604f2080c21f026a14ea07dc45902ee219401940ed88c2163a01bc00b0022005c01f84ef0076093405386c10db618fc35786e700ee1a6401b8083038e03b201bc03b007e13bc06680470be60c2401b400180020492004c0010011030600080c081f3000408d40f58002197a079c001020503be000814881cb00042ca40d58002198a064c0010b7102ae00080aa817f000451b40b780021442057c0010e450296000880680870004021409b80021f5201fc001007d023e00087c4811700043cf407380021fba028c001101d00ce00087e2805b0004400402780021eca005c001004e00b400580e4804f00b407285f70d8a029c2fb86c511ba238c013802d01ca15bc00085f70d8a237407380030cc6197c403848d02f211bc0cd854701e900be09180e4805b0004016802f00a200cc01680030bee1b1436188dd0b9221dc03c80730002076c2fb86c310ee036428286c50c8a000c04187d504ce045a03cc0011002201c2ca82af020a257c2ac823d07860bfc0af821480e7000435040338876000401680030e4620042fb89c905ea115c36286c303f2147447188770a0a201c1be81db0fc60edc21e84390066024c0c1808301aa1f52038c50510ee0c1c0f7858e80bf000440086c310ee1b142e48003100e04144af842f02fd0146091802c806f0c1c02c8853028a052a017c123101d00b63e387bf0bee1b1436188b510ee00043e2870300060c2408880d90256163a00dc4490035002e09188008003000429f800300d215a401d813708ae15ac0058063038e008452186af0d5a17240778877087a133410284390149006622d851f0e3100060008569007615ac0058063026e115c4af86eb0d66290c010400d805e0082000c569026e000402f802d001a000400c82190ad604dc2be87a11012022c3da80370fae119404782ab0166065416287e4806f156c365866b0d661c9c3f283e7008a10f452682e9071a0d4c19e84a1080e065405981e50e0a1c241d281c500a100b60068001100600dc0478195005a27ea01bc001006e15ac08540378002003417c80370cde1e8201bc0010fae200c01b87b50bee1b0c28286cb0cd61acc00187e507ce01141c680f9067a15ac40484dd005a046436880c9027500de09b800103b6200c393855b0d8a172421c87e507ce10f42b5880908f21374016813b00e6086c0ba400d8002043c00681f5016d0036006800100e10036000805f021e003405f80b6801b04dc00087a1021e00042b580b70f8e156c36284370fe21f941f381db0fae1b0c1338809000628d4366868d0a0a1b2c33588e30e4e12d401b8983008212744da8353013606541c7890301fe03ec0b38079052e09840064037816e12d400087e509b609f44c682fd0a2602bc1b68361132e00dc39040b780021f1c2ad86c511ba200c3938003016e2024237802d033605ec2a38100816f000405b8083021d02de00087c7100603cc40480b70d8a237426e8955033611bc3eb82670e4e040609b80f58872063c2db40f3800212f44fd40d587ce099c001898d0276277c0ba81a3043a09da000c1370ad6000407b84570e32147428d8605076e0a440a9813901a9000609b80010ad6089c4e4400181ea03cc0008465011e0aac4ee81b103d2021603e81fd073e012612980ca800304dc024856b0006156c361887700020402024c56b01ea03cc02482b3096a1c7404240f58ad60602079c0f50316062415580f3001e04a2079c0f503160be40478189037a08b407983010bee1b0c43b816a8053000c014418b800600140c4c0f50bee1b0c43b816b060224da0c2c2d10ab10606260818082fb17dc36188770a0a1b1407b892b000d045e0ac81150146025c2fd860f0045001e18380071039012e1f3804a81eb15ac0be856b000617dc36286c310ee034406c8457030a1f442ac81170ca603d20c2c5f70d8621dc183816a80470164247826b060e008a0c0c0d108ae04da0bfc0030a2a156441b82d50b6d05f6260825682f711e40bcc34b0d8505ce4ef817a82db11540b6405f886e1fc2015c47909d2067c246402980be0012013c02b004e00a42a28702822f172446e85c3067e0412080c3af0f81037e14986510dca0d440ed800e8193045c0f18895071a0c1412d837a816b02d406f810080e701cc28c80c882e310f423b806d02d905be27885ac829f053c03e83ff081a232a0b6c459014505ae27d813682c3029c2cc41318a3a098a05fc41b096a02fa08fc3e7131a156c09d851d0d8a) (ReplayFast.packedGroup 6 0x1e10ec07380010032005c01d8003001a011a001c01300120014001804902820e0c00e4005802a000c003800b06d6012401e808703aa0012004c015000200640078003002200ec0e3802107ce0eb400486ae803300540008062802f0054007800102d1005609780138876003e000803e800b030c002400b83d20012004c37f0009001e4ee800480070aac00240018012001c000804d01cd0006003800f004e00240058001013609ac1fa80330ab61b3434686c30a0a1b2c33586b3090a039c0578003002a0f9c045806d087a011407d8439006d003e00280070012002c073870d13120eec1a9800f00e60fa448980b30639003e06d80048003001405480310001002e0028007006600b42fb86cd11ae1b0c28286cb0d661b1432288dd0012002c04d826b01ce02bc0018017004e003c2a183e907e20fbc0b780730ade029406a80f301ca00ac0cc801306a602ec08e81970116011407081130a2e056c16e400f801e194200bc007001200cc005809b04d6076c01685f70d9a1a3436185050d961acc36280e70006003c32883e702ce01b40a8856f014a035407981190a7a024c10d844a801f15bc07a400b800a00c439280008013001c02880090192002c0f880508017130402880030ab204bc05240098012001c00580050152014400084c1060213ea005c009000e014400280a9000604bc05281bf0003001415588990e560a0406e81c301f2091c0004009800e01440578003005a21d436286c30c8a21dc28283090012026c064826b1286177440e8059091e04544298513012201d404b85ff0c22189c00580df086205340c682e2801709ac01c818d0416085c02985388013001c02888750012017c0148083001d0026003805110ea1b0c43b86c50b922374001812f00f1001e083800b0bee1b0c28288770d961acc3628645116a001c00180c1008610ec00b84db0af608ac1768309148603bc27f801b018a177440e8059091e0c1c13583bf02ba025c098860f0bf6188401180090071005e00585f7087603043618877002e03144a1812f01dd005e003800b0bee10ec36288b5000a010c00d81e900ca04bc155870d002e015c33b82e504a2099435e822102ca0b7c44c4017800a0aac15d808701d2010c00d81e900ca1c34097867705ca094414282650362042408687210829002e21d8005000e036c2fb86c310ee1b1445a83f50006039c06080410af60b9409f8019002e124c24a8407036e152c06984ff01a21174226847108b60bb436688d7004a1b0c43b800a802f001400c800701b6000c2fb86c300821b1445a857b027e0b9407380c10d9a235c43b83f5002e06c4379849f036e152c06983bb004a033c05b802f01a1005e002801f07760da424c8016803f001406d803d080e007c03e4019800a001c06d80030bee1b0c02086c5116a15ec09f82e501ce030436688d710ee0fd40978019006a06c433886f3036e152c1b580d3004a0344033802f88ba1134238845b0422002e046806b0bc6024c01785210015010600280e70182136c0978019008206c4338836b0bce1a3c2d0807107c5010626d8035806a101c002807d03ca058c0fe403d800a039c02182ab003607a4042840680330014073804301b6127402081b9036201f401e801b0162100c20682b8800f041c003400b80161f7c3cd809d0f5d001e0018007003217dc36288b50d8621dc2e4804f0215006600386f90bee1b1446e88b5018e1b0c43b804b05ca000c060801900aa034418481108033030400386f90bee1b1446e80c70d8621dc02582e503b6016c02e801904ad0176002805d00fe152c12880810352053a02dc6f9023e1f7a02ac0050532015200cc2ed0bee1b0c43b86c511ba04fc0018479045217cc00c806b02ae00ba02ac0050556152c12881950166015432687dd0f5a0b143cc40558fbe1e6c16287ae8013071410540078ade002400780070053001415581290142226406580f10a4e0d82004c56f0106001e2fb86c30a0a21dc0978003018200a4004848f000e11cc0aa404f8d7212a40938185061d012e2fb88b70d7100de027838c806b00141b58369092e005a017c835103a035c04487d080531c1c0aa401b800a0aac03082f7028e101413240078d86141443b80070d89005e03e85e6802b0864002400b84e60016002803f020e001400b8037001600fc00d803f014e1abc3448667019a07d403b8485007601a41fa8099002a008422783e7008a0ccc528802900b602e2014c5850a3604ca005c005012a001401b8017007600fc0fa804702c200fc2898121038602b402c4009861603b2002c02f01ce00a40058485000a023c04d8267015e000c025808b00121b1436586c30d9a1acc335850511ae1a3421b80fb00660f9c21e806d006a009c05f80450872013e11186550cb6024c3b48054806b000c13380e7086e00cc03680fb11c6160c05781db009e115404b860f0cc20bcc01a80fd01fe038c4818187039100d622a800304ce01b42e480b502ce109c21c84c302e2087c0b984c9097e098401a404f8006099c019806d01ce10f421c804f10c901b64ef85f0809f076c01980af009e15bc0528517043e050a027c485012e028c32c806d0446087c07e8513025a038a025c02f01ce001404780290136002c01983e70096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474097 : (runProg 6 (evenMask 217) (s2474097,get4 s2474097 0) p2474097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h29 h32 h44 h46 h48 h52 h56 h58 h64 h96 h100 h105 h107 h112 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u110 := (R u46 Z2329 46)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474097 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4151,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1003,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3469⟩,⟨(R u71 Z310 71),Z1309,(R u57 Z2506 57),Z3735⟩,⟨(R (R Z550 u28 28) u44 44),Z1534,Z2786,Z3906⟩,⟨(R u96 Z777 96),(R u115 (R u107 Z1786 107) 115),(R (R Z3210 u110 110) u122 122),Z4006⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u6 Z1074 6),(R (R Z2275 u100 100) u112 112),Z3519⟩,⟨(R u1 Z377 1),(R (R Z1370 u89 89) u123 123),(R (R Z2592 u113 113) u122 122),Z3801⟩,⟨(R u29 Z599 29),(R u96 Z1617 96),Z2821,Z3934⟩,⟨Z860,Z1883,(R Z3262 u123 123),Z4031⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1127 7),(R u46 Z2336 46),Z3575⟩,⟨Z446,(R u96 Z1414 96),Z2704,Z3854⟩,⟨(R u70 Z661 70),(R u1 Z1649 1),(R u57 Z2922 57),(R Z3956 u100 100)⟩,⟨Z897,(R u7 Z1968 7),Z3339,Z4058⟩⟩,⟨⟨(R u70 Z277 70),(R u96 Z1194 96),Z2398,Z3645⟩,⟨Z480,(R (R u29 Z1453 29) u61 61),(R u56 Z2756 56),Z3879⟩,⟨(R u71 Z714 71),Z1716,(R (R Z3099 u122 122) u123 123),Z3980⟩,⟨Z957,(R u48 Z2022 48),Z3403,(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4161,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u29 Z1022 29),(R u107 Z2201 107),Z3491⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R Z1319 u89 89) u122 122),Z2560,Z3759⟩,⟨Z554,(R u29 Z1549 29),Z2797,Z3910⟩,⟨(R u1 Z798 1),(R Z1822 u52 52),Z3231,Z4012⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u70 Z1089 70),(R u46 Z2281 46),Z3531⟩,⟨Z391,(R (R Z1374 u89 89) u123 123),(R u115 Z2639 115),Z3823⟩,⟨Z613,(R u96 Z1623 96),(R u115 Z2845 115),Z3938⟩,⟨Z873,(R u46 (R u6 Z1914 6) 46),(R (R Z3311 u112 112) u120 120),Z4037⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1144 71),(R u48 (R u46 Z2341 46) 48),Z3595⟩,⟨Z454,(R u96 Z1418 96),Z2713,Z3861⟩,⟨(R u70 Z673 70),Z1661,(R (R (R u57 Z2929 57) u58 58) u61 61),Z3962⟩,⟨(R Z921 u51 51),(R u7 Z1978 7),Z3373,(R Z4065 u100 100)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 (R u29 Z1223 29) 57),(R u107 Z2425 107),Z3654⟩,⟨Z506,(R u29 Z1487 29),Z2760,Z3883⟩,⟨(R u71 Z723 71),Z1727,(R u125 (R u121 Z3132 121) 125),Z3984⟩,⟨(R (R Z976 u28 28) u52 52),(R u57 Z2070 57),Z3424,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1057,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3505⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1343 u28 28),(R (R Z2567 u52 52) u58 58),Z3767⟩,⟨Z574,(R Z1559 u32 32),(R Z2803 u120 120),Z3918⟩,⟨(R u65 Z824 65),Z1852,(R (R Z3235 u61 61) u64 64),Z4016⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u70 Z1102 70),Z2289,Z3563⟩,⟨(R (R Z417 u89 89) u105 105),Z1405,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3828⟩,⟨Z633,(R u96 Z1635 96),(R u56 Z2862 56),Z3944⟩,⟨Z880,(R u6 Z1924 6),Z3320,Z4045⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1153 71),(R u46 Z2354 46),Z3620⟩,⟨Z463,(R u29 Z1430 29),(R Z2724 u61 61),Z3866⟩,⟨(R u7 Z691 7),(R (R Z1687 u105 105) u113 113),Z3052,Z3970⟩,⟨(R u115 Z933 115),(R u71 Z2000 71),Z3380,Z4072⟩⟩,⟨⟨(R u7 Z294 7),(R u57 (R u29 Z1235 29) 57),(R u48 (R u46 Z2439 46) 48),Z3663⟩,⟨(R u107 Z516 107),Z1499,(R u56 Z2765 56),Z3896⟩,⟨(R u71 Z732 71),(R Z1743 u100 100),(R u125 (R u121 Z3143 121) 125),(R Z3992 u100 100)⟩,⟨Z986,(R u57 Z2083 57),Z3434,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u6 Z1067 6),(R u107 Z2252 107),Z3512⟩,⟨(R u71 (R u70 Z344 70) 71),Z1348,Z2586,Z3778⟩,⟨Z579,Z1578,(R u56 Z2810 56),Z3926⟩,⟨Z849,Z1866,Z3245,Z4025⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1118 7),(R u48 (R u46 Z2331 46) 48),Z3569⟩,⟨Z433,Z1410,Z2688,Z3833⟩,⟨(R u46 (R u6 Z648 6) 46),(R u96 Z1639 96),(R (R u56 Z2883 56) u64 64),Z3948⟩,⟨Z889,(R u70 Z1944 70),Z3331,(R Z4051 u100 100)⟩⟩,⟨⟨(R u70 Z272 70),Z1163,(R u48 Z2386 48),Z3635⟩,⟨Z472,(R u29 Z1445 29),(R Z2749 u113 113),Z3875⟩,⟨(R u7 Z700 7),Z1704,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3976⟩,⟨Z945,Z2005,Z3386,(R Z4102 u100 100)⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1292 u28 28) u58 58),(R u57 Z2493 57),Z3708⟩,⟨Z528,(R u96 Z1520 96),Z2770,Z3902⟩,⟨(R u48 Z752 48),Z1747,(R u46 Z3178 46),Z3998⟩,⟨Z998,(R u46 Z2124 46),Z3441,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4152,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1004,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3470⟩,⟨(R u71 Z311 71),Z1312,(R Z2511 u51 51),Z3742⟩,⟨(R (R Z551 u28 28) u44 44),(R u29 Z1545 29),Z2787,Z3907⟩,⟨(R Z787 u112 112),(R u115 (R u107 Z1789 107) 115),Z3211,Z4009⟩⟩,⟨⟨Z35,(R u6 Z1076 6),Z2276,Z3521⟩,⟨(R u1 Z379 1),(R (R Z1371 u89 89) u123 123),(R u115 Z2626 115),Z3803⟩,⟨(R Z602 u5 5),(R u96 Z1619 96),(R Z2832 u51 51),Z3935⟩,⟨Z863,(R Z1901 u69 69),(R u96 Z3294 96),Z4032⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1129 7),(R u46 Z2337 46),Z3589⟩,⟨Z450,Z1415,Z2706,Z3858⟩,⟨(R u70 Z664 70),(R u1 Z1650 1),(R u57 Z2926 57),Z3957⟩,⟨Z898,(R u7 Z1973 7),Z3341,Z4060⟩⟩,⟨⟨(R u70 Z278 70),(R u96 Z1200 96),(R u107 Z2419 107),Z3651⟩,⟨(R Z496 u43 43),(R (R u29 Z1454 29) u61 61),(R u56 Z2757 56),Z3880⟩,⟨(R u71 Z717 71),Z1718,(R (R Z3100 u122 122) u123 123),Z3981⟩,⟨Z963,(R u56 Z2023 56),Z3415,(R Z4111 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4165,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1027 u5 5),(R u107 Z2203 107),Z3495⟩,⟨Z315,(R (R Z1320 u89 89) u122 122),(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨Z556,(R u29 Z1550 29),(R Z2800 u120 120),(R Z3915 u100 100)⟩,⟨(R u1 Z802 1),(R (R Z1823 u44 44) u52 52),(R (R Z3232 u61 61) u64 64),Z4013⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u70 Z1091 70),(R u46 Z2283 46),Z3545⟩,⟨(R u65 Z396 65),(R u96 Z1402 96),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3825⟩,⟨Z619,(R u96 Z1628 96),(R u115 Z2849 115),Z3940⟩,⟨Z875,(R u6 Z1915 6),Z3317,Z4039⟩⟩,⟨⟨(R Z190 u100 100),(R u71 Z1146 71),(R u48 (R u46 Z2342 46) 48),Z3596⟩,⟨Z457,(R u96 Z1419 96),Z2719,Z3862⟩,⟨(R u70 Z676 70),(R u65 Z1670 65),(R u57 Z3000 57),Z3965⟩,⟨(R Z924 u51 51),Z1979,Z3375,Z4066⟩⟩,⟨⟨(R u7 Z286 7),(R u57 (R u29 Z1229 29) 57),(R u107 Z2427 107),Z3656⟩,⟨(R u107 Z507 107),(R u29 Z1488 29),Z2761,Z3884⟩,⟨(R u71 Z726 71),Z1736,(R u125 (R u121 Z3136 121) 125),Z3985⟩,⟨(R (R Z977 u28 28) u52 52),(R u57 Z2072 57),Z3425,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u6 Z1060 6),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3508⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1344 u28 28),Z2579,Z3773⟩,⟨Z575,(R u96 Z1565 96),Z2806,Z3921⟩,⟨(R (R Z840 u89 89) u113 113),Z1858,(R u125 Z3239 125),Z4017⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1103 70),(R Z2302 u61 61),Z3564⟩,⟨Z421,(R u96 Z1406 96),(R u115 Z2675 115),Z3829⟩,⟨(R u6 Z641 6),(R u96 Z1636 96),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3945⟩,⟨Z882,(R u46 (R u6 Z1925 6) 46),Z3321,Z4046⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1155 71),Z2382,Z3625⟩,⟨Z466,(R u29 Z1431 29),(R Z2725 u61 61),Z3868⟩,⟨(R u7 Z694 7),Z1693,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3973⟩,⟨(R u115 Z937 115),(R u71 Z2002 71),Z3382,Z4074⟩⟩,⟨⟨(R u7 Z295 7),Z1269,(R u48 Z2444 48),Z3684⟩,⟨(R u107 Z519 107),Z1500,(R u56 Z2766 56),Z3897⟩,⟨Z735,Z1744,(R u125 (R u121 Z3148 121) 125),Z3993⟩,⟨Z990,(R Z2086 u43 43),Z3436,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u6 Z1069 6),(R u107 Z2253 107),Z3514⟩,⟨Z368,Z1354,(R (R Z2588 u113 113) u122 122),Z3780⟩,⟨Z580,Z1579,(R u56 Z2814 56),Z3929⟩,⟨Z854,Z1869,(R u125 Z3251 125),Z4027⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1120 7),(R u48 (R u46 Z2332 46) 48),Z3570⟩,⟨Z437,Z1411,(R (R Z2699 u100 100) u120 120),Z3835⟩,⟨(R u6 Z650 6),Z1640,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3949⟩,⟨Z892,(R u70 Z1950 70),Z3333,Z4052⟩⟩,⟨⟨(R u70 Z273 70),(R u56 Z1170 56),(R u48 Z2390 48),Z3641⟩,⟨Z473,(R (R u29 Z1450 29) u61 61),Z2753,Z3876⟩,⟨(R u7 Z703 7),Z1705,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3977⟩,⟨Z951,(R u48 Z2016 48),Z3388,(R Z4104 u100 100)⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1293 u28 28) u58 58),(R u57 Z2496 57),Z3710⟩,⟨Z529,(R u96 Z1522 96),Z2771,Z3903⟩,⟨(R Z760 u32 32),(R (R Z1772 u43 43) u51 51),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4001⟩,⟨Z1000,Z2126,Z3443,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4159,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u29 Z1013 29),(R (R Z2167 u105 105) u122 122),Z3472⟩,⟨(R u71 Z312 71),(R (R Z1317 u89 89) u122 122),Z2541,Z3749⟩,⟨(R (R Z552 u28 28) u44 44),(R u29 Z1546 29),Z2788,Z3908⟩,⟨Z792,(R (R Z1820 u44 44) u52 52),Z3228,Z4010⟩⟩,⟨⟨(R u6 (R u1 Z36 1) 6),Z1079,(R u46 Z2277 46),Z3522⟩,⟨(R u1 Z383 1),(R (R Z1372 u89 89) u123 123),(R u115 Z2627 115),Z3805⟩,⟨Z607,(R u96 Z1620 96),(R u115 Z2843 115),Z3936⟩,⟨Z866,Z1905,(R u96 Z3297 96),Z4033⟩⟩,⟨⟨Z161,(R u7 Z1130 7),(R u46 Z2339 46),Z3591⟩,⟨Z451,Z1416,Z2707,Z3859⟩,⟨(R u70 Z667 70),(R u1 Z1655 1),(R u57 Z2927 57),Z3958⟩,⟨Z900,(R u7 Z1976 7),Z3353,Z4061⟩⟩,⟨⟨(R u70 Z279 70),(R Z1212 u120 120),(R u107 Z2420 107),Z3652⟩,⟨(R Z500 u43 43),Z1481,Z2758,Z3881⟩,⟨(R u71 Z720 71),Z1724,(R (R Z3101 u122 122) u123 123),Z3982⟩,⟨(R (R Z973 u28 28) u52 52),(R u56 (R u48 Z2025 48) 56),Z3417,(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4166,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1054 u69 69) u93 93),(R u107 Z2205 107),Z3498⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1321 u122 122),(R (R Z2563 u52 52) u58 58),Z3762⟩,⟨Z566,Z1552,(R Z2801 u120 120),(R Z3916 u100 100)⟩,⟨(R u1 Z804 1),(R (R Z1824 u44 44) u52 52),(R (R Z3233 u61 61) u64 64),Z4014⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u70 Z1095 70),(R u46 Z2285 46),Z3546⟩,⟨(R u65 Z399 65),Z1403,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3826⟩,⟨(R (R Z627 u69 69) u93 93),(R u96 Z1633 96),(R u115 Z2850 115),Z3942⟩,⟨Z876,(R u46 (R u6 Z1920 6) 46),Z3318,Z4041⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1150 71),(R u48 (R u46 Z2343 46) 48),Z3611⟩,⟨Z459,(R u96 Z1420 96),(R Z2721 u61 61),Z3863⟩,⟨(R Z682 u110 110),(R u65 Z1673 65),(R u57 Z3003 57),Z3966⟩,⟨(R u115 Z928 115),(R u71 Z1997 71),Z3376,Z4068⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1231 57),(R Z2432 u112 112),Z3658⟩,⟨(R u107 Z510 107),(R u29 Z1490 29),Z2762,Z3885⟩,⟨(R u71 Z729 71),(R Z1741 u100 100),(R u125 (R u121 Z3137 121) 125),Z3986⟩,⟨Z978,(R u57 Z2074 57),Z3427,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u6 Z1063 6),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3509⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1345 u28 28),Z2580,Z3775⟩,⟨Z577,(R u96 Z1566 96),(R u56 Z2808 56),Z3922⟩,⟨Z845,Z1860,(R u125 Z3240 125),Z4021⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1110,(R (R Z2324 u105 105) u110 110),Z3566⟩,⟨Z424,(R u96 Z1407 96),(R u115 Z2677 115),Z3830⟩,⟨(R u46 (R u6 Z642 6) 46),(R u96 Z1637 96),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3946⟩,⟨Z884,(R u70 Z1938 70),Z3325,Z4047⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1156 71),(R u48 Z2384 48),Z3632⟩,⟨Z468,(R u29 Z1439 29),(R Z2726 u61 61),Z3873⟩,⟨(R u7 Z695 7),Z1695,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3974⟩,⟨(R u115 Z939 115),(R u71 Z2003 71),Z3384,Z4075⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1286,(R u48 (R u46 Z2450 46) 48),Z3697⟩,⟨Z521,(R u96 Z1518 96),(R u56 Z2767 56),Z3900⟩,⟨Z739,(R Z1745 u100 100),(R u125 (R Z3155 u93 93) 125),Z3994⟩,⟨Z992,Z2117,Z3437,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u6 Z1071 6),(R u107 Z2259 107),Z3515⟩,⟨(R u1 Z370 1),Z1356,(R (R Z2589 u113 113) u122 122),Z3782⟩,⟨(R u29 Z590 29),(R Z1586 u93 93),(R u56 Z2815 56),Z3930⟩,⟨Z856,(R Z1874 u5 5),(R u125 Z3252 125),Z4029⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1124 7),(R u48 (R u46 Z2333 46) 48),Z3572⟩,⟨Z440,(R u96 Z1412 96),Z2700,Z3837⟩,⟨(R u46 (R u6 Z651 6) 46),(R u1 Z1644 1),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3950⟩,⟨Z894,Z1958,Z3335,Z4054⟩⟩,⟨⟨(R u70 Z275 70),(R u56 Z1176 56),(R u48 Z2392 48),Z3642⟩,⟨Z474,(R (R u29 Z1451 29) u61 61),(R u56 Z2754 56),Z3877⟩,⟨(R u7 Z704 7),Z1707,Z3095,Z3978⟩,⟨Z952,(R u56 Z2017 56),Z3390,(R Z4106 u100 100)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1294 u58 58),(R u57 Z2497 57),Z3712⟩,⟨Z532,(R u96 Z1523 96),Z2784,Z3904⟩,⟨(R u96 Z768 96),(R u107 Z1783 107),(R u125 Z3186 125),Z4002⟩,⟨Z1001,(R (R Z2141 u44 44) u58 58),Z3445,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4160,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u29 Z1019 29),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3488⟩,⟨(R u71 Z313 71),(R (R Z1318 u89 89) u122 122),Z2548,Z3756⟩,⟨(R (R Z553 u28 28) u44 44),(R u29 Z1547 29),Z2796,Z3909⟩,⟨(R u1 Z795 1),(R Z1821 u44 44),Z3229,Z4011⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u70 Z1086 70),(R u46 Z2278 46),Z3524⟩,⟨(R u1 Z386 1),(R Z1373 u123 123),(R u115 Z2630 115),Z3806⟩,⟨Z610,(R u96 Z1622 96),(R u115 Z2844 115),Z3937⟩,⟨Z868,(R u6 Z1912 6),(R u96 Z3303 96),(R Z4036 u100 100)⟩⟩,⟨⟨Z163,(R u71 Z1142 71),(R u48 (R u46 Z2340 46) 48),Z3593⟩,⟨Z453,Z1417,Z2710,Z3860⟩,⟨(R u70 Z670 70),(R u1 Z1656 1),(R u57 Z2928 57),Z3961⟩,⟨Z903,(R u7 Z1977 7),Z3372,Z4062⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1220 57),(R u107 Z2421 107),Z3653⟩,⟨Z503,(R u29 Z1486 29),Z2759,Z3882⟩,⟨(R u71 Z721 71),Z1725,(R (R Z3102 u122 122) u123 123),Z3983⟩,⟨(R (R Z975 u28 28) u52 52),(R u56 (R u48 Z2028 48) 56),Z3422,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4167,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1055 u69 69) u93 93),(R u107 Z2214 107),Z3501⟩,⟨(R u7 (R u6 Z317 6) 7),Z1322,(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨Z569,Z1553,(R Z2802 u120 120),Z3917⟩,⟨(R u65 Z821 65),(R (R Z1825 u44 44) u52 52),(R (R Z3234 u61 61) u64 64),Z4015⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u70 Z1100 70),Z2287,Z3550⟩,⟨(R u65 Z405 65),Z1404,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3827⟩,⟨(R (R Z630 u69 69) u93 93),(R u96 Z1634 96),(R Z2856 u120 120),Z3943⟩,⟨Z878,(R u46 (R u6 Z1923 6) 46),Z3319,Z4043⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1152 71),(R u48 (R u46 Z2345 46) 48),Z3613⟩,⟨Z460,Z1421,(R Z2722 u61 61),Z3864⟩,⟨(R u7 Z688 7),(R u65 Z1679 65),(R u57 Z3012 57),Z3969⟩,⟨(R u115 Z931 115),(R u71 Z1999 71),Z3378,Z4070⟩⟩,⟨⟨(R u7 Z293 7),(R u57 (R u29 Z1234 29) 57),(R u48 (R u46 Z2437 46) 48),Z3660⟩,⟨(R u107 Z513 107),(R u29 Z1491 29),(R u56 Z2764 56),Z3886⟩,⟨(R u71 Z730 71),(R Z1742 u100 100),(R u125 (R u121 Z3142 121) 125),(R Z3991 u100 100)⟩,⟨Z979,(R u57 Z2081 57),Z3433,Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u6 Z1065 6),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3510⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1346 u28 28),Z2583,Z3776⟩,⟨Z578,(R u96 Z1567 96),(R u56 Z2809 56),Z3925⟩,⟨Z847,Z1864,(R u125 Z3241 125),Z4023⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1116 7),(R u48 (R u46 Z2330 46) 48),Z3568⟩,⟨Z431,(R u96 Z1408 96),(R u115 Z2682 115),Z3832⟩,⟨(R u6 Z647 6),(R u96 Z1638 96),(R u56 (R Z2882 u52 52) 56),Z3947⟩,⟨Z886,(R u70 Z1941 70),Z3328,Z4048⟩⟩,⟨⟨(R u70 Z271 70),Z1158,(R u48 Z2385 48),Z3633⟩,⟨Z469,(R u29 Z1442 29),(R u125 Z2735 125),Z3874⟩,⟨(R u7 Z697 7),Z1696,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3975⟩,⟨(R u115 Z942 115),(R u71 Z2004 71),Z3385,Z4076⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1291 u28 28) u58 58),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3701⟩,⟨Z527,(R u96 Z1519 96),(R u56 Z2768 56),Z3901⟩,⟨(R u48 Z746 48),Z1746,Z3158,Z3997⟩,⟨Z995,(R u46 Z2122 46),Z3439,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u6 Z1073 6),Z2265,Z3517⟩,⟨(R u1 Z373 1),Z1365,(R (R Z2591 u113 113) u122 122),Z3783⟩,⟨(R u29 Z596 29),(R u96 Z1614 96),Z2820,Z3933⟩,⟨Z858,Z1879,(R u125 Z3253 125),Z4030⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1126 7),(R u46 Z2335 46),Z3574⟩,⟨Z443,(R u96 Z1413 96),Z2701,Z3839⟩,⟨(R u46 (R u6 Z653 6) 46),(R u1 Z1647 1),(R u57 Z2920 57),(R Z3955 u100 100)⟩,⟨Z896,(R u7 Z1967 7),Z3337,Z4056⟩⟩,⟨⟨(R u70 Z276 70),(R Z1184 u32 32),Z2396,Z3644⟩,⟨Z477,(R (R u29 Z1452 29) u61 61),(R u56 Z2755 56),Z3878⟩,⟨(R u7 Z706 7),Z1715,Z3096,Z3979⟩,⟨Z954,(R u56 (R u48 Z2019 48) 56),Z3401,(R Z4108 u100 100)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1295 u28 28) u58 58),(R u57 Z2505 57),Z3713⟩,⟨Z538,(R Z1532 u93 93),Z2785,Z3905⟩,⟨(R u96 Z771 96),(R u115 Z1784 115),(R u125 Z3193 125),Z4005⟩,⟨Z1002,Z2158,Z3446,Z4150⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474097 ok2474097)
