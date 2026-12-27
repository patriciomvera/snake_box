import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104127590573) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 3375481) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064504365) (lf 119311307530437)) (node (node (lf 1302673) (lf 17248936127) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 12080021511) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744801) (lf 51133398278171)) (node (node (lf 1677910035) (lf 3424537) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715651750) (lf 109961363914776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 53332690034775)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (node (lf 1396146674166186006) (lf 123158724870216) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 15906480325) (lf 13134568224772871192612))) (node (node (node (lf 73733) (lf 16040911023) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 47834326425623)) (node (node (lf 1319057) (lf 141304224555201) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 15301640199) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 122610245001371)) (node (node (lf 31338296188951) (lf 3309861) (lf 31338296188951) (lf 31338296188951)) (node (lf 434227) (lf 117659019165736) (lf 434227) (lf 434227)) (lf 114912455614661) (lf 15101321375)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 119861129461846) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 15973802182))) (node (node (node (lf 1630343) (lf 1720498) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 12483338298) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 999917878962176150)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 12080021521) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 53332555767885)) (node (node (lf 101715094446217) (lf 3244337) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834773) (lf 125356405981236) (lf 33538661834773) (lf 33538661834773)) (lf 1486230763086635074) (lf 12986944728738600452128)) (node (node (lf 86441664369572614550798358) (lf 3211615) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184537) (lf 126458870415456) (lf 136902151184537) (lf 136902151184537)) (lf 123709085573321) (lf 7584129097))) (node (node (node (lf 1286289) (lf 1711436586065690684) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 15436128358) (lf 127005338443943) (lf 127005338443943)) (lf 12953575583) (lf 123709622493337)) (node (node (lf 83418980840616371454885892) (lf 3244303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719403) (lf 15301640209) (lf 3288719403) (lf 3288719403)) (lf 8412634141899923931268) (lf 139103053766861)) (node (node (lf 10404368998033204142098) (lf 3277117) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 136351925076026) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 9445746397715736690848)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399648939) (lf 16913350780) (lf 103916399648939) (lf 103916399648939)) (lf 14430150867) (lf 1071986469458493610)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135037413930401964) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 3473785) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 117112149942421)) (node (node (lf 1433735) (lf 17181819070) (lf 1433735) (lf 1433735)) (node (lf 828759099802173604) (lf 12885426183) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197630113) (lf 104576584825608357357961242)) (node (node (lf 5838725143) (lf 3195163) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446959) (lf 123155503644696) (lf 62126769446959) (lf 62126769446959)) (lf 118211393151171) (lf 53332690001951)) (node (node (lf 6241361947) (lf 3342663) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 13422690376) (lf 4362543157) (lf 4362543157)) (lf 5436465227) (lf 15369535652))) (node (node (node (lf 1122437) (lf 7584194641) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 1106053) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 1540282755446358038)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 1916935) (lf 129205167055019) (lf 129205167055019)) (lf 97322144410151951708749891) (lf 990912328639266970)) (node (node (lf 10330428900450345582600) (lf 3260711) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 483379) (lf 126455112319016) (lf 483379) (lf 483379)) (lf 114912455614601) (lf 14967070927)) (node (node (lf 14832607389) (lf 3359063) (lf 14832607389) (lf 14832607389)) (node (lf 35737953443865) (lf 15705227350) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 130857387475110))) (node (node (node (lf 79791760605864921497911300) (lf 17181909208) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 13422862408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592315) (lf 123709622509781)) (node (node (lf 14161240211) (lf 3211529) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 12885426193) (lf 11879686315) (lf 11879686315)) (lf 97926681115943859833552900) (lf 68725987057693)) (node (node (lf 119307817394313) (lf 3473717) (lf 119307817394313) (lf 119307817394313)) (node (lf 11363464596172608782372) (lf 136351522422836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 141302345490653)) (node (node (lf 14966595743) (lf 3408225) (lf 14966595743) (lf 14966595743)) (node (lf 1116998273120764056) (lf 138553498501216) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1008921229322190992) (lf 6778593321))) (node (node (node (lf 1417349) (lf 1711436585126035516) (lf 1417349) (lf 1417349)) (node (lf 1035923583082487942) (lf 1089648) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1581121) (lf 136904298930377)) (node (node (lf 99516339626131) (lf 3522835) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 1916945) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 123709890928797)) (node (node (lf 102814874558611) (lf 3408193) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 117660629778496) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241755205) (lf 6778806307)) (node (node (lf 87046201075363972919820304) (lf 3285391) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105015911276699) (lf 14698602707) (lf 68727060930661)))) (node (node (node (node (lf 1204359) (lf 62129856897103) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 121510330671253)) (node (node (lf 1695919) (lf 17249050873) (lf 1695919) (lf 1695919)) (node (lf 828759099802157192) (lf 14227767303) (lf 828759099802157192) (lf 828759099802157192)) (lf 9445602264933595480224) (lf 122610379350227)) (node (node (lf 118208171548823) (lf 3178785) (lf 118208171548823) (lf 118208171548823)) (node (lf 91880723694654925561987088) (lf 10201464856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7896134315035445444742) (lf 123710025195735)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (node (lf 4362543145) (lf 119860995244116) (lf 4362543145) (lf 4362543145)) (lf 6375989323) (lf 7449927779))) (node (node (node (lf 1105927) (lf 1007715) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 1187973) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 122610110882003)) (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 16643981319) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 53332555817037)) (node (node (lf 119307280507029) (lf 3162411) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840787) (lf 138549740404776) (lf 3959840787) (lf 3959840787)) (lf 972891882211819716) (lf 8265145767599913156766)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703145) (lf 123159932829786) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 6913040425))) (node (node (node (lf 7379454313395251101828) (lf 140754200232120) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154452519) (lf 14362386518) (lf 3154452519) (lf 3154452519)) (lf 4362592287) (lf 123709622509769)) (node (node (lf 46730922074131) (lf 3178765) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 14227767313) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 105181121517887267174711324)) (node (node (lf 7969822186296669536392) (lf 3408183) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608667668) (lf 116560715481146) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 123710025113761)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (node (lf 33539064487963) (lf 136354743648356) (lf 33539064487963) (lf 33539064487963)) (lf 6107603027) (lf 8120770601))) (node (node (node (lf 1679533) (lf 139104127525053) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 16912523388) (lf 22542605918217) (lf 22542605918217)) (lf 11806208975238511067168) (lf 9150593986187843240136)) (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 16643981329) (lf 12819243183) (lf 12819243183)) (lf 47834057990211) (lf 139103053717661)) (node (node (lf 120407194820755) (lf 3522881) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228325399) (lf 126456722931776) (lf 4228325399) (lf 4228325399)) (lf 14027432139) (lf 1876069)) (node (node (lf 123708011454623) (lf 3482023) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844221082) (lf 14698569875) (lf 68726792429645)))) (node (node (node (node (lf 1597587) (lf 131407411994799) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 3441021) (lf 12013854883) (lf 12013854883)) (lf 95507501207548606221221916) (lf 990909030104334484)) (node (node (lf 270353) (lf 17249018049) (lf 270353) (lf 270353)) (node (lf 1342097980676988962) (lf 14630469639) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 4765294659) (lf 121510733439131)) (node (node (lf 963857191877664902) (lf 3293473) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106114751766697) (lf 102265856147496) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 123710025162959)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (node (lf 8120639529) (lf 15705210964) (lf 8120639529) (lf 8120639529)) (lf 14027448519) (lf 56631493189671))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 11275378728) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 122609976631447)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 10200743953) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 68725718605909)) (node (node (lf 119307280507017) (lf 3309867) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824099) (lf 116560312827956) (lf 12550824099) (lf 12550824099)) (lf 972891882211819656) (lf 53332689952801)) (node (node (lf 4228112411) (lf 3440987) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280873) (lf 14630649946) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192777) (lf 8121016393))) (node (node (node (lf 237573) (lf 8255135803) (lf 237573) (lf 237573)) (node (lf 6912598055) (lf 15033475168) (lf 6912598055) (lf 6912598055)) (lf 106115691405487) (lf 119311441666201)) (node (node (lf 46732801155093) (lf 3293453) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 14630469649) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 123709890977949)) (node (node (lf 50031738724379) (lf 3359035) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 125356808634426) (lf 103915996995749) (lf 103915996995749)) (lf 1053962173398221003) (lf 9445746397716005191888)) (node (node (lf 1318945) (lf 3424613) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 136354877866086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5839151171) (lf 130307900137643))) (node (node (node (lf 647185) (lf 1153060608667254972) (lf 647185) (lf 647185)) (node (lf 89462576903014139050622984) (lf 10200743943) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744829) (lf 9150593986187843141784)) (node (node (lf 7822122132367603810436) (lf 3227927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 92369177608216) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 9298167940976811278492)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228177943) (lf 138551351017536) (lf 4228177943) (lf 4228177943)) (lf 14027432133) (lf 59930162520101)) (node (node (lf 7084274890716363292816) (lf 3473779) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 1531274456545771540) (lf 130307900350637))))) (node (node (node (node (node (lf 286739) (lf 1135037413930598604) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 119311307530389)) (node (node (lf 1433745) (lf 17248805055) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 12080701492) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728441) (lf 52232909905947)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 116558433779736) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 53332690034767)) (node (node (lf 2214830107) (lf 3211591) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973103722518) (lf 125357748158536) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15906611405) (lf 130307497435301))) (node (node (node (lf 172037) (lf 1076488969238724782) (lf 172037) (lf 172037)) (node (lf 29140078338083) (lf 57349) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665325) (lf 52232641372183)) (node (node (lf 1450129) (lf 141303956119745) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 15301927012) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 999920078253867210)) (node (node (lf 10330428900450345598996) (lf 3162407) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959857203) (lf 119858042454056) (lf 3959857203) (lf 3959857203)) (lf 119310502125765) (lf 122610245099727)) (node (node (lf 14832378013) (lf 3473749) (lf 14832378013) (lf 14832378013)) (node (lf 31339638497305) (lf 123159664394326) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 15973802150))) (node (node (node (lf 1122313) (lf 2039929) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 12885426181) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 972895731106496662)) (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 12080783412) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 119307280490633) (lf 3375413) (lf 119307280490633) (lf 119307280490633)) (node (lf 29140480991253) (lf 126455917625396) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 1585320401457250336)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (node (lf 136901614182553) (lf 15705309280) (lf 136901614182553) (lf 136901614182553)) (lf 123709085556937) (lf 7584129065))) (node (node (node (lf 1417361) (lf 1711436586065559612) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 1916933) (lf 127005338427555) (lf 127005338427555)) (lf 12819325103) (lf 136903762026697)) (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 15302008932) (lf 3288719399) (lf 3288719399)) (lf 8412670170696942895236) (lf 139103053766813)) (node (node (lf 10404369013426501156891) (lf 3244351) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973625493) (lf 138550948364346) (lf 101716973625493) (lf 101716973625493)) (lf 5436448837) (lf 9445746396616225063072)) (node (node (lf 53330676293657) (lf 3211625) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399648923) (lf 16643981424) (lf 103916399648923) (lf 103916399648923)) (lf 14698586323) (lf 129758144315562)))) (node (node (node (node (lf 1204357) (lf 9298226494919463764140) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 3506553) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 121510599237829)) (node (node (lf 1695879) (lf 17181687998) (lf 1695879) (lf 1695879)) (node (lf 792726454291169416) (lf 12886007872) (lf 792726454291169416) (lf 792726454291169416)) (lf 7121298999747529801888) (lf 104576584825608357357895706)) (node (node (lf 84023517438318590189256710) (lf 3244315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416605737) (lf 125354526933016) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 52232909938767)) (node (node (lf 2214830101) (lf 3408201) (lf 2214830101) (lf 2214830101)) (node (lf 3825639465) (lf 136352864600136) (lf 3825639465) (lf 3825639465)) (lf 5436465223) (lf 129757741613220))) (node (node (node (lf 1220741) (lf 7584194609) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 139269) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 1540278906820018198)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 1917063) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 999919527894007962)) (node (node (lf 88520954929301) (lf 3309863) (lf 88520954929301) (lf 88520954929301)) (node (lf 417827) (lf 15704850472) (lf 417827) (lf 417827)) (lf 119310502125705) (lf 14967070879)) (node (node (lf 8117414157133615939732) (lf 3408215) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023593) (lf 14362214486) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297862) (lf 7584145509))) (node (node (node (lf 110512261243017) (lf 17181909176) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113757855876) (lf 14227767301) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244527) (lf 119311441764553)) (node (node (lf 7748434236364146507923) (lf 3227913) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 12886089792) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782356) (lf 138550545711156) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 123710025212065)) (node (node (lf 10671579287) (lf 3440993) (lf 10671579287) (lf 10671579287)) (node (lf 1116998273120665752) (lf 126459138850916) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1008921229322158224) (lf 8121098313))) (node (node (node (lf 1679493) (lf 141304224653533) (lf 1679493) (lf 1679493)) (node (lf 1035923583015338118) (lf 16643981317) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 35738356260897) (lf 123709622395033)) (node (node (lf 117108525670547) (lf 3178773) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 1917073) (lf 4228243495) (lf 4228243495)) (lf 47833655337027) (lf 139103322218701)) (node (node (lf 120407060603027) (lf 3440961) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 119859653066816) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315497029) (lf 6913024067)) (node (node (lf 106113677910173) (lf 3408241) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 14430134467) (lf 62129722662957)))) (node (node (node (node (lf 1335431) (lf 62129856897071) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 3375485) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 990910679573217476)) (node (node (lf 927837191354318982) (lf 17249050849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 14228185172) (lf 1400875) (lf 1400875)) (lf 9445602264933327044768) (lf 122610379350219)) (node (node (lf 118208171532435) (lf 3211553) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 136349643374616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486430125394151096454) (lf 123710025195727)) (node (node (lf 6241361941) (lf 3260747) (lf 6241361941) (lf 6241361941)) (node (lf 4362543129) (lf 123159530176596) (lf 4362543129) (lf 4362543129)) (lf 6375989319) (lf 6913024071))) (node (node (node (lf 73735) (lf 1007699) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 10200743941) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 119311441748167)) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 16644104312) (lf 1417261) (lf 1417261)) (lf 14161600707) (lf 68725987057755)) (node (node (lf 88520954929289) (lf 3195179) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840499) (lf 102266661453876) (lf 12550840499) (lf 12550840499)) (lf 7969930299079227113608) (lf 1843297)) (node (node (lf 4228128799) (lf 3539287) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 125358956118106) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192783) (lf 8121098343))) (node (node (node (lf 237585) (lf 140754200232120) (lf 237585) (lf 237585)) (node (lf 6912548903) (lf 14630469637) (lf 6912548903) (lf 6912548903)) (lf 4228341807) (lf 136904298930391)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 14228267092) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 7969822190145161576584) (lf 3424567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447603) (lf 117660227125306) (lf 103916265447603) (lf 103916265447603)) (lf 129207314768067) (lf 141302345474265)) (node (node (lf 14966579351) (lf 3539297) (lf 14966579351) (lf 14966579351)) (node (lf 94902964506261946789871642) (lf 138553766936676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 5704933443) (lf 13282196221107966115880))) (node (node (node (lf 918828892453732484) (lf 140754468831452) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 2751782949) (lf 1187847) (lf 2751782949) (lf 2751782949)) (lf 11806208974138999439392) (lf 8265118743802991411352)) (node (node (lf 117110136316053) (lf 3326229) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 16644186232) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 9298167940976811344076)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825524759) (lf 15705047104) (lf 3825524759) (lf 3825524759)) (lf 13758980293) (lf 7315693667)) (node (node (lf 106113677893785) (lf 3359091) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 8043744303020015894674) (lf 13429734148748914294828)))) (node (node (node (node (lf 1597603) (lf 16040943823) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 3473789) (lf 12013887651) (lf 12013887651)) (lf 106115557187765) (lf 990910679573102740)) (node (node (lf 401425) (lf 17248821441) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 121510733373595)) (node (node (lf 963857191810515078) (lf 3326241) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 797232803100295312) (lf 105564391079976) (lf 797232803100295312) (lf 797232803100295312)) (lf 44535120453701) (lf 15101321431)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (node (lf 8120639513) (lf 14227996756) (lf 8120639513) (lf 8120639513)) (lf 14966989007) (lf 61029808136231))) (node (node (node (lf 1122439) (lf 679987) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 12080021509) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 118211661586583)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 10201735192) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 119309428007063) (lf 3391789) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (lf 972891882211803272) (lf 1585320401457348688)) (node (node (lf 6375596059) (lf 3539291) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280857) (lf 136354072559706) (lf 136901614280857) (lf 136901614280857)) (lf 101553901283135817486237712) (lf 8121016361))) (node (node (node (lf 368669) (lf 2072701) (lf 368669) (lf 368669)) (node (lf 88859811084653856798556166) (lf 15301640197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 136903762043033)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 14630920282) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 50031738740763) (lf 3391803) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995733) (lf 126456320278586) (lf 103915996995733) (lf 103915996995733)) (lf 1053962173398212802) (lf 8302034753247350751392)) (node (node (lf 35736342749209) (lf 3457381) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559987) (lf 138553901154406) (lf 105016045559987) (lf 105016045559987)) (lf 5839151123) (lf 131407411765419))) (node (node (node (lf 385055) (lf 139104060407996) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 10201653272) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389089) (lf 9150593986187708924056)) (node (node (lf 7822230218758660702340) (lf 3277079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 98966247473176) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 9298154428528259072156)) (node (node (lf 981886983952629915) (lf 3227973) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579666500304918) (lf 116561655005256) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 14832771277) (lf 55531981545509)) (node (node (lf 8264866511433774596240) (lf 3506547) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026805) (lf 1531270608053633044) (lf 139104127639757))))) (node (node (node (node (node (lf 548883) (lf 1135037413930598572) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 121510330785989)) (node (node (lf 1695889) (lf 16040845503) (lf 1695889) (lf 1695889)) (node (lf 101716168319113) (lf 12482723847) (lf 101716168319113) (lf 101716168319113)) (lf 141300197728433) (lf 104576584825608357357961290)) (node (node (lf 5838675991) (lf 3522841) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688749) (lf 117657945423896) (lf 62125695688749) (lf 62125695688749)) (lf 127007486189767) (lf 53332690034719)) (node (node (lf 1946378261) (lf 3227975) (lf 1946378261) (lf 1946378261)) (node (lf 1396149972701069334) (lf 126457259802696) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 8707854109071898132676) (lf 15839568068))) (node (node (node (lf 303109) (lf 62129856946257) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 1105925) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 1540282755446358086)) (node (node (lf 1712273) (lf 1157563659344150720) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 15435874311) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 999920078253867162)) (node (node (lf 10330428896601853558792) (lf 3211559) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187619) (lf 123156577386536) (lf 3557187619) (lf 3557187619)) (lf 110514274869385) (lf 14967070935)) (node (node (lf 12684861589) (lf 3490133) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 125358687682646) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 15503769766))) (node (node (node (lf 40134926082057) (lf 25233924152) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 12885991488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808193998979228) (lf 999917878962077846)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 7315365933) (lf 12482723857) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 53332555767837)) (node (node (lf 119309428007061) (lf 3391797) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286613) (lf 15704948788) (lf 33538930286613) (lf 33538930286613)) (lf 129206509478091) (lf 1585320401323032608)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (node (lf 864792845361676440) (lf 15033303136) (lf 864792845361676440) (lf 864792845361676440)) (lf 8265082710607389065360) (lf 8121000009))) (node (node (node (lf 1679505) (lf 14020088513050138345532) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 1917061) (lf 783718705347707014) (lf 783718705347707014)) (lf 12819325087) (lf 119311307448473)) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 15435874321) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 123709890928845)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 109964048269376) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 6913040483)) (node (node (lf 87045020344130017658339344) (lf 3309933) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103916399583387) (lf 16912449648) (lf 103916399583387) (lf 103916399583387)) (lf 14295916739) (lf 130857655943338)))) (node (node (node (node (lf 1335429) (lf 1135037413527748780) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 3539321) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 121510599237781)) (node (node (lf 1433759) (lf 140753462083774) (lf 1433759) (lf 1433759)) (node (lf 828755251310133384) (lf 13422362631) (lf 828755251310133384) (lf 828755251310133384)) (lf 9445602264933595545776) (lf 104576584816600607743361050)) (node (node (lf 87421443301523) (lf 3277083) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446957) (lf 126454038577176) (lf 62126769446957) (lf 62126769446957)) (lf 127008023044291) (lf 52232909938719)) (node (node (lf 4093911069) (lf 3457353) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 138551887888456) (lf 3825639449) (lf 3825639449)) (lf 6376005711) (lf 129757741613220))) (node (node (node (lf 1351813) (lf 7583965233) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 1187845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 1540282755446259734)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 917511) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 1810525)) (node (node (lf 84122774184073) (lf 3375401) (lf 84122774184073) (lf 84122774184073)) (node (lf 417811) (lf 11275206696) (lf 417811) (lf 417811)) (lf 119311039013061) (lf 14967038159)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 136353804124246) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 8121016421))) (node (node (node (lf 6198790635083801870468) (lf 140754200232120) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 14228168788) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 136903762043093)) (node (node (lf 1220629) (lf 3260681) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 13422362641) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 7969714099905612644488) (lf 3522869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363446580124630417428) (lf 105565599039546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 141302345490649)) (node (node (lf 12819095707) (lf 3473761) (lf 12819095707) (lf 12819095707)) (node (lf 1531963) (lf 15705342052) (lf 1531963) (lf 1531963)) (lf 1728595) (lf 8121098281))) (node (node (node (lf 1417373) (lf 141304224653501) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 16644087928) (lf 1384489) (lf 1384489)) (lf 11806208975238779568176) (lf 136904298930329)) (node (node (lf 117110136283283) (lf 3195157) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 917521) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 139103322218653)) (node (node (lf 120409073885339) (lf 3473729) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 123158187999296) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315628109) (lf 6913024035)) (node (node (lf 106113677910169) (lf 3441009) (lf 106113677910169) (lf 106113677910169)) (lf 102816351084699) (lf 14430134419) (lf 68727060930637)))) (node (node (node (node (lf 1597575) (lf 16040943847) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 3391869) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 990910679573217428)) (node (node (lf 1187857) (lf 17249050817) (lf 1187857) (lf 1187857)) (node (lf 25841543503907) (lf 14362001415) (lf 25841543503907) (lf 25841543503907)) (lf 9445602263833815416992) (lf 122610379350171)) (node (node (lf 711652314142883974) (lf 3244321) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783085) (lf 138548666662936) (lf 106114751783085) (lf 106114751783085)) (lf 8486466157489772093574) (lf 15101321435)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (node (lf 8120705081) (lf 125358553464916) (lf 8120705081) (lf 8120705081)) (lf 7449862223) (lf 6913024039))) (node (node (node (lf 188423) (lf 1007667) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 10201636888) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 122610110881991)) (node (node (lf 3422773267) (lf 3293443) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 16912449543) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 53332555816989)) (node (node (lf 101715631349911) (lf 3244331) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 105565196386356) (lf 12148170915) (lf 12148170915)) (lf 936859236700815496) (lf 53332690051153)) (node (node (lf 6375612447) (lf 3359067) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 126458467762266) (lf 136902151184565) (lf 136902151184565)) (lf 53331750395977) (lf 7584145481))) (node (node (node (lf 368657) (lf 8389615707) (lf 368657) (lf 368657)) (node (lf 3154436131) (lf 14630821978) (lf 3154436131) (lf 3154436131)) (lf 4228341791) (lf 123709622509721)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 14362001425) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 123709890977997)) (node (node (lf 7969822190145161560200) (lf 3506487) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973740197) (lf 119859250413626) (lf 101716973740197) (lf 101716973740197)) (lf 981897982156300482) (lf 141302345474209)) (node (node (lf 14966841503) (lf 3309923) (lf 14966841503) (lf 14966841503)) (node (lf 94905178124558541550665770) (lf 15705358438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5704933395) (lf 131407546245323))) (node (node (node (lf 253969) (lf 140754468831420) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 1105937) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421881) (lf 9150593986187843240088)) (node (node (lf 117110136348821) (lf 3162391) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 16912449553) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 120409073868947) (lf 3391811) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228276247) (lf 12885819456) (lf 4228276247) (lf 4228276247)) (lf 14832738507) (lf 6778806309)) (node (node (lf 123705863938201) (lf 3391859) (lf 123705863938201) (lf 123705863938201)) (lf 846779546229620890) (lf 1744981) (lf 139104127639781)))) (node (node (node (node (lf 873787397950718084) (lf 16040943791) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 801734203301724323) (lf 3506557) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115557187757) (lf 1761367)) (node (node (lf 663569) (lf 141304224751841) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 15033171975) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 122610245066955)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (node (lf 864788446912544912) (lf 109962437656616) (lf 864788446912544912) (lf 864788446912544912)) (lf 40136939708425) (lf 123710025162911)) (node (node (lf 14832345243) (lf 3375445) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 136353669906516) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 13208364209366475784230))) (node (node (node (lf 1237127) (lf 1666398938913718322) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 12080685108) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 122609976533143)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 11274616849) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 68725718605901)) (node (node (lf 88520954912905) (lf 3457325) (lf 88520954912905) (lf 88520954912905)) (node (lf 837768498751226002) (lf 119858847760436) (lf 837768498751226002) (lf 837768498751226002)) (lf 1663051) (lf 12986944728738600452128)) (node (node (lf 6375596055) (lf 3277149) (lf 6375596055) (lf 6375596055)) (node (lf 106115288604825) (lf 138553095848026) (lf 106115288604825) (lf 106115288604825)) (lf 114912858317001) (lf 6912811049))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 15301910628) (lf 96218610196643) (lf 96218610196643)) (lf 12953575611) (lf 123709622493385)) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 15033171985) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 139103053766869)) (node (node (lf 50031738707987) (lf 3440955) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 15704997946) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 9445746397716005191840)) (node (node (lf 53330676293663) (lf 3539301) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559979) (lf 1917040) (lf 105016045559979) (lf 105016045559979)) (lf 6107586627) (lf 130857723322570))) (node (node (node (lf 647199) (lf 1153060608667254972) (lf 647199) (lf 647199)) (node (lf 101716168335525) (lf 11274616839) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744825) (lf 1794139)) (node (node (lf 7822230220957683957892) (lf 3375385) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 102264782405656) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 9298167940976408625308)) (node (node (lf 981886983818403986) (lf 3260741) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1396149973103820838) (lf 117661166649416) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 15906513101) (lf 7315693605)) (node (node (lf 8265006124671624773776) (lf 3539315) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026797) (lf 12544200348022960848916) (lf 139104127639725))))) (node (node (node (node (node (lf 548899) (lf 1067481769849749676) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 121510330785941)) (node (node (lf 1302663) (lf 17181819102) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 12483354682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728417) (lf 104575551798932480008470554)) (node (node (lf 5838659603) (lf 3162395) (lf 5838659603) (lf 5838659603)) (node (lf 35737416622121) (lf 119856968712216) (lf 35737416622121) (lf 35737416622121)) (lf 127008023060679) (lf 53332690001999)) (node (node (lf 4093878299) (lf 3260743) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 15705112648) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 15839568036))) (node (node (node (lf 565253) (lf 62129856716849) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 1089543) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 12617996332616565440534)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 15436144742) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 999920078253801626)) (node (node (lf 10330428900450345598984) (lf 3227943) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3557187603) (lf 125355600674856) (lf 3557187603) (lf 3557187603)) (lf 119311039013063) (lf 122610245099679)) (node (node (lf 14832345237) (lf 3539285) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 126458199326806) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 130857387475110))) (node (node (node (lf 79790579942186610048679940) (lf 141303956054201) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 13422362629) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 999917328870719638)) (node (node (lf 12013756563) (lf 3178761) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 12483436602) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97926681079912863791333380) (lf 68725987057741)) (node (node (lf 101715631349897) (lf 3424565) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638464533) (lf 12080513076) (lf 31339638464533) (lf 31339638464533)) (lf 120410282221763) (lf 123710025212121)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (node (lf 1116998273120764072) (lf 136354475212896) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 941365585509941392) (lf 8120999977))) (node (node (node (lf 1286277) (lf 14020088513050138345532) (lf 1286277) (lf 1286277)) (node (lf 1035920284480454790) (lf 917509) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 864796144299262110) (lf 136903762026649)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 15436226662) (lf 3154468903) (lf 3154468903)) (lf 8412670172896167501956) (lf 139103322218709)) (node (node (lf 120407194837147) (lf 3375425) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 116561118134336) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315529805) (lf 6778806339)) (node (node (lf 87046200935750735069642768) (lf 3342701) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911276715) (lf 138555109113976) (lf 105015911276715) (lf 105015911276715)) (lf 14295916691) (lf 1941613)))) (node (node (node (node (lf 1597573) (lf 1957999) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 119311307415701)) (node (node (lf 1695903) (lf 15973728446) (lf 1695903) (lf 1695903)) (node (lf 828759099802173576) (lf 13422878792) (lf 828759099802173576) (lf 828759099802173576)) (lf 9445602264933595545760) (lf 104576584825607806998102042)) (node (node (lf 118207768879251) (lf 3408159) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 15704719384) (lf 62126769446953) (lf 62126769446953)) (lf 127008023109831) (lf 12913153249393756454942)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 117661971955796) (lf 8120639541) (lf 8120639541)) (lf 5302214727) (lf 1892455))) (node (node (node (lf 1613957) (lf 13577312605488510795824) (lf 1613957) (lf 1613957)) (node (lf 95119098552483) (lf 1089553) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 12617996332616565440534)) (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 1106032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161584323) (lf 53332555817045)) (node (node (lf 101715094462613) (lf 3408169) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 136350717116456) (lf 3959840803) (lf 3959840803)) (lf 119310502109321) (lf 14967038111)) (node (node (lf 2214846491) (lf 3473751) (lf 2214846491) (lf 2214846491)) (node (lf 66524279021593) (lf 138552827412566) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412365) (lf 6913040457))) (node (node (node (lf 7379382255801213173892) (lf 16711876792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782947) (lf 14362001413) (lf 2751782947) (lf 2751782947)) (lf 4362592303) (lf 119311441764505)) (node (node (lf 29138736029715) (lf 3326217) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 13422960712) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161576596) (lf 3359031) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464594523139899412) (lf 109963645616186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 141302345490641)) (node (node (lf 14966579355) (lf 3490145) (lf 14966579355) (lf 14966579355)) (node (lf 34638710399003) (lf 15301738596) (lf 34638710399003) (lf 34638710399003)) (lf 5839167571) (lf 7583899689))) (node (node (node (lf 1679517) (lf 141304224522429) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 16912449541) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779568160) (lf 136903761928345)) (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 1187952) (lf 11879702695) (lf 11879702695)) (lf 56630687899719) (lf 139103053717709)) (node (node (lf 102815008776339) (lf 3506497) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 125357211287616) (lf 846777897163456660) (lf 846777897163456660)) (lf 100344827939109294114947140) (lf 13060754226330580041762)) (node (node (lf 123705863954585) (lf 3457393) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221098) (lf 14698569923) (lf 68727060930605)))) (node (node (node (node (lf 1335443) (lf 131407411994831) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 972894631594852500)) (node (node (lf 139273) (lf 17249018081) (lf 139273) (lf 139273)) (node (lf 32438747504683) (lf 14362402902) (lf 32438747504683) (lf 32438747504683)) (lf 1597507) (lf 121510733439179)) (node (node (lf 963853893275631750) (lf 3277089) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106114751783081) (lf 98967321215016) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489704943750) (lf 123710025195679)) (node (node (lf 10805813403) (lf 3391821) (lf 10805813403) (lf 10805813403)) (node (lf 3825541145) (lf 126458065109076) (lf 3825541145) (lf 3825541145)) (lf 14027448523) (lf 6912794663))) (node (node (node (lf 319495) (lf 811091) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 11274616837) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 122609976631495)) (node (node (lf 82814444134824463330082835) (lf 3326211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 16912539772) (lf 3020251173) (lf 3020251173)) (lf 945866985711370435) (lf 51133398294605)) (node (node (lf 119307817394327) (lf 3260715) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (lf 972888033719779464) (lf 53332690051105)) (node (node (lf 2080595991) (lf 3391835) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 15705260122) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192781) (lf 7584145449))) (node (node (node (lf 630801) (lf 8389615675) (lf 630801) (lf 630801)) (node (lf 6912532515) (lf 15033171973) (lf 6912532515) (lf 6912532515)) (lf 11732417495893935505438) (lf 136903762043081)) (node (node (lf 46731190542357) (lf 3260685) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 14362484822) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 1269787) (lf 3522871) (lf 1269787) (lf 1269787)) (node (lf 101716973740181) (lf 123157785346106) (lf 101716973740181) (lf 101716973740181)) (lf 1053955576194228418) (lf 141302345441441)) (node (node (lf 8191210140627843104918) (lf 3342691) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665754) (lf 15435956326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107619411) (lf 131407546245291))) (node (node (node (lf 385041) (lf 140754468700348) (lf 385041) (lf 385041)) (node (lf 3288670247) (lf 1187975) (lf 3288670247) (lf 3288670247)) (lf 106115691421857) (lf 9150562459341049888920)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 16912621692) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 9298167940976811344028)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3422871575) (lf 136352327729216) (lf 3422871575) (lf 3422871575)) (lf 15906480331) (lf 59930162520133)) (node (node (lf 123708011454617) (lf 3424627) (lf 123708011454617) (lf 123708011454617)) (lf 855786745484361882) (lf 1531274456545771588) (lf 130307900350669)))) (node (node (node (node (lf 1089541) (lf 16040911055) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 52232641470535)) (node (node (lf 1187977) (lf 141304224751809) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 15033491552) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 122610245066907)) (node (node (lf 18143619768341) (lf 3227941) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (lf 12101424440460528091144) (lf 15101321423)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 138552693194836) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 131407143297191))) (node (node (node (lf 1368199) (lf 1728691) (lf 1368199) (lf 1368199)) (node (lf 125906229469349) (lf 12482723845) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 999917878962176198)) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 11275477032) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 68725718605853)) (node (node (lf 119307817394325) (lf 3178801) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (lf 50033081294923) (lf 1585320401457348640)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184553) (lf 125359358771296) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573325) (lf 8121098341))) (node (node (node (lf 9887797121271134814212) (lf 1711436586065690716) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 15435874309) (lf 127004935774371) (lf 127004935774371)) (lf 12953575599) (lf 136904298930389)) (node (node (lf 83418980732527781374738436) (lf 3211535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 15033573472) (lf 1433647) (lf 1433647)) (lf 7822338331541218279556) (lf 121510733455517)) (node (node (lf 10404224882845128286226) (lf 3522875) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 12483166266) (lf 103916265447589) (lf 103916265447589)) (lf 5436448843) (lf 9445746397716005126304)) (node (node (lf 35736342732825) (lf 3424615) (lf 35736342732825) (lf 35736342732825)) (node (lf 105016045559963) (lf 16644915320) (lf 105016045559963) (lf 105016045559963)) (lf 6107586579) (lf 130857723322538))) (node (node (node (lf 9961593105864873607174) (lf 17248936159) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 11275395112) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 52233044189211)) (node (node (lf 1237015) (lf 3408153) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 105563317338136) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 1826911)) (node (node (lf 981886983952621714) (lf 3342661) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1396149973103820822) (lf 119860189937736) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14832738501) (lf 6778560549)) (node (node (lf 8265006124671624741008) (lf 3252619) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311931) (lf 1531274456545656852) (lf 139104127590605))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x280c45d8945181621ec1fc8c47084e155459f85730712322e1a48c89843e1e2a605cadf153e30e41548c5d0126119462787db11a631ac5e48c09111220cc5d18c0b17261fac5df87d90d5a321a62ecc6b1792234c5c98c39189e30245d187eb177e1f64151883315be29642a28073085621ec3568c5d190f17dc63ac4b90f0930263ed82a905562b7c54f8a59181224ec049859f0a9e1684323801d18e7030c420493b88ca1cbc44748d398d62f246278c3905462b7c52c88d30aea1bc403948d398d62f2461c8c4f0fb20aac54f8a5910f6311c1f0801d10f3179c42047eb95be2a7c61c82a9189e0a8c52c8c6b17921fac21580730a8a024c0d685750aba0aac623801d014e109c59f842116da0f741fc87db106a20cc56e8a9d14ae21e444788910dfe2f1c1c48bfb1402280c50288c5117622f44d4894512d618941a5834901b60364112822b00be234446988a9115a229c46e89130012079c278846f089e01fa3f5cc6b179230e462787d910f631ac5e48c39189e1f6c1548adf153e1fac23280930b42221c4488c7317891fae61c8c4f18d62f241518adf14b215d4039819d0dc62ec40c08c5d0d5a1f6c29e82a9052620cc1e68a9f15ba295c44483f1111e225444883330dfe16845b68bc7178a2cfc04985f90bee2fec0d680d3098a280450188c5117626d449d868702be241c45488d100be1fac205822b061a0b1a635cc4f18720aa415582a315be2a7c52c88551762154c2a8854b18ae0074049807318d605d419d846518df06a41f84c5d9872313c3ed82a915be2a7c6058889110e119462e4c0b933e22ec5018c0b11222f1a635cc4f18720aa41558adf153e296442a8bb10aa631a400e8c6182ea1a9243ccc39189e1f6c3ec82a918c22f2443c83dd1111318656f8a9f10aa2ec4634888698bb16840494c4f98720aa41558adf153e29646308c6b107e315c5d88855179231743ee87f5178a313c1f88465012621545e48bbf18ea2efc44385a518dd3216082837e990720cc640c4c30bed31fe129837c98fb2c2463dc10518f3036463bc6290bf2318e63189a898df1eac3d08bc0989f296454f8c39055631ac62b8bb110aa2f2462e87dd178a1fd45df8adf185a31840648165189e31ca62eca59153e30e41558c6b18ae2ec442a8bc918c23172636c5830fb931ae61c8c6b07da2102635cc6f1872318463586ab176221545e48c6d18ee21ac4434c778fba31be61c8c6118d61aac5d88855179231763eb8815178a2f0462e887498db31b443d87d7111d31ae6308c39055231ac5d88855179231c46378c77110621da63bcc39055231ac5d888551792318463887dd178a1fd45df888918eb2244639c7bf178d31c63eb887f10e931be3ee886b111231b61f3884098d72b7c54f8c6898c330e415482ab15be2a7c52c83e518c22f2442a8bb118ae1aac634c72b0e52024a630cc3905462b7c52c842b18a631840394c67917625141a54c618fba20545e28bc118ba21cc2bf8c6098cb034c2fc4c63918a2672630c7ab0f0a2efa62fc8c51352189262ec8910f662f1a618c009045630c262bc5f10bde0072625c6e100e530e661c8adf153e296462b8c410fca31741fa83f306720cec625801c98bb2a7c56f8c5718821f943ef8c3914b2314c6238bc910aa2ec42a8809308c630fc1fb4c5798722b7c54f8a5908ca0fcc1fb883f06720cec00e8c470fc6314c5e4885517621cac3554c53885630b2623cadf14b2154c2a48bb110aa2f24215842900e530fe19c833b003930e656f8a9f14b230fc0cd8c3902e63104621c7df0fca0b6c2bb8072987330fc0cd8adf14b22ec46218855187130fe56f8a59188e05d419d816917620fbc42a8c3f179230b43ef4c4795be2a7c52c8c4702e6314c00e833907de30fc3f285511891311e62b8179033a2ec442a8bc9188e2f1c43d87f518b72f1462cc7bf177d315e5d888551792311c5e38a5915be059461687df102a31565e28c518f662f02623ca59153e314419c83e9003a314c5d88c4f10aa073c6238bc898a72b7c54f81730aa631043f24c5194b22a7c56f83ef039a30fc3ef87e50aee312c00e8c4f02da1544039809305b20bec10e4c4f976205e442a819d17923136448887698972b7c54f854f1893118c0494c3f839a2b7c54f82ff187d310e5d8885517921f8c56f8a5907be066c21480730a8a310c0e787df102a2f145e087b3178e311e448888a988b087c10e4c4395be2a7c049881d0fbd310640e8c3f9036024a61ec8df1877017c45688d2987330b45e44c37914e002261ac5530fc530ce0048c3180be229c50788d0985f28844a74c2d8ffa1fec0394c2b8aa21ca43514c298666106c1f84c278fd2309620788609847141c31f4c2189862e0260fc54d096d307612b82591837002403f88ab1422237a60cc8ad182f237c03f4c1590be304e45e8a18982312b43ee4c0f908a1ecc606c39516e9302e44a889317f62db2604c5eb0bda0072603c25f0f49301626a8616980720fc2f285e701e60074600c23106d52ffe079861697fb2dc43d98b7497f70e544224bf9847e1e225fbcb430f662d1a5f9cbf317e12fd65cb87b317352fce5f98399072a08fc58d4bf3870e0d9c5f8c38f072a2cd25f7cbeb17db2f445ec87ab17c52fae5f58bcb0f662f3a5f5c7ad0f7e2f5a5f4c02b017606640bb808100e5) (ReplayFast.packedGroup 6 0x24264a789079442259a46fc8bd140922b6507890680b32814503896a80030e4c0f4811d01fe008c010812911fa23fc48188c5117623044a7899f141624b4000884514d6111c1be8a2d144a009c011883b065217ec51f8a4b18921cb464c4001888e240445e896b036e34c45378447145a289402c8a2b0002288c237847107fe0b8c51f815f121222b446f807f0b0e3122698c9031182282c48088bd12d623fc45d899f004e008c6a2884514d621243268a4b0bfe11bc687c6ad07f221da496c9031182282c48088bd139625ac47f88bb128a055c4968a6f1a62240445e896b11fe22ec4a28a2d144a00940118d4b06a228ec2378449147e0ccc444888b07ee0be46874d3188d206dc0ab80ff145a01645158025004600045118d4b08de0d442278449147628fc0af833312120fc4456842511be01fc4228a6b112e299c52b82010b6634c43a1870314a5352e1fc840f07fe28ec51f8d4986660fc2496cd451259351e5088908925b28b4512888911161cbc4964d459122350e4228a6a83d304140f44d418cc6213a69fc42707e134f61b2878a9a77009c0118d1e9a7308fc3c34d3789ba01ca68fc5cf0bf531062fd8a4a98330ffc431492d9882298a1e7c83d128628844f941e983b2055c07f8a4f03d224b422383cf1a3e290a1e7c92d149e04840db80ff18320f3c5354d358e4634ce2a886aa9a3f34c4529885910aa28fc5378a63084222541f9888b18e2222267ec4d10c25330e516801f112a21dc43a86ef0de232a6400807283d324b452781e9079e290c2238cc30242055c07f83751951336e36185fe995307640128023113234c45298ceb146e32a451d834d129623044d28cad1a3d32a644c8ca9076a2134497864d1176292c4cf8cac99a3291c6668a5a98530efc42543cf99b6293a0f4c92d149e04845358c2914d606dc07f83751a3229ac012802319fa29ac52181d9076207a422381571a62294c1e783b11a56123c2188cd0985304840db80ff18310f3e1e78c29147d34c65168a250bd21c9435286ab0c8e075c44784b10aea167c62085569a5f280c696ca17142934ae44a8cd1908a29bc50186b31176285443141e99486111c0ec8157145a289402c8a2b0002288c52b81e9122222a446e890702be114c03f871b1136161c0eb8493062e024a60cc1d9004a008c0f1846b14ae211450188bb128a0d4451d815700b228ac0008a230892113c51f815f066633444848587183134a63298d0991462122496ca4f1a1229ac661812102ae03fc4964d278c9a213a656c027004632b268fca4b195f1934424492d995e28dc68f8a3b145a28940138023195224b449788c51176253c4cf837d10760ca42fd8a3f1496326466a872d14ae31240f18c29148532a6012802104f232a45218d259132348e1da884a9a43195c4244caf9a3e32bc51d4d1f804a008c190834d06fa34766178942995f0ee466e884b0ca622646574d1b88ba30a2684ca4f1986048407f8d091a3328dc68ac7cd14cd344e39386469a13009c0118d11063e20ec1908329147628fc68a8a5f1a26290c1d8841b1a12289400f836706d208fc11880ed14b6007428687c51a2f32ac5234d159a26290c1d8841b0f5a296c11f83669a27078c52b8845004e008c50188bb133e17ec66a8a4a9a230df4682cd05129d343e396872f0125330e0828cc299bf178c66f4d0d99f20d22682c8c51402211266fc6d30d492536461894c9987293c6618a3702ae03fc6828a6b049a343452f811d144a28b400f8ca5009e076466d8a43077e0a3c18b8cde9a1b336c52183bf109e195c53387b5148d342e392888a9a13292c2fd8d0799ee267a682c24d19fe297c3d285071a07291c680c7cb14cd33fe3d98a6699fb28ec67dc34d19f3251467bc8bb19eb280c4224cf3886601ca678ca03142e25141a64cef8bf633b646089a499d70efc674c8991095339e1a68ce5934a338e4e8894a99c3285c4cf4cdf945a2894427884b0f4a11fc287863503ae024a66ec3b9109d336e0f18a5719b3194c66bc897109133562f0864919a71c6c3204cd1945a289438d8c4907ee075c44782f90125333e1d8823f05113336512801f047e0d9c19b83350f12133c00e4ccb8e4a191a459c8b302c133263598862998f22a44988298998704146614cc58cbe2122493c9ff124d330e527824d04a6297c6528a470f9e299a65accb5109525664628958998322544394cbf864632f60128023069932ee5238cb98a0e32aa65bc4db0a7532d61da834d147532ce3fa88749963198c4244caf9486078c52b498593fe2612656c5d10bf532ae2f0864b0c8530e661c8944926f10c424a48b3921a22cc49b829899530c3c5334ca7912a10c443a4ca58a0e1e92651c323080a0d22650c57f00e5327e0d486f90aea160c3f14c9d912e19b44264c9b885a01ca634c57518d132662f0864d0c81325e3c487870b02137a648c5a71921325641085a70125324e15587e499230bfc04947eb8fd62f0a647c2a507ed32363148c6b820a2c22634c57710e5317641f83e30d49313e14d83f2989311946244c478bee13a425c84b69873285c5014c0b8212041c60e4c099612036459f49e193e22782469c0cd0bf11fae56f8a9f18720aa462e809308ca31ac5e488d31726313c6048ba30fd62efc3ed87d9106a223c4448c69112a22445b68bc717f6)) (q (ReplayFast.packedGroup 6 0x262e3338c40925f29ac42783711066009c0118001146629ac3338a4b0bf6267c45d898b0cb6293c3368a570cde291c010889114de299c6aa85b90c46147a13cca6b06e222645218835000228cc012802307760f0c51d8279146d0dc6535892f1a1624bc5358d171ada0e1c0008a331a86293c42786670cda292c52b8d71081e0dc26a1c001120628ca68bca3b125e0e1c53580011466213c32d8d51149d24be535892f1a2e28ec0008a331a86293c012802306420d344a588c1134a21243338d5a9a8700045198cfb8cb621224a2c7e7105d24be5358d431ada345c51d8001146624bc3338a4b1aca35c2497c84f1a2e28ec0008a33004a008c1e083c3148628dc1908279869a251445d892f12d200940108a67061e09e41bc889119f611b26b2c40f0d8600940118d649aff281c4d64d7d98c618926baca2113513556333866f1496291c69d86c30b7226841b9873a9a2f000451983bb1096345c6a8c00114660eec0138021193a224452b8a6f14ce213c333866f1496291c69d86c30b72267c45d898b1392147c311873a9a2f293c0008a3319870eec481c65b109d00060828000917f178c4204001800229ac1cd88bf01fe00045358845149e240c52188351066009c0128023140622ec4a2899f069a17ec51d8a4b1a2e1eec3d68a3714b60ec411f8d7b147e215c6618a6e9a570ccc4204cd182ea032a481c8451066009c01180211406282c45d88c1133e240c2fd81291496078c66a8a56917f334445f4cfb881e29ba668c00114d60e9c65dc02500460c8467d49498f761f4465d48bf81fe00045358a3b1a5635fc521839b117e29bc21888770d5a33440138023108a280c45d899f1a2e2522668c43119a122fe1cd8a4f004600846a8812903b235f452b884519aa292c38d8027004600845018a09117622fc4cf898d1aea35526bec39b108a280c45d899f19b6292c67f8d17949e297c53387cb1afa345a668c7bb19a228da6bfc39b149e009c0118021108a280c5048a0b117622fc460899f131a240c09481d903c6295c38d8cd51aaa292c6bac6510bf617fc52385cd0d5a191c3af84e90b5a147a695ca4f1aea290c695889514dd32ee65d8a5e9a57290c0008a6b073628ec07f8a2d144a008c01088451406282c45d88c1133e240c09481d91136295c5338cdb149617843e58a470c9632ac28186410a0e220c392872f14be294c04987bb1a5628dc1fc83b1062e122a6bec5070f96291a66dc0270046336a6bdc33308360d9a668c3b119a135de3dd8a5f0fa2141c5234d75800203fc535839b149e008c010884514162304481812903c6295c6ba86511a05239e4e288b980fe22e44734d758042008c535839b108a282c46089030252078c52b8a031176267c5278d5599aa35545254001820a00026b7c40507ad35862dc874293b7175c3808688929317fc525400181fe293c0008d6113b6252452b86531091354e2f48d529293276c4198027004600846b7864d149617ec4cf88bb11fe04a40f18949148535be42489db906a20cc44c8a4313b6350e44b8a5693b7289401380250046008400f81e3025223fc48088bb117a25144cf89cb069a17ec51d8a4b0bc2193464c86430dfe1cfc35686130c2a12ac076801d02430cd44204001949e000409089db1a170e1c42549db93b6194c326865714ae292c5238d0b0726290a685c0270046227c5378a670d86350a1bac3750bfd32d64cf8a171391276e1c3884e8003293c0008027004600846b78d770ca6193452b8a4b1aea111c4a48a4303c6342c0944949996a28b401380250046007c2ff86ad0d8629bc43b887307f210c421a84330fce28ec03983510ffe17ec4a48a5b106e22fc4ed87809af320ec2fd4d758c9a292c3298a571aea290c01380231af217fc65ac9a51182252c4258cb5076a0c8451d4d79804a008c35686c314de21dc1fc8431084228ec51f83510646251c1eb88bd12b9342e47f88bb133e17fc3578d0b14a535de6b788489aeb009c011802103c604a447f8901117622f44cf896b0bfe11bc35686c307f221dc5374d738956144a6b8c89114dd35be6b68a4f01fe009c0118021112e224452b8a6f03c604a447f8901117622f44cf89cb1ade326466d8a4a9adf1bfc392873f0d66294a6b6c8991485355601380231aa935ae213887a9ad305d41fb4d67886221da6b2c3511ac7304c4314d61870e0e4c6748a42800304140004d5f89b61e12609cc13128d0dc636183711a75357660989a09ab734ec5254d598e5a355e40f88869a9f141c3d04cd18f721eb46684d4585f6024a6a1c5ff0b720dd64d0874506e722f44e54371934a218c4608a1c83d30ddc4b4400183d2008c010800114860dcc1b883751a8a353c6a14d519206230450588449a9f290c0118021025223fc45d89451969352e1da884c9a8b008c0108d4e9a8735145354377942e25121b9c1e9004600846a58d5106e60ddc09488ff120622ec4608945141632d46a14cc38862330a65ac025004632d26aac5fb195a17345298d538e2219026a8cd4b03d2055c6a883870736212c5354d518046008409488fd118a253c1be8321065228ec68d8a3e9a9f04a448188c1141622646a14d4d877e213a6a5c1e90046008444c8a6b073635164228d318252282c624c9d1120500060008a4e9457136c3c44a238a0e1912496c4d70c25) (ReplayFast.packedGroup 6 0x27c426849502a62bcc5658abb075a3864717cd071c05386606680d906d22b0a6d7c69100ca018437a87470df6224c70b883f15a62b5c2e786ff0d5a21c470c8abb1b5e21347148af3135223144ce85f7097236dc713c78515c536be0428daf07f2020c0318e271586109c1568e2d8fc62baa713c0d91c0633947134e2b8102018406481789c5304143144e27870e3896190834a9c4714e45674e1995a6028404f808114ee386470f8e229c332b5c050809f010229dc71185cf0142027c0668e0306c226740a988c501fe3862711c14d1c43031408d4e1f80c228c405f80fc9c3b267470dc105118a38664d486289c1b38341a54e178036005c348806500c21bd438d85f29c2b02140418063111221d43ef83dd055a086c6d787dc9c27109c2334e118e2a1d7a707c5cf0bed38366ba89429c1717c40bb4e0989d214d2703c3f910f538161dc884a9c07173c2fc4e018dae21da6ffc1e31ac137f62ab86aa9187230c4b84dfb8aae1aa26fcc5cf0d8617e46ae88669bef041455d4df586520dfa6f9c387108937c635686189bdf09bc2364ded863e37ae0828de988920dfa6f3c5d30baa30ca6f2c335066e00726f1c06114620d9c1b7833701f137864a78a2111f9377e066836a9bbb29cc516809501a2035c619451d8c5614740924ddb80122494455ca11115537660f18472987b30f403f4dd789d218aa6eac1050c55374e16082bb08e5374608283809b9f0c841bf4dcd83ba11442384dcb87720a4268fc0d91a3d37261fd846e9b8f0e8419183fb0691371635785f691a3234402f4dc38dfe1d7a60acc151409370622e84909b7f195c3378ad7157636f62e78dbb81b217e261bc4e9097214d2454c8a9186d36e627786249b6f1efc5774db5943a33b42fc4db3881e218a6d8c0d9069534d62f48d349b5f210425a8d9b0d2e21ca6d6ca0f131d10fe256857309c910f621f806d087936ae2f186a49b53030c08a4cf3886a33ca6d3c57d0af21e126d2c2630f49368e13187a29b432f443e08bef0a0e2e2a6cecd9d1b3f1bac3ff88729b3b32a443988750dda33ca6cdcc690aa93666443888b08c232426cbc57f09bd36565df86531749364e6c98b810ca62df26c9c6570cd22e8a6c8c57f09c935de6bb8d8f9b1e2c743e18b829b1f1f3c3e08b269b1b02840528ad715be194c3b04d039a0629fc5968b1d01261ed440f8b289a0736343e787bd155e340c5eb4d8d951e2e2404987b7103e2e126bbcd77179d36166c087ff100236126c5c02d005e29246c4c7c91b0f1e2452e4d85989601cc6c1c43510ed360643988750866312a6bbcb890f922cb26b8cd71170a1f245944d718f5e1ec458e4c4b8dc6312a6b2c3bd03ee054a6a8c43106d1345628287a09a07207c049437186e228dc68a82789a031124237437186e23402601c4cf0f111d461d0884486e30dc451d8279071e0dc451d8cbb04f10dc60008a33180619945258751149e0edc025837104f2340c5218d7103e635446b24d71800228cc1db804b04f203fc0a580ef1aa212541b282909aa328b400f831914ce01cc3df8d5109b2296a601cc03000228cc07f804b076e05440798a4b02a6067c3a88a4f04f228b400f85390a6e15e46818073148608ec6b6c3190521300e3a88a4f04f2000451980ff00960edc0a880f3149634ec4ce88c51352173c0a9837109d218946018a431a0734ec4cf8cff917633365018bfa98071bfc5168a2503da221c648888a929322ec4e4873e8ea31d440008a3301fe012c32c8a2d129214e429b86450af2166c2e4494984f2141c67f8a5e8ea3000451980ff00960edc32c815101ca054c0f789490a721d443224949945a289400f850309fe024c00e823104ba0a321b8c27906e2252413c8371180609e4681827906e20e1c1ca8a43000228cc0258ccd1acb0a4411f8d64999b12146668d6594ce1efc52d4d518f7e2fe452d498d93e22632601c38f147525261cc8a3686e309e41b88cbb14751d2e3f3878486e309e40008a33004e008c601883306e2211450188bb133e17ec6a84371980620cc13c8001146603fc0138023108a280c50288bb117a267c4e585fb149603cc1b88a4f129205440a78d651a0609e40008a3309b6012c52d87c7146d0dc66018833004e008c13c8845140622ec4cf85fb1496281445e89cb000228cc3a583b706e228da6b2c1d90c2e186c2f186ad0eaa294c52b8d558e021cfa68cc4e90f51300e6018279000228cc68c8845140622ec4cf8d3b1aa3292c3328d029a871e8c224824d06f934660008a33149e1964680ca471a0209e2601c94904f2000451980ff145a289400f88451406281445d88bd133e28544e58d431a76292c0798151029e34640288c030c2e1854356857f034601cc11d836f07f210dc4318a6e9a3325240008a3301fe09e44228a031176267c50288bd1396350c69d8a4b01e605440258d189a8703fc0138023149e1d2c52585fb195a173452987250c811d2e0008a3301fe03cc2f0814f0c2a19040ec86ad0e961bfc39f8a5693170b5c039494984f2000451983b71a3124be12687a286e309e407f80270046252452585fb1aee1734321427994d609e41c3884b04f20e1c497427986e229ac0008a3304f2262a68bc3bb1099262e41a8833004e00940118c4114760d344a588c1109226944c54c418776212a13cc279125d))) (q (q (ReplayFast.packedGroup 6 0xdfa139cbeb15ae396c57988991ce6028c050806300c2124c2488387076a0efc1e083f908862b0c55f8abb064204147338a131432231445e894f128e0e0413983489d071f9c3c34e6787f21a447398af70d5a218c43488550fce2bac56d8693117e0f843f14e5b97d62b5c7398af71cce2b2c72d8abb1c6a280446289a9129e281445e8a190dfe1ab405180a11c520e6c08288331076175c431885f06fe2b6c1fc87e7088e1a4c7414e858146028424588830929396e72d8e6715962bbc34880a1013e03cc1d981550cca39c272dcac31cb6399c56586ad1ce62bdc6df8a03117628547408ac708ba1a4405180a10da61d2456d849110aa388272dce6715961ab47398af7158636fc50188bb142a3a04563845d140223144d48beb15de028c050808501021cc43e58693159e396c419885f10c61f9c1fc8e8395d6124443f87dc9cb72fac56b86910dfe0294050809f0c52189471480ff09d22aec3328e5b02993a0642b840510c539ee1c78ac29ccf399c67fccff1429399e7398af70d221ab4042806518322b1c733885f1b66218c3f38ac307f22bac19988bf1cf61f7473fc5551cfb17944204e7b866622144208e2b1a91399e3568e7315ee30645638aef0d221bfc050809f00c628c442a8adb0e2a178c34a8adf0f960dcc5678abb0cca399c43483f9081e2b0c079833302aa185c1b683f5076e136c10982449ccf1994052809f0fd2399a60cc857183130de3f38c369cf335d44e34e77906a0df267bccf7142939d63f28aea9ce72fac348808501021b7437387309ce31f2c5674e6f95de1efc57180a5013e39b657787cb196e2b3a735c863045239a650f894d0691399e29d84db15c5399607981549cc721145794e61881e397e39f88631cbb34b44e44e5b8c2214ca5f5c6910e362bbc03080650e4a1be472c8af30f962b3c38d869100c2019439286f91cb22bcc052809f0c9614ec29c84db0a0e2faa72cc891195d395e19083488d23019403086910e361c9437a4d178cb6345a72ac23f0521394e5718e518fea1e12727c7ab15c539362838ae69c971ecc5734e49814a027c723c5070cae14e2722c657109d390e06c834c9c8316e439d4e2f918a27cc190883c9c47281c4a949df940e277a6dfc38f108931de06c8c479a0e17e261bc7dd15d5267e1d688448d23019403086910dfa1c5437d46918102021463b87310d262b4c56b8e2f0d221bfc3568a771462388c6df8af30ce219d47208c37066e007408d899f108a028c050809f070e0e540a58acb06b6225424a499f8b9e280450188c5117626a44cf8c470c4930de5798ac3071e1bfc3568c369c8331dc7178ad315e619c456b86ff0d5a0cd4561838f186f21142e780a5013e280450188c5117626a44cf8625186e17da6dfc6ad1b7e38fe448884a9c7b13bc2dc8625135223144e3873a9b7f36fc33783c3159e2afc71dc7cf15dd37b60318a31042a090a6dfc38715a62b5c2e78abb0ce636fc5618333076a2b1c5658e291c7237b26dfc5cf1c3a36fa71cc9b113a22552711c6911081386e4d58a1713e925264a4899e98c7173c27784c30c4a318c2fb4e198f562bba63bcad315ae173c37f86ad0142027c3a38c771c32386c5798acb1c4621145008a03118a22ec4d4899f1c0603340a68e379c522aea711c0a1013e0e1c1d681531575386e5698ad71c322bcc63b86ff0d5a388c55d8e1b1c6b0e6c4224e1b8b9e386a717cad315ae38645798c770b9e1bfc3568adf1c5e2b2c7118abb1c670e6c70d88449c47173c05280a1013e054c0a683bd019a2afc701899d118a26a431284e90fa2388a717c0a1013e0dcc55d8153029a0e1c0668e2e86e70eb40f188450e7e0dcc5024e2187f2218a70cce190e922122460c8c1134a380a6becd7d1c05386603280610dfa385e44888489be704140f186291b5f26a446289c70e7d31ee2e78c7a98f3078c39f4c7795a61bfc356808114ee01940308c790dfa31dc57988911b5e388408c4c7795ae03fc2e780a50142027c63b8629019a26a470c88c51586267450080d90bee1d4455d84b9159605541de8e1698f303fc5698ad70b9e1bfc35680a1013e36bc5618c7915e618a463b89a9019a03644628abb140237cc0aa4c7995a61ab437f87491b5e2b0c07f8ad70b9e388463c8aba9c432b0c07f8ad315ae173c050809f010229dc08d8321002e02e406080c302aa0e1c1e183c1157e2b2c7108955118226c43144e218106018c1c0837f04a6111c2248ae7158e22241fb8815055d36be050809f010229dc6d78e1915e604641dd81549c3303fc56b85cf014a028404f808114ee18a44d488c5133a17dc25c811902aa0edc70bcabf0fa214ec5674daf81fe2b5c0668c778b9e31da348cad70d5a020453b806500c21a4437d86f51c2e224c3a38e2b1b5e388470c4e1f9aea280270ccad3107e386405280a1013e29dc5188e331576053405f8e1f003a345c1db84b3095e2bcc55f85330fa22b3a719cad3107e38642e786ff0146028471a8e03019a0364561836d1c6612441f88acb1c6e2b1a70dce1b140138de1c38e29136204142248329118225541bf4e33870e21d441f86ff0106018c2238e33136223044aa810506fe38dc19482af07ea2b1a71bc06314621fd45778ae3048a0ee43df8af29c6b267446289a90dfe38ce5698e318b9e38a270cc0a30142) (ReplayFast.packedGroup 6 0x2402732c7c11c4d254e4a98e4b15e62b5c03080650c9a194c37e495395ee2b5c7258af319c617a413986ad0c8203fc7328ac31dca3b9c56388571d02286450389531dd6111c224888b11322b2a775c3211dba0dfc56583871dd322644264ee799c609cc56b85e90c7e28c453b8c3f09621aac348c3e90d213b966718ee315ad3b7e1e2884e9ccb338c76f8e4b15e609cc56b85e90c82020453b8e651b522102736c88f110e22647364ee38bd22102770c46f12120dfa76fc2731c962bcc05280a100c2019437e88970ec13b761908db307123b5a76dc83b0bf1231632588c4986f111c61b4ed9831a1cfa76bca191c460dfa725ce4b15ad255e4b989569d1b21043ee87df0aa6086c7464e4b9c962bba738c7ad0f722b8c567864b1d6139b645d84669c97338c2f48e4b108209cc67185e90c8e39b40408a771b521964738469184e61a444454ed5847e0a1a725ce4b0a0e39c2769c08100c23b4606381769d9f03642ff4ecd8032143408a86469d97130c2ff4ec9946229dc6f288409d8f0ef42454ec581820fc2761c5b91d83078c3a24e6d8f9639345674ce39cda2b8c6718db79b6e2bca75fc0a5013e29dc04285390a76133428b4eb9867a2102671ceb919c6212275ec38708de11b40f1830f15760f0c55f497192e225cc4e9873e9d73224475c4ebb8f562b9a75cc273014a338c050806100ca1be43b0889715e639b445f4eb7935a286275ac14d15753ace6d98aca9d5b097c3d14e6d99c609cc05280a100c2019473686f90df63ab43b04eb18f723ac2756c8971d5926b650389ad0c493ab65778ead15e53ac665b8ace9d5f175c6dc4e4d814a027c3d98e4d0a713ab665b8e709d5708fc5614cb7814a027c65b4ea989d21892753c9f113dd3a9625687849cdb338c7368ea39c2e2bca746cc3f055939b66718273014a028404f806100ca3a3443587611cda1bd274fc21f0f0d3a363c28ce300ca018405080a504e63a3437a84db1d1d3a3644987609c57175c3808e3c9c330cdc4204d8d8bc218fa671c2731d1a1ccc3a98e1915ae36343288e96934b2694671834a9c333a343a982731c562b8c4438e891c322b9a74ac7f515d538ae7468e9515e619b455d806500c2197c37d8ad30ea609cc356888b088e38ac49b8ac31d370e3474f4937814602841da89369c573a343a9806500c23a54579865f0df609cc44584470cda2aec569861d0106018c3568acb1d362b1c1c98e9f15860ccc21388750fea210471583f5055e3a8600b801b0be53a7e08280d90642380c1bf8e9d985e267274dc2731116020c04083cd08cd3a56746875304e63a543d98aee98170dfc605837c91c3238403f4e9989de37524c7ca0f131e150274acae71d12221a746cadb00c2019437a86f91d2a3a3274bcacf1cff39fc5794e958cce2bcc3328e8e9d1b2b7c3568abb1d1a2bcc331864d159e2b5c38085d715de16e439d8e919396281c4d68e289d1b2aec3058adf014602843568aef1d223a3c3258ad70bae1c047468e8b140e2b0c4e5873f03c62b2c44a8431092a1f341d88abe9d233a547488ad69d2b280451089a91d27175c3808e289d23192c747ce7f159d3a36052809f135a38243124e8b874e2112744c81515d539fe3e58aee9bef199462bc7b9159d2fae682837e917f22fc57749cf93a2273a45fc7bf15c522ee348845d15962204356808500ca018457b88bf15b61be437d8855112e2bcc1ca8845140622ec50a885f1b662bac3f38ac30fba0ccc73f48c58bc2308a45fc691110229dc51888bf0d2e315c6498aea917f09cc53b8a31108230fc1f488be917b00640ba8dfc8d2309cc03280610d2223144488899112e223c56586f90dfa2bac2f18af704e61ab453b806500c628c46fb83ef063e30fc1998beb15860e243f3880d081e13544348a19117a251c739c3491cb7087c3c44df794ee28c43eb884117d630fa462caf304e623144474c3781fe0dfa5f5c83f0aa630d41f686aa918b2bbc57588151c951a461398a7700ca018c0308a3110de1a4441f8c3f06660f8c222889b0df222fe355855315d51a46437806500c6018445f844511361a4245fc86f07f2106c56588bf112e2314420806500c21bec53b8a3118ae1a641fb82ab15d5231657b8af30d5a1b4c56d885519fe218a45fc86f00ca0184348c6fd117e1be2139c2730d22396c5798aef1ce62fac56b86ff0d5a02140408df70e92220c43f8adf0e621a4c34a8acb15ee30dc74489c71392231445d89a9142a399455d8e29106630644318ac707f23522732c0a1013e0eec3338e649d13028404f873b0e7e16e40f18acf1576198c1dd8e64986f2b2c57b80a50142027c561840f06420e2461b8a13142a286446288bb117a26a44e489470e761cfc1a585b903c603345678abb0cc614e40a684e901fe18b261bcc3710d137de5f58ad704e62b2c72d8af30d2239cc57b86ff0d5a021404088491096199c32f8df7070e2aec56f8731106620ec08281e30d2a1cfc4e389c9118a22ec4a78a1506fe30644318447158e0fe42078d4915853a1e2eb8e289d0b17344204df78cce197c55d8df315bd09ce72d8af311322bbc7398af717d62b5c34886ff0d5a09cc223845d158e215c1948df71d02218c56183f91ccf0ed47424df79426285446288bb129e27246fb884d0cc6197c5678e4115bd37de1c383c11bee)) (q (ReplayFast.packedGroup 6 0x3252085c03502150c4e04d831283cb02640f241e78132079a06fc02301bd038601180e08623026c188422d804a08b212dc03704b513de01c84f689f700e427d44f9807213e2263c027098d132601384c8808f008402345bb813a16ea024c0210091037601180dc9edf0b2c7b74fcb913e3dd27b8c0a31f953d261d88f48926f227c49b4d73808235ca6cbc02f1b2d36460178d909b5300f46d445cb814a172a28bc0410a2d144602085108a2b010428a45138082144a271c02f09c5014601d80508b8b02942e245c9814a17222e3c0a50b8d03de01580f681f700ac07d40f9805603e207ec02b01f90c6e051831a83f302840fc41ff814207fa026c03b009908060508200809f00ec02741fb814207ea648c0411921045601e8114823300f408c4117807a045a134c03f04d1099601f8264823700f408d44df805e137a18ec0a30639092e016824a83fb02840fe4267807e099a135c03f04d5139601784e489c300bc27044e7805e139a124c02d049109160168244848f00b41234243805a090a7a0c0a11e813bde0158f70935315cc77b443f805e10fa4a7c105108a2804510894f1352375e1c1837f049a20ec6eb87a6914f1d943b5876d001208b44538a0f12393f2e164831c9f93078c1cf846e9f8f06a437e8fc580e211127e1c04b02a53f062a886a29f7f143c3d44fbd8aa21f727ddc7ab17293ee63d1824d1a213ede3e08b7a9f6b15442d54fb38bd218fa61fc45d187d3ec63da8b7a9f5f0e346424fa39f462e527cdcf9b10893e8e3df8b9a987f3e8c79c8c3e9f5b012c0aa4fa989d21e927d1cfa91f453e9e3eb87869f4b1ed45cd4c3f987e22227d1cbf51f4930fe44c8b9d1f4622645698a4d187e107c20e8fa700e5251e5038946940b281c50288449f4f2e745cd87bf1f4e2e5261fcfa915262b4c5268c3e9f5708f43c34fa991322fd45ce4fa79f3e2e627d2cc2917393e8e5bd87cb17353e8626c878c9f3f1fdc3ee8f9d8ae61e127cdca15140530fe44787a30f4209842828501012630fc7ccc1cf07e13e5e2eb8b8e9f2b30b443a4f9385460fba46ec8dd00fd3e4616782ae9f1f1c6c4454f8d8d923e2e20b886281ab035420b834a9f13064c1a54f879c5220ec1c048d980be270c46c4f858bae18927c1c6b3172127be4f789f113993e061908105071a0e0471c862c9eff34b44d54f7d81fe0e027bdc765172922ae455800892f727fc4bd4f7985ca0b8c1be4f7785520fba4bcca1112f13dd621088749ee702fc42048518cde21427b8c0bb033203f27b7c21304913db6025814a9ed7086410b83ee9ed313a43d04f67809619bc0a94f6590aa1acc42f4f638d5a1cfa7b0c10516053d7e28087a0942b285c50a88609ebb19bc4274f5b902a223a7acc80f111d3d5e2e1875a9eab15dc4044f5385460fca7a8c2ab07dd3d3e27f86429e9b0ccc1f74f4b843e0d227a4c23f1af53b1619d8ec49e8f13fc31f4f458e4a223a7a1c38f16713d060e1819703f53cfe2eb8b909e7b13643c2480587ee0fbc0cd8c429007200c03888049e770324420493f80fe237449f4981941e260279cc81517313cde037806d100d3cd62f186dd10ee36ac799c6a305b6066c63480729e6314143d24f2f83a2075464c49078726078c714846f120e26a276cca1913961b2476c88629e5b0be41574f2b906a3432794c6f10dde01ca793c6eb0dda01ca792c7070e86162c3124f2380de01c421d4f2186d60d9c0d280f89e3f2d741ff8b72992f325c78ec02f0f11384e2188e129e370e4478cc3291e2f11241be4f15863e2102789ca170ba227d64fa883c9e23146c39d4f0f90960ee45a24d45807e3512786c46311113c2e01f82fb04c93c26015802f0c2d3c1e2e88c809e0b178432686149e072acc0494f0183a2191a77fc0191d73006c75c4efd8d4a1a9c25a85569df71d945ea4ef983361aa246eca0f11b93bde25685569deb2eec3318b7e9c3720f470d86249d3700ac01786189cdb223c443845d1149394e4d088bf917e2bca727c323069126863488ce31cda1b7456982730d5a2244445844713422b2c49b8ac31d362aec725c3c1109526865778ce31cda1b5c56f889104e6222c2238e4b15ce2bac72989a1140e393a75ec66f1c6d393e727896b11221fd443a83f91d7a212a729cce31cda1a4435686dd15a6173c2fb8e4b15ce39b45778aeb09721eac7294ef381fe052c55d4eef9122221a736caef0d2218747258e6d1dde2b9c3da8ebf159d3bc61b187889ddf39b47258ae70cc61ed45674e6d9c962b9c13980a50142018403286fd1dde1d843348e6d159d230606c88c114393bbe3488e4b15ce1874052809f14ee02143a98aef1dde2b3c727853b0a72133c28b4eef9c962b9c736c7b515dd392e57582731c9639b26f2ca3114ee3792776c8150f4139b657582730106020440a8e6c9dd722642334ee78cc632da772ca07134217da751c7e90986217c746cd5d0bed399650389a09c9722444ecc815110d254e50389d88d23338c56b8e4b15e63a8c32d85e9108229dc13986910c8e02046d4469199c62b5c2f482731082254c35586911da5254e6718ad70bd2254c7258af31d46195c56786dd0106018c5188a77010a0194258855709be2bbc7328e8d0fea3b92732c657159e2bbc04284b100ca155c3ea8e649dcb1f045714ea392a6392c7514901940e) (q (ReplayFast.packedGroup 6 0x49a84dc5dd132d42663589094a12f1eec3d98b2ca12b16d439d50938f121e14848c2d90485423e187846ca11b089c1a4508b930225da844c30f14e942163fa90851e5221ca843cbdd0b722e1a842c80110ea0b5c166878b0fbe1f8c26a85a31b35420e65a85f698bf317c500508190e621d46349078a0ff131c06e88f312fd41f625c8e5aa0f71fd443988750f0a15fc83cc1a90de941de13290758036084464b50739cf23902838c0d920df1abc2fc506d861e0e74236506b8b4e1442834c4db1ca1419e2f284d5096d41961d28844a0c730e43a85061823e1cfa82fc0df116223c282ec32911d1416e0ae8c32a0b30e1c1a55057813a02643a15055a07e1bc43779053985a33cc43a505196322d643e18b5ea09f0c844cb4993921a264c2a0504d8eca2d6c40a8b5ca0972efc5d2870117652b6e56d80150022004c4db50498f8e2ca2823c30f14a940f6263800912fd263e263898f12ed146e252858b0bf217dc069851b0ac640f2822c329132d410e3378848a0830f044264183836202c40c1815ea06b1d943b49034a07f21cc43b8435185940f62638977130222a43b684f8a07731a425b85810afe21ca819c7690ece1d9401c85f71c06130c0699032a073079481bc8b7122d40d601c858f206713e40048988a0631b04817c4c50bed40b659e8701167540ae5c98b910e022e3a814c7bf1659409e60b88ed01b940962eb8628a047408c1d583a1162d408e58d83a5166940861cc838f162d2a2e1fd8a8aa03f0ca41be501d978e1acc5dd501b8e5a1cbc00a50198b36169429c501788920ffc236501596361f0c5ba501385562012808c5b70b6630f2807c629201b0414587500b81ea10bc1b45009820a18b2803c39b07322be2802c1cf02f1400e0e481faa00313743c54fff85f20bf410e4ffd84c61ea27fdc0910b423fe63f28a7705593fde42b8b5c9feb010401e86429fe7074c08c4ff183c61d027f7c5a50a2d3fb642a8bb69fd72f0c3598bb69fd3073c0bb4fd99fb22f7278ec02d1e392fa60078a9b17d13f9e016802b06d53f9641988350c523f8e71c83809fc3135c2994fdf83a6046a7eec7c30f9a2f42028c09f00a13f6e1c8839315f13f663f48bcc9faf29b4579807297d3178c26a85530c321f7453b86a90fee2fa27eac00b001a0cf27e9cbbf0d662eca7e8c105160d3b3600d821b0aaa1f92512cd9d144a3b3442f4f719ede1be43094f6f8c2e069c3094879866e21e254dc2730db62a6a766c861080a2cfc3598b3c9b3b215442b8b549a0326dc35989f8956f12b42688aa6952f005c19b8a969567215c740885f0fd22d0254fc40510ae1fa454f8c1310c12abe016802b06dd2aae020803f0f5118863108380954f1f7453b880c94e3084c5384aa3870e0eec58881e31a012a7e1148ca295371a4c36f8a7700e52a5e0768a9386d60da416b8244951f178c2a9854b0d2613843094a25944a2d5442a885e95170c8c1ce822906912a1e2248a83872211b253fc5e309aa29ee2a984b694ef1f7416787e494eb078c1d4847294e30b2c1214a55865211241c8825306fa28a6484846c944b2d5c3598b54944322846ce4a178bd63b3200eca690039281e5288a0693ff29344ff49fd948a27f24fdca7113f527e652c89f893ef29b44fb49f594ca27d24f9ca4913e527c651e89f093d328d44f449d794c2275a4eaca5d13a9274651c89d0938729044e149b794aa26da049ca31012526d651889b4936328bc4d8403b805200ea018ca270061259600f8964942300b47b74a0f85da3dc2028c02900a10136014804c809f00a40274047812e011a024c0970091011e0198046809300cc02440939452024a00ac0150125004e009809280230044049401d955e0072503ca97003927fe549801c93fb2a2c00e49fb956e00724fcca9f003927de559801c93eb2aac00e49f3951e00724f8ca83003927a653d801c93af2a9c00e49d5954600724e8ca7f0039270e543801c936f2a6c00e49b594ee00724d8ca7500390226044801c810f021c00e40418082007201fc03f003900ee01d801c806300c400e4965944a0072045c08b003900f601e801c80bf259402f400992ca002248dc9651235233e4b288ce91e72594479407f938601fa45ac9c3116924664e1891891af27a446b48b793d222da458c9e91161264e4f48992930f27a44c3497d93d225f2494c9e9125123364f488cc915f27fc457491f93fe247a47cc9ff11f123be4ff88ee919727fc465499194222642499ca11126523b650888ec9263283c4984923941e248a47aca0f11e923a650388e8932f285c4fa456f942e15ba254ca17095125d650b89b692b7285c4ad48e5944223924b9ca21136902de4b980b692bf25cc4af490592e6241249ec9d113610b1e4f882c6907b27f441e490f93f620f2474c9f7107923964f9883c91c727e441e476f93ae1dba46dc9d50edd15be4cb856e895325d425442c7927a0b1a0e0c90f038102de47480b680ff239403f48d791c601fa02fc8db00bd235646a805e916f235c02f4009916e002245ac8b5001122c64588008915f22bc0044fcf8f661eec596823f0f7228ac5c4494f8736253a60ec03718393cee0638f3a9d9b005476648bd8be222f26ccc0411b31229e01288a69c2b224470a4fcd878621427b3c3c31ecd34fe1998d3e99770e3c65d4c958082) (ReplayFast.packedGroup 6 0x49062e780d9134a17ea91fc4ab0a2d48f63839008a4770dfc633cc6712a148e61f882cd07ed48de1ff90469f2335241fa82f71f2148d642080bd067201020efc41303be11ca919c37f2422114446e523190720d22917c1c903f148b63f5885916ad48ae11f87f90fee0d9c1b581a500e548a642b87eb16ad489e56f8013002227e2618c225186148963b48325132d485601c8c3b2429488e20286b924430d2c67285f8a43f0ecc6bd521d8e5a207c447521b9132410290cc89b1f1d485e0e58114a42b164c909c1bf182d48461bf82eb0701483e2ec84eb0c5548360678327069534de30a8617035234da64dd00b1935482e0258536a413135c8c652078026005401e520583ee0552901c02b005e186a900c845173947fe32185a51ae547f626e8784a3f7174434451f9a2120f5261cc0d91d1630e41a551f78f7e2c9a8fac209045947ce70f8844a3e3087c74151ef81b2049287fc023004209e465e90ff146547b609391eb920a26ca8f4c76b11d1479e169831a93cb23644f251e5942625cc34251e392be287a8f0cced121d477e184846ca3bb07dc3ae51db873e36c28ecc5cf163d475e16d843aa3ab178c3698614a3a712c42cf8510a3a31bb443b51cf8eba1d8c2cd85c6a39b227442451cb8ca62ea28e4c6691091470e81f86ed2385471638e8719215932a63ff8ca8a36f46dc5db8a651b0946de8db87f5005a00bc3c551c1a38a47028e3c02b005e2934373861aa38b028405282730ec5470e81f8f9508663c9a8e0c0a1014a1d828dfc7ab172d46f601c80350c5546ee5e791b98f622f5a878c323080643c28dbccb3086a28823b7c0090edd46d61fd908ea367197436985e321f9308e3288c22a36346ac8d788d10d8e1fb442f51af8d92102443151ad93963b6484a88d0a357101c8d4c7ef10c141867328d7f139e380c83090b8a34f1f3c59b51a58752078c23851a384a6407a8d0c4ad0ae613828cfc6a5233b450430c519ba1c617da8ccd10b1d01232e46588d4a32f230c4e95195843e432a8c9c5d10bed46460f081930e7d463e0668618a31b17843258612a31702a408551898c9e18528c3c5e30dba18528abd1570fbd46166968950a307304c7405181874636c28bfcc13069545f626d8616a2f7176431251798d6645de7408e5d0e7545d63598e80a023027480849e593ca1fca86bc39f21ad45ce1e08f5ca2e303fc85c516f89d245b62e78624a2d721ac35151698cae308a836c3fb20d93aa675487a4a2cf136c29d87850a6e15f48b2c5990b91458e33383c1109d4586497837c9fd33fa4354515f8cc643f28a2d1450d45457647780dea2371b0c88d515b8f16456653887e2a2af29c43c351558b6e1cea8a9c1b106fd45461c58b2ea2971ad48a550378e7e1cec0d881e50b6e40da8a7c3fb1f9145363d98b28a2970564344514992ea1a3a8a3c24d1a3145160e786a891af079446b8916a2871d0c2b2873e8d171a2c29e87dca283066405d80f6a26f44dc422513f8332186289ec95b12d144ee3e88b889f130c8c7c45139964a1f345e251379416273c82b51358fea21ea7c4c4031f1144ce3e68b9aa2632bc43e68aeca25f1fd43c550d78646435a896c2930fbd0ae6203886105720f52895c66521f944a607f8640a24f357c59b512587fe078c23751239586004400a801313e144866968e809f071b0c7c1511f8bc2185a88ec1a302a906de0db80b102c1446e67b8e80a23316c4276851ea22f06fc3838c16937b0ba414c46cf8d9e22dc4de511599f20d2a889c38d15f1444600989d0a21f004c4fb510d908a2ac2885ca1d139e1cfa84ac6c72129442610382b70531441e05485db0c5144162d88742a20703347824001804600840008124a203136c3c650ff9296312409250fd89b6184a87dc221186543e62ed80b10c5143de26a8612a1eb438c70750f3915a2342878c0db069d31962ea8c64a1d323748748c16a0a71b7443988770bc6414c79950ef90ee21d44008c4aa1db0b5c3c350eb81520dfa874c8d1097a22aa873c7690ece22aa872c0ff0cae1902871c4b90f1143863d0850d192d437e46e8c1711c222bc46890a90979437610b82aca1b7087c86cc7f50f0d435e1fd90bca1ab269470150d38cb2141c32150d182ae1a92866c8451406338486650cf893e265a866c8dd11c2305c46890a9097a22bc2e9c5d501a6311a25ec5d3097a17da865c4b90f1543262e688e4a18f00bc862c78d14b93b2e06c8eca9b071b8c6c150c394ba1fd453250c1805a00bc6c348518782214285fc6570a7542f606c8fc9217707a41a550b98b9e18a285bc3fb03ba11ba85ac5cf11d142ce19184032163036c1a550af83921242856c015002200fa848c7890f0a084484850ab8ff21e2a80ad01516dd414e21a8cf318d2160435490ab0c313cce43b88731e661a9279ad03f0dc21b8c8294ef98dba21dc43982db0bc63a6c79a8ef90fea1ffc039819b034a1aa430c85a113513be636e887710e60b6c2f18e9b1e6a3be40d2807318d21aa4855c0bb1fd13be616d85e30dba3a6c30a86190cc616042708073095a3be2817cb371c822d1a35bc6b7205d42a636286c11875379e11082271bcd347668e8a8aa14f33942ff4ce781b2339c6dd50a584261e2a851c6c12129410632d9040990317443578c80a143177c457509f95ca2a9461e509d83c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1a950c83f0cbe3c2294fc31f14a204147ea83331482212c1da8a4508920dfc4aa893d0772173c31584e91092003c006800b13a20f6c3348a490f7a29844fa87a10f4a2064132529d927a37527eac00b001a003c1a983db00d2019c1c38fd5147a0ccc55784411146352c33689e9072e381451c528f8f6a00727eac38707b60e3464e8a3486a738fc1ed889d1faa21dc1fc883f1d362934528831f001e0034005838706a627c494786ff1c1a28d494cc66d109138362e780d91c1a38a2947c00d00160f6c44e8fd510ee0d4c94e833c9fab0f6c44e800f001a002c7ea91c913e53f561ed86e7149a294444e800b001e003471f8fd514ba0e1c2e786ad063e130c2fb899d185e2124336874713d2222c2238c84a50b05540a881c503f938f62e78e3ca4f3227c4255271805e00a403592698a6e459429d525f83c625246de525b932e430e4d58e289fab00b43b890c30f0d0f6e5288a5900160034007929913f649c41ed86ad00ce00ac014806b11224a147ea833313e23f7c92d925f149a1bd463d87290e5628d404983c108c64984444814d104219bc4eb8f1d1492318c52e525fa4b60e1c52883db00160034007929913f64a144488a5924e20c7c41f86dd1e12198c33389b7149227a42eb8f1d020a38a452e89b312ae0e041bf824d088e22242d485110f4a4a3a92dc00b001a003c94c8e3f13f53f56005800d001e4a644fd889124b622247ea8815112201a4035927910ea3c744034fd580160034007929913f629441ed928514b249c418f883f00ce01ac4eb925f0e5626dc37a85d71e12198c3338a4913d236e44d989571faa38fc082838707720e0412989d0a4bf2944007800b001a0f6c94c89fb250a224492d88890b52024c532c81d14c9496e52883db00160034007929913f64a144488a5924e20c7c034844703aa4a7c3988fd524f2497c92d89e9070e49a294fc885251b00347fd8a64a50b2244034802f00d600b4777929d250a205493c88750f12201a942d29d14b249c4356883f00ce003c006806b0016275c94289b70dea175c7848663149236e46bf89cb25194a76448888b1dde0bfc232929b8126206c5325271907e003c006800b0dfe1c044db88911dde222c93882ff250a11941f480930b461aaa942c89111164a1477782ff107e119c93c808f039a21d441187d50d554a1622e8fd524f24a1294cc3db107e019c007800d00d6002c42d86fd1e12198c5248f1d14ba4a5e3e0801ca52b078c949c40f0e8a3974434529188ba2264445528f8f5e275a946ce4114d149c641f800f00d61bfc443888b102a207c4109270a50339044e589c91afe34b4312883310bd49c62ab8093039a1aaa937c7e900390f6e41f8e9b149a002c006800f24de27ec52c86c314a2173c017802d07b629149409271146a4a2c4f88389081e361c18f800f001a002c4258849078619bc4e88a490452130c1a48ce50bed4a2e034806706660eec2208aaea4e7131425f8c32a4e31b0c2e7800f001a002c08281e324e6269c50f8dbb183249c2940ca5900160034007926f13f60f6c5228a51107e3a6c52686c30b9e0c7c034806b2512286494088e91e3a2974406876514c227d440a87a30fba1f7c3d082f50b3e024c156855508ca1cac4475283861e2742940c00b001a003c93789fb107e3a6c5268a590d860f6c5229289143239945288067005600a442b8855138626dc1999281250627c46de8a350296211c0a65289805e003c006800b005a30644e1833313e2103c43487e70f1600743f48a5c87b722641ed52878fce1fa486243db87b6348c51e4dfb91ca284a1edca59107e3a6c526800b001a003c93789fb250e1b0c528833f067a0f8c1ed888b1bf61bfc1e08c7b13d137ee41f8e9b149a29440158029001e01ac005888b11121bfc7ef85a918f628d40a581ed01261cc440e8dfaa50f1b0c528802b0052003c006800b250a27c419e845d1116222437f8fdf0b5231ec51a83c1029612340f682f301254a161da8aaea50720fc7ef811b03961a92940c83f03fa070c93086a4a4ff076439f527d902e3fe293bc5a10d5149be448887714a2296441f8e9b149a173c033800f001a002c9378a4524ee49e41ed888b1fbe498493e89e9020a078c7149273136549f60158029001e0034005927b829a052c33783c31b16274293ccfd506a638fa93bc89110ee49bc41f800f001a002c37f87011dde222c4db83db05fe1a9493ac1cd08cd49ce1c9831f001e0034005890512ae048c1bf80d9089249c651e8333138549be006800b24db10c4210833ca4d720fc3268f08a4d328c4007800d001604141bf8955127a38a485c85d713fe3be44db5267a32e11ba932ca61102a2992931c1c711154976448884d005600a40058c9d24ba196c7ef814b24c307240fe525f8776496c21c8431084e1b844d086d700e6002c014802b109a196c92e8fdf0e5607f40a5525d9dde222c17f846703a2071c0a5525b955e21dc4d08c4aa4b3104443452578ff21fdc039525581e60da2405c06f00da202a929c3f906d9494625985990a2d493e27984f51835493621b843900e5328643a8873086e10e4650498b90ea21cc3c381a91315492e4ce89a7185e24141bf846b0245491e214842b248d49264ab883ca48f3ca4039858110e5491677c86dd10ee21cc214842b0b0201ca921c5d120e1) (ReplayFast.packedGroup 6 0x251c7118d7f241a0d241c0920f040a22ac88b8c1709da4022986ca65148a002c006800f1ec627ec207924b14b2078c1908389217a11bc4ff896b25da388c6428a509ec7492c52c811d0642299452283891462019c007800d00d6002c7b18a0725da29349688891217a435c1fc89c310ee1bd42f48725110e222c2328c91022a191a968ca65148a0d4c033800f001a002c223844913862244444888b0e4a1cb43979005a00a024c17c83f69ec72994522924b14b2078c190838906a601a4033800f001a002c30e810525a227fc97b89b70bae1c0431489b31afe22444ab89cb06fe111c224888b1112270c2d490050e620fdc04682af0fae3d8c43952d1820a299452281e306420e24517801f01b2173c09188ff11fa33841bb8c2f1aea36f41a5837f242242e431586c10d8a4a362059214a4970c845328a450712003c006800b19b22944082930f113a4a3406c924b1c1a26941a5851d0dfe1ab44a589f3189219a409181d90eb9492e66c8a51261e4a3406c8105064229945228389261a492c968530f99b22944082832114ca29141c4800f001a002c4fd840f261e197c3348a4d1492147606c85cf24820d2c4a1894b1aea312428e530f94ca2914005800d001e27ec207806900ce0cfc2228cd914a20414190838906a600ac98786ad134a27fc8ea89b710aa3b74223844913860fc444b90051115269606c89a51b794c3e5328a45081e3364528810506420e24017802b0c36293406c8e0d06961bfc4a58c490246076444b875ca61b003c006800b07f2103c4fd889d10ed4c2e3f48868a613194c8e6530780ce00bc015806b0c2e480c2f186f89a13197c6845305824a37841c049c7985e271a981c7e914d14c068bf8860a5ff09943d450c193a21f1c86052fd8156057a97dca490f9629a28d4c41523514be63d989d69d37211470f862a9a03003c006800b14b23a6c68052f7805e00ac97ac6dd25e7178c30c51c78016003c00689ff0cc2471a976c64d1e131784784528d801e003400589ff0cbe471a932c6cb10bd3a6e007800d00161b0c74d85e313fd2996532926525da117422f8461251a024a978c36b08ea0db2977c38f22354bb6005800d001e29949588899111149965329265110d4a7694e8954a5cf174497352eb88f61d72974c3c119394b8e6dc89d6a4cb0034005800f11324ac24b0c1090c51106645b896108312996007800d001629949719265256327dc9588a68a5bf003c03587d50aad46c642b91b0a4cb1184007800d0016226444586ff0e5e074c0e48a5125d227a471489b312ae0414014800f001a002c01692df13e20c841c68381049a499451c83bf051949961299264a5d300ac01483c102954b9e06c9222a5bf0d4c015802d25bd4b96710836ca5c717341a98840a53723945004a6594ca4a6a955c02f0052003c006800b0f6a4aaa970c42107dd4b7e1da836aa5bb106c1f752db85e60c6a96cc7e313e94b5e22392d58dfe223a85bc44d216d4b4e1d38c38a5a3003c006800b0d5a1b5c4db85d10bf14b3e44a8d98a59b224c44345658ac6159470752cba59211bc0c7818b1c054b260ca81911c054b1e32c8640a58b09340348029005a0b7c128831d25870a2c51c52c187c20ab295fd2150c550c0618b8300a57b1c5444552bb8e02390295cc82101254ade2028f9aa56b16e43a24353801e0034005801d06a64ace4fb92b18f7e4302957c22b08160d22956c2a90fbd3a6e007800d00161ab43618e9b13fd4aae29a89f28eef34b442f8ce1132e1ddc2fb52a9908a27da938c6fd0d4549ae0ea81cf07e5498e0e8814a9fab498493181fc9e3b111c1bf4ee181fe07640a54aaf805600a40aa815103b203fc7704a5583c611bc4b588df133d0d4e7ea8a3d1e3a2abc1fc833314820d4c9358a4d107e28c4007800d0016007452a89fd086227ec42b927114b21b0c4318a1d139e486c44c884d0cae292472086ff1b32222c32384611b5149c632988a31a95295678e8469001e0034005801d14aa49c451c4a559faa28f478e8aaf0666290422483f906a60e44187846d14aa25ac5308e23203e09346c5cca51b154a9e32b8d8a9e3b3c7452e8fd5147a003c006800b07722744007800d00161f0c00e52a580ce00ac014815502a204440fe52a18ece1da4454527180d200a40169205851a0a44177831c9fab003c006800b240a27ec7ea801d113a0d4c78e8a5d0f8227cc32b92709fab0d4c78e884914ba195c7ea8a48a52f196c945c3c310994a266d4808f0a2548161a9800f001a002c9028387109e196c1c689e8a40b3c7452e835324d629340178029001e003400592050cae14dc427850713ae4a2406c8a3507864a2a944c00f001a002c944928b8f622742944c35324d6293418f883f001e003400583c3077e2914207834b128e286494486ad0d721b0c4db8a590e221a9490b8d52a40b292478e8a5d1fab003c006800b252d0d4e78e8a5d06a629a21edd1eb02490d4e006800b001e48144f883db2542293494589e91faa294418f83532482130c4f9929f8cd2335a1a9c00b001a003c1a989fb240a27c41ed840f13fa228c61487c313a14a2e006800b001e4a2c1e189d1003a3c743e18a5ca5170f6c336800b005600a40aa815103de046a902c35307b600ac014929f146a19b494583bb24094a7e1ed92a1149a225c94f52a3861e)) (q (ReplayFast.packedGroup 6 0x11bc6e483f9238d28c6327911e8c73102c85444bd86a63d8c51a8a650be6019c0fe84bd0c7221024c3c3f111f7224422248cd8f6627da31cc02b005218c431c814c897b3d8c51a8beb09f629942f9806703fa28c4035908f07f24c7c25e8a6d0cb62244777888b10ee32447d986f4897b2994522840d08163d8c51a84fb149a0c841c4833f005600a40168843097a21141818a01185e0dfc1be80ff049a052c14583c689f7193c78444bd908618742f98a591ec628d41908a65148a0e2419f8a2f005600a400f8845140628245008a0b141a33841bb898d185e273c461837f06fa11c407f81dd029a052c32c83c7149209b425e80030baa034c2e985fb069a1b0426188d5123e08b225eca2f144e007c08588f711f642a461d88cd130e16d485184c1097a011c455851f04ae164c27d508f97d629942f9806703fa003c006800b1bde4b449584def8be63d8c51a832114ca29141c4802b0052003c006800b211e0dfc07f814d0cb627dc4228a0d118637ba847ca45001e00340058e2312ae25ac506846d25522914007800d0016196c952801d07864a0a6f7ca65148a0e242368f63146a0c840158029001e003400580ff029a196c4fb8845140230bc13b837c97d729942f9806703fa187452c8f63146a0c845228389067e28bc034800f001a007c00589fb088a103c98f8beb0cb6196432789f7149229345fd86c31406280450685d319c234b41bb8c2f118636cc43483491b0e0dfc2378833058607742fb810b098230ec47b4beb94ca29142f98f63146a0c841c4802b0052003c006800b254a053407f8def17d627da6f7ca65148a103c7b18a3506420e24007800d00160f0c4e8837f1c4625ac847801c955f0c841c48a19143e251c71188c3069237bc1bd45f380d2019c19f8a65264e1114005800f001a17cc503871b1ec628d4995931f155d4ae640f92b8a63f2994522835300d2003c006800b088e11244e183ef263e223a995c655005600a40f7811102992abe005800f001a17cc503871b14ca291499389fb081e3d8c51a865506420e24557932b10aa26dc6a980ff026a0dfc4a88e2312ae34b44b58a0d08da4cb4434800f001a002c415801ca65b299452286ad0eba2fec44b8a6ca6570c845328a450712002c006800f264e27ec2078f63146a17cc5038655155e1c6c99580ff026a0dfc76e89570d5a28343ae889725514cae2078655005600a4007800d0016053466a8d5303b229344db846f0d724ca64b48d2d1b654c9e005800f001a4c9c44e92b0a64f002c007800d1ec628d42f98a070caa21249585325924e096a991c2a90fc917ce7b18a350be619b466b500594ca29141a98067001e003400584470892222c44489c30e3e1c8438a9004a6430aa423183f6a63b1ab43ae50c7881e00b44b58969128e34b41a48c2504521f9c8635313881e11b297dc14d02363f7c0e8888a8be73d8c51a800f001a002c4fb85f30cd64bea96fc32107121144084837ea1f728bc513801f2163089c87d4d87881a42c23aaca27003e0de4102931284ef0c0c1268029005a09dc9614059908a016423745f39b0e003c006800b13ee18743aa85f3067e2994522835300d2019c007800d00161c5496f84470892222c44789c3112611141f883ef02e64c7a96fcf63146a29945228389067e01a4033802b0052003c006800b25be224c42289fb088a2804506840f185e230c2379317263307640a652df9ec628d41908a65148a0e240158029001e003400588451402283461788c306fe03fc0a681d908de0fe42078e0113f51d5619f8a651ec628d430e9315078e003c006800b13ee09b46c38a4d0b9e18747b18a35064229945228389145e289c0158029003e002c4228a03140228341bb8c2f1aea230c3aa92df029a03fc08d931724220e04314862b035a0fe42c9834b069223840698205124e493c12d52df94ca2914007800d001607646e492df138537261c484491b914b7e7b18a3503de07645328a4507120d4c0348067001a002c98c83f908de111c44992df02f20fdc98e888d263f0be4049881b055d4c7638f809305f2222296fc8930dae1c5443986a30eb222342ce92dea6333d8c51a81ef03b20c845328a45071200a4016931906fa11c4126931b86060a2a98cc35300ce002c22383f102f2224c700475594ca29141c48845141a230c5008c2f1ec628d419f806900ce00ac014800f001a002c4fd8445081e4c5c3aa814ca62f18741908a65148a0e241a9800f001a002c07f811b03960dfc0e88449238f0fc44e147559ec628d45328a4507120d4c0348067001e003400581d903de11bc223844913860fc41f781790e2a223c44582f90eaa0abc7e080929b0f3d8c51a800f001a002c2fa8661238e27ec90186d3136e21542eb92030d5a299452283210712361a98ac02b0052002c0a88155038a046a6c3c40f005e00b46d98a19128e23a41a487751b0d4c4e90788aa9ec7002c007800d1ec64ac2988c7b300394c3e22283f0a5db33fc6d9524b861e29a27b1c32114ca29141c4800f001a002c9258a591ec627ec98692ed13fd4c3620780d90d860d2c4a5894719da28642fc88331b654bb65328a45261a1144227800b001a003c7b189fb081e492c52c81e307124c1c976866314a2292498789cb1a021d142dc8a68a20b1c1c882530f820a0c845178a27003e) (q (ReplayFast.packedGroup 6 0xa43838f251dc242e2316c40b2119024e007800d001627dc5328a45071221145008c2f0642024c22792c506f9024e51c8a65148a0e2419084bd14a217cc52c800f001a002c4fb884514060ddc0238a4d1b0e280461792df141a230c27d89c306a601a4014802d01260dfc1be8107049a16d4316820506920fe41458a0f063a118c1f7462d8b9e21145008d75145e289c00f90cd0e0e189492784f11bb6096a2dac40b0692132615d846c812712f42f980470ce214645328a4507120c845288a59001e003400589f7108a29342e78a011416273c6ba84fb1386111c02d810706f2058c31284e90126275c3d98a68812729640178029001e0034035800b0a6a16b439d86af136e132439587292572024c275c2610f4d1326447881f0b91058e2238845141a230c50489e114060ddc6708353145e289c034800f001a002c37f87010c46445c4db83131c1e058c530888f2572208440a8173055e0fda0b1ca27003e058c3b6849f1155058e7ac879c80b729945228389064212f452885f314b2211450183771b0e173c5008c2f25be28344618d7519c228bc513801f070242e43158701222e1c1c6a388e102c6261402d83131c1e126460e84f8862728bc00f87372152102c0c9cdd3069102de517801f069618e4701405b81a602da023ca65148a12f452885f314b2003c006800b13ee0e244228a01185e4b7c6ba8f63146a0c845178a270cca2924275844f0c5a011c00185db020e0e04314862b0e0e13bc99288e0808f17d44228a0d1186282c4e78a011aea28244c68a0306ee28bc513805b1192445c60b80470b6213b488291190e7618940c987c50ad21764478897d0991016e2fa8a2f144e23b40c99105127e016a0c9c1e108d6037c1a5405b91da17d4517800f001a007c005805b01be0d2c207840b13f630ec97b85b5136e1c043a1405b80b610341a5847303264ad4189462d94ca2914005800f001a13ac22784bd14a217cc52c89f7071221145008c2f25be282c4e78d751ec628d419f8a2f144e00ac014826d078e290488b8c1709da4414770862c94830cfc532826d078e002c007800d09f6270c27584470bea12f452885f314b227dc5228389108a282c4e78a0306ee3d8c51a832106a601a4033802b005223b46c480ff1482052c20681fd03860d2c1f891911bdf111438092f7136d3626005800f001a13ac22384bd14a217cc52c89f714ca29141c48845140235d46178321144e007c1c0920f049e22ac2ed86290dfe1c0444589b725ee2292520c4bd14a217cc5328a450712211450183770016003c00684fb13863d8c51a832106a6019c015802901fe041c0a580df03fa070c1a583f907e113ae2f98a59001e003400589f714ca29141c48a4109d52fae0ec81fd038e070c5f54a41881a078402c44eb897a29441908a65148a0e242f98a59108a2804617837f020e0df496f8a0b139e35d45178a27001e003400f800b1482103c20589fb25ee26dc2eb87012132189461d88d509da13ac60b8255115d29061908a65148a0e244228a01185e0df450688c304ed13ee7b18a3514ca29141c4800f001a002c22483fb09f627fc520866713ee21145008a0d185e230c80f827784ee11b2520c00b001e003427d89ff14ba29044fb4a5d897a17cc7b18a3514ca019c015802900164c1c4488fd525f513ee5328a45089212f42f98a591ec628d41908389005600a4007800d001613ec98a8a4114da0f0c4e88a5d13f61b0c42b8edd218e03fc98c8dc894bb13ec5208e1714d92906532833f00d2019c1e6843b148a0fec22484bd14a23d8c51a8389005600a44228059140207646179317029913ee2f98a59097a2944532833f00d2019c1e6843b148a0fec7b18a3506420e24007800d001613ec3a88a6d0cde2924520895119c234b41bb8d871c9e0d2c06985c513f6497444883c310ee27443568e0f098212ec87d4a419ec628d425e8a5114ca29142f98a5909f61d44536866f149211241e683210712019c017800f001a002c016901f06fe041c52089fb24ba0f0c6c489d09483173c1fd8a2f144e007c36188571d0228645098a1f1cca251c474895911864b2c7078e4f041a0f5426084bb056e30ca2e2c6c31d0113ee5328a4507120fec50183771c9e11245008c2f203e093450688c3005200b4236830304de4b0a25ecf63146a29945228389001e00340058f090cb627dc4228a0d118612f4520844907f637240ec8dee897b003c006800b1ec628d4784865b13ee299452285f314b212f427d8a4d071221145018ce10cb22924046833f00d2019c017806b005a17140e681cf02e626dc37a86af0ba217dc2618a5d1116423c222886d0f19423e1a98069001a0fbc15791351149171625e8465097a02341a98069001a0fdc1578f63146a17cc25e800f001a002c784808f00d619642e2872f111e205400e89d70a264aaa784ca651ec628d42f984bd02220234522833f00ce00ac014800f001a002c0a681d924c2071c0e1888b111e3c246e488cd13853c2625e8f63146a0444014802b029a071c0338a650be64984445888f09f6293452c800b001e003432085e9136e1abc0e1808d148a0e2419f896b12d2237c69688cd14823a044fd8891255123361a9806900ce003c006800b07ee0fc41578445102a224400e88cd13ad2fae5328a4507120d4c007800d0016) (ReplayFast.packedGroup 6 0x1fd44ea87fd0112022c44888771896069c6cd8a4906663fe440a87ab13ad29261b4836d077209124c3c00b130d29163fa89f4948330b44fa4a3d912621ca51cc40f10d1131626284bf186128d62e18584945f18ac2c98628944f040c31481b50245024e31480930245261e45091c292fb04140914971a306328a4a0c819255924fe40a888891f713bc466c5d711931c0431247558a26191a13ac12704ea11c231cc7530d4917ce3d5801c8bab16b429a44fb83c6048a25ec6c3261a0de641d8dba86a7197c44b884c8627175c380862885d71b0c70742778b9e18aa127c81b0e52223a0c9c2f10639058e236886100d734b44b4406790ae2182017c8951ee900b617582e308d9002e0058a68805738e4315401f865a17544cb400f924e2502006c7450b1a16ea005c00f001a002c00f92b2805312ec619401f8052019c00f8a3d14ca29141a9802b001e0034005802d06d60db41dc83bb108e0fe44e889e9003a0c3c0178447089201ac4e18a5902c6078c4fd888b08e6340437f8970805f003c006800b003e28f41a9802b005a0dac1dc89d1005200bc9538a06805f2994522800f001a002c00f8a3d06a600ac016836b0772274400e830f077627a41b683f900ce04140178a2906fd00be5328a45001e0034005801f147a0d4c015802d06d60ee44e8801d061e0db41fc8067005e20d419489c302c627ec23689691a5a4a1c430409383b2370a023ce231afe375a014c02900160034007801f147a0ca44e1816313f6024c3569203149a1b0c023824f07f2002c006800f003e28f419489c302c627ec41a88610fce00bc01681932189093e00f8a3d06a600ac016836c8327002c006800f003e28f419489c302c627ec41a930310c1058e1a9802b005a02de213836c812700a441a801f147a0d4c015802d01264b94023ca5900ce286450f88df11862114536806b008d024e005800f001a019c00f8a3d14ca29141a9802b005a024c50c8a1f11be230c4228a6d06d60db41dc83bb07f2058a049c029106a007c51e8353005600b49724029803e28f45328a4506a600bc015800f001a002c01680290892270c049836d07f2109c4fd8d01032621a405b87e72189064e049801f147a002c007800d14ca29141a9802b005a0db452c83f906d6019c50c8a1f11be230c4228a6d07720eec0b1c9d113d2492c53a40b787f24c2c53440938052002c007800d003a003c006800b256601ae44b9004805300a4033c01f147a0d4c1c38fe68053007c51e8a65148a0d4c015800f001a002c01680671c46255c4b58a0d108a00a45364067801e0034005806712d6237c03589f7003e28f41a9802b001e0034005802d06d6024c51a83b72181024e532899f148901ae1be824d06fe007c51e83530056003c006800b005a0dac1dc83bb13a227a4129810514c2362c50340698d722154431406786fa007c51e8a65148a0d4c015802d06da0fe413b405b8ba21ae42fc4047803e28f45328a4506a600ac007800d001600b4014c36b06da0ee41fc89d1249611b200fc4bd0be63d8c51a833f14ca00ac014800f001a002c27d89c3003e011c033805b08ca046c93d4067803e3d8c51a866714b9016e02d8a65067e17cc005800f001a13ec4e1801f008e3d8c51a802b005201a40a68067029501a602d808d0016003c00684fb138612f4532833f1fbe072c44588cd111d019e1a9806900ce211c444888b00d6073c987405b80b6255449e8a65067e17cc005800f001a13ec4e1801f008e12f45288f63146a00ac014811b029a052c333866f108e293452488891116173c95c86ff25c5016e532833f0be6002c007800d09f6270c00f804700563d8c51a802900b649ea035c35300d2019c006806b011a1cac0e786f507ee21cc3eb82ae80b7007c00584bd14a20cfc532806900ce046c7ef81d1262e23ec445404786a601a403381fd038e070c4c38fd4803f002c007800d09f6270c25e8a510be629647b18a3514ca29141c4833f06a601a4033802b005227dc4228a011416283461789cf1186011c1278447003e27fc90186ad00b605340ec81fd03861cfc6f783f080b7011c005800f001a007c4ff920314ca29144fb84bd14a20e244228a01185e2834461824f088e0cfc03480671fbe4c5c222886f1115007e005800f001a13ec5328a450be629644fb84bd14a20e244228a01185e28344618047049e024c6ba8a0306ee33841908a2f144e007c2e78d8702c60e0485c862b00b6445c05b831301a6383c3aa84c1251a0d220b1c4bd14a2173c005800f001a13ec4e18a65148a17cc52c89f7071221145008c2f141a230c023824f088e024c96f8a0b139e35d450183771ec628d41908353145e289c033802b0052007c07f810706f205340b181d903fa070c792873f07e2305c1fc81932151093e2f98f63146a0c845328a450712019c015802906fe03fc5f5814c81273d8c51a832114ca29141c4802b0052113c7bc921108e203fc98c4047897a29442f98a59001e003400589f714ca29141c488451416273c5008d75185e3d8c51a8321067e011c526809304da0f1c31c824f089e09441be424f94ca29141c48321097a29442f98a59108a280c1bb862d1b0e280461792df1416273c670800b001e003427d89c3145e289c00f8c17219a42a461d8003049e15941be838102c61cea31cc5cf0056)))) (q (q (ReplayFast.packedGroup 6 0x11b4227845111cd4cd620887ef1f354cce06c835098c317c463053318be217bc07c89b5265f08e41b6532d917e2bdc95586b91c9a173c55d87331136225c5658af3075a267c5008c2f1aea4c7e41a8a73012a4cb2955ce4d0b9e2aec3998a73012a4aac98f88351136225c5658af3075a267c5008c2f1aea4cb60828e292422321451781bf11cf239c387531f95de2aec98f889b112e2b2c4cf8af2a63f39342e788bf15ee280c6708d2d0bee217c25c87e70fd2389a955cabb117e2bdc42a889b112e2bbc5658af30f7e267c1d68ae3140634b442f87e7263d393656b8e4d15e6225c955532b89721d2a993cd5d00b53b4e352884106663b4a98fc5d10d7221145018ce1190d4c6672a8abea62f30544224e4d95de2b5c3e58acf0ca2393298ac85707fe2182987cabb070e0e9c1d78ac3157e08fc6f15303a26a2baa45fc893117d3a562a986a2917f3a5498188bea5ef0ab43f24e959d2a4bda983c30f08e54c0e8e08669159e4bdc74a8ae325f71f0457752f7a5ee21ca97cc0d915754bde36b8ce29af320d46424c39874e30e406c8d78a5cb224c43b52e38dba338a96cc0a5013e136c29a52d182ea0fd252ec0a3013e020c1358399072a0e3c55f8acb14ba2b0a962c40f06954b0e0418081010a1b0c35c8adf0e2a2b6a936c6ff0e0249b2960cd7511994ae6423828ea56b01ac23752b382ea1aa2958c26b0515370605180a11b814aae32991c0a553265c4a88c84a54f124c22e844298e73dac13240c5818a31ca737ce6f254b2afc946c7cd15dd4a1e0668c469cdf021404180810c3a4a341db912306420e1c050809f250e03fc0a680cd254a39bc56952a5908a280c67083771d6a0d3425c877f043e1e24571528d8142027c0409276a50f029404f838715de1efc3e58ae3159e32dc29c8ad309d2173c74d52838bca43da75ac0a1013e173c2fd80cd01b23ad293dc4b90e96217a93bc15302aa02e408d526d8d462b6a930c0f30c29497612f828aa4af14e491f853aa4a309ec245524d886a30b27a6c4271e99188641d8620a497069c6cb9247803203e2543c44906522a1c89e83d4a48b0aac3f1521386d60d9c0d29212a46b0ccc1b3923188461094039522b866a0dac1b387870f1206942c0921385b601ca536cae70f0e1e2479a8bd7066a0cdc3e58a6d099e2e12903c85f10c61fb420488d0a4070ee41dd804ca38f17848e347278be21c9c0b886a4a38f193430951c58b0606a403950a18bba42828e1c33324a9468e2148874a30730b421c8876a2f709843d15095a12a1cec39f85b1031a30f288fc5010f494466397910588c2222a87dc89521df208422f88888e6f33dc431873700b143365bc8f1716c5431e19b833515560ccc7fc90c589621e8200fc01f065622ba860c779246142b62f192771b55428e06d9085196a380a847cabb0026005400889e8a11b0c841c4837ca10b0784362873ea0c714ec928853681f702fc07d5055834a03da829d01306fa0dfc1298105161940fe58b8b43168e2cd48238b32a0272e9c8d18b52a00b0c3461e4ff5893245ea650c083010202142e685e30c4a1c0456d400b801632827f3c00b24893f7e00592469937002c64d4fd7801649327eac00b23893e5600592069953002c6544f798016495a7bac00b1f293d8e00590549e6b002c915498b8016262a69bc00b1a6d3cce00592349e53002c7994f27801643ba790c00b1e6936060058d809e13002c8564ee18016414a76ac00b207d39d600590849c5b002c80940898016022254dc00b1535021e0058086807b002c01e408b8016022a01fc00b007d38460058ff48083002c0204aab80162aaa6f7c00b1e51376e0058f26900b002c4024d8b80163c826c2c00b1b0928860058a2099e7002c6794c4b8016312a039c00b00e5310e0058c42985b002c6164c538016314a619c0a501423842139c83f0d5209cc3554a65896212ac2748733003209cc04080850dfe20fc280850d159e1cc456b86a91da60f8c1f68a6515ee21dc43f8e7494cb29943f38e2c94cb0ccc031806100ca20fc57792810d862b4c30c861301ee199c3e58fd6948b06a40ce83f2936f002c01f8041148a27544db87a513ae299433187ad13ed29960058a45007e01043d289d713aa1ebc4f94a418b0213824dbc00b136e26d4520800b136e20fc53286130b0229142708615008200ec0d288770a72002c045801d0b9222746194a45948a26da6c4c66501ed299600589b7136a21ac43886f114c926de00e89b7186729b44fb4a698cca05324dbca69136e281a534c00b107e36224dbc00b18661b9c377808b0b92010401d89b713e6198c29c49b7801630cc36e89b70dce27e438085d70d5a007401f80411c82272c6bf8db914d130ce43988910016022443d8dc3186649b44fe883f011627dc6c5861925b2375e2b985549b870b349604d9b85a60c726c5c35b1b16418c4f84c338016021c43d8c3310e60074448887f13ee2aac97c4d8b87f20c7c066835b13e20e841a54d898c9a3fd252ac3ad14a93406502896a986720fc3528c5d1863066c0bb4beb85960ab2526ca4d113e27dc00e8a6d801600fc02087b314d31e944eb4a659f2a27d2526c431149a21d20fdc1a303f529860ce817894bb0ec476a4a598b1a484a526c9f5149a27dc3fa8a5193aa1efc00e4a4d801626d46168439003a) (ReplayFast.packedGroup 6 0x37dc3008ec89bef2b0c5718bf91c75338e73f8ae71ce22b0c57184d51c762fe45618ae309aa179467186190c26006473f8ae700c237dc07b4ce395862b8c26a8e7f1c76338c3c48ebf0cca2aec755925d91763a3e9bb8a1891771ab442d8a391d0221a45658ac707f222ec6e04ce399c639fc5618ae3010a145453f8aea9cff38ec5618ae325b22b3c747801909aa179473f89a1238e4db2747d2d9010a3a3c2888e890f4139a62078e689d1f38ec96c925d136a4dc430e869126f23a3c5795379917e3c12747d2d91d1d49765618ae30146027c119925ca6e302142f385e126e14dde46f8e8a9b9708fc6e55375880a21829b9c3b106cd4db65618ae3010a26849b6861909aa4dc64da936f8a22301a9b6cac315c601849b686670c1e2fe407b536d80c2213c66e83c301ed4dae3339366a5b338ec5618ae3010602040428ee7196e136c96c8af30cca1e245fc85011576087c1199123073626d474585e714060ddc6518ac726d30cec4204e3b957e38ec9468af29c772afc5618ae31dce38ec567533d84320992729c219108118863108e289c6708441324db79ca61442561caef267a36dc5778e3315862aec9b3c3c3109d4d961dd884e9c6736dc5618e3315754d8e03592a2a6c3196c08d535f842609129aec6650c294d6e15587dea6b317a466552a7814602840318061254e12526fac4491be94d461db866501e63eb2733c84113424d447698e6715954d0e00f8adf0106020404286c30d664d0c56953578892449296ad2d50e7d4d4600f8adf03c60ccc563885707fe0e4c22492b510c14d3e22e8888a69b215c5638835010a020c0409123019a45041a583f9081e4d261f8845d15952b0e5618aee9d7712cc28b4ac395863aea9a0c8951acd49b656b85cf09d2007c56f80830102021456b85170c4a12cc258926ca5f717b42f589b49ca7006c1324ac39586394c97d8acf023a1dc4744934095873a245614e1580361392561ce5325f62b3c9a48ac3269a1dc4052809f00ca1e8428084e50a7638549a787a10a0237943d18ad31c922b5c2e7811d01060994082801704224d446c589b3108e255c4449355888e0e0a70ace151ca62b4c97d8acf1c922b5c2e793491586007c56f934d0772212c9a7810511224d4457b89ab13661b0c696895710be20d41c053499ca62b4c97d8acf269a2bac40a934915e6392456b87a10b9e4d3c0828321070238e49a8534995d6205472992fb159e04743b888432683007c052809f00ca1e846a785010cea139429d4e539ca62baa8e0c3210701394e40a92fb159e3d7c40a8e5315e64bec567934d0ee2007c0418081010a01949a088410bc247042f185550e62221c4478aa7112a119a9a0c31f269e4d24799cd050701394e97d8acf0ee2394c052809f0106018c0328663109214ec29c8891099a203457588150fbe1e8c86e91c11e66185270ac7e726822bdc57588151c294d4e06683f906d14d4627485070c562b5a9a7c393072e0e6c5658abf19d62bca9a6c24d1d121e8a9a5c33907dd4d2607f810519722b5a7d7c3211f5d4d1e00c80f6a083410408a533b8e7e1abc99d53458cce213a15fc2bf058a11ca2b3c56d0ace1d1225ec39f09794d0e2f18adaa6831fa4577533f8422091299ec7c3157d4cee56d933990824cde2f885ef13694cb6051809f05220844147531f8962144a961c5ed1081430e3618c189c6719bc3e08ace917f02f4420401f814a007c56992c3159e197404f88bf0a7532263f38c88917f38cc05090c3014a007c56992c3159e19743ad871510fe22fc042806509b613342aa8aa715d5063e0c7846ea58738cc44b8e7ea55717846954e25881e389290ac1751b55470604280650bc6179c2f28555192626d255bc4d5156d38ce05280a121861d7c38a801f15a647043248ad70cbe2bcc3308abb014a0284861875f0dfe020c040808515b6175c71950c3803e2b4c3698ce2a00b028c04f80830102021442287c50fa20e1c5718abf052208fc74bc38f224539362098ddd8d9a218a260c6cb098217da619c0a1013e01840aa8153017203f2473c3092009007e619801f1bba225c5798e6f003e30cc44b88e69c4f09348464ddd95ae195405280a115ae1a4438d875a9867007c8e0866d11cf19ac74b46778d0a217c29e84998fce1f7200fcabb0932007c71a8af2803f007c8e08e4d0b9e2aec45f8af7014a02840418081010a2684334875f18662b3c37f92c315b6430c42a85cf19c234b42fb885f0972130c3f38e268933007c05280a111ce1bfc3af89a1117e2bdc00f8a031a5a239c37f80a501421d7c3568ce31c9a173c6708abb0bee28046ba81050c5612642fc80d70cfa30bc8e0861d0bea1ccc04a8a2d15e619dc28c839b263e218c42f856b058a017c6ee897f065638de3bb84c691cf28046ba8e4d0b9e38da00fc01f112e2bca13ac5ef1081007e55d839b265a22fc57b92ab0d961ae43668e4d0b9e2aec3998a73012a28b44228a031402282c5068c2f1aea312446181051c5218ac51788e7266e104402f88d111aa27149198839003e13cc13a807b0e1d09d604a8a73145a2344919832b11b224ac61d9215182e0e0c0ed827504b5239e4228a011aea04145178e29117e2bdc3998f9b11ce4cde44d8aca91cf211450688c3012a28b447382bf00be271438781db08a20162473ca73012a)) (q (ReplayFast.packedGroup 6 0x3706671801f15be334413988bb15a61b0c0308ac315c6020c040808510be3d94434883315b60fe471d8dc115e60eec99888409b830fe400f8adf0d862b0c5718c47019a37041b64e3b95862b8c1b38dc184724ce2671ccd1070e2b2c5618ae30146027c6718af307564c62671cacb14ba0e4455f4cd181060204042912319c633441c48aca99a3370404280830102448c42d838b19a22afa6e0c08501060204891838f15e5338e6718af31c762b1c72480850106020489188bb15a6007c56f86c310b6269c732894d143228e45658cd111322afc6e092a706420fe41e09181157539266718af3010a020c040912304e622ec569801f15be1b0c42d8e49143228e4565889910824a9c2e683c11b762aea724cce315e602140418081224609cc45d8ad3003e2b7c36189471afe392456b8dbd1c06383c55d80cd097239fc42080850106020489185f1117e2b0c57183c11596103c1908e729cff2b5c5618ae3003e2b7c050809f010602040428adb062603fc0a583c3212639ee75088409c9302140418081224609cc45d8ad3003e2b7c3618e491d0a36ea724ce23128e338c57980850106020489188bb15862b8c050809f1576196c1908c3307860f0455f8acb081e0d241a5821f019a053407f838104a62b9c7248e8921c138ee04280830102448c13988bb15a6007c56f86c310ae10144338a191cca251c7428ca3043e007c56f86c31586466c5714ce3810a020c040912319c62b1c6f6c857256d338e45d8ad3003e2b7c04280830102448c3619317003e2b7c13988bb15a61b0c0418081010a21544228aeb15b6280c6968a3910d22b2c1fc8a6588ba0fbc155933884e722ec569801f15be1b0c032806110b61bf40418081010a20fc1398af319c6448c6f68ac706720cec4da838f108a280c5008ce11a5a35d442f8f6510662b6c2fb8aeb0aa61a8c25c84b70e4a29949364ded810a020c040827315e6338c89188571cf64ada671c8bb15a6007c56f86c315862b8c051809f06662b1c42b885f1432237c422838707324c622d7c857080a4c02139c31f11762b4c00f8adf0d86020c040808504e6005c00c80bd0676030c19b8ac72246215c20288671432251c2d78abb18af03641c6834a8b5f2b0c57180a1013e018c0a5814d078619bc1218c9684e7007c56f88bb15a61b0c2d78333158e215c42f8a1f118609cc55f8aef155e34945654aaf87fe4a8a2d7c273003e2b7c45d8ad30d862b0c5718083010202148918ded0b5e2aec06c87890972429c1398ded15862b8c55f85af157622ec5698085010602048918789063e46042028ac7067226d413284cf09562b3c3d287bd15cd16be04280830102448c45d8ad3003e2b7c3618aaf159628e450c8e65128e16ba557c3c1117d16be45d806101fa09cc6f68085010602048918abf063e2b4c00f8adf0d86019442d86fd15862b8c050809f071622fc1e08acb081e28e43168d8706920d2c11080d30b5e053432d90f515ad16be50e89cf003e2b7c5398095010228b407f813b02362abc227845108922b1c19c89b5092e22ac4548c1711a216bc39d883f003e2b7c0418081010a1bfc381863f15b612c435148bf80c203f4050809f010222fa139c8bb15a6007c56f86c300ca018442d86fd0146027c0418081010a29746509123136a09cc6718acb077e0a4410f885f1432251c71d8c57157538ee18f8df7871a390a671c0850106020452e9123063e22ec569801f15be103c6128a19128e338c1c383c3261a2aea671c31f0146027c148821f07120d22668ca5d11320efc9534c5780c2297407e80a1013e02041e188bf98664d840a54273810a020c0408a5d224620fc00f8adf0d86215442b8aeb15b62b1c2a982730d460fb437f87250fca2b5c43f8c7b10960f0c55d48bb95862b8c041808100c2021471d88bb15e6268452e936b117e215442b8adb158e178c4208339067626d407b84d50c31304e147932d04d522fe5618ae311762bcc4d088bf1c763c1456b8e7f15ce3b9c56784ef18ae186426a936b15760214041808114ba448c051809f10820e3465089b504d60cec147828b158e0efc10f8acb1946304c6124ca195862b8c051809f046608641454c57803e2b7c04280830102297489193430bca179c65089b513564cb469683bf1d6522fe45d8af31c764dac52e806101ee179c45f4a5d95862b8c051809f1b9522ee041808100c202146fb912311762aec74583a7140634b41bb8a5d01ee450405e8c5710c24dd461283f926922b1a665c45d07e1315e03080f7017a4d3252ec01f11762b0c5718e7f010a020c0408df722462aec92e8adf1d16280c6968f6515b6178c30c84db1086185433c8d7314ba04546654a5d8102020c042801f15be22ec55d8df722463a2c5018d2d1eca2b6c5008c2f074e2b0c571925d1086179c30c861509b619e452e8857158e1c9490a4a5d864202040418085003e2b7c7b28adb10c24dd41fc8ac70676334407f8f1d1d8922ee6718e7f1c762b0c5718c57046626d42f380e714ba22ea62bce7f15ce38ec051809f18ae0a445618ae3028a3ac262bce7f15ce028404f80811d7e0e1c45d85e70bc2046c3dc8a69159d22ee67b8085010602046fb91231cfe2b9c5618ae31176186426d8c569d7f38ec051809f05213aae0798e71876e0daa6fbcac315c639fc5738eb119c6) (q (ReplayFast.packedGroup 6 0x2040329123126e2bcc565806306420f0455d8ac315c629945678ee715a6227c51683f908ea222c42486ff0cae383456b4a2d926e2bcc565889f134221da45fc42110ed018e516893715e62b2c031927915ed018e042808301020194891832115862b8c5328acf1c8a2b5c7738ad300c609cc63a87e7134e1e1c4a6821f0486390c00b88bf157528b65618ae314ca2b3c49b8af31dce2b4c56583bf1c8a2b5c2e780a3013e0a4410f8085010602040329123003e2b7c1908c29113e3d7457b8abb0d86339a49bce1d010a020c040806522460e3c5658ac315c64a3455f893715ee0214041808100ca448c05180a1013e28b43568321108a280c5008ce106ee30bc539821f05220a2c3c483bd049a12e455d837d1872111c1fc8895092129ce042808301020194891832115862b8c1a483f9260528b65618ae3010a020c04080652246028c04f8845140628046708c2f145a087c1488789077a12e47678aba945b0ddc042808301020194891832114ca2b3c05180a106f20d341a48abb019a0fe41de8f6d186e122a49bc01f15be299456780850106020403291230146028404f82730d861f9c49b8a03140233841bb8c2f145a0c845398abb077a0a44147821f049a0d340668f7d1ed929ce0428083010201948918ac315c6036472191950bfd2966051809f0106304a516c085010602040328e96926f0214041808100ca36fc891437986ee338404280830102019489183791c851a465328acf1586357c571430b89b6186204ac37719c20214041808100ca448c00f8adf14e6025451685fb0bfe20ec36086c51bce0d32032c30b15e601946718065070e2b0c57180a3013e3952185c065070e2b0c5718a65159e26847228ad714b22b2c49b8af704e631d43f3899d0f0e35d411c8dc115862b8c5328acf1dce2b4c03283871c8a2b5c2e780a5013e1894274830a80cb2bbc5658d2500c90c2e75e853880cb2bcc6e28aef15962b0c5718a65159e007c05280a30142027c03180650d2214ec3c2830b10124d0421892e3112a19d41d984948d23371456b8aef15961a449a08de28d232b0c5718a65159e136c25c801f00c2019434886fc9b8b2b0c5718a65159e37146f24d079a0e17da6f2ca65159e029404f8ebe95df2bbc56b8a65159e029404f8de51d7f14ec29a863309fe3b226f2ca5915e62bbc56b8a65159e2b0c5718dc58972136c2678ad31bca21145018ce1003e2b7c0418081010a210477185cd1b8a2b6a577ca5915e62bbc6f1cde315ed2bbe52c8af315862b8c75f8ad3108a280c5068ce11186392425c8e0f0d5a3a245618ae3047e1e0c55f887b07f2109c56392a315dd3afe52c8af315862b8c5328acf09b61e2411f92a49c3b38ec5694de3908a280c6708c7584e61f9c5328acf15862b8c3c28c7509b62b4a52ccac315c6299456789a11dce2b4c52c8ad70b9e3afc7ae884b1576378c769823915ee370470e8c749d7f2b5c00f8adf07762aec0f18ac315c629945678ee715a626847698af704e631d43f38ce10f0e272411c83551d7d3b4e5618ae314ca2b3c7738ad30b9e268400f8adf01060204448887707f2109c7098ac71116112437f890694b329945678657109222445618ae314ca2b3c052809f0cae14ec2678de515ee09cc3f38a590f0d38ee5618ae314ca2b3c26d8e3a98eb2b0c571801f15be09cc36187e718ea383a6f1cac315c6018c03287871bc60c2c43688089d8b005c11c8d8a9d7f007c56f8083010202146e0933a9d67103c72bc3891cad3ac63598c189c0f12bc2f084de95d7381c1a44ae786722102532ca6515de2bac75887b515cd3ac672485190106018c0428065102a30443ee87df09be15542f18841043626d419d82ac9d1329943c34e7f8bc22102348c6ad0d224b8c4228ad3140639ce6708e0e9ccf18cc4244e638a221e92724cac315c638ee53287849bbf0d744204dc1803e2b7c0418081010a1bfc3808adb266e3b4a668c4b50aa92996575830b95862b8c3f387f5061522ee00b80f6861709cc57b43078cb214ea139c8bb15a6007c56f86c301060204042827319a20c1c1858ad71b822bcc5778ddf1432217c7b2886910ae2b6c1fc8aeb14ca2b1a6efcac315c6399470784b90f9a2fe455f4dc1860e34946684a5d9432418450e430b91762b4c00f8adf1b822bcc6688307076a09cc361830b1432399452e884094b308e452c4dc199a209cc45d8ad3003e2b7c3618ac315c6029404f830b1432399446f88451b8203342ff84b9200a2b3c29d87890cb20d949874dc1870e2b0c571836b047e338e1cc8abe94bb2b0c57185cd25f617e411c8dde861709cc00f8adf010602040428f651dc62b6a183cce31b82286446f8e6315862b8c66888bb003e2b7c56986c304e6338c6e08a191cca28744e78a1f11860c1c11c830b15ae296697d884086172b0c5718cd11176007c56f8ad30d8609cc6718dc1143239946bf8a1d139e287c46183070472020c04080850b9e17e4066830b06d20eec55d810506262b6c99b8e6686172b0c5718239003e2b7c050809f01060204042835f10824cdc56d8701062638a4779430794ba2afc5658ad3003e2b7c5398095145a38ec1fc88410b9a39241b583bb1576078c53a85f90bee1d1439f846f060e0c2c06b856318762962724c5cd11a62b4a71dc06106ce0db41dd8f7301f1) (ReplayFast.packedGroup 6 0x206c99b888b02421cbc7505343803e028c43a842723064c7c7eb857500161f7417f8815265a2d6c3f180a10f164cee3d58b58a66f007c0098011002a270a051c01f23064c7c1e68859266e3f5c438857501462eec99687dd102a1ecc5da48ed91da23da051c01f23064c7c1e68859266e10dc438843116d63f5c2ba8ddb176237bc5c883f90d5a20cc99680a3111624fc44486ff0b522ed440e8adb0e5e2e8471e8449208e2dfc4838b231f9a2c1a051cb6b07f20f340c987e30fba0be40518273267220540508017176a411c59183b9050e0dac42681431b154ce617b82aca66f21648c1931f079a4cb46598bb30f7e2eec425885907724cc63e18b22a65b2d7c42c8bb8a63f007c37086e31fae3dd28c1c01f230621ca98cc01f084e3dd443b81a706d14c5e00f889f1e414c3e00f84db21fa1e143c48f6f0b060b64039530d8b3e12c42aa53038036153c15752fd9042223a7b9c1cb1ee54b9e0ea92e6a5f7140c31f52f98f562d02973c1cd0d49248e491891ca5c71044186846c998f07dc3b04189941a230c5008c2f1406256c696885707fe0ca460c931514ca407c1eb83d50ada0624468802d0416331a96cc04b0ce94ade346868503764bf2958c29305b94a9e230845f22454a960ea875ea51b044c043526d94323994707525d8b9e3a8a927c10d010d488e3e18b16816b02d40af521784be0a3290ac6530c7d0c061088301049546d640e8b44a35f0ca459951ab8aea155a8c0c7010e75452e1c48de8a1cb2dc45b68b7516de2d9c5b490e18eca437636187e9214f173c84fcdfb10bd41865af903796b240d63d58b5aa0672cd459983ff207d40160e884669ff71aac351819d02ed3e5603686fc9f072d7c3f48b589efb03642d74f73818205da61bc01f111630dc4434f09966a2bec5998ef387264d5a773c7af0f562e22769cb4716863b3e3da8b369d93007c0088f949d7f217c42a8b3d14722daa75ec7ab16593ad67c18b930d722ec274bc10f01fa0552744ce6f0d561a8c0ce857b0df939be2cb85710b91395621f86ab0d4606742bf86fc9293078c4a48dba89f703641cf84fa9c9307f40ff819f0096054271dc1a5088938762e78e1b107a13d427989571815383654581e92369379e230846516f20fec5b14de58e5a378e40d88869b8b20744444dc385fe208a6e0c3890642041406c81e3190a378409140938642173c08280d9071a32144a8895519c2312449e85f90d5a024a633cc67190935161e78a8a9a2b20745f04ce3803e004c00a801113f532de29b85390af21392650d0d7162931d63f387dd1fb131365c287c117ad30e6178828e986f07446484c33974a1ec45904c1380960a425f5c04b051d2bde17e806095e72aec5824061803e0182577cf8310bd2bae40e8bd495c71f0c594451b906e146a56fc5cf20652b3e2e88ace958f0c8456346f7803e066403946f38de601bc37b4ad7a0ae40da262c02509892b4e01c924e959f0c8c91142b990ae0ae2565c32325cd2b1e1c68e0c91af026446b4ac39a9e438255fca5f213d2aee1cf930c8c5b0e743164a7390ae46ba532c8572355296642c914a945b129c81a49b58b523fea4d0c85726e918ee40a87a884e70bd486e40a58b3e4c7a051c21b1b8502861098bea813f030490b4095803e004c008801513ad021600f8013002200544fe40839a2a0192040c01f103e325403187a480cb007c008801500262aaa031c01f1a8901860098f08803f09cc57b8063010a020c0408065224629945678ac315c60e24190801f15e601844228a0319c20ddc71d8ad3012a196456b8e490972383c3568e89010a020c040806522462b0c571821f0f062baa04ac06308d2019400f83c915760214041808122460e24579884514060ddc1908ac315c6028c04f80d91c86087c3c482910972025455f406180c6007c5798085010602040329123071229945678ac315c6029404f853b0a7232dc25c8ad3108a280c67080610a0e2b5c73781191d69018600f8ac315c629945678cb7014a027c29d84b91342018c042808301020194891838915e621145018377099e14e4190846901460284030923f14b20f2431d814d019a03f41a68017043e4ac231dc10f0c7626d465088409343018c042808301020194891838915e62b4c4228a0308d22afc1e3809518664be200fcac315c6007c10f8e88926f048c1bcc905134d007e00f8adf00c62b0c571827315ee0214041808100ca448c5328acf1dce2b4c1908389014a027c49b896b06f21abc56d89a1157603640f18e431b92252c5638c490246041456b86571dc614ec19d8339099e26d24d0ca650d222b3a49bc0850106020403291231342018c4a38e5707f231321bcc01f15be018c5618ae3010a020c0408065224629945678ee715a60c841c489cb126e2aec06c81e306f2339c39f88ff0b9a173c37f812321ca2b5a49bca65159e09cc57b86918cde385a139c063010a020c040806522462b0c571801f15be09cc20787e70d221e1c3c28ad3043e12e43618e571296251c6768a1910c620cc2fb4063810a020c04080652246018c49b838d157524de031838714ca2b3c49b8f5d15e5018e0428083010201948918ac315c62994567893715e63b9c5698acb003e2b7c03183c115760c8406c8a2d15ee09cc36187e70f0e1e1410f84b9214e390a516c0850106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c42214e958bde3a5222ac45308aa305a8e8c23f07620dba510c8a123a2288205bc333016d18864d589510c41518e2f190ad13521aa288ac619019a4452a30c6dd0bc63c9c43987f51952066c0d2945fa15a1aa44d48618a8bb383c2fb85d11741516e03993ef27e551661189216a8af15fc9f754558cba4c3aa29c841066a0cdc02054518bda044c323544f902a353aa26c233192d512e25c8bf8a893193ca2180f30c2a15fc6f78fd7288f08ec1b754458c7e190428781111d91510e0798a30a0b7056482d54418a0e1e9aa1fc43f0a6950ee397943aa87b231465c872f0e5a3b22a1dc72d00c150e6078886d035550de20289a1286b478c1eb54338c964c3aa18c8ad02bd50be6608877086a32a297dc64b25f550b630b8f6f01ed50ae38f92cc850f0c5c14354298d5e2522a13c0d926012b3e06c8b4d159e2de2a12c50d0081508e00a89f4a843103c237541f95ee1e92a0ec9cf0e8531161498c44a837247c46a54198aa64d22a0bc50d0a1e00440205415834207e2503c0150022004c50354138f9a2ca2a08c82d08e5503e60c83d721a31ab486853d387fe44949e98968a81b069c07c540b851e0a34168831ca813206c44754079a5a3d92a02c2d10635500e33086e90c29500611c836aa7ff34bc60c53fd903e208476453fba03617ac32349238a0619123abc05102a2052c3ab867085cf081417382b712454fe610c821505154fde2c1889f27ee124424681a3078201cc16783f307de3d040e1833b0dae05e29fbc58305aa01cc52282ed06354fd61df848d091e0c640d18072a7e703bc1b453f18d721a329f7c42f085a01ca9f6c5d10d5e311a9f5cf05238e06942c08072a7cf4f9c35253e98bc636ac9f3c6a302da152c039426f881e00b423683490b6a09bc491c25b124608b298ec40f12d628642378db303b24c729f2c7e514ee09ca9f1c5ef0be2275a9f0c46d03d20d229efc64d1b193e4e2148f92a5cb1b9c97253dd87360e5457f53db961e0eb45b94907975a2c4c5dd8b7716c22f1c2248701120d48be3b1922f0eb14f6643a88730dde3f5a841c6af0986420c8c053d784661e229eac7f70f421e8c98682170fc94f4e6968cc8a7a30c3c8d253cf84620d9a835c7a320d61e929e6c2390f154e9e2f093a717554f2e40e8ba8a74f17842f385e5140e1efc3e68ba5164208cc9d353c98f662eaa9e3c2a700254f163738a3ca787221c44481d50e3e117c00953a9a7522e929e0c731111d4efe1c78b3aa77b20fc11a843706d94eee4108888a0034eec21b843920014eee41f836d2772181c654887aa77320fc07a836ca76f107c20e8072a76b1e2c26e860510f64ece21593b1885201ca9d7c87710e64eb62158ca8a74f17843e593a6a00301cc6549000a75715dc40653a98f7e2eaa9d3ca2b16f913261198a2a85830b0426453a582f201cc0e68429053e0fba9d1c3eb2671332633e8d9d19914d76073935ca093412459387bb179541263d69048a7432f4c3e38b30a49b2f1c3578bba803f007c92651c5803e4712901c01f2405484e00f9212a46b007c91a522b803e48aa967c01f259d261e00f89868017007c0054fe7803e3f9a7efc01f1fbd3f5e00f8fd69fab007c7ea4ca9803e32a28dbc01f236d3de600f8f789eeb007c7ba4f63803e3d8a79ac01f1e69262e00f898a9a6f007c69b4f29803e3ca2793c01f1e4d3be600f8ef89e43007c7904d81803e3602770c01f1dc13b5600f8ed49ceb007c73a4e2d803e38b2009c01f0025004600f8010802b007c00a501b803e406a6f7c01f1bdd376e00f8dda900b007c4024d03803e340a6c2c01f1b09288600f8a209b33007c6cc4cf3803e33ca625c01f1895325600f8c94809b007c026404f803e013a648c01f192101ce00f80729887007c6214c2d803e30b2629c01f18a54e7e162841894c30fd41f781cd14c14a6e2e7929b10894e7600f86df0db601ca9cdc83f0bca179c1b582310079326e0798c9aa7330b5c1245397803e3f5c43a939585b20db2887c01f002a443a781c01f0e521cac78153938dfe222a9c8c01f1bde20229c7c5810b0618629c6c01f047e34e43c4858124254e2e1298bc0a7131d743b0857b0b8d4e1e00f871b1f1e221c2328c910c7e19149c2c5ed022948c600f92309937007c92a836b19360b5c9c1c1a908814e0616d82d906dd4dfe0359314a6fb007c29a85310cde01320c4cbfb089206229bdc01f185a1f7a9bcc63f0c8e196408a5377803e10ac21483df00e6312c2a586a6a223007c00a9110a6eb08fc1b553718b464db62f486ab26b21a8c9b0c19d1ee54d5e9a186410bc217b407c53438172045298cc46307de0be44474f9983aa3e6281ac7a50f420bf41324cd38ca6334a374c01f0dca1ba403940a3803e460c9a187f510e230b43fe819d034e028c199931907ea0db43eb82ab048a292413e87f50f462fba051c01f0146460c98f9343265a1fd45ac8c2d034e21c481a833506da08c49a6c7c3163140d600f80a323064c7c9a1932d0fea2d6461686ed206a0244046881d1112221c17d87310f561f045ad8b4f0a0e18ea81ac0a3206a222444381d5136a4cda81ac0a323064d0c98f932d0fea2d6440a9034a687007c8c18875086e3f5c213857526864d263f187dd05f20ab29a1c01f2686028c43a842723064c7c7eb8575086e37bc3f187dd05f2) (ReplayFast.packedGroup 6 0x588e19c829f07ed564ea5c9592a99334b4a648be0ac432e3459887c917a5587e3d58bcca9db53b45e1561d97362eac5638b10ac370fbc176848cac332f345c387c916553fa60378fe89ba337445815551aaa22d62b0bcb3904522c7a9d8c87b09a24ec2b06ca011aea58345c3561594163124b09cb4517322dcc5e184fb161d584691883eeac1f2da45b38e3115fd58365cc8bd51752582e2e78db8ac130e541cc8b1aac0f2d1c5d58b9b2bee31ec5885605ac022d12b01cb992c032ea45638b0e9ea30ce47a843e587ca1f8aafac3392be957fe0b983f6abfb16942d487a8a9470ce4a5195fb84c6004aafcc29f04393ffe7ff8822926f041449b55f7aba62e6a983cbdd16e64c1c59555f585560fdaaf9c333083651eaaf8c1730e2e1a9aa51d4a3002557be2f195edaabe1852af5d14b163557a62f1955f28c626a40479492abcf2dcc5ea9047165557965e58b2916e22a2c5a155cbab962dd2af1cb27246e2dbaaf0ce41170d577e2248b70abbb11245b955db8022004c19e55d98f622c7aaebc6c317c15756ac48b96ab2b56545d75517aa2e2de2ae9cbe50d862f12ac4d58917b557461b68367077603e2ae7c83f0d52451476852bd912e4af2ae6ce7312a1572e60c8a191c463c6aae4c5130c893c6e1298f1aab8f218ca8a8b331b662d32ae2d5152b4e2ccaae1c33713ed57062d28512ab7f0e3c5a255bda7de4dcaaddc0c10079344e2f48d12ab732d8c5ab86c316a156de0e58646ab6b1c5c35381c30ebd56ce35286a90e5226a2ad8cba71c522c32807d00f175151de58894771ba956be5818b1f21122d9aad6cb9317462cfc68f8b08937b2dc49838b2887b30f644de83d6aacb215cab255ab96a6565474055a9802205acabb8072ab4f103c5a655a5878e052aad1cb5316d256862249012ab3f0ffc823801cab3b20fc7ff94b6a9c703a4a71559ba0ae2b72acccb61165e2f645f1923716ed565e5688a4b17362d9c0c48b50ab2b2e8c3618b8eab2753bc5e1549ba9362ccaac8c44916e9529ea538b269ffb01947fe8aaaab1f09640838ad2ab1b02e401e558b88922d9a549c3cb152556263618bc0ab0f0ec41b55585a37e2e52ac1c7dd05f21f8aac0d563011155fe5d78b9f1696347c58a557d845e0872abdc86910c6215c7c1557996be3a045a35577903a0a743ef557582e2021aab9c7ad17b555c644795670d4555be11d83669b1b1c446c6556d8f562dd2ab5c317091955a64d08b3ea37f46fc5cd55678b4626a2ab2c40507b1558e9e387deaac30a843f1555f8d46557c35451af864246baaafc1cf292555763248d52aab74684270857f0d45364636e8d90aab31caca845557802205daaaac6d31b21554e04789a8aaa311245b7554f9e122cfaaa6ce4116c9552e17b82f105b9552623187290029551e1c78b40aa8b0a8c3f1550583aa5412aa1c84106760ce47085541975e2d2c7d78b149f6b1ca440d8fb49f671c947d954f7866653daa9fc1d11d9154f66d98b72aa7724249e85539a0662d2aa9bc06b10c554d634988850fb954ce5b08e81169153fe2f794feaa6321040908337010d53fe00c855329fd54be44f8d84aa5b2dec5c98e41173554ae36c8072aa530cd419b8e10aa4f3a045a25525834e06a41b65523866a2aaaa90cb451d022d72a8fcb53020a2bf2a8ed3ef23a1546e17f888688f711ec23e8760aa3322546c24cc79136331a978c33725e1545e1fd950aaa2b10141ff8b34aa272d6460c8b6eaa0315fca8084e6aa234fbc1b4550f84764fbc1b755018bc64684a8084e0aa1b218c5f0550b96c62de45ed8be5208e2cc2a84c0152977004ca5d55078f5251d2a7dd49f29f5541604781cd13521aaaa81cf1f10c5540600c94ffa9f21aaaa7eca0329f734b442f8be0a9f306740e68176a9ef48c41b64fc18be23f0400854f5839a021c2f886a4a9e70e6c58554f180221684959c5f1256553be43194ed8d862e62a75c323286d53a6323863f0cb6027a975c47d25d5539e2b984ad09bd53963d98be4a027404c59054e3a7de0db2a70cb6116920c8c1eb4ca199422d2a000c0011465537e0448466a9bb1ef458c54db8bde17c44fa54d9a8fe2d4c7148afca9af0c8c1fd83d6a9ab0fec9694cbf997e28faa69c09108cd53464d484ad0115533e5af85af168d5336a498614a99712ac28854c99e3e52d2a63c3b706d1091e12382dca98b004400e54c397e20e245bb54c18e521a8ca5fc5ef0be2022aa5ec015297700444fa54938176524aa5ccff717c152de2f785f1011152d67ec8860a967399425e54b196c62d2c5bc8a8b166152be0378071088152b65b7840f168152ae31a8510a95307540e68daaa94f0c3c5b754a586720beca51c2a50439528623184650025527e7ec8be0a93b1eac5ee549b96c22d449698afca9330bfc17b87dea92f07540e686a6a92b1eac5af5493833205daa48c3231add523e72987a8a91b226c233548b96522d6c5b8906d168552260a88153033e03f2a43cbc116b62dc45a1914f161952165af8b75168e2f1486b8b10a9074bbc59d54819736173c5d5538ba7162c92a3fcb530b9e2d42a38d471172951f639486a6a8f70ecc92a547987724f3aa3bcbd709de2e22a3acefb179951ce134821ca8e31b0c5df546f8d862db2a36c42b00e551ae2bc84dea8d330741be54678396030408d546580de)) (q (ReplayFast.packedGroup 6 0x2dd478d8b2caf072f545b98f1b16555e06654887b0f160b5c21d577f97523214587577d9786078c587577b8dba5bf2bbcc8930dae4b34bad977b0be238044458c312ef2370abbdc6d711263ca2bbcc5a30d4d5dde1ca8b72aeeb023c00c854d02ee1aaabb9d1350d4a5dc616b976f833601cabb6c7d514795a26b4496a2916711b423782e1035e22ca790c8951e415daeb46854b0fb95da65a0876516855d9e625869714ed5d962248084a5630c8c6e383fb2d5a087c1ea830325615d8e5ba83fb168d5d865ee87cd16555d7e5ae975d97ba434678f95e69adf0c8c696895b2a4243446b7575b811e023441154d3811e534abacc89b22095d5e7bc87d50db25d5a7dec81b1f795d5e0b386a6aeab195408a57539a5a5d4a9b8c5a726e15d4ea769520aea313fc9bc574f908254c410a8087048605c47ca86a4ae9b3a54ba5cf952cf15d263f38f790faa217c0b386ad0d4d59e62a98e952cf25062ba3c23d215556a6ab195a901113cd61d88f34ae8b1b7c9ce8f7921560b2c3ef57438aa229daba0cf792e255cfe62182cd08815cf693b973b838e07440a95739aa265cde42f88631f061fa41ff8b74a4df0044009926f13a95cd61d8823106dd54461d89510ae672f5c5e58b5b2baa1fa442b885ea08b5204822573197ae2acc5ad4c6d8a9631b2b97c823111d5cb622f846119c55cae18c848aa9d7215ca75572980de160c70557279e362f62b92c465010e595e2f89656ae472e5cac4969aae43070c0cb9556ae3f09049ce964eae170ffcb85571d8aea1aaab8dcb512c6e407a809d01307322c82b8cc01328455c5e5cb96371ba15c568918405266d59ce42b96729b5736ac97981cd29255c4ea4c87df01421e2ab88c33b2c994fa62a893e8a25b0ffc42b8d2d12b64c541ea87e722595c3e009801513a95c361909114ac9b1a54b2654eda9da2f82b81cb7917922ebcb818b14ae0b5c145d44dfdaaae00546fe570b86520f5ab84cb2716de3c6c5ac5707a97253b4a81570596e62f0c587970383c625f2b80c3bd09255bfe2318e2d0111019ea8a8066adfb178c35294930c315bee651954eacbb01b4b2e56f9971a599cb4c56f790d2218442b95b8adeb1c9444356f388c21cac4464a7b8bde29eab78cbaf2b2a2da460c8b52a9eb1caca7a56ef88ca528400a801113fd5bb6087803ca747220c9d186aaadd72b5c85c56e981a61312b73c1b103cd5b9636e85e310ee21cc2138fd70b0215dcaaf92f2adc730b437196e198a621da605c39508a2302ab6fce6f0b9216743ee56dd8dc24ecc43a56db85ea085c13556d982ea022ab6bc6650c255b563708872ada7154c04456d1985a21eab67c0ef185954a62e48532a63f4c7c8c153e994ee4fa2a2bc6592886515c2669528ad9b1eac5e25457a8864984a2b947a850f4fbc245425d84ba0a1ab65c38f1b9d5b261cd8b10ad8f0aac10e4f479e8e54a2b62cafd15fe306458a56c38f562e6ab60c7ab17555afe05780dea4c3199493055f9867257e2b5ec33907e942be0ea90aead770bdc1f856b986462392b5bc3231349382e3518e0b0d4d5ad64ab8382ad670a6c1f756b1802a489ab57c01701f15ab61fd83a108d95aae5ab8323167d5aa604e80990e895a9e2779008ad4b0edc5895437888e1f9ca1b56a38bc6184ab50c08b0aad506600d9418ad3f0ef40fb8494ad3b154c53b569b96b630645b85699969e30645b249f993fe1b0c4fc569784760b72b4ac2a318955a4e19088e89c5b0ce471656578676595ab48c5bb0e755a3e4a88f1aa7d34e749f456538132026c238546d802244427c9d6531f2651b2b46cfd710f5594e1f883ef02da4d7e1518072831f28344618a031a5a104c0c788629bbb312c9f3461f882e37722c9c5e30cba594a27bc2cb26bd128e2c9861f094613dab45c19703f15a26979866522815a1e27f8040875b0eac1d68af8ad0b1ab488a568381da4bcab40d6810482312c89a568185ae1fd411c8fd70a964d22b3fc39b15f559f604787171df959ee36686cb11a159e6355819d1ef12ffe3328bfe9e6b08fc79a878aacef03bc1b74bff8bc62ffa644c3771a5a26846448ca2a33b59a49ce919caceb0e3c59b49d7a7c638644eb565d8bc603d4b2e5673880a0c8c1ea5671880a2d72b37cb5d080a2d12b36c38f169559ae20e82cf07dd59a69ce8daaaccf598c5c656658aae4aca7bfcf7f1b65598e5bd86c3170153c6a788c60ac97592ca6056619c464232968c33b25a1597e6b58241189559769ce8618ac8f0ccc0ba964718c1596e11e939cacb317bc35286a302da151c039565782ea318491c83f10d564e74a9581a90aea1bf2b2ac5e3273a18646c48612a8b70ecca2d510f8022443aa95c6d52a551d5600a8ec90ea9594e3698612aca31054431564f8c2618640798678ac9b48e49ce564b8a9a022ab24c54d00293e560388f94ac8f1aac2ba92312c8b35241fa82f7055d590e11d93ef05b959062f7801502e61aaaa6ad4d5160958fe5bb840f1691569602895a4ac7b20fc34c9238ac772e4c2dc8b7aac7348c419995d0ac6f094c58f5635928e3acab19c23b06d55846a7b833305965842b18c041007a1912b17c2cd0fc558b69db83f2ac572e1c5e18bd51c7a2e62b14cb4f16ae2d4471e8b5a9b03227c6c05627969e2c745c28f1b16c95896394872b27760052627c429189d) (ReplayFast.packedGroup 6 0xf0ca854aa3954649b65e98ecbb05e2f6a619cb6316962f24bcc8b9e954730cc76583b9077649b455197eaa4db2d6ca138bc0954730cc76583b915462d5c82ed7cd17892a8e6198ecb077249b4901838720ba17a472a8e89217e5f9c36183bb10ae5cdc50f88c315461f04b5b8b0095472dd41ff8aa2a0bb49b4361949524da215cb9b8a191c464174ad1526daf962e5a765c84f1d962f2c5e7926d0cde60da936d4712a26287c4618bbf16de2d648dfcef316153b2ec19884f1d96196c33791bf0d8649b45ad8bd7174e2e1442b925ca4db5a3c3d5926c9d973b2c5ad942796e25ccc5868f7d943e230c7794ecba92a3b2c36188572e6e287c4618f7d1c8a509caf587c12d6f3bcc5b255eb9de62dd2a13cb1121cb1f045804f7d86523b2c36188572e6e287c4618a190eca23a487285cf1da73bcc5824ecb96a22d9c5cd8b0310ae0ffc3f48861143e230c6a2cb672b166072619cecb1a8a509c61995eb1da62c2c5ac8b6f177e608c5a04ed39a8a509c1c38ed316ae2f14b558b3f16121fa47be55eb8bd23b2c6a2865b0786190407f95ea9da71b0c7698b4716663c240358ab29da746bc3618ed32d332d34aeccabb15f93b4e3d5982c9a8b0e1c5ad8bd717962d0c7698a9f07862ca2619d42718665fbc5df4c33a84e0e1c3618c33179e2d645d28b412a2a0c8c4d28b0b0786578a619d4270eca57641e18d45235e41843f48857214e30caaecc6c3070e57645a68b3516d22bfca8a96b6abb31d94aec8b4716662cec3f48857235e429aaecc6c3081e55ec50c8e65097a2bf442b8323303d509e5a88b9517262d9c59c8b9b2bb2215c61383c3143e562cc088b029d975efc72297b10cb63b2c769cb5b172e2f045b88b4330462c32765d7bf1c8a5ec432d96c31d962efc5ab9229178a2db4b558b3f161254543f4839f284d3b2e7658b5916de2d04c118b0a9d971b0c7658a190f5e5a62765c6c31cca3b4c76584bd162260ee3da8b00af7f5efc5df8b9317825fbe9148bc516da5aac5d18b3f0eca173c6fd8c26af7f5efc5ad8bd7172e2f2c5b88b43174e215c1918abb2fde2c347ae8b84af7f5efc41a885716a22d645a68b330f5e2aec5a78f5d15f95efeb6197bf10721d94bb490e515762c2c5e78f5d306f1ed45c157bfad8660dcbdf832330734be45a358378d86571c50c88e90b9e2e9459d968f1eba607abefc5e90cae1d540e681d12fbe1aaac1acbbf30675b345e058318f822e12c17c7ab17c960b68d78b47162255e4202838d01b245fab61d6c3172960ae5b787b116355dc607c836906d652bcbb840f98176066407c58298cb64d9ac13c7af1719234e18f883b11a60da2c12cad30c49608e1918aba9d972d947658afeb043497c58a581fab8e286447485cf15e72bcc5b4581d87264492c0dc7653033130cbfc5817970660563de8b26b0272d4c5c78ba316d2435c58258119186453ac07cb43168260363d78b36af8f5f1c5eb580b91223bbc43987d50d4d6026a45980783d2579268ecb2d16be2f5c5e78b4716ea3474bc25805b0022d12c01cf3b2ff960062fc97ff81b22c3a911d22316815216a428b9aaffb00642f897890d555fee0cd81a11dfa1a9c2cb875eab6b3c9cb6a8fd69c17380436b8d8319e631a42be95b51c155fe68f085f6afef227436b8e0110e63f5c2bb857d2b6a5ca2bf8c2d927025fc41b357f58f622c92bf9cbcb16865f8459457f1817a03e2bf7cb9717b6575492e4a2994524232bf6cf1b15fd5f16be28be0abd757acbf5d5e3179d545ea8b8b62abd754e48d790612fca1fa40338a191c461ec4af54d458eca2d7ca408b2d168e2dd442b83231a895fa600889d4afcf1ebc5a757e596be2cb4afb8b4716ea08a41ce8970a4db2d7c42b926cafc717a435286a3014a53a2bf0c38b153d5f1ebe38bceafbf029432357dd8b062032bedc3b52fa95f665ee90d117c15f5e043808b011237f2b19d683066e03b4b19939cafab222c44394d31b855f4e1da8ee8abc7578c5ac55298082022ca9457d18bc61b4c32f8612af9f067476856b584a65ad2be6cb25246e2db2be5d7c116a1572e5af8b2d2bee572c44c8d991116221c53d846108be206ca62c013298943468688b5caf930eec64e57c78f5e2e22be2c8991116221c40d972caf87388cbc1570f80225c3ab47c7af16f949b65c495f7098649b4b9b505d8eca173c82e5045965a4114b478b74af832e6c58f923716cd5efe99d8b5eaf7b383c6ae969aaf77242478d57b98c9a5ec2b5acdd5020a0e5cb5a89b2af6f24f448757b5842200fa8ecd1d916415ec62f497b10c815ece00c8114af6318fc0529360af5f2e343de8b30af5b2dec3de8b1eaf57206cbcb42d185a20b5c24857a988c25422794c5e30dba3ca2bd2c8872f4a222ab6ac7ff2da95bcebad96f2af4f0e2c5a457a5a6e2370a9b0c6a326c21aaabd1c105072e0e02bd0c23d05b95e7e3eb821caf3b02a42e783ff10ae218c509832301b623943b688af121623540b087ef28695e6e62586970ffa5582abace952aea1a92bccc44921ad5ba606d96e8a477041c069923aaf2f117c230910ea14f1b0c85354358652215c1ff9315089250d285ad0b517595e5607f8edcaf272004bc8c2370f155e3e5b38b351c862bfabc6cb5716a22ccc5a684fb15f95e2e2248b5caf13168c2ab4d3d9a7a21eabc3cbd72f0b))) (q (q (ReplayFast.packedGroup 6 0x25547118c4912d6049c9e8847100862cc41818dcaaea73ed458a574f8b9e078c08283931bd625444aa8ce1189224f470781270c5612e40218e08a1530fec19185cf03c603641cf90d723b64354226844b1286252c1bb8d75139e25a47928473182e0c34854567981f62e7c5a58bdb17922de4a13884f17ca2d8c5d784491b822c5433795cb8f6a2e3207dc47b01f62d6c5cb95d516e22e9cbde969b0972287c4618bd72b962abc5fc8b28ab972d6c5a18b71174e173c1c49752a167539c3c24ec5ac1618ac0de979c81f703ecc0890b32f3e03ec23d8ec50776572c82e823f2cf22f0aae5d5cb2e9e2eac5b483ff208e5f2c590574fb03a1b0c60c8a191cca388c17584b90f1208fcb1387b52f09572e36188571752540cbae8a19047e39943c484b905d53b1607d981d01f65e7c859867319ba5d3cbae8ec5183212e450c95cb1c461ed4b1350b381f642ccc08cb4f0f6a2d7a859d79f01f611ec33e90b317021ed45e2575390ae5d4a859d51510ae1b0cae38a191426287c73289471c462564461981116d22cec1c4844918ca395c85982c1203e535cb3982571165604642b86c32b8e286473282eb09721e2410f9811303b2dd43da8b64b023215cae38a19128e6044767cecf168d6046a8a8e56afeb08e464b57cb847e59e69c68d39192e20fc3fc9678af3f03ec7d257838f0a5d96a739437ab064d5605087e29f4b3e945bd4ee58786212a762cfdb18325e7c50c40fb81f63b947628fb587763d72762c47b2eca2d4c5a88b4d28fe56e457e8393020a3ed441f85f10bde270c11c8ec50f120ee490184b9163248fc2fb8253108e26744458c2f26a93ed623d81211f6a5d34420833713853ed623d97652faa564c4239203247d3b9607d8b4d16662d5c5a88b5f235e2aec57e8f5d0786051e3db8b1881f7215c23d8ee52e923ed442783872eca48fc90180fb078605040a39539286e1734ba7975392e241f4746574fabee1b0cbe64e8d9d1a571aa1bd5392eca5d4c420974d235e545421e88572e9e5e0c0ab8ed102d6067419e8c2b0026085440e8787286e223abc1c6a50d561ab42a895c70a2e28642988e651c4612e4bc1574fae9a5d3c3c387890fce3de425c96f702ce06ac50c86ad2f3f399471197839c1e568aba9d75312a25e0abb2cda70b921674888523f8a7214ec91f85a72223534c4474fb588f65d24772866f108e03ec7da883f0be217bc762938d011602244fe801d010e44427dac1211d12564cba696b51082514c19b8fb5007600fc04489fd003a502c888c3ff208e4442ac9c121244e5d94bb883371da201bc036819d1012564c35157658d4a1aac7ca85750dfa4e0c40481a706d20cdcac9d4d10f09489ebad888f039a541435286ab1f2a15d4404878481f75454bcf85cd0be217bc08b959301f6111cac897f3111e093c40e9765010e489c3c38f790faa059c35381a303ad489e8d7821f046654e4be686c31576339c1c58b1a81f7215ca8a979f2b2603ec2f785f12f9646bc21e83d507ae0a4c0ab97f5111e093c40e9811211e448c91390d7010960468d797cb10ae54541eb8157290a045c0eb80870402068c35387d50f0e1e1411984b92a725f34c0986c305d63574ae357f591021f943ef86971ef206acbf7c1c703fd564e8d795932fcf286450f89471186553c58791db16e55e7ea8a979f088e223cbf397ef2fe65fd4127881d2ec95fd68d795932ea628644b48e65128e553ca768dbd23b62da2bf9c44915fd5fbebad816702e25d347bc808710825fae10a8786afcf111c44786a50d5615d437e85a303464c7440e88412eca075c0618116af3f5f2c8d7951510ae52141eb81572f3d5f2e42b895d12b6257c7118969143e553cae395ab0d862db4bdfcdeb16115e7e8d7951510ae19f435286ab0d5a15d437e95c7030228645098a1f1cca256446183d507ae553cc098c650b9e36f44748aff0eda0e2497188b2ae935f04975973387863d72975d58b16ce2c0c1c992ea9dcb11ec425888b110e410cbea8387088e0bfc9758467038e073477283b904d25ad441f85f10bde021c11c979f0f0d5ad6ba695309dcb0e1c42b843d078a5ad42e685f10bde03ec04382330f0e1e247bc9749097206ac50c86ad1dc95ad642b86a50d561ab43ea95c70f0e286450f821f128e230cb7d555590820d543c4531d8d4a1aac2ba85572ffa3ae2975cb93171e2d9c5819125154724246f5447ba4da2a8c23d929d8bd2194c3209215112e30da626d365168d11ee551929d189a2f2c23d8b830f6a2f3a626d2eb15464a7423d8c4ca5d73b9c551929d08f7228c334885307820efc02692bd1b325d6422f92eb08f614dc2e080152aa94a7655195852d6a2f2c5d285cf263a19b45858b6f16b20ca4aa8839325394c765518897179e2f2c5518853070e2dbc5ac88572bc60ca4aa883c307722c2c5a08c851c464c72b5ad6b5189a5ad477356c3878635dab5bc3ff10c228647118deb86520e4c6f556b5a53e2a8aaf5cb190f922d3a94ec6690cda2e0c58584ef253a32126d8c4ef2d692ace1c4838d15fd2a8e9368aa31132222c22395eb070e0ed41df83c120c25a3c55995d528e21b0cbfa4ab3a0c246bcc168ab31432251c71197f3203e094c58b8af9080a36c2b47cb9516722e6c54f8b1eabd733a45515495af764f42a13cb7917922d8c1fd9799162a) (ReplayFast.packedGroup 6 0x284c50e8e651afe25644e782eb0d8a319445488af115624444bb890b305e158c28d84c70c5616c40db84552921612e07d8b9d16c2612c00446c581b61b142fc584b978e2eb42e7983f17ce54645f7584981b617e2c23cf2117bd002607d8bd916c20cfc00494e3971651a63da8be2a40f299490353d3879a4f4a9d2c01727490c06180824898cf0c84633487190e23f2aa30c33729c551261db9448a7e317449f853eba38a4faa73ad4611ce9367e40a96f5127e3564443872f28d128864508a211b3e33cab8fc815112e221c38a871f11120754a34c0630f52019417b87e5293215dc986509586fe042408394688e73026439c5057a0ae4252903c857240d5bde2f1971ea107173c84150bd873e42f228dc0390a3528a61c48a28aa53216cb7b5503807654a27fbcff72a054e969d2817c83130e540c4430194220c02536c23f14d95a2632f91ccac8b1b74b44561b88b2586a9fbc3332c8921c643893f6a72f01c49cb50a38d8a428a7c8c3331f2149be00a926eaeaf1c5cbab561180e25842a71c06f29c557a630895e8b08b179c30a584380365132a24c5e128914fc642a93f0aeb3006c81a51818d5e46029b6c72526d916be19185aea2970c848a5507b9cea41ea7a3c83f1e8d515e2f09456adff2074b7f56798e425d62ab2c3232ac936363248d8ca9ff53fc74a549190ae5242aa4c1d52a9151e619a9478a787226c9e153eb85b64faa9aec5e726b94bee2f092faa723160c9c851b7914246da94ec4692cf11c46388929cb0831c5496656a38dba5a8aa61c33f298552ae2d294aaa8030cd4a00530381224c0a925c6112495375e2568dd6a38b0b6c8e2583f86461b0c42b8dfb1d01304e1de8c12b05f173c6dd873b0e8a1c240f24059889a077402c58258b661ceac05c099013611ca004c519001203ec5a48b7730166094c1750d581b61b1486a5825a9862d2239cc1dd0e726092c1ec709306f077439f582f97c60fec1918b9d175a2f645f787f50f0e1e1410f84b9099e13641a4894b19da383c35697730be227dc11998138f6e2cba004c0fb00122d6c5b085c58f662d7a004c0fb0cfa002462a8bfd0b8a2fdc1d0911b2b2f53945ed45c5973e2d9c59c83a12b2d00265358ab117b22e745e38bad16922f9cb1f85cf0646171436188571432284c50e8e8d1cca42d44ac89cf093e31942fc87650eda22d4458800901b624e4486897f098e01742b183d90e8a06bc0b0580b81f62f7abfdcdfb2b8d5fde9758b9eafbf1f045a757658fea1e14bb28786afb70fec72b57a58fea5a043c356b58bde325a2eac4e90ba93e864368fa11fad58c65c78b671bd62c0aa7cc577100d382e12087869a8b1b5cbfb8e0110e60b6c7058f232ff610ea23dcca9131503ee07d8891109611ec98f97da88f703ec448884908f6212c777888b05fe111c6a293171036119c0e6980b0d5a1b8437186d70b923dd461683f9131653e41e1866f1aed53e68d78673290a58c47b08b5129f22ccab18d1af290a3d846cc94f9167e2becba78b34a9f3319c586948b8f562c2a7b0d813167536665c98b8f16ce2ce45818d85a29e24247d74d4581f62244424847b1096222c77797792faa370cbad8d851b020efc1e08d9908ea16742d19729009a19cc43b8535300653e46c885ef0d55064e7b08b8e828f051c5af40fb81f64a7407d81931132522a0c9cd4501f617a40c99631108e5ec47a38840ac6303eca45c84908f7221cbd2888b1bca2074bef41939a8a03ec0c9847b108e5ec2a13cb9f284e2d2a23dc0fb08f6064cc1797a4832735141c380fb0bd211ec32b86410c7e03fc28184ff26c25ad4420831f018658c410a82190f121e1c29287e70ff21f54447844703260a2ca9c95172a725d34aea8bd72d3601aca45574dae9a2d345af8b19081e094c1878a28ae9b3b5c03356b5935246142ab4f558f0a3d5425b5699ad321ef43da8b2cad332e243db8b1cab2748ac11f8291051a0c5c1354d459a8a03ec23d884f0cb6212c2f488992b265ad4ba688411b52514c9ac4d4599d2351407d884f0cb65a645b18bc916f22d2cbcc8b14afcf2dd455d8b10ad3303ec23d8d45109e196c72297e3235e1ab4c1797e7168a5a645ab57e7a35e215ca8a97e72b8d60ce5b691db161160be2f4974d1082325c10a833d018e030c69a851326b135165cf8b5110ae03ec427865b16062e4c72297e31a8a1ab44b48d2d2b8d608e4518d22a30b15dc3c240fba30a349407d58118f6e2cc2be2c7b716415ef63da8b80a45708e4915579f8f6e2c7a8d8c6c319c234b44cb8e0323621dac3b680d111515e762bf8784ae2f575458688c191823a028c2c0fb1a064612920c3bf028d340e45192bd2eb2221c4248c2908be19a46814c6781b20e34633518581f65f148d780fb1132222c4438849109630a46cc845f08c20e1c1e08673230a206cbce5185878201348d794b910462d142ce853509722ea4b3883c1070e46149208b0ea30b2e4cb8b918529dd5e76b8a8015254e281c0098011211e27e44d289fea0fb036473289471a3e41f41a85785843e395aba9c66d26cd03ee07d975308f55a2e3af968b0d4d5d4e44b88490cd24af444382ff2faa119cbab87850f0e539c9aa567995660e4c57d40fb88f603ecb3c975317ca5d76ae58bdaaea72f945e48baf16f22d8cba98dcb8892078c08283931bd6)) (q (ReplayFast.packedGroup 6 0x38f44608b8720862c3a2d8c011002a5ac40098ce313f2007471e88c1236e410c84740318e561ca43b286ff126a16c4448879300622d645ae88b9266d1e4e5d28ba91172281a018c7651122257c3c9803092bf2594b58479391221d943c9895f07f625dc77288b92bce2f724bbc8910eca2f3c8238ee5164d1e4e0088015002600744ea89f520861fd48db88730d5a38f2018c8910eca5684018895f0f2625965df88b91785257e5b988b916dd1e4e3b2879311722c3c5548a6315d242a245cc7f5103a5264444479396162a8452d8ae1215100c60428011002a5ac4009908f136200c44b290a88b6324d439587290dfe16c45a9895f16c516c63b6876b0eca20e4418867d0b62293c54a8ba316d25bc41fd8a191426287c4a38e2312b2230c72b914b1b9211241c482c103c222e43c945b18cfa16c43b6876b0eca25dc9e5876510722bcc5e1881d1d1b2db482e83c308923d748968b811356582a579c83710620cfc36195c71d1a45dc50c802715d739946bf851b0c4925de0428011002a5ac40098ce3214626c401889f9003a25944bb982e8b6320e4575919505be16c45798ba28b63417c54e8bc514ae2b745b68b090b621b34460505f8eda1dac3b288392fce1b0c460919922ee2ae457f8a79146607740f0897720212bae04296b1211e2aec67149358e561ca43b28b5117322e544e0881d126a2e7c448925e8497002412587290e56025482f889908be2bac444505f974e1cac394809516b62e5c2e78bc1307e2f6c4488bd720be2f5440e925f8fea2224a9a8872a0bf2b945ad8a5f154a2dc48548b0d0b9e60fc5ed8891067e1124168cee53011092e00482d10e561ca412593371132117c444881d16b941666ae885e84971ca439595ab191a092a6c1ca0708be497a6c0d6b11a2b117c444881d178532361e08ce88867117c6e2424b91321cac39486ff067e32346c1900304963454503424b9b0254bc44c845f11120bcc2498491077e33cc21991c5049615dcace86a91e7630c268acd0f211d32361918899191a2e8c5d79595140e2c14202845f01b23a048cc888914320764179894720b2124a646c899191a338cb968d15111132362e7832310ae265c4d5905f191956ae44c94dd9382117c444881d1731417e2e7983e9383004400a905e85a3002416889c12b562d8c44890431dca53745a755ab85a22d8c5a886ff15fa2d4c4488d0eab430cfcbb1961caaeb2df43da8baa9383002416889c12796224482194279dca5a629e5c33f17ca509c7ae95caa36f004400a801313e5270600482d10e561ca44e086ff232a22448db8f272daa0fe48db88912c024afe3fa898aa36f224419f91b71ec2281c223925fa79622228dbc891236e2bfc687cac71a1e31ea8dbc3fb2c3a522c1fd8ac6a32b2f245bc8a6f15ea2ebc5f28ab521522c524e0c2d1173e22444e090431dca5eb282fc01313fd3b161c48e570696089482f4d99b04e2f4a68fc7b1165527161fd832323b62a2c57c49c1867e562c6cc42d185a22d4c4afcb5110b656e45ab86ff169a2d7cb14925f15fa3d741e1814685a3216c37f893505a2257c5d595952b562e8c5b48a19143a388c4e78e4116fa3d741c383c32b41257e42b832310b6173cc1f88e5132e2f1450989ab2c165be47ae83c32f9924d6ba48fa48e1f006400d833c88a715f42e442d190ae0c8c42d833f05a2173caca981f17450b4619f951510ae0c8c472983f128660ca004c0fb17b2002438789350cfa1d945e891b717ce2f7c4188be316c2226c22981f705a21d7433587b517150b4644d86d92a563de47de979705a21e1a229c40506462eb45ce85cf15e229ac58980d918ae2304082838d158e319c4a186cb0d9a4c042298d750fde4afa49ac70f001203ec49a8bd1144203ec3878009175a2e745f38bdf16c20c8c2e7885711ca284c202889b16c2215c43087e71f7a5e5c445434f81b2347c8ca834e8e1f002438786d701f624d45e88bdf0fea28f249ac0fb0ee22fba48fc66b03de1d72471ce9513ee17c4aba470f81f6238c5f3870f16ed1e463c8882e9173247c4af88ae8f27242c49a81b707b11c3e07d8bd916c2215c0048733175a2e742e78ab115e229ac33e8be30b62036c3668db51c9916c63b6876b0eca215c2e785b10fde0c345328a191436284c6bf8ea712b21e4c31586250e1e16562ca858d105d1c3e0de870f138227146a388b9036e112ca6b497794ca28646bf8e6500ba173c2fc8c650bee22a44bb84c709de3b122d8d82f0d9616c2c17c85707f60c8c2e78db31432284c7328d7f12b23194457890b126a0f640db8161037618a22d8c85707f60c8c2e789e1116e23444a18947121a24c445489591aea28641ec81b721f228bc2d849e191a22354454891f12bf034c1a5834f073a08b2471c0fb16ee03ec5ce8b6117ce215c1918bad0b9e265c4d588e313c220f44af88e514260fec004873317b22ac45788a6b0cfa218460c8e4d0ada60bc8d488b711a22434498984b0b6213d42ca8a2f0f3a06dcab2820b07b116c61fd885710c230642b683230b6206ec22694d6b0970c8c2e78997135620f44af90b9036e1124a6b582f81f62f8a2d8c70f1382271461d88b908960ae2004c0fb173a2d845ec8bad0cfa612c3b28bd1001211a4a8c8bc715622bc45358be70d8610143b6876b0eca20c42e788631432) (q (ReplayFast.packedGroup 6 0x49ec8da956d2e1e4c86a37833b02ea4c82ab6c1732bea53728dac4632942119400a97e8a36356144218031236a2a945728ba717822dc4aea8bd7081e1fa44348a191cca251c17591b11c0546d63d591b4a9bb023439595352e4949be2318465010946d65d58bc516ea5204ae9840f236a28644348bdd0fce49eca6e956d24de562640e92acaadb023439581732cae57d400e95358aa65902a6ec46308ca49ba8dac40f155a39944a382eb236a17e2a37c81d05525bfc9e5c5530fc949ee394824f0aa2206c64994bf29821aac7ca97dd07d61f8292fc4632ddd496e7e68ae2a36b2bb48d8d6e91cad42d67ca97dca1470e247118d7f25be42341bf958f0c494116b74834890a70c8484f48318cd2214a3a5d56d16dd00c6418803100122d245d68b61214654645ec874b17be2f8c5f38b9d178e411437f90b5302546663618ce11a5a49ec175519584a6215c2e78397020a46c486ec951070142d61d890b52f95411641c86c315622bc45358e3d1716411458987b7076642d4597504590ae173c82250c391165eac44350b5847e1e24915938d099e570a3a5cb9d178e2d84851951917ce1b0c42b85cf06525fe425c874b214d428e5ec984706522f443b28b9d17ce215c5f38bc721ba2f8a82ec23f204f48ac1774831806200245a48bd9175a20c43b28bd117be5e945ec876517a22ddc5e38b61173a2f9c3618c191432399471182eb2e4e12e45fc8b2e906300c40048b4910622f9c82e9026a0bf312c352505daf4a2f7a177c291051a0bbc135502780622fba746c1e3072637ac6f0897c906300c45ce8b6116ee2f1c42b86c31832286419490b4806300c400488309b8b094c1cb8965820a3f8a4afc7290e5622649538dc5224520c66928830917339942fc483181f61ca43958899254e448c8da8888806303ec004895f00622e5c5d38bd716861bfc394872b012a0b7c4188bc116e22b94552958917b65a6c50c8a1d1cca35fc4e78e0321724214c1e873b0e7e02a42d981e3204d00c64af8837001200c45a98b3316ba2d7c5a680fb0dfe259435695b91122460a018c95f001203ec37f87290e5622e4018883191224c7cada9474806303ec39587290dfe00c45d18b6917562ebcaca96f107fe287450f9047139e230c5908e411de60ee44278b7d0cde2c12018c839106e20c40188e8d16da290c5448ac916f22dd43618e3d16ca3ed457f90459c5246c44d54e8d907241145e196b11792112440e912d1d1a2544bdf5045906e3b4c5f289d5162a3ed4ae54ed38eda1dac3b2883710620ffc3618863143228747328d7f139e0bac69d8e032c1646f485c873b0152159481e48b994762b0459d8b39167e2cd4bb48b4522460b7c7698b4b112222e2769c76d106e20c41ff86c310c6286450e8e651afe273c70190b90c4a60f40548ad29c4344b44a8495f8012257c5cb8bc116e22d6c07d86ff174e2d0c1988bdb11224c7c5ea495f8012257c5998b5f169a51fc5a980fb0dfe388458c87c316b22594adc88912b6925964b28b569c432d345ab8b5f16a651fc1dc884b112256e44b2d6291be63ed457e495f8012257c07d86ff12ca22447108b3b263e2ea2710ce21263e38146208ed316e53bee4ea8b0a9da7173c5ee89d51c971edc57c4e218b9e2cd45a387b7162e27547728afa93ab38a471c8dea92cb03ec37f896491a7338469689971c42234a198c6c30b9e215c60c8a19143a39946bf88e9139e34ec1758e03237a3fd4198832f210a1cfc45481e311d603724b2c96516f22d2c5f287b71662572c5e48baf17ca33743378b151b9649b24b2c96513aa2e8caca8b7d17565bc4579ce5d1c81275642b85cf0652239470d8a1309de5be24b2c85712ca4114a9c89d515d72da491b8b2093ab3ed44ea496592ca2cec5d18b692de2337450f866f11863b4a4b2c8570b9e259466e866f13ab173c42b8329136223945848aff1426430a4b2c965167d26c6194925a92ef215c98a946f10bd259636191af2ff5257e004895f167100c60188b9e92bf00c45cf8891263e2e62018cb9b1f624bacbe0866f19b90026004871500622f645d68b9d0012257c3b2896517a22f1c2e78b6114d61bfc19f951917ce1b0ca99917715d628624b2c03117b2257c5ef876517a22d841918b9d175a173c5588af114d6002437f8b7707f61ca43958f03103a0b7c4bb87f52ac655dca0c89f717c6029ca618449208e25944b389430b6a229c72b4977978e2d845798be692bf00c45e38b61173a257cc238bad0b9e60fc5f3495f80622f1c5ce8bad0b9e2d845ec8af114d6002437f8b7707f660fc394872b1e062f9c16f895f17be20743fa95632aee50644fb80a7089225944a190db1cad25966178d7525be4234312825715a5257e5f7803180121c540184935877e214a168c89d2391092e5b791db161500c6004824b00622e9c4af8935172e2f04394872b112202545eb82d1179622e45ea42d195ca2d6c52f8b71154a42a4586833f0ee23bec40e8889088e0b424afc031174e2e5c5ad86ff12be2f6c5cb8ba71132392cb8b495f97b656245e08b5b14be20dc4188b711b6628648bb8af31cca35fc312858b15bd1e4e71c8fae8b631fd486c80a10fbd00c637f87290e5600c444c8d830f2616c449ad52f262e51d23c9cb5d08664cda2d8c89929ba16c422f8889103a2f845ee94ed1786) (ReplayFast.packedGroup 6 0x3d3e70881151e9d53a62f494e90d5561565b287af16dd432e5859855168117fe86585feafd325fc26355b58bd218fc32095b50a065fa2ac2c5e90c7e19040529584b0ab0c8455d58538a7214dc2bc85c8b0a3078c57c5787af0e2d7ac27cb5717262db45848b3f07f6476ac26cb6707262c0ac25c3b920b9611e5e08ee7177d60e65b38dcf167160ce030940ab05f5a645eb98279652607e3e78b84b0270abc1f957e9813e46ae35591ab0d495f9e5b98bc32efa421c3a157cb87120e4458b4dcf8712373abe0c0d926095bce2cf86aaac5712ac84955cb8dc6312c6548faaab6b17a431f86410962561604f86aaaa5f0bcc14753f585b611129f1d6e32b39360e31e814c92bf4f8caa24275908600c413a895f113211744458dd10e52360a98bd5cb174946d68bf886298c747846dd49f389ee0fba4afc2751a4a27cc13a88430062257c631889908ba222c37f8bd519d20f04b0f96069b0319bc5c34c6388ba226421088bf0dc227069fa887092bf27cc13a884300624c5c44c845d111649ec99095851ba246d4b7c86ff12be17cc00a96b113823b24361801118c631ec01d91b7211e0f04337948893e709d469289f293f3212c42483c10ce527ce4f98b99108600c413a89f311325bcc22e888b0e52360413a952f13e62264421803108ba222c37f8be10d862d145ee962b22e631ec58749f384ea54bc42180311132117499093a31ba2093c44591230be62704671801500225ac437f801d13f238f463d89f322e627a2ad0cdd12a114c1e5b9977d260d536e4348be0a63f2f34ad097c684eb09d4a6d8d7dab6a2f324ebc5cf1af9188e072810d019509d6a6d88430062188c98f927b04ea17ce9908013294255b213ac623108600c419988410be2536c98f91b504ea17cc4eb57bf8772502a98fc891263d5eae6368072ae5b1cacb9254db908600c4311972d2c020ccc42085f129b608e4bd5576380de5d8abd5c7870f121604b1c976380da2022b96d60106664c849d1965f04d25cb4ba4c33304725b1ab96c333108217c4b2f8275003a1edc4e857178b9e1b0c6f9565f87724e328f5c333246248d41b4824101de01ca8d8c7f52cbe1e1a311c843006246c4311960117524c84b8b8465140e1ca47de85511036221c3fc91eaae2f4c84127956d140d4f8e34d83f28c4746c442180310c4658045ea93a3a6425be423280950e52206cba18551110e1f9464993e327455be6990824f2ada0252b77c40b2021188e8d888430062188cb008b730f3649bc394881b2e86154444391eb992620ae3f294bf27451e6e990824f2ada0212311c79b143246c43118b3f108600c43f5960117925b746124735a4720aba311c6230e6a2c5c3db8b468e6b210c01891b12c02188c3cd8a190e6a47ac361882aac3b0f14425525999ca40428f5d81117c93b3e2079088926f103480846238c463b3c3118a3b15021cd43cd8a19139625ac8d88843006258045a3973316962bec36181e30e8a4a7467289370fde4962672c44f061211c2311d1b10f36286439a88430062188c3da96012ba62f94415c7970fce28e23cbc40f0f0e1e1425c821f05d6339472b46238e6a1e6c50c89cb12d646c442180312c3a580442183210712188c87f8a7915722c4458a840f0d8628e486a983d105220ac3f787ed0e7611b461d8707089e305a311c1e3073e03642e7810512fa47ac47e8c2f1aea18ac3cb862323815876b009733171a599c51c87e7170e4c847de8787236e08cca6e479b8e6a46c442180311cca1e6cb0e8b1b2c531edc5ba561dac3a1ed45ba561d966a2d94b998b6d15fe36f4361960116f141f66d385c88f3758a439a879b15822a0459f87b70f6a2c5c59b973315f6078c6bf8e231202173c94e81051c5218ac51781270e121e5c0248383118e113c46e479b908600c48d896012c52240439a907d0f6e1ed45988b8d2e661e6a83ed62923621cd4207961d0f6e1ed45928b812e662c241cf907cadbb1f9c5e193211f7a51bcb58561d881e251c732961cac531cd48d88843006258045f28bc51cca2d1c4a3840f2c3b0bac25c8e5b1cad4a4e63c8afa9ba31cac4b6c46511151e6e58a80d9073e5c0a39ad1b1108600c45cb873512d62d9c5cd979f17262ce4b008b9f081e2e6499087b516f65ccc5818fc9088e093cb0e4735972e2e6c59c8b671c4635fc39a87b70f6a2c7c5bd97330f3520b6108826a8f37203c581839f0f360c8496b8c848f372c0c19090090f36374239ac843006246c45cb8b6717262e6c59c8a9115a2292cb008b9f2c525b7438387090f6e1ed458f8b7b2e662c0c1cf81e30e6a20b494986c90d8e239a39ac40f08e625a44b68d2d1d4e28e439a882eadbb5804b148b67173e103c5c987b70f6a2c7c5bd973316060e7c0f196dd143a287c4e788c328221d0ab6ecb03073e103c43088351afe388c5818dd10f2e4022b60c5b70d8e1cec72e8a38ac531f9c5cc93211f7a497cb0ed56d1381580644895d59e4e5b549d955cbad822e9aae1c5cf2d2547ae27d91eb217146c68d8884300622244ace96e32b862f3249bc1e3307a404406b89371c05570e8d8884300622244ace96e32b6b56845ee55ab9b82343c2239392ab431eac5ea559dadba21ca8d8d1b12b1f60e45a151b1908600c48d88be12b0b49ec9908ce328df1194ab651b1908600c48d88bcd236b))))) (q (q (q (ReplayFast.packedGroup 6 0x22643959104b17f20648bd58bd8a2252f2c5dcc972126090c03884de9a8b22746a2589b969e2d7c3e78b18b12f472425894bcb0271f9c3c2949eaeeb20643f2572da03e2d7a731c6ab0d460674bba423781f608dc047872b08ca05cc6e892911eb64af444896572e5a006c19c884107e20fdc2f4989b042e1094c488fb51cc55cb60b984650e560234047972d0e6a17bc19986a531363e54c094237846e03ec44c845d25224eecb12893f0e5252eab5ac01b002614446d24fc78c7627d211bd6b50e521c9437f823701f63174c4b8019067605d400896bb1042118c99093bb1ad2224417a8fc70f4e13a42888fb5173205d419d85f10232032c0668ba929da275a62ec339002652844108c5cb12f5ad439480fb312e6154c4a94bd1a56005464a84ab0f4662e61309092b16f118c9dd5897ad6a62dc39480fb312e208499087a304c25862c5bd6b50e5203ec7af9897802a61527afc8211ebe0222b5ac23701f6600cb5a80fb3006005c2f8817518c20044355881f0aa2150c7779896b007118c97e56b581f662dc009881f230a472444780830422600cb5a988ab00762dc00980fb103e020cc019184ab5f2e4cad78b9ab16f03ecc5ad8552cca624c97e8014accb207c28587a0846f03ecb8f88970e2a4af46ab8463046d0d861b0884e9f8f3f147e39664b167312c7e358b1958e2c22c57c08d010e0cec39a5863b0c62f4ac56c7e92501139e2bf84e6b1570994afe58a98d42151cb1658a79756520431247358e6a0fdac52c2f505f21e8ac51c5a50b521e82c50cba51f5e2c2a4a9d63d2a550d0e4a98781068623a2c4fc2170f4562765558553154d22f60ba88bd18c1626e7e38efd1f8b01bc7e2589996da423459f58979f2a1bf415781a925a15ffebff8b44ae3b154440b8c92853f0a7c1fa48bdae3a22f2c4ac5ef0be26152c49d4bd00c632443d15891822e623e10081d6b11b1a8c3528173297a12c4020559dab3a2f7260fc50b183d61e644f8c28b0ab00fc02087a4b01f00540099866b007097c6bb5801980e35dab24c091011e17bcb2486a2af0b0c845a0568b802a58e60098041283d57fe13087a4a83f507c7fe4f938a025d6262ec7a304c6085caff806492bf1b849d98c4b0dc630b4151895e87cb317441f8f930ff6152c43d83e50d4d31764208ddd18ba1ff443d559d979a1f045c354bd8f4a2bdc3d042758a22301c13a53ad8a221d5464b51c98b46167c3d051858f46169c3d24f6b9ed64eb43c24d99b086572ca5f8c610d4a1a8c0b6855129a261aa6cbc69902da32a43c2887b09b24eca3aad7b50f491a663538efd0ae6461213ac511007e1e9207dc275112e472407d4237a94252f207dc2750e2a03ec3aa8237112e221c95e846525221c4494c86991b2e206c2d1859d2d161b5436c952b300658e411d8d709b2f119423191b72e1e1ebc04a46998e2a221c23298151036168c2ce949f10065a2cc2a8d990d5a54acc07840f1472286450f8e65128e230c94e8b990d321aac2e698008d33111c1f583df08da0c0cbc282dc846f08dc13a871501f64af423284632522225c44397c9009e612cc3c85a30b3a5a2cc4586d50db254ac2f8959c846f09d438a80fb0eaa4af42329291112e221c3888cd70cda605440d85a30b3a5a2ca95988b107e17bca5f86991b2e08dc14f878b26960fd2c45c6ab31130fa4420581588ca118c223912324be49bc6718a07302a423ac43c4ff26d22b9c020483191460ed4418588596561edc5ee58838f6e2caac40c7e7293160562078c66a5f34be45a1534baec64fd26b4c33b1ad13dae3c4909314e24d2a6cdd40b04d608cc7b58d9b052135c66b88b83302a2f2ac3fd46d2e1e1f248db587d85b20922c3dc01b212561e68db80950f7a51b2c3bd3ef085a152c3fb9348aad70efcab5587585463de43f15871914630a2c35d4e90f0a15dc03957af97aa2f74af8c7b5170d315e1908c56ab3b0904b1c53e7aa564f9a3a5c74b16e153a63c482d90f094c7e19083892369429685283f6a4f75ebc5ed4fb39f6605ccb2b95f5010d3ece046808f2a691d5644e86d71c02567445f842b276615f4634875f0eb257c433681f884eb09d42f4872501f61d5432b8fb30c82140c27f8c3711225f8c76484632cae2b9cc33475584ea1c9407d92910ea9489e22e888a8eab489c13a872501f653a43aa927b263d1d5613a872501f653a4bf192270bd21d54990931eafc7023c49d84652ada5d6aa74c72511223bbc9f1888b1ba2370c64885a329d1489e13a872501f617a4b008ae72fc63e54913987130d661cca6e8754b0d709d439280fb2c025f8c7ca986ab0e717a4420824f07d234d2c38d601264261aa913c2750e4a03ec2f48ae72c0260a4ac2804f244e61c4048826b2816211cb7a85a30b4e53a2c38c7250bd21d542318f4511162bdc17992b8a44f2b9c04794dd244d36666cc8bdab0df01bc036880c987b298c5548ae9187961b652d8aa115c230f2c35d8690bd22b9c420833304861e1ac34c5831011619e020803d0c8d61965a58321169637dc58a58638f822e32c30c26b051d617e2c18784b0bb023c0468173010e590415785752c5921c644f8871117d5c8eb918bda9e372d5c5b68f1b1649616e5b18b791e362cc2b5dd6bb07e96166320863f021e13fc5738e10b0af5df439f5855b0aa2dc2c06d80d1685) (ReplayFast.packedGroup 6 0x27f24dfc9670cce2d2c9b395168bb7259c33389bf0bb64d9cc648a8f9a3a41842249809141f1eacaf149bf8cce2f045e28b5726ce5f322edc9670cce178c4df85db10822a6c30a80e701e20cf44f4cf792ac5176e33386ff0bc62a3c4f48b5316b62d7c5a78f8309de176a4f4c667151e31d454785e3286a055c54d86a8937f199c5ee936721a1259e33393648bb74a0435695ec81c3092443f87250dfe224444b8d330bc6567c0708a9b22be176c368d81d16e1176e2f18d330492225c44886ff0e4a21fcacf80e11536457c2ed8b6317ca2f2458a8baf171a078c6f585b9138e1d0a2edc5e30492225c392887f2b3e210418f85db17462d5c5848deb089238822edc249112e1c94a6785e31a66224437f887f2b3e038454d915f2626092444b8725299e178c69988910dfe1ca4395887f2b3e038454d915f009e210418f8be910ae0ffc2ed87e72ac61f7c1498a0f08920f544ac89671de64a8c84789e915f20bd405e92b93089176e027983b1de60e4c4b589691c4634b46f589a12b46612c59d40e18e9617d433e900916c62f2458a8baf0892078c6f58d8513aa3a344aa833f0bb6273c39f914323221b4407088f3137d4026a6798cd237e40da310ca191a5a35fc3109008a37f5adcc6591bf16196336a678f830fd22efc58593e3174960eec1d8b0cad6f2e8c5ab92292d6e2c22989cb5316b62d3c9898afcb1974dfc779559f849222446998be12b3e2dcac64c5e3318b198c987559f8492225c3928d331122567c8d78b5d168a4a742248b0f17525df408296e4b1032d8cbecc4491b0946fe98a8a1f11861eac8df559fab3e5f64b98804f3095567ea4f8be116e6567c5e157318cc63372acfcb5d262a287c46195139de62c3aa67cb11178a2eac5af93e395463bca945cbe116e629ee868878092132c345948ba716b62a8c557478196222f145af978712123bca124c24919621e042f18dd127c64c845738a7b049e544cb7c4a7b8f02178c57393211ba229ec9458cb11a66533c443881b012a544e008928fa36e005494754cf8dfe1c9439487152a9249bc04a8011211e281c8db96b1003a4c4e0f184ef0b72402473c8742849329ec9458cb10f0234cc2f18ef9195e567c124888b110e111c40e88491096119c32f8387039a1aac35296691b0a1f543ed86ad0dbe182cc35874b087a4c4c18182dd043e4fe4a2fd5132af21fa4bea53f9a35e286450f894711866314aa75313a00625a469697311dce544a801d3132a9d092665887810e521cac1248889103a221604a86a1802200548db8013251d092638a8d3314f64a2c39581ff1df2567c21e8cb1009e1e042f1888508ce092417b82f110822a6c3ef87e528be3de435080bd035509262238ef91a661c54acf8caf196209246c2cb6316f22f2458a8b4b1b0a2eba124cd330e961e044428d330e56119c53d94d300c60bdc178804f27f21c5454d98811096013cacf91af195e29ec3c085e3070e0a2c12482d900e230d42708619019a533c80187ab2ad5631ec618b6316f22f2458a8e8d175d630ec618b4d0b5e2cd2c61d7d5258b46bc50c8a1f128e230c962954ea7f3178c9fc8840ab3f381453dcd332b3e178c6958d3314f6567e424884b0cce0f1253dcef91a6632bc3c085e3024229ec4458889049e1cac40e8ce3010a0254008946d002a567c99b4a7b996234cca6985e30f02048428a8a7b14fe21e4a6fd53129bd29ee3c08d330bc629ec44394ff103a54c42334a7b8bc60484699872b110a119c17b8a9b2ab229ecb418088b1130c84b7257d580ce28e45995559a3421f923c0c5e30f021ca444588870b461aacc449558a517199c94555598f021ca469997d48f031e044119559110d5b961bf8909284157962338885039a3bfc8d5556b977e2c2c5ac8e8d1749400e5868bc1174e3a345ad4fe792d62864aa78b73081e219a4eed5e516b51e063c0888711125bd44ee82f108c6178c4208cb11fce34cc77c90032fb13f9e77c8d330bc655aa3c0c78113bb199c42447819962023417f8af705e60be4c61888b0e4a14542f18841063e3f9c4458d3317c260bc801833306722d1404496e5179a3f9ca4f9475009e178c425828b070e087c124939900da0fcc07b86950c3212e43c089dd129a2dccc62c40f06915b9626a94e91ea9400e7f3804f28be527c7029002a8bf612c9fc833ca0ab41541f950038e4a2d745f08d33235e2d14a2f86ad16e60e24a1a85af02ae03348014fe78bc61b74b7288771fce415430c58c391161c9469985e31ad23be4ab5c84110f20c7c05e80c720061ab4a2fd4b916ba2f845a295c71432388c5b9838908925dfa801c5e328bd34ce44c91051a6643bc8568015002201840099003008218ea856c7291aad400e44c8d3321de4414a844d33a20a22642f188411a66005c19c900300261ca444385a31ff5400e44c916308be4af48014d338bc6210488288992ad6031c69998c30e5242b444386db2ff9630e2f18899220a55ac42080c71a6600648b1801123561c54801d00331832124331982e9a6710cc00887291a6555ae88285e32ad61ca4045854d25223feaab5d105113255ac2198015012a630467589d0b18300543db801caad744148b198c1077e0d4ca119003877e226422f956b062e222c24981a1200563062f1910528460224c179163099a198cbe9942ca20b)) (q (ReplayFast.packedGroup 6 0x62941f983f929b6286450e8947139e0d2c8178b3e9f57178c3098695273a185c6998fab07722124a1688832e213eae1e2835708465aec7d54f0d8e561ca407088471e1a49b664a94bc9e1b3c34032523f866653dc21182cb07e9046607085e3023248fc42784d51082182ca3180c730aa08648c294cb0f4948fe08c80e10bc64684427860b228a1a8c3949237a99652f21a9d5eb16b104662f1811906a653a43c2884b273a224430c88090aee557a1a9c11906a634cc2f1934510962244a4f8ed730c645fc3568619019a46fcb5b956b0f822df45808e8d169d45fe7fb8a1d143e273c461917f237f2dbc3e08b64a2ff5adc8bf85b90e8a1f048cec1e3161545fe5808ef3169d455e44781cd23564314355514397922ebc5988b63162a1124551caa327a140de28887a0a013207c8884ed797ca533c5ba411981c234cc2f18ae70232213c4208d2b29d2212c333833b21264e743c0887f009e1e8cb25872b04c260ca08cd345023234cc070804f0e521cac76b8d769f571cac394987e9daf212c43f917b306504669a2804f109e35dc070980306a634cc2f1884b1122502c12f8119007e3b5cb3286df311904662f18019067605d4b92811918c218340654ed7b16a1194729c173312138365a289fd8642103c4fe42478562091a6becb7916622f4c5b18e0d1695283e1ce8af88f03178c8ce42498e521cac00a40e18492224407087811afa178c9908ae7141e2a3c6714d7d849222445f0878181c2092444885e30f021c943268c992fc635f472998592b69394e3c087250c9a56146e5d367305d35f69908a8f1d912fa6207931e94ff103c51c8321071245fa4f4c4ab2ab51e062f18781318a178c0708ae704922244bd7932110824e8c5078a8f06764a3a3c0c7810cc603841248891112e178c6be932115ce283c5478011002a29fc3cdc04130a51e060708249112234cc3c08b730f36220c44093e924dd1e0607082491122225c69985e30f02199c4f4932115ce283c53d982f078649dc53f8a8f8e52206c9f44a7f8022005401d4a7b83fa067c0d18614941f023ca6e49e997aa199c9b389e893fb45fc51c49e99a3e2f323c0c0e10492224444b8d330bc6013cc1797af26422b9c13597bf13d227f45a18b0d17822e9cb7c929d0f0127f6bde9321253a1ed45808b7d166e078c08283212dca111c127956d236d27a69908b11178a2eac5a381e30726041419096e5088e093cab689d18022005400e478183c6041419084472dc90bce5eb8b890f7a2cb2070c0e10cce213c1e182491a6622444b395392a2e0bccc64982e85e72a3cc158b7081c303841248891112e34cc2f1867d05e6193464c97b9013e1a94b3486ad05664c3c936874b0c9a213c1c38c9901fe1e045ab9229177e0ca42248ed72e6d1e06326884f070e1e04b98945f1426287c96293f912b2230c830954f089226fe20794212ce652440f08207015622ca3c0c9bf0f01270e9a68b58937f283c59487c317950bce07082491122225c69985e305e62d8c5f28b7917922c545d7844903c60e4c6f581051b0a25546e58c4917a6049c3e18043166227a44df42f39a660bccc64874b05e663241248897319a5adc1248897299e0bcc331884f070e63344e1973113a2112481b49d1a37e46bc4fe49c38cc603841248891112e34cc2f1804d251648fc73786a30db61724368d4d3049d0bce69986d10492225ca6782f312135ef45e042f3809e03841248d330bc62fa44e1890913a2223c179975b1082347435596690faa3eaa179c0e11a6609240278be91212274444789c31122178c179824f103a576c42042f3809e178ca5c8b45081e4a7417980910b461a8c7fd86ad273a005c6d9823d04d6287c14588c30606376458742f38bc630e457b8823263a211c17994930516596c30a49d18bc627440e69669047a29ec3fc878694f75414a7449d1a9a6178c23380630bb60bc4423828b047a59a49ce94cc9213270c1248897299e03844488d330bc63f6c484953914f60f14207884f1082274440e881b14fe347435296690c1653a268ec16702e23de4bf5833c94ff51b4823933693a334cc447844722ae46bc3f387f92e9a59a40ab94eb2a3d270e1248897299e013c69985e3309604844848a7b10f23474127851514fe274491b89c29a3b21e42f1812129a6145453f94de97d3092444b94cf009e038469985e3319a60bc5f489bf1a3a0234710955b1ca63cee5ad87b5169d394e8d7885707fe019c50c8a1f128e230caa7929d2602328c066821f0c2e211ca058e5305dd388600c801b067a39f268ec5e31a660924070804f137e223c7108387108e347444788971a66178c79d93152faa4cdc356881d2ae25bf279dcaf7009e178c96293f9019a087c30b828b2ab60bcc00a49bf877226fc710c88f187234762d186ab1e763fea61cd83315ee54ba5f4d8cd299e178c22389e917d2073435286ad2faa286450f8e231186553ca4387ab31412fa68d794d3088e119c03185db05e20e1c145821f27f24c544fecb5315fa2ccc08281e32dc927a62f183b90bb626fe046940b024209aa2edd4d308ce018c61c40e18492224444b8d330dfe1c94394872b10fe03843338967137e176c5ba8b4d16da2cd44f4936716360e2c54f98c916dd27a65a685e316ca16e48bb86ad0c261854af784ad01ce03c4af491a113d2) (q (ReplayFast.packedGroup 6 0x46846d5888b25fa223c44d881f293e52acb7e9721140605c46bb86d326de151c2e3875b0cc227a45f38b61286a2dda4f4d3dd10890a1e9a6811901c2178ca6e86ad273a1b6c36e8287234227a4aad95010d561e9400d8e6311164bf4b9082b1114a2f7cbac880329be4fbca81428781c2537436e81190db64e7436f86ad269a178cab6881f10422f7c6fe959f08c235dc4018319050e5e2400d82b12c86540a143c6ab2e42540c1d88286ab3f03845ef94ab14065ddc42255718f962e0aab6d4dd0dba4e74356934d0232091aab4c88f2012624aaa4c08f22ad091e447888701c2178c40194c9114a118423c847d08fe0194aa4824723923fea123c017152e091aaa4d1c90bc63fecb19953597be540e5f095211432237ca818844a9bb35dc08c934d01c2178c35191a12c9e1a94b7e817129b954be3e08bd0a6df4dbc0435503acea1f14aa354eb97ca1efc5e954df8632122c13e82dca9bb178c9798613108245040a28143067a085410c828ca5ff0384a6485e3111e4bfc99e8dfd1da25bcc3d354db80360854bc485770f15533e2f186a52c9e5bf40b39780a99b178c3518091011a26a4b7e52ff811e07348d586ab003612c497f54c990424bf4a58c88708be2292a55d4b9299151b64498f28a8c70ddc6968ff729622f4a9a6ca692699517e410917a94d31ca439596b514d2135478653e996ca4a8c58e53a39e322db29a6c72b0e523c34a5e8249192a1e8c1308d76a63b55a45ab53138f962e324f8c5e3295612ac258955f25e9046608c89f0a58b1ca43958064983f307c00a52b988c65c44044528f867226da801c24913e93f9e9ce86db0dba1a5414d962d11492a3e26a8ae7151e2102706d8032ab646847064ec7a3921a8a699c5e315ce1e14a74884127225964547c33b30a929ee0f68ec694d31c54395872901c253a43c48f0d297a5bdc1218249192a45ea4f8c0e117ba1e6e5ef80f78f962e1a070c0e101ee1e6c39288c48f3703dc33180e11092224444b85e3261e35041c38d330cfa27c43cd881510821e843d185010a0a086401f80bd10f2030c30b86150a4a1ab49ce8a9b05663d6c2238063038e053476b8d8514d21fa4c668b6e94d329a45a68b6915fe019c0828047143129a6c6196b728be284c50f93f912b2230caa7840f1f9226fc57e479b93e203846998a69201229a407b80e10bc6198c98788491122527c4f888971a820e1c6998a8f099a57a48d58ef90c2a055c356939d0f3605c40088a7b10424bf422380630f4e14940a68ed71fce5cc48018b6f0f862c6a801d4b920062a8e5e48baf16622d8c5518b14a0073fdc50989592e16270a7f3c4471006527ca5c843d1b0a552ca908fe7043e287c4a393f911865bec5a6479b8cc6178c6a0930f293e2a3caf48615273a1ab426691ab1df226a440183870f363fec420821b042a08640e183350f4a10f429282dd029a0c0c5b98bc33102548450f88c32a9e400c207847303c65fcc57e4a6981ee03842f18663261e2124448949f13e2225c6a08d330e521cac43f8065151e13345348089108248de10c87a294d3198c2f18d41261e527c54795e914f635040328841297a1e8c43c80c30a4a098453483c4951f0e1c33185e30c26185c35686db019a172429d92030282631a4f8c0f70cc6038442488970bc62b9c4f88a8f300648dc047928b903e020a91bc5e3117a1e6e91b84cd00761e6a91bc5e30c261b6ca8185c922ff14042984a8f93e2178c0708ae701ee198c42487290e56220c43f80651ebe0cec0ba964d28c6184a07bc0e10bc603dc3928c9927be143c2868a8f1df23d6c79798929afb5f2c6be4f7396365f8459a4ef9a6c2155c8d5806f1ee52a3e070872527be1434287864d0bc62b9c4f888bd1c2103de0708d3301ee20544f88ef90e522a3ca6587a09df320547ad900929fe40da547c0f713e203842f18841102a1ca43958a9b2d6a019430c955f017a5b4a4f8c0e10233178c420881515ce4c8419d8a8f15560924a9a40f781c234cc2f1811913e2210407b8ef909aa3c3480491ab299662f406387a5011a09d499e4f0d8e521cacc5e4ef98bc653a43c4939d06aa085430c89fb817a0cf207bc5e301c2210457396011a560cecc2a84d529d21e14849939d26d61864bb180f693e33be44f8811901c2178c4fd89e92ab6006400d88412eb20ee419e4ef993e2468407085e313f6600caad8e0dacca59024fdc9f101c21ca4395923693e30464b6185e313f6185c4f8811901c234cc70690091df250b48a0801923553be62f18357108138362f189fb02320384394872b1aee0ee4424942d10fe0064008851109d527ee4f897d10232038469985e30cce211c8568ef9293e3b5c706882113f61ab430c80cd1e1a1cac6d5888a9e1b281c04296b1211e3a3499b4e0da15a221c444872b312527ee8bf986293e30464b6185e32fa227c44fd86130c2e03343568d332d46527c08c83871e1a0ee4a169657088e38345d78b1516963ebc6f097029c1b38345b9502f93fa2cfa7d5c1e108dd3c3669583c493f703842f18ae70232211c8568dd1117a62d24f8c5e301c22b9cbe88119070e34cc78696a30c26185ca4f86ad019a3eac4b380e7205e4a2caa489f113f54a2eb1289f493e31ca4aa4926f13fa27c2817c6950d5a527c39587290dfe04641c380e1110621fcb268065063e) (ReplayFast.packedGroup 6 0x5b46274d6988ca05cc91c4c9b97ba15a63df8bcc848f03841238bde8537078c1c9897c848f0a6c123939d0182136ca74429b8182091c26d85e325e60a6cb2e856930d6557a2b4c5e31a560a6e12380c109b6178c87e86651ad20a6c5a28be116ba2c3c1918405074f0e9c88a42a5a0062d6a14dc2470bc6030426d92f321fa19948a086a91d721c946b494dd0ad2118c14d833b2d760fe45a2838f2e190a6e26d8c9b054a0a6c2f18f5501113ae639587290182092400894a30aad36fe3c487a3042236fa6b4c0c1048e136ca8c92f3019a178c87e86650e4a2d145b993db29b61d4264dcd69193536fe3d198b90105091e070824717bd3636b468f37100e3b449ae42878a4a0a2a123c72b0e52091c070828710422fba64dc5e30c264bcc332914120a90a1e3958729048e363414386dd0d2a1b6c35687250bc63ae4a5c8dbf066e03b40658ff319360e1ca7d8cf49b7f03840608dbf099a02246d18bee9b7f0a1c6c680e10d2603042f18bef0602548c4204d8d850e1b7439486ad0e56363400b801900224ae4a5c949f29d6588c6df885e9b1b1cac3948d8d050e1b740708eb90d5a52e4a4f8bef22f64084a804eb981c2118c7f38888850f1cac39482470bc60a1c70c8eb8a6bb5a347eb93949d7303841438bef0182178c0908f5e8ad312c47f745638ad2158c39d43018a0212da143c30101823ae49ae96010e4a0a1c4f48b45140230bcb1287bf17b95896aa898a0ac0352e4a759623071e580467a5623968e1efc5a056019a5a59c4a5a54df9e4621ea75cc301018203842f18eb9099a57a404486150a46523c5f74eb98e520304a5183010bc64bccaaf8eb90aad528e03784d7189d0c063958729048e0c04959c5e31a550c06070830117dd3626241848724ed313e2f186131b124bca180cc4f08c61cac39480c101c2222445294df0602155c9db92b2860322942f1807109ae0c04a518089067605d46b496bb05ea0bb41fc848305122d14810949f2742445441a8f9aa9bf178c26685010f5212dc17a98a8989f313c39280c1198235ac43d93b3085210ac26b965525ea4d7406694bba7ba537a627c5e310063cdc69584630e561ca40608c4f2c02155c9d992b3a56652ec04456018bc6135c2bb96450d51313e00c84cd2caa591462755ef88be207444655eda8de443aaf5c7b317b5578e5c287c51795576e12090aaab6f3d14adac88708c22292ab6ce950d4a144c0e59358a33f178c8cf5469912a3d8a060c0e1018255b45c5946917b1567e532806b25c5475e5eb91d716b555b6060955daaba55b43d98b88aadb1ee4aaecb850f962f5aaadc6dd0e56178c99094f115ce09244db8840a3bb19848ee4ec78f663b1aa9acb5d2a1f298c5748bdd03122dcaa81d7271bd65a945975501a9fa21128f8d1f1194553e63d694cea9bf2114a6dca0b18925c12876cca900e643b443d4f29912a3ca2a67c7b917055336b8787ad012952ee19c8013054a52841f74dbf9432237c6df541f9e662f7297fc3b72719475e52f8ae516e206245ed5003968610145ed4ee19dc23cce3d98bd49dc32f5c763c7b9171138363d987cb1709363600990029a6703845f74a699e6e475a3c0c2db29f10a1e44a8ee0848f0924a5d411997922d8c5bc914f1695030608c80c10e4a091c369934c848f3d6c2f18c2b0d4a0734c4940c1848e046439285e301820a1c3c0939d0dba5374a7493610c1619023c0c5e310821a8c352956729b6031cb7e94252b6d0a1e2f188410e4a2b9c19d986709aa34ca060c5e310820464060872501c23d14b7a82870f021b7c36d86dd25fe532445287a304be11844f8d4170f411e067a285e30e4a1a8c35294cd039a4724032428781820a1a123c1190e4a178c4f88247103e20843c086df0db637f453481cd03a25ff48d58d1300365092534c9f10f021b7407081190182178c12388210e4a207c36f86db1bfa4e74356888b114a29a431f860d2a6a35dc1d8950e94d31b7435685e30a1a46ac0b8804110820cd4a9a4781848e27c408c87250bc61a8c35291a12dfa1c9c0e58d130c821434020864f2f1201c42f18841066a1e02123c9f10232030439285e31e8a552453496652ab636acbbd86ad048e4e72534c5e30e4a552406080e100ca532436e94cc93e30464060872501c2178cc018e0d050e207c45e89f1273a1b6c36e8bdf14d237442328173114a48e4b1193b72c5a0c7ca1282c90c8e1e9407f81c5049a122c1c38f3294d3207c60f8c95283d27c6352988d02e63172143c725300603842f1893b1cda019436e8ec681831c942f1955d19be363406081cb0a1e143464a80411df252847a241198bc60a1c08c86d30e2a337c6158e951eb6073428880630c75046614389f114d24d34143811914d23d6ca7f88150bc630ac81b49f1850e04642f189f11eb653fcaad8f5b1b564d3640a88871eb603849ce86dd2e8653244528fe988c201924f8c7290e565ad41438815153604642f194bd0a2227c400c85531fd262724f8c511095627c4b5142878bc64d3414394cf0da651b4a6e86a2a99f533c14385e310824d3408c80e12992537435186ab0dbe4e740638ed129d2023c26a94cb26de4cf43d254dda39226a43c2976330d5533e143934d023203842f186dd2a321a8ca678e63a39226a2143d34d023203842f182870da6337ca3686a302ae)))) (q (q (ReplayFast.packedGroup 6 0x2d445ca92eb0f862e7c58f8f0d91223812177cf1117323c345e640c7818203ec410872b0e521c943d082ef31261e8c9dd826104c6224484994b72996149429188411ebe136442780c3018e02f41e295b3029a068c37e4f0d97862ea45ae8b7315d22aa45318b451e1a2cac8549733161d3c36187832307f608a41ce8a9f27c22f8422388912775398e7118d7f06fa451c8b64ad381822e62177c0c101f6208411b872b0e521c9462e87a131263c34a6593bb0bde625c3c294e911222104bb198692b9d03865ef872517523ca43928e6301c2030416f86ff17ea173c7a08bd71d8e1eec596823f17ae299c57685cf181e28046ba862922da38a4084810716222b4c1db804b04060bba7a0c7b30f961f345b88b85165208fc1ca8845140235d4ad883b70096409a794cbef1cc72f7c0708dd997ba208439587290f961f3462e945f163936fe9d18b5698bb1e8c13194bd296e1404a2940e197be2f7479980e117bd1a7e07f862681c31a7c4108dd901821c9439587290dfe326c3d1824d04c2098ca5e91af17e20f1c07094b71ebe28046178d751b7e21042928523017a030c1be815129b21124b07469f9bb2118c34f872b0e5231749b48f5e9bb303043928dd91cc655740184f11a8be35da768cb891e22629a746d63b173529a643b8a6910e5398e41087290e4a1cacb5a945f1cc61e84a6590929cc7517cb0c4dd98e4a1bfc0608dd910422f7c5b9960d17f537666ec955d17bd1a7e41f869f191e52da6ecc7290e4a517c2318889114a1e84a658f6b2c31337e5e08b931702582c5d14c4f9726380c5d146d3811a0244c498f5a8b274f1c3f243a796c2540c5bb42b1a72a1aaa123c465111d05de025828a81c3408c42240c185621c540608cdf0cba038405d91d481c3091c158871519be03048d9946d0bc61b4c6158e9502ee03841d394a91eb60ac406080e123662fba1d3c0610026010431d8bee82ef023440e83a702ed0ac607082b10182136c2c98c4e9b571f1c5964a9b8fd22d1a2c9c2b10182136c123859301c22a6c5f74d3396621fa45964a9b8e521cac008881d0182178c4208a9b017a34cc30a4a75979e2efc5858b27294e29d45b74da396ae2bf46ec8b4c9a67148c3d0459381c2030415884db0b26313e5f782470bc64d347ad8c2b2952624a2c9c0e101820ac426d8247099a2fbc40a92c51b462aaa158c593273a53a42c98247056203849a68bee9353023c2a88ffa8d2752c444745938562091c06080e10bc630ac74a86a30d4a152c737869324c25974b41918d25e601cc066817725665bf46d580871eb60cd411a82a10a2e42aca39821d2b7a14d414092132d1a4f6c2c987ad23ad05de046932102ed1a4e1588ff301810ac612387290e5626a41588693189e398c124806100260044020863b1a65398e123881d1535313e9ce86df2e8a3de4855881d26a92a5ea618bf116910ac64d482470bc62a5c158965d25e6557c2a580732bb634ca1d3c06f00da2a9c40685532b010ac64d482b10e561ca406080e10bc6184c3328c4f1e06338c99b9123211e5c5419183a6989f091c4d485e325e6557c2a98c4f108202f404482150f1137f65ed8b431bda2d6a627ca971a652ffe1c7967e952f091c40a92c51352091c40a85e325e62104aaf80bd0aa648dc04449a985621cac394824701c24c842f98f03049201840088041003a18ec34dc7b301290ac63958729048e03842f186dd25ea556caaf85530a960ac434d965d185a5a3234dd46917de5e040d291348b272f1c5b08b77175a155e7468b12885b02f44db42b19082205405e89b71b460192123c0c10bc6091c36987150cba337c35182b11352023c2e0859f0eb21d6c29c889b032e07e409e91d48563091c2c980c0848f03845ef80e101820ac426d8247189e4d745f780e10182136c26b842d299257a426685e3152e1b7c3058bff1cde1a6cab389a90aae4e5444790091e62534429c92f11b1b09fc1324bff8bc61aac5ff81710242021a5ffc5e30d5603047fd95571da2005c8048f312a22099254bce630d451b6e19b8368885b57a42f186dd0d4a1a8caa98d8c85634d7462782471e520ac406085e3085a3f9c2f186a525725bf2216d4dd02420c0443c9854856334cc0708f291006313ca5c935d2cba03045ff82470bc653244628f410d5a4e7436d8a97103e37f4801842d08c2222ca51869b0aae53ecbfe82b11406045c42281d7200e1224b4b54a38d5605c41808841066a5f5a801cf29189e4d740608bff13d252ac5014a9781c25324b2e85e3110e223c452846108fa307c09097d72c662a5a7a0cf29189e4d74b2e80c117fe091c07085e30d461a94b418dab25e63d044458841114a0cd41ab835b20065f5c24586f70a020c64bac4f29a6ba091c36e92f5019a03048c68f2917fe52ea9edd56b16dd4d760708bdf26ba03049ed84db189e58029edc0c126ba136c0708bef26ba178c12386dd0d4626a46278f2920114d7612380c126ba3f9c7f9535d81c24d745ef53958b3e12c48d545578036155cbc4859f291d4d769ae86dd189e52e4a4f86ad29fa467a9aec0c1048e3fca95cd75b039a223a8cfc84521fb0e3cb115055877a3f0a801c06f0a8e021c0bb4ff38bc65b5c8cf4f5588c65aca627d2b30182091c7aa84db189e3f9ea74939c9eab038475ccc9b17bd313e2f186a518c2) (ReplayFast.packedGroup 6 0x36ae6d58bce9e533f748fb8b2e9cc7031c447881f087e17bc28885f1107e1a4cb8c8173315e0fdc10b87a4887f031c447881f117a3ca421f8ae71a56398cc2a84cf1ed510fe79480c7111e207c45e80c10d264bac0b986ab23564e5421f9758a5d7207cb8c4f29818e223c40f888b0d263f1c57391d902e662bc35286ab1e5212b4435886f0f160b2c1f951d9802a62f27e3cc2117c63d7e5e787c5171130868ec952f17151ca65c98c21177d1a4e060869301f6031c11b808d10423d7c97e4693818e3f1c349845f111e20745ef46938e52031c78182ff0d253c0e452888a8e531ca47e38bad25d620747a28f030fea5262975cfc717bd4b6600c9750a2df0ca48b752c581822e7c5a88b6710ae2fec1948a0320bf34b44ad916e9f8f031c82f881d1f8e1a4a8b7c3ff281d3f1e8b780c720be4b147e38bee887f10fc7378ed325b214c2962c0c70da6417a95ccb370f822d02959d7df16b148de5ab844916d947663df9570a2df4c845ee87b322dd475e1c78bf6a2df031cc01932117a93ca662596588e53030430e87291e5200c49908bde856b30645b941b7836e0ad2794c0c71e52417c40e869299ff33fc5b850ab872a2dba39bc3950e6d417e394941e92c31ecc5ee47098e1225827afc45f2ad13ca60638f291e063f1c7af8bdc9f8f0234048881d0fea3e7cab19577283256a4a5b905e9ebf030430e87291e523ccc0184f29a6422f7c99087290122031c7818f291d8e1ecc3dd8e6316593ca65eb87cb0f9a2e147318b289e071ca45f74ed39cde50fa731d5cb1b2d0ff63df8b7487a73db459742b587fa11b415a83d28e572d7c3df8b588e53031c124472590421e8a124d2fd011a0244c4940c781821ca439580c704920184008801300821c947e380fa9173025400988b88e4b031c394872b0e4a025478187290e56004c12488b980224c42392c0c704921cac39480112c711a765b68ed31789031e7af80c70d3a030407d98bf117224fc448889926420b7c39587290e4a1bfc8558f291cc62da4b788bab164245861ff93629cc742ac06086ff0e4a1ca439582df018e4c8434e80fb117224fc44c88911ebe3ca442b85cf1cc62db43618329297a13a48b689ab0eee46645b74e63818203ecc5f881d22c2574c596959118320ca41c88e63143145861ff80c101f662fc40e8ed30d86306450c8a1d143e39946bf89cf11860bac720873b09724fa42d6916f26f93b4e592832908923b4c5574f2996ae2a145628b5f169a2d4cadc94bd09d245b44d58d7f19c234b44e598251e5142ae7af80c70d3a030407d98bf117224fc4488899103a4c8439286ff175e2de45b18b31065211241c890ab09d245b44d9895722c142ae06080fb0e561ca4a5e4f5f81821a7407d80c7117224fc44c8b67173662fc58f932116a222445cf83ff103a562c19492a31da744b44b448b9818203ec395872931251a7606393210e4a030434e8031117231769e48ba6917322e406393210e4a030434e80311da63c8422f881d0dfe31742e7846905be565c361902710ae3d7c4228bef070e0e3c1cd8bf7245646647cf9877135627248b690b9237a1cec39f81090b16076446b848b03020c540394f5f8d86173c5018a011416237c6708d75139e3b64701916d217246f439d873f0b163d7a813cb5f1bb31ecc5ad4c5d818e4c8439280c10d3a315401848b9818e4c8439280c10d3a2fd4018469d818e3b4c79084690d3a2f1c5f18be726422d8442b80c1173a1b0c3928bad0b9e2ac416f86ff18ba26ac4e490b91c521cec39f81090b66235c76c818b117131769908b610e4a215c40e872b0e5234b442f95330fce31743ef957705ea5064288863a8d3b3b4c0638f210e4a2074990872b0e52376434e8ba316a62eac5d787cb16fa3174a41469d818e20743958729204e2114a5e98bf314a40843f2869d0aa6514a813d0271bb3031c0608dd917353b4e06087252156476437f80c726423b4c0184ff39fe62da267fccff2e4543e65c78b67173e2d441ff88572b160e545fd8329031e280c5008a0d1a5a256c6178d7511860ae41ea83d7203e082c87c88b29da7475c5fa87b315da2ab45338bc517562dd45af959117ca3b4c1ca832910ae3872794cd3b16ae2d7c5b195b9210a0bacc1e873b0ac6404479487ef2a51476606393210e4a03048558031103a1cac3948bef0fea5e9486c95632aee2fdc10f94b71896210489a831f07f22fc468651d5ac122112855c0c70e561ca485588a5312624fa8d9d31516a142ae063881d21562f8cc5f98a5165e1f7c3fa8fdca157031c8558845317e5822855c0c701821c9499086ff140230bc6ba90ab16ea2d7cc5384e90c760934ac883952e5942ae5008d75018e0304392872b0e521bfc3e694bd317e47642748625164137663e698bf163d031e06080c71bb203ec44c90ee9bb337645ef50a9891a124c9db93ef05b606842214dd9a83e1c945d48bdf15a6208481388451bb21e8c1309020a04f1cac39486ff140235d48b684e929793fce67f96f086633b4c1984f5f8362047c46b4f298d864214c1e88dd08222342788d4f92bc50bbebfb8b5081c3357417540c797ba1c9407080c101f6031c78882370dfe0bbc7da8f2916ba3d7c80a8ff320072e943e18b209fe7173c7f387c31df53f9e4ea8af89ebf0304070945f01f53d06b5b8bc89e53)) (q (ReplayFast.packedGroup 6 0xf4e21f895f018e030403280311eb653fc223881516c22eb45ce8bc70d26443c2e281d1038e2ddc19484a917ce44b4361895118321e8c3d08deb143209342888b131cca3c5c7018387072203341e944a98b8a2ddc7ad910f039a071ca7f8447102a2d845d680c1173a4bd429e854b0b62155c2548b488aaf54c47eb97672ed630b40d580cd01de155a254c32916ee2eb42e794c307f6435445c923b095116c62d88bd089530fec1bb8349069633845788ab114d640c45458b2f0da208ac11296e90d5a234447188a92542097c68c84a891730ca44a88d428da333841bb90450bed0196032843f018e1a4c4af881b049e221c06088b90da229b423e847f1bfa2e3c5d18baf16a62e9c5d587bb25de1efc5908b3b214a2e926fec0c7087e257c45c80650da2206c3498887049e11fc23e8a6d088e154406095971d8e5d0c7de87e50fce02841399339051248ac81088451bfa1e245018a01097233846968c2f263a0bacb8d4ec797de29b621f895f00ca154440d8737ae861f9413987a2836f03347b64065887e1a4c06381b70b8a3174060843f12be22e403281b714da031c34985c517ea1cdc62a8fe925de1ecc3dd8bf71d8e2cb469c823f07623de43c4922b28c2133c00e4fe98b8a409a67fca652cf6481a536c0c70d2617140608bf529ca1cde5e08bdb16b6215c9778b432332280c4228387073229b459445c59eb620547f441b780ca030445c895f0cfa3fcc39b90df19fe06dc87c85c510ae46645018c0e836f2f245bc81b716c543e69798bc48b8b171467f50df887e22e40638815114a221a032c06517dd06de1ca85cf108a280c5008a0d19c2256c6178d75118634ec13b84f50e120ca42248f172ca64b2c1bf825904ae305c0838d47036e437a39bcb93173e43e45a88b672b16215c1ff873680cb22e421f8693018e3d6c40a95b500c94d565fd8329225a280a99bc21704c922e6063843f12be22e4978c81b1e42444281fcb9316ce2ce48a78b02917322e44af8b53087e40fca8c8b69072a211450183772f4a436459d821f2fb540fe45c93a8929f1efc5d248b9887e031c4af80c10d26253c40a92f12a321fd4bd290d92eca1e148d78bf1043e12e426784d9108a22e45018ce106ee2fd470786ad226a5dcc1fc85f10692021c119903ea5e310fc4a7881517dd253e4af843f0d26253c2d88bee929f257c21f86930b6210fc06392f11e421a4c4af846724ea4bd42a594ff088e3c844a7931196ea1efc5b7494f872a21145008c2f0f46253c126908d203e0df45998afd063e3f5ca9885f12ece5ed443d96cf06d94bd6a4b97670d554bc6063888e93a34c4404a495f887e1a4c06380c112be0f94af6881b0aa2324ca5f94c10d563e540b697aa87cb49c4887846507c9257e4af843f018e27447d9c81b1cd927467d98465018e1a4c21f882b012a1ecc4e84c6d98da1bf27d9c95f018e595c21f8fb30d2620acb7c824f002a004c9885271903649c4443495f818e10fc97a92f12baa22041f2c95f07c94bd6063843f25e2223c3fa93770fbe5a5489a52f1818e10fc349882b17dd49c62a88c93297e53046ee886b05461f82415cf5b102a119444380650aa25c74ba1882a887f10fc5ef51d78f0a53743c494e930d208e4c4a86a2905b20b460950a5999e48ac135443f97ba10fc7994c15a3ae211221fcbdd175210fc9788ad3266e30548528bc3297215a497a80c701820e641cd8b2b161e2fe493892fea5eb21148cc8a02a4e334e4a6e883f2ec6160493850a597861b0ca908a191cca35fc46f8845277e4d548108693018e1f2cb3a92f51ca6429297ad021070e1b0c2e782eb1c0612e40668bff018207b40258f6d01fe18ac2748c070a6a625474450a58eae020a60ad33715a6031c978843f0d2639b440f8c1508360ccc97a9508982b2ea4063845d2cae1a4c0608c9b182a2d14a84838f02e6211434c8a031f2a61a4670985d214a0baa9aac38f168d4d363c294e930d1305634980c70fd65ac459f8173071e5b7434c88450d5a3052731c38f1cc5366646a88d1115e36640839210a14b12e419c90a4a5e34bc45ef5337887e2f8297ac17308ca0fc2978cbdd1e6610fc9788a6315d22f845b9818916b94bce52b8add17922d5c0c48b6ca5e310fc45280c71aae1a4cad04eb9912a489a165c2cb055d10fe21f8bde8f3708fc1db8366887f2f7421f8f3289eb13d43cd4e6386424a6a21fc693018e10fc44a888b1aae5ea213bc039006a09dc54a443f887e2f7a6ccc8dd1152041c517443f887e3ae406386932012398c9788d992ec14bc66e097609cc7004400998b49b33572c69c8d990d313706ae5869902ce32a4a6f90ec9b33059c654479b8e0e45b23abd5491d5a625221fc0c70d26030421f844708ca398caea888100ca020c6cc92f1078e1d5c3cd8b9b178a2eac5ba8b471b822c423abc0510ce249dc0fe86e3033e318408d8756a5e3030469585ef2fea52fa975c7cb0f9a2c728fbc1e31601398e21f84650d26394c73149d188ca52844e84e63887e11946cb86930105394e40f950889cf20fc19c84e70115365e6108bdc983f097c8c244e7818259242738c1e9ad35284a11443f818e223c40f843f1cc635a46cb963d189535a6731843f0be217bc41f80c7111e1a4c9758173315e35a41fb83f1063a084c10b842b1ca605dc7b5cf2917c6) (q (ReplayFast.packedGroup 6 0x8dc27480c7259e224444580fb1dde205464a81711092073415885cd1aae17bc28890430056149c5ae8bc300ca1ab407ec87310ee1e04a4b4065961e2dccba78ba880572e3c5a88193005658c2018c693018e030401885e900ca2f1c5ce80fd16c20abc5f388570d86044c0b5910f07a64d649b694510222154c4fb8b13065204841f2416b8bd20304047881b0aa234d461589a902d61bf4b9487dc87a711e41e98bee88f3019407e8b6106521a4c88783d302262f1c0608b9d055e2f9c3618857006217a40638c8316261b8c27f945307cb2d24202838d01b246d21e9c11300ca0abc01880c71eb6367c287979711490abe07e80c702264bc408980fd00ca2f1c0188693018e443c5b080c1173a0abc9ac936d0222154c5898f2114da2ddcbcc8b48855f2d8488780c1173a17a49678b7708920abcbd297651692257c86b8b12855f2fbc8878be31eb620540e885b126b2141c3e08b8a84d7256ca6b40fd80ca1a4c06380fd02263eccaf6411380ca2f7a07ec0650d26031c1f28bde80cb031c032803102264dc407e85e9018209ac69a8c2b135205ac636426b855e031c018806502264dc444383d31e8a11e423e80c101fa023c2f4826b26b218fc273847f0cb2027c9a18da90d4a1ab47ca986917320da460a8a0319c234b41bb95210bfd11fe063803100ca044c9b8888707a6139c135936d0a9a150c2f4863f26b20abc7a2847f08fa1b8c09c810f2d4260bc119829089cf00c4063826b022601949b887a084d7044c07e94b9055e031c018806526e2221c1e98f4508fe120423e8447011e17a434985030b3e143c5ae86e31ff61aac9b08017292609ac0a58051199e2d1460a8a031ade2f82157cbef00ca00c408980c726e21e8403280310a1e2fba089c0fd00ca031c7d982af006217a4032808f018e03f4089845d2cae4de490e8ee0822700c406380fd00ca3c0c2f480c731162b9c2a68112855f03f403280c70b4e39b2089c693018e03040458c611f2a0abcb2398b325a103f607e951900ca00c406383d330e6044a1e9d37129a63d12089c0fd2a32019401880c7011e17a40608ae70e4e4d6431f80ff07a64b6432c93792b1a027c08943d38062031c2f4806501fa1c9c31f93590d262b9c273951907a604e409d810f01161534c458d9b305d1c9e2f485a70b3e622c7a244e78a1e207c3d040fd80ca00c4063869301fa34d412792711e4249d21e9c0c10cf6561207ec0fd17dd0466199836881fb00c406380650a1e4d6407f90ad112a03040478693201203f408a809f2686044e4f48c611416312c3708c49247e584a07ec5e90a1e18fc9ac808f021e1964273884080cb031c01880650d2617a421f80fd28de044c1e98c831a320464a28936d1a26154c0e5803d0d4a04843568c15140634b439345ff962a61945a5821f01b217fa393c8bd204d046601880c70d2617a421f806501fa51bc08983d3023211847a28c830dc6346427f9453182a280c69690270e4e1ab445ec8bd0f662f6c7408b428e4f13fc2f487270d4a451402081cb02ce152c3ea864100e6148cbc84d1981822fd2641d46f0bd20304088895f26b255b4ba585128233019408980c70d2600c42f4843f01fa51bc781844729fe07440e693590d4a144ca2986ad12be4b144f48a03141a338469688c32d8a0464aa795c7106636ea45ed82d17c91b8e060867b2f610f4e5f7811380ca031c34980310bd210fc07e88152b6d03f603280c70d2600c42f4843f07a603f408994ff03a24b9c9ac86411896144c29194e91905044e0638693006201941e985e9087e03047a2888b1e4222f464190d92f4a5d943c28ee312be133c26c82152ee6619c68e86e30226623a641c0fd17dd2b4eac5903e94db17a4a98495f82224b1a471d5df290d22f63ea916a91733c6c5e045c5876e0a2207ec0c70d2600c403283d30bd210fc0608f5b102a367c22394ff08c2074497393590d5a312c370886f10d6141c26f95312e262fc44228a03141a33841bb895b118603f42ab878d18422e245a385c5179d1e368df8b748e6f30847af45c599064ac22abd2b316bd03f66108b9a80cb00c406386930bd210fc0b88f45104600c42f480c701821a4c21f817101fa3a247a280650aae17149b68d130c7e559c08881cb1df219ec352801b1f2a61a43d285351b1a1e322e2c065018e00c434985e9087e05c407e8ad30a1a514c5a28b5d17864bbc5f0455780ca031c01886930bd210fc0b880fd01823c0ca5c8d970a0e4db468981c50222072c77c86a50a8e1ab437e94fb0352069c5018845233e0e1c803836f091609ec65241718bd207440e682b126b103f634980311e8a031c411888b112a01942f4843f0182155c77c91ab26b21904b90817102ce141ca12867b0b8a03f4ad28dc12b39171619a8ee28aaf1a4c0188f45018e208c445889500ca17a421f850d1a2603fc08893dd13d228047718c2f063e2d746f48b72895348dc1bf443f8022603a1e9c5e91bba1ff4151842925a230d421f8f5130cd019601885e90d26031c45e843f1e8a0f4c4118031018e1a4c2f488bd087e3d140608f0300ca05cc8d586a500363e54c2e443f88ca528400a986687a7031c34980311e8a208c03281730bd21aac9ca8d13022203fc0608d3f1d7258544f440659d9232549ac4031818210fc4af8065006220541e985510e6d) (ReplayFast.packedGroup 6 0x5b12033c03102ce030407d8065102a1e8411b80c71eb653fc08985110f461a4c0b5826504221e24291884f070e12e410b87df1ef21f9c99e884127ca1a5c2e688871132119c0e39275049a111c07e843d0356033413a806707a65654adc95150d3a215c2d78df916710f4e2fe8b5110ae0e1213ac44717ca2cc45a5830f1bce28a20b5c0c1006203ec03288150f4208dc0638f5b29fe044c2888693110e226423387a3049a111c07e973304be0bbc04394f5312a38643568f951ec2361413987df0fce05ac5a68b3511822bfa0b5cd85235e4a741be89511a5a5f52033c99d1cca30bc50c806708fd059e01880c7018203ec0328815110e22647ad80fd046e1a4c93a81670bd21a940b587a282cf030401882370d26031c07d80651eb62054443889901fa119c93a94ff088e059c3d1824d02d6525c35294f50a9620fc2f8825f042e08443ef87e7101a01b416d95d1046e46bc2d883d31afa09d4adc912d12a2150a1e9cb79169a3dcc5b742759afa09d450c97d484eb388c2a34171ad1e2d420b5cf95216a09cc3ef4167818200c406380fb00ca205411b8f5b29fe044c81b4065818e00c406080fb01fa08dc03294dd02d617a442086a30d56059cbe7416b818203f4a7680c1006203ec07e80c700ca05ac349811302e2059c41f989504ea441411b83e50fce1e1c10f823916e652e41e995c7168a17feb1a8a188a9b251c72b43e5818e00c406080fb0d2605ac0898171220a2dcc060803101f603f4063806502d61a4c089817102ce20fcc4a8275040644143b8823729721e3c1c283d310be286450f8e65128e388c46183e507fe15347da8fdb260d15368d7854d2b222d1cbe5826e8a9b1124be58aaf162e09be137908c87cb2d5c5a982eb09721e248eb821f1d662cca1e9cb6317ca450c598832908923ed41c8830f16960fec51493e1150e09346224385973e2d445cd8b1f07fe2abc035886484eb097c11993d70f0e08742c082cf101105c6936808282d7031c0188113018200c407d80650d2647640b385ef0be24eb20b3c0c1006203ec07e806529ba031c35186ab1f2a61a40b3979d00e5044e060823701f642b444c900880cb030401880fb018e044c03285e901fa441411b8b5d16e60f94224832902ae0ac49ac80ff29561e944a8824d070901960188113220a03f4060823701f6031c0b5888b110e111ca4f8b7302e209d4c4a90431dae3d0403286e305de1b0c702914280cb212c1c3949f16e6410c7a08ed700ca450cb838a1f1186270c8928b0e80cb527c5cc8b7320863d0442494b91c0a301c8d7852700ca153213ac031018203ec0b880fd0226031c0b5888b039a541474482b10a6a4df43d28281109505c6060803101f6044c0478275018200c411b8113018e05ac4459105011e221c34983d32bc905ae2ff85f1107e05c4440816b01fa00c4a4f8113220a030411b80c716e61b84afb86e31f6a0bbc7a086fd0d865dc41dc91428dc757dc5b987272e661b8c5df87c316491c9eadc82ef17861b0cbec46e1818200c411b80fd02264414a4f8b730bfe17c441f85cd02e22204407816b018e2e643708fb51dae3d0437e9771108e480c1dc91431fee286450d8a1d1cca3a9c4e785f7097214ec2d6882f0e8a0c3cc2846e1818200c411b80fd293e17fc089910516e617c40b8888102d652e4063867d235e1b840ab86fd1eba5ccc1c385b128c62f845ae89691fee0ffc9118a13260225c44ac8bc30892567c4df46fd811e045cc4881d700de068c77e46e3abae2e622ffc031018e030407e8e891caa05c40b58113220a023c11b80fb0bfe46ac0ab8b730dc3527c5f0943516b917fea4f94b90a0214c433794ab10820bbc4b4831f16e63d042a6951317c115365a98b5916c6413485341718062030407d816b0226441404780fd046e031c44781710eae111c2e6883f0bde17c43d1824d2f6a53b42d8854d16e516c65f28ed7179e3ed4bf2454d973215347da804d1b162a8c4238ff7143239942fb85f90972033429d836d295e17222a6d46312a2151e23f8543af96407a23fd08d166505ae0188113011e030407d816b04eb17bc2f882751aed11e6a9295d082d703f40188113220a030411b80c702d61ab4adc86a502ae0f9623f8b7282d7030401880fd07ca22040899105011e08dca5c80fb018e11e40b58b7308fe055c15886ab0d4a52ac4a891ab0a8e0ca422486fd0f4a068c12681d701fe0e12273c44907120dea23fd49f286a2f8223ccb9b1f6e2e521f2c0310226023c06080fb018e05c42f7903682e3023c060915701f5044e0898031018203ec34980c71aae5422089c1130062030411b86931dd505aea3f8b5f16b22d8c7518b4e822700c406080fb0d26031c729888e81fb030401880fb018e2244777888b1aae20540b581cd022605c407e41139e4e5b5434c91c5131503f60b58113018200c407d80c71dde20544488d5711160f942f785f1010e301c07e86e11b2217249be80c1006203ec0b583e50be217bc043811330010f9606380311122222c0b581cd220a044c06080fb1dde20546ab82370d265414af286ab1cde0f4c702937c87a73104157c673109105ae060803101f6031c77788151122355c34995088227030401880fb018e3bbc40a88911aae222c64a8171039a212415885ef0a22148c08994e918961a62089c0c10062))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c004808f0122206c0c7888f291a221a004c0fd022600c438a806713b210fc06090c3110e222c40e910f08ca0ae40048be716920624acc411381fa00c44498be702262d8442b889b16ee019c224832902d6443c0b9824f0bd2082c12380ff022225446f483a787262c4a127c03101fa224c0898be7113605ccacc871502d6443c5b0832916ee11240608b9d00ce2eb40048b490312223c89694ff24ea40140e389511bd60e9c589824f0d4a53d441f823106ce39c40d2973e849f2eb44498be711362ddc35687531832053c50c80cd1cca380a0c4cbef2eae34e20b9c16b0062224c089889b00ce1c547ad9275200a05cc2f486391aa505ce07e80311126044c5b0889b16ee2f9c5f180670652112440a912d12d22abc597895102d61c547ad927529fe443c5d68deb16261e8c126825f211a62545558b49066e188a0b5c0fd0062224c0898b610652226c5bb844917ce03045f180670e2a023440e888f225a018c178895112d22abc597816b02e6082c07f8de9070e0e4c2ed8b13009604e4bd8417396c22ddc5d680091bd62d2458985c5047e2fba0b5c03100ce1c54369411381fa019c99095ec81fb019c018871502d6378c033816b031203f401887152bde59e40b940fd80ce05ac0c4824f00621c544ec8113087e03045cd8aed155a299c5ba8bab17ae2d7cac8885706520e5407e8c0e849f019c0b5824f17ca0626033816b0cfa00c438a89d90226093c0c484332cf21a6a21fc0310e2a17a47c7847f087e07440e68d5326b21aac32880a48227044c127c0310e2a150c44582b9049e261c042424f88d200c438a86d70a86222c1278467057300c436b98412eda525a127d6e326ee21f20b5c0670062226c0b5808f0122063c233824e831f154440d80310e2a324ca5f93e70d565a74b6c4173802a53120b5c0c10062224c44d8067022605cc25f8b5f17ca2e6c5768aad14ce2f5c5ba959110ae0ca41ca816b1756211407eca031402063c696895b185e35d460c82b90d9603f225fc0311136224c089867d0311082e01887151aa64d6432887531d2a144a0c4d5eb03121ecc5b8418983120ca46ec4189872a211450688c3140230bc501895b1bb2215c1ff84492b3e3c5c6f4818f07aa0f5c10580b1116505ce03380311136224c08987151eb62054223817316be2f949aa8b7482e7019c0b980311136224c08987150bd2308c0c483df8f962d920c4c5e91e2a0e540c480310e2a3d6c22388150be600c438a85e918460cb63e58b4e831300c438a85e91846224c98941738062019c44d889302261c547ad844702e620540c48b4d065a0e1c9ee96091eb61f2c369989316ca40140e3866b1f850cb64228a01185e16c20c4c0310e2a3d6c22388150e6603041ca8189106a20ec1948321065a0cac8d78b51147e2a145628b53108a4cd45018a01141a063c6708d2d185e230c2a383df1876234446a8109020a244c45488ef03ce037423885fb061e12e425f8b1917f22d622f9d12d12a216c6497901e83130e5401887151eb6111c40a8fb882e720545bc8b63072a0ca44228a01185e24bc866411380621c54990882b0be651bc00a801113a1019e5ef811302e6019a063cd2d1fed019e063818900ce00c4a848b5d2cf2543a124cafd18ae2cca123c0310e2a417a0c4c11300ce3744a848173a15a507a089c0c700ce00c444d824717ba044c5ae8b7315d2298c0c4411380622f7412485e90e2a05d40b9843f1e66143c08942478062226c06382472a690ebe58d83af15fd091e123941e8a8f1fb49324247848e207c0188715111e111c2c3808f1136030406380670e662e645318aa915d22f745d48b732eee173c5fd8a03141a338446192cb0106151c2608b868a8f2fec50688c325c628046178c3b1226594c1ef8109020a239c0f3847087bf3a6c8a38382848f00c4033871507be208c123950887bf019ca84846502e6151c64d40c7818e2f8401887150b625de42d8869300ce5754a6680310e2a222c36b98410b4651f41ef8e008b631a4c01886d700ce1c5485685b10022380461886a718d23bf2349c0310e2a222c36b81cd292e31a4b3e45b180621c54856888b0dae019c6e894f11ad1151e018871511261a64a6e89530d55150e018871530820bfc445447faa363e3a1f2c821110d09262f480310e2a1a9415887530c7d05ae2f48b75199a2d7cac88d2d12b600c438a8b5f22de2dd20b3d5151665044e2f480310e2a4d64baa863e80cf2f7c033941e81fb173c94d876b0eda366403e8c0a818f00c44498be080cf00c438a824880cb07b4b8040318182031c349803101f608dc07e80651eb6205422394ff110e22640b387a11f3e49d480280670bd245a456194530d4a190426f821f0d5a196c3c287e702262de45a68b35156625c2089d1af022605ac13a931507a74a749fc427596ae5764599416b96a261344b88b3882272e7c5e48ca116c5019e060803101f6019440a81670f46031c443889901fa08dc349816b04ca085c10887df0f121f9c25c806716ce2da45b68b79169a0bac6ae897680cf00c40b380c101f6019440a87a1046e031c7ad94ff022614443d1869302d6099410887890a46213c1c384b9042e1f7c3f3933d108217344438899088e03f40338fb51dae0bbc8a182752b721b0c34e427585de17dc4ce8e65185e2864b78885f1af2) (ReplayFast.packedGroup 6 0x50944154c83a6fe405a636c23f0f06013429d4c619c8a480c85f4935914619a449a4c4ba38a06a46254c5ba38a06a43c58c4b8afe12b4b178072988b179426a8619238a1e2a618c00915b111de6968ce110aa1744034885f0bee0b140c8856b11a222dc02f88f112fe279c6188c4501ba0d0423b8996988b00140568e36986333842e885f70ad6130c3f9459190aa001405593f123f616442a04c2b8bc23c1430b84dd0df10ac62f08879024221046958e1109aa044c1584c158f4214346a78ac3042209f4c5d4c0f973232bc5d44c0b80da1be2555ce9316152a8ebbe8b72950f39cc4d54a6d96da2c246f58b5694a343148e49036949b2e8c5d786b3174128a658a8b3117922de45de8b8d175e078c7498045020a47b24fbc009026124be35c8bb6826324bc0988b8e93db407ca8f838293a33f445d049bf80b617ec4d4cb8d09862f4a4a9c6b9173124be0988f3e92472c145d18c7916d123065bc86b916cd22f61ff886486f30de4094475786421d5a459c5af2b4e4c02416d2391c760fc20fec1c303f920ae0e9863e8f031c1c9a1475787f642ec6e4429f86720a7a3a9d56f00e51cc65ab8b4f1c822d7a393c64d0bc247fc64c4707811e074c6b993de8dfb1bbc27040b98bc2185ca1680b900323264ae086428db71acc5798f648d9721dc3fe8dda8d330844835462386764a3a2e2ceb5177a2f243578b9e8b632d045d98bbf0ba250a227ec89d090f21d443984291bb511de95087f284bb47149ec413f83a61b8208dc501099e14d2086c07319523cf201fc10d077a00fc0728f6d023611dc2438889009609741de869d007e03942e2881f0021046e1de803f01ca1b6a01fc6230d9601cc12e83bd0096516401f866f027e2fe408d85010d3104fe26c84cb0d31046e31186cb00e609741de804b28b21a7401f866f021a2fe434c84fd0b6200fc09f80cd0c461b2c039804b04ba14d42be85ad0cca19ac5fc8ed3077a1a7427e83010e2a17bc3d087a5101e046c1b2827b08c2122a08dc03f0cde199437e866b02361b2c12e83bd0096516432c8c131af60d9c181934907f2527c5ee882f13da27ac7328d2d0bb61a5c5cf46fd8c461b2c039825d077a012ca2c869d0dfa1c1c0728a4d0a02132c29a4715907e12da388c89508c2123a383c431021a0ef40258d511eda5cd419b81ed09fa293237ec4310af615f443d46e3973e2ebc5de86af1aa91b5e08d8be3173a2eec5f38bd1175a1fa4926870122163d9234cca5113ed13f6265801509fa1a6231ccd5d1ec9188e08683bd01de07cc7b645bd877a012c416828e84bb012c1de8639007f04340258d65007e614c086905500960ef40a880e5007e07b412e80410a02564c6748bee807f00fc08689230dc6188c02585050a7216f436b46e38122043482a81ed077a012c3718fcd1b121224a3c98608dc7012c1de959317dd00fe0259019021a41540f6804b077a05440728d650dc20974b43804b077a043482a81ed04ba359437086e3007d0976118825d002500fe02583bd021a054407280f3007e3294ac98cb68dc71b842f586428dc3002439846d780e61b2e11d831918251aae2c186f48d4f1cb431f4623877a03bc0f98fac8bb704c431185f8826317442e78ba08237316c5e3410d821a04c41de804b2b2633745f7410d82620ef4025869d021a3b2428285db0a7203942ce8d4f023504361de804b28b204c408681d103da021c7d6850101de14e429b857927de5cac039469d84c20c5c147469b8a0a1a662de8534826f1a6ca8e41318cb21994098866b0cde03fc1de8009026e0dbc1fc843108364fbc34c869b89b22fe234cc69d0d272f4c5f287bf17cd04de33786590d260ef402594590cca19ac11f813707f210c420d8699062e09ec34d4699801203fc14782610d3211840e98f5b17c21a7634b8a191afe1a7435287bf17762eb41898bc68d4b2ee45e2831317551a765d98bbf06262e9234cd3fd010517ce50c8e6528b904de3498131077a012ca2c81370cb217cc34d827b0d32122a34dcf311d92043488f80868a871abc38085428d33118436d811a8d2f3ad4abd469380960ef431cd5930cde2fba311ceb50d5e2ef22f9c091011a0c5c14780630915176e1de804b1f5a14e429b81f30af217669f7944700e5175600c811a8b8b04342d8c1ed1ed9150e5018a01141633846ba89cf1c1e233439d84b90ba913c6439857d0ec512fe2ce85a90ec110fe44e887510e60c463758fd685c70ccc1b4923501ea0b6403942b98d6637ca007c20505c60aec12d800f062101fe12d8925125622ac03f85d90e0e13c431242b1907e43da127c40f061e4ca42364247881e3324105c00916a9063e5b085af1691062643f888103ad05ce00487e504363fe499c8091011a4f0201ec63f0c861cb439780c3007a3b2440e8ecc82d7206c40a851282273de43c5824104724d242ba807281834b9451e81a51951019e7b48624806306cc8a9400980ce002401887151a05019e060800901f600c444b90ad0e2a0f9411b971f1a8a4af493a80670062002495e80c1046e1c5444b80fb07ca119c8568711022617bc2f888490cd24dbc6bb41138062030400482370e2a03ecb8f92bd112e0f9493a8887215a46ac158801b0f4a099470295e481fb5c7c5ae40679092537434c86690d561b54a9585ef09be53a2004c0310e2a)) (q (ReplayFast.packedGroup 6 0x1b5e776827b0966377c36b471183a649da36bc8150f463bb4258801b04c24dcc1998ff88bb31c541b3445b88b60fba13dc27b03da17643d08817103200422ecc27b03da07dc0ec83b103e20a0c7bc93812fba5cd4045803f0bb2024440b850b0a1e169486380871f82292439b86d68bb362fc008427b876207c414185d90aee0dbc9c0871104f6365e40a87a28e230ec424597350e220da26b3c45b00211c461999339102a1f92141c06f00da10bc07791d1101907c61d884310e22359c3fd8c2d0ffa07cc077945b06de5cd41998337010e225424a848f062e0a0c93181f09acf1c4401f8d6d0862359c8e88d969acf1c4401f8d6d01de32a46cb471188620ec444a8f17112a10c41d88f2123a20da4b9a83331ace021c2c185d90346125479b83170e2207c2790c895011650346b34f17866e35441b380e905b201cc2c18d668be320fc19a94250c8517be2f885ef010d3c063df96c89dfb191c32085070cf526de3df8bb89017075478041f18022625c93e408b8762022c3a985810aee15f42c189b7101610c41b392550462021c2f28301096e013c28594250d3a00440f8964f1adb227c69141f1914207c4952848e9017022c3a985810b0626dc5fc880b04be08c410e88030fae1e8a4dbc0ed0bce1862405c08b011339f4043c08701111d4e1d8900b27de1d4a045c3b1066a0cdcc2a8efd011626dc26a858110161764079835d1ad926de0458efd17f2200a045cefd066e0cd4c2a883f076249e40458bf91e6e26dc40385d905b203cc78b49b7907e15dc2c18301136d3c5e40383190522013c18091c900121562045c3b109aa160479b88070bb20b640798d6c8113022c0448010936f0cdc19a883f136e359c25b88a1284a593a77ecefd06ba0cd441f80f501e603b41d898551ada3c5c03983190522013c28083011e371f543d04d6d8b021334039804f1ad93c5ec5f883f0aee431c25b83010f3e013c1464efd9e3662fc77e938f1e2d3c6e41f85e70bca561c11898549e2f0ec49c0951d10193bf61d893810fea30b400f87fb1bde35441b7973505c620fc19b89b70142186426684ab2ab21e9440b827b15ee07ac0d581cd09153bee30d86190bc219e277cccf71ec93bae2b887dc9dc71ae49764ee183ee19ac82a4ec9973a1ae45dd4ec790b200245d04eb996b62dc46f58b0c9d372ebc5d08a4d160a2cec59088551b6601ac7674e95a6622eca730cbb917562d1c5888bc517ca1c040f186b310aa3982744c89b21dd39ce396872f0a0e13ac00842c985920c6a736c70b08a9395607f90dc9aa703cc3308d529ca7216471dc00916d538de13987e49c330edc025823f25fe48ac82e8789066e133cc2a4e11801238443ef87dd267201c49864e1180121fdc3fc930d26721f92700c72f0e5a0042499c035006e47021ecc933115605741ec4dfdacf2225c2198de380221c7c6f1487188ba21c2376c48719521bb421588769bf31fd44c5c8730f0a15fc4c54d9395722af45788fcd15990b461688987113a27141fc804118ae252c6768943185e03643998df9169e2d946f58d93239937e62fa84c30bf61f0498494809bd31eac5da49c590ee1bb47ba424b867e0fec1a4824b138a585a125c24b1729377671188e90eca5c226eccba516de3bec5ac4dd1a9a622242d4888a9b9b37bc30393bc82ff05fc6e0c1ff0355366e2c08612859f22441674d9189862c026b9ccb50bf129865878d73176d11e630986150b021bda167c47900120b3a23cc42710ea21dc2c18adb0666005c23c8f7500e63e4405d939688f301b40d38a48859f109c43a88770b062b6c1998a61059e37bc0398479034e084c5244d8d866617ac4204d8b8c9a141c4628d89a032614a671c6af1997390465a8f0695b70ccc213887510ee32cc6548801033a549411c93f6940f41ac25987a493ff2d3c5be89d5160127d644c84331bca446401d46cb8fd23d9223fc71b08fd1a8621b88748933158c2fb41c180e2090a04ac7f522b5021611290a1132d018616a831c80830214243401d85920a2a00ac6af0ba2339a009c83f1995004600a80130022007401d910f00260054008804100c21ecc3d28094810b314c365403b80765ac40e086690d420212135c7f509fa5d920e0c03b19ae5ac2081c85902b6076c226870d020609ac0e0408599c6025201dc499140e002456d870113ea46dc3998013002a0044020803b30a619bc3318d89211e27fc04286af1132348c63d91229b13002456d8013002a00444fa91b70cc627fc357866f211e12645038d858e0235ce2eb8df293eb004c0088015003a338c4fa44998932338e008968a8933126432b888493eb1ed404a44998026005400880411d92191438d96b1003a38442f48adb1ae627fc35786ff0b9a00ec424889110fe338cc298855236e390475189f513925c3c7cf8d2d0aaa12647b24d7d8e0237ca6bcce39238135ce32685e11c2135be711896b08e135a697286e705b628f26b2c5c31fc1354e37386149a8b01b4151937a9a87373467296ef08e5288e30b857f1e0919463288a228af315e42bf875e8dcb1b947ab4d358a0e32dc00d84af0f421e9461182fd1fa9347646f89e89a3343341948b629a272d9459b85f50e662c04004889116fe2e34b33924310aa35746d94d038c7a074ca5e4ccf9e6e1aaa650cd211c0a363a415c3351b52) (ReplayFast.packedGroup 6 0x38b484d511d81de4472902c23f24094a866c498530c7e19140479384a527006cbfa528fabce2d7293ec4d30f1547de8fb8b64a4e308fc69c8ca910da59da936cea10241499e58c8b1b16461c047f35265913a10fc9039263887232a283cc87320f221d292ac335066e021a924d0d9173148fe91f8437087232a491d523f9126481a91dcddb1479064e00488930de9044e0c9862a81d30cdc074836c80172b6c3fa91831966002c0d48112a40f21d443b88011bb547fe0748086a3db200470545218a4251aa88fc71f223d479633f8ec28a17424c42583c5208640d4c5d850b2995476612690dca3af426c2f597f5237f195c6a78507103e614a8dbc8912357222c444975b233f16a4370516f992219128b5cb0316ce2e4c0f195af12de00244e78b910b8a35528add09b1a55455e71c8e92a2a74514074816906d235240d583b52fdd451e1998337269212b4043514587764fca82ed05d109e1e24297804ea25b123c24a82f1063544963f1943714e24ecc0919134812b1fec4398c690afe0252891d2671d85447e390801086770cec0435119803641aa887c30f1905442e3c28787286e29c4882cdd70b461f7a87cc2ab0f0a42d46eb9244a1ef2b9c42090930676135404350df951e424a86ed1850f4a41aca65987aa1ab006c00b97b50f0d43368f2885ea18f195c84d8640a18b0ccc1fa50c38652492480f50bb8bae17445d78caf173d42d63ef85a30fc53efe40b8fbe89ef13dc199809105520fbc17f8841214b17ac2f487238fbe1f942bb855489ef0ccc852836706d213dc1f783f5039a1c8c00850a58666429415590ada1362102852c3ef07ea073404f80110e5a206c6f288470c8a167c3f247238176066407c81790c9a1c8c9ab509b8bda17ac043508f881e4cca7e8c6250c561c047e8507381e206a430a505f8cce0eec0798150a08b143cc5193dea06341cc47d4e498cde012ca448f6700323924047851730a50c468c18311138926fe4e589c91cca34b44df935300d118e631c8237150228ec5608b3d168e2d042e8904516961b2c50c8a1d143e39944e788c31e0e2cdcb998d211c8a2bec44c8387166a17e4818900903c6035c38187050e8a33944739011082211ca822c8911a423f0cc064639824618e444893ae8c7360a411b9045077e0ee459e8b4b207e195c8268639010e17ac7a7c4ff1e9e1cbc31f46398ba24f5c11984b90f0e17dc3f38638a09b0cec9615045b05208dc7228ce9207e0cccb2f503f967a2d2c7dc85d110aa272c4e48e651a5a17dc9958aeea0772e0c3d58b84a013390459b973325253fa6722804e9fc32f5c5c28ccb17953ede5c48f07179d048e11b86f31122048a671cb6916da2dd45b28e3d16e1264ec1e873b02be16244c945b196762524582437596d22cd463d8afe857b37e45db41239dca3fa415e81231f6e08dc37982cf0d5a3f846908375176248b459f8bc117021744190981b177e37e45e14375a0120dd45a38b3d166a2cdc67185b11bf22d121bac0d9207617445b58b7f1772078c76185b913960dd44a384c318ae16c41fc8cb3176d40ee6dd89a7129a315c1fc903717122f5c5ee87af19662f3a81bcdbb19c227244a4954ca0132c245888b07160239044e58e65161e3c1c83d8b0a9fc33fa415e81231f6e08dc37982cf0d5a04c463e8fe1046e1bcc1678b110d5a40245878df9291531c6638926a9fc33f8459d894916d140265a18b0d18f62e9a7f4c237109621241e18fc30ce63fa47f9888911164eec40f86e1039e4024805c3391cf5402637998af0e6a140441f87a520760a0437a93b30b92046c7fdcf3710e93fce23284630022207c6ab85a50f413fa640a89d9317e24fc0ea80829fc3343c6f98b3498fb2cfc63e8ba29fab2cf45b58bb112922c1a7e1cd59138e3f0623284630021271e6ac8fc0857b048c7db823716ce0af44e3884b10920f0c3398d5924be3f0644593bb0e5e00424e3c23702463edc5b382bd17361ab45cb8b99138e3ef65bd8b9117262e3c09892bb1cf236e24e3cde524be222c4448937903a380215ecb930d5a3f346908b03171e04c46f94123846e1bfc0918b9317221c045c7888b24be37945cc41238dfe3edc11b86f3059e1ab4443888b05fe111c23280111922206c49b8bc3026240b40918ee5160e1c045824123823a212c1c380d91b762dcc4ce89a719c2078c6178905118627245ee81231266000415e49378dfe348494b89370b9a20ec2e8864716d62ec45bf8bb9160e03fc94e8ec3138e0dfa49bd805134e338448288c313923ee45ee8b0f17862dcc94e84fb03c6000401a82bd837a11c47e4874519ca0af449b4fb9968e2bec59f8b351d862cda7dbc23730f21bca7d9cb372c162cea4e0d3b7113e27027cac3f12cd6067403940eb81d6021a6fbc3211bed0f6e1ed90b89f1f09a4b6340298ba2016c2fb84c101ae03440144f7385565af27afc6b323ca3d927abc76b21353d16230845f00213d06a05808d187108be2f385e50992021a00ec22f003a55f279fc501099a14c2793c50d0c7e1c64681c6431a0618fa790c7870f0a090426e80728be3210443c85f09e3762ac0084f1785b20912415d8a3297917c641585f09c6f205471b863a9bbf26dc5d949ef8122205c97b48198aee4c3478d473793de20ba36bcd9d10c109ee1d8827b01ca1b5c0438335279d))) (q (q (ReplayFast.packedGroup 6 0x367a852d21b0039410664993e50f4540de3e78af8a00b087c64b4edfa136301c319c633109d3a763e78b1699cf3b7c6738aff206e2dd2673c9491b662bcc5884a0f9d6a4c9c6d9447f8642339a216cbb916222d1c5658b5e813f027c57f8a0f15f5027e04f83a3073e2c6a04fcb3507522c5a014c971168900762f085e90bd6426c2e6842d003a027c74e80290ca611fc38d9387200a534cae44ffda29e41b457c4ccf999e29a2014c01d0052178421685e90b9a426c04f8e9d1ffa52846f293730bc22e627fec5e1085a00742f49249213617ac04f84470bda5212014c5e90bc2173484d842d003a027c74e8028842f272c50c8ffd022900a62f085e924921714223909b040617340148217139628646f2811529423ff274ec891112e22042e28e9d139628647dc81151ffa085c15587df0fce217c51c885516d53ff66ce95c69d3b225c9248891088e080c0144d918bf217dc06c84b91b225d0458541678b8a2cf459c8fb91696059c61cce5d00d100a673285c515660b045608a8114762cd45a38afb167a2cfc59c8b371696448c20880288583388c4a38e650b8a18c41908dcf126631fc619840f1cae0d2c61c8db3015223a450f88a711860b0261cc855160e36ec5c84c33962a36ec5cf463196ce36ec57f45ed8f6a5a64773944d1705027e21685e10bd2027c396888b2812224444b936d042f17144e58a191f7204547f6953c822b2f945bc8b1517923b0c5c6409f803a10b42f085e90bda17ac84d85130c62222c4478891112e171410b864501fe045404f975b2bea2b3c6ce95c7143228744808e23139e3ee4559978d2296208a567cb7918662c52411cb6715fe2cd45678b6a842f013c4238c39104660bc7a097b5042e0a44030831d0fc601c42aa454d881e36cc2a68a189873211c027808d187260ba318c63110921c6c2f0842d0bd21cbc37f85cd112221fc2e28d151dbe2d145cc8fed1d3a2db4584840f01b24c7a76fcbe5162a2d2c5e49037173d3a76587894916e5345684d93c721491d5640d881d0021007600e842d0bc217b42f583c51aee213c64b86330ea9138e2f685eb0c6e1cbc43f8ffc803b34544e388970bc217a444886f30b8a48742e5842d009e17ac84d883f3086301c12f801d09c618cc31b87a3109e4bf47ad8c95070e0c742ad88030516161410f8a1100e63a740b283f69d3b2dcc5f093f91fed345684d8d1511023ab468a88811d3a10b476f4e9d8c661e8268ac42d1a2a5872733ca69199e41e268ad09b1cce301a216c89921de226421686311091188e1908014885b2264445846108be00446f29227088e1784311842d0bd22f548d7889918522e645958b0f176e2d141d192431d3a31fa311c8990bda426cb3c92190ca61c6c9e1904122dd10b644c842d1a2a3802216c89911163d146f28bc286ab1fd40f4930921b244948ac864d0bc2213c4208355042a10b43119187221545663fa878521b25d94a7382cf22b144963fa878521b2135426984ad2eca0b3c89241e99cb24c24c148e4303d23d3c027937130961fd486c878509a612b48924f4f8bd6006c00c86571e9d4dc672c8b991cb24c24c1498791c8603ec027984b26e549265b88b0d176a2f5c5cb8bc126a62e1483886af196b32d476141e9b05261e47218fe926e207a472c80fb26124924bb29372a3c3490c2e891e095674a745598b34a493390c7f481e91cb203ecc3c98292612391432b92490fea43643c28285286e136498692a0a493396407d93729fd360a4c2583b91fd107a6c148e5930f2613498481e9043e49229b9caa317862c3c5db8b450d5e490c67089c90e8a22446909086a6e3396482680870466325c9b7c8911a414db67328b9917862c3c5db9243168941c65868bb5178241c45a14ca584be3292721ce4326c722447e14e43b0f260a472187a50f4257fc603909b25e6013c902943b0c8e3bfc043945127f9390e2838e5926125d945e18e59261260a4283850d192e087c11f93630a1e1e8c0278f41070e07a48d7976526da5e3c7218afb2fb62bf2721d1af1c862d129b6cb73129633b49b6800926c14db64a589cf0a0e07a464a88910e5e222c223800926da3ee43578b3ca6db0ddc4b4914f161d07a65b38b3916a20fec56981e91c9d4d8e2838e590a1a325c13e8e3ea6c32d545a88afd24862cca9aec337284a40d29acc93f13b207546e886e0a6af2404093490f8646243a9aac6eb19e541e643a8f2320f14d4e5da85d1172d4d3e58185d1160d4ce62eb8b7f16461ef45da5335a8ea4bdc4cb5333974a37642eb8bb2a66326ac749532b8bae2eda990c5d11731032e0658086a63b2d145b98b0f23b62e62816cb3b167e40b459a89d515f509261248b50a62722240ea8886a5ef2d7442c8bb6a5eb60645e647af8f5e27fa6eec3b906d127768d789471bba2772979c6570a0e45a42d48d02a5e3195c690850710fe213c32293fd02220f12977c899269d4b466cf8b2aa1df43bc6ac92d1138d4b9e44592d188c20042967c45f09254b2e42a8d2d12ea218c34483f902ae0fca7cac583238a3e52963c1f70cd61d8a6c8cd911605448e0f183932245451e19a9146a58b0edcb3b443f887e47148c146ab90ee1aac43a4ffb88723fea961c0092059025604a92bea57b086473d52b3878249e2958c7011c7948161dc823f1a720a4416a9204a54b) (ReplayFast.packedGroup 6 0x2f9483a86b319a6280c5008a0b11be101c69689751aea273c7b288630d121a9439f82c5030622b48d64cd397c621147e3838f168e022e0458d38880f1acc38085d71406280450588df1a5a35d44e78ed910c61c2484c873f080e40e24f0d46917b90bce5c4826f17c61ee45eb426f85e627845c48cd30cda2f1432d8bab04de03ec5dc8bd709de23344d5811d284e22446264cd39c2e09bc17980fb177227845c48bd71caa26ac6698bab09de23348e14cd399862d1c481982907820c846694e5599c209bc17980fb17722e6c5f286b90ba204745768aad14ce4c7a669ca67155a2bb41378bd713c22e241798b9b01f62ee45f2907519a62dd459690b1168e0eec1c8825300a2395402d899d1cca30bc50c978718fe01a42238d2b17ba0fe47a8909a9cab09bc17980fb17722e6c35c811d15da2ab453380cd08ee39540a850b187221ae42e8840f064236cc5078d631432036c0698e6511d213043b590b099a7278439997c9112e1c6c09a863f186e334a98fc4770bf143b62b990eca34303fc8e046df81e21b7c30a50f38bca1bbc6f787fd2ac20a8485a855485e727849b5826f05e541d65f288551cd700245dc4a41a3422adc52087dc93c345ccb998b2d04de2f5c4f093269b0f0e4473549e196ea4d74227845120ea00245dc8855165a0e4487983cd0cde09bc5eb8aed155a299c3b88fb519ae2d1c5e2840f06421acc98f8db31ac62864509821f044e0884515894712e62e6c2e88d8701a623a43b589e1115e242c470853f256d4d7683a800917722154596826f17ae094c5ba885b0cde3ed45a3840f211a254469683771cae087c1148bcf1456335cafb8db2a64f1ec45e750f38cde43cc8e1ccd7178943ce137978712a234b40048bb920ea2dd45af83ff199141d63488be4a0bf41142148c531bde21ca822c8770de23dd2137d04504de410c82f916325d227e282fd04504de3b945ee8f67902a24fcb8f89d926b24c4c2318f1b0dc216846494ed188ba123a285c8491dca410c3338c410a1641d486e455f8642358a137c0091132224444b8b7504de4c9c1e68bb917ca2f1435988550abe3d9c50c8a1d1afe273c82286b317561c0442a85d70626189407f84e91da13d9e6d98863168e0fe41dd91c29da34dac59683910e7e1cec0ec85ad1da201449be8fb509b62d1c5e78e6b881e0c847354ed1829a417c0668be9168d157e8228bb917ca2f143598bab0e02175c08e8aed14ce2e6c62689ab13920c4cc538709210a1cfc39d80ff020e13a40ec85ad0abe383c25c8ed11ece4df22afc855133a39944b98a190d0a1a24034855f21e54c9e13783cd00122ee44488be5112e2f14359904517561c0442a889916ea175c08e8aed14ce19bc3338b89173631344d589c906263b4438490852132041c707899d1cca25cc50c868900d243ce0af841121e531365cd8bb917ca2f143598aed155a299c67084770bb509be0048bb911222f9444b8bc50d6641145d5870111322dd45af826f0cde199c5cd8c19143228747328d7f139e3b44707426f91222f9444c8b7516be00245dc8897178a1acc42a878f189a0c8c6d98a19143e251c71188c3264e213c9b38387165a25c4ac8822104dd4c9e0048bb911222f9442a889916ea225c5e286b316be31346d98a19128e2a2c9b38b2ca08b196c70b93273052330c5a3832117ca4d7497980091772215444c8b750712225c5e286b3081e358c10f931f019a196c596805104522f3c9b487870f12325c2c090451e0a30ac0d19763029a210440a8ecd2dd9358e6b18348a2071ab488153698036143481a535d8cb617a42f085eb30522ee4481838707760f045a3832126ba21245ba8b4717364bc44488897192e2f94ae9821f1cd321547348db2a6bb4bc46bb53279b3e2f72978d2f11a9d4c260ea9892a50b03cc94252f3a5e6353a8d1c33526b9461e5e18b0f1732435c5a241fb892a12340e381faa2df227494c4c0187723002877c50d0f413fce0d282d706ca10ea25fc009097d2706af88bd4897f4bdc27e8891097e0f947f993bb223e1fac37f9363117e0b3c4198b4516e62ea48778b0f2efa21244e08e911732198c84350ef89fa22445ee90431dca43ba7f9d2f709fa22447f984bea2af2ea458791572efd0f964458d5707ca11940084e919d221d0a4e0c8912b5513f67f68be0897f4bdc1678891117e2f548b784bf224a58743489698897f2f5497b889122de2e6445f82cf168a2f743db8b2b230e13f494c8f3713822c3c223846508c607e4008942b097e167432980931751461e5ea92f7112245bc5cc88bf16e62edc167918717524a5c9b9516f97ba224465895f093834bdc4488bd522de2f7444588890b525d6c00882f913824ebcb0f49c1a38a29140bc83f2917f224445f8fcb08ba160c4e0516fa5ee22448b78bd5310a4494a4e8bcca30f4bdc44887eb0d5e1c047728a60a2df179c9b45159a75e37bc40091a2a24b1bb409193aea1df2e1c852c7cf16553d2e17d826882d71f3c591413582d6007432d85eb178a1c6c44b8c9d110e04d45ee45ed80220444322416b8bda3d2a09ac71b1bca05ac9c481350c8917b684d85eb0bc217b27a5c01d305200747a5865b19ad3d2e85285e10bd217ac5d88b3f17822c945b6922d064243bc2e28bc9178a103c1ce87c31b662efc50c89471e96325a877cbc31122)) (q (ReplayFast.packedGroup 6 0x2ef45b585ff14711c3e5cf8b3917222d9c1908e688a2f03a40b9884f109222641e2826f0fea00240a48ebb0b8a1f9c41f83390676424c25584b9099e145c31085f30dc640ac18d945d1cca286475f45f397b62d0c5cb8b710be628e2371c5c51f7a0c6ca2e8ce3133a39946ba8a1914723eca310d01b0c7d05ce0b9982e8a2f00243fb8091103a3b34c5d90930e1e12b499144759c0225b401d431b97b62ef45e48baf25622e320b9cebb029203a400487f90fee1fd43f3866f0cae01344fb86e3113210cc674831b070e21a464186ff02e60fe423a88891036114c31084b9212614d400d85168c4317146dc8b9f172e2e3c58196370c4136e62fb89a71cca253450c95291696315c58a4c83913210cc443888b1036118401d4173886642bc008919f136a16847508173108121a644c929125de4edc857919e8dc73aec32b89f70cde1fd400481490b8a03a47bc87e7078a36e4730884b1906402c84984b90a5a148c2678087067605a443483f107ee0fe43eb916b111e383c37f8ce11cca3f549bf89c914323d9488786e290d31f9c2238881110660542d587d907ea0fe48b58e0f133a39946178a1910d25502641c09f1906208a8a9c1d908e53e965b58fa516cd443e5e48b7903c62c5285fc1652be939867308b74a0bb60445ed4ebb829203a40048f790fee630444c982f1a82198c26d98c5078a424c3c485e10bca03c4109861b238a06747b993270a624c3428b85a70fc93a6ebe28ba690cb3674ae28864818b031408b4db997562e8c74d8b689afb469c58b4c9d97022dfc5808b6514531acc6be46218c421b5a442c0f10cce053219bd5b10c5236e40828b0085df07d48e740e981d232740a4ccd70cd260ba09ccc4f1c4635fcad18db91d7103a607483330ff23de417783b9309608fc82e884f2e6638147f481490272050c1b7936b0f12066ca738173103a206c0c4888485df03a419a8337010e0ccc41f80090ff23de43fa87e705de03d426a86170c32199c331864d0d5a47140d190bf1dae313c51486a526723aea85fc3b5113244b2177d1c305dd3e965b6870119c536c66d88b6685df1fd400480e9066a0cdc0438333063e1fdc3f3804d05de27d4993982f099e42fa641cc4f1f4a320c5b18bdb17922c54c2d84492a75320e1878c8320b31edc5ad4fa59f4a2c627edc44927a53e965988b25164611249e98af89b632e7c6ce8384989f3f6c57f839716352bae5f28bc516be2c445ba959127a62ee22cdcfa5172d0bbe4fb8d250b8a0bbc76b93710bf2008c352859b15d6499c6278b6315fa5c5c5a64c4f989e2dc45bc8aff15122b248ca4c4fa2863f6c8874aeb96ae2db458489d51745166e352859b16ae2f24be68bc08d4b2ebc5d38aeb16a5166e380926715b22ef45da8b07153246545aa40e980123de43fb87f50fce597c42085cd263e013407492311bc64ddc9778db10d4a426c044859b0de617144439153010e12bc25990630a6a211c2d68369019a313c82c938726f141665d78ba1171e36d47b24c4f8fd62f2482c8c4ea70f16ec3808b23270b1edc5da5379a6fe1cec4e593791cca17e45cd537f8fd62f245b68b092716217c7ed8620a6f3272c7328d7f0bf25e7cad846a584725d2471694a504d1166e3fb92311f3221040048f790fea426c04486e10de616942cd91530d4a14d29bbc81d10361f5c01d846507dd378e44b887908ca118c6f15257a7d22d3a75dcd9d10be28647118d7f1172589cad18eb909de3f42074c0e91b63597cc174879912e222c444881d223d0d7e5b88b6915fe2c6c6d88b6481d34a7c43c83b5070e597c98f804d108217340048f790fee1fd43f3932706be111ca6992570cae198c93682ef0b8a03a43c18ebb0a69495e02687e724ae14ec73f84b90b8a4dc42fb9373973e2e445a88b0316ce4f4c5c953718b8a26747328c2f14325c8cc2d8c6d9b3a217a1afc7f710f20ed4993965f263e013442080091ef21fd43f38c6d06be211c80c937086bf0ed44248cb11112195c17786f30b8a467c93681cf039203a41af8363035503a63c484b9099e51740438e6501d228641fc86d72a154dc6423887f24ae1cbc68a4c6dacbe4c7c0268841111650244478847103a1f5c92b8c6d04d24d7610e909a90f3597c98f804d10821fdc909884f19d248ac42587832136225c0448673264e14d425985171fde21e2993c5c90b3621e6a699408811321e4044531facbe470e7da982ea35b1d6c423875ea2ff03344eb4c9d877208fc64e905c85e31254178848e92ef56e498a897716cd42c63618dbaa04762fc48d4e55a04657147cd4c5f8b9e317c4224d0786762102669c5cf1a0d0cee19c833a9337133c8bf491b8022205c04146718b06123c24681a305aa01ca2ddc7011cd5159653b8e3685e74d042c1887483171874179866529022e6c28c8469023a19c45018a01141633846ba89cf0e1200245dc87010d5e46044668e030e7e15942c585bb0316079448d899a93c345b4707873f0e763fd40f2858b122226064c084f88ce30bcc137867117c51a9626780868ce319c442242f185e25012338c26f17c60e641c78b2d007e2d1a179c26f17c62e2417987d11659101e079934107664f649c08dee85e709bc399861d05e619c20cac18d032a1cfa179c2f3171209bc399861d08d204745768a6700122ee42eb870113c2) (q (ReplayFast.packedGroup 6 0x57c03e854098fb27145ae4c01a00208e40764adf8e3a04443284ad38d9a035c623447799c211dc02d4327864e034c1a64a39a23e222a495c92b04b528a67bc8f20837f06ec0df94e093fb478cb39497791364b1a4b6cff5098d039e33086152506039a48cc89111112426076884086f30de42fc48e390b625da01ec0090079176e2fa85da849711a412548bd91c62d6a1cecd3b15bd0cde30e8336849f0e74127475787121d5a459d6ab309d18862f586208acb20542b24869873e423a432c8571179139e19184e68e1f17ac96c46e382de62ba36fc5e30dbd05f60be90f28daf0cd460046398bd63c9a060c6e70181179e40a87dc82fb5e6c2f740ed8bca05f2043c0ed010d05a60b4808682df05bc04340e381c6021a073c0e7010d0396072808682eb05d404340bd817a021a064c0c9010d030e0618086817f02fc043417d8bce021a05dc0bb010d029e0538086803300640be4179803205e208bc019022d005e00b817c8c13005c0bc45f3940634b4a8645178d722c7a216c8c116d50c6e5888aff15f241b457e42a7872603644fe42998472426a124c6af306d06f63fa806b2b2e2f9a035c7e70fea3de40c0800901d203840a4801d00d61ccc09887f719ae225c6fe88791bc619a43368ab3088e534c8d788230b8e06f46ce95c50dae28645098a1f1cca24044a38e2311d225644618001049258c41eb83d52ca611bc236842d041e06bc184830d053224e448c88d903ce13048ed8b36837b2d2c5cf8baf01262c52035c5c519d605cc0358835097a06f459e8bbd176a2ec45d082c12e662dfc1538e3c837b48b442a8b4b06362ebc5bc833d037912f65cf8855172101ae67581730b8a01ac5cf8b9717222d9c5c98b8f10be1c0450e8fbd139e5ccc63c8b0280d733ac0b985c5026201ac19e885f143239944a384bd2e66145c2fb84b90f12087c2f982a71d662cfa153c701054d17ce5d387b516f912f609885f918124b0c6dd8b05258636ec3808b06867b2ef45e48701175d01ae67581730b8a01ac42f8b4b06362f245d78b79037b5cccc10406b99d605cc2e28131143239940358b4b06365ccc619406b99d601aa0b9c26f1cc101ae50c8d7f0b8a04c40b9806b04de581a0b9ccdf2e6631f2035ca1d139e28646bf85c50ee2390403597332c1e05cc804406b9afe39942e2851716fa17cc59b8a47170a2a34b608321214e31947fa876d207900760a480e101d200247bc81810fea60a466c801d0b8a29bc5f28ab515ea2d2c5de8b9f17922c542e89243134e338448288c3139227d45bc910f073e13ec4a48745037a1c0c2db88e71a8500763fa8009029233642e280e1305203a43f389f5156600744b68173167a18e47b2806b2a9d05ce559896d02e62dac67186e282e728e450c8e65097a2c1c9a788550a9a087c8cd401d81c260a43f387f5001203a40a48cd913ea00747a78ab30b8a09b45cb8b3917222a445818b670e1e2e4c7b288550642078c4fe8a13143e033c4618ad31ba62d4445390c91a0d00762e2884324920074420831f02e62ce45818b6717263a3494a4173956617144b6903f21fe0b047b2817314322c04a598b6485832dac55d8b0682e71714559896d0ba23d9442a909f14322874673876d0ed6399471182c1139e1c143818c650c6224ccb5488af089e23820a4c0e101d200243fb814902e60cf4c14864d017213543938e7f251200f219ec0e126d60cf4302c65f19ad0cf6070814901d200243fa87e7067a398448486090c0a0a9a304cbaf167629345be8b0516d216e494a46058bae1c0419b8d7f1396119c64e8b8c88cf1c042dc92bb0e861acc887433d99d603820bfc6b31b0905ce070814901d200243fc8f790fea1f9c2f085e70bca4dac04382330f1218043048605109e0e1c1df8cd71cc25d7473085cd02fe05cc42a82a7976a08763da8b7e82ff2cf459f8b3b166a28a457d4173809e20fc2e68173087a57140bf86d7011a286450f831d1c4635fc461828b049a36fc8e0951f13da2744bf98ef31d262da20b9c8690556206c402821d1926111c126853d02e63094b308a1882e72dac5b686b31b71052611798c4821f09bc58840e181d200243fb87f50fce052475d85c502e603848d7884f10920e1c44c8db126e254e4a8b8d9d2b8a21946b18a19043e388c3c484b91c1e568c0878789192e381c77f410f81c205cc424889901d2213c1e281490fea54e4a8b95c50fce002475d85c510ca0e1c50c8e231b624dc445c91af1b3a358c10f87890972383cad18a1d139e22cc066843d0de63de43fb84cf08ce0244046881d0aaa34543f28841054e0bdc01e833d111e149408786ff24fe05326aecb2916e24a8c5ad446784d238046ae888f08ce49d40e381aa9abb206c3eb803b12be20fc9ae4ce396d617445b3496d967e2c245b680d9205d1b8e7b28d5d0c6117ce2e286e30be5145e7d28b6881c305cc75d814901d200243fa87e7109e212444c83c504de145cc17896d0f1212e42678ce31cd22dac5b380e116d939a62e2905d1cd239bc51cca391eca2cf2737ca191cca39bc707979f172d39be50c8e6528ba2e3a734cbc10f6e2c92070cb7916d203847b24db996f22da442a87012199338e420904d21365bfc7c7496d80121fe47bc87830486402c434881b0a06324c737853090d3005c00d96ff0076528485f45ff967a) (ReplayFast.packedGroup 6 0x33ac07e8d29028e082cc4d8e45237e0efc02640fd81fa0b446d88b63169a082c57e8b5f01aa2d44022814700122d542e8843f16b23e0c75182a7169e3454599443f81aa2d440048b5501fa33645ab82d116c62d7c0a38b5d289e20545a787a10f462b0c67382110dfe384444740fd969a082c57e8045028e2d4c72380fd16ad0b465a6820b15fa03545a880450a3a2d4c7238b57239a22743348b5d2eca27145ac82d1087e2cca28ec1471122367c5ae420b84162ccc6618c4107763ed45a9884f169e19b44488b5716be03545a88b6300122d543808ce6868746644e4420b86862d8c959820b06862d8c1e9c65b1c2d082e1a18b6322de2d5c5af80d516a22d4c28e866f169e0f4c2dc8b592106082a28ec34318f90f4e1a18b63028e2244285434386420cfc5af80d516a201145628a8510b636c41e98b591f0614745a695c50712309c3e18a7f1ac6286458c96e90aae51fc3ba83428aaf0f0c5ac81471dbe4bcc703451d87a62d645af83c110b636c406a8b51008a45cc4818b4f24ba2d4a1e9cc8d10b636c4190833f01aa2d440228b4d2b8a0e244318d631432087c732878909720f4c32d8e0f16a50f4e06a804510b636c419f95c510c628647328b51028e2d7c9b38b191c1e2d4c3e792f1169d091e60a87a281ab3f545af86df048e013458c814701aa1ccc77f8fbc848f03544e18b4d0dbe2bf4022824703d23e3a123cb5f16c601144e18b4d0a3a2ccc3028b57048e28744e780d50dbe2bf479d8ec3169e0b96117930e81ab18144e1851d20122d8cae28b3316b21b7c57e8b4d073e01140a38a3f150a2d5c1238a19143a287c4a389cf1186368c7e482e50aae46bc1e9845101aa08ac0048b5516be36148088b531fe21bfc462500993862d3436f8afd008a39647c7cb532d12391c5ab4f3b93862d3436f8afd008a197c3318f8f16ad270e67581471386342436f804d31363bfe33184db0a6e14ec2828fb293872d7c67589c28dbf4dac58c851d166601148d7838b1dfe45cc5a686df16c636c46c395c516b2358c10f8a2a9dff4dacc4d46df8cce4dac28e8b5d1dfe43643fa910b286e1e1436e86df21d93bfe9b590508a3b259c302851c83b711440ed84708a3b14741da8b4d0772480c57e8b57008a051c7238b531b16626a723cd850415147628e8b5715fa391c58c8cdd0c9a2d4c022800919d62d546c28b4c9c8f35045a787cf16bd14766a0851c808b391c44b8044998b0484043451d8cbe1472022c04516a23314723ce4716bd3b3633393469c8f2d5c0228b510d5a00245aa86b316c62244439887727d62d4c2eb870119622d3c723866715fa3bfc75fc5b903c63a42723cb5700122d543598c7d9c2e2d8a630c2110485147666e989a808b0114357820a808b2d5c94f8b57008a626c702889d1c8d0d4e92a8840808b2d5c0228cd916a501167668ebf0cda14745a688a316662bf406c861d235e0414599838d169e051c6148b1906a601148ec93048a3b3afc3368afd1d9a2d3c599839f18c22d8c44e91af020a14741fc8c7c9d9b19a475fd1cd1c8f2d8c630c6b90415051e830814716a203ec5aa8c610d721abc5b18b57113a37e45ae4c619e76051c07d8b551c8e40245ab8c61139635fc75f865716a61c04a6c4ebf828e391c8048b5701f631844e58e6526c22d6c80d8b5e98c3051c07d8b5516be3afc8048b5716a2391c57e8b4d03c63cec51f8a851d9a1cfc3a2884f10921c141c3889116c636c463089a71cca230c50c8e4d00d2104492c4c61828e03ec5aa900916ae3afc5a68e4715fa078c5a8873f0e022d4c3a285ad1e7617449b085f70972318280dc7b719ba2c62804d29f1e753afe5af8b5b248233a2723cebf16be391c82c8b1899cf1abc72089cb13923994696897519cd400635792b09f67114c6af414796b63ecc0a34ebf9d7e4ba45ab4fbd8f9e2d3a7d9cb5f1f660ee45998fbd16a639645b183bf2b8a41846578db1235e0f0c57e8b4d070e002444b8b5516ae1acc6648d63143a087c4e78a2b1f1d3ef67d983c315fa0efc5a68b5f1f7a3f563028b569f7b078c0048b550bae1c046f98e910d6616e45b18b4f112232c27d9cd411e773cec5af4e799cf223ea7d2c6cb1cba3b0a7c7cec3169d3c9e61b93de9e434d5c50c4daf8e0236bc47d425da08a09748c14eff969a51a45ae4a5d8e021ae452e86ca9d9b19bc32b8afd16a6078c6aa4ebf96b62d7c8b18b5101f62d54357921b22e62d4c9588b4e9d77339c5b14e8da86e1e1a723c3c31c7e5d4c5ab8e4716aa2d8c6d886b31d1a28647374e8d9c8e2d54ba98b5716b635fcb999829169e23ec5a94e6fab8e31b4b9c8e69847e3a0a723c3c3268a03ea703cb4f0f822d7a051cdb1014636e600492f69b632d8c0048d9c8147028c4498b5f1b622d84439971f0dd62d6c95f933a9b63224c00480a31c0e376c3758db116b232cc6dc82cd05ae206c3f18c5b0aa9381e51e80a38fea2d640518db116c1028e3fa889d014536e60048d9d16c636e43fa80a3801236745b18b5901462ccc6d88b6125322bf4b4482d116a136e64e2923b059a1f7a6d8c7bf16bd350e287863e9a6b49541b64d158cae33740268d211c8e141c29b92a11a6a1d3c2f0921499cf28fc2e886af0bf2215443181910bee217c2b58ac5058a234464ecdad115a1a1424d807d8ba2215434486850b22))))) (q (q (q (ReplayFast.packedGroup 6 0x273c461880f081e078ca108473088e209c44786ff0e813e3e19980931bc7378c4204f8b96ea0e4c5754f838f862f327bfc7cf170d1e4e0878bb9178a1e4c5d54d179efe345c5a283fb2bcd3dfe5e18b2b292a2c3a7a2c6af1f6d3c3e0878bb9178a2eac5a387938f263a4a77fcb4516562edc1c5832122ad3b9e59e8afb1d2638e464241fb9bde471416a81fa9dbf2e645db900117513b1e5b586b316f13a665e68feb176e3e945b9489d8b421f92020c89d00811c7632985eb242a190c38e97b2905b45044164d37988a090469b861706d2135492a4c4586d631141b74e3b8e0238ea2ccc4db0cc614ec29b85991f6537f6b148b7086af0d5c09080889bc717848eb4c45988a495269ecd3d1b2b37bc21b8d949a7b300469e8ca901ea10e430c878309aa34d269ecdfd1bc634f26fecc010c32378e26e968c9b2b1bc46f78ca9048236541b68dd5a4aa36f626a878a9b2b37bc12086f1195218443c54cf9866630044204bf199f20d4218dc6b32ca10a264f48a0306ee371c10f8bf1140230bc1e691af07f60d2c50688c310860f24224914b1b923c64b56811f049a0c0c144831a8a3b434c32c851c9a17221c44484631c0133be3348b49162e1f345a34669966a0f1458b8afb0cd2335e59b87cf168d19a66a0884f10962ce432b866916762cfc961971711222d2a11ec23d05152b8e3d58ae2925f4d0cbd984e10c2d243e4a98bb6912f2c9c3db8bca8f5f06941f9474785fe54fa336c9d516290d7e2eb92a8869f1fa498a40959112221c231911e8127335c44b834f1c0a024c3348d76812702541a7971f01261ebc334865f0ca6225c425923f076a3e0ca699893261209aca6581c7269a46b21a7c8971096024c04a971f0f5e194c32f866d112e0d7c5d48387069e01121afc0952e3e19b4587434fa35e111c4fb8105190a25444aa8b4506ee24f4714862b0dfe13a46ab94bd08c22dcc1fd931c84d7369c2e3409581260114329865f13ee19a4336889700121ccc04a8b7d17422e3c5828ba71d8e0d3c59d838d159603645d7835f1b2a09ac3a38873037a2ea21afc765098633bc487434f8ca602543348b7d112e2e9c70287bd1641025604980450f5e111c329865f13ee19a43368897001224bc04a88ff12a226ac19b86ff04d60ca41a78e0518522accaa08eb92c620d7c0008d9d1f7a2ae4583870b0d7242543b584bb2ff10d3e4fb834f163a2be474c8b28869f01141949053189e0e5c6418b0d2be2043a135c0930f5e19a432f8897110e28846e8826b1b850a9635c8c18812b02545ea8093008a0ca404a892f0cd219b444b8dfd1d722dc4711896b17ae0a94594800b155e49ea152c06b0cda2c3432f8b9706ee33840498669112e381413582a5069e2d0a04ac92f012601143d784470ca6197c4fb86690cda225c0048dbd1a1637f45808b6506be0e4c711896b17120254702826b1f7a2e3204acb1d155e2e34005c00b012936f61948f8b161e26cc082895706fe0d7c1cb8c291655342e329865f13ee19a43368d0b0f6a21e2685c7af0ca6197c4fb80930cda37f402284470cd2225c4d9895706be1ed4087435f9bd63ebc1af8e05166924be3298093008a197c4fb86690cda00244978b8317962c2c27783291baa26ac4d9933512ae37ac6fe8b6e925f194c04980450cbe27dc334866d001224bcc1886691dcd24be9968bd710f21d9419497b690f351dc5d540938f5e11942318011112e447c443859d1bc63b7c22386690cda197c329887917562f5c5cd8b1117121ef40498f0f165921e676f8de310f21ed45ea48798cd2378c5c347af8ca6197c334866d112e21e477f87af1dbe222c3a3892f1c0a60ba497c88b0dfe2e644978b4517c22c3c43b83f9158d24be4fb8337135633845cc8009168a2c3c4978dbc8f5f21e432f86690cda225c7a287af1f1e3dfc02280091a162edcaf88b43172e2b2c586501b87160e5c57d5009a1ba3f54048808d04c662f4b1594bc9fab41dc86e4fbd96fe2cdc5bd8acb16010e8e5db8b99161e2d1459583a315953e3e7a288790cd2225c5c38e0521493e2e5c38e99161d1ebe43c8be11f1621e4329865f13ee19a433688970012222c37f874710ee0fe45cc960524ca4d0499987af16e53e2e7bf887917a93e0e702929320693dfe44b8a389e8b21e45ee4f3b960e03645c84eff90f2472a51cd3bb14713b7e44b83e5316e447a4fec9fd1d0111de35c84769c8f380497d895f0021381e4668ba887a30edc9424195a56a218a059c7010d66280c5008a0b1a5a35d44e78863058a25d42eb8629032a1cfcb5489970d1206c405988d107a250c26fbc6bf1f15368e1cd8b0e9a871ba48ee4d239d262ea2607ce93181d339e88f888698fb1c6438e8010944f174435c8c46941f018c3d349c58bae1acc7bf86249387243495b46df81b20de2302c43f0c85155e21f86430a3b18fc088882a887f301c84d42a7a23e2232138c84517bd072e13881cb0c1109c6add81cb02f1082e3248d42835f06bc0af4205881e01a20a3cf451c02222a07ec0d9141d035644e8310808b03f4022843f1a45011606a8b5104162bf41538b532a3e51fc02281470f1e2b145428b33235e03641c68dbd133a269c6178d75120a25348e09211145e04945138df7040a23841389324887f226407e42d18cae348428388a32542353402642a781fa) (ReplayFast.packedGroup 6 0x1c403686faa117127c342916d0ac228b42c78edb898e422c27c434186823b6a84ac5b30e061cea847c83f265e426a83bd245048537fe076864b2886463430b8f6f009a021c03984ff1bfd06ce0d996ca8c3f3384696861f10661b12830c78529d2202282ec0f5195109263828248865f1da419788e4a0b3185430b8c4b09c1322e18f8c8aa0a75b844395051916e235448688af09364ada826c01b032d40fe16b81a500e514fe3b3815d20b6439c29f8c16a05f46ec5964ffb9ff61aaa815c0e11f490d8e1b191ff1ef21e1a7d9c5c309b214ea7d2c7870f0a29c426c84cf032d3e4e86c87f514e21e1488287e29f0743643fa8f7da86e1e146eb84d9099e024405081969dff17849794edf8a020cea74ccf9324a937fe2bd85329a6f13546834c438bca185430980f1185a4ec2607c4b921224372497c0f31a6d20462f0864d27be190c0e9892e8e6b1f9c4334525839a18221c2c33301120aac6218f72832f1f7c3f185a30aa9045626d8d27028228c2033c09300ce04545d44067981e065c03383c319d62f0c5b98009161e3fac6ff406780ce065c0048bc3181e350475a83852e6640ba1c2c19719d62dca0cbc009181e065c033880f16e64bbc44c8d25008a32c482183a2832f2cac0cb8bc283fb402c132419780ce3a647da8c0f10b63b7c0cb87e7293e2d143cb8b98832f045474c8edf1022019c7da866f17ba11a440787c3179a0e143d087a32122519c77b8525029a065c0fe4385981e12fc0048aef1432399475a885b00ce0454408880f179a1e843d190910a0a140425c8e0f070a497c6c0900b06761cd276fcbdd00ce20444078ce91f053a660048c0f1fd63a62674cce90f453a6681f8bc29bff00246c28bb6808f35fc0234d81812202343709802981f203c4088115181e2f82543ca8722d935b67779309123133a6331930f09b603b4108878898672df45d78b8f1d462e92033c1151752203c4088115181e019c5f04c15977a2f246bf89cb0f9e4aec598936b0b89019e5e18b87101e2f744088009182a2edc38086b32576272c6bf8066808f18a496b8046982b0454004932b1751303e777891903aa628c370481396fa2c146ff8b688c6722644fc42d18b4a3bba08ac1151026204408a8c0f07820b4431983bf076a203c004882525de58841d18044981f33a408a4633822a18cc409c899195d18ce4078811022a1e8c67483b518290456408880f104a20444098c0f109e194c481880f1a9e013c3198d2721de2f7400485c51a0e35b45de8b9f022a2e342e889cb0f9e39945988c33240a059a6b6c811101e43bc4098633109e194c6838d27001217144818d4f17ba3fdc68bca1d139e32765b98b8717863b0c5874c0f9026213c32b959c8a1f1e842878641111e0744c4946338c661e82531cce11cca272450c885f0229283e7399168904f0c3c224832906f6388c4b5901727a22f22412ce1711223bbc48c93131ab218d4507481390222f7425f8b730012024c40983c30776196c5958b451c2e2f847f58fb32f16093a409cbdd01262f0c5b98811101e12fc5878825168a209c5f0891926c6204c223914f0089209e5878bc300123fac7d24825961e2f740498bc300122dcc408880f0772480c595830f10264694223978b12323e3c5f08d151d322e1a409cb0f01262f0c0048b7310222f74407896f139e204c5f08feb1d86353c5c348138126203c4488eef1a421bfcbf3481197ba203c049881117c2224477789191096111c5ea8813104a32bc6858e01008a117c5b98d170772461a412c813101e20445f08919088e22444258093178600245d488251ada0efc77f4825902600245db880f10222f8477786ff112221240498bc316e620943318b990d5e2982412c09310262a8c0048bb70bae2c3c407881117c23bbc37f8bc3210e3a42409cbd517ba20445f088911092024c5e180090cb6199c412481197aa20444098c8d17ba00240498bc31022204c5318c0f2e66209c5c34c0f90225d7a531d34522c60f0c868481197ba024c5e180091fd6203c25f92ef10223e945878a63268a0f0cc414a63897e203c5ee92ef01262f0c0048feb10223e94587988314c65ccc5c34a63901e2f7497780091022620c25f809317863fac7d28b0f104f60a476f481197ba024c5e1800910222c3c1dd8cc3268a213c412cedf1b012046199880f17ba4bbc5b98009176e024c5e18feb097e047440888251b0a39fc5d4482583c6002440787450e7e209c41286ff15de223c50f844711860e4c238481397ba2c3c00480931fd620445e1881316e63b0c5c384bf008a3c7c5318b45181e3df4a774c0fae624a3a531cb0f10260114004809317862dcc5db839f2f164f4a409c009176e024c5e18feb101e12fc97788991a4a0114b378b45235e3a041c691b5143203646bf8c0e9023024c0048feb101e2724696881125de3494a9380449023024c5e189d311862c3c5b988111de60112408cbdd01262f0c0048feb1026272c4e48d2d176e2dcc25f8fb7168a40ac3f787ed12ea39945748a6310220f3481f8ba925562e642e88e4d00b617dc61e88d10e0a327281fc009205f2edc3808a60a05712fc42f4fb79fd636ca7d9c80f0f42203c49d8fb30a1e0044c0186351f6d3ef68728b0a9f6f203c87795429f67426c3d087a30a1e57ea7d2cb4516e636cc1cf8a1d143e)) (q (ReplayFast.packedGroup 6 0x4de84d85070a3904a65138ac915da0d0c55e89bf15da279c1a18abd012e02644228a0b0f9631245668129019a04da513cf89049a279c04d8099144e2b142248d6f1e31289e1a18abd047e279c57487f50fee002457a94f71f4e2b640668a2715a13e9e1a18abd047e2bb43c484db13413e5686a909a9a6b365430c84dd09aa3f5c69a4f93b0da1efc5764f8980f201dc03a805700a601547c48c3c9317224c4c54f899f12339c40a8ae49f13339c3d18ae4980708fc1b38c0324a93b260428cf480cb012c1de81f71dc249dc0e981d11a860c640324eab9f2a21d2717c16900e5121e449848699d32b74380959a99cf1ecc576444d93ce025c04c844c991327bc4f3913693df1c04618493993ce2112496c9391259279e4f383951591279e4f38aed06862af41cd89bf937e2ae24f3c38f158126fe01f89a18f962b3249cceab046203b2496c0f31d5608eca0146df812e026456885d10d5e1b7a06ac0d518790d0e03a807700aa01e4029805706862afc3db8aec91b3103cc0547f38ba226fa1a1c07900ee01d402b805300aa0d0c61e476f899a184a226c105024d0d0e898809306850eae42a8c3086870eac57a844d15da2b7413687c30f9e2b845668fb5009a46fc56a86cf15a200243618ad92d5221541a146cf902a33a2226c07900ee01d402b805300aa2bb422687c330d911363678815089a1e1c00488190fc91b3e13698a50d9e4cdc3d146cf9f4e113603c807700ea015c02980550d9e1134c3646cf84da29c436790911b2d1b3e3c180090fbe1f8c40b8dd6875711345708df907562b2444f91308757113457087f50f0a12e486c856d15e20eac36791ed228e1dbc3be84271ad61ab46ca857f1bb62b4437a8cd3034e2b5484788408efb43643b791ed0fea1e14a1b8f830ae6539c6f7968c8edf46c4b4046cf84da113457080091f2515b64488df8889b1f0c5764443899a185a216c841213612cc288859f14ee27ba1efd62b2eb10036006873e85d30ec46bd416180e61ba449640f79c5e2802042c77d12b60ddc6968857080a216c191800901ee2684431856d08860f7c65e8ca306963e2416188b711b224344908939010a10b436782e9015611340b086810ede265a226c07b089a4424b3946cf977201a45cd408586ee0c8c69680091fa603dc22183df197a215c20288631f121df44d0856d19460b0c02f89e711aa1ccc2fa86cf19122ab45ba80850fe532266968857080a03dc43183770012110c1ef8f890efa0c8c65e89a10ada328c16188d91272256c64482e990ae101419183d72aca0ba48844c8990ae34b407b89a106ee00247e9844307be328c161840510c63e241918cbd0ada1df42fa87330d9e1a044cb840506ee34b400480f708860f7c42b89a119460b0c4318f89064632f42b6877d11b224843b7c7cd0ef10f7e42b840510c626843f3885b07422dd421687e916de357c1ef44438ede03dc5bb84491a5a1dbc07b800913422f8c3f48bd117be1f9c4ad967305261f7c3f1881b1bae530c64443d9913610cc8ab40f78ede03dc7e9889b10b60f341ec8bdf071a2c4c22197971036339a221c38711360cfc0fb8493091e5194169844303523b2488f82a70ebe1d7440d866b0b8d3b2618b91509cdb1c6c44d8e6c87b31dbc07b8fd311360f6438d8bdf1cdb57bc89043d981ee3f4c3b78bdf0e6a0f645ec47359136205487643d986ee328c004876f01ee2eec5d685d710ae0c8c4cb820917c629ac558877d12ea256c69684051eae1cd443382c30fda0f6482d83d71cda1a2239ac76f01ee2eb420288571a5a00245dd85d70646265c3b28bd106ee328c10f8fd306960334764873529c503de7e990e501ee455e44d90ed2cf2206c008512191363794b3c801081ef3f4c1bb84050646215c696838f06960334651821f00122f74a5a8863121e1cd407b50e586ee101419188571a5a3f4c1c7834b019a328c10f8cbd00121df44ad912117ba2edc55494b51342218c8d4856d1f12243c46a873521ca2e1c4cb87d121a544867e9889b0865444e3d98bb898372ac45358c1aa2171ba48c750ed9112339e22f8ce6a1cb1a0485082072ac93f4e2028d2d10ae218c4d0837721da328c10f800921ca3a0c7e950ed880a34b442b886300121dbc1c7901ca1cb0024872408586ee215c20283230742371c8608084a1cb34b420283cd13421fa4876476f8ede34b44d08009012643943f48bbf22ea2eca869c2c328361de23b7c0091a5a3a043b790d301262ec4421885b0b8a19343338ef5149a2c1c9f18b6b113230a459191058f7a2ed45db90f3927e320c7f5d8a326111dbe869809306ee216c89085c50d6619343318667153a295c5d18b0917020e34651821f0ede3fac835c06b0f0d1dbe2eb88570646265c1bb838d1946082410f8405241a041486986630c9a1dc43c7878909aa41ac12691c112aa24f4907876ea1db2f146648bb8a1cb2f148ba8bb8a1a70ddc696884f070e47c44d0501b867e406c88950d19736476c08750cf819a1d5a3becaed219e2b443be8af106ee34b44d087e70fd22b848688387071a4d1455c477d80ae014c03b807900aa01d4869986d06ee34b44d0838f0efa328a869cd2d13421f9c1c7837721a33a7c65150cf9a5a3a0435c8c308ef31de48fa473589b6197430d86ad0e6a1e2a864c0091531127624e90cea17f) (q (ReplayFast.packedGroup 6 0x27dc274885510be28644a38d7f11922db402a8b3f1d66210410f84b3192d02765d18b6917422e3c59d88551eca0e24190840f1432358c732821f21c6517204bc9f70012171440a87a109d2027404b88150f4213a4004816717262e445bd8b950e0262b20b3c9f7102a1e8c12f87a109d2002406a86ff20963d6c2328011239259943f2833b1a0e0f7405f94c702ce383c7328a190f1a4ae4207930a82cf1ca4261870116fd03563128a87135635fc3948d2d139639045bf86cb170502762e28baf067a2e7c4d48a86812f2e8442a8c32808f205404c98bf19d61e8c12f8075049a1e842748093001203540238baf17922ef45bc833d0bae026c6c289d51696171402280ed1a55011e06a8093102a33ac3d084e90f460934c5f825f00ea02640048097013a2dac5d88ba113a20e4c9f1804506862cf469581670b9a011c50c434383c63e0409486ff05a3111c7ad41679a560ccc5dc80ed2cbe2bbc3f48bb2813b035440a8099317e33ac3d1825f00ea09343d084e9012600240b38b6d16d23b1c3808e93013626ac6bf8b351a5a272c66e8b751c821b2c5b2809d16dd059e06a8093102a33ac3d198bf04be01d41c981671746175cc5f881519d61e8c12f807501262e8c06a81050f4213a412680990012025c31589ab1366255c53683812382015441c8b3f12120ee42e288d31725059e06a83930126205467587a109d21e8c12698bf04be01d404c8009012e1acc6c2816712461bfc7ad844717563b0c5be891b08ca4f4c02241678d6636144e489d31a5a230c6d98ef3167601141dc833317564e343658ba481ab024c40a8ceb0f4213a43d1824d317e097c03a80990012025c57f8b0516122c1c58a870101aa271457d40d5960e175c359870109d233740878fd1135635fc69689cb0d9639045858b01013b14ac9024097812e2c1c42a8b14812f027442a809707262daa04ecbaf16f20cf408283931fc9026e3808f8081331e841688d6c812f20d4419885524522e844e88fe31fa101e65e48bbd16f22c546c28bae80ef20543d187a100123fe440c930d0fbe01c41394075902a1e840498009104a43bc6a7909b1c02505c7ad850f1276111c93a81c71e5e196c022842d2a621bcc2e28ab3159e215c18f80bd2a2a059c10b843d035646d49b98e651b22174479d40579c02511202ad8bf0fd60ccc19d8b3f001233ac40a966517622db43d090ef1ada004427484b117462f2423285e70bae3d6c3f386ff1d6e3092029c7e9177d0086020802111960122020cc3100a6010456a8099013a175c1d540539572113456880d515ea025c578809b01f62b6435c8343157a0f0c03a807700aa01e40298057157e010456a8099013a024c56e89ef230236bc4e58acd1b2635fc3378cdd1132121a06acc3101aa010456a807500ee015403c805300ae026c55f809715e2024c4488add19622b3473c8ce8889b025c578834326d62af206ac09715e22bb403a807700aa01e4029805701362afc1a180d51592227c22687b51b25113604b8af1013603ec020813115aa026404e83ab87562b744f78e9081ab025c578807500ee015403c805300ae1134560851d01aa2b7228ecad100822b5428e809715e2026c07d8ad90d5e361228ec09715e2026c07d8ad915a22bb40208ad500ea01dc02a807900a6015c55f834307562b7480088911b251136234809715e2026c07d8ad915a22bb403a807700aa01e40298057157e010456a8343157a027419f844d01b22ae41d583c315ba27bc8c0900113962b346bf8487a2e23922226c09715e2026c07d8ad9008204c45688ad5013a0eac56e86af1ae646021d5c09701262bc2020c07500ee015403c805300ae026c04b8af106862af404c8487159211341c383b907862b0455c83ab15ea396456880fb01b22b643ab86df158a2b740208c3c87570d0c55e809715e211341dc8ac106420f0c55c8387090e2b2420788d912d625a44a38d2d0696476c0668ad11e0a1ab41d58862890f0d0c55e809715e20efc226caed012e2bc403a807700aa01e4029805701362afc72287b5159904a61c4988881370d0c55e809715e2026404e8c3101262b7404d8af511223b94702884b15722b041c386df195e2b544f785d71d21026e0948ac9012e2bc40498add18622154359809b012e2bc41a18abd070e0ee4560932911b1026e618809715e2024c56e86b302522b241a18abd01362b347228ad51b0a5ccc55c409b9862025c578809315ba1acc42a8aed013611345688129159200241a18abd013202743e08ae10e8a1e8c4e48d2d23322bbc6d98e6f15aa1f9c5608f951a5511360948ac9012e2bc40498add18620d0c55e936b1a4e2ae46c28ad4813701e403b807500ae014c02a809a8253025c578834319d62af204dc8151879025e02a805700ea01dc03c80531f2601e403b807500ae014c02a8aed012e1ecc55f409795da26841a18abd013634e456089e7012e02646af8ad102522ae474580d91a6104a61a18abd013634e456083211f12097c12689e7026e2b54644893915ba28045068c2f11860e0407f8ee115923c6446c8ac5090e2bd204dcaed1f1209344f38343157a026c04e87e702522b041908ce715ca09843e58acd108a28245008a0b141a3a9c6178c49118620bc1c0880f01fe353c56a8c89089a2b7455c8ee11592236457a911f2599) (ReplayFast.packedGroup 6 0x33842fb8777093a15ac263485196aa2d4475d8b568e13296438487bb13c1209659087cd17551b7e0208d3b0dbd17fe45085fe8eaf44cc58f46dfa5924e7a302c51f28f517fe218803f076607dc2ff4443912a1aac43a81f3092900d61cc803484ef495441f8665088500d601f8277006917fe43a8495892a0b54896451fa4aa20fc221c0f3088509de5968e99229900de44d871b0eb900d601f8035007e00dc1d9836706d208e412080e528b62cb43d98b2902cf369c08d8143133500de01b8039a7de00fc2178f3d1ef22caa01bc03f006b40a4593403380662ac401b8a8904ee00d401c8399073629f401f8a78807300d401986df156100d601c803504ee2144550851f156a1fa455640358a3e2ad401a8a9d0c0a280c6968f65219100e601a8a9d0c0a17fc50040358c0a28046ba827702ce00d401c865d0eae214498785cd0c551d5e3ab882514f91d5e13b81670cba00cc5588aad0eae1efc550475784ee0b940b34605806644322ffcd750bfd147e556875702ce147c6af86051519147e28f875690a300cc5588167274e50cc54a4825954200cc3e38ab08eaf1d5c550403780662ac41ca8037104a059a01bc03315620e54682803315620e5401b80351e2a0e02418d1f3119920960198ab1274e173441248278cc2224c6b486e725ca354c30990731fbe10ea412d1f323791d5e55680330f7e2ac236fc38f1501194e86a87a48c0b00cc3e58ab08b9f1c6c61145578a0e19642ab416782ce2a543ab8aa504ee513c554427780662ac454687cb1559059e0048a99152200cc558861d04ee26ac670816707360e541c7839914f22a245408a7d007e2a342e78e0f0d5a1ae49a08ab48b9f12e42618bf91541059e30e8033156247cc13b403381262a740198d750c0a17fc54a403382ce2a34019803511fa173c5448653126a20c468492e914fa2a045488a79071647ba329c5cf151226740b38a8d153a0024692889915322a046588a912486214453c45cf91fa059c5468605152a00dc01a8093153a173c53c8fb515020c841c4838112aa24f42ffc035062643222e7c033006a078c3294167955a059c3028a95006600d401c800901262a6454e85d70dbe189c4d789b3131a24143e087cf154229f4499936b19d62a0453c8a89073e42720b3c827104a29e40b38c8d1511059e55685ff08d2059a28fc7f51551059e3ab8aa50072181454a8a910b7200cc4128a790a1624e428f84b90f0a1f9c39985cf0a3200244488a990b8a059c36f9280927326344e691812191232e4e4873a90670eec4278c4125fe48145fc8d39047e49c4199814329ce16049c0809d1c6e2022412c5190c0a04740278825070e209c427884b0ce6228c54483a9073e29f49028a80904f209c55048258a322094544811d1522181454a883315020ed4c118673109d209628c811d009e181454a8a9108d2209c55088331502481441248338b9e00cc01a80d9024a23f46ba91bc8ca70e4c09346058ca62a843028657151a209e3e08aac8c0b2ab43ab8aa5104e29f44198a8d0a0e155c21f8605180e3d3c94693fd141d20ce32987c11541209e32987c31541194e3ab8aa50ca62ad47218aad14fa209c6908832904f194c4488ab48ca7194c4fa8aa88ca7024c4658009153221544138a810642216c32983870eae2a9401b8035151236cc2078be91432358c06689471c46087c2738787008a3f0c423893914fa60a40238a792ec6315c6158a9092732ab43ab8aa504da4bc4419c7cf1519209e42d8653070e1d5c5528037006a0eec1da920307722ab453c8a8914fa024c7c788271509194e864884f0ca62a744818a791a4e2a447228a8d006600d441989a3134e26344828933150203641c68124926700cc01c8aad0f9e16e453e944b0a3d20ce35785d1248617dc54084b917f2209655687cf14f91d5e4128a950eae20cc6578a91006e00cc01a8d211096212454683870cb61ef453c8a7d1c0a2a0419097c09237222444394991c01236620d8333244e586c700483390661d5a469c64b22f920ce4198aa10f562ab2465c00901262a643598a9c906720cc4128a95305229e40f48ab50f1e00cc01a800919b2226454c8a9d1512215435981e31fd22a046d9839f1e41209601a803900122a642eb87570dbe024c3178a9d1afe272c412889111322ad45568a890d6639043db8a8d14fa5ccc63c8a78904b002454c85d7006a00e43ab86df0c5e26cc4ab8825106729f43db8aac904b212c1c38e0512662a023abcab10f662ab236fc7010bff024c54e45d581e64d44496804b076e07bc92a85d502a114762838d4f0f4a14c43c482110b3a426c681450f8caa331a243cb8f0d5e2e8a242cb5116c601a45aa444d814610f66ce8859177910b69618b3e875711941f883ef02ca30b47cc887511220a8c7ad887b185a01cc2bf83438f0a2fba04bc2ab054605bc0b2854900e501de4ca854080eb1214147829104be4e6202aca1130fa1f7a023c047102a1e8c12f98bf00ed011e023811d102a0f0c08798bf19d61e8c12f807526d627dc04c8009012617143d084e91eba025c7cf91eb261a179c3f3809d043e059c02a85fe82cf04740878baf067a2e3460a8624813b1e242558c9680ab0024049881519d662fc3d1825f00ea011c9b580990b8a0f0c7ae811d021e025c7cf91eb0f424c342f387e7013a)))) (q (q (ReplayFast.packedGroup 6 0x2eaa555caab17652b063278056957f1b84008951b11151e4e5a395910f251cde39b8742954b2a9458d45998c36185c6f7979301d9045608a859882a303cc1db8665009649849cd8150957b2b8c8dc8b2c957314348334ab581e60edc11f8c4495632a44076417f96222eac0bf8bb8955b2c340bf8bb495532df43de8ba6954b2d943e78b74954305040264a9d97022c943e78bc49533335c58b423d85aa08f254ac04717c12a4612f9118951b08fc66e83b917f2183c6224a89a79a03b2542c23f22012a06a1b878a94fb3fcc3c54a79998221d43778cf2944f074c6d44a0f8cca186a185c22f06150ba611882e8827756fc5ef412f827604bc30b4a099fb2217a140c14f029a0a041e349ef871e34324f3cbc7175a1c040048bba93cb4084bd38b2e93c308e490f418792ea34b42e2885f10c61a2434287ef0fda061c250858f00be01da4e6c5ff0a65271675c8ba69383129c4dfc63d121926a663f84ca934710347d549a19676175c59e499b97ae1d945e7498d9ef62e5a49cc6ef1bde33cc4008874926b17ac27149338a62138a41ed01b107a2c043de8af8907b0c8408298170eca20f44cb895713560e04b53825316390e0e0828397070501060208c1a91cf010486948e380822792470c041207100ce019804120a114fe01980410a7d11de019804108ed2376019804124e501fe019804100fd235e01980411b311b4602080330da123560208cfe91a3010485148b780663b1245ac033207922c6019804111cd1066020841888ab01040198454915f00cc020905a915701040198e1c915301049cf48a780664282428c03320ad1316019804109891dde020803324651d3e01990e68e1f00cc46b47098066010487446df80664042350c0330082445a328c033116918f601988b08c0b00cc45545ff806622ba2f5c033115117660198041182d14ce019804111c114c6020803311b9147e02088b680bf010402f451d80822352272c0411875138e02088d0899700cc453449580823072242cb291d7a2c9a21ecb6d1c762da2204c9c104dd0c5627789d685e3238c42f42eda48a15d4826417b839e467a099c32916c104b63f285a10e4504665b08b5318be2d42065d2a51a5500e60048431112a3fea00bc119002e00e456f871b113619449fe88868073046400b80cb00724fbc0fb8659007e0ecc824922b090a133ca74912d092a1d3c7a34039802e07dc08c8659007e0ecc82486050071032e00b811903ee00fc1d985c32092136401cc659209248ac29884ff090900d621e8db0802f102408c8659007e00d4004801727de106c06584d90a3a00e43e6812b8f762f5a065c3f92272377c9d08cf71991005e08c83b30256005c27f817a802f0ecc095836f002e032c08c86590c8604b4099817ba4aa0d9a099c4cb0a6615c42ec412b802e032c0388119007e0ecc421812b048a04dc26c813309fe12dc2bb834282674954176412b8242005e06580090232515c01f83b3107e426c1b38369047204cc00b817b0255005e108821300de0bc4230811108b6005c0eb42f18cb2412428387a927fa19120bdc507209104ce099872d05e2138c82441338c6e17ac32c813d196d032e08c83b3019620fc84d8367046a516a065c00902321964a2b83b30a3e1cb4700872f062a07cc03985c9026613fc31e92551eaa05ec065813d01ca14ec91584e4819749541b78235019504ce32c86430266362218ace0108be1cb432c9457007e0ecc24583150b9201cc077814f06de18f429885ff0c0b48ac26784848bff3854122451f8cb2515c01f83b30c7e257c38786410a065bb4008922b08be13942e4853b0266122c18a92db111d072e0e58642892b4fcc039448581ca5bb40a7412b8cb23d1c322812b06d11136b7686408813002401f811928ae1022221c431225a1254350440988620ecc2214119806a00fc1d980090a3e046421885ff0885046601a851f007e0ecc08e8519089a0462176c0e506d104664228a0b139e280c4ba8d2d19c200242e28469189a102408c885108360ccc68d845d02ae0fbc164848b03b21cfc5c98bb1245a47ea164c2ed059104660208845140634b400485c502620cfc234833d0232293c5c78ba11746311c034885515de06442a3939e823321145018d2d19c200242e2833f08d223f462380cd0232218c42f85470dbd046608c8db0881301045018d2d19c2171409883cd06521214302833d18da367453284090fda1c2447e8d3b0eed23f65c8870117251c2602088fc8c0b01041e684850652282c4e78a011aea280c69685c5026218146368d9d14ca10243f6870911fb293c5c7877780be25fc3bb470999c218a46ad80410fda017c56b897f0eee2e4a242ca031a5a17142428709067a1812384cd9d10c5181650589cf140235d4501897519c217140988bbd16622ebc5cf870917911136004851f026200fc1d9851903ee19ac44d8605108a23f42268a0314020fe49f78d2d12ea35d42e18485198e25dc19486ff0d5a265c4318bbd16622ebc5378b9f0f761a24669815d211523f6004912d05e2125424790bf2a96447c3ae460588363b4208cc41b023117ce4218f291b55147e00483b30cca03ccaf9851f06d618146a893ef09ae186c8e28575286e13f407983b30cca147c6a8860527de135c30d91c506d657cc2ba94370d5a0fe42f988448eef) (ReplayFast.packedGroup 6 0x2440b904b128e221472b454d8f2e002440b904b0286215421e885b149a2364350806b1a72153421648d98012205c8258797110b087c419d06b0d41205e3cb87430012050c40b87012d99205e5d587970f561d0a297c23f19ba48143c48a8d0a5e04a23cbc0470d411e0606980db12691d0e5e0862d174d1c26592862d16411aae328892a8d432f0c5d4862d8e0200240a14513a61a144c2d387dc83e310c40f8887a887721b437381a505b601cc278857d0eb207242c086130bca03b421d9415268222ea21dc75903920694039897701e604f421d8d65012a32547f745958dde37bc36e93b3274a0a7a150c6ef1bde1b74150904c8a6f175c916899687a3012c1db911d07a113b680c813f0dc207240a9447f8fa22dfa1dac6ad19a50ea643a8f370d550b061518a4882f70ed444c80931a36489c46c817b25dd08a6bdd8ef282d708a423f41638fd20c3c0b14143828605ac74a8bb88443471c3c08f04843b111c0efc93f176d076e2f0864d238e3dbc37c416b82862ecc5dc8de9008e2eda0a1c21d028622645b541439086024c0028b3d02862dfc7da816b009a076c77a916683b708740b58005167a050c5bf8fb5009a024c4488221108e076c25c82bc83b7294c10e8891177a024c5d88bb9000a2cf40a18b7f1f6a2c1c0b58b230b8a2e440ed804d28ba46fc9c241db87520c3c0f189a719c2230c4e4908903be076c672874508221b7a15ed4e90f0a14ec15e8da710110af63c2853b0a6e1fdc8b2422181262ec40028b3d02862dfc5c8821d112217145de8e4517422edc1108ce12332176c7078035019a12e4199878506d210947bc422182862dfc7228ba101262ec40028b3d1f6a2c1c10e88910b8a05ac59183a917720c3c0f18bbd14a625a44e4908903be1d14c1e841103fb339436f416b800a2cf40a18b7f08d2337411f92050a5e1e220a1c005167a050c4978519009e2ee4234920502d5050e10e8bb908d222440028b3d0a3205ac094c3b9047e3374902804f028620cc738836f24aa34e43c482db09a603a44044005843a024c5d88891177a11a40028835097e04a45c882c103fa011cc14806b0f2d07f610e889108d200140498129097e00d419f82bd16fe3e9407092f1102a36040fe87a2825308744488005006a12fc19f8043024f011c0a487870f0a08cc26a80af86762422021d0f701da179487c82ab0292206440b88150e45001610e8891177a103c5dc80930712010c58380051742196c9b38b23061e049c6448a19143e251c4618e25155e11cc066804503b202ba093c21d1772010c58380051742196c9b38b23061e0c841c48891177a103c0498bb114a62e442e28db31ac62fa41278a191436287410f8221044e036c069844f08a2399475389cf0e121b7c39d8e830b2902be32d93670bc204545188c2b15ce014426a96ed11090016002821d11222ef420781271432251c72b821f1cca02bc87a8b90815f08744488bbd081e049c50c89471cae087c0218b0717724dac51580ae800b049c50c894700862c1c190821d11222ef40498bb114a61b1c2e286c30d924dac591862d0009049e0218b07043a22445de840f1772024c4318c250b8a1f9c9b58d5f015f2b8c59140058a3e23c41908389081e251c7118d7f1c4a395c96f80df0442001405788d680870c8410e8891177a103c5dc80931762294c08e81e315762e446268ba113a204a422784510086218c8d48c251f1a1b1c36f87e709ca357c35085d916fe1d0c27689cb1afe48f2021c0931762078c1908389043a22445de840f1772286450f8901128e388c46181271cae0e0476784730086087c126931b164531360498bb1043a22445de832115762e441c4840f177217843268c4d139e322450c89471c4a395c066821f0c2a28ac3568ec316fd322632685e1081e024c4318fb7184a1ab43f386131e0a4a0c73f84dd032e086c05e4c4d8712103c50e894b10c6440c7124c3d809e481261dc23f21b22eda571c7cf16fd246e0278f40857b05ac5dc421d976e26940358bb501262ec415e8b6b20f62ef410e891b1a42379440e8b7f1c0211d45dc888b15c6011422385c507fe448c61d49a5934a276210ecba101262ec415e8b6b20f62ef45da821d110e222c5dc881b157e119402283ff27c630ee8238b071dca2c8a10ecbb5012641ec5de86ff177208745d08bb1057a2dac658904317225c5c58342bd98522c8c15e910516fd26967f5893e857b30a465890431a422c1c5d08d25167a406c15e83211722024c5de85c5134a31ec20286ff244e01123cbc797174130c63d9907498471c5419d4c1d86664b72046c091011a1b8260dcbdf112a32cc5f788950acb276449f845d2f2e16842d285648d331a643c347539e6a13743a94c1792ea26aa60acb070e022c22605cb0116fa2e049f18b648f031e043934af580be25fa578c4db20c64c3a383c7070e4d2bb60358d071d1924be33383bb125d2ba65bf870117012a8626d8d4122be418c30d822f15412b9604991b711222afc6e1931295c73c9c64c4ad181e637bc4378ad095c303b430c4a3589ae28d256fcdcd01d91cb639692fa95bb17848c44ad980e2302a56ac7cf17052b461db9446959b021c30a492f81e624bca0080ec8be3259c2f0864d0be12b26a6594e8902f205c3f24ac581220234c5e42dd90f60b746f745bb8b76)) (q (ReplayFast.packedGroup 6 0x21547b288631b662a6ca56490180d65e0c83548fd8bf62c3a46cc21f20d5231e2e88a19142628747328973139e17e43448c79210a02ac06e4885966e03645804729815606140af439f81b211da0b5c39702d50d569b68a18842f300c5fc84d927dd06d657d8b3b233226ac7184005836a2cfc00292290bea00240a1821719d65ccc1cf8b6c842f06d40028355042e2f0c2fdc009205506d600281b50bf62c945e2866d8f6e2f022fdc3551a4a216c2974355b06a085e00281b5978604d60238382800b001464681b51789038639485fa800b03840028bc481c300240a18217178900165c080050f822efa002cb3f16da03841aa8009000903865b68b3f081e17d407d8bc1028606d41028a19128e388c6bf866d0cb64d9c5e1838901c22c94190813518fd19b63858cde826b2cfc32d8135108248dc19d8c8b29ce188625595830c410d565b68217167e081450c8355128e39940da86b90cfa48a43368b25049e221432d813526d2550c91b4885981e5172336d82928ba12e472d8eb286ab2e045df8bc30f861ed459280471781085e35c85d1170248a410b885b0bea0d521cfc0fd16110d560948a9c842f3a8c5df41b597022c240da87cf164906d60048bb10ba248a42fa8eb517023a8c5df885b0f962f1c6758b6d025203f459f40d7879a1abc2fa8469089206d462780d7042e4f4c86b801d19de0d548528b1d0f6e2e149b49293206a426ca29421788d20f3457c8217003a4584b62421786aa2c3a0dac44908d20ca442c83cd0d5e17d42e8867d009e205c5198b01240a16e45598afb07f6488406d866d03d2007410b9177010a065473281b50e0625a4260839e8cdb112423483cd0ce63d8431691771c2e19b240bc4490d5e11a4027839327a6007440b8d8521ae07a49028b3a902f0e4c2fa844927a6007486b8f0d102d0afe1c9844927a63c3400e40d7808a112435780d7160a2df45908ec3232e4f4206bc0450ba218b47f387cf13fd01f606b80d10d5e078c1c985d110aa3d9460c82bf0ad6011401984e30406001c4568dad22b61c2c03e48338bce3f6240bcb3f168e2bec59b8b3916821abc65a8f068bb72c045818b0b269e2c24357981a879f067c100439f916211b219ecb9b21a217441e7412586fe378409241b9b0e23424804409b82de0fc203cc0ab0d110076004809302862f241cf809b0bb6007419e8baf0bae205c03c973319d62c546f98b7880f30024049839f0136176c00e881717b62cc40dc889900f23ed45f081bd1f49010e7da8093001218dc0218ad92722357a40bc6ad0b8a18de3318aa0803b176c1cf8657003a0de62f0930e803b176c1cf8d2111322de45f286570136024c00e93671fd22c548878379169500762ed839f0136002431b8fb517c200747d24637873e348444c8b7917ca2cc4187809b17b6094c0498e45070e195c887804d078a205c95083330a0620cc31b88409067176c199809b215a1cf61998239294241ac7ff888e8bb72f4c765809b873e026cb998be10707002440a87a30f421414280872305eb0bd499b409b870622645bc8be5073e024c5e4800902862c54887809b0b120cf45d785db0bae5cc43318d411662013474c838722863a4c74889b30b5a2414461853b12fa4f4484484d709b6033422383f913e653da2edc093073e0e0c04d8589113200242e280788b13391490191be81370e0c44c8093221e2c545bc8be5073e2d2c04d84eb06f24bc2275c50701264f7ca1e8d8b10fe13ac026409b962a2ebc5f088151696024c5e4800902861e8c3d0824d09d2026a1c1c39f012600246588d210b8a2e7c19e8baf0b120e0c58a4589a0860e7a1c1c093179200240a18d8518f62de46928b4a837300240a190bb073e024c5e48a6f04a6212442586570cc619bc1c3833d175e17145cf8b1518f63a4c0828b4b135626cc6bf8fe51a4a33844ba895713962de488785db0bee47ec342838307021cf405681b90936113c19585891399205e5bc80451a3211246b74797a3ce123a383c79714821c1c3aa4797812600240ed91c700e215d4bee87dd2b06206c7008011022232621cfcb8d17ca0e7c3da8bda873f0e7c54a8b30873f2e343e78be486f30e7c136851901262f2400481430b8a2e7c2e8894901b2490c381870506f2269c02488c3118e3394298470d96222f145d58b471d263f4c4d5408d811a223a19ac335265d1c2e35f86a08d9f2b9c86f46bf8a9a1bfc64146bd889e14c22a6c6bf0012153435086bd02861c0438586cf1d691b4e40a86d30f421e8c7cf930d0fba4f5413246cf8b761c243db8a9d0d9e1d0a385c00902861afc38086a10d7a16ec2a687090dfe1c2c3db8a9d0e861b3c40a86d30f4649b4132470b8012050c350843d0a9a1c242dd88550dfe10b412784471eb61edc3a146bf8d4215342dd86bf102a3a6a35fc85b0012293435085bb0a9a1c240a18855087a1bfc4478447049e10b435f83f907fe0114199931908ca1edc00887430f4647246498f0a8d7f00242dd843d0a9a1c240a1885510b6293437f888f088e0c3ca9b8a828d7b00242a687090b761f0c82545bb8b762f122a6c0090f2e205c825854d085a08fc419454d8012050c2a68701178a295c385870d102e412c42a843d110a257450c8fb7040a46a46d988fd0cfe1af435f812709c60114298844b2921221621e840f0f2e) (q (ReplayFast.packedGroup 6 0x1c2c004814310aa00143619243133a269c7328d75129a28646d9960f113203f480d8acb008a4bbc913919f18ae0fe485782c924d503f60048143011a0014921899d1aea1c2c2fa86c310aa399450c8db319d6583a06acaab17490236009870b0012050c42a85d1000a17d442d8b0d15f60c840468b0b0eca23a450c80c78d96581a046c08d15f60c84009870b0012050c42a80050d8633ac55983751b66103c6b188d913e502365828013161a17d438580050d86216c57c87b116162c3c2fd8b011c7a581a014c009028617445868afb15f21ec45858321132e26ac47e8336802700240a18855000a1b0c2fa8029018e1c2c06a8013011a04d43348375219603f46c38af8826b22640da8013026a3f6404680d5005217d4063870b0012050c42a85d1000a1b0c5778a19143a39946bf89cf0bee1cec25c85ad26fa13a47e88b0524862cea0dac0c7005217d4157408d9a4a004c06a80290bea031c38580090286215400286c30432002440a898f0119004e06a80c7001217d40098815134a1b4c441808c8027004c69280d5005217d4063870b0012050c42a85d1000a1b0c0da84b90bee26746708d75139207120dac85b0d861e24c09823910be40d450e84e9139e0bec4914013818e0b4c2fa889913f200a406a804d0e1600240a188550ba2001436181b506aa26746708e6512e6272450c86890e7601a474081570b5a0fe4022811b0026341a1aac855036a1dc42e886c30bee490c25c8321160a1e148cc87e71356272428d90a685a71dc406a80290bea031c385800902860014361885b0cd20dd4207897d2c0d035601485f5018e1c2c004814310aa174400286c310b603543b88ceb0a5e0dd40da80fd1b662c1450c8a1d064239946bf89cf0a3623a206ac047005217d4063870b0012050c42a80050d86035469282199412286450e8d7f139e0716b078a61124503560238fd9005200240a18855000a17d41aa8aee818f031c014800501ae011c06a8fd90012050c42a885b0d8633ac5318a091a2e3d1206ac0c701aa035e283843f25e503560638ceb008e00a400481430ba2001436185f510b6013cc21920529ba426c06a8d0721de143425b882109724fec2fb80ff134e2414b0940d5956600240a180050bea216c022882301ae2baa063c009018e22647e1804513ea17d40148d250745031e014804d018e35dc06a80090432071440a86d30c6a1e8210cc85b0052013462785f50012050c42a8b7516222bac07e8f8f0cd10716014804d018e07140048143000a2dcc8528d1301ae3e3c02241c590b600a402680c7189e002400286c31b3e3f0c7fb8d1715d50356014804d018e213c1e291a31bc635da063c6570a0e4a82014c0291f6a45cc063855725e1031e01491732e6600a4821870b000a04d47da82190012050c42a85d10d8617d4046881f1042004406a90350a021b8c92795c52b8e284c4b98e5f0d12076406340d58bea08640149043011a207c41080110e16001409a8fb50012050c42a85d10d863a8457388412b8a571c99e8ba91432284c3d28d7f12e613a472f86270d12076407f80c782ae0622046c009011a1e8c132933d1cf500a61378219001200a402388151eb61e843d198a3018e43bc70098a50259031e0468db680530b4c44c80050012050c42a86c310b600a4c14870b018e14bc419919913925782063c78f10aa174400486c31fb2282406a878d073a3d7c50e88c70b1e12844e788eb1c822602014c2190bea00a40638cc31206091c6bb40c78bea02346c787a10f4638cc04e402985a6226400282190012050c42a86c30bea207c410887f00220d740ec81c5038600a43858d8f1cbe1cfc1fc89c91faa35240634029800a086436185f50cb6330c02b89030c8a20fc1c38029013a35da014c21f14e20fdc014804486bb208440f801100a20b4c2fa835d0cb6330c088814d1dee06221aec821103e014400280090286174436185f510b61c2c6c78fd5077648ac81a826509d2532c04e8a07302621046958c6d06ba28640a58ba91afe1a7a169c21911123b944e3888b233e0724169850b1aed0b4e1e08493091e0b4c96d439d8bea21542e880090d86216c06a8c3309d20c843d088151fb228247af90a7143228742c78e651afe273c1ce851a843300242fa8633110208646a79733131f1e8c464d2bd1e150866319826f11022264004814310aa174400286c310b60864c14870b0f4213a406a852f106646644d588c890671c2c44c8b6916fa2cec207898e85f746644d5916c81ab17d442d80d51865086631988810f4618cc2fa888100123c2c17d8e33043221047508ac31aed18ce646800520863b94319826f07ca1b0c4ff8a1d143e273c4618c411092571432d92570e163902319d0430bea20cc90d86329067001413781d50dfe410c004814310aa174436185f510b628cc1e684631f86004428585a10f1a30cc06a8a570fce20ca52bc0050012050c42a85d10d8617d45778f5f1432284c50e84a11cca25cc4e785f90bee1a2484280ab0ac2264a519c1d529a633ec37049ff8012050c42a8ff70da65ce24f9c5f506a927363618c391c81263e0048143000a1b0c0348af304dd25f642a85d10d8601a450c8a13143a39944b989cf0bee1a1484a85631c8225de24d898e8a3745b469d851b230125760878c7916e924d6207874a9257) (ReplayFast.packedGroup 6 0x1c2c06a814f008a0cfc2fa822702521a941428b8516e20ffc4e642858d8638f41988b64844f21542e886c30bea216c3c68fe1066230ca0e2cd250029061e42a8187161a29745e54187865243845858b271b8a2aaa0a7c26f1a4a3b5a06ac0d5002660bc2fa80d510b600540bd833300261c2c0048143000a1b0c1dc81290fe63f844ae8e410f562e0a06ac01502f60ccc1e6870b067e00240a188550ba2001436185f501aa053c7da822719b617e42fb80cd097207140c389ab1afe34b44e58ed929de217c491856314c222a20c3c5f510aa1744361885b2c1e05fc14f89c9030e381a0e2c04d24064dd20a7c70b002a00240a188550ba200143618a09143228747328d7f139e071433783bb17520c4c2fc873f01fe03340ec814e838b21543618a09143a273c50c8d7f0bea071206ac285002a05ec199870b0012050c2e880050d8617d493682c1056a0bec06a85f9019a0da4524836d240601c415182d90fc24c3476940d58e1600240a180050d8626746708e651aea272450c80d50d962572160c5f500120054936828510b605ec19980130e161bcc0a180051f6a01ac4208f9f05f6382c3ee80731d4a334405f8169011e3702142c01502f60ccc009870b0012050c00285f5050a49b440e881b002211941608fb500d6210417d87851a9212bc0b742c1850a207440d801108ca17d4004801524da05ec199870b0286001415a82fb1f320fbc16982c085f717d41e688550ba21b0c1fc923110c6157450c8a13143a39946bf8973139e17e42fb960f0d0a1a244919191220e126c4c942d3879e03e40eb81172b190ad67da8014850b00547da801502f60ccc38580130012050c42a85d1000a1b0c11385f9019a0a141dc8ddd06d60fe411f8e5f2efa1d2a142c009028617442fa80050d8600540bd82270bf203342fb84b900261c2c0268285110258448058f2d259626ac4e4829f8e76248c2d68e0922d90a16bad91ab157e32442ce8534844f17d438580050d8626746708d751392615cb0740fd8d865f0c50c82b4818f01b42118525053d023657c8fdb163500560098015168602345a380c70cb64d9c3db8b16818f005400980c7011a03f46908e4511320f145a28f4f1c8a195c004806b20d61e14119828509b2426c950930d15d903f60028015018e02340098009028617443618b4500d627d47dc89cb1cca321a00ac08d0012050c00286c3002a226490d89f519d6348480d8b0f1596490c0228ce108ba27245ee93932bc100560468013002a03f432d8dca81fb005407e80c70012050c00282d3044e2862169c8550d8636ccc0e401581fa031c04680130012050c42a85d1000a1b0c7228387026a0f141368321044e28646d98f8d10be290c57f8c63002a2dd43f688e6844f004c00481430ba2001436185f51cca251c92186311d66087c8358b0e826b09bcb9985fb310503f6063808d002600240a18855000a1b0c52f80fd06422dc46d9840f07122fa455d8a1b143e358c06d8b0d1d4e230c10f865b26ce09bc59489bd049e0c3c11381dd089e1b7cc1785fb0f0e019c4a240fd811a004c4fa8bd4818f001400481430026023430e80c701fa226409a88550d860bec5b88321126a0e2416987751ac50bee00280090286004c046861d018e03f444c81350eca0c84169c009028621542e880050d86318c84f87e9021d04d642a85d10d862f2c52d978516de24ac1c48be9157628645098a1f01a6388c474897311861dac3b686050bfe23dc48581350d120b4c018845128410b4e085914b0e5104d647b87030e0a1764085921081fb031c04680090286001407e813505f60c545e689f5252e0b4a18ac8550ba21b0c3b2831514321b2c5c4832130350c562e8969285f7348404642d3a1962dba09ac0fd011a031c0098135164e2f3c5e689f51bca24d45b79047008a342c40e8474826b00240a185d1000a1b0c09a826f165a05ac58841358eca21543f4885281fb004c00481430ba200145e58bd70d961f0450c8b851cca496c83840c78026563a046c0130012050c002870b011a047406380fd262e4be442a85d10d8604d450c8a13143a39946bf8973139e336c2fc82eb18ca0c4c34286891c821cfc7fa81b5036223a4c1f8729064a26fa0dad16d18ca28b428d413590aa1b0c6d986cb1796296c80081b481fb09bc04640c7811a09bc0638b3b0026023438580090286001407e8b69081e27345be97330bf62ea207ec01322e633acc1740c78ee20234009870b0012050c42a85d1000a1b0c2fa885b01fa031c52f826f026a2dc48b98b851c82272c4e48d7f030e45b2063c0fd000a023408e870b0012050c36182d3062a008c06342d384de1dc408e80090286001409a81b5148645cc52341b590aa174436181b519c234b44ba861f0bee46a4157c5470d0a126c57a84c6836b21542e886c3135627240da85f91cca086650c8ed923525baa0dac6c3139226ac06d96eb082a25f209ac40f12f903f6046811d002600240a18005168628ec0638b372e6617ec5a240c791f6400423b89aa811b004c3858009028621542e880050d86023407e8b4314762cecb8b8e31020a0dd44d589b319c225d44ab85f90bee1a14068849b0ac2031c3b88ceb162e1ef41cb8253116a0cac1c040c78012050c002870b011a03f459d8e31135617d4696885b018e2d0207ec08d0bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17240c4875c85fb136c07682390f11076e1d881da85f708cc90b40eb81da184c30a84d701d601ca16cc0ed15990b4e15480108583300469a860f0f150afe92a8088856b374457242af9a4e178432680b91de2185a152c2f50fbd0a7e5f38e351629007e679801f0a8a1f7214cc23f19523f5c9624285875a0eba134c56b11c5099e12c844f06f9089e5dc81430f962eea0fec085071e33d201bc65503ee00da0f8cb1316c22e745dd8b49071a2b2a0edc23f1a724e343c4858124aa547426784d5248e12ac027924b2b2607c43d088152ec5040e1ca832114060ddc1a58a0d1186280461785b52d963f2428e80a922b9019e0218bcb01262f040048bb5172e019c35780050e862f6c7f088911f9a2af2033cb97000a2f6c448804317964a5c55e404396e200240218b9726a600145ed889100ce2c3477281fc80cf00145ed889117ae019c69081e9304d019e0498bc103c600240028bdb112241ec5da86af17ae1d0c8d5873f1292111c4e98b43118638149e88b2880872dc45eb80931782010c58681db1122456473a8cb100ce2e140818ec31396388c3e78b2903d22712081c093178222446588b850b7245645ad8e7503c600245da8a5f0d5a1ac435a887310ee1f9c65493eb08721d0c5d38ae516861cdc08185871161076e0498bc100122ed45ed86b303b5010e5eb936b1652089c021981e844f4dac0fec691305d010e5b88093178200245da8bdb0d6621544978b431b66287c461840f26d62f5c08a80431ab9076e5ed80931782078c5eb8005172e076c39f8ec30e162e14326837883b72f5c0048bb510aa00145cb89c91a5a36cc5a18bd500d6357c69c9826838b0c8490841b9995203c42cc418797b62f047478f64829320b430a86170afe1be40ce8c6e82531d2c0498b7110b62dd4004814316da3b1c094800516ce2db4331864d16ca1c2c8188b688253216c0498b6d00123b1c0a18b7516e200145b381290e162da48188b650c6e136c6af94e9029261a2094c093025200145b38b73029f137426a84db0bc200240a488410a2600f2094c00516ce1784004885b0c26617c0ed40d585563d447e2904c80ef301468340159a5206e2002c0930009004e13382691e960bf4716400590b60024009801501aa00141378b1100ee195c66e97d31f1604a48174077800a09bc58880d50012216c03b8f8b13ea2f7203bc0050026035400a807702532f7403ecfe900d6053a03bc00500265f1a002c0d5002a0cfc0098009028621542e880050d8601dc03e89f502523fa43c6903b0f82061c5e58a5b2aa20114b9c82bf07fe0ca450c8a131cca23a44ac85f90ed61db41eb815d02b2037431e88f0830f035400280090286005409488550ba21b0c8ad94790dae0fe40668db510c504a606a807d13ea01dc0028015002600240a188550d8617d40c3878d1986313c7de81e31fb6011427b83f910c604a450f88c314e9061e0358901029f456c15597490fbe0bf4134407d80ee035400a8013170e1f045e68fe9214901de03b86ff01aa005400986571e8e5f4c03e8b710f562dbc0c38b7280fb005406a86572fa601dc37f8f4719ba0014004814300262154361807d10c6287c461814f1f6a313c9838187a0d60a64420414f802a035432b8cdd00262af444b41298d8621544318a1f11861eac4de407d802a035432b8cdd00262af4009801501aa01dc37f83ff008a195c7a383f9263204a452d807c8253195c66e8fb51b1a0134950850300221cf494690c680fb01f400a80d50cae33740098fb51c962c32068c8290e8901f62088413002a035432b97d300ee3374002800902861c14361811d03c6313c03e89a719c204a203ec0d50cae005466e97d3023a313c00281e30822104c1ff85190012050c03b87050e06174436185f90bee034403e89bb12ea04a646189c903fa1d1203ec8550ba21b0c03e8a1d139e1d142db851f12ee270a03ec8550ba21b0c2a3851f09c600cc4868dad000e150495b4077800a00240a188550ba21b0c094807d0a3201dc63c81e31396272472f8e651a5a25d4209841119b617dc36582ae80ef04a408e80d500fa195c00a8cdd009a001403b817b002600240a18b710f562dbc6c692a10a0649bc0c383330bea0fc407c908f1a0d01f6094811d002a01dc199817b000a035400481430bea01f45b2878d16e6273442083f92136423c07c8f7280fb001409480150012050c2e886c318f2272c4e489d31cca34b44ba88c319b617e403e85f6825304a400980d5002a2c343d58b0b1fd2392a094c0151986035207ec52507e901de00a8d25000a005419f80130012050c42a85d10d8603f4720873b212a16dc0948a19142639944b985f70d0a25dc42a85d10d86284c4b98685143239942fb849b00ee1dc4361885511e6231c3a54129800a00240a188550d8620a442f40fd90aa17444e589c91cca34b44ba85f710be3fdcb9c868509721f9c29e8a8081ab001400481430e16035402286c3038a089c07e8b691246397415240fd844e071442d80050012050c42a8013002a1c2c06a814f008a174407e81291bb2297419490e1161904a600a83b90252216c002800902861c2c06a814f0ee2300c0c3c3f912f903f61138129038a216c00280090286004c00a80d5029e01140c380fd00d63df48354227856a04a60e2885b000a00240a18013002a) (ReplayFast.packedGroup 6 0x9861308bb689930334079829b160d1296378859488ff1fd415082392d1a1374897447b9ea257d40e7819b0c1109860a688151dda410440a801b0b3e627c391412582862eec5dc8125176609843e687b30f962c8c5da8b7f00563d6c5db4475833202da22dd23109ba1e2c11c836515c103ae076876f01d510660928bb285fb0bf45914413824a2ee216cc0ed0ede0b621e8c2a9100909865dc911f04c2447c40e8bb6875f4d7c0cb43ad8f9a2c8a1d1c0ed00de137430c9347228202f41f8439d85fe07541ccc5a90021025e15482a3012e00442a293031c5d0d762be8eea828b089c0a243319bae1e12130c14317761ecc19887cd176a0984591435588b2359a198c14317762ee43d987a317690cae23f8b22862b050c6ef8bba86172e8458389d11f0d0bf60a18bbb0fa21eec3e38b7f176a03045d942899772050c5dd82891bbd0af644d8e892cf243b440f80108513050c5dd87cd0f962c8c5bf82178762085a13ec0ed19fa0b62113c1431776089c1cc8b22844f09f4144822716fd0a260a18bbb072a0e6c5b5803f160d0a0601f827f8cca0f440a8427d82862eec1c78b3c84e311442ec41f1a23e22920e8c1430f662eea0dcc191083105de31e891682cf1db42ff414d976a052e0a19113177505160a1884517750036235800c824b050c3df8bba8233050c3e68bba810300245da406180122eca024c3392d8d00ae06080091fd604f40dc808103a21184232811900562fe411f8d3924da13642679255108202fc1b68fd705b65d8c220402b81823fac0dc808103a204644fb846508c2071c40f888105fe04f4223826d0f1e14648d780610056024c1e48125009209343d2940b0a5614a43b04125975a2e3c59d8b5329aa2da2024cab3235e27b4024895512ae24f4506862b020a0512024cdb913da25444aa8957132e24f450684a5028a041451784f91312233c02481252ffe48020a2c845162500ae55980c113ee0024015814310963d840a284e90f4a093413e89ed0f1225444aa84b919c224f4ad68e9316061abc7074145956646bcbbf895112aa0ddc49e8fd1116500ae0608009156627dc7b0814509d20a040f8802a828b030433a91af0012614c3d2827f049a1e2425c8271108a0bf45004119994a141c84d864680c306e40408465027a11840e381d1103e111cb998a9702ce01840a5804b08ca051417d89fb10810186b99808108c200247f5888103a2071c025814d0182155c4fb813d08ca207c17f973b30a604643cf817700c21e1a0a6c0c1123e19ac7d9814d034e11ec37d41678096155c00480c11d42052c05f84af0966046c0b3920b0cd617220a5c0c10aae27dcb998a97009646bc004814b029a19ac08c87890972148c3d2824d1a2209c65d68b9d249a57341be4119843e09f43d284e9050209c45008d7502322eb45ce89e722d904665018377023210b46e3843c85030a245a94119940235d450183770232189459d8dc716d106e609e8feb0012111c0608d4f0f461e848bd808313ee093412f85050a0207440e3846108ca36e415e883f017e221c18581b92e66012c140430b8a0213a40608bf9047e34e470c938d09721484291836d070e21b48e2802b0eb617142fb899d05fb30bc4f642bd8f421404a2987a30f4245ec04181d1038e11840608d4f0a0a04f42328db90372012cb99850104be210405e828182960a0413e85230f1106e623284610f4213a44fb8feb0012111c55981b91ada4b340158f61051207c681681f116d62db421e8aff0d5e31ea0f8c3fb03e10a2608c8b570e022d520f8d1af29360a2448341b988c211944fb8009088e06e4049802b03e22d2c5d78b151bce319a0f8cab3235e57140f8949b108a280c696808500d22cf20dccab326e606e413ac005003906e655988230b8a46bc567827503e24bb4816413d902a408c3d187a108ca097c70840c19abe04f40608009031e132440a881922f60af46838ff8827b03040dc8d07027906e626d818f0f1214040dc827f0f490af60c784db0f1214040dc827f0f4d04f60c784db17f213246af94e927220c2c4fd813c831f063c74c813c83730304a2a84db1abe046c180859708a5063e26d87892126085409ec8410183136ca7487891abe08bc17e8c610f46030409e861b102a4e4209ec22f09b653a43c482fd18c21e8c3d28a71043e357c3f38663027a1fd45ef86630cba136c3c4822f05fa53a463087a513ca19942748140827b198c4f286650cba13a42f1883f0706325427e813d07f205045f3901d169225c4b1f845b16c105062f185cd274e21145008d750c4a18ac0828c14827b178c2e6813d274e21147cd8a01179235d47e8413d97ce40742af8b488183180c11784db1abe04f40dc87ff009a0304934413d8c06033411784db0f120bf453885e3107e087c6af87e7027a0af402681411eba03c40c78f79062904f6049822f05fa180c2f180ed107e063c06684db0f1229c4a748c61043e357c3f383830e4a5d8c83088bb1b4e14ec09e8315223e1b9218ac4fd13ca0c545ef88451f36280c1fc8d2d07de289218ac9e517ce2d2c598832119e241920c7c6030c0e033411784db29d21e2417e8c610f463cc44f285e3043e357c3f38feb31260c5429d804d037203c47bc84fd08c211940c78be716f22d2c5b183fb17e1063e72a818e862b071c0e687471b4e)) (q (ReplayFast.packedGroup 6 0x2ec6118f6f0b4e198c097c8150a2901de05780551a0e01dc25687db148a186203bc06d015e01546838e7d066602ec3f1958300120f8408c80770cbe198c333804f0992179c3aa881b003a145442a86bf20ce1c54508860b035607240f5888b1cc20c74423829107bd01de02a8d071ede185403b84cd034604bc0e5c75503122122097c0bb022e4dac6bb4127974a4aec5c140bb8bc2049c05d8d070bc219347b784ad0c4102ee2f08d070bc2049c05d8073091639f426885490666308c3c2934709fe1434c148d708177049c2f08ae70c9a02bc151812f0c263c1405d8197867612b4aa2412f815e1784326812702ea10a41518071032e48e419d9545186a312c25886f90c8618fc38e812f0e9221320cbc0af0bc21934093817507c639f4aa1417585460fbc1f9833b2a8a30d425881ca824f1784573864d00aa02bc18587d70faa4fac4848d2b1a0e0fcc0938073185a3de40ba81971846185c27f850d0e0e45020cbc64d0bc212ac049863f0d2a2b620bac64d0bc2184c25589370c7d049e0368a4508f101560578e2d01da049c15182a902ea0cec02a864d032e0c2c0398f6f099a135425586430c7e20440e998291e3635c2185c5831b35065e3ee8c110a923dbc0394055824e05d41f0833b066602bc716800905520a8c07692ef032e1f7460887850a9212c402a80731ede197c33186670616007435f8119003a21540278889108e0c740b982910f420f7e8018cef0bae04a441e8aad1781065e057891902ea0cec1f484ab024e0fac19980af1c5a0a8c07681970c32184c33186670a2a4d1c037804707be20320cbc17506760fa4255812707d60ccc0578e2d00120a8c07686e9032e198c28a804707be5f721f5c0af07d2169444743e9824e1f640ba833b015e419c38a84cd07d2216c52043e9923200720e6cab7032f184c7b885830aea1f720bac0af1c5a2422096c5d72f6e18a2093c0af1c5a049c09693cb067504b673e817507ed049e0578e2d024e04b405dce7d01760fda096c12d024e02bc71680ed06660cec3f284ad0c26199c9a391410f5d04b60578a45032e1f7c61680930df1049e0968127032f160c2ba87e0824f02bc0968a45024d04b60578e2d01da185430c86631a6e5562093c0af1c5a03b4683937b156e186430b865f0df102be05783e9121202bc1f58ae70bc60fa473e852500de065c0e68755025a132409340af815e0aac24390b52941121e22e80af1ee6314c155801b090e00249fa94a1103604b4093d86f00d6049c36944458556471417640af815e39f41f38563088a1f922b1c0af0a9e00ee23284630075157e76e81288a772fa409444c99122417a245c64d1445121e69580ed1ee610941c2844588ca1d5220cc1a9088903569fa80d488272af444b8bce882334b47b28bc285c748c417143ad9eca218459f840f16d90d4600e800517310cae11b900a85fb205404c422797562e8c5d28b8f090e332c5be4025804600941a840fd81fa0fba0efc6131d9a18620e8c8b1071211cc672840b126505360228b60829711246e4913d29ad03ae6f780ea828b087c897414387424aba08ccbb9083204645de8bb70fea2ee40e8832b1769049630c8d3509ba1e0cb464119829a050c08c885b03be04947f688a5134902b605690ea8233052c59e811916aa0ccc0a24119875a04645de822708262ecc0a58b3d02862eec0928bb103be2dac2088b07156a0bf2208cd011de505161d6814b167a077c5b58125176239fc5d0814514163124264814b167a104c5d98119177a0eb41308b55028a280c696841107f248c443184dd1be110461b6823f05f90eb608c8bbd044e050c5dd814b167a104c5d9812503be2dac5298b910b8a21145018a0119c234b46178d751c9a3064431885f16aa0fe42088333075a033419a836906da08fc1e5811d1d0a17dc2b584e30a3a23bc06e80ad014e02a46c68777145e2e821d6c1431776089c7428c468233052c59e841302322eca1acd25506b249f208ccbb9023230ec591428981e6531a130c26101d9052e0a18bbb136e0a245de814b17661fd45db414b82962ed45d98bb7065720542f387a11f3e4c32185c87b0fbe0a8c6f7428983be2dac0a18bbb024a2ec414485f506164bb436486c70f72050c5dd81251762077c5b583a1108a2edc207885b14a62ed440a8103088e2294444430b8512077c5b5814317762dfc0a28a031a5a30943f38d5f1bbd0a2642d8143177604940ef8b6b0b8a4bb20efcbb705122cf40ef8bbd02862eec113814b176a0c2c4228a03010a2d5418ac45d1eb50c2e0a18bbb17720eb45db814b176a0c541448b3d03be2ef40a18bbb044e0cac3978845140602145aa8a011aea30bc5d081c903aa1bfc40a87a10f4613a41268c5f0c4a0c2c5c885cd077a2a3c7cf8789276e4942195c14b176a122c0a18bbb1c0220848bd8d4f0655122e092919f0dc216940a587a11769077e0a58bb50916077c5d0821da1f638020efc14b176a225410e814b176a122c44a81df02962ed4092861d02862eec1448b3d071e21145008c2f06420df412684610dc2169431d8bb68917052c2978bb485930b24245452f912a43ec6ab92e68a57108444a845d244e2224638919e828f379421981468a5322543fa8cb319e631a426c8a808a47225449c8521912a50ba289c35507e513de84d82ab2169) (ReplayFast.packedGroup 6 0x4b659f86b31f71033e0498009025a03c49b58099003a015425f81191fb20eb40cb824d143a273c50c8d7f0a9a066c2eb87a509d2033c317419b80aa2ea20cbc055097e007408c8fd9075a28744e78a190a9a2acc0cb8119166a268459f8b3b05722bea0cbce232382033e0678c6b1745033e08c86b3124635fc067412d81e203045488ab102470264078936b00aa341c54796650f0a418401d858326960e8a04cc8910131033e7498b0e81330154004811901e23964b44936b156632c4065812307ca2ea42eb8099166a2d1c59b8ebf15f50266078936b10860c8487f8e591562015400481192d1209b43c784bf079a2c3c0828e93025a26cc420890512ae026419d837f038a47048cf8497041a06b412d8925124e18144b180cf0536115a091c6ff07c903c603c8005003a024c16788bf26c622441f286ff01e2048c772887707f2065c59f98b11745065e002801d059e08dc08c80550d5e0dd408c86af0ba229842d840f180f2001400e889107ca1bfc0499363065622fc02a82cf046e0464057961d04de410c5c38bc3175203c4274903481e31abc543916d098635fc4e58126819701545e140bb8d5e2f0a057c50b2c3901e65cc805581260154057801d000a01e461f8b1f0176032c3d88b94819702ec3c780af003a001402a8079187e05ec2fd97ac817702bc00e800500aa01e405d8b96818f1e8c7cf82f5261a1f9205dc81525dd01f6154894110325dd203cc0af003a001402a8237017601e403e8b971a56011c40a8d4f0196426c028935b1926031c7c793aa80fb01e402a80af003a001405d8b9b0f1e01f47dd407980aa02bc00e800501762e6c30e8b671726292c11b811910aa17141e68b39064236cc207838917d228645098a1d143e358c71189df12e6273c46180f1172e099c0978185088e01e437f8703111e14cc2ec880f130a351c3948197033220dc2ee84950f3a1ed4251419991d21a3410484a70bfd065e7118389064221542ef80a911d21e548e04079832e177c03c4197871206640cb8ff103c616dc2d981d0832f065c06f419983c250443a0419791d64254298418596ce2ce41c49839134602b47e480df11da042a097c03108a20652078c21f008e2054b0b8ac3172902ae0c280ab0412129c2ff85eb121623ac39480df08a23f2205dc0af003a001402a8b67149608dc08c88550b8a0f3409886bf171e02ec59c83211b66103c1c48be91432284c6b18e2311d225cc96f82090d121a1405589c10e5102ee02a82370262046405785c5003a215405d83f910c628744e7800517262d9c35f8b8f1be62c0c5cd92bb1f6a2dea05dc055015e0074002823702622e4c5b385c50d7e2e3c6f98b03077649b4199811910aa45141b4836701ca34ac25984af096a02ec50989730d12055c1fa83f1054600ec078807306ba1f743fb85ab1e2e220c70240bb815e00740028055172608dc37981191eca1f9caa287dd00e6206c2c28f5d0b9502be05788911a1603c449b888a815f02bc35680ba80ff00b403f40d596ce1abc5b640af80aa02bc09180ba815f04bc0578fcb059e015411b80d51122019c84085e681ab015411b80d4825f1bfc777889101e2222a06ac8910f1e41ec20940af80aa224482981230fea02bc6298c2d033a0354420909b07ea1f5c9778f670825019e5cb8ba71686019c63d8b0c81ab30b44489053033a314c06a87d707e603c640d803a81ab22444448eef07ce227401d40af815e314c6168f73033a02ee4489052815f015411b82ab05da01de448887280ab1324057807701da178c23d80551906035202ac0770bc602bc076847b111602bc03b80ed1ea248c42f195f5088a066c02a80bb1ef2160440a80f10c360d940248cdd002503c607686630c061b5c6bb40bb815e01dc0768f5108460aac60e80f10176007435f85e304c22154afa819b0c12023c0ab84450bca20fc2e6924508b614f434789b912ea35fc4e4812f0cc6199c30188470a221b5c1b5933f0f4a0cdc5268922825f02bc03b80ed2bea178c9228f51033618240478dd7088a0d8430d40f1815e01dc07695f50bc63d440cd86090386111423d865f2d121d6c3ae88a301aa48c42be857124890356afa8f510336035203bcd0700ee02bc73e83ed01e21f8c256812f148a44fa097c0771cfa0fb407887e3095a152400483330126077c26486f881e302bc03b8e7d07da03c45228c2d0b06024c00486f881e339f4199807701e2186430981991d9903c63f38e7d06662b9c26884cd09aa61f40788c2d00e60b540978615019a4d1c8b1833300ee055c05d80550126007435f80090232205442a83ad142625ccc2386b30d1214ec4d0412f80ee02bc333812f001205e40e7888a825f013c42382911aed03c602a807702ca1d5203bc055015e341c73e833300ee1f5c1f982db238a314c07884d109aa2032078c6190c2606947664077815e341c73e8077033e065c30b861901e2197c09740f181e2417a0cbc4d1032e01ca097c663001202ec73e80550c161be42a48c230b4e04ba0cfc0af00aa341c004811900ee39f419980cd268e199c049819f003a21540e482a300e6134430987850d5a20548b1826f0a764be20e4c3f30fc6327c2568612833f417c62180f190de3d4c6f74077815e015405d8077034a03c40cf83f3018a1f6c0e4860f0395072602a8d071cfa))) (q (q (ReplayFast.packedGroup 6 0x726448825c8387038401d8045023221644b3861d019e024c00e8ed70d66011c6279739011a286450f8d7f11863a4c0cecaaf15fd03864b380e082932c3c2eb89d516e503868068119019e18b404983131afe272c07097312fcd038608c80cf062626cc4ab803b008a313c6fa8b72819f024c01d804516da052408e80cf164a2f140708ba314da388c4b58aaf003a22440e181ca81c303840678149023a0f1404980cf164a2f1433685f1012600ec5c9800503920072070c0e10126033c6a08a9c81c3024c5c980051c7e0072067c0e11c7e038404980cf003a00146938b9281c3077c0678149023a024c01d83b9033a007472c8b93116630244a58ced001204649b785d101c10676049803b008a0ee459f808512d225441c381df177e05245b68bc50fd237240ce85ae83bf033c0a4809316da00ec02281e9003a215c00283ff172619346938cdd070e5aac59f808512a225a46e48009191228644a3834b033b047c8a540cf8292047401d8093174629b44aa893d033a002408c80cf003a072e01d80450012046442c809316da05241c98329246e2f045d1889100f241ec5df876506bd067604980471785053e4488ee48293024c58481490cb606720a4c03b029e2244049814903862f020e4c891038705fc5e1419d9c2e053a0bfcd9f26b1053e0498b6d003a05fc0a78969164a00ec0228aaf178905fe0498b09003a00149b58b92829f024c58480051726199c01d8045010a4d9459f414981262c243c7803b112205244a88ee51171052644883771dca22443c7809316da002401d8045164a01e483d8c41177e2a2c59f40cb912241ea04cc7c9013102e6049803b20f102ae01d804507f60c8c42c833c80ab0154aba806b8126002401d89f50bc219340358e5926d6088456c80ab03365f740d386110df202e42ba8121269102ae326814f055d015602a8ba9170e19340558ee9077e2caa055ce590126002408c8b731786007401d804510b21acc00e803b008a2cac0658865143e1ed446180aa819700ec0228449003a1934a4f8fe926d602e45a297950e4d02ae779810e80f300ec44882b480ab09b401d804500aa01e40358b691756411c35283f911224112035c03b0bc21934055806b029e39fc7b786170f1608541588e21017902ae32685e11c2e349c383819b06ae0f1203cc05513ea2aa202ac055003a39645d4405580aa024c5e140559752015403c8b0f22c62dca03cc03b008a0ffc823810e80ab1934129803b008a04741cb822916e65f4c5a280b9010a1c9c4a891a08077024c03c805500762dca03bc213059500ee01d807700aa226422e91aa80f3024c03c80ab00121eac01d807700aa2f14137817f003a0b3c8db84471e1d02ae03b805517a901e62348077013200ec02a8ba900120464234809300f2032c00e803b0e1601545e186b31b0a043c81880ab033903c63318af0815701e4055807700aa24bc09a8b86819701544489159179901e6049800908d200ec03b8055097e026403c8005003a0b3c8db8447019651d452d8ba51682412cbc283891155032e002801d059e00ec004809300aa01dc8db84471e1e2244234912501963dfc348961c81970154595409980862f2a01dc05501322f3402a807717aa00ec02a8d1e815701545e6403b807602ac02a864d19ba2d1201dc0ab0c9a353404c8055001202ac72c801d06420cfc03b8fd90c9a178425f81290712103c98080cd0c2e00ec204819a807702ac0498e590c9a17843969733099a00ec19d8148815701e411b811900ee015404c9475097e1744002801d01260b3c5a28bc306421abc6319829161d026604c80ab019630fc0f48274819702ac065800510e20072065c09900f102ae07880ab019503c604c805501e102ae04c8055015603c60f4835081573914055809900aa0f141678350815702ac32d93670d22032e03b982e8157026402a83508133067c00d84d5013224bc9b59092813319340cf85e109aa185c7b78d2b268d01de04c80cb01561f9c03b80f101821e1426a80fd033f0cec73f40fd8d324374562826480ef01dc05587e700aa3f6400e889110e901de02a80ab01fa3f6400e87e701e24ecc377807681fb02ac3f380cb013203c406087850f0e137426a903f05ae090c9db93b30d32106478240ab815603c406080cb01321b3c07685e1140e098c84884dd0c02212442780fd276e11f463940fd815603c406580990d9e03042f08a072122180442482f50bca03b434c883f033e01544489763269603f20cfc0cb013203c42f186ce82f72c245d181051af2033a055c09901e202ac4488cb11aed05ce19088b681570024078817b1962226408c80f102f635041c3819f0126007438580cb00aa02642fa84bf079a05cc5e18ba9075a1acca0385d71432284c4b48f5f128e25cc9118689064232f44749015081e29fc0558eb2833f03c42f092f302f702646bb40cb812605ec0788967059e007419980090232032c73f819d8d6601543858b7314c22ea2096cb691d262bfa091caf91d262c82067c70b1d0e2e8a04cc0f1013233743269731156234aa04ccceb01e2033c65785e1013200749b58ab300aa12fc0048119012613ac57381231fb20eb450c8a1d128e273c096819b019a06747128b6c833b1acc5f4878c833719342f0848b0c2e13842558810832f1cec39f85b923ed) (ReplayFast.packedGroup 6 0xe241fd8449001646bc06780850d663f6c0ca895112d22fa46b189fd021e077495192e3040e0b9c11684e7123a23d48c5414981ae002c5a38b371d3a035c0058b37168e00ec0228449019e3964c14801d15f6002408c95c50d66448a08ac00b019e00ec0228115031e3964c14801d1566052457d418f8016035c54c416380760114224800b10ae57140b1411581ae002c01d91af008a0fec1c48115031e066cc178b27039a0d2c06681ca839b00ec022894714320d3c00e889125a1072e2f0864d01ae002c01d848b0c2e3884270419b819e00ec02280d71cb2007442b800902321acc5f480cd26d6066a0c7c0d7019e00ec0c78044822b035c067803b008a04540c7c26f021e066c0f190ce822b00ec022844901ae41b44b5894715162b5206bc18f01ae32ba054c0cf00165f2c01d8045089221648d788432b8a1acc66490330abe06548238be9143209e405481e1164e251c4ee85dd116d035e00580d7031e3bfc0e5803b008a1124004811910b2033c0498891003a0234a9c86b304de045412784848397035c6fe8b1a831f195c0e58b67000a063a0e5c0d70012046432b812f031f385c00e412f8076011422488590016033c00286b317362ce41278b1e81af00ec02280090232216430e800b235e033c9b7801d000a57143598cc91432287c4a38e231186035cac58b3916ce0e241a5812f0309035e067803b26de002c00e95c5001204646648a1f11862864711894701ae195c8d780450bc235049b583871e12328c094834b043e1124846914b202e033412680ff0606185c1438caa8273002c6be80cf0d5e1744005809f00760114552832307f6488406c90371109038672c801c811300ec0228009023222448bc801c8017063c005406b800a224400e400b81120ee409c8d2700162e6400581cb0012024c070806b0dfe001400e88911dde4e4c1d4975b05fe384a035c08900d6072c00580091e1a04640678093003a527c2e28005280e2724a9641cb811201ac61e41398016038409c8079003904e6070806b019e00ec02280050272072c02a8b8e839700ec02280cf01c204e4005808900d6013cc25809318161c2ca3a84bf09de0ca470d85d70393002408c413996e22c349f18ba6811301ac070982e80d704e403580e107725cc47028c03047e03ec7d080888273002c07081391122348403c4139801204640468b7280d704e4002801d1e1a01aa09cc00b00d65cc45cc406b81c2104a005c0e100d603ec005818f01d203144488e05082503c68ce8b6e801703c40c7804f00d6038407d80e93096224400540f181c201ac07d811901e2174406786af0076011419488590272070e5b88b6530362dba09cc09301c2063c03580fb0076011408c88590652067409c80f0833b04642ed8b0c827300ec02280cf0126205cc1740f180d603842cd40e9803a0674002984c818b00ec7c14089812600742e28e450126001401d804516ce306450e89cf019e2c0c0f1870b0e7d01ae070806b031e5cc4026808901e2072406780930076011400e8857001204643598ed70d4a031450c9738818b033c01d80451c4635fc4e281231d265fb2044c06b0bc263140c7806b0cc6022404cd2551e8e13fc5138caa811301ac33185e102420b640498e7d198a0724044800915b1022601d9383149101ae0e4808900d6063c702801d019e002408c86b301261c2c070803b008a02646058ed72062015204ccb2901322e12044ccaf00d700740c780e1019e024c01d80450012046404483b900d6302c76b86a50e16119c2eb813913950226062884f0c9a002408c818f01c2070c074823904821e148a3808883870074049870b019e1acc01d804510ae1d2cb9c83ff143a397c4e781e3032e043a062c01d019e002408c86b30076011442b818f01c2024c062864d0e1641acb9c8a19143a35fc4e7819712462f5c7578b88818b00240c780e1012600ec0e183cf01ea072c1b3806b107e49540628019039a077e0c48754839703d4004803b295e0d6c2208e7d24260b348268086838731141b5836f107e070a0c7c3bb268a063a0e1d4af20b1063e1dd8f5d031e2244620418f80760114004811901c2033c049801d0b8a00145cb8b6716f6306450c8d7f11f6330c5c740e181c2063c04981c303d2468c2c48d3d252642b20e1c18f03963c34070826f0385072e0c78891194203820e1cd151aed03860c78093112200ec0bf80e11751063e07080cf012600ec022801d000a063c0e18b8f16d21c2c4b383ff160a2eac40989c913a634b4461834f21122e945468b208387007400280cf0076011466181c30772349c5b38b032b16613400493d30231070e6618c4f001206742f091a31081023600e80cf0d66313c049803b008a2bac04691611831067600e8005012600ec022958b26e5063e04985891f6a007400280e1019e00ec0228b8f16d22c146a08387029300247ed811881c3033c049803b008a187407080090232052400e85c5000a2d9c5cd8c191432287471189cf25762dec7da96308293002408c80cf031e00ec022862d05fa05220c7c61d1122142c772826f1f6a03840048119019e063c5cc8b870b721f3c8418b26831f2244049803b02fd0386004803b12ce18740678093008a046407081c3151a063c2b6801d1dae302c23389cb13a635fc4618e93033a048a0e1c0e10386)) (q (ReplayFast.packedGroup 6 0x27d40108b86801f00840148b01001e2dec002801d0126002c44f800916fa19cc5748d0f1a962cda014cc8d00150086023800f0041009601d8025003900860058899208634840104025800a05c2010c00b00421bfc64180548043019c4fb800b1a4a226404980090086007401083a907f2580a010c00b012627dc6928043003a49e41df806711320bf476a80210d5a00945d28b0502d62c82012c00b113202346878029004a2c2a033c9f70016349444c8093011a00ec0228b3b085a323457d89b1168a43ccbb44047801622640498009001e45cc6908d2513ee010c00e80c500aa011c5a2405581261a82023cba90126002c69289f7008600745cc88991a1e2c3a021c03b008a00143858b8f16062ce40238e28804303ec098808d007601145c78b03131a26c2007c0210016003c5be89f5170d003e007802101262e02007c00f22c6002a007c021001d00963b28b0c8043002c44c8cb0801f003c01d80450652002c58e8b01020a0e5c0048119062626cc4ab8899190a0e042238253170a24fc5c3400f99d6002e01d80450126033c0058055008609b40128b3516d210f40338ab315fe04140078b6500422d9c658800902322244189801d008f02144d54021820a2b1c63d80d90d821004201802107b5003e0128b75019e16e428c805516d2019c57f810500162acc049843d166a010c136803b008a002408c8089008e0c4c4d589af136635fc6e883771d4e255c4e58abf2382065c98986ad101e21dc43983f90fce20bc3da800f1c9d019e02183c3004a019c5b28fcd1a82224413a8b6680cf0024021814f008f033c02a802516ea16e4049843d00162cd401d8045003a3b1c8bb4025808601540128047023a02a400e800526d62e3a023c025019e002c02a803b008a024c0048793023201ac1fd8449011a2c147b08fc903c625a44b7814b010a273c00e889119622df48f28812804b01ac1c4803b008a0fec0238947004a388c067800b0012046422491af0c5a3ebc2eb901f00f2019c586825711a1019e03c803b008a11240358389008e388c80f80090232175c0058043235e023404f88e90f324dac033409f819e18b44d6407980760114224806b0712011c711901f049a002408c85d7019e18b46bf8ea8808f033c01d80450126002408c806b07f6010c4b58a191b92332400e889100f2011c7728aa280f300ec067806b008a0fec00481190016015404987931432332400e844912d6453c03c809f16161eac45e409f8076033c035804507f6002408c8a191992027c00e40a980aa2c1404fc14f008501ae021800b013e0e1c94e884b26d601aa04fc03b008a112400580551676010c01d91af019e0024773936b1dca01ae0358b38811b00ec02288590391010e04f80550016033c049803b008a002408c8793011a010c0548771018202bc86e88912122007426a95c50d6603f43f3940712d2272492b92bb1676043c5b440a9808600ec022800900160154049879301522cd458d8b6f07162a7c00e8b7311223d9a054c0430016015401d8045012600243c997cb01522d0458b8163003a22447b38b448153002c02a803b008a024c0048793019e5f2c224811910b246bc1fd80a9216e4a8c2368b210e122c9c51b830d0612175c055801d1a661accbfd9435219a1da429f40ab80aa010c4488f67165502a6021803b008a0024005805501261e4c04f80cf12d225bc04289cf003a22447b38cb1175229a431686ad2bc1010e046800b00aa00ec022809300121e4c5a18b712bbe2ca48368043300d023600580550076011404980090f26046404f85f5019e1e3c055801d2a721a94ae2870b0d66021409493e3206225a404680a9026a4fa2055c78f0155027e04f80c7003a224402a800b015e02e2063c00901d2046205cc00900aa002c049803b112202e47b38cce80cf002408c80550016033c0498743172e1abc033409f813e02ae03c8412813f002408c801d025e04a203cc00900aa024c065807880ab031c0558055013e1e3c07d81e901c1031e04f878f01ae60ba055c00b02722244055884b07a60f12055c13900aa027c3c780fb0232002c063814916ea2d1c4cd80aa829300ec0228055013e1e3c07d811910b2035c00591af012605245b38ce301aa070a0a4c093001600ec8d7804500aa027c3c780fb0232216406b819d019e205c7d841398076011402a809f0f1e03ec08c88590c3a002c0678093003a171400295c50d2e562c59c8b671432287c1c48be91c46230c85b8184818f224494b409f80aa035c0058093013e03ecc1798292491027e02a800b018e027c32d8009023204e44278e17048e007440a812f16e504e606380d71aed03a6002812f16cd027e00580c719de027c02a80d7007646bc0678093008a03a422483fb290a3ff44b589470496395c08ad369200903a6063805501ae2d9c5ba800902720462063c0550012011c06380e1b05203a2063c00900aa002c049803b03d22244733405581ae002c01d80cf012601140708b3516ea01545b880c71cb260a400e80850012011c4e48ec71939031e070805516e22dd40058b350076011458d838b0012045400e8a9f16e62dbc36988150e5e031c415411581c201545b888911b3e2dca02ac0d70c3a0152070c0d70c3a038402ac78f00a903860a481150ee21874004811901c2043e01d804510b2) (q (ReplayFast.packedGroup 6 0xe621e3c1c910b2280c00f8b45112a07247b1893f16725da478943c5912a280c67081c90a42148c3568b390ba217dc25c8b4519661fd48978cf3084231a4a1b43c3863e46bc2108eaa803f0f0422e92a7166646bc1e18b4508c222546598755003d0f0e0e48859112a28046ba8a0312ea02e451d8b41168a3b547b18de50d5a2cec4fb842d0d121a143e58f8511ca057451643c1930e2d121dfc84501710eee2e88dfb00d10e461ca839102450ee672996b880c720dc03143318e020cc204fc83b013d0c7618e93c48133192c04c41fb8dce07ea176c06d05d900969ad8024824b300409242b985720a021d7c89514f1082e38c820a8537225414d43ad80da61d21d4c67d0df10e9e33e86fa874719f437a40198cfa00621cec67d0c1105e633e8178872f19f437943938cfa3a821c5c67d0ab10e2633e8554870319f42ad41198d5204620b6c16d02310dd636e811886df1c5c08c43658e2604621b0c6d902310d7e36a811886bb154408c435b8aa604621abc54b02310d462f78118869f17a408c43438bc6046219ec85b0042309a19cc85b0042218a19bc85b004236ca031c83900c50cc6357851a8067008c01940b390aa02ca195c6d12441027e41a809e863b10ec972431b907226a2032c66500c901d624180748617215486642ff8d72164201ec83f00790bf62dd9606813309dc04c41fb90d607ea17bc85506350bce37584f085db0b6cbf842d58e560532167d013018d058632e8160824b365409242cb80461e02161c0c115e10ae633585d4804f009c46e42b5a04e0532158c02711690abe2f08ab0854f1784a19429f8bc2391a105c5e104150a6e21882f2852347143384287912a101a13cc65d0dc909d62f088d284df303407442658dde4822131c3390949098641280c6849f0b0c3bc424b8ff2382a0bec17d01d9091e7d180be8487588c05c423798aa0452114d547015508867a180be843b32ec087421597ea02fa109cbf7017107c6810812283d71a8c08c41e981d2075605781cd8f6a033a002c005053d04ee002813a8397001454b41c3800a27920dfc0051ed506f600289e68377001460d419d800a3bea0cdc0051525065e0028564832b001477e4041800a01020c7c0050685061600281be82f700147e34171800a30820b5c0051e05058e0028f28829f0014bcb4149800a58fa09cc00517d904d600294e082670014a994131800a3f72097c0051b4104a600283ca824700145974115800a2f1a087c00514d504160028b7681fb00141e440fb800a0f1a074c00517c503860028be681af001445240cf800a2e2a065c0050cf1031e0028bac818b001433d40bf800a2e7205cc005169102d60028b12815f00145ec40ab800a2f42054c00517dd027e342868d037602d204dcb4b0d662cfa04bcbc117b61accb4d40938bae427a046ce0111063dda031c7670ed2235a004c00913b2075488f806305ee18ecbba84b10e45022600293dd074e2dda03ec00500fa533c5e8407d800a1d943d68133175a4aa4589406b92764d6c1548011213638040354079800a002408c8bad0bae279c0108be7203a1a12035c54f0b3e5bb43234067809613b202ac4111405011e0048015108a280c696890f10c50086010800909f9010e19d809a80430014004811910aa008440a8bdb18622f9a01acf69119900860028009023221545f3802129d500963ef80970fb900860028043004a002408c885517ce00d43ef87dd055201545bc8047072a019c84d893b111e34ac00884471696167c010864680cf011c44780050012009402187dd006a1f7c02a811910aa2ebc03383dd0ae612b41d7833b1bae167c25c8b7917ce0e5404b88410f4203b405f8bdb097a1eec4228cd31662280c35685c519c206ac69c81f52afd019e021878480ab011c00280090232215401a8be7062a30c45ed40478012010c3ee85a10661010e004811910aa011c0de803500860c5415e87eb1ef201f40028be71c021e845d784e90b4a2334370893d02ca282c68d966d1089010e004811910aa011c0de9075006a00145f387cb0f9a01f45c68b310056010a023c0050012046442a8692808b226c1534043800a22240f8888e8077001449f81f11eb50096004811910aa00d4649801b05561c8c2cf935b004a1e840de4025800a002408c885517ce2f4c40c9572804303fc6828dce803b00143494015800a2f7a005c66515e100160058d250009003e2188d9510ed001604980150042003c28c800b007601140048ceb008600742e2800516722c7c1c5802512e2045480440438042002c6758899001200540078519005214bc80486ff00860f0402383a917320fe4b02404780160084297802919d622640048015102a24fc98988c92bfa2afa021c00b004214bc87d802919d622640048015001e14647748673008611844648abf0b4a18ec00580210a5e22640148ceb21f6005400785191dd219cc0218461157e16941ce800911924024098803b235e04640468bc32a0e2e6435792f48087002c44c8919008607b48cf40438f2e124a014c21d0a5d005600a800f0a32002c6758d76802b002c44c800f0a320084005801522c632bc4258387007646bc61490dd049a00240148119008a148c00e808502f61c344d587cf024500a659d842d13422bec4b28e288043002c675800f0a3260ba007c00b001e) (ReplayFast.packedGroup 6 0xa5c1c381cb038602440b681150392146405c832101d2043c11487e70042038436586b31432284c50e8e651afe25cc4e782c303a6199432c8221060b031c03c81bd036a429a161c0b90642008407081c9022a1acc16186cb143a273c0ec81ed09021d5496a41d38392012c82a8305018e49dc2eb846103a623947ad8765015d0c160748557058f1eac05742c38392065c0578765213e17442eb80bf018e10cc14f416d809607dc44d866b014a05b473689872fba054a0b6c1f702da200a14bc09121f905b645080a5100e15f41f241198fb2153c28940e382da3dcc0d5835101c60d6c08c40918122083e1c781ac83af04440a7c65920a902460e583e901c2072c048814f039202e41c680b50fce070c1c380e9041e045422986b31eca28744e7829703ae1bfc70083171c82033c6098783058d075e16187e701d20e1c0e581c3012202e41c680b5029e083c08a829701c207247b28a1b1d4e114c182830306320c5c24480110222075c1838581058e033c2dc8f59105d0c1e40486f71eb63db40f443058fce03a41c381cb0386024405c838d016a053c1078115052e0c14183801102762074447430783da29ec08882db2ede075a182c7f702750b1e025830685871f9c07483870396070c04880b9071a02d40a7820f022a0a5c44580e10fce07247b28a1d139e1acc0a786ff1c021cbc18b848d092642a40ec94650e82342c2dc8af717d6033a14bc0e103923d9450e89cf143235fc73286b3004202e41c680b506421dc40e180c72576175c067909f00160cc4110420f83ee226c2498291062e004488f891f0ebe15f42e340918fce070c0e58587039206b41c78321071a02d41f4802101c2024438f81f711360c7c06780a51a8608842e886b905862234223845d029a10144338a19142639944ac83d707aa05740ad8293058e143c0638e030bee130447484bb041e0b2c14b8040858f16fc2cb87e510110b0e38f881b0b3a61a43af40a586320b6cb4f4091835a0e3c0708021071a02d4074810f039607242c3809108d204547b28a1d139e0b0c35980cf2576031c7008295017e178432786a700ae190405285a70a125bb400a87e5043639fa14ac5b90d663d9450e89cf1432399450d85d11c821b1402d85f718ca13043a28705068e0d1425d870f03ca238448883050bd60a5416342c3835a0e3c1c680b50642072c0e48091011e1dc40e1804b0586088494586af0ba2012c7b28a1d139e286c7538a191afe399404880af0b7a427c18183310f22031c2d685030cb214e21f4cca9086a06ea1b2c35f06a20d741b281ea87cf195431c43798396261c09d415382a61c443ae42c38cca0de416143e59142376c3b143a58f6e1ecc09141f1867e0e940f843e397fe02e41c680b487c30f840608bd487c3258400a400b8182012c00543618036143484d84b686bf0d7c1b0807287bf25cc4a143dd822a31e408243db839204540638079182e23ea1e9c36906da08fc094414b83c6453c891814b12de19fca0e43cf8aea0e2a129c2532f450f2e35685f68793178432584db231a4f347b78d951bfe01c41d443c7826e141c32943c5a18a5aec03b43c18bea045405a819501fe13ea0ced141033907760f081dd12650e66975913b165909664498a38839f21145018d2d12a63fda0d6cb47017206b45a0839904b2073c109801f00562d141dfd8bf007509661cc81ad1682096459f821311260efc0158a38877f073c05c439b8dfe046a1ccc0b90f9a2c5a17cc71b041624ecc01801080132054449942b001224fa152c7e7054909665a2821304b22cdc00f81cb03922054a2783bf0f422cec50084e9258109661cc80b8848713e406e88f31311073e3e58b36835b1efc05c418da13613dc7e08f50827b192431f8d07250612c41d686e882371ae42e88d2d12ea19da068d10720fd007e05c82f9167e007c5a387cb166e07241df87b3070e2ffc0e18b430486012c17d855701822cec2168b390d5e026c5a29023102a07b492787a11eda13a48bf409bacca41f408d401f968e007c5a582f9167e280c69681c91eca1fb4010809b10c60b1450589cf08d228ec09e8705035a063447080d0831b06b457d813d0dfe2d1c00f8b4b0042280c69682f9167e072404d886307f22d141e08a0b139e29cc0c68b330e8a11747a885b9111e426c59b895f0ea906b65a3801f169600845018d2d05f22cfc05c81c90136218c7b287e7039e2d0450589cf19c20e6c0d68191031a016c3a28b390b72449a0d6c2f9167e072409e87051416273c5a3801f013642545a58a031a5a3d943f6802110c60b145a28a01185e11a451d88a909ca11542ec901f049a09646cb8b42827b282c4e781c905f22d1c00f809b167e02e484a8b4b140634b47b287ed0042218c16287e7168a073c5a083c1140230bc4ba88df08d228ec3e58ed90e7e2cdc45484e509c611540d6853111c20b7c1cd8e01203e09641288b43162e04f47ad41ad839206b40ad87550d150f0650589cf140235d45018d2d11be0be459f84691476072459d842d1d260c4c5a3801f00422d2c04d8f651db2218c1628ad685f30be410943998f962d1a18fc5c10cd6331a17cc7351689073e0e48a03003e34b43658b4a803f0f1400f83c71666117444a888b11120f045a289370a55007e44a831f003e46bc970842107e2222444582f9039e))))) (q (q (q (ReplayFast.packedGroup 6 0x5465e28a55162105062248280824b56445af411780323f5c37781ff112609740bd8fd70dde10e421b84d70cba05842e1827d068648bc00d886d0b0a0e042d0808f03f209e204cc0191fae1bbc043c1ff02f50066114801904ee03cc1448125037d00660a0815104ba21ac15086e70de208046ca86ef1bde0dd411480870476066c92a80990032045c0ef87dd09621e84054428195fa3a4c5a940878282054412e886b05421b9c6ca86ef0452183404396df1e7e02a2131c33307561d546a2422187121f920a8c1412da203d411481510c3213341a94141845208849728141050206fa0a0c141044208a40a8828d1bde1bbc131819b24aa1334147830101510a3e14781c8851b054443d828d0c31054641f815101d90a3626b84cd051a201a0a0c14115be1bbc1108229015207240908841010e0ccc1478152828321ec1108141037d0a3e1c585a10b4644420a0d2e50452032c11081c9041e02a40a0883f24aa054cb3285770715050642080ed0282097c7d4428da4aa066a11ac49506f908a61148d9502f5066e1b6823503350a2e1b0838b011e168450b42639b2a1bbc6f782630475066e0cd836c84770ccca7b819b8476066a114c87b02f64174092421981e608620ffcfd7084e30043ff84dd14fa1862065c01504ba224c065415186da0da411881288197005412e82290196054456881be82fb179c40a8a5082a305ec0a881be8197005412e81c9022a041410780b501961ab46f7817d10de21ac6c280c703fe026473f41ff839202d40748d85018e34ac0a6844903c6033c0278ec313a6230c9e8847102460c0c11d82dd053a38040ff925505163d6c50b850d10150a2eb6d828a83ff39f4662836c819700540e48229020a032c0a6817b03fe1784325812105b107fe05a80c70bae06f44ea40cb884e0ccc6b583ab2da21ff43fd82e303fe03d409481ab29ee08c4076816908f2186473f84cd019509c63208c370c7d08f63968f551f823804a1e972e8453365400a91350fea049423f84271fae3fcc160827c844336540928cf901ea32a4b46887b09ba29f210cc4d7141d083e04481d728920ae469e817a83af0e44b04810481bf02b406f41d38e0a17620e1c44f04e1040e1d08a0d1186268c0814185900e06120dbc1bf034b2314a1e88211ce506160398def0c2a069443d416f8c960b920a9c4cd0601053e5c387cb17b904fe07a8d3917f2137426a8073010e097c11e40918a0e40d2035c0b507c6188c05c4045847e37543a9402f841e02441f181c303960e1c017804b008a155c03280150eaa1f7c3ee806b2db60a341478317014101960f681d6808b01141c381cb03860f8c017820f00ca00dc08a81c901c2088435c802101d202e4087811d08d2031c0de813b00b60d144318e5f1a5a07644d581b6827726746708e651aea272410c40378392012c0fb866b11363eb401b815324ee069c1d387210b86331a01bc66b03ee3eb409d803680cb00bc1f181c303960e1c33282e5027e07dc44d8065053e0c5c967413f841e072402280e1022a0f8c0e1802f01d202e4190809104521fa43658a1312e604fc2ab80a8827f072407081150d6600840498079002a1d9429e85e7015d04ee0d3813a808b072c0228cf3041e06ea09dc65900963a5c0a740458396225410781cb03860f8c048802f008a012c1c3816f0d5a1bbc2bd857f044204ec2ab869d0a6a1a6c06381bd09d200444eb81ed019a3db409f852e827701bc10781cb005e03a4057813b030a14a43d58228830b072c2108f7482df072c76a813a808b228414b9355258e170c679402f808a083c04881cb030a02bc017816e830b072c44a820f032e04ea0b7c1c9041e053442c80450122072c1d7822106f2045435780cf0ba2225405c8321303602ac29081bb19e631a42bf8a810275011610780e902e206140e5820f01220f8c0e1838703a604ec16380af0392038406780e902de031c022875503da0a5408a86b31c550a56ac4845d1136447c24793b70af21e12022d58908ba1f7429e804507b505be0b78e01126e4ab20b7c45d24320724913888f28121d542e581ed022206240b280731f3a1f8c92283ed02de39fc26983970b09074e0e5818508ba083c04881c328be005440a85e71eb63804528418583960c7c10780e901c200841a880ab06ae072c1a381850fde070ca2f80b9029a02144e481c9019e043c1f1811d08d204540e986b306ca088484a8294868f038405c814d080a072400a8cc90e6a04520c2c20f06ba070ca2f81cb068e083c05c814d010a27240e480cf07c604740e5846903861acc95d80c706ca08842e8818486cb0abc56041858d6616e450989591432251c73280b9029a02144e48405021e43c426089cd0e8a0614470435d81223a7a1abc20f03d10d5645391e90bfd0d4610780cf0f8203a21a3c115063f0f6409d42338466097c02443078caa31f484d83e708990b1e18c841d05465e820f5c1f7058e0d540f5841d2e5507ae0fb835f03d60d5c9db80e300e507aeac1924500220d441b781ea858f0d741d6924506c90b0e335973c852f2284b4f887d0632376a048c09107c5024e04980c682130424083804083a7038406780e9022a06f436d416da80e232a048c09102f605b409d41b78bae1abc85c85f901fe06da0b6c29703960244074822902da22540cb82c682db) (ReplayFast.packedGroup 6 0x1f62e886b680b342b4c21833504720d9c0778128805b5abc07c8f90803300b402c801920d2005200cc059003201f4016810501d201fc0a581d50392053442c87f5017220540be87df0bc2210410d8e21022e02f43278add00ae0a746f7414b8fea07a4092d589102a05f449d935b13e1045e22483fb022a033c2dc814b016903ae3c282af151d01fe00a8059805a016403f80c117f901fe02c8b650f962dd202cc02d00b2136c0608099005a0f8402cc0eb1c1a00b40a787f500b200640d681cb235e045c1fd817d0bc221047108cf506ee256c64584dd00fd045e02c832d01d703ac016814f0fea016400c81ad0392072c2fa8a6716be0c8c1fd884514062804506837712b630bc461834b0692087c8978dbd09ba01fc5eb8125022d01fe0e48859102a179c3ef83890526168416883d480b300b402c9069005a0f8402cc02d22b200640d681c9039603ac0a787f500fe1d5444080590b9a20fc07693a7276a0eac15587e32bea1d44380821f07f214f40ab8a031e56452203fcd451bde01fa096c4d5033d03ae03e8bc5010f1f2c5c0405980fe016487b407f8fea021c43d40598fea07246f786ef05460eb4ba390b509aa0e22016c0a9003200bc075802d0156041400c812d12a225a402c80150ed21d9c03f413589d23e1203fc14d035a0fec07480df0f1e043c71092a31bea3c643558107014e031c2f0807e80b300b402c80e881bf112c8ef405980fa00b408a8019035a0414075814d025a25a44a883fb0646072442c8449254637247e4846d1346076405a8309002a05fc40a8e2100b2250c4ac813507aa055c14987df26f621aca1c4059816a048c3c78323015617d41a58349019a089406f855700b1037e42c80c70bae430c06f825b125223c2096c019035a00b405580eb029a0c8c08283fb06ee0d24112822b12b6072442c807d022a043c224813507aa0a4c074812d002a1d9c860877b102a22bc3f286b10b6e14f42b7412d92b600640d6802d020a03ac0a683fb039221641918449026a0ddc03e81150156043c2fa899702b2057422483fb0bba1a0c34088af02e616dc8a791971fe100b601680a8822f045c2da80ad0635045e1fd832310b20ddc4ad8f57132e371c1a594d707aa177c34181590d02081c1b9863d11e25afa081c65111b500b600c81ad005a2dbc0758b5907f6045c5e7807d039607242fa8e212aa205d45df8a5b174a21143808a0b0206273c3589154805b045c00c80eb1c4200b42e6884100fe030c0e485d70f7e04b45d541778f7e2f12016c117003203ac710802d02eb178473f807f018604b665c817a80b328c437e8adc805b045c00c80eb1c4246bc3c7807d039606b40e48845043a280c5008a0b12ea35d44e7802d02ea01fc0538059169a2da421e8b751ca60ee419788cd062629643b3874f025a260c7928d6109f101663c781c90f7e01620bac1c9274e23342748eec80ff210440a81c90436523c9bd87e500de167c1c44059908a28344618a011aea30bc10e85bb16be2eac812885907f601643e3832f1e32041c03f402d908a28344618a01185e280c10e922d16da2d5c5d18537095236fc91283fb0f8e1d9c083802d0d55045e00c807d01d62f340d681c90bea045a0a9c5571655045e0e58845235e045c5e18b730bba177c5018377197e28344618b5d2f160fec4d18fc902e5045e4228a0306ee32fc50688c312b636e45e189970ece2d745b9978b07f6268c7e4811681d703ac076817b02a605d405580e901522054716846520461f0c091417582a603ac07685cd003201f40e593a7108a280c5008975185e02a400c81cb0556072440a937b1c5a324c21584471f8214f42cf8f730f52055c12698990e0239dc3474153802a03ac07681c9003201f40e593a7108a28046ba8bc3119a13a40548c07037d05466ba900e81d705440bd82650c961cb40a993b31f822b9c075806d0ffa05d20a9c26527661cb432581c9030a0e2c11e833b099a13fc611415182a205ec0548153002905460a893a882c31cfc39d90950b6e07720a9ceed1dbe21020a8c0a902a600640e58845140235d40e485d702a218942748eed0ad1054e00c81cb108a28046ba81510392175c31280a909d23bb45ee415180fa00640e5817b039216ec0a88701129d05464228a03035a07245df8ba302a22f043b283210a6d054637f8bc31a0e3d6c0a9854f1f8104b60d88b69148604b408e810702ee07920a0c1e10d6a355208bd4d702ba05ca03ec89300fa03c62f086490e3609c203ec8930dce28f46b492e5039201f432e80eb063a186c00d84db09ae3f7c6e88073100e0e240d0875d0e421d542c9407d91261b9c51e92e50392006401780f1020a031c2eb8015001230b43fa8c530ff602bc0d0814d239e2164224866100f903c63738a3d01e200243fa80a88147216405140f191261b9c51e80f10cc2045c65487ff05dd045e41380ed107e198444986e7147a35a40e48019100e29a479b857d05e61d640f7871f223e0e747e08c8e81e300643738893005e21145008c2f02f64ebc8d78b5d2bba5dfa065c0af0f6e048a04cc7f5031d021e8fe93b2803300647eb86ef01320864043409980323f5c37781ff084e0fe4065820f0392045c04c8265025a03c491b89e9140235d40a0412d96da211470f812c81e3054462c89e9141a230c23787bf01e1)) (q (ReplayFast.packedGroup 6 0x282c4e793ed140235d43c7877117ba5ffc03e8ba90f9a1f2c0a940278392009c0048bc30fea20542f38f9f1d4a055a031c01900c62e64046c00900321fd440a85e71a9e42ca031c0250032009c5c981cb108a28046ba81c913ee2e3c380862509d23ce43d0402784b2224c00486ed004a481c6e8898b100232a48e281a11fd61d743af826b0a4e14b401587a518c21e22006c95b07ae056c1ea8377108a2834461846f08da079c17089111262066a004c0a9004a00bc004800d003200940d680bf004e23fc4a889ab139203a43c781c9022a02fc35780ab020a05c40df87c100c604bc2ab843f016a0f0437f83dc80c7174408a86af0642027c84a8249021e031c0de8e3123020c4c31280b50b5a16dc08384e9009614d425c8e0f133a269c4b9894d011a14742718063130a22b4bfc84f910b212840af8686813f036c2069220804f072408a86af0ba202ac0828ce1031e320463285f7019e02ac2628377011a395c01383f907f6080c0a681bf002a205481187a108ca1404021400d804a002400c8c9b001a02a202ccf5702ce265a006c1c9001a1744123400d902a072c0d681c9048e01649888845140633840e4922d035a20543c78a0b139e28046ba800d179e01f40508ba480fb1abc84a85f70e02233495d8ff503be3b6a006c8451416273c91682491406338435785d3248620d40c783771402075403e87c50656050c27184e511ea266404f861d021630bc1bf87bf0019027e4228a0319c201f43df86af1416273c2dd8bab032a045c39d40598396075402c9311013e2f3c050c14b02e1027e4228a03013e413a02cc8451416273c5008d75140625d467080590142027c5b680d5087a2da464081b50d09028650589cf140235d45018ce1177e0cc45d2409f90722114501837719c201f40a192250ece0b2c3ba834c80b303dc422400980b20024054405980b20052046c22b0816395a02cc0a90012326a012c059004a023203fc4b90289009602c8025084e0ccc03f87f5031a210202cc0a9004a01fc40a8d4f02f500d638181d2804b00d402c8025011b1df403f4025804a04540e48019017e1abc2e880c7020a06f46f980b5084e0ccc3cd80e900fe1fd403b80ca80b306fc01280ab00b202bc3d580e880b300940638035022a072400c80bf0d5e174408281bd1be602d40558059019e012c1db945900fe205481198bf0f461e84047850103ba07e405093e50fbe15dc1c4407f804a005202cc025022a072400c80bf018e420c2dc80e8806b009400a88930621009601a80590fea009403f877c804b00d402c877d039202342e8803500b21fd403b923f067e0f3421383331ad6562413183ab17e6436435687550022211411c823f188e1f74012854f0a8a280c5008a0b014e033429e8d3f00e625d461789cf07a6111c0c0811d01ba23ac45692b7013e48b4056873f035e1a1a056c701174e31fc590408d803200d402c87f500ee085203fc427031a34aa03bc8151a721f7c17a87a280b3507c03b814f017600d402c8ce1140600d442289e903ae34e43ff829880b301640e485d10bee17e425c80cd00fe42b492a8361051e1ffc2ba835910f501fe19a9263279901dea0f8b73006a053c03f80771b7202ec0e48ccd0f1e17443b8833f19c217dc25c8bf923aa075c5008a0b185e35d44e785d119c217e42fb8cad016e11241948f19015a02344cb40b796a62d7c380909525763fd405e40778392109c199807717e603349f6407f806a48fc5e14077a47e109c1998d81108202dc19a83c500ee032403f8f4c80b30064213833315b6210402c90ad211e21ac0d393cd0afe064a05dc035247e072405d814e80ff59947e040598032109c1998d6b108242b465487ff211e08e402c923501de3294094403583c2072400c803500fe296c5b78bbf179e2e54aa88b5917f61744357839510b20ca45018a0114164fb44cb8ce1185e273c05685f7203e092484a80d1011b1274106810280ff00d40f08c9b003207bc12383fd03922fec5008c2f011a02a43e288150f7e2d7c5c4807f049a5102046cbfb140628046ba87ad072a174467085f70bf232b44ba87c50f7e023205ece93119a0c4c0a08107048502362e88b5f0b762eac42c8329220e422c94d403583c2326c19f81c9003200d45b78bbf179e2e545fd8a031402282c6708d75139e023405e40d19072127c11a40bd8d5e17442fb8b6f072a4fb40938ba50a321c0474981411fea077c068403587fa326c01a808d811a02a201ac0bd193607242e881ef0f8a07fc5fd8a03140233846ba85f9019a02dc054842706660eac3aa81c903f200d45be41ff83c205da0fcc42706660eac0e480191082408c1318393048907be05e81e103921abc0bb408d884e0ccc1d587551a16023498c8011108207bc616818c83df0ccc21388411f7e426c10884751ee5078644983111935077e360849883bb4954072836a832b282c4e78a0319c21abc640969081ff03fc0ca41a98fea21cc65981a90fbe1f741668c6900e5075610e8a3a836334ec527419fa10a138c360915482a7054c5c3419b86460fec8fc8dc6831f174435d9848830b1f8c1c482d718b505d61c3802f271a075a0b9c7b3172e2d0c9698b0c82bb425ca09415982562cb20abd1c90711053e00c8b988297353c05441178b16163462f40bd8032091a03fc3951e31) (q (ReplayFast.packedGroup 6 0x41403680b50aae031c75987752b8501b635c85d101b221a43bf85fc80c302a47d1807d00da2d04017800300422f4ca388bbf25da2dbc422911b14060b546968a0900c20c5440a839a80db00bc00e807d00da07243df8a67178a21149f6839f140501f6123807f00fa2d04001802116de2f4c771806080fb008403f81c9035a007435c87bf25da2dd2036c7bf168d0076001801c80cf008420b86cd01b646d202ec0211cc500e642281d508ee280a014c00317c1008600180208013031c2eb811520de02fa001c003001200a429083e9037633cc21085750afe2a0400a4029815200240338014801f155c0bd4009800601740048a210be5002602e800300520a6c2189341112a072400483a300da068c896800f070e00e403e8bc3161e21145008d751a4501f6014805d0006329c3fa81be807300a402e8003112a4d0414d81c900120e8c0d1800f034e10c4036912d028e00e4847884100fa495425584cf018a09c4321872f1b5101f6aaa8028801301740018029112a00240df405d800600a414d8ca7268222540e483b100ba01f41d18073014a0bb203ec00300524d0444a8ca707620a4422f84610022117421881a723a25cd479b89b50eaa221a02ec003194e4d0414381fa805300a403e8159035a000c02e8a21005201f40f8808d108a282c4e78a011aea30bc5018ce10a4614843568771039211a40518c5101322e640c78c652486029c04f409981320172046c003112a051c5ee8003112a051c0d6807d03e2017429086ad1442148c3b881c908d2028c5e18b9927da174401180db01b2034c4228a031402282c6708c2f1aea273c04686ff013d02360e49095028e18744459227088e36e4046409fa12a17442fb87cb03be027a03ec05d00fa02645ee407d80ba000c2908a210146148c03e89f7005e00a43568771035a07244228a031402282c6708c2f1aea273c62880990142029e3808ba88147000c44a91af08ba0f0a050c73b0b6e1f2c84a84691732490c0c785f718ca027e39f80310e1e07949088911122623d44bc896d0215026600188951bf101f60018895028e2f740018895028e187402e8a21005e00a429086ad0a4606b40e4884514062804505807d06ee30bc4e7888b110e489c2238dc3235e36e465f858717864c84046cce1132e2e6492185f718ca1274018837d041a009a03ec003112a017451085211c02117c1e183170dfe051c01486ad0a46282c4e7800317861cfc0ec849309220ef41fc8172805301740468bdd005e21140e4800300ba148c510802913ee02345e18a0b139e28046ba8a0319c21e3c3b88b9900fa2ea2046c003112a20540d4407f857a02a202ec1bf015201740338bdc80bb02a402e802f0006072415e80290a5e27dc37f8c5900ce01fc62c8845140235d45cc8ba9201e012c2a1407f805e089c5c388451416273c2dc91811731019e0018895134901760548003057a00a4297805d077a05ec332806680bb00bc001802928d22114500852f0dfe2ea40e485d702a100963278024808303041cc402583162eaa00ccb0b1d262e92007c0030766110a006c5d11f2d00260078003801a03a40e48019017e1744082810f004a06b4017832101421abc04c8003029a0fec224922100fe42f44a88969139237d485b80df08da42542998531061a23e40cf87012315000e04c80090fea00940d681c90032003405f85d10642041401780a10d5e027c074810f079a5624001922101b2034c05a807f12a225a44d589c904924254020805d05660c340e8846d03b2111c22781c31a8e26440af80a3011a3804a04888b111e0044088818903d2059408640a380ba072435790950e66174408780c7037a46048b684e91dda02bc39c84f30446150472b83df0d0d010600681050392006405f86af212a092401281ad0ba20c8404f810f00121dc4056861d011a018c05784e504ce157429993b311f201040858257238101fe0e48019001a02fc2e88105001200940d68ce106ee17dc03f8e56800702640508025005e003407480a712a225a44e4800d020a072400c80bf0d5e42541248025035a102c2e88321013e043c0048771016e000c00380ad0c3a023405180af0b6e12543a2846b211902de00681050392006405f86af001200940d6840b07f2010463289a7129a436c1934041801a04140e48019017e1abc84a824900121fd401281ad0ba20c8404f8771015a02340c680af1a0e099c24b8040815b1abc84a82490e66043c06381bd257646040cf81610d7a16dc133837d09ca09444f187d2814f003404c81c9003202fc2e880a10d5e33842fb84b9014d028e001832109ca074447b81c30bb2078c085825506f502860068009004a072408a88930dda481c79180a30133003400a40278c0a018a006c025039600344228a0319c2072405085d10d5e17dc25c802700120264a0f400d804e2ff40138237001a0282051c7f5035228f491d881b059a0612006c1c90ba20024449920707f21bb401291af035a072c42292d3140633841bb818f0692087c00687f5225e28f425c83ca801b00940d681cb108a280c0048893240e0fe40e486ed014646bc5ae978b001902860138019042900c638280310e7d018e47b85d902160712013c1c9004a072c4228a0319c2018c2e88009004e1abc2fb84b90142029e7288008814321145018ce10ba2) (ReplayFast.packedGroup 6 0x20843d28e01010102c67b280a70d722e4a040c24d0fce3e5407f91c080bb21145018d2d022e07240cd8a0b139e28046ba808512ea1acc7b287e70fda020427188ad030500e600f81c9004a11a408e805d005e01b43b8803903aa211403d8137010d01ee5018d2d0336282c4e78bc5171216ec17b8f652132238a01cc02500ba047400f84690072021c01ac02f108a280c696801f022e07240cd8a0b139e2804617808503aa009423486b31eca1fb4272803505be01ec70088e10e8a16e48438315169d00d635990950bb200d439f8ad7036500e60e4802f108a280c696819b1416273c5008c2f03aa04745e28b8900721acc17b8f6506422e6c19c80310c9e178405882df00ad04de0e48845140634b40cd8a0b139e28046ba80850d660bdc7b287e701021c04189837115ad02065d4812516a5017600f81c9004a1464017806d0ee2030409489f7108a07545018a01141633846968975010a02046ba89cf0336045c0708ba31726058c02e86b90bee017c24f97e8825304dc6a785070cb2369440f8e010bd903860cd86b305ee3d9419c90950fda038466d8a4a81c3017c2718995115a04a40c18b8e8103074c5cd4037869e341c1ad8ab8804b032c017821301c205740c38025014602040708e0d01c62e5c0788b0d077a00da040c081030f1ecc07040f18ba206ba070cbd7212e00bc5a38845140602145af80e1187e2d1c53388451406068c0e440e181c221145008d75014600940e4889b01e22eac2eb887901c7197417240e1968e2114501808516be028c533802501c230fc0d18bdd077a07dc0f587f91ef20d7c20f80e281c3028c012866101c1009606582370392007c0128bff014606ec4228b0d030e280c3f38ce124862e5c6af955c83771ecc0e4801f004a2ffc0518bd714ce2c444228a031402068c6ba8e9317561ee40ee4183833e0c4c0c18d5482e3068c5cd4025804a05660ae8158804b009406540638f9602f2012c23700c60f3400f81c9005e028c359802503aa21145018a0b1a5a273c0cd8f6505ee0ce484a87ed00be147c4ca890d025230fc0b881d882532114501897519c217449f683410bee04a40c4854082e3193c070c2e52ab900960e486b300c6007c01780a3023a11a45eb8a670642211401c8a031402282c61f8d2d185e35d44e7802503363d9417b833900620b945c488fb17564e9c05882df2422380489440b18d66214438180350e1e159c2724063803e072408e81d718aa18748d7801f039200bc35981d5108a06ec5018a01141634b44ba8085185e273c0cd82f72af22d6c01890950fda05c402f84e5132a176403185412422177c05880e083bb2e241538b9a83b3002caae41d7819602a4aae8c550d661dc400589f7042a0ad40428e81307e26ac4e48a191cca0cc462e40cb81961ecc03f41d399c206c40d140799a5a01a403c41d18d662e4a0a0c14116a22bf42e88c76837721146f68a03280e2d5a0d7c6b918ed01e603c8b388353087c0c041a781962e5c0af8b70834733841cf805a832f0c84129415f8d720582098cab91a0d01e6068808516a1010e0e480a3022a02ac06f806101d21b2c50c8a131afe25cc0df817b026202a40d280790a7a00544d2881501ae29dc02187e480eb37946858fc1126e057a021c0c7032e20540e4811502461e8481198a50a023ab423082ad1d26010c05a804b00e9008601091e080b3008402c413b804204ea0d0c02106a9067e01089da81270084049400380060d1a01bc003006d066e0108df68333000c1df419580420eea08dc0210235064e00183a8812f000c04b4079800601e2023c021008d00ee001803a831f00840cc4005800600120c3c003030d0636001986e83170084504418980421272019c0210065061601082f0830300846b14173800629020b8c0211ead05ae001828282cf000c46041638042151a0b0c02125d9057e001816a82b700848da415780422fa20a9c00329b905460019812829f000cbb1414b80425ce20a3c021214d051600182fc8287000cafb4141800656e209cc003293d04be01094b48253008495b412780424c0208bc021235104360108f9a820f008447441038042265a07bc0211d4503be010868481c3008434640df8006038206dc0031695035e00180d681ab000c58a40d180062e7a065c00317b503160018bc8817b000c5c640bb80062eba05bc00317a502b60018802814f008442f40a580062cc2051c06d0151028649d82d30fbd027e0018bd31eca2efa04cc021142901b60e4806d013e2efc04c881502f61e846a784e910622e9204fc06d0132027c422802100062f4c39a94ad102a06b40308a03140234b40428c2f10c22d643f38c75011e0be44a091d3007618ec223824d2f0a0df204fc163179d02665e6806d8f7e01b2047c003204611941df406d839201fc0478bc51df205ec5e28a6703923f643f88773102a052c0368baa811f000c0df81c900c205ec5ee8735102a62fc81183bf0f42447c04781c70a0209e41c48aa6811b1c6c462407f80062f92036c0b310890186030813900060084030806d022a02fc05580e101d21fa4361885f1432399405c81c9248602d450e89cf142625cc6bf87c1019e043c19081bf0aae0c1203ec89b032e0052036c0030042018405580e101d21fa405f80b903921ae442f8a191cca251c0df817b057a)))) (q (q (ReplayFast.packedGroup 6 0x31c5488deb1e32008405a401180160014060945f00063354324820b06ca18e400880fd009e0bec946400b800e02e41908005039203a406f800302920414030804301561fa43e1833d024e048c50c8a1f019a251c71188c31d660894012814d004e031c2eb8015020e205404781730ece0254005888f088e3f042368dcf0b0e0c240844027800e00940a6800301d202ac3e181230086018400285e119aa0234324871b04160be49fe863f02221e7c07e891a804b001c06f8003020a02e407480ab067a28644a38eb30f86048c3f4806106420724002943502f61dd40d280930d02041a009c005000e000c06b817f0029002e3a687490c35001e0d680050006072c051800700fe1f343e580a5017a00ac0cc8028800f000c0e5800b0026001c3e687cb19ea07242078005000634b403c820517322c7c0478b7a800f001c73540138016103c00280030396028c060801307320abc54787890642087c88a86ad0301004e009800303960092010c24d00f61e948c28ac90dd1004e00181cb0146002c20780050bc2008401380131a0e0c84b3284d515720f3c88a4021800a000c0e580a30182002c01083990f96517c5a78365010a112407e804f12a2389ca0540278006072c0518005018200dc1cc402599ea000c0e580a3000a0304005840f010a02643f3817d16b9008600181cb0069002e001800516ea1f343e58b1b16ca07f45a6808f16e5001600181c90426072c00280df021e04140a480e9015e0c8400580bf040a1ae40ca80671432287c0ab81810ed61db47118d7f1186034c06c81a10c0a245447b87b70f2a132c1be91c11ba611440e1810b09ea5b9a005c005001302bc07480a90f6a0e9406780e302de002c08a40058196008400182130392069c00280090043032c00181cb01460014109840f00420c8470684db1cb627ba010c213000a103c00181cb01462f5c190955d0f76136c596822f2d0a0582009c5e100261c6c09e40138006035c03a40098392084c3d9800782be2e6a002cbfd000700bc002800700fa001400a8007102a072400280df022a1acc0748009017e000c18a86ff023626ac4e48e41019e353c3d08135018d000e0e48005001202fc2e88007102a010c3b880df022a1acc07480b9021e05340018323010a1014c1f8971007228644a889ab1392018c10480d31cca0cc40638d4f019e425401885f70976009a004c0070392001406f81150d66010c07480c1019e16e40048315024a1bfc3f3816c8013001408a80e90086001c06080cf0b72072406f86b3017205341918085007225444e480cd2576031c7108009016a39043a286ff023e3c747ad40099cfe178406081c90c9e28c456e805709ba517c22f92fd032600f402881f31b05001e002801507b202a43b88005015e072407480b9021e037c23481150d66004c05f8025079a005401080c7037a38ac0038c7b0275001e0de80c7017e174406f81150d66043c17580090d8a31940039407061626ac4e48561036a126c0a383250561001e3f687ef00be25fc26380071fea305c0194021800a02bc07483a50392001400980bf0ba2037c08a86b301521dc405780e9017209b41908049016a01ac01080631b761db420a899d19c2132c1168c2f1392040448e8031212a07142984049800a009405780e9039a117432c804b00ca1d54716888f2136621c6c440258392001400980bf0ba2037c08a86b3015e03a405c814d026625c401c983f1426034c4ac83a5000a043c057876d0ed61944490860501be02e404289eb022a03a4136824f09960aec15b87912ce616cc22a4013800a0054054800501d2072406f81150d6602bc0408025018e38ac06780b90016048c00980b51d2638e40cb4013800a045401280e90392037c35980af018e38ac067800b08ba02e4009832100e203b47a8804907f206a2038c66509b644ac7b781931ef201c42ba90770f15002e06381c901be002c6af80b50fce501c9984025800a178405780e9004a43da040c0a90392001406f81150d6602bc05c814d010a25c44d5821f0102031c47d8a2b019d020600280df0392045435980b9029a00e406680a9015e03a413a81cc80f703b4073406d8f9e033a031c0d90d860ce40ad8a1910763994858405d8f9e048a01bc0c1055e00dc0a9813080730c8c202815a804b05bc0e64005800a0af401240359d922d7a00fc55730860c1a002c025003e036c062807f005e01b419087710392001405d88450bae280c5008a0b020633846ba89cf066200e2002c1c9004a00bc036801f01b601fc062803501aa00145018ce1248600e606880c100c500d6012801f00fe018c03f85570f9a029200fc0250392007c01c802f00da1dc4040884503aa00d403d805d010d00d600f802f00720094040884514060214696806d039200d45ab8b0901e22e4c2f080e11a0e1f9c0968ab9021a029c2bb83f90d5a0a2c0ce8118806b00bc01c8025003e02044228a0b139e280c0428d2d19c2075403681c91eca1f9c061814108ba48740b8803524862e6440a80a0818707247b287e70d66178407095210e62205471087df10821bfc10d80c31eb6384432340e18bc207246838ae7024a03ac26a8dbd03820a2a040c02f00da07240608845140628045058ce11a5a25d40428c2f1aea273c0588081028a038458480f1172502060608d4f0a0e) (ReplayFast.packedGroup 6 0x16e1b4800280b30ccc0014005800a037202bc4250005015620d800280a7090400140478472000a022c23f0005010e118800280730ec40014033876e000a017c003000e09fc78840258f762e5a00bccf7014d00464228d2f0315001e00180010666106c1d9800723d627843cd836900de03940e48d1b08ba05e460e81ed0591001e01781be800300040038089000e0004b048003000e004470c800104de1f2c1ca8b648023000401480078002001c8038003000e005c1cc40078022001c0124011802200bc001823f007e55745fc8787013a325c0b585812cca4fbc03994bd0632118453d40118006009455a80111b460002012c001004a00be001803f02f500a613787bf2155009678094f2800f076c0014001800e000405e87cb00fd00060008025000e009c0144025800e01fc3df80b6800f00cc01c8007039200bc4228a031a5a014c01280a6805f00cc01c8007000200bc1cc80031a722fe455a814f0b021354027807324aa04fc16d83d2805f00e400380430732000c5fc823f1452135407a802e8087000c01c8007008900be92a802e8067011c0218039000e00044228a031a5a072439a803300a7000c022c7e7008901460018f79085e09ec0ed404980ee000a023c007008621145018d2d008e1f9c05396630f96050a023c003000e00e4022cd390731010e0018007007200040458398806b1f9c01a4039800e05ea00cc6b903a1001e0008007003203040e481cf004f000c0e4881504963e7c3d187a104e6141428082208033001c0e48039037e000c0218027000e0ae400c4043836e0002013c1c9000e009c01cc845140634b40a586b9048d009e000803d037d00664f48a031a5a3c7c09740078006001c00080c1042e005c1c181c9108a280c5008ce11a5a35d400c80270067254c05340278006072400687e702a22ea43c384b90472011c81a885d09d217dc08940198006085c06081c90a0e02443d290d50fce0112003c0030002005c00381c9108a280c696803300321cd40134019908a28046ba801f003200e2019c1c90a0e00cc0218fd9008b0af400f404383921cd440a863b054a007a019c507039210fca278fd90b9e007a003c007037d006601987e90031001e00082bd0002001c01ec003102a1e847568501057d00be929810c804b059c35c91b2803f007c42240079fb2072402a88448003032caae81c9000e0094054800117ea1ae467b80031cd2029a000c001000e0724017815d025500ae670801308ee2e6a012c003015238640ac400180020f647998003015200945eb87bb03b62cb2013c9530315001eaae80a90002038c0ae800301523f3c5eb40018196000c00080a918aa001c4228a031a5a06143f38d39000200aa010cd390005001e010955c800355740548027039200f44228a03141633846968975189202c4000800717822f145ab8b091726299446a87ed0ba22b4c02d8dad0a3a0bfc1948058800f34b467085190ee211a40e486b319920b140038a7300861fb428e897b0f6633845cb83290ba217dc0c484c6808733845cd85d104d217da01ec237004302a44228a030006072435980271a5a25d47b28cc90fce0b1454283c9108a28045058c2f1aea31244e78021000229cc01c87ed212a139401e85d70e0223340cf80b301de56c4250876d115d00f622a82ce807316ec5d58e871621009e0128031212e009a01bc00309b603cc332917d0c3603b454491c506690096012955c806b17446434007947e2d7c5a88163000d00c6018955c8067014c5e2403180063864054402f95f22c7c58c8b1b0d724ffc4cf402b8392009c42287bb14062c9458c8b1b1a5a3ac2013c1c919ee025a012c017000500861408b56803f280c69680b0802706c4525401180060ec411f8c4501ea3de4022400b8006197416c4007800a01a40dc805a800b0cfc001c02f000e03a406f80030292041405c810f03920c8400883cd002602fc2e880690d72019c50c8a13143e055c0c08e2312e6230c06c80d300421ccc00280c725be002c091830f08e6079c4888915115a1ca40c7400b800e037c0e48013017e000c0a480b9064200140ca80c700d2286473286b904da002c24f8e0e8017001c05c832101be000c0a481c9002602fc35c8181000a0654104810500d2286471180c725be0084399815701a6036450f88c300ce002c3b8810f0c0a17ac489891d03ce374c11640058042001c00980bf0172000c06f810503921ae40ab80d9016a03340a48069143e230c008800b01d2001438d81290caa600c00f812301f60144187915302a90086001800701be05240e48013017e01a450e89cf143235fc732800b0ee202e419081150042031c19881948043001c08a800301ae004c05f80b901be04140e486b902ae036405a801101d2052400281291ab2033c7e093931399004e002800b000e03a406080cf00ba001c009811500160014060801101720c8406f8003029203ac15787e7151e049ca74910a8027001c00580050182033c00881c901d2000c08280b901be1acc2dc833702ae287406689cf1d824aec05a80c70bc2193c51884d52a8500460058771000e00140e480e90006041405c80df0f1e0534042844912a225a48368011017e1ae44b889fd05ce4232008c0050016001c0a68003020a02e406f808512d203a4224906d0246254406080130022)) (q (ReplayFast.packedGroup 5 0x6e01c8022801b00640008059011e408c02a8f990629002e0bd801900020724002800f001a3f6405689e9140634b409780a71eca0fe4356802d0016006c021825f012a307cafc806f070228d4039402d82ee027a015c06b099e000e015814f000500ae000804500320084032858100e2016404e8233010d0096000804500320084032858100e20014060804f016d008e0008055000a0164031805b01f202e200cc0cb02b207240548005000201640338045003208542e886b900462864034808907f2009200cd55d01520004033801907c10096943805c8047001468e4019803202a200bc81500b20f4401d401380b22104076804700261fdc00b8f78803f426c03c40198002001402c807d00ae0184059401780c201c2007c1c900b2004c40a8909031a38b404284650739003602c80991211001e22c82a9012500160008059000a01fc00e87cd00ee0292002c007023a000402c800d03920064002800f00ee47545018d2d0056029c3e68516801f001400c81c9000e091c01486b9002d001600c81c9001a0014003811d000201643f3800f00ee05d43c2878723aa0e6413084b909b2133c0298047140601ac03d8073005607d40b487cd03560ed458f400f801e001c00081bf02f6023c09c4019800a000402c808b005e06fa009c059102a4d6c484400f801e02a2006c00100b20034009807702520e62009c00d001f55740508158801b06fc00780a8800b001c0008059004a072400f8031004a0724016800d003e00640118007023a1f9c010960923aa280c6708d2d12ea00ac00983390fda1fbc0028049173100b600f81c9004a001c0008059005a00c60588a1902ea2812016c023003e1f9c01083c70731007e0e48025000e00b4014801e805b008c00380d7134a04e2012c025005e06fc012c00700020164019809d011a05ea011c007023a008c01681c900320034018960923aa007c5018ce11a5a25d4015801306721fb43f7914d004a001608e8c470322017c28e899511de0bfc002402d805a02a4017c037073100b604b802e8047001c06b811d000200b401881c92c1201d45cc8bc327da21140118a031e6611da016c0a9012e00dcc174003805a000a05cc3c5000502de09f800281670f4c00140a3857e000a050ce19000502769c6800281330ba40014097956a000a04ac1210005024e60e800281230cd4001408d84fe000a045c92d0005021e1b18002810b0e1400140819a36000a03eca29000501ee0728002807f00fc00140799a56000a03bd2ff000501c6a7b800280df4ee4001406ba462000a033cf49000501965fc800280c735ec001406181ea000a02ec36d0005) (q (ReplayFast.packedGroup 4 0x1e004800b001e004c0248f7900b221040e48003000e004404083150726059478d400f80120004006800b0006048c013806c801706fc001c009102a000c010806528be3e7c3d08ead00a200ec2558e11011e028c26f4003800600340008009039202ac005800f017e174435c801500020024005800f017e02ac00d808e8017000c006800101560724005814d003202fc2e886b9014e286471180150012000440a8d4f204626943d180c7049a006c082819901ae37ac78c81c7016a0e1c02582c280370024000800d000620546a780c703920f6401f811514ba02d200cc009007a05ea00ac0f7019d002e006800300021f9c3f4802101550026000800d015e0e9400180010152002405f802100ca1f9c25c81c90d72002a004c0010011004602a845d1ea2007a006c00101d1002e8c98e651432029a002c0010029000e06f800180020014001807f003a1f343e580a5017a00840228065004a1604015807080070014001800b0022003414288451406338469681c90d7200d4053400d80060e64006800b000a013400c800100b201544208081057a026c07c80910191004600680030ead0036005800300820062005c1bf000700140008059001601140108065004a21042c084af00d6000c038400b839205ec00582470d72003400d80290021) (ReplayFast.packedGroup 0 0x50012000400680030246003c40a8007002e118c232808300d9))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  intro h27 h44 h52 h53 h58 h59 h64 h91 h113 h120 h122 h123 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z3858,Z791,Z791⟩,Z1486,Z2145⟩,⟨⟨(R u71 Z301 71),(R u127 Z3246 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z3947,Z985,Z985⟩,Z1623,Z2283⟩,⟨⟨(R u27 Z477 27),Z3434,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1158,Z4020,Z1158,Z1158⟩,Z1775,Z2383⟩,⟨⟨Z633,Z3642,Z633,Z633⟩,⟨(R (R u27 Z1346 27) u59 59),Z4105,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u70 Z1950 70),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u127 Z2850 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3881,Z847,Z847⟩,Z1511,Z2185⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3306,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3965,Z1037,Z1037⟩,(R u1 Z1653 1),Z2317⟩,⟨⟨Z533,Z3495,Z533,Z533⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4038,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1826,(R u127 Z2418 127)⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,Z4123,Z1388,Z1388⟩,(R u71 Z1999 71),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z889,Z3912,Z889,Z889⟩,Z1531,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3337,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3983,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2340⟩,⟨⟨Z567,Z3547,Z567,Z567⟩,⟨Z1275,Z4056,Z1275,Z1275⟩,(R (R Z1875 u5 5) u53 53),(R Z2459 u64 64)⟩,⟨⟨Z709,Z3752,Z709,Z709⟩,⟨Z1420,Z4141,Z1420,Z1420⟩,Z2042,(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3180 u58 58) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3928,Z931,Z931⟩,(R u127 Z1570 127),Z2262⟩,⟨⟨Z446,Z3385,Z446,Z446⟩,⟨(R u7 Z1113 7),Z4001,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1742,Z2363⟩,⟨⟨(R Z602 u5 5),Z3602,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4087,Z1307,Z1307⟩,(R u6 Z1912 6),Z2486⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,⟨Z1459,(R Z4160 u53 53),Z1459,Z1459⟩,(R u121 Z2093 121),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2803 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3862,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2152⟩,⟨⟨(R u71 Z309 71),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z999 u116 116),Z3953,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1633,Z2299⟩,⟨⟨(R u27 Z493 27),Z3443,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1172,Z4024,Z1172,Z1172⟩,Z1783,Z2389⟩,⟨⟨(R u6 Z642 6),Z3651,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1376 27),(R Z4109 u120 120),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1962 7),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u52 Z2871 52),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z3898,Z860,Z860⟩,Z1516,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,(R Z3969 u53 53),Z1045,Z1045⟩,Z1661,(R Z2327 u125 125)⟩,⟨⟨(R Z553 u44 44),Z3503,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4042,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1832,(R u127 Z2422 127)⟩,⟨⟨(R u70 Z679 70),Z3716,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1392,(R Z4127 u53 53),Z1392,Z1392⟩,(R u71 Z2004 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z164,(R (R (R Z3099 u116 116) u122 122) u123 123),Z164,Z164⟩,⟨Z896,Z3916,Z896,Z896⟩,(R u27 Z1535 27),Z2250⟩,⟨⟨(R u65 Z412 65),Z3352,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z3989,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1718,Z2345⟩,⟨⟨Z571,Z3568,Z571,Z571⟩,⟨(R Z1291 u58 58),Z4060,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,Z2464⟩,⟨⟨(R u71 Z721 71),Z3759,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1424 u91 91),Z4145,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R Z2061 u120 120),(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3184 u58 58) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z949 u91 91),(R Z3932 u120 120),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1587,Z2266⟩,⟨⟨Z453,Z3410,Z453,Z453⟩,⟨(R u7 Z1124 7),(R Z4005 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,Z2368⟩,⟨⟨Z612,Z3615,Z612,Z612⟩,⟨(R Z1318 u122 122),Z4092,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1923 6),(R u57 Z2497 57)⟩,⟨⟨Z763,Z3823,Z763,Z763⟩,Z1466,(R u121 Z2102 121),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2812,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,Z2161⟩,⟨⟨(R u71 Z313 71),(R u127 Z3291 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1003 u116 116),Z3957,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1637,Z2303⟩,⟨⟨Z507,Z3469,Z507,Z507⟩,⟨Z1184,(R Z4028 u120 120),Z1184,Z1184⟩,Z1794,Z2409⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1380 27),Z4114,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1973 7),(R u52 Z2595 52)⟩⟩,⟨⟨⟨Z88,(R u57 Z2923 57),Z88,Z88⟩,⟨Z873,Z3902,Z873,Z873⟩,Z1520,Z2197⟩,⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z3973,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2331⟩,⟨⟨Z557,Z3517,Z557,Z557⟩,⟨(R u57 Z1235 57),Z4046,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1846 u116 116),Z2430⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1412,Z4132,Z1412,Z1412⟩,Z2016,(R u52 Z2651 52)⟩⟩,⟨⟨⟨Z190,(R (R Z3103 u116 116) u123 123),Z190,Z190⟩,⟨(R u27 Z903 27),Z3920,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1540 27),Z2254⟩,⟨⟨Z425,Z3372,Z425,Z425⟩,⟨(R u70 Z1095 70),Z3993,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,Z2354⟩,⟨⟨Z577,Z3574,Z577,Z577⟩,⟨(R Z1295 u58 58),Z4079,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,Z2470⟩,⟨⟨(R u71 Z729 71),Z3763,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1434,Z4150,Z1434,Z1434⟩,(R u57 Z2070 57),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3204,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z3936,Z954,Z954⟩,(R Z1612 u64 64),Z2270⟩,⟨⟨Z460,Z3417,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4009,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1757,Z2374⟩,⟨⟨Z619,Z3619,Z619,Z619⟩,⟨(R u27 Z1328 27),Z4096,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1935 70),Z2541⟩,⟨⟨Z775,Z3830,Z775,Z775⟩,(R Z1477 u125 125),(R u121 Z2109 121),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z832 65),Z3876,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1502,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u127 Z3297 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3961,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1644 1),Z2309⟩,⟨⟨(R Z525 u91 91),Z3473,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1200,Z4034,Z1200,Z1200⟩,Z1799,Z2413⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1384 27),(R Z4118 u53 53),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1991 71),Z2610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,Z3906,Z880,Z880⟩,Z1526,Z2209⟩,⟨⟨(R u65 Z396 65),Z3328,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z3979,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2335⟩,⟨⟨Z562,Z3524,Z562,Z562⟩,⟨(R u121 Z1260 121),Z4052,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1850 u116 116),Z2444⟩,⟨⟨(R u7 Z700 7),Z3737,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1416,(R Z4136 u120 120),Z1416,Z1416⟩,Z2028,(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3124 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z916 27),Z3924,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1562,Z2258⟩,⟨⟨Z437,Z3378,Z437,Z437⟩,⟨(R u70 Z1102 70),Z3997,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,Z2359⟩,⟨⟨Z590,Z3589,Z590,Z590⟩,⟨Z1300,Z4083,Z1300,Z1300⟩,(R Z1902 u69 69),Z2482⟩,⟨⟨Z739,Z3778,Z739,Z739⟩,⟨Z1453,Z4155,Z1453,Z1453⟩,(R u57 Z2078 57),Z2736⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3208 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z972,Z3943,Z972,Z972⟩,Z1617,Z2274⟩,⟨⟨Z469,Z3425,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4015,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,Z2379⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1339 27),Z4100,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1944 70),Z2548⟩,⟨⟨Z786,Z3839,Z786,Z786⟩,Z1481,(R (R Z2140 u44 44) u58 58),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2800 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3859,Z792,Z792⟩,Z1487,Z2147⟩,⟨⟨(R u71 Z302 71),(R u127 Z3247 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z3948,Z989,Z989⟩,Z1626,Z2289⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨Z1163,Z4021,Z1163,Z1163⟩,Z1777,Z2384⟩,⟨⟨(R u6 Z635 6),Z3644,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4106,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1951 70),Z2586⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2855 u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z850,Z3895,Z850,Z850⟩,Z1512,Z2188⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3309,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3966,Z1039,Z1039⟩,(R u1 Z1655 1),(R Z2323 u125 125)⟩,⟨⟨(R Z550 u44 44),Z3498,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1223 57),Z4039,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1827,Z2419⟩,⟨⟨(R u70 Z674 70),Z3712,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1389,Z4124,Z1389,Z1389⟩,(R u71 Z2000 71),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨Z141,Z3052,Z141,Z141⟩,⟨Z892,Z3913,Z892,Z892⟩,Z1532,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3339,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z3984,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,Z2341⟩,⟨⟨Z568,Z3563,Z568,Z568⟩,⟨Z1277,Z4057,Z1277,Z1277⟩,Z1880,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1421,(R Z4142 u53 53),Z1421,Z1421⟩,Z2048,(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3181 u58 58) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,(R Z3929 u53 53),Z937,Z937⟩,(R u127 Z1575 127),Z2263⟩,⟨⟨Z448,Z3386,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4002,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1743,Z2365⟩,⟨⟨(R Z604 u5 5),Z3609,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1309,Z4088,Z1309,Z1309⟩,(R u6 Z1918 6),Z2487⟩,⟨⟨Z758,Z3794,Z758,Z758⟩,⟨Z1460,(R Z4162 u120 120),Z1460,Z1460⟩,(R u121 Z2096 121),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2804,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3863,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,Z2154⟩,⟨⟨(R u71 Z310 71),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1000 u116 116),Z3954,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1634,Z2300⟩,⟨⟨Z496,Z3445,Z496,Z496⟩,⟨Z1174,Z4025,Z1174,Z1174⟩,Z1784,Z2393⟩,⟨⟨(R u6 Z644 6),Z3653,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1377 27),Z4110,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1965 7),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u52 Z2872 52),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z3899,Z863,Z863⟩,Z1517,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,(R Z3970 u53 53),Z1048,Z1048⟩,(R u65 Z1670 65),(R Z2328 u125 125)⟩,⟨⟨Z554,Z3505,Z554,Z554⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4043 u53 53),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1834,(R u127 Z2424 127)⟩,⟨⟨Z682,Z3718,Z682,Z682⟩,⟨Z1393,(R Z4128 u120 120),Z1393,Z1393⟩,Z2005,(R u52 Z2648 52)⟩⟩,⟨⟨⟨Z187,(R (R (R Z3100 u116 116) u122 122) u123 123),Z187,Z187⟩,⟨Z897,Z3917,Z897,Z897⟩,Z1536,Z2251⟩,⟨⟨Z417,Z3353,Z417,Z417⟩,⟨(R u70 Z1089 70),Z3990,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,Z2346⟩,⟨⟨Z574,Z3569,Z574,Z574⟩,⟨(R Z1292 u58 58),Z4061,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,Z2465⟩,⟨⟨(R u71 Z723 71),Z3760,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1426 u91 91),Z4147,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R Z2062 u120 120),(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3198,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z950 u91 91),Z3933,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1590,Z2267⟩,⟨⟨Z454,Z3412,Z454,Z454⟩,⟨(R u7 Z1127 7),(R Z4006 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1748,Z2369⟩,⟨⟨Z613,Z3616,Z613,Z613⟩,⟨(R Z1319 u122 122),Z4093,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1924 6),(R u57 Z2502 57)⟩,⟨⟨Z768,Z3827,Z768,Z768⟩,Z1468,(R u121 Z2104 121),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),Z3873,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R Z2164 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u127 Z3293 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3958,Z1004,Z1004⟩,Z1638,Z2304⟩,⟨⟨Z513,Z3470,Z513,Z513⟩,⟨Z1186,Z4029,Z1186,Z1186⟩,Z1795,Z2410⟩,⟨⟨(R u6 Z651 6),Z3666,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1381 27),Z4115,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1976 7),(R u52 Z2597 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z3903,Z875,Z875⟩,Z1522,Z2198⟩,⟨⟨(R u1 Z382 1),Z3324,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z3974,Z1057,Z1057⟩,(R u65 Z1681 65),Z2332⟩,⟨⟨Z558,Z3519,Z558,Z558⟩,⟨(R u121 Z1249 121),Z4049,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1847,Z2435⟩,⟨⟨(R u7 Z694 7),Z3724,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,Z4133,Z1413,Z1413⟩,Z2019,(R u52 Z2652 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3104 u116 116) u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z907 27),Z3921,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1545 27),Z2255⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨(R u70 Z1097 70),Z3994,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,Z2356⟩,⟨⟨Z578,Z3575,Z578,Z578⟩,⟨Z1296,Z4080,Z1296,Z1296⟩,Z1895,Z2473⟩,⟨⟨(R u71 Z730 71),Z3764,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1449,Z4151,Z1449,Z1449⟩,(R u57 Z2072 57),(R u52 Z2671 52)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u52 Z955 52),Z3940,(R u52 Z955 52),(R u52 Z955 52)⟩,(R Z1613 u64 64),Z2271⟩,⟨⟨Z463,Z3420,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4010,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2376⟩,⟨⟨Z622,Z3620,Z622,Z622⟩,⟨(R u27 Z1330 27),(R Z4097 u53 53),(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1938 70),(R u52 Z2542 52)⟩,⟨⟨Z777,Z3833,Z777,Z777⟩,(R Z1478 u125 125),Z2112,(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u127 Z2846 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z835 65),Z3877,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1508,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u127 Z3300 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,(R u1 Z1647 1),Z2311⟩,⟨⟨(R Z526 u91 91),Z3475,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1212 u120 120),Z4035,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1800,(R u127 Z2414 127)⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1385 27),(R Z4119 u120 120),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1993 71),Z2613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z3907,Z882,Z882⟩,Z1528,Z2211⟩,⟨⟨(R u65 Z399 65),Z3331,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3980,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2336⟩,⟨⟨Z563,Z3528,Z563,Z563⟩,⟨(R u121 Z1261 121),Z4053,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1851 u116 116),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3741,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1417,Z4137,Z1417,Z1417⟩,Z2034,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3158,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z921,Z3925,Z921,Z921⟩,Z1563,Z2259⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨(R u70 Z1103 70),Z3998,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,Z2360⟩,⟨⟨Z596,Z3591,Z596,Z596⟩,⟨Z1301,Z4084,Z1301,Z1301⟩,(R Z1904 u69 69),Z2483⟩,⟨⟨Z745,Z3780,Z745,Z745⟩,⟨Z1455,Z4156,Z1455,Z1455⟩,(R u57 Z2080 57),Z2742⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3209 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3944,Z978,Z978⟩,Z1619,Z2275⟩,⟨⟨Z471,Z3427,Z471,Z471⟩,⟨(R u71 Z1153 71),Z4016,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1772,Z2380⟩,⟨⟨(R Z630 u69 69),Z3635,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1343 27),Z4102,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u70 Z1946 70),Z2551⟩,⟨⟨Z787,Z3840,Z787,Z787⟩,Z1482,(R (R Z2141 u44 44) u58 58),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2801 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2148⟩,⟨⟨(R u71 Z303 71),(R u127 Z3257 127),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z991,Z3951,Z991,Z991⟩,Z1628,Z2297⟩,⟨⟨(R u27 Z484 27),Z3439,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1167,Z4022,Z1167,Z1167⟩,Z1778,Z2386⟩,⟨⟨(R u6 Z638 6),Z3645,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4107,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z1952,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3896,Z854,Z854⟩,Z1513,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3316 u120 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3967,Z1041,Z1041⟩,(R u1 Z1656 1),(R Z2325 u125 125)⟩,⟨⟨(R Z551 u44 44),Z3500,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1225 57),Z4040,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1829,(R u127 Z2420 127)⟩,⟨⟨(R u70 Z676 70),Z3713,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,Z4125,Z1390,Z1390⟩,(R u71 Z2002 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z161,Z161⟩,⟨Z894,Z3914,Z894,Z894⟩,Z1533,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z409 65),Z3341,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1077 6),Z3987,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,Z2342⟩,⟨⟨Z569,Z3564,Z569,Z569⟩,⟨Z1281,(R Z4058 u53 53),Z1281,Z1281⟩,Z1881,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1422 u91 91),(R Z4143 u120 120),(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2059,(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3182 u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z945 u91 91),(R Z3930 u53 53),(R Z945 u91 91),(R Z945 u91 91)⟩,(R u127 Z1576 127),Z2264⟩,⟨⟨Z450,Z3388,Z450,Z450⟩,⟨(R u7 Z1118 7),Z4003,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,Z2366⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,⟨Z1312,Z4090,Z1312,Z1312⟩,(R u6 Z1920 6),(R u57 Z2490 57)⟩,⟨⟨Z760,Z3816,Z760,Z760⟩,⟨Z1462,(R Z4163 u120 120),Z1462,Z1462⟩,(R u121 Z2098 121),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2805 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z808 1),Z3864,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,Z2156⟩,⟨⟨(R u71 Z311 71),(R u127 (R Z3261 u125 125) 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1001 u116 116),Z3955,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1635,Z2301⟩,⟨⟨Z501,Z3446,Z501,Z501⟩,⟨Z1178,Z4026,Z1178,Z1178⟩,Z1786,Z2395⟩,⟨⟨(R u6 Z647 6),Z3656,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1378 27),Z4111,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1967 7),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u52 Z2878 52),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3900,Z868,Z868⟩,Z1518,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),(R Z3971 u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2329⟩,⟨⟨Z555,Z3508,Z555,Z555⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4044 u120 120),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1836,(R u127 Z2425 127)⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,⟨Z1394,Z4129,Z1394,Z1394⟩,Z2011,(R u52 Z2649 52)⟩⟩,⟨⟨⟨Z188,(R (R Z3101 u122 122) u123 123),Z188,Z188⟩,⟨Z898,Z3918,Z898,Z898⟩,Z1537,Z2252⟩,⟨⟨Z421,Z3355,Z421,Z421⟩,⟨(R u70 Z1091 70),Z3991,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,Z2348⟩,⟨⟨Z575,Z3570,Z575,Z575⟩,⟨(R Z1293 u58 58),Z4077,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,Z2467⟩,⟨⟨(R u71 Z726 71),Z3761,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1428,(R Z4148 u53 53),Z1428,Z1428⟩,Z2064,(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3199,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3934,Z951,Z951⟩,(R Z1609 u64 64),Z2268⟩,⟨⟨Z457,Z3413,Z457,Z457⟩,⟨(R u71 Z1139 71),(R Z4007 u120 120),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,Z2371⟩,⟨⟨Z616,Z3617,Z616,Z616⟩,⟨(R Z1320 u122 122),Z4094,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1925 6),(R u57 Z2503 57)⟩,⟨⟨Z771,Z3828,Z771,Z771⟩,Z1471,(R u121 Z2106 121),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z2843 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z826 65),Z3874,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,(R Z2166 u122 122)⟩,⟨⟨Z315,(R u127 Z3294 127),Z315,Z315⟩,⟨Z1005,Z3959,Z1005,Z1005⟩,Z1639,Z2306⟩,⟨⟨(R Z521 u91 91),Z3471,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1191,Z4030,Z1191,Z1191⟩,Z1797,(R u127 Z2411 127)⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1382 27),Z4116,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1978 7),(R u52 Z2598 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2925 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z3904,Z876,Z876⟩,Z1523,Z2201⟩,⟨⟨(R u1 Z385 1),Z3325,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z3975,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2333⟩,⟨⟨Z559,Z3521,Z559,Z559⟩,⟨(R u121 Z1251 121),Z4050,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1848 u116 116),Z2437⟩,⟨⟨(R u7 Z695 7),Z3733,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1414,Z4134,Z1414,Z1414⟩,Z2022,(R u52 Z2653 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3111 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z909 27),Z3922,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u27 Z1546 27),Z2256⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨(R u70 Z1099 70),Z3995,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,Z2357⟩,⟨⟨Z579,Z3578,Z579,Z579⟩,⟨Z1297,Z4081,Z1297,Z1297⟩,(R Z1900 u69 69),Z2477⟩,⟨⟨(R u71 Z732 71),Z3773,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1450,(R Z4153 u53 53),Z1450,Z1450⟩,(R u57 Z2074 57),Z2729⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3206 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z957,Z3941,Z957,Z957⟩,Z1614,Z2272⟩,⟨⟨Z466,Z3422,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4011,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2377⟩,⟨⟨Z625,Z3623,Z625,Z625⟩,⟨(R u27 Z1334 27),(R Z4098 u120 120),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1940 70),(R u52 Z2545 52)⟩,⟨⟨Z778,Z3835,Z778,Z778⟩,(R Z1479 u125 125),Z2117,Z2784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u127 Z2847 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z840 u113 113),Z3878,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1509,Z2170⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3302,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3963,Z1034,Z1034⟩,(R u1 Z1649 1),Z2313⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,⟨(R Z1213 u120 120),Z4036,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1803,Z2415⟩,⟨⟨(R u70 Z668 70),Z3707,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,Z4120,Z1386,Z1386⟩,(R u71 Z1994 71),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z3908,Z884,Z884⟩,Z1529,Z2214⟩,⟨⟨(R u65 Z402 65),Z3333,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z3981,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,Z2337⟩,⟨⟨Z564,Z3531,Z564,Z564⟩,⟨(R Z1263 u91 91),Z4054,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1852,(R Z2457 u44 44)⟩,⟨⟨(R u7 Z704 7),Z3746,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1418,Z4138,Z1418,Z1418⟩,Z2038,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z3926,Z925,Z925⟩,(R u127 Z1564 127),Z2260⟩,⟨⟨Z442,Z3382,Z442,Z442⟩,⟨Z1105,Z3999,Z1105,Z1105⟩,Z1736,Z2361⟩,⟨⟨Z599,Z3593,Z599,Z599⟩,⟨Z1303,(R Z4085 u53 53),Z1303,Z1303⟩,Z1905,Z2484⟩,⟨⟨Z749,Z3783,Z749,Z749⟩,⟨Z1456,(R (R Z4158 u53 53) u120 120),Z1456,Z1456⟩,(R u57 Z2081 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3210 u122 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z979,Z3945,Z979,Z979⟩,Z1620,Z2276⟩,⟨⟨Z472,Z3432,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4018,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2381⟩,⟨⟨(R Z631 u69 69),Z3637,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4103,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1947 70),(R u52 Z2554 52)⟩,⟨⟨Z789,Z3841,Z789,Z789⟩,Z1483,(R Z2142 u58 58),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2802 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2150⟩,⟨⟨(R u71 Z308 71),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3952,Z998,Z998⟩,Z1629,Z2298⟩,⟨⟨(R u27 Z490 27),Z3441,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1168,Z4023,Z1168,Z1168⟩,Z1780,Z2387⟩,⟨⟨(R u6 Z641 6),Z3647,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,(R Z4108 u53 53),Z1375,Z1375⟩,Z1958,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2869,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3897,Z856,Z856⟩,Z1514,(R Z2192 u44 44)⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨Z1043,Z3968,Z1043,Z1043⟩,(R u1 Z1659 1),(R Z2326 u125 125)⟩,⟨⟨(R Z552 u44 44),Z3501,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1226 57),Z4041,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1830,Z2421⟩,⟨⟨(R u70 Z677 70),Z3715,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,Z4126,Z1391,Z1391⟩,(R u71 Z2003 71),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨Z162,Z3097,Z162,Z162⟩,⟨Z895,Z3915,Z895,Z895⟩,Z1534,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3351,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,Z3988,Z1079,Z1079⟩,Z1716,Z2343⟩,⟨⟨Z570,Z3566,Z570,Z570⟩,⟨Z1283,(R Z4059 u120 120),Z1283,Z1283⟩,Z1883,Z2462⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1423 u91 91),Z4144,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R Z2060 u120 120),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3183 u58 58),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u91 91),(R Z3931 u120 120),(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1581 u91 91),Z2265⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4004,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1745,Z2367⟩,⟨⟨Z610,Z3614,Z610,Z610⟩,⟨(R Z1317 u122 122),Z4091,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1921 6),(R u57 Z2496 57)⟩,⟨⟨Z761,Z3817,Z761,Z761⟩,⟨Z1465,Z4165,Z1465,Z1465⟩,(R u121 Z2100 121),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),Z3866,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,Z2158⟩,⟨⟨(R u71 Z312 71),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1002 u116 116),Z3956,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1636,Z2302⟩,⟨⟨Z504,Z3462,Z504,Z504⟩,⟨Z1181,(R Z4027 u53 53),Z1181,Z1181⟩,Z1789,(R Z2406 u63 63)⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1379 27),Z4113,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1971 7),Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2883 u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z872,Z3901,Z872,Z872⟩,Z1519,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),(R Z3972 u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1675 65),Z2330⟩,⟨⟨Z556,Z3509,Z556,Z556⟩,⟨(R u57 Z1234 57),Z4045,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1840,(R u127 Z2427 127)⟩,⟨⟨(R u7 Z688 7),Z3721,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1395,Z4130,Z1395,Z1395⟩,Z2013,(R u52 Z2650 52)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3102 u116 116) u122 122) u123 123),Z189,Z189⟩,⟨(R u27 Z900 27),Z3919,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1539 27),Z2253⟩,⟨⟨Z424,Z3359,Z424,Z424⟩,⟨(R u70 Z1093 70),Z3992,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,Z2351⟩,⟨⟨Z576,Z3572,Z576,Z576⟩,⟨(R Z1294 u58 58),Z4078,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,Z2469⟩,⟨⟨(R u71 Z727 71),Z3762,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1431,(R Z4149 u120 120),Z1431,Z1431⟩,(R u57 Z2067 57),(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3200,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3935,Z952,Z952⟩,(R Z1610 u64 64),Z2269⟩,⟨⟨Z459,Z3415,Z459,Z459⟩,⟨(R u71 Z1142 71),(R Z4008 u120 120),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1754,Z2372⟩,⟨⟨Z618,Z3618,Z618,Z618⟩,⟨(R Z1321 u122 122),Z4095,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1926,(R Z2511 u53 53)⟩,⟨⟨Z772,Z3829,Z772,Z772⟩,(R Z1476 u125 125),(R u121 Z2107 121),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2844,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R Z2167 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u127 Z3296 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1006,Z3960,Z1006,Z1006⟩,Z1640,Z2307⟩,⟨⟨(R Z524 u91 91),Z3472,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1194,Z4032,Z1194,Z1194⟩,Z1798,Z2412⟩,⟨⟨(R u70 Z661 70),Z3672,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1383 27),Z4117,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1988 71),(R u52 Z2604 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z3905,Z878,Z878⟩,Z1525,Z2207⟩,⟨⟨Z391,Z3327,Z391,Z391⟩,⟨(R u6 Z1063 6),Z3976,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1687 u113 113),Z2334⟩,⟨⟨Z560,Z3522,Z560,Z560⟩,⟨(R u121 Z1252 121),Z4051,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1849 u116 116),Z2439⟩,⟨⟨(R u7 Z697 7),Z3735,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,(R Z4135 u53 53),Z1415,Z1415⟩,Z2025,(R u52 Z2654 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3112 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z913 27),Z3923,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1558 u63 63),Z2257⟩,⟨⟨Z434,Z3376,Z434,Z434⟩,⟨(R u70 Z1100 70),Z3996,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,Z2358⟩,⟨⟨Z580,Z3579,Z580,Z580⟩,⟨Z1298,Z4082,Z1298,Z1298⟩,(R Z1901 u69 69),Z2480⟩,⟨⟨Z735,Z3774,Z735,Z735⟩,⟨Z1451,(R Z4154 u120 120),Z1451,Z1451⟩,(R u57 Z2076 57),Z2730⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3207 u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u52 Z958 52),Z3942,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1616,Z2273⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4012,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,Z2378⟩,⟨⟨(R Z627 u69 69),Z3632,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1336 27),Z4099,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1941 70),Z2547⟩,⟨⟨Z784,Z3837,Z784,Z784⟩,(R Z1480 u125 125),(R (R Z2138 u44 44) u58 58),Z2785⟩⟩⟩,⟨⟨⟨⟨Z35,(R u127 Z2849 127),Z35,Z35⟩,⟨Z845,Z3879,Z845,Z845⟩,Z1510,Z2181⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3303,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3964,Z1035,Z1035⟩,(R u1 Z1650 1),Z2315⟩,⟨⟨Z528,Z3491,Z528,Z528⟩,⟨Z1216,Z4037,Z1216,Z1216⟩,(R Z1821 u44 44),(R u127 Z2416 127)⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,Z4121,Z1387,Z1387⟩,(R u71 Z1997 71),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z886,Z3911,Z886,Z886⟩,Z1530,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z403 65),Z3335,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z3982,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2339⟩,⟨⟨Z566,Z3545,Z566,Z566⟩,⟨Z1269,Z4055,Z1269,Z1269⟩,Z1854,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1419,Z4140,Z1419,Z1419⟩,Z2039,(R u52 Z2658 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3179 u58 58) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3927,Z928,Z928⟩,(R u127 Z1569 127),Z2261⟩,⟨⟨Z443,Z3384,Z443,Z443⟩,⟨Z1110,Z4000,Z1110,Z1110⟩,Z1741,Z2362⟩,⟨⟨(R Z601 u5 5),Z3596,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,(R Z4086 u120 120),Z1306,Z1306⟩,(R u6 Z1909 6),Z2485⟩,⟨⟨Z751,Z3787,Z751,Z751⟩,⟨Z1457,(R Z4159 u53 53),Z1457,Z1457⟩,(R u57 Z2083 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u127 Z3245 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3946,Z980,Z980⟩,Z1622,Z2280⟩,⟨⟨Z474,Z3433,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4019,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2382⟩,⟨⟨(R Z632 u69 69),Z3641,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4104,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u70 Z1949 70),(R u52 Z2557 52)⟩,⟨⟨Z790,Z3854,Z790,Z790⟩,Z1485,(R (R Z2143 u44 44) u58 58),Z2796⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
