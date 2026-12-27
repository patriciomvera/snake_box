import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260687) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 17047568510) (lf 125906229469349) (lf 125906229469349)) (lf 292766964886405152) (lf 123710025195679)) (node (node (lf 927837191354318982) (lf 1187845) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 252219172996694036) (lf 13422960712) (lf 252219172996694036) (lf 252219172996694036)) (lf 8855301943827363070096) (lf 1695823) (lf 69826438291535)) (node (node (lf 10805829787) (lf 126456320278586) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 119311441764553) (lf 16712016057))) (node (node (node (lf 172037) (lf 3211559) (lf 172037) (lf 172037)) (lf 88859811084653856798556166) (lf 9445602264933327044768) (lf 1843297)) (node (node (lf 10403111059) (lf 15033475168) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 119309428007061) (lf 16644186232) (lf 119309428007061) (lf 119309428007061)) (lf 4228177943) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 53328528777241) (lf 116561655005256) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 9150593986187843240136) (lf 69826438225983))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (lf 252227970163572744) (lf 55530505183301) (lf 141302345441489)) (node (node (lf 117108257235091) (lf 12080701492) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 8560262138234951729288) (lf 130857723322538)) (node (node (lf 102814874558611) (lf 10201563160) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542185) (lf 132505178579145) (lf 62129655382064)) (node (node (lf 7084274890716363292816) (lf 123159664394326) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864795044787617948) (lf 68725718605909) (lf 141304358904001))) (node (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (lf 128105521160329) (lf 7822338331541218279556) (lf 130307766132933)) (node (node (lf 2080579607) (lf 16107233392) (lf 2080579607) (lf 2080579607)) (lf 91882494582086001678942224) (lf 981897982156300482) (lf 132507057873069)) (node (node (lf 6241624093) (lf 117659824472116) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 118761551593620) (lf 141303419117745)) (node (node (lf 55528357404707) (lf 125359358771296) (lf 55528357404707) (lf 55528357404707)) (lf 96114251527134608856825886) (lf 53332690001999) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 139654620758136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744825) (lf 140202833862863)) (node (node (lf 401425) (lf 11275378728) (lf 401425) (lf 401425)) (lf 1417261) (lf 8486466154191170060422) (lf 1071984270166769830)) (node (node (lf 88520954929301) (lf 14362484822) (lf 88520954929301) (lf 88520954929301)) (lf 32989107363876) (lf 6375989319) (lf 13503584176538181550126)) (node (node (lf 10671579287) (lf 12483264570) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 123709622509721) (lf 1024091))) (node (node (node (lf 1220741) (lf 3178801) (lf 1220741) (lf 1220741)) (lf 127005338427555) (lf 40686628405315) (lf 53332555735073)) (node (node (lf 46730922074131) (lf 1917061) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 128107668906183) (lf 132506789159081)) (node (node (lf 7969822190145161576596) (lf 17046839422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34088618868758) (lf 62128917192783) (lf 9372026984762366017710)) (node (node (lf 87046200935750735069642768) (lf 139651399532616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 95509714830349899919622172) (lf 1794139) (lf 17249067199))) (node (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716705222823) (lf 97926681079912863791333380) (lf 1013431976446263456)) (node (node (lf 99516339658901) (lf 13422878792) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 1486230763086635074) (lf 1941613)) (node (node (lf 120407194820755) (lf 105564391079976) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 8855378520966094717072) (lf 132507192074417)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (lf 4362592315) (lf 53332555767837) (lf 141303956119745))) (node (node (node (lf 1679533) (lf 3342701) (lf 1679533) (lf 1679533)) (lf 8560118005452542083208) (lf 1630279) (lf 129757943210180)) (node (node (lf 5838725143) (lf 17046683655) (lf 5838725143) (lf 5838725143)) (lf 132503030849709) (lf 6241787981) (lf 132507057823917)) (node (node (lf 10805813397) (lf 126455917625396) (lf 10805813397) (lf 10805813397)) (lf 864792845361676440) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 55528894308389) (lf 15033401440) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 69825498701855) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (lf 2751782947) (lf 106115557105825) (lf 122610245099679)) (node (node (lf 1450129) (lf 12483338298) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 119307817394327) (lf 15033573472) (lf 119307817394327) (lf 119307817394327)) (lf 103916265447573) (lf 14027448519) (lf 132507192090799)) (node (node (lf 14966579351) (lf 119859653066816) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 123709622493337) (lf 745531))) (node (node (node (lf 73735) (lf 3277117) (lf 73735) (lf 73735)) (lf 1384489) (lf 111063963566275) (lf 53332622835744)) (node (node (lf 29139004497941) (lf 1089660) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 128107668906181) (lf 9150634525732254580904)) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 123705863954589) (lf 125358553464916) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 14899962058) (lf 17114718399))) (node (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521160359) (lf 125907571876035) (lf 1153045214162190496)) (node (node (lf 6641530511650192507012) (lf 14362402902) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8781505959783715651750) (lf 129206509478091) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 15704850472) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023577) (lf 1744981) (lf 132507057856721)) (node (node (lf 11476967587) (lf 123159932829786) (lf 11476967587) (lf 11476967587)) (lf 4362592287) (lf 68725718556701) (lf 1157564758855778496))) (node (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (lf 1342104577880981547) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 711652314142883974) (lf 11275477032) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751766697) (lf 7315628109) (lf 1067481769849749676)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 1116998273120665752) (lf 6308945942) (lf 2040039)) (node (node (lf 95119098552483) (lf 139653278580836) (lf 95119098552483) (lf 95119098552483)) (lf 864796144299262110) (lf 69825364418639) (lf 3195149)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (lf 6912548903) (lf 7121298999747529801888) (lf 140202699579551)) (node (node (lf 1812127763) (lf 14228168788) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 43985364631560) (lf 136905372803301)) (node (node (lf 88520954912905) (lf 15436226662) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524820) (lf 16040714443) (lf 140203907735727)) (node (node (lf 35736342749209) (lf 131954281152576) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 136904298930377) (lf 68726792364093))) (node (node (node (lf 1122439) (lf 3178821) (lf 1122439) (lf 1122439)) (lf 26940786647049) (lf 46734412128323) (lf 123710025179297)) (node (node (lf 83417800140907063963435012) (lf 1105937) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468967) (lf 128107668906121) (lf 131407546245291)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120705081) (lf 123709085573321) (lf 62129722499121)) (node (node (lf 106113677893785) (lf 136353669906516) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 122060489179290) (lf 141304358969585))) (node (node (node (lf 1286289) (lf 3342685) (lf 1286289) (lf 1286289)) (lf 128105521160357) (lf 117111747322053) (lf 7248584740)) (node (node (lf 7822230220957885309060) (lf 15435874311) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62126769446959) (lf 120410416439491) (lf 13429734148748914294828)) (node (node (lf 2214830101) (lf 139649252048936) (lf 2214830101) (lf 2214830101)) (lf 136902151184565) (lf 5704810516) (lf 132507057660081)) (node (node (lf 24741763391523) (lf 131956025983066) (lf 24741763391523) (lf 24741763391523)) (lf 4228341807) (lf 53332690034775) (lf 3187075))) (node (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (lf 129204227498147) (lf 98530627489893313900199942) (lf 7382818854)) (node (node (lf 1253401) (lf 12483436602) (lf 1253401) (lf 1253401)) (lf 7084346957107568115856) (lf 14027432133) (lf 62129856897103)) (node (node (lf 2080595991) (lf 117660227125306) (lf 2080595991) (lf 2080595991)) (lf 279256166205571098) (lf 14564384919) (lf 1892567)) (node (node (lf 125905692565667) (lf 139653412798566) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260913) (lf 105785658223678075989245982) (lf 3326221))))) (node (node (node (node (node (lf 548883) (lf 3293455) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 16107143280) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421873) (lf 123710025162959)) (node (node (lf 1187857) (lf 1089553) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 118211393167559) (lf 16040911015)) (node (node (lf 252215324504653832) (lf 14227767313) (lf 252215324504653832) (lf 252215324504653832)) (lf 1482805) (lf 5436465223) (lf 69826438291503)) (node (node (lf 10805829783) (lf 15704997946) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 136903762043093) (lf 16711884985))) (node (node (node (lf 303109) (lf 3309863) (lf 303109) (lf 303109)) (lf 96218610196643) (lf 9445602263833815416992) (lf 53332690051153)) (node (node (lf 84672462880915) (lf 15301910628) (lf 84672462880915) (lf 84672462880915)) (lf 12685025453) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 101715631349897) (lf 1015825) (lf 101715631349897) (lf 101715631349897)) (lf 4161208358) (lf 1712209) (lf 140203773485231)) (node (node (lf 53330676293661) (lf 119860189937736) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810925) (lf 9150593986187843240088) (lf 69826371108926))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824421) (lf 55531042054213) (lf 123709622460577)) (node (node (lf 99516339626131) (lf 12482723847) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (node (lf 120407060603027) (lf 139648178307096) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 8264866511433774596240) (lf 125358687682646) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 851282596235411612) (lf 68725718605901) (lf 141304358772929))) (node (node (node (lf 1679493) (lf 3342687) (lf 1679493) (lf 1679493)) (lf 6789194545579406164104) (lf 8412634141899923931268) (lf 130307766132901)) (node (node (lf 47830836387863) (lf 16644104312) (lf 47830836387863) (lf 47830836387863)) (lf 91882494649641645491191824) (lf 1053955576194228418) (lf 130307900350669)) (node (node (lf 10805813403) (lf 119858847760436) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 14497259668) (lf 9445818464107210014928)) (node (node (lf 55528894275619) (lf 126458870415456) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 69825498701911) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 17046683772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691323553) (lf 140202833862815)) (node (node (lf 663569) (lf 12080021509) (lf 663569) (lf 663569)) (lf 3288703019) (lf 8486466157489772093574) (lf 132506789404901)) (node (node (lf 84122774184073) (lf 14630469649) (lf 84122774184073) (lf 84122774184073)) (lf 32989107363860) (lf 7449731143) (lf 132507192090855)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 119311441666201) (lf 1024059))) (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (lf 1035920284480454790) (lf 13356277955) (lf 53332622934096)) (node (node (lf 29139004465171) (lf 16107217008) (lf 29139004465171) (lf 29139004465171)) (lf 15906349229) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 7969822186296669536392) (lf 92369177608216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 62128917192781) (lf 8855513644349823500462)) (node (node (lf 87046201075363972919820304) (lf 117661971955796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 95509714816837451367415836) (lf 6376104027) (lf 141304358887647))) (node (node (node (lf 110512261243017) (lf 3195211) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 97926681115943859833552900) (lf 1153045214564909216)) (node (node (lf 117108525703317) (lf 14227767303) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 1486237360290627659) (lf 68727060930661)) (node (node (lf 120409073901723) (lf 116559507521576) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 8855446076609906966672) (lf 141303419363537)) (node (node (lf 2617548835) (lf 136353804124246) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 68725987057741) (lf 141303419248833))) (node (node (node (lf 918828892453732484) (lf 3162479) (lf 918828892453732484) (lf 918828892453732484)) (lf 8560118009301034123400) (lf 47833655337027) (lf 129757943210148)) (node (node (lf 87421443301523) (lf 17046757502) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 7315529805) (lf 1080994218402152652)) (node (node (lf 12684894365) (lf 15704948788) (lf 12684894365) (lf 12684894365)) (lf 1116998273120764072) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 55528894341157) (lf 139653010145376) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 52232909938767) (lf 3227913)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (lf 56627600613411) (lf 141300197728433) (lf 140202699612367)) (node (node (lf 1712273) (lf 12885991488) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 44535120437257) (lf 132506789404873)) (node (node (lf 101715094462601) (lf 15301640209) (lf 101715094462601) (lf 101715094462601)) (lf 101716973625493) (lf 14966989007) (lf 140203907735783)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 136903762026697) (lf 8389501021))) (node (node (node (lf 188423) (lf 3277119) (lf 188423) (lf 188423)) (lf 26940786663461) (lf 1613893) (lf 53332488618016)) (node (node (lf 46731190542357) (lf 17046683653) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 119310502109321) (lf 9150666052579047833768)) (node (node (lf 32437539397651) (lf 116558433779736) (lf 32437539397651) (lf 32437539397651)) (lf 8120639541) (lf 101553901350691461298487312) (lf 62129856946257)) (node (node (lf 106113677910169) (lf 126458065109076) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 14899962010) (lf 17114587327))) (node (node (node (lf 368669) (lf 3342673) (lf 368669) (lf 368669)) (lf 101716705222821) (lf 117111747289283) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 14630838362) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1450033) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 981886983952629915) (lf 131952670539816) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279021593) (lf 51132995510293) (lf 132507057856689)) (node (node (lf 11476983971) (lf 125358956118106) (lf 11476983971) (lf 11476983971)) (lf 8523358271) (lf 105180088500219139439820828) (lf 1157564758318907584))) (node (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (lf 102816082665643) (lf 47834057990211) (lf 1892455)) (node (node (lf 963853893275631750) (lf 12080021521) (lf 963853893275631750) (lf 963853893275631750)) (lf 132503030833321) (lf 14027432139) (lf 1080994217999302828)) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 5839044630) (lf 2040023)) (node (node (lf 99517145063587) (lf 15705358438) (lf 99517145063587) (lf 99517145063587)) (lf 1144019871287591070) (lf 69825364418591) (lf 3244301)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003266595) (lf 9445602264933595545776) (lf 8265145767599913156766)) (node (node (lf 14295127719955) (lf 14362386518) (lf 14295127719955) (lf 14295127719955)) (lf 11611234469) (lf 43985364615176) (lf 132506789388489)) (node (node (lf 119307817394325) (lf 1916945) (lf 119307817394325) (lf 119307817394325)) (lf 101167217803412) (lf 14966972615) (lf 140203773485287)) (node (node (lf 53328528793625) (lf 136352327729216) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977629) (lf 123709622395033) (lf 68726725247036))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (lf 252227970163589156) (lf 55530505150531) (lf 141302345490641)) (node (node (lf 83418980732527781374738436) (lf 1187975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449600047) (lf 8560262142083443769540) (lf 130307900137643)) (node (node (lf 10404369013426501156891) (lf 15704719384) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825541145) (lf 132505178595529) (lf 62129789829200)) (node (node (lf 123705863938201) (lf 14228095060) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 53332555817045) (lf 141304358969569))) (node (node (node (lf 1417361) (lf 3162463) (lf 1417361) (lf 1417361)) (lf 101716705222793) (lf 125907840344261) (lf 6778552356)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 62126769446957) (lf 129206509461699) (lf 13429788193594314162220)) (node (node (lf 6241394717) (lf 102266661453876) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 50583239688212) (lf 141303419314385)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (lf 4228341791) (lf 53332690034767) (lf 3195139))) (node (node (node (lf 1433759) (lf 1105925) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 98531217785703672605851654) (lf 6912786470)) (node (node (lf 18143619768341) (lf 12885426193) (lf 18143619768341) (lf 18143619768341)) (lf 8855234388183685070992) (lf 15906513101) (lf 62129856897071)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 14430036119) (lf 139654621610198)) (node (node (lf 125906229436579) (lf 16108044400) (lf 125906229436579) (lf 125906229436579)) (lf 292768064666533936) (lf 123710025195735) (lf 3162383))))) (node (node (node (node (node (lf 548899) (lf 3326223) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 139654083887216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421857) (lf 140202833862871)) (node (node (lf 139273) (lf 1187973) (lf 139273) (lf 139273)) (lf 837765199746654370) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 252219172996694024) (lf 14228267092) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538930286629) (lf 6376005711) (lf 13503521126143398363182)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 119311441764505) (lf 1153058409375531192))) (node (node (node (lf 565253) (lf 3195179) (lf 565253) (lf 565253)) (lf 127004935774371) (lf 1597507) (lf 53332690051105)) (node (node (lf 1220629) (lf 15436128358) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 128107132035271) (lf 136905372803273)) (node (node (lf 6789122479188201341064) (lf 1187964) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4161208342) (lf 53331750412361) (lf 140203773452495)) (node (node (lf 53330676293657) (lf 15705112648) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810909) (lf 9150562459341049888920) (lf 17249067247))) (node (node (node (lf 79790579942186610048679940) (lf 3227975) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716168335525) (lf 55531042086981) (lf 141302345375905)) (node (node (lf 117108525670547) (lf 12483354682) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 8560262142083443753096) (lf 129758144315562)) (node (node (lf 120409073885339) (lf 98967321215016) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023605) (lf 132506252353737) (lf 141303419363561)) (node (node (lf 8265006124671624773776) (lf 126458199326806) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864795044384964764) (lf 53332555767885) (lf 141303956250849))) (node (node (node (lf 1417373) (lf 3178861) (lf 1417373) (lf 1417373)) (lf 8560118009301034123428) (lf 8412670170696942895236) (lf 128108474179749)) (node (node (lf 5838675991) (lf 1015815) (lf 5838675991) (lf 5838675991)) (lf 97318524526761) (lf 1679437) (lf 130307900350637)) (node (node (lf 10537361557) (lf 123157382692916) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 29140078370853) (lf 15705309280) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 53332690001951) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (lf 8412526040113757855876) (lf 141300197744817) (lf 122610245099727)) (node (node (lf 1187977) (lf 12080685108) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 8486466157489704943750) (lf 136904835916005)) (node (node (lf 119307280507029) (lf 14630920282) (lf 119307280507029) (lf 119307280507029)) (lf 30789882642452) (lf 7449862223) (lf 140203907735787)) (node (node (lf 14966579355) (lf 116561118134336) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 123709622493385) (lf 1040475))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (lf 1035923583082487942) (lf 13624713411) (lf 53332622934048)) (node (node (lf 46731190509587) (lf 16644087928) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488486564) (lf 128107132035269) (lf 9150666052579048063176)) (node (node (lf 7969822190145161576584) (lf 98966247473176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543157) (lf 62128917192777) (lf 9372026984762097385646)) (node (node (lf 88521357631641) (lf 119860995244116) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187765) (lf 423388948615217178) (lf 141304358756543))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289447) (lf 112713432342723) (lf 1153045214564843680)) (node (node (lf 117110136316053) (lf 14228185172) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 113813212455107) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 8855446076609906933904) (lf 132507191877809)) (node (node (lf 23092294615075) (lf 14362312790) (lf 23092294615075) (lf 23092294615075)) (lf 69823350956091) (lf 68725987057693) (lf 1157564758855909600))) (node (node (node (lf 9961593105864873607174) (lf 3211631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034107016) (lf 47834058006599) (lf 127558718357668)) (node (node (lf 118207768879251) (lf 10200743953) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849705) (lf 6241755205) (lf 1080994218402152620)) (node (node (lf 12684861589) (lf 136351522422836) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764056) (lf 52232641372183) (lf 9445818463007429755056)) (node (node (lf 88253503491431971867082756) (lf 15705342052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 69825364451415) (lf 3260681)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (lf 3154452519) (lf 141300197728417) (lf 140202699612319)) (node (node (lf 1204243) (lf 13422862408) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 43985364631620) (lf 132506789404841)) (node (node (lf 119307280507017) (lf 15302008932) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 13893198023) (lf 132507192058063)) (node (node (lf 8191210140627843104918) (lf 125357211287616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 119311307448473) (lf 8389500989))) (node (node (node (lf 319495) (lf 3309887) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 46734143692867) (lf 123710025179345)) (node (node (lf 46732801155093) (lf 17046741118) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 128106595131529) (lf 9150666052578913616040)) (node (node (lf 50029725442067) (lf 119856968712216) (lf 50029725442067) (lf 50029725442067)) (lf 4362543145) (lf 114912858317001) (lf 62129856946225)) (node (node (lf 123705863954585) (lf 15705210964) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 122060489179290) (lf 140203773386943))) (node (node (node (lf 630829) (lf 3195229) (lf 630829) (lf 630829)) (lf 97318121808009) (lf 125907840311491) (lf 59930162274341)) (node (node (lf 7822230218758660702340) (lf 15033491552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737416622121) (lf 129206375243971) (lf 68726792429645)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 6174711876) (lf 141303419347153)) (node (node (lf 93469629776035) (lf 126458467762266) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956079) (lf 105181121531399715726917660) (lf 1157561459784024256))) (node (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (lf 129204361732267) (lf 56630687883331) (lf 61029808136231)) (node (node (lf 963857191877664902) (lf 12080783412) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607917) (lf 13758980293) (lf 1957999)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 4228358203) (lf 51682885550102) (lf 2089191)) (node (node (lf 125905424130211) (lf 136354877866086) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 105784551419033653416149022) (lf 3260685)))) (node (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (lf 6912532515) (lf 9445602264933595545760) (lf 9371954918371161129118)) (node (node (lf 10134659219) (lf 14630469637) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 101715094446217) (lf 1917073) (lf 101715094446217) (lf 101715094446217)) (lf 103366241058964) (lf 16040714439) (lf 131407411994831)) (node (node (lf 53330676293663) (lf 12885917760) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 136904298930329) (lf 2089087))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (lf 252224121671548936) (lf 55531042021443) (lf 123710025113761)) (node (node (lf 86321931657363) (lf 10201653272) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 7969930299079227113608) (lf 131407411765419)) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 132506252353743) (lf 62129789829168)) (node (node (lf 123708011454621) (lf 139652204838996) (lf 123708011454621) (lf 123708011454621)) (lf 864795044787683500) (lf 68725987057755) (lf 141304358969537))) (node (node (node (lf 1679505) (lf 3211615) (lf 1679505) (lf 1679505)) (lf 128105521225897) (lf 125908377215173) (lf 59380406452260)) (node (node (lf 1677910035) (lf 1916935) (lf 1677910035) (lf 1677910035)) (lf 62126769446953) (lf 129207314800843) (lf 132507057873125)) (node (node (lf 4093878293) (lf 105565196386356) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 119311307415701) (lf 141303419314353)) (node (node (lf 55528088969251) (lf 14630748250) (lf 55528088969251) (lf 55528088969251)) (lf 8523341871) (lf 69825498701915) (lf 3219847))) (node (node (node (lf 1695903) (lf 1089543) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 113812943986883) (lf 60480052314150)) (node (node (lf 18143619768329) (lf 12886089792) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827497320592) (lf 15906480325) (lf 69826572574799)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 999917878962077846) (lf 2039929)) (node (node (lf 99517413531813) (lf 16644915320) (lf 99517413531813) (lf 99517413531813)) (lf 292768064666533920) (lf 123710025195727) (lf 3211535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 16644014200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389105) (lf 123710025162911)) (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (lf 1053937981860438178) (lf 7896134315035445444742) (lf 15503777959)) (node (node (lf 252219172996677640) (lf 14362001425) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538661720085) (lf 7449747535) (lf 13503584177088541343790)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (lf 103366643761306) (lf 123709622509769) (lf 1040509))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (lf 127005338443943) (lf 4765294659) (lf 53332689952801)) (node (node (lf 29138736029715) (lf 1916933) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 114912455614601) (lf 136905372803241)) (node (node (lf 7969714099905612644488) (lf 17046683665) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3758407702) (lf 62127843434569) (lf 9372026984762366017742)) (node (node (lf 87045020344130017658339344) (lf 13422788680) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95507501207548606221221916) (lf 9150593986187843141784) (lf 17249067231))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402149) (lf 97926090784102505085681668) (lf 1153045214564909264)) (node (node (lf 117110136283283) (lf 12886007872) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 1663051) (lf 130857655943338)) (node (node (lf 102815008776339) (lf 102265856147496) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 8265082710607389065360) (lf 132507192074449)) (node (node (lf 8265006124671624741008) (lf 15705227350) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564735) (lf 68725987057749) (lf 141303956250817))) (node (node (node (lf 1679517) (lf 3309933) (lf 1679517) (lf 1679517)) (lf 8560081976655523119240) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 5838659603) (lf 1106044) (lf 5838659603) (lf 5838659603)) (lf 106114751783085) (lf 5436448837) (lf 132507057823949)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 14295793812) (lf 8892402629997261095088)) (node (node (lf 55528357437477) (lf 131956428636256) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 69825498701903) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 141300197728441) (lf 140202699612375)) (node (node (lf 1319057) (lf 12482723845) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 1646665) (lf 128108608659657)) (node (node (lf 88520954929289) (lf 15033171985) (lf 88520954929289) (lf 88520954929289)) (lf 32988905898004) (lf 14027448523) (lf 132507192090831)) (node (node (lf 12819095703) (lf 117660629778496) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 136904298930389) (lf 1040443))) (node (node (node (lf 1105927) (lf 3326257) (lf 1105927) (lf 1105927)) (lf 1035923583015338118) (lf 13624729795) (lf 436900847076114464)) (node (node (lf 46732801122323) (lf 1015813) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 114912455598217) (lf 9150666052579048063144)) (node (node (lf 7969822190145161560200) (lf 102264782405656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639465) (lf 101553310987325458780586000) (lf 9372022478413690945710)) (node (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 122610245001371) (lf 17114718431))) (node (node (node (lf 7379382255801213173892) (lf 3178833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716168335497) (lf 117111478853827) (lf 9445746397715736690848)) (node (node (lf 117110136348821) (lf 14362001415) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 120410416455883) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023593) (lf 8855446076609772716176) (lf 141303419347177)) (node (node (lf 11208532131) (lf 139652339056726) (lf 11208532131) (lf 11208532131)) (lf 4362592303) (lf 68725718556749) (lf 1157564758855909568))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 56630151028807) (lf 129757741613220)) (node (node (lf 118208171548823) (lf 10201735192) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607919) (lf 7315497029) (lf 1080994218401956012)) (node (node (lf 846764701413228692) (lf 12080611380) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116994424494424216) (lf 6308945990) (lf 2089209)) (node (node (lf 88255274378863047984037892) (lf 15301836900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 52232909938719) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3244321) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 141300197630113) (lf 140202699579599)) (node (node (lf 1543675923) (lf 14227767301) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 40136872591368) (lf 128108608430249)) (node (node (lf 119309428007063) (lf 15435874321) (lf 119309428007063) (lf 119309428007063)) (lf 103366442524836) (lf 14966972619) (lf 140203907735759)) (node (node (lf 1318945) (lf 15705047104) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 136903762026649) (lf 8389369917))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (lf 26940786663433) (lf 55530236715075) (lf 141302345490649)) (node (node (lf 46732801187861) (lf 1187847) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 128107668971721) (lf 131407546245323)) (node (node (lf 10404224882845128286226) (lf 125354526933016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543129) (lf 132505178595533) (lf 62129856716849)) (node (node (lf 123708011454623) (lf 131955623329876) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138605) (lf 14698496154) (lf 1153061708313116862))) (node (node (node (lf 9887797121271134814212) (lf 3277149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128104984289445) (lf 125908377182403) (lf 7248584772)) (node (node (lf 7822230220957683957892) (lf 15301927012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695688745) (lf 129207314784459) (lf 68726792429613)) (node (node (lf 2214830107) (lf 11275305000) (lf 2214830107) (lf 2214830107)) (lf 106115288703129) (lf 6174711828) (lf 141303419347121)) (node (node (lf 1351717) (lf 15705260122) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 1826911) (lf 3162371))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 102815948431523) (lf 56630687948871) (lf 7382818886)) (node (node (lf 963857191810515078) (lf 12482723857) (lf 963857191810515078) (lf 963857191810515078)) (lf 132504104607913) (lf 15906480331) (lf 69826572574823)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (lf 4228341803) (lf 14967054551) (lf 2089175)) (node (node (lf 99517413499043) (lf 15436054630) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 105785658228184424664121374) (lf 3293453)))) (node (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (lf 6912598055) (lf 9445602264933595480224) (lf 9371954918370892693662)) (node (node (lf 10403094675) (lf 14630821978) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 119310502125765) (lf 136904835899593)) (node (node (lf 119307280490633) (lf 16107315312) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163456660) (lf 16040845519) (lf 131407411994799)) (node (node (lf 35736342732825) (lf 139650862661696) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 136903761928345) (lf 8523604031))) (node (node (node (lf 1630343) (lf 3342661) (lf 1630343) (lf 1630343)) (lf 252227970163589128) (lf 46734412161093) (lf 141302345490593)) (node (node (lf 99516071190675) (lf 11275395112) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 8560226109437932765320) (lf 130857723322570)) (node (node (lf 120407194837147) (lf 136349643374616) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 123709085556937) (lf 62129789599792)) (node (node (lf 123708011454617) (lf 119861129461846) (lf 123708011454617) (lf 123708011454617)) (lf 864795044787683484) (lf 51133398294605) (lf 141304358904033))) (node (node (node (lf 1286277) (lf 3277151) (lf 1286277) (lf 1286277)) (lf 128104984289417) (lf 125908377247941) (lf 59380406452260)) (node (node (lf 47830433718291) (lf 1917063) (lf 47830433718291) (lf 47830433718291)) (lf 91880723694654925561987088) (lf 129207314768067) (lf 132507057873101)) (node (node (lf 6241361941) (lf 116560312827956) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 14497259716) (lf 132506789224625)) (node (node (lf 29140078338083) (lf 139652607492186) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 53332690034719) (lf 3227907))) (node (node (node (lf 1695919) (lf 1106053) (lf 1695919) (lf 1695919)) (lf 129204361715875) (lf 118210990497987) (lf 16040927463)) (node (node (lf 18143619751945) (lf 13422362641) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827497287824) (lf 1062963875027697860) (lf 69826572574767)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 123709622509781) (lf 16712016089)) (node (node (lf 125905692598437) (lf 1917052) (lf 125905692598437) (lf 125905692598437)) (lf 292768064398032928) (lf 140202833862875) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26bc365865903ae2a9c4af8333064e0c94107821f04c6012c07a817117b62e925f1cbab135d2f86107832697bf14fc3244bdd8cf22f6e37c86fb155b01b455683e097b3135c2d84a27944e01b25ebc1d70cb22f5636589ba97a323344828bd10f1a020430889ac97a70a0c1c04bd18c1a1e344d64bcf87062ec420c4bcd85ee26da5e5c38b1793075c1844bc783120e0a5e1c38b08262f0a5e2c201154d2f0e1848bc183ae09925dfc78713752ef65db8bbb93762ee63c389bc976f1ddc4d54bb58cb21cf433c81d705a62ece1078262976306040b181c2975f06dc0a58194975b10cc29184bc9757178c2b84ba988b619a25d3c3890702059c51f4a9b875a1062376c6e915351bae37580690dd92e96365873b0e7a1964294828d05be01b45c58828908321dc4204ba388e215d25d0c2c9050d2e7e2f08631173b140c2b74b9b86360c5c0b680d2973313ec2a34b9787920c8a5cac1f50cd52a3601e8a8c97270bb438c876a972300a40168564971f238c0404b8d8e1a26d25c5c8770ff52e2621684e2970f00a4016856690d721dc4354b858eea24a25c1c1e517030e641844b7196e204925bfc44309292df6367865896f7178c58b4b798dee2c5a5bbc2dd0e812d1e049808d08d211c45a34b758f0e2d725b9c6dd12392dc61e38b4296df08041314b6d8d962b225b5c36108312da64928b678eee2c925b2c0a107052d8e29681a50c652d863bb892896bf07a41864b5d8ede24a25adc3d306492d662388b578a5a12525aac2010d2219b25a9caab12312d461928a5f06451ffe3ff806c969f11c42b94b4d88e22b8a5a5c77512312d262ec8a4e968f12f44804b458f1224925a1c0db06492d063658656967f1ddc4844b3d83ae196259dc3210ae12ce6364866a95f32be44774b37866623d259ac7af0d7d2cce06d80a296631e2c47c4b2f84320c9a596c6c90ed22cae386891c96531cb435f4b27924a2c963c3892895eb11a457a4b23814a2c6a590c0c706392c7e1b8831a963b0dac0668370963710cc2b24b1983d2196258bc3d30f452c56364865694e329c40364b13816a0c32588ca6111e12c3e296862a961b07a41844b0b82b218b2584c21d0cf12c1e234856e822f048408b80a2960b06943164b038f0e2492580c1e90cb52bfe16e823e95fb11a425e4afb8ee2246257cc5d7149d2bde16e873c95eb1bd433b4af38a5a1d02578c4410cad08d611a810295df0394576c3c906492bae219856695d3086433d4821800e20843edc8790fb52b9e0d187fd8ffa01b2572c28d0e812b8e072857295c30a4c146840095bf03941934add8a5a1cea56dc19d07a20ffa56cc0b106152b5e05a855895ab06943184ad3871a0ff2568c345071a0c223f7c7ef00ad2b3e0f48a6c8fb30f9c20f47d78fb21f5a566c0b50aad2b2e05a830a9593110c32b484990ee21221dfc42d09ea119a1dec3bf00ca0ef254ac54315292b1e27d84f90cd12b1602d805d01261bc43b64583939e160c4de4ac38a32143c3b54ac18e2e14ec3b54abf86c206fc0964abd8eda2aee16187629573088c1344ab794fe225a55ac5d90c592ace162822e956303342b14aaf85ba0902556c80110de20ca555c4710ced2aa6100869d0dba19aa543c355150d29ee1aa8a7a90b721dc42d4a81804a00845404aa7875a0c5a552c35505ee1062402c8630fcb01b43f2880495471cdc3184aa18a5a18c254fc5d70c612a760a6838895371b9c0354a998bce1e8a54bc45d0cd12a56373876c95271bdc33b4a9188e219ea547c6f70cf12a361658080951711642af480f90f2203a544c6cb0cb12a1e17b8420950b1834541c4dd0b712a062e3855a94ff0094010855894fb0f9c5104a7b85ee108a53cc0250046196a53bc46f0ced29d60118021061929ce23b856f0a1a19da538c7ff108b21d442245eb8bd611dc2b74a6f872e0c22536c4430cb529ae336866b09fa1ba40354a6985061b1a533c70b0d8d29960a2814d0296299400d827704fa01ac267808094cb05140a584d309b201ac1398080947b28f44f24a6389ee16da530c2190cf1297e07480e714352976052855694b7075c3374a3d947a27a2525c3831493064c2d94a3d949628f414082831222235445087870f1227ac4e884df1492006c52cc14d0b65295e1f2838294ab03941924a5388861552528c2190645293e07285709497292c51d4a4d8d7e147c2d84a4b947a0a0448888d513d21e244e885b1149318543098080948f02bc2ab4a4388e215ba514c00703d628a251ec8d5122228cc4f58a4314621b1c51e89e90f12274426e8081148b0fb41c44a43946627ac51e83ef071128f648888d5114228f40b38a39029628fc5188a3a947f1b0436382ab09ee01aa51ec91111aa28e40a58381147a1b1c26e89e901021e1c51f4a418596075251fc3ed13d528f60c5891111aa0b3c0408721147728cc4f54a3993a228de3c489e8946b1c8c3604a338f0e27a2518c7230e4202023fec7fd0fe3015c3eec7dd0fe128be3ec80af0faf1f5c0034a2d89be1b12515c0071453015c3eb88770fdd289e3fd8877109d289626e8a238c2616c2510c3ad0705287e23e8a1d89b210c250dc21d043e2866003806d0fb621e43fe4a178ffa01b250ac42d0d7d284e0668564942308043364a0f941a283c19e833904022522507c32b062e2836199833912b9) (ReplayFast.packedGroup 6 0x22641d8806b0eee1b2c4d589b1136a2f9c5dcc6bf09ea19ba556c41b083a0b4c17b8197155a26da54fc1ab134201044828899153e26dc17b841b07620ebc0358789136a26b45dac70d0dbe2ece26b86be953f14b4579873b05a61bd421087b7032e2a7a5b2cba5008206ac4d088cd120a22641d68bc5083610744d882d305ee0bac0cb89b7155a26bc0df804f0eea2f543568bb2955b14b439f86310dea175c3db404180822ed2225c4990936109c22548cb85760ae41914041977e010212bc5e3149d02c605883a5061501060d589a100820d84499832b07ee0dcc48188cb137a1f0c4d7852d0eee26ac0728325064e0adc12b85e50bc22ab212bc6310aea066c2368aac808326ec5dc825703562684466890511321f0c4dd89af0eee14b44d58be70eea26cc2388499092a26d40208433174e0a04141822f04d60b4c57986c90d9619a44d842579376095c5dc47f780ae21843fb4257974a26e439881ab1342233448288990f8626bc2968777135616845f3877513661ab42388bc5092a12644da895f086601045d3833305020a0c1178b6505a6095c57986c90cdd2d9613181d706120c341c580a516ca04ac5e74be78dea26d438d8aab13652f8e0ac863297bb16f44d64bd18c861db25e3c76509f61daa5dbc43309291fee0c38420882f036c19341ab84620fdc24781ab06560d84499835512be105c5dd83731206225c465879d0ff62edc0728327064a0adc3ba89b3161219dc23b8475178e05d45564bc7820a040402480a70fd21f6e3ed80068ff71bd43db87770eea175c4d589b301ca0c9c33a8574882f2eec0d5832b06c60d544af83611266105c0728325064e103c1b98903112e232c3e189af0ff61dd41c189b3026219dc23a847701ca15c42f28a1b014e026a3fdc20f0ad62f1c4de877b0d2e1fea5e3c3f71206232c3ce87c10eea26dc5f989b2882f06ac20789ab0eee26f420b89aa977b0b7c3eec0570fba20aa5dac9b70f822eea532c057088e1fcc41ec8751079105e3c689ad119a241444c89b507020a045e885b114ca16ca12ac2b305620c8a0d5c905113209543518bc512be105c4998331176a0bc40d5838b07620c2403581d708b619b20d5cbbd082e24cc0728255178a257c19881ab0d462ed41788ba513720c9c10782eb120a226420e83830702065c0b18bc700d609a422d81f50cd21b8c1434bb584aa2f144af841712660cc45de86a30356241444c841b08420e2c1d883af032e01ac22d8be9178e26e43c285990cd219b45d881c30dc607d41c4807b050d105e12a8bc512be1a8c0d589051132012c55989b90666105c17582f1176a01ac22d86690cda1b8c0eb81f5050e0c245e1c38b07012ed61d881b908391e861c580a50615105e20d8bcb04d909560d589b1177a095449980e5174a26e419f841705ee26dc5ea82d307ee0dcc39e8b39137a15c43d0832496731dd459c89b2907721e441d4417883610841c583ad032e105c4af4ba58ede2eea12ac9b10096095416982f705d626dc5ea8ba517661d04291865903ae09a434384bf0866195a5d9c9b3119a241444c8bb50dea26d45d386590506075c1178268974b2ef42b581ab156626c412a82f7136e2f5416989b907ee0dcc34b825713661dec553895f06661cf459cc79d1206232c37a87b70bae15c42b780e90cea2f6c191425583562acc4dc804b177a0fdc1b989031196106c1c583ad04aa257a559c6ab10ef167c3c2441786120c9c5e381d717650956199830903ae09b413186970d52083c4d989b7064e2a3c19180e917b906ae5de837311322e945f389b91566105c209838303562f144af833307be2f5c49980e5064a0c9c12a8bba8ff71bd43d08bfa84ab1a8c17b89b705a615ac1fb890311961e743e187750b4626cc5fa8bf304aa2ce439e43df813e059406b41ab9566104c1c082f7136e105c17882d3177a2f9c4dc856b174a0fdc1b98903119622644d88bc30632257c1998bd7126603941928327056e083c5fb89bd0ef60f7c34b8bf904d201045e3810301622f8c31081ab1376204c36588770e7a1fec37e806c97f715d4234868897f307441054bf787ee240c465879d0eea26ec4d986cb17e61cf25ebc04b02492f0e559841307060bdc4db8899013e059406b8bd7154d2ace5de8be713722e944828899156626c43518bc512be0ccc5fb893301ca0c9c107826b17862f1c0cb841897ef1a8c025826d04d6075c0fa81ff061a0c24052838b024a0e040dc82c5050e01ac3718ba895672eec5de8bf7126603945f389b9120a1f043e18ab3136e26ec4d78bcf178e1b2c1c5879b0c4a15c25fbc04b17762ace466890511321f043ba87a5136e26ec365865903ae098c4da8ba705062aca5facbf30e7e19dc291846909852fce5ed867502fe15d25f8c1d307012fbe025859f02592fb65478beb86421e8a5f4cbc904d92f9e3de8bba978f0104025893301ca0cfc0824ba5977a15ac4668ba5178e1a8c466890511322d941d883af00d6116c33486e313692e965de856b119a2f1c5d28bba96cb10645b2818301ed2f9614d8380974b26c45d280db0f7a1f044dc89b713761b2c32c81d704ca09b4107804b12660cfc1934ba5977a15ac4668ba5178f104c5b28bc701ed2e9635589b90d2e26cc35489b701b62ef42b583f706e608c4466890311962efc4de87c31376)) (q (ReplayFast.packedGroup 6 0x1b943374c6b8086126a634c6cd0a561cea633c517171116fe2df8c4698cb17242e287f0868f0d1c58948698db6015c4344b2383d2196c591830c98c7085c1098a1898c3148c3154c5f835620e262ec66d0cd20aa41024c5b958e151a62cc2dd07f5315e4fd852d1349315634c866a98a70d943c24c51900e02ea627c2dd15e5313627887ee921b022c043863082af2434009800f00222152003c449000e20fa09bc1730132055c09b4c4b834e1f8c40c4c498b8a311e2228554988b26b42ec89aa929325241a78345128925264a4834912b917b619e83331289177662285dd13a217b44e045dd8bba178c4df4c4593d6273c2ec89de988709d43614c418a26146c2614c3f87920e441fd4c3d85062e9a61dc52b0a521ff261cc57101ca24ea61bc4ab09621d9a61ac0cf07720c62619c0e50ae924ae19f833d125530c60c681508b7b27ac2de89de985f061c0e14c2d8dda01ac22f866e98570b2416681d498530a0c4d086c0984f268435f4c258f16260a611c51b0a2e10c2610c19101e9307e28d848c983b1e244eb4c1b831a053a603cc0713f530664ac8ae913f1305e28f872d00f6187a60ac02b00520c6a609c07900ea187a608c7450e9e1afa607c78b181b1e1c4c54c0b889e12f2604c19101ed01460468050980f1b2c4f64c05802a0b14142805b001d2ffe072893497f31e24475c78b12f5239e14c86c091c710b422988e091bf005446f48e18d7e234437948cd83a2233246fc0c706360c64153820691b7137c26b84630abd235e22b88d589be10c2468c6bf053e1b1a466c29b040923261e4833514a1231e0f38658803722ac00d48c591362342460c899119922fe44988c6916322c446448bd91422312456c8ad118122ee45a88be917322a445e489f912a22ea442c88d117121ee443887a90f3229443c4875914621d2437c88910dd2186448886090ab227c42a4081910a0202425c885109520de44188368073009c01c402f90fa00ba417c01d105d234e0158bf890ff0af45ff4051804e0142026c0270099013e013804e808f02140234045810a0112024c0850091011e0188046808b00c4022404980620122040c87f0101004e009808080230044040400f801e020200dc8e100352346468801a919b233400d48c7918e006a464c8e70035231646a801a9183238c00d48bf91d6006a45ec8df003522ee464801a9173230400d487b917a006a43cc8db003521d646b801a90df22fc00d4861918a006a42ac8d30035212e45d801a906f22e400d407780ee006a03ac075003500fe01f801a807b00f400d40398072006a017c02f003520be43d801a80f301e400d403b8076006a02bc83700ad001e41b8006904b20dc417406d90c201b23fac86f0fe91f8e43787e28fc321bc3f047ed90de1fb23efc8750fbd207e43a881e901721d440547eb90ea1faa40ec87910a9202643c884a900721e4412480190f220723fcc879101101b6401806c8feb200403640578ff2015a3f9c7f300ad1f8e3fa8056800f1f8c00347e18fc2001a3efc7df000d2f6e37b8bda94bf00cc52f4a1b806a286a562c09115892ace1b38ab297df0d9c5f742e381120b8a170c08905c1069e04381a68353021c0d440bb804202ea16fc08905bd07b601181ec83df008c0f74221806a088223cc03708f111ee01b847a889300942244447804a111a297c08b0a5d011e00f8046808b007c0224533811614ca298c08b0a61012600f80488173008405c4bf985362fe2601c359154d2ffe0488bfe978b0d545e24b9981262e622a6c0930a99123601f848c890f00fc2434489807e1222245c03f09151196016846480a300e4028454f8126153a2a3c0930a8d152e049854a8a93024c2a440d18052034206ac02901a9034e01480d281af00a406b42fb81220bea17cc09105f10bfe04882fe8603024418041c1811e07020e3c08f038d013601c804c809f00e402741c3811e070a078c03b01e103d601d80f481e700ec079422d807a08b207bc03b01ed1186016846081b300a406c42fd81220bf2106c02b0419071604781c4845700f4115422f807a08ba233c02d08cd118e0168462841700ac10542078056081a104c02b0411081601582049763023c5d843df80520f7a5c4c4f517110efe01683be980307cc0fe828697ff0a6417e4bfd8dc619aa5fdc1a506860ff25fbc06907892fd6025812c97e713742d84be989ba1b12020c04107ce2eea5f3c64d0c8e06fc2d24bd589ba1afa5e7c51f0a261daa5e6c20f06452ee626e871d0d7d2e3602584c2971713742904b658662295259cc04b025d2ab635d85b6953f058c20e4a318dc61afc27a8668937306341c149a18dbe1b84035493384f60e02020c9bb0f0e01020d5cb8b00d901064de81ab134201041b089330eee26ac5718471171901060208ba5137206ac5b2895f06662a7c4d7877713562ab416982eb05e22f343bb89ab07ee2ce439f873d0a4626ec36488cd120a226436589b1136a2ee40db8081146218243db4bb9883a0e2c1d8830900d6075c5dc8a310c16193259cc37316712e363ba89b2955b23344828899083610841c581bf061224cc02781d701ca2f841314a9f808226ec54f86c9155a26dc17b8421032e2e343db87690bae148c3184aad835626845d289b900822ab44dd8a9f0d922d944af833307160c240eb83af120a) (q (ReplayFast.packedGroup 6 0x36ee004800b001a224444983d3116a2e1c44c8dbb1b5d368605a8d309813003400580091b423024450800d001600246dd8d929b7b1dbc45a4dbb81ca224444981a5065a02d40804db9873234da604c89111260cb460480b506162244449800d001600246d9c39d1161368e365879a91230024005800d112222c26d0c773118936563e386a50f0936460f287f09b1736544504891912235b26bacd8b005a00ac34e867087530ea46b9c7e31061343e52f85709813003400580091182163c68748918012002c00688910ede22b43bb8c091b2218543098081055e002c004800d0eee226c3ba88791b4636cc4428c1f0bae1e7452788871ae60fdc441887d005a009c006800b003a018c00485710ade290c07480e7064211dc44f8a190fea01b46d08b09106621c41f083770e0e073439881db03c6152c44488a30d4612fa6b9c5d7110621f4006800b003a00243ba877710f2226c1918325043e087407480e7143215ba448cd730052009c006800b001200ac44887b7078e0fa41f5876f0eee22b43ba889b01ee368c43c822f06460c9410c80e51112221c1b0826308160492448c00b001200343e188a1116222443c588611b2a22e46da82811ae936ae23b86769937179464d4d758012002c00688b11b5602045128d749b6f03a42b84db587021b041c586c90f352246006800b001222c41f388909b6700a4006800b001200ac3ba8da3063621e41aa835710de355443d4db18fc620c41d34daf8eee23126b9cd73001600340048dab116136b630a85b09b57003400580090f1621846ba8da98c2a369e0a585b29b4b052c2da86bd071135d6004800d001636326b9cd751ae5368e1958333182a223263bc3ad07010f2e1e58c7695330d2c56546fd8dfa2a626d0c029004e06fc2cd81269b3f139c27485549b3b366c1fe815b02b2155a6cdc16102ba155a6ccc2d911961cf26b5c02d005635aa5c0c1eb1701365e14086c09b2b003400580090b8e364e5c388c09b230024005800d1b1f22c46c6c78910a9362e36e88a89b13064c0c683849b0f182c0404d8581b6065c0924d838dba19ba6c0c787116135fe16e8d7d843208ea6bdc39d161935e62388ae89aef1e2c4584d758e4622a26b9c0810e4222a26b8c6cb003535be222843d145535b63c388b49ad71b243658d698cde228a448c78b1121359e28b85b69acb1b5c1cf879a9ac715fc2b14d618dca1b8c0354d5f819a0c626aec06700ca1bc26adc38b0639356635284c4943311d423b8a189aaf05142db4d5581ca2cba6a9c54509853546215848c9a9f15143284c338bc230ca6a6c38307120a741e24d4b87060a741c44d4982f62f6a6a3c99f119225626a2c2010cd5347668e86569a870e840cf84009a830c9469683d10355236e2b18ad911b616da69fc187038134f610086e50dc60c5c18d816d00d534ee3c58a3d12f934e64888011001e22f2514c1e3145134de01b87f11a5d34d62bf855e9a670d5c5534d318b8e155a697c50902fe285a696c325056e0c9a695c46b0ae534a6053830a9a4f10dc5154d258d46012c2604d238cc6199427f4d218022004c01d4d1f86922c3268ec4330abd328e04580851945346e17a841e9a330bd43b446d9815e1f7a303c7f70db117d640285f48a27192c32885130a91180e303860318dd345e2198d15814a1562689c08b01121cfa641c08f01261932489cc8303d2244a688c43f0929343e014802d0ad22262686c08f01261942685c037006615ca684c05710a528be1868a2f0fdd341e1c5841c9a0b16346504d03856a0ae411f4d01869a06941ff4cff8d9e1cf267ec2130cf133ee2168cf989ea118a67bc5b315b2159a67ac68f152d33ce3f587f299e318ac0bb863299df14ac277873a98fb075c63e4ced88d615ba675c1a302be18b2674c45d19c9339e052856699cb16042af4ce38b0a158a670c5810ac5337e368873a99bb19ac337869f08c1336e22e85649877022c61d46d990ce1b6266cc52d0e7d335e234843099ab164c6504cc5998a16c2669c6dd0cd1334614e86c0999f23343624ccd8b92332e05b8556999305cc1924cc78a5a2c3c0ad8630998b06342db4cc3834e1fd440c4cc18c6213a43164ad982ca027c0684395872a2b6265fc045093132f636b88c6997703140b74cb98b2a328265bc4f30a8d318e1c88bdd834a0ff2382c43f09350b8e47a800f0026004444240ff8b8e285c0d5806d191e1fc441488710002001436884eb09de0b8c38286330ab6318c07f41798b8e2f7204cc179013204e265ac0db165d32ce292846d093132c60bd8175020932be0bf85e1142d215e2e987e310ad32b6008886e995700444564ca9812e15c2653c4d70a8d329622e86709947126c47f4ca188ba157a64fc1db1455327622b855e993705d43164c99834e2e7a64bcc8b06e6303a64ac50b0add32360d58c8d142d324e0d58a1718ca155c2aa8445087a1fbc05687da9923025c1924c8f8356285c6328557016602a4646c7ef08721f6a645c78f141532260d58a170ffe1f7c3f78c650871074e0e98284990f011c11e4c85871a2fea641c08501120902640c2b5057208ea63fc1ab0ffe285c3f78c650872291c3ef44398872155263ec4330cdd31ee221865e98f309e43604c77871a31d60ce83fc98e70e54638c0b7061531be009800f007903fe07f823e98db) (ReplayFast.packedGroup 6 0x18246c3446b827622341958c14887f13c42aa425d864a036c09d888d1122224c0148027001a002c004802b063a0e2c1fe8197024e21ec07288b1001200340058d6d118904ee12e8891112604ec45a83d31b09097612e847b1122224c09d88b507a611ac5658887065a017c0148027064a036c09281971b26071212ecdaf113611ac450813b116a178c448889307a60cb418185a10f060dac3d183230dea15bc21f84690cea11cc452825d0d11168609d88b51122224c1e9832d179911ee4488893027622d41e9832d179a16840c28acb110e009c014818f024a01ec448889308d636bc44d813b116a0f4c45085e3065a018423d82f904ba1e8c191856f0dea19d42348689114911ee2d081851596221c0138029031e049c23d81248b4322442358daf02762b2c443805f0052009c00481c501ee0fcc093812505820b2c23dc4730f0610fe6d7846b087d11ce6d7889b08d6228409d88b50bc6224444983d31596221c1968303004e003400580090056167c1b582670d2e21e43d183230cea15ba21fcb870b4104ee3b7813a87770b7466c413b88e60024006800b02762e44460413b87762244449846b114236bc44d832d08e63614401888310fa0074382847b064e15c42b9813b195e36446e480af0aaa36ec21f8db9061111ee6d7889b0012003400583bb10c22244449846b11420cb42398d85078e200c6388acb110e220c43e805f0052009c00e80db0642049c23d8197038a06045cf862d0706285c1c58dc718c936162358acb110e2244449832d00be00a4013832501b636f409348039596221c4488893065a00a401383cf04aa34b41ff80db1b8511ce6d7889b08d622844488893065a2b2c4438303170e2264239823106d6200c6c283cf042a0c8a6c2c89111260cb46d7889b08d622845c1870518e2220c43e801d142e31fc63287f10422367c193847b0c55200e01480270bc22e7c6c2857088e72244449832d08e60f3c191821f1b8111ce444889111260cb46d7889b08d622845c388990e0a31c440183250646039c6e58473043a3702410c3ed070111ce441887d003a31fc2f0856f143211cc41082209b970e641848dc5851a0fea401cdaf08d62e1c2d0848f1122224c196889b001a002c004889918e20eec441887d005a0074015813b01ce0c8423d856f0eea21e450c8477142e200c6e281e311461a8c3364dc5861207341cc827088f715b433d8dc082772244449832d1b5e226c23588a10e0a31c4441887d003a0c9c2b885730bb232bc2f0880f0ffe04ec4228dc51b9215542138a1b08f53726441801d0c4a31941cc8dc795c20c226c8c883003a0c2c6c885569b8b02bc04d4dc18eea22926dfc38b070536f60cb81c5030a364e0c08d928fdb0e6c0d183fc877736bc44d846b11422b2c443889111260cb4441887d001a002c00483c9071a36f446083bb0b2a22541fe81a3033a0c241858323064a0fec04b823304aa02ec403880d03561fb40228cb29b7b36f41ddc8910606018402f83730776224c1c683c91b5e226c5658887065a00a401383fd032e36fc0934dbd8ede2244449832d071a0c246d7889b07920c8c0e5820f18e21c1423588a10aa2220c43e8027001a002c00e8009005616841fd82d3051a09541198c7f11121784133856f0d2e11dc43c4d939122224c196800d001600241fe8ad30716364a6d9c5850ac936be004800b001a35b44584d91873231926b6c7771ad934be2c28b9088d7371423588b488db0b3c1f9446b801200340058daf08d611b46de4c3180be003400580090c12182c2ff8c31010221543c888b910c229161408a44981317fc618446d88d6224444983d3001a002c0048acb110e15ac2ce8c0906ce21bc196832304321dc4452446b9a5e22643108acb110e2244449832d1b82166c44a870518e211b41e7825507fe06a440a88170fd611aa638c32d07a203a4192446d9122224c1968d2f1132003400580091596221c6e0859b0e0a2254441887d18e21fa450b846d0ade15cc28280e7092a126421f8435008a36446d983089b23220c43e801d193f079464f4c719122224c1968d2f11322b2c4438dc10b361c1444a888310fa007423587e70fd606ac236856f0ae614140738495087e10d43f987db0732077c1844705873631c2235c00d001600246d9830b061202bc441887d003a11ac3ed81db03be0114382446b9106007421a846b0aaa125424b84e91b2201126ddc87d003a0c840e58dba9b8b0024005800d1b011c163f88d9f0e09370e0cb81269b830c0c4488acb110e15ac604836b04623702569c32d07922b4a6e0c89111260cb469788991596221c181888310fa018402f8029004e0034005801d001222c41e2839d06160c2405b8dbf024e065c1fe840115c20f4c1e783d1116a1dd443c8a73142e06ac3f888290b9e0b84368879a9b7f15ac4488893065a0034005800901b603dc0c48325031e0f246c9c38310c134be56588870b222e42604c029004e0024095812f030603da565cc0911420024006800b1122224c19688b1159623046c9889b01ca0e74441887d003a34a418483251a5a0c9c0e58b910ae6293c2c68d2f112a36ee69587da9b2700b4014857f0ac12b2e1ce8aca98130034005800918120c0c44880f906da224c1968027005606946dd832307fe083c169826310de08dc08380b51b25)))) (q (q (ReplayFast.packedGroup 6 0x30a2535c009187901de0048076947f00246094a298012309a03ac00900e900ee004803a80f3002403c403d801200f201fc009007d1bb600486ec934300245d348b580122682455c009173522a60048a6a80d7002403548a5801228fa451c33301ca02c452783251a5a15cc1938d370cea33ba450c4fd08c5226e05282109133165406848958b2a049a449c4f509c1224615182fc911b0d445ee488982ce053a443c29b0509220e0b4841e90fb0ccc184485586aa2dba401c5f307ae1e8a3c1c5e30c5516961ce879a8b43111421e8a2888f71c2c34444738ae614242b8446b842e320433c425d81c615c40bb8100847b08e4081423783ce0774515421181ca04020cfc6a70f09066631e84bc82771c7c6cb406187460c2202fc5d90add00b63c98554805717642b840298a3a1eda013c5c70aa9007628f86be80170adc005400d83960c22005c2b107f5002603088ab003a228c0048d751111002600680090016009c43c805f08d62942013c01d11460184455802d00561a2c336401d801a002c00480611156017c235813b111a22444498027005611cc1fd83fd05a6067c44f880311360074354823704da083c1ad847a803b2244449846b00be0034005800904ba11cc1fe819f113e200c44d878307f61684148888310fa0074437802905aa22642d28199110e166c450819d04221ffc3f985e109d613c43154211801a002c004846b1122224c02f847307fa16841fd8291033e227c3c18803113621bc16a8029113216940cc813b10fa00743f5880b008e02e42ac8655087a08f410887de8333017c23588911126220c43e801d01ca066452783290ae6142410881ab189a3232401c25d1122224c006800b0012162c2c3887b034a22823c1c05f001a002c004825d08d60c9406e80e7110e162c46245a588d6017c4488d9d1125168600680090016067c44f846b1122224c02f847307f60b4c03088ab0b42083c11b886f04661962014c78304ba04ec4468891005200ac2ca8b1e846f009c01586a904cd067e11b85a515e2067a2d2c473046e11ac448889300be0fec1468658833f11ac448889300be11cc1fd82370b420ac41fe8061110600742d2815b0fe220ac0cf82e1113208cc63d423788d6017c1918883100613c400e846b1122224c02f847307f60a441fe815b0fe2214441580610562067c1708899046e110c24d84970c5214ce2818532900711ac448889300be0034005800908e60fec14883fd02762234014802b0b42169422084eb093608dc444831b06b621ec07e83248b4b0034005800908e61684448889308d6017c1fe83fb14a6067c46045a188d6017c191419f910600740cf87f1105600a4015813b111a0c6c030878304ba224444982b105c208c41b885910b420674450419f84ba224444981a3033e22842c888868b4300a4015813b111a0c6c03087831122220c43e801d0fde1fc40d5881510560b84118823706e203e469781a91966226a239c13b111a00a40158d5a8103069458280638c661414298406180c22284006800b00122244449805f04ba11ac09d888d005a00a4015831b063a0e2c19283fb07fa0b74444835b10f6039407e88c50afe161c44c889500c622945aa88a308862b2439c849a80c70974235800d00160024448889300c2228409d888d00be0c94014802b06360c741c583fb05ba22241ad887b01ca23142bf889907fa03ec2c3889501ba067c16d8323043a220c43e801d0aae1564276843514550186448889300be11ac09d888d0052009c015880307160fec1fe82d305ba065c0d28889110e0d6c092826301b6083c194405f82762234014802b1ab60024005800d1122224c1e4886107a622d41e3805f00c222ac454870d00c61efc04087b718122912031c00d0012002c448889307a622d43ba887900c222ac45888a900c6228c3bb889b07a20f3c441887d003a22846c5879b1aca1b5453981ab00da213c3f7887103461c1c319867708e214c2040c7bf08e61eda031c02d0056360a030c731001a002c00487831122224c12e813b111a22c41e988b5005a00a4015831b172235ac0308d8b110e166c2c8835b112a2264564877511461acc336406180120034005813b111a224444983c910c222c43c48855117200a4015831d0e620f4c45a83c700c2018c07c8acb1862169437980810b421b02040c7210e46369404045a58f0600a4015813b111a0c6c448837111260f4c45a802d0cda1a8c3c1825d0eee2e1c2d24b919ad61e6a565c891112611ac4508d8b034a1e6c319873908011e0e12e813b111a00a401587830635200e09d888d005200ac18e447b90f60394194425d827622344488893005a00a4006800b001200ac12e83c707920f4c43088b508f60c741c588b11b161e6c40186c91ad1200e1c5800d001600243cd8da30f121b2445588b910aa1c3440186150c26020452282810b5e1b0a401cdb50b430df42d9447b9122224c12e83d3116a0024006800b08f61efc458801b0c4204ec446802900560c741c5889111260f4c45a83d1079e11ac441887d005a0034005801d00121ddc3ba8d6b0aca226c43c879b11321e242e885cf14e6285c0d587f50fe2204c42f82db0bee100452781a888f70034005800904ba224444983d3116a0f1c4588c310f6e1bd445c870d003635ac39d85230c8d0976235825c88e7) (ReplayFast.packedGroup 6 0x10043f882b310560b82418c78b11f201cc038806f05c6029456c830b07160e741c183e711f902060408924874f2c0c4948653012602443b5870d15890206482805d1222171c3de891f160624a40418881074e1b5c36a8b2d0f8223f405987f110a2294c04040b38166155a1d3c05d1222171c3de808311022b2432c86570f361114149878b0aae2b3405987f10fc621444188081074d1ef602e8731160624a45d387bd0ede1f523decba7124a1b2c32b8a89160624a43de8de10f361e2c1c5829311f21ddc0478091160624a41f384191816246449084330e62194c049808d1212359c45186af097e2d3448048a380ba2444041807100de2204039835511460b8a6f0cba7160624a43de8921124a1b2c32b843300ba24442e389050ace02943bb833f1bc52e9e49286cb0cae10cc02e8911160624a46ee8921174e23f419f8de10b8e24142b380a50eee378e02e8911121203940808625149d37863658b031bc224a25d3cc0b12323774490805d122224943658657151222dc0418881034a0d445708ba71202378c5828da30c6614141d08d99187614ac3f7817d1a81378e1a8843300ba24442e3890519ca226c4844ba780ba24443658b0312522bc42968af30e7618c431986f90b9a2e9c3bb85e5121137863c5879b11f20e2c3ec4ddf8df60b7a6eecb0316b9359e234805d122201c40378073121212342b7842f1acd376e57086589ba7072c32c4dcd98f61c22605cb0317092dc6048808f011a21f4186838b014a2dc420c4b0786ae357a57cc4f109d618ca571c1cf040d181636787ee8b1301bc02c8589002a0a0c0a7458980e2016c425814d05090176593808f012616244828ae31202163432485d70c0a2c1c02e47ab8d92296a02ecaf90f7e023c0498589120a2b8c480858d0c9217fc3d5808d00e6017425e8c0b08ba1384470891c9a1b056c1fe4b53814a0c2c06688f48fbb1f741704ae395c62c0c49486050eea2d4a571cae315f224943df8b2495f721ac3f74ae39a1a0fdc57d8ae3125118162c48905121215fc3024ae3967e2be42c489050126023c3ba87a712321924238859115c623ba6c8cce706152bee48f8af90f3a1bdc57d87ce9a1b24946e98af891c7115c4714af98b122414686857f1212164457c4d8586660b8a2c4c9250b122c9269ec08f011a0164097812d013a035a2c4c5891695320e19c8328974f22dc0418881168f0b645d347bb8da60b6c39e4589990624943dd85890f7e247c0478b4701263644324859b120217043ce862108e2290c2b9817d0cee22dc04188050df62d125a3c555168e2d2a2c4c9090b1218125a3c7bb086634f45a386058126023c48486050c912d1e047808d168e155c2b980a501b6049a69ec7bb010622042c4859b1212240423884350ade15cc2ab817d012e29cc65fca1b0cf5320e3dd80f9116e023c046808311023434641859d0b3624046c28d3d123e15542198443086a24542ab80a50eea24642388a430ae6036c0be8097024a373437a867d1612086450d87d70a4e1f9c65f4dcd8656247c2eb8919116e020c44087b7078e3734364850516a13736334866f04b21aca69ec7bb1a1a166c4808b2b1a7936164928093011e36443264d3d8122024c3b486c915922dce5b989148f772c0c49487bb1b09325619b8dcc968b1f9443185f6900b143464a47bb9bae23bc4928621116e020c5a2878712521f0c3dd88fd12420d440728a4f1a5a2954239817f100a34f2557c043069a2aba6ecc5c10aa9375e5b489089bab034c18e4dd391fa1f0c59245058a0a143439d4dd189be16c26c2c7751b09373e16e84009b0b24646418093011e19342eb8d0d1b9e166c6c24dcf99062be6049808f15f219326e6c3d314a9372605a88ee9b8f02544254dc385220fea6e0cb4d121136f60a6838690ab02440468071045e0cf419c833311e223f442a88f49b770e5c18540d9824203626dcc42715d136d61d283089b5f03042d34da5873a0c2a6c9c1591a1334242984d9180e201bc03985c70b8224442ff81569acf175c2ec8d669b1705342db4d87845e099a596c09301222cb23ecc091011e1f626c2ca431201320e48486051905360e21083e7078535d63c481569adb023c046806f1ad11bfe1ee86ff0f4535ae21986689ad304b4097809d01ed359e2d881569ac3130c6a884c4953702440478a9a9ab71b8c22a86bf0a3a10c2643c2f70ec9077619380e701ca0c8c0bd867908e2232c50c81ab03ba1f9c6434d3d8f3e17da67cca1519f1181e2e38555148e02dc303879a9a6f0a0c3624c8186360c5c0b68c809a5f0c5c690c3b3076a01aa659c31b062e19ac336816d09fa3206155806a98f71f944394a418d6e0aa452089a0946b0a0451a4c6f85020e0416786c0989b0d741af804c987b0ec40a2816e986318440a485b2985b15142c6864695e31b545784c29933a2e5c4c44025804a008c32f4c27868a0e742d28a47061200b43828607852a16842778606982b359c2d94c1391de0044009800f10f5302619683228f0714ac2e2878297bb068c2e4862c938b05b40684939938a0c8c192821901ca24e25e6c94512d22574464895a938b29444e24ba785b61ff2030c1eb00c1226e2198567034a226a301c4270add00260048602973700246904b91801235825c3c0091a792dbe0048c6e963f00246164acb8012)) (q (ReplayFast.packedGroup 6 0x1bc1718091011e21f41c5892514de0e7447c88fd07ce1062581cb69121224642388081122a1a7457488f09147017448885e3148521560408b728fb3105c0964589924a016602c890500ba24442e3807100de01cc3ec88550f121e6c3c581570716247447c8b2511460f9c1c0858914412bae19e88f090ab215402e891111fa1f6402c89050b8e1e1c3cd89290716017448885c7010224542ab80a5063a075c10088f10eea246410c823b07f20c8a42ac05d122223f43ec8059120a171c040891506561e6c1c5831704020cd447847d9966201cc038806f05c601744888059120a171c038806f00e61e1c3c48929123a055c2d2879b11fa0e2c1f387d907060e042c4c58909be1e9c2d8484b816a0cc4185483186622c4a02cc05916ea248202cc07100de01cc5b082e300b223bc1a5884b0f0e20c4494484b80ba016404089150ace11743be856316ce169a02cc0591696020448a8aeb03ea212c0608d670102245402c8b4b15d607d44258b03018221540eb807300e201bc5b082e318c62dc447e4aeb80e601c40378b6105c62c0c48c805d12222d2c0408915116e0244046808315d602945a9826d04c61a74351820f123e240429683330e760c2c1938323072e0e746a44b5386560d8447e839d16a52bae5a58aeb1acf0d8447e8c6380e601c40378b6105c601744888b031232020448a85a50ace158c219845d0b0a24044848471092a188c5214aeb9606246402e89111696020448a8091011e0234097826d0b0a165434e89091202247c238852d15d612525b0cb4b010224541008b61182303345d3c35b06352d86040891516960804581891911de2e9c33686a316c12e9e040891516062464477845d16c324043c389290eee370202ccb03123201744888b4b0102245402c801708ae2e9c2af856719ca161448080d1040219b434e891f0a5a1cec37b8b60974f020448a84570efa2d2c02e855f0ace2e9c10080cd0cda1a8c2d34ba78102245422b85670abe005c581807100de016403980d10b2a122c48e88d71ae92e161aa8316969723c45ba892116062464574833d04322d2c5b38908969711a4040891501260234238890108ba12f42ca8b3f95be23ba581c78717091ef63e38c528103377404047b983a2081a1d5cd73075502063dc808111de0174038806f00e624943de87310d961f5459f82e316060d8458c88f0960701cc038806f167e0b8c3dc805d0f7a1cc43ea89250d9624840408b0312522444048808f011a020c4408b4b07ce10641c5879b0cb2171c2e585cd03ae07a40f587e311e22034131820f06660c9c185809701752d2e5988924967f1ee402e87bd0e621f54492808111de2c0c494835716622cce1f38a9a8f7b1ee44908b031252247c3e088fd0f7a0d3c5a588f08f7b247c49287bd169623c45998693167e24625a5c925123e1ef43548b33924a247c5a5891d0ca61ee43de874518221d3c67c890116660204477879314a62414066856696671ee448f89250f7a1d145818929123a1d3c3608c110f8223f4490807100de016c02c807305c60f141a2839d0f121e2c185815711f2137c141858910960e0c1e38325014a2cca5a5cb0312521ee43e088fd12421e2c47c87bd0e8a1d3c040805d1222020c038806f110201cc5a582e3068a0e7403085a50f12171c2e585cd123a0c2c0ab87e318221b0440684df0506371c05d4b4b960624a43dc87c111fa24843c588f90f7a1d143a7808111de0244046807118160ce448c8659167e075c478835b04c608bc48e88f585061b023dec7bd160624a404980910d922cac3b347bd92422c0c49487b90f8223f404088ef00ba244419c88f50f36171c32b87bd120923d658189290f721f0447e892106720e7447a8ba7169623c25d3c08111de0244046835b167a09b23dcc921160624a44928c63174e23f458189290f7223c41a78b4b96962cfe10c867b043219e42858b03125222dc041888103ba2cfa3dcc339010223bc1ad805d12221ee4048808f011a19640eb8263041e0c9c06d8125014a0334698890498c7017448889250f72020447788b7010601c4037888100e60b8c1998c6311fa0e7432c85a503d6171c2e585cd0fde1f8c32b830b120a203421980a50176158404b8585121211cc6a04c63960624a4039807100de0b8c492808111de359c1b08c6311e1359e048808f00b601646c1842298c71ee458c4b2d8b2a158a44dc35b0b2a033459c47bd88662d4c2b347b9960624a43658b2d123d0e9e3658b1885c30f24631408181022c0c49482e10f7a247c1d387c10f72248402e891111fa196c1a8889b167d30ce1ce887c874f2c0c4948b2d0cb10b8649287bd123e2c0c49488b7010601c4037888100e60b8447e87c1165a0e9c32b8c3305c607a40f581e311e21a9c354892112020d2c578843701621e2c3f788f90fae1f641c58d2898672494581892905c223f43de891f0f822e9e59888a3875a1f62170c1d70f7a302c48c80f9160624a402e8911116e020c1fb81a50eee1dbc484833701ca040457080a5114623d418d831d06e20e2c11883fd08020b8415983d110522b160d584771865228e02e8911160624a43bb833712120204451889b0cad228e3de891f160624a44928b2d0f72248402e891106a21b5436b81a5010622040f4839d0162228a170c3fd08020acc17048a387fa) (q (ReplayFast.packedGroup 6 0xc62705c75d0e9e0ab2704c3b9076e01aa703c5b30b620514702c4d700d5380e19f83391261380649d8351132d34fe3288d3f0c8d37fe0fa866c9bfb0b746804dfb83e60c5a6fcc04d097909fe13f80109bef065c1fe4df58eb6192a6f9c3b1075e01aa6f8c789137d37be18b8b1d0639370e14b8dc29b8b0a4c6e24ded84ee0e026f5c32b063617b2520c0c11659016602c8a40989b01646264c8180b23202697c0591a5d32ce02c8cb2801301640044b9180b22e425c3c059170d2c7e02c8b1e959701645654a6b80b229aa514c0591451004602c8010801f0164007401380b2004a376c0590dd9268602c89a0916b016445a48a980b222a2026c0590099013e02c804e80d7016403548a580b222926f4c309061a196c0ae84ef0fe5379e0f58659052e0c226f2c78d1415378e02c806f001e004c008803f0d113786153820a86870d0c6944cab80b2004c6554b8f80b2184c30a8b8e9bbb01641008d450cda13f46404d2180b2348240ac5570c5a32a40ac80fb034e02e43fc88149a1318ac6758d08995b01640098cac9baf080418d4dc9813a03c24dcc1931371371e23785250931370600b801508ce01a41054d859162360e3c388ba9aeb35b45058d738f12277a6b6c7870f1a27726b5ca030f0e28126b3c6c50d7e0b241424cff85b633fa6adc0590022003c00988609a931ec435f4d3d8792343619c8b5099d30b1c142419f86c61f1c0cf4cc38a2a10bc2704c638032136c1434c0b80b2135c0358b9b827e16ca5c1c7f10fb602b4099809a96eb07d46154b7383262da25b8c145070d2dbe13d86c08ce31aa43384b69831616ca5b3c6fb09992d765398b5096af086410e81ec96970e7c16d83fa967f0e84686879a96671fbc6cc81aa965706fc3274b118096168a575c6a90ed92a6e1b38b38951b143c65b4a1985320be2494c0590c7a06f445a8768924b08941344921854e0e0248fc05909be135c0a2814d00d6290403b491d8a8a16643234919930a25fc1d38946922b25fc0f4894692232614365897e85c30cdc170490988862d5a482c059001e2e6a480c179135e17044e848fd8b6223c628784f30a9523be1df85b0916f05b41e248ab8e4227fa443c0590022004c00788b0910312343ecc4c1098613e4233472983ae2a22393c04b04d919c6025826a8c0f0b34037c05900dd08de18382368b4301640b2806a8b131c9c03f8728846f00843034023804608da2adc0230b41133601b8a18882f13346ad4341810e330a0e9c3411705024e16281d281230744443408f80b20044007801310f1020602c8011001e004c45f40738182028a038c059151901be0088b6e80b7282c5d589cc80b301641fb805b01262404040891516561a7c351869b0d1e24844788949123e246416e8589043208ec0eb866f08661174258805900e601c4037805b05c624141fb836b0ab234f46e4408d873a1b24041c66b00bb075c346405980b237744904059812624040408915010623c43518059120a16243ec405991fa020c478892500ba2444040891501262404351807300e201bc02d82e30122023c04680590b8e1b24440855b11de0d84136826b03ae083c18680a5082e2f5a2adc07300e201bc02d82e30102245405a8b130ab6075c2198670910301cc038806f00b63612041c08316551f66049890101022a5c48a40838106249207fc5e10add020e04089150126240434d891f00e601c4037805b05c60d24347891904320c9c191817b116e020c3c580fe862711742b340ff97b6298202dcddd1242016c575805b0656024c4808081122a024404682010d4609b202dcb4b11fa020448a80931202023c0468b2b0d461a6c34788f1123e246402d8b5d120a249410c80ff11de162c1ab87d881ff298402c86d300ba24442e388b70106220437c86fb0e6618ac3198177034203fa02dcb4b11fa2cac040891501262404494807100b62c4437a891d0b121b04455845d0cde07ec14283e715360c4c2b348ab92122c4437a8b4b11fa2cac040891501262404494868f123224742c486c10d4623c410c88ab06ae2cfa455c081122a024c480807100b62ccc14281fb115619bc2588d6c96232cac04089150126240434789190d462c42494c081122a024c480868f0d361a8c4788919123e24a45b0c6f714c12cae595892496bb024c480808119d224525a9c0a506312d2e02e8911010224540498901124a01643c386c912521dd448c8b2b0d461a6c478891f05ba086411d81d70cde10cc22e802712092cde0d282109657016436480931202020448a8669165611744824b2b8102245402e891100b2171c3648b259ad61552455c01503f622aa42ac39d0d1b0cb418440939bae2494592868d10aa020448a809301222cac3b3868b123211c433d8081122a1a34048885501262cac3b3869d11e21a2c10c891896572cac3464b3187a62c9e10c8c088d1b1a345934b0388de285a346c7751232247c02e89110a5a1a342198777121211c424a4ae7833a2b9a47cc33306150d360eb887c8483010c1a68240914723341c0468d8d1a020448a85890cd11a36040891516d2242445189210d321a3448f891916ba11c454948a39816020448a88a30cde1626364858891472c0c3be848f0d66020448a8201166e2da448489191606020448a877d091e1acc100825903ae228c494807300e2) (ReplayFast.packedGroup 6 0xe5c1c8895c9e27028c03a4f119df2221a787c9f714a2255a786c78b130d3c2e3c5897e9e0f382418c4e31859e38c2203c40706313bee3e38d189deb004c76ac0111d8534062aa89ba849b093476a8efb1a0219947578ef508ae2dcc7808f071dc23612783cf011d5e296470385b300f209ec1bd86c1055a1d2433f872c9e031ecc7804ef59daa34047578efb049a3bd478581931dc23c1c2288d849e0f3c2c0c98ed51d5e3bd476e8f069e173bd476a8efb049a3744784ca591b093bd63d98efb07de0f9c76a8d011d5e199412683c71ba229642d88079117e135c76e877519ba1a8c0478cab10de3aa619c8a509b07348418e4d019a023aa45b98efb1b063bd47708ed5049a3c242278d849e132dcc67d8f078d7e147c72d8e2e9a033aa45b98efb1b063bd47708ed5049a10cc3d687b50c2617fc50a86bf1d96135c67d84b11a013c165a0801a9a03221c43a83c71a02158a781c7871d073a0c5024d8396e63bec76a824d1ba2296403b8079110e360c76a8efb1e03381c13d87b10d813aa677d8ed5049a0efc7548d8b0b623c0435f87b51c5e147c0098d809e030b3c50a80769aef35dc4304efd801e004c46085ff1df93b9e76e8ee708c13bfe6e888c100f210cc2d885b31dba053c25884ad02c6192477ec0271a713bee77a8b7307ea3bd476a8b73144a221c76a8b731dea289477cc78b1ab534060098d39001e196c32b86cb00361da435482d310de07a41718ab1019e21ec0358d011a32020277bc5b10b6633ec75a8ea29deb3abc76a4ef394123bc63c38a069ddf3acc776c98b0f16282a775c97f1dd31e2c4f74ee780d2359a76aced51d3d3b96724814d11713b8e52c8ed30b613b8600785171b153b7e2e389b4822b04541314edd89ea10b42304edb9c120c72645cc8b13113b664bc8a4f125d3b5e45888c1004e22f276ac24d1c9205347698b731cde0fb45118e349da72e242168078922b24544ad4ed1866625c2767c78b130910ae21584869d9b0d6c18c4ecb895a13e42a349e1934a27844f94ec9801e006a763c70510d13b16506832d13353b0e00788b89d83075c1314eb5813e3a9a126c24d16e600447578eb49d7f26541ce89669d6b3afc1268b731d693afe1268b7300220b1c1678ebd8d823a7a75dc2cb1d7309f40ea4eb787da0fbc0084c07980e27fa75ac01107da39ba759cc0f1d631e3c4c44eaf859e0b1c3604ead92b228244b8834912b229444fc4eab8f961da2754c193031616d2753c165029d093603e824d00fe0fd41268ea5944a3a7a751c4b10ac53a8632b897e9d3f30944ff4e9d825604b40b480d69d3727fc4da802713c939fe73f89ce93c3290c4e349b193c226c2232c6130b69093603f824d182a0dfc23286650d3a1a2c73e4465849a006423286a508c613d4745ca231ce539de32d896b0d0307a44a8446588ca09343408e8b1ced101e20484070ed139de12684650d0239dc2d84e998f0e27fa340cc15028a01f400c86131446133c2878463096212d435487770d023a4e3df86468d0301ac1f381c50ac62c746b48ad903ee34ba232c24d00321a04352869908c91a0612680191d261a6c23084f51a6e1a047374e799cf6282a340c69b0c261c5c73c86809d27093400c83bf08ca1a4c7494e8f9d1e25c274bc07f1cf93a563c389f69d2716c430686130ef53a4632d89ee9d1f256458089f09d1b0be43e887689d17145c7394dfb86ba37ea744c35d062d3a1e4f78957160225ba742ca0b139a178c4f44e8392b227c41d38970939328144e485e313cd3a0623889c69cff26a452189f89cfb08b40ea4e7b93d6009c4de4e798cca01fc00c85b10b661de4267837f08c239d60ea86a3045909361268e751cef13747374e75849a39ce69b8e6e93c3171c4f04e71862e0c741ad80d29cdf27fc735c787140109363b78e6b0cca39bc60a845d08be0dfc1bd81450eea1acc0ea806b049a0ab2737ce6b0cca184c03f87751cde1a8c11681d506fe16ca737c01908c213d42d84e6d868a2942340c6650032118427a84f90b6a14841bf84890d020752735ce6b06f63052735c6130eea1abc35688ef182a11641bf814500d607c4156824d03a939a632b89ec9ccf05140b683869ccb1e2c4304e6394360c8a730c1450b66184472e4e5f8f0e38b272ece2d1cb71e1c4434e5980d6135c5144e578d821b7c45a8e559a422dc2729c2cb07e539460c480a101ed2cae3e58b2a9c9f17ec4e74e4d87b20f6c50b4e4b84020d5418f419b833618b40be81049c5b00447164a7185ee1a5413541dd843219e428581dd064e0c8c465847902f629c2724cc15171216da723c7690ec60af414c869d05f133e651488b519f1391622684bf09e610c2706c06b1c123832492c1f31249390e0fe831e9c8316145584e3f90520b7a71ec159068136ce0668db298b30d3c62c4e3b877e12fa71cc2eb04c538de26f86be9c6b004c45c4e33873a0ff2717ce2b1c5d38c616087689c5f064c28f82cf1c5b003c00988ba9c57147c0c982cf002138a63b58763054a0be2713c81f0fe5389638987c10f6d388e26f8d669c4305ac0e045338026003c00888c4892f125c299849a9c3f09ac13482a105f93876035845f0abd386e1a98e198086040a70bc2a105f5385628884869c2716442b14e11890615f2605c6011815383e14f83809a23367c6884e0d8192))))) (q (q (q (ReplayFast.packedGroup 6 0x34a7e0c0751e213efe3c5894714c226027dec75f08413eee2c88ab082b7056c2004fb98bf616c25c2ce0917093ede052831c8143028401d4fb5931225f42e389769f6706440c485b48c6f18dc31a8fb19c8e1b027d7c78f0f0e26227d6c0cb0ac53eae0658e12949b13745264fa985ce0ab27d3c27f1d01007626e801c9f4b25c41a2899e87870a8c1e14fa392ee1e2c4dd4fa18c461cfa08ac1151ddd3e7660b85b09e3b13742fe85b09d031b043038f1d0e59315e4f289f3134a315c74084949f0b16cc2db861317113d96027836d04c53bfe61c89c69dcf1cfc148873a94eb273455589a68cfb04fc03544a18f1625e208ac1150c2a128425a8a750eea01ec03e8665086636b42d984f5030205247b580750dea1af43bb87a503aa39f410786a30a92193433e8b59940627a44fb89cd16b2269a33ec78b12ea26044bc84710cf93016555897894eb185403e89c1971216c225ac61500fa36b42d984f517121c347b54115894212d422f81150bfe16cc74f8a2514ea097e00781431ef601aa08bc70d0f6d045625084b508ba117c332824d1d3e28944e087750eee2cd4359811704be003c3918f7b1eca0bac360806b0ac630140a1811484bf09342508665096a117474f89c10eee2cd43ba86b3022e289421980f704be16cc3d78f6d153f006c45e88c5113e2d6443c425f9d6a053c2b1816702c6097c2d34117944a1f5453a800f0e463dec7b286c10f6e024c2b1887f0b5e04562d38117022a028a53acf851e21222e53a888a938312d474f8a251d961284332870d1eda1b044e085b30f4e1da472382f505de0a124e0c70d0d823db47cd8f9d163d25560b38a9e84bf0d84092825f083112d625a85ff09423bfc74f494b88663a6a25ac4a1049a10cc3bb87751d3e289477384b1096a1a8c22d8b351dfe175c3d387af0b5e3db43608efd001e3dec15e806b12aa220c05180db184206e46b4832b129626ce2b889cc910705b4441494b8bae036c4e089b3165e252a7cfc0c31db53bfe5128ee708b616cc77f87a51eda1b047cd806b1f3b3dec7a54f9b80ca050c03b828493eb243448749559f363c3a464c98712aa27d4464899a9f373e5c7cc85c71e3d3e663c5897c938315c401389c09f2f1e2c4bb4f959382171c4d54eff944a09343db8723001e004477f8886966b2cd42d84ee79dba3b9c64580109dfb184c77e88b09f27106c20f836117613e465c48f6f0c261eda7c7c65b0cae1b3c713ce2703d93e2e2ac815f0aa93e1e4e78f75949e250a750c09d0075263e1e4898c9263263c527893098371de43ba861e94330d5418d44a19432128460d8ea09ecb322c26b8f6d0d8209d47b34c8b8d7e0b243624c1b8bfe3d4c2d885b3096212b41df864903023bda250ca1908661284645465f84ea3e3403b44a194323a7c32f8f750d5a12c425084ad17163d9430a8c1b08b210cc2b18f871f1601aa7c6c22303a93e2e2198f7b1f013e2647c89669f03003c7c04f87818a3e047c2c7231f073db403b4f81910e004478288749837119c1df806700d216dc60d80151acd3a862198c8b9d42322a7bfc1f103a93df644a812b06c207127bbcf770f353dee39182750d813de60a480749ecb3a7c2d985b10cbe3dd450c86ad096223bc22c84330ac63bdc7b285a1013e1bd435e807503e207541078ea10cf227da750cea11eef1e2c4884ea18f163a827bac697177233ec2318f530d7e16dc033871f031a3d2a32fce9f14321ad435784b11eea1de422c84331eee1dd432f8563018e033c33f8a3f18f201aa7bbce9f14321ad435784b11eea11642b1867f1ec9197e6458c97122225fc48a865e9eeb2ee423383bf00d21b14662827f1acd26c66038433077e16c42ff8f1b13fe195c4d84f7383fa0c5a7b8c7cf0c9a06040e042598632096418e4f6f8a322e2250cca191ddd3db613f86c09ec3331426b807b1ed616cc0c8860101463d847464f6b827e05247b0806a9ed33c544434f6780d60a1406280769eaf16c47ab85b69ebf33ec358870b0d7d3c560078cad1ab632ac17188751e2a347a50cce9f0e1a09345128f5f095a28643e087b71a321da430a82ef0d8200441424a199ebe1aa425684b11d3e1c3435f86c109ae0efc2b18f650f4e1da415e8a189ecb16cc77b85a1013e3d8663c807490c321e445f886f10c222b419c8f609ec73ad418e4f61879229427afc7751ea6175c3078f5d9eb21e2c7adc97512f2290c4c04f59939a27dc52189a69eaf063475a4f55896212b43234f5399f616c21e6c989079a26727a8c1e912dd3d3e17787689e9b184c30a8ef49e97003c0a74f499c122c1c5d8841e9e1f26245038957133a0cf41e48f0e9e8f0f244ca4f458bfa14827a1c01111713d0634c86a508c53c6621686c51d5e28541bf85b903263c6279fc3ed0c26004a79ec27b0d893cee4f88a051682282a446c9eb1412267c5058971111a250a79cc69d0d52118a79bc6c509ba397a79ac65b10e93cce4e6896f16ca25025c5c6130e422e2a798cc071cd13cbe13d870d0d813cb613b88b89e573abc13d86c10d8a13743964f2986fe16e2793c55511813c967868a069e3f1e2c78f4f23867a2942790cacd12853bf603b8efc9c9738247254f1f8aaa25da78ec1d500ed3c6e2aa89b49e33147c0094f178c263c42606cc0d13112fa613c8be9002122361ce888c9e2b) (ReplayFast.packedGroup 6 0x2a7e30785ff1d022a7a31bc66517ca12d409d8115049a18dc60d869b1e263cd61418bf103a93c4e5268f131e6339846e74f138e1a18543078e811eda231443c8ee590de35e444f4c1b896a18dc526866517ca04ec08a824d08661acc22e8c1b1daf3f34730c5af070518de5f284b5022a093476b869b1dca3bf427a85af1dba1ad477e85af071218dc13d819100ea01ac0b680a28c6f3bf42d78a4d071209ec14086bd00d63b841d88e6102da28fc31b85629dfb16dc1be86c49dcb293408a870d0bfe1b04765827b1cb21e9c1d88fb09daf19945f284b50276045412684330d6612c4256845d08b6293460d8fcd0b5e1ad4526838904f60a0403583b11cc205ac0b687cf0ca228fc30f8e8d8322028a60dc6151d02306c77e4e818c2a05345228ee097cb12d409d8115049a10cc2d885b31c0e13d426e827b17ca3a3479c838104f6052c52c82a71d02052c51a8f809d1b2f9423184b5022a381c13d85b3029616c426e824d08660e0452c82a71602306e5358c2b00212c064428875160221ba5f2c4b5022a04ec3328be50d3a1a8c2d884dd0b66052c703827b0d82181c37a8a590cbe3dfc740808f113e1ddc55588c497cb12d408a85b109ba16cc0a58e0704f61b04303866514b204ec2198ba711622f9422e869b11823a0401387a51eaa22f25f2c0770d821acc3868f36963f088c16844b59cde306c58f8115049a3e140a58e8d096a1aa467d8a2300221c6413e822305da0b4225ace8d022a306c58f813b08c6093425a8f4d04fa2f941c04e978e321f047a744b5822a09346f68277124212d2746cb1f1ce710cc7984ca392d626d454c893a963f04ec3328c1b19461a7425a8115049a39cc63385b7198a2c7c13b8381075e1dec7dc860d1d961f447ef4b1f828a319c2198b1f0ef63ee474d44b5822a12d473986130bfe1e9c7658fde9ce716c46f68b8904ee3a5a651cca31cdd37b62d885b309ea05140354ca3822a306c332813b08c609342198f850296328c2d886130bfe3ae400882230d66117474d4ca39f0a05140e486650ca610cc27a8b8900d601fc280828904ee2e9c73e8381041e08c4351838b075e27f4506896b064e21f4019832303de05ec40d8ca303560f3c4cb4c1b9dca045233fc14b071104ee7a48115049a04ec33f8a6a82773d2408a813b0eea2ee41268c1b1b9e13d42d7838307120a74035816d1cba06447894dcf9b16361260dc1150eea3c225f2c38b0d0108a675c822900212e9e13b81d48d0327f44b589ed0d0221f2123c24705a12c767a88956936f3f144db4a1980d60ebc6f6487b93f6265c6e789508d6b0a0c1c4457f9a422f946c1446388c61dfc76b8563018e21ec08a84630afe093435a8f530ede1dcc51f8463022a3b5c2bf824d0ac61ad467d876f1ce51ad606380cf0ede1ad243dced708c6163c2b180c7019e09343b781150afe1ad467d8fd88d6b1164690806b1bda36122bfc66508be1e046974463822a3b5c2198b1d0962157460d8cfb08c63d4c6c5806909f215fc43d8a19117233147ed87750b4e19fc30f807f1d161ad40f98ba68d6b3a3435a4e8b875a2c1a50cccc517721dd47ed861e90f7175c358887b1432075c0f98f3494331ac45d385a70c1e39ba43dcd3710ea22c445e865b03ae28645d38657117e21ec3c98b048aff3b5c58e84b1022a157460d8f530bae33ec6628d8b1f7615fc2fe8e8b1f961a547af85ff1cdd3f2e35a8ff110f6293c4624e8b9dae045458e84b10aba306c2bf8cfb1b163d4c7ea8e730bae3fba60dc66508be360a58eced70ac6033c7e5824d022a3a2c58e80c71fd23d4c67d8cc51fc201e460d4fe19a6e3d263ba8e6e963b033c332845f0d161a443ba8d2f1a4201ac58e87cd07020e0c14c8f489d173b5c2b180c7019e04541268fe109ea116466285b10bae3a2c03b88b100f2397c43c807900ee227c3bb8f2d948614ca745c1151dae09345588563019e031c7968fe109ea116402786b1198a3f8c7458fec9e5b3f8c332845f163e34847964fe388663f8c35684591fba34846f6806a9f973b5c2b180c7019e02945588115049a3f947f38feb0d261a5467d84631ea633147dc84f91f9622b444f887b10de23140728e1a9f9717f47e580110eba0bbc69f4feb849a045476b8fe70ac63f940638feb19f61ad47a98cc50bfe17f46c28ff183e6089475c4fe78ac63f940638ab11fce3fac67d86b1009e3d4c6628fb90bae17f47f68fef913e21e452188c49fdb07cc008827d04460bb41c0831104c53fae2b180c7019e3fa622c8fe09fcf3f9406380cf0d5a1164690806b070209ec13b8d850bfe3b8a7f2c0c7019e3f8e22f8fe19a4201ac796cf2d07013f6e2bb85b09f970044114827d0cfe0b4276bc115049a3f2c7ed84331b163b5c69b8e9a9fbf004475c8c2b057e1da27eec07700f201d47c04fdb822a09347e58d8b1faa3f667398d849faf052c30085b49fab17fc2d84eb99d7200427e9c14b1e8537561d68d331ba93a4e2ff8e929fa31c3472c4fcf9a6e01e47e6c6bf19161cb2796c27b1e593f2e27a83bf1a4219941c083831b0605342d0827b04ee3b4a7e4cf570ac52d864fb8a0316c2255a08ac1151ddd3f1e7ab8e49171201f475a4b29991629345944d479316351c4fc41158ede045248cc78b1232256a7cacf9513993f1650185c713cd3f0e18e831706be)) (q (ReplayFast.packedGroup 6 0x7a41a4865b087a2c6467e81d30db337a436c830ca01706040b181c0a0131f2c2a285870bf6191a803c5b30a8a163461689330e9e06040b18115038212f408c8560a00b11fc01f500389a601da800c0c70acd3ab653089469a4718042d941e583ca348c7764e8d8bf6161c2be4e058d921b4c368866f0fe207d40ff81551c0a359a509c59514252e1e1008b870cdd39b616f873e9b13033c2b34d2383ca3aca082c17d02ee0412330c33d128d13a6330811483cb3a3473786e3172207940a28d211ff507967468e6f17221b943718d230cc23624351814502aa1b247ff8e6d1ffa249c45988e9141625644cf8ead12e2281416e839d0d1a2ddc1e883cf0e7a079428384e90ff93ffe6f98ffb9ffe16da736cffb0f0e39b4727c3d31339362677981451c9e37cc70385b70d7613746fa8d8907c639727ffc6bb070d393e3648a0d1ffa27e450589a9133e25c41ce85a51c0e175c6c889bd0b8e290c7278a3c9ffb2de42eb8e0696f335ac3c389f716f226727fdca0b133e16944b84e359c6a16d27f8c5770abd3dc61d78e0e9c6b1f3c323859b1ee1348e74686dd1cdd32ae20d841f03720dba511c0c906e114de1f783ed001e288a232c145078908ae74681150cde11940fd822b07da0fbc29b8ba19dc2296229bc4d91c6908ae08a866f08ca07ec101869b1d1a14dc69083ad17421d6c27f822b0f4e16ca115cd21099e07ec0a6814b06fa08aa5d0ce8d19560e245d084f30b6d32ae0a6814b06fa1364115c69d045638d438c807705a2134c3af8d228a6f3d841c0814d028a0a1c26c806b00ee134c21887770915119608a866f0d3a3a344668cab040a14dc23287c11ea205143d4838888cb081400a88cd1fe20fb41f3837b14460be423287170a1e1da27f8c1cf071205140a58f511fe600443098ff09fe71c6417782d08a6f3fcc29b4cab8d3a233474682a703f236f426c838114470f1c1f683ef1955136626c8a229957023c6558f2319593fe600882869fef269c23889cc9fe71ea41c04ff18e2e1eda29bc387070205141f683e71d6e01ac17c87170a6e1da27e5c69d0e8a23343604ed787120b440a580109d1b04547e58e6f1fe63b5c7f888bb14b200747468eaf032638b27facd2107053fce69b82831fda135c26e86c103f201ac39681451d5e1ad276bce6f1f963fcc00e8e8d1d5e064c72d4e8d803a3f3426f84d71d1a3b5a7f9ce6f1f9604546b5878713ee1bdc33c820f1fe22964458828303aa07e47034ff189be10c435f851d1f993fb669b828303aa137436082cd0e593fae23f84309fd316cc2d8814509a601aa44cc5671132157a50fca1f00f13f9e1d78bf1174d3f9632384150c913f8e32684b70c953f2e34d8e6f1f8a3f647e58e2d13f226a47ed85d70c223f8652189ce9fb73f147ec8da71c593f2e7e58e6f1fb618443bd4e0d86ae38327e5ce6f1fb23f147e58da71fbf003c6554fcb9cde04547e5866f0406381a7edcfd91f8a396a7e5cfcb1cdd3f663888d969f973a5434e81151f953f563c389a69f973f1433785ed03ae23343c386c112ae25bc388821910fa221c191838b02960f1c1c24921924208127e2c4dd0e1e1afa7d4c35312813e9e2af8567019a169a0edc1db0426073226cc4d900f13d8e26c80129c8f178c45e4ba19742391a7b0c383070e0b1c1434f5f9a3201aa736c9f712ae281c4ce8e6d12dd3d4615383c49e9f16e40a58ef49e93004c0a585b89e8f1c643db4f41883a0a8c2104d1b9a3601aa78fcf1f1a013ce66908fc29e4f00447934f378a7a3d1279ac78b13013cc615182d09e271c3450a4edf84463dfa765c03f007615f2730cecf140537d66f98384983717f4300801297cb3b7c4f24b01875a0d642314a9f8f0e2d82231c381057a106a126c9ed134a25444b58acf1369045608a842d08c61dbc1264463822a10b423185b0936322247b149339bea1922332c2ad1c161d7c32646379e8e25fa231c11508c610b409d8e9e896b0bac20c825105a1118e08a842d0276118c2ff84b50c6e26c422787750d5918de08a842d0b6e051409d84630c1e17fc662861300263b2c3ba85d70c6e11344f046378e3201ac17487a70ed112d621984571d35118e08a842d049b04ec7374229875e09cc7d4413b998a29346458012822b04ec3b78e6f0276045425a824d14b216c42d98e0702960a9c3b784f51e82137408a8d8504523e9a126c4b502761dbc12681151602373c332824d022a118c27a85af077e33ec6f984b10c6d1dfe0b68d4c8ccb093408a813b08c61a7c77e8edd09ea16bc6f9877f0c6f35340b68562896b045412684b51266381a25ac13b0ede093408a8bd31e6104ee25a8115049a2f9431b813b0cca10cc77e84f516023a347408fdc8ccb18dc09d824d022a12d45f28b01086619946c58fdc8ccb093408a8e6117c904ee1268115096a2f94580866502763ce427a8d8b0b6e0df4361870d1b0904ee332824d022a12d45f28b010c6e04ec23186b1095a2a7a580cd370b5e1ad254fc4331dfa13d454f8e8116012a7e77e85af071209ec14086bd00d60ec40b68b011ec23b82332c4b5022a09345e98be5096a04541268f310e1a398435f463797ca12d409d8115049a10cc3328a4d0c6e1a743518c1b1dfa13d477e85af0d6a2a7c746cefd0b5e1ad41c4827b050201ac0b68d851d1a3b8260dcf351dae) (q (ReplayFast.packedGroup 6 0x3b866f983e3083d38c61aa81fd04c536061a28d909a4f1aa44d24c31934a294c4da49079486227a045c08b010e18ca0b0ce6f02c23bc2456ca6b12d222b445a84df1aad05860f2901102c23aca278cfb919f634d20b0cd8102c21aa43c389f718ea40fc7ac84f1129e22c453586b50e86052c81644f19faa241c3c38d8102c21aa427889f718ea40fc7ac896f078e1e8c37a8e31116229646188ee107c628344ce87d11bce349a718c28314d22b2c36084dd00ca1b2470386590c22075c0388eb89a4f0f1c49188e5115e02540a68a591862362c5428ee109ae151c71886c9116a302432b8dd302aa1104693503f89be355c81444f189e2058435481e5207e410c7f88fa6920f13c46c081e502c21aa48218d350f0e3d62042c08b010a241c2388498a087045467d8d5711693f560b086a91fa93ffe6f9901890d317c417b83550f96382420d45f18a8617c2278c1e502c21aa43988787115e248c4f789a713763ffc2218a6d052a294c7c584f110d1410610f8678a07f381c660c6e1198140f61d98f72a07713dc2d84d819b0239ba81cc17f0be9125e36a87991236229c4d289b50886174454c87f10fd221440228496a06f01e427150358c9a058c2d950338b6616c426b85a10acd40b67e2902d0021388e00c8e22a06307cc738502f917e0204816c7111ed940ae3e58a7a9b033604759502989be10c457a8a28a04f07c413c82aca04b137c46850238f9606dc53d50218f1625d26c0c5d71b02407e3708e06a00f27bc7ffc9a7159226ea723c4d71a6d36060b08e950bae381c13d8d8118f2391c7bf4d818bae3ea452c8d809fd723042e388bc9d473a8c72a4fa989be3f147ec8f489d4f05142dc4ea389ae1b1272ace5500d5391e37a8e37841e19e26d5cfd9002121962a1886499830ecc1798cc096df2dbc7034cc184f607f4156416182c23bc24b4ca6b1c6e22b24a7c14d14b22a141c486110502003a1ebcd3717a6135c6f943cd8e0236aa109c603088d05860f281612021074e26f8fea82c307943588e6f04261b6c39883d703a61b243a78751116a0f342f98161129e2c644b4416183ca1ac42f98c970d9237a46608c7502c137a64ad8b19128d33060a28ffe8be736240678ea2879b163432883ab82d2158a0e9ce951cde084c723811507ae079435886db0e6205841fb8eb30f1e1e1c457892312ae074c4b78b1d06922c6432d8de7061a0c24277815d0751074e5098fa91bd105863c38a33115e248c4ab899d0be605844b78b1d03a505864ab899d069e248c47288af06060f345098941160a069466083fd02c20eaa723c11503ca403435843d783ca1ac4737821307ae1b6e36f84d70a82116427f43d79cde084c2eb83d70dc216cc2d08c750acd0f5e0f286b11cde084c2eb83d7022a3acc3c386db0e1e1c446d388869a03021c04483fe926716cc6e890010ace3dac75348f387fe34841e390188db7175c6e88a591c0e339463c8e4711e50f5e2c685b3185a24cc78e8dd10e9e1d143e581630302045480381c11eda1584060803e8427084c74a4353801e32b20e9cb19069e0c240e9865b073613bc434423f8a0619da109c1e520220d4c109823f13ea2efc1eb823f03ca39bc3588eb30f0e28cc4ce8c7518920cf439886db1a0237a280ec43d03ba2ba236dc8af12de2c7458c8de70db537a680983c714a1370e04f831c87af08fc10981e51cde1ac463a89f5177e17cc4898a79069e0fdc398878714660f5c4b78bdd18920eac1e68d018dbe2be626b854109fd0eae3c787a31b861c041d5423f867a39bc0f286b10a8a17c411f86010bfa340457c8de89ebf22d47af50139c12404c5104de99d661e1c4ce88870f9637cc494c71105de0f8c494841e9a031e1c4914af98e622efc1fb891314f22be211fc1e51cde1ac411f8de90a8a17c43c38d011339406e69090198706404e1c08145201137a65df83f7122629e42a285f10e622be63c383d712de0f3452848c7834a2be431986d989ce195a109c2131d2917c636f811510c9084e10983538f0e255a109c35320260794358833d04250a4629886328427123c3c38923137627a410988c703ce0a446be42138be6244c53c85e30bce17a464982130ffd0d4e0f286b10a8a404c2eb8e6f18ea1b6443283530f0e17cc680899d079a0d3c2f84d01a02e2cae37a8a608be7085c3818678879b0f1c1e68d2107022f4c1c1827b040e168418e45f1922629e42eb8dc31bd227342f889bb139a23ec2f98d9d0ff923ee4dd84451a0223b6278865686a7151411f834f06a623ec59588ec847f02240428219047d405e2a287cb202a1b8468c501580d606f47f1500984f601aa479c27b18f228b446248658dbe403a36cc91314f21cc4479878712de26ec58e83490db20f5c58c846b0cb61c044ce84ef201221942f989cc922700dc01a867a91e723cc1a48912a0270794808c78713dd2cae2cd8b2aa01f135c27f4de98b0e37a2109c845042540362c6855e98eb10cc58a811487571fc41d58c75142d3b1e14d87b89b87370c4634de9843219ec194846901b615f2649c5e91925084e002821308f219ea67ec4450daa195a433c1a30c651b6e1a486db10ce1fdc05b830c8db307a41a4865b087a2c6467e8de70db10f5e0f483490cb62c64277846b1bd21c0443283d71b863b1a432c349035621946f386da9bd3) (ReplayFast.packedGroup 6 0x1cec6ef87408f3f25c42c38361037e012c097812d1da2029406d8ea1064a0c2c14183c71785154e4b888b3124e267c7d2839d0b4a0c2c276815f0aa6215a23cc1e502c2027450589f1140a2a240eb86af08f217a61aa85e7954e303a23cc1e502c21ab42fd809d13e231d450586af0f9e1e2c532898a813b079404e901081e301b461d882d1cd902760b0809d01e235ac3c389f71d0a273437b8a8f17d615c2078c161013a03c40f28ef30d5a1abc2f384791ad617a43c389f7128225bc4ff86f7151e0d2c63a87a3041e3acc0e983c7129e22c45e9828307162f240ea45e99d2a1bdc3c389e9128225bc1a58a9308d21e7c5df80b50ab22c4c56686550c461cea2f3c1e502c21abc3568ef301e2027423c8d6b0bce1e1c4fb86f70096162c63a8a930f4611a474c8eb3078e12f40e9894f0a4623c46c2873b0d9234da2f3c787115e239449189f713d225bc37b85e7066619e410f821d1bce2a4c64984690f3e26ea23cc4791ad63a5437b878718ea1e8c74c8eb3078e074c1d6894f17a622c223cca2f10b23a54181856b091e08c437b8787115e239449189e91282179c2f48c7518d22a4c547847919ca26ea23ccb09043e323c3ff8053108a3e3c21e8478945f012c74a858b0bae216463a8a9311fa2bf242cc787140502760f2809d2021211e56c8560813b3a540b081e50d5a1abc3c3809d14061bdc63a8a8f0f46083c74c8eb3078e211c59d8eaa908f17ec0e9894f1b0a0a0c7bf8e06813b05840f286ad16be0272256c649095a4032421c2231c7102760b08bbf0f0e280c37b8923115e03c40f28ef30d5a1abc2d48c7515262a3c2348509108625bc5178eab11f615b4423862106c206fc2cd804b025e04b425e80a5013a035c291855702aa3b9c2eac05710b21752517c92311ca18842d4856b1d1a036c420821f2071210e2eb8842908f250419f8e7090870d543c789891e122a9a420c33306490f3614181d481e305840f28ef30d5a28bc1e690111d2a1e1c501899d01e225bc1a28a9308d22de43cfc5d71d0a1e7c2c08b430af903c63c38a0318ea2a4c7588a1308d23a645ad8e0700d20ecc13d901b070e36f40c580f116f23a142c0857c879b079480881e502c21abc3568ef3145e210c74a8bbf0f0e280c54989e90dee31a44ce896f068a19e449188e5115e1c146f387ef10823a1475587a3079a200c1ea81aa9083123c2b58b790dee31a42f385e90356210416c8fa090873a545ad90110f0e280c63a8a8f1d62210c7428b789087083c74c81d314b2381c6c281fd04f60752420c5570aaa10f423c8843108e21043f282d904361cf43ed86cf015a1fba517c16103ca1ab45178b5f202138d62c68fbb0ac6157c06784ad1a7d28be0b08a2f16b7175c5bc4a2f9d2a07948088eb31c6a05847798bbf14b22d6c7558a79122635ac74c87870dee344c5498a8f1ba2267447d896f08ea083c6c2834503920a0c0ea8de70e0a075c5174b5b83ca058435687cf1de6161c32384a51d1a283406d878716b62672738c79f064938d675981e502c21abc3568e711a420ed429f8e3509ae39ba738ce6f14b237446c281f3050639c4733831c94cb29947374f0983fa07cc7f48f089de314fc3234eab8f0e2732532c1d314b23f8c2d98e071e3a36140c083b303fa397475d8bd282c33f6c0f2816113e2282c53286a918ea3aac60789f91352175c7f0860d0c2238b41f18a01207e1c444a78a6b11753aae0b081e513e23f6c53286a913523aac5048a0b133e3bc463a8ff112e23e941ce8d909fe327c435489a91de23e9c4f889a91fe23bc64de84431cf13aae53281611fb61aa44d489f90bf6273c2eb8a4294cb05845058a65181d2d7e63a900c94cb0794358848f02c225645058fdb0bae27c44fc8a091166249c5af8eab13d63bc42a8902912e228040f4834916321b6c36486d50dae37cc08a865b207e41144e786031b6a2992822c60d0c22411a814c9f113f20eb44dc8c752002339430f85170a3e280481f8a6911753bc67ed85d703ca05844f889f9141226f42e38c750c5a2804778897106924142778c3ad13723bc40a2814d116a40a481688ba9de30eb44dc830307ee175c1c183c707c60cf410c8e2d065218340b98815139d3aae5af816103ca1ac47ed85fd0c021f2c2a28e2d05de3aac4ac89f11de22c644b84eab85de1b2450087111d553bc62fe86011c5a0f8c4f883ad208a11a460c4b5f83ca1ac4247816112b2282c7ed85d713e227e450488b3124e1cc44cf834f18ea32f45af89eb1de23a3c4a18a131af625c2747cb05034a172c2e68e8f0c613bc62eb88b3124e26f467e85c717ba18ac747c7f110a214c4283823e96bf267c505900d0bfa18047168731137a28042f88b5f1a423bc25afc9f112b228241a788e91166249c4b88e8f184e154c5af4ef18be20a041c38e550b5e051477850558b2a2ac2829c6df1c8d41464f8897114a626a43548959163207a43ca8308a09f081c0e88ea2a09b1fbc3f881ab10a206741484fdb82c2282c6078a011c0e1b847ed504b916a40b2824c27b070d411e8168e2d11760a046de5023858e0e0a3a1c4cf09fe1d0c2904e3184e60e02434c2f70be221a4815902300e206f4718806a8c7318e40df8df8a08b107c31c81bf009a31d425e50438a8a3f8c32381810b3607027eac0131a713bc645a87111885)))) (q (q (ReplayFast.packedGroup 6 0x272076c09d01da096445a8777019e36242f9856319f61ac42db85b102ce17fc5ad85a684b303b408a82591b12027443480691fa121a60358cc10e1a21a414e88a490d307f463c86bf063a137c0638d7684b30454076809d0e1a1ac436d900d14261ee403282590f822bf470482f51a321ddc0e1853b096e108c20f856506560f1c1f480c7127232b23dcc5f300d5096604e80ed0e1a3344360829b1bdd03b604e88790e9e1d4c45a86e10dbe03b41dc825906aa29ec0b4831884c3003c0098a2284b31c3457e825915c6081c3dc86c709ba00441f48ff284b33b6c0b288830f6616ca076c09d04c21c3443c87770dbe1b8445a87510ea61b2407686a9155a401c5a1838b04b200642448b8b03e60c746408f5702ca094435d886884b309640618f5709be35da5adc0c91d992ab680d8a8f8f66381a511c533120e023a076c09d04c21c3443c87770dbe1b8445a87510ea61b24358848f144603b400c84671e1e2d0c1c58a8f009a168c5564a8f81922a3c18e4b438f362cee3c58fb4951f2b8c3dc86c709ba2a3c0b388698b6618543d982d1002103b63bb820701da01342d18b3b09be3d5c2db816710d12cee2338aad897a289424640ed819203b426f85b702ce0c72547ca8f063103b60648d770286028c2d980db01da175c59d4a8f86562a167878f351e1629e432b878b122623dc4bb901d128d288e36f86e1116a0ed472a87b91902288c18e487984c2027438688790f822bf48168a850d520bdc3b48a8f00ce28942a34a8f955a2a3a57ec3eb15f318543db4a85813a21e408a86b115f22a1455680651c461c3410386c1050a3e7c03b4a8590f204543588af91c1202743e082610e1a3d7c03585230ebe14ec63c8afd00d6382438686c11ef60a6c54280d31db52bf61ab84230836065c0d983e9110e004c0078feb0c6634e2556c3e72026135c59a4879813a1c3443c8aad00ce019471186c115fa35dc0618f9b1aee16cc05185d70c1e036c59dc571165b12844e64afda05a18547b585b2955b21e404e8aad151f3f443868c7903fa3f1436086bf1ef60a745474aad813a1c3408a86b115f201ac63c88791f8a1b0435f8f7b053a0a6c547c4df1aee2a166e1800f0c2a16ca431c7b310c521e6130809d0e1a2a140338065028a406c72a8a45078e0fbc35f82831742137426f88b1118221e4017882f106e22fc43a8feb0eee0ce44628f27087a2d72542c09d1fa2330408a86b115f201ac04e870d00d231e413d83b30bce40645168879117e21bc1e38ea894cb0fbc75b8013001e2302517d021134d2236076803a90d30dc418f4261813a1c342ff87bf0be21edc4a78fc51d5e1b0444683e71c12405c04886b1062e0984434494f8ea240d445a488d8f7e1c342ff87b71a923abc36084df10c716cc7b5837f07e121760658b2c90b71bec33c82b10e790e561ca87ee90b31bec3998cf1142d211e13d85e7145a22ea412c17303511e7e7ab85668bef0a34184455b8cb2156c32b45e992b60d2c49745e784f636f215bc5950abd079615382a304c505860a28aad1ca9038e26784d30919037e0fe806a813b07940b086ad0d5e3bcc04e89f913e2281450586cb01be038c32c878b03ae262c63a8e6f0332074c4e782b7117605342f38df309ae16da2f3c14d1b7a0e0c16383e51741074e0e988bb029a253c54283e507c638b22a9c57308ea11e650d8326856f137c21884690ade19dc2eb86f504bb234470341998506075410786791da21bd419183c7134104be36585c71512155c183879a81c728144f88a0b06aa2a240eb85e681bf027406f89eb02c228140f289f114161b2c4fc88e91166249c77986ad091e267c07189711f4a0e7432c81eb1e7631d42d285c70b96173418589bd0fe61fc4052883d0ac2111c2ca8581084e22344e7856f0cf60adc65740e3813a037c4f58161140a07944f88a0b13f23bcc35686af0462038c4a181a506a231d409789cf033226f467382108333069436583511bb623a445989270b8e02cc67e8a73160a1794599412f834a1b2c1a88ddb1166249c24785a90ad604bc67289bc825f0d4436585c7016633f458287ef0fe6141442d87eb0bf20416024819a81c7027406f89eb03ca27c45058161140a1ab4357835b1512075c63a8a13137a171c6d1838b14ba0c7a06fc62102c2027450281e513e2282c36589f91166249c77986af04621ab42d48f3b151231d423c89cf01be25c40f5855307ee038c4a1834b016221145398825137a16342b080a504ba17dc52740e394160d840df859b009604bc071900d1379038e05289710aae1e5c768830a81bf027450581e513e205845028a8903ae1abc2f4809d08f2273c50581e513e227e40b08a051512075c63a86210d9623a445989271de61ab424786af0462267c3e7878b1c6a262c4de8cfd14e606644a18351016604142b8856f01c6037c3cf87bb03c22d9a3cfc7ef0fe206ac42886fb0a5e1cea082c621091e16a42eb810515c2065c7f140b38ba202ca082c7ef0fe2216c3f485f7009204120ccc35b0b36012c3cf85d70ae215bc06d8469033204b23cfc59b06b63bc4697447983ca02744f88c75141605845028a891e7618843658ef30d5a1abc2d485fb0b0e11e44b8878b03d6262c2a98e6f03a61e7c4a18845137a211c2d9484595321e5c566482590ba218c3f8882509ce) (ReplayFast.packedGroup 6 0xb5445e82170eee03b4398879d13da27cc48d88a7136a271c4ff8cfd14e6125c43c89a4892f11c45558443159219ec15c87071f161b5c57d42d585aa1aa4247821701da2b8a16ac217013a1ddc0768aac842f125c45e838d013a085c2ff85b3185a3eec2d8814b028a1ac40e0864d0ea21d1c27987b71a4201ac1bf81fd0cc9085e04e84970eee03b439889ed13e6246c46e88a7132e27944e389ff18ea3e9c24786a9142625444378e01127632f42f285e1034a0b542e585cd0ace1fc40528a170202085c2b6867a85ab069465e88c70c6614c4427885103561fc416a8d42892f02740768731150a125c2eb85ff12912a3e008801310e925264fa8a8e892f027445e849710f22a14076873112362a3a24bca85013a1ddc07687310b521ac411889490c4227b44f9896b1236229c4da89a5138e29b4221847103d63c6c7c58ac91a22125c2ea4aad93da27cc4f289b5134a271c4f0847108862dfc3118f1a950b2a1404e80ed155a17fc2d88cfb15f327fc4b58997073a3602556c09d0eee03b44838949813a22f43bb80ed13da27cc4ff896b132e27944d289c715560d1437a80610f6e0f1c4f085e112912a3e4ff896b11ba229c4cb89b514f6309a45ec09d0f7e03b445e848f0d522a3c5568ae393da27cc48d88dd114e265c4da895114f63c6c19c901c955b1aa43a781150f7e284c49587771456159a547c8bd150b1aa407689ff12bf25ac4cb839d0d0122f604e874f022a1efc076895f150a29ec45e4a85813a1ddc7d34a7b97ca27fa4afc09d01da1ddc4f689ff12d6265c1a2806112bd28ae05285f2936726744f489cd166e25022f9c5f3138d257e3df8a0d13e6271c4d2895f08e219ec1908b4e92bf27cc4e38a731291253e3bb809c929327b44f989ff12d6246c46e88a7132e27944d28e3315e2302410f8ae6920f175c4f048c59ec6138a45ecc3113d921e62ff8fe30b66058c821486f93e6229c4cb89e512a224ec65e8e8e8be7265c4f28b3712750e360768e9e848f26744c4896f04130e346c040ed813a1c3407682090e9e1d4c3a888b50dbe091c43185f310d30f9c7ff48638bfe06f432645f3813a2bf40aa87770d9217cc2eb86131e220fa443189f510d20e2c5a188e513de26ec4b789cd0ae2039c2ad48698836107c655816304a216dc35d82d090c702743bb88830ace158c25885a70d6206e43b4c361084117ce57e87b707d228947884247841222d41238145013a1c343bb86e10d9203b47038a250b6e175c30a8e8109be1d7417180110be621d43548b1919591d761f68a6b00ed17ce04785330022241a123c2090e9e027412385ff129d091e2f982090d9203b41238fb50f163c3c35490068be7082445a809d0eee1b2407685f30bae3d74354875b8caa1e2c78746559bd225fa2f9c5b3027e0be677b8258848f091c24786a905f1091e8038a2f10f23c2c3cd8a8f14a60c1c4af4209848e21a404e870d048e1f0457e902d041204540768bb50276289412c85ff0be61aa43ad8655110d1d6e74b84b70abd19560078d5b05c632b443a83971a3d17ce04e87c10e1a1ac449c82f70ed109664a485b2848f03b404e870d0eee091c12c86a9027628945b785d70c2a17fc740902d113e40bc41b8885117a00bc43a882f118a22c41a2839d06120c2c6f38af119da078c6758ca91455091e04e80ed0412091c32a813b0c2a40b42ff8613176a1c3408a875b0d523da481683bd027601dc2f98a851fa11d6e35885470ed20bb47884655813a218c123c209022a03b404e870d0eb621bc1de86550d6226cc30986150f5a40b409d900f1e2201dc123806b018a159a123c75d14f609d412349b390de1d6c1048115013a1c346e885b3201e26ca547cf0b0cb21e2c3ca887d12b52a160a180c50ac205bc2ca81c694f709d470549b39ed6252675a85668cab03b443786a90ca921be04e82590d5221bc2eb86150c1e40b4740813b1fdd21be3868b6e84b303b404e894904b2381c740813b144a1854817902d110a21d44378d7b116124e649c86130a8d24e638687b71a923f1465348638e1a1edc6a486c11d5e135c26f886290f3155c7cb420990f20824354809d145e24e42eb860f165a26cc511ca4313ed26ce5218f348277137c09d49398e1a3f1435f84d709be16cc7b5825f205a35da45fcb4f1e6921e610486a9013a1c3443c87c105ee0f9c3b487b70c2617fc65386be90f303b404e870d0e6222fc49c8a6b0f6e184c30a85ff1fb2004c443800f10f124e67978a8e917f1c3439887bf1e5e1ea453586c10502381c30986151d02004c44388799fd620dc44288c1117e00bc4178c2684130274358820910d221e43e08fd11c461c3457e902d0eee1b0467482851f361edc74b82ef00ee175c2ff85231106028c06d89b3127215c47ca49398c563e6243cc70d0f822bf468c853b1ef63c42434c09d0e1a0f9c12c86bf1fa2135c1d89018841303b410486559e1e1e2c48a895b186625ca17ccf0f167625247878a851e3e3c2c32a87950f160c244ad420981da082404e8fd1028a1c3459a8fc50d823f642d984df05060be42eb86150bfe3a043d38769110e34e47f58c608413027412c82090be71c3463c8069166a3f143608f7b1e1e137c4318af91e29082604e8259077a1c3463c820900d2382c13a870d0f4e3f147878dd10b663dac78a42599e5e)) (q (ReplayFast.packedGroup 6 0x13a42a6848b0b6609646128261827e2e4446b900f1ed508ae07884e900fa0962099c4dd11a103c602b809d0f3a16a4356813301e218841158261115e239449189f705f21bd43bb89cd14e619e433b88ab08ea087c52f8e9f0ae21c8c443817116890be617c89ee84c3027402b86ad026603c4130855b0eee08ac24785d51d3e1c8c77c81b71fc5175631088ad1e69156e3908e9e84c3027402b86ad026603c41158621091e1edc1308f350eee22b457e83e91df10986752809c845716cc7aa8fe303020982078c13300ae02741158a03115e239449189f713de26244f480f113760be437a8c690cf219dc584821f0eee273423b847514be15c42f2886f142d0be64dd89891246239445787770f6e27345398e9f144a16c425c84c7133a34f421e8475085103c6115898900ae280c35782310d5a027417c86f50aa227dc4f789e912462394457848f18ea31a433c86770eee273423b84751a7a297c10f80f107b62d44420833f12de284c4a040f193de248c47280f103561b3c41c84470cad0be611589ef026602743db8c750cc908ae02b809d0eee0be411586f50ab62cec45e422b80ae0be404e81331e6a3a7c35787b7078e374451285b30b62062c75a84d71df2156c75786f305520aac32f831d12260254506822a85f33a7c04e85d505f21c8c77c809d0e461bd402b86af1ba216cc2d88149027e135c35e8fc100d63dfc10786791e6922f67858f771e6a1e2c3ca891314f2195c33b898511ee25cc4bc8477084e1cf41fc8d0c85f3027409987b716d20be22eac07d05f10f0626e88e084a30fac77c4133878227dc4f7809d04a21f0c4ce81331376262449188e5115e015c50186210d5e08c42d48777139a23ec5398339079234f46ce8005087a15547c78de70ba90f0679a809d04a21f0c09980570d5a1884247877711590a76452829d078122b63c5891312fe223c4c288f712ee25cc488897910b633f432b8a73067210f468683d10fca214c297874105b60fe459985d11eed21e60c2818f0259094674f809d0f4a0942437cb830d9e1964146873c90a3003c0088d7110e9125e1498db084a3015c3ea8133092e1abc04e885113ee27bc4dd84b90eee273447d8a731ba216cc2d884d710de3dac09f818102921aec3798075114a0bc41288f7e90df262449188e5115e221c75a82af10da25bc1998de718e61fbc3f881ab1c9a03a4420486d86aa3c1a428c0570faa04cc2adc3f70f1625fc447898511ee25f44bb8fb5151204bc67e85571eee12b614981e582ba36c2099ce9f00ae1ab409985b30b1a0be40c084ac8267154424b80570d5a123c3578231013a1f541fb877703ca280c4fb89ef131231d42d985b109ae04cc37a8723110e05c409f806b051203c2099c5b109ae16cc6e882f90ace157c7b585a10b2a0aa45c28ad881e327344f489ef0cee11d423b8c690cf2248c47288af1612087c52f8a1b01e206ac099881b1072026c22380ab03da3a42039c0eb00e512e61f483eb110d079604e80570d5e1ab424b87d50ab6079479a440f85e210620f2c8510dea1c8c77c8dd10b6636b40a4813f09ae1adc35e807500d604540f882f1055a103c71b81e50972157a428c2f91ba216cc6628181029204fc26b807500d63dac13c8f7f05e20aac128c25108311ee60078e648ab71f541f483eb081a1024009800f00de004443a803900363b04544449797e63a7a130c5b30b1a3ad42b0422b8f16244478588f712b625dc4b98b3f0ab5030e38c83e90f6d015e02b869b013a030c11585d70c26185430789e10d361b7424b8dab04c11d7e2af85670196169a115c09d00ae1a7434d80c30ebe1ac4115475f8e1a1b7451a8fa90d823f1414187770ea614cc0078ee5011d1d4e52c80748d631bb40a285b28187027435885ff00ae1a6c30786150c26175c06189e10e1a1b745da89390d823db47d88d191d2e0a12358c09d0d62030c3db870d1d3d1d3e2d9864d0e8b06040b18f4a81873a7c02b84e9013a1d3c33787450f821ddc34d869d0d821afc7e580910536074426f8fd100ee3e6c06180a31e1e036c51788bf16591d460be8b448d63027435880568e93133c03546b189d21ac474f474785c60e5c6ad46b18e1a1b7416a46658b66159c0c58eb485ab3abc076c6c1012219ba02bc2d500ae02740768b8f13fa125e7ec88b5028a29121c6cb8f0e320fb474088ac81db015c04e82d5071a2964076874f0e8a25a44fe438d80ae027416a83ed07de3f7c51289fc84bb137412e42d580ae3c9210bc8b51f8903b63db870d13f9015e07689ed013a085c3bb80ed00ae17fc1c683e70f821edc37a89f3138e0b545558d2712a1015e10b809d071a0f9c02b877701da1f0439889f31236229c4da89c713fe279453d8e9b155a33f42ab84430d5229cc4a88cbd05aa175c3168d930c550b5659587b680af027410b87c10eee03b44f989c700ae17fc61685b1134a33ec55586f515fa1edc1f3825880af03b404e82170f8227fc3bb89c713da1544398879d18ea0b54358848f1d3e0f9c02b83ad1d1628845d8841f0ea61d243af82f50f6e1ee42d784fe80af27cc4a88cbd114e246c4b58e77069207a458c8db508d61b543f8805710da20fc223842714e61c1c33b42d5813a085c3e080ed0eee271c4f986a9134a2aac37a8e9f07ce241c3db4085922e021447f4217813a) (q (ReplayFast.packedGroup 6 0x85a665c4df050601d265fc5990d3e1e12626c7c50b3215143c28c4d1ac132f61368269057e08ba659caad127d32b66a3878b16c12af61b186ab0f090a860df859d1ad1094e2cc87c50d4a1e142a28abd0eda19ac00882a104a608121b4c3690f0932ae2cc8d4e994f16642a2819f191f01346b04a7986c629e40cf4abd8f8a1a942a28abc979f0bb464747fb8f8e0d8c17b8bcf0c3e064c3fd4c0d81221b025ccc76b17321d925f7cbef181922f645e898899370d942cf8d949927003c0098c9297df1dbc64b41878b3e012c3558c410c3e06440c38bee913f003c0098011113d324e00888c0991f1a9c3b24c639ed604fc5c84b8d8b3615145c642d58dba1efc38687b70ec61afc16a85451db9069e3eb88131072069c273852d0891314e3f88c65199530c636781eb0cb12fae37d904097cb245c792402180422f9225ac04b0969097e0a4825e96670c9407480e71cc500960128b3297cb24346844bd58dae376a5e8c0131f0129e63e58a7882c3058403544b58b2a3df212fc4b504bd18e631e86388953223c254412d825a2ada231c3e308c5247e35d891e923b1f1c48e405985060162428c01310a103c630080f096030f8c580457f80d215fa5e1c3450fd9218e3e188628ebb1c8c3ae4bb59d0229625cdc1451f352e2e0c98f3e81871f040614b8786063b125c2c07f18c51ed63da8e2e912710b44494b838fe21fbc50b821b0fad2b362f28db68e4f0d8439341a7959a18ac31985e5034d02266778448810f021c044840096ff17940ce862c84371bec10d867896f31bec005867890931fbc42487d708ea132a381c6f9142d132e214856f0bc2132a1eac3d50e061e8a5b3c23718652d7e3c5899c96bb1b747e24a8f8b3e16c44788a8e96b726f450289f1139e27e44f5890913512d4659d820104da09a4175822e967707ec659440d881a09aa54dc59f15352cd63e3819f05ee12ac3b64afb8b3a2bea595c59d06be1e12581c6dd0cd219ac76e8cce95f70d9c3c24aef991602443624ae38b322a1255bc7c90b3a314a556c33715dd2a3e1df84bb085e14542464a858f8a15143234a7985ee09ac13681cf1bc2082c21182a917a1190e17b826b04da073c11782cd05961dac321842081a7027c0b280d2946b13342b74a238f1625ba4f0c48d097d210642089f692d334ec4f4494f9d0a3d624a4ca5313512426238890892733cd44fb49178ede3bba43ac00f10e924464d389cd11f62aaa47fc2cb045d23ee50186f7141523b63c5898a91af163c2af48c780223b2245fc443135122f63b78c0e915b269c2218b589157003c54748418f0e27e2076c0ed0ede2104776412d8f8a1a94353805106ca06fc2ce812d0c9e35a40c78fbc911706fc2ce812d1ad2063c20e486f862e075c5364861839e00f2420c0ed102b1dbc75947b98cca1eda331c0e506760c9a076c0ed1e49156e4e38a551275153619c89968a13029425bce030be50c064be897312f22cdc49742f98aae25da130c981130a251c4b982dd04c10ac629485090c5508ae27688ec826721044ad40ed9d3e03b411581330dea0be2099c0ed0dea08ac7df40f197221adc15840ed813a04cc078805704561acc5f984e901da0c0425b8f0f0dc61b943e1901481db13a403d80ed0dca0f6a180c09d026603c402b822b0d662fcc2748777096e198c5c886e51ba216c42d986bb1d6a058c0b381431bd63f8c18e87c30f520c04788886109420abc16881c90f16222c107898111ee251c4ad8973064e31c407384cd15d112de35f80ed09ae137c2ea85b2896b1c845ea43db981616c2158c13f0b6908ae09980f109d208ac6e88f1d0b6216cc26b8c0b00d6050c788807703ea09fc7c6413382663a7a0ecc5a31bf104ce07881d90d4604cc37a82b105f10dde530895685f3255c53089f6856303c409981d90d461bd47df42619afa251a0ecc0f109d2015c35982610266253c25a84e9013a1c8439180570d661bd43c581d902e2356a130d033045707fc63641d98f1634ec44788c31302261447b89750a5a1cfc39d86770cf20ac47028b02826708ac4ff80f109d2015c09986b304c208ac0998957067a27dc10c898913d2248c47288af1376253c7878a51139a0fdc1ed83d9064e039c539867b1c9a13341bb82f9039a076463242f984320cf419380e707b20f6c5748377099a15b40ed881484c30be412c41338456027402b80f109d21a8c099854d129e122c13084b5934e27dc4e6847113d2248c45789bb0ae603a40738b59144610d42f08cbe84c316cc1308258845703c402b822b096a1a8c4a7855b16760fdc7df878b1a7612dc4618981130a23dc4bc8c9b17b5156e02b84b501e21a8c04e87d50f6e0f1c25bc78b1302251c3308a50896b3a7c07884e9013a015c099894f0916235411584b7096a0fac1f4855a896b027407884e900ae253c11584b7096a01ec0768b9b172112d627480570d660274099894f091623542ad85b10b66135c2ea8b910d76058c0b384b48bab3db412f80768ab700443dc454f86aa2e1a25bc0850faa28bc59687b7078e0b543648b430716283c7cb8f99156e171c2aa8f351486342c21a85e116a104ce03f84dd02661b1c35f82850dc600642a78b8b0eee1222115c0f109d208ac12c84e905f23a7a254c8f71b610be665085b3096e12a4130422b813a08ac3bb80f100ae) (ReplayFast.packedGroup 6 0x74041877d17ca0d7c2e3887707ae23042f1897112b207a419789491626326c4a148c1948622dc64d87871ee922de3c389a890ef1a9c3fd8dd1199e381c2d986e1075e052c3c3904686bf3a1468f8c9b129d061e3b7884101060d7c5dd8a3b06b21df45f283ad06320294698818687af1e1c4f8418781060d7c00e8bbb0efa2f941d68c0313de282c74288fb115a347c0c38ec707020f1c3d1435f8ede007451d8bbb06be171c3c389711d062d6c0c38f2086bf00744fb8e8511f6290c4d38a4f128229844ab8187830e22da00ec0830efa2f9400e8c03075a07ec10183d70d321f1c3b78b0106be3d846b8814d0dce2b1c334876308aa01e4397435f840607ec5ae8d090dba0d7c43b8787117636ac8234877916236ac44343d78ede020c3be8be5003a300c1018359075a0c6473783ad1a9e40642d083e507c639741a3c4dd0b6d00763b78083003a1df45f28e6f0d322d7468486dd1fb219ac43b8b03119a326c5d484511be636f459a834719260f5c46043478dba19ac0eb878712e225641a38942966b221c45883d787ca0f5a43bc7c70d320bdc59a8c5b0ed900763b78e6f0ede0074420440d828a2e4200ec01d0efa2f940418787081a256410c878712e225641978d4f1be640641e38322881b1a84041877d17ca103414181f51fda2ff45c88df316e110363be8be501061e1c6a78df320320f941f18e2d045e137420685d70b6110361b186a11cfe293c4a188770096103200ec8fb14c2255c041877d17ca1a8400e8b91076205147fd401d8cd607fc6a78df300d64064637814507ca221c26e801d0b712b2e6688acb0a65020e3b7808314290d7e22a8f192035020e3b78082842f29647f488b8810739bc3be8be501060d7c660876f042d33061418d811cae1c3c008814b070e414c6904c538f0e349a10bc08306be314c3be8be51b02330410b814d174235ec6c98dad1afa292a6d6cd2f09ae362a660c77d17ca020c1af8d8106ba330410b8ba11b563a2469786df09ae3bf26d5c14d1b2636ac18a89b91c0d36ae0a680a3184229626c9c0bf01d6028a10bc77d17ca020c1af8d81042e36126c0c7110502395a10bc4df01060d7c3be8be5198a085a693cd271339085e00983f3042e019c80d435f8ede0d7a668c75d00223adc6684d7d829a348418884d7014630842dc4d7b9d8e081c1538dbc86bf314c3be8be501060d7c1418d7b03aa35f411682cb059a26826bec77d17ca3a241d983b5114a305c7034d7b8efa2f940418c5306be28ec14181f303ee413c72a86c909ee29a460b85b5029611b45e9838b16c21e1c3cd85c713792d865b08a0a86bf1df45f280831afa35ec18b831d06be034c1c3838305022dcc1f94d7b9a420ecc26b8d7b1b0a053453185b9003a3f326bec77d17ca35f41038ec705520a9c79583809afb1df45f281fd1af636140a68a631c0e007430f8fcd1372135c6904a6394c61bca6bdc4df1af61bcc27e8dd1198a308c30f4d7b89be2ca2629c76f18a51d4e30a875297531b9c5d44d7780ce01943774d719a4201ac0a28f609a8f362c45d4c539cde1df45f2808318a61a6468486dd1fb219ac0fd8d472036348478c83f313721d4a6a3c4d708aa373a629c0830efa2f946a48d4f20360f1c6298a3d1a8e267c3c3899c9a8f351c50289431bfa2562629c35f18a5353e37184d716513526350835d1bb9351e2f18d43949e31ee3c3894098a7348469783190406032403548778d3e21da5d2c6e31ca9292652483f296f719bc08a866a81071dbc0418a159d56273a041c0830ede2102041c77d17ca28f45bd876f01052436439870688c324343158507031b31ec383408d873a1bec04385a50e6a1ccc36986d107f618ac3f88d0b195d020e5d2818d0106314c230878712e2281434c85c7011a1692230c77d17ca063404186f511f63a1434c89ff1462342436e8b5d1fb219ac50a86c1110e11844668da7030e347e527894098a71cc437d86f90dee23ec4b885c7124e23a44598b7f0b4a285c36986d118a5020e0418b7b933a1e1c3b7899e8107347c3b78d4315562e940c68d2716f6171c2d289a90d921a7c0414d4396f625c2041c39d010534e62968b470e7d349e5058e85162d347e3be8a3d17c934663eb88390111344623a86769a131a646694cff828a0e22547c1cf045d22de3558a8e90cf219c3f843d585b21cf20c6c18d12de1e1c3b78970831b06343b78a3b116e27344fb89bb133a22bc472892311f627bc5018a0b1d0a2f741ea4cf1910e339e1f78cd090eb21d466888ab0ebb1d740a68a4499a3052c35a8aca90eb0fb475b83ef002621d2565c07b0c2a200c3a94a6587da0fbc040480389be3d223aec72305021d7426f86c68f070fb453243d58ade11dc3c183d5100606ac67f87ee916f1e1c51d89bd133e27c450285c7073a368a0c6c76f19e206343b7877d17ca339c5058e9909ba16dc0a28216831b1dbc678877d17ca1dbc565861f031a06440c98cd114163a6435a8cc509be28fc4dc8d4b116e028a565c76f159633c64b7878712e12b2e3b7877d17ca339c505899d1d0a3a641e98a591ba222c43d186f5159601947034ce78ede33463c3873113f2267c4f889bd13d60e742e3892711d222cc4e78557199a2dfc3cd8d6519a21b543f785e10356087c1e78c0899a3290c31584eb173a0082667c4dd1d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e26f808286cb2dd4535436380a2007402c869f01b2093461c85fd14b20d8c1e281f51aee0d943368bf108b62e9c03543c5972a0d8a1b2cd77040d0d8e50f845100f10936300814b0dd103660968c390bfa0362096c6011005016600e80510d3e016459a812d00fe0d8c05a8017029a23046a58389078a019c271824c816b0d9413e8381071202d40a282070cd50d8e03f8281159e0b341b18a9d06c90d8e1b18bd286cb3174228807686c702d475c412d8d3e2cd41168e5d0bfa296406a8f1d1cb9036626e840c81ab036409682a108a2116c33380d500f10a86451866c825b228c33540d981b219b43348d771ea10366228845b00f202d433580d5974e1bba05ac8cd19fe3d4202cc69f003a16640258afb06ce016403d8d690c7e296407b8e9c80b3387c11781f517e222441364051922e007402c857f016a300c1d6835906320354028804f01a60e1c76386a706c5014655b888b0d4e014206ac7c506b203541f283ad18060d940fd820301a63d842db8edd1a1103561d68a21083a06fc06940b58afe016400e87c501aa0f1c1f283e3016a0364028812d152a190c205870f203e0a84198440b92d6271c5b2893a816b00743e2869906ca013c1b180b50bfa03cc19840b5816a324a198c53d0bfa1dac205864c816b304c299889f05c60d4c07280b50662386206ac05901aa35f402c887701a909361be85b681ab016400e80d50afe122406c864311522a54387824c8913007434c8ab7009e0d8c581872f0bfa03ce28c85b081ab016400e857f01aa036407985f104990a8629e87c51df604547f4864d091206f43a1806a825b04b430082a08be317c47ff40f3803a035406c87c5156e190c52c86e701e62ebc54a853d0ed61d8c17a86f11fd2133c59546e78c86200c54a853d203e1d8a321c5fd0c022a5206cc7c50d4e29e457d804e81ab00743e28699156e013c1b180d50a8637cc06c88a318a903662a18df30dda1d640de8145110605ba06ac7630dce1bb46f981bd028a05bc3268651083a348c06a8dc90bfa03621b1c7c506c6190c0cf457f80b215fc3e38d811cdd2c361c18381028a05347638fc2959f0a044d048779cde0a043608cff116921be0a282068f8f007402c857f159e1f1c2a1853d166a0fcc00780130022406c45c47c78f8a2f3a31ac2a91e7115fe2bf863510de21dc4cf89f112e225641ce87c716192f3e693859d0c8d2cae2448f36959f17f43008e5c952b0d4c455889f19262b3c17148a980fa200c397463580b200743e286a715f6013c54a85fd0c02397417688a906ba1e141358635059a1daa454c059003a1f143538afb152a175c2fe86011cba013c2bf8b2b078e22a47c34b2b8f8a0bb43538b2b179e2f1c62d8d4d07120a046ae4a95803a01643e286a715f6013c54a82ed1a620d74135826d044607f452c8cc09a63016454a82ed00f600743e286a715f6013c2bf8d3108da394c5e78bc704ce0aa470386f09a63016454a801d0f8a1a9c57d804f1a6135f63888e6e9a630bb43538b2b179e2f1c2d98c5b828a01ac1038e30965701ec03f82c90c0e0e241c08267028a3d4254ac01d00b21f143538afb152a30e429e8d269577081c1c04a95966a0072454c7871e651ba652c80f3032a06c46a6457f803a01643e2869918b617f43008d3116563254454857f08da0b041638a950eca1ba472a457f9afa051406986ed0afe01ac2a18abb152935f61c183891a420af454a48a98c021a643e283690c6a22a42368d7b85821daa595cd31003a316c30085fd00b21a643e28b2b16063bd4454846d05822a543b286ed028a16dc76e84e300323172454cd7b028a22a47a888a29af70e2413e85b71dba3172698c059003a316c3e2869915f618042fe8c391cde1b747ec4d278c9a402c2d94c5b98b60162667ca5904fa09cc660cfe900ed3256299889f011e2d346094c5b8d3216cc0a286ed0cd23b742d84c39810214cc7168c951825016602c891698030b9c7704365956e0d940df859d1ad21a8402842a186ca0a82445c7c906ca222a488c27b17221b1202cc0590bae24443c38e7e97fb2d944a14b7196b619a427b806a8b6b0d940df859d025110366e88a591f9e10342da4059803a369c4888e6b14b216c478e8e0716e2004402c8c6f054e3fb25d4c6e51c0d2dc66e88d8496b719b41548668966b052c6914911922227da401c8030296296435a8074900701ec03e88029663019c03286f281b3053400780a3118205b406c4b13914e237448d87fc958f2a244f8494f92de20c44a04949845e09aa4a2c1451183408c1c348b793ee25bc4ce8b3112ad21de3c3886f937627bc4d384431d0d1fee42985308a97130c26084f90a951f1e196833512890d7e1968324803b1dcc00e420d854e0832103c2ab0789061e1538c6e81072ca420685b6803b1dbc50a876f17760d7c04183590efa2f941d68319030e1f1c5808c03003a081c1eb838701a6326c3fd89ed10de22da1ebcc011d8d081e1ac83ad180633041eb87fb10ee081c3708787108d1fee4f785e390de269a1ebc359075a0c646018c9b01a60e1c3fd8ec686bf1dbc1eb89f307ae020c0c389e506be28042f18a43116e326c61c43d787ae21023fdc7c705ee1a9c1b187fb199e381c2d9806900ca1b841d7814b1fb21db4211806f0a8e19c40e143d797761df45f28a3d030e) (ReplayFast.packedGroup 6 0xafc2d8807f17121dbc7d3884b07d2030c2d9877514b20514667830f0ace157c5b88ad90d66048408d82eb05ce3fa445c8b75163d0c3e15f884b018616c403f8b890ede3e9c3ba896b13fe021460385b3028a29641f483f7055e01ec2b3855f014a2b64090811b05ce3fa403588b909ca169c1c5879b147a364418785cd114e26944fd89ed069207ac5de8af290971ddc3b782bf0b6201fc5c487af9f4e2be23a9c0cd063d1036425840c857f0afc30985ff0eea1dbc02b87a70f5e2e64307875305da3d32425c613028a05b42db88c10c8a138a3e3c2f304da0aa43b3475393e6271c4d28d7912a1169e008827d1d6e0e0215fc60f0bfe1dd415f843318ad0f0e1ad8ddc857f1dbc30785ff13fa0afc7d385670abe169c08d812101961e9c3d98af9059710741e18420857f1d4c30a86130ede27f415f84e918ce115c22f8e491b16051403588b903f2004413e8eb71fce19ac1c082cb040d0afe3b787750c1e17fc7d387b30f4e159c2af85a70182048408d86130916185457c841d08420e2c15f84d380221ba215fcfa709a60af415f81d503ae21f44b544d38ace157c2d380c109a601da3a9c7531d3d1e064fe898312d608244cb47538ede1d4c30785ff0f4e39cc7d385670abe02942d3811b024227f44ff896b066636946c88d07132d1d4e30a861317160fb475b8ec28e87191476a44d3886216bc2698df504e61d7c035424585e2106412282ac8e5f2ab44ce46558f16195210ac95f115e248c47289e9139a269c4f7899d12de255c6048b1d0cb62f0c638821508821ff2374c64511710b9e1d782e708311b9e6d7855e8d3f27bc75f8f888be317c44ce4635940618d44cc4699875635a2327cd510a95191630986150025190e309872104b918fe007801300710eae1d581c487bf1d743a9888505c605341ef463d801e004c00d42e584ea0b94168463996be25ca2f8c989079217c231ac93d13ce0b844c245f1931226744f48941190a25ba2dac78b12e516263c585a512b515fe67d86c689130d7481e4465926e25fc55689c2881b3e142b3440b910603421efc61315050f1638f86c686d31dc4041436393862d9449b42a19e4226f212dc27b0dc21b02129c6850ecd09360338bf6845b137438e8a68825b01fc03e8f630b61020e3b7808282471f143538afa81a701a470340838ee6014202cced707020e24151846480a3245c00e805100b2020c64d86a5194e17f448e4083803a01643e480510b322af40418c03075a0d645808e17197e108c18c8ec7037e034c1c34083803a01643e480510b32020c1f283e31cba03562fe85390c8d020e00e80590f9201442cc8abd0106048c37580d50bfa180472e812d045204543c084631be613fc32880e30c7108a63e48599157a2adc647412d8a7e18f46f98c01128a01aa06ac059003a1f2402885990106048c375858914b23bc46f985b30702052c0a288d300d63f9c1148d8501aa3972091c059003a04b409185d70bfa39741408a9d01ee0e241ef85b51f0e350c7554123803a014402c85990f923bc47ff4083803a01643e480510b322af434f8ab7009a020c09185fd0c02358429f863d1be6107c1c082bd05323fe2091c5990f921a7c55e8ef11be616cc1508381028a1144466806b1ee23372041cd4f1ffd016600e80510b3201643e286a50a8a048c0418c4d0bfa2a12091c22d0c020614327408381060074028859900b21a943e287850a8a093457185fd0c02358409186a51566096c61c876b0eda0b246ae8aba849b1f1457185fd0c02094c3768145195605ac1c14083803a014402c86a50f8a15140418ae30c0208b62368d7b07e5020e00e80510b32016435287c50f0a15140968ae30bfa3584041812386d2048c65540838d4a2acc12d8c390e221daa02cc059010639bc00e824d045a0d8c69086f300ca179c31a436389ae3f5c23683f3058e1b1a126cd4f045a1b9472a82810d763f5c1f940838106016400e824d161a34847378b6109ae362c1b186c90f0e28144cf895915ee1bd453588bb1ba22b3c60d436389ae362c723813b1b09093602c824d1cdd0b2e6908e0f0ddd09366a7901a8107016400e80510d560d746a480831cde08b412682cf05820b2c16382650d8e07f426b86f2845b3abc79583f301b31804703408380b20144737801d0b321aac041901b00d214fc26b8e071e3a3f342eb84fd097611a43c3856f139d020e4ff8a0b203601a47fe4059803a014402c80d9045a0d8c04140d980b20f1c06c878706c90d8e02c83c706c60f143c389f9133e25c45938958878b22dc505436386c639ba1b2c9cf17fa25c21b1c01d00b2014411680d906c63abc5c881450b66175c3c38f8686c7007402c824d966a0fca06cc0d9141508b62cc804b06ce21e41f9807f045902d64f7896f1632255a02cc059177602d44cf8a0b12e2250c1ce884a816b01643c380d880b302d403d807f00b2014400e8083045b1664355804b15f60d9c6b086451ad102d605a8e6e81b326741e98f3281ab14e423e8f631e8902d600e812d1cba17f426e8a59016a36145e986b510de34da05ac01d0bfa3742041cf0316c1016600e80510b321a7c02c8083009a0da406a807f1ac218ec52c80b481ab020c02c801d00a21a7c06c822d049a30e42fe8a5901a9036602c80d90039020e1b18e6f05020d940418a9d00ed)) (q (ReplayFast.packedGroup 6 0x301c1f68085040e08342068d4c841b05340a28899086639a2103c06708b235340a6889882930fa439187b6823f2e447bd40858ede02147928085023e1dbc3ae81218c8602466738fde810b083408f87750ede16cc5128dd10b62135c042870d00ae14dc161848b0dba175423c4085823e08340488dd10b661dd40428121040e03b40a48207023e08342d884d71ba228942d9825909421c8c1bf44a1823e28941068dd1001e00447e0437f8baa2e4433381431361081e08f820d0b62135c703901b0dca3c02090c085023e08340488dd10b661dd409080ed040e05261ed81490dca085403a42078eea083409080ed023e021404885b1144a16cc75a85630b22081c39186b7110e356c1718c130cd60d2c0eb8a6e840f024410685b1024216cc75a85630b2202146b18775023e289426b85491ba2081c49c878b12ea25e45a6892e840f26244e68941110e17545c888630e5d0486106811f010a28942d987751c0e1d740a5827b0dca023c44f86c10eee1bd41bf4085823e0244512820d0b62135c2a48dd10b661dd4278812100f605c467383db029206043a7828900ea19243e181c904f216440428207060607dc3d281d51cfa24e470186c1041e08c4364840b1e16196433c867b122607b4285881b03560aec191440b934e2a444e64207841a024408f8a250b62135c2a485b30242060432485911ea633da090c20d023e02443ba84f1144a04847dd848b0eba3252090c20d09161dbc3ba86ad012213c408f820d1ba22894703875d040e2ed466883df10ea09ec037808f113e18fc2998851106e20bc00d8333074e19641a981d704ce2f4455582a3086e1be41c083c716650246106811f0eea1dbc090870d00ae102c29b84a10dba2d746698a310cd61b0478985b30baa024229bcdd10b6216cc26b813f116a3daa250c12108160834245cf5304b111e6606866a8817047c106830f8e1a0b0e12d8e06857f080c6364207823e1d743218cf082431ddc090876f040e0afc18782c320410d26072833f1a5a2b12187c775040e3cd415fc76f02421dd41988b58840f0484187820d023e1dbc7038069076640642f383e707de1f541a4864319a2004c00d8777023e083470383b300d240641f78643113e3f54296876f0a6611c415f41218eee081c09086f5081629d4810878b0dea3012205c775040e24e2090c20708f21dbc2058775041a0c3c08f89391e220fac25090210f16122c4be8979130a256c238852d06661254219812089433c44245896f16b210cc199812191aa0482165c67b14be2d3a090c5b10b6636442b3855f0596135c3a2813f0716168406881211ed60a9420c4479944a047a205c777040e28bc3ba8207081624e437a84790f16301223cc775040e102c49c86f515562732205c2070ede1f54187820d0f6e2da41f84207841a047c7038069040e0f9c1d79018840f047c187876f0faa0d2410386f50e42339c3bb889f06ff2aac29942078ede047c1068e070faa01943ba8b6f0f6e081c5c882a505520fbc12e85a70d5a18fc03782670a6d0d2608f877506921c84673808e8693047c10687750f6e0fbc12e808e861f1ddc08f875d145e083408f8775061e1d741a48ecf023e1d7403d820d04b210cc7cc852d092a11c4250434980f62d642198258861f1dd4187811e85871e2c4be897905862612198c4331f4d03f647289e9134e27345018aab08e22e8c663852d0df21264318817301fa0d02187c75d12710836198811f0bae183c3ba8349061e083481043318c1e175c08f877506920c3c106833086931dd44fb811f041a3cd21a1c6571dd50cc652184a0861f269c52189cc85971b9c2b342c388e214b415fcbb71f4d083630a86130c1e175c3ae889f1e5a023a08fc777023e0c3c3e182bf0b6216cc3ba876f0586015c061820d06621c5c7b787450e9e09642a1874d027e0fac035841f076e0b2a198c7c30b621ee43db83311711083606187c307ce05340a587b71ec60832161c11f057e0c3c3ba8e9f0f8616c42d983e7029a1edc7c885190e56157c2b38ccf058616441c083ad08150c3e3b789fd1d3e26943ba82bf023e0d0c1878fbb13e6271c5a6893a868716cc0a585b10f7e0d0c2a1853d09c63d8c1f68f4686871efc2d98e930c9a1644805430f823e28344ff877513e6229c48d89c7134a27ec4b58997073a0c2c0528c710ac6164449d8aab01ca0d0c37c8d2b08f1047e3b7811f13f90b9e17981fd04d9047e3bb811e85971f042d987b70e2e1d1412c85670abe04fc56c81210595047e74f87750ede0c3c02b82e7057e16cc2d88a59028a052c7b18349023e1f041f3820d0f6d0d2667d8ee31bda1bb410ac1f90cd5047e15f85b10b6605143ba876f061e015c5b8876f061e3e9c15f85b105ce16cc0a58f63028a29643ba8057041a047c1e38f430a02133c287806b0512085417987a90ed5083638b8f42823f1dbc15f85b10b66052c7b1814514b21dd402b85670abe2b64090811f1e86133c28784d900d609dc3e38381041a39f2187c777057e16c42d982e7061e3a7c1f38a59028a052c7b188b90022133c50c430f9d3e1dd44cb876f0faa0b9c15f85b10b6629640a2814b1ec622e40088519099e1edc03583c706f60dfc3d78cfb09d207e450781d51cfa083c18783c31456360a187cc0912d50b9e3bb82bf0b6201fc5c4807b04b2) (q (ReplayFast.packedGroup 6 0x21408f845d08b200d412781c104d2097c06886f2849f021408f82690eea00d422c844f03822fcc12786f50692339c03a85e904f207dc0ea820f09e10d2608f803504d20d24042845d03822fcc2198bd0849f047c01a826906920704042844f08b22fcc3ba845d08662f4467380750bd21ddc076806504f207dc4528317063a075473e855d049e193a1a4c1c1010a113c22c8bf308ba01ec3ae872300ee3db437982a9136216ca13fc31d063207cc1b84269806a021408f84590382183c30986150baa031c00787231482308405185af028601ac62180d185560aa45904035823e10cc042845d01a2070401a8bb508b209fc12f86c90cae3ba212fc25f0b65034608f8433010a11740e08613006a1854007875d0ede183c0688f2504fe1c8c00a826907d23ba4219845d04d231d421986570cb6075c31b81e906920bac1b7820f08f10dbe22c844f05ca0b441338f670c850d264ab86cb12a509fe4c28989168225fa134c6350bda0d8c36585f081a302145208035838217545f9876f010a047c2ea877508b2113c0e0827f19ce01d42f480651e4a09a40688777006909a60e08085023e09fc67385d50eea1ddc2a4403588b217a414480ed02e21174219893906de1bd433c820f006a0d2448c82690c8712cc2b1426983e2099c13482f106d917a633e85b28a9303b422e84330b2a193c0258eeb0cb624543c58b1c86df0d0c63c427f8eee17a43b78085023e117422c844f086607042a48fdd002209fc39182470d82229403581c30d920a9415481d50bda197c038836f083117a63bb8085023e116442e806b0b2a11742ea8775089e10cc0e0854901da17a22f6c65706c70d8c4b345d58382047c219808508ba113c2ea86150c260afc391807706863db22f4c64f007200447bd83438d920d0a2eac6150c2615263ae8cd110ea3c1444343958c86339c0074349940622bc49189e913de26244e6894112de0d24634834b072911e623c878b12f224bc2f48ade88f327344a0896f06962b7a161c36d04c9047e08f81c1010a28946e885b10b66135c47882c320aa36248008ce50ace01ac052830108f2096403a877503ee09e4076848d1cfa075425f820f049e320449986f509e319e449c447983821dbc0a5901b1fbe0f9c2a4430180f61d740a742c3823e08f611e8084857f185478b411f8baa183c0e080850eea047c82a8d892002159c7ab84df09ae23c423c806b057e185430981c1010a1dbc1618f1100ee09d476f424780ce019447086f309be3e0a08fc5d50c2a184c042876f0abe165408f8b8f110e0b8c609874709e1047e3ba85d50ace3d5c0e084d709be02143b787a70f660c0412380c5023e01aa123c567014a157c2ca8899138a01dc0b486e706de107446485ed048e2f343c58da512e51b9e3518dfe86031ecc3d381c10e46183c3ba85d50ace3d5c23c88f109ae137c05280850abe165430a86130bae1dbc1618301041203141758c2f00d6107c1558f7a8c6f288c4ad43018abe16542b38ad9113218dc03b4207941a081c1808dbb136518de0328a631ed9175630a86130c1e175c0e0875d0a6607043ae85a1810a157c2ca8561949e304a104c20908cb261c4cd8cb3139508265068301040e0824498420792ca24b44b0821112b9070604282070bfe16342d98d050b621bac2328b89022a01f429c85150c8e192426187c302c6070408c856288cb081c8068084876711944ca4207840e3a7a17fc36117e908f615b8cf6840f081c17f823d010a11743ba8a590b6216cc2b3814b0ac201a41d986670baa23122b0c5a109ee085c0fd866e85ff08f410385610dd6021422c8d211dc637b42f3827703ee0e041568d2f07ce18dc17f466787da38c22b0c6eb0ede081c11e8775010a284c2d885b3200223c40a5856100d20ecc2f38f63206e138c13b81f70a2a34bc15682c30c6f09247bf45e7999e20822b0c5b3029616c44788567010a3394509876f0b42133c07182c3042e004411181f3199e075211ec207047a021422e85608bab01fc042845d143e2d6c0fc82771ce915862d98a59028a2262284c87d12dd08f610385b3028a29640428e731131081e3b7820713f908460d283370421081e042820708ba183c65085670b2a08f46c485091eae1dd45b886a31256271c4f9893b1aaa2542284c207047a18540428ca10b2a11746c481c32002184c28483e7075a169c1c086e9057a1e9c20f4509840e183c0428ca10b2a117428485668a933f542998c13010213fe19f8b36847b081c042845d1942165411e896b13fe260c49d839709e30d2c6c8423d840e021422e85671942165456c85b7047a23041c5896b0666364211ec6150c260214322800f047a138a276c77f0705081e3b7820713f9128669085a6891719dc4fb4207840e3a7a23cc42f183d103627684e70c550dfe240843086c718dc1b142c38d5e013425f423d80ce116444c42078c2a184c3a186150c260fb4103823d1a42169c1c082731ae108f6307808520aa301c37583ed0c2a019c22c81c30ace029425b8a21075a16bc1c084ff057a148c20c832b06aa27ec4e389ed127627fc4a88a890e82039411e420787da081c1bf8df3058605341c1437f810a019c22c88990ace05340528383071623e44b542c3810a184c30a8df30b4e01dc227860f0bae157c2ca8efe841b03042ca8560840f) (ReplayFast.packedGroup 6 0xd144f288dd114e29ec4ff862b16fe02343dd8c3a806b021401a80b50bfe1efc61640d187ce3be205ac0d1144a038c05a80350e1a14dc4438ef901a202d4187803481c702d401a80d10e1a030c3ae807b010a1b6c3b78dd10b663ad408f905504b2158c071814302ce09fc03b411f81a21d7403d80b50b663ad40428ce1010a047c01a80b50b6603446e8870d01861d7422e843300f63ad436d81c10ac6038c0a1807706c62c54816411f81a21d7403d8259016b1dbc0428035041a03442eb860f0c26185405a811f0a6600d43b78085041a047c386814f05c641542b0414f806a1dbc042820d0f821684219845d1156195c32d86c903d2321c1a9411f806a1f0404286db0e1a0bbc1f481810ed6220c2b384ab0ac502d630a86130c1e175c3b78085006a0834068870d016a047c5c786451bc624147ea88870022020431f8c1f029e304c06685950756049a0a7c0110c7e378c1a88b05034a18c429184bf1ac210cc22e88ab0cae1b243cc8c3705a6100208fc0d10eba02d43b78085006a083436d870d20aa1e9c0c080cf1b12158c219845d09561d8c5c986c906e21dd47878c8103ae1e2c32e897e81c722d403582e9186d02d605a8165057d02d601a80850ede083406886db0e1a053c0c0885d006a034438680850db61dbc106814f030205941de80e3089e117430a81c706da047c03b902d0d9202d45c982ed044612bc1354181916a01ac1748764829f059407186150c1e03443b7814f130e272c0428035089e07043b7893f155a266a0a7c615010a00d406880e3089e07040e38165077a06043d6845d0c1e1dbc106870d038a1dd40a741c58c1e021401a80d10c2a038c22781c102ca0ef422e84330db622d40358275055a075c32d83b28383290442e904b00ed060636d875705d240b4035807710ba071c08f4165810a038c227845d08661854309860f0bae1dbc01a820d01a21c342d4838d0eba33441ca887507be378c7ea88870a66023c040882f005e20dc506839d0cae0c2c43e86d50dae33ac65481e31091053e1b683bd040e02940b785af0d8e322c16286c902ca1d6a08fc1431975038e08f80e30c1e175c3b78567014a082208fc2b70109038e30a86130bae1dbc0428035041a03443ae8cd1072a19147ea80810c7e00fc25f84c10a46165456a8c1281a300d4042876f041a03440a780e308ba116411e85b081c7034401a814f0f82021408f8a130eee36243b7820d0b6216cc5d881810382199438980e31c12346a071c54109ee038c3b684bf05ee01320c0c085142600d43e080c307ce0eb40a58aa51c4a1edc20f8f63009a1c5c3a689e0829f047c068876f010a00d410685b10b6641540c081c51f8e158c25987751f8e2e2403e808508b2117401a876f029e0dc418c88df1111053e5c4807f00fa053c0a18ed303e626c20a7c06b029e07f417980151b0d071608f808520aa03440c0877708b23b8c6f68d2103ee0c7418b80a504bd060608f808520aa03442d9876f006a159c67280a503021c6438b82470ede052c0e24181823e159c052808519ca41543b7824701a2047c2b380a5010a33946c490550b621dbc01a820d030214ec2678515097e01ac690804d1ee6097e19585f2830316cc0a58567014a021467290550ede06041f681c4830316cc0a58567014a0214672900120aa16c401a876f0eea07142f381811a4201342a080e3097d071660980811fbe3f5427f85328303333c2f382ed163e400c690411f81a2047c0c081c51d3d08f63e08f6f171214ec560876305ea1bc20e2c0350f82030c1f387b71f221c5c7a741c3809622520c0ce9f010a047c22780d1006a06047b787190e2e16e452c8fd283030344042811f08ba10cc3b78035041a16c42d98b890a2a052c0a2853b0eee39440c08ad903860f1c0e2896d139624fc5c38a54838b28342ad41c39bda3b8c13b8035010a0e0415582a3186e158a0c0c5950302130c052804b13fa39dc34f41c1806a1f0457e8258830307142ca8180823f08f4068c085006a047c3098615001e070c38c8c67038211647248d8b1f92050c03582e901a230da127c04b04cd08363498056838300d43098615023e003c04281c308b239240a1806b05d2070463387191f9212ac25887a70ed502d632a80b48387047c80080350c26185408f800f0e32005c3b781c103861dd43e082ef00ae2f1c271879e8387184c08f8615001e07043b7860f010a047c1068567014a091a0e0c017006a02140a68d8b07da0e0c271854109ee3a5c126411f8c2a184c77a808503821164227811f0c2a184c03b84a11d3d070630a861309a6047c6c48615010a284c0e180350ace07043e082ef07d21084188841e8383047c2b380851426183c3b781c0848f12dc23241c1814a12dc4fe411f8c2a184c77a80350e32047c633808508b211743b781c10eea1f0417783e900ae1dac3b284ab0de23dc47e441c1823e021422780771d3e1dbc01a8719010a117430a861307da169c13e838b00b2088c340411f8c2a184c08f84d2830312d41b5812882cb099446982d0823f00d4042876f0abe22642b38595138a059446087810f820bbc1f48882806b00d42ff80850b66163408f809f0ac5047e0e080350bfe16c426b80851a0a16cc6e88a250b1a4034219811f19ce060432587a506863daa08fcbd100f61c8c1238300806b)))) (q (q (ReplayFast.packedGroup 6 0x2c4425d418d9ba201da0c0c97d0792264a08fc77701861d744e340c381862f943ae89fc81871dd401a80850b52071c076818d1f4607040618939023e34ec3c580270866334c4c1411f8ad60abc49188af11ca27a44c4899d06720f245568b97064a2b346ce821d01ce13340c085e103561fd408f88110fde026604c8164838300d40428775038e3e8c0c680ed1272088c3918a3103820abc6858d3b0b8e009c2ab878b0866029453988f70cda2d6c3348acd00d61b24036879b106a0e2c130832b06660c644ad42618f360e2c157879d047a25cc1f083e914aa3c8c497894703720bac5b5423d83ae0fdc2c4820104c1070639186530ad60abc5018923115e23944f48989159a07044ce80fd07d2178450b8279052e08f46888aab01110a5e19e8333067e255c4b783c3128108f62f088e5115e248c157828b0ada039433d8ae91282083c4ab82e5078601ac4b7850902aa08f2145c5730cea0c9a13cc1d70cda19ac21986c90aaa188c5728c64847b0dd41c98323043a31fa0e0c56b140626244f488e5115e248c15783f7155a0ce41e481c11e1e30a44a083251b3a08741e1856d047a25ba111c1c71d3d06363ba8085038e15ac01a82af0f3a16a413c828b0e62030c1118939031a09a669d8f0b0b6a009c22284430b8e155c68585e50bc229fc3c58d6511ee41343f28339015a213412fc2690aa5063649188af11ca27a44c4899d0bc217940c6825e851709e43ba8085038e03b401a82af0b5229fc49c88fd11de03ec69d85c71eee366c78585c71a1633f4539828b1d9e0a4667e8a89025e0a4c3c584a885170e446b28b7f11ee1ff207dc56b1a1624e453f8a03124627a44c489ef115a24246248acd14e61f9450b884d01f603f4134857308d211d425f84bb0b46012c4ab833d03b903ee53f833901f509e610481c78eea02143ae81c704f2015c145807f0b6616c40a28b8916e10a2e3ae808501861cc4157803513e6244c539891b13ca3a6c53d89ff13da265c221844516fe35943f28b1310a6068c148427f94fe366c3f782970526196213cc7750eba071c4f9827913ca27ec4cb875d13fe00d453d808514e61d741578acd0bce0e2c6f983ad0f3613944b586d3199a2c4a13cc0350eea1d740e389f31a1629fc04283ed04f2194c15783f70faa1edc37a8d11147a246c4fd8a73155619e433b8089038909e61b98c0714fe279413c83f712363a6c53d89ff13f627b4222879b0cb204bc6cd849684f30fb43ea87b705920e041c58a7b13fe27ec6d189ec84d317942b680e70cf609a450d4277900207b2134c43d099502366858a7f13c6243c4be808d0ade15cc539875081f70f2407d40898bca1f9450b883f011215543118ee718c9097e6888d3c84b316c4123c8f11c75071e01a875d1369071623a84771a1d03ee6248d9d01f505961c783fb05160de208fc7f5101a01542e28557191a02e40e58ad081f734045a387f1071e0fea042c03502ca18543098085002219140078fd50c1e14cc01a85d70eea221c7f58039811e00d46498011001e00fc41b882f005e00e408f80070036015c5218555113e10cc63084be800f2c3c2aa8603081a155c2b8856f149e32a431680e908ee05641a080fb0436001a08fc08f0022003c01f8837105e00bc01c8557004e15c4521856f19522f743158b7f0866180c206889f08ee148c25f8057003603ec00384490436317a07dc0e708ee11d40748a1b189202d437d8678810b1dbc042875d0c1e2cb412c80850eba183c3ba8be5048e0fdc39182af0bae25a407d87c105de015c3b585230ade15c4685862b0b8e071a07dc3f7055e03f42e3878b118603ec4c040fd9406248c4fb88af11ca262407e848f0ade15c4539847514be039c07481c7099a06ac295825f060607142b7847514e615c405a811e84bf22bc491896f0666333419187ef06ea077c2844259810a00d43ae8fa2848f00d430787750bae02143ae8be50382088e7d18b2d0c721cc415782231272060401b847708ea29fc4fa8d3c844725f446188f7130226247da818108ee11c40138b7f0c561f9420687fa83830abc49c8223030200dc596847708ea18e453f89f51a7a29fc4be898513123ed45ee802716fe18ac2068c3b03821b4c5a14223844626aa046c037011a278a11ec3c906720f2c6e58c7f0df219da111c977131a240c44b898f06720c8c192821d01ce03a451a4209806a3e8a103c339064502163078085138d071e4fb89e908ee18ac3188a4f01d217241a040858eea00d404282af0bae038c1fb88dd13ca27cc53d80fb8aae15c42b7862d01f611dc0b98e3c838b172458585568383171c5ee8b7f03560e7c3f740858c1e271c01a85d7010a1cc44da81c1091e0abc2b785711a1627d44f289ff0b8e009c315862d081a140c2988173144d07063078775120d06062b78b2c810b021401a81658eea020a0a7c2dd12ad038e01a89b4810b183c4e3808501c6194c3ba8303006a0abc2eb89b511ba246c4f2899713e615c42b78a4317ba11dc23a811f949e03a40738a170ff220ec05c8559081a1122071c60f138e00d42eb877513ea0abc4da8a7f0ade15c468589fb13ca265c4f989ed17ba29cc62480b588ea03a40738b83099a1b3c0f08658810b27f404289fa811b11dc23a8d3c810b25ac01a85d70c1e1dd415789b513ca271c4cb89f3199a) (ReplayFast.packedGroup 6 0x24ec4b5887b016b0d6c6eb4099938e021601a89b512362374453850100fa366404c85d10b9e1e5c5d084d9011a02140e48b4b05160f440738321099a19ea04ccd991236229c3cd83a1073e02346cf84390e820fe4599408d9236237445387ef162603a46a04089804201642ff8da71de901664ff8c2513fa016401085ff07da1edc164838107161ddc01a80891be60eb42d884f31fca2f9c2cd8ca28113016401085ff07da1edc38c89ff13f600842ff83ed0f6e0b241c4838102ce0e2c38c86f50eee1dd401a89f3136a229c46e891b132e271c2a680850d92301c5bd808d1ea207ec10b40859a222c243dd873b0f36367c2e88a731a1a0f4401b40598eee27f474f87a5138e02241f680210bfe29643df8059058a0e040428b7b055640ec3774085804217fc430808d1fd101661f680210bfe29643e1807f010a02347f48077199e07ec02c408d854e199a044c9ff006a00843df87c30eea26d42ff8a59180e00cc53f89ed07da0abc32c8cfd03ae021410782c507020e2c3cd85d1123627ec2a689f30cf60c9c53980b4810b0fb401085ff00f601fc75c80771fd2199c1398f30807306cc3b440218ede1ddc01c8be5010a00845f98039165a030c0108039013202340448251006a008401c808d0132022404280c30eea3e8c49c8d3b0f16171c08b877501da0fdc01a88c311ee356c4c281710aaa10cc17c80a501c61bd45ed866914622e44791813f035e251c0ca886d01b604ca071c5c70aaa10cc461888f0ca62c2468880e312b619b41008eac81130214061877501da00d47d1893907ee194c44384b9022e0a5c04486f5146203ea044c9e901fe22bc4918d1101122cca07dc93913d2280c07f88af12460fdc37d828b01fa036c072856d128219ec0d98a5f032a10946314089940634444f480ff13122394457892307b22aac04480fc813300840468035007202142d48b2d1f461dd4076893901321e2c07d409993d2267404c898881f725f47da89730672009c219866919a619b4364823c811b00d401c80c30f3a16a43ba808d01f60fac77c84b881f700e45968775006a021401085a90f3a030c01c808d022e08241fb8969023e1e2c01a80391272021407685a914062fac47788fd01f5047e4c48fb5023e155a08bc7c1022d047e4bf8f77130a0574148408d965a24e47d1808d0c723e8c08f8099867229fc01980ff159a0f245cb8d011b3a0c9410f821d142e039c40780991911047e4be888f118623dc4c48fb51ab625fc0b885570aaa11146b280ff0242047c1e78a1703561fc413f8bdd1b4609a2090c12f16cd047e4be888f11ee26247da897f06720ab42ab408d93c6264c0c0808d06720b42079c32501ce1f8401b88110272059201cc0210186048401080c30072289456540398042021407987b10072137479486c6807303cc1f783e7078e00d406180210eea1e0c443800f002600447ea808f14ca3fac01c882f005e20dc0ec85e1023e155c13c86fb04bd07661f78887006a1e0c1f38a65004e10cc19c83c71b3a155c0078011002620dc017882f0e62015c5b382a319a621d2079c021144a021452c8021100600d406187751926221c00980111faa023c246882f005e3fac41b80390bca17840d386f50e1a23f400d85550866155c6888b09014a03cc32982870102038c7ff82e30dc6153c1d683190cd21acc1ab81d8850f2c2468885570aaa0a1c0568aab1a310a1e6888cef0bc2179469c8279079e0222079c035192615546778557110e21d442880f31b460e840e341a7934209ec70340f3806a324c443837310ea2144544812f095a1e6a010c9fd00423a7a045ca8f0e4d00864e38035010a00843ba89b507ce296406189ff01e6069c4fd80570f821edc38b89c101161ac4334408b87ce1f043db86f5006a022c1d68a21070205141eb8dd48117171c540802713e603fc04589ed12d62b3433c843d148e286a0d3c3e7018602144f387c10f6e1c5c6d38fd481e700d40108775010a26d44ff83e714b20fdc06189e501e6069c1d68a21070205146ea81fb04060a1a0d3c5c71502155c4f9896b006603fc04580b7015e001c1998acd0aa615b433b867b0df6087464486d307461e6a079c5c70e62301c78d855713e61e6c07f89ed02ba2b3442d8a89088a0a4c58940378fe61fbc3ef803701ce34b2071cccd148e069c2aa402193fa3a7c4e380f30eea038c4cb80210f3a00cc4ff89e50b8e009c566808b13e603fc19c8557014a29fc613896b04460afa168c21f06450afe19c8653142e1ffc3f2883b10e61c1c6888b090fbe039c55583270892086427289510402360a12fc3391b3a2b3407f8a7f142e1fe46868a550006001405c8dcb191100864cb89f30b5200cc4ff833914fe29cc4f285c7004e155c48d89ed184e31246b284430042097c156cd9d0545097e19c85c71aca312448d8557159a0f3c6578b13101202b412f42a3989235943f1880d064a295407380b881e7271c01a87750e621f544da89f3006629fc48d89e514f627fc4cb854d01fe2dfc07983c71b3a2d2c13c86fb162610e468642799a223432079c0c3010a1edc079872a84c303cc3db40ff88ee03fa111c21f079e0c8a0e3cd1314fe1cf439d8d9f168d00de0d587d701ce11ca019c037006615cc467411f87de3adc31e40c38ede047c0618777165907061df88f1048e)) (q (ReplayFast.packedGroup 6 0x63c07e81910d461aa406d8bdf01a612f447880ff9f6625a406180f7935600ac4d640c38186155a069c0db077e3ecc818838b075a034a04cc08501a20d8402580f700fa03bc0d98b511136026400c8880813303441b080f703662ce406480ef010a012c03e8d610312063c7508099197a13040fe8315085e01ac27d838315de3a7a07bc029010a03441b0804b019a02fc064810901fe3a8404c84c108fe03da07fc01903e62cec55c801101ee120c3ec40999d421134704806b05e20262042c0d106c2012c34b80fb01fe24142428085017e1de407b40ff8d2e0d84025892501a203ac0c781b300ea2ce424080c90986130427c80fd9c12103c03540fb844e0bac13540f3890a14d425f40f1875a3eba076ce4b08b62d52068c0d10d2e043401440d186c2043418c80d10036012c1b080e30222162c2ca859b01b60e2c1d680ed01a60bdc3e08ac10ce22a1c1f5807081db006c35480d381a627344f4802b13b9034e4808f7681a30d84086858b0b36036c068831f075a034a071c6a316a1034e51d8c0f00b5034610081d70b1604342cd80db01a21aa401440d1942a28ec2b8805b17562b1c4e440c3920216ec4ee40999292024603f807b05d609ac0388418810b0d840258b39098613040dc84f900773824721806a80530d840258319012209ac209841115662ce42c580850ef6012c1b08319012209ac208812505d621b41d6831b03e6100c2098ab31672021401d89050b1603dc00b8099183e00a201dc58b01d606443bd803b00361edc72286f508d22fe4245408586c20c64025809104d6104459c859b024a226c175831b03e621b4061890501d6021401d40c3890a14d434484bf0e3a252a048c361063607cc18c83ad10da012c12180d115362ce42cd80c30eea089c34186871c8a024404483f500de108429a87cd097e13f461b40c386c20c6c0f980c281a30d8418d824303e60c64436804b037e06cc202841515660344095858b01a608bc03f82cd0ef6006c30d87b681a70d8418c83ad0eea3ebc04740d18096044406882270d0e01bc29a84c281a308bc03f82cd178e152c2bd848d002e03da061c36106320edc1d68093077208bc16688a51d3d02661b0808906320edc1d68ddd00960bdc17584130822003c559889b024a2ce429a85790b3612fc0e0843309fa359c74d409186c2012c01d886117ae1044135408f86c20c6450583ad181d022607581b317ad02162408e4481031a3c334405982ea332202bc6570866339201ac691078500be0ce8aa315b500864de88bf13e1006e3b780210bfe015c5f9801b140e3c3400d80570eba024200dc057004217fc5f98057010200bc01085ff0036052401a80590e1a045c57e80d080b300842ff8035029202146738ece806b280c25c81168037015c040802f00b200842ff8775003603b401a8ecf0e1a1edc16a808907b63f4403883f10b660b1c75781430d9206340ea81d70cb23c2a044c6e111ce1d9202cc0210bfe015c3ba801b01da00bc3bb86210f3a16a4501892311ca27dc4c489cd133a3c3c19c8dd1091a2ab45768c29128203a410f8a73171a2d147ac401b804217fc187801a805f015c040808f0f1600842ff85a9006a1cc43ba808901da1ddc02c8149011e25dc44788c311ee25e44c08d5b02e20fac0db8afd07b61bd41448d1116120264017832b0cc20bc4210402f805e00da04cc5d11b363e2c7bb843301e219a2047c0210bfe1dd43bb808f011200d44dd89f7131227344ce84b90f6e1bd43918bd9110e05c40db83db01320cac7a0409985122c2468888e5115e248c017803718e625bc704841f05e20dda047c08907ee00842ff877501da00d42d4805881131cc401085ff0036034c434408180ae00842ff8bf30101021600988c6805f367c017873a810300843e187bf00ae006c3ba8e61006a00843df87c3003616a42ff80ed0eee0166310879d00b216d43c583390c421e7444788c311ee25e44c08a7301020c8c1928b33043e03a423a8b450add02064c08f97067225e447b888f118629cc310879d07a20f3c50b81ab168a1f9c2b88a430ade3d6c76c8a4f008e039c19084690b3613340408f0b15fe251c69283c30866256c016839d06121c142d281df010902065448cfd04fe368c0f085d10fdd01664fb89cd133a26ec49188af11ca26241e483391b3a30a4192821f043a03a407384cd0ade2d1440285051a2203cc017c4ef087d006e01a875d0eea334467388871926004c007808f010220dc417802f00360ce43bb853314e6022436586d1005a1e545bc808d078e0f4402c8a170dea20ec55580e2811b2ccc1fd87351a2102265398339004218846cc8089078e0f4402c81ab0dea213c39d8aab1b3e14ba044cb3f06462d2c192821d01d2039c50b8c8d010b173c3f84059804217fc0d3405793fa3a7c3bb80891b52016401085ff1dea015c4cb83e704c1015e04480591b523bd43ba89f3138e27fc19c805713f602343698084811b27cc4fd8035136a271c19c83f70a02030c0468098818727cc4fd8339180e021202bc0210bfe015c29e87170ec61dac152864d0b6216cc0b1874881131ddc4ff8c2500421f0c4ff805901121dd44f9854d006a26d44e380210f7e27ec3e189970a02026460386d3011b1b443c987950aae2de4061808c81c7344422440c3814a265c059870502b2) (q (ReplayFast.packedGroup 6 0x151450581a702221b8435d81c1012604843bc8e14812706bc04941c18e161a543b286bb0ed614f42a28a0b034e04443708019050a06be7eb8d74834f089c0908779090e10bc5338281181d06366058cc2831306fc2cd82fe8303093c161417585320bea0b2c6a30785058e3518a9682b30d643e4878482a7113c2af41498f461e3437b89d8827f033c2b14139848231f463541378b22157a086c6fb021904ce15282fc8223396c0888e2c825717ac23882ca82431a5423d4111803604440ab411f8ede397208dc5990d4a354a088c789110d0436315862d08c2285c295880f101204dc26485ac82130f4c19287a301b6175c33b84690af903fe2cb804b15660d9c34c807d00f635843b08671151e09b2045c08b139903f652f867a81f713e432640f7937a171c50540f39ac2310432340ed8f92166455e40e38276351a06bc90b0036249a04ec4e911ad02662c7856281230da46ba408b81162502047c5bd1415022e12b8a0a81130e1c1c0818b08d902165ff89be81030f4c4c8406f933e25c46d28a0a808328043c689d6807b3dcc035403b91aa2bd481240398d9a181201ac6590e7a374c14682331c4d00a648089dd13d216ec4dd401d83220342008c04b06c203ec00782f714e21c9c03781b300220194154829b054e07fc122842310f2063c1f28595024a035c6e0801d0d0a128c3e3401d897e1d2c75e40118096003c17b836114e21c9c1128011036601ac105801d10c2120422884bf005200e4211818f02da0492014c755010100761b080bd0111004603380690a82082c22d86ed04a612fa007c3610096021404580110d2e03ec492802900d6003c17b8a710e4e007403781b3024a02fc01a848110c100762a080f30e2a13f43b3400f803a1654045802900d60214008804b06c21a5c07d859b007602fc044800f01da2f5c24280f3048e13f401e826b00820eb4049808f0d863a7a047c04b00221a5c1b080fb007602fc044800f0e4a1c7474c808e80830d8401d80bf063100f620883188077022c014806b00220d840258697124a03ec02080f30076120401e4041889a01e401e403b811600a4035801106c2012c34b892501f603cc01d803d80ea22c46c7801b1cbd00ee00e804b00221a5c2ca859b16aa091c1bf402980221a5c086401186c20044052801d0b3e166c04285950b16022c5eb8197036600a40758969007a00ec0a9803f875a0c6201ec9bb139a27742dd8ab48077240431685dd0f1229f44754011810a012c1b08011032e049405f801d0b2a162c2cd803b08d200f401f8bbb147621042ab89b70b8e189450588fb17da016a01fc08b06c20bdc3548671006a1c9c00c8860807b00742ca859b003625a401e80c3137500f64b480c300823e5a01dc011003a16542c5859b0076006c4b480c31356017c4d6403b8b1616542cd8bbb142a28ec2ab86250add004600e858b0b2a166c0088469007e006c5dd8a151476155c2b785c71d090046045803d002201fc00e858b0b2a166c2cf804b0075022e0428361019206e45eb403d809601ec00e858b0b2a166c2cf803b812200ec04882d305ee00fc00d8bbb147621042ac84330aae12fc4db85c70a4623ec39f403b86c2012c045826a802300742c585950b36167c1b0804b002202fc00780e300760bac01e809181d600fa01ec0d104d6181c01e85410ece13f425f403d84b200fa008c01d0b3e004401e801b01d63974042804b06c204941758091062a1c9a01ec01d0b1616542cd803e806b0d8402582e7006a01aa008c04b06c2004400e858b0b2a166c08d80e3007600f401fc96901fe030c622403d8b36162c06885950b3e012c0758259006b0d8402582f70a8219c425f844d007900760428361009604ac55f809905fe029406680bf032e06cc04e80fd0022042401f803501ee00740758110806b00fc07e808505fe06cc02583610256033434b803501f6004c3ec41119ac213042a584f905ce01aa01fc08505fe012c1b0812b017e2afc066809d01fa06cc0088109007e10bc2d88197014a03da084c57d08fe3b2a07ec09d010a3844088804b06c2021409580cd014a026455f810900360074075811f05e201ac29a84c5086603f208fc111010a012c55f83610256033400e80eb017e02641358727039e00f40fe847d1c8a01aa088c09900961a5c24284c30a6a01ac086c1fd05e21c9a084c08505fe065c0258361025603340528abf01ef03dc4b480ff018626ac4d6856d00bd027604282ff032e012c1b0812b019a029455f85d7013a310434b86ab01d625a407fc0c30c5a24044dd40fd8ab22eea04ec08505fe06cc0258361025602fc55f80d1002240140258361010a0bfc0d98011157e034404c809d01f900460f98843002103f60258361010a04ac05f80cd11621de407e86ab01d6363207ecb510fb1027606880190ef21ddc3b9861d013a32f472280de81a3186c00d861e81330d8406481b91671021606880990d56021407580d38eee35d2068d055010a026435580eb01a2036c1b0804b01a635a40cb81bf01ef25a407b896901fa37c44e640fd8ae600ac23489dd1202009c5d6863281d7006c04e40d3813202140688361009601f407581b31672029406480d3094a1234217818f032239443248fb312d228840618fa281a7063c07e80a501b6034c750844d097a14fc27980fe81a7) (ReplayFast.packedGroup 6 0x1bec3ff81ab0fd6204c0d48127051617ac073856d01fa001433d83210b560ff41ff828f1919049e19c89f7137603e44e68923115e15c45218f590ade036c023859b08d2071457f89570096349468b812684eb17bc6db426d93ba27a42ec89cc84d306f428942438ede35d20dcce4f141506be04b8326829f290c4d141438ede028c6ba40f781ee27aa062c1430021028e017807180363bba017c6e517220514134802f06d206e47d58099031a03144e28120805f2ea42eb82691722051400d802f0bf618042fe8111050216dc26f86b711822684733838b00e2053c5048971139e090c00881af0145090e1a68eb8829f2ea401786010bfa2e440a281110b6e137c14086b7134201c437188c11be60e2c73385fb04d21b742eb8787140625bc4ce8b8704da028c0088eb903ea053c121426d835e2732017c1b9005e006c5d48b910d9209b40a2838b1b7e064c1a388c1022109b63c3879b01ee28f2135c6b51c5629a20dccba9172205140dc402f84d21b745d48b91028a280c4f48a07005e26ec0dcc5b7182a1aec1c48e670326158c2bb80d0805f248c472801b141625bc45785d702aa09ac19986ff04da17140dc83d307322c5c37e8c65005e285a0dcc923115e0dcc0aa899d03720a4c1d441b992de0ccc4a781b9061909b6316862b00b214a461d8399052620c41a0426b8bae248c472801b141622bc0aa833304d62a644ce8941061606e605281b884d70d141e9868d0dfe302437e83fd1b96072c0ce8c7e84d32e440a286e504d21aec2dc8b91028a1b8c69088c113720d1c0884269974a3a8a130c3dd11961e8a0dcc1b91879097e50187891ad6006c4ec425999f6238c45086be84a70cbc591425187ce1072125c597156109260f8826c8117022c4f44247933e27ac4ac8c4f13510106020801b1cdd091660e89fe80831dbc020424387a60fea092c1251415090663d8942847f1c843918110847b028c008423387d6107a113c1bf0b361942112c19301a108263048208842f1b7462a420b883a108c16082fa8413182c08841fd8cd219ac22f845703fe07d40358011018a158a0efc70f0e2204420eccc0b1989073e37c823f0e7507063ed843b0fe106c61dd899e82730b745bb86c9027106be06d8570806b30c4367803483170e1c1c0818b07e5069e30c8110831f27ac4cf8b63140906362c78e1d0ac632740c2c0c5002105866e88a59002104960418d7282430a0c1c340d987d60fa408840c98cd619a4101845f00d5024e4d68789137501e638f811080ef17044df407599d20b1c039c3e50221004603a8010807b0d5461a8e090079004603c8077022100265058c0f00e6036400480930d2a1c2c17b876b0dbe37cc50588b50f12277c0a280c915861aec54680111cae0e143bc83c706c9032650587890b6e277a049c073141622d40048231133e1e244ef8145012616dc50586c913d61b7438589f114120ce43c489df116a0554398892711661aec72b89710b4a018412a85cb0fb9024e03988b5141600243858a09133e0ce43c489df028a036434a80c90ed6048435d8a8d0126395c11388c112e22f2c0c0412194161e246ab89de819301cc45a8a0b001228244cf83390f12277c0a282ed0b6e024e3858a0b116a1aec6b984dd09be051472b811112e20e741fd83c70b6629ac54e8611147d01ce06c86950e161d8c50588ed01261c2c34a80d90eca0bcc0358a0b1412321c4cf833905da0b4c3b1800913d61cc449388e90d821afc2878a8d022204f4064838307160ed40b6840112e201bc0d28b67128626f42ca80730ad2332c44940c9878e063c0c283fb07fe0e740d2897112860d6c0648bd681b300244f58a0914161f4409286c90dba22d43bc818d0d2a0bdc06c8a0b0f12277c09089bd01ee155c3cd80a5181e0e2c4368145070e25c44698727054104864e7869505ee036442e8943067e03940b0844f034e158c24f8327041e04820d3c0cf018a05b41b288bb0f160f1c5e9898a82c336241b2878b078e05820c6c9f1031a195c219875e831b008473d41258012049410782f70e161a543b38a090ef21afc4e7850f196e00444a1833f15bd05867ff898a824b0bdc38586950ece036409085110a8e1b04253849d14e2099c669835511a5036638586df0ece024e27986be80131a5438580090126036436f85430ecd03660048a0b0d2a1c2c06c863b0c821d5429e85450d821afc09285371ba23db42d98b9b022209d4035412593be224c669855f137a00846ec40d98012024c50586950e161d9c370878b1316049406c8d74824b00245058a0901261c2c34a87670f96267c19c87790dc21e2c4c581250222089c0908281078a330c2178161090e25c40c0839d1791049678e8d7481271d5c179870b034e0bb40888bb91ae9002634a870b01260bdc17982ed024a01ac004811107e614f4505878b1316063432685fd1ae906360dd8e2120160e0a004c09305e61c2c34a8125001204840c68a0b0f1606bc4c541258dbe150c3b1400981260bdc17682f3044a09241258a0905a6267c19c820f141630fc4c581c1116a1d640d881cf024a273c004864c839f06c41da89b90c9904960378327014a036c07281251285070638581a783821afa049c6950e161d943b5853d0a8a282c0d3811101261b8438586c70383302c6ba40938d2a1c2c3b5853d0eca))))) (q (q (q (ReplayFast.packedGroup 6 0x63e50289f11cde028c09d818e80bb1f340018a0513d6017404780f708ae117c22e89a905421bd4737818f95e60b4c0518b7b0d8229340e8829b00ea01ac44180c50b66175c5508197187a3bba02ec433048e282c50280031cd627ac3c489df01461e6c1c58c0f08be117480c89a918de0f9458782a10222175c37a825c800701744d4800313e207240c7845d1cf1091e2aa89bc831f27c40c78a0a839326a44f88a0b0866063e3c489df1cd606c405186688007281402e89a9031e282c4cf8a0913d61e2c3c4898b13be195c00186590b4a1e6c73581d712e20e2c1d081c9137a3edc2ab41c98866249c45988e914260c5c4a1831d0656069458280a50c66175c282810109ce381c0be8069168e23ca001c433133e26a450589eb124e22cc47480f70b8e17342e581c912e23e941ce83a718621fcc6d287eb101620f40528049088e15a400185810176273c0d28bfb173e10046588b468393172c2e685c7086626a449388b31426250c672856706a206944e780a517aa041c3f987eb107a01242238b770c46180a0c7c05d140a282c36589f10d9226a40c789bd01ee35d459281b18d1e03aa0c7ca0b0d9627c409cc6c919ea2a5c0758d7480bb267c5048a05039227c40c786c9140201744b8824714161b4c36886c913d614b44cf8927116623a40eb820112b20d3c16e81b1027208ec37a82b91286083c16282a301ee2c3c319827902ee14346e642c594161b4c36889eb124e22cc47489df011e2c3c13c85df0bb63732151c0cd091e1afc26e85671c8210ac21984e9139e1254344847113f10176505839d00ba091e5bd8d74831f07244f88a091416267c3c489df031e25c47d2839d061228040eb80a316f5063e0e489f1140a123c1238a0b0f12277c13a83c3039227c450489eb140a123c123820114161e244ef827515e60b4c4cf8927116623a4027894304ce06940c7820f054617342e58505168e05f40bf8c82839328244f58a05091e282c4cf86530f121b2c3c589df15e60a841238c4f13160b6c5a08433004210dc2208a89058a072473542c585b61b2c627852d124e22cc4748345073a16946d281e30b9a02943f787f30ad21f5c3f58d29012e250c02285850932273c28585710bca2d1a0e4c1d7091e267c4f58927116625c46088943034a063c15185cd0bae389c0e4816085871a5c4fc42c1854e05b403542ad83ea07fc03580c50b65022e3c3808a85232e4433542538522094c66a809084a70a44048859313e22564156825312e10ab63b8877305220ab46ba82bfa0aa020a156c9cf055a267c4ac89f91286039419a8b2e855b1dcc1568a0b181e3a2c04842ad939e27e44ac894306763552151c9eb15422812148c9a90ee227e43b989cf08e230620c5c65313520a042bf86f50e3e2aac4fc411d8d821b1428c84e0811330ac396407b8dd61bcc03282a9053e0aac18e8291070202240c583871d76234403d809f123e005a079c0f30ede0242079c0f30b321a943e287850a8a0a8c2b2811d1ab10a8e3e286a50ee61dc407985990f0a1514151811b023a384a151cd5100fe147471440f38a8a1f143528599009a1dc43b980f28543281456e89ea8533198c4e7418f831e26a2146c28d118216cc2db851702210a360a58a4a845b1cec3a0828d056a2ef203cc6b514d608b40a58078852f020c6ba4291995a22f2147c6fb0e050a1e14389fe85171f142c78784822b045446b41a78c2e069a144c7cb05ee151457542879cd6006c12242858c221834088423384121eda0dbc1b7046509fe315862d09d62b9a13cc6f90e66219c42c42758d2203aa134c70114ed089e335820303f606320e9c5970f79071e4c48eef00362fe20dec22b188d042637b81088377143415a81aa82a32fe44c440c98cb2195c0f181c0811b2e4406440878922155202ac087011900d602a803481ff326c07f40c38aa2030a0a6c79d18a5051e00d81d281c7006c07141418036211a095c01b1651031e2e3879a80a3006c0284011818e0042086c141002103660a38010817b02f400840c18182004205fc0bf0021032e0a68010813f027c0084095812a004200bc01702a1005600a8150800f001c05180d2800f032c4e68143140e001c4a080a313ba1b7450189f717221b243c68a0b0bd60cfc52780e5169e175c2f78573134e03644ce87c3021a1bd43db83c714a904360de86c90e76148c32640d99282039447281551a0a0c9c4dd8675038d032e051826d139a347c003c9cd0dba280c4fb80a317220364136810d07ee001c0658f58800f27a449188e5115e26ec01480068197032c093c59519b504360a18a0701b2028c13689e90dba27744e68a0313ee248c47288af17220554364899d0f1a017c2f5802b1eb22b3423a8d3d197227a44ee805f08ea17ac49188e5137600a408681c681b3273405189dd13ee050c50386dd17221b8c364812704ea03642c8859b137627344fb89a7124622bc0958f59086a16ac2aa40d981b60fdc0dd8a0312462394134818912ae0364094832b01d2086453083230f222f6a06cca030f1a282c3e182270a4614e43a080d905a6220a134c2690f86379213ac9cd04f2166c13a4279972206ec4e680a313ba1e342b88a0b0bae1f0c3254275969e269a093c1bb02aa1b247d5899d140627344fb85eb1376188407c892311ca22bc19c8275038e) (ReplayFast.packedGroup 6 0x19400f8cf3009100c6032801f00621ff2033c10d00d5019649187890f0e035a031cf791a45015e031862c80430f9433f4009981e39ac6ba806500ae303c735800900ca35d40108067014627c403a8bd307c63c74716407585061b244528f1d0c0e2cf475c40679aea39ac0518c0f0012019445a802100ce37cc1d784d709fa298c78e837b06fa032c08888d5159e0f1423486f504b9019e6ba8e6b0146303c0048065116a019c03a8e071836024614083e3070101d626f90251ee21ed42d8406f81464124531406781960e1c14f8a6280cb01bc6ba40218c020f944014009801226f464b8d751cd6303c1fb804f13d6000c07b8091004235d402bc0dd09ae37cc035818f00862fa40a0402187ee39ac6ba8c97001226f44f5804f000603dc04885550866015c00480f7137a013c50489eb0aae02942aa8e6b181e35d403383b1028a048403283f7192e000c048873111d2249c4f88021016225c472a901b008601d40ef853b080d02c611b86590f2a21f2048c8b311d2249c36480a3116a27c40aa86590aaa031c22282931b62078c07f40099aea39ac607804f0122002400188b500df05141d8828c8013303c6ba8b351cd63c7408883e305020abc310806f12b200244d4804f1412024405189f10d9215441fb88b311d2249c32c865715e2075c21980e312e204dc4a180b1140a219445a81451be902c63c4834b0162018442b87f1045a1e6c2938493060e285c076c10302e6041a071c355154d01be0278d751cd6303c04880a313e21b2458c89711d160eb44a1865903ae0c7432b8139019e10cc45a8d35000500266078e6b1aea0244364804f0012256403789f1163225c432b8433201a362445a80028123063c06e84d709ba37cc021811080df028c0d88a96801335d4735800913e21a8c0518a96801335d47358c0f009e01bc00186a905ee1b6c0048df301220f941f181df022214ec26e87670ed629a4364840911fe2f0432c40918db64062037c06f0cae10cc806406f8d921b2c1448a04809f024412980e3009e03b44cf8143065a0c0c2cc8563014a01ba0a1c25301c6013c2cc897106ba024409f8143207a3bba0a1c06b08b2235a071c771052e038c121411f823e19aa071c0e313e20744129804f16f6047e0fa81ff0319038e02788d70b1e194c0208cfb1e3a3f246628fb9023e062c4e740dd9a6e038a027c0dd140206ec129804f13e21a840a181fc809f013c5028a0b0d9603740dd8d1c824b1aac1b38fad00960304124806a81bb1dc4092404f812228046ba82530376067c4cf89eb0ac606f44c58fc909ae137c0f28943034a2b4c4b880cf00d61dc41ae80dd009d07960cf824b1f5a03041de88b500d60bcc81341bd8376158c0de89431f5a22d409d8a4d1fb2030408f828302962dcc1c441bd8376158c0528253033e267c4f587730422273a0ddc7710122165c4fc89430aa2164c2c18b4d135106863908110833311a42b940ff948e15546668d6e81bb006c1298593033e267c4f58a0b0d4e1dcc4e780ff1286039419b82e11316122419283c71a9a2b642b2844f019607c45f08ba6809f1a9c125804f05cd0176065838680af19a434580ea8087052c52b400380060fdc50289eb124e22cc50580430d96015c4de80f7018e19643c581bd0526155c09781e480af2814001804314161b2c1fb89eb124e22cc02b89a90a5a01744b8814715122c64578822c80bb282c50280430d96000c5048057135227ac579805d140a282c3658a890cae2bc421984371b66250c47681d7124e23a41d68aa7063a0cac1aa80a512b208e470d810701ba0684011405d9416281402186cb00ae0cc432b405794162814021800300ba015c3658a890cae10cc50989430273075c4e78c0f075a2a9c18e832b06aa02944ac829901ca08d202bca0b0d96015a02ec003008627ac5058a050d9625c40a3865903d22564500805d0272273a0a3c3a50b9a1e6a09cc8b3124e1b2c2a8848f0cb207ac118878b13161e244ef83f711d2195c09c879b060e0c140a384e718d210343a085e503760ad471f414783ae08c4247855107ee249c45988e90fe608b43f5883d0092111c30185d70bca189c7038c3b020e0bc442d894305861c9a09cc5cb0fe608b441e8623042501765058a050d962824500865914161b2c3c5898b0f12277c0eb86570866051c0cc877913f1010e4f8805d008604e4123425d8cee27e2123c05d1416010c4f886c91cf610cc33481b11ae9063e1f18c8b011f135c7ff404380ba282c3ca8042811b0ab45bd4043940a01745058a01011e10cc4f886c91aea2dec021802d1379010e0eb805d140227ac5028a09135235d44f8808f09d214b4219849b0d9202340eb804312b235140c7408d800628244a1808d031f21f44b8408d86ae02341dc8d5e811f27ac50489a90a5a27c450586d30da21b2449388b3031e1e6404780f70b8e17343f986690cde159c41e827503ae112c4ac804310fa250c0668970831f27ac4d489f1161e175c5058c0f1aea381c5bd82a703f2050202eca0b1ae627c40c781d100ba28144f5892711d2091c4d4852d161e1d0433480eb04ea19cc4ac82a10a0a18cc16b81771b99091e0d88668831f27c402e808f031e26a40d8866913e2023c0e8c0a31401072666280d10b61063e4f8808f13d61f3400182a10dea063c73780a31765)) (q (ReplayFast.packedGroup 6 0x36c206ec03300ca3432062c065006617d205fc03300ca0772012c06500660092051c03300ca08da011c03300ca008a04ec0650066350204cc065099902460198340811b00cc0328c8c811700cc61d408380661f5a03dc03300ca285a038c065006606aa037c03300ca1f92036c03300ca1fd2034c03300ca01b2031c0650fc5017603287f680b701943f9405180ca1fc2026c0650fdd010e019806517b501060328a5e807f019450d4021808200843b7804f00b6017401f804d102900fe0218021007e1dc43b98f1d00a2163c46b876f09fa1bcc15580630e5a1adc16790191f91018e010803f0ee2010c3b9805111ae13f437982a505561dbc02d805d0132163c027825911c6049456c828d1f5d01763b9877100a2163c46b813f06ba017427e80df190101761ae87730ee201442c7813f007e3c7404c876f022a04ec09581590022135c0f98dfb1a5e022414e405b8086008401f87710ee63c74028858f11ae02643b7805b027e017409d812b0022135c03581f7011231e202ec76f0ee213f403582ab05520c5c1ac807a80b7010c010803f0ee21dcc78e805111ae02643b7804f0f1e22f459a81110502399c02684fd00d60aac0379019123e0b3c470404d8ee21dcc78e8051166a0444140803f01321dbc09d812b1d5e31bc0c786c109ae13b41608089013d010e010803f0ee21dcc78e805111ae02643b780a3013a117c08f8b7b044e233416086c10e5a31bc777403f8ee61dc4028858f11ae00fc051809d193a117c10b811f044e233402d403f8ee61dc4028858f007e048c353828b01060d7446d403f8ee61dc4028858f11ae01347d68043007e33e2026c7730ee2014446b8f1d1aa2163c026811b11b633ec09f8cc503be28a2010c7730ee2008402e876f009e0afc045405d80d201743b980210ede013c0318a3b0fa62854559809080d31dc43b7804f153e018e3b9877100a200842c9856300ba010466a876f192e22f403881df02962dcc276405d8ee61dc402880210b262a2c0208cd50ede017464b88bd1be6158c034828d15b21a940e9405d8ede00840208eef0ee61dc4028859306b2365466a80688043010401087730ee201440518b7b00ba04ec52681c909ae01ac03180cf03f60374062801d0b65018e3b9877100a20084051805d149a072426b813b16f6018c035876f040a2fbc7038145044a1ad202ec02101462dec3b7829b03f20a9c516805d17dd00863b9808d008202fc38781c9011a010405f81df0dea1dbc02787730d7a245c010814c817f0104046876f17de01c63b9877100a2096c72c81450b6e0a340b68070811b1dbc73787710ede28ec3b98a15009e014404685970123095c12040698ee61dc4028876f012201a426b85b71c0e04ac0e48c170a3613f45348567143a027a048c76f0ee61dc47ff83e307ca04441e084dd1f3902363b9877100a21dbc2af825919f63e72038c5670ac6164c67d4063811a07fc0fa801d0b5e01ac0c2823c80b7047436081df00c608540ec403f807e077a021c123193603ca01fc59d0f8a1dbc0da864b0c0235d200bc0170ef20d5c00b803f037e162c82a877d008617ec0758bdf1c12040c02d8e8d0632042c26083bf1f7100fe01f804381a6005a01fc0170efa00fc3bc80ea807f0d5c01f80911c12005c2c5805b01de010c05f80f10222048403840f18c1a04b2021c0170b16006c01f80911c12016c82a835700322cec23384bb00863bba077c0ef0c2215f2021c04302420a14088853b11f9016e00d80171dde010c02d4091807e1df400d800f06ae01a404887cd04160eb477740bf817e2234094409180d2005c2c583570efa08342a08071075a010c090805b050a37b425d403f807e005c3be820d00e206cc02d80f1050a044429d809081e30eb41ab83e311820e04139828104fa35c418c80cb0232391202dc3ad08fe120c08883e311820e0413e80ca807f06cc00b801b06ae1df43e6805b11fa02442418071007e0442048c58b0ef215f4075810f0985016e00b828500361df43e6835700e200fe1d68462802f016c07b801b001e0d5c078803f01ae00563e0801b06ae0eb453e83e7012225540d98017002a02fc18c403f803600a409b803f02a20eb41f38381027210640cb862d147104e615e8174807f006c1368df1003600a409c8557014a00fc0e34139935a17644d7413786e6035a078c01b06ae06fc3e180d701230eb4128405ba0aa35d404880ff001e0d5c07c813701e22efc0198065091e0fdc18181391f2a29fc3c38a331f5e3a144ab805b0b8a1724566826101ce050405c85590c06050c0d583411072213c3f786310892079c5be85308287010c2808b9f0222065c090414180660194403880b0356205c64c413996a6155a09bc009141502466ba81bf0122166c09b8bdf0272044429c8648827338240218eee826f02441ab81bf0b362f7c70481211ddd02462fe8601022204dc4ff8a0b0f1e26241d68090826f1e1c004412187c60e0415e841881ff0cf407f41038b3606fc1ab831704062f7c70640ff801e255c00780ff00361e1c4ac40ff8f12253207bc595019a2c1c70484590ac900ce48988d90ef200ca06ac8a505060a72041c7c5010602642c78545195603540b482291a7d0376062823c81af071c5fc879113b902c63c4867713a901d6141827b01b204f426a806a803f) (q (ReplayFast.packedGroup 6 0x6844bd40a1814203264ec81bb13b902e65278934814335d44eb80a113a61cc40db813912f502864ee83f70eea275454481d717f234cc06f406380c62062007c0b90142003c4d6814f13b60cfc054400f81ae02e40a789db01da003c4e98bc50191003e0a789db01c202e405080ed029e276c19c800f1322268c0df83ad20562db44ec40ed829e03b44ed40a1829e276c05080ed867a2532050c14f0172276c05089d3067226445e28bf8801f053c4ed8339067e264400789348143053c4ed833913a203b44d6802901720c0c4c88101018e19642aa82930141040605c832b0d96276417b8bf91aea0eb41f387c1083503b60a780b913b60ce419f8991126a3a2c06b40e1867e24d2064c339132102e60a789db0666258a04fc0e70131008e0a789db06722274365808b0046001410e86570cb22c2433d81e106460f4408f883b016e368c03b822b013e15442488446816f0e841fc805109ce1d0204fc6cb029e276c5bb894d0e8219646e9809f12c6075c3c389df06720c9c19183f900ee304406440a99f7624d204fc6cb03c61962011c14f13b61b2c0458659039e195c42d8339113a02a45bb874105b6027c1158da30b4a007c1fc896303da008c192881b126a0384038409f8d96196442d8339016e1e5c02c81bd013e09da05bc6cb1b4616941d0810e8153053c4ed86cb011619640e7865710b60ce444e84e70152368c6b285a50742043c0288a5107a201ea054c6cb029e276c045865709ce196442d83390f2e01640de8801103a027c05b80770e6e1544200815b0c52174a04fc6cb039e0ce46188da502be0092045c1a913a900c63ba89de804702e47dd89ac803f19640eb801f073a258c1cf83a113a2053c4ed838b113a216c0e78031135a00a45b68445017210f42ab8051126a02a43f4807b06a2008c0824031913a0c5c18e832b014a033449a81a5020e0404070808b006208ac319401f8f0e277c4c8801f12c62a240eb809f11d6037e49a814f13b6264419f80e3129a2cbc064c7770109028644e89ad005211143c5855702ba037a04fc1d7071602e40c689ac803f19643c389df13220e5c4bd83e713a204bc4d68b19129a0e8c1d2838b113a0c14183885b039e07444eb8bd301921d0457984e70116268c00f805b02e21e5c41e814d088e1094050810d013e12d4076893481932c6416f80f10e6e20a4415822b00e203240a68131013605cc0be862e83a31cf467780f0814f1b2c0528b1b0cad02760e8873f0cee140c03d409785b2075c44e81d3012e02ac0538b4f126a268c16e894d05a6227433c8677041e11dc12786a313a6016404e80ef00721b6439d41d38cf219dc0e58c710131074639f873d052a13ac0284001800202ac0f7808b00721cea0ddc1bb17f106c60a7833913b503e62e7855509de169205cc0f906060a4c0a789db113a1b2c5b689a319fa005c0e8899107420134028886b0fd2011c05c8af716ee2bfc3c385071a0606c205cccfd0526018c406810f000202e40e940b38166258c18381d38f2e155a059c9910526053c4ed8b6d134622741818017126a02cc67e878b01bd07460a789db06660cfc19c8963126a264400b8ac9134507264028505173a1cea0e3c14f13b60ce42a8820106360c5c052838b0aae156403b843316aa27520dbc01b03431e2c4ee413987ce1f0c5e283ad18ee0a0409c8233036e06820e2c9d3003627c20bfc17f0ae107061f0806d106506a63ba8d74830b157c2b18459030a01aa0bcc0510f1222720a0c1410b86170444b8050828322744d685cf00a101de3c98141135a17442e7889d02f21e1c6ba8059037a01443dd82db0df2100403880f7102606a4527877700ed06f6339811f00f61cec28180b080b30f4402c83fc837735d460e87bf0e1a05d20d9c14f13b621144d6407780ee26aa0adc3a102b506c610c870883570d3c16e879707f5067e0d48400832f01a4416418f81b20e0a05bc6790f762d5a041c0af016e020a0c6c3570ea5062e02880ea82eb35d412280b502d32b3c119415984aa03c20a8c8cd1241053e3be802113b5040e42a8962816b35d41228bf907de0fb408887210a021e241f38991078e22746b680210eea1ddc3d489db13aa26fc19c8f23129a053c4e9815104be02d40498325064603745a58d9d01ce03a410e821f08ea040c07b856e82a31b7434e86bf0a1e1d8a05ac7891ada22741e38d7517f20f9c4c883ef07da0444280802113b61dd44ea8777137e053c4e98f23129a0ce4192832316960214074821d043e02d403d896310020e740f78308829f0ce4192832301ba039c074821f1a2201ec037880110e61c1c365865916962cfc0648b56829b2fe41c1838b0f3500f62a7845f007902d606680b482871a6c65241418df60f5201fc20f007e0f3404a413f819616da09bcb09013219da010c76f004235d2096c14f13a9020e041804c8257110c5368657052a043a094c071009904965ab865a80cb0194625412380ca08b2019c065006609e2090c03300ca09fa08fc03300ca0a3a064c0650066032201ac065006900e603280388237019401981c0823301940198c9e822b01940198dcc81fb019407e410f80ca389a085c065038900de0198065006d040e0198065191103de0198065168903ce0328b3281e301945de40ef806601945a340eb8066019442c40df80ca) (ReplayFast.packedGroup 6 0x15bc2818120808b30746cb8bf8808700140a78319063a08044a683711af2049c4d1403d8daa2772018c07513bd0016045800513b9009e078809c802b01042b8400591d635d400289d90eee26fc1f38015135a19cc4eb8031022e1c342eb812d0ae2096c042801f8b2a041a00ac00513b200b4007801512c60fdc4e8889d0b8e333400f8d75048a36842ab877707ce045c05189bf0bae0c24566862d0746019200fc02d13a2171c00289d91aea09142aa83e7022e175c2064005805a00544b183f713a2007c4d68029199a001429580770c5618cc37c86fb02ee36840484005805a274400a8963003e26b4021800f005233341b9889d000a01744a68827004e155c2aa830708d609c40ed8db90105009e44e802d13a2010c0078ccd00a2291c3398027018e0c2401e8119084e02c2021c3a30da6031a002c01512c6003c01689d1003e26b44eb812f13a635d41f380290aaa155c6d08231199a19cc1fb889d00b61fac40f8045000a020c0f78425084e0c24058838b07060e0437a8bd300ce04345c886be800b016c41e8051000a086c22480f11b8e33640758af2807b1be4075401f802a258c016803d0462010c03186fb0df20fdc4e8808107461e543cb801f13a6012429587410c6618ac16f8177032d0126118802d001e274444e805b00a203c43f581bd15e601244d1819b1942165449a401f805a007a040c01512c6003c016803d0462010c031855107ee274444e830b06120294040879b0b96048c296862313460c4c4e98c310cae029c02d8581107a084c4df40818df200b44e8889d0da21b4c3c9818a80c700b400789d1028e17341d28733010d010e01e8231002a258c007802d07ee274402180770102018c0a385cd074a1ce4043cbe3061502061d185f680ef14ac66f4063801e22740ac4043805a274439e8cd90d921b2c4d1816313a500f61b9894d001e0fdc10c8323064e05ec0218a60802b277400781a913aa035c0318e8b002a25340698219126a2b7c4df401580c600544ec80d713ba275c01e807701c5018e00a89d901ae0dcc0d489d513ba003c1fb802d13a226b404089d3178a253410c8d750eee26fc0318a6117fe2b340218328802b035c4eb8d750eee0f9c4df8117002a175c05c401f803e195a040c02d13a21b2c54480b3018d01de0eb8a8913a5018e1d6802d06ae3a2c18c89ad0052297201fc0a5019a084449a40319aea00c40d489d513ba003c0a789db078e035c1f389911e460c8c4a6820f079a075c0f98102806335d401889d3035227544ee8019113a1ddc4df80d714d61bd411f870d0cf219dc688817113b211dc394803e8063035c00c814f13b62f4c35a838b02ce2e44076845f02a619bc1a68962805b01dc4ef814f13b600c44c880c9005a258c1a280630ad61cc431083d3064a02a44ea8109044605242c3817d134609a4062402d829e276c0188991005a25341a780a913aa01dc4ef808114a101de3bb8062805b00c44c880c913ba04c404b89dd040200b44d186a30f1625ec508843308b634546c1402d8402025c4ee80770d9219bc219802c80ef02a44ea80b7012e03244ee80a913aa1cec04380311322025c06489dd001e15443cb8076810f021c05840b780c6032437b877713bd02a63bc8062814319bc219855880c7277405080970062264406485510c4222740078d9d169602a44b1835f01f206cc7198063104902a60a789db012e03240078031132235d405080a9129a0b740d58c590aae0e2c052831d03ae08ec10c80748153025c064800f006226444df802313a602840e3835b14aa24d2050c0c9006226444ee8131137e00c44c880a9079e0282054c17b02fd028605489dd01920284398814f00621f3c3ce8097132226fc0a685510c4222743c985cf039201ec03880f71026293c2e880ef02820e7c0cf40a981420324398814f00621f3c4ee8097132222742aa877513aa02a4364879b037a0e7c05b40a993ba03240508731029e00c43e789db1322025c0a68555086602a44b1877513aa19bc0eb82011afe2532054c5a50f5630ca050c9dd006226444df8621113a275c5fc8d750f0e05d43ba86f5047e275433b8171079e19e453980f70215025e4ee81050142277c3bb89bf00ea053c4ed811d134600c44c880a912c627741ce814d00b2369443e80a10c42227407e822301ee149c37c80970e7d033e22f8d20815302a44e989dd020a00c409c8990815326b44ee80d7048a06ec4ec815b17220ed406780a90639056e4d68153015219bc18e845f08ae033c07640a9823a268c4d680311322075c100894d155e02a20a9cd2108be19bc18a8566829b00c40d889908273008c4ee411d935a047406441318046274a08fc58d14d6268413d8106823b00c44c8858d13ba008c65089d2821f1ddc4df4109829e276c4c8833901021bdc58b8677064a04242b689be820f054c0c2410583762762080c775025903f667684710cee15d437c80fc81431e1c4ee40758eea2752018c0a112c6053c4ed8333006227546b689df00ea1bd41fb889d13ba1e2c3bb89bf1a22275c3908723022205c4058867908ee087c0e080f2806335b401840eda0120472070c2cf0326147c08840df8f961edc494823280eb27746ba89d701be1f0c1198acf11d5019e140827b00ea04442688b8500cd037e06f8d7480e70f8c03940df87ce)))) (q (q (ReplayFast.packedGroup 6 0x273450388af17d63fdc04f801703c625ba019c021000600143c489cd0a0201fc364800f005e281c598825f13de002406b8d75133a04cc19c8d990eea27dc11780230062268413d86bb00d613ec0198029805228f2019c07f000635d410481990a4100c60eb89cd13de22bc07480e512820c8433d840b08ea11c404f80bf03c6255c4b7804b06b6098a017c021000600143c48a0704be27bc00480d71aea35b41e383ed07de0f9c088899d0a020ce432c82070396366419280d3139a03a40118069022a208c57b8220804700845038f2312ae0ce419280db0cb237146cc8657040e22bc52a80dd01d2004c4a08425087a10ec03889a71376009440d80c116ae070c1cd8df68027195c21b80f2801f000c6ba87750042000c00287890e6227bc5038d6d13ee003c009833d043219ec33c850b05761c1c438832702f601a2009c003000a1e2445a873101ae35d46b68957002626741e783d1004619ec33c850b0e0e01bc43940238006035c6ba83c7004628f40028789064200b63bb802980562732007c021000600143c48a0713ee22d40aa86c9115e035c6ba8f2312ae004c4ce8339040e087c10e86590cae0c946e2802907da0fbc08885010eee273407480e7001d00a600180d71aea008c3bb801b800a1e244e6826d0c06006a011c7bf02d1006e45789cd14e60102009c7c107ce0ec417b80df1f260e0a004c003000a1e2406b8d7514d623d4004800d8eea001a004c021000635d406b83e7000a1e24503899d06720f1c36489ef0cb20c8c0eb820f0799000e00d8eef0012052c00180cb0506003436389a111ea247c26e807307e50036004801b1dde000c065814b028a00340178012801b002400d8eef0296077c00180cb028a16a400680130d921adc2d88e2b0a3e01e459e80888027391c526806b0222061c615400389be16c4010801b002616a477780090052003426f8145027622d40018c1b05020f1436389f90dea1b2426f802d00d619dc27e8cd6802716a400d8eef001200a400684df0032052c0a2878702c204ec36488b504be195c2198431184611a40098a9305020f144fb400d93de1e1c0e240098062006c777828d0066006c77780230f0e002401e801b00461e1c004800d071625c401d834d007d00ee00d8eef0066008c3c38009049a0d1c0b0801b0f0e25c44cf803b00d605b411e80db032204441408389078e0d7a01dc27b05561b02004c01b0011008e0108a070046267419c801b004600cc777803b007b34841da84d701aa04fa01dc99d12de0e2c00d81b9007600f45e4803f80363bbc35a8ebb149100f611e80db06bd00ee3d0896e8067006c77780330d7a0e2407085b2806716e400d8eef04d604fa018c4df0b6d00b632b8433007500a60a5814509be00bc4888c8b00d6105c088402380363bbc1a385b700e6023a007c11b00f500360278a0880170d145c0400593ba00b45fc8d750016258c0d489d50eee26fc00680290f2600142b384330cae274c0678042800b00b4006802913a200144c88d750eee26fc005803f12c5003601187311aea1ddc4df802d13a2003c0028991159a06a44ea82230016258c60e878714e601c4034881b107221c43838a61161219e46888aab129a2aa44e98d65001a07b40928659007a111a011c0311aea1ddc4df802d13a2053c007800513222b340d489d5044602d40058963113a27643ea80230f6e29cc4e985d700e22c14587812d0ade042c3f38935008e059457f894c806335d43bb89bf005a2744007800513222b340d489d50016258c60e889d0dea1c3453089d9129a008c3dd80771612344455589d3006e268c10086a302aa0a42006c071109e01ec0028991005a27445298d651892015c0d18178801735d43ba800b005a0034014800513220e7400789d1061602944ea8a73006226fc283850d0c620694671893480632754005802d001a00a40028991073a003c18580a514e602c44df846f19c2268a005c00f000a26441ce80310066002c2008e3305660164038400b913a00b44e8800d0b961734018804500b6202c01985c7000a26441ce800f061606740d280710176002c0d74045805a0034014800513220e7400789d1061602941848d7500c22b844e981a5062624d46718101137d00ce01689d1001a172c2e685c7005200144c8839d001e0c2c0528309113a201c0268ae1034a24d405d8ce3195226fa018c02d13a200342e585cd001e00144c8839d0612227431284011c662b8412a83d102510036007802d13a200144c8839d061235d43c3889d0b4a0a54006804513460124018805900ea088c036806910be21c42fc8aab0e0e1b440194031801a00144c8802d13a2003c2d28045134601241ce8309052a1e1c44e8121044600c2024c02d13a235d4292862b0eee17844df400d800a26441ce800f005a274418485a5052a35d460e86f50e361c3411f89d513b205c43658b79016219e400682b100e2206c10c81ee808b00144c8839d001e00b44e883090b4a0a54364830b1aea2fe444e804500920f1c1f78e330fda0fec5fd8157033a09546048c910a020034046807118a101266ba810f183a2fe40028991029e00b44e8800f0b4a1b2447a83030d821afc033839d06120a540eb8d75113a2dfc3ba8d4d13aa055411180490bae17843db80710faa013407c86d5135a050c4e940498c56) (q (ReplayFast.packedGroup 6 0x4dc038800112de3484272802b00250006010881b0046000c6ba80090e1a097c0028789140e1c6c4fb86f50cf2087c1c586530d5e08c4356823f02e222bc06b868d00160c2c0128001147900560108003000a1e246ba87770012008c1c5870d0e36194c357823104be27dc11f81710dea281c45780d707ee37cc1d684e512de005433c830b10fa087c05581eb004d004e10f821d0026027c23b847500de01c441f8853103614bc39d8ee70072049409a8447015a026a012c0a51a5202bc4a089bb036a070a011c00301ae00143c4801f8042007c503401b800635d400480050f121c6c37a8469091500360018d7501ae002411f83ef001a006c5e9818e8037008400180d7000a1e24503801b003f0ce4199899d075a25ba00dc38b001a000c06b8d75001208fc00d80d906fa00760018d75001200143c4871b13ee1bd4530867912ae083c0ea81d703e60c244b7401b8006035c6ba8009047e0fbc35a80950eee005600180050f1235d4004871b13ee1c3412f823f02e21bd445789cd00272fac09b400d800600143c48d7501ae00343628f3d002e0df400980db002a00b451e40158042000c00287891aea002438d89f70dea1c3406b823f001a06440c18a6112ae1c8c00c822f0ca60054448801b1a42234c0c0826504ce044c7b2401b800600143c48d7501ae002411f81910306005438d89f70dea19e410e8a61049a0c0c21884e5000600143c488af0866114c2268093134e3e2c09540159be61f0c07d8430802710940018d7501ae002411f83ef0eee00540ca816b0025005600180050f1227346ba80090e3627dc37a88af0bae15bc33c84770029005e0018d750012035c11f83ef070604f43bb801380d6003e00180050f1235d4004871b13ee003c7fb844d0861003e00180050f1235d4004871b0dea122a006c0031aea002406b823f07de1af41c0802109aa002400c8653000600143c48d750e3627dc503870d0e461bd406b838b1be634844ce889112de37841a28679041e0c242458b1d0eee06047fb40098042000c6ba80d70026003400486c10502069c10486bf0a2e03441f78171000a1e244e68a07147a09ec26a806b002e175c00789ef115e017c2b887751fea26e44fb896f07160ec45068309133a078c111809e8013003435f80031aea035c0098017148a069c10485d70012145c449801d1aea1dd411e80a5000a1e244e680d7147a030c7ac8a4f13760adc4a040178006003400480d70d82019c35f40138042000c00287891aea035c0068009140e1b0435f806700260ce4199899d14fa25ba009c0210006035c00686c100121afc03380131aea0e0c1c580050f12281c00789ef0eea27dc3bb89cd050208bc3db80170036267453e81170f86104c4b7825f04da21f45f580310ae1006e0108003000a1e246ba80130eee1edc06b800d0d82002435f806707060e2c3ba89f7139a22bc6b683f700b2088c00d8a3d04da1f5402f8a730e62042c037890d0cf1006e00180050f1235d4009877513ee003c4f787770f6e035c111800d0d82002435f806707060e2c02c83f7139a005c140822f04de22bc3df825f10fe006c5a78327134e087408f80930b7e15c42b985ab013211d433a8557015a00d401b401b939a22bc0738031064219ec0e68098802f00143c488af1aea0c8c192821d043e03a4073809f026e017c51b87bf0f86097c4ce86f900aa008a009c021001a1b0400180d700121afc0338281000a1e246ba8a07078e0fbc1f38111133a136c268833901da1ddc4e6832514aa036c00b8940801f000c6ba8777000600143c48d7501ae003436080090d7e019c13d89cd002610cc449842d09ea01f4076800f0eea0e0c4fb816d047a036c07a8b4f134e007c04985550b5615c2007c0210006003435f801309ea035c21680ed1126140421980050f122734007899d140e35d4360800900ce131c45783c70eea006c4fb866b1e46255c35180dd1fee10a2009c003001a1afc06b86c1050235d400983ef0222134426d80ed001e0024033866f003700841e380050f12267450383391aea1dd44fb8f2312ae08041928f3301b6005e05e823c8027008400180050f12003c4ce8a071aea035c19c800d0d82002435f80670eea27dc337838303ae0e2c43e896f1a42080418a84d512ae32d411e400f8042000c00287891aea035c00686bf0d8200240338a7d12de0f9c5038383071637cc43e84f514b500360018d75000a1e240068021000600143c48a07001e097c4f786c901ae005c019803d02220094009832b06660cfc4b789411d1603fc1d685e30125004e32b8003000a1e240b88d75007600841fb80050f12273450388af0f2235b442d81cf00da20cc1f08323064a2954791801301b6006c4a089570312269a012c021002e00f40888171000600143c486c9001e00cc4e6802f140e2cc412f89ef001222bc06b8d75133a04cc3ba833913ee08bc32c885b134209ec32b81cf00d610cc037807100461394429881b00620c9c5a7803f16ae0094382839b1b2226ea01fc05305b600d43a0867500be14ba01ec0030d92003c0178acf01ad00ce00180d2802f000c6ba87770d92000c002878913de196403f86c9001e000c0178d750066005c3e18232802f000c0028789139a097c4f780d71aea28f45a4805f159a00ac4a0801700771dd44fb40178042) (ReplayFast.packedGroup 4 0x143c4801f001e0e2c0058003000a1e240048d75000227bc38d89f70dea1ddc008845114e9004600180050f1235d44b780090e3600044f78007179219ba007c00b000600143c480d7001235d400089ef0e3627dc37a8d2108aa135466b8676801b19e433b8b09043e0262005c00301ae35d4004823f07de002c35a8095070600143c4871b13ee05c437a88af0eee273400f800d01b619dc5848d2d0131003600180d7000a1e246ba8009047e0fbc0058383003e0e2c35a871b000227bc003823d014a0c2c4b78011062a0284049400b8006035c6ba8009047e036401080031aea002439080d7000a1e2438d823f07de00044f780071a6e224c5e9838b140e19bc0eb81fb0a11000600180050f1235d400480d7047e0fbc00086b907020e241c5801f0016007406c400b8006035c6ba8009047e0fbc00086b907021c343298b31055601ac35b801b0eee003a000c00301ae35d4004823f07de00045e9818f0002000c6ba80090036035c11f83ef070209ec35e80168003006c00680010042000c6ba80090e361c3411f81830322036c32986ad0012000c002878901ae35d43bb87a51fc600a2000c021003600340018d7500121c3438d86530d5a123c002878913ee097c11f81710dea22bc06b8777139a00544ce86790cee087410f809f08ee))) (q (ReplayFast.packedGroup 2 0x115479e809300d62b5c09e8941035a1564052816e801b000c00287891aea002438d800113de001c3bb866f000600143c4896f001600646ba800901ae08fc1f7815103ae008400180050f12273450383331aea002438d823f000227bc00389f702e21bd4457830d0cee00347fb80af02c626ea007c00301ae) (q (ReplayFast.packedGroup 1 0x1bd4007800d07060e0409e827b00d61154337820106ed00360078003000a1e240058d7500121c6c06b823f000227bc003872112de0034219889308ae) (ReplayFast.packedGroup 0 0x143800b000600143c48d7500121c6c06b823f07de00044f7800713ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,(R Z4161 u53 53),Z886,Z886⟩,(R (R Z1613 u64 64) u160 160),Z2412⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3900,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1045,Z1775,Z2630⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3992,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1215,Z1958,Z2823⟩,⟨⟨(R u71 Z714 71),Z4084,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1476 u89 89) u125 125),Z2251,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3500,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z921,Z1638,Z2435⟩,⟨⟨(R u65 Z405 65),Z3924,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),Z1828,Z2688⟩,⟨⟨Z569,Z4010,Z569,Z569⟩,(R u27 Z1339 27),Z2005,Z2846⟩,⟨⟨Z752,Z4102,Z752,Z752⟩,Z1497,Z2270,Z3231⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,(R (R Z977 u52 52) u148 148),Z1705,Z2478⟩,⟨⟨Z451,Z3948,Z451,Z451⟩,(R u71 Z1144 71),Z1849,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z612,(R Z4030 u126 126),Z612,Z612⟩,Z1386,Z2049,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z786,Z4124,Z786,Z786⟩,(R Z1531 u126 126),Z2335,Z3299⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3756,(R u70 Z275 70),(R u70 Z275 70)⟩,Z997,Z1741,Z2579⟩,⟨⟨(R u27 Z480 27),Z3972,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1186,(R Z1900 u69 69),Z2783⟩,⟨⟨(R u6 Z653 6),Z4053,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R (R Z2165 u105 105) u110 110),Z2905⟩,⟨⟨Z852,Z4140,Z852,Z852⟩,Z1558,Z2387,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4166,Z895,Z895⟩,Z1620,Z2416⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3906,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1057,Z1796,(R Z2643 u113 113)⟩,⟨⟨Z554,Z3996,Z554,Z554⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1976 7),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z723 71),(R Z4088 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1480 u89 89) u125 125),Z2256,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3545,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z937,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2450⟩,⟨⟨Z425,(R Z3930 u53 53),Z425,Z425⟩,(R u70 Z1102 70),Z1833,Z2692⟩,⟨⟨Z576,Z4014,Z576,Z576⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2019,Z2854⟩,⟨⟨Z761,Z4112,Z761,Z761⟩,Z1505,Z2276,(R u123 Z3244 123)⟩⟩,⟨⟨⟨Z164,Z3661,Z164,Z164⟩,Z982,Z1716,(R Z2483 u110 110)⟩,⟨⟨Z459,Z3956,Z459,Z459⟩,(R u71 Z1152 71),(R (R Z1875 u5 5) u53 53),Z2753⟩,⟨⟨Z619,Z4035,Z619,Z619⟩,Z1390,Z2060,Z2892⟩,⟨⟨Z792,Z4128,Z792,Z792⟩,(R u27 Z1535 27),Z2342,Z3309⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3817,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1001,Z1746,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u27 Z493 27),Z3977,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1193,(R u6 Z1920 6),Z2792⟩,⟨⟨(R u70 Z670 70),Z4057,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1422 u91 91),(R (R Z2169 u110 110) u122 122),Z2909⟩,⟨⟨Z860,(R Z4145 u126 126),Z860,Z860⟩,Z1569,Z2392,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z900 27),Z1627,Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3912,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1800,Z2677⟩,⟨⟨Z560,Z4000,Z560,Z560⟩,Z1307,(R u71 Z1991 71),Z2836⟩,⟨⟨(R u71 Z730 71),Z4093,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,Z2262,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3602,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z951,(R (R Z1687 u105 105) u113 113),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z433,(R Z3936 u126 126),Z433,Z433⟩,(R u7 Z1116 7),Z1839,Z2697⟩,⟨⟨Z580,Z4019,Z580,Z580⟩,(R u27 Z1378 27),Z2034,Z2859⟩,⟨⟨Z769,Z4116,Z769,Z769⟩,Z1510,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z190,Z3690,Z190,Z190⟩,Z986,Z1722,(R Z2487 u110 110)⟩,⟨⟨Z468,Z3960,Z468,Z468⟩,Z1158,Z1881,Z2767⟩,⟨⟨(R Z628 u69 69),(R Z4043 u53 53),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1394,Z2117,Z2897⟩,⟨⟨(R u65 Z824 65),Z4132,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1540 27),Z2348,(R Z3313 u126 126)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3824,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1028 u5 5) u53 53),Z1754,(R Z2593 u122 122)⟩,⟨⟨(R Z521 u91 91),Z3982,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1200,(R u6 Z1925 6),(R Z2804 u126 126)⟩,⟨⟨Z686,Z4062,Z686,Z686⟩,(R Z1426 u91 91),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z872,Z4152,Z872,Z872⟩,(R Z1581 u91 91),Z2399,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z907 27),Z1634,Z2427⟩,⟨⟨(R u1 Z379 1),Z3918,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1086 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2684⟩,⟨⟨Z564,Z4004,Z564,Z564⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2000 71),Z2841⟩,⟨⟨Z745,Z4098,Z745,Z745⟩,Z1492,Z2266,Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3632,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z963,Z1698,Z2468⟩,⟨⟨Z442,Z3941,Z442,Z442⟩,(R u7 Z1129 7),Z1845,Z2730⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1382 27),Z2042,Z2875⟩,⟨⟨Z777,Z4120,Z777,Z777⟩,Z1519,(R (R Z2328 u105 105) u125 125),Z3295⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3749,(R u70 Z271 70),(R u70 Z271 70)⟩,Z992,Z1730,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z473,Z3967,Z473,Z473⟩,Z1172,Z1889,(R Z2776 u53 53)⟩,⟨⟨(R u6 Z644 6),Z4047,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1414,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2901⟩,⟨⟨Z846,Z4136,Z846,Z846⟩,(R u27 Z1545 27),Z2383,Z3318⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3868,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1037,Z1768,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z527,Z3988,Z527,Z527⟩,Z1210,(R u70 Z1944 70),Z2812⟩,⟨⟨(R u7 Z697 7),Z4080,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1449 u25 25) u157 157),(R u123 Z2206 123),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z878,Z4157,Z878,Z878⟩,Z1589,Z2408,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,(R Z4163 u126 126),Z889,Z889⟩,Z1615,Z2413⟩,⟨⟨Z315,Z3901,Z315,Z315⟩,Z1048,Z1777,(R u123 Z2638 123)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3993,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1269,(R u7 Z1965 7),Z2824⟩,⟨⟨(R u71 Z717 71),(R Z4085 u53 53),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1477 u89 89) u125 125),Z2252,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3505,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z925,Z1639,Z2437⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3926,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1097 70),Z1830,Z2689⟩,⟨⟨Z570,(R Z4011 u126 126),Z570,Z570⟩,(R (R (R u27 (R Z1344 u25 25) 27) u59 59) u155 155),Z2011,Z2847⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,Z1499,Z2272,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z161,Z3644,Z161,Z161⟩,Z978,Z1707,Z2479⟩,⟨⟨Z453,Z3951,Z453,Z453⟩,(R u71 Z1146 71),Z1850,(R Z2750 u125 125)⟩,⟨⟨Z613,Z4031,Z613,Z613⟩,Z1387,Z2051,Z2886⟩,⟨⟨Z787,Z4125,Z787,Z787⟩,(R Z1532 u126 126),Z2337,Z3300⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3757,(R u70 Z276 70),(R u70 Z276 70)⟩,Z998,Z1742,Z2580⟩,⟨⟨Z481,Z3974,Z481,Z481⟩,Z1187,(R Z1901 u69 69),Z2785⟩,⟨⟨(R u70 Z661 70),Z4054,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2906⟩,⟨⟨Z854,Z4141,Z854,Z854⟩,Z1562,Z2388,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,(R Z4167 u126 126),Z896,Z896⟩,Z1621,Z2418⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3907,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1060 6),Z1797,Z2674⟩,⟨⟨Z555,Z3997,Z555,Z555⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u7 Z1977 7),Z2833⟩,⟨⟨(R u71 Z726 71),Z4089,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2258,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3546,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z948 u91 91),(R u65 Z1670 65),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z427,Z3932,Z427,Z427⟩,(R u70 Z1103 70),Z1836,Z2693⟩,⟨⟨Z577,Z4015,Z577,Z577⟩,Z1375,Z2025,Z2855⟩,⟨⟨Z763,Z4113,Z763,Z763⟩,Z1506,(R u61 Z2279 61),Z3245⟩⟩,⟨⟨⟨Z187,Z3663,Z187,Z187⟩,Z983,Z1718,(R Z2484 u110 110)⟩,⟨⟨Z460,Z3957,Z460,Z460⟩,(R u71 Z1153 71),(R (R Z1876 u5 5) u53 53),Z2764⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,Z1391,Z2061,Z2893⟩,⟨⟨(R u1 Z795 1),Z4129,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1537,Z2343,Z3310⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3818,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1002,Z1748,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z501,Z3978,Z501,Z501⟩,Z1194,(R u6 Z1921 6),(R Z2800 u126 126)⟩,⟨⟨(R u70 Z673 70),(R Z4058 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1423 u91 91),Z2170,Z2910⟩,⟨⟨Z863,Z4146,Z863,Z863⟩,Z1570,Z2393,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,Z902,Z1628,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3914,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),Z1812,Z2679⟩,⟨⟨Z561,Z4001,Z561,Z561⟩,Z1309,(R u71 Z1993 71),Z2837⟩,⟨⟨(R u71 Z732 71),Z4094,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2263,(R u61 Z3166 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z952,Z1693,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z434,Z3937,Z434,Z434⟩,(R u7 Z1118 7),Z1840,Z2698⟩,⟨⟨Z586,Z4021,Z586,Z586⟩,(R u27 Z1379 27),Z2035,Z2862⟩,⟨⟨Z771,Z4117,Z771,Z771⟩,Z1512,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3696,(R u6 Z261 6),(R u6 Z261 6)⟩,Z988,Z1724,Z2541⟩,⟨⟨Z469,Z3962,Z469,Z469⟩,Z1163,Z1883,Z2768⟩,⟨⟨(R Z630 u69 69),Z4044,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1395,Z2135,Z2898⟩,⟨⟨(R u65 Z830 65),Z4133,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1541 27),Z2351,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3825,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1032,Z1757,Z2594⟩,⟨⟨(R Z524 u91 91),Z3983,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1202,(R u70 Z1935 70),(R Z2805 u126 126)⟩,⟨⟨(R u7 Z691 7),Z4077,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z873,(R Z4153 u53 53),Z873,Z873⟩,(R Z1585 u91 91),Z2401,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z911,Z1635,Z2430⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3920,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u70 Z1089 70),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2685⟩,⟨⟨Z566,(R Z4005 u53 53),Z566,Z566⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2002 71),Z2843⟩,⟨⟨Z746,Z4099,Z746,Z746⟩,Z1493,Z2267,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z973 u52 52) u148 148),Z1699,Z2469⟩,⟨⟨Z443,Z3942,Z443,Z443⟩,(R u7 Z1130 7),Z1846,Z2736⟩,⟨⟨(R Z604 u5 5),(R Z4027 u53 53),(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1383 27),Z2043,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z778,(R Z4121 u126 126),Z778,Z778⟩,Z1528,Z2330,Z3296⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3750,(R u70 Z272 70),(R u70 Z272 70)⟩,Z994,Z1731,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,Z1178,Z1890,(R Z2777 u53 53)⟩,⟨⟨(R u6 Z648 6),Z4049,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2902⟩,⟨⟨Z847,Z4137,Z847,Z847⟩,(R u27 Z1546 27),Z2384,Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3896,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1039,Z1769,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z528,Z3989,Z528,Z528⟩,Z1212,(R u70 Z1947 70),Z2813⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R u123 Z2216 123),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z880,(R Z4158 u53 53),Z880,Z880⟩,(R (R Z1609 u64 64) u160 160),Z2409,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4164,Z892,Z892⟩,Z1616,Z2414⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3902,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1051 u69 69),Z1778,Z2639⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3994,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1280,(R u7 Z1967 7),(R Z2829 u53 53)⟩,⟨⟨(R u71 Z720 71),Z4086,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2253,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3519,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z928,Z1640,Z2439⟩,⟨⟨Z421,Z3928,Z421,Z421⟩,(R u70 Z1099 70),Z1831,Z2690⟩,⟨⟨Z574,(R Z4012 u126 126),Z574,Z574⟩,(R (R (R u27 (R Z1345 u25 25) 27) u59 59) u155 155),Z2016,Z2849⟩,⟨⟨Z758,(R Z4108 u53 53),Z758,Z758⟩,Z1500,Z2273,(R u123 Z3242 123)⟩⟩,⟨⟨⟨Z162,Z3645,Z162,Z162⟩,Z979,Z1710,Z2481⟩,⟨⟨Z454,Z3952,Z454,Z454⟩,(R u71 Z1148 71),Z1851,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z616,Z4032,Z616,Z616⟩,Z1388,Z2054,Z2890⟩,⟨⟨Z789,Z4126,Z789,Z789⟩,(R Z1533 u126 126),Z2340,Z3307⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3810,(R u70 Z277 70),(R u70 Z277 70)⟩,Z999,Z1743,Z2583⟩,⟨⟨(R u27 Z484 27),(R Z3975 u126 126),(R u27 Z484 27),(R u27 Z484 27)⟩,Z1190,Z1905,Z2786⟩,⟨⟨(R u70 Z664 70),Z4055,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R (R Z2167 u105 105) u122 122),Z2907⟩,⟨⟨Z856,(R Z4142 u53 53),Z856,Z856⟩,Z1563,Z2389,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1622,Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3908,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),Z1798,Z2675⟩,⟨⟨Z557,Z3998,Z557,Z557⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u7 Z1978 7),Z2834⟩,⟨⟨(R u71 Z727 71),Z4091,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2260,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3550,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z949 u91 91),(R u65 Z1673 65),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z428,Z3934,Z428,Z428⟩,Z1105,Z1837,Z2694⟩,⟨⟨Z578,Z4016,Z578,Z578⟩,(R u27 Z1376 27),Z2028,Z2857⟩,⟨⟨Z766,Z4114,Z766,Z766⟩,Z1508,(R (R Z2298 u41 41) u173 173),Z3247⟩⟩,⟨⟨⟨Z188,Z3670,Z188,Z188⟩,Z984,Z1720,(R Z2485 u110 110)⟩,⟨⟨Z463,Z3958,Z463,Z463⟩,(R u71 Z1155 71),Z1879,Z2765⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,Z1392,Z2062,Z2895⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R Z4130 u126 126),(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1538,Z2345,(R Z3311 u126 126)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3820,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1003,Z1751,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z504,Z3979,Z504,Z504⟩,Z1196,(R u6 Z1923 6),(R Z2801 u126 126)⟩,⟨⟨(R u70 Z676 70),Z4060,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1424 u91 91),Z2188,Z2911⟩,⟨⟨Z866,(R Z4148 u53 53),Z866,Z866⟩,Z1575,Z2394,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z903 27),Z1629,Z2424⟩,⟨⟨Z368,Z3916,Z368,Z368⟩,(R u6 Z1076 6),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2680⟩,⟨⟨Z562,Z4002,Z562,Z562⟩,Z1312,(R u71 Z1997 71),Z2838⟩,⟨⟨Z735,Z4095,Z735,Z735⟩,Z1487,Z2264,(R u61 Z3167 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z954,Z1695,Z2466⟩,⟨⟨Z437,Z3938,Z437,Z437⟩,(R u7 Z1120 7),Z1841,Z2699⟩,⟨⟨Z587,Z4023,Z587,Z587⟩,(R u27 Z1380 27),Z2038,Z2863⟩,⟨⟨Z772,(R Z4118 u53 53),Z772,Z772⟩,Z1513,(R (R Z2326 u110 110) u125 125),Z3257⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3743,(R u6 Z263 6),(R u6 Z263 6)⟩,Z989,Z1725,Z2560⟩,⟨⟨Z471,Z3964,Z471,Z471⟩,Z1168,Z1884,Z2770⟩,⟨⟨Z633,Z4045,Z633,Z633⟩,Z1412,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2899⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4134,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1543,Z2353,(R Z3316 u126 126)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3854,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1034,Z1760,Z2613⟩,⟨⟨(R Z525 u91 91),Z3984,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1204,(R u70 Z1938 70),Z2806⟩,⟨⟨(R u7 Z694 7),Z4078,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u61 Z1432 61),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z875,Z4155,Z875,Z875⟩,(R Z1586 u91 91),Z2404,Z3376⟩⟩⟩,⟨⟨⟨⟨Z35,Z3489,Z35,Z35⟩,(R u27 Z913 27),Z1636,Z2432⟩,⟨⟨(R u65 Z396 65),Z3921,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1091 70),Z1826,Z2686⟩,⟨⟨Z567,(R Z4006 u53 53),Z567,Z567⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2003 71),Z2844⟩,⟨⟨Z749,(R Z4100 u126 126),Z749,Z749⟩,Z1494,Z2268,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3635,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z975 u52 52) u148 148),Z1701,Z2470⟩,⟨⟨Z448,Z3944,Z448,Z448⟩,(R u71 Z1139 71),Z1847,Z2742⟩,⟨⟨Z609,Z4028,Z609,Z609⟩,(R u27 Z1384 27),Z2045,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z781,Z4122,Z781,Z781⟩,(R Z1529 u126 126),Z2332,Z3297⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3752,(R u70 Z273 70),(R u70 Z273 70)⟩,Z995,Z1733,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R u27 Z477 27),(R Z3969 u53 53),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1181,Z1892,Z2780⟩,⟨⟨(R u6 Z650 6),Z4050,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2158,Z2903⟩,⟨⟨Z849,(R Z4138 u126 126),Z849,Z849⟩,(R u27 Z1552 27),Z2385,Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3897,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1041,Z1773,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z532,Z3990,Z532,Z532⟩,Z1213,(R u70 Z1950 70),Z2814⟩,⟨⟨(R u7 Z704 7),Z4082,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R Z2218 u105 105),Z3052⟩,⟨⟨Z882,(R Z4159 u53 53),Z882,Z882⟩,(R (R Z1610 u64 64) u160 160),Z2410,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,(R Z4165 u126 126),Z894,Z894⟩,Z1618,Z2415⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1053 u69 69),Z1794,(R u123 Z2640 123)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3995,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1286,(R u7 Z1968 7),(R Z2830 u53 53)⟩,⟨⟨(R u71 Z721 71),Z4087,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1479 u89 89) u125 125),Z2254,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z931,(R u1 Z1644 1),Z2444⟩,⟨⟨Z424,(R Z3929 u53 53),Z424,Z424⟩,(R u70 Z1100 70),Z1832,Z2691⟩,⟨⟨Z575,Z4013,Z575,Z575⟩,(R (R (R u27 (R Z1346 u25 25) 27) u59 59) u155 155),Z2017,Z2853⟩,⟨⟨Z760,(R Z4111 u126 126),Z760,Z760⟩,Z1502,Z2274,(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z163,Z3651,Z163,Z163⟩,Z981,Z1715,(R Z2482 u110 110)⟩,⟨⟨Z457,Z3954,Z457,Z457⟩,(R u71 Z1150 71),Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,Z1389,Z2059,Z2891⟩,⟨⟨Z790,(R Z4127 u53 53),Z790,Z790⟩,Z1534,Z2341,Z3308⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3816,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1000,Z1744,Z2586⟩,⟨⟨(R u27 Z490 27),(R Z3976 u126 126),(R u27 Z490 27),(R u27 Z490 27)⟩,Z1191,(R u6 Z1918 6),Z2791⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2908⟩,⟨⟨Z858,Z4143,Z858,Z858⟩,Z1564,Z2390,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,Z898,Z1626,Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),Z1799,Z2676⟩,⟨⟨Z558,Z3999,Z558,Z558⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u71 Z1988 71),Z2835⟩,⟨⟨(R u71 Z729 71),Z4092,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2261,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨Z88,Z3551,Z88,Z88⟩,(R Z950 u91 91),(R u65 Z1679 65),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z431,(R Z3935 u126 126),Z431,Z431⟩,Z1110,Z1838,Z2695⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,(R u27 Z1377 27),Z2033,Z2858⟩,⟨⟨Z768,Z4115,Z768,Z768⟩,Z1509,Z2317,(R u123 Z3254 123)⟩⟩,⟨⟨⟨Z189,Z3689,Z189,Z189⟩,Z985,Z1721,Z2486⟩,⟨⟨Z466,Z3959,Z466,Z466⟩,(R u71 Z1156 71),Z1880,Z2766⟩,⟨⟨(R Z627 u69 69),Z4042,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1393,Z2063,Z2896⟩,⟨⟨(R u65 Z821 65),Z4131,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1539 27),Z2346,(R Z3312 u126 126)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3823,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1004,Z1752,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z507,Z3980,Z507,Z507⟩,Z1198,(R u6 Z1924 6),(R Z2803 u126 126)⟩,⟨⟨(R Z682 u110 110),(R Z4061 u126 126),(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1425 u91 91),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z868,(R Z4151 u126 126),Z868,Z868⟩,Z1576,Z2395,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3471,(R u65 Z32 65),(R u65 Z32 65)⟩,Z905,Z1633,Z2425⟩,⟨⟨(R u1 Z370 1),Z3917,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2683⟩,⟨⟨Z563,Z4003,Z563,Z563⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1999 71),Z2840⟩,⟨⟨Z739,(R Z4097 u53 53),Z739,Z739⟩,Z1488,Z2265,(R u61 Z3168 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z957,Z1696,Z2467⟩,⟨⟨Z440,Z3940,Z440,Z440⟩,(R u7 Z1127 7),Z1842,Z2729⟩,⟨⟨(R Z601 u5 5),Z4025,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1381 27),Z2040,Z2869⟩,⟨⟨Z775,Z4119,Z775,Z775⟩,Z1518,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3746,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z990,Z1727,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z472,Z3966,Z472,Z472⟩,Z1170,Z1886,Z2771⟩,⟨⟨(R u6 Z635 6),(R Z4046 u126 126),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1413,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2900⟩,⟨⟨Z845,(R Z4135 u53 53),Z845,Z845⟩,Z1544,Z2382,Z3317⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3866,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1035,Z1763,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z526 u91 91),Z3987,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1207,(R u70 Z1941 70),Z2811⟩,⟨⟨(R u7 Z695 7),Z4079,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u61 Z1443 61),(R u123 Z2202 123),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z876,(R Z4156 u126 126),Z876,Z876⟩,Z1587,Z2406,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u27 Z916 27),Z1637,Z2433⟩,⟨⟨(R u65 Z399 65),Z3922,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1093 70),Z1827,Z2687⟩,⟨⟨Z568,Z4008,Z568,Z568⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2845⟩,⟨⟨Z751,Z4101,Z751,Z751⟩,Z1496,Z2269,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3641,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z976 u52 52) u148 148),Z1704,Z2471⟩,⟨⟨Z450,Z3946,Z450,Z450⟩,(R u71 Z1142 71),Z1848,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z610,Z4029,Z610,Z610⟩,(R u27 Z1385 27),Z2048,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z784,Z4123,Z784,Z784⟩,(R Z1530 u126 126),Z2334,Z3298⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3754,(R u70 Z274 70),(R u70 Z274 70)⟩,Z996,Z1736,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z478,(R Z3970 u53 53),Z478,Z478⟩,Z1184,Z1895,Z2782⟩,⟨⟨(R u6 Z651 6),Z4052,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2904⟩,⟨⟨Z850,Z4139,Z850,Z850⟩,(R u27 Z1553 27),Z2386,Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3898,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1043,Z1774,(R u123 Z2625 123)⟩,⟨⟨Z538,Z3991,Z538,Z538⟩,Z1214,(R Z1952 u110 110),Z2815⟩,⟨⟨(R u7 Z706 7),Z4083,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2250,(R u123 Z3086 123)⟩,⟨⟨Z884,(R (R Z4160 u53 53) u126 126),Z884,Z884⟩,(R (R Z1612 u64 64) u160 160),Z2411,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
