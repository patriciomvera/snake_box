import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (lf 3288703013) (lf 129207314768067) (lf 16712016101)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 532537) (lf 6107586579) (lf 16040911055)) (node (node (lf 14698127515) (lf 14362402902) (lf 14698127515) (lf 14698127515)) (lf 17114325167) (lf 122060489179290) (lf 1720444884026638398)) (node (node (lf 55528088969251) (lf 109964048269376) (lf 55528088969251) (lf 55528088969251)) (lf 47834058006599) (lf 7181492323) (lf 3195163))) (node (node (node (lf 1613957) (lf 3408215) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (lf 35737953443865) (lf 120960574849172) (lf 16040927441)) (node (node (lf 14832345243) (lf 10201735192) (lf 14832345243) (lf 14832345243)) (lf 141300197695649) (lf 139103053717661) (lf 17249067201)) (node (node (lf 56628003282983) (lf 136352864600136) (lf 56628003282983) (lf 56628003282983)) (lf 127008023044291) (lf 128108474179749) (lf 3457321))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 5302214727) (lf 16980484331)) (node (node (lf 2080579607) (lf 14227767301) (lf 2080579607) (lf 2080579607)) (lf 1548443) (lf 999917878962077846) (lf 1153051262549885104)) (node (node (lf 6375858207) (lf 15436226662) (lf 6375858207) (lf 6375858207)) (lf 97322144410151951708749891) (lf 52232909938767) (lf 3482023)) (node (node (lf 89464347826477860678565896) (lf 16913186902) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12101532526851584983048) (lf 13208337187768711561254) (lf 3522869))) (node (node (node (lf 1417373) (lf 3539307) (lf 1417373) (lf 1417373)) (lf 12953460905) (lf 1712209) (lf 1957999)) (node (node (lf 10330428900450345582600) (lf 17046683653) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139101174472861) (lf 1117012018828214424) (lf 136904768684216)) (node (node (lf 2214830105) (lf 126454038577176) (lf 2214830105) (lf 2214830105)) (lf 117111478853827) (lf 1144036915530088606) (lf 3260687)) (node (node (lf 8560118009301034107016) (lf 139653412798566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560262142083443769480) (lf 66527500754985) (lf 3391811)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 1679437) (lf 136904835899561)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (lf 4362543145) (lf 46734814781461) (lf 140203773485287)) (node (node (lf 1946378261) (lf 15301927012) (lf 1946378261) (lf 1946378261)) (lf 35738356260913) (lf 6241869853) (lf 140203773386943)) (node (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (lf 56630687883331) (lf 7181459491) (lf 3490077))) (node (node (node (lf 319495) (lf 3539287) (lf 319495) (lf 319495)) (lf 3154468903) (lf 14027432133) (lf 130307900137643)) (node (node (lf 46731190509587) (lf 1106053) (lf 46731190509587) (lf 46731190509587)) (lf 106115288604825) (lf 52232641372183) (lf 17248919785)) (node (node (lf 14832345237) (lf 12886089792) (lf 14832345237) (lf 14832345237)) (lf 9445602264933595480224) (lf 1135028616763637916) (lf 17249018049)) (node (node (lf 6912598055) (lf 119860995244116) (lf 6912598055) (lf 6912598055)) (lf 8486466157489704943750) (lf 1062977070777794724) (lf 3244331))) (node (node (node (lf 368657) (lf 3457381) (lf 368657) (lf 368657)) (lf 1450033) (lf 7449862223) (lf 130307900350669)) (node (node (lf 5838725143) (lf 14630469637) (lf 5838725143) (lf 5838725143)) (lf 1400987) (lf 119311441764505) (lf 25233924200)) (node (node (lf 14966595743) (lf 16644186232) (lf 14966595743) (lf 14966595743)) (lf 111063963566275) (lf 69825364418639) (lf 3178761)) (node (node (lf 128104447402149) (lf 128657491050586) (lf 128104447402149) (lf 128104447402149)) (lf 128106595147973) (lf 131407143297191) (lf 3473719))) (node (node (node (lf 253969) (lf 3309933) (lf 253969) (lf 253969)) (lf 169328817668132) (lf 12396576851988690042896) (lf 69826438324303)) (node (node (lf 119309428007061) (lf 1187975) (lf 119309428007061) (lf 119309428007061)) (lf 4362592287) (lf 12765570287955625001034) (lf 141304224522429)) (node (node (lf 106113677910169) (lf 139648178307096) (lf 106113677910169) (lf 106113677910169)) (lf 125908377182403) (lf 6376103969) (lf 3195157)) (node (node (lf 58826892337187) (lf 16913465464) (lf 58826892337187) (lf 58826892337187)) (lf 58829040083011) (lf 57731139051561) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3342675) (lf 1089541) (lf 1089541)) (lf 15906218155) (lf 7315497035) (lf 15638012073)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (lf 8120639529) (lf 1531270608053633044) (lf 140203773452495)) (node (node (lf 6241394717) (lf 15704580202) (lf 6241394717) (lf 6241394717)) (lf 11806208975238779568176) (lf 6241820701) (lf 1153061708313116862)) (node (node (lf 125905692598437) (lf 16913006656) (lf 125905692598437) (lf 125905692598437)) (lf 113812943986883) (lf 57731139018789) (lf 3359011))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 15906480325) (lf 129758144315562)) (node (node (lf 5704491029) (lf 10200743941) (lf 5704491029) (lf 5704491029)) (lf 105565532782744) (lf 1540282755446259734) (lf 17248886993)) (node (node (lf 2214846487) (lf 14228267092) (lf 2214846487) (lf 2214846487)) (lf 4765294659) (lf 6376087631) (lf 3195139)) (node (node (lf 126455112851590) (lf 136353669906516) (lf 126455112851590) (lf 126455112851590)) (lf 40136939708425) (lf 1892455) (lf 3211569))) (node (node (node (lf 630829) (lf 3408231) (lf 630829) (lf 630829)) (lf 106114751783085) (lf 16040730831) (lf 16980484325)) (node (node (lf 117657945956486) (lf 15435874309) (lf 117657945956486) (lf 117657945956486)) (lf 4362575901) (lf 136903762026697) (lf 206716307046456)) (node (node (lf 12819095703) (lf 17046839422) (lf 12819095703) (lf 12819095703)) (lf 55531042021443) (lf 140202699612375) (lf 3195149)) (node (node (lf 101716705222821) (lf 126459138850916) (lf 101716705222821) (lf 101716705222821)) (lf 119310502125705) (lf 127558852591782) (lf 3277117))) (node (node (node (lf 647215) (lf 3309935) (lf 647215) (lf 647215)) (lf 4228325399) (lf 5839167571) (lf 13503516619794991923246)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8523341871) (lf 12765561280206010400794) (lf 140754468700348)) (node (node (lf 864779649611399312) (lf 117659019165736) (lf 864779649611399312) (lf 864779649611399312)) (lf 125908377247941) (lf 193520355475488) (lf 3227927)) (node (lf 129204361732267) (lf 12175256455500821782594) (lf 128108608659657) (lf 3227975)))) (node (node (node (node (lf 565253) (lf 3473749) (lf 565253) (lf 565253)) (lf 12684992677) (lf 6241755205) (lf 61030211084387)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (lf 8120705081) (lf 121510330671253) (lf 17248936173)) (node (node (lf 85837127663781805736280084) (lf 2064519) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691421881) (lf 121510733455517) (lf 17249067261)) (node (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (lf 127007486189767) (lf 13134550210374361710628) (lf 3178789))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 5436465227) (lf 59930565189677)) (node (node (lf 116558702747780) (lf 12885426181) (lf 116558702747780) (lf 116558702747780)) (lf 1564861) (lf 122609976533143) (lf 1153052362330144944)) (node (node (lf 4228112411) (lf 14630920282) (lf 4228112411) (lf 4228112411)) (lf 5033746499) (lf 8523604055) (lf 3326211)) (node (node (lf 26940786647049) (lf 125358687682646) (lf 26940786647049) (lf 26940786647049)) (lf 44535120437257) (lf 61029808136231) (lf 3391797))) (node (node (node (lf 1679505) (lf 3539303) (lf 1679505) (lf 1679505)) (lf 12953460911) (lf 14966972615) (lf 16980484269)) (node (node (lf 18143619768341) (lf 16643981317) (lf 18143619768341) (lf 18143619768341)) (lf 16980123837) (lf 1117012018962530504) (lf 136904835801273)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 55531042086981) (lf 140202699579599) (lf 3326221)) (node (node (lf 8560118009301034123428) (lf 139653278580836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560262142083443769540) (lf 66527500755045) (lf 3408193))) (node (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (lf 170428060712982) (lf 6107619411) (lf 17114718443)) (node (node (lf 1269787) (lf 13422878792) (lf 1269787) (lf 1269787)) (lf 12953575583) (lf 121510733373595) (lf 69826438225983)) (node (node (lf 6644097059) (lf 128654135607336) (lf 6644097059) (lf 6644097059)) (lf 8412670172896167501956) (lf 6913040483) (lf 3424537)) (node (lf 1417261) (lf 129207314784459) (lf 15638257833) (lf 3457353))))) (node (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (lf 4094042157) (lf 981897982156300482) (lf 15638241481)) (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (lf 466985) (lf 102157552558725185994768402) (lf 16040911023)) (node (node (lf 14698143899) (lf 14630469639) (lf 14698143899) (lf 14698143899)) (lf 17114325151) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 3020202019) (lf 116561118134336) (lf 3020202019) (lf 3020202019)) (lf 56630151028807) (lf 6913024067) (lf 3244315))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 13758980293) (lf 13355929156955920744490)) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (lf 66524816023593) (lf 1761367) (lf 16040927409)) (node (node (lf 10805813397) (lf 11274616849) (lf 10805813397) (lf 10805813397)) (lf 7121298999747529801888) (lf 1135028616763703500) (lf 17249050873)) (node (node (lf 6912548903) (lf 16913072200) (lf 6912548903) (lf 6912548903)) (lf 127008023109831) (lf 130307497435301) (lf 3522857))) (node (node (node (lf 7379382255801213173892) (lf 3375461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 7449731147) (lf 15906726093)) (node (node (lf 47830836387863) (lf 14228168788) (lf 47830836387863) (lf 47830836387863)) (lf 1564843) (lf 122060220711062) (lf 811091)) (node (node (lf 10805829787) (lf 15704342545) (lf 10805829787) (lf 10805829787)) (lf 13356277955) (lf 69825364451415) (lf 3514795)) (node (node (lf 97318121824421) (lf 139652339056726) (lf 97318121824421) (lf 97318121824421)) (lf 12101532530700077023240) (lf 13208364209916567142438) (lf 3359031))) (node (node (node (lf 1679517) (lf 3178861) (lf 1679517) (lf 1679517)) (lf 7084346957107568115856) (lf 5436465229) (lf 69826438324327)) (node (node (lf 101715094462613) (lf 17046741118) (lf 101715094462613) (lf 101715094462613)) (lf 1135012671898615964) (lf 1794139) (lf 1153058409375531192)) (node (node (lf 4362346525) (lf 128653061865496) (lf 4362346525) (lf 4362346525)) (lf 125907571876035) (lf 1144036915530023070) (lf 3293455)) (node (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (lf 8560262142083443753096) (lf 57731273269289) (lf 3457347)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 5436448843) (lf 128108474212521)) (node (node (lf 139273) (lf 3473785) (lf 139273) (lf 139273)) (lf 4362543129) (lf 51132995510293) (lf 131407411994831)) (node (node (lf 6241361947) (lf 15435874311) (lf 6241361947) (lf 6241361947)) (lf 35738356260897) (lf 51133398294605) (lf 140754603065566)) (node (node (lf 6778331173) (lf 126456722931776) (lf 6778331173) (lf 6778331173)) (lf 56630687948871) (lf 1876069) (lf 3211553))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (lf 4228243499) (lf 14832771277) (lf 130857723322570)) (node (node (lf 5704425491) (lf 1187845) (lf 5704425491) (lf 5704425491)) (lf 136902151184553) (lf 1540282755446358086) (lf 15906709681)) (node (node (lf 14832607389) (lf 13422362641) (lf 14832607389) (lf 14832607389)) (lf 9445602264933327044768) (lf 1135028616360984732) (lf 1157564759124410560)) (node (node (lf 88859811084653856798556166) (lf 125358553464916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1646665) (lf 127558718357668) (lf 3309867))) (node (node (node (lf 630801) (lf 3506533) (lf 630801) (lf 630801)) (lf 11215841098488869093392) (lf 14027448523) (lf 130307900350637)) (node (node (lf 84023517438318590189256710) (lf 14630821978) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104466222497946) (lf 136903762043081) (lf 206716307046456)) (node (node (lf 10671579287) (lf 2064401) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 69825364418591) (lf 3211529)) (node (node (lf 101716705222823) (lf 136354072559706) (lf 101716705222823) (lf 101716705222823)) (lf 119311039013063) (lf 130857454854342) (lf 3506487))) (node (node (node (lf 385041) (lf 3342701) (lf 385041) (lf 385041)) (lf 169328817668116) (lf 14027448521) (lf 69826438324271)) (node (node (lf 119309428072601) (lf 10200743943) (lf 119309428072601) (lf 119309428072601)) (lf 8523358271) (lf 104575551798932480008470554) (lf 139104127525053)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 117111747322053) (lf 6241787937) (lf 3227925)) (node (node (lf 58827026554915) (lf 139654620758136) (lf 58827026554915) (lf 58827026554915)) (lf 58829979623499) (lf 66527500509225) (lf 3342661)))) (node (node (node (node (lf 73733) (lf 3375445) (lf 73733) (lf 73733)) (lf 11879686309) (lf 5436448837) (lf 136904835670185)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (lf 8120639513) (lf 1531274456545656852) (lf 140203773452463)) (node (node (lf 4093878293) (lf 16643981319) (lf 4093878293) (lf 4093878293)) (lf 11806208975238779568160) (lf 12839352759550854397980) (lf 1153061708313116862)) (node (node (lf 94569275629700) (lf 139650862661696) (lf 94569275629700) (lf 94569275629700)) (lf 118210990497987) (lf 59930162274341) (lf 3391779))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 15906611405) (lf 130857655943338)) (node (node (lf 83418980732527781374738436) (lf 10201636888) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136352328261800) (lf 122610110881991) (lf 17248886961)) (node (node (lf 4228128799) (lf 14362001425) (lf 4228128799) (lf 4228128799)) (lf 5033730115) (lf 8523604059) (lf 3219847)) (node (node (lf 126455515504774) (lf 16913170516) (lf 126455515504774) (lf 126455515504774)) (lf 57729796874311) (lf 57731273252903) (lf 3244337))) (node (node (node (lf 9887797121271134814212) (lf 3424615) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702701) (lf 13893198023) (lf 15906676941)) (node (node (lf 963857191877664902) (lf 15436128358) (lf 963857191877664902) (lf 963857191877664902)) (lf 1423172670715166748) (lf 119311307448473) (lf 206716307046456)) (node (node (lf 14966579351) (lf 92369177608216) (lf 14966579351) (lf 14966579351)) (lf 46734412161093) (lf 122610245099679) (lf 3244301)) (node (node (lf 128104447385737) (lf 128658162139236) (lf 128104447385737) (lf 128104447385737)) (lf 119311039013061) (lf 1071984270166769830) (lf 3309887))) (node (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228177943) (lf 6107603027) (lf 13503584176538449985582)) (node (node (lf 7969822186296669536392) (lf 12885426183) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8523341855) (lf 12765570287405265141786) (lf 139104060407996)) (node (node (lf 2617548835) (lf 119858042454056) (lf 2617548835) (lf 2617548835)) (lf 7822338331541218279556) (lf 1585318752055590944) (lf 3277079)) (node (lf 15772000427) (lf 12175328513094859710530) (lf 128108608659625) (lf 3342663)))) (node (node (node (node (lf 1122437) (lf 3490133) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 7315497029) (lf 61030211084363)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 3825541145) (lf 120960776315076) (lf 16040960209)) (node (node (lf 10805813403) (lf 17046683655) (lf 10805813403) (lf 10805813403)) (lf 106115691389105) (lf 139103053766861) (lf 141304359002305)) (node (node (lf 2751782947) (lf 125357748158536) (lf 2751782947) (lf 2751782947)) (lf 127008023060679) (lf 13134568224772871192612) (lf 3309863))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 5436465223) (lf 1639370194860736556)) (node (node (lf 1237015) (lf 12885991488) (lf 1237015) (lf 1237015)) (lf 12819341483) (lf 122060287959238) (lf 1071986469257216176)) (node (node (lf 6375596059) (lf 15301640209) (lf 6375596059) (lf 6375596059)) (lf 5570617411) (lf 6376054815) (lf 3350935)) (node (node (lf 89464347826477860678582308) (lf 126458199326806) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 57729259970569) (lf 13208364209916567371846) (lf 3424565))) (node (node (node (lf 1286277) (lf 3359083) (lf 1286277) (lf 1286277)) (lf 106114751766697) (lf 16040714439) (lf 139104127590605)) (node (node (lf 10330428900450345598996) (lf 16644087928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16980091053) (lf 977398781112287384) (lf 140754200363224)) (node (node (lf 2214846489) (lf 117657945423896) (lf 2214846489) (lf 2214846489)) (lf 97926090784102505085681668) (lf 140202699579551) (lf 3162383)) (node (node (lf 8560081976655523119240) (lf 128658296356966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7969930299079227113608) (lf 57731273498697) (lf 3440961))) (node (node (node (lf 1302663) (lf 3473779) (lf 1302663) (lf 1302663)) (lf 1396149973103722518) (lf 5839151171) (lf 16040943823)) (node (node (lf 1270031589472165906) (lf 14227767303) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 17114341567) (lf 122060556427466) (lf 210015244632158)) (node (node (lf 10699552938607316860963) (lf 136350717116456) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 1630279) (lf 7181475939) (lf 3490073)) (node (lf 3020251173) (lf 120410416439491) (lf 136904835915977) (lf 3490121))))) (node (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (lf 7315267629) (lf 1053955576194228418) (lf 15638241449)) (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (lf 466969) (lf 1744981) (lf 17114718415)) (node (node (lf 1286173) (lf 14630838362) (lf 1286173) (lf 1286173)) (lf 1144019871287591070) (lf 6241869909) (lf 141304358887647)) (node (node (lf 6778298403) (lf 117660629778496) (lf 6778298403) (lf 6778298403)) (lf 56630687899719) (lf 6913024035) (lf 3277083))) (node (node (node (lf 73735) (lf 3473751) (lf 73735) (lf 73735)) (lf 4228259887) (lf 14832738507) (lf 13355938164155175485482)) (node (node (lf 1220629) (lf 1105925) (lf 1220629) (lf 1220629)) (lf 66524816023577) (lf 52232641470535) (lf 17248936145)) (node (node (lf 14832378013) (lf 11275477032) (lf 14832378013) (lf 14832378013)) (lf 9445602264933595545776) (lf 995415378645057692) (lf 141304224751809)) (node (node (lf 3154436131) (lf 139651399532616) (lf 3154436131) (lf 3154436131)) (lf 7896134315035445444742) (lf 129757943210180) (lf 3162411))) (node (node (node (lf 7379454313395251101828) (lf 3391845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 6375989319) (lf 15906726061)) (node (node (lf 5838675991) (lf 14362001413) (lf 5838675991) (lf 5838675991)) (lf 1564827) (lf 119311441764553) (lf 24831082578)) (node (node (lf 10805829783) (lf 15704662122) (lf 10805829783) (lf 10805829783)) (lf 13624713411) (lf 69825364451407) (lf 3547567)) (node (node (lf 101716168335525) (lf 125358956118106) (lf 101716168335525) (lf 101716168335525)) (lf 12101532530700077006856) (lf 13208364209366475784230) (lf 3408183))) (node (node (node (lf 1679533) (lf 3195245) (lf 1679533) (lf 1679533)) (lf 4093943829) (lf 5436465225) (lf 61030076833871)) (node (node (lf 119307817394327) (lf 1187847) (lf 119307817394327) (lf 119307817394327)) (lf 1564735) (lf 52233044189267) (lf 1153058409375531192)) (node (node (lf 4362346521) (lf 136349643374616) (lf 4362346521) (lf 4362346521)) (lf 117111747289283) (lf 1144036915261587614) (lf 3326223)) (node (node (lf 25841543503907) (lf 16913350762) (lf 25841543503907) (lf 25841543503907)) (lf 1663051) (lf 66527500738633) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 5167996997) (lf 16712016073)) (node (node (lf 270353) (lf 3506553) (lf 270353) (lf 270353)) (lf 8120705081) (lf 1531274456545771588) (lf 131407411994799)) (node (node (lf 2214830101) (lf 15436144742) (lf 2214830101) (lf 2214830101)) (lf 35738356228129) (lf 51133398294557) (lf 140754603065534)) (node (node (lf 6778363941) (lf 128655746220096) (lf 6778363941) (lf 6778363941)) (lf 98530627489893313900199942) (lf 59930430971973) (lf 3244321))) (node (node (node (lf 1122439) (lf 3391835) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 15906513101) (lf 130857723322538)) (node (node (lf 1946361877) (lf 1089553) (lf 1946361877) (lf 1946361877)) (lf 136902151184537) (lf 1540282755446358038) (lf 17248919761)) (node (node (lf 1302559) (lf 13422960712) (lf 1302559) (lf 1302559)) (lf 9445602263833815416992) (lf 1826911) (lf 3162371)) (node (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (lf 44535120453701) (lf 129757741613220) (lf 3326251))) (node (node (node (lf 368669) (lf 3539301) (lf 368669) (lf 368669)) (lf 11215908654132681342992) (lf 14027448519) (lf 139104127639757)) (node (node (lf 118208171548823) (lf 15301640197) (lf 118208171548823) (lf 118208171548823)) (lf 1548349) (lf 119311441666201) (lf 25233924152)) (node (node (lf 12819095707) (lf 2064529) (lf 12819095707) (lf 12819095707)) (lf 55530236715075) (lf 105785658223678075989245982) (lf 3227913)) (node (node (lf 128105521160359) (lf 16913219674) (lf 128105521160359) (lf 128105521160359)) (lf 114912455614601) (lf 130857454854310) (lf 3522871))) (node (node (node (lf 647185) (lf 3244399) (lf 647185) (lf 647185)) (lf 169328549068820) (lf 14027432137) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823350956079) (lf 12765570287955625000986) (lf 140754468831452)) (node (node (lf 725166411895472272) (lf 109962437656616) (lf 725166411895472272) (lf 725166411895472272)) (lf 125907840344261) (lf 193520355475536) (lf 3277077)) (node (node (lf 1342097980676988962) (lf 17047715966) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 58829979639883) (lf 15638257893) (lf 3162439)))) (node (node (node (node (lf 172037) (lf 3391829) (lf 172037) (lf 172037)) (lf 12685025453) (lf 6241787981) (lf 9150634525732254580904)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (lf 4362543145) (lf 121510599237829) (lf 9372022478413690945710)) (node (node (lf 6241361941) (lf 16644104312) (lf 6241361941) (lf 6241361941)) (lf 11806208975238511067168) (lf 121510733455565) (lf 140203706269886)) (node (node (lf 125355601207428) (lf 116561655005256) (lf 125355601207428) (lf 125355601207428)) (lf 127007083520195) (lf 13134568226422340206660) (lf 3424547))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 117108525703317) (lf 11274616837) (lf 117108525703317) (lf 117108525703317)) (lf 136352328261784) (lf 122610110881943) (lf 15638077617)) (node (node (lf 6375612447) (lf 14362484822) (lf 6375612447) (lf 6375612447)) (lf 5570601027) (lf 6376087583) (lf 3227907)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (lf 44535120453641) (lf 61029808365639) (lf 3309873))) (node (node (node (lf 1286289) (lf 3457383) (lf 1286289) (lf 1286289)) (lf 106114751783081) (lf 14966972619) (lf 15906676909)) (node (node (lf 117658348609670) (lf 15704342533) (lf 117658348609670) (lf 117658348609670)) (lf 12953559213) (lf 136903762026649) (lf 141303956185305)) (node (node (lf 14966841503) (lf 105563317338136) (lf 14966841503) (lf 14966841503)) (lf 55530505183301) (lf 140202699612367) (lf 3260685)) (node (node (lf 128105521225897) (lf 136354743648356) (lf 128105521225897) (lf 128105521225897)) (lf 128107132035269) (lf 130857387475110) (lf 3350935))) (node (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 170428463513638) (lf 5704933443) (lf 13503584176538181550126)) (node (node (lf 7969822190145161576584) (lf 12886007872) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11732696719620923834398) (lf 122610379350219) (lf 1153060608667254972)) (node (node (lf 2885984291) (lf 125355600674856) (lf 2885984291) (lf 2885984291)) (lf 8412634141899923931268) (lf 193520355377184) (lf 3375385)) (node (lf 15772016811) (lf 120410282221763) (lf 16712016103) (lf 3375433)))) (node (node (node (node (lf 1220741) (lf 3539285) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 7315628109) (lf 61030211084331)) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (lf 8120639529) (lf 120960776315028) (lf 16040960177)) (node (node (lf 10537361557) (lf 17046757502) (lf 10537361557) (lf 10537361557)) (lf 141300197744825) (lf 139103053766813) (lf 17249067257)) (node (node (lf 56627600613411) (lf 126457259802696) (lf 56627600613411) (lf 56627600613411)) (lf 118211393151171) (lf 13134568226422339960868) (lf 3375401))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226795) (lf 6376005711) (lf 1639370194458083372)) (node (node (lf 1677910035) (lf 13422362629) (lf 1677910035) (lf 1677910035)) (lf 12819341467) (lf 122060287959190) (lf 1153052362329948336)) (node (node (lf 4228112407) (lf 15302008932) (lf 4228112407) (lf 4228112407)) (lf 6644359235) (lf 8523604047) (lf 3416479)) (node (node (lf 89464347826474012186542088) (lf 128657222615126) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 57729796874249) (lf 13208364209916567371814) (lf 3473717))) (node (node (node (lf 1417349) (lf 3391851) (lf 1417349) (lf 1417349)) (lf 11879686313) (lf 16040845519) (lf 139104127590573)) (node (node (lf 10330428896601853558792) (lf 2064389) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16980091037) (lf 1117012018962530456) (lf 140754200363192)) (node (node (lf 4362346527) (lf 119856968712216) (lf 4362346527) (lf 4362346527)) (lf 97926681079912863791333380) (lf 1144036915530088654) (lf 3211535)) (node (node (lf 8560118005452542083208) (lf 136354877866086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560226109437932765320) (lf 57731273498665) (lf 3522881))) (node (node (node (lf 1433735) (lf 3506547) (lf 1433735) (lf 1433735)) (lf 170428463366166) (lf 5839151123) (lf 16040943791)) (node (node (lf 10671595675) (lf 14228185172) (lf 10671595675) (lf 10671595675)) (lf 140200686117039) (lf 122060556427418) (lf 210015244632126)) (node (node (lf 1351717) (lf 16912810024) (lf 1351717) (lf 1351717)) (lf 47833655337027) (lf 6778806339) (lf 3522841)) (node (lf 4094009387) (lf 129206509461699) (lf 136904835915945) (lf 3162443))))) (node (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (lf 4094009381) (lf 1053962173398221003) (lf 136904835899593)) (node (node (lf 927837191354318982) (lf 3424633) (lf 927837191354318982) (lf 927837191354318982)) (lf 991289) (lf 51132995624981) (lf 17114718383)) (node (node (lf 2214830107) (lf 15301640199) (lf 2214830107) (lf 2214830107)) (lf 1581121) (lf 6241869901) (lf 141304358756543)) (node (node (lf 3020234789) (lf 119859653066816) (lf 3020234789) (lf 3020234789)) (lf 47834057990211) (lf 7181459523) (lf 3326235))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (lf 7449485359) (lf 15906480331) (lf 131407546245323)) (node (node (lf 1677893651) (lf 1089543) (lf 1677893651) (lf 1677893651)) (lf 66524279021593) (lf 47834326425623) (lf 17248936113)) (node (node (lf 12684861589) (lf 12885426193) (lf 12684861589) (lf 12684861589)) (lf 9445602264933595545760) (lf 1135028616763703452) (lf 17249050817)) (node (node (lf 6912532515) (lf 117661971955796) (lf 6912532515) (lf 6912532515)) (lf 8486430125394151096454) (lf 129757943210148) (lf 3195179))) (node (node (node (lf 237585) (lf 3424613) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 7449731143) (lf 139104127639781)) (node (node (lf 5838659603) (lf 14362386518) (lf 5838659603) (lf 5838659603)) (lf 12819194011) (lf 136903762043093) (lf 2039929)) (node (node (lf 12819112095) (lf 16643981329) (lf 12819112095) (lf 12819112095)) (lf 13624729795) (lf 69825364451359) (lf 3383707)) (node (node (lf 92919941079177) (lf 126458467762266) (lf 92919941079177) (lf 92919941079177)) (lf 114912455614661) (lf 128108608413863) (lf 3424567))) (node (node (node (lf 918828892453732484) (lf 3244397) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387141674337337364) (lf 5436448841) (lf 61030076833839)) (node (node (lf 119309428007063) (lf 1105937) (lf 119309428007063) (lf 119309428007063)) (lf 4362592303) (lf 52232909905947) (lf 141304224653533)) (node (node (lf 87045020344130017658339344) (lf 16912678936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125907840311491) (lf 6376104017) (lf 3178773)) (node (node (lf 58827026571307) (lf 139653681234026) (lf 58827026571307) (lf 58827026571307)) (lf 50033081294923) (lf 66527500738601) (lf 3195205)))) (node (node (node (node (lf 13020217476) (lf 3277139) (lf 13020217476) (lf 13020217476)) (lf 11611234469) (lf 6241755211) (lf 16712016041)) (node (node (lf 401425) (lf 3539321) (lf 401425) (lf 401425)) (lf 3825541145) (lf 1531274456545771540) (lf 140203773485231)) (node (node (lf 4093911069) (lf 15704342535) (lf 4093911069) (lf 4093911069)) (lf 35738356162593) (lf 6241820749) (lf 140754602934462)) (node (node (lf 88255274378863047984037892) (lf 136352327729216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 98531217785703672605851654) (lf 59930430971941) (lf 3277089))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 5704458261) (lf 1187973) (lf 5704458261) (lf 5704458261)) (lf 136901614182553) (lf 1540278906820018198) (lf 17248919729)) (node (node (lf 2214846491) (lf 14227767313) (lf 2214846491) (lf 2214846491)) (lf 1597507) (lf 6376087639) (lf 3187075)) (node (node (lf 95668787273862) (lf 128657088397396) (lf 95668787273862) (lf 95668787273862)) (lf 57729259987013) (lf 1062977070777794724) (lf 3178801))) (node (node (node (lf 630813) (lf 3359079) (lf 630813) (lf 630813)) (lf 97318524526761) (lf 14966989007) (lf 139104127639725)) (node (node (lf 86871620378758) (lf 15301910628) (lf 86871620378758) (lf 86871620378758)) (lf 4362575917) (lf 136903762043033) (lf 206716307046456)) (node (node (lf 14966579355) (lf 17046683665) (lf 14966579355) (lf 14966579355)) (lf 46734412128323) (lf 122610245099727) (lf 3178765)) (node (node (lf 128104447402121) (lf 139652607492186) (lf 128104447402121) (lf 128104447402121)) (lf 128107668906183) (lf 1071984270166769830) (lf 3178813))) (node (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (lf 169328817504276) (lf 941365585509941392) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 11274616839) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823350956063) (lf 12765570287955624935450) (lf 140754468831420)) (node (node (lf 864779649745649808) (lf 116559507521576) (lf 864779649745649808) (lf 864779649745649808)) (lf 125908377215173) (lf 1585318752055590944) (lf 3211543)) (node (lf 11745468587) (lf 58829979607107) (lf 136904835916005) (lf 3211591)))) (node (node (node (node (lf 303109) (lf 3424597) (lf 303109) (lf 303109)) (lf 15906250925) (lf 7315529805) (lf 1925227)) (node (node (lf 1450129) (lf 3359103) (lf 1450129) (lf 1450129)) (lf 4362543129) (lf 121510599237781) (lf 16040960233)) (node (node (lf 6241624093) (lf 2064391) (lf 6241624093) (lf 6241624093)) (lf 11806208974138999439392) (lf 139103053766869) (lf 141304359002361)) (node (node (lf 125355869642884) (lf 117661166649416) (lf 125355869642884) (lf 125355869642884)) (lf 118211393167559) (lf 13134568226422340206628) (lf 3522851))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 1695823) (lf 59930565189709)) (node (node (lf 85772108734596) (lf 11275378728) (lf 85772108734596) (lf 85772108734596)) (lf 136351858360472) (lf 119311441649815) (lf 1153052362330144976)) (node (node (lf 2080595991) (lf 14630469649) (lf 2080595991) (lf 2080595991)) (lf 6644342851) (lf 6376054863) (lf 3260675)) (node (node (lf 26940786663433) (lf 119861129461846) (lf 26940786663433) (lf 26940786663433)) (lf 57729796874309) (lf 56631493189671) (lf 3375413))) (node (node (node (lf 1417361) (lf 3506535) (lf 1417361) (lf 1417361)) (lf 11879702697) (lf 16040714443) (lf 16980484301)) (node (node (lf 1253401) (lf 15704563818) (lf 1253401) (lf 1253401)) (lf 12953559197) (lf 136903761928345) (lf 141303956054201)) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042054213) (lf 140202699612319) (lf 3293453)) (node (node (lf 6789194545579406164104) (lf 16913301604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107668906181) (lf 1908841) (lf 3375425))) (node (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 170428463513622) (lf 5704933395) (lf 16040943847)) (node (node (lf 7969822190145161560200) (lf 13422362631) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953575599) (lf 122610379350171) (lf 2089087)) (node (node (lf 2886000675) (lf 126455112319016) (lf 2886000675) (lf 2886000675)) (lf 8412670172895966150788) (lf 193520221159456) (lf 3408153)) (node (lf 128654538801323) (lf 129206375243971) (lf 15638257865) (lf 3408201)))) (node (node (node (node (lf 1351813) (lf 3359063) (lf 1351813) (lf 1351813)) (lf 8707709976289488486564) (lf 100344827939109294114947140) (lf 13355938164705535475786)) (node (node (lf 5570207763) (lf 3473791) (lf 5570207763) (lf 5570207763)) (lf 8120639513) (lf 118761551593620) (lf 17248936169)) (node (node (lf 12684861595) (lf 10200743953) (lf 12684861595) (lf 12684861595)) (lf 106115557171377) (lf 139103053717709) (lf 141304358969537)) (node (node (lf 3154452519) (lf 128656283091016) (lf 3154452519) (lf 3154452519)) (lf 127007486173379) (lf 130307766132933) (lf 3408169))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 7449747535) (lf 15906726117)) (node (node (lf 47830433718291) (lf 13422862408) (lf 47830433718291) (lf 47830433718291)) (lf 1548459) (lf 118761685827734) (lf 1153052362061512880)) (node (node (lf 6375596055) (lf 15435874321) (lf 6375596055) (lf 6375596055)) (lf 6644392003) (lf 8523603999) (lf 3449251)) (node (node (lf 89464347826477860678582280) (lf 136353804124246) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12101532530700077023300) (lf 108202919607636519910162470) (lf 3506485))) (node (node (node (lf 1679493) (lf 3457387) (lf 1679493) (lf 1679493)) (lf 12953460909) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 10330428900450345598984) (lf 2064517) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139101174472877) (lf 1117012018962432152) (lf 140754200232120)) (node (node (lf 35736342732825) (lf 125354526933016) (lf 35736342732825) (lf 35736342732825)) (lf 112713432342723) (lf 1004422578034032798) (lf 3244303)) (node (node (lf 8560118009301034123400) (lf 16913317990) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560262138234951729288) (lf 66527500755017) (lf 3547567))) (node (node (node (lf 1695879) (lf 3539315) (lf 1695879) (lf 1695879)) (lf 1515577) (lf 6107586627) (lf 17114718439)) (node (node (lf 120407194837147) (lf 14362001415) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117023) (lf 120960977551514) (lf 210015244501054)) (node (node (lf 2751766563) (lf 139649252048936) (lf 2751766563) (lf 2751766563)) (lf 56629748359235) (lf 6778806307) (lf 3162395)) (node (lf 7315234859) (lf 129207314800843) (lf 128108608430249) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c725bcc26106492dde14c86cc96eb29143644b73913a2c3c3644b718bae17423fcc8730ff12db634085ca957b005c00a8abd0d992d5e55e86ca96ab0dec2ea4b53955a221257fc21900cd2be617586fc8f4323643d08af915fd2a2654485ba96172ab42494aff8eee22c457f8b5509aa133c46088c516162bda5a0c747103e12aa57fc27f0db92be63d088d905022d5a3fbc4cf0dc11e8646c87f70eee22c43d088c515f21b7436f8aff161720643a0884916c52be600b8015055e22d413687b90f7e1cf43a1879f10362be436d8aff89aa2d023d0c7771162133c3d04af9802e004c2eb8afe8fef23643fb8b57002e005413687b70e8e225c5a98abb8a722daa3fbc8d90eee22c405d88c5099e2db400c8017002a004c25f86e106f6175c57c88bd07822aec3fb4af996162be25b7c89910852db63bb88b1099e02ec00b8015055a22e413687b70e8e225c25e852d16a62dae17586fe950314e459f8a8109552da6444882296cf28a42554b659132207a57fcaff03792cf6537884295f3175c30385fb167a2be25b1c5d70bea18045b0cb6111a12cf64688b3d11992d8654e88cc96b70e142dd47778eee236414f8017002a09b43dc873d110a1ddc36688d8964b10f4592476580e61cec3b24777818a1dda564c4790a5e13b23bbc777159209fc36e829b0c1e22d25aac27f0dbd2cc659884929623205444a883a95930a2c5ab4777918a006400a801316aa2b2426388c116220b945ad88b902ca0bac070877711c12c4626388c1162222e45adc019002a2d6c28188dd16bf0b643784ac996aa23143d0c0bb0f421d043de8a8e8eef1ddc39e88150926141456488c89623006400a801302ca03843bb87790e7a1cfc40a87db09260c4c28182cd0de223723d0c6db0bae12fc1bd801900261e843fc83c1117a2c4457c4b5d86860e9a5adc49310361d0c3df8a8e96b319b437d4b578e5222e25aac72311b92d4e470871711b92cf659e8a9c96a3194c03348a5914a004400747a38e8a1e8a5a7caa710852d361cd84be953b006400b8a9c96970dbc2d24b498cae1b025a3c65716392a265448856968b15e42dd4b438af217025a0caf711812cfe29c86fe967b2c7c3cf4b3b8d221c2a59cc39b0b952cde37d8b35954e20e2562c70d158a1c3a599c241010d2cc640b8577165f1cfc41e4b2d944a225a595c5f50db52ca659087d8964f14f42ba8b25887e1bea591c7cf05a52be600b80130bae184c57c4b21912a1ee2588c4cb16212c7e44a8844963b1964033479d94121e7258dc8410ef52c6630686da962f0d0c24d4b158cc6171256acad50fad2c4e1b5849a96231b6c585c19914ea2c2a587c73f110d1dfe448877e961b221c44487da9617234430981a311692c260aa8304960f0b9413a4b058dfe112437e4b038a060b343784b0185d609d23c0c8930f012bfe0d185f511a12bf625584470df52bee130832a95f306f445a4af78032005457ac47109212bce3de81bd15e31d043d04aef8d8a1edc44c887495db153c575c3ff0a012ba632e806695cf17f415586dc95cb19fc3864ae38a3e1bb2570caa70f6d29f600c801514f92b7e26386da95bb131c25f4adb94121eda56cc5330dfd2b5e29684bc95ab1d1c3e1827495a706f43678a9995321e82568c55309852b3e20085008f831d143e04acd85562b2e13081de959315443874ac78cfe1c2a562c55b0d0e021a561c6510d812b0616f8066957f2aa43664abd910a2aee44a87b904d92ae63a1881a956f124455ac84910e62062559c26d1563206c557c8410f7d2ab644a8814955728c43de4aa991062a9e44c8896954b16ec551ca6f11052a8652286ce953f0e0c2dd4a9d8af2166254dc7f9153321cc4454a978e361bb254ac39b14f52a4e1b783e2952301cc3ae87330f0203ea547c017002a09b2546c5ef0db52a2e4468a8987821fee3a187fa950f191c3774a85871612ac22485ba950712ac3818a819046222444e4a7f91021fc22a0c4790a820e2c2554a7d88e6124253dc4c5097d29e633f86be94ef290c3dc4a75873617ec2e84a738506068c13685c114e31edc537c899109d29b61ab859894d715e42cb4a6988e61b12528c42514a1299e26384bc94cb225c44e87470e7e1edc3eb87c704d60c4c06c827694c716ac2d384310caa019a530c5ab0b4e10c41b94a5988b6296252fc69308b6021a52ec681010d296e33b863290b7226442d4a59848a021a52bc71d0e1529562bd862494a70b0427f4a51884e1bb2527c2c109f929360f782ca94970c0c1808086949312341bd834b0691291e34287190e1529164228a43912a2212520c0c9018e28ea51fc7c9147b21cc42a4a3b834e06a44fbc9f7001128e6134817d0b5928de181855b0e2928d615f86f2946702941364a318e822122517c0c504ed28b61ab848c9457068c13a4a29944a207a513c48d144b1d1c4094a0f801206345074a238a36019a510c2dd0c99287e200800e943b133425f4a1b8eba286602987330ea1285e3968008942b10043184a13816228460048a0f80a61cb4448874e941b09d4505c883141322643e14a0194021d6a503c7170e19281640f87471407220c3644a019122201a326c64f0c9a019a4ffc3ff13fb155427d49fb873612ea4fcc3fb069127de039873111261d724fac75d00e527ce43a89f19132220a4f7c3450c55) (ReplayFast.packedGroup 6 0x30bc248859717ea140c28883510c6a18e4029874f183a1cbc4a887ed0a721bec25586690cc60e3a619c0a5129a15ec04c809709aa13242698497129224d449685e51762220c44287470e7a225c3dc88450b2e18d460e89510a721bec33086630d761af44a085f90e4e249449482a304ce30c616686f2985f11c42474c2d96b625025f6c9450af6162c61585d70bb22fb2615cb750b2d30a65228596984f17644f9c6c513e61b3a60ac5d70bea30544a04c2580b2015424b85249847220c3a3889716d5308620284fa983f1c643774c1d8e321bb260dc0970126175c2f381e11249306606b8c188fbb228c18987458e8a1f7260cc055115e02da60bc1a3124930561c28c138cc616ea607c2cd014a09fc1334c0b8a721bea512c17d17fe25246058c0f12522ffc4a485bf0e7a1f1451289449823059406d4a258db21b5c13f817d0af6025c049818b124a0abc0ed8921033209e413a80c505ca0bac49a8951098e2fac498870f015e154449c847314d212445128874981f2ffc4a48c0f05562fca607cbff129205f4605cc0b17e5303606289209817025c049860f03c12ffe2df873d110a2ffa604c5d90d91301e14686ce980b0b94601c2d90651300633185bc97ff05f45f9809701261b242eb81e117fb09fc3664bfb88f6285a5fcc47508ee28425fbca0b04ed2fd62bd863706b216522dfc5bf17e7062c4924bf18f8622643ba4bef8132025c31a86c097db2f7c4a04be98e461bb239dc165125116fe0be8097012616fc4a0873b129217f40ed81e1033209fc36b82ab17d224a25f5c4cb098e24b41ab893097d3162c04c809717be1afc4a8866105d62f9e13a87c70f5b1cfc44e86fc8e7716fc4a0817d012e024c39d85f903b606640f089450b1617e45ef895104fe1b3444187470f862f8c3d680bb04fe1b344418747112e21142fc857b05522484062893517ce16542f2892d0736130c29686fb0cc2172a5f3c099012e18d436087271299057e0af80ad01b51cc6449873097cb058c50dca1b00e52f8e13f82788e7705f42df89410b22025c04985f903b6078413f86d311061d1c3e188970e752f8606284ae8e7725142c58bdf12a206642c9885d0af6026404b894d0e76198435f87270f5b2c04494473b8c42187c37d86fd03f605d411581ed0666103429e85330f5a0fc439d880297bf026404b805900ae19fc53c865f0d752f761038201062d2f4e062827897a30b64377475d8a2e157a399c2e9019209da2dfc81502fa25142bd8bd30b7e2f4436b89490d92220c3a3884f112e06140c68bcd12a2198c43b885d11ca22ac04b8093011216f42dd819903b61844496837f07061bec37e822d028201cc3ae87330e621e9c3ff80090d8a07b42408bdb8c4a188420883f097b3198c57c4bd582ba0ba418a4bd18af6025c04981d703c2066436a89490d92220c3a3884f0b7a198c4a88bcd8e3225322dfc5b1102a05f44a28099012e024c03c807717a616fc31a86390c6e1af4360894d0cc21a5430786110dde1bb45e882cd129224b440a8bd310ee1ee42bd827f0d9e220c3a3884f0b7a16ec0b9838506fe24d45e68517099224e449086c511ca22ac044848100121cb4397874f00a602b41354bcd925a0e1449a837b12622f3426180e709c12f4e2ec85db0b22252449684d10996135c498893512422bd60578af48b7f16c4422817d128a15ec04b80930b2a16fc13f8bd183ae01dc47481b28b7f25142bd817d17a624b41ab89310b7e252404b80930d9e220c3a387c3109e2f440eb81990b7a19843318bd712a12f464a2857b02fa2f4c4968357126216fc4a486cf111a1d0c3bd88830e8e213c3e1834d0b16026404b805900ae2f5433086630d7a254432f8bd117af2c1c3864bd18cca2f441728bd9055224845eb827697a3198c5e8895097b30b9447288ab01120ad413b84c9148224d25eac5bb0b7a0e141d88383126a13244908bd517af23944558089017a030451d4bd591ca22ac044827701be037409980a7147516fe04c80970126131c26a860f126a248435f81db03c20e14330819904fe16fc42a80c50e821f2413c4bd38b62025c049807711d218440d981da97a319845e7c7190e1929e604c80970e3229e25e6c357070a24d42a8893908e62f2e282848c97931d3c0294bc78af6026404b86350d8219fc2eb8bc58b7625025e1c4cb09ae24d44908bc188e22efe057848e977b17941ab859497772adc2ca4bb986f60d2c1ee4a178e5e285a5dbc2e5059a0ca25dac38509552ece4468ab9091d2ec614386ce975f0d5c5d6c595156a12325d5c0730ce21d8c41b8870975302bc0c5829b04d91ff644887fc974f0d142118376974b1c9c5d18ac115c7195c5714ba38de21bbc5d0c521168d2e7e2bc857b13ba19dc4f14ac185c22b025cec42d085216925cdca5108052db61d18b6c973310bc1b94b978742172c2e88683035d2e56217837697271a0c35f4b91805e00cc2618900971f015c02c80990cbe1b025c4c9a50bd227625c2cb850cb619745c44b8d8bae007c01088bf0bd216ac4674b8b970a196432b8b899446019c5c3c2e10de12e1637686ef05be288a5c1c29b006e03825c0cb81133a17a44bb4b818bb617744b64b7f828a05441944a238a3a288a389c2fd0d0e1c4a5bec4c9097d290e52186ce94bb1a0c52e4b7b8bee173258ec1250866)) (q (ReplayFast.packedGroup 6 0x190404c80971926198436087230e4e25244948c95192f225c3a3888316ed32561758700991b25144a8850311ca22ac04485bf0df61bfc33082310cd2198c4a08c911292323444288870e7a1cfc40a8845107a15c409980730eb61cbc3a78c930bae17b42fb893d125a15ec5fa835714da2ef42498209021a014a649c099012e1afc37386ba9923026404b8723186717d435f45bf8132025c44b889b0e8e1cf44218883191a252439185bf127a180456145bf8c2e026404b807900ee15ec2df85d70c1a17d4496869506ae323c35e45bf8af6185c61986db0b7e2fac2cd4c8d8d921b342eb8c91127a17942ec892d12820e6c6464c918132025c32886c10e4e0a344944c8f8c6a1652646c09901261b2436685d705260f842668920965f2cbc3644c8b8132024c1cd85fb09960f82644c4cb0dc1321e0b28570990b02bc1364c83834616f2640c89d0f8f22243e34c7f913a31f6444885298f7062c1348aab14d931e64508ab9091931de3238bd098eb190434a4c73891e205439e88850d9931c6561893c98db02bc5d986ce98d70a943664c5780b201542954a4980f201d42b2805900aa14ac03a80790abe13d4498893518ae14b463589490a5a140c47488af050e1b340078471110622143a3873d103e205452484aa98d724c42818bc30e2e1b7449a850311d222bc300893d0daa31b4344894118ca24b41e783d718d531b638682c30c6531ae1a4800e978724c449a807711d21b645e184d7055e24b463581af18da24f4637c6510b4d31b62388c6506ae250424685d110260dec5a04c6b80ae22bc0c94bc3926224d449084db08e2313c5e14c69904e21043e54c679042225443b46d58bae1b52632c471070a0d5c2558a29091930fe38b85d70bba1b744928c49055e30fc1db4c638c72014a630c6bf0d8219fc32889410bb224f262fc6eb06513176152816518b71b342b88b2f965e221a62bcc57126a24c42968503012a024c02a88af18b2316a5b3cb67185d31662388c5898b7248405c80ee98b302bc6278c2e98af01d447480d498ab0f8c4964c5396ca220a628c3e1125931363a380bb1899313e40980c50e8e313640f84ac984330841354c498132025c33c86410d792fbe4a2857b144a1b54619859710861d1c427865f076e162c04c80970e3a2f7c35f89410cc216ec1c2892d09a2135c5f74c3f815e24825f7c921015e24c232fc951128a1b54512857b0b1614e4619859710861d1c44b8bef0132025c02c80570e461bec32f8c3d8cc21aea5f7c9450af6289436a89510a7230cc2cb88430e8e225c04c80970d7e2f1e33086fa97730b3413446d5944a25142bd8bb912a2183436a892d0b2e2cf460a4bb9944a25142bd8bb90c1a24b45368931178e312423c89389773210c3a3860d0bea24b44a08c4508e211e44988c4912712b6e238848c909314bc2b643b7876e18345dc88490e2e2532424cbb915b60edc268893108e228944a2857b0b16026404b809317de165c42188490e8e1d04427881909220d2c1ee837b17be1afc4a08c358cc216ea56dc3b709ae248451285d7177230d4296871d0dba1c3c13f82e5018a09b456d8276986b175c5dc83b709a224c423884d71242289438e86dd04fe031413684ad18432d943db4bb9876e254429c84d1126211c451289450af602640498c331842204c40c87470e82207c42484ab1772166a610c4d11262128c03c80750aca11c404c8097012601dc02c8c2f0922140c282834b129a24e41ee87230d7e1a541ca8c2087772ee425543b7983228944a2857b0b1624b461a89310776175c2ed85e9128224946198bdf12a214e461e88970e8e20e4421859b06960edc25085030ad930f661f82ab18790eee4968945144a15ec2c58099012e016402b83bb12a214e436a859710861d1c4278897182a1bec33086bb0d7e1c8c32f4c4b8a2e13ea1ddc92d077611e449c8945144a30d46248930969f2d3c2cb4c4989aa24844968c190b16251402c8057115e1c74624865f0a2e12843788375068a294a624c57b0132025c36086bd0c1e17d43308925128200dc1c285bb109e1d1c3fa83c10696128428b894c877725145128c3512620eec5e34c478a5e310e06284ac978f28944a2857b178e310436ac099012e01e403b863518661b542fa86950d792f1e6218a25128a026404b871d0dba17d44a08385188a1d1c4218a6b0c6a1af44a68661183a2f1c28b885512721d042978825095531161c2871d128a15ec40f884f095616ec29686610e15310e51289450af61b5c36c8bef1883165c61dc8430e771d1c61d43bb928a289461a893109aa24842bd858b0bae176c2f48941124a2f7c4a88539186630ec3a387751086166c1d783bb0956208c39f889d187e09fc155873b01c130fe36e8729187b2aec4944c3b90ea1b1261ac57b08e20d5c24888190e8221242cd8a6d0bae30ce61d894c983328944a2857b014a3064490894d186624c461a84cf09ae24d4496847106ae124440c87411092166c53685d718771c8c5f74c35929225145128c19124230cc498857b186a24d4266892d187317945ba8a6c986b25244a28a251832248461984a3186a136261bc8990f6d30d61d58945144a30644908c33014a2534074858b00ae22bc61a8197183530d649884710af6239445580890d92220c44287470e7a207c44b8815108a) (ReplayFast.packedGroup 6 0x24e404c8097012a024c02a80590a062ffc2f6867f0b4a1b044a887230e4e252449485250a66126437d889d112e222444c8887107215c40b2892117fa03da5ffc9450ca21984069872f0132025c03b807912821a542c087190d82175c30086030c0a25244968925053a1b3c445887310aa2ffc2dd893506f612ea557c48f10362abc1354a439486205264dc8850d9d31c6062828b18860bac6348276985b0b343774c258af6165a139c2730b85305613b8a4104e91d7e3af807297ff198433f8a4918592a9655286c89587042407d43b38bda169207cc2931241034e49c872f012a024c02a80590a4a14a461280d301f203b426484d304fe24d449684790a5e0ecc4a886d18e3231c438543b389aa2524264893509a624b428184790a5e0ecc37d86611926175c36888831132207c255838512822b0c3938b6b12510ece44e8897111222644118887107212ac36983b30ad92b0e04c80971586175c2f686d1127a22144438883112a222444c8845107a227440f856d0df612ac1d686610d7a18d43208bff0b392b0e04c80970d821afc3288661127a1bec2f289f1912e04be4f886d081f3034c3978503124204bc4a484d1098e24b449a84790a5e2b0c4a880f90e46254404c809712820e142558825104e21cc42088551142326c64986bd0c02190449e89450af2305264dcbc712a103e6391852f08f2026404b8503192217d433086770d82251431a86510dd624f42bd8c431042209c44a8841105a217445084ed0c421c0c07c81e305ca0b2a561c7170e1e2b0c2638c9b126931c63308099012e19fc5248941070a12ac412887310aa16ec2eb85db18e132ee17d870e98c3194460f4bc58132025c2eb8c6095870bec494412f825e2544490872f0e322b0c445887310aa32e449a84c5125a130c3858cb106f6198433f8a49178932e64418cad9132207c623c479188d2b0e38c8099012e32e4656867f1282302449e8603158532e64968cb10d9104be4908533025e22244438cb4995b31546494c5f8c0a2492097c099012e0254281883d113a15c437d86ff02ca198417289290e4e317a069c0bb195a2544069853311ca022428180d70992135449a894908f212b4410881f104e225444c8841105a20e444188a109da15c42b68b3f0df6041c0978b250cc208c464980730bae1d84369886f061a1e3c0b340d3995a2544299807511d2034c4908503098e252465c872718ba24a265cc9511292248404c8097012a140c65a8c5d110e24a4444889d0df61bfc33082e518bf317c35e4cb7966a15c265ac29f0d9932ce32886bc9963175c2ef8a79128132b63978cad195f2f343874cad817601d447482e505f624a4656893501a611e429784d5095a2524413828d10821f2c13b4cad80ea23a4655c4c9019d32a62bb883f908220fa653cca3097932961ed892c994702ec13b4c9f880228541648500993713544908c6382ca310c6318570991b09fc1568c0d04ed1cbe397894c98c72d9441c4c558bae1b22601c1a304f1292633f8679128216044a2475d8bee180c4a0857912791cbe3978a4900f201d43ae473d8e7a21dc362472f8e5e300c4a64c3585ca0b341914c0f8132024c2eb85e518a9300e524807900ea145c2b14bed8b0216ea43ac07511d2033a3bdc2e50e191d3e1bd8c348e8f029464f47438f86213c13a85bd05ca1cfe330870c8e5f015402c85510a52292429685030132025c38c8c490e86307c36086bd0cc219fc6018941128a160449485d70e5e252426386010c1e1b7c49e8c0f12491cbe2c085d711ca22ac04486c91106221444387470e7a1cfc4278845107a16f42dd856d0ae210ec0b1815d034606a449280730c2218143ad892d127a1cbc1d684670e9e318c2ca474380aa01642a885290e32312431a8651127a326c4a4877b0a5a140c04a8093180624a43a18c5d124203d407b80bb014a0a1c3668883110a221c3a3873d0e7e1f0c3dc883d04ee09ac18585708ef728945f6474384fe300c02a80590aa214a4328893d1936252438c8c49128a15ec31a8939149214b42818099012621d46498a790cc225042ec86cb1106221444687470e7a1d0c42788450ef616ec2ca837b06960f8425f849f125a02ec07180a507620374490487584fe24a44a4863511ca22ac04485d70d2e1b2c3868883110a221c17287470e7a1cfc43a8845107a16541a5849f05661844496834d18ba15b42b8892108ca057407184bf194617e46468a3b1281328e24086c49937015402c85510a521c646248a49098e1b6c34b8c9a981f062c6078ca18e8e213c6414c0f8f6e210c2cc8c0f193f0d2c24f4c9b928a1b6c2fa89410b02180449e860f124a175c36f827f0132025c35e870d0c6a0b940d18c8d097e02ec13d87c30e8e210c64cc18b14d532364a0837b0b821d0642a87410f9209d2601c0590aa2015429487191806315e17d870c96df2dbc3e14c038aa2015402c85290e32025c04a87091805292602c80551492315c2a8852498af315c52489310a5a016402a89510a4a13d46468c990bae190404c809719361af43308677128232844948ca3112e1d1c64f4ca3812e025460287009943025c04c86410d7a19dc4a08661193232843a38897192932862eb8c9f9086220c36489490c1a183c300892d124a24f41ab8579193b062c2cc4c9b9932190434f862a9933))) (q (q (ReplayFast.packedGroup 6 0x1cb43ad8751001201cc029819d030a07940bd47c381a6145c36a85bf0a06252462285b10f8624f42bc89490bb20a1c3678885112a211438d8c49144a165c31a8cd185b2307a63ac48d156a1662622c93d126215e42ec847111ca02244558c091982222c441834b06a221cc44c8ca514b7215440f8a8514b6170261fc2c50a01289e65384aa908f1c5c38546d581a6253428b89310daa25042df8cbd0e4624f45138c49108e2fbe61f8bee944f034c4a68517126232f449e87230b7e1b544a0850312a231d429c860d18ca24b2423c0d3129a145c4988cbd127a16fc23886d51282140c42385d70c1a24b41ab8a271889333638e86da995f18344f84ca58132024c1bd83851949296e52084ae91d319dc2e546d58daa034c39788af11d2003c20085010592296a5e1c889102d1b562fa86d5129a211e39186da8dab1b544a6475d9112211a36ac5bf0946034c28185170daa32f43918bdf0dba254429c8bc28dab17bc36a893c8b7f1cbc03a88e9126a1d744a48ccd099e33444a680d3126a1cbc45788e919ae140416282c9001e0b0465783a1128216fc3208a148b7f254449a875d1292034c4a685171262025c04a89450cc61c8c2df832919aa1bf266bc8af11d20d1c0074ccd8eba25244a680d3126a1cbc45788e90976333438b870f058a335c007477991121de2666c9510eba25244a687231999213e427889e99af0d1c2804ccd8e5e24d43ae8949129a12f425d8cd912520bac36f86db199a175c13f837b017601d44748941019e0abc49281a304ee1f24439885519ae170a66cc07511d21c9436f82ad019d1d763ae894c994713144fd4bf79112221c366487585ca328a3e1c951050e1b344438889113a25043938c050da21bf23aec9350f862544397875d0976130c05d8875050e287e5fb86cc8f9b1f7c3e6475d8f86333406989510e5e01dc03c8a1f0cc21a54320875d18ea1c9c4948cab85d62fce14686cd0f5b1eb4443475d92820dec47480790bae1b24445887310aa16ec3ae8bf2943f25041bd80d31926175c364888b110e21cc4448855113a287c37386510da22d1449e4a1f9282026404b88af11d21af4393892917b2251450f862a909f28f42dd47c38e5e32ac38c8bc5158e1c3c385894105ca1984524884f12521b24445888310e6226442a87c30b760dec26180bb051a09da655c72f00ea015447480590a56336c5d8888b10e6215466c86610cfe29244a085bb06f612ec65584c299b31cbc66c4cdb9966336c4a04cb38bb2177c49e892d098a32ca66dc72f0cfe33665e6870a90eb0b9404b809505d624a416c832301ce21d266ac2eb125132be3978cae99a3033c2614c0f8d121c2a5f9cc9f074d225e1548322909f1c6c65d474382ca15da069c05500b2034c292431997e609b2069c897127a1d0c4a48cd101a624e439788af00b20c645638951109e14cc49a84bb07420e6c1ba849f181e029442986c90cc2221464988950bf21ee4492828718a3062c136484f8e862524668872f06322b1c4a8893911ca022428184790a5e213c2eb88530d9222144438883112a222444c882d107a227440f84e909da15c437f84ad0886028409b810704622a42563c719158d213e3a1894919a224e429784790632225c49e80d30132024c6498a790cc2254437d889d1112208c44384ab0d920dec2f28c5086331d0c4a48cd1112e24f40698939128217642bc831919261984427893508f214bc4f8892d198f0e1465cc4ab0b76329e51e882493e3026404988e900f20f841f183610751213e6688319192619843a189491282225c49e85790bb2034c397828709760dec2dd812f825e213a18cc94113e20c6261bcaa90df527c63a18949112e24f42ec8cd112721c643938951125214cc175828d13e21bfa18cc7431292250444b893d0bb2334449c872f063230dc4a8870b0cc21d0c4a48897127a15e42ec80d312721cbc04c809501262ec4445887310aa16ec1bd84bb126a0e1465c892d12420f6c24c80f6986f14cc368885396e61bea368c099012e198433186bd0c82251218cc27f0e86252444b893d0bb2334449c86d106322542368c5330d96221c444889d0dfe2dac6028928863309fc3a18949112e24f42ec8cd101a624e4397870f0e160b9434b86ef06320acc30886cb125a220c44c86d10f86329a3a1ccd1112e24f4069872f19aa214c4a886df0db61c2c13f85d70cfe292430786971282249437782cd0316068c1348c370e85214e66889390a661bdc66a8897127a034c66b8b2b128215e437d889d1112214c6638c758132025c03b8079192631d43604cc78bae183c6634cd78132025c33086bd192219044a086631289301604b8095180933563918cd099a731fc37d4cd180aa01642944ccf81de248244bc05500b2225c2944cb38bae177c6594ccd8742332e45788e9001d32ce549892c912f24e444b8cbd129232cc64986050e321c9c2eb892512a224a429982a318461b4a664c479176932ce44b8cb2952702640498a929967026404b8cb2998f305c2de4cc585721c3a661c0f7124133063648bfd96a61232368c93508f214bc36848978cc224e402a80590ca2225c33c867712a2250465e894917fa149265fc603169532f63288099012e1c8c5ffc6010d812ff629986fb113a222444386c90bae177c2d2836f1259225e328866101a6) (ReplayFast.packedGroup 6 0x2642e94b5d80662d725d3c71918912e660108b98972b00845ca43a980660ea21d2c03307490e9e01983a6808b00b4022446f813211ba05bc01d016d02e600e80b884c7025c1314041805a01020b8c09502e1010e016804282db02540b64a5980662962067c02f019d034601780d0835f00c40d740d5805e03521b9c02106e505be04a816e836300c40d841b3806206ca1bbc02106ed0dd6010837486f300841bc4197803e065a0cac01f0329064e00f81928237025408d47c388461f0a576c021174d287e0628a1e94bb059414b831285c704ac295806505c5221e01f80f490ef348c47e893105ee0be40438c93110e098452e85f91a561afa411c89510ee208a443cc931a460bec4da82e51a0e09fc15589b10d9a221c444889d15d9351632086ee95db2bb437e4d4385b22c741964d079926348c17d89b505ca341c4d88aed0dfa350644e8889110e34fe14386cc9a5305ac1964aed936209844d68d2305f626d447e893105ee0be404386611a52198c4d78b7305ca2cfc37f8aed134d34f622e844f0d7d34ee35c84510d8134e650586cc95db14cc4d483ff15da0b1c3194d37913a22244438c089a6b0e5c25d4d3383e618c2698c285145d34be155872919b9217e439885e838f071c1ee47bb91121eea42ec89510b934b653b86cc9a5711342e54d298cc2175c4d686630bb21ae44d7863f1355349e324862b08461692692c479134d348e6498931118609844d982d906522c763778b1d0de13486321864500cd347e32686ee8eb71d6c0394cd9870a33625f6c38517d93476330852d0e21346e118822f04e934661798d178a7e1bfa671cce30b51345631a86f28eaf014c41b87569a27150c688c4790955343e3618594885b1ae421686be9a1b05241954d0b818a0a1413c8c69096134261558d078e52183c36e4d05899e1b7a681c6090dc134062bc89aa8e631cc40044855911621cc42a8885112a21dc2bc85bb0d8a0cec1c647e991021fa267fc225044609d267ec0a504d51f9e40488930fcd33ee33086f909620dec2e74cf986f6172a67bc5030ae133d6062895899e70e542e54cf18d121c52677c1f7059533b60d385850b7933ae33186fa940311a4500807299d314cc4294ce7841e065a672c393097d338e0be826899c3154438a411b8286046c0b64cdf8206055a66cccd90b75337630486dc99b711e44d44cd98d8612ba649c7271365319e1b685a4975f18d43164bad895209e25a8c65516a11fb644887ec94a313ec10e811f14a2019a5c8c5df070a1b2462984b096670bcc56ec54b0dfd2b163668a6994ee09a2530c5210a3e019a525c5d90d962a8c2e048238b021b1240fca61103700842d545d3885a11ba2d7c579175d12ce2398bac83a3324c38e8823094607442a8870f1722292a0e8c4b30e3a2fac40f881b0ba6003445489090c02194436e86db0dda307c263812b17320b6c29285af0856064c0e886c08ba7324c411871d158a324c4118a4a8967324c411871d0cfe2b1c59585f50e1a156c25985d314b700c4599481f9926208c38e86410cf2307c38682bb149618bc0068b9a9037324c38e8beb1046205440d84c70db6319c2eb860f059a0b6466b8add103d206e40a8c930e3a2fac4118a5b0c6a1bb42818cd7103e23e448288fd06ae11cc246881b14d2210443e4a5b99261c745f5882314b6335e3438cd586021c3252dca5b103d324e2ac8a4694b7205448688f9120a23f42ed8a5a98cf2e8c622c01d0042127a516c47314592fae2658b1895bb00bc01988f511f22b7447845af8c0216ba56ec29518f62b7447e4b3d898e127252dc35714d21654518887a90471c7425185bf0de20b3460e8635197a24f462489450af60b6449488230d2e1b7436d827f098e133c5f58a25126224842cd80af109a1f041354823997a24f404c80970e3a324435f89410bae183c49282810fe1207e0438a4b0ab61c3a3f8c18b0fe2326240bc915010d20562bc857b13b51d6e448875a8fe32aac13447c3868a10123dcc5bb167a16523c6c01d024e2d1a3a8c6c518ce12aa397c01d004212821ddc94d03cb1b544a4893d0b7e034c39780990126140c28b893108e207944a087510bae17944968ac71926254433085390df62274444881710460eec24647518daa252406985bf0a2e24c423884a30132024c28186c919821d44441834b06ae248426e8899125a0f6c40f837b17c11d464a085bf01a6145c49884710daa252428186c919822214443888306960d641ab8351112a222444c88150f7220f440f848f0ea214e43e189508ea3029449680d71282239404c80950126022445584ab095a15b42b8837b017610ec098810d07ba03b41c785ff04fe1fbc3f88925112622043a8878d00a6059c502c187108b0b3c13447c38e5e2b1a0f2c5bf01a6145c49884710daa252449e88e5011222ac28185d90af207946048cc11116220c1a888731132296a0f2c6d5129224f42ec8a050b7e0dec06985170daa128c2818949188a136449e85790bb224c42388099012e024c3e1892918123304442888b06960d6444a887307ba211440a8855091e07944a887191892184451289250b2e18d435e872d8cc2320a0f2c949127a30244438889107a221444a879307120e2c29c84ad0ada15c404d815d02c60eac2bc88e5011222ac3088469124a201c40488911126)) (q (ReplayFast.packedGroup 6 0x377e2fb8b389bbb15fc2be87309bb714e46d94dd99b322efc3dec47508ee1cc22b5c7bf16362ae43de87f9146202bc01b83571b9e2e0c2b583c49baf1d6c4fa875f0e6a2f246cc834e95af1f1444d82770dfe02ec56b4dd58e9a067401281bc9ba711c44e14b4d899a2d326e8c08b011e07026e7c3570bd212343618a6c844f089c11781ba9b971b344428aad1b9537363ad89f5179236641ac84929b971d6c3af89f5179236641a787351b9311dc0558c72869f11d41a7848c9aa709dc68d8d530195371e592856c989b31340764dc5899635726e1c651119d37062bd89bc9b7f0d5c2494dbd899e22ca6ddc8c71a0a22ca6dcc95f137234161568d049b6f135c6ae4db588ea161c3cb4b29815e2974594826a9b6711c42564db188e21e5a6d7c0b104d536b60a483289b5700340184da98c4210443124da790e219c26d2c63f1b4717b42d34d658af619ac6b248db8c6a0d2c218859d0bce236a6d0c18b0b39294637886ed14a213f26cfcc25135d367622a87c29b3719ac37e4d998a22143c50c4d9784da122636184890b3136560bf818717f12ace0578ab3177d364e23a8477142d35f62878d7c9b23120439a4d8f8c76014c4354d8d927e242c50d4d8b8bd6266a3a3cb1f164216643a3826c9b13161c6c3c47f0e7936160d0819d13ed1f963ad87e49b07132424d4d81986e1b2a6bfc5071afb119c2b645a982fa16a26bdcca3152a2ce422e81530ac535e614e86cc9aef16ac2d2821b032535d65ce846e9ae7068c4824d5588e222744508bc316d235543cb4b419682220a6b8c12b0a4935be3a288a29adb18042d346e5855a1b926b5c5810cc61cf444d86fa9ad317bc2e54d6786d20d226b2c59713ea18dc50c4d638af61cf26b0c0b30e6e1db26afc5f50db9356626a8d588ed71dac3a94d5d8bf61b6a6adc091011a15d26abcd570a42147c3268ac10ddd353e4068d4f09d124e649c800d1021355641f84ab067a15b23f5c35d00121faa19ec33d0876123c24680ab075a104c6aa444195ee11c42204d59855a1b7a220c50509d211046a64d4f89561cf42bc857f1a9d355e37686f105c219326aac35d0fca1fb450b8585071d354e3b8875e9aa31cf444d4d4d8afe15f42bc802b091a30bc1ab80ab1a991e3e0b387390f1d353e01584411a9b0e3c6a5c0090fe5352628783590919351e2bc873c9a870a6414e896a9a47348c695c5330a7226da691c9c30a5e273a683c49f068612fa673c5590ab6003260cc0c5096130064ec85e712fd24760a4816c9233348431549158bee172a488c45908aa0d22486c05f00b614a43974909806600bc25f49058b023002480cc19127923f6420882b103715ec2ca4561803e206a2aec5610106157247cc07f00f6159247acc6904f123c61b583da91db054c06a40438126010a473c2890516254a46dc8db1292019a46fc49f0252126a465c03300621752457c5791153068c39e85c1094f129c13c4899911216b244ac18b04d1224e30386e09123059415083169113083c0c94881831229aa43fc7271a851fc62ee87f090fb1b545f4400f918e003a43dc8c310f521e645d887890e7237c439486f91b621ba432c8e310c9210646b8840906f22fc41b4831916620c2416c8d3105920ae467882a904f22dc413481191962042043c8af010d1f5645687d4805b006c0164023914e008a022c01f19cd010e00d80448083006c020403d8036010a012c08b004900e604580388077022c01e4025804a00ea01cc025007100f6012803c810f22a4043400d801a021a007c901001d21ee47e800e90f323d400748739232003a437c915001d219648e800e90832444007483791f2003a418c8ed001d20b6486800e90572424007482791e2003a408c905001d1f56473800e80fb01f4007407b80f6003a019c033001d00c6018800e805b00b400740238046003a03fc07f001d00be017800e80a71f5402940098faa00223c3c7d50f0d01ce41b80728eab21bc3aa473990de1ce239bc86f0e6d1e4644087908e6b220439a477191021dc23b5c8810ed51d36440874c901f224c43247ff91261ffa3d3c8930f4d1da644987688f4b22443d2479791121e5a3b1c8890ec51e2644a878882f722540bd480d912a20b23acc8990eb11f7e44c882a8ec31f7c3b0477d8fbe1df208cc8410231201642088308fc72104413441f90e6107a1a0c87306811b1643f86c48fc321f4362479790f21b123cac87b0d89120e40784828f2720442414791901a120a20fc805083d0d063f183408f131f841a0417b8f2605ea3b1c79502f51d863cb817a8eb31e440bd41198f120462039c76300e51d563b0807280a71d6402947538ea6014a39cc75500a5002639c80088e6f1cdc00447358e6a002250fc293143d29961428a6498f717a463d47b98af21ee22d7c5db0b5d2e5e0068b969483009c5204a3b805228ea58ec095163931b614f8c6c97171c9c5c54a4b8af2292a657c4d1195d057e14b815e971f025c5c74b158b022c5264cc5dd19312f1638c8bc48e271c843894abd850e2af252fc03314bd032e01380ca849b023c126424b811e092a0b3c08d02cd02ce00a80b2831f005c0c741ab805206aa1c6c02b07190e3e015838e86bb00641ae435b80320d6a01dc013007500e6009803888d30244234403d802600f2649c607191131263928bd08ba7) (q (ReplayFast.packedGroup 6 0x36ec142860d117e110474888c3094630846dd80af06ae175c005887316062ac40c588b70bfa20b42bc8595194318d45e84ab186ae29b413686c31561308630688bf08823a4446183570bae002c43988bb1b7a074461085f50c1e238c166882d104e1bbc2bc818b0c8237d446b88430cc632826dec44104fe0a5c6de86de9607212c4268ab90f8209ac58184929d53133c752c2af0dbd3a8e0d181ba9d4318044674e99847606ba74ac57d0afe2842638c26103c11efe3df826c9843180463888ce8e5f11c40578c2118851106463805b0042007400d800b0882140c4398e950e5e3a6436f849f0e4a230c45d8ea311663a7e07b80f3028a05ba74cc72f118e002c43984410a063a644618e950e461b7474f860d119e3a8445f4e998e5e3a6447188c7001621cc74a84410a06145c2688811117e11e4752882d176a20845b4880d113a13a41f2800b0df6198433188411d4f19043154ea58bea1c8c36e472f918e3a64471800b10e63a54220872f0a2e311426884d510221b6441884790ac2233c621882110521cf43e685790af6234c4208ea506f60e9434585cd0332342a752c6d904fe17440cc8bd29d4705945e08e9d962215c2397c8c31d2a140c0058e9d0e5d3a8663285f511a53a7e005805f003e162c6e18e1a9d3b230c28182ad1a9a22ea74dc357031631d274cc8c7001621cc74a84410a06016c00e801b00be1c5c74c88ed1d363a74461852518b215542ab88b3010e0ab41808c250e1a03bc34986d909ae20b42b088bf18ca233a74ece9b04fe231c220800b10e63a6438b8e950a2e311426884d510221b6445f883108f215840628c43119e20a43e6827904ee0664172870d0cc211741d285d1105a0e142bc85db19713a6e4638441001621cc74c88ed0e2e3a5436e86df0bae3a6c4168e9d0a2e134426a8811117e20c423c8385176a0a140628d0b1052068c3e688b704ee337417288cf0e1a15e43308cb89d3b140c02d801d0036017c461852518b215542ab84f71166021c076830102de1c3416c823f05953a6e00588730e2e357a74cc7170e1e211c12283031d2f1a140434e95801614b429c852f11c6204438b88470e1e091418182c5010e115c2804cc585f61c7c38740c38b82030c6c24c7b99ae021a220c00b088221ca638c00b0bea183c306882d104e31ec45f4aab86b20d44508472f98b220c2220c4410e4a2d7a220ccc511c6231c39788c308e214e445d8c711166016c00e801b00160a04220881102863a5407680ef0dae1bb43788635059a2aaa74ac8ed01aa052c27e414382de050c61284fc9a9b14e423888a700222aec44e88a11aaa2f0c5b48797107e12ac2b6843b1a99110629c8471114e00442828abb1aaa227444d8bc316d21e5c406844109553a4e22a84fe998b1c5c37882cd0dda18d4463872f118611c402d800b05b222ec66282b90e1e0a044768c25155620c4062816518863a4c4144aab803a006c00580ef01da1b6426b82af0ac222fc41388cf03162e341ab826915561672662c7170de214b46624e9385161df405780da9d23131c6224e8f828e1c3a612c14902dd192e0c68c248c93192c32480669d1b068c2c18279018e1cd2653cca70b810c3e0d180c5070a178c01b8be1104a20a4578877d0f9a06fc06f830f04f53a2e1c4838b13ed2bfe37786ed0b4e04ac57f4e89820213fa743c0a509393a161a183a89d0711e43cb4e81845205dc0f64e7f84ee39cc174875a941f06145074e7d8afe1cf273cc02b1cf139ee26384ba9cf3286473a4e778296033a73ac445028227d2739c277045a09e2738c0a704d539be01f83de9cdb179c3654e6b801a00ba2a2c54516b139a633b85cc9ccf12fc22c8b5c9ccb0d2c24d4e6386e20eca730c09101160f144954e5f8a8a1bea6cfc6350c82367a72ec47309d9396e0578cb514ef29dc1354e5981561cd23d0c01500261e8454787bf1161395e3be88289cab2ae43f04e5387920d0c1ba4e5193ea377439d4e4f868e114c1d24ab195621242726c18b03792ba632d8ae89c9737440c5893a86a70d4c1df4e498056009c2574e478e920092722c0531015390e285848c9c830a7414a898e9c7f0e1471ec5bb0d8612aa126c1bf037a08041264e3b8a0630c271cc165062938de2c2819d0b7938d61a2842306e938ce6ff84a09c631d343a94e2f82ca02ca1bec37d1c3138b60b181150ae138ae1b78e269c5302942504e27898a126a712c09b0195388e0be8a329c43132424e4e1f844a06fa70ec5170939224e26b88929c37169c2d6860706e5213e3368383109e2d6270cc47b0955385e23c873c9c2b11c425549fb899627ea709c2cd04d538462688dea9c0b381427d4e0f8c7e1692706c5ad1c1722243184c6f8bda31ba704c9e30af627525aac19916a9381e01b83c09c0b053c27f4e038aea10542b84e0187ca18aa6ffc11d016d37f632386f29bf7191c2d64421884211ba6fcc36f093d37de0a0853713e937d62bc85dd0b311dae3b580b29be7026c23e84ac9be3198c4ee4def8f1627d40b38ded88ca15d23bbc01500261ddc06e47bf8f7e2c6c06e4deb86de126a0bfc17f142137a600180070905379e09985709bcb11dc055848e98f715e463d4afd8a922bf26f1c4470955371e29e8dc69bc31bc4377865d144502a63ad89f51b321ef4639848d06b20d445e480a90e61) (ReplayFast.packedGroup 6 0x17413f800b088221bc45688a70042004400f867f0d0e1a1433c882d010e235c2c0812d184e16b446785d90d9622144458883147a28242de85bb06f6352c38782e502a2130c67681a904ee231c0638e8a9a97002c2ad8557118e385c4084c278cf2235c005867f105a1604220886f0cc2006c00f86350d2e1a742b088cf0bb21b3c442888b163e28f453585bd0332076c48ec18b104d243632885ac896b017413f800b088221bc010801d003e12d4471891d10f6128462b867f0d0e1a1433c882d010e235c2c082ff0e1e05242ad8557118e204448684791a961bac2d68c27119d352e194869d0ddd247625a88e300ba09fc005844110de008400f891d104e352c46785ab0b5a175c2f686970d9e20b4386888305ca28245154d4b80ba09fc25a88e300161104437891d104e179c367888b147a221459088ad114e004417d818b0e1a1c3c13686610cfe1a1c3428679015620b440a80870b7a16ec71b812d0ab6068474588c6923b12d4471805d04fe016c00582a904c20bec418870d0e1e335c342852d123a021c194855b059a1cbc46344b5801612d44394cd18316122c13644b5896a2d7a02fc5e700bd31363208bd0896b002c25a887290ab19dc6ef44b580ba09fc6228883096a230c5e8850304fe002c220886f188a221422d88cf163e220c010801b0c6a190446b857b0e762ef42388837001e21542eb85d911a6377c1cd869b07b9215613f800b088221bc6228883154e223441f8dc7110a116c46788d70af61cec23a847708e22c7c5de8a09155a22b4453801b0022007c2cb8855189a22dc154826103b620c40cc864b030a34646ec827505e227d2626c27f1d2121560058837111628f445380110bee184441688270cc6215471b8d4a88b70084005801f08b5311600584410d9a21ba25acc450a06002c220886f00ba09fc45688a700222a9c25a88730a2e36f440886ff0df608c45e886350dd6370c32088d70d9a15ec3348885111a1cec58f8d89107e11e42408571001e056409984c5065227d445f82610e62179441381810b2d12d600582e50dfe36f4439405d801621cc005805d10f612d44718c2910f236ec220886f0042007425085031b7a1b24441888d154e20fc37f857105ca056416c83269853002c220886f05321b344418aa710e636f45b544b5896a0c0c63d84b505f622ec010801d0016017443d84a10a061104437805b00361a14385852d0ab2155461288c7102211e45bb8c5d1106313445944b580420074005805d10f61284281844110de006c386870f0cfe1a1c34286790a5a20b404388d70b0205242ad855702a6231c40880ed08f220c439d829f18ba220c43c8dbb0d9d017625a805d11c630a417d870d0e1e1a1c342869d1a1a021a614c4b500ba238c6688c21801621ca02fc29d031615ec614405d801611044378287001612d4610888b147a221458f8dbb0036007c02e805f0c0a098430885f9119e075c45f882d03320d5c2bc89050b7a165442086610c6a18b4638c23b0365017e0058c21110a2c84010801f104e017c166826903162e0e467845b8b5a1944439405f801612d4610888500ba209c02f888d16362c84196815908b620c40578b8304da20dc0c58603119d116e25a800b08823084442805d104e017c192832d028e0b944418a09090a007400d82f7035e021c13a81a304ee234c05d85f70d0203cc2ea83a309b1017e590800b0042007c35585ad119e062c13482cd0dde21ca02ec00b096a30844418a0911162bc44428b211b7615844678c71104e062c134826d059a02bc4598e9f049209640dd81990016209c220886f090a017402d805f0346234c5c685cd0cc219dc22d869d19d207dc04384050dde2044747852b09f53a7e0058c71104e0c9419682e502d20bdc04381af04ea068c4698e978d021732638c01b003e31c26ddc00b088221bc00d801f0bae158446785e71b753086005844110de1b340058441050e21ba25ac4850016110443788bb053212d416688730dde18d4320865111ae233c61088e30d9a0bac005844110de15ec4428883163e1cf45538bbd08e21bf45ec8837001e19846ef88d29d23179c0c58c2998521b2a747c1551d1d308637786410de2017466b81f71842021c181870f1d1f053c1654c2180b6017c52385550a4912d600588bb088221bc14c84b51cb620c225ac00b11763a44471844110de0a6402d801d00363a5c74f800f096a03b46128e8f02dd12d625a80cd18421c2a74fc8bb00161104437805b003a006c3668883111e28245b287451d3e03b405d8db30a5a1c3c17282769d3f056418982e5184a1c3a74bc05b003a006c74f4e918016110443782991cb622cc005844110de007400d82eb0d9a220c4478a090e8a09dc18980bb02b203b26dec021003a002c25085170a6620426ddcc71116d30863438e96971b172c581c5d10d0606ba47ec57d0afe285a2b5c18b0ad609b2220c00b10e61c8c005887308823a444618c210ac21b6c36e88cf0996133c13f88bf10620d5c0578b03171a22dc15588bb02ca23f40e888e305d62ca416686f10a06124c598881d077a1df407048fd98421b742208e911186158446786db099609fc00584cf106202bc43988bf06ae2c0c5c688b7055622ec0e888e305d62ca416686ef0c6a190447e4b8d917e062c5c68ab098433a8422084a31842))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6f04bb7801636aa03ec00b00f923e600588f89233002c48c407b801601ea017c00b005d01fe005807e8063002c018490980162422019c00b0065232e00588ca963b002c58e487f801621fa530c00b14c12d460058b50974b002c6904ba380162e8a5a3c00b168d2e860058ba4970b002c5c24ac180162b025c5c00b1715288e0058a2294c7002c53140678016019a326c00b0c9928860058a208d5f02bc0b2801d1d8a03846ec874b00751ab60958121059510c66ac80b6820f002c0188033005a332c083863517423b9c41584311dd2174441686af09a221bc2ec8c09110a2c7c5db84a107ba1e3435686f08d5f2e8477586f10d5e1c8c43746af80162e8477586f1020e3b9c01880331dd21744416882b106e176c31a802d1812221458f8a6b02fa326441386af03b53bae5d08eea9dd310c45d0810719963ba43788eef07ae1e342504eef97423ba43788eeb9dce041c6658eea9ddb049c05b4eeb8cae1e341ba84a09dd31aa408344318016041c6658b470016041c5d0849b08623b9c1ba849d006600b409386f11dd21aa41f04ee98d5a041a773c651020d3b9605a84de9dc7150c37d4bb7801600c4019834b07ae16542e88bb69dc30dac76fc49b0942134c05b4ba18016041c6658ba09dbb026c3644edb89a603ba2a4c00b098e2422083c00b00f600bc019807f19962e9443c81070dda1bcc60e8723059a219443782eb1db6293c2b28b7d10620a9615281650a913b6e0058ccb174a21e443282eb102214cc76ccc970dfd041e0058ccb174a21e403d802f006601fc01187d5114a140c530851703f2204476c8ba3183e1c8c432856310de14cc261800f08f22ddc4428883111a2034553883f09da13a437f8dc70ada15c409c840b05da041c50d4ed98016332c16d8a609daf048c194416d824a05b2534c28714d21b2a769c6890ba93b3e29c856c941f0d641a88a0e830315e476781811da23b4a76ac4af088a12b20c0ca6b11020602769cd8513ea06ec1028a189da3068411385bc9d9f06240c0c18114213b3606280da96a72d4c2484ecb815e2ada764c60f0dc53b1e3468086956f0d5c55b88c29d8b0b3c0c682669d8711e429784aa9d83154c25e4ebf874e130a75ac0371d693af619386b306453ae623c8eb89d770d342be85989d73150c2564eb7942e00e475ac37f07813ace2a186fe9d631c643874eaf88f214bc2564ead88e212ba755c4fb1d4311743154e9f826604d437f4de78b92130a6e6c7150d3e1c3a6e1c22d04460c426dec4770e7936ee3918b2a9b5f0b3c6a6c269040308041884c7b85a2058c2a44c4f8bf21732622c4450b7530a650c876e984f07d4319473385021cca0bfc18702fd30861688dae8a931b345868312870315241c084aa97e314b43854bb78af220b25c1c5fd0dc12de631a8622956311cc5e08543189d15ae057856a91c703745f8827891a7068c1c28d0a919f05641248bb6918f1ca430686e29187062c2f48ab0917f06bc2ea48bb8cd21d6a45bc2f304ee04fc37f48b3813a03ea456c2f3018209da453cc53095d16463f086c50e7a2ae43e08885092209b42c886ce908b0b4c39c87d08ac31c9c5bc44b58af21d4222dc33307e111063e68278882b14ec6f34143819212b2096ca0904f1026e39d888280bb1324067405b8826105456d402180420c4c088810d185d008608b8113185d007e31a8c30803b0614136401b830a1ef2008c2bf0c59002e005844110de016c00e801b00ba04b447188730e4e22ec25a86cd110a220c5568a090ac2230c010845b119e0bac13b80bb108a007c0088477018e026c05e800f092231cc45983570a0a20dc40884cd028603ba00fc12d11c6017400588730e4e22ec17584b5088221bc3668883141209d40cc801b003e066c0d388b711a617e40ed86a70b99211622d88cf0ac2230c005844110de01744398727117612d4366888308ea15f439d4011825a238c02e800b10e61c9c45d82eb088221bc25a86cd1106282455388ad114e00443988d190dfa2c1468d89f48b7306344224021825a238c02e800b10e61c9c45d82eb0ac2230c220886f096a1b344428aad0a063794010801f0dce16b4467888d107e220c5048aa7115a229c0088dc71a32353437e8d531a36396c05782d1059e37322b0c00b00ba21cc39388bb025a30a447144b580161104146886e83ab0bc468d86fc825b0174005871910e5021e0fa862c80bb309c4418c21010e04b4471870d0e16055402e855918f5017602e8087025a238c386827f05ca282413a819904ee2d94385852d001622b44538011118e031c06481d509560dec2ea882d0352069c74541d580420074005847908e2204443d8517094104b60058021003e2e0c02e827f096a22ec0438c27110628242b0888b0ff2221458f8c4505d609d404384b51176017413f800b08820acc61481d50c2217e446188bf105a0d5c2bc85950c6a1af423083bf0b7204b2622c00b010e017425a88bb184e220c5048c450b9a20b44478745154e09fc00d801f05d62f6413a8841034622dc0ed824906220b346a28872988b09fc62245618016110443785d70ac2233c2ec88d31a971734622c1991601309e02e827f1889021e02e827f188a12d445d808711c6198446bc883154e2be2096c37b14122a9c00582eb04ee1c0405d852d0952130c00740878cc2) (ReplayFast.packedGroup 6 0x24a403a89310da21b5402a843109391d0636a8055167a341405b46d1803e1ca4494427180ea24c400f892904e21ca45f58cae84e301d449884d1003e24a43948d5c80eb253403a8941003e24a43928c0515ce24942fa8c911b761b7433b82ad04e224842f480af125a0edc3684271831609fc15689210ad6321449687b719162824646893480eb007c494894d0e4a301403a8097012a09c416c832c84e309fc155892504e217743a08d4a80eb01d44a64f2b87c20d0c1bb4f29883a105c2bb4f278406092a6f6c53d1bd9352e2bc85bc969f14cc37d48d7854639b200fcd4b124a0a2400f8e2312822d3c4a488d71cd9388e14485790bba068c2de8e1990b21f345804b4f929a007c6a5892505d62d3c2f4892d191636ec49a84d709a214e449089310e02031444e8b691b652d3e00f894d05d6026404b8c910bea1c8c6dd86770d8228944a286350af62d3c37e46d1991624d200fc94d1a9624941448661003e22745878e6d129201d4648894080eb1c8c368401f8b1625340f2807700ea01e47928939003e15ec5b589450a5a386200fce23128225343308c91003d28d651a862c803f25246a589250512179c4a6858b03ca062c748801f14d1388e4a68d4b124a0a2417581a30da21c8c4a486cd110628247774d4b8132025c71186611a96252430786bf0e4625326f0c19703c1352e7118661051a1b344418aa71412352c4a08663128a253403a807700f23c9449c86411bc13c962998b6a874f0d1c1d34d4b8bf2352a711ce2319562522791cabf15f1388e1758e230df93c8632086ec9c47183c175889d0f8e1eec36a809701260a047778f211e460664498893503b6388c59e4f23812e024c1408eef145e066449082af03bd3c863e387bb012e024c1408eef0332076c0ef817d055e32144904f1f899212f278ecb69113a2aea78dc5fd0366075a78cc6ff1e2b04f42564e8588e2330213dc28d04f530ce0cc8eee8feb026404b867f1865030e1c280c30fe9378e2248de295fb2d945538afc9ccb0bac5174e5b880213ea6f0cde10c55391614f8e5a99f708141884ccf8d9229142cc43a99c4e0ea2069c51701a5331e1ab892c994b13a430d86fa98bf39142344c0d901211a25f7c471198d2c5e16682669527059465b4a33814a0382258c4b11282074449a8cbd17de24f2258c67f19210c6639e87c5145d09c604b80930332068c49282ab0c1e077a07ccc5f128203e42f680f90bae12c405d8095012624f429c86c9110a220c5908aa70dfe09c40628b6b124224a407a80ef0552029418c40f9952624b462f8941096202ec07c86cd11062a9c4428aad094601e4519893d077614e460689310df619842e58b170749303605d8095012611c41ab8491014a03bc6064a339466253264ec34b0b4928ce32884b1017603e4366888516422ab42d285a7069605f464e893114663874069849c993b02540498471092202940578cce81f3025404980f88963327462f8941094614e473284ad09623a144418c37154e282437f8ca519f606642534e85894632943664e65952624b404c809716d21f8c44e888d0d92179449e86fb0cc21aec661c6511299327662f89410bda175c62f89410a721b244418b65095a36cc3618931193a17e44924c9d8d920eec4428b1f093624f41a58c9c9527317c4a085f7152614e449e84a30132024c1f0837b194a1b34442888316422a9c5b284b101761bfc6618c191241330e04a809301de03d4052826d03160bac49282a91251329604a809300ea09fc1498f149527317c4a08099012a024c2f88a9307c20f8c498837b069611c465288210fc62ab444684910d9a029413f8293198532962388539095503e613f80f501f1317e25180990126399429c8e851116220c51e8b65194a317c4968f19126211c4255837b0c060f8262fcb65154e239404c8097011222ac1c28bb5096238f4361847d08f61984331866d0dfe17044a2813d0c7e361462f86ba994b0eec6524f198b62128c30189f09d0b128c3648e658b62026404980790bae177c742892c994b14e449e8c0911062d944458a3d110a2ab458f84a30dee01e403a85650bb232942bc8e650b3215e42d884a3030a062c4928f19070a24b430889f09e332d9455388e5011222ac25584b10b8238f423e847b045e19b459f8735027a1d7a652c07700ea01e44988471095632941a58aed091a141427d89389e2f0d846654f1592423c4e06a80f49d0b0f8474283e29e23098435c4f0f846214e46ed8471027a12ac2238baa9e1b14e437d84ab088e0e3a061ca6f16ca38f425584b10cda1b0c23d847d018538f65378b651c793c2e263849a9e1310cc09580669b2311fc6c84a018a661b244428883111a33a4660880d154e20fc1ac83571cba1bfc6e3856d027208c45004a9185b61bba085c4f309d204e40858a909e0f1bc437682dd168d3c1623989f29e0717e4780c1ad0b993bfe17f870e9dfb1c6c3498efb85fa1c3277ccca3152a3bde0a980ce9deb1c9c13086c09d273a4c27e4ef381623bac5888c2e9de3248400688309ddf0a0413a4eeb82c614442b84ee987ae2e62773c2d9125139ae04b809303b61b640eb4e1989f637862008cca9bb30cc470c4dab8332065c0ed400b801639aa574c00b15d1192600586489a3f002c68f4d578016355a57fc00b15fd29460058a509a43)) (q (ReplayFast.packedGroup 6 0x3212258c28104d1110630483b6886314f45ac43db893612841e0c4c9016d0ede26a819f855e1b820b3c2eb1ddd02562f685cc80b3110442c40578e521b9200fc01f12a2025436a894d0e2e1bc4773894d012a1b5400f89510e2e1bc416686ed0c6a162c02b8281032e016449287f1033e250202cc09500b2248404b809300ee0abc78d81e0812b007c4a88bcd1292007c4a881670bae2f1404a416782ce25320f2c2cd14d101d65568b1f00e9059e4a481671282007c4a88a790bee24b404b80990cfe1af431a8ba7128a15ec2c581e51762221458f8595177a165c1a58931144a126a0b3c01f12a22e9c4a2857b0b16079404c80931762221458f8167125a1bb431a84b082cf007c4a88ba71762221458f89450af6162c0f286ed0c6a16545de834b078224c202cc94d076e007c4a880591282059c518888b18122524426874507b624a40b2858b03ca1bc414282cd06260b94387852d062e08943e0826902ce21343e08e7110862d9402c894111ca0224455818505d209ac05280af12622cf449a8e8b18310f6e1db858b03ca2d7a1dbc1671462222c02c8941003e2544604871d1291059e0b3894c87530c4c18b8225049509c633c872118ad059e0b38059128215e400f89510b1607945d387190dda18d4138892d0bb616541a583c084e3007c4a887190b1607943768635174e25041388a2509a225242ec8a6a84e309c400f89510e32162c0f286ed0c6a25042bc8099012633341f189f112920d2c659859484e3162c0f2801f12a22e9c21887190dda18d44a085790132024c03c85d714d61654512834b07520f6a0b3c58b129a0794498801f12a2253402c89410af2059c4a485d9174e026404983b7125a09c4258ca6b0b2a28941a583e30c2232644924271803e09c44a843b79262007c4a8894d00b225042bc816712922ef4138c6351839059e00f8951174e21f42588635199a175c3068cc70b29025600f89510b16026404b86bf0cf22e3a03acd0f0919016604a893104e224b40b3801f12a20edc34480591292322c2fd89350b9611c414280c504f231a403a4059803e25441db8689012a09c449680d70b161b1c2fb8099012601642e58b39072a13741bb83e2876f025449880af04e224b400f89510b1625141db89490e8224942ff8bde876f162c04c809300b2322c2fd8935076e3cac1f14741812a24c4138892d0bce1d0442687c117511d060c5857b003e254404c80970b2e18d433f85f70d7510c61b083c0812b10c44a48271125a059c14280950da334e413c443184e224b42fd84d10132024c78b83e28783126c48084a085eb0b6437a4271803e25445e6801f12a2067c4a4867f0132025c35f85f9124a00dc153827102ce1b3c4458af11c9909c600f89510bca25240cfc71d0fe9059e00f89510332059c2eb867f0b99059e1428167125a066413885d50b9a0dec2fc85f5124a25240cd819f006e1b3c445888d0ff22c6c1e183c108ca0d3421882f501bd10c647280891156030405e89f685eb1b3c4418a09003e239404488ab02ca056c4fa80730e621f4c05e82f504ed0eee2bf81730b2d09c600f867f12a1059e00f89510332015203ac37b073612bc49a40558cfe2dea00fc58b012e024c02b8075129210c444288831642282400f85d70bce17642f28271124a25044968921052601546428931012a36ac13c40958176031454a893480ab007c138892100ea25242f2892d0bb225042f389250bae10c44418a090132025c049817d1836076c0cc8be3018a24d459c839b0cee28941f0401f929a162c1dd807512920254492818b02ce248414f8431110a2c8458f801f1252015c02a82d904da321405289310de6236c25044899a8e221204ac09512990c7633786fd045a352a04ac0751292059c490829f0862220c504801f1252162c04b809505b2122418e872706510c762c581e5003e24a418e86f089130b6404b80950126015c19182e504ea06640cb81d682cf007c49486d10ece24c406b8431111a20fc4418a09154e22145908b1f00ea2524472808911560a1c68c8741055224940c5826d016202ac244873d1bba1dbc3c580cb02ce39cc59389f48e8301d44a48287003e24a421888831412221459087408ecf24c423885390862220c5b28aa7110a23940448b3f0df61cf42bc857b1e1d1b4603a8949050e1b4421888831412221459080751292007c4948741812e0254049874102fa062c49281d7033209d413c82e501760c8c07682cd19f91d0604b8095012629a413682cd014a0c8c43a80ec8da31b4426489350a7201d44a4843111062d94269892d06fa121406b888d107e28244428b21003e24a4472808911560aa4492818b14d209b40898df301661d9c3b48a17033609d417882f31bdd1b4621888831412221459080751292007c49480f90b7e0a1c36882a9124a062c743826c8da3025c04a809301ea03dc05d8cfd186a09da218c075129232d44908bb104e301d44a4801f1252162c02b85e7124a0aa40cb8c1a80eb01d449886d5003e24a402a8271093a1ca4218465f84f21e740de4271803e24a439480751262131c49a86d104e224b400f89290dee2b9c49285e90cbe026404b85f50cee1afa368c27100ea24c400f89290b161b4464684d50e82250449a8539125a0e144908057032e250403b81b31a1639ac60b4c8d803e) (q (ReplayFast.packedGroup 6 0x2422748c5d50b9617cc0d74e8b8be6173273ac55b1ce93a1e556848c9ceb156449a4e718be22eaa735c505177d2f3e3438bce9a6b131469a4e65893e237c05b4c8d801a0e746464c4f8cfe313a731c4010c55393649e85d09c530e842ea4def95821bd26f5c2370d79377600688648d171a34345800a9b771a04341800a842f1afc35b821704c536ae1d0803295a7003400742a7854e00dc5694c8d991a130a6cac04309b203ca59bcb370ae51cbe62c80c5190a1cbc288850f13e206344224d8d88e21d426c2c4330e4a36141948325024a0ab4033821102360b2a6c2c433042e019c35682330c8207da45dc66b11750d4e02d83529abb17e477a48a788e2229c3644d578d661aa410f4d4f89fa13ec08083f900cd34e63948bea85270a4c14689549a4313443068ccc99a7198c669890485af0b5c16a80669a3f0b74687c2db00cd33f637886ed05ba2ba267dcccb1746339e16d8a6099971c646584cc7870a1d42661c20b19f508061038200997b32f44ba85e113a132f62ec85e712ed32ce4eb85e712f9007e00f8f089963007c7834ae9803e2ba2324c01f0c9132be00f8d1e9957007c6ab4aff803e2bfa528c01f14a1324600f8d209233007c48c400d803e0032646c01f19cd21fe00f887e94c3007c5304b51803e2d425d2c01f17491e3600f878c9747007c5d14b47803e2d1a5d0c01f17412e1600f8b849583007c5604b8b803e2e2a511c01f1445297e00f8a5e94c7007c5314041803e010201ec01f0079296600f8a5880cf007c033464d803e1932510c01f1441322e2388c7781361b32634c47508ee28ea506c5e1034628343654c5f84d209b42cc811308361d4a61ac5d9031a29ac10582689863007c49a800d0066173a02ac67f00aa172c1cc8078983715e42ec85948c5f19043174c17803e146428a8066982711e42978bb49823132424f4817803e205a602c01f0aaa155c40b4bff915628625f2c56d1c5a317a5f1c01f0c9a18b25efc4bb098613340674b23803e003441344478506068c2ee857903161664421884d14de28243d187c11a96170413a82791da206ec134826d088e04f4101830902261d6c5914bd78e0231fc6a54bcd8a2a13fa5e2c28d18292ede00f865118ce2bfa5d5c01f06de37ac2d285ab11be10cc10d80669753068c2f185c0974f0aac3948ec8971f114c1a3840287fb0ff40fb4b7b8d261c52500c5d90a0a11cc5004b3d82aa053427e4b3583e618b24a0c61112812c9e74087a5179122ce27884e9027622ca579c6850e152b9e12986bc952f15ec4f944218896108253cc4cb074d1ee61ab87b894b71cf444d87028fbf198c7114443954e1f7c37f86fb09d208c42218baa8f73176c3dc4a49884a1012512c0610a55002e00f800a942711d40c28a12941f2bb428084fb024210bc2954a0582ca3a745df49f1815e0a5c608495188e21d44362838b07121f3460a494d803e0034439494987be0f842148376928b00fc0f04941807e077a49ec243126b007c5db48af8bba22ba19ec6c3067915ae14d856a92630a2c732464b8c72192a293c01f023a019a291c52300c6149a496c4791a9d15ae2f4856a9253005c507430f85120c3a492c02b1d15248600b8d94920300a46c248e5853a3a42397c2850e5d236e4688d8c91570a5450248818ca6398a3f8c5dd11011f4e2c08c128f17198c37e45bf8d063c0a2d1c02b1ce90e9e22983a681f3007c006882c8133007c0068878812f007c00688ca80f3007c52d4077936627b46ed89c0803f01dc496801f127a180c03c4089832616b203cc94d01f201dc496801f127a0a043f8894901321b344428aad164216fc4988089099a24d43e9834b15b6140c03c801f127a05f42d18900812738a4136408981f20c1c3f882b512420a044a486cd110a2c8400f893d012e024c0578c8502fa16ac0f0834b0112249204cc01f127a01dc496809901261e2a3f8c94d003e32f449e478b87c60d8c66545bf8f1616fa3b3c1b303bd03e607c894c8b7f01dc496801f169624f207cc7671252026404b878b0e4e1b02044cb21155a239404488ab0922124c28785111b2a09b2069c5330ae101de4a6878b0fe20d2c00f893d197a252403b8951183a32c428185bf01a63a144984077803e24f465e894911b61b244418a0900ee24a407c86050bda24944a081e585d6068c77740f9803e24f465e894911b61e2c2d3817d03ca01dc494801f127a32f44a4829911b61b244428b210f161fc41d584a301f2136424a8901986209a20f2c5bf03ca1bca46dc01f127a32f44a4807712521e2c04c80970bae1aec3308caa90fb05745f24875966a3b3a03bc0770f161ca403b801f127a026404b8bfe80f31e2c2d340779292253443a878b129a007c49e8099012e01dc03c87270d7a1b042f68c770d2921d63f8834b050e21d43c58a9690eb140c2df80d30d9a24c444287f5955a2b6a3f8c7670fa7007c49e878b0b491e76444862c8ecf007c49e86010c0a25244928291003e24f430089490bda25042eb86cf110628243028925034609d43b38929129a1c9c602478b803e330c49e4767803e24f430089490bae17b44a086cf110628243028925034609d4172888b147a2c044a8878b0e1a1aa43b3478b8cc229242de47678132025c5e686bc8e831f345eb46e5806e2bcc64246d5815e0a1413544dd850a) (ReplayFast.packedGroup 6 0xffc7504fbf8532264a0ebc03d056a075a7dec3851c7a220a7ddc88b1f7328f45d44fb7856603b27dac9ad134e2ed44ca4ed7824e3b5a7d9c0af1ead3eb619283290552046a7d2cf57022a33027c3c0c7124929de53b86ca9efb18ac11f863081e73b6c07982a902dd3de622b87c29ecf29146fa4f499c6a185433b862a9e6b27044ef8bb513452e565538bc688a338d41ba842f09f50f2612c86bc860b1554163c55712990af64eb89a313be27a44e083850526292a15cc18b1e6d074e0e9860103a6183c0ca83c91e6a305c0e98b95058e386c1a2834308a20af4182825f05710af63078237057911461808fa50d6a295c228800c9e6b074c1e4842f0c1a0de25cac3c9085e08f40e942bd832a0ae211ec6010c1a0dd20e9cb95058e386c0e985a107920af451182db047a2e2c60f8304847b08f411b821e857b074c2f683c9085e2e541a28343058e386c1b48f350c0a0d8c17285d70a560404280852d057a3d6c17b86ff001a22742a78b0f17623df279ac3011f4a00342278deb8a02048429542c7868a18c47ae89ef058e14040aa8f868d6b0c042aa800c83a72e541a283c91e92305c6998b951e920d841e48c170a2e125424c851906860d14172834b0bae386c0e98f67187d0af63958deb0609074e17285d706020bec7ce8fa5001a05bc06a86b50d62113c59d85010c2a205416382bd043e05f40e980ef1ef23cd27a4cb95068a0f247d68a231a663eb41e48a23085e0de430885f71ec62e541a183450696386c5c582db1f4a175c18282e5047a08dc10f817d1e9227544f589e312f627743ef898e9e9320547a48ccf1ec13eb65ca83451f5a30fa7d8c45f00193eb65ca834506863d8c7d282e50bae3d9a7d2c301060600342aa868508bd2e561e4842f172a3d7e302861106e93ce629c89bc9c37055479c4dc19b8226e25cac3c9172a145c7d28c1705ca175c7d685a10bda386c16a825f043e07cc7ad8faf13c625ec7af89dc9f5f2ec47d3c88b147a3e127cbcf9713b5386e1e48b950a2e3eb42d08fa5182e1cac6f583050106040c0aa8fa71c3537ae04283d51bd53eb61e48b950a2e10bc1a583750bee3d0a7b9c1f31ee53e9e0f9862d0d460ae27d2cfa50c0a3e9a7d5c5511f3a29643854fa787923ba45ca83031f4a0dbc02182fb0a3205bc24c82b301ee3e9c28b89e905ca175c5d88fa991062824698c9c11a62259a7d3c551019e12f27d2c3c9172a145c217834b06ea3e8e2fb86111e853e860f98f9f8cf218b27cec55109752e561e48b950c062e627cdc15100153e6651182db19210ae616182b9043d3e5e50689789dd312547744f95852228325c2c72517093e4e4da8993140a25a27c8c9b308e227027c7c9af136a1e2c4d64f8d8e362e127c4ca4315b53e1e22e800c9ef3333c4eb48e79a86239c4c74deb848a37aa79cc083029a386e3e18500967b1c9468247098d9226c456d89be87930b942eb8f7907922cf41b487091f0e3e2a384c7091f152cf61e482e50bae2cf470d8f890c0e0d8c79c4f899c3605547bc83c91eba2cf417285d71f0218ac22e800d1f0f180479c4e1b879213ec3018f80967b3de459e87098e120b0c3164b3d86060bec7bc83c91eba16841728e5b09f601fc018803310f20fe47c08ed31c36182c07c8817104e24761468a0c87930f247c48b3d1f163de448e83d706c201fc4848564923b38d47c343c9967a3e2c7c68f7906961c242a8855513de18ac1e480791c6a3b4c07c882b0af22474306886e923b24744154f8d9eba3de27c5c2c509f93e267bc8aed1f0f18c416384fe923b00342eb8ccf0c22247279ac9d50b322c7c79a4f3990ca14b479c886e98ff31fc3c54a8993c626844ee897b137e25942c08663070a00dc5444a8b93d626944bf89e1138625a41c28f1b006e2a2a7bfc99f12f2276c4de8f7f12c53e164f289df1ae625f27c1c4c30976133c73b4f8188460d141b94f7f870a381a7bec9eb13c626844df89dd0f160e1463f87d291631ddc4584f7b9eee13ea7bcc2c51d253dde3e1834500fd0f261e48f7586860e92214c9e50cc6277a1eac3d5085211ba7b9c195043d3dc655386fe9edf27644f3857b1e8d3db61438281131d3dae4f686ff113a2c3c7b4c6cb13d136361c28d8c9ecf14b44f686ff113a2c3c36489e89ecb1c9c35e4f6387aa10a41bc4f6192ea27444e98f5f8f1631fc6b94f5d848a08f43164f5b92fe27ac14e897f13c228344f54f5993da279466989de9eaf2d4c3644f5581e603d409180b89ea716042de4f51935e16044d64f4b902a3d2c7a78ccf1be337c44f14f4f93a6198c4e84f4d9a861b4a7a5c6fd113a1d7458785990d9227527a4cccf13b13d1e4f5897f13b2062c6674f458346334a7a1c9d7122e252c4ef844712f93d064f6853913813cfe29c89b89e7b14e44dd4815902a274c2c089d09e7714e44df4f3996e61bfa79bc57b199d3cd63e288850d92259469889be9e6710a41b94f31947609d2797c0671e5b0fe448c414b82960352795c18b052a06f2097c5d9025e352a78dc29f0bbe1b3a78bc1a11e1f199c2de4f0984c217e40ef4f0786ae2c7c5568bf5142729b46f2849314261232749ce930f8613fa781c4a1014a34b6696826a9dcf3a4c27f87c309413b2635e86b70466083430282629d3b2b6c2468473136d01761d184c300ba12ea25bc3a1096e)))) (q (q (ReplayFast.packedGroup 6 0xc9c0a586010c1e145c8064b0f8af22d6a573c67913dd0c9e0e9832701ee3732384c5810b810c9e0a5849501ee10bc19387091ca612ea545c1c9178d2a260f78fb08e130c9c0a58c17092a03dc1b7860506d21c246998fba949b00cc01784c08e130e9c25d43278296145c60b85d7064e0d8455186a3868a34ca1eacf770a01003e0f9800e864f0c9c0a58517085e0d2c7af8f42879307cc0ca83c8864f052c24a81d30bae18141b483271f76003e31884f905963f44007853910c90f2612f82d7043d0c9e1b48605182e12540f98fba857b0b5c16541cf83ee1ab207bc14b01721804217860d06f2145c80740b983a6052c27b82bd14463a1405c901101870b6c52640b98186052c15e851d039e1c24742842f0171030e0a582bd14463a142aa85570e320f54006868715cd02e6296834b0bae02e41bc85f70c2220547a38b8b1f9a3d84489894713ba111c4bd40b98a5a0d2c2eb83630c0a17b45c584d9184a010c05c82b301ee2a2c4738a890392030c4de42bd829610bc0e7834b057a3e8c1bc42bd857a1c242eb86050bda1544296832713c627ac4ee8f4512f50c9e5d8888b147a3e144f642bd8296073c281834b0bae3f220e7c1d3029613dc60b842f0a2e12547428709068614b42eb81cf1f3a40440f782cb05ae3aac3958fd6839f074c0a584f7182e145c74283690932146424a83610e120d2c2eb88ed064e155418283d50d0e0f2412981ef184a091c1658199059a1a8c2fc81cd039e03dc15e46a380863f6407788e70d4627a2193ce8503a6052c476842f0a2e126424a836106d21c241a1852d0bae27b4587808102922a8c2fc832705ae3fdc4f443278bae010c30a81af01de175415b86610d3e0c9c7f289e8961f15940a585171d0a0d841b487090bae3fe42fc90048e133a140a584f50696175c4f78a151d423df43309011001a404c2ab852d0a0607cc51189ed0df622745e18b0f0e113f267e489e8a0273a140a58a151dd307cc60b4e858296140c1a585d71dd2404c28b887b10de2424742800ea0273ba403e83051fe53eee2eb836f0bda20b4420886f1212209c41b85811f76003a808c54f0aa60032805c56b12cd2fa612c83288297052c5f4900aa01f17d4307900d86963d0a805c14b069617d430786011e8536364cd89ab137236344e8423d8df6198c5e3414b847a0d140a584faa00315ec4f24fd78686153c2a983d51fae00327e7c32904b20032529c18b12dd052e11e834509fe0b040a54251a002267a0a5c6f3029507263658883154e360437f86631efd052e11e834509fe040415c900b0aa238142aa800d07aa09441a181d30696175c1e48687184a07242fb85f90baa066411d814b14a6136402180b901de239c4f486a313c9294e2fc8ae5068a13fc080836500ce0b041af46a38d92220c5048fdb13722f4c4af435f832a355a0e4c2510a5a0d2c2eb881503923f3c0be86a306be27a44e089b30d9211c44418b651e691a8e529806683930944343836106ca18540e4806684a30d9c03381ef0b421a8a127c1ef04a1072612782c10391402e11e834505723ff42fc85ed0bae4012804c2eb131d401e5b58988a00b0d2c4f489d720073f6c4f24ffd8bae3ff44f65001935e276c4de8fff88e22ed27fec52d1ff727a47f4c2871fd107260f781c9043d3fe62eb854f15453fde4f68ff59a861b2c4418ff1954e3f865b589909faf1a0c35e82350ba93dae0d78fd69ecf113c22e86bc9d5727b44f48f6d0d963dac6c088831efe198c5538bc796d62632529c1ef0d47094c160821e857338147558f7d001908f611e8f7b057208f46ce8a5287af1c7466b42b98de621ca11ec2b90c02183471a882b0c1e209c2fa882d0696062c6fa8843154e01fc03e84510a5a381411e806500c60f5a15cc6a30a5a3f842eb82b91ebe018c03284231c0a21bc03e807f050e1b2c4418aa707af3f2c7978bc71bb90ae615c8ff10c2a0f5c3518fe103a6175c1a58ff30cf23d9c390870c9fe7242447c4ff19fc23fc46fe88729fe31a8c7f085d71fe214b47e8c2bf10de21941438fd10c593fc633c80108d4713ec2118f5f1fe23f846a781f3149e18b40ca86a29ecf21bc415882d104e3d340c58f669fe33f846a781f30c5a168452786a38d46087a7f7c90b13160a64177875b11b61ebc0b183a89f9b3d344428b1f102a3f947e6859903163fb64bb866312f13fae2388d6a87931a1c39083c89fd310a46c04fe785d626327f2cd431b013f8615c85d71ef614b4437882d10820a1c7f088651fc7198c6c04fe1999621ca15cc2b90bda3d262fb85f91e913f7e16d86f285930b243184fdd853a360215cc5d70bda17e415c4fdb9fa63cda7ecc9e313a625e40c58a6885730d2c15c4fd788b211742ea4fd5929e246c4ec844712fd0ae6437882b104e0ae442041c98392091a7e9c18b12f93dfe175898a8187250c487899f13b623544b1897901863dfa7b0c98905d63d827e8c6611b012a8e4f489ed13be27044f289a30d9216045514fcd93aa25d44c48f4f1f993f3e4eb8ccf13d11f7e4d6896f13061f7c4d74fcd854636027e5c6791e5d3f264d98e8513813f1e4f589e713c225fc4d289c30b023eee14883851f761b3a551c66315462d6a7e2c6630b022fba79dcf3b13d5374e6e989b49f871e443af4fc1816a1272755c3ff1d550946128821e9d43) (ReplayFast.packedGroup 6 0xa744e8818b1ac92c5e28b84a10de6029458b4d6593161b2c4418aa7110a2c8458f88d1121624fc75f86691c3e1bfc1778d651e7302c416882669c3f19a433586cb110a2c8429f8e1e9d7f262c3658883154e22145908d810dfa0504176853d1c3f308446d43319c322e2c07285d71e9a222c51e890511062a9c3c586631fca1f4c578888510ba2c7c6a1881509c63d8419882eb12d50cc6325822d088a392c472818b0661386607289df13ae25f4214829d034604ba198c5a30b3218dc3d387ff06623a041f88a549bd702ec06f4d6787ca187a1bcc85f113d03961bc865101c933662c185ba9517130c1e784bc93fb04842804273870a09cc66c46538342387a2cfc59f064d18a645d8bc8849f13fc3148401057a0b94127437981ca175c31f86050ca62d4435486ab06f23ff416b810109fa27f41728125065a09fc7ad8fa71ed127f6192832902d60ada382d00913d5072660b84fc83630e145da85c108e23a120a7c00f0b5a072430281930c0a222430180e5042606c44fe8aed03a63734545814f0e0a091c4a64aed85ca0c041818aec93fb37ac4fe4aed81f2205c7ca8b229517175c0e98dcd029e14b47b3855119ae1c3407c881716460034569866105221b3c7de88369133155457941c981ca003c2d681c9113124464d183851381072630281c905ca1c1c1808303049e240600683fb858a0fec2804899801e16b430281930c0a03941098a2503920b941808303049e003434283fb0d7a11346b341c983a613dc6e640e5801e03940e485ad0d62181434f879c8d633e6437646ad90823f8c41641c9839227844f385810bae03945c589eb0c0a003c2d68f4d11062d944458a3d0c0626947df897f13c2064c10c86f31922140c28b86b10d3e21944da8dc90d5a244448046ad90ca22643564901865e23844a7843707f6117c1bd839d0b82270c6e989010a762ed20e4c0e5171618142eb81c913ba278c4bd898f1c8221e60d18e191ae50dde5538f711e7a1e2c79c41c98c0a039400785ad1716350c2eb819304321bcc1bb852d09ee074c17281c91f2d0dde00780e50b5a2e2c30186050bae064c10c86f31922140c28b86b10d3e3d34442888b110622345568a3d154e20fc1bb8841106e20b43ea88a5104e21e443d87d3120a1e2c1778dc715d90dde7a68883154e222c51e85031a8605f41bb86ad05ca3e3c7a6888314122a9c4428b21155a350c54586fd160a3e5c6f28c850cc624fc4858f3d094622dc6a946ad8326084c44481d302061ab21bbc3fb08be0dec1ce837713b63cf40e443778fa63f9c1bb4ebd87260d22755c4fd09f604041fa80668d5b06c4123800c81cb003c30280e50d5a2a8c75a8ddd02063aac44cc2e51eb51ab60728eb51546181400786ad1132205c08181551d5716b40e9c88903a6064a44cc6ad01ca181400785d71132285431686610a5a3f7441346ad81ca181400786ad0b5a222450a886e923b2a8c75a881702061404200886e8d5b039475a8aa30c06181400785d71d561b242d6888b147a222450a862d0c6219843d682e507f2222475e810309fa2474356852a9d7b03e45698827106e0e140d185c29d6b19f40434eab8c06181400785d70d92220c5538eab154616b4444862d0cc219f475a82e50df93ad6444891d02062fa2755c6030c0a003c2d68aa3111218b431886610cfa0fe437e82e517d2040c27e82cb057a0b8a750c3a709852fa6006800b1d7d2a8e1ff867b0c55039607289ec8ff70bdc5f440e581ca14b42eb8ffa81cb180c30285d701ca1fec7e389e112fe279c2c089eb0d92222c51e8f171106282444289a5090a138c2518ba907060dfc4f0897f034627ac148891b129e3d6c13c8823027a028c7e147fb8c061fec2eb8aa28ff7180c07284a3090a18142eb84e31d42244c4a389dd12f626844f185810506068c6b98cd310a2215c42c853d0a7e1cf43fd87cd04f209d405182f10ebe1dc43c880cb066a3ad2750c6050bae3eba48ec4fd0596086460b40e58c0618142eb80e51f8e277c48e86c911062d9475089bd0a720942750c6c911062a9c3318c0b13812bb66f2837f12010f566b9884081cb0f543018605001e2bb427d84fd074e0b1452784bb0986138407280e71d7937ae1fd807e99530fec0064aed811228960328a24923b26c44d089e3137e3cec7e243d58c0a0de62eb89ed13d23e9c7a6437786ee25e448e898c86ef2dcc3c5435f93be25f44f4891d1321093e416886f1f2a209a0e9c219059503de4ee87d313c5003e19385f503a603dc6e6800e829700340818500801f052c0078517064e10bc1af85f706f1003e0a5842f06be394c07b81d30bae0ddc24a8c170976093c1a284f9001e0f52127c37701ee14040818327029610bc1af8e53092a12ec0e98c170a060d2c2eb8f490bee17e44f68451032a2bb416b825f049e0034340845f08c21ac4194815913d21b24654888c95db27a43648883154e400c2d0cf3f200d0dde6f5835f8bda0c9e19385a115da052c217837701ee3a84280810314460b6c1bc8f631ca618441af86ee9513244c4a389dd12f6111c4ea435f8d3e2a241af4ea1864e16846f5c0f7141d355e0218fb68b43168419380f7029610bc3018f8106e60d0c28081210206019c6f582db19221ac434f8a891aad37ae193814b085e180c7c080f71bd53a160d1896e864f)) (q (ReplayFast.packedGroup 6 0x323c16d825d03e615cc43d407593d201d4477874e90a73d3c429474f8bae3fa203ac0e500ea23e45ba85d713ba27542bc889d18fa1d74193874f10dd2dd647c807511de1bec33083c910de19145d28401182e3a2247cc0e513ae175c364807513be15e44428b1f064e222c51e88730e9f10043a781010a3213fa433c091011624cc1c283c280eb01d44f4478986fe1e2203ac0e500a2277c4eb86170c2206d42eb857911ba245c4a589a3136623e41ab8c39031a061403a841d0c76218c4348d9310cd23be47789e894270d5c58f8aad14252dce249848d01622fe2477c0e513ae23bc072881500a218442eb84e31296277c4f289a308521b240fdc8851116220c58f885d147a2a9c48287d30f1608b422285a306fe1e9c3ff8bdb1d0218e40fd859691f32dd447c48679f4a1d5a3f8c35713051d3e20083490e9e246203ac8dd122e277c4d189b30af20d5c61c86c919820614442888b08ee11d439a8d93155a01d43fc88670e92124c31d80af0fe12cd601c83c491df14b407280510c22175c47786350c8a2cbc3648885163e2a264eb88f993be268c4d98357183523be29688d7993e21ca405c1010a011fc601c8417078915ce10f817d187220da028c57300a2196451186a9196110d6775856d143210ec198c809034101462b98b8b01ca01444ee833113c6198c4ea843512f50cc62b9800f01ca185413383310a2e1bcc25081271a1d0cc62b98b8b00a2039430a8331075625ec72089d50316263c4d889dd128e23643828a890346388c77783590cda1f143e58b21107e09b4455848b17c915ce02889e8886b388c4c743c99cc621ba198c00f1e76093c43741a193ea11a40ae857280a3039430a833100a210d40d085171015068607281a113ad093e2008ebc8343039430a833100a2068428b8641001e1bcc24d84a109a63bb20d0c0e50c2a0cc4028843503420f243228ba5182e175c7fa8101049d0f262eb80e50c2a0cc402881a1001e2ec47fa8883154e1bec330843511ae0f247138d4f0c56100447c41a181ca18541988051086a14b40d08f3d098a1fc43228c170392149c24e47f181ca185419880510fe210d447747f18342175c4bb820511062a9c7bf87f0886b190c1fc846d06d6145421a41a18662014429681a10c8a2cbe60b8d4e834325f42eb8b730bae068410248ef85ae14b446b8d4f04be3dca46bc3c9182d22d6046808f062906864458af101ca175c72585d7111628f40d085791e8e220c072861507561fc437c81410b7611143af8a7f094a1cea3f8c33100a214b437e86610152396c43940a9966a305a028c5d700a202a44ef86c911062a9c37f8b8b1efd06267bf86fe8153014407283310c2a175c05481890d92220c55387f09017347c32086f28fe32e2c80341898c82003c13383ab0bae06244b786c9110a220c4468b1f154e20fc49188ef116a15e437d8b590cde2cbc281850f0a22202c0fc806705ba1bca0c4c641001e175c0c48d4b1846235a0c4c26707561b24441888d154e20fc6ad85790df619bc36488851116223458f8b21147a20fc7a3818884cf19041fc846d0a3610d20c4cb59153a15e43208b2f0a06143c288880b0fe206241058df50916099c3938dee84cf350c1334b2f8ae215b474f875b100e11a41ac84170b2902a607289d712fa01442eb80a9165e356a054c9b3053a02a25d7c80708d102a62bc80510662175c3658d810cc2322c0548885163e27042a78553129a32640fa8bae8153175c0288d810cc20cc405480631e5902a62eb80e500a202a44c885790d96220c4428b1f111628f47a38d810cde19b455386ff111a20fc59083310c2e3f4c64c8df50c6a106c1e48e591a9e04cc67b40a980a20cc42eb88d7111a20fc6ad89b30152235a6b2cc8b130902a64458a3d0af23d1c4428b1f153a185c6b2405181ca0cc430a852d1da202a40288a0d8c82323c0f98a151059014629680510c82323c0f98a15104d01462eb82910d9601445068d4b9716260a506c2eb1419243e446883f110a2c7c0b28f290aee104c60d405191162bc42eb8e4b0bae222c51e85791e8e221458f8a9d15e2243c0268051031237d41a8853d0a7e36f40c040a98152277a102c29d0d9502a64be85d70d923b4407286150522175c4458885163e2bc41d5894b136602a43f88189040a3a8a487c5d7075602a64458a3d034215e47a38885163e2a7455685390a7a14fc054890f0ebd06860d0866f1a953d6e4d983591f923d2620e85949e8f00ac01485c09c970a747254ed18a5a039419889d71c33190464781f3142a20aa647ca231a9d2c5e1fc8434921f29fc0ce480b80a6286440589f508d23a7c2ba43278bae0d2c6478326815314fc054419d800e06741c685c0894b1114252833b07190cc607288150bae38641988943121e23544e989db12f223940c5829d0c6a1b2c0078885163e2c842cc8b17083626bc6b2898d0e4e3afc0fc8a2305e93afe14e863b10d21d5c058826c9acb062c14e86cb110a2c7c2cc88e50836222c51e8af11da2223c3a28b211aca19b472c82ef198618ec4348c210ead396614e875b10c630d431d4e1f85a20c4a6b2c18b053a1b2c4428b1f0b320d444458a3d1642239471b88ab18be3964136433181ca386440a85d7066225dc4e888e503160a7431a86390c6e1b2c007888516422c5c4d68b8b12ee) (q (ReplayFast.packedGroup 6 0x35f41048bc90ea61d340c28d931eae02ac0578eb6836f0f045c5801b01ca27ac0d083c10c2a0eac4bf852d13b227842bc891b129e175c4c982a30d9622144458883111a223c58f8a3d16ca2c6c41f8745064e0f24242851709420ddc713849b014a0b344e184d312d2059415288911c0615d407080db027a08940dc81b70b3216f46ec843f0fca0d6a1e4c01b132603944f5897f0546175c36583c91369111604f80b2886b199452041a183422e2c1e043db8e4e1bd4196816b168d0f264ec897f031627842bc8075110906860d083c105b6288c527437787b61bc20d0c3c10036264c4f589e101ca0ddc1e48fbf03422e8c1edc6a90de506862eb89d913ce27ac3658885163e192c5908579123623844a789b517ea06842888bc907b618444d28357187206146c98f57015613ec50b83e50f110f6e4ec897f19a23dba0d0c9eb13ce175c3658885163e27645fa864b111a20fc4458a3d15e22c845568579123623844a78f071bca06821e4c01b13ce264c07289d913c215e44f5891b11c2253c2eb85030a2e288c4da81f90d922214445888d163e2c845788a3d107e2fd47df8dc91e0e06864d2861112fe3dbc0c58f1706a20f2479c819d8af22f2450c81810fda285c40481a10a7606721e4c6650b76111421a43778c820dda1e0c01b13d90dde64f886485bf05546d6422d8af2062c1418d7300ea2142114cab5193107fe28b8ba3023f3c843768b470f1a047c77341fb8cb20b7c37a40f785ae0bdc1944075963e2c846cb873c80a33c6c0578b0b1109006e07285d700a2184403a83c9102a006c4ee89a113c6198c07b81fb0a5a33ac44e8c7d16b626fc28b8cb10d52003c379849b09420b741e041fb80ea03dc28b801b14a21aa428b86f305b63aac43740f78792006c4f189dd0cc6014430889a101ca275440a85d709c626c41ab81fb0a5a33ac669884f113a226c3ae8bc318fa21745fa8a6d103603dc0b9863906fe251c48988d916e614445e487a50ffa24720fdc5d701ca014430880750792006c0fd89a113aa26c41ab89e313ba198c4a3891311b220540ff8ceb19a6227444d875d178621745fa8a6d103605cc31c84fb16e60f942888b270c4907fe4d889a103f627541ab89e313ba198c4a3891311b2205429e853f09fa13ec1f2822d0f163d2c44e889b031a31f442e81ff120a18946cc822913e908b617287050e4e0b641308fac83f726c44f189a113aa27744a3891311b2140c51181f903f607fe40a878b113a226c3ae852683f72e2c382401b81ca0f2403a80510bae006c29688530a5a18440da85d703f6145c5d08cb10d52003c37982cd1a3e10243648885110622344478b1f154e20fc3a28d5b03fe276c4c5864b0dfe1bec17686691fdd07fe3648883154e33ac4c682991e0507ee40a86c90a5a2214441888d163e2a9c41f81ff03f624fc48588d113b60f6c4d641fb8a5a220c55381ff111a20fc4458a3d110a2c7c6758a9d1e8e250c4d781fb187107fe4ce8ceb133d006e1e4807500a2184407285d70d42006c2eb86c913a6266c7a789d11276205427188851116220c42e8a3d154e24143e98ceb0f1608b4222837f0b461e9c3ff84fb17b60f9474081ff0c3d006e2eb80e500a2184403a83c90d4220540da801b133a276c1bb84a51742262c52886a90de60b6c14c8eab0d591296468890b127e26b436488851106223458f8aa7107e0f6e5fa8bbd0df61bfc31a86390cc219ac3348a130a22236c74f82ef0aea262c2308a3486ef26742eb837709fa13ec0808e3507b63cf21bbc8d1121624fc4d6835718721b24442888b163e1fe45fa8bbd0c72061450985110ace36645e483c50e96364c7d98038803701d42eb80e500a218441e486a10036294435486f305b61b247558883154e33ac42041fb977a08246be863b142621a42888756803701d42eb80e500a218441e486a1102a138c00d84fd09f6040471a849b094202dc36484c91116220c47c83770ff228f437c8867161e07ec4de401b8c2206d42eb84e3094a1b2444587f90036198c0fd892f06ae398200dc885163e2a744a189af18722ef4104801b0a22143c6c744a5917a23dc4cf86630d922214445888309f62c7c42e8a3d07ca187c31c8aa709491a860da84e30a06288c28b81f90d92220c553888b147a221442e88150d4224ec4e88f4f1336274c37e8f530b7633ac29e822d06fe168c3d387ff123b3a045ed46a1911a20fc4418aa7111628f44428b1f0d422a747a3801b1ab633ac4cf89af1afa284a350cb1f127e242c468899d13b626b4293cbf51425006e4428b1f111628f44418aa7153a3d1c252801b135e24bc293401b911628f47a38885163e2a743fc83571cc2006a293c66303f5006e55683570926284c057801b08ce1d2c59a44a59256267c4ca878b0fa6241429c853d0a7e2fd411687650eb62f243f9838d094a0d447d243c980ea149c48e8641001e15cc5f28b170d420f225f2c6410ae6283668f86f2923b149c48e80748a4f01d45068526946b09847b24a0d941a28d434f8f20946b190451a4b759a3e1bd2506c6410ae7288c27a8d328a4f01d402880e51c32283430885270ae5006e58f873d0036166248ec6411239149e320800f0a2e13f427d86f309420fe416d852691f314e44cb48ef893612842648dfe8ae715e42b9474f883618ea2b9c641193e) (ReplayFast.packedGroup 6 0x11f45fd471f8e3e1b721e9c729174e09841e986c0949f18fc2d285a71f02382a51ac2af0db9284e157889293ff0dec23083d893fb0a6c765494385020a144aa491b933a135c4b0414d89962fa40a681511d421402485c57906ae224247cc5dd0459235e219842b0d8123562f1897491a33d0479a48af94e212c2454cb2d1b7d224672a848c90df26944bf8dd31d3521a627e84fb074e3e0a054c0a912cd219e1ab89a490a70e14540484f933e198c4d248099e9e27623fec9af0cc626d23f2ca43185d1c4628b8a50836f196c0db437781620dda358cdb1137d1a5e4c18c8512a9167e22b8404879310647a442518b06161439889251bee12aa0d8c14702a203d20a7c2fd05fe2532054c9b31782270200dc01b0152053c35889e8829f02a430286030036175c35887fd0a5a15542ab85510b3e1b244458883147a2d941e487e504a2053c34b8cd5001a2b4c07c81b1106d0f263018711001a0f222cfc01b0aa21ac4301859f029e19545a88c1711be3b9425047e580361f94358c6510d611ff6054801b0fca053c34b870a8fcb1aa40a746b18e321ac23e9c65516a204040e441b18b0206c2054c01b094a02a2388ceb50d52335a356c3ff033a27f44ff40a9815227a221fc719087d06765d28aa28153006c2eb80a9033a1c841e086ad0e2227444d589b913a611c4364872d90462212388c19d1716067400d86ad0bae1c84364888316ca28244458a3d110a0f0405489e513821c444ef897d052222ba388c9c105f61c842eb861110ee277c4d18fff1a3a2fb2356c19d00360bec356872103fe02a440a85d713be25f4364888b147a1c442aa855719ae2532388c72d0e211e3639087898d0e3bea356c6ad0036067439081ff0782175c30886c9111628f417d89df1346270439f8bec8e970df452046ad8152006c0ce872103fe27922b3c93f10ce24aa1a0c00d105508be2818cca833b0d0411786110e960eac2b3801b078202a440a85d70d5a06744eb474b894a006a0cecf4d111a20fc4418b65111628f4578888516422c7c6a18fdb11ba245c4a589df132226cc4e0897d1eb60d44238864b1e2e314454280ab091602c40ce46ad8bae3d344428b21155a0f0440a89d3128623544d78979137a27940c5847111ca332c6a48a2303f23afa117c01b045e12966658a230cb20b6c60f422f8bae159c364888316ca222c51e8885163e006c1a083c1015220544f2822f13810f062a883c10949159e00d85d70d5a18447a688831412222c51e88850682159c0ff87888d5b175c00d834103fe159c054881513ca275c4c882990d591a86350899a8683006c1a085510a5a1c6405488150bae3154442888b110628f4504878d0c22350c3a587d28f1b223441f88150bae356c4f2888316ca28244458a3d11ba277c4c889a313823cd471f83850e660df423e8665147617021a0c01b0e321a7c1a086110bae1e3451b8ce115da0e5c5ef47d393a225d445489b88e97350c3a5478d9e9a220c504888b147a22143c4cd4313ae1d2e4ef89c1115e25f21a0c34100361a7c38c80a9102a175c7b689e50e963e2c670474b93ae1ab63a586ca8683006c38c80a90bae140c1a08c55110a20544eb89e5163e237448b894b1366268c54486391e0d0d0634f801b0152305c0fc86ad06823152293c9891372149c4af474d9322270429389668683220c504834111151d2e4418a09111628f444288dd1296277c4c889a313822c3c1c287330cca17041f4c73d08f611f451d43418e3220546e68f6d05ca0c0418189e513ae237448b894b13be26444d1894d13820e1463d84370e663bbc0d48c150eb60d3423d834107d22f22356c01b146e338417283010bae3db436588831412006c13b80bb0986323401943c187822a2c44c8dcd0d0e3e6a350c9d113563ffc4dc45738cc21a1c07c800d15a620dc587882a894b15441e088991b9a1a1c2528be88acf15441e088991b9a1a1c2528fab098a2fa2252c55102a205342528500845f277c4d98471150a275c5fa894b122e23744d18a891e6a0e145ad83570c7214ec2e0822f1f4a286a293c1651d9912965458ea086570aa419540a9803602a43548cd70cf21904182870a84cf01f44a640a984ce006c05481ff0a4e18442b38679182e1454252825d0d7902a600d871904ce19e40548567857221ca252c43f0aaa11ba21fc6790e150ae620082b884cf099c308801b0cf2129438c843f0e2215cc60e443f8e3219e42eb83010d92220c5b2843e894b099c308801b0cf2175c25286c911062d943868679060210fa252c679094a18b40fa83051b99129638388d684cf129430a800f0036149c38c826714462dd2293c4a500363f2c080801b0cf2149c2aa85570c5a07d44a64527803637345758aec894b3e8400d443f86060f0438588990a5a1ad41e4cad301f221ec7ff88368783154438542a5801a21ea0dcc2a503710dde0558928837306e437643278fba1e2a127c579049d0a96326851d14421bc2127ca6b12521652112c24f149906e628d8d1f0ddd06de28d86ec834315e4615411f8c9a1bca072c28704ed006e1e08b8b00360f044f580e50a2e0ddc166811f0d52003c7df8f02823f145c08f40e58036264c0db8611134a06d40d0852d01ca27644f0857913d6246c470894f0bae26d41ab8c390d922214445888d163e1fe441f8bbd1dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e620adc0bf0c1e337c66e8c7b19022a2405f8cdd0c1e337c63d889d113622844518bc318fa20fc3a2815b10d214b41d7cd5b134627944c889b30ef22c3c45882eb0b0236f44b381651dde37b46da88ad1475056e2148503007a056c29f853d1a86260c45c8927130225544c68bbf0b0202bc63485bd0b8a0ebc2494d439a1a2c3c17583150492077c697c19917cd056e6ad85710ada34344c188b9130225544c68465177e056c2c080af18d2124c1d685c49a1b05944b34c7b847a14b454480bf10d228941718c7b098629e401985010686040467acb510b49337666e860f19be00f472d863f1f023ad431581b30d4e077a66fc2af0fed33665d68982992327944ef887912f931ee73b80cf010205446774c0b9cee29262808a4909f92fbe6f584c2975b0a0413b4b858b4a1bcc1b38d1e95eb06442d34a4f897612f41a386139cee14021e9c4cb0c261b6a05fc3d3017e2e2c4e048d19caa2efa1e9c0bf17161ca452780bf1716277c05f8b8b13660f4c05f8b8b08e21ca44eb88dd1e8215e457a88c7134623441ab85db10423d0c5f78b1f04c2183c3308cf50b292bd64a589670e5f11c4621882110522c843be872e87a702fc5c2872907a6293e63d8e8887a702fc5c283d315ea293c4d689af12de26d47428aeb050614e444e8d6b0f8e31f42538b1496cf0ab426d4af59a5e02fa527c47113be3d044f285810fc21f8c4688c431a190f4e3008b851546396c31f83d3149e0d8c43943d38e52180413083d31aea1b0242cc2ad112506de4f68429036d0b1e2388b66836f277c4c889d713da388c4be4187870a2ea205fc0bf13822a246a540eb83da36a205fcd4b017e2a244ef40bf9a9602fc54480eb0cc20f5c38e8a5711320b1a075cd4b017e2a2433089ed085218fc5518eb50c56350c4a640bf9b62227405f8c0b13260f5c38e88991b2e382c04c40bf9a96061c0db80bf1c322bd47358281070a06dc238897d061e068c4b385c310ae21643008ccd07ae1c743f187cd11321b747ff8275129a039c075852d05ca337a57acd4b030e06dc05f89a30c0e1c7460a877785621b720c3cd4b1b62227464840bf9a9636c444e80bf07561ddc3048e4109b6333205fc0bf1c32352c57a8187175a38fa57ac0bf1b62227470c8af51d1a2eb60b28297015e11c40628ecd1bde1dd45048b65175a12ba57acd4b1b62227457a4bad8b662eb205fcd4b0c1236c444e80bf0756336426d8ccd1923302c6484cd99c821dda10ac21519611dde544877699232a244f640bf9a9638646d8889d017e061c57acc9119b11dde4f68f411929061e0db8a13134502fe0da84711a9e3a34057829702ca2bd4409881d14de2d943be87c1030e39243bb89f101c202fc01d8749142e16142de817319092bd67468af506962a2472d89ed15d62792746cc9112d1353e0db8d4e9d132264731ce59129936c66a58db115122642725c1a31601336650989a4830f0e2466c40258e922f240128187038136c67318db11c32352c0db8e4b1cd7175c4be871d0bc61b744d18c15056138fe1eb871d113239647784db19c3238fc5e184711a962bdc5448b690f8e36c272dc6011c1d38fe6a581b71cb631f471f8601182a293c4d18bed13c938fe6a58e19036e38fa72dce5b1cc7352c70c8a8917862bdc5b487c708e236c64a589ed1e8212ac1c583891b61396e70c8d4b036e392a72cc5571caf0c0c3874e4b9c7e390638e8c389c7f1de44b380af052e1d3270cce191a95324629c8c94852b25bc14a8e85160106de38b8c91036e347a70cca891365382e2ab870e82c305842b84def93e2395c6d94db185d60a0459a4dad8102155c6c2807a9b2f0c041818098833f135c309819e9b0b10040a5468f8d1e07d403e84010c65352e6a58d658e4632c428d851d1a3e2d1c3774d4b9a9e275c4ef85791a9627b26b0c37704d1353e1eb871d11320b1c38e83d70e1e202e181894c833b0ffc405819c9a9727044ef89b31322237448b894b1e820bac14089509a87100403d4d1d81923e1a687c0c9018e27da0eec1e103ba08d40d94d0d918e259a67bc4d712bd33d631a86b899a70ab436e4cd18e520aac1308d3d0aca055468645d38d7e174c35c48c7855a135c4634c8f978225a2646cc4312d131ee17e8c558e3a1a1c3864c51801a20da61cc2af19b9308e14084b104d606146b04a898e4618045444a358e46183c51a4c158c1a135c6664bfb9bca093a5fcc47b07121d422dbc2790b6e12ba5f4c85f0f292d262368b4897cb02c4288848e97bf02c424742518d8609425dbc5851d1909ce2ef827281e700fc07942a78bd60a9a375c6eb18912dd63018bb6966b09dc06480c71e6106062ee81808d5f0a5c357472f850a1cba079c4d301e52ca614b8b28867b00ac19e46e585361b9243cc29510f11bae3758d84825b068c0964b2d8a223bca356c5550d592126282884880ab17dc02a46b582aa1ad2593c4731cd52c5e2ec86ce961f0c1c4a141fb8e4e07ea1fec08507f9116e206845a803f087400f494585522512585c6470b4d2bb60ae8570950b16042ec8d49186a2a145e4875b0ccf199c0d48f5295d714e46754aa38c7e2a8a55acd65131d29e625e8a790985085628d851d14462d1c3778215153b1b0469d846e951306dc3288afe950333d44d34a71947e170a0a6c70b0e1e2264343814c94a3) (ReplayFast.packedGroup 6 0x19fc6688c310e321c1c1bc84a1014a16fc69cc9e9050e275c69c8d438bca179c4b64d39976222145908cef9fa609b21bccc170a2a13dc0f7825308de0de41654a5f8aae155411f85ab19de20b40c98c9114be33ce0d68e8a99e30b3c39c4cef8aaa155c512414b8d22052a672c5550aae3dd44164cdd835a173a66ac1630625334666a8c3094370da450d4cc58e3a357a64fc67f14ad324e28184a082e30c0c0818170992315542ab800c91331c7444c4c8f801a00b2613c16f0246049424e48999132309a63dc4d51d49309e0ff8cd71cc52e0677682ca96f73b5c05b4b6780b20e143618be080b30e140d1828f018a01645d44acf8bea2b3a346c68d1e0128961d2882c86e7207c6bb819300ca0dca319c68d0c651c5e05f819d16ce155c1818e59198a33c438b825982060c0c2ab808109fa09645128cee96cf067405f85f50e3a0f5c44c8acf8cfe30c2544c69319e601f253cc30116f51a46348839f0b950de600f86ba85c71f1c5d6423986f218920cec0bf05c608e4040819d0aa617d4668807b0e5217d40d785d1072a2cac427cb670db908e605f85f504720672171c0bf033a17d46b2852d05c619dc2e68199109e27b24fcc2eb1321213e4fc8fe085c702fc2fa8d65033a213c0408a1b14f20d1c7028a2505c607dc7474a79817e06746b285f50a5a172c2e88661033227b437d89f9913a1f1c480c1671321213e2fa823984721a6622c845d0b9508e62b28dab105908d611c82350b9919164da8c8f138517260f986450c5916862e486ba84b30b8c27e419d817e17d44278d6504b202fc2fa807905f20544081819d05ca386c28084fd0a0601ec1a385cb171a1744568866113661a644f686fd1382168444e847120021e5a34cc5f50b5616940e286990db9067605f85f5033a02fc08d807887f70fec03f4079905a01e452c85cc90d3187c1bc86fc84b302fc2fa8259109f1a0443485ca874f3d044e089911e3a12aa12cc9010e52359405f85f5109e286c4fc8a25074e20b4006839504b21a0c2e9417181a205c40ab49019aca02fc2fa884f143627e448083470296140434181010b9a14ac11a843308561aea50dc031006617424fcc4fb09fa040c416893d868e00ca427c84f0cee2e944658101159d24066b28a25017e17d42e885cb0d0624f40fb810305c60b2a46ac39f13f121be006802e8b4326ac4dc8f3f119a241c6aa85a090d30e7c0194865936a26944bf896913fa2762427c11b1d8e20de00680331c9a232a418c57b10dd20b62e8893d0b951ff622b84530b951926427899c8783114c1ec43af97020ebc4cd41879372266c4e8818712e90ebe46a89d0845b262c4b5822d13190d9e4e089b313ae268c4be896708e227f2187c21b032d0b260f986490c6108fe2d5821b0b4905364e089df1346259c187897c823701ec04080831b0902fe05f811b0aa21c741e0814d0db5046e05f811b1a72056a112c9df12fa068c7ac42158ffa26b208dcc2718f6085405f815b184e0894164852d0e5234142a78601075e404417b82591aee35d435f8367047e03dc08d82bc875f219441b8827108220b42f18f44873b2334483893b14350b260ad8c7b017e21a451282250e52341401782c905f20bdc48042c9805e1ca41d3816d019e29e42618501073a0b047e7402f806600bc261422582b602fc69c8c7b184e056c05f82c90e5208945448d0510f6209c41b882b0ad620c2112c0bf044a0fe432183af193e00ca164c2c9017d089605f822510d131ee5c5815a984f34240ad46eb89ba259a1d3c0830102040c03d814b03ee109415e42258a5604042808a79080200ba0dcc7250dd62d7a0dbc60f19bd056e0dc80bf1aca056c11283a7036d1f7e3ef89aa874f1834265890906c635da0f2c9df132207944be4225817e06e42658d65074e08944848a898802404433e8c26844b283c1124a4f8d821adc11c8262837335940dc89ec9153178c43c41b982b635940dc89df132225f44d185e3192106e60dc80bf0592056c10ac9b313ae268c1ab8f4283731c8c0dc415b817e183c0ad84cb19be08542a985c59212033c6724215949e29320adc60f042a056c4f643af9f061402193c9df12ce26444f2816505160c9a0adc15b0c1e085405f85c519be277c1d789b2864f0bac19343af807a183c05f88a90a062794434866312ce2644296854f0aa61bec14b83ae9153259c4eb8991134610a405782eb11521bf22e2c60f042a277c3078215136602fc3078cdf042a1714296854f0aa600f44b38991052e0ebc5b545c58c2e02fc434850311ba259c4eb89911346252c057857906ae059417585db1b7e2cc4594881908ce0b3c1688a311b1e165210ac7230429056e54489ed017e183c66f8a8902b6132c64983a7072e14b42a785530b8a302e11e81888b8b09fc30785c5006a264444e87791366259c0b28613815e03822e2c991075f227417589b30f8e1eec4b3894d1dde095c642819902fa076a1cbc4bb097a293c1cb8c0a874f132c72d83631211056e54489df017e183c66f8a890592056c2e2889d11362284451885d107e1d141d3852d0f8e0eba1d3c27f05922a244348503074e1b5c4c88d0d05d615dc18a846104921b0435f863516a2198408089e50a0216046b345c5817e0b2463d43a7897612f41d386128593396c31f8f811d6a0b2428084ff2022)) (q (ReplayFast.packedGroup 6 0xb9c12880f48297016c33f814a80b71a3c02d412388e22214441873d16ca161470a8d1d1b65016e3c6805a81870b5c192405b8aaa003c343805b017e315438e85f5048208dc59585cf0ba60f2c5c9405b818627a40618551138234fc09180c3001e14b44d98885155a2bdc4418b651c2a11c4724888d107e356c6d98a09044227944c889df0b022cb41c58389018e0324520805a82df23544ce816d8bca2742061c3010186332a091c1230bda2a242aa85510aae048c2f6882d1eea16fc6bb4123824608ec5444123801e15442ab816d06022f3c159836700861364789816f024623b46ca416d8bf2114202dc16d124a27d40f4805a82db0e2c5568b2d0e66031c49289f502f6060c02dcd991432016c2b640f588e21cf2079c5ff19b9030e51184f70185003e007864f0aae155400785c70589035606f891e808305b4194400f81ea10d402080f50b8e003c7bc86870d0a1404081894c801f003c02088990b8e03d4123851909320e5c06a80f305fa1c54172817113d1035600782530602002c69a80d484a7338406a424781ea2a6a0b8cfa9052503c62298500808303d40788435008103c644c800f04761f4c5a5404184a603d42e380f1048e146417e80410d0a05c44a640419132003c07a824701e2094c2e38397056a305c11d894d08d601041828e64808301041ee839100650c16235825d0e0e1aec1e8821b08be0764654803081e303d444c800f0476134c078810306060e5c280870f08a61a941ec40f181ea003c44c823b04a6134c18285190b8e03c21cbc3030e2903c6269816f129a11ac1f183d9007e0dec1cc83971a6a0acc05280d501e10e5e40a89e913ae32f44ef8fd314e625f2182c4fb09fa040c6548305080a00cc647846d11e10c1623583c085fb003c262839681e705bc26980f284af134c737425381ea0de2123c0f5170108ee2fb801a846719fc2fb85ce81eb155c2aa85c7129a003c50185570aaa171c4a6800f01ea180c5d585ab047e134c60b84a11dda064c12b82330e420bf45bd4233982e128412b8dff014a22642e3800f06020b2c15a823b0c1627a207ac68701ea1c8477d40f58466146461280f481e703cc15980f081eb08cc60b825309ea13dc34385510b8e003c44c830103de01f447682cb048e1c441a4801f0332006c1bd86bb07960f3473280f504fe275c4f48a4b13bd08ce2aa8551001e3b7c18284a100c2047427f8405068e065c25080a5001e126c26986871132171c18088bf0e1a08cc11d8721122a0ad400d81d911ce27a4149888d16361d321f4c3e900cd2fb64eb8b4513bd2f4e4e08967053e2f4a5c0cb2f001d29262f8823e88a7114c1a38a48910f0aa44434b5b8b5a175c0be8b56965f13f40808ede953713f4080800f1ef63b7a52fc16505163b32305c293110a2c84143860b03b205f41364a0386c201f245fc49b0942134c6ff8b8088331064209856c8f2327942bd89d68e230e541a4430580c63b82007c00f060a193e33c85c9165d0fa628b864f1fbd0c262c18bf8860b003c2e385570aaa0b16347894c801f003c44c89e9060a1c6438841d786f60ed45f7400f801e0c1421a400f860a0b1460b800f0a2e0fa444c89df134627944c885df05321b3c442888b11062c845788a3d1412075c3c8817d13ae12c40c8835f12fa0c24751479193220a644d1800f13be177c36788831412222c51e888516422c7c2c0894b11ba128c0fc848509c6075c0be826d1d7630ac62f873d013e1e420ebc00f13be268c2ef89911132006c45f82e506be3bbc072825d033202ec78f81d6917f003c4ef85811132338438786610d4e16ec7a98c8306f606644be84c30976075c07381d88e97118461e43e9860a10d41f446b58e421c3a1f4c2c50d6a145c007874b07d11ad61628517182e003c44c801b047e0fa614386cd0d6a20544418a09110a0a1c4ef88dd129627044d189e51322275c3328733070a0fa452546b5911628f44ef89c11346279446a8bec886b1c8465d42c58b8e0c1421a84fd020622fc16286b491ab17642ef899a917f1a144a646b5860a1c5221ac30506f31a1c1808714860b003c44c801b086a171c18285550d0e0c041bc44358b8e22644f485510aae1554296800f086a1c8417d8cd70e1a03e45698c510cc20e142ef8e3d140510d62e386b5086a1d2e1b48872886b003c2e385510a5a0a1c366888b1106223451e8b65107e356c21a46b5801e226400d85510d6a128424d84df016a33d221ac81513be23744e089a313ca275c1c285df17222d6c1be843516851ad62a8800f0b8e14b435a470784ba078410d86ba8d6b277c46e894b1382268c4f289d713221764604838517220a644418e3d14962d94332874a80bb2a6c1e2400f801e19fc2a88a79146e017404b469393ae23944be429385261b3212dc25b0646071410f45c78e3207fa228c6931e01052e2aa8557012d003e33f800f029637341818a790bf2025c2288453117d1146007814b187e3732133c8d50019003e0a585550aae114460b851709ea099c33f86b519222b940f782530d52091c00785c7069111462ab85550cfe114403e809688a3332c0a585f90bda226435a8ae50d52003c25080a51a71052e3838a1b14be29e42288e350295297e67287078e0e29e433f8715060630c4348807f1861225e0b488968e0f22642aa855714be) (q (ReplayFast.packedGroup 6 0x8f42c08ad7059e0b44451885d0e8a0c5412587af0f621e940758a1889b3180472d8bab0aa1046e4ef82eb113a3c943c589cd02362792031c06313be2e0c157884080c7018c1f3c2af09b1018e4eb85791322259c3478063034e06a41f38e65114e0d0c43943e7850227b4175894b122e23744e686911e4a2b5c39e82e314ca20340518d9101820b3c16887830ebe1d4c07d850707ce13ba08dc5c50aa6046a2e2ce650b8a033c2a8406393221a3c4f689010f8e227479289cd0c1e018c453839310e5229e25d84bf0aa6033a0f2c9df0d1e131c4b3899113da25f40d182b103ca1b843e485d70c1a180457889a313ae00dc79548998d1e131c37082b1108317d468489911132131c4208ccd093e27b44538a1b00c5229e54a8ca3017614b417148999a1209fc4b389c111321b5c347800f139a311c41487cd15ca0b9451748998bea2262420c5f51082131c66684c712123be4732836900c52266666868e9083259c420800f199a19fc4e684c70b9617344e0837b0332219e2978d0a908302944be827f12ce0ac43948adf0db6270426880c513463d0401b80dd11c61dd40cc8b650ba20dec60c480b8cee1722347c68f13810f461e886cc8fa7161439e46a58ba61a9410b44b98972054c41647ad8d3220b40a984be8f1b26944c0848512ae06744cc84730a0a14cc5024767960635a23a6cb4d1bbe03346dd470787da199430f46b5926e003c4a746ad95821bba352c46f00ca098a2d0c98912be16844e2469193da14cc4e6468f92ce1a3c4c846558caa2aea347c9ed1e8219545b54673954e3c9232ac89d0f8e24c2327cff31ef5182e1a18b8c8b9f15ec4c645c792ce26444f689cd0b4305942998cb71e4914de6e9800f079b14dc1e689a68acb268c1ab89d68abf0d5c5dd455785d6261a29bc3cd19b50dd64ad8c87130903d6129868101e9034e37e889d11422f0c41f8493130626a44ac816501a50b8e5b582eb05c62272031c4c700c6127424f842f06ea0d0c2ab8d0680c7131c29b852d1cf6018c7324537898e1b8415585370abe1edc5538fe113d9157e29b84c70dc20aac4c88537098e1b8413f82ab014a157c4f6803d12ce0594175826d062a05f412481db03322c043e3889d16d5157e4f68ff10fad018e1a1806306e9155e77b84ba80c7018c05b4555898e155229dc53b0aa3131c2a845559cca14ec2a8ce6714cd14ee067808302a62d7473d45378c1e1c8c56f44d98c1e1b82252c5e51761117e60189e088a7194465f437f86fe0e0c4fb44518e522c620b0c50902c110fe4e6850513650f7614385e51e090db62c4873c84b717f436e42198ffa1012107c395006503b64da8dd3092100c60338ae918cd008601f82a904aa09847848945126a05a4010821b041e086417c825a804300fc13082a91e1225141b6816904aa019c0cb8031072a0d8c1ee843f00420cb40a8812701d910fe3528e9086db018c032846d032e0db45a885a107b910d6154803f0ecd0fee2af800f0ac90f66219852487a3314c6d943cd88e611c44db4255835a09540ef43c188e6273a1d2c18b18ea2adc05580b11d290e661578b82872f0bac3d68c06872306642e741339ba6050c4e14131826604c413b4379898a389c1b0890886cf325c5b5432b88e23542182c9b510ce276217ec22113610b161668f02854b003442042598f52200448e402182d20caa007c00f0e2e00820bdc3470749016e32a86ba804300840bd805b0d0a338202dc05b07f5094e2f685ca82f700840bd805b10de36b4010817b00b6003c152870f04a61c8412c886e854b0c0c437425380b63ac2128caad1642358424641bf834606fa010c0210d5a094c128817b1015094e02d80210cf21c52128c05b087e008601082fb00b61ad2127c287191508263a98bc90e6a0b141294021804212944f44021894a27042528209054a00844c5898d0b020a1c55a4021851a1b344418b650056016c4a589df05fa093c172828d0d9a220c5048021035209d2010c28d0d9a2214556888f0e8a00844418b6508e2050c1288af714122c845e28005000e36bc6eb42fd82f6003c12c894c849f1a1438a4209894a270402d867f0e2a1294104824f012a066414386cd11062824583424f82f619fc02d87150606175c1278c30858b031c739424f8bae016c33f871505ca003c4eb8cb3143e17944b389a3007e0e642358a0f07b9082625282a5049e27944c886c911062824152805b0cfe1c5417282c500b619fc38a830302f61b244428aad15ee223c3a2888316ca282458f847105ca252c3c889d7129a0a340a1843705fa3304667881b1eae08246cc89f504cb33fc132831085fb0d5c02a89a2858b30cc04a42a5801e26ca128c38b04a10a4e0d482e704e900ae01580271d5a23fa129c75b142e031c76a42518a6e3852127c02b004e229c47f42478d2201fa120c3571ead08864d0835713a907a651e8b428307092c71c417b80b60de20b8c8710ce5052e531819100cd050e29d814280b7003c38b805a81eb17bc416405b8aae155402d894d00b615542ab814b01f2301400785550aae0a942a88ad319221f54452802308e214b414386cd110a222c4418b1f155a2c8451e8b6517ca36cc70a80c701920e2c1c480f501323e341a085d91a922a141278c351b1d03d600782a5050e1b344418a09166a0324063888516ca) (ReplayFast.packedGroup 6 0x343ea88a5004608bc298813a866f00b41678098827711cc556848d101a0d3c20684f11166027409d87830f021cd44fa81a504e908be1468c7302261b344428aad091a220c50487d5114a008c5e48eef1b921cf40bc8337142d002e4a6802f1bba0dcc569802d0132047440b800d0066002c1a0887b16fa21bc778852d045e31721a0c02d0132047440b802f1bba0a34172800f0d9a223441f89390a0a0d0418585710a5a3ac21a0c02f1bba003c49c8473005a026408e8817051a1b344428aad0a0a12341a5848f164200343ea802304d209440be890d06810dce016809905ce0ba40178ddd005a026408e88170532003c49c847906e603e42208c7686e700bc6ee800d005a026408e88170532003c49c84790faa229401186cd110a220c39e8a0916ca160c2c2854113ea1cc406385b6805f047440b802f0b8d077e083887a805f220c553802d01322dac0ef8883154e1be401741df805a077c08e88170132325c64a8098805b047440b8287005908ce4418aa70df6077e296853903bd00b6006802d102200345c5887283bf21bc569402f801a2cfc37f8ad30a5a00ba016c11d102e00b46ee86cd11062a9c00684e315b2158c17281df1de20aa443982d90ac1077e08e88170d9a220c5b2800d188e1302016c11d102e0034019802d126a003c49c83730bae098411981df03b603e413f82a902fa177c2ec8ef118a20d042a4887b06de0f7c2e384c5110632b456945498a0a11cc5594373823a205c5d88935001a00cc1b980f90467098411987210bf219fc2e9437386e631442b98ef106e6314430885488ae7220c5b28885155a003c49c800d0066002c6238ad314f62c9c43d45498b62098421a437391062d944428b21155a003c49c800d0066002c6098ad30a923bc45be887b0a0a11cc24683570682098430283728a93220c5b2800f1272304c56983ab023a003406b854909c224222a4cba1129913060178ad2895f3c6c0578b528883003401989351da6174415285f30af620aa1f4c5f30ba10f8633088ca86e70034016893503be076c13f82a902fa321477842278fc612b20ffca270b8506760c58746823b003408e854906e504760068033005a07fc628860d033a026456983fb044e134469083df1bba0dac1f08811184e0fa408e864e87d30034016800b09323b6c32a8ef0823b13f424e811d07d225321f0c00d044e07fc628860d005a00cc268819d013234846ee83e108c22b4c79288a1107e1e94767422795a600340ff8c51033a026443d84710882135c77882271bba003c49c8505106d1106006887b006600b40ff8c510c1a067404c894907c203d423080bf199a24e46ee850510ea3c921b9c1ff18a218340068033001624d453a84cb017e13046668562844f031478e8dda83ff00341b988a7068207fc77882270882209a113c373001a15245698033114e0d0407a80f9070a18040ce80990ae6377417581a31132068c2f18289070a00343ea88a500461b0c2c285810b062c0415287c90f9618fc5788a3d0fc6169c2e184af070205f41138d0e83ff00341b9854903fe2b4a453c00d06e6152456988a71de207fe2b98ddd06e6067404c800d018a21cc39181ff12723ae45b488af913a3c92453c8a70e462532453c37309aa2cac07c8579001a0dcc26a890915a62cac07c8385033a02642b98ddd05d631ec59181a311332ea451f8eee8ae70dcc1d5819d013200340078acf0e3a24e42a480f915a611e41c2887317460b3414088991056176c2bc85731de231ec5918ba9031622ba2b9c3ab17c203144128829147a1f342b9877b04ed226638e86010ca2333436e86ed09aa298428f82b104ba2a7241bc52f18c50dce0068373105620dc2fa80f90c1e2c8c43d83570faa008c223485788e631e479248378e2e24e40068373105621ec1ab883701f215e4239850511210dce1d5800d06e61e9628188730e4632c21b9c00d10f600cc07a80bf127211cc07c860110e61c8c3288373193a22421b9c651001a16042d282a517323c820cec19d06e61e945694373833a003c49c800d06e6314469088c710f63bc4282852f18b10dce0ce8857159e03e449a800d005a0dcc59187291082334c7784857926a003401683731646067456780f90346003c49c85d70c1a1804628882b11322b4c1c28b4310ae1f8c6094899833a1e960e8894c833b24d4006802d033a0dce3078acc833b377400687a5033a24e444c88a715a6150c45f8373068122fe5698c51001a21ec239803306ae14144488c650af603e415285f511d1229e44c8c51001a37743d2887b033a24e42398b23005a002c453882b13fa3bc415684cf1ea9229e00683738c020dca44ccddd0f4a067449c800d10f6231c2b18ef10a0a2ac456984cb149921060d18283018a23d45b347a588a231443948d591de200342a48ad3164600cc29c88d301f217d45c6445189a21142244c4890d95171e36685c7053202622e3c6c90bae09fc006802d126a171c07c85e11596209a2e3c27f001a00b449a8d791e12209a2e2c6511839154603081f317c513663938d44864f11ec2c3873c83cb347c6fe406380c6046e0ce80eb887e171a031c06303ca17d444c406380c61a3c4c8896702ca0a2c4f682eb1296237430086e1056206d442089df02361f1c4808bad034e06a405d8a670a5a13644f28429064e)))) (q (q (ReplayFast.packedGroup 6 0xf3469187a10fbe363407b82eb045903de40a8a5b1b1a22441ab8648819f1b7415886db09b60ca407b8341001634f406784c3089a296435f42298c821e3440a87230db61b7432c8a61168e0494511801f0a06195c31a84cb09ae0f34691822905620ca407b834105ca002c23586bf0cc2296a114c97f13b22784114864482431c8c36e86db063e2d1c09281210cb22984511878d0c82007c281839f05620ca43d284cb0aba2db42e947a589b6157435f83cb1229157617c82ba873f1b6c36e84cf1b6e039c1e68b8d00fa0dec1cf85d30cc219fc15d8d230aba055c17287a114b62a0c6e047a192fe27644da89e7171220c21e0c3c113690c7e39186ed0dde347c39186dd00ca235c28f842b063e034c527478d8ca2180439180f88e1f1c3c17f800a812f025c4ac43d98de20f64377476b82aa0fea399c0c511ea311a392c6510b491c7e3768d710ddd1b4e13186ba806b00d40704683878e3cca33dc1af0c4d194e22e83fa8c9f18fc6b646319aee18a61b4807c8c4f3a5c2e88f751aed173e33d867d001516862ee87531baa2aaa2b7cc13070a3ee441245238bde213c54644eb99322dbc51544578c5a115c31844339aa22daa1e9cd1f0e462b8a1bbc3a30d3239ea119c4d500ad034e38b85230e460f4c38b85030a4610cc06982330c1e13ac28187170ade0f341bb8a0512b50dde38b8523161e0f3428186c718b21e844ae891f11d6168419b86db09b6173c4b18b7512be15ec3f08ab90fc637940a1857b0fc2224439d8ab9100a0d643db848f17ca39741bb80fb04d233c43c245cf8c8219e437786b708da347a2d0cf2510ae0b8c44e889b1aaa0d440638b6906ae24b22b7c98518b22552275c717146a148a1e9c7170a06148c21980d304660f3430781b5130626a451a89a7050224bc47d89591502310c0b2882110522da436d880d0efa1f3441e84db14be037c0af87331ce615bc1d580a700761d243bf875b01f610e427542339d5207441198983135225644da8a931e4908ce30786dd04fe074475483d3094616844c3895508e62c9c409881d0e761f0436a82cd0dde190432882328b431e342d082eb16d6227445088a317861de43dd87c7107e1d144588eeb1afa356c2b8816502ba2eb46f28daf1852032a2e3c473140916de55685a7185e18d461682508b4f2c7c5568bfa8b43273c2398f928ae70c0c180800a8ab7156c00540d38e2e148c06989a90a6614bc4da81d1134d034e29687170a46034c385870f048a0c0c523800a81a714b421987170a46348c06989cf08e63aa44b48b27103a1f043be899307a6140c4b4803d13e202ec26e86d502fa0b34377863507a6269430786510dba27642d789e116da15cc0e58de70ba515ce0ed869d0b99034e38b85230866140c2998d2307a6266429f8987120624dc4648557146a2574057816516520b3416882cf0dde190432889c90b420d5c59880d308ce18a2219c7170a460aac16c8c490e4a10cc292812504c20cb22b0c96f135626b42bc85dd0b2d13062c18d86897b12fc25c84ba88833dac00544278d3220b21b9c427171e0dca201c53313490f864ec853313890f7e17c800a87ab130c25e839b09c101fe2fc826103b101f603d807f00fa002a1b9c6270b950d3e2fc867713da1904315893d0b950d0616b82f906510cde29b89c30c8a28a464642bb8d061a0400542a58ab2156c1cd80f3001509ce4418aa7110a203465242338b9e2622117c1850006007413481130ed500a64c9800f130d008e2ad85590045009e013802904f1077e37d82310dfd04f61548afa8277182438f413585f606e2083c64701f31bb42d2842f15fd025e1ab89568017002c6ee802301f219fc04b400d84da09a4089820b1089002e006800b1646047440b82331af1026639386ee801b003401183e101f100b620c848c8047047440b800b1646008c04c82a30bc200b46ee86d3110628247254023820e003443982d9005a377408e88170faa008c3938b8b17422a1c49c887b140220aa083c00d023a205c0058b230bc20a74367888b147a00b41ea8ddc80671b0c2f08c830df23e52016c00b1646047440b85e1001a003c49c80330d9e2214016847310f6041c4a6403380162c8c08e8291102d00b6006802d1a8e20aa016c00d005a21ec007893908e6002c591811d102e17842828cc1069621cc364888510460a9432380330b5a100c03281928067191c706402d805a2532017c8831412068c148888b147a17842de827904ea04f42c185c31c6e2d945788273018a031c4928a171c8e194a016c00d020d002e4a6800d03be00bc6ee800f127214144a6802d0132047440b828d005e3774007893908e600340198935001603e4220873d110a2dc4367400b805e37740168099023a205c09a800f1272002c00688a5004604ec15287190cf2003c320870d1736307c15d862e82770a3423985810f2e1b143f088910e7a20bc3e68ab9110a13a47778de50d9e30241f58333034e177c3f54135823a205c0168099051a1b344478745110628244428b21005e3774007893908e631cc005822f06260c4408681351a9a00bc6ee800f1272047440b802d01320a34005800d0faa2294011833702762f2467f875a866f00bc6ee800f0a6224e2117c337005e3774007893908e6047440b802d01320a3463981130d9a22144418a090016) (ReplayFast.packedGroup 6 0xdde2bc82830bba0672196c4ed09d204241998a10863f0c7c16d8a2114c21bb218fc6f10a4232ba187c18b18810c0e1bb8909074212f214dc3a10ecd0a562fd839b167217443308d2e80f3055403c425b8a0a0d5c2f484b283ff34240ff4197861e065c0328a9c83ff096c38b81ff001e00ac131c4c70d1d096e38b8b83055607fc015800f00c508d62808f771cc908b610785ca83ff13541cc41d1899e033476041cb8b9a072c35f41bd8742172a0dcc2af04b5061e67e8a610cba2a4209ac55915e504860bb8bda819f14cc6754097870a329c5da402b846a025c090802b1aca033c306860f0bae1e344d58995135225bc4c185790ade269c0e882951369025e090809700563594067860d0c1e1e3459e8ba1135626544d4896f134e15e42b741218056033c2fa82351359025e01581ff019e18342fa860f0bae025c11a899512de26b44ac8a531d0a15e414d8037037a1cf43cf40978056033c30685f50c1e1e344ba899b13a226ac4af8555108226e2015c0cf00561c8c04b82ad030e312204bc78d019e183c2fa860d03fe08b409a8579090a35940908505012d04d609a8d650f1a0f840dc40978f1a033c30681ff026a183c24288651aca04843f088911572025c29981b8845b274418f899c812f12141ab8097164e26620c3c6570d562b0458e832c826b04d4015c18703a2033c015852d1b9a291c181822c830f033c30682630bea1e343078723030d0c7e4bb89fd12c1098e3c680cf0bea0c7c13189d0863f033c307878d063e2624479892712d60d5c223431f8f1a033c2eb860f0bea359418f802b07c2033c30783570bae1e341cf853312fd0e7e14081a3046e2c047ea431f938a25cc4e389cf130e068c26d41ff9aca033c30685f50c1e175c3c68235079a07441e0831f073e0e941d781ff08e6068c1e98b3d130e136e144823716010f4e0ff8473019e18346b282350c1e1e3409041ff819e17d46b28235075e18341d2878d073e0f340e8860f0bae0f4c4c18a5303fd0f4e18f83c1052b08dc14a41ff846a033c30785f51aca0ebc742860d074a0c7c1e685d70e4634140ff828f006e06f43cf8d65046a033c307831f0f1a0e7c0c585d7163e367c62443af938e11cc4d643a5933211cc4ca439f938a11cc4d5431f92e611cc4b741ff92b211cc4ae41fb80ca018429281fa83d33bdc25f41b980563594067860d0bea183c2eb878d0e4625d44cd89d103460a0c0dc89d903a22e844dc83cd13560e147ff81ff105219843a041b98f1a033c2fa89d10c1e25d414181a303d209d417281b883d31e3406785d70bea274430789751aca2714306899b0e461f143e487cb155a28f43f18d731826274c6dc8cab164e26aa015cd65019e17d4307878d005607440f48975131227144e889d90563068c1758eef0f8e22ba0f4c7230f1a033c30785f50c1a00ac0e8818703d2098e4c589e1019e17d46b289c7046a098c4d641e98e461e34067860f0bea183401581d1030e07a4479892712d6111c11a87f083d307a42bc80cf0c1e0a0401581d10c1a1e341588235060a3f52158c2eb14563594067860f12e610cc239823512dd098e1ab822883d31c8c3c680cf0bae183c2fa860d005607440c382630f9228f457887c5163e15e44b581a31752062c14181e90379098e391878d019e183c2fa860d005607440c387c7113a07446b280cf0c1e175c11b89731e4a25fa11bc7c9147a2bc43e28b1f0af2068c5d4818b1e5607a61d88df4830f266c4b68981133a26940c5828303460bac58084eb0f8a18d45908bb90ddd00ae11a80cf0bea3594306860f0bae1e341e6802b134e26ac4ca896f135a3ed40d1838503d22092015c7231962140c067860d1aca0f3411b80d70bea183c2eb878d005623dc45e899b132e25b44958981133a0a0c223857915de0d640c588ab184209b42db80ab0f3e1682015c7231962140c067860d0bea183c2eb878d00562334483893b12ea26e44c489d10d420a0c1c28821104a20a41638aad16421fe451e87cd01620d4c4558187176e1d4a015c7231962140c067860d1aca0f342fa860f0bae0d5c74e8813103220745b28a310ff21f04015856704c62ed4223897084c7033c5b183571aca17d430785d70e46262c4bb8da111560a0431a83a508121c7a11bc0cf0c1e0ac439186df019e183426d82358e460f4c5d142298a0a215a090c9c5133225cc4ae856b1351033e39180cf1961034e04180810d29033e18f86590e462984067869d02421c3436e831b046e034c1314121863e196453080d30f1a0c7c32086591446048453086350e4608a428186db046a205469183cd0e7a20841cf89ab0d42234467b439f8f2a28c41cf8a530ac10e7e3f08ab90f2a28c45e0889106ae0e7c64c891a873f254c26b896c846b270c4d38971137226ec47c89bc84530c7c32c80cf0e46357c114823504c50bfe1bd83908243033c39186dd024208a618d81b882430c7c32c8a6101a61c8c36d84cf0eed033e18f865914c2034c06740f78e1a055438540cf8e461b7418f80cf03a203dc0908c15045208b600583fb0d0e295a114cb47024a007c15882ff0651048639180cf01ee0c7c32c8641168e174c343800b0e46395c0aa81ce81ef34f452340cf863e19043c68121102a1c8c36d86dd0cb229845a381251446007c281865704520ebc06782ad099e)) (q (ReplayFast.packedGroup 6 0x25f44ef89a31222178c45743c39a86362c4ba43a793ae26cc3c885650b3106fe3908135037d0e76239850518e5097e0b58322837f1c4c00541b38bda2192097c727110217b45608a9d0dea097c53040fd9b56094a06ac5ff073613343bb402781aa244c14380fd004e220a07ec0d50d9a244a06ac02b122d009e50480268123011c5b28db3018e2a9c1e081df1ca1023e0f9807d01fa0fdc033408d8e4e2f42045c6111e2101b601589ca80d7174c22686be80d33e441d3404980920abc662405d8b560d0c40f404b887e27041e689b30aca1fd2024c5fd0d12012c2e680490332172c1bd800f00ba270443389cc80bb17f434489670097172c418884480931a2435c403b808e004c718803a808f252c023802b128d011e024804b00d201ac036804707860e7402e85d9127e179449582870116023435a893307361b34469888d0a5a2c6c25d84c3099a035202ec05d03320a1c365888314122c1c0df8923050e1b2c047888f0e8a0244493826112961c9c16c8b1d0651023e14386cb111e1d144a7812f124e235417281b30cfe023a0d9c05d03662f3c4a5412f929e0124025806900d601b402383c3073a01740cc82870e421d0417d88db0e7e04ba309c2d909b1023e02e81bf124606b4143808f011a184c172831505f6249a309c05d0e2a39d447643c38786249c45a894f0c260b9447588d28c2701740cc8287011e023456a831487870f0c393894a8787252c0df89230c0a194477a8b9d0d590246143808f011a0bac18a405d8d6a24cc309892b050e022c04886cd11161fe402e837b0786177c6d5893e80bb184c49588d30a5a0a1c366888b0ff2223458d805d12760244046883f0aee140c36381bf124601b403580690096011c02483e911b6177c730834b11e224bc28289371296006c39248f192660a1c045808d097613242508a33123d0176499861312560a1c045808d0122179402e83c3125e0dec25d84c901aa130a476c9330d6b1ad446946139a7e184c49388b5129e0a1c047808d111a223c41f8745062a0b946ad88eb8a5a3ac44a548b5850e0bac45a8bf70fb5239e53086f28c270a1c0df89230116023446b891f12962e8449786cd111a2c6c30948d784c2235a46ac28711a9235e154894091ab301c58688b491a70a1c046809111ad035605d80d48d6b14bc29c86b480bb0a1c045809106ae179402e86ce888f179436742058bc21b2a0dfc8e7128e01a4035804900da011c025844711b61784102888b15e201a4035804900da011c025844711b6239c4a385e100d201ac024806d008e012c22388db011e022c14181be888f06d44738947088e252c0ca88d4888f239c4a381b50bda234c2f584471255234e2f688e7128e0a0c0da88d302fa01f430585aa91cf00ac4a548e386c2126a46bc57517ee20f246ac29d009201b4025806b008e01a4637839d0316179c469c8d30d9520b631f882c91a72a646e8455d9582136225fc3a10baa12ec2ae84be919727b42148bec917f18fc432419785561ca4130860f032e078245ec91311b227da34cc6051e2101e634c8078915f28ac0d18a70914f0aac68148a58bf23c4244cc07d10fb0d8405b849e90f736ac56848758bf2006a1b1c3630b4921ce28b86f28cfb049c03341f18cfa18b40f88f2e90df2b6c1a5856d13fe3852432c6290b49215e01589ec8543059415080de83d3131c0f48e7a909f1c5c4e64847810a02041fd8a788feb38543fa8820908b211c03c8a06906f1344738483188b2211a2afc0af0abd0a961528ca2905b19dc316482b8b1630042ec834f13c1209e2f08823193520762a3875b1176397a40cc4c71cc9205e3148e64805314bc29c80288cb70da42d644638a62141c231856c81130e6c40b406580ca196c04448178be22e3214dc5ef053601f2408c5ed0fe32e5c03e43018e161c3418085588fd71c640c347e79b56130a3efc21105951f563c88967050a0c620e2c5ef0cfe313c6b481c51eea16aa3e5c7291ab11f261778d1687af19bc2ee40238e3a0f5c09a802284af01f41c9836104ad1e96364855b9c2e22122acc5590ab51e8623c89f28f1b19fc51b46b9837a01f20b6c8d502d91a5635c8d3b0d291dde25f84bb019a109a215c42b08dd1dae15d86ba8a97152c78c4767887e31923a4c5f708d61ada3a0c7210cfe315a391caa915b11c7e2b68571082e21f2383c09f1c5d0f165ac866d188900e61ab85e50d86333c5de818b031a06146c987491792107420b8493078a02bc01c46e18be6006a36fc287116d1aae21086ba8a8f151c17786fe88ab11543b545238e52148a350c1850ace39f2345caa7166519761fb807c86bb0d743f384688c8b17942528a45103517ee1778adc8bbb0bb437e45b78a7e3a7c2b845a18226124a2b7c0ab04d9159e36180748ac313145d5455d82a61a2a04bc579012d0cb600a832c874f1bdc1d342378bd208da2aac5810e0d13ae33b891882b7003c0ad44db8d1218aa25ec5350a0a2bb21e6c9cd0a5e2702113c3cd139a34c44b389c10f9603142a18226823b27e44f640238046395c08e44b38c0e111e6bb836386c601f21f0cd0d132105360a6899087a711c45a086cc878311c457e43a588e22ff4366412d8bce2a5a064c2911116220c0178a3d14122d940968ba901921b0c5db8de31a361d7a1cfc0b50a3212721ccc4d50dc1) (q (ReplayFast.packedGroup 6 0x11e438e8ae500920b940dc87d4828b025c38e8145041a327c5728cc5029e0c6c69e420d80ba1c744ef814d8dba0ab40484145812e01744e0800f00da11e41e68991028a277c79a8821104a1fe40a68b21155a01744e0871d0db6268c4be85e31222003c0368479079a237426a843f13661f4c45584c1058e0d4c19741458cfe327c040820c812f268c02e89c1001e01b423c83cd0bae183c30085f512fa275c4ef81a3012d04ee01b82a080bb1c7402e86850d0e03d600585591cad017638e8300804718240a28cdf12ce04ec4c880230516003c0368225136615240be805d0f1a03d2011c1450046277a0a2c00f00da08944d98473087e0f340a28f3510422ab438e8c39015105163048144844b18241b48145001e01b41b489c108f20f3479a89df1042089441189e486d3182426383b7102d0d161a285a486831e9c3b2432f815602c43bb42679436099c03e406b84c217e403585ca805f178401786ce864b0d54389432386e23c0a190cca30736154c21342d58a422d1a159c29d05650ae6471807c856f1d4c3da42b38bce062c5ab423f8f9235bc5ea423b97862da443742398c1e0eda11ac53b1e15089630488be843b06643308094842f1c3422a862a80db1b1c03689cc8103021404083fa825f114c09742139bbe328c54a85f70d0212e2097c651025d04ee155813a842329fc3af41e9885e394c0f4420d8e3a295c352844f042d07de300863082a305441f941d98dde339c37641cd83e629820e5c1a30291072604286850da507160428081144906c63738fc10c9905a6379821f14c10566197807c82af14b42998c4b139505463ff876482933c946408b00828f33340314145998a1c7433f81c504a611340e540f180c2016c1098a6281d30dbc6bb40e789c627041e68f351d8619fc1bd825281c70dac71340d18146032a05cc8571e821a3c08e899113ae1bfc14084d5113a127c3dd80a504da0f9c7e9407b823a264476c89ec808b01ec081800f05f206c405c84fd0392140407885030a2e145416a83e5057a078c108820d008a03440ac8169028a08d426180e7064a1ca426f80e30476247c0ec8c710b9619841438921028d039e0ac827f0642038c26886d91539038e4f48f4118b5034617c807b020602e427e8515057a01140e4820d0362145c04185010f860b540ab8341064602ec13f80e3046a034426286d7007a0adc43a81db03321b444f440e381ce038c24f40b983620be403e8103029202e47028e9307ea128424d815105ae0af4030820d016e03a419140b9801e154c03e81b1029214b417c8103010201ec0418517182e146428a84f505aa0af4108820d06820c8c13f81f7017206bc0e682ab112e21f423786bb0cc227a44f68c370d9907de24a86d7069207dc38883cf0796034c35d41f784fe0c1c26f82a913d21b344428b21151e27943c889d70d263f4c0a9c637001902e60a4832304fe003c0a9852d03ee1ca410e80b910ea127c4f480a50d9a22145908cef13ad087613f85d10b9a0e541a18661093e02dc15489e9078636044f641f78106003c0698729001e006c35d846f10fa221c4f48cb3044906c617c807d020610047028bcd182e07cc15e414793d6278c70482390df501ee03e807b0c7e285477482b880f70da403d8147020606c40a881c8836308fc37081b082a3020460b81f71c0a128474783f50cf901ee081808102a2305c0e48e050c52128403d83f50802019c0fb81271d1d054631481508363074c2d6821d0fbd0546300823e828f040c0aa81c90c5208fc00d8155020607240d88629047e1b8424f82f909fa05440a3887b1492355c24a8a4909bd06c608182f902aa13f40e48497093208fc00d85f1124a1b8402182b30361249608184fd0a3202da491c6b50dfd24864df8f3b0a5e003c4e544f389e613bc47685090e7d247e143828312f521be41f886e923b0ddc3e2491b8e6a1d7a48cc7370f09245e1688cd4922b34044d647778eee1c4a45ec75b0e25210621484cc812325f44e089a31082259a013c0270121011e02388bc8f1f011c3c74039804e011c01c471f804e011c38f481d804e011c40e432d804e011c19640c9804e011c06445a7804e011c2d3422f808e08ba0bfc047004e05fa1bfc027008e0dfa017c027008e00ba489c027008e2aaa006c0470019048e02381228413009c0238208921b009c0238dd684a3011c01382508e5f011c3974907808e2cd2481c02714a124060138c2291ff011c6c74025808e0092357c027008e1aba198c027008e0cc247ec047004e2dca47dc02711f922ee0138047117523de023802712a123d60238c688887009c023844291e7011c5ff48f1808e009c500410b804e011c08548ed804e3642475c027008e24a20c0c047004e060246ac047004e39fa2d1c0470b45234e0238924916b011c73c47bd804e1ef2457c0271b25219e0238d98908b009c0238dca9063009c0238920903f009c0238d528feb009c0238df68013009c0044737804e1cda398c0270e611cd601387348eef009c50b4765804e011c4fa475f804e011c3af475b808e009c3ad4757804e011c3b24755804e011c3aa4073804e011c0394739808e1ce23a9c0470ead014e02380528e7f011c3a94725808e2862389c04717911ad60138d548d13011c52045d3808e28ea014c02913090b1e1c282c6899b) (ReplayFast.packedGroup 6 0x7c638c8651183e32c42178d1e83d303043ad41d185d21d920e5c3bb04e9071e64589a88383083c0e085f106de16ac5a5825307d21a6c0e341c58a5a348c60b8b2e838317c407441b98af61e820dbc719017d068630288be833f18a451c4197869a165208cc2d1023106062f6807882f702fc3208679042e1c2a0adc9b108e6208a0a7c2a30bc2068c3658a0b04f5004e0098017038104f6297857081330fac28584e880bf0aa4694401f911a20fc4418aa70b6d006e00d82d9003e026200dc72705ea017c3318b4702d6006a02fc6f70e4e04f40a78ac10dea194440486351fda276c015805f1be1053e393814e827b098415482d907b5006e0158df10dee1c9c330815b1fda0984154813d07b60b945608657085a022c00d86050c92272440487230949056e0158df10dee1c9c0a7872715821bd431a865110122054472414f8cae0bd200fc6f7168e14740158df105aa1944404814f0cc6271c29983af024a205400f86590e4e1fec0e782e51aa21bfa0a7c9db135e23c44e4414d8bb2330c10081a0828f25dc6758978828b11e46634135815e258a08dc735100103d63fe817a81d71dbc298853501bf1d940658e72817f335c09a80f481730a0c1848579096a062c39e87950d8a1cec448838b0f3e20844288a310f82204c1ac81430ade2f940c040a99c2a2bdc19e884880d317a474d4063815e255a02ec09d1585012e7928980808b246407d403788e6157a011c05d006e01a402580230a5a27ec7a04037809602e44b384d70152008c4f68991006e18344d9804513821c5c21f8062808b02a401189ed132201a4025804510aa1e44219406380c62daa05cc0a90046264401b89b30e2e01b421f86910b8d02a6011803700d2012c4d9804513ae2374463872912ce37144e08f410e5d01a601b89b3017e008c348843f00da11cc02289d713be15e402589ed00d2231c219899080d326cc468896680c7227411d88a080b306640b340578a8e077c3b2404b806e1c5c02b80690046133c7a080371f22270402289d71346018c4be85e9136610fc0258c6506f6277c2fa8fd311d20162034c04513ae268c031897d006e402c4d94063806e01140118063007a01a40cb80ea80d300dc38b406380ae268c01b89b3008a275c01184cf13823d0403189df017e1d9a031c057099e00dc02289b30aca17f401b8f91004627b40318d0911d20dec0344063806e26cc02281ff0f2210fc4484057804627b402280371366159438b806d00ae08a44c840598f2230ec1d3405780b2015c15687290bea1b8a02ec037136611cc4274059806e26cc05f806d08e601144eb89df134610fc4854057806e1c5c02280371366259c057805713220a2c011811d13da1594036822708e612445568ad680af268c01b89b3008a275c5d3856b12f900de01b805709a211443068146806f01144d1805900ae00dc11a805d098e1ca440c81e90db5017602b89a300b2131c011806280b301144eb803713be15e402b89671382017402c897c80bb015c0118d090d1d00de02b804513ae17d402e897d006e17a44d184d108a2051a04bc8bb0e250176684805c81232c943ad8bae806f00dc02ec5f500ae008c1318146806f01144eb818b00ae259c14785f511ba1ca42288adf1346270401b80c50cbe1efc0cc819b015a39a44f2879100ba213436285990c96240c192405d92ce2704062828f0efa1e8c3e087cd01be070413488cf1a61015e11c87cb00ba015c4c8897d13be068c01189ed008a275c0b3860d046e268a02ec5f500af25f426a804513ae008c1198399023a09fc02b89c100ba0c0c4ef40578732011426a827f004608cc08e897d13ae015c4ef805d923a28aa02bc023008a08cc25180b90c1601f2022c04500ae008c3478023008a180402b8f41132227b44e0805d13460bac048897d076e3e445b5806910a622741bd89df0f8e30cc2e84091836a180402b805d0122277c6bb860b038a19ea048c04513220a240da802313da0bac02b805d0b62133442086610c7e1e74327404580ae017402289df0c023424394814c808b34244be85ef008a01b402b89c100ba148c11986270506259c0cc8732808b1c5c04889df0c0208cc02e803d012e0aac12a804504cd025e0fb871681231c5c300823300ae0174684809080af015c04b829a80af025c4be860100ba268c01189ed13be178c05484cf0fee015c13f899110f2072c4f289cd0c7e2a8c0ad839f03a207c400540a980ba268c04b897d13be178c300896701521ca456f81a3136602fc21f86e500da11cc0be88d10c9e16044f240a98c02008c0a384c7017e03aa04bc0230c0234240db8147098e046a02ec05d0c0e008c2658145023a051c5d5819f12fa008c4f6805d099605144c88607191209fc38b806d03960a544ef405d804601744e084b31426259c062807710422ab438b843f0151017641b89df004627b402e84d7033e2164449897d132209fc0d18149139a056c1cf8b51197d01764e0802312ce025c7a0814509a202fc4d9805d18b1051645384b2812f008c347405d8a06384421f40238046003c38e8c151a422fac4b383cd138210fc62c89b280931e4439e4023934601744e0800f00da11e41e6871d012e051401189d70092277c79a89110bb615e436e882919720abc3e686610ef634c2024c1450046003c036805d1382))))) (q (q (q (ReplayFast.packedGroup 6 0x156438a82e5151602ec19e89df029e25f207ac2470cf2003c76380f5146e36ac0d782c481eb091c33c8ec709b606ec07a8e4f035f17e40d78ed280af015c07d41bb8cf206ea07ac0f50b95091e12380bf0d5219e45d28a370692041431a817b04e2023c00789d706a60b144ef435391ba128c007806d06830a342ec86cb110a2c7c60d85790b2e223c3a28883141220344728185031a1cf42608293090223b439887830f661cfc1258507121e10345ea80eb01f613ba123c34902f6023c007806d048e275c4e089df08f20d02123c34902f609c433c800f00da211c1a985cb06f6091c2b987150a5a0d8468889c086c31f8c4468b76848f211c12383538cf217e4354870b0e1a05542204349804605ec4f442c5858a2db4005427182f609c44c843478bca0d5c66043418af2176476e43258f4a2612161c57d0afe0822047c32505860c9433c863f0c56023c1a08e0f0b5a18140e943418c7e2b9c03e42ad855a01f219ec02313d10c9631f8f9e86470d841a4431b815e0e7214cc62d011e18aa066c9ed1742264c4b482a111c20a3418d89d9055e2214590885d051e033405280b5056609b400e826b168e25fc0be82cd05a221cc379806d14c20a6410f89e703c615ec39e848111da0a7439f86370c4503364f68ba113260a841468969055e388416a80cc855f1b3415040cd93da25a47108a6103f230441a585030992387418d89d91742264c150828d11c2220c4468a09107e01f41578d0706c20d0c4f380bb019a269425d8e730c8a14b42b184370e3d0c6e1508ba113260a34366888516420c8c0528e1306350c8e3148c108637029405a8ae90de612645ad85a48607003c03642fb89e6141c27742f9868207b2163c985188e2552162c1f51d8e0dcc31942bf80fa06bc71442b98a0a260a157c6a300f90ab631589ef07ee237c03340578efe1c4a015c54500ad008e01580228557057417783128543215c4f5429d87de0fac3bb429b8af6223441f888510ba21b439f84630c6e0fac33a861e85330b6c0f9821e852b298415c428f853216e210fc25d043d045670185710e260454168826a83e331840f88605059a338a144c2691c76123213bc6f3059a08961918d1e842f1c9460641f78ada12ac21d871e838f18fc3168cbf0c561084764418f842e234a036c1c703ee220c553806d0449048620d88fe80db071c29c806d139609dc4e3818f0bb215e4090898703ee220c55387c907ae10c43ad888f0e8a28244428b21163e0a6446482830512245c37e87130792243c5d6873b0517028c40f42898242155c0e34283853230d20c7c121038e07dc4418aa7031e155c37e418f838e0a0c29c806d139604844c381f711062a9c3e48277138e0f5c218875f0ee21d6c3d78799111e1d14504888516420a6437c8167175a28ac6d781a70496063c18a826d02ca3892141c1f711062a9c0e382258242089213bc1c70242155c13b427b81ae27c405d83d484ef071c090898703ee220c55386ff0a5a2cfc4db8a09175a099e05d87e683af059462e85770a5a075a0fdc4c51bf100260048792838f273c03689cb0242261c14c89cd038e07ea131c5510c5a0afc47341c782f6071c2bd89c884770dc4119c2c50de507ee0fd89c7138a273c4e68181958e060411341fb939a273c11981fa8237046c1f842338b0204844c3806d13960a640e3c06d13961c6405f89b7038e08b638c8cfa839b0c7c37381cc841b1bcc0e6c1cd0c5907ee4e489cd139e05ee38c817a837717dc1164121939a08ec4e3820d037604840aa812f03f5048611d89c7041a04844db82630ac60e8c22e8252837708ec4e3820d024226dc131806d1396271439381bb139215ec1338563057609dc4b9829d1cda179c0c588e5110a18d458f874917421664119899884ef09842fc8d3c84cf1c9c106826704c20b6416f426780da272c4b98ca111c906ee39389c50476271c09089b700da272c33b864110aa3a9c4cc806b084212942f2897311160a7457881ba84c73bf42ac41218476271c090806d13960a1c366888314122e8413189a905ca0be41e9827505762d52106c23b138e099c4e7812100da272c10686cd11062a9c37f82e504c72e840fd4121841a2e8411d89c70a5a099c69189cf04c627244d4806d13961b344418a09154e22145908aad0a7a14fc46481d50eca1d7c3b881210d8616242c38be5108a1cc4055856f040e09aa090c7ff13522174590853d0a7e14e429688c91b7a1cf423a87bd04f6035c065827704f21be4090427b935208ec4e3806d12ba0f5426e80bb02e609e2133c71b1dfa2cec38742638a5a08ec4e3826704c6273a133c71b181d098e695852d0476271c03689cb1b560a1c26180bb0d9a220c5048279033219dc2ea423b80da272c4e6823b05ca0bec4e782870d9a220c553878b0c26272211dc9cd047607ee0fd872705b20f645af84d9163a1fec0e742558e4e0b6417d8eb10e1a194c16f869d17a108ee5d089cc847316f42e18583071908de2a68755106908d6355862a837f1c840df87890ab106fe3908eff037d08ce1ab89a883ef08340fb42278e322b92112c5570dfd085e23e873c8377271403686b70d7a092413089730c2a062c0dd81990c5601f41a385d4811f07d40f9808f00160ff403e420f85ee0f7a106c06d050e272a0ffc5df0d9107de03686cd1395) (ReplayFast.packedGroup 6 0x1d5c1f881eb14aa1d84430413980d20a8404b80eb067a0ad42bd86350f2e22743c581098542023417582c481f714cc2398d6a812f015c15a8069012e11cc2bd8e550a0a11cc15085330c7218dc2bd82fb091e1e5c4178e5d02121ce43c284730f2e20bc44e84e91cba186c04e80fb02721c0a04bc057056a01a4150833d0c7218dc2bd82fb0c6a06940dd83a308e21e5c41e889d011a0b142fd8eeb012e1bea0d2c33d00d218d40d283d906d1069602b833d00d20a8415a86390c6e18d40d287db113a02341c9c2c505f61bf458283930cd604ec38983611c3d0e4e3e488bb0df9069631c863705f618d45e187bb034a03d41c982c507b31c9c1774393815e0a5c6108c85003a1c4c2c988af09210696150857b05f61d340d285030a221c4c11f83658e4e0bd211fc7bb06c21e5c243801d115d06962c5848505fa076c06b87c717861d7425182fb1bca23f424981850162373c39c875306921dcc3da81a504960aac1628361175a08fc06542ab8e4e0b641558d5d0dea1a0421541a58af607ac0c281a50ec50cc624280f5073e0c8e05d89f086030f9c1ed800a85df1bbc37683f315810aae39388a480af0cf40bd8ba1067a05ec034863500ae01be1fa86f3059a347c03780f502aa0e8c155808109410aae15080a506d209bc57086fe84df0d84135415789a62c4a0aac3f50992126c040c36500f901be162836901ae0fd41508a5d0fae2a9c37f852d02ae10342118e3280af0b1415a8069054218e431b85330102015c1768701113a228c3e3874500de0a8429982c505da1c044518745113a1eec15a857b017314cc16282fb06c210cc000891711da1cfa037c0d702ca250c67f831480af020419e817b00d20a8429982c5056a18e431b857b05f618d405c83ed0df6227444d87bb10ba189402b85030a121bcc39c8753059a1db43d581ed000605d4134826f052e02ca02bc2b50a661bec44d880d07da01bc17d84e909de0554240816300ad055615a83ed086e14cc37d8b371136119440681db09d211e40dd80e3080e01f41c983228173020405c413b82c6057445e40b9867a01a415082b50c7218dc31a80b906d20b14150853305f61c04450883f0e3d02e629982c505f6140c28486f30e4a0b343b282ef02ba1c041b087dc81030cf403482a10a660b1415a86390c6e0bec31a86690cd6186c0408369017213bc28185090dfe1bcc39288a3059a0d843b28745055502e6162880d11363c92040c2b50c3601a4150866b0cd20cf431c863706d20a8429986350dfe227444d88a111461de43dd880d107e1d1429982c505f60d8448b80810ea61c940b28a5d0f6a1d9418a82cd026e092c379813b0a060cc2040c5330002245c392873f0eca23b41558e3b09d101a619e871900d233ec0bd4069856a0cf438c806902aa02fc0dd40698e322fc438c8069060206ea034c3030a0a11cc38c857b0c6a128c38580f70102002c22786b700d203ac63281db0c2202e41a44155856a15ec0aa8e1706050556181850508f20ad42bd81550b1a22420aac67f01d60c0c25183a3104234441c48479095a150442886610af60bec34485bc81730c0c25183a30a0a11e417d80b880d30c0c2828719158e089c33f808102aa002c1ec844f03b61adc03485f9069111762c08dc31e1d11562c08665153d11460c8821e8883031c39842418bca0902161c6c3058500962978024887f250c29340c9870a03220e7c061039d09560df825485930184164442789c614a2210c4e30a49101e271840680db13fc036441389f601b2206c4fd00d9100628a806c87ff146403643fd8a3a01b21fcc4f900d903fe07f806c87ef13dc0364101820201b2081c10300d90fd628b806c87e7146c03643e78aa601b21efc3ff00d90f6e2a7806c845f100403640a987f201b2012c5050151004e009802480030004117425184a22aba148c28703a900be148802e86430c846bd435d97a60cf2197c6930679052e302814a82ff104c1ae409988e6026200ac015065d005e00b817e804317fc01040198032244a1ecc6810e910f562828a2c812b19fc04a40e38a3e038a0b6c3ab02d90f3e41582a0869f003c1a743cd9f7e0a821e5ccb306790f0e60082a087772af417d434386861a0a1dbc50100d909ee65f836f09a6237c5a84023804609ea1d7c0231be1056e011815a874f008c48f43a3804624820abc02302ad0e7e01183d4808f008c02343998046382217ec02305f908860118220872b008c35843738046355a1afc02306bd0da6011870486c3008c7b6435380462e7a1a4c02312f50bee01188d8858b008c4c742b58046278a138c0230569091e011872a83b7008c4d041c98046137a0ddc023137d06be01184e082f7008c4d840f580462592075c02313b9023e01189d4810f076c154803c801f03d4043817b011e0cf400789c100da275c4ef85d908f2275c2bc8edc810f0d2404381b5094603d40bd8271011e003c036861700460c1c7b688dd13ae277c2ec85790d962214441888f163e2c84406873d098228243a28c3509020a4c0a782d1068223fc283890f0822106c2cc818511da1cc43c187b301d6092c17d8bd501f5053e240847314d2061447687b30752058c0b28900810f091c33c80870cf2156438a814f0ae6091c13883070cf218ac2e4844b0391053e33c80f502f609c404780230c2a)) (q (ReplayFast.packedGroup 6 0xd2c27687650f0201740bf40b780ae0fd42818a6103f2148405280b701ae01be1b08abf15b22d3c37c86cd111a20fc0258d2d0776007c6bf85710616043c3c7405780de190437982cd1a3e0b7414a831f0542023c13780a5094238d427580eb0af2015a137c2c504de19cc3db431f852a0d84366888316ca0c7c4d289c31826278433b83f8863f0d843668883154e0a542018b4e852b02a4140806c80df0a5416282a103760e641d1806f058f11e4219406f852a06c45a3806e852b0d8414a89e713b226944e1857b0bca1e8414a89e706c21b344428b1f13b226942f2864b1386264c470888d107e220c5b28b21090a06c41ec82cd1a3e102413580a5093a12840e48e3501ae104c000852d06fa38b46f98776852b0a541b086cd11062a9c56c8b4f0df22f1c803857b009617945b5832482ff0d84366888d163622c44418aa715b22d3c37c8231107e2214590843f058e2f1c762817f009635fc33486450e26142438f429583620f6414a84a105820fa214ac1b107b20b3405283611a5906c608083e90942126c05a81c8823f0c7c0ab81b11419018603082db0529018608f8061052910166ff83e8880719841fcc65d0c550fde23285310ae90b1e3668c53058d0fc6550859c87d301b46ce840c87b32d1c379437585360dd21e3c29b0ad90ade366888d163622c441f85330a6a14c4201899313b225a44f081650e86036c07080bd076a174c525429b8a5e14cc4e142238bca26920e5c223110628244428b1f053623b40e5819b0c6e0adc12543ad8b9e18ba0a0c1411e290e9e2998d80872b14d43b241d185ce07421c5c963026a0a7c5218490824f019c530849d024e1bca187c5d70bf20c3c1a4437f881a104c71a88ee868b144c39c8832828b03d40a2854886871eb425d432986a618b2143c6230c4219a41f8427f850e0d841d3826104fe21fc19e431188ae0c260f98d33041e0fe415e42f987be083a170c5110a1e0b4c39c87d0853333b40d485830e6906a667685bd0b7606a41bf40858c56020e117807c804300840418084850b18ac2e480a900cd0a0608185cf053109260f1808a84372a9c1e08b330ec9086637d874b0ad907861ff821880bf09845a3872700bd00fe01f86111bc2086c0f04145850e0512121c4730d9214145d94219820201f4117806c81ff03fc206421187be104a02fc2e100bd030e21680c280630b8401841e391ae18441308243086a1a0401040858c220984042846b0ed610d20e1c10100d9069623c8ee303be152c7868de3042105fe0ef881c828b0a1407a4139841e0ca207dcc87058902fe69d8d7480af0e8c0ed81450375014e02982a100ae025404787eb0679025615a809501d6160402982a10606015c19e8719017e03e60bd850508e603ac0dd83a3072a2244184883d0ea221241c2838b02fd025602b808f00a60a8431a85ed1b46025433f85a504a603ec22680f881f703c435d81c3032503e61e38d74810f17b430585a480a703ec02b82b503c6021c0294091876e1034212821880a7023c2f683490fe205ec17d81bb074611c409c80f9102620e43db8be500a62b6c12486b50ada105437d81df01220eb430c875080a70bec31a8503067a014c1b288ab058903e6553873b0c321bea043c05701f603e40d2407f84c2021c03f40f98c6a03e2124c2fb03760e8c49140f9811e17cc19e872701f1069607d8057011e18d42f981a5049217340e18c6f0679092612482c50dee1984353836906c21bf44518745062230b419e41a58c6a015c04781e301f617cc0bd86f70502198417c86c1048e31bc0be808f0be618d42d2834b058a1bdc17d836906c21bf45f3889d03322f0c3dd8269034a107456d807d03760e841f442f9811e19842f986f70b4a0d0c1b0836917ce06641f442818be61aec2d2834304a503ee0f180570c6a0a040bd82b501d60f6404780fb067a07be211860500b60c0412e82f907fa0fcc3748067032207bc10f42f980da0d1403e425d87ee2e1403e405b8c0a016c080807d068a16940a5842f0825016e302840d076e0ff41f98345080a167c033844b04ba016a07dc2b501d603ec0bd4281875e03ac17c83490dee0da40d18280884733f437783f31a3d0f660dd83a31fd50be607581e302f60ad431a833d01f60f62140c2c505022f9a0f1c1e3067908ae11582f883c7078c02b808f0e4e061a203c65b00f90196302806484fb17cc57a41e380ae0ad413e80eb075e0b145ec88a30e8a226c42e889d0f8e1bdc1b48581067a0b1404782fb0c6a0d8448b8cc31456014c1a484091b52347c0f186f308a2298213ec057011e18d40d942598c0a21920f5c2cd0de60cf20d2c2cf05a2014a04bc3fd012d04e620b841d08363b3c5888ada80a7014c435863c82131bf43358068812f0fcc03340698f922c143b24057867a01a431a810900ae04e403482a1012e0ebc07582b5067a18e431b8635034a14f4381889d11361f1c42e81eb04ea02341b041eb854214f423a8477075e03ac15a82fb034e22bc39a87130f5214447408a55087202341628163166d069623881bb08ea11dc2bd80fb0c720bec0d2853f0e06226c42e81eb034e1cd412c41eb8a7e1c0c44e8c7d0f8e2f5c13e8b150bb602ec060837b03b6287407a41a581f60bec47a8c7f08e211d431b857b162a24142ed858f071a1fbc3f987ff0f7a) (q (ReplayFast.packedGroup 6 0x26ec3e48b4f0cd235fc02581df11b607e41678a61044a1bca086c18913c1038e000865106c20fd413b40b7800217b432888648153058c38340818ea206ea030c13b0aee15d428487250729000611680008097058c284813c80030004030804b098a033406b80810a422262040c04b06f20002025c061079a2764157888d107e2c6c4418b65110a203459089930002270c025808113ce0a6c4e182a11d8611e447083ab191a134c08f828f0a0604f41e381630876085c20584e8810311e46b189d88097270c150899311c212141fa804b021a25a40b280c5051e057c0404061800202a4047806101c6131468f80b700de14cc42a864101d6049c0f9810f113a226c45187c70e8a07e42bc8533098a0b1417d827f06d2059c219829306ee045c0d383490bae23b412b87b3030603d2087c6fb0cc2083205bc00100c202a41628399016e14cc5b5889d11461eec3e387450a660ad402982c505f609fc1b4891705c6059c2198daf0176120454a80eb075e069c14e8868816f13141fa810d021d0186054808f058a00040dd83a3016e01bc23c8655086603d41a984d300c102de05481bb00020e6405b889d1d0606ec16283f5021a195407a40b7874602da054c361157e02a429980010232131437d866102aa01860e6806082ab084c6054119823202a2085c0050672042a08cc3610d9a220c5538ad9169e08c437c8b65110a203400083ab0776401c0ab84791a26050473e8afd00e621c408c861702aa19c208cc23d02322f1a0abcb6b1309046623c81a5000a04620aac579031d04661f7810a815300041fa806f021a02a4262810f9c4e101424e40a9800201bc02580a8821b134c0ab849d1a3e02d41ec40b380e6369a054c3bb06c21b344418b65154e22145908001075612140ef86fb047a2f1c803857b0cd22dac4c28b330e7a0c9c3b2875f08fa1da453f8731071e00740c28c190166044c134406f87ea015e32086f3052a347a025c3f50a5a103408083d905b6347c1b581c48003015c0378001079a033402589e70c82279c15089a51326059465a888d107e0fdc4418a09110a2c844ec88e1051e04344f08579052602a4087811503d22352087ccb5110a2c7c06b85350eca203c392863b015a142408782b6821b19dc1a78ec7057d012e0008057019a01bc1e6804a8153141c487404b854232d44428b1f134a27642f2864b13260594446883f07ee223c3a2888314122c8447080a902c235fc08a872511aa0744060804a81530a844ec857b196a220c39d8481110a362458f89a50bca192c4c98165111a20fc1fb88e109ce13943a18467015216c405c81d10e4a02b408c40b98af6220c39d8885163e192c447874514120c5448b81cb1ddd02a64d28993054232d4446883f0e86119c29a8885163e27642f2864b02ca0fdc4418a09111628f406b88e113c20adc14985d3015a3bbc45a87088003015c03780010152023c08684c901ae076c162864104fe0da479281491136066405c84091a3e049c0f9832900fa12fc08b85db01d5045e0ce8747069205f410f40b984fe0b1479288a30e8a22743dd8daf090a02e41a985c9055902a61b080010c821b344418aa701521bec3308262821f05b40cb400180de121400081db011e014c15a8399021e035c162827f06d23c9444e889f11461eec3a28daf01720d541f584670a0e107a087c06f000204360ed80f5058a059414b853305f60da479282e30182299444e88a111460b3c3dd87c7107e1d146f6811500970c5467f875a80030d8455f806f01521bec33081df00ae0d8408680d7090a2f1c6059007009619a42bd85e5094a0eec442888d163e2c8441f864b1afe00040878e211822140c1a5801f0b2a1d7c4768272821f132405280b512122d1c71481bd03b21acc2fc826b032a3a641668168821b02a403783610d9a223458d88b111062a9c37d86ff03be20fc4428b1f178e401c02586690bca35fc3258b6b12aa058417988bc815314cc037c057090a0fd41bf852d07ce0c04054806f13ce0a844708993079a03344ec89a5196a31740b285e5110a223458f883f0c960204716811714ed01be02b83f506fe0f9c18080a90a5a01bc17d82c503b6023c02982b5073202dc44e88a10eba1de441f810f021a03d2087c3f51c4202d41ec81551a3d0436242829702ca15d408680e1014a38b42508081069606342cd410d877a0ee440d40b786d21bfa054c3f503ea0eb432080a9141902062b88e03068901be1fa806f094238d41f481c305820f62037c05707ea01bc6c180b507b2020468f406f814a0fd41bf852d06c21b344418aa7110a2c846ff83e900da0f94803801d06c21b344418aa7178e01bc5b5898080df0d843668883154e1bec334857b0dfe221442e8b1f07ea179432582f3046608ac5bc405780ae0fd4530806f016e0a844c989a513862ddc4418b651826202c4f040b794c207cc16a83f5016e0b140dd808f07460ca416340b787ea0d8455f8b4f0cc20732037c05707ea01bc15083cd13ce27644d289c30af617943d0406f80ae0fd403782c503760e641d182c680df015c1fa8a6103f2140c05b810f01ae0d8455f8ad9169e1be411886cd111a20fc5e3804b00de0eec334801f1afe15c43b2810d0e49043e1b08abf15b22d3c37c82310d9a223441f888316ca221440681c906ea127c23c8de30282) (ReplayFast.packedGroup 6 0x14fc05b80d70e9a088402381850b36210c5538a09103e02b2023c47708e211d417d87bd008e1dbc08480cb113a1f1c73940b782f60cc41cf8775017628245d640a7800e023c1cc82b5000205ec15082c506d209fc39e873b0fb2226c40987b71b5e35241c94007824e264c5bb888d107e22140008127136a27644f3899311c205347758361000e27842ec8071963e04342bd86a102a9001e0938361000226d44c9814d110a27640038071111a20fc7758b1b11161fe44428b21155a2c7c4708039134a1d344b48165190a1abc701883080e327646b189e6800f16c40938361000226d44c9888d107e0534775888316ca22145908aad163e27644f3857b11c214dc4e18d4907a60a3c38987ed00e2179409980a7000e061400e838f158a02dc166856d0a06122c68a859a814f2214590828f11060d845b28a0902b20822038c9b513b2221455685371a92223441f8eeb11c22c844e1828f0e261fb41e983d10b62220c5b28b1f0af604cc0538007030a007479b8a6d1856122c1c7807103ed029e4e180c711c22214590828f0e4a1c4c29b888f0e8a220c5b28a09155a26d41048019070e03b479b8765014e09920a6c12713b205344f085d9110a2c8458f8001136a279c2bd899311c20d843508c21021a0556457873c829b14b44468b1b11161fe44428b21155a2c7c0008127136a27644f3857b13262384146814d0e7a308401c89a507361d34261832312d10536000812713b2279c2bd88850a6e1cf209ec80d091e017472e4127824e053409e898d1312262c69b8cea829b04f44c481271a7e26342bd8001130622e4442888316422a9c37d81df1a3219a4037876502ae0d8439e87bd0d4206142f285e70d2e260406a896a827b0d9c093c533000214f429f8155102a049c45c8983131a26244c586630bb23024442888b147a03047a9412782aa00041b0815f0d9a220c553812713a62f644e8412787761b344418aa7110a20540938bf31efe17640a6412787761b344478745110a049c4ed85d90279057e4d589ad042a17641cb413b80e604ec3da80cc824f1be429f853d0a7219ac45d87650f5e0a345bb8885110622344478b1f155a282441f8745024d05560aa853f0a7a14e400081611172260c4c6898906c21b344428883154e28240af86fd10ba2c842bd82f10eaa1d5c3b2873d0ee6200c23a87bd17b6061400e817709ba389413c415f93060d843668883141222144c4898d0af614fc29e85390a5a1be433587550ee603946de80bb02be032a0b0c155000205844e983610d9a220c5538af913561b344468b1b0a7e14f429c852d0df219ac01186cd110a2c84610888f0e8a220c50488cd1b5e207c001884482c305841b08f22821b2fd408641618b62055429f853d0a7214b400086f906c205843668883154e28240b48291016505a63668883154e1be429f853d0a7219ac45d81090f5e15ec366888f0e8a223441f8883141222145568b1f0776049e09385e7019a05946de881e82c326bc2bd866b0eaa1dcc0b080d1910628244428cd901760e7c39e80d701a1058663584a512b21d344ca415f81ae0e7a0aac539137a370429c8001134e26e401483610d9a220c5538af900520d84366888f0e8a223441f8b1b110628244428b21155a2c7c29c88c50a7e14f433586f911761d543b287af0ee6049c2f285e70d5e03342b48de501962eb2093c80717ea05544338713024e04ec234831306ae16820aac6390402165a0a6c579154a2c845568b1f0d421bf41eb85a30f7a0a0c5f28d49116904f6337866d0a7e1be43508917029a2112096c6470c5a18ac4448f811bf5020e04183b6824f04ec4338576823f2bdc462411999fa108c1fe8ae8822f11cc096410f85460812086c64b0e25038e239850d17bd038631a8b470b2e165408288ea81b726bc2bd89aa819b0c547938312818323d439e40b7887610f41e940ad86d21bf2053c2e70eb501be238802680cb002c081840c802311cc1ac8e42800300443f5800080230004229800100ca191c00882a1058a02dc075806f05620d243028b0b0b4a06441b88a6103c9019600882a1056a076c05b80a7002203ac03282c4814f0004328825880cb22a41a44011845a0044000865100ca32fc4c040658022000405b898b0ca2264c1b085df03fe220c55380e3074e033c330898d041a347c1b880651a4d00460008651197e038c05b83610002045c08c888b1106223451e8a09163620fc00888e1134a278406685df02ca0fdc0568293014e036c17480c11759036e3af807302e20a62053c0a7017a036a056c00106c202dc07181170022033432880ad18ba140c13b40ad816e00444f0800106c2038c08b8119111a20fc4d280cd0bbe238444787451636220c504888b147a221429a858102ca0fdc59082930982208c3ad848109ca174c3a185c108ce0ed407080ad0e260b3c5ee84b0802300041b080e30232220c55386510a661bec08686610022043a08cc6510d96175c432410d821a038c29980cf178d0436071853306c202dc3668883154e043208bc65105361b34442888316422a9c5b281170232047c328810f059a067a08cc1170d9a220c553829b030e27840878d1f0dd208ea08bc6cd11062d94553829b022e0464067811f934a304c4e14119937a33244cf41178d9a223441f8883154e0a6c4f089db133a)))) (q (q (ReplayFast.packedGroup 6 0x20ec13f80eb0a0a11cc2d7857905f60a4c3ca86c50142224442f87c106b21554025821700c1029e04c8003001e0ad402a83030002056c075405584fe000c04c800102f6023c38c82270cfe03dc02a87c500060c0c04c800f044e0b941cc867f0e3203dc0008095158e05ec239808f036e0fec22c8275061e0e4202ac303155a0f5402a81da814302c41688aae8133000c0078099036e000a04cc00100060c0c1b086f70a6e02640508dc106c21b341dd8885110622345568b2114122d9441f80e3004a15ec008898d02860a3c16140a18002000c37b853706c231da04cc9af135615ec63b404b831a0b3c25840478a620e52022c28d0d9a223441f888316ca221440688c10a6e269c1b6852f02863abc0258ac909d2031c1f78044805b1414015c53308e62214441888d003e2ab44068aa7088620fc016848d09d2077c2a2833302a1000e04c80010156162c13f800305f60b14150817b0a6614147928473140a0b8c219889b0d6a05240bc880d09d2397419f80a1026e1cdc3b980ca800709fc00180ab013200040158993136a11cc3668505110a2ab4590848d069637ec707817d0c061814258812d059a029a015c27f0132000c30b8001005622e44c182b908e614cc6e486cd110a220c00f873d00f2110c2c28583123100ae00180990c2e000413f86cd11062a9c023854708e614cc282802b088502ae04c80030c82000405582c5054205ec0478f250a661414239889b086620341a98e0109d102ae13f8617015a23844c989b513b20abc239839d0a0a0f3c44280b10156094466088eb059e0d6447f871311f630aa056c27f0c2e14cc3668883154e011c803847311e2141400f8442814f1a7c543405b96ee223c3a2853d0a7e23d402d40998006190405380030c820a0405680991eba2c2204ccd1f059607cc04c86f2815b19041408082814f0fcc14a409987fa019a044c5790bb21b344418aa7110a10c43508edd0f7a1d9202dc53d0a7e1d5403987730f6a03340b285691c4a31ca019c52d0a7e1034712850318e500a633b8084800f14f429f813a8007000c000809502f6001c328802908e614141508533056a0b1417d83690dfe08a444e889b11420d2c5e1880d10ba0db441f83b3091e397404c84e9097a03ac1d7809d065a0fb41f785810c421cc40f38764805b143c0164029800e000c1508089113a1f1c3dd8bc311360da4000817b058a194413f8167175a02ec02d8349034603ac637802902fa1cf425884dd04da11c40f580f5014a06ec1fe8b4d006630941b9408980060a841628007015a2aec5b583af037614b4019408792de08544d685e1074d00ae282853315b200ac2a3878100f220ec4428571061a1b3203cc473155a04f2001c0031a7e220c553807913ce3c944c640799a7e221455680030002021c4da847300f2208c4f04087800634fc4418aa7110a2ab4000804700f214cc605407988e6001c32883b306962f2a023cf251305000e00189e71fce26345bb88851642001c02389db00b63e544bc40478ca201f402d8086806719442f683b316da1f0c05b400380061604023800706c21b344428aad164200cc01489e08067001c023800306c21b34447874511062824553888516422ab41dd85890b0200a4605898b1efe1f2429e81d5122e36bc42240298d86194463783b302fa0d2c1444003808e001c0148993051a2ddc4428b210066308404484a313c22ddc4418a09051a0a4c4458a3d110a2c84470807900b625fc2f0845f1f2a22ac64182e90cca1d943af884510ce1dc462e80030195016e08c865100b6181412e80a70de60ff41f9814a814f0b3437484b107d216a203cc9e10a5a01e44bf85e108be320c09f8449046d02264f08b77110628241468b65111628f432889c301123ffc4d2860306c502264f0852d00f225fc0d185e108be12a438440798ca2016a019c99316ee2214590828d000e19440008c6f0bda0ecc0be834b09620b34379850307fa0fcc1d2814b138602245cb8b988053011c003865100f200a41b086cd110a222c4418a3d154e302c053898b0e7a07bc019896a814f01e41b086cd11062a9c605853f0a7a0eec023802909461b34447874511062824553888516422ab41758dbd0dfa19ac77789171b5e207c486817309b900a60538029130a0cac60540a7814e350460540a79e7a2ddc5548bd880f3011c003865118de17b41d9817d06c21b344428883154e28240538b6d0f8602dc1f3830100f20aec679825d03a502de328841307fa0fcc03e814b010d029e053824f1309029e1b08b6b0f922c8429c853d05d636f426e881f0df9011e0038001136a260c02382eb051a3d443668883154e282437e821d04e9011e00089b513060bac14686cd11062a9c7c78b6b0f922aec37e8b050a5a269c33587550ee60342003c0070542011c1d780eb011e029c000817b08ee11c415082c505f60da40568e23113a228c3e38745016e035c13f8bad1dde0a4c0d387bd0ede1ec4065815d019902de16282fb01ea250c0b28be7052603340d387bd0f61011e0038399056a000404a80a702f611c40dd82a1011e0b1417d836904fe011c37f889d1142228c3ae87bb107e1d146108daf016e03d43a681db044235f42cd8713030a22ba05bc7bb058a0bec0b280fb047e0452023c36902f611c40dd8477011e0a84162852d0a7a) (ReplayFast.packedGroup 6 0x4600086130022009415040199bca0062012c011011e0ad41cc8053008a05ec012834911f203ac0c5850508e60514299825b11221f840ed835115721f8c402848f09d213b41f6874d037602040a1838f00ba1e1c3f9401180021c9c00880318ca200c2008c0011742004402240378a7a19a46c0401180020954008827f004a0a6c02889d9138623844bf83c3136a39b4282888511063e243f28b651bb20d5c6f9892c802300440db827f004a01444ec897f136a00dc736850508e6215444283051d0d01460008727189a09fc3668051005a26ba028c27f0d9a221459083bb004a0004183801b135625bc06d8a5302a6239200dc5330d9a220c55386fb0cd2077c442880d0a0a11cc1ce8e5d09d2007c1b6809d07de246a008c27f036e006c30b8025197a1b3c4428b1f155a2c845b0805113b225fc4da89e101c6004464c8c3511fd01460128cbd04fe1b3c4428b1f16c2223441f8b21036e006c30b8001060e14cc01689ab122a294c2cb8ccf0832003200dc025003600de4ec89e712fe045c4da401b804a32f43678883154e00042998ce9006e021c0a388090036045c09a403799d2090c10a403197a20002012c001004a19443028ef50e4e09840288b490d5900960128001006200dc12a89c2806f000412a803100c609fc0128045006e11e4000872713b2279c14d857b0fc21cf43f18885191a1b3c02f82490445018e012800104aa0a8201bc0010e4e00c45d0800f069e19044da89d913c2141414d833718ca09244d24025804a00dc018800104fe01145d0800310ee018c3668dc10135018e2a185050d9a007c55f88851106077c03c8781043500ee29c83d30d9a0dec4418b950b9500960008ba10156190430b803704c21c9c012887706ca00ec3088b491a76108409280b6808b000439380ca806f0004309808f0732010402280eb006206ec0bd800105f61c9c1d180370cc2229402f872f01e900de018804501d6000430982b500a600dc02f80210555011601880010c260ad40298663011a017c01b40419742000201bc27f037603d4062817b015e11c439e86c50632011441087c102823b5400e826b03fa08aa018c0010e4e09840db80370ca218140838ef500a20924018804080a300043938651017d00c601b86050ca2000477a872704c234ec34c812f057609f46ba8031015900de0008ba1000200dc02f808d000100ee0b7827f005a1b3a01bc063036e0004183803700a2010431a8b47020a00ec4f382a111c227644da896913c20a7c05785d9162e221458f8b210b4e192c170826a807706dc031803700a2010432c800104c218443938b49158200ec04b86f08083000413086110e4e2d24560808b0d2a1bd40698245008100ee01b80510756018c0db8065007626ac4d682150bb233a201dc06308e620540da827f012200ec050895e8077176401d8960812309fc239881513e5019601b809100a3000413086110e4e2d242ae403780c606dc0008727006e0a844ec89a5136a0c144b489e102de3c6c25780510af2221423b8503019900de0318001017a00dc04a887700c605bc13f86cf110a2c7c5b0888d107e220c5048aa7111628f442e8b21155a02644e889d312be137436a88ad0cce019204cc06302de09fc3678885163e2054000872705de36f40704095902a0bec04781db02f60bf402982b501ea03ac1d785db1036157c05787b91086212c23b8475070629bc42d8ab9120a188430f8dbf02ee103c08d4037817a018c0008095102a023c0ed817b00a603d407585db006d025643b816f04fe1b3c44284730e7a02642bc8094819b2c7c07082f4817b184c000406380022e842fc800104c21c9c03180d507362d2456080ad05761afc079846b001502b65bf82df073d02460bd8399014203d201dc0af0fc21b144688ab916361f042878511092213740c688eb007602f406e4063800221dc066800101a202ac0d7806301560242031c27f00c60c6c4af406388e602b413f847307ba018a066c00101560e6406680d180be0aaa066c0ab02f606bc07a80a10121032e1778659168e025c5c340918bf216fc1a1830107420e7c73b8090816f000416c813880c7018c2c840ad8af6267c2f28357071502ae00087270cee190445240a782020af2050c4730a0a234204ac9ab012a257a04cc9ad12c202562828c6c80cb081c0578b2700020c1c1708bbf1bca371c24986c308ea1d6c3af87570f9e218c39a880305a605d422d804f0c7a188a030c30907be0b2202bc55b0d99012e180804a804f11c45538d19004d012e1088064804b015c00083fd07e6193403381f30621000e2398d248003012c2c5800306060004012800f056a06040db80eb0b0203e2022cbe90c4100960258003060600041b08061001e31842e28651059a140c0128983131626342398581104e2244362896b06961f043028ce2804b012c0018c610b8a04ac28182cd0ca2003c03083610b160c0c37b800108421b342048885110622340db8b2114122d9441f8537008a30846e48025104609a40f889bd12f23b0c1c48016808b01144d740478e62011a012c02513b5018602581810005015629a81310ae1011e3b780de804b12f42828aad164e29f42398d8906da1cf43988735004a1dbc3c180cb1ce6011c03c404b8132023c000817b058a000c1818055001e025415a80a70f8a)) (q (ReplayFast.packedGroup 6 0x220c5538579078a282444288dd1382351c23d847d1666174c2538a4a802b00045908b1f0af2176446e87570ebe21ac39e8c3511da0614535874f0b31004e00085790bb223740c2801d051e09a4535859902260482006c8ed0f65001e00089d70002001c18180110cfe003c3c8800d002617944d182a500ae2702009c001002606d400789e50cfe237418186cb110a223c58f8b210e8a16542cb864b030a1d044c88d890e7a11e4476814f13820b44152873f06aa268a009c0010cfe0c0c24286350026264400a85e513460a944e0847901362dda00ac0010c6a004c4c8800f13ca18e431b81b511ba0c0c37b85b10d962214446888f163e2c8441f87451b121cf40a782d10e721cfc392876d0fd223b40c2801d0b3202a41ad80b907ee0742009c67f0e422292006c001000e3f4c1e5800d0e8226441688a68801b00041e5800f0f223f4c4be8e6d110a2c7c2cc8b211106279419786390c6e23741818011090a1ce439f876d0fd209b46c4873b088a0d6c476819b054d001e00089ed0002275c00080270bf2003400a80111322004c4d184a51106282400380591cd1001e0008991094a220c55387c9111e1d14504888510ba2c7c2f289e50c96001c01882ed1b35001e000899111ba06d431b811d16d60a4400340138002084c00940278002275c0008015001a00441e5897d1fa61b2c4428b1f1642009c01c832f1b421e441a5826d007e00a201cc00107961b2c4478745110628245538885164226444be88dd002218d401489e50c6e04741488069122e23ca014c6771d8e0a141ff804a804f000400680139e8201ea006c00113ae000400a80270022004c36688851106003458f885d154e282410989a30bca0a4468c8031005201041ff8ba4806300043c889e50b2e16543258037030a0d341aa87650f4e1ffc0f68286801b000400a8027002622144418aa7141200c44d185e500020a4468c8b210c6a17e446e81b5060e16c401489e50c6e00dc006807302fa06143cd807f035606b413c830104cd00c601c80108027000413085f9002227047a086cd110a220c4468b21154e28245b2868b107e0a4437d86610062011400989a306fa01242f28046809300a40f08ba4808f000458f88dd0f2227942cb873d006e061423e891a808b00044e0896706ba0bfc60c403180021bec33088dd0c6a00c401486bb043206344f28461083a22ec2ba81110e25009e000802713ad0106014804b0c862e9417b81f5014d009e0008011002a0f2c4be8fd30d96221458f8027065e36843c8834b056600a401fc0a5174a0ffc250402780021b2c4428b2111ba0c1c31a8029004d00e62fb83208063000433088dd060e18d4042802782a6279200ac00113ae00044f6801500431b3400089910ce6220a00ac6cd000200844418b65002a179401389a2802b00044418a0900422a9c1488885101a17e42d883a70cc2005435c89c0802b2a9c56c853316ca11e4761801515fa042c0d2401583720052013c0010022004c4b38c4704262702010c0210002275a010c00113da000401083cb12fa3f4c19783f10d8615ec1a582b3014a00041e586cb1106282455385b1002214cc36f8c9308850086000802111ba0f2c7e989910d9622144478b1f164220343a28031004e00044c8811d198500c6027841b083a10442cc826d0d8615fc2be88b309e21e0c04e8734804f1b2c4418aa7110a2c8401382d104d1009e000854711ba23fc38988bb0bba2072010c02100021b2c4428b1f16422a3c4418a09154e0c1c2d88fd30dbe003429986370836107422186c30b31008600083ca803f07d4025401596ca2a9c23c8eb31dc6152c1c082310165004600080110679004e0188020802300044d9827f0002275c00980110606003c2398014803319fc390806a802b00044d187910136111a008c013002a004400c401580021b3444587f9110a2c845568b1f11ba268c4c885e518421a8401c82411a921cf42be828f00290046000830700261b34446883f11062824553888516422ab446e89ed134615942f283d500221a842fc8d19003e128c01380d7007e0d1c6e48dc708ea011a01fc00111ba1b3444285030a2201c44f2868d0095009e00088dd12ce1bac0578e45031a0b84249401f800227b45538d1911ba3d0403789c0802709fc00089b30002275c00086cd110a004c181800f08e60122009c01f002600043668883154e23744f689df13220f5c3e480888027000400f86cd111a2c6c4428b21155a0eac46e89910026009c0da80d50d5e259a00fc03f0033007c181800f000211cc4ef89e50bb22c5c2828885163e2ab473e864b01c60064246401f80021b34446883f11062a9c4458a3d110a2c8458f88dd13da277c2ec85790d420c74044873d186a14fc74f801f115e380c2888712807f1d040008307007e1b344428b21151e223441f888314122a9c4f6802710aa03543c889670dd61cf47228291115a06140c687bd0eca0b846e34027800227b436688831e82009c4e0403f8756004e00086cd110a2c84547888b15e22ab41e5897d1fa61a84159826900ea32142b3856f016215f46a488fb0026080c00a403184c20aa401f402582022e94140401180022c845568b1f13ae268c2b286a1000225f47e988c31b42373c75d8269083a082c00a40018082004400087270061004600882550001) (q (ReplayFast.packedGroup 6 0x2e002800d00121b344418aa700821f2401c888d1636282400385ed09462db42df800b0602040c206805d0a062c1437e8dc90046207a004c029000e0014440814b07fe070400680130d9a220c55380090361004e003888102960ffc2f6802c801b0eec014800d002600e428286cd003600aa009c029001a14cc00380050bda070401386cd1116220c3fc8aa714122d9456c86fb0cc2004c00885eb002a007467c8ec2802b07040218011004e22042f68b6d04a635d41bd80f100ce064c2d5834b1c0e00fc264816b016a12dc077401385ca22042f6826102960b5c07e80450552097a006c0290776001c00285ed001a00e4366888511062a9c5b28013003e1fc4025801d00a2016402683c103be152c3af836d018e0c9c39a40138d9a220c5b28a09154e221401c8029077617b400a804b0522004c00e8059009a0c9c10d836d0881004e2df8301002500360028007001a007c012400d800e070444085ed04c2052c00683ff036200b65b685bf060203fc0054025838220440d98b5107fe06c200fc82d11123692009cb6d041e002c08183b7081a073c2128012802b19dc31f8084801b17b433b8078800b011c006800500ba014a002c029000a003401c80070d9a222c51e80310022178403785e10d9a220c5538431077628244458a3d15e20c1c30b863f005a00940d186df03aa09e43ad87650eae1d5404287af0fe61dcc330824d005e38dc6c085c304721ef41d884af006500360238029000a003401c80310d9a22144418aa716ca007c0da8014803f007402880591c2a1bec2da873c802b1b344418aa700820f5c1dd8a090946017437f827500b62eb2006c005001a21dc3668885155a047c4418aa70062007402881df0245003600288770946098400386050d9a22144458883147a2a9c50483bb006210c4006804b0b0233ac29f81d501821cf43ab8905162a11d43f985df07190036446883f11062a9c30b863f005a0034296806a801b1bec10c86610a06007c3164005808e0014014400980920022002c005000e1b340248883154e0024018804117b2012a004c1c70cc201b437d4005800a001c00486cd001a27844e1897f002a01cc03a401591c218fc65f80c91349003600486cd11062a9c0028007009e18fc01b800d002a01841ff806680e7180c07440098052001401880110d9a17844458a3d001201be6b9804a801300240038abf006f14cc31f86fb0cc217240c98406800b00dc002806980a201a2027c03100a233ac0254037800e00143028029006201743148076800b09840038605005200c400280510d9a222c44187f9154e33ac37d804b0cc218fc70786bb197e0d2c230802700c6177c1df4005806200a41dd8261000e181403d82f305e201bc01381a10bbe07fc025804f110a222c2c0803719d22c8442e8a3d0b7a3b740d480730eae001404f87ab10062f6c13581fd1d0101ee03b836f004e07fc4418aa70f161bf4025866100f318fc11a40779c1e01c4025803f0f162aa465a40758d9a220c504888b147a0eec4f089e7134a270c2c085df070a27cc33384550b8211f423d81a7120e1a2439887f5172101c626488df19e901be3028560800f001c023406d8a5a14cc035c02501050006000842680d3000403d40658002039a031c0011221017e00083e080bb000408e405980023e4202bc00106b9014e000835e80a300047a0404f800210a2026c00100ed012e00089e480930004123404780020cf2020c001132100fe0008966807300044d940318002277a014c00113d9009e00089a2803b00044e04013800214aa008c00112f900260048025041e0f6c00840078002001c4eb400d804a002417c806c8013005401282bd03e601f4033822f07fe01b2003c001000e277c0008009001e15e42ec8303000e1b2c442888b111e2c7c5908a3d0e8a2d844f2809b0c96004c4c8801d05a2058c22e8269062e062c0c2800d0495007600083030bb21b2c2bc800f013611e44428b1f13ca192c4458a3d11060d0431b873f11da06140d38ced0c3a1d62009c00100120c0c2ec86cb0af2026c23c81bf13810026000800713be000400480070bb21b2c4428b1f16c227b400085d90d96220c553888b147a0c742bc83c5110a2c8458f89910f921d94013801d1382351c575847b08fa004c39840278bb21b2c4418aa7111628f418e8579078a1f243ad87af111e1d144428b21009a0b440b18895075100762ec86cb110a2c8458f8c350bb21b2c4418aa7111628f418e8579078a1f243b28885163e1c941e4890f094617643658883154e222c51e8579078a2824442873d05d61bf414580e4802b1004321829480230f7c1db400980020c1c0038011090a277c4f685d90af21b2c442888b11062c7c590885d147a2a9c50483c5063a00742518027186a005445b87550eae01cc6f488030f5607b40148617004a002460d83350906027c0518a7701ca0b3417282cb00fa07d41178301076d002600085d90d96220c5538579111628f41e2831d141222dc3ab886b0eaa37a43e8876d110a2c7c5908c35111a20fc46e863b009e0f2420b82d304d6027c222800906763ca42b68b4501b21be40724029800227b44f2842911960cec5ed40158bb21b2c442888b147a220c553831d0af20f140678d190029009e00089df0bb2122200ec00113da1764365888b147a) (ReplayFast.packedGroup 4 0x27f008e00141818007000219fc129837b00061b344418b651d860072001c001000e001433f80fc8003001400780010d9a0c0c00e804b006211e43964001800600140078303000e00241dd80410096017c018803f0b021b3404d888511162234239848108fe2c8451e8b1b007209c4000803d004e177c22a800b0a06141c284800d002600440d18017054d004e30281dc801b05f431480928017177c366888d107e2c6c4418a09111628f402a81d70ba61702000c1fb0002029401a40018c0613140fd836f1c5604a41f1846d000100260028003001e0c0c0058041009600c400885810bc2068c087809b1116220c2398a3d141200e40048708801700140078303000e012c0188581001600e42398c768017181431480708007011c00580050e42003c1818007001a000c00e8039009614142978c59007e004c3a080308027007429783bb0b02209c3a888f70022018c172860504c20aa40f180c2801b002c0028303000e007423c852f001a00c40e0801900ca009c00887e30bd62234367400d800a0c0c005801d08f2003c02580070b02208c04d87510f8a1b3c03185b304f6015a005c1bf0009002613c837b01762df2002c047005200140068020800b00240068007000a204403440098052002400380050bda00e4005803b0039)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h27 h44 h48 h56 h58 h59 h61 h62 h64 h89 h93 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u90 := (R u26 Z1269 26)
  have u91 := (R u27 Z1322 27)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1069 6),Z1895,(R u120 Z2684 120)⟩,⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u27 (R u26 Z1376 26) 27),(R u57 Z2083 57),(R u120 Z2838 120)⟩,⟨⟨(R u93 Z616 93),Z3960,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u93 Z1575 93),(R (R Z2328 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z849,Z4090,Z849,Z849⟩,Z1751,(R u57 Z2499 57),Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3718,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3885,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1392,(R (R Z2168 u105 105) u122 122),(R u120 Z2891 120)⟩,⟨⟨(R u70 Z668 70),Z3980,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1632,Z2374,(R u120 Z3299 120)⟩,⟨⟨Z905,Z4110,Z905,Z905⟩,Z1786,Z2583,Z3512⟩⟩,⟨⟨⟨Z188,Z3763,Z188,Z188⟩,(R u71 Z1153 71),(R u7 Z1971 7),(R u120 Z2781 120)⟩,⟨⟨(R u27 Z480 27),Z3917,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u93 (R u89 Z1460 89) 93),(R Z2221 u123 123),(R u120 Z2911 120)⟩,⟨⟨(R u7 Z706 7),Z4004,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1661,Z2393,Z3335⟩,⟨⟨Z977,(R Z4130 u62 62),Z977,Z977⟩,(R Z1823 u44 44),(R Z2618 u59 59),Z3570⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3809,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u120 Z1207 120),Z2011,Z2806⟩,⟨⟨(R Z553 u44 44),Z3937,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1523,(R Z2275 u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u48 Z752 48),Z4026,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1721,(R Z2431 u112 112),Z3386⟩,⟨⟨Z1003,Z4157,Z1003,Z1003⟩,Z1850,Z2656,Z3623⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1076 6),Z1905,Z2688⟩,⟨⟨Z315,Z3861,Z315,Z315⟩,(R u27 Z1380 27),Z2126,Z2843⟩,⟨⟨(R u6 Z638 6),Z3966,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1589,(R u48 Z2333 48),Z3257⟩,⟨⟨Z858,Z4095,Z858,Z858⟩,Z1760,(R u57 Z2506 57),Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3724,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1122 7),(R u70 Z1944 70),Z2736⟩,⟨⟨Z428,Z3898,Z428,Z428⟩,Z1418,Z2188,(R u120 Z2896 120)⟩,⟨⟨(R u70 Z677 70),Z3990,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1637,(R Z2379 u112 112),(R u120 Z3308 120)⟩,⟨⟨(R u27 Z916 27),Z4114,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1798,(R Z2590 u113 113),Z3521⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3780,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,(R u7 Z1978 7),Z2785⟩,⟨⟨(R u27 Z493 27),Z3921,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u93 (R u89 Z1471 89) 93),Z2253,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4010,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1687 u105 105) u113 113),Z2399,Z3351⟩,⟨⟨Z981,Z4135,Z981,Z981⟩,Z1828,Z2639,Z3577⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3816,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R Z2034 u56 56),Z2820⟩,⟨⟨Z569,Z3942,Z569,Z569⟩,(R u27 Z1540 27),(R Z2297 u61 61),Z3200⟩,⟨⟨Z771,Z4031,Z771,Z771⟩,Z1727,(R u48 Z2439 48),Z3413⟩,⟨⟨Z1011,(R Z4165 u62 62),Z1011,Z1011⟩,Z1858,Z2663,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3706,Z35,Z35⟩,(R u70 Z1093 70),(R u6 Z1915 6),(R u120 Z2692 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3866,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u27 Z1384 27),(R (R Z2141 u44 44) u58 58),Z2849⟩,⟨⟨(R u6 Z648 6),Z3970,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1609 u64 64),(R u48 Z2342 48),(R Z3261 u125 125)⟩,⟨⟨Z884,(R Z4100 u62 62),Z884,Z884⟩,Z1773,Z2557,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u26 Z440 26),Z3903,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R Z1422 u90 90) u91 91),(R (R Z2195 u44 44) u59 59),(R u120 Z2902 120)⟩,⟨⟨(R u7 Z691 7),Z3994,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1644 1),(R u48 Z2384 48),Z3319⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z4120,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1803,Z2594,Z3546⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3786,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1191,(R u71 Z1994 71),(R u120 Z2790 120)⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3927,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,(R u26 Z1493 26),Z2263,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4014,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1701,Z2420,Z3373⟩,⟨⟨Z988,Z4147,Z988,Z988⟩,Z1834,(R (R Z2644 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3824,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u27 Z1328 27),(R u57 Z2067 57),(R Z2829 u56 56)⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,(R u27 Z1552 27),(R Z2301 u61 61),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z791 u112 112),Z4038,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1736,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3425⟩,⟨Z1034,(R Z1874 u5 5),Z2676,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3712,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R u6 Z1923 6),Z2701⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3881,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u26 Z1388 26),Z2161,(R u120 Z2887 120)⟩,⟨⟨Z656,(R Z3976 u62 62),Z656,Z656⟩,Z1614,Z2362,(R u120 Z3292 120)⟩,⟨⟨Z898,Z4104,Z898,Z898⟩,Z1778,(R Z2565 u58 58),Z3488⟩⟩,⟨⟨⟨Z162,Z3758,Z162,Z162⟩,(R u71 Z1146 71),(R u7 Z1962 7),Z2760⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3913,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,(R u93 (R u89 Z1455 89) 93),Z2214,(R u120 Z2907 120)⟩,⟨⟨(R u7 Z700 7),Z3998,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u1 Z1653 1),(R u48 Z2388 48),Z3327⟩,⟨⟨Z963,Z4125,Z963,Z963⟩,Z1812,Z2613,Z3564⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3792,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u120 Z1198 120),(R u71 Z2002 71),(R u120 Z2794 120)⟩,⟨⟨Z528,Z3933,Z528,Z528⟩,(R u93 Z1511 93),(R Z2270 u112 112),Z3098⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,Z1710,Z2425,Z3380⟩,⟨⟨Z999,Z4152,Z999,Z999⟩,Z1846,Z2649,Z3615⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3837,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u57 Z2076 57),(R u120 Z2834 120)⟩,⟨⟨Z580,Z3956,Z580,Z580⟩,(R u93 Z1563 93),Z2311,Z3231⟩,⟨⟨(R u1 Z808 1),Z4043,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1745,(R u57 Z2490 57),Z3434⟩,⟨Z1057,Z1886,(R u120 Z2680 120),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1071 6),(R Z1900 u69 69),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z312 71),Z3858,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u27 (R u26 Z1377 26) 27),Z2086,(R u120 Z2839 120)⟩,⟨⟨(R u93 Z622 93),Z3961,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u93 Z1576 93),Z2329,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u26 Z850 26),Z4091,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1752,(R u57 Z2502 57),Z3445⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,(R u7 Z1116 7),(R u70 Z1938 70),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3886,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1393,Z2170,(R u120 Z2892 120)⟩,⟨⟨(R u70 Z670 70),Z3981,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1634,(R Z2376 u112 112),(R u120 Z3301 120)⟩,⟨⟨(R u27 Z907 27),(R Z4111 u62 62),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1789,Z2586,Z3515⟩⟩,⟨⟨⟨Z189,Z3775,Z189,Z189⟩,(R u71 Z1155 71),(R u7 Z1974 7),(R u120 Z2782 120)⟩,⟨⟨Z481,Z3918,Z481,Z481⟩,(R u93 (R u89 Z1465 89) 93),(R (R Z2222 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z714 71),Z4005,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1670 65),Z2394,Z3337⟩,⟨⟨Z978,Z4131,Z978,Z978⟩,(R Z1824 u44 44),(R Z2619 u59 59),Z3572⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3810,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1210,(R u48 Z2013 48),Z2817⟩,⟨⟨Z556,Z3938,Z556,Z556⟩,(R Z1533 u90 90),Z2276,(R Z3103 u123 123)⟩,⟨⟨(R u48 Z755 48),Z4027,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1722,(R Z2432 u112 112),Z3388⟩,⟨⟨Z1004,Z4159,Z1004,Z1004⟩,Z1851,Z2657,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1077 6),(R u6 Z1909 6),Z2689⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3862,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u27 Z1381 27),Z2135,Z2844⟩,⟨⟨(R u6 Z642 6),Z3967,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1590,Z2334,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u26 Z860 26),Z4096,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1763,Z2541,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1124 7),(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u26 Z431 26),Z3900,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1419,(R (R Z2191 u44 44) u59 59),(R u120 Z2898 120)⟩,⟨⟨(R u70 Z679 70),Z3991,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1638,(R Z2381 u112 112),(R Z3313 u112 112)⟩,⟨⟨Z921,Z4116,Z921,Z921⟩,Z1799,(R (R Z2591 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3782,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1186 u56 56),(R u71 Z1988 71),Z2786⟩,⟨⟨Z496,Z3922,Z496,Z496⟩,(R (R u93 Z1478 93) u125 125),Z2257,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z4011 u62 62),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1693,Z2401,Z3352⟩,⟨⟨Z982,Z4137,Z982,Z982⟩,Z1830,(R (R Z2641 u113 113) u123 123),Z3578⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3817,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R u120 Z2043 120),Z2821⟩,⟨⟨Z572,Z3943,Z572,Z572⟩,(R u27 Z1541 27),Z2298,Z3204⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1730,(R u48 Z2450 48),Z3415⟩,⟨⟨Z1017,Z4166,Z1017,Z1017⟩,Z1860,Z2667,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3707,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1095 70),(R u6 Z1918 6),Z2693⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3868,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u27 Z1385 27),(R (R Z2143 u44 44) u58 58),Z2850⟩,⟨⟨(R u6 Z650 6),Z3973,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1610 u64 64),(R Z2354 u62 62),(R Z3262 u123 123)⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z4101,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1774,Z2560,Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z443,Z3904,Z443,Z443⟩,(R (R Z1423 u90 90) u91 91),Z2201,(R u120 Z2903 120)⟩,⟨⟨(R u7 Z694 7),Z3995,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1647 1),(R u48 Z2385 48),Z3320⟩,⟨⟨(R (R Z950 u81 81) u91 91),(R Z4121 u62 62),(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1805,Z2604,Z3547⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3787,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u120 Z1193 120),(R u71 Z1997 71),(R u120 Z2791 120)⟩,⟨⟨(R Z525 u91 91),Z3928,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1505 u29 29) u62 62),Z2264,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4015,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1704,Z2421,Z3375⟩,⟨⟨Z993,Z4148,Z993,Z993⟩,Z1836,(R Z2645 u123 123),Z3611⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3830,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u27 Z1339 27),(R u57 Z2070 57),(R Z2830 u56 56)⟩,⟨⟨Z577,Z3953,Z577,Z577⟩,(R u27 Z1553 27),(R Z2302 u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4039,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1741,(R (R u48 Z2459 48) u64 64),Z3427⟩,⟨(R u93 Z1039 93),(R Z1875 u5 5),Z2677,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3713,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R u6 Z1924 6),Z2703⟩,⟨⟨(R u1 Z370 1),Z3882,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1389 26),(R (R Z2164 u105 105) u122 122),(R u120 Z2888 120)⟩,⟨⟨(R u70 Z661 70),Z3977,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1618,Z2363,Z3294⟩,⟨⟨(R u27 Z900 27),Z4106,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1780,(R Z2566 u58 58),Z3505⟩⟩,⟨⟨⟨Z163,Z3759,Z163,Z163⟩,(R u71 Z1148 71),(R u7 Z1965 7),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z474,Z3914,Z474,Z474⟩,(R u93 Z1456 93),(R (R Z2217 u105 105) u123 123),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z701 7),Z4001,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1655 1),(R u48 Z2389 48),Z3328⟩,⟨⟨Z973,Z4126,Z973,Z973⟩,Z1815,(R Z2615 u59 59),Z3566⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3801,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1200,(R u71 Z2003 71),Z2796⟩,⟨⟨(R Z550 u44 44),Z3934,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u93 Z1516 93),(R Z2271 u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u48 Z746 48),Z4022,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1715,Z2427,Z3382⟩,⟨⟨Z1000,Z4153,Z1000,Z1000⟩,Z1847,Z2650,Z3616⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3839,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2078 57),(R u120 Z2835 120)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3957,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u93 Z1564 93),(R (R Z2323 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z814 u25 25),Z4045,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1746,(R u57 Z2493 57),Z3437⟩,⟨(R u6 Z1063 6),Z1889,Z2681,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1073 6),(R Z1901 u69 69),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z313 71),Z3859,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u27 (R u26 Z1378 26) 27),Z2117,(R u120 Z2840 120)⟩,⟨⟨Z633,Z3962,Z633,Z633⟩,(R Z1585 u91 91),(R u48 Z2330 48),Z3245⟩,⟨⟨(R u26 Z854 26),Z4092,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1754,(R u57 Z2503 57),Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3721,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1118 7),(R u70 Z1940 70),(R Z2726 u61 61)⟩,⟨⟨Z421,Z3896,Z421,Z421⟩,Z1394,Z2181,(R u120 Z2893 120)⟩,⟨⟨(R u70 Z674 70),Z3982,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1635,(R Z2377 u112 112),Z3303⟩,⟨⟨(R u27 Z909 27),Z4112,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1794,(R (R Z2588 u113 113) u122 122),Z3517⟩⟩,⟨⟨⟨Z190,Z3776,Z190,Z190⟩,(R u71 Z1156 71),(R u7 Z1976 7),(R u120 Z2783 120)⟩,⟨⟨(R u27 Z484 27),Z3919,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u93 (R u89 Z1466 89) 93),Z2251,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z717 71),Z4006,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1673 65),Z2396,Z3339⟩,⟨⟨Z979,Z4133,Z979,Z979⟩,(R Z1825 u44 44),(R Z2620 u59 59),Z3574⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3811,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u26 Z1286 26),(R u48 Z2016 48),Z2818⟩,⟨⟨Z560,Z3940,Z560,Z560⟩,Z1534,Z2277,(R Z3104 u122 122)⟩,⟨⟨(R u48 Z758 48),Z4029,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1724,(R Z2433 u112 112),Z3390⟩,⟨⟨Z1005,(R Z4160 u62 62),Z1005,Z1005⟩,Z1852,Z2661,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),(R u6 Z1912 6),(R u120 Z2690 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3863,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u27 Z1382 27),(R (R Z2138 u44 44) u58 58),Z2845⟩,⟨⟨(R u6 Z644 6),Z3968,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1593,Z2336,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u26 Z863 26),Z4097,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1768,Z2553,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1127 7),(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u26 Z433 26),Z3901,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1420,(R (R Z2193 u44 44) u59 59),(R u120 Z2899 120)⟩,⟨⟨Z686,Z3992,Z686,Z686⟩,Z1639,Z2382,Z3317⟩,⟨⟨Z931,Z4117,Z931,Z931⟩,Z1800,(R (R Z2592 u113 113) u122 122),Z3525⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3783,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1187 u56 56),(R u71 Z1991 71),Z2787⟩,⟨⟨Z507,Z3925,Z507,Z507⟩,Z1481,Z2258,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4012 u62 62),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1696,Z2408,Z3353⟩,⟨⟨Z986,(R Z4138 u62 62),Z986,Z986⟩,Z1832,(R (R Z2642 u113 113) u123 123),Z3579⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3821,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R u120 Z2049 120),Z2823⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,Z1543,(R Z2299 u61 61),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z787 u112 112),Z4036,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1731,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3417⟩,⟨⟨(R (R Z1025 u5 5) u29 29),(R Z4167 u62 62),(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1866,(R u120 Z2674 120),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3708,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1097 70),(R u6 Z1920 6),Z2697⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3875,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u26 Z1386 26),Z2154,Z2858⟩,⟨⟨(R u6 Z651 6),Z3974,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1612 u64 64),Z2360,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z4102,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1775,(R Z2562 u58 58),Z3481⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,(R u71 Z1142 71),Z1952,Z2753⟩,⟨⟨Z460,Z3905,Z460,Z460⟩,(R (R Z1424 u90 90) u91 91),Z2203,(R u120 Z2904 120)⟩,⟨⟨(R u7 Z695 7),Z3996,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u1 Z1649 1),(R u48 Z2386 48),Z3321⟩,⟨⟨Z951,Z4122,Z951,Z951⟩,Z1806,Z2606,Z3550⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3789,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1194,(R u71 Z1999 71),(R u120 Z2792 120)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3929,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,(R u93 Z1509 93),Z2265,Z3095⟩,⟨⟨(R u71 Z732 71),Z4019,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1705,Z2422,Z3376⟩,⟨⟨Z995,Z4150,Z995,Z995⟩,Z1837,(R (R Z2646 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3833,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u57 Z2072 57),(R Z2831 u56 56)⟩,⟨⟨Z578,Z3954,Z578,Z578⟩,(R Z1558 u29 29),Z2304,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z798 1),Z4041,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1742,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3432⟩,⟨(R u93 Z1045 93),Z1883,(R u120 Z2678 120),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3715,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u6 Z1925 6),Z2704⟩,⟨⟨(R u1 Z373 1),Z3883,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1390 26),(R (R Z2166 u105 105) u122 122),(R u120 Z2889 120)⟩,⟨⟨(R u70 Z664 70),Z3978,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1620,Z2365,(R u120 Z3295 120)⟩,⟨⟨Z902,Z4107,Z902,Z902⟩,Z1783,(R Z2567 u58 58),Z3508⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,(R u71 Z1150 71),(R u7 Z1967 7),(R (R Z2779 u56 56) u62 62)⟩,⟨⟨(R u27 Z477 27),Z3915,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u93 Z1457 93),(R (R Z2219 u105 105) u123 123),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z703 7),Z4002,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1656 1),(R u48 Z2390 48),Z3331⟩,⟨⟨Z975,Z4127,Z975,Z975⟩,Z1818,(R Z2616 u59 59),Z3568⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3803,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u120 Z1202 120),(R u71 Z2004 71),Z2797⟩,⟨⟨(R Z551 u44 44),(R Z3935 u62 62),(R Z551 u44 44),(R Z551 u44 44)⟩,(R u93 Z1517 93),(R Z2272 u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u48 Z749 48),Z4023,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1716,(R Z2429 u112 112),Z3384⟩,⟨⟨Z1001,Z4155,Z1001,Z1001⟩,Z1848,Z2651,Z3619⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3840,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R u57 Z2080 57),(R u120 Z2836 120)⟩,⟨⟨(R u93 Z609 93),Z3958,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1569,(R (R Z2325 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z845,(R Z4046 u62 62),Z845,Z845⟩,Z1748,(R u57 Z2496 57),Z3439⟩,⟨(R u6 Z1065 6),Z1890,Z2682,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),(R Z1902 u69 69),Z2687⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3860,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u27 (R u26 Z1379 26) 27),Z2124,(R u120 Z2841 120)⟩,⟨⟨(R u6 Z635 6),Z3965,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1587,(R u48 Z2331 48),Z3247⟩,⟨⟨(R u26 Z856 26),Z4093,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1757,(R u57 Z2505 57),Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2729⟩,⟨⟨(R u26 Z424 26),Z3897,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1395,Z2185,(R u120 Z2894 120)⟩,⟨⟨(R u70 Z676 70),Z3989,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1636,(R Z2378 u112 112),(R u120 Z3305 120)⟩,⟨⟨(R u27 Z913 27),Z4113,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1795,(R (R Z2589 u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3778,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,(R u7 Z1977 7),Z2784⟩,⟨⟨(R u27 Z490 27),Z3920,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u93 Z1468 93),Z2252,Z3052⟩,⟨⟨(R u71 Z720 71),Z4009,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1679 65),Z2398,Z3341⟩,⟨⟨Z980,Z4134,Z980,Z980⟩,Z1826,Z2630,Z3575⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3813,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u26 (R Z1290 u25 25) 26),(R u48 Z2022 48),Z2819⟩,⟨⟨Z563,Z3941,Z563,Z563⟩,(R u27 Z1539 27),Z2289,Z3198⟩,⟨⟨Z760,(R Z4030 u62 62),Z760,Z760⟩,Z1725,(R u48 Z2437 48),Z3412⟩,⟨⟨Z1008,Z4161,Z1008,Z1008⟩,Z1854,Z2662,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3703,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R u70 Z1089 70),(R u6 Z1914 6),(R u120 Z2691 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3864,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u27 Z1383 27),(R (R Z2140 u44 44) u58 58),Z2847⟩,⟨⟨(R u6 Z647 6),Z3969,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1595,(R u48 Z2340 48),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z868,Z4099,Z868,Z868⟩,Z1769,Z2554,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨(R u26 Z437 26),Z3902,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R u120 Z2900 120)⟩,⟨⟨(R u7 Z688 7),Z3993,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1640,(R u48 Z2383 48),Z3318⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4118,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1802,(R Z2593 u122 122),Z3545⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3784,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1190,(R u71 Z1993 71),Z2788⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3926,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,(R u26 Z1492 26),Z2259,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z727 71),Z4013,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1698,Z2419,Z3372⟩,⟨⟨Z987,Z4139,Z987,Z987⟩,Z1833,(R Z2643 u113 113),Z3598⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3823,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R Z2059 u112 112),Z2824⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,Z1544,(R Z2300 u61 61),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z789 u112 112),Z4037,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1733,(R u48 (R Z2457 u44 44) 48),Z3424⟩,⟨(R u93 Z1032 93),Z1869,Z2675,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3710,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2700⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3880,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u26 Z1387 26),Z2156,(R u120 Z2886 120)⟩,⟨⟨(R u6 Z653 6),(R Z3975 u62 62),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1613 u64 64),Z2361,Z3291⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z4103,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1777,(R Z2563 u58 58),Z3486⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,(R u71 Z1144 71),Z1958,Z2759⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3906,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R (R Z1425 u90 90) u91 91),Z2205,(R u120 Z2906 120)⟩,⟨⟨(R u7 Z697 7),Z3997,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u1 Z1650 1),(R u48 Z2387 48),Z3323⟩,⟨⟨Z957,Z4123,Z957,Z957⟩,Z1811,Z2610,Z3563⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3791,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u120 Z1196 120),(R u71 Z2000 71),(R u120 Z2793 120)⟩,⟨⟨Z527,Z3930,Z527,Z527⟩,(R u93 Z1510 93),Z2269,Z3097⟩,⟨⟨Z735,Z4020,Z735,Z735⟩,Z1707,Z2424,Z3378⟩,⟨⟨Z998,(R Z4151 u62 62),Z998,Z998⟩,Z1839,Z2647,Z3614⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3835,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u57 Z2074 57),(R u120 Z2833 120)⟩,⟨⟨Z579,Z3955,Z579,Z579⟩,(R u93 Z1562 93),Z2306,Z3211⟩,⟨⟨(R u1 Z804 1),Z4042,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1744,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3433⟩,⟨(R (R Z1053 u69 69) u81 81),Z1884,(R u120 Z2679 120),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3716,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1105,Z1926,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3884,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u26 Z1391 26),(R (R Z2167 u105 105) u122 122),(R u120 Z2890 120)⟩,⟨⟨(R u70 Z667 70),Z3979,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1624,Z2372,Z3297⟩,⟨⟨(R u27 Z903 27),Z4108,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1784,Z2579,Z3509⟩⟩,⟨⟨⟨Z187,Z3762,Z187,Z187⟩,(R u71 Z1152 71),(R u7 Z1968 7),(R u120 Z2780 120)⟩,⟨⟨Z478,Z3916,Z478,Z478⟩,(R u93 (R u89 Z1459 89) 93),(R (R Z2220 u105 105) u123 123),(R u120 Z2910 120)⟩,⟨⟨(R u7 Z704 7),Z4003,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1659 1),(R u48 Z2392 48),Z3333⟩,⟨⟨Z976,Z4129,Z976,Z976⟩,(R Z1820 u44 44),Z2617,Z3569⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3806,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u120 Z1204 120),Z2005,Z2804⟩,⟨⟨(R Z552 u44 44),(R Z3936 u62 62),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1522,(R Z2274 u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z751,Z4025,Z751,Z751⟩,Z1720,(R Z2430 u112 112),Z3385⟩,⟨⟨Z1002,(R Z4156 u62 62),Z1002,Z1002⟩,Z1849,Z2655,Z3620⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3841,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1375,(R u57 Z2081 57),(R u120 Z2837 120)⟩,⟨⟨Z610,Z3959,Z610,Z610⟩,Z1570,(R (R Z2327 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u26 Z847 26),Z4047,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1749,(R u57 Z2497 57),Z3441⟩,⟨(R u6 Z1067 6),Z1892,Z2683,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
