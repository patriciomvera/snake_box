import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2314781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 112163609419970) (lf 141302345474265)) (node (node (lf 87421443301523) (lf 138550679928886) (lf 87421443301523) (lf 87421443301523)) (lf 105564995944616) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 12684894365) (lf 136354877866086) (lf 12684894365) (lf 12684894365)) (lf 1116998273120780456) (lf 6107619411) (lf 1144045712696983758)) (node (lf 55528357437477) (lf 106115691405487) (lf 6510321741) (lf 141304224555201))) (node (node (node (lf 630829) (lf 3342687) (lf 630829) (lf 630829)) (lf 7315267629) (lf 127007083520195) (lf 7181459523)) (node (node (lf 18143619768329) (lf 119859653066816) (lf 18143619768329) (lf 18143619768329)) (lf 32989107339284) (lf 7315628109) (lf 495455339820105802)) (node (lf 10805829787) (lf 855787295844155546) (lf 47834326425623) (lf 17249018041)) (node (lf 56628540153895) (lf 9371810785588483047582) (lf 1135030266232406172) (lf 3211529))) (node (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 468418346611163204) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 7449747535) (lf 68726792478797)) (node (lf 53330676293661) (lf 68723839311901) (lf 136903762043081) (lf 17249050861)) (node (lf 1035923583082487970) (lf 7121298999747529801888) (lf 69825364418591) (lf 3227927))) (node (node (node (lf 237589) (lf 128654135607336) (lf 237589) (lf 237589)) (lf 12819226791) (lf 7969930299079227113608) (lf 127558852591782)) (node (node (lf 837756402579759250) (lf 139652607492186) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 16040845519) (lf 1135037413527748780)) (node (lf 1335331) (lf 1564735) (lf 122610379350171) (lf 141304358887647)) (node (lf 128105521160357) (lf 13356277955) (lf 140202699612319) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 125358017413317) (lf 8302034753247350751392)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 417811) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 14832607389) (lf 136355146301546) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 6107586579) (lf 1144045712428351662)) (node (lf 95119098552483) (lf 106115691372703) (lf 68725987057693) (lf 1157564759124213952))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 118211393151171) (lf 59930162520133)) (node (node (lf 252219172996677640) (lf 128655746220096) (lf 252219172996677640) (lf 252219172996677640)) (lf 1499191) (lf 15906480331) (lf 131407546245323)) (node (lf 10671579287) (lf 4362575931) (lf 51682885550102) (lf 141303956185305)) (node (lf 10847144907794660253730) (lf 292768064666533920) (lf 69825498701915) (lf 3195149))) (node (node (node (lf 10134659219) (lf 1245208) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 119310502125765) (lf 495453140528414790)) (node (node (lf 50031738707987) (lf 128657222615126) (lf 50031738707987) (lf 50031738707987)) (lf 3825655849) (lf 6375989319) (lf 13429720636300764741676)) (node (lf 10625756967207516225564) (lf 106115557187757) (lf 123709622395033) (lf 141304224653501)) (node (lf 26940786647049) (lf 9445602264933327044768) (lf 123710025195727) (lf 3195163))) (node (node (node (lf 1237015) (lf 139649252048936) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 1946378261) (lf 1835104) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 1513254010252525640) (lf 69826438324303)) (node (lf 2886000675) (lf 35738356211759) (lf 999920078253801626) (lf 140754603065566)) (node (lf 8560118009301034123428) (lf 1613893) (lf 8265145767599913156766) (lf 3244331)))) (node (node (node (node (lf 40134926082057) (lf 3293515) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064430763) (lf 56630151028807) (lf 9445746396616225063072)) (node (node (lf 118209782145171) (lf 126456320278586) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 5436448843) (lf 1049465172316979368)) (node (node (lf 4228128799) (lf 2064508) (lf 4228128799) (lf 4228128799)) (lf 279256166205571098) (lf 6241689621) (lf 6577340466)) (node (lf 94569275629730) (lf 105015911309487) (lf 123709890977997) (lf 3187075))) (node (node (node (lf 148439304618014) (lf 3219847) (lf 148439304618014) (lf 148439304618014)) (lf 11879686309) (lf 963883583378350274) (lf 486445941139456068)) (node (node (lf 119307280507017) (lf 139650862661696) (lf 119307280507017) (lf 119307280507017)) (lf 279253966913945622) (lf 14832738501) (lf 130857723322538)) (node (lf 14966579351) (lf 4094124077) (lf 122060287959238) (lf 2072701)) (node (lf 100617059377319) (lf 141300197744829) (lf 53332690001951) (lf 3326221))) (node (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 114912455614601) (lf 495452590436827174)) (node (node (lf 120407194837147) (lf 139652339056726) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023607) (lf 14027448519) (lf 130307900350637)) (node (lf 106113677893785) (lf 139100906021021) (lf 1117015867454570648) (lf 16980353213)) (node (lf 3837174995301750325256) (lf 5033730115) (lf 140202833862871) (lf 3211553))) (node (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 1369129474381430828) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 4093878293) (lf 126459138850916) (lf 4093878293) (lf 4093878293)) (lf 136902151184567) (lf 123709085556937) (lf 13503516619794991923246)) (node (lf 11476967587) (lf 69823350956063) (lf 1810525) (lf 140203706269886)) (node (lf 8560118009301034107016) (lf 6778560579) (lf 53332690051153) (lf 3244337)))) (node (node (node (node (lf 110512261243017) (lf 3277149) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 12027664488512367419458) (lf 6778806307)) (node (node (lf 963870386419859607) (lf 138550948364346) (lf 963870386419859607) (lf 963870386419859607)) (lf 3422855189) (lf 6241787981) (lf 61030211084331)) (node (node (lf 6375596059) (lf 139654889193596) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 50583038361620) (lf 16913465572)) (node (lf 1368103) (lf 140200551866527) (lf 139103053766813) (lf 3260675))) (node (node (node (lf 13825851550) (lf 105563317338136) (lf 13825851550) (lf 13825851550)) (lf 15906218149) (lf 1035945575865442498) (lf 15906709733)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 1695823) (lf 1941613)) (node (lf 53328528793625) (lf 4362575917) (lf 122060220711062) (lf 8389361724)) (node (lf 127005338427555) (lf 141300197728441) (lf 52232909938719) (lf 3260687))) (node (node (node (lf 172051) (lf 119858042454056) (lf 172051) (lf 172051)) (lf 16040468655) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 128657491050586) (lf 102815008776339) (lf 102815008776339)) (lf 4362543145) (lf 14966972619) (lf 139104127590573)) (node (lf 864779649745649816) (lf 1135012671898730668) (lf 423388948615282762) (lf 8523726942)) (node (lf 128105521160359) (lf 5570617411) (lf 122610245099727) (lf 3227941))) (node (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 129206509478091) (lf 57731139051561)) (node (node (lf 10537361557) (lf 138553766936676) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 712787) (lf 140203773485263)) (node (lf 2751766563) (lf 69823216672815) (lf 8389369947) (lf 141304358969569)) (node (lf 10994736874783114616866) (lf 11953940561512800755778) (lf 436900847076114464) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 1026932878649893058) (lf 141302345474209)) (node (node (lf 100615582834835) (lf 139650191573046) (lf 100615582834835) (lf 100615582834835)) (lf 450611) (lf 129206509461699) (lf 136904835915977)) (node (node (lf 14832378013) (lf 138553901154406) (lf 14832378013) (lf 14832378013)) (lf 1116994424628641944) (lf 5839151171) (lf 1144045712696983726)) (node (lf 6778331173) (lf 106115691405471) (lf 8389402717) (lf 141303956119745))) (node (node (node (lf 147339658756124) (lf 3309923) (lf 147339658756124) (lf 147339658756124)) (lf 4094009381) (lf 118211393167559) (lf 7181459491)) (node (node (lf 252219172996694036) (lf 123158187999296) (lf 252219172996694036) (lf 252219172996694036)) (lf 30789681315860) (lf 14027432139) (lf 495455339820105770)) (node (lf 10805829783) (lf 103366643761306) (lf 51682885648454) (lf 16712016089)) (node (lf 56628540137507) (lf 1581121) (lf 1826911) (lf 3227913))) (node (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 468414498119122952) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 5302214727) (lf 68726792478765)) (node (lf 53330676293657) (lf 8389107757) (lf 119311441666201) (lf 17249050845)) (node (lf 1035927981531652258) (lf 9445602264933595545776) (lf 105784551419033653416149022) (lf 3277079))) (node (node (node (lf 86321931657363) (lf 1376296) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 8781650092566125297862) (lf 1957999)) (node (lf 2617548835) (lf 35738356244535) (lf 121510733373595) (lf 141304358887615)) (node (lf 128105521225897) (lf 13624713411) (lf 140202699579599) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 118209782161559) (lf 119859250413626) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 8117414157133615939732) (lf 138554169589866) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 2287666513556575436826) (lf 6241804357) (lf 811091)) (node (lf 125905424130211) (lf 140200686117047) (lf 8389369933) (lf 1157564758855778496))) (node (node (node (lf 13691617436) (lf 3309935) (lf 13691617436) (lf 13691617436)) (lf 11611234469) (lf 127007486173379) (lf 59930162520101)) (node (node (lf 88520954929289) (lf 1572928) (lf 88520954929289) (lf 88520954929289)) (lf 34638307680279) (lf 14027432133) (lf 130307900137643)) (node (lf 12819095707) (lf 35738222026797) (lf 423386199232135190) (lf 141303956185273)) (node (lf 96218610196643) (lf 292768064398032928) (lf 53332690034719) (lf 3244301))) (node (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 128106595147973) (lf 495453140528414758)) (node (node (lf 10404224882845128286226) (lf 1753174) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655833) (lf 7449731143) (lf 13429788191944845393964)) (node (lf 106113677910169) (lf 106115557187741) (lf 136904298930329) (lf 141304224522429)) (node (lf 2066251531580122365960) (lf 9445602263833815416992) (lf 140202833862875) (lf 3244315))) (node (node (node (lf 30238247673875) (lf 102266795671606) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 1663051) (lf 57731273498697)) (node (node (lf 2214830101) (lf 136354475212896) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 1513262256791076940) (lf 69826438324271)) (node (lf 3422871587) (lf 35738356211743) (lf 122060556427418) (lf 140754603065534)) (node (lf 8560081976655523119240) (lf 4899512387) (lf 9371954918371161194654) (lf 3309867)))) (node (node (node (node (lf 145138219417609) (lf 3178833) (lf 145138219417609) (lf 145138219417609)) (lf 1053944579064422562) (lf 56630687899719) (lf 6913040483)) (node (node (lf 118209782210711) (lf 128655343566906) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 5167996997) (lf 1117020816129196200)) (node (node (lf 6375612447) (lf 2080894) (lf 6375612447) (lf 6375612447)) (lf 270248416591036442) (lf 6174687300) (lf 2072825)) (node (lf 125355601207458) (lf 105015911309471) (lf 139103322218715) (lf 3195139))) (node (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 1035941177416278210) (lf 486445941139456036)) (node (node (lf 119309428007063) (lf 117661166649416) (lf 119309428007063) (lf 119309428007063)) (lf 252231819058266134) (lf 15906480325) (lf 1071986469458493610)) (node (lf 14966841503) (lf 4094124061) (lf 122060287959190) (lf 68726792364093)) (node (lf 127005338443943) (lf 141300197744825) (lf 69825498701903) (lf 3162383))) (node (node (node (lf 1677893651) (lf 105564391079976) (lf 1677893651) (lf 1677893651)) (lf 11879702699) (lf 128107668906183) (lf 131407277777095)) (node (node (lf 102814874558611) (lf 123159932829786) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 14966989007) (lf 139104127639757)) (node (lf 123705863938201) (lf 139101174472877) (lf 1117015867454455960) (lf 1153060608667254972)) (node (lf 3837174995301750308872) (lf 5570601027) (lf 123710025162911) (lf 3277089))) (node (node (node (lf 47832447000599) (lf 119858981978166) (lf 47832447000599) (lf 47832447000599)) (lf 97318524526761) (lf 12175328513094859710530) (lf 57731273269289)) (node (node (lf 6241361941) (lf 128658162139236) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 114912791199944) (lf 140203773485287)) (node (lf 11476983971) (lf 69823216705591) (lf 6510321755) (lf 141304359002361)) (node (lf 1400875) (lf 5167980613) (lf 53332555735073) (lf 3277117)))) (node (node (node (node (lf 11275534473) (lf 3342685) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 12027736546106405347394) (lf 7181492323)) (node (node (lf 963870386419851410) (lf 139650460008506) (lf 963870386419851410) (lf 963870386419851410)) (lf 3825508373) (lf 7315529805) (lf 59930565173291)) (node (lf 4228112407) (lf 105015911211163) (lf 6174572564) (lf 2039929)) (node (lf 56627600613411) (lf 140200551833775) (lf 139103322218701) (lf 3326211))) (node (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 1646665) (lf 130307766132933)) (node (node (lf 7969822190145161576596) (lf 128656283091016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168998) (lf 5436465227) (lf 68726792478821)) (node (lf 53330676293663) (lf 4362575901) (lf 123709622509769) (lf 68726725247036)) (node (lf 127005875298467) (lf 141300197728417) (lf 69825364451407) (lf 3293455))) (node (node (node (lf 1946361877) (lf 123156577386536) (lf 1946361877) (lf 1946361877)) (lf 11745452199) (lf 128106595131529) (lf 130857454854342)) (node (node (lf 120407194820755) (lf 1785946) (lf 120407194820755) (lf 120407194820755)) (lf 4362543129) (lf 16040714443) (lf 1135037413930598604)) (node (lf 1008894837821505688) (lf 1135012671898730652) (lf 423388948615282714) (lf 8523726910)) (node (lf 128104447402121) (lf 6644359235) (lf 140202699612375) (lf 3309861))) (node (node (node (lf 10256632915856673923090) (lf 128655075131446) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 97318457409704) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 12684861595) (lf 139653278580836) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 745555) (lf 140203773485231)) (node (lf 3020202019) (lf 69823216672799) (lf 6241869853) (lf 141304358969537)) (node (lf 102816082665643) (lf 112713432342723) (lf 53332622835744) (lf 3178821))))) (node (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 125357748953282) (lf 141302345441441)) (node (node (lf 118207768879251) (lf 105565599039546) (lf 118207768879251) (lf 118207768879251)) (lf 483379) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 12684861589) (lf 139653412798566) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 5839151123) (lf 1076488969238724782)) (node (lf 6778363941) (lf 140200686117051) (lf 6510321693) (lf 1157564759124410592))) (node (node (node (lf 1417373) (lf 3309933) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 127007486189767) (lf 106993846205060452603936802)) (node (node (lf 252215324504653832) (lf 125357211287616) (lf 252215324504653832) (lf 252215324504653832)) (lf 32988704571412) (lf 13758980293) (lf 486447590205374506)) (node (lf 12819112095) (lf 104466155389082) (lf 51682885648406) (lf 16712016057)) (node (lf 56628540203047) (lf 35738356260897) (lf 53332690034775) (lf 3326217))) (node (node (node (lf 5570224147) (lf 126454038577176) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 468418346611163144) (lf 1892455)) (node (node (lf 50031738724379) (lf 125358687682646) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 6375989323) (lf 68726792429645)) (node (lf 10625612834976808796184) (lf 8389107741) (lf 136903762043033) (lf 17249050813)) (node (lf 1384489) (lf 9445602264933595545760) (lf 105785658228184424664121374) (lf 3326231))) (node (node (node (lf 10470203538) (lf 136350717116456) (lf 10470203538) (lf 10470203538)) (lf 16040583343) (lf 8560262138234951729288) (lf 130857387475110)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 53331750412361) (lf 69826438324327)) (node (lf 2885984291) (lf 35738356244511) (lf 122610245001371) (lf 141304358756543)) (node (lf 128104984289417) (lf 13624729795) (lf 140202699579551) (lf 3162411)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 47833655337027) (lf 9445746397716005126304)) (node (node (lf 100615985488019) (lf 123157785346106) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 1053962173398221003) (lf 1117020816129425608)) (node (node (lf 1302559) (lf 139653681234026) (lf 1302559) (lf 1302559)) (lf 279256166205636650) (lf 6241804309) (lf 811059)) (node (lf 125905692565667) (lf 140200686117039) (lf 8389369885) (lf 1157563659344150720))) (node (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 12684992683) (lf 127008023044291) (lf 55531981545509)) (node (node (lf 119307817394327) (lf 136352327729216) (lf 119307817394327) (lf 119307817394327)) (lf 30239992635415) (lf 14832771277) (lf 131407411765419)) (node (lf 14966579355) (lf 35738222026781) (lf 122610110881991) (lf 141303956054201)) (node (lf 100616656707747) (lf 292766964886405152) (lf 53332690001999) (lf 3260685))) (node (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 110514274869385) (lf 468430992672604198)) (node (node (lf 10404368998033204142098) (lf 136353804124246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639543) (lf 7449862223) (lf 139104127639781)) (node (lf 123705863954585) (lf 139101174472891) (lf 136903761928345) (lf 16980484317)) (node (lf 3837174995301750325284) (lf 1597507) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 47830433718291) (lf 105565330604086) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 58829979623499) (lf 57731273498665)) (node (node (lf 4093911069) (lf 138553498501216) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 114912858317001) (lf 69826438291535)) (node (lf 6644129827) (lf 69823350956087) (lf 120960977551514) (lf 140754602934462)) (node (lf 8560118005452542083208) (lf 5167947843) (lf 9371954918370892693662) (lf 3178801)))) (node (node (node (node (lf 145140366901257) (lf 3211601) (lf 145140366901257) (lf 145140366901257)) (lf 1417261) (lf 56630687883331) (lf 7181475939)) (node (node (lf 819742003801809042) (lf 1523770) (lf 819742003801809042) (lf 819742003801809042)) (lf 4094058533) (lf 7315497035) (lf 1117020815994978472)) (node (node (lf 2080595991) (lf 138555109113976) (lf 2080595991) (lf 2080595991)) (lf 279255615845777434) (lf 6174687252) (lf 2040037)) (node (lf 125355869642914) (lf 140200551866551) (lf 123709890977949) (lf 3219847))) (node (node (node (lf 1695903) (lf 100065759117336) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 1035945575462789314) (lf 468429893160960036)) (node (node (lf 119309428007061) (lf 123158724870216) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913847318) (lf 15906611405) (lf 129758144315562)) (node (lf 8191210140627843104918) (lf 8389107771) (lf 118761685827734) (lf 8389492828)) (node (lf 127005875314855) (lf 141300197744817) (lf 69825498701855) (lf 3211535))) (node (node (node (lf 1677893651) (lf 109962437656616) (lf 1677893651) (lf 1677893651)) (lf 11879702695) (lf 119310502125705) (lf 131407277777063)) (node (node (lf 120407060603027) (lf 125358956118106) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 16040730831) (lf 139104127639725)) (node (lf 123708011454621) (lf 139101174472861) (lf 1794139) (lf 2089087)) (node (lf 128104447402149) (lf 6644342851) (lf 140202833862863) (lf 3326241))) (node (node (node (lf 47830836371475) (lf 123157516910646) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783085) (lf 12175328519692063703115) (lf 66527500738633)) (node (node (lf 6241624093) (lf 1867876) (lf 6241624093) (lf 6241624093)) (lf 136901614297257) (lf 123159329751244) (lf 131407411994831)) (node (lf 93469629776035) (lf 69823216705583) (lf 68725987057755) (lf 141304359002337)) (node (lf 58827831861283) (lf 6778593349) (lf 53332622934096) (lf 3277119)))) (node (node (node (node (lf 13423018121) (lf 3162463) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 113812943986883) (lf 6913024067)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (lf 4093943829) (lf 6241755205) (lf 61030076801099)) (node (lf 6375596055) (lf 104466222637226) (lf 1761367) (lf 17249018089)) (node (lf 30239724216359) (lf 140200551833759) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 44535120453701) (lf 15638241477)) (node (node (lf 7969822186296669536392) (lf 1638472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954168982) (lf 5436465223) (lf 59930565189709)) (node (lf 35736342732825) (lf 8389140541) (lf 136904298930391) (lf 68726725247036)) (node (lf 127005875364007) (lf 141300197695665) (lf 69825364451359) (lf 3326223))) (node (node (node (lf 1946361877) (lf 125355600674856) (lf 1946361877) (lf 1946361877)) (lf 12819226795) (lf 128107668971721) (lf 130857454854310)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 8120705081) (lf 14966972615) (lf 1135037413930598572)) (node (lf 1008911880453079196) (lf 1135011022429847708) (lf 414381199000682522) (lf 8523595838)) (node (lf 128104984289445) (lf 6644392003) (lf 122610245099679) (lf 3162407))) (node (node (node (lf 10256777031044749778962) (lf 1490998) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 105564995961004) (lf 129206375243971) (lf 136904835916005)) (node (node (lf 14832345243) (lf 128658296356966) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 680003) (lf 140203773452495)) (node (lf 6778298403) (lf 96111964126363120197550110) (lf 68725718605901) (lf 141304358772929)) (node (lf 129204361732267) (lf 125907571876035) (lf 53332488618016) (lf 3195205))))) (node (node (node (node (node (lf 141841429446674) (lf 3227975) (lf 141841429446674) (lf 141841429446674)) (lf 129204361715875) (lf 125358017388738) (lf 9445746397716005191888)) (node (node (lf 100615985504407) (lf 109963645616186) (lf 100615985504407) (lf 100615985504407)) (lf 417827) (lf 129207314768067) (lf 128108608430249)) (node (node (lf 14832345237) (lf 1917034) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 6107586627) (lf 1144045712696787118)) (node (lf 10773348923201055662114) (lf 106115691372719) (lf 68725987057741) (lf 1157564759124410560))) (node (node (node (lf 1679517) (lf 3342701) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 127008023060679) (lf 1876069)) (node (node (lf 252219172996694024) (lf 126456722931776) (lf 252219172996694024) (lf 252219172996694024)) (lf 32989107224596) (lf 14832738507) (lf 495454789460115498)) (node (lf 14966595743) (lf 1548349) (lf 47834259308566) (lf 16711884985)) (node (lf 10846928735012546469922) (lf 292768064666533936) (lf 53332690034767) (lf 3178765))) (node (node (node (lf 3025491222364862709779) (lf 128653061865496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3154468903) (lf 468418346611146760) (lf 61029808136231)) (node (node (lf 50031738740763) (lf 126458199326806) (lf 50031738740763) (lf 50031738740763)) (lf 4362543159) (lf 7449731147) (lf 68726792429613)) (node (lf 10625756950164884652056) (lf 95509714830349899919622172) (lf 136904298930377) (lf 141304224653533)) (node (lf 57727649128487) (lf 9445602264933595480224) (lf 123710025195735) (lf 3162395))) (node (node (node (lf 10470228117) (lf 138549740404776) (lf 10470228117) (lf 10470228117)) (lf 8781505959783715651750) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 2214830107) (lf 128657893703776) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 53331750395977) (lf 61030076833839)) (node (lf 6644080675) (lf 69823350956091) (lf 122060556427466) (lf 140203773386943)) (node (lf 6789194545579406164104) (lf 111063963566275) (lf 9371954918371161194702) (lf 3195179)))) (node (node (node (node (lf 13020446866) (lf 3244363) (lf 13020446866) (lf 13020446866)) (lf 1053937981860438178) (lf 47834058006599) (lf 9445746397715736690848)) (node (node (lf 118208171532435) (lf 125356808634426) (lf 118208171532435) (lf 118208171532435)) (lf 3691405331) (lf 1679437) (lf 1117020816129425576)) (node (node (lf 2214846487) (lf 2031736) (lf 2214846487) (lf 2214846487)) (lf 279256166205636634) (lf 5570600981) (lf 679987)) (node (lf 125905692598437) (lf 140200686117023) (lf 105181121531399715726917660) (lf 3162371))) (node (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (lf 15906218155) (lf 127008023109831) (lf 59930162274341)) (node (node (lf 101715094462601) (lf 138551351017536) (lf 101715094462601) (lf 101715094462601)) (lf 279253966913945638) (lf 15906513101) (lf 130857723322570)) (node (lf 12819095703) (lf 68723839311931) (lf 122609976533143) (lf 1153058409375531192)) (node (lf 127004935774371) (lf 106115691421881) (lf 69825498701911) (lf 3293453))) (node (node (node (lf 84672462880915) (lf 100066832859176) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 128107132035271) (lf 495453140528185382)) (node (node (lf 102815008792731) (lf 138552827412566) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 14027448523) (lf 130307900350669)) (node (lf 123708011454623) (lf 139100906021037) (lf 1117015867454570696) (lf 16980484285)) (node (lf 3837174991453258285064) (lf 4765294659) (lf 123710025162959) (lf 3178785))) (node (node (node (lf 30238650343447) (lf 109963377180726) (lf 30238650343447) (lf 30238650343447)) (lf 1369121227842879528) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 6241394717) (lf 139653010145376) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 123709085573321) (lf 69826438291503)) (node (lf 11208532131) (lf 69823350956079) (lf 122060489179290) (lf 1153061708313116862)) (node (lf 8560118009301034123400) (lf 55530505150531) (lf 1843297) (lf 3211569)))) (node (node (node (node (lf 145140367032329) (lf 3342673) (lf 145140367032329) (lf 145140367032329)) (lf 3288703019) (lf 56630687948871) (lf 6778806339)) (node (node (lf 963857191877664914) (lf 136351925076026) (lf 963857191877664914) (lf 963857191877664914)) (lf 4094058517) (lf 5436448837) (lf 1925227)) (node (node (lf 4228112411) (lf 139654620758136) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 5503483924) (lf 2072805)) (node (lf 125355869667493) (lf 140200551866543) (lf 139103053766861) (lf 3227907))) (node (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 1035945575865450695) (lf 486445941139210276)) (node (node (lf 6789122479188201341064) (lf 125357748158536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 8707854109071898132676) (lf 130857655943338)) (node (lf 1318945) (lf 68723570860077) (lf 999917878962077846) (lf 8389492796)) (node (lf 100617059360931) (lf 141300197744801) (lf 69825364451415) (lf 3244303))) (node (node (node (lf 1946329107) (lf 117659019165736) (lf 1946329107) (lf 1946329107)) (lf 12819243183) (lf 128107132035269) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 126458467762266) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 13893198023) (lf 139104127590605)) (node (lf 123708011454617) (lf 864795044787617948) (lf 51133398278171) (lf 69826438225983)) (node (lf 128104984289447) (lf 5033746499) (lf 140202833862815) (lf 3178789))) (node (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 120410416455883) (lf 66527500738601)) (node (node (lf 10805813403) (lf 136354743648356) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 123159329751240) (lf 131407411994799)) (node (lf 1351717) (lf 69823216705567) (lf 6241869901) (lf 141304359002305)) (node (lf 10994520702001000833058) (lf 6778626117) (lf 53332622934048) (lf 3309887)))) (node (node (node (node (lf 13423149193) (lf 3318163) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 118210990497987) (lf 6913024035)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 32989107339300) (lf 7315497029) (lf 61030076801067)) (node (lf 6375858207) (lf 104466222637210) (lf 52232641470535) (lf 17249018073)) (node (lf 56628003282983) (lf 7084410014100092207262) (lf 1135028616763637916) (lf 3178761))) (node (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 57729259970569) (lf 15638241445)) (node (node (lf 7969822190145161576584) (lf 138551887888456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352037526) (lf 6376005711) (lf 59930565189677)) (node (lf 53328528777241) (lf 68723839311917) (lf 123709622509721) (lf 68726725247036)) (node (lf 819750800968704162) (lf 141300197695649) (lf 69825364418639) (lf 3211543))) (node (node (node (lf 204821) (lf 126455112319016) (lf 204821) (lf 204821)) (lf 16040452267) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 16040714439) (lf 1067481769849749676)) (node (lf 1008911880453079192) (lf 1135012671898615964) (lf 122610379350219) (lf 69826371108926)) (node (lf 101716168319113) (lf 3615931174303144902723) (lf 140202699612367) (lf 3211559))) (node (node (node (lf 10256777044239291965458) (lf 136351656640566) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 105564995961000) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 10805813397) (lf 1884262) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 679955) (lf 140203773452463)) (node (lf 3020234789) (lf 106115691405495) (lf 68725718605853) (lf 141304224751809)) (node (lf 102815948431523) (lf 125907840344261) (lf 123710025113761) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p2314781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2582583c4270a712c1629d8530960700640604af58d5615b23dac0f707891ea62c486e900621ed441887a915ea1b0c360802296030ff41f34aff825a0c7a57ec20306391ece3d9803095f708bc1074af98b961db255ec4131579295e2098a568b13162457bc3450e712bd639b8735068a0d0c2c3802295e7094412782ae95e30dec577c5b50eb9016e02d834505412bb607982a08f5f008c40f87ae95d716dc280852295d3041c3044ae7850601cc16582b295cb05541e347938f26001a3ffc82d0ffd2b8e104831c8ffb20c43fe4ae18d16153439745298dc61d5c2944adf809603e403245298a52102c32f4add82e2065256dc17306392b66205865a95af00642a680be95ab068c30f864a95a71a2c2a0872e95a31b943ac481389d2204c0184acf8b521d62566c20b06392b2e20f85349593168c3ac4ac78bb61dc2562c12101ee056a55ecabd0c912b0e345872e958315d439a4abf89060f9a55ec70b0a4d1b76192831d01f6253a36dc6db00521b72401c82f10052aee0da82ba957306d44fd4ab785160dcc1874ab5926a1d6c559c36710d92ac60dd82c2955f104c2944aad80e614a2540c58915021ce2555c37b155317043ae4aa78b3616740154aa58ae616a452041df83c2077c23443b187720ec415d4357804e00a41ab4aa38cd21932550c389010e0af254fc893065e22a254ec61310552a6e1b182ae9533221c4458a9789f6257a54ac39d0ed92a4e142828310d52a461ce85e50ed92a3e309861511f91ece41787b2951b0f8c2454a8b8ee21da41c2878c951300c403d87b910521f0a543c285053d2a163b9876895071bcc3b449878306261a529c6130cda294a540c0ed0bed29fe30d86e5149929f614182cd056129ee1b0875a945f002c0268a2e94f3017c28d4a77801610b404a853894eb06644fd4a738dc61ac2538c183054529be0d7865c94db1b8c3ad4a6b86ce1d6a534c6150c65299e158896b055d1ede3db803094cb104c2934a638c461c42530c77713d9297e00580df145d29760b9820e94b71c243574a5985ee02fa52bc61b0c912956141829e874b0e942fb4a53830618d2528c6b90c61293e02f82a2949b06843254a4b85061c42524c183053d291e04582ef017d291627c8a089487014451b4a41828617da51fc069147b13e42924a3b80e6149251cc4f90a2528de27c8514827304e42fd4a3583761992519c1bb0cc128c62458566945f122c2b74a2d86ce2672515c6e50c9128a62d78758944f1b943254a258d761cda511c4fd09fe24fa510c6150d7a0fdc3184a1f85161c4250ec6e30cb5255e14182b28f2720c43c947958f2a0fc44ab4949929200c250dc0730a4d286635386a3092a11c250bc6e513cd285602d82a0934f017c4d34a1385ba0a14194829e8f4f1e9c0114a11866a1ce2507c5830e69283633a882a92871b8c3ac47918f22250a505c4fb140528262098522940f1aec39a4a0589f2280e02f851494030cf439c49ff80be0a82415c3f50c611bc601886f10f76207c415480b905e202a1adc3e3094a101a1acc35b004a0d624fec1b503dd0d4e1aa835293f70bb415d49f982aa167430549f78ed21db41c7897e93eb238c29e88c493e712c420349f185be0044054485f93e222e433c885e93e319ac336885492ab16644aa49ef88520f9a4f6c38b0ed927ae212865a93d3102c33249e786da1d6a4f2c1990cb9265619e899493c70db43ae47f580620df43dc88290fe927860cc864e937b12fc4de481d905e20723dec8210f3b00c43ce87bc93bf0cd418749dd8dda1d624edc0df06492766213853493af184c38849d58c2619224e9c6130c9927461bf82bc939f06d432e49cd872a0c7a4e5c5af0eb927262f189c78dfa1da24e2c4270cb5270e377875a9383098401c49bf8b6617ec4dec4c10eb126ee29d85329373171c29949b7884e14da4dac6e50ca11f1e41787c693671d74266875a936317443b649af806203343da87c990621f224d6c3b9063d26ae29184cb0eb126a62db875c934f13e428b49a5865e1ce24d1c5d9090a15ba4d0c34d063d1b6636c802a933f06d415f499d8b521d724cdc5dd0a71266617a82be86a70d4c01549978bb614e24cac5750e711f8641687e09327105c29184cd0c9126462058522931f109c3304807905a201a4c6c61b0e21262e205864893130a1419a829e930f0a0c16482a2930b0fd431a49838c2618ca4c0c4fb0e2125fe26f897292fb1bfc4bdc4df007125e610586b692ef06bc342866092eb1aec499497384ca00e24b8c6150d4d25be254856c92db07ec190496b80f201dc4b4c1a3034a24ae495800692cf0e642f2877092cb037c2b5496387e218c24b0c0730561257e1fa851292bb0684157495b8e861da24acc767063d255e3c98006927b001c0c2893c92ab165c0154953872e0c924a8c3511275253e35886b7047612a4015494d84c205d24a5c17702e925263da894780461e543d449458f2201644a1c78f000d250624386b4927f001c49ec0230f1e20bc3d348138f6620bc409493b8daa1b4c0154939890a24de2ef8566926b0dcc3ad4933867a1cda498c4270a6122d61fa88b4925f1074496c48107cd24ae018879310621ed2494c7b50061249e028804e924b0f8c3574923811614d2490c1b50cc1247e173884e923b0b3416e886c9237243c47a866911fd) (q (ReplayFast.packedGroup 6 0xa140c1867716ba2e0e151850f8e16143c31a40e78eba0d9c1ba83771416039a5c0cb8111be24542d4875d14920d841b38a0b110222bc42682f116d52e065c085a917052e160bc817f14452e065c08b838e2623725c0c75d06ce0d841838713166622b45058b6d1095282e2b98a0a96ff13f427f8790969b0a144338859169a1c5c42e4b4d8b521d741ba837709f62d325bec08b01752dee02f88328a1314243cb4b7986ce1d725bbc6cb0046209a5bac43d0be92dce045853296e31884283871096df067c0cd892a96db0bbc5b5c08b05792da6198817f053d2d9e2d488e886132d0c184871711be23b4467891909f215cc3ae837706ea0d9c28a805f01cd2d9620988bc96af0dcc1584b5389be10c25a8ca3b10f9179e33e865a8613179c1838308953318cc49486bd128d226e1bb888b86ea25223fdc6150e210326064893e89231efc03d430986120d8444d8491111a223c44588890ae613ec2d2851307ea0fc428a806100b2130e2ad84c30ab112463fd8b511532124446988c109f22d72248c4fb092216944668b5310ad2d4647188c50b4a235254ccb5516b616945a847fb95322d5c47188c511aa0a1427c85730e22148c3fd85f496af2d5c46688571182230c170818309f62d125abc4f9092213e45ab8b5d90b223745a9c18305c22d12248c2850e2212443b44a99953223d2003c3f9000e20023fdc3db097a14542898059087a125c3fd4a9996aa2d745a844918c261854248489b9686226c54c875d16a52d7e142871091372d0c3ae889a95332d0c5aa8b5115321d7447d4a998eba2d5c477430986121db45a18b5f111a223c44588890ae613ec54c8513146e156c2ac843b07e2018402c84c38a46149426181150e22032c1438b638f2e1f2a261c6130c32130a5afcb5f0e2623e23fdc3f90ff6200c3c8861f08352d863e087b696bf2d445a18b5516bb2d5c5adc71311d92d660a2879b0fa52d5e2b984fb050a1c442898a370ab2184c30b861907ea016429184c38986106c003880896ab1c4c4674b518e26237a5a2c2850e220a8c54386170c32018402c83310f221e9c44bc58109770fdc28943098eda0c22248c8e50de6239a184cb4316a60c24475886511ee237444b8823115a0a140c18b3316a20b141778a4f10950c265a98b4309762d4c5a18309168a0e8c24882c505de1d741bb8375050a2d5442d885d10ae21642808b4c96ab2d5402f82a30306238c46288d50ae628da5aac84101ce20fa5a9cb43122e23ec47788691136234447081830a0215cc17082850a261c441fb83f10a2a0a7c2ad8619007e03a4198893e89231244475886511ee237444b8823115a2d46411857303061d741bb837516a20b7c073c4fb0ae617d42fb89bd0f5a1f4c0a280e70ab52d462fb8137078a0c9c5434491892212ee446888b111215cc27d8acf0a2a156c2ac85250eba17d42fb80eb007e045406584bb04a21f24494449189220b8442d885d10ae216414285010eba0ddc1ba8b4d8ae61c4428a855b0ab2185c30c85f5007e12ec495449186121d743ac837706ea0a14248885b10ba215c42c85010a4615cc2ac85250e22132c289851507a200f434ec619125512463ae837506ee1d641428b4d11c6231446a85010a4615cc3888559099617d41ee869d09222d3e49487dd08e52d36142875d06ea0ddc33b8183053e0c9c1998331078a0f0c09b8269039a066416080691692234c4618b4b89f614925a4c5f7137e16044a443098612228616e82e110a50c263ae836710a6228c452889f114213e41844b4785c20b344274b4594921d744388875109e21dc43984f905c20c2614281830ae60a7c184855a90470ca44114b4396862d1446985b711852d162d485af11812d0e47788d10b4a23825a0c28b055d2cfe2f18b3d8bca00e2269c4d309ba119a59dc20b0db92ce643d86bb10ed2cde12f826302e92cd60dc8664966721fc44b8a49122d2cc601b84d90d6e20441064b2f89ba13641f3409982620262596c4d309ed289e30d8a269647025429a4ab396461d745248ab296532ca448686bb11f52cae09680e09653243459088fa964f2a3c592c6bb0c612c8e44289e310d52c8630a86309633241c35d88f494930dcc3ae45eb806617b22f3c5eb006a179a4d0c131012d20c604882bc846b09ec11a82290d6120be01380e08a431c443268521056520b635788110dc106460b881909053060c4c44823850a0b64524481f890e0f9a408c6af045e1ada0c8c22b032120360c089828ff30dfc4d047e784a62c62011c7f90045001e3fc80068fab1fe43ea47c58ff21f123d2c7f90f4900c640f80308fcb207c40847ad90521eb23cdc8290f351e6641487988f2f20b43cb47d9905a1f623e0c82d0f811e8e41687a28fbb20c440647bb90621f9a3dcc82f0fc91ec641787dc8c4b208c31240318f7600c23d6c7b90061008e3d880228f571eac011479b8f5a008a003c79b000d1e663cc80068f2f1e5c0034b1f8c2a260254ec66b15392a8e3098aa2936b186c4da4ae185fe2b8256bc2ff15ad2c761778aa093f31e044fc4add84562b72546c4a515192c6e29e85308faf184c30e861f0f1f001c0c3878f105e1f5a58cc22904f92c5e0a182db07512c5608485a1162700a41af4b11803202fa587c42f0cc92bae2098aea961b12143574b0b890a1bd43574b098596) (ReplayFast.packedGroup 6 0x218a55ac5af10ae0d841b38b6d10a509ae13589af9096243a466c1f30d61212e3ae836706ea0ddc5b48bd1169109ae0738ab50eb61b8c2d785a3050a09ac1998bd1061a0c3c48a884b119a07cc061808b0ad615bc29c87470b2e0f9426b86b1091509ae2d985b5050a2ebc19482d9074e0c3c1358555173a26ba5d7c555121e235617088d5175d2f461708b8c956b16bc4658bd1058a2ad41778848956b1d5c1b385b30b6a168c55a4bd186c22dac4244337866e1cdc10d830c979f0ddc1ba892889cb13942078444979b26f4265844496af0a2c5ab4bc9865e2c5e0a183a881cf2c5c0738bc91797234c2bc8a10979327640734115822a010c0664bc7823604440534bc5823e16b44944bc3807a14142924b59928e24a42d98799137a161c5ac85fa97832a1c5ae8179127d2efe28280430a492c5e0738b1713b223ba58bc0e7162e27645dec285066a1cdc186875b0d721a640f986e30d62239a34fc69f03f12ede03082a4969b15145b94b1781ce0d841bb837306ea0d9c5a689d910b621d44518bb705be210458b8875066a1c544718a110ae2162c2c6884111460bc439b8a250d8e239c3d387b309720af415d8b1d010617b42b384871777003c0db803897731534341872e976f216c38a882911c526ae2df89aa976b132c2914bb38b7e27725cfc71510852d365a689d910b52d361ba83770aaa276447587c785c20a1419a8a110e6e2da45438b8d054212840bc80590a1a1e9c3d587970e221f1c3dc8621019a07e418949d98b0628423ccc5b3173d0fb63d983ed125101563d98929170e01545cd851480ab017402a83ed8f4e0fb43c94795884e199234ec1cb0e2218d414887948397186430b879281cf039c0e588ed11de216c34e88a306520b645c08b4c8d3b1c4c38b88e303060a142aa88eb05c22e0419383330546016402f88410d3a1d743ad85a3099a1e6446189d910ea2d8408e82b08f33133427c85c10e22186430b879893b32c74177808b0a720af415f840b070e06644ec8aa311c91a76475867706c20ddc1b9837510ea0bbc1e18269039a066416080690116230c27c85250a4e1c442df83db0d39072e0e5891097632e1c5018b9b89fa13fc3c94b4582e6083258bc2fd0a8a2c740458533057a17641c38038922f2e9c50948d596ba2e340bc8ba717360ddc1ba87571691072e0e580e68be3066c00a81ce8397072c2f8486986522c5a312c4f911a117c643485f10e26245a2f8c2e1168a23520e5c713039618944328b470e2e2ec42f8875c9203022c48045f190ba0b8c41985a30b5e215c04585390a66102c2a188550cea0fd422085f10a26146c385829b13092ec61718833058a0d8415e80690116215c5cbc5af147918960e582c50e260b2417082d905be22b45cb887f109618943ae49d9974214e4484c5d9007124062a189d88c4b168c2d78625119a0e1c1c4808b0a7225fc3ad82bf174224040e086e5007205cc48484850d6d2e862178038972f212c43f83610c4a0af4034808b147a23325b7c3f50a2d18962d78b6b1199072e38982850aaa2e5c1d188630c4a243c5c68b5d0546016402f8b45175e0ddc1ba8b490b6616bc5cc87b3125200143cf87cf0fda1e9c5c381450bfa139c00a82710396074c0cc8b6f0cce1c5c46288f1131e22da5a4cba1028a2d225d7c2850546017c02c8b5d171a1d6c3ae85b50b662ebc5cc87b312521e7c3e787ed0f4e1f245c38145019a17f418a84e702d2005413881ca975f0914125824f03960c540e680cd0cf61f2c3d18014975b030c2b54bab87ea19e4289870b13092ea6122824f039918961d182850aaa060c0bc817f171a2e6c5d3875706ee0dd45a48ba1028a017c5cc89bd13ba1ba42fa8581170a1ebc1eac7110a2e0f543124ba78eba16cc2da875b171a05e41428ba702fe05e40c182850b022e1c5c287af12521c4437586ef049618941ea830d053a145a5d3cb9d0f3213f42898ba587aa1c423ccc7990f2e1f343db80cd04960c525d1c7b312521e9c5c383f70a352e6e5c687590eb616d42d9837517331ecc3db89290f4e2e1c1f68b9d0f2d2e5e3898b99172e22b45cd8b45850a060c33b8b8316892ad65ae8b8d050a1d6c55a83750f661edc49487cf0f4e2e1c1f68b9d0f2e05e4151805f1072051404585fd0a66139c2a1889c973b13fc02c851487db13f41f68512972f15545cc83670eb60ca45ce85b30b6a0a145cb4b6185622bcc5b0807c973b0a143ae837706ea0d9c5c68b5d16922e845ce814497431f3c3e887b3170e2e7e4de85f4973b017c151818317371c5c4524b99850a1554429836706521d6c3ae85b50b662e5e5c682a1061e0c3402c88e0972b0fd428d4b9384021ac25c8c329171f04ec1d44b8d850a0ccc5c5c06105412e2600881d0953318543758a989703060c5434b5b830618da470c24b135d0c2626c8a8c81cf039c476830911c223aa564c6e31591238642d88d311c22d3638b88e29117187430f892a818f13ec289855b0ab21d743ac80c70926131c44548e185c213ec14281830e222da415186170c32018402c87910f4e12ee2bb84ba86132d6c073c0e710d2246447084fb0e26245c170830911ab1c5c47d430983062d12073c309169a2e0407385a911a92e1e2c28581128d2da61708b5d850a2da2073cb4d01ce23565ae88d50e2e237a5aec2e10e36))) (q (q (ReplayFast.packedGroup 6 0x31161bd82b1023a1d72621c03f0195310606e856a987f0dec03782b08fe716a43ae855b06c2030c18f4347868e1e6c3f94c3d87ea269a4fcc54b13f130ee263847187a211c261cc0790a492f4602f8bd0986f0e1461ac34d06392e4612c827a95df0d945c8437786ee2bba619c4fb0a2903b61d580ed074d30c63ba8768985f30b41d480ef01d628da616c0f501e228da615c5430a651b5e0ab860b0c1a152436b4c29866a1cda613c1b1070e0b02612c18506720a7a611c37915e61d6a610c2090d6118a63148734983f18b428b4c1d8a220a8a534c67714d118a638886290a2529a60c18a68983719dc0c186329833185c30c8790982f185c30c893e982b162c49f4b6d88ca2db42344c138d0610c2608c3850ef61db2607c061181b0fdc1f8893e981713e451d4c09825215aa603c12b073d3016093815c98071b1c19f873e980306145344bff8da21b3c0154bfd8342187415980770f2d2fee20a841712552fe62b98a0297ef017c28b4bf587c210e25f9c31f045a0c92123c24702d207da5f8c70d053d2fbe1ca831c97db15ac2b78109094e00aa49ec17d12792fae1a186c70e6d2fa630c82870e212f964a38b5c97c31c4415882af0c3a01ac037896897a30cd41504bab8bc61bf43b84b818efa26c25bec12901292d76264811f1251291e158824d056527e60ab80c0935f16ec4ee49458a021c4244dc5bb0eb1213e50188428f8f13ec2ad45038a061c423dec07f10c5031e0b3818680ff01fc02a80c71136213c3de854b10920b7c3e347bd8b461f1c16c82df115621243c181570f7a182a3e3c33514221cdc2c5858d16ba1ebc41287c710521b223e3c2850f8d226e3ae884f86c20dcc1b3887d11560bc43c18715057623d441482df1092055c1e483c504aa1f06119827a818f01fc0638335050a243c1708b8116d2284439b884f09421ebc41286c90f821f1e18686990eb51f0650883350e6e1284170884f06ee0dd444d85bb0f8d031e063807e8f0f055c3c340c7921e1d741ba837716d22f443e38579018d1ef62b88a108f0f0bbc5be46d985b627fa36bc4cf09e5100e22583e10805170e3de85c28d3b0f9426b843080ff090403f424b8c461e5a120c713122101fe431824b04821e1c03f80548aef1b5c36c450f821e052203fc285121e244445e82e100fe168c5f488cb0e2e23d40c182a30a1e14fc02f88488a1f0b840c1867b060e143c46d8bab130a15dc30b8619128901fe48782e1117a0e8c00f85ef0eba29243ac837706ea21f434e88cb13f2212450a89af0f661edc3e787c1029201fa4fcc1570a7e291a34ec7590dc622f427c85230816104c5f288fe848309045f089108a1f27e42c98be70ad6053c070804d13710906487891105c20e8c21d828516d21c5c47a81830cee0a8c02f850f00b21a743d087ef002a073e0e981cf048209c25f4c2e1050a16dc27c88db0b261c5c47a81830cee2e0419387530e221ae430b861916b60fdc4a24be78b26171c3054be38046205a5dbc28506662eda4a2c28516ba2e3415189450f4d092e1258bde96e30fcc2bb851284972f8c142890f11560d9c1948b5d14260a84187830d13661d6c0bc8119007e03a412580310f5a24a43c987eb0f9a07e45b880cc97cb196c38b869497bf2de4455478780aa2f7c5f0878697c70b8416c88ac97c3243c17088ab06522e0438b88f4926314ec4984bdf8f0224425eec2250e6d07463618736814302840e84bdb82860eaa5ecc61f0336192a58bc367162d2f5e3d187aa80ab01544894bd589f6144a206c40d01cd01f601e807c80ab01544744bcd89f2264202ac9d900a92f2e16f89fe945b1c5447a40e78a06148a02ac86300aa039c5168910977b13e42914a2d8efe2ef45164a598116151452c43db87b6106a5dec55511560d9c19482d90eba1d6c4d98b8d07a92ebe35787470acd2e162a08930945b236c51688aa96db134427a4b4989ae122a475cb490acd015602a8b6d13b223aa5b6c05516da216c5e58555177a0ddc1ba87c696db276402a407f802227c4053805300fd27a60cc89e8969304b42b64145828a1eb43e94ab58bf612642fb49af8cf600445e648e1837a199246ec1b70575213e142884e80ab0154474484b8cfe27121eac28505420c3c186805902322382135c3f30835015613583d510c626bc5058baf11ba16142c0805490670ccc15043d58b52236a135c26b1066218c42585850b02243c02ac05f05be1d741ba83770eb20a145b482a3030605e402a87af13ba1ba45c283d4909f0ccc576484b8b0a243c3ae836706ea0ddc5b48b48906715c414285a30b6a16cc42588650ad6030c427883305c6017c1508331170e2f3c55a484f8b6616d44278ab58eb60c54187821904962e1c494484f86e62ad4427484b96da212a599c4a1128d212e2aa890f0b66212a48bc329061d23561db8b6a90972da45c38bcf11a909ae183826b122e2924599884f175e212a48bc2850b6a16cc2d7891710ca213c5a38373126a2e745b08b4115e6017c50189290546058c5cd491796da15544878ba711ab0b8448b88d4974f0dcc43e426b84d62e9c4318baf8eba0dd41bb8baf121d2f4e0bc82a2975f1e6402a4ba796da218a50ac285066628525b6c55516da017c16f8285174e0a8a5b6c3750b6616d4487805580be0b7c1428b69054605e402a426b84d6) (ReplayFast.packedGroup 6 0x36ae099865d0cb613744e04da9890e11fc06b80df005625340074da78af21cd26d2c6e51a4d368e3ae87590ab2094426386f09b4306e40ba4b258c2a2c926cfc48708613676209866b8cd627526cbc4a7091536462d285f49b1f04bc1cf4d858ade159c07e80e092f71c5438985310a66364c38e8d911afe36044bd84d71a4a0f942348d970ee204bc4e08d5f0072097412b8d85010a00640078175032e00a411c8d8f0915361629883e509ae14cc6c987210e3a1c543898d8500362df400481e90ad606542538d9b804a16826cbc7130a6214cc6c98d9112f60f9426b877b04821d8c6cb803302521c142b586ad0ae20c946ccca111129365e01c86fb04be122c0138029094e0d7c2b5831d1b2b01340704d938eda35843b44d918482234c3bd8d8c859f0b3c1b18bc89b1f1dc4358812f04ba00e26c6ca011155362e12e86b69b13184c324866d10c5234e2c1857911a5361601c800f1b0a02526c3c08500ca0302226c44d08a212da6c2cd5f11b925ee299877b04821c54389856f0ace04a402680fd162a03844bd8d870846107c6c280389b0f1c546b2c8f511fe33ae54e88bc92f72c646b28ceb12f5361600783971b07081418e4d81894615bc2b380fd095a1682251c4cf094613d26bfc35b0ade159c07e84b10b4135f60d882ba9937017c16d8c9a82bf05740af80ff003202f26bdc2090db935e6082835e9aef184c6484d7589f2275a6b9c39b1ad535c61c78399115e0ca444c4d6f8bc635b637c87689ad71bec3b54d6984ca1c126b3c4230a61358e3bc8d631361359635c86af1631358e29e85d10a661da42988d61825e25fa6afc39d1abb0e6c01c4d5b803207c26acc26300713006049853280ff071403f49ff85c627fa3dec7550f792c9e34b8b268e071afc60047018e0200dc38144c38a02130a66ac70d19a901fe3aa807e97a30a145e84c4d85d231326abc2db18992036336880c966313845984a2b8c3628aa6aac6f30cc9309e1768c26968b096c5a24d2589ae34925bec04d16f9354e23284d108d127ae4f5803894e301345384d5191021c4c43f4d4f8c422f026a6c32714a9352e2d485750be935261ca82ba9a8f002c0704d4580be0b2c1504d438b6627726a0c36d199d262e4c584609a7f082c3584d3d835a0aea69dc00900c90eb62b2831e84870ea41d6824304dd34e63bb839e9a6f0e2c4fd4b0985062c2269ac6b90c6534ce35c8a0e9a63088411383ac9a5f128424d85fc843f087c1374ba983062ea2696c5b51a570dc43ae4d298c26192a693c6130cda2932692c3e50865348e07783a89a431d7408d85249a3f0d0468ec58d0e71346e19f873704420eb268cc58b07e6144a68bc2d1056934561fa8a389a2718a41fc4d1199b20ea2687c79d10421712686c2251949342e1fc87970082145a684c0710b8214925dac4cd1769341e1b789c29a0b0cbc39b4d03890e159a680c01701512486340892099ff1f3c0a34cfd8cea261267dc221074d076616181d9057933e606f832297c71aec31940eb81d62f8c2744cf781be15b267acadb037d2f4e1438bd299e7030405f804901352b6656c8526943b28743ac4bf588ce2fd42344cf188720f943574cef8d5e137c1f3435586aa24ea676c20b0d6925363548239129a1b72675c3970df61dc2674c5dd01b615aa284c4b5021200aa283c5070a11339e07b80e299cb0a443884ce38b522b3c28983f707ea1f1c3ae87990bea045c128881299c306cc32e4cdf871e1db266ec77719b71bfc1c6876a99b31d6c4d98c83048a24a266bc421001d3356639828d0f2d334e01188270d9133463158bf093af0a0c4eb4ccf85060b1c1574ccd828216142fb40e7879e039a5d8c05f028632e419c80a917621e8400b4ccb821203f41904cc98b6e1d62663c0fb01c13316081815a94ab0b3452a4cc38b820dc43af4cc18b5e17d239fc33d0e7d24f61fb83f1127932fe29384c90a4932f627c8517030632e41f882a3054e1c341448c2d0c661e5c11387aa99770bb41bf8aba997305f414382a2996f01cc0514cb580be19e2659c0930579308637b8c2099631bcc3b54a718252025a33cc67914e10ce619c8185054d32be28085a50a4532b62ee8532995701a41614ca980e216e451e418184da06040e64ca781260b0a652c05f054d317662e81c09947017c5ca4c5d84c63172650c785078932762808c9c94e3060c538870d1309327e372875a993b16dc2924c9b8286028a64cc79f0025325e1b88948992b14042d2852494cb13e45324c938b0628e2648c4f90e21323e045853f0a69323627c85269917159c644c4e10d5d321e37c85df0ee132161538287038a061a641c11102261d72640c25704f931fe02f8c6a98fb0bbc04589d098f7022c29f89b898f30e543b84c7785de055c1e04c758ae21cd2639c28f09fe1c42638c3f5141a1c2c28b4c6f8b061ce2636c5790e7131ae27d85790a2931a61cb831c98cf0ce414f821d843a0e9a331c1b30cc5011e02c804698cb0cec0a083a898c708241924bd797ae004a630c4c90c91317e2c18a0098bb096c3584c5b84ca0e824a9c20912a531662bc8a0098af0cf41d34c55841e0c8a629c283058e0dac03c82b097170cec5c5440f8b7e103c2914c518eba26cc2e14c4f8b4a28ea626c33d13fd261e02f8986989706fc3324c498ae21ce2623c6e90f65)) (q (ReplayFast.packedGroup 6 0x22044678b091099252e214800e8ecb013404b43af92161b94481435786b60d5c733894b0e3a0d5c1ad8e670ace252c73b8ea107d21d941bf83af0f020edc2b68adf0072176472f8e75017611642a747658ace252c3b28ea10f16172401c4e8f832608f24a5c94b0ea5312e3428c4a9ccf399c73bc35706b60d841cb85670b4639ba456c91d10fe0b1c456435786b60d5c7478e76875f0ecc1d787529d1f0d6c7508e8e9ccf0d6c750836107d2199c74f8e670acd3a7e1ad8e8f926e00e26a3c28519210d5e1ad856d1d1e159c7398033071a1d943a9835701f6351c203404b80963a7a747c35b0ace39cc13082650b960fa43338e8f151e2ca2747c8fb0cc9399e2d184009653244458c8e8e905f1014204800b105d115e22b84ab081123ee22583e108091006200875d123110063ae8b2884db399c00688fb04da19047538eab007203740998569151a11fc10584010d6219fc3844eab84c23aa610281749d4f0e5c479c399007109b647d8e67001a0fa41ad84050896159c099826d00722cd44794ea596322442479c13300720e5c10289c111e5252e18b856c91e70d84676894b11e53a8e47f8c9f120d23ee31e88fa9d1b099412e86b091f70034203835b004e3a32479ca8f0cce18d447988fa9d1b3a34750c133025615a2746c0091d193a7e07c80e09d3b015444a40ff817a02fc07f80649d37186c3254e9991ca2244453886910893a5e44a88ab11d221a44244e9589f2232a711c38b1c453a4e27c88889d23116422585309d1f18c473887349d1b03842b64e8b921a246459388fa9d132ca448c48f3951e1d6c31a88f30dca23c273ec9191cfa23ba743c90311ca231c1d28df49d0b246446785af11d93a0e48988cb0b5e23a2740c91311fe289c4834e7f8a462d965b288fe951f2a3c479861b11e1399e31e8e669cfb160c2894e7b99da1c042714a69920e218c47a8a69121d399e733835b1ced39e62c188e89cef39cc2b34e759092269c4654e738b460d847374e718b06238a737c75d122539b630a86349ccf18f47334e6b926639a639a85831145399e2ef8e6586b6159a731c63d080d2f861a8802a91172f8438883791115398609781290649397e094804d01353976481857911ad0d76013802906b9396e3348d28833f067c373864a9cb309dc1c383c89c8728e428984fb118138f614987109c571bcc3b84e21835e38f25ebc65b0cca1a040df408f811e14e20a0c14102862f5a064c6810cb9031606280c8967b0e742eb8770845b04b41928aff045a083a2f1ce210bc638ac3b28761167a06f41618e430a5e2cd2715ce210bc617947158e559aba1daa715ce210dfe2cfa710ce2b1c423952715ce351c560e6c1ce8ba09c5738d43b886591ba9388671087711c8a2ac472385389c430e6c1ce87631c562e840078e211caf0ae43324e559392357c3b64e5383620b0a728c39d0071393e0d882c09c930bcc7244e4d8baa30c2710c03908523882046c39d011a0b0a725c1b5131d39261ce80870581391e216800e9c8b024c7124e43994e37547128e3b001d329e1ce8ca69c8310bc71fc391072600e271ec6810cc138ee21686649c730bb44cf4e3786fe0c7a136c4e1026625ca0e9c21d04da074a71ac0910a7138ce37b86f5007138c63ec87aa9c5f179404986590a7138b6243820c9c5706ec01c86fd161d38a64d2830f175b15c45d6427d83de07b4118827c814b0bac00880a49c4f06f41cd82ba9c4b1bf437f80389c471e343b44e21967e14e2302c0bd016e03dc0ae86050ed137662e68dd89c3f0be40ab80ba99b3095413d4c5785f60f0c1e28279020600aa623c6eb188d272e17789d0874b16bc2c18739074a272a599c56b0ace035c23f802a81df0cf462b83a9126628041108cd901de2cca57ec34f15f90b5e16b883905a220d216bc2e905ae21b26c8c5731b212d4e32e8b530cc1081e10380389c3b199432e867f0861386e37f876a9c330d2c1a4802a9c2f19fc4f54e1586a20d3c0154e1386fe0aea708c75b13661bc267dc22719f50876111821c9c1f07fc18e4e0d8ed61db412f8e0b89c200e247bce0b11f21c4c47b4e0b8e2e1c5448a4e0989fa13fc4b44e07863a0c7c1018e0581ae00aa701c669030a260c113829e9c03184c334863097c718545f14dff846e06526fec5df0bc200e26fdc76b1ab20b0a6fcc91306da22aa04cc52f013137de305860f095a13ca6fac5af1be713e42c18a290b1217dc50187990eba320c12881449be31a0c231845f0a9a006a6f7c93b0d6137b629885390a8602526b0c2bf0cc2358432e4deb89b637a62b789970ace379e07e8d9495ff04cc57f4de58016002420380290329083635a86af04be08326f1c3631bc30b445334ddf84ba08326eec4d707ca12226edc00d0906083a6ecc47f00561654068856a9baf1a1432e498f8d0e263a6eac0910585062e0c58b369ba700cc01b84310016025a6e8c6ff0ee1338e2b984fb19c536560948d949b9f19d41fa84409b9b19fc32e4dcb81ae0c8a6e4c5cf1acd371e099812b0ad537160ab860e98871ee43d341198aba156408c8c429b8707cc11e4dc189f2287a6dfc08f001d36f6097804e86eb0dd44e14dbb85fe2c0a040c081001d36e6391871d0c0d36de0988133057936d60d889fa9b6715046924db18d76283a6d7c08f01b6013a6d6c1bd0cb9) (ReplayFast.packedGroup 6 0x2cec59b80388cab06ac133444b8caa18f4225815b1ed209b45468c378b463bf2546ce0503fe0c741a783490d1e0fa43338e8918aa3c2c0cc81ad120a1d62225c15b151a035c06e8f69001218f432a826d07d21a3c346845908b6112c76f8ef30bbe172c01c82051eee30dc0ae80651ef33bfc78fce5f1e3d3dde54680dd1de6177c01c82051eeb0c74739c3271ce53da67ba815a9c0b159c2b584a51c0924363338ef51ed92416456890518aa1d6c7b28e9b10f60db44544905920a243448c8f691d353dd674f8f7386122ca667b800e8cab056c136865516163084594820b1ee300e4737c0dd06492ca631e815b001e0d6c67b48fb89ba138433246558c7a056c13683e90cce101c202835b11f600a43438cf711d6159c0cb8655001e3dbc2d185d90b9213845948665146a2b6c1a68f591cdd3dbe75481b9007119562ef800f1d5219546f24f6d83fe05d27b5c28310f93afe3b6876b0bbe2cdc38241d583aa099a594cb291d7d3da648987571ecf03bc4554f65914e0db443c4f6383fe00aa7b0c9071d3623fa7a2c20b06492ca659486151e893d7e4738a2911913d7601c81b71d513d6e605884c9d7f3afc47c4f599bf221f22b4c0dd0b9a15a27abc5cb0acd3aa675480389eab33b40074f538d5e3c6c3844f518c7a0d6a733cca1012d17ae01b85ea972306f415d420d9672399a0adc20d0c7a1014345815b1d65296e78d8c8b14b5056e5c8815a9dcb19f4341840497231c4c106435d914e0d8c43c415b84da083457c83e90c7a101c20288fb004e00a422c868b1dbe3b943bd876d0ed60d742f08b9107860f1c17e815a9dcb3d447a58ee49e4f3c9c4674f5195f239e673c89109e3b3c744814af98ef22be2106c63d04193d3e2d18f129e5f0cd47974f4d810e00e27a5c895134a22aa7a4c5c70acd3d1e0398b569e8b242c4648c9311cd3d0e142898c9e8324d443e4f3f809a003a79ec8990b06223273ec6251cf9328609881290ad1078e65081e3078d322e2428c8a9e7709d411e4207840e3b22644c48519113ce61b388949e6f00d478485dd0ad53cd679985cd1e1215aa799c4850b92159a764c6b11ab23b22546c56b0ada177c5464a1b9196212443e8b6514350c4e46189a7108107e6189830f049207e2798ce65061d3c1e01c80d51e0d3cbe19e88848f6b03ec3da4f2d83ae0f02795c1b705853ca606a800e9e4f160c4614e7587860f1c17c8ac49ccb22ac1b1887c9cc7145c07985129bcb00e459a800e841b27cc106803511d62a3423f8e62841b08346f240498092003a106c9f306b608342b34de593e609b47328de50b9617242e38a8d0ada39d43478a8f1dfe3c8e5498f219d2a1c4273ac5a3080e00e40138d951dba3c526f2c71913e639942d1826d1e461a34347845908b6101c1ad80270ada3ba477e8d9501c20fa42ef85db00723794790877704ee1dac13181e705f239d2791cf23080a3c963438e9c9e471c644f98e650bbe176c546856d1dd20fa420384050072009c22c845b19ba3654790c15d1e3f02e473a4f1d8b06239278dc6af04be1ad278cc2cd05c620d2783cf0700553c5e4558b7911293c564898f1390fa3c4652488949e1f1b8c3ac891283fb07f4787800e841b27cc203835b004e00a41064f0f835605d273bce7710f93c364d3884c9e1706240ba4f0980661c247754f078df63c160fe86b09e07036c0074f018c2623fa77fcef900713bf64898efb98aa1d6277cc1b105760b0c17987649def1bfc0d986649ce73a947394ef38ee23bcc2b34ef583323a02200c40112253bce26d8a8c9de30cd41894eef840e1ac2776c2010d6908362b68b2b00120832775c0d101b63bac0154ee98ace3ba42b64eeb9726003a5ddcbbb05753ba6096804a964b1054291440188022c9459c4edd837a0b0a59cc89906e62202592cb3906e62c944474b39967221da592cb2511252ce643d8b3916413b3e447836711493b0e6ca81d89d7f23147388a389c170d8c4524c5591fe1b9448349098b92138a136c63d04d9115e12e825704790d5e1c88c5484db0d5c76e826d07c61ad47468925063615bc0998e0a84db09b4258840908b2115c76e83e107c60d5c2b883e91d863afc7678ee90e0224247608eeb070200e42ec84e29dd725541a783a104ba14c42b0832292130e444848ec09d9f3b0476785309dd33b7c7604ee784061ad2772ca39119d3b0e0998ec29dc72df429b4909872624242984ee18bb63b7c4bf87689dbf176c2984edd84da3b6e31e89f29db33a341018ed78d621ad424287089dab04bc01c43578c7a0d5a769c55f0d5e1384384495d85aa257275ec00b090e3af2768c59500553b3e09985d9138200e413286649d9b09943b44ecb80aa3a4c2894ec982ea003a763cd99122137163be8dc49d8b212474a8a029d8700d40958a8d0add39ce39b891086af09b41f4835b13e6002c1ab856f1ce615c42ed8ec19472232a75fcebb04d93af61ab856e9d7715c475ccea51d6f1cd4488435781fa04ac070426d8c7a09b41ab835b0d6a0c6c2b6426d8c7a0d5c136835b1d423adc01c8b310acd3ade13286ae86af18f41ab4e9f92ca3a7c2b34eb58072136467b4eb38f7a244a758c5390a6215145be4eaf859a21f2295c8cb16ca14aa48bc285122d1ef63de8894989b0a146264ead806e0e7a74fc3e3001d39de16682a09ccf)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc2b38571095a138c20587390c9e240a486c0d70056123c06e8c550e02199c1028173007212e423b85670ae212b477e84e308161d6c08f890d120628ac485490d98aa1d6c6c6873913f60d141a1887d06f225223b2c0d700561ff43b2831d064e2444007847b13dd1d9606b802b041e0c64007825308f6159c2b88ed11d163634488441183fe1a240ad818f121a2fcc06f80dd08220c9c18c834904661d94007891118aa382c0d88039090227be62485668ecb315438082671c16076415d8039001e0bcc24089ef012d10465f980dd01be199c18e81fb0452244420881d90072003c240856707ce15c46cd8a770eca31dc6c6441181be31543ac8c550eb6047c45e88ff120e003c43e861b144e28ac1e68c73082225a23fec0df12ca2fcc18f856f1da2042425385a083ff07fc2d18efa83ff1ff40ff8bc581ba24165f98bc48ffb315453d41ff8c7e189c0ff890e87770d2456d8f6c83ff1a4c62a815b0cce29ec0ff8bc501ae00ac3fe816117da00e47548f5d0eb208fc0cc8adb12222d1c48283270e7231bc3ad857111d2047c27883bb0a763afc2df88ff144e192c430887b0e1a2ff43db43bb8c0e0eec3044bed98aa13b423b84b71cf63b4420584231d0e28ac7af47fd98aa29ec5e287fd1e3d2f165f6831e8ffb08fc21d8c5501be035c007802b079a123c23d856707ce3b44205841f1c0a3a1c1fc87fd14563bec3ad88e7178a232278fcf1f041e276a0ffc66718aa29ec349870102b607fc0fd831d0466099c0cc86671ec13c96306845d0c1507fe62a8a7b17e6037c78f81ff02ea06647b04f1f807224be497800e9e2b04bc083804e9def3b445994ae39d1a2b8a768c5911da13bd6692853883a30d0c0e842718f661fb41384ee98902003a76dc4810071366e0148d9a9d9f0cfc0e84ecb846e0d7a53bc56f01be07fc0fd800f0852100a31ec61511e9100e01c80dd0add09b6298853f14ed056e0ad857107d23b040ad84b10c7a09b42048459080614c273ece7d03813afe42b88c7119221c40d08e9a9d3f26c43008ede9c173d643ad46559d7e1952492ce1906410f861e3872b07810c4e44689a5114509b64928e9f0bb609b40ad85611c1625541898c0b12da0f8461b85a312263c4c3ac86e311c13a7e0ad857107d23b0273ec25b1d3d25b61a7896c9c1724940ad85710c7a3ae2492c31302b6157c25883e9124a25046448f1b0dc6116c60580390bc2382c7a9863d08121a1c2b883e91d95382e2f085a3040625543ac8e7c86273b6c0adc3130e26056a295ce950a55302e2ec85dd0071116e2e483e38b9a00e20adc15b07c619041f486670c7a3a9422d4b2b8e3a386a590c58310e920be2c188e68ec339e475c445b920e2c8447a4401863a094c1e1431382b60f8c0ea856683b70bb479689fa83ab056c1f083e3001609b41f481d503b615b447586411dd22cac66380f70ea618f4417845908b60c4c2ef85db0ec200e42008665037a3c7a54fc89512870ca445544019ef21a3a189c8eb0ada20bc1898f25186d0c4e2d185c90b8e244c18986870f790c4e3478eff1e29076e0ed85db0b960fa470241e39c16223a0edc15b07c615b40ea864111d609b431e81db07d2168c4888ea50cce244c39b875d153e2c8476741db80162cac07b8cc707d23acc33381db0f0a078a0edc5a30b9200e413b83c105da10020eac15b07c615b406b8c0b0016019431e88eb07c209b41f481db0bbe176c2e5803903aa1bfc66e8ef70cca301434a81bd08b2116c78f41d58d1a1a3c1fd802b069e09cc3a9876103a9076e0ad83e30ada302c31e864111d60f84006826d07d20c4c01483fb0d1a3bd41a68f3b01ae30142d186950d1a002c03281db0bb2250a0edc6950d1a17b42a788fb036a076c78f4f3b82b60f841f183130c7a0fec34685a30d2a23ac2e48943807206cc48989430cc93bd618e8ef3841e3b9612d825f0cc90c4e0ad83e30ada035c605863d0c8223ac2d183e1079a003413683e90056102410a834f08761d4c18e81fb007212e427085d90b923b043c589131df619143438665037e232c51e84f900d2148c4e5841b06262e1c4024ebf8eb21d743728f649d3f095411e4e8b8f0a39d26c1c3491b05383e7ac875c9c0b39e47604d8383f63cea45dc8bb11fa291446441d583f6075411e4c0b8c7a1c62546c2290639278e0fd831c8cab22a44f1887a8c8323ac6458f1b0071112e465887d075b302c424430984ee19520adc15b1ea2159a0adc44b0e26056c54683ad089609b47b983090c7a3b9438e8ebf046e101434581968613056c2258a8d075a0c242b68f731dca0c642d183e90cce190477d8e8a8c83199c320867d1dea05d2546c3ad02b609b45468e9f1c1e3812546c30919ee23ac54685df001e2ca66c18038951b0c2447585a31ee62b6c18e82050072137427086651df9129673c8734875b056c1d684a512ca159c2b58b3301ba08dc2428207001d1296136815b1eee3d4459443ad82b609b41d684a50acd0eb6136815b159a0eb4594444b8896056c1368a8d1de609b40ad844b151a3ddc594826d02b60eb45464f7799da15947a244a5894a381a779cef3094a3a2677985651e8a0c941018209005604140078e891d693da61d68f529de715b418c86b49d1304c40274a8d8896056c59982030ad603742b3848504da0c744b28237001e) (ReplayFast.packedGroup 6 0x80c44a4355998e199c5f083d480eb01d448741dd84b605cc0e1407580ea23fa07cc0df001d01d60ed868f0d1a331c0ee87e700ea03e42a18e831df503e60ed868f0d1a331c0ee8075120e1f9c1d186670c262b442d18e8306fa2dcc757407580ea0d4c1aa859708fe056c25b80eb89da3d4a03ac7e700ea03ac2a18e830eb103ae03a87e711d2184c17c80190cce03ac369893b02a2030405f80f900d2285c3248b970816232c23089a309e903ae309866702b603ac52d84a3131503ae309859712aa09e469486490332102c0f3846115ba128c27a84d50d6501d63f388e90c2610ec33386ed0dde17ec22e84590a863a0c4658e9501d6225c5cb8b5f112a2f9c35c893b0c6638040728185127a251c03a892897cf325c6458e0715c617f61c180388bf71bbc37686e30fce23a430982f9003210ec33385fd17ce1ae449d80e502a203040288633030a2e8c70085b507ee17ea5f3c66702b62ff452d86b11916128c23f8add08c2102c678864d1e6e06640f38277007117f621d857112aa1b545c9815b0bfa01a45cb88cb0eca204e042800e8bfb02f405f8051026e146c2fb85fd07ee16d440947e785f200642c9878102ae15247928be70b9217346798e590071077648781dd03b62a3c346843b0d1e071433383d88e9f1c3c28a41dd921e07743f38cc70cce1d3c57aca5b07aa11fc70a4a7391563e2470a8f8a83bb1f9c663866703ba1e2c3a9893b04e60f564558d1106522252139c0d715ea372a0eec7e7198e076c34787310cce155447f88ab0c260b7450b81dd04e6009c0728a730d7218cc70081851f1e22541b3832914d62f7c4d983d49f1f054c01280e50bde155406b8b330216171c02888cb07ee3e1c51b4a7397fa322c5398f35112a3c7e571803884e722ac49d8a5b14e611fc44a802b040609cc11e41dd8cce05dc56e81dd1426260c44a86b919f225040078dcb1eaa3c7c0154d1191fe22ac44a861305ba0d9c1428b830e2205f45cd8d111ed11f9e66389550daa2f847c642738daa1f9c1398def0d6a136c3844f8d91563e2e539889497c3255436a85971db22f82539c36706520a145394f8989e2325a1eccc5511fe22ac48383d90eb13e1e011881b9036163a7c2cadd03cd3e0e41b8839134a21327c0c59109e2181a73ac34d070239d418f42c185da0dfc1604e5b8f4e38f65bf8e3d0f2120563d389470f66205409d8e5a9eff372c06b8f7d84ba0c7a7bdc5710e793de670c8381078d2e0e5c187109ea31e847a84f7385da3db669e8831001d3da619482dd074d3d9628287108983132c2608dce9ec30a6428b4f5f8a36144c0308a229c5b00347164f558312080411e4f518026111a7a0c2f902ae0f2a79dc48710213cb644889a5114d221e44389a511393c7e23f8cec9b7b1ff46de80388bf317d44a384bd102a17e278ac0df0ffa268c19285dd1e13082401c4efd99da2b3423f8e188dcb03bc1b786e48273008c4a38817125213a409c45f9925213a409d85f88ecb121c3b24ee99c32381a075c5710a2617d424b80eb0dda12f432440eb8ae2255428a85f70bea08540754be19c0e2bf45f04ed7828634bc2fe84971c013afe57e89549cb713a42fe4d23894218c21a0c3411a461ce268ec9551665325e23f84b6985b162c51c849f0e6929461a28d1c8bf7008c4a38817125213a464185fa942f199c1f48a5102b51b9668f8c968a3f1634616873888e3131423843d98dca396c5158c9f142e13241b7811f00621edc3f18807034e0f640b5871087b3132428f83d908313ad609080f781ee05623fbc75906fb28ac2648a270e06288464f811f049a2f940188929171a01843fb8cb906fa2e6c5254e8986fe0c72663c1db0e313226048841f001d2e9e2e6856a83b71c5c0ed89128a5715bc07e8bfe88a7020c00741ff8c3a19220edc1ff03b61a243de444598ba11140db8ed6840f14e4229853283b7076c0ff863b174e225431c863f17fa1a4c663836103b201a41038c890eae14aa644c911198e0d843ac85a3142215c42b38c8b0ad611fc7848efe840f0244049800f040e12146448d84998f0a147444ba783b607fc6638a93174e3a26488833518521ae45394cc783fe22520edc1ff0f7a3a2444a8c550eb2168c3ad8a6b06c2076448888ab142215c42b58d95009a04a466380f703b53a2e61489109d13225462a8f4088871e7440b844294e70c343ad81f314e511160b98c5c8887110c222849709d518ee31d815a83ff18e40ff4e879c3238da733c2c305760bbc733422f869208bc18e4e7b891633da702c0d706bd33be2b28c7787ce003a624ceb512c929ee774893683ff1c5c0ff49ef864a099c2afc0dd007107fe0ff89ef1912157c74681330071157e6448f53090e157c23f8e891ed127be0ad81ff14f62ff46248f5513de11fc242820b031a1ac4599802b0e123a346654c4981be1ff44b2856f1db23a3423f848500563c5401c49ef82b627ba53dca7b12212ff624383e70d5e137c7a94a7b97da29ec4f74bed99da082c0ba84850d62098c3844a7b81be1ff44b2856f1d1a15c4242803914020e0c45549ef93de1214677800e93df3d4c486c487001d07fe0ff89128ecb107c1f341ff98aa30dc53d81fe882315ac2b380d708f600aa0ffc63f082207fc62a87010cce241406b80dd00561d94486831d02ea0c9c0cc81ab0072)) (q (ReplayFast.packedGroup 6 0x1ddc539876c83af01d407086fb0df2054c0ec856b1a06159c23f86a90d5a00e46e381d70e8a1db20ebc0d101b600ac0eb800e83b3054c03a89550e861d343a882010eda0d840ec889485ab0b5418746938eee1da2070c15300ea1da43b887430e822ebc2b58d031272371c23f8f071dde038231fc49d1a4518e616e88aa85ab09a416a836303c6229c6bb889e85ab21e443b8d7710e109a644788911aee22220ecc1d9114a229c44f86131a8d07661428a1306523da40bb830d04d2370a0a9c91118ea054c34981d900ea225431c82d51b3215c42b3856b09b6030c6b48705157a18fc5d6c90711fe3a547a142d58cce22543be892704020b5255ec33515263cc231fc53b040e31ec76f8091060a107c46e800e8c7318e43b8415382a624420fac1f51cb5054e63a8075112a054c3be876d0c730d844ef415380ea31d40ec81530d1218e431f8bad1a2222541ac8abd10fa277c1b188aa957b2e4c55e84db1ad21c1477f825f04b215ac11e8ed09a2322546638d690e0a2e0412f825906b208f476885671a4a3b7c29f8c77915631366268848975b1dc41b0889513bf0a146cc8bad13bd30ee26f84db18ed302650988aa972700d40198704924f1df44f6437d8a7e02520eccc7502a601d41be89270c7218fc0ec89110df600e46878a4304fe0d6411e86ad157b33c42b34a438efa337a493c6f9090a20be59e8ed10acd0df6488807503b21bec0a98639161a1a2463a863b0072343c01484f3124e10dc40f8b930d5a0df42b5882f01b61df461d437d83b201d40a986390cce31d43448b0d0df600e4687863b124e10dc40f8b930dc615c4521876d0efa180c2b1813500d20df47968739157a0cd44444b938ade3bb47814a43871e3d2a493c7a51362249c692856f0ace04a430089b8924f14e474f8c0883b301d40a98639161a31d43b487710d5e1df4746847f090e290c44c803903b20a147758d0f025e35c44568b930542249c0074a4380ea1dc401c87a51dd6343c097856b172615c40078a11009e290c4444b0d8df22c32687ced11bb2159a663c4df1bd528be0268a2f0ade129c2b5452b9b36121c681852b1c5931d663a89109943108c76f4c759cf2366216ac8ff1196241c43e82d510c52cf6242881094eb388c3b8415382a62442100c2010ed9285e3b682651ca12546242882c82a701d40a9876d0ed209944a88039071e04ac5f0856a92a31be426d8ea518ea159a100c2650f4a25fc6f5803882a7054c48841e18516378a0eccb3d1ab9054e03a8a750efa23fc0a98ea509d9054e03a8a7512a21a3434781530ec61b8c6878cc711ea1bec37186670c2634a450b86490332102c40f80390576076404681e1001e05d435682011da23282687c6670a763b7c205844f93aa23d20a9c07514ea1df44a8877102a61dc447a8613089e00e41cd8f22889f184c1ce8f2282a71a3403a853b0f4a081c76f8039089e0e6c0a98be18ae23d2a0a9c56b0c1236540a98b7c94eb244453a8ea5094929d6488868d12a201d45f086fb0ec61b8c3c6868f11fe33c401c88951a1e199c53a4d0f8ad604a41034a7591ea184c6948a75143d33c62b88d98998f3c8c64bc61311e9287e74a8a1f10f9322e382877097c3254403a8be10ee130ee007835903af06240ba81d71ea92f9e095877097c709e41e04be18f1a2c9e1c68a73871e00e24a8c07514e61df44a88af59d4a13b44884a7392a23a94547868f00ea29cc5938af50ee2136c2b7893701fa3b0a593ca8f1d4a1d8c7118af5894a22644678dc1110129ce4a88ea50d1a01d410384231bd214c426d85430ee2388c5be856b144b15c475b495180ea1be42428951105a262e25a856692a3121403a86f90d5d23361cc87fd001d221e78e8f2c905f15ac306812100710b5630d82d490370474687480b894e15ba290c32f1a0a0c3435c88cc85ab0b540d0828b0a411a965038b27144a1aec5f1849d064e03d4111831d0f4e07cc40586a318761a923fbc82f12151f9e1cd876a8f4b176c097812b0ade081c77a4641872e17ee59d800e89db30a4499888481c33ca4070445d890e1902189c5f7062511662ed876887ef0e3c2f0876e87b3233c793889f134a22221bec887117d01d603a891283b70a14790407583b623d403a890e84e71c3c5c5407580ea23fa075c7a5100101d633381db0d1a01d434780eb038a09ca1aac2d106d6299a139c61307b103ae1be81db0d1a1a3c663807501d6184c333843b06aa24ec22e895104e50df666380eb0d7224ec07285ef0e62199c2aa89831c0206141fb893d0046206c5ce4355838a255436a8a8f06aa07141be40eb80ea076c34781c50d1a199c0758a8f11fe0f6621d837d98aa0f641d18849120e0b8c3fb40eb81d623fa1aac84505c615c44aa8593042a239402f8a031972146c5cd8b7f07ee1e843d38017027e02a2075c15b03b61a341aa80eb0cce076c3468cc700ea056c1aa837d0c260d4c3a9878108ba322c1a98e07070611621bec37d01d711fc0758c9686fb0df45398f8d17fa3cd46458f1e88bb2124474889505c6017c142871117060a8427e84ff02fa06141998797127a1eac2c0851a88b30d4c78f437d8f162bd43a94355998e25542cb85710c2601d40ed868f0cce0d541a98279173a0df21eac20319f10df642482e300be280c3878b830a3605dc49e823d142a) (ReplayFast.packedGroup 6 0x6b471f8f0b0bb22cca7c8c00f1f1a3c5406f89a30e4e1c8c71f81c315ba37fc67c4a5b8e62121c52d8f1d1a0615b460580d704121adc132831d1f1f08ec1af4f8d801e3c5406f89a3086614c47c5c5dd007208247468cf91ea708ec4b74d7584821cc438a88e907ee151417f8f531aea3e266998f55841633b435884851a4a1c241328f770a613d4e2438a5b1e3a340c2b688eb18162b7c08080bb0a5e207c25984089aeb35d40074cf787ee296c67b820b17da33b43588197090a1c2411b8ae299ef003c6448c0b07223c523a5c74b1c2a11fc67b4f2d93820afa6bac08501be14d44d1843287ef232c796871b1dd63d4c6ba877b070a1db41fb876b0bbe35647aa84f911fe21f4483828313193d6e50789109ea73cb438d8eeb0e2635d41c28f529aeb1c54796871b1dd63d6c47f887d1aea23d27adc8e905e227440348b9712253d561788d489a4f24641d78d269cff13e473f4d27920623e44338d2711013b4e3208953007125be3708dc312dd296e2438a5b17fa3c6c7698d7e83d3096c0f44f538c82321c466803883ff2fcc10740eb882a07fa05ece5f0179005e00b80eb07f13cde06b83249e6b1784798c3990ed904fe2c2813f0bed3cb63898f2692a70e6446646418c82037c4a948cd81ba3d1401985e1119a3ca624384028c831bec1048641090e1ada793c9111e4b22ac62f88e89e3b366c6e14f07872e1bec6bd4d7995fe2fcc6bc804e9df31d743ac83610dc62cea77ac283192104060ae81011efd3bc601980dd0ad615bc2538b151b36168419181071b7a3bc4245800d041d3bc6243820b001d3bb62a58cf2838707c40f68255038539a66828e689dd73b0c4874edf85e6393a761c1db11fe184c5164ac385f62b0a5fac01b17e93af619486d89ad70e346b54eb78a1a0a820c7c279031e2e3a0a6c549029a182a16cc7a70f561e443ec805905420a9416c8186976301842c285149393018428a47a98dd61ea2116c1330459011e14480468bcb1bcc22c8cb113921da42f28bb09d5b1bcc3bc87690b9617543b5813317632704332803904ba1adc74684a91bb92a6616d8bb08c0b1ba454c404b809618121b6c36d11dd39d63aa8e0e9b7b037c6de4da984ee39d2136c42d04d910061c08400845b00cc11646ab8d5636a24bdcd6312f52536105894c833f186c0cf404789fe011a320c6fb0c81290e2eb8a429cb30a147784ddb9d7a340a6adc2ed1cb11e1e29f878697a70b845e94c31837a2e82228c5c708a1124e2e58c3088e3124c2384ce7806e376a090c12119cd142611d8508971f0be46ad4b258f4e2e643c885b116490d961b28b8e9d0b01842c28a369b7716c46d9c13b0bed364e1ef85230b5a11d26abc61b0cd2225c70189930f4e1ecc37381a51d3524561428d57065227fc48a4d47951e1c42678c5331b6614e25a8ce95119621247418b508dbf12a436f4c898a8214cc644853090b7216c47240f78e261c5407b4cb58a9a36ea5a6c74d0ee103de1208c7501c2379c29e80f70f06396c39782f105f6370207bc0f71129114629e853316361de46c940f79bce31d46a38de718ea2c6c20f84230a7a14cc0708cf10ef23a145a68cb50122024c0078039177606dc12b825d1d6607bc78584511da2182407b856a9d0b244c455887d1cca23ba678cde718ea14f429980e10e5e358c65a8eb315c22df4678856a9cb71e0c2a582fd0e5d379e6f388fe996b0bd475942df85be32d25e4c28b10da2f2441a4e2d8a8200e4095812f1dea15ba711c8e90b0636624c4c54d003235fc6c0846891df0b1c0774887910e240a434c869115d217644088cf1d0a3d6a42dc8e311de216c4738da510e919ce339885c840f21a442140e181c21c4c10388fe8f4b016460b420781c21c540708e231bce1e9434582070a8214c46c9877b1222262447a47a58f4a03824c4c89510c622ac0c182d91311388e0708eb30d161c8c6918de69bd731546f4c8f5119622f45b2866a9bcf225474a8d7111e9378e2b585671a4a3ac2675cea519d623d26e5c7830785370e25a86e09b83218c47a887d130e21224b9c27b07911e9669187290eda2a7c3b487a51ade25ca6bbc47f0b22159a6b8c61316bd35a60b7800e9abb13e442b4d239a4614ca6a3c53d1372348e2988d2510f1344638b868c953f1da454f876c9937241c604c895181223fa1fbcb9307ed302630d8a1e953f331c6b448798ace379c2b742d380e60b4c1594201831e08f20a9c7770ed90386487807502a603841088717040120de5d68894857322344428c9b106d084661885930eea21e2100c0e102a601d410882b90eee080454f48798ace136c6b4876c857303841088b930d1a302443c856b0ace136c15c8750981303841088b930d1e1a3443c856b0ace136c6b487051df2081c55ec08b00d20b5243cc21101c2054c03a8879153f2a3c0ed48798e86080216ac8e91156326c42442118d1a03840a980750ed21dc43bb87431b8e15ac2b380c304221d3415c8a9f05a90ae61038d95009a009c6f6841f0915084603a81530ed21d0c2b3856b0ee2371c3bb80e1151e1a340eb8edb0422076e0ed88948423081c04882b91b2a003c012821102ea05dc60488948ea322545478a1e85ab225454982d48e9b00d475641d787361dc2070c15301c21c5c34740e182a61c5c0a9807501c21be437d81d703b3))) (q (q (ReplayFast.packedGroup 6 0x3e3c35a423393de0c7419282331c090ebe48c83af117e240c33588f8883b1e0c2a38ac31cb62fd213ac4f10bfe386413a8f7f00550eee56e802b0776360c007841d00710eb61d688ca8ad3164423f856918b6362c1d04d0f91fe241c620c61b0d4523361d085cd01ba31044668d0e9bd33a3476c83a11da217345994de39d46244a484c75b12251076277841d1db624226d2c5cd10b5365e3fe80371296003c6becea9116f064442fcf371d9519ce42f88b70ce623c26baca71064935a6453889f113a36744524d4584720652699c9e3005533de768841099e300cc01b825f1ab20c9418e81eb01ae3b2a64bc965040a07ec208800e84eb09d47bc46918f06396c17e81570a9633cc0f2c69103ca0f22517c2fd02ae3bb245cc20317fe1ad232acc55145d0c2664b88fe8313007448987011056199c1848e190056100413c8edb03e206240074309805211dc32a803907020814184482b951e3a946f588f1105622e25ddc5911da238645c78ba79db21ae46b24b8f9da20f5456688f694b72594681800f04161b743718a2f9bd223fa4bdc2831a8925364b285671e662ccc47b8039129a2b8c11b8bec9297121c6818ed10a123b9a47bc00f090e340c2c88409105a207c61d843691bb320c1d448cd9db2080c284832290b70fec06e87fd1e8a003a1fdc033006a3ca21fbc0dd07262fcc7688ba680930fdc02485db07f603da3b2c3850ed90fee2ed871312f61d9438f84590eda0e5c1ca897f07f638b23b2c03512ce0e644668b92895700d477843fb89b6252a024c713009231d20f4c1831705023e19a889480931c6c1fd81e90e26012438a885b1d4a283c481891911ee219c4858da5110101261fb84ab0e2607a404780490bb2177446e871500720e041048d7b1dd23564014847f032e1ad475484b30eca003a024c5410a6214cc211841f0092082c730871500720e0452d8d7b045e065c59b4049801e012478a83811b7923762ee85d90e123c52255c713011e0fdc46e84aa83d30fdc047871305f60fec38a8cf10bb217745dd8ceb0a821a2c3808039070209dc5c781e9040a06ac4f741e9945e037c5f98325032a07a25c7c019171e07bc56e816f1bfe0c725ddc3f719e2023c38988dd8bba1764474803917760e0446e8f7699e31c543898cf1095633aa678c71507ee023c38983fb0a821a2c6b3853313122df44828ced87061c261c0803889571c4c38a808f09563e341058ced1dfa1ac424283810e112ff61658a4e977723a401c838104123c54007894111bb1ae47ad44ab87ee35fc1fd808f1bc63c745fe800f1e2a037c1c18381134600e21fdc08f06fe1c4c1fb82f113a2024c41882bb0e2a12ac2ec852f007235645dd825b1af60c741928e190aca0f9c1fd8cea895712ac047837f0e261c5417883f713a2024c46e82bb19e233aa4ccc327133123762a08c891ace237401c4cf19dd200a423f8b33096a33b462e44ab87ee023c17889d101260dfc41884ab088a34f401c800f090210a42b7856701ae1c4c2d084ad0962138c40f8700986f022c17b8f2d16d50c4e2c18f8302860c4a605cf7d06452b2e42688f910ce0b7c45f44f58a820bd425584f5088a359c559c093007128be00780951595266639c87370fee1aec738494b9d6215ba3c4c283067a0b1c3888eb70e7119560ca81c289eb12ac17a89990a7233c415e81ad0ade0e4c4e080df129513a640b84e889570bd42228c0a88cb14c42998d2503bd099e500888084af119c23284ab09e9079e44688a31d7a21020dbcae10e261e22047c08f01ee168c0db8ab3122506de0478eb30e261e241fb808f01ee17742ec82f50e2a33dc01c8ceb03620afc045801d0576097412b82651d1a1adc0f382390aca25ba047c3f7011e1c4c0db85410e2a33aa0dbc713011e06dc38a8ea511d2099c5078d26850315bc6cb856a84cf023c389871519d606dc3c483f715c2099c2d1865484cf14cc6b38a2f1e3d06de04787130f121c041fb871519d633dc61b85310a66322421180931c7e00e410281b7063a0a041334cf785ea2b4a675cceb11fd195632a8912895f23944538a9910890a061198280888b0e446be41df96fa15ba047c1df0e2a090439888e907ee023c2a08d75095e003c2228d331aea14cc6b38f1f011200e452d8f1d0ace1aac2b54a5b97da2b8c393c237032d11161fb854119ee3c747c985331ace159c2b580931ad1023e0ef871504821cc447483f71f12296c047800f0e4e1114699c5d90bba00e46998f8a888b0fdc7c68bed088a065c6cd8de29f1b3c742b5856701ba12146b4c6ab00711116105844519da1ac415d848504ca1c22047c3f70e2a090452d87311e2a037c4d184331c7e244c04785a31c1d023e1fb80df1346378c0478d689f131c54120873111d20fdc2578f891f193e4e2ec85dd1eba3e4611c8196964714c46928566895f1c541208a5b07ed077e12087310f121c541fb8b230a822b8456982f514b635d4007820b1e3e17642ee803903563c2c0ba8f8b0dc212bc25981de9f173a347bb4f1f8a66359c77880949aeb3c5406f89a31f16037c4d189651de235a658a8f1d1e3d2c8e12087150e6223a41fb8d75003a296c7c88b230e4e1c8c699820b00122fb467686b11ad212143848f5584b207ba591c00907ee3d5478e8f931bc617642ee843316453e4e10582f51eda) (ReplayFast.packedGroup 6 0xf8658a8320877701241dd87130ffa0f842288035085e14c429c8545012a0bc415d87150e4606ec6bf8c3b0cb51146389871508a213d448280dd00720814308831c89eb012438983e10ffa1c5427a84518ffa012421a8f1d0ace340c35485fa87c301241dd87130ffa17fc6cd8603006a00dc38a84510ce61a4407b868504f618441f08cc505fa1aae38e83c28d231c4c3088ada8ce701240078d7f0cd710ac49646038c061c4c2ff86618e2a3aea301c5ff00920eec38986031e3a10d2301c713086a1b3c77445ff877601244b285ff086e003c30185668cab242c3fb87348c2326644884603806e136c0c4847709ae28d43428e1919ea19922ffc3bb0e26259402485670ad603742ff80390c06003c2458f6f037200a438a819713f61a140d5898916a1180e64b841106920c722ffc3bb12ca340c599834909a32b3400743bb80921c541dd84d10e261ff478e8d7f0c0600d42178b0b0a6214e42ff8545012a1c8c519460380920eec38987fd0e2a35fc2688f1d086a17fc7788b15165117fe6cd800f1c8e0f9c25385a11de6332a268c9650ace15ac268842f086e136c7588a35001d13464b2856b0e26035c06e84d10072325c18e8ecb1ede13d672385310e461072268c56b01ae03742b389651a0611fc0078e07080f3b2c7b743bb877600dc01a871500921344341842513d6135420387130ffa13d4006897713e637c227acd7f125d13461dd8037006a1c540248713120a035c56f815d080e11446cd8b15063a083c0b980f70d0a1c8c392801f01820aec6e044078e26101a228cb0b1d7e3c72203c71500920eec20389111d4a39aa21bc037006a3b6c2b3440792ca1bd468185fa87771c5402487130ffa3bc4203868307763c7458a8435063a00e420e820519ad0eee02484070d06241406b87131de21ff41dd8039083a325c210800f063a3b2c6d044078e263bc448280d702ba1c540248407162a0c7401c825b04be375c21b865c880f1c4c778890501ae05743fe871500920eec2b38039192e0c747658f6f001e0f9420e8407086f1c8c392801f172233cc6e0443590b6308401c441d8cc2196c1318706880f1a140d9866087771ff4024885b1a06003c1d7cb3b075b1bdc01c42758e0e312a11dc8cb11ea345445e42338cba06e40b98f7083fb19946f281731cdd07963308d590cb506ae2188977001d062626d84d70cb503de32e84df0cc101260c487150e2601242e580f715f20e643bc876912fe0e541cb8c1108a206ac2a38f811d4e13bc37c84db0c0e183c36d856f1da2037c18d8e5f062e3ad421b827f047a05dc0c9800d080e117c3338ea5151e18cc47a41ab83121c5438980490b961de43b480f715f23a9c37c8cea83230e5c01c41898092062476185c701ed062638a8713009206242e3853d163614cc0fe81910f0606ac6b38f8100720e0411d41ab8b8e14cc0fe8b231a4a16447688e1914ee0c741bf838108ca00e40ab84d10c1d06460c480490a7a171c0f28d670a6607f401c81911636107c38a871303560d8462d8de30ad23bdc76c882d004a3e3c30141ab90fa171c29981fd00721ff42ff800f0e022a3c10282330356349c3c488aa83fb0374097890483231c4c64484f5012638fc7ae8191116e0c720f2c0490312171c58d8d250ade037429e8b231da215c438a871303ca25fc4088eb883cb1c4c2e38b1b1a4a14f45918ed114ee15c42058715063a17fc1938ea50e760eba0c4c04903fa1e0c0f281890b4617242e683bb0a8e21f401c8275083a1c942008e190b2218440ab83ac87771c2438a887d0d220eb20c4c1fd00921e0c38a87130312151c7c0823b07060e0401c84ef0c0e183c2b881571d8908ee70c89050ffa08ec18e80dd01ae1c0436d83ba847715a477441898e2a07f438981890ce60124489882b177608ec1c18a5a831307f438a8713009206241c1823b0caa244a11dcbbb1299062602481fd0e261c5417d81e50f0624143fe80dd01ae1a440c48e19005609e46e541898b2215a40c4856683cb01243c1837f05e2274415d843508b60bc41bf80490f0608ec0f281570a923e0470c83c4886b096c12a83250792055c53841e585e20dfc02487830e2a241411d8adf1cb6055c2a581e5018108ee4828a71057907f6024843503fa1c4c488871511ea22ac4ba890683fb1c54389804903fa15a42ff88cd1bd20994370823b105a180e3558c0a8bff15a448287fd01ae381c4a58f8f1d962fb4007456980521644599443780320bfc07f41fd80921c4c38a81fd06c238fc79984850b2220b41fbc6e3121107f6024871307ee07f448280d715be10dc2b48f33090a16447688e071f1e3b9a2b4c039041235ec18e8d591b2d10de2a3868b05ea3bfc39782bd1e66180c65a8a7083fb01240fe84358b4617242e689130072383c77d83911af608246ac89db05860aec17b89a083fb1c4c38a891103fa244c7528c55126635a20fec0490e261c5433581fd086a10dc2ff8d0283fb07f447b8569119a37a420482090dc208e411d881f1d5633e400748f78ffa369447b894d159a2cec2ff8d591af907f64818569119a37a420482090dc208e411d881f19f207f2481c7fd1b4a23dc4a6820b16763b442ff8d591e1519ae02487130e2a0fdc4a685951da2080c2ff8e3f171e1ff47c78ecb12963b222ffced1040616545d38485171e)) (q (ReplayFast.packedGroup 6 0xe20dcc049017a02fc0c98713035619f420380390e2619f4203868511f613642708b0b167a06fc35b823512de0dfc17883190d5506ae0cb8715080e00e20c9c713009206ac33e8685017e02f40c9871d0e4a06e42e48760837300e47b787270801064e02481ab0cfa1b6c0ad8685017e02f40c989110372003c06f823b0bb200e44cc8c0a847717b42f5861111f638dc0df41b9801619ac01c81b91c8e17b20c9c04903561a1433e81930db61a0c05f80bd0b8e172401c83811b0608ec00784311dca276a11dced1017e012405e85c9007206ac33e86db02b6002c0dc865707ca02fc02480bd0b9200e41c085c7035619f43418685003e399c11d41b987023b941f3856508f624920d5c049017a065c2ff803904ea276c12a81e5017e08f40068f6f03720c9418e87150ac2159470c86db0e4e0bec0f7844d035610142e384f7096d08f602480bd032e17fc01c827513b607941d08e47009209d44ed80bd017e396c4d085a31dba112a116c27513b5065e26e84e10cb502fe38980be8203232c74a8522817f08f405e85a3009202fc38a81010e4a065c06e81331b6e3d142014197809202f411e80bf0e2a040434285a300723dbc10284070e4e0c7471f84028203040401980dd02663d143838232820317fc01c8f6f040a101c42f8196817f012411e80bd05be19f41f180bf080e00e406e83ad001e121c4758f1d0d5e056c329881e817f0f8c02482df0cfa02f436d815b045a01243418685003e08f405e85ed00720ebc2968e470a5e037c02787250202302c08280bf00cd0ebe1d7804887c7012416f867d047a02f41fb83e3080f308437b82090d6e15947a98c0a87ef02f42e6804905be19f411e85a300720fdc32b84030e4a0e4415d440392223a944998e7511610fde16f80490cfa1b6c0ad83af847a02f477283af13b633bc19243af8bf613d21d0c5ed1c8e079216fc2df047a02f402483a1075e17b40f285ff1e2a391a1d7c3a105be02f406e8133075a003c24388eb162a0c7a1d6c131026635e21d0c2df047a02f4024841d074200cc2f582750bfe276c72343a1847a02f401c80dd026607fe0ff832485bf012411e80bd0b9a17fc1f183a10e2a0b7a1d0c6f704121adc4ed890c85bf012411e80bd0b9a17fc01c82751ee9095612c82550cb909d612d825f0cb908f63898049017a138426e85e711f600dc01a8275063606ec1d0823c84eb012405e84dd09c2179c32d84d90b9200dc01a8275161620b478e84b3189219ac00742758b9200dc01a86db02b619ac0078c491b362c541078cf8847b39cc56d423b945e08de47a884910c60b7c45e40bd817a08ec11e82370ace133c6dc4237817a012411d87130e2a08dc75d423d84761c4c02480bd046e062433085668473185477a4237890a1bd441741fd801a002401983830e0e07f20cbc16f02e219742fd831c817b02f4006823b0e2608e402487151d4a0a0406e8f6f046e1a143418197005213cc5128db8846f003414080dd007206e41028f6f0e2a1c4c20e85ff0466096418e823d046e1e0c72d819705f607bc3978455003908f600683bb0916159c2b7859501ba101a05ec23b0e2608e4024823d0cfa1b6c34283170326003c1d680bd19ee00a46c18349007203747438274875b391c58d40bd817a08f213ac317001e1a1433e81930e261b6c2b7856b07ca3b4413a81fb08ae0c8205ec3af00921a0c342801f04761c7439187251bee0fdc1d68adf017a3ad21d6c90518160eb21fbc3f7080624121d7c0490d0608ec38983bb09e60c9c6dc8571075d100e5c8855e87ef0e441d6c125007108f611c823b0e26012420e83171c8e003c22883e5084215c42c88ed1080600cc2ff823d0e2a1b6c1d687831b06386462b8192875b012432e86e3075a0b0c15d82f71ba508f60fd825503661c5436d8193047a0c9c1d7c73912210eb67ac8908847308ec02483ad07ee1a0c38983af1dee1c743918df7024a00e47b7823918410ebe42d83ae87ef0eb4105823b0e26012477b802508220d842ff80dd07ee0c8a208c85b086a08e47b743ad80921044341867d04761c4c2b48ef709e6129c1d6896507aa00e42848c20875b0eb400784871059129e77b80250e2600cc1fd8da5001e36f409280670e3a152c307441184761c4c02485691dee10442ff87fd086a003c368848700721bdc416441184761c4c77b802504060fec6d2800f06c20f541fbc3f7129d0c5e06f831712c90eee0138b128213366c2d0820f021233e218dc485077508ee389823b06361c543b043bb8dea25e21abc4db09ae28d218dc0490e2a2c2c2428f1d0acd0c5e4058a5e84770eec676871300920c5c33e868504760c6c00680491de23dbc0cb80291b3628c218dc049062e19f4342823b0e26012477880391ede3e44610431787761c4c02485ff07063bc2133c86d11022c84133423b877633b4389804909561a0c33e831b0db60eec2fd868503260d5c06e80df062e00e44e0800f08ae19942088e470ae208ea1abc049077612ac18d85fb0e2615bc2b584a71b362c54245835707ca13d413a431b809219f438983bb0c06037c18d800f1a063c744a04603809219f438983bb0ade15ac25384871e3a168474681071b7a003a255c7130776012425585ff83ca27044bf865c8bf7099438344f584c21992228c5670ad603740f283e5001d) (ReplayFast.packedGroup 6 0x26c0d980490ef6336a0d9c5db119606cc20384a5920e39e448888ff09f2263451b82970e71114651e84050bed101e2d1809b0bb606cc38b8a8f147a01a42038f230eee0e342f085df1bf5101e3bb838d069a0c7412f876a8367176c465890f0366026c37f85e10bbe168c5de840b02b6079466e867f1d4a129422841b3813633742ed85a311d224442c181b319251016087809f0289100e33486a486d72ef41ec41db8c2a076a04dc09b0e2a02dc2ed830086431a1420342338a0a1c3c168836b14cd026e48785db0466026c21d85a30642232c48388ab11fe2ef420188e9047e0a241438bfb1b761c5c73c44038bb63a544c64321923620dc09cca8f047e0e5c4748e951196241c45588f511fe040474288970a4a264c16e87030bf204e403487a7047a21243d988631dbe314c43e423384661bfc04d85db0bc2177c1808dcd1382386c38b878c86033a5448388f5112a08ee30a8b5e84671bfc1cb876b0f1a1c5c48783970dfe026c2ed85e10bbe168c1808667046608ec4ed825b0e02197a180c6ff013610ec2ed823f0b4623a474a88cb120e22ac47a8101112e2ec416e8703081617e411e815b10c508f60c18cbd0a2239b20adc6870cc5026e2ed815b106e176c2d1809b0ae23b0447481b3917a2dd408040ff917a283447a409b8bbe176c37f815b01361e343b5836104c2199421883e50ada030c20188e91d8e10143998c6e813706cc38b85db080e007c2f086ff0a9e197411e81bd0016026c18080fe83671c5c2ed86ff0b461a540d987010cc9056e2f085df0bb6168c1cb815b0dfe356419082c3147e232a190c87d0506232c27c88ff131a22ea13ac4f711fd056e1cb876b0f1a0c840ad8274864325542b0896c84eb176c2d1857682b7056c1cb876b0f1a09d43a2831c82b70e5c2f385e10bbe176c0ad822d1a21056e1cb876b165a0c840ad84b3096e15943a28c0a896738542f54321872e1dac3a4832101be0c7a190c3970ed61d2400783210ca612ca190c3970bb6168c06b856d06420f9412d86650aef39fc46544b38bb6168c2bb802b0dbe12cc1f3870188160402367c033006e17fc71546618cc215ba355c39b1e551a4633b88628ce7113c47f441d883a1dc2335c39b1ca5198626b83e50501195e17c8b108ca70e5c4f1463d992e31a2047c08f1221184647488cb109222ac1718143196e028c655887c88a317ec2284497893a125c2fa46038d0e33822fdc90b0c2a23e2231c68f0036118a2f5cf7f1a65179e3c6876a8ad30e3437d876e8abf2b1c3b4838f0f1914b6681856b086604a44cb45038c3a140a27bc66f117913d65c98be686d70dac4b444ed8ae23b1a267c3b117dd12ae1cb876c894f00e41028ea70639122e745889488f73e0c7a5845791da21a444c43578bb600dc21783bb1c6a0d5a228c8f91836219a226c771077617fa21ac771086a0e6c0da803909ae197a21ac407073d10ae37f8dd1083b1da41c6878c8823241c31e86a0880f1bfc670440589da100e44c8917115d0fde335803887c706cc06443e190f2122c14080271b2908f62ef85e104790eee37e8b4c875f0e6c70d421384263a3a1abcd851db60d5c00743ad94e20b0a1d0c0391ab23d52167c9111156212443e88e9059e225218dc5df138d0c663bd85e119bd0b7e37b8ce084ab1bd44a8423d8862079211ac1b505ea358455d418983120f940f241ab8dee1ada0c9c895168221f205bc0bd016e06462f083991789049e06e8109873202fa05bc0bd009206ac0c880b7072a08d40c9800b01be04244ed831f0bbe383401c87730c82049a11ac395037638946a4865d0e561daa0c9c0bd035602dc1ca8049032608d42ef80391c4e1cac70d4193835602dc05e80490326177c01c86ff1b5906ae05e80490ef60e146088e1b0bbe00e205bc0bd009206ac2ef80b700720e5c595422d801a00e421886ff166902de05e81ab0bbe012411980b700720e5c116423380723a9c37f8232816f02f40d585df009202dc3b9803902bb0e5c70d40b7832202f40d585db047a026c2ef85a3009200e437f8397001e196c3b583e50cba09d40d9801f02ba02dc225415d87c215b205bc0d715be057460280b6847b02f40d585df009200e411dc6ff001e108432d41ab832202f402481b9021206ac01c871d138d08d6024867d0322042402480bd037200e405e80490dfa003c3358a851afd042602480bd0372002406f8965007215bc37e848508ee2a1408441b9872e37420d5c715032600e402480bd0dfa196c217809b01ee06bc4f581ab138d02de39680b682bb035c56f815d017106ae00f871f0e4203fe07f8236832702f4024800f032617fc6e8803883271bf4215865a832302f402487790b962be44e38190824f0eec58a8e7a817f00cc0ff40bd817a064c09980dd009202fc093803303561a145f9871d0e4a25ca0d5c715017a064c2ee81ab0e26173401a85a3037208d421883e511d6366c6e18f0f0d5d08d605e80490b463c3c32d41b9817a064c2ee80bf026603740d58f450e2604c42d181b9001e013c7748bf300a211fc4b788eb0d5e15c43718759146e23420fec4b1081106e60d58487017a064c02480bf026623ac21083e709623ba20d5c0bd032604cc06e85dd006602fc02481ff006600d4383800d03fa304c119419383261c4c05e8049035619f420381b90636))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7601d868713d505061378361115623a448789071d2a23d445e891d0c2a0fd433a8cfd1d82145c0c18185053a16041d485f30282111a0fec76903fa003c0d7866509ae0c5e3a1856683fb10dc0fe83f6859f243c34888f484df026c3b8803b178a08b637e8038842f243c47a8675117906ce45a88e28077026c01d8049016e374437f825d150a1da410b81b30d9e3a3435b867d0e523c7425486e10a6615ac0128d94842f026c019803b00921bfc05b8dd104c2101401b81b30d9e304c6aa41b3806e00ec02486ff013637441308033016e10141f0828103661a0c2ff41b380661bfc6e88769150a0e6c1c68321089a007c395804b059d064e3c6876c807700ec48741798516058e1978e28807700ec63a803b006e026c0b186fb0366075c0bc841d158e0d846ed8193115621f414582d1056201a44cb85330866150c74b4193807622520bcc09b02c61bec6e8876904ba1d0435841638076026c20e8163153e1ddc0bc890711fe186c38b88ff03ae1b8c48d864908162af44cb4179813600dc01d841d02c62a7c3bb823f006623a447f88951156241c43e8e650c360a2c168895d0e22064c15881a300d22dfc4cb85330fda05e414084330186150c10b884904de2f6a0bcc00b02f107d6446887506c6228a0b1c41d007600cc01b809b1ba21bfc66e83610736098420283e10502265c06184270e2e23d444a88ab120e21f445e861519fa0a2c16886750e222884187831509fa087419681f48077058c1cb803b006600dc04d88cb158e1db46ac825f0f1a133c1cb803b0c82058c1f688cb158e1b8c04d87fd006600dc4888e79120e21f430d82830e221ce439a8a51064e0d0c36084a70f4e003c5bf822d09ee2b520b1c397013600ec019803702c60c5c63c8d59058601a4465808b05a90c5e1f6841d0e2e0e5c56386e3006e026c3208317037200cc547891b0c92102c4cb85311bda025443e868d016202cc52683a110c5107601d88ca87db026c0dc88fe845b107c6f6403b813600ec11686fb083908b611683ed0a3a20da1f6c03b045a1904252428d8b6230e2116c03b013610aa09cc2d1123d00ee01d851d045a04e4455889503662eb2116c09b027222ac0b1c39702a504e638b803b0a3a04e477584f9047e026c3aa8555123608b437d81d7046623fc44a887d05a20a2c54d81e102c6148a0f0c5ad06c6078400180cc84d313e428e888f10d6184c44b826918e60a3466a8bfb07e2364a119c4f911ca223447184b70c26148c6468993103508b628e803b106e04e64878717072e19041d1851d007608fc019803712362a3c1f686e31ab2097c4ed8139045a19242058907046635241618325012e3bfc05980af0d1e095c5b242338746247454784f9045a03ac4c988e90b6221f447a87b719aa08ca116c8fd11e2288411643ed872e0dae04d877084673a146ab422d91fa239447885b10b5a1c0c74289488273147473f843b0271074e07581e082c7105420b823312d6149201dccdd11561bfc04d8dd104c200cc0dc840511d20dac48785ad0b620e6c1b0823f0aaa074c01d887d019b16b42d882d1185e1eb43d987cd019a22541458b41042e058c3d3421786560e9c10b830a82c700842c083ed02c6284a0e9c0370a3a1bfc1308e1d07360d84322823f0066003c33285ff02c208b420586670876180c64681d310f9101e195894683a713e4168807700e630bc01889290f6e1f8c3d18015080e2d040d481d3170e0fb2203c88f10a2225c0e98946880b002c0bc866486d7026c27c8dd104c21bfc4c8866482f30f946c2409b9bfa101404d864102f201241b58cb10ef61dcc44a88ab1cf22692202c09b02f201241b58cb10ee624421ecc68505bd0dae02486fb0bc2177c2ed826104ba17fc6aa86b70d06367a0bcc5db119605e41d1823f0b4623a41b5809b02f206cc488436b8b062a0451b8bbd147a17d42fb84bd080906ce3bb8d6a82f3176c04d8641047e168c0d9817907b2229c45788a30b06227c1b58a81082e114451b43d98bb605e404d864107b2168c2ed823f013619040d98eeb02f2101c154888709660dac2058417147a01a4355839b0a2213a403482a9047e153c48a8aef151113a6355839b11da341435c866b18ba0b0a259c88d1e7a29041b58417146e28f46dd8504880f0f6420388a3110a27644574407847e12cc443836b082e105420344b3911a224444c8f3d06d6105c2098c931b7617d43ce849709d1101e0f08881164226920bcc1b302f205ee38b891a82f3026c32085db03663bac11f85a3080e0aa41cd84b30ac2228c44f88a709f22ef451e8417050a102c03486ab0a9e14440bc892915122fec5018a4f02f62e1a0bcca3d00d23a145de8417148a13e411f810f00e22ad441c8edf10a62da44a38b250f4205e42f845618136101c2d186410bb63bac08088cb08160e6c154823f147a01a435588e911fe105c288854f12860a1457789ff1511153e1628e4f1141144627c803b1786003c28b83e9103d12ce04d86411129101e45584b30b46176c11f809b0c823bac20388cb11fe21f47328417082a0b441458a668a0b2f0c54444b791ca21d420b841503c112ce2d185db0201101e7498891111221ac291852500ee01e45fd861f051a32420d9c90f0136176c37d86410b4622ac44a81010816355447081991cca21f416881928137) (ReplayFast.packedGroup 6 0x10bc37e89971cae023404d80cd085e265c18d8777006a00ec1dd8085012a1d0c4b24085885e14c44cb86fd006a02142a181fd0d2a196a066c08d0076026c01c81270282254c0a980e1019a0e74049876d0326265c299871903b205d422482bd05860bb41df81c1026a05bc0688bff0c85033604d808d024e00ec01c814112a603340ce418d87d2146a066c08d013600ec01c81270282254c0a980cd03a60e3c56381d902ea0384276841f19d215ac475800f0252034423f86a90a6600ac224818d0c8507664a9808903c2265c296852b0865074e0938153013600ec04680390282254c0c983611bb604bc09589970ad610cc2b881e108f5033604681270282026c01d803912a6054c066838f158e1b8c48d8673081606764cd812909da15aa0bac5531a4503360a98127013600ec04680390282254c0c9812f132e102c44380cd0dc6246c22740cd8282023404d803b0072049c0c9812b0ad615bc23f85a101ca254c6ed8153025e265c21981e1110e10ec2b8840b019a223c0ba866903b10336046809b007600e40938141032604bc4a98ddb02a6265c21981e105ae04ac2b585711f0615bc23f85a1020e03941b08887019a06740b081d3134a115a0e9c8af114a39a45e486130e221b1c3628a22833b376c6d7800e82eb3e0c4468885111e22641898ed71546300c266824f1029054e093809b0076023401c81410de6157a066c0cd1145050638b809b011a00ec01c812702ea054c6ed819d025e265c21981e108160e741c7891b03a61b8c0a041d3813600ec01c815312b6371a0a9c717011a2b1c371809b02a6067401d80391236078c04989970816074c21d81e1057a0b0c1828199038a193c25788f083c7026c0468153007600e40f1899b00d2022416a41e3833a049c04d891b011a2b1c3718153007605d401c840b03a605040f0c0891855050654981d903ce07843248613114a050410341e186ba3a620ecc88f13aa22420e9c19d024e023404d876d007600e43a1852c833b026c01d808d024e00e471585e50e86371a093c1270136023401d8039034a067463a41a5825e04ac3308996833b00ec0468039158e1c140ce8e451c5e265c5588dd51c8d067604d876d0eee049c0ce8281018622ac44a8e65122d067601d808d158e026c382876d007210b44cd81290e8615aa0bacd1d0daa080c1a78cf9128223cc26841278076026c0938038811b243c046832118e90336476887505161482057c173037d0236057808d0df2026c2428baf0ed102364658717019a00ec72880af013600ec06680eb12360c840ce80e10eda06940e9843907aa23d43718a611b3a34a40cc808d0586003c03480870aa20ae443c84a30d5a0d6c0ba845f02ee284c44e41d38e86340a0d2c09b007603ac47f419d813600ec728877081d7394471540cd8e2e026c01d81d9015e0334379891b06421b8c34b87550aaa21f4455819d01d613e414681a481d713e41468891110a223c0f180eb1a5208cc4b4828f1bc103361b580cd0e2e21f404d8693115615543aa8321015e026c349891b033a00ec1cf810d0d2e22540d2c1a511fd06760fa88e4819b02bc04d836b0642376c1b0887d01361a4c45580cd0cba066466740cd85a21554474889505162a6c158819900ee19942058431177a1a1c066819d10c5069616881e304662d040e981a50c8e07845de423386c60da449487b70fba09a20fac88d114607d4119828b05a2069415743a1872a321c42d803886430e84057809b06420ec637c8a8a86430c841d843d5807600e21d8c3a1013602bc42d803b190e00e208ac6f9022a1da21d0c0af07421be401d88f3013600ec3b6803907f603747a2800f1a3a1d2c1ea43a1813602bc3b88769064204562428114864300ec4794115926e34743a382030d6502be4658115015e1292125ca8f1236192c47f4115822a02bc01d809b0742092c4f68a750dfa388c190803884970e8446588e9120e160c27c85150e6a21f41418b9d00c21b043618c910f56188412543a1815e2442190c38b01ba0c840ff81bb076108f63d587a70f2e08f403b8a4686cb1dc41ce8435126d0c8606e8399063d049e09380dd001a0a0208acf27015f026c08a80af0e2e29843a8817b8eee1d92057c907119602bc44a8115175902be190809b022a0d9447f8c790dc6137c26a817b072a295c74d88bd03323524161806905aa0bcc05780b308ce118431d868e86cb026c01d8e51191508ae115820e8643045419088c910f60a0c38b8a8f19210c86465887d022a09ae13588fe853b1944157841519a9078e20b81e284d7186c77a41158076026c08a877702731db44e38a72822b04e408a88e91196243c44a89071d2a22ac154864512860b741428e8506ca32444ff86150c42188c42482a111ea0a4402c88630f262f043df88050b0201ec51c8cbf04d6149a148c921036a0324724897c819306d4064426f852238f208ac1390aaa232c48788951156241c732887d05160b4464886210c460ac461780770f2e1f2c08a8916847b1ecc3c88077197d078e2d68bbc8283078c43b4139813600ec09c8c79072a1bf401c80dd064a07fc0b98ab1010e243c424805f0c2104e638b826f073200ec116803b04de0d841cc814108760a7447488cb121e22ac483887d11ea218c4798139097230bc33b8a210e06333c11e819d1029)) (q (ReplayFast.packedGroup 6 0x77a042c907010a012c00385cb0eca22aa042c047012a012c04280070b96026c79a85ef0eaa155401c84b911963a5447f887d131a186c16880df19aa10540808527104201e4155879d0dce035206fcd1f01b61cdc39a833f0b161eaa06dc6c10d861eaa06ac4f919aa0a7420a82ad0a4d026e1ca876c810b3cd40bd404b823a001c3be8095008e012c455809b0186001c2e5808509ea00e46638ac706c2245c44a40858136001c3be85cb010a00e40d2812901b6265c7238ab101a9012e003877d1156047400380470136037401c80df02de012c26b8f490ae2280404a416f800e172c0b7411d920e232c003877d1156025408e804705ba001c44a832f1d2a1cc43be85ef0eaa155439b8ea50d821b0c68f87a7103a06440c984b90202067447f861b131a1054137419d912a1bf4064819c83270cbc74a80070b9639443b8870503260676431828516be0a8402c8d4e83270a446264191912a21f47918e65051605e634d830c823b241c46580070efa22ac0c8800711fe186c2f780950efa05e425c84f9006a011c2e587550aaa324468f8193189229ec1358161140221f42c5839518f2100c371819d0d861eac3d387ff103a040420984151a1504060808527023a17120cec7371a1e0c9c0f98bee8323241c4658095000e1df40c881938ae236320c8c0070b9605e437e8c790efa24740238179006a312453d8161012a13e437e80070b961dc41b08c7909721df42f787550aaa21f44558191068201e403b81931c2e22f468c8ecf0f561e9c3cb881d0b8a10320c9c7311d4a24ca0c8c52713d20ad20bcc047032200e204ac0951222011c00385cb042205e40bdc31b007105e600385cb0eda05d62c98dc682df0e5463c84db09be3a7c7a4415386522e3416c412793ca0aba066c0070b96124c132876c808f001c2e58047024e03340a0cecd1361033600385cb008e033408a8c9a824f00dc50b81d6822b1bfc3b440cd808e001c2e584aa808f011c487409b800e172c2b586610c0214c2023c047000e1dd43be80cd18f6026c4888c771129026e0668047000e172c0eb826304be31ec3ba877d17de352419382c51222241c455884901361aec36086c31a3e1eac18287d913fe017c64240cd800e1dd43be80cd01c3244406ac8951cca001c2e58895115605e443e40cd920e001c3be87750b9606e40198047072e1ff4025840b12222b1c37188ff10fa186c32486670ce213dc43188ab072e2b1c12c833d050627fc424801919e1012e00385cb132e0df42984047809620dc00385cb019a075c131825f0736012c3ba877d17de0b0c192832700d2030c06b835f042a244446584f90a4e23fc0238415120e263439c8a51050e3052066c8cb10fa012c1358906805b13e4648861d0c3e08f401683548137001c2e587370e6a15c4193863c812b001c3ba89108097001c3ba877d006600dc2e581b90dfe374413084051c3a2bd201dc5e11529001e0038715000e026c024804b0de61da43bd8e2b012a02dc01d80d5180e363c066856b0a660384394865c819b001c05b803b013601240258e2b0de61da43bd809501aa301c06686830cba15ac070cd9b1e3a2d1435840d581d61214585898b04a90336003809b0092012c3798769016e38ac6ed80cd08621c7432d404b800e1c5402540cd816e012418d877b077502ce1f2843081631a1411a404b800e02540258319016e2bd2025c007016e012401d80b10ef6012c04280388163001c024803b0136020e4e38038809702c4003804900761d8c025868313d5012e00380490076025404d8d7f07ee360405b80b10ef60e7c3b18361009628d4059803909c6003c23b85630b42041c02780831d2d02ce36d80b70ad6159c01c800f08ee035401580cd06b202ca066c0b700921a141b240b384fe084a025c007016e025444a80490076026c6bf83f71d4a02c43bd839f0ec610c433084d710f202cc04a8007016e012404d899f003e012c6148aca81670bdc17a82368163001c024803b013608b43b840958e26001a046ce2f194d001e003890e810b00d41ab4007800e021404d808d019a331c5638361112a277c4884007810a0334046803b013602541d0839518f21ff43b68bab09b6137c26a878d0ace15bc4cb85310ae2035c04585a10aa6123c258843b0162189c49781611092017c28a8b9d09fa001c28d40b198f21b8c231824b033234da04ac085019a026c1d88085019a023404d8095070a2b1c3fe8bab09b6159c2b7857101ae168424784b11876058447f8911120e21f430d873905061c44528834314450256046809b012a265c034808503260d8453e8266812b0214066809b09be2a2a042c717019a023404d80850df212146b789a31272321c08a869301861d1c1b086b303e62254455828506520c2a042c0cd011a026c042809514c202c46638a9f158e0d8418b84d7132e022c74b40b181360254066839518f21db426d8316812b0214066808d013600d401d8095198e2a7c69c8ac6812b02140668035011a026c04a80b10846265c6f68b7d12ca15bc3a184db08b102c62a98464812b033404680950a86328204ac0cd011a21f404a83610162265c0348a7c8163026c26f84d7062e1da204ac0cd011a026c042891b0d1a05ec547803b158e1b8c26f88ff0c96265c2988a4d033202c4059827d10c50216066808d1756) (ReplayFast.packedGroup 6 0x1c4436287a485ff2fac14f87370e720a840be84a119a203cc3d38b7f0e210b1e10d82b990fa244c4558df9058e03bc120421b85ee15145b98923057220c410d42b98a8a248c2178b73026630da10dce470a5e2ac20dcc1330bfd06de18d85ef05fe1c5447a821b11b613ec15c868b036e2b4c00c81b906b60fb643e83e193ae23fa15cc21b11b615cc38a82b884371c5402483e107ba086c1ec8038863717bc4248713122239e450588db017a36620afc15f1195058e18d816283cf21d40f3887087c315140448cac86b70d6c4e243dd8e263a9400380bd09150f5649988aa877f10b432d41158eda271c08a88f287770e5404d876b09c22e4c3828dfb04be2fbc1928351009a038a1dbc5d10ed10ec6501851304b2210a1d0c1251bed0dae1b588e6871f1be437d803886fb15cc15c436b908e282c46c4369835e263a1b2c59b06a50d8e550803886bf2314444889f1046215a027c04f001d0d763b581330ed10d6e2a08683084e2e1427081fc86b313140fb87eb0fca00c42de847081fb12d428480fc86af0cdc3b5435587822a3466c82ba867f27b4521833e868f187c388816b0c990d063c08752867f175401c433b9ade35cc548803886471754191433789c204aa191c5d700710c8626e813100710c6e0068b5286333764475431786720a8c65c82a705120cec6064123824a048c16141a98c2618640d443138af2236a187c79307de251a185c6b109b61ad217ac6f5161d0b6635886b70952122216bc33d19490b5617689d085a30e4463142b9917a2a5c47a42b5918628ec420422f953a27d207ec31f045e03f401542ad85062ff2155c20b06450a7621682978a62173c0fec53503fa14c2148c19703c90a3e6ef825d0bf903de32e80f70e0d0a3629c8533084e154a140c361055d09fe0ab85490cad086e4d184850bb2159c07e86f51616204449d8dc282db0c3c18685590e7a05b41ee84950436031213ec1430aea17da13bc77d19b509be114827a83bf077c452426b819205640da892112fe04bc15f42518eb209443ae4269807217546b642678db225ec436426183b21c4212cc3f51075095e2698256828317440a042278d821cd2078c2a3053e03c4113834684ab125c289424b8b16280a121c9dd0dda132432742398e1e1c2c3388a4d0eae2572119c4a11a1a1e9a09ec13d048508b62c48799028a17da109c57912bd084601282031bdd081e29d89b683fb14bc09881e483eb15040f9c4270d0614c40cb81e5026214d202ec05d0a29062e38782e305410566490842d036a1a0407b80c91baa003c558818b1565040e303860f020605620bcc7830a8e2b0a0bac4fb18da1cd4289822701e2127c3d380231002209c0f981f5052e05d40bc871083eb000c0208d1283e713ec28983eb02eb144c24f8b9d02ea1e420f3c5af0b4a220c003887283c70cb420341e19186233c2ba88c083bf185445441d98c4a001c08741d7917e0fd447c41d3836234da0dcc8d514b106961e78418833b23d446d8ce311d1064e46988df0ae623b20c8cb73057e0af42e985cf138105ee141898082f3306431086c882eb2fa41438a630d91057e47f815f10fa14044eb415f8b4a0bfc0af8a3f0579057e17b85a50bde02c447f8a45147a22f40348ae10a9a2b5c09283b702bd05be098812a82c707bc0f682790329054e5a18758825717a400385ec822313ec46d4075800e01d2075c10f01d61452087c4fb09f22302080c8db11d2325446540eb91a615cc46f40e1806e00cc13b81ef13820f0206fcabb036a3582029c2e30512014c15140cd89aa138430740958a66022401c40858af22812025c501189d011e30a8a4a8077044408782b0805b241c43e88f50472232a003c0070b9600b4024877915f2045418d8e51005a1c5400385cb005a0124023803b15f202dc3bc8115073e3ab438988950ed21b8c75288ab065e10442358f7b1d41011e01680070b961de4024831b022a0c6401c403b848200b6487803b000e172c0238d6d0076011c01680070b9615a408e402d8076011c042802d009502166b98100805b001c2e58a83012a021445588cb11fe225443e8e6505160b44016404b808e012c488409580963b4a042c0070b9626c40a08039025e04ac4dc89970ade14ec692404b800e172c066876d007205d400340478076001c3be8775008e012c44a89111156341435c8b0c8097121437c80070b9625e477b856f1e7603e2023c0070eea1df401d85cb0096021404a80471196225448888ff11560b74142832f0e6e3244309861d0c3e26942c5829f044a054a023c0070b96035404a8ab3008d035637d81d6812b38ac1cd80ea810b001c2e586410741012e00387750efa00ec76980e0805b0d044d283370b1600b2023c0070b9626e44cb853b0c02340c219403b921e001c2e5804b010a00ec0238cc70ed1011e48380070b96011c4938085009600ec18d8c08808f021400385cb009600ec04a876917c2136c7ab80068077012c02380070b9600ec4d881a5007100ee04a80850096011c00380d50072224c01d8a4310f60a2c06f88a881ab03540038047115604765218038820300ec01c40df86c6001c2e5816281ab011c04a804b010a001c2e5876d06c2394443e8895143e0cbc14581791a0902160258047000e172c79a809b010a26c43b4803912fe3b8426d89970a7e))) (q (q (ReplayFast.packedGroup 6 0x55400d859f09621182081c0bd01061de40b68265024a0e6401c84ef0205049605e816d04ca020c3bc822f04d21bf401c81250c1615c43898ea504823cbc39e4269845e225414287551ac607646a3422f9ac602f40b6826501061de4134839f04820494797860b0ae208bc50283c2820702ec081416d8ef21db20aec2651da902f63bc8213112a23d4003875502ba02f43898d6304821dac3b481d9066a0d842d182cb0c26235c72e816c85971d54130422f90e20d7c4bd8ae1107902f63bc8213017a2a4a109c76b0ed20e5c19140bd817a0a1444a415d82ba22541428213045d0966726835d1ca908be3bc876906460ebc43e421384263ab447a8779000e1dac3b48dab0d0a218458f88588427084c6b188ca84270b24389800711ea3ab40ae889511b6140452588290bf502f63bc8395017a026c3b589b105ee175c19185d504be0f02041c493045e1de4109839b073a0c8c0414213891608bc2a3853d0e2a1c4c109847704b20b2c24b44778a7a11dc46742138eaa0764003871b10de21cc43b82131aa109663aa853d03b2151c2a58007107e210c12c85130af21c4c426449795260d844b0449389261de4134848b0a7a1d540ec8715112a0a146a344938a7a1d540ec85470a96286a245c22f072a0d842a5853d11962124584887c878335d46fd422f8ef208bc20088fe845f151c45e822f0ef21db42d18a44845f0f0429e85470bde22cc23d88c709161c54117448b8a7a2d5223dc7790803386c20044778a7a001c4608547116617bc2bc871513ea0fd4721422f963208ba0aec779022b04540ae832288e31a144e744678ba63002232c64d049e1922231c37111b9117e3618ad1193e2f94515445d8afe2bda22cc2cb17a1115e1418c2288a3173c2e98038889f0bcc22742918a6a14c40448290889f022c4cf44478b823482071c0e302520022071cf3f0252038a187c9dd0dda3182010c021094212641878b5b1ea1004e1fa86750e1618d45068183030a05f45bf879f0f4e128424d851b088e017c00941918a7e0642226cc83029101d6340807488930b341418c44887b0a0c1668345868a2bb439c4439870e0e2401c44378b7a34aa21ac1451a5d0646177819088672c9c59f876c886318b460e4277946e144c5ce8c0e823b1df413b811c82eb15e40ba442b82361d72211c1b515720bb46b0426984d20f0220ec17d080a2fa208ec323138e047220bc58d00b910461b88aa8881316d464185f682eb05d463544078512016415144058e161c3c5c144038eea09a46b9840186461db2187c1cb0c6618c40be830e87f714fc5b943bb887a144a16dc7730ed50b5e00383ba81b304b427a40d385b60b5a05fc091017d003e069800e8123036400740658122003a031c063001d002e005806481c7002c07140098012038a04bc009012d0fde2b98db287df13ec5b840d5806e00cc09580d4867f1df419f401f9c3e007a19fcd73067d0f562dc807914790f0e05d884884d335cc1ce826887831de43b6876b0df60c8a1b6c2df01550c667688318845314cc29c853b086507563668910833b13e44d540eb8a92150c47480eb119502b60ab85490c1102ae01c86f513d501361428895050621f4090877712261e041bf8c350ff20d3438b87430e82274415d804d02522b6c12d8039001e06741078029004a08a407183c1086e2b1459780ad015610240ea84d2833b11740ce412186fe30d43fc834d08020f0c1e287b504de08a401589d11a7a0134007820f02421b4c75f845c863714742f785a502be3a0a17fce2117ad0b1e1bc8af30ebd086e401841a81d717bc28e821b000e03aa10dc5ef122214741d189131d0637ca05dc713011e012446d89110af213ec05d88bd0a260fd45164191811606420afc00711b502ee047815f017507d62c3873482bf023c47f815f10fa0a0c38a88f50c2626020afc1f502be0bf43bd838b05761db43b58b1d09c235620afc15f0a9a07d417e891304360b1c74e89d100d223a45cb88ca858f023c2a681f50e2a057c10d88cb05fa23d447f878302ae0b1c44a837f06aa0aec1e4834919b10b1e2808d7084370bf404589d103223a720afc71511ea07d40478ae102f21dec47481b702bd07d612088ab011e0cf402481e598da236a05ecd49072a1de43b6876b0bae17546ac40bb8092236a047c21b017a1dfc488808f03ea1e0c74188e905fa244c4658e79192628dc1f480510e2a23d41fa88bd0a9a1a0c5cb8bbd00d2102c05d865b08be052c26a81e4817b22ac0fa89130e26244462c88db017a1ef4058836d10f9086e0fa8913011e086c17b871517723a5447a88bd07ea1c4c48880b10a2615e446d80bd0f79086e120887d043607d46fc88ab11de244a10dc08f11960bf438a88f50e262ee445e83f50436396c3428863003e0b244fc80510cf1086e4888c9311d107d6120873103ea023c10d8ead0e2a3a941ea854b05fa396c0ab86830d0a336c521801f067e33ca10dc08f000e1cc4075c8db122223a42ba817501d507d600388db0ee6086c488408f8e2607d40478911058e1c542f288f5120e358c6d888e8858f24440fa808f000e236c10dc77b0ef222ac4ca88e8811f086c43e82c705fe218c164808e85ff1a140db8e5b11d1023e38a88f50e26244410d887d050622f417f8345011e2fac05e83f511b615e427d8da70a32) (ReplayFast.packedGroup 6 0x4bc3de80b7143a109421087591df21b8c32e82d9041206fa025c8e90b061c54055804b033504be47485830e620e62055c12f11d2244c0f380b711b616a427d87150b0621f44658283015618a44784235930e218a118c7970fd108b6048831e843310dc1288928815f096c057420d8f820f120fec04b00a907c63dd892883df03ec07141ed80b2018449f41e7818a22520ebc04b07b906de2148abe832f07b411881ee81d70bc44e8837f01d638da0c9ca83032e32c2019c037006604aa0c7c7b70fc2069a0b1c3530681054e08888e8829f008c40041118636232a027c2b7009d043e0bf834314a9041e78c829e81671b0c36087a681632d1c43282c910fd02ae5ce8bb30506140c4a2861f0f2e2aac12887b6808b1a1c1b64043851624d4524837316ae308c62284cd16c200c402280430fd61c4455b831504321a7a04cc25304dd023e128822c810b13ec2b9851481070bb413540818d0e109c2a1829080cf082c1018091019e11f4015404b80960f6434287150e2602c4083818f011e05e405580830e3e0444371865b0cba10840d78081029e019c04c810f1686054c01480b30d7202120a9cddd1059026605b8f03009e026443c856b08fe16820a7c107011e1a141ec80ab01061c7c02587150e2602c40c781110dc6196c210865d035e020401380250dc202ca040c14b0102195a088c179122606dc0bc81531225020e083808f02f2012c058818f12261a1457080830222196a041c685020e0bec397808f15c205e402580b1031e244c22a808302231b8c0db8b430895020e047818f020e05e4389804b0d0a0f6405580b105f61c5432e81af010607c413c80b30d72370c37084a911d6043c5a1808590ba021450782b481671a1432e81af011e10840c7810702f21c4c02583d9015600d405886b1051e2d1405b809103260c7c193873910b9023e0c781070e261c54342808f1cb602cc05b8397119e075c78640b3820e1a140478e5b003a1e0c02580b1031e0bec389871512260f64088845b016504461cb820c8167058c0d78d7701661bd401c814f063209e41e58dff03e102ce32d8951016620b2047c18f00963a0c389804b122602c43ae8715011e22540628b38811f02dc0478110836f02dc44a893503ce1d620c7c04b020e1a141ad818f085e0f6401c812f029e174c29e87831bed04460c981110761063e342804b0cb61bd40fe853d025f06dc474408590e220d40428872820f02c415c804b8176012a041cadd1a8a1ac2025c6850de604bc1ec84710cba041c0cc818f0096233c57388808097063c34286f308e219740cc83d9020e001c02588c115ce21ca025c18f01061a1437982cb08e20f64083804b03ce21b413e88748097020c34283d9020e012c46185010d0a0f6437981070106230c0c7807315b1012e0c7868507b2041c02588ca831f020c34286f30cb6102c1ec8107000e20f44208caf107d04be32d826905b5041e3798b3f0bca1c7c09740ad801e00aa043c15705da1524344827f00322c0c0c7808706be00ac082810701c200e427784d3015907e62d48efa83cb017c4f8419b96321cd2075c7b501c5031e0498e32817b38cc332407f97b2066c4e984cb083101d61e1891300ea0314487407598520cd439c84a103ca01d4142807f017a236c4ec88e914a203ac063829b0e2239dc63d8e9483cb031419a8285121e06e64ff884881d70a1403a83350e7230a425080c71d6e1c4205ec0751852089419a8739094208d405e4075850a0cd41528c290e721284079807511ea06e43d3850d00b207e203ac335150e031448782e310920b3443e8a1311560a1415283c30e621ce41838eb3122601441628e7903ca055c3c380750a1a0164465871101d622f421188ff16ca187c30e8a09191a1e4c2e0849081d703ac5814235866a1ce42bf8c2909420a1411a82fc87870cd41c6c00703c90bf6063871085431df46b5877d0542290c37c803885431dac3b4838d064508d62ab850702ca39620fccc190e2106e65f588f4818f089471880c6832f065c0dc40c5818a1cc473c8a10818b0f4c0628049066a0a1451682a11cb621240fc8783050a0cd4150872f0a7a151c02f845917960bf411a887c85fb35745b7885485431a141e18bcb10c507e619a8285058a0bec17e82a103f2017c5cf43d387a622aa0fcc335050a0a844148b7a818b236c38a88f5066a13ec2bc873d0d761b143638335050a2d7c5f486170c5603140fc8bb718850f4e14283350db20f0a063c62b018d0f061e98ba4875f16ac1fb43a18c3233921cecb911e9a0af21cdc6c108bd0e6675288f5140e19521cbc3c311b60214465435f89e20ffc23442f79c7e0c72038c07100da24aa16dca8503720b6a165c77b0ed636ac3b4426989ba2a12097c65b085e14cc3b8812f0bfd09061f88634845f0d0c5ee8bf082db1a1c4fe4115886e040e3d98c471135027e2d28c95013e17da066c775022902f62bf87aa81071c5406680bd01061de408186ff0dfa11ec19181250071040e05e8007048205b419187670df6097c58c810282db090406680bd01061de43b68265024a00e437c8b191ac9049601a83a0819b02f406683230df6097c3b380070e260904752810382060c4c39e4103864e0cd418e8894819b02f4081877901062b0c00387130eda290c4fb8265007213bc06686071b8a)) (q (ReplayFast.packedGroup 6 0x9240f84363893612846604037935600da1afc46b03610d6e3ad86eb1a5a26cc494400592521f7430a8971143200141eb8a2b136a19b40c74357809e022c76e81be86ab34b4623875a8683037418f433592522e6c388431381b214c20dfc2eb057600e202ec58500b9050e424814311d102be431867b117901ee3ba8400800f1bcc3ba8e4d000e32c2006c0af037e1ac435b800d0da613641894035897a140420d88090f8a00d403d431b841e00e218cc5c108562aba014c70b005101fe336807e84c70dfc131423d87c608f210cc39504310c5601288b88627155424443058ada236a181c56b11b503e607c88da85ff120446d42fd8b32236a17dc56311b5034606888da81af035c46d40dd81ba236a178c59711b50bae2ee88da85b7173446d42d98b92236a168c5c711b50b3e2ca88da8597164c46d42c98b22236a15fc48511b50aee2ec88da854b121c46d425b88fe236a0b9c9d11c6e0ee41c282d505860c940b9825b03821fe4658800880531c340144021893a008203fc00500fd0a36166845684c70bbc1aa425d9cee078212cc2ef06c503fe07f81e0825f19ec09741338cd2260a092c133024908f606482fe84570e1c6da419f8872067a10bc6870845083e29d8dc880cf082c03341ff8eea09620b6c0190d0e05b20d8c56711b5065e2b788da82db06d40b6819719022aea058c3fb08a206c404582f3057d012602480b083df012416741ab80920a32026c049009905c6024821682c301245344129809222b2084c04906090406024878a81cb01242a840e380920c0a06dc0490f090366024855281870124346409b80921a5204bc0490d1d0236024891a806f34b412887b2806b2efc2ad403380921c62014c6170c3208f2003c007150604cc19189c104ba35540d583e505b1009e19189268013009c5f7839500120b0c56d825b041e05c457d8911005239f416a80e48053009c4e680c3072a00241618bef04b6244400388db0eaa00a401c8bab0dfa076463c85a30646234c2ad4029872a0024161802717de2b6c12d820f0052001c4e689110eaa00d411681090066123463c809b03b219641f383e9006e1df406d403791a6144a019c0d9011a259a004c395000e00240f7831c80130e54004831f004f0c9c1c689108013001c1ca8009012e097c63c80371222236c79f80e3004e123408080330a5e0f9c46983e917a90406004800701860e5404b825f18f2168c48888db0eaa17440ec83130ab5025e0ff820f004a038a004c395000e00241028096801339840044097812e0c8c493891101cb001c06dc3131b19025e0248007072a0b2c6a481611222025c63c809b02520404045878d0772273406180e301ca001c46988db06d61ce41a1873501b623fc283898d045615720f0c049121d04a60248e250f1a04a44d6410180d2001c0804097800e0e541658d4900d2168c0988b3f012e0bbc00388db1696227c0f08a0080130c74004832484570a24164420d841a0f220fbc2a5027103161c580c50eda07dc15d8263167d07de3b487e7167d01263898049122105c60b8822a83e307c40fb42cb82e607bc56d413b82760dc41d442c988de11b449f42b985ba30920facbfb05123d9205ac6690c260b7470180eb030a0a243ab86350f260f3c4ea409180be01ea027c08b16e614e42168e4116d60b0c55880b5009e024461840bb95022ad43d340439a5e07d2020c041017500064d9828b008600045b042b78e16307a15ac2890f2d0ac63d48758854b337459f41398eee337409c429b836a0bd421c8ab885230d343bb83850eca1dac19b812d12b10a3e6b78d6b086509f612687f481f70de44e1403d807a1e4a004c0fb00110426096810884df398c030862f062d09ae28b82990c6909a651b83390a2e12741f887a70f2e0a245c54253812614e211ac7b31932110a0f7c1ef0649067e177839c82ab19c40cf861b061e29fc64f8ad1023e1fd2056c70d0861019e104820300ce00e423c8ce7015905263c087530c1a055449d403b80760522113c45107f508663ba840304260b5c3b686ff064507f62c58a39093e1cfa03cc0790562047c51e41f39356079e6168948831319fc213809300ca0ff40c483e683af10243cc87f4811f1024047419b8c2a251208bc61313a611940c740038006045a0bcc9f10a1e02920a7c1a11a2d04be1758b8881d719a467d821d1305032e2c38226817700f4158404b9352232a005c00b1025012605d87150196012446d84fb0af2213c06587150092236c2bc84fb0096144c1fa88bc81971c540258236816f16dc4d582190ab61f24065404b8e2a012c0f3404983ae0122025c04b016e0e5a025c04b016e236c2bc80eb02f23632075c04b0a8e07cc05b88db0af2363402580b70f06053c09782f106fe03ac15e82bb0696038c7a282d10381053e0258783016e04bc178837f01d60af415d83490696038c192825b14b904be43e80bb109208d447a411988e60462025c04b000e236c27d88e90b0602ec0554117829e0fe2062c76d1b6e0d5a025c04b055223a44898583018a225405b88db09f616a462f875d0eb209442ac855b022e131c3fa404b8e2a012a01fc03f01d2032a025c8e9025e236c025837c825f02dc44a804903fa0f72025c8e90096012446d80bb09f6160c055ca031091012e341835b0e2a1a0c025891302a6) (ReplayFast.packedGroup 6 0x3824388404b8096244a06fc4bd097e2ef2025c04b03c101e634380de8097012c12f88f51156012c08a807911961a5c2088f170b6e16fc27c889511fe0e84377861312521c443ee829317f61e4c1f883df034e380203cc04b1196045420886450d2e22541e580791c21012e02581e083eb24a43ee87b70c2613e45f4871103ea0ad41f883df0c62069e24a84748097012c455416b893e128451c409182d6069a025c11511ea232c74a8639009633246618113011a23fc30986491a0e0f4a025c8f511962ed45f48411009623fc377861303ea1ecc3d687b71dea1c4464687c304d20a24048404b8d2e191408986f106de012a08ac031022a09bc14a891282b7109c0ad829d88a224c214ac8ab112a29ac62a889517be168c498426f822a0c020edc1db120d097e4558a6b112904564898031022a097c13781e1115618e40468c55151e23d447f81f11d02279c3ad841d1a0e07141878371031d09be018811504be0c1c62a808d151e0784455890711ea23fc31c8759083a380438186a30d42341c1ac425f827a05840f088ab114207c60f7890711ea218c35f8615030610742038635181a018418b413d884e14ec49883690d0e174c228829d0a6a056c79f806504be316c19241159196244c39885ef006204cc0f08639115613e448388f50d7e1af45f4827704de1e9c7c385b7022904ce183813d026607820b6c3f1056904ce48988cb18aa2a3c48388f511fe2ecc64881330eb20a1c0c285c1188207c464f413d83c2232c455890711ea058430a81c50c723bd4648887d051205b442489a700be0fc418b8339056a0a5449e87f1027900c601881e084cb0b2c1f2827305a20c0c1e282a5069e080c06e803901f20c741328eee843b1c447b0898482270b2c089821d05b60b64108810500720d4406b8c0a8063244c01888aa807b13e42068a3d16de0e8401e4273954e0b441f2830304b6035c015421d8dee1bd410e82db0071044e165821d0422044a10ec6f70dea06a601c80dd060504be27d84ba820b24ec0824127855e1c4409381a9038a026a089c2cb065e096c1528e1500560e3406b82aa80631c5c16e87310bde09cc34b8031112a0f2c45e89b314d61d7447a812f0a3a056410e8113074f250c1d4415980f229aa097c8bd136629ac47a83f50eba1a5c39888cb185e28e42e081590c261bc403cc2451ed100c6139807906c20dc47ac836f15fa00c438b88bd0bde23d41fa812f074e0ee63ac89bd0992373a1d3c51d0bde1e7440b83a70b861d621d3c8f507ea17bc27d83ef09d6373c2058c8f04172fdc424412f8e62232c74a840f1472332473187ad1032163c2478e15079e00aa018c36115fa2a9c39886e30eae2cec38b86e3117a1a5c47a83f5098200c437888250c2638045228cfd0d72089446586cb07de0b441dc838c80f309cc03c871705ba1d6c45e88f509821b8c34b85ef0e620fdc28e810d043a1b8c11f86ef048a093c22888ff074e013c1938849025e218c0da82f51c7600e417b8393041608b21fbc8bd11ea0fd434b87311196012c6178a3905960564309875d11fe168c19782a50d3a28d41c64079825221f438b86970e6201e43ad851d11ea22f434b85ef0e621b8c076810d09820872086c10d086e0b4416583e506060f1412d80d7007224ec782802a81db23d445e824515e603b4386870f02b2257a10ec3f500621bc44128e0101d61b2c1f78c5080f322f447a83f511963a542078c2f14720564386861300f21d6a0acc8f502e222f467e80ff0c7e08745bb407980f22bcc37840f78d0203240ac826501ed09ce13981e087cb0b44197427384e613ec38b83d887bb244c4558f5910fa1d6c1418c4718ce2e2c3d343d9920e23d430a83d684e722ac2f787310c721c5c45e890702e223d41fa86150e0610745108f5f07ae09cc7c343d78e2222f467e829916dd0ad614382b48477140444a823b120d06be6aa86f3035e026c32d43d397d207d21e7c0d7063d0bce26586f082db0bcc0b643cb9e72244a025c04b12250f2647a8895120e21f4465828b03350e5e17f839683d726744d488c283bb030c0ee81ea878b0afc0d843b9854a1aba1a0c30b04f10bee0ee8f848033150c00c8d87077109e61018ee719da0bec4924151869a054461086f519da0d02100c2790692080c10043c382ae0e7467683b106922f8a1d8c157059e0ec412d8e1900c600aa1d8cf1b00720b6c0d8439d857e0c541ce414b9842054437a8ced0072052c04480dd026905466108d3f0d5e0afc152825b19da00e470c822c820b0414357410b8f023d043a98279154d041612d802a812b114404a400b8762002a070ceaf03c103060a882fd00c7035c155810b00c60a94182400b8a8600641dc83c3018200e4005810501c10f0e04483b98a86195a1d8c0190d1213bc2a48b0309a62ba21cec2cf07330afc1cbc2d903610e5612d81b0801734ec005438581ae0c12170c2e110c50d9e676831e865f0b2c0d842e58ae230cc16542c397220e120e3c539058606f4228402f805e186c26484c5145626d4353824702d20cbc1b381a705ca071c1d3438d81f20c0a08ac25102290e1e27d8b5e859f0b24167802a870b32cc01c436d81ba0b6c1814341868200e2118c70b09fe13f40d8846b0d4e091c0b4823086d70de43d942d387ca2d2207bc1b501ed09260d082d283e3)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c0f088ab11ea001c31c80350062057c08a84fb011a23a42b98085075e2e74289893d142601ec01f82b9019900fe27d85730a260fc40978115056a00fc3e5880f0b4e046203dc115009d00d6018807b000e00d2066c115019a2fa40a78710806b03b445586450552057c47483af0bc600d2076c7550bc6076203dc03102be13ec0af8639115623d403d80cd8e1a04bc15c8be90c2e07b415b82a2800f00c400384030432225414280ed151e26040af4007800e00c40af80cd01fe2a4c080c309130103fe3ba8f0704260c8c798838e819b00c40038a8f02be13ec03dcf6b0e21001e0188007019a2254549807b0e9a1dd40af84fb01fe17441db814102ba0e7c10381250a7e1c440ef832904ce212207fc031000e03341e4815e813f2bfc0954035919615cc28985150b4a32bc64a8d91013e039c1dd803481db07fc03d86fd1abd00fe5ce84fb0a260fc45f48b63007d026e2b985a909f610246d1809b0a26156412889af07a22d3a053c6130cd20c3c20e80e90f6e029c5cc40eb806e0c0c17e802a81d3184c3348d43083a0cd205acb9b1251029e0c282410569026e2c08254807f13ec01f404f80821c0c30a841d16fe1c441448c0d0a2e0a64736403f8a2a00fc3e34041944204f2000cb57000201a404e81aa806300c40f0403785e20e52018c7171156010401889130c7200dc474808d11ea23fc3ac86130c9210743ad8d0716ba2e6c05a8bb1112e2f9201bc0311226010437180370d2e18e4474808d11ea23fc67186ed0dde026c0538bdf009e2252053c6ef0dda16d43ab841d18ca03ac5cc409b99c6232c69681f480831c5c02088aa809f084408282fd06a2035c1818c0b037d010605388f5006e00c4489804114d6225402786391c16026c0b8837d117a0fd4696841d0eb60ee41b0836f06ae24a45cd820a8137109c07486f70dea2b3c0df82530071013e48981530eb1010605388f50c8a00dc34b803112261b8c04d804101d20df445e84c10c7234b4378823f06de09140ac81bf07562254027814281d31e544e28427037a06ec4808849154a06fc29c8e91012601940db80388083029c37188f5006e191434b89130e623d6443e812901d2066412786650f2a102c45e8dcf0982010427386f119f616d46668b7681d321f46a0891280831b8c47a843b01da010204dc6e3014e00dc34b803112261cc40a988cb1d2a383c06f809b06c62ef4666863908162ddc3328225044206640da81cd10c5037e33389cf03dd026e37188f50c8a225c5de8bb5199a102c332865b033206d4431809b05ce10ec0c08947100a106c1ed8962816f01640104041887631c450680410e161c340e587df024d00de0f08717006d029e01888e8806f22ac0188913006e3154535808d151e23a448388f51d0223fc56889e70eb60934671830f1a5a24a400287bb02d202d412340378e2e00dc0188913115623a448388f50796225405386bd0d7e29ac1aa835b0d321e9c0f18b87061a0c44074874e814f244c05b88e9120e0f2c44a8d2d0eba1d6c1aa85a30fda1bac47a861511d203fc21385310a72150c034884902860ba458b83ab043e029c196832b0cee072430240b79226054c78b40378e2e00dc01889130c7202dc47480df0ae223d4455890703e21af40e28d2d07ba113c4248ca31531037e01880370202037c05b89130c7223a43a983271c2a123c47a88ab02763344455890703e20f742278e4b10920f5c02f818a81bf00dc01886b9016f058447a88ab038a23a4483861501fe2834040816c806f1c5c06f84fb0062244c18380370ae22e7428a81eb115601841b880b71195037e38b8031006e15c417e82f10056085447a89130c8a04cc47488cb02d628e46608e850b5e0fd41f880df0f4e086c5de4037806204040d287531c2a123c47a88ab122604cc47488cb09f23a1448385af0d7e00dc3d341a58d7204ca0b6ca99109104ce465813309f20f620adcbe9025e04320a7c289181a09aa0a3c18309f618543fd828705121c0c31a8115181904f638187a6822b13ec2bd89c8821b15c455382e50a2608541f881ec808f13ec02340c785a20fea018c7170062078203fc11f04f9015e16885308097012c03f80568163081c3ca807f8dee114202bc04b018e081a025c42711c20a72018c8ab05ba23d445589130062012c02b83cb00fd024629d8667011a109c14b407f912a14742f78b790b4624c447f807f19060e9a03fc6130eb61bbc1c38c5080af012c08a803104ca01fc02b84b90b761d643ae89dd0dc60d847ac88ff1202056c08482c280ff023409e81ee80af015c08a804b04ca13ec47a851d006210ec3ac85a30b7a1d6c6fc836f0f6e1f84403893111fe184c4ea8d290e220694529809080af012c08a803108761b8c0d3814f021a097c47f86ef12521edc3d987cf100e1b8c086826509f623d428e85ef025e02c4431807f028e398c2bd83f10a2a015c3cb414791ea05b44a3809d101a051c69840b184ca13ec058816c84cb09cc36a826482db23d4309820b02da1c4212fc031022a012c37181a711ea1a5c322815b0de22ea443141a78cce2714046414f90fa3d6437188f50062012c29d8115021a097c47f814f034e218a10fc3ab043e0ea20a7c14f034201a44e98e750816168c29b425f822a1a5c322828d0de1069e43e8f59027a23fc3098ccf0506) (ReplayFast.packedGroup 6 0x241c42482e3001e23a40008e4b0069004e003800105da013447a801311960084012c8ff0c263c82010c001000e0bb442488f500f230f445e4013801e23a442482e311ea0004003829b11fe004c44a8a1506ea0ddc053401d800e0dfc3fc8afd186a082403380dd01ae00e449d802b0d5e138401b4013800e0d3401680248003003c00980e1004221f444a828b11d229242da80010081004e47a801d120e185400788e910fa004c07082831922232c5788041006a02040f781e910c500d647a8171117a013c20e870314420fd42c28f5e803b23d4007887d00260384141801d004a00d40f78863007e060c47f86131705007634b800f003900fe49d8151000d00d6003834d01810096003834d004900c60df8030805b13ec2b987f28027004c6e0402999521fd2009c013001e23a401485b50b66038447a887d120e212430a828300be1c441468cb9016900a607088f510fa241c4248283058e017c4ff8c3f149e04fc3ac82230dd22e8a009c00f16a2003c0148a93002600b447480350b4616d401f804181c223d443e88ff051a03a201fc369160e01145be8dbf054a065a01acf1300531a5c0078007069a0074012c03500522b8c01881bf15fe0cdc0128211020900c61e281a8803b026c4744013801e00c400e88e901b22d4401f8047002500fe00788e901b200fc17880130b4606ac2988b7d05a6065a01fc8e90026168c1818b7d0355004e45e88f510920f6409f8012803b003c5a8800f003a00c401f80e1008215c4025889511d21024000887c8097003c018801d007e036478980478b4614c42998d2516fa065a020c00f0062007401f80e1008222544748377000221dc41a886f00be2dbc5c6801280031474524893506e6168c000404181b23d3c0d883031a4a3b8a01fc007069a00d4014875302a200fc1d983b519da0bec185403f8186001c1a68acd15fa30d40ca81c3077a0772012c007069a009406b838501d60afc04f4029806a001c3a0893b1b5200a41c282bf007100d600382fd05e224ec0158203068100c642484fb141606cc5fb402d96ce3c4a010c87d02a63c4200fc4670635005648388ff112a13ec7a1400f8e2e244c47a800f002a00b401a80070322007c3c088ff1092011c309805f05ca00c427d8405004201640c180390456218a018c0070322212402f878105ca2d7c0188895041e0dfc61a80291e1100d601a84fb07d900d6003878105960f9416880590606096c15286d716fa08a2007c8f5002a00b4003800f03220a6c0258236801f003c00fc09102e1003e01a84fb10fa001c14180e1083a04bc086800f14fa0abc0348199016222f41fa851700a2017c42481570a7e007c05c400f90fa001c3c0836106e622541a6831d00520c7c3a98acd041224ec228826d001d00d600382cb07ca0b4402c825b126213cc1a98148805b244c47a802d002a001c3c08907006a023462a8047007e1c3c27d84fd083a0b2c1688a210e062dfc74081ed008220cc118404785c60b8442481571ab6089a01ac9070bde1cc401f84fb05a20fec498884902e222f402f8a210e062e5401a818a805b00b4489403581ea3e1a016c03518aa2a3c046801511ea21f448380e105062e0c0168c73083a061427d84fd14421e4474081ed0f4e0b2c16882310666097201ac01511ea21f448380e1050600b427d84fd05a224c40b888bd07ea1074510870316fe3d7c0f6804101ea0972016c7fb11e900560168015000e1e0401a80471bcd01661658398808f001c1a6837f0ff2048461a8acd05de0bb410481c1075900d647a887d1d2a0f82016c02d11ea3a5401f4015922600540038035008e016446585b705c206d455c8389179a02f202cc015008e016447a4047806a005402388f509f6232c0ad8007025e045464e80691c72218c0c1840700c222545af8b69182d01860038e390f020d341bf8afd0ea63b7413d8ae51275011e47a803509f6005401fc007120e00fc2b887fb009a0bbc0554035802a00d4023806111e9011e16580070042011c1704061802a00d402cc0070f020b1409081da806b23d401a8014808f06d471c8ab9045602f421c8321078900d616580071d2a232c01f89070226008444a8e33050a037c20e8711171a185c01a88bd042e218c0c18b690546101c13b8c0d03da12845ad4035822622545c6828507ea28e44d38517016e00d201fc0070f0218543fd804d050a0bb444a81ef10c60d340c18d350ea500c60b888bd07ea087200ac01505962a9c2ce800706ca15c443e8215006224ec47a80e1000e232c5028b9d1092042c0f78a371472018420e8c0c806323d40238906804301640034015804203840038781122623d443e8e9511960a0c3fd890700ee00540f78045005200c413f8131029900a6003834d07061d4c18f80cf127500562db8007050610ec3c08015112a1c441a68115025e185c1ea803f0ea600a426186b9030a02b431b4077800e23d40898895002a07bc022805985b600dc181816301a224ea00ac43b07462d7c5ab8f4700d201dc42481cb04fe1e843f78863002a060c5b481ce8043244c010802c807f01dc64e402181c205c447a887d1d2a232c45e828307ea103c51c8517134e03cc02c8021006a16dc1ea817b03960b1c49440358bde1cc40898f87112a0614198829e8063244c43e8895119621241b98960800f)) (q (ReplayFast.packedGroup 6 0x189c03a88950016212402f817514a2057c48980030012232c74a8a05176630b44d38571001e005c33784130041005e1fc8017100202a43ea844c801f0f3420a80e70a4e168c034838d035a0b02001c17502be244c5288849002a189c43e828301f6112403380030cde009c00c894880070ab422480fb0506294402f800f13ba1bb426480030e1613fc27e865103461e3a001ca5100be280c28b87110b16000c3eb40198dda0c3c56a870b0c3a092c029400f8f5a1edc3e987a300763402004c2ed06fe3db400482ff072e10a400783e680030cfc000400b812601d444a801511fe01240ba801910fa0a0c0318907131a3a5447f8049002a01d444a817500c6241c30d8c55003221f407d8a5105a2002c13a839b00f5018e17c815707861b445ff82cf0696018a005c2f902ae002a00cc09d00ea225400a81c511fe01242f78c7d010e232c74a8275117a2ecc5b283190a4e08d403486ef13c20b02005c68900160062024c0490059014e3d787ab0fb6014a024c8e90122012403b83a31e3223fc43e886310920a0c087806f01270234489406f83420acc035806f12ba19c4121837911161ecc1388239014202ea029c18700a61e5a048c08d11d2244c049804900ee162400a88ff10fa03ec6a18283009e2bc4483892900ce251c2c387350936352c015406786861cdc11281068057123c2c38e190e6a1ae424d82010bea00ac2d180d700cd01de046807712260e8c474809100b3244c3de804b00b20c9c026873880ef244c00a82a900920e8c4748075006a2254048837f00123dcc15d82ff085201dc1894049805a0e8c04b8099013a023448988e9009223fc43e88630ce20a0c0d0895d021e0d141bd8379048605144948043128d026604b809900660e2c177800118fa352406a8b1d03820e3c59d409991d2244c04c8c7d011f02741d1804d02a6023a04cc9130f7a025e016808d005a23a41d1809d012e244c2c1873906861e642048a0f0b12005431388ff10fa013c07d843519a5025e17c809702be0e2c69e8093000211144e58b1d08a60e3c01c84830d5e1ae400a8da703a9025e474802d006631f448983a30121024e019802c812337d4465404780ea011c446408d82ea057a03bc41f160101760e8845d00ee0172045c17f054d0216224828d18a102061ff83fd1c323a1c74480d71ec603e203fc283049101ee39a86a10ae20d7a03cc57106d900861a38020808b38640224077851a1124081405d816601743d340718aea16a43ac825108121e6415886f080db111c52880fb1dea08bc0f94067832e0afc1b34047808e37d4444404f8b120744065804e806b16a42ba803480c3327c568807f144d01762be873480b30dfc63e8e37063a2b1404c83c680ab014437b83811af5014639a8ac10ae200c2027c7a715e21ea43ac875b0b660daa004c2d504562aca000c001001101360008e788097000406d404780022262014c0291351011601581fb05ed00fe0da803f05ea38cc01c83911af501064448cbb10e100fe06e809305d60e4c0918134807b10b405f8ba0806f14042db8cc91356111c12886f0806b267412881d6806701d444a402d80022442013c58b07e629e2012c2e314a234645018bf70e220fac1438289056a1e443d5834304661cda010c4f91a3229942098a5105c62fdc03683eb0f2201c43d3822f08c9007e22381f2803b0b442994015800200ca006c2d11261001e29d801e8003078438b801d000e00043bb8021001a0b5c00a815e803b00740108097000e00040068a610eee0e2c3b584e10dc6057c3aa833f067635cc0ec82590036039401280271b12102c12b8236804f238c5fc8842804b23945fc88448043001c000800d14c21ddc1c5876b09c2057c08e8cdd03ee32c401c816f025a05cc47a823b11950036000801d05c2001c0af800d023a008447a887d10c6241c47f8283034200940cd88ca804b0a045c0400d800200740f7815f004e003400080070eee0a3c1488a9311ea3c04012400d800200740f7815f001a009e47a8863028e241a006c007027233743bb815f0de60d7400688fb007100760038001003a00b40e98026805b001c3bb82ed01890076000815f10fa0a0c00e8100804b000400387770eaa0a3c130401d800221f414188f5000e057c0fb801d1196066c48340218542001a00ec007027207dc66e811d0eee1bcc0c9829106ba1a1c01c84dd035e2cc2000c9130e2e0002009c3f30a35003e2b8818c800b09e415f83148003001c000801305de013447a800f11d20aa41d18731000a07bc43187bd00aa0b840c1834d18fa098c08888cb026e09443ae8ab5137e1fd407884470e1618ca002c0070002004c47a800f11d20aa40e2801d0042001465d81da8043071447482a9089e001200ec0070002004c177804d11ea003c474801d0222232c01282ef11ea32ec03c8895117a1d740ce803d179d00760e288f50552001c14d8c7d0116023447f8895184e338c30981bf0a6614e42a1840b06ee350c45e811702fa33f2009c00f109223d44748001000e0e8c39882e3002607bc43187bd00aa060c00e890702c21af4078870f05c60174027401d94160072009c00f11d223d400082a9000e0714176804d0026241c30a8711000a008474a4005920e23d40468c5511fe3a040fc8ea31df6350c126811f000a05a40c740218026) (ReplayFast.packedGroup 5 0x17bc3d5879b0fb21f4c0c3844d02ce059405486a7087e241c28d80791c6500660bb862708820fa41e083f30c86014c35c81670e6a142c01240178d0208f453783e3077e08b45d040118a7e015c00e842d085e0224409809519da08147b7831d02ee3532007c05f02f1000e0008015010600147598c7d109231fc63e884906fe020c431800d000622f402f80a500d2071c5588edd00790016002802c8017212c564800e800b0234002801705c62122002c0050002005c00588e91226191443e884902a6232c1418c230892013c55682f30eb1002e47480170002244c002801500ea002c00d82a9074600d400c80af109222f44318153119600443ae825109ca2f1c3fa4019874619fc02380e501022db42348d53094612b40d88305025a04aa00bc8e9000a023c489400b855232ec0648041111a1b8c5144005800a0b840058005002e038c00080150c4e012c489864511d23acc43e88630b120a0c6118449009e043c708890706c2015435c8cd31842010c09b820c802f001402c400f884e19fc51981890a71002e0028913013a0e8c00588e910fa218c2c48283021e2bc46118b590b0e010c3cc8144801731f43de4009997600ca002c913000a000400a808300ea1a04313864511d221f444a804f0b1201c4141890700ce0b7c028802b19a500164898001002a020c03a86810c8a23a443e8895009e241c03882df00a206fc35c814a80030004016400380060b3c16480fd0009001e3718c551af61b740078203059d000e168830301ae00c41ca83990089000602483a311fe000c4318033060e00244248007119601fc43e8001122605545d98907001600a43778cc88017232c47f804910fa00044898bb306fe0e8c74a8a051a1215c4005800f86da0e6401c400b860e08fc6bd87f514d9001e004884911fe000c1708033060e218c33880490bde0e8c02f817517a6057c168891302aa241c00588bd000e21f414181a1187e03ec4ab8243125201ac5cd888a800f0dfc003400b80be2f4c52881e5004e11343e787d116fe251c1178024800f26ec582820f000e102c20f8d7b041201943718b3705ee19240bb832717e1002647f800305c200cc183801510c601241d181570012232c74a817502be244c0aa806d120e21f4131834b06922ffc1ce83b08013027447f800305c2218c33880330092147429f8c7d10fa0a0c0d0810f12ba10f44ab8069023605d40af82d1122614dc07d824308161eb4494864d0f86251c385807d0b161452001c8ff00920e8c00180e1059a0b8c4248015010e09d445e8075112a000463e891311962ecc575806100c6241a001c1c511fe01242f783a3002a))) (q (q (ReplayFast.packedGroup 4 0x5431382a9000601d40778d1f18b2280449988951a0e118c1b080c70b16212400380d304661d6411287b10f721ecc0178cd280130004455400580023d647b34003805a3c94000c1e10006001408e8000800700b400180e1000200241704003922605d4001800d00221ef400080150c4e00142f783a3119621244318e950026280c4d3805f185a105c43e857106fe005c00f8947004609443e888010b46113405180691562003c1fc83cd0719005e1a1808a8023244c008800d0006232c75985b7002e0bbc51f89d08023244c0088003002f21f4009c28311963a541a28ef5155608bc61181f28023003400080050f7a0bbc0ab89d1033e098c7098e1903760b241cb8452801b244c00680030002005434088cb109201d444a8cbb10fa0a0c039844916120a3402d806712ae066429487590b7e079a006c9130006000432288cb00ea225465d887d001a017401b400d8002005403a8895197621f414688cb000a018c48381d11d2a147c00f400380060384170800101060052001c00310fa244c0ba828300020054313851d000a17bc1d1800d05a201d445e8895002221240dc808500be2944193834306c20de41bd82ad00261e6c4a387d31252003c22689bd10c6028c340801700d21b8c29c87590816131400d80188027162c009401b8dc6) (ReplayFast.packedGroup 2 0xd8443188bd0212212415e805f00d20292001c15f000600fc07b40058006002c00a4003805a00240018c5902bd000e0f089130006000409480050059000e489802d000218e400380030bde000447f88ab11960cf45d98c2d14021cdc2c686e50822341c006cd1b044a1ecc0698cfe800f0004455833d11fe)) (q (ReplayFast.packedGroup 1 0x2419e80010c72232c0fe83a514021cdc2c6819d01de118c372836f0019000e000863900120cf403a873902be00544898895009a03bc0018005018e) (ReplayFast.packedGroup 0 0xf0802d01261d540018009000218e47ac80ee800705d40af89130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314781 : (runProg 6 (evenMask 217) (s2314781,get4 s2314781 0) p2314781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h42 h44 h56 h58 h59 h61 h64 h106 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,(R (R Z1741 u66 66) u106 106),Z2473⟩,⟨⟨Z501,Z4075,Z501,Z501⟩,(R (R Z1215 u72 72) u120 120),Z1889,Z2677⟩,⟨⟨(R u70 Z673 70),Z4155,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1423 u90 90),(R u57 Z2076 57),(R Z2853 u120 120)⟩,⟨Z858,Z1562,(R u42 Z2340 42),Z3306⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3757,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1073 6),Z1775,(R u57 Z2505 57)⟩,⟨⟨Z532,Z4093,Z532,Z532⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u6 Z1925 6),(R (R Z2721 u61 61) u181 181)⟩,⟨(R u71 Z714 71),(R Z1478 u125 125),Z2185,(R u122 Z3091 122)⟩,⟨Z907,Z1585,(R Z2381 u106 106),Z3352⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4024,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R (R Z1820 u44 44) u164 164),Z2583⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,(R Z1373 u123 123),(R u7 Z1968 7),Z2761⟩,⟨Z755,Z1497,Z2257,(R u122 Z3195 122)⟩,⟨(R Z947 u67 67),Z1634,Z2401,Z3425⟩⟩,⟨⟨⟨(R u42 (R u26 Z440 26) 42),Z4043,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u71 Z1153 71),Z1847,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z4139,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1390 26),(R u71 Z2004 71),(R Z2805 u120 120)⟩,⟨Z792,Z1534,Z2306,Z3245⟩,⟨Z992,(R u65 Z1670 65),Z2424,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R (R Z1745 u66 66) u106 106),Z2483⟩,⟨⟨Z507,Z4080,Z507,Z507⟩,(R u57 (R u26 Z1226 26) 57),(R Z1900 u69 69),Z2689⟩,⟨⟨(R u70 Z679 70),Z4159,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,(R u57 Z2083 57),(R Z2857 u120 120)⟩,⟨Z872,Z1566,Z2345,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1783,Z2547⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4097,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1322,(R u70 Z1941 70),Z2729⟩,⟨(R u71 Z723 71),(R u26 Z1482 26),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3095⟩,⟨(R Z921 u3 3),(R (R Z1610 u64 64) u160 160),Z2385,Z3373⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4028 u56 56) u120 120),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),Z1827,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z599,Z4127,Z599,Z599⟩,(R u26 Z1377 26),(R u7 Z1976 7),(R Z2776 u56 56)⟩,⟨(R Z763 u8 8),Z1509,Z2267,Z3199⟩,⟨Z963,Z1638,Z2410,Z3443⟩⟩,⟨⟨⟨Z474,Z4047,Z474,Z474⟩,Z1163,Z1851,Z2649⟩,⟨⟨(R u6 Z638 6),(R (R Z4143 u56 56) u120 120),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,(R (R Z2034 u8 8) u56 56),Z2820⟩,⟨(R u1 Z804 1),Z1539,(R Z2324 u105 105),(R (R Z3258 u123 123) u125 125)⟩,⟨Z999,Z1693,Z2430,Z3521⟩⟩⟩,⟨⟨⟨⟨Z161,Z3668,Z161,Z161⟩,(R Z1054 u69 69),Z1752,Z2487⟩,⟨⟨Z516,Z4084,Z516,Z516⟩,(R u57 Z1234 57),(R u6 Z1909 6),(R Z2696 u120 120)⟩,⟨⟨(R u7 Z694 7),(R (R Z4163 u56 56) u120 120),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1452 u61 61) u157 157),(R u42 Z2135 42),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z892 u66 66) u90 90),Z1571,Z2357,Z3318⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3868,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1095 70),(R Z1794 u67 67),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z562,Z4101,Z562,Z562⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125)⟩,⟨(R u71 Z730 71),(R u26 Z1486 26),(R (R Z2217 u105 105) u123 123),Z3158⟩,⟨Z929,Z1617,Z2389,Z3380⟩⟩,⟨⟨⟨Z421,Z4034,Z421,Z421⟩,(R u7 Z1130 7),Z1832,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z610,Z4131,Z610,Z610⟩,Z1382,(R u71 Z1991 71),Z2786⟩,⟨Z777,Z1517,(R Z2272 u106 106),(R u122 Z3203 122)⟩,⟨(R Z976 u148 148),(R u1 Z1647 1),Z2414,Z3470⟩⟩,⟨⟨⟨Z481,Z4067,Z481,Z481⟩,(R (R Z1187 u8 8) u56 56),(R Z1874 u5 5),Z2656⟩,⟨⟨(R u6 Z650 6),Z4147,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1408,Z2048,(R Z2829 u56 56)⟩,⟨(R u65 Z824 65),Z1544,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1003,(R u42 Z1701 42),Z2437,Z3547⟩⟩⟩,⟨⟨⟨⟨Z187,Z3746,Z187,Z187⟩,(R u6 Z1065 6),(R Z1768 u3 3),(R u57 Z2497 57)⟩,⟨⟨(R Z525 u67 67),Z4088,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u26 Z1277 26),(R u6 Z1920 6),Z2704⟩,⟨⟨(R u7 Z701 7),Z4167,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨Z898,Z1576,Z2365,Z3323⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4019,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1102 70),(R Z1798 u67 67),(R u122 Z2578 122)⟩,⟨⟨Z575,Z4107,Z575,Z575⟩,Z1365,Z1958,Z2753⟩,⟨Z746,(R u26 Z1492 26),(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z937,Z1626,Z2395,Z3386⟩⟩,⟨⟨⟨(R u42 (R u26 Z431 26) 42),Z4039,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u71 Z1146 71),Z1839,Z2639⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,(R u26 Z1386 26),(R u71 Z1999 71),Z2797⟩,⟨(R Z786 u72 72),(R Z1529 u90 90),(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z986,(R u1 Z1655 1),Z2419,Z3491⟩⟩,⟨⟨⟨Z493,Z4071,Z493,Z493⟩,Z1200,Z1881,Z2663⟩,⟨⟨(R u70 Z664 70),Z4151,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R u57 (R u42 Z2067 42) 57),Z2846⟩,⟨(R u26 Z847 26),Z1552,(R u42 Z2335 42),Z3296⟩,⟨(R Z1027 u5 5),(R Z1716 u2 2),(R (R Z2459 u64 64) u176 176),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,(R Z1742 u66 66),Z2477⟩,⟨⟨Z503,Z4076,Z503,Z503⟩,(R u57 (R u26 Z1220 26) 57),Z1890,Z2681⟩,⟨⟨(R u70 Z674 70),Z4156,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u90 90),(R u57 Z2078 57),(R Z2854 u120 120)⟩,⟨(R u26 Z860 26),Z1563,(R u42 Z2341 42),Z3309⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3773,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1074 6),Z1777,(R u57 Z2506 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4094,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u70 Z1935 70),(R (R Z2722 u61 61) u181 181)⟩,⟨(R u71 Z717 71),(R (R Z1479 u89 89) u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u122 Z3092 122)⟩,⟨Z913,Z1587,Z2382,Z3353⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4025,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R (R Z1823 u44 44) u164 164),(R Z2590 u113 113)⟩,⟨⟨Z580,Z4124,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1971 7),Z2762⟩,⟨Z758,(R u26 Z1499 26),Z2258,(R u122 Z3196 122)⟩,⟨(R Z950 u67 67),Z1635,Z2404,Z3427⟩⟩,⟨⟨⟨Z448,(R (R Z4044 u56 56) u120 120),Z448,Z448⟩,(R u71 Z1155 71),Z1848,(R Z2645 u123 123)⟩,⟨⟨(R Z628 u69 69),Z4140,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1391 26),Z2005,Z2806⟩,⟨(R u1 Z795 1),Z1535,Z2311,Z3246⟩,⟨Z995,(R u65 Z1673 65),Z2425,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z1746,Z2484⟩,⟨⟨Z510,Z4081,Z510,Z510⟩,(R u57 Z1229 57),(R Z1901 u69 69),Z2693⟩,⟨⟨Z682,Z4160,Z682,Z682⟩,(R Z1449 u157 157),(R u42 Z2122 42),(R u57 Z2926 57)⟩,⟨Z875,Z1567,(R u42 Z2346 42),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3824,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1089 70),Z1784,Z2548⟩,⟨⟨Z558,(R (R Z4098 u56 56) u120 120),Z558,Z558⟩,Z1334,(R u70 Z1944 70),Z2736⟩,⟨(R u71 Z726 71),Z1483,(R (R Z2196 u59 59) u171 171),Z3096⟩,⟨Z925,(R (R Z1612 u64 64) u160 160),Z2386,Z3375⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4029,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),Z1828,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),(R (R Z4128 u56 56) u120 120),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1378 26),(R u7 Z1977 7),(R Z2777 u56 56)⟩,⟨Z771,Z1510,Z2268,Z3200⟩,⟨(R Z972 u148 148),Z1639,Z2411,Z3445⟩⟩,⟨⟨⟨Z477,Z4063,Z477,Z477⟩,Z1168,Z1852,Z2650⟩,⟨⟨(R u6 Z644 6),Z4144,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R (R Z2035 u8 8) u56 56),Z2821⟩,⟨(R u1 Z806 1),Z1540,(R (R Z2325 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨Z1000,(R u42 Z1695 42),Z2431,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3689,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1056 u69 69),Z1754,(R u57 Z2490 57)⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,(R u57 Z1235 57),(R u6 Z1912 6),(R Z2698 u120 120)⟩,⟨⟨(R u7 Z695 7),(R (R Z4164 u56 56) u120 120),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R (R Z895 u66 66) u90 90),Z1572,Z2358,Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R Z1795 u67 67),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z563,Z4103,Z563,Z563⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨(R u71 Z732 71),(R u26 Z1487 26),(R (R Z2219 u105 105) u123 123),Z3178⟩,⟨Z931,Z1620,Z2390,Z3382⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4035,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1139 71),Z1833,Z2626⟩,⟨⟨Z612,Z4132,Z612,Z612⟩,Z1383,(R u71 Z1993 71),Z2787⟩,⟨Z778,Z1522,(R Z2275 u106 106),(R Z3208 u125 125)⟩,⟨(R Z977 u148 148),(R u1 Z1649 1),Z2415,Z3472⟩⟩,⟨⟨⟨Z484,Z4068,Z484,Z484⟩,Z1190,(R Z1875 u5 5),Z2657⟩,⟨⟨(R u6 Z651 6),Z4148,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R (R Z2060 u72 72) u120 120),Z2843⟩,⟨(R u65 Z830 65),Z1547,(R u42 Z2330 42),Z3291⟩,⟨Z1004,(R u42 Z1704 42),Z2450,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3749,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),(R Z1769 u3 3),(R u57 Z2499 57)⟩,⟨⟨(R Z526 u67 67),Z4089,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u26 Z1283 26),(R u6 Z1921 6),Z2707⟩,⟨(R u7 Z703 7),Z1468,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3052⟩,⟨Z902,Z1578,Z2369,Z3327⟩⟩,⟨⟨⟨Z368,Z4020,Z368,Z368⟩,(R u70 Z1103 70),Z1799,Z2579⟩,⟨⟨Z576,Z4108,Z576,Z576⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1962 7),Z2758⟩,⟨Z749,(R u26 Z1493 26),Z2254,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z939,Z1629,Z2396,Z3388⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4040,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1148 71),Z1841,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z619,(R (R Z4136 u56 56) u120 120),Z619,Z619⟩,(R u26 Z1387 26),(R u71 Z2000 71),(R Z2800 u120 120)⟩,⟨(R Z787 u72 72),(R Z1530 u90 90),(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z987,(R u1 Z1656 1),Z2420,Z3495⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4072,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1212 u72 72) u120 120),Z1883,Z2667⟩,⟨⟨(R u70 Z667 70),Z4152,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R u57 (R u42 Z2070 42) 57),Z2847⟩,⟨(R u26 Z850 26),Z1553,(R u42 Z2336 42),Z3297⟩,⟨Z1032,Z1720,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1041,(R (R Z1743 u66 66) u106 106),Z2480⟩,⟨⟨Z504,Z4077,Z504,Z504⟩,(R u57 (R u26 Z1223 26) 57),Z1892,Z2682⟩,⟨⟨(R u70 Z676 70),Z4157,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1427 u90 90),(R u57 Z2080 57),(R Z2855 u120 120)⟩,⟨(R u26 Z863 26),Z1564,(R u42 Z2342 42),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3816,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),Z1778,Z2511⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4095,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u70 Z1938 70),(R (R Z2725 u61 61) u181 181)⟩,⟨(R u71 Z720 71),(R (R Z1480 u89 89) u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u122 Z3093 122)⟩,⟨Z916,Z1590,Z2383,Z3359⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4026,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),(R (R Z1824 u44 44) u164 164),Z2594⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,Z1375,(R u7 Z1973 7),Z2770⟩,⟨(R Z760 u8 8),(R u26 Z1500 26),Z2259,(R u122 Z3197 122)⟩,⟨Z951,Z1636,Z2406,Z3430⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4045,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R u71 Z1156 71),Z1849,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z633,Z4141,Z633,Z633⟩,Z1392,Z2016,Z2817⟩,⟨(R u1 Z798 1),Z1537,Z2317,Z3247⟩,⟨Z996,(R u65 Z1679 65),Z2427,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1748,Z2485⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,(R u57 Z1231 57),(R Z1902 u69 69),(R Z2694 u120 120)⟩,⟨⟨Z686,Z4161,Z686,Z686⟩,(R (R Z1450 u61 61) u157 157),(R u42 Z2124 42),(R u57 Z2927 57)⟩,⟨Z878,Z1569,(R u42 Z2348 42),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3854,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),Z1786,Z2551⟩,⟨⟨Z560,Z4099,Z560,Z560⟩,Z1336,(R u70 Z1946 70),Z2742⟩,⟨(R u71 Z727 71),Z1484,Z2201,Z3097⟩,⟨Z926,(R (R Z1613 u64 64) u160 160),Z2387,Z3376⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4030,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),Z1829,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z4129,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1379 26),(R u7 Z1978 7),Z2784⟩,⟨Z772,Z1511,Z2269,(R u122 Z3201 122)⟩,⟨(R Z973 u148 148),Z1640,Z2412,Z3446⟩⟩,⟨⟨⟨Z478,Z4064,Z478,Z478⟩,Z1174,Z1860,Z2651⟩,⟨⟨(R u6 Z647 6),Z4145,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,Z2038,Z2823⟩,⟨(R u1 Z811 1),Z1541,(R (R Z2327 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨Z1001,(R u42 Z1698 42),Z2433,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3690,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1057,Z1760,(R u57 Z2493 57)⟩,⟨⟨(R Z521 u67 67),(R (R Z4086 u56 56) u120 120),(R Z521 u67 67),(R Z521 u67 67)⟩,(R u26 Z1274 26),(R u6 Z1915 6),(R Z2699 u120 120)⟩,⟨⟨(R u7 Z697 7),Z4165,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R (R Z896 u66 66) u90 90),Z1573,Z2359,Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4017,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),(R Z1796 u67 67),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z569,Z4105,Z569,Z569⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩,⟨Z735,(R u26 Z1488 26),(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z933,Z1622,Z2392,Z3384⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4036,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1142 71),Z1834,Z2627⟩,⟨⟨Z613,Z4133,Z613,Z613⟩,Z1384,(R u71 Z1994 71),Z2788⟩,⟨Z781,Z1523,Z2276,Z3211⟩,⟨Z981,(R u1 Z1650 1),Z2416,Z3475⟩⟩,⟨⟨⟨Z487,Z4069,Z487,Z487⟩,Z1191,(R Z1876 u5 5),Z2661⟩,⟨⟨(R u6 Z653 6),(R (R Z4149 u56 56) u120 120),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,(R (R Z2061 u72 72) u120 120),Z2844⟩,⟨(R (R Z840 u89 89) u113 113),Z1549,Z2332,Z3293⟩,⟨Z1022,(R u42 Z1707 42),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3750,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1773,(R u57 Z2502 57)⟩,⟨⟨Z527,Z4090,Z527,Z527⟩,(R u26 Z1286 26),(R u6 Z1923 6),Z2712⟩,⟨(R u7 Z704 7),(R (R Z1476 u89 89) u125 125),Z2170,(R u122 Z3089 122)⟩,⟨Z903,Z1579,Z2371,Z3328⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4022,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,Z1800,(R u122 Z2581 122)⟩,⟨⟨Z577,(R (R Z4109 u56 56) u120 120),Z577,Z577⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1965 7),Z2759⟩,⟨Z751,(R u26 Z1494 26),Z2255,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z942,Z1631,Z2398,Z3390⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4041,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1150 71),Z1842,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,(R u26 Z1388 26),(R u71 Z2002 71),(R Z2801 u120 120)⟩,⟨(R Z789 u72 72),(R Z1532 u90 90),(R (R Z2301 u61 61) u173 173),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z990,(R u1 Z1659 1),Z2421,Z3498⟩⟩,⟨⟨⟨(R Z496 u3 3),(R (R Z4073 u56 56) u120 120),(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1213 u72 72) u120 120),Z1884,Z2675⟩,⟨⟨(R u70 Z668 70),Z4153,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,(R u57 (R u42 Z2072 42) 57),Z2849⟩,⟨(R u26 Z854 26),Z1555,Z2337,Z3300⟩,⟨Z1034,Z1722,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3645,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1043,(R (R Z1744 u66 66) u106 106),Z2482⟩,⟨⟨Z506,Z4078,Z506,Z506⟩,(R u57 (R u26 Z1225 26) 57),Z1895,Z2683⟩,⟨⟨(R u70 Z677 70),(R (R Z4158 u56 56) u120 120),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R u57 Z2081 57),(R Z2856 u120 120)⟩,⟨(R Z868 u2 2),Z1565,Z2343,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3817,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1780,Z2541⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4096,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u70 Z1940 70),(R (R Z2726 u61 61) u181 181)⟩,⟨(R u71 Z721 71),Z1481,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u122 Z3094 122)⟩,⟨(R Z919 u3 3),(R (R Z1609 u64 64) u160 160),Z2384,Z3372⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4027,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1122 7),(R (R Z1825 u44 44) u164 164),Z2613⟩,⟨⟨Z596,Z4126,Z596,Z596⟩,(R u26 Z1376 26),(R u7 Z1974 7),Z2771⟩,⟨(R Z761 u8 8),Z1505,Z2266,Z3198⟩,⟨Z958,Z1637,Z2409,Z3441⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z4046,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,Z1158,Z1850,Z2647⟩,⟨⟨(R u6 Z635 6),Z4142,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z2022,Z2819⟩,⟨(R u1 Z802 1),Z1538,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨Z998,(R (R Z1687 u105 105) u113 113),Z2429,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3665,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1053 u69 69),Z1751,Z2486⟩,⟨⟨Z513,Z4083,Z513,Z513⟩,(R u57 Z1232 57),Z1905,(R Z2695 u120 120)⟩,⟨⟨(R u7 Z691 7),(R (R Z4162 u56 56) u120 120),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u61 61) u157 157),(R u42 Z2126 42),(R u57 Z2928 57)⟩,⟨Z884,Z1570,Z2353,Z3317⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3866,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1789,Z2560⟩,⟨⟨Z561,Z4100,Z561,Z561⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩,⟨(R u71 Z729 71),Z1485,Z2214,(R Z3103 u123 123)⟩,⟨Z928,Z1614,Z2388,Z3378⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4033,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),Z1831,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z609,Z4130,Z609,Z609⟩,Z1381,(R u71 Z1988 71),Z2785⟩,⟨Z775,Z1516,(R Z2270 u106 106),(R u122 Z3202 122)⟩,⟨(R Z975 u148 148),(R u1 Z1644 1),Z2413,Z3469⟩⟩,⟨⟨⟨Z480,Z4065,Z480,Z480⟩,(R (R Z1186 u8 8) u56 56),Z1869,Z2655⟩,⟨⟨(R u6 Z648 6),Z4146,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,Z2042,Z2824⟩,⟨(R u65 Z821 65),Z1543,(R (R Z2328 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨Z1002,Z1699,Z2435,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3696,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1060 6),Z1763,(R u57 Z2496 57)⟩,⟨⟨(R Z522 u67 67),Z4087,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u26 Z1275 26),(R u6 Z1918 6),Z2700⟩,⟨⟨(R u7 Z700 7),Z4166,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R (R Z897 u66 66) u90 90),Z1575,Z2363,Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R Z1797 u67 67),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z574,Z4106,Z574,Z574⟩,Z1356,Z1952,(R (R Z2752 u113 113) u125 125)⟩,⟨Z739,Z1490,(R Z2221 u123 123),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z935,Z1623,Z2394,Z3385⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4038,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1144 71),Z1837,Z2630⟩,⟨⟨Z616,Z4134,Z616,Z616⟩,Z1385,(R u71 Z1997 71),Z2796⟩,⟨Z784,(R Z1528 u90 90),Z2283,Z3231⟩,⟨Z984,(R u1 Z1653 1),Z2418,Z3488⟩⟩,⟨⟨⟨Z490,Z4070,Z490,Z490⟩,Z1194,Z1880,Z2662⟩,⟨⟨(R u70 Z661 70),Z4150,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,(R (R Z2062 u72 72) u120 120),Z2845⟩,⟨Z845,Z1550,(R u42 Z2334 42),Z3294⟩,⟨(R Z1025 u5 5),(R u42 Z1710 42),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3756,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1774,(R u57 Z2503 57)⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u6 Z1924 6),Z2713⟩,⟨(R u7 Z706 7),(R (R Z1477 u89 89) u125 125),Z2181,(R u122 Z3090 122)⟩,⟨Z905,Z1581,(R Z2380 u106 106),Z3351⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4023,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1815,(R u122 Z2582 122)⟩,⟨⟨Z578,Z4111,Z578,Z578⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1967 7),Z2760⟩,⟨Z752,Z1496,Z2256,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z945 u67 67),Z1632,Z2399,Z3424⟩⟩,⟨⟨⟨(R u42 (R u26 Z437 26) 42),Z4042,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u71 Z1152 71),Z1846,(R Z2643 u113 113)⟩,⟨⟨Z625,Z4138,Z625,Z625⟩,(R u26 Z1389 26),(R u71 Z2003 71),(R Z2802 u120 120)⟩,⟨(R Z790 u72 72),(R Z1533 u90 90),Z2304,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z991,(R Z1661 u161 161),Z2422,Z3500⟩⟩,⟨⟨⟨(R Z500 u3 3),Z4074,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R Z1214 u72 72) u120 120),Z1886,Z2676⟩,⟨⟨(R u70 Z670 70),(R (R Z4154 u56 56) u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R u57 (R u42 Z2074 42) 57),Z2850⟩,⟨(R u26 Z856 26),Z1561,Z2339,Z3303⟩,⟨Z1035,Z1731,Z2470,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314781 ok2314781)
