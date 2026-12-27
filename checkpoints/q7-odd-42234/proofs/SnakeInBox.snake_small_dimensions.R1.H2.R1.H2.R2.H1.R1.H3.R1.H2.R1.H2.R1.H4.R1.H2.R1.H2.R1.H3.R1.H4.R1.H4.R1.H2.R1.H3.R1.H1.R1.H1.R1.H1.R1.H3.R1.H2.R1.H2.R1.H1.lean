import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 69826438291503) (lf 155655) (lf 155655)) (node (lf 30239321546787) (lf 3449251) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810909) (lf 12617996333166656897094)) (node (node (lf 1695903) (lf 141304358887647) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 12080021511) (lf 3288703019) (lf 3288703019)) (lf 35738356260897) (lf 123709890977949)) (node (node (lf 12416376981) (lf 3211543) (lf 12416376981) (lf 12416376981)) (node (lf 3959873587) (lf 102265856147496) (lf 3959873587) (lf 3959873587)) (lf 118211393151171) (lf 141302345490653)) (node (node (lf 10805829787) (lf 3211591) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542185) (lf 14362001480) (lf 35737953542185) (lf 35737953542185)) (lf 16040714443) (lf 991305))) (node (node (node (lf 172037) (lf 1657385143260282928) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 3408255) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971885) (lf 53332287348821)) (node (node (lf 5570207763) (lf 141304224751809) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 15033171975) (lf 15906250925) (lf 15906250925)) (lf 141300197728433) (lf 9298167940976811278492)) (node (node (lf 972878685320413320) (lf 3309861) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 31339638579221) (lf 12080185396) (lf 31339638579221) (lf 31339638579221)) (lf 58829040083011) (lf 6778806339)) (node (node (lf 10625756950164884652048) (lf 3277139) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953526453) (lf 138552693194836) (lf 12953526453) (lf 12953526453)) (lf 123709085573325) (lf 131407546245291))) (node (node (node (lf 9740205138888510980100) (lf 16711876792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716168335525) (lf 12214902838) (lf 101716168335525) (lf 101716168335525)) (lf 69823350956079) (lf 136904298930389)) (node (node (lf 46732801122323) (lf 3293443) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122169894) (lf 12080021521) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14161584323) (lf 123710025195679)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 14631223350) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755211) (lf 15369535652)) (node (node (lf 6644097059) (lf 3375457) (lf 6644097059) (lf 6644097059)) (node (lf 94905178115550791936065562) (lf 17047437438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14698602707) (lf 8389501029))) (node (node (node (lf 253969) (lf 1711436585126035516) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 15301910628) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691372703) (lf 999920078253801626)) (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 15033171985) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 14832378013) (lf 3440955) (lf 14832378013) (lf 14832378013)) (node (lf 101717107859607) (lf 128655343566906) (lf 101717107859607) (lf 101717107859607)) (lf 15906611405) (lf 843877)) (node (node (lf 88255274378863047984037892) (lf 3441003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 136355146301546) (lf 1548349) (lf 1548349)) (lf 12544200349672429617172) (lf 1135037413527748780)))) (node (node (node (node (lf 548899) (lf 140203773485263) (lf 548899) (lf 548899)) (node (lf 30239724199971) (lf 3187075) (lf 30239724199971) (lf 30239724199971)) (lf 106115557187741) (lf 12617996333166656798742)) (node (node (lf 139273) (lf 140754603065566) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 12482723847) (lf 3288703013) (lf 3288703013)) (lf 11806208975238779568176) (lf 139103053766861)) (node (node (lf 14563860617) (lf 3195163) (lf 14563860617) (lf 14563860617)) (node (lf 3959840787) (lf 117659019165736) (lf 3959840787) (lf 3959840787)) (lf 963883583311200390) (lf 141302345490641)) (node (node (lf 10671579287) (lf 3408201) (lf 10671579287) (lf 10671579287)) (node (lf 11511308769138242404392) (lf 15435874376) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 8781650092566125297862) (lf 1925227))) (node (node (node (lf 1220741) (lf 811091) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 3539327) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697948) (lf 66526963769431)) (node (node (lf 82814444134824463330082835) (lf 1157564759124410560) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 15435874311) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933595545760) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 3309863) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 123157382692916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 123708011454623) (lf 3490133) (lf 123708011454623) (lf 123708011454623)) (node (lf 16711622837) (lf 125358687682646) (lf 16711622837) (lf 16711622837)) (lf 123159329734800) (lf 130857723322538))) (node (node (node (lf 630801) (lf 8389615675) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 12885991488) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705591) (lf 1117015867454570708)) (node (node (lf 10537312403) (lf 3449251) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 12482723857) (lf 16040468655) (lf 16040468655)) (lf 945866985711370435) (lf 140202833862863)) (node (node (lf 2214830101) (lf 3473717) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 128655075131446) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 7449927779)) (node (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (node (lf 103916399648939) (lf 136354475212896) (lf 103916399648939) (lf 103916399648939)) (lf 14698569875) (lf 68726792429613))) (node (node (node (lf 647175) (lf 139104127525053) (lf 647175) (lf 647175)) (node (lf 102815948431523) (lf 15704563818) (lf 102815948431523) (lf 102815948431523)) (lf 105015911309487) (lf 53332555767885)) (node (node (lf 10671546515) (lf 3244303) (lf 10671546515) (lf 10671546515)) (node (lf 91880723694654925561987088) (lf 15435874321) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8412670172895966150788) (lf 53332690051161)) (node (node (lf 8117414157133615939732) (lf 3162431) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552530086) (lf 12885491776) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436465223) (lf 991335)) (node (node (lf 99517413499043) (lf 3408241) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723839311931) (lf 139654620758136) (lf 68723839311931) (lf 68723839311931)) (lf 121510599237781) (lf 7449960527)))) (node (node (node (node (lf 1335431) (lf 1144045712696983758) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 3391869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021045) (lf 119311441649815)) (node (node (lf 1187977) (lf 140203706269886) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 589831) (lf 7315234853) (lf 7315234853)) (lf 11806208974138999439392) (lf 123709890928797)) (node (node (lf 14564139157) (lf 3211553) (lf 14564139157) (lf 14564139157)) (node (lf 12148170899) (lf 126455112319016) (lf 12148170899) (lf 12148170899)) (lf 48933166964805) (lf 9445746397716005191888)) (node (node (lf 14966579351) (lf 3244363) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297269) (lf 17046683720) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412361) (lf 59930565173291))) (node (node (node (lf 188423) (lf 1728691) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 1187845) (lf 2751782949) (lf 2751782949)) (lf 1564735) (lf 66526426865737)) (node (node (lf 14161191059) (lf 1157563659344150720) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 16643981319) (lf 4228259887) (lf 4228259887)) (lf 1597507) (lf 69825498701855)) (node (node (lf 120409073885339) (lf 3162411) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 136351522422836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 1876069)) (node (node (lf 15101075617) (lf 3490135) (lf 15101075617) (lf 15101075617)) (node (lf 16711622825) (lf 138552827412566) (lf 16711622825) (lf 16711622825)) (lf 5704933395) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 13946306041455445884986) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802173576) (lf 14228168788) (lf 828759099802173576) (lf 828759099802173576)) (lf 69823216672799) (lf 121510733439131)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 589841) (lf 12819226791) (lf 12819226791)) (lf 55531042021443) (lf 122610245099679)) (node (node (lf 6241361941) (lf 3408183) (lf 6241361941) (lf 6241361941)) (node (lf 93694038668630720082395158) (lf 105565599039546) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 13758980293) (lf 61029808365607)) (node (node (lf 12013887651) (lf 3228003) (lf 12013887651) (lf 12013887651)) (node (lf 105015911276699) (lf 128658162139236) (lf 105015911276699) (lf 105015911276699)) (lf 51132995624981) (lf 139104127639757))) (node (node (node (lf 9961593105864873607174) (lf 1153060608667254972) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 16912523388) (lf 129204361715875) (lf 129204361715875)) (lf 140200551866527) (lf 68725987057693)) (node (node (lf 14429708439) (lf 3490067) (lf 14429708439) (lf 14429708439)) (node (lf 797232803100295312) (lf 16643981329) (lf 797232803100295312) (lf 797232803100295312)) (lf 47834058006599) (lf 53332555800657)) (node (node (lf 4228128799) (lf 3408193) (lf 4228128799) (lf 4228128799)) (node (lf 855784546461073558) (lf 123158187999296) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449731143) (lf 8121016361)) (node (node (lf 125905692598437) (lf 3391859) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860077) (lf 990910679573217428) (lf 7449927727)))) (node (node (node (node (lf 1597603) (lf 1144045712428351662) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 3506557) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138589) (lf 972895731106496662)) (node (node (lf 1204243) (lf 141304358969569) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 14362001415) (lf 12684992683) (lf 12684992683)) (lf 141300197744825) (lf 139103053717661)) (node (node (lf 972865490509791368) (lf 3359011) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550824099) (lf 139649252048936) (lf 12550824099) (lf 12550824099)) (lf 99135164195684672269221896) (lf 9445746397715736690848)) (node (node (lf 53328528793629) (lf 3178833) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416639145) (lf 125358553464916) (lf 12416639145) (lf 12416639145)) (lf 5436448841) (lf 109411845445267746617638954))) (node (node (node (lf 1237127) (lf 141303956054201) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 11275378728) (lf 2751766537) (lf 2751766537)) (lf 69823350956091) (lf 14564384981)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 17046683655) (lf 7449468971) (lf 7449468971)) (lf 5570617411) (lf 12913288357932668928030)) (node (node (lf 120409073868947) (lf 3309867) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995749) (lf 105565330604086) (lf 103915996995749) (lf 103915996995749)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 2885984291) (lf 3211615) (lf 2885984291) (lf 2885984291)) (node (lf 33539064487979) (lf 15436824678) (lf 33539064487979) (lf 33539064487979)) (lf 14430150867) (lf 7315742765))) (node (node (node (lf 1417373) (lf 1711436586065690684) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 1785989) (lf 32438613270563) (lf 32438613270563)) (lf 106115691405487) (lf 122610245001371)) (node (node (lf 14295670933) (lf 3178765) (lf 14295670933) (lf 14295670933)) (node (lf 1450033) (lf 14362001425) (lf 1450033) (lf 1450033)) (lf 97926681079912863791333380) (lf 140202699579551)) (node (node (lf 12684861595) (lf 3178809) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 14631256122) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832771277) (lf 15973802150)) (node (node (lf 55528894275619) (lf 3391845) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295844221082) (lf 128658296356966) (lf 855787295844221082) (lf 855787295844221082)) (lf 12544200349672429731908) (lf 1135037413930598604))) (node (node (node (lf 1302663) (lf 1720444884832075870) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 1187847) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371810785588751483038) (lf 12839492372788570325020)) (node (node (lf 118209782210711) (lf 3227925) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 17046683665) (lf 3691421747) (lf 3691421747)) (lf 56630687948871) (lf 12986944728738600452128)) (node (node (lf 6375596059) (lf 3178821) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136309) (lf 136352327729216) (lf 66524279136309) (lf 66524279136309)) (lf 14027448519) (lf 827433)) (node (node (lf 8412490009117514285188) (lf 3252619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311925) (lf 1761367) (lf 61030076833839))))) (node (node (node (node (node (lf 286727) (lf 140203773485287) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 3473785) (lf 30239724216359) (lf 30239724216359)) (lf 95507501207548606221221916) (lf 103366625961301253300994070)) (node (node (lf 1695919) (lf 141304358887615) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 12080701492) (lf 3020251173) (lf 3020251173)) (lf 35738356228129) (lf 121510733455565)) (node (node (lf 14563860629) (lf 3227927) (lf 14563860629) (lf 14563860629)) (node (lf 3691405347) (lf 105564391079976) (lf 3691405347) (lf 3691405347)) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 10805829783) (lf 3227975) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023605) (lf 1785928) (lf 66524816023605) (lf 66524816023605)) (lf 14966972615) (lf 991273))) (node (node (node (lf 303109) (lf 1007715) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 3441023) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971869) (lf 48934106603593)) (node (node (lf 1812127763) (lf 141304224555201) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 15033491552) (lf 12684992677) (lf 12684992677)) (lf 141300197728417) (lf 9298154428528259072156)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (lf 1486230763086635074) (lf 6778806307)) (node (node (lf 106113677910173) (lf 3375445) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184565) (lf 139652204838996) (lf 136902151184565) (lf 136902151184565)) (lf 114912791199888) (lf 130307900137643))) (node (node (node (lf 756683911430455428) (lf 140754200232120) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92919941079177) (lf 12482723845) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956063) (lf 15101272277)) (node (node (lf 46732801187861) (lf 3326211) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 12080783412) (lf 11879702699) (lf 11879702699)) (lf 13624729795) (lf 123710025162959)) (node (node (lf 1946378261) (lf 3375413) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 123157516910646) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 6644129827) (lf 3408225) (lf 6644129827) (lf 6644129827)) (node (lf 94905178124557991190806554) (lf 125359358771296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14430134467) (lf 7315693645))) (node (node (node (lf 385041) (lf 141304224653533) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 15435874309) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117047) (lf 990912328639266970)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288703017) (lf 15033573472) (lf 3288703017) (lf 3288703017)) (lf 954875284410613892) (lf 9371954918370892693662)) (node (node (lf 12684861589) (lf 3506491) (lf 12684861589) (lf 12684861589)) (node (lf 105015642841239) (lf 136351925076026) (lf 105015642841239) (lf 105015642841239)) (lf 8707854109071898132676) (lf 8121016421)) (node (node (lf 95119098552483) (lf 3457387) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222026805) (lf 138554169589866) (lf 35738222026805) (lf 35738222026805)) (lf 119311307530437) (lf 1957999)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773485231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 3219847) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472891) (lf 12617996332616565440534)) (node (node (lf 270353) (lf 140754603065534) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 12483354682) (lf 4094042157) (lf 4094042157)) (lf 11806208975238779568160) (lf 139103053766813)) (node (node (lf 14564139159) (lf 3244315) (lf 14564139159) (lf 14564139159)) (node (lf 12282405043) (lf 14631108648) (lf 12282405043) (lf 12282405043)) (lf 1035941177349128326) (lf 141302345474265)) (node (node (lf 12819095707) (lf 3424585) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719541) (lf 15704342600) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 61030211084387))) (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 1105925) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401632412) (lf 66526426882121)) (node (node (lf 10134659219) (lf 9482770506747171569856) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 15436144742) (lf 1433647) (lf 1433647)) (lf 9445602264933595480224) (lf 69825498701911)) (node (node (lf 120407194837147) (lf 3326247) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 125356405981236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 12953329821) (lf 3359063) (lf 12953329821) (lf 12953329821)) (node (lf 12953526441) (lf 126458199326806) (lf 12953526441) (lf 12953526441)) (lf 1728595) (lf 1071986469458493610))) (node (node (node (lf 368669) (lf 8523833451) (lf 368669) (lf 368669)) (node (lf 828759099802173604) (lf 589829) (lf 828759099802173604) (lf 828759099802173604)) (lf 69823216705583) (lf 122610379350219)) (node (node (lf 12147925139) (lf 3482023) (lf 12147925139) (lf 12147925139)) (node (lf 11745452199) (lf 12483436602) (lf 11745452199) (lf 11745452199)) (lf 1613893) (lf 140202833862815)) (node (node (lf 4093911069) (lf 3506485) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (lf 7315628109) (lf 6913024071)) (node (node (lf 12013838499) (lf 3539297) (lf 12013838499) (lf 12013838499)) (node (lf 103916399648923) (lf 138553498501216) (lf 103916399648923) (lf 103916399648923)) (lf 8043744303020015894674) (lf 139104127639781))) (node (node (node (lf 385055) (lf 140754468831452) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 16643981317) (lf 129204227498147) (lf 129204227498147)) (lf 105015911309471) (lf 68725987057749)) (node (node (lf 12282159251) (lf 3260687) (lf 12282159251) (lf 12282159251)) (node (lf 106114751783085) (lf 15436226662) (lf 106114751783085) (lf 106114751783085)) (lf 1026937276964839556) (lf 53332690051105)) (node (node (lf 1302559) (lf 3309887) (lf 1302559) (lf 1302559)) (node (lf 855785096552530070) (lf 116561118134336) (lf 855785096552530070) (lf 855785096552530070)) (lf 6376005711) (lf 843849)) (node (node (lf 125905692565667) (lf 3457393) (lf 125905692565667) (lf 125905692565667)) (node (lf 33539064504365) (lf 139654889193596) (lf 33539064504365) (lf 33539064504365)) (lf 119311307415701) (lf 7449960495)))) (node (node (node (node (lf 1597575) (lf 1144045712696983726) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 3416479) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021037) (lf 122609976533143)) (node (node (lf 1319057) (lf 141304359002361) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 1105992) (lf 7315365933) (lf 7315365933)) (lf 106115691421881) (lf 139103322218701)) (node (node (lf 14563942537) (lf 3244321) (lf 14563942537) (lf 14563942537)) (node (lf 12550856883) (lf 128654135607336) (lf 12550856883) (lf 12550856883)) (lf 5436416071) (lf 8302034753247350751392)) (node (node (lf 14966841503) (lf 3342667) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719529) (lf 117661971955796) (lf 106115288719529) (lf 106115288719529)) (lf 5436465225) (lf 61030076801067))) (node (node (node (lf 319495) (lf 1720498) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 1089553) (lf 3288670247) (lf 3288670247)) (lf 35738356244535) (lf 66526963769417)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 16644104312) (lf 7449485359) (lf 7449485359)) (lf 4765294659) (lf 69825364418639)) (node (node (lf 102815008776339) (lf 3195179) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447603) (lf 138550545711156) (lf 103916265447603) (lf 103916265447603)) (lf 129206509461699) (lf 59930162520133)) (node (node (lf 8265006124671624773776) (lf 3539287) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405433594024) (lf 139652339056726) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5839151171) (lf 7315742821))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 828759099802157192) (lf 14362001413) (lf 828759099802157192) (lf 828759099802157192)) (lf 96111964126363120197550110) (lf 121510733373595)) (node (node (lf 117110136283283) (lf 3178761) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 1187912) (lf 16040452263) (lf 16040452263)) (lf 46734412161093) (lf 140202699612367)) (node (node (lf 6241624093) (lf 3424567) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947558) (lf 12482838586) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 801734203301724323) (lf 3309923) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (lf 46734814781461) (lf 139104127639725))) (node (node (node (lf 1302673) (lf 139104060407996) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 17046683653) (lf 129205167055019) (lf 129205167055019)) (lf 140200551833775) (lf 68725718556749)) (node (node (lf 14429905047) (lf 3522835) (lf 14429905047) (lf 14429905047)) (node (lf 864788446912544912) (lf 16644186232) (lf 864788446912544912) (lf 864788446912544912)) (lf 56630687899719) (lf 53332555735073)) (node (node (lf 6375612447) (lf 3440961) (lf 6375612447) (lf 6375612447)) (node (lf 1515577) (lf 125357211287616) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 6912811049)) (node (node (lf 125906229469349) (lf 3424627) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860061) (lf 972894631594852500) (lf 8523735119)))) (node (node (node (node (lf 873787397950718084) (lf 909421) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 3539325) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472885) (lf 999917878962077846)) (node (node (lf 1543675923) (lf 141304358969537) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 14362402902) (lf 15906218155) (lf 15906218155)) (lf 141300197744817) (lf 9298167940976811344076)) (node (node (lf 972878685320429716) (lf 3457315) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550824083) (lf 100067638165556) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 53330676293663) (lf 3211601) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297257) (lf 126458065109076) (lf 136901614297257) (lf 136901614297257)) (lf 6510223437) (lf 109412288176133265261412394))) (node (node (node (lf 1368199) (lf 17181909208) (lf 1368199) (lf 1368199)) (node (lf 3825606697) (lf 12080021509) (lf 3825606697) (lf 3825606697)) (lf 35738356211759) (lf 136904298930391)) (node (node (lf 14161240211) (lf 3227907) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 17046757502) (lf 4228243495) (lf 4228243495)) (lf 6644359235) (lf 123710025195735)) (node (node (lf 837756402579759250) (lf 3457327) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517816152213) (lf 12214403126) (lf 99517816152213) (lf 99517816152213)) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 6644080675) (lf 3277151) (lf 6644080675) (lf 6644080675)) (node (lf 94902964506261946789871642) (lf 15705260138) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14698586323) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 1711436586065559612) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 15033171973) (lf 58827831877675) (lf 58827831877675)) (lf 106115691405471) (lf 120410684874907)) (node (node (lf 117110136348821) (lf 3195149) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719405) (lf 14362484822) (lf 3288719405) (lf 3288719405)) (lf 117111747289283) (lf 9371954918371161194702)) (node (node (lf 14832345243) (lf 3227961) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579116744491030) (lf 123157785346106) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906513101) (lf 15503769766)) (node (node (lf 29140078370853) (lf 3424615) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844155546) (lf 136354877866086) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429731860) (lf 1135037413930598572))) (node (node (node (lf 1433735) (lf 1720444884832075838) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 1187975) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371810785588483047582) (lf 123709890978005)) (node (node (lf 7896026205551422750854) (lf 3277077) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 17046839422) (lf 3959857203) (lf 3959857203)) (lf 98531217785703672605851654) (lf 12986944728738332016672)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558569) (lf 138551351017536) (lf 35737953558569) (lf 35737953558569)) (lf 16040730831) (lf 8121000009)) (node (node (lf 8412526037914533249156) (lf 3375481) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723839311917) (lf 52232775720983) (lf 69826438324303))))) (node (node (node (node (node (lf 286739) (lf 131407411994831) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 3506553) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187765) (lf 12617996333166656897046)) (node (node (lf 927837191354318982) (lf 141304358756543) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 12214255623) (lf 4094009387) (lf 4094009387)) (lf 35738221944865) (lf 139103053766869)) (node (node (lf 12416458903) (lf 3277079) (lf 12416458903) (lf 12416458903)) (node (lf 3691405331) (lf 11274879016) (lf 3691405331) (lf 3691405331)) (lf 127008023044291) (lf 141302345490649)) (node (node (lf 12819112095) (lf 3342663) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119913) (lf 15033172040) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 598057))) (node (node (node (lf 565253) (lf 1007699) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 3473791) (lf 127005875364007) (lf 127005875364007)) (lf 7084401006900703232156) (lf 66526426882133)) (node (node (lf 5570224147) (lf 141303956119745) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 15301640199) (lf 15906218149) (lf 15906218149)) (lf 7121298999747529801888) (lf 9298167940976408625308)) (node (node (lf 1270031589472165906) (lf 3211559) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33538930286613) (lf 117659824472116) (lf 33538930286613) (lf 33538930286613)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 12953329823) (lf 3391829) (lf 12953329823) (lf 12953329823)) (node (lf 12416622761) (lf 14631485526) (lf 12416622761) (lf 12416622761)) (lf 1008921229322190992) (lf 131407411765419))) (node (node (node (lf 237585) (lf 8523849851) (lf 237585) (lf 237585)) (node (lf 97318121824393) (lf 12483338298) (lf 97318121824393) (lf 97318121824393)) (lf 34638576148527) (lf 16711885013)) (node (node (lf 10182836931262867980292) (lf 3350935) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702695) (lf 12214255633) (lf 11879702695) (lf 11879702695)) (lf 14161600707) (lf 140202833862871)) (node (node (lf 4093878299) (lf 3391797) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 125356540198966) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241787981) (lf 129757741613220)) (node (node (lf 87650737709102135901454371) (lf 3440993) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105016045559979) (lf 126458870415456) (lf 105016045559979) (lf 105016045559979)) (lf 14430134419) (lf 8389501005))) (node (node (node (lf 647185) (lf 141304224653501) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 15436128358) (lf 102816082665643) (lf 102816082665643)) (lf 140200686117039) (lf 999919527894007962)) (node (node (lf 10256632915856606773254) (lf 3162383) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362477613) (lf 15301640209) (lf 4362477613) (lf 4362477613)) (lf 1026932878448541828) (lf 9371950412022486253726)) (node (node (lf 14832345237) (lf 3522875) (lf 14832345237) (lf 14832345237)) (node (lf 100617327796375) (lf 138550948364346) (lf 100617327796375) (lf 100617327796375)) (lf 1695823) (lf 6913040457)) (node (node (lf 99517145063587) (lf 3285391) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738222026797) (lf 139653681234026) (lf 35738222026797) (lf 35738222026797)) (lf 121510330785941) (lf 7449960551)))) (node (node (node (node (lf 1597573) (lf 140203773452495) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 3342715) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665325) (lf 119311441748167)) (node (node (lf 401425) (lf 140754602934462) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 12885426183) (lf 7315267629) (lf 7315267629)) (lf 11806208975238779502624) (lf 123709890928845)) (node (node (lf 14563942549) (lf 3277083) (lf 14563942549) (lf 14563942549)) (node (lf 12550840499) (lf 123156577386536) (lf 12550840499) (lf 12550840499)) (lf 8486466157489704943750) (lf 141302345474209)) (node (node (lf 14966579355) (lf 3162443) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 16643981384) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412365) (lf 61030211084331))) (node (node (node (lf 1613957) (lf 679987) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 1089543) (lf 1384489) (lf 1384489)) (lf 9298010295745849426076) (lf 53332287332425)) (node (node (lf 10403094675) (lf 1157564759124213952) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 15704342535) (lf 3288719403) (lf 3288719403)) (lf 9445602264933327044768) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 3408169) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 126455917625396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 15100813469) (lf 3408215) (lf 15100813469) (lf 15100813469)) (node (lf 136902151184553) (lf 128657222615126) (lf 136902151184553) (lf 136902151184553)) (lf 5839167571) (lf 129758144315562))) (node (node (node (lf 630813) (lf 8523833403) (lf 630813) (lf 630813)) (node (lf 792726454291169416) (lf 1089608) (lf 792726454291169416) (lf 792726454291169416)) (lf 69823216705567) (lf 122610379350171)) (node (node (lf 14295408787) (lf 3514795) (lf 14295408787) (lf 14295408787)) (node (lf 12819226795) (lf 12885426193) (lf 12819226795) (lf 12819226795)) (lf 46734143692867) (lf 122610245099727)) (node (node (lf 6241394717) (lf 3522869) (lf 6241394717) (lf 6241394717)) (node (lf 34638441930775) (lf 138550679928886) (lf 34638441930775) (lf 34638441930775)) (lf 100344827939109294114947140) (lf 6912794663)) (node (node (lf 11476983971) (lf 3162467) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 139653010145376) (lf 103916399583387) (lf 103916399583387)) (lf 1744981) (lf 130307900350669))) (node (node (node (lf 647199) (lf 140754468831420) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 16644087928) (lf 129205167038635) (lf 129205167038635)) (lf 140200551866551) (lf 53332555767837)) (node (node (lf 14429642899) (lf 3293455) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 15704342545) (lf 106114751783081) (lf 106114751783081)) (lf 1630279) (lf 53332690018385)) (node (node (lf 2214846491) (lf 3350935) (lf 2214846491) (lf 2214846491)) (node (lf 828762948696850582) (lf 117660629778496) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449747535) (lf 843817)) (node (node (lf 125906229436579) (lf 3482023) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504349) (lf 121510330671253) (lf 8523735143)))) (node (node (node (node (lf 1335443) (lf 1076488969238724782) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 3441021) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021021) (lf 999917878962176198)) (node (node (lf 1450129) (lf 141304359002337) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 14227767303) (lf 11879686315) (lf 11879686315)) (lf 141300197744829) (lf 139103322218653)) (node (node (lf 14564139169) (lf 3277089) (lf 14564139169) (lf 14564139169)) (node (lf 12282388643) (lf 136350717116456) (lf 12282388643) (lf 12282388643)) (lf 5973352521) (lf 9445746397716005191840)) (node (node (lf 8191210140627843104918) (lf 3391821) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526455) (lf 14631469140) (lf 12953526455) (lf 12953526455)) (lf 6510223439) (lf 109412288176133265261609034))) (node (node (node (lf 581639) (lf 2039929) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 1187973) (lf 3288670245) (lf 3288670245)) (lf 35738356244527) (lf 123709622509781)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 16912449543) (lf 3154468903) (lf 3154468903)) (lf 5033730115) (lf 69825364418591)) (node (node (lf 120407194820755) (lf 3244331) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 139650057355316) (lf 101716973740197) (lf 101716973740197)) (lf 129207314800843) (lf 59930162520101)) (node (node (lf 1335331) (lf 3277149) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 15034171488) (lf 1531963) (lf 1531963)) (lf 5839151123) (lf 8389501035))) (node (node (node (lf 1417361) (lf 68726792364093) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 14362386518) (lf 1400875) (lf 1400875)) (lf 96114251527134608588390430) (lf 122610245066955)) (node (node (lf 12147990677) (lf 3227913) (lf 12147990677) (lf 12147990677)) (node (lf 16040583343) (lf 14227767313) (lf 16040583343) (lf 16040583343)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 10805813403) (lf 3506487) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 116560715481146) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906480331) (lf 131407143297191)) (node (node (lf 1351717) (lf 3342691) (lf 1351717) (lf 1351717)) (node (lf 102816351084699) (lf 138553766936676) (lf 102816351084699) (lf 102816351084699)) (lf 51133264076821) (lf 139104127590605))) (node (node (node (lf 1433745) (lf 2089087) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 17046741118) (lf 129205167022243) (lf 129205167022243)) (lf 140200551833759) (lf 68725718556701)) (node (node (lf 100615985488019) (lf 3178773) (lf 100615985488019) (lf 100615985488019)) (node (lf 864788446912512144) (lf 16912449553) (lf 864788446912512144) (lf 864788446912512144)) (lf 47834057990211) (lf 12986944728738600517712)) (node (node (lf 2080595991) (lf 3522881) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558581) (lf 126456722931776) (lf 35737953558581) (lf 35737953558581)) (lf 100949364644900102929465414) (lf 991333)) (node (node (lf 125906229502117) (lf 3506547) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977645) (lf 990909030104334484) (lf 8523735087)))) (node (node (node (node (lf 1089541) (lf 7449976881) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 3359103) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472877) (lf 999917328870719638)) (node (node (lf 1812111379) (lf 141304358772929) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 1785863) (lf 11879686309) (lf 11879686309)) (lf 141300197744801) (lf 8265136760400524181660)) (node (node (lf 972878684649324680) (lf 3178789) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6863008549520194945170) (lf 102266661453876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 43435877294147) (lf 6913040483)) (node (node (lf 53330676293661) (lf 3342673) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622839) (lf 128657088397396) (lf 16711622839) (lf 16711622839)) (lf 6510223433) (lf 109412288167125515646877738))) (node (node (node (lf 1630343) (lf 17181909176) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 12080685108) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356211743) (lf 15101272279)) (node (node (lf 7748434236364146507923) (lf 3260675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 11274616849) (lf 7449468967) (lf 7449468967)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 116560447045686) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 15839568068)) (node (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124558541550665770) (lf 16644784248) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14295916739) (lf 68726792478797))) (node (node (node (lf 1679533) (lf 14020088513050138345532) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 15033475168) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117051) (lf 999920078253867210)) (node (node (lf 7822230220957683957892) (lf 3244301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 1785873) (lf 35737416622121) (lf 35737416622121)) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 10805813397) (lf 3359035) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091751) (lf 125356808634426) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 130857387475110)) (node (node (lf 55528894308389) (lf 3359083) (lf 55528894308389) (lf 55528894308389)) (node (lf 846779546229620890) (lf 138553901154406) (lf 846779546229620890) (lf 846779546229620890)) (lf 12544182333624451366932) (lf 1067481769849749676))) (node (node (node (lf 1695879) (lf 1720444884831944766) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 11274616839) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9371806279240076607646) (lf 123709890977997)) (node (node (lf 10805764245) (lf 3293461) (lf 10805764245) (lf 10805764245)) (node (lf 3557187619) (lf 98967321215016) (lf 3557187619) (lf 3557187619)) (lf 98531217821732469624815622) (lf 12986944727638820388896)) (node (node (lf 6375596055) (lf 3342661) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023607) (lf 139650862661696) (lf 66524816023607) (lf 66524816023607)) (lf 13893198023) (lf 8120999977)) (node (node (lf 8412526040113556504708) (lf 3408249) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311901) (lf 52232641470487) (lf 69826438324271))))) (node (node (node (node (node (lf 548883) (lf 131407411994799) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 3539321) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187757) (lf 12617969311018801217558)) (node (node (lf 1187857) (lf 140203773386943) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 12214919222) (lf 7315234859) (lf 7315234859)) (lf 35737953509409) (lf 121510733455517)) (node (node (lf 14563942551) (lf 3162395) (lf 14563942551) (lf 14563942551)) (node (lf 3959840803) (lf 116559507521576) (lf 3959840803) (lf 3959840803)) (lf 127008023109831) (lf 123710025179297)) (node (node (lf 14966595743) (lf 3375433) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023593) (lf 15301640264) (lf 66524816023593) (lf 66524816023593)) (lf 16040845519) (lf 8120770601))) (node (node (node (lf 1122437) (lf 1007667) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 3506559) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401697964) (lf 53332287348809)) (node (node (lf 5570256915) (lf 1157564759124410592) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 15301927012) (lf 15906349229) (lf 15906349229)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 1270046982769180699) (lf 3227943) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33538661720085) (lf 14631206964) (lf 33538661720085) (lf 33538661720085)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 15100813471) (lf 3424597) (lf 15100813471) (lf 15100813471)) (node (lf 136901614280873) (lf 123159664394326) (lf 136901614280873) (lf 136901614280873)) (lf 123159329751184) (lf 130857723322570))) (node (node (node (lf 368657) (lf 8389615723) (lf 368657) (lf 368657)) (node (lf 97318121808009) (lf 12885426181) (lf 97318121808009) (lf 97318121808009)) (lf 34638576148511) (lf 16711950553)) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819243183) (lf 12215001142) (lf 12819243183) (lf 12819243183)) (lf 14161633475) (lf 123710025162911)) (node (node (lf 6241361947) (lf 3424565) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 126456051843126) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755205) (lf 1892455)) (node (node (lf 11208532131) (lf 3490145) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559963) (lf 128657893703776) (lf 105016045559963) (lf 105016045559963)) (lf 14698569923) (lf 8389500973))) (node (node (node (lf 253959) (lf 141304224522429) (lf 253959) (lf 253959)) (node (lf 129204361732267) (lf 15704342533) (lf 129204361732267) (lf 129204361732267)) (lf 140200686117023) (lf 1810525)) (node (node (lf 10256777031044682629126) (lf 3211535) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362477609) (lf 15302008932) (lf 4362477609) (lf 4362477609)) (lf 1026937276495052932) (lf 1843297)) (node (node (lf 14832607389) (lf 3277117) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 139650460008506) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 6913040425)) (node (node (lf 125905424130211) (lf 3375473) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026781) (lf 138555109113976) (lf 35738222026781) (lf 35738222026781)) (lf 121510599237829) (lf 8523735147)))) (node (node (node (node (lf 1204359) (lf 140203773452463) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 3375485) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103916399665309) (lf 122610110881991)) (node (node (lf 663569) (lf 1153061708313116862) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 12886007872) (lf 4094009381) (lf 4094009381)) (lf 11806208975238511067168) (lf 139103322218709)) (node (node (lf 14563844233) (lf 3178785) (lf 14563844233) (lf 14563844233)) (node (lf 12148170915) (lf 125355600674856) (lf 12148170915) (lf 12148170915)) (lf 44535120453701) (lf 141302345441441)) (node (node (lf 12819095703) (lf 3195211) (lf 12819095703) (lf 12819095703)) (node (lf 12416639157) (lf 16912449608) (lf 12416639157) (lf 12416639157)) (lf 5436465229) (lf 59930565173323))) (node (node (node (lf 73735) (lf 1666398938913718322) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 139269) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808193998979228) (lf 66526963769429)) (node (node (lf 12013707411) (lf 1157564758855778496) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 15704580202) (lf 3288719399) (lf 3288719399)) (lf 9445602263833815416992) (lf 69825498701903)) (node (node (lf 120407060603027) (lf 3457321) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 128654940913716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 106993846205060452603936802)) (node (node (lf 123708011454621) (lf 3424599) (lf 123708011454621) (lf 123708011454621)) (node (lf 16711688377) (lf 136353804124246) (lf 16711688377) (lf 16711688377)) (lf 5704933443) (lf 130857655943338))) (node (node (node (lf 630829) (lf 8255266875) (lf 630829) (lf 630829)) (node (lf 828755251310133384) (lf 14227767301) (lf 828755251310133384) (lf 828755251310133384)) (lf 69823216672815) (lf 121510733439179)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 12886089792) (lf 16040452267) (lf 16040452267)) (lf 46734412128323) (lf 140202699612375)) (node (node (lf 4093878293) (lf 3359031) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 139650191573046) (lf 34638307581975) (lf 34638307581975)) (lf 14027432139) (lf 61029808365639)) (node (node (lf 12013854883) (lf 3195235) (lf 12013854883) (lf 12013854883)) (node (lf 105015911276715) (lf 126459138850916) (lf 105015911276715) (lf 105015911276715)) (lf 48933972369429) (lf 130307900350637))) (node (node (node (lf 647215) (lf 140754468700348) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 16912449541) (lf 102816082649251) (lf 102816082649251)) (lf 140200551866543) (lf 68725987057741)) (node (node (lf 12282224791) (lf 3326223) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766697) (lf 15704662122) (lf 106114751766697) (lf 106114751766697)) (lf 47833655337027) (lf 53332690018337)) (node (node (lf 2214846487) (lf 3375425) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552431766) (lf 14631305280) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 8121016393)) (node (node (lf 99517413531813) (lf 3359091) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860085) (lf 990910679573217476) (lf 7449927759)))) (node (node (node (node (lf 1597587) (lf 1144045712696787118) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 3473789) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138605) (lf 999917878962176150)) (node (node (lf 1712273) (lf 141304359002305) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 14228185172) (lf 11611234469) (lf 11611234469)) (lf 106115691389105) (lf 139103053717709)) (node (node (lf 828750302433935496) (lf 3293473) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12282388627) (lf 138549740404776) (lf 12282388627) (lf 12282388627)) (lf 5973286921) (lf 9445746397716005126304)) (node (node (lf 1318945) (lf 3490127) (lf 1318945) (lf 1318945)) (node (lf 136902151184567) (lf 123159530176596) (lf 136902151184567) (lf 136902151184567)) (lf 53331750395977) (lf 109412288176133265261609002))) (node (node (node (lf 1122439) (lf 206716306915384) (lf 1122439) (lf 1122439)) (node (lf 3825541157) (lf 11274616837) (lf 3825541157) (lf 3825541157)) (lf 35738356244511) (lf 136903762043093)) (node (node (lf 14161207443) (lf 3195139) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 16912539772) (lf 4228243499) (lf 4228243499)) (lf 6644342851) (lf 12913153249393488019486)) (node (node (lf 120409073901723) (lf 3260715) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740181) (lf 102266795671606) (lf 101716973740181) (lf 101716973740181)) (lf 129207314768067) (lf 7315693605)) (node (node (lf 2617548835) (lf 3342685) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399019) (lf 15302606948) (lf 34638710399019) (lf 34638710399019)) (lf 12470386349580669698066) (lf 7315742797))) (node (node (node (lf 1679505) (lf 1711436586065690716) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 1785861) (lf 32438747504683) (lf 32438747504683)) (lf 106115691405495) (lf 122610245066907)) (node (node (lf 14295474325) (lf 3293449) (lf 14295474325) (lf 14295474325)) (node (lf 8781505959783715651750) (lf 14228267092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 10537361557) (lf 3522871) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 117660227125306) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432133) (lf 15973802182)) (node (node (lf 29139809902627) (lf 3375461) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844221098) (lf 139653278580836) (lf 855787295844221098) (lf 855787295844221098)) (lf 51132995510293) (lf 139104127590573))) (node (node (node (lf 1695889) (lf 69826438225983) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 139271) (lf 837765199746654370) (lf 837765199746654370)) (lf 7084410014100092207262) (lf 12839366271999003951132)) (node (node (lf 118209782145171) (lf 3195157) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466419) (lf 16912621692) (lf 1466419) (lf 1466419)) (lf 56630687883331) (lf 12986944728738600517664)) (node (node (lf 4228112411) (lf 3547567) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813353) (lf 128655746220096) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 827465)) (node (node (lf 6641602578041397330052) (lf 3539315) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738221977629) (lf 990910679573102740) (lf 69826438324327)))) (node (node (node (node (lf 73733) (lf 909393) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 3383707) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472861) (lf 1777753)) (node (node (lf 3422724115) (lf 141304224751841) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 1785991) (lf 12685025453) (lf 12685025453)) (lf 141300197728441) (lf 9298167940976811344028)) (node (node (lf 972878685320429704) (lf 3227941) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (lf 58829174317131) (lf 7181475939)) (node (node (lf 10625612834976808796176) (lf 3227987) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115288703145) (lf 136353669906516) (lf 106115288703145) (lf 106115288703145)) (lf 101553310987325458780586000) (lf 131407546245323))) (node (node (node (lf 9740061023700435124228) (lf 140754200232120) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824421) (lf 12214255621) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956087) (lf 16711885015)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 11275477032) (lf 7449600047) (lf 7449600047)) (lf 13624713411) (lf 140202833862875)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 117659958689846) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 15839568036)) (node (node (lf 3422871587) (lf 3342687) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124558541550665754) (lf 16913219708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14295916691) (lf 68726792478765))) (node (node (node (lf 918828892453732484) (lf 14020088513050138345532) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 15301640197) (lf 58827831861283) (lf 58827831861283)) (lf 106115691372719) (lf 999920078253867162)) (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (node (lf 4362477615) (lf 1786001) (lf 4362477615) (lf 4362477615)) (lf 125908377182403) (lf 9371954918371161194654)) (node (node (lf 12684894365) (lf 3391803) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 126456320278586) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 130857387475110)) (node (node (lf 55528894341157) (lf 3391851) (lf 55528894341157) (lf 55528894341157)) (node (lf 855786745484361882) (lf 139653412798566) (lf 855786745484361882) (lf 855786745484361882)) (lf 12544200348022960848916) (lf 1135037413930401964))) (node (node (node (lf 1433759) (lf 1720444884026638398) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 11275395112) (lf 1417261) (lf 1417261)) (lf 1581121) (lf 139103322218715)) (node (node (lf 10134659209) (lf 3162391) (lf 10134659209) (lf 10134659209)) (node (lf 3557187603) (lf 100066832859176) (lf 3557187603) (lf 3557187603)) (lf 98531217821735768159698950) (lf 123710025212121)) (node (node (lf 6375858207) (lf 3162439) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136297) (lf 14227767368) (lf 66524279136297) (lf 66524279136297)) (lf 14966972619) (lf 6778593321)) (node (node (lf 1368103) (lf 3424633) (lf 1368103) (lf 1368103)) (lf 68723570810925) (lf 52232641372183) (lf 69826438291535))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27e44c14c9199222512654c30b07220db2653c90d126f279449b4ca585f60fbc1944ca39132191c41f4ca18f8a1f1c0284c9f89c217ac1a38419193b105c02f4c878aa6321a64dc5b90c6e185a4c6c4b50a7e148c26c898d141225e264cc7410e7e157c27149dd8b0a277264bc80f0b0a0212649c2750f5d321638f87b30f2d310e38f87bb0f2931062c089dd85aa0212438c871178e211c5e5884b179a31046218c8513ba31044388bc710962f344238bcb176a2b8c5518a5d082a104c02f8c970cc2149c6498890992f21c45e38c8513ba212c5e683c71121323e13783de990b21c45e388471796212c5e68ae3176a27745518c7308de3212644c7e5178931162aa866293bb21c45e3884b179a2a8c5718bb513ba31cc4078bc5108e2f2c620888110de105452e841300be21ac3ea8c8e98670e741b449dd988221c45e3884b179a211c5e58bb515c62a8c4ee88831926160433083c710dd27764388bc710962f344238bcb13ba20345e2888d112630ca4eecc41176a311460789dc990f15544354c0f90620f2c32f49dd90e22f1c4258bcd108e2f2c446889716e2224c5e48c4508222ca41c18865190e2b8c52e841500be1f8c6208bb510462a8c644865f07be198463285bb0b82095428d85510392303c3a189fb178623443d989dd0f3132264388bc710962f346448bb4990f21c45e388471796104c622cc4110e22f1c4238c45179531064388bc710962f344238bcb176a2b8c5518a5d0d121a2c02f8413190e324c64b8c411119325e639864d192b09941ed4c9388e211bc0424c4190e22f1c4238bcb109631045e64c8995462b8c09b8085101e306a643cc8706362a8c52e8319003620c44388bc7176a211c5e5884b179a1b4c298866507a231044464c8790e22f1c4238bcb176a1a245718a5d0d16017c2098c8719260f62643cc8710e22f1c4238bcb176a1a245718a5d0d16017c209884b179a2a8c2378c7319120f74649c6511065324650989fc991f1d845e14c8d81c60384645c20b041a309e613800a991309a41e98c650cc9321e5da864f1065316e05f85da90e3316c4388bcc990b31044454c8189961cf2630c4710db2224262ec5bf1065316e6408bcb18b63174139827504da2b8c5518a5d18c22ed429b85350a5e319400d808500be04e418d868b190521c65718c5d18b609b452e8c811796321420a805f0aa631044384c8599022f2c62e8c5b0f4621cc62e8c5b190232145e54c8198b63174139827504da2b8c5518a5d108a2f345da85370a6a14bc632801b010a017c6408139063611c40b383d8990b09b45718a5d0aa6017c3458bb499070f640c9865e9903316c62e827304ea2b8c5518a5d108a2f345da853718e6006c63fc1390cbd21c662e8c5b0f4a1e8c1398c7f179621c41e28c6111162f3263fcae3154621145e68bb518e6222262dcc5d04ea2a8c52e8c5b18ca2ed263ec82509aa188c2ec4c7b840e0d4a63cc6050bb631ae63689aa98b73174139826d15c62a8c52e8c6b18b62f344228bcb176a04dc09880851872017c3d386890b0e197262dcc6b18ba09cc1368ae3154629745da8137026231cc62d805f0cba31de2b087a698eb13cc5c24c6b98d619945da4c6b98ba09cc13a826d176a2b8c5518a5d0cc631cc5e68845179631ac345805e98e71b54369808498e3231c4a2832a98df22e406088b7001531b646889a298d71a243318c658b92171c00d4c638d12017a62ecaa315c6318c5e68c6b18b61ebc62e8a5d18ca2ed429a808508de319c1ef4c6b98c62f3462e8aa314ba11c41ef883106320c6c00d8c65176a1b543324c69882a30e2631cc5d15c62a8c52e884517962ed4631853718c20f74633c3190636006a630c845179610546304c638f5a30e420a868b07ba20c43314c5d95c62a8c52e8c5d02b22ed409b8c5f18b62f344228c61179630e43d64c5f8f521ebc153855500bd317662f8a5d1546318c18c801b176a2b8c5518a5d026e04c4628853718721ebc5e5884518b9318e52e8aa315c60f5c0c58c630f521ebc2aa8c6500362ed4098853500be021415282d103a5319629b8bb498c7062c5718aa314ba0b5404288090b022f343d6884517962ed40988c3898c32b8c52e884517962ed4209852f00bd317e09c8bb498bb2f3462dc80b1012021262cc8e718af014462ac8b911b5314e459800a98a314dc3d64c4f801601444598a0911b1313650488b29897287c4a74c4991262222623c893111531164258bcd188721bc620c89318222f2261fc3d5106530f64c68a09133130ee18c883298731f4c3e8805e986f14d4369865c986b0c3420283d898671da45e44c31889221ea617c7c1185b0fe442c4c2b89aa2e12614c5310991309e03888b71416239a612c8b91847239c0384c2190ae307e4648a14983b12fc3d34c1b8ed22f1260cc2170eb5305e0798618982b08743ad4c13861620ca608c7811709303e5f78836981b1da45ba4c0b86fa20da604c37d180f1da45a34c0583e61d02601c769165930061c18b3897ff2ce45fec38715fd2fee3b48b9a97f32fe45d3863317012fe6314862b17092fde59d862b167d2fd65f98b3907062c6a5f9c37906fa2c7a5f8cbf117a61d845ed4bf18eea1da45e74bef97de2fc45c98629172d2fc63178625174d2fbe5cf8baf0c422f225f6c029015a055c09d807300bd) (q (ReplayFast.packedGroup 6 0x10cc65fc1ff06a532f62248d609313332c4fe492d8546017a2ffc1ff0eb10d3e535892d06e620f406f8a6b069e24b41b98cbd148e262451d8375147e0e0451b8cbf14b620946cb8a531082187c2ff8cf3149629cc4d1884d0d56234452189ab0626180468d836c931324b41b98988925b0d3c535892d104e20940128023004234e451d832d1296233441d89a91a2534e61d4883c925b0d3c413882514d600940118021125a262451d832d129623344d488411a27187c3228d12931329ac1a78cbd148e209406f80250042210430f86450c8e18fc5278a4b14b6294c2ee89a311a226ac50e85ff14e63674355860110fe13b427987e30eae298a2ffc34f104a009430f802114d6191452785dd134a231c4c4863f14a6191c52d8a4b003e224c5378d550b3a17fc28c492d94d60ec451b878514950d3e535834f125a35aa691c373107d328e46889ab0c0124b61a78a6b19460dcc6918a47114a228444d8a5b14de29cc69c892d14a534e61b98d969a63347c42b4d2386e6365c52988410c3e19143238cf3149e292c52d89a5118e270c6918a6f112629cc2ce8da30d56120c37d4d2387f2354a68fccc3141d328e51d834f06e6328c5354cdd8fda3372651c8410c3e191c31f8a5b14a6328c52388a1113629bc53986ab1aa90d3e535834f1b3628ec4a28a53107a008c010839d147e0be4196894b119a26a441d8cf38c3e19146b449458c7e20ea240c7b110410d3e5358d9b1476037c698834f0902296c452889f1132291c5378a731a3e10c46914481869e120452388a1113629bc539892d8d56210430f8d548903366c51d8023004225144968645149e292c68a8d811a7226a44638a6f119a270c449894b14e60cc42ce8da30d56120437d49458c3e24b6420834f9b3628ec0118021073a0ebc1d88a3f148e28dc17c832d1286251446888c7143a24b44b8834f14e610fc679887b03fe081c3f1875914c50d3e011801f05ce08f41a788931b2212226d7c6ab1b59360601280230042360269cc3f90cd634e26b9c2f9147d34c65358a531a62365a69cc023004235ca698c63f1b3628ec06f802300420e741d78a3f148e0be4196894311a2287469c86a71b5a34c45394dad887e21f26d5c6ab1ac236a665686009b4f28044d74d9b8752366c41e4da598d618026d0ca1f1355366e6d28a471b360ea445288a11136296c5378a730d5636844208d558c8a293c5258d150cd616744d38d550de936961d4883d1b42366c651c3a9004a007c6d28a731946224c52d8a6f108219145278a4b1a2a19ac2ce89a5118e26244e185190bfe1bd26d2c3a901be36744208da38c8a191c5278a5b1a2a31b46b04da18c3e367e1d488409b3b10c421f8d11147d366e5298d998752365e31f88409b2b16842b14d938b7620ca6c8c3f914dd336e011802105f2336a6c7c3e9077d35262b58d489b1b0bb42524d09804a008468448ef861a10141a048c580e223144774d8b91d622fc4dd86b69b130fbc1df4d438b82350a6c3c9a51b0b284c4e14d8386e621026c0c945134a0cb441685dc9aff12f42854d23887210fc5218d23147d35f620888729af704e41ef4d79883621ba3ffc7ff10f135de1cd88409aeb187c4204d73866235c642d8c1f983e251a6a9c66b1aa634526b7cc1f134d35b616f88b89ad70dcc41e4d699a2a293a6b3c4571a45359610e87589ac70c4c23683d89ac31aac43e4d5f8dae3576406888899a708746694d5b90f2356666189c09aaf0b440424d55919227126a9c9a910b6233450c4c6d98da28726a8c391107d353e6a289709a9b1abc6a5c6fb1a9315b443c4d47874620fa6a2ca131289350e35d861693b3284c4ec4d41875a2102655ccab10f51d4e3fb8752929f253c50f896e9a7f23244ff49079412241a69ec9ff140225ca69dc61f107534e630b85c114ad34de0c9847a9a6b21f42b9887a9a670c341ec490994162422698c6cf14ad34b61898d2c9a4f349c4a14d2f8a6e198a696c40b07b134ae300857110f134a63f988789a4f234450e887c9a4b10441ec4d2386260daa690c33f0e85347e011802107f20cc44a189451a3e251a68ac0250042345268fc8d1118e232450e8971142a21ec244881d10b134761c8883c9a3713cc10e8a629a3307cc39f4d1789c2017a68ac5ad0bb9344e2ee8a4e9a230c2c1c8836a925f0fa442d48cb919624ba687c6cd0a6a1992686c7d700bd342e1d6883c9a1319ac2f04d0793fa34165098a109a0718ec680c8a5107533fe31b884099fb18dc41f4cfb913620f267cc89b19ef0e8c41e4cf58b721862679c02300420be4196835319e3312c4a14cef8c7633b644c883a99d71a9c30b4ce98da21872673c7e30eb1337e2dd8cde99cb33641944ce38a6e1992670c8a11079337e33d865e929b233c4a64cdd91a2287443d4cdb865a33664a288c719af27f441b4cd5883a017a669c30b071a0db2668c8cd135132f644d88a11979333e4d48ccd9392252a665ca13134933261d38840998f0e7c0f9824a998b27ec661ca1f14393306367861c997f226444f8cbd94e621145374a2b943a23444fd8836803b28ac00e8cbb862e0c5400d492793f2249a65cc397107932de1de895d91a2257265ac89710d532ce0118021065932c61cb883e917301c445c88e6995f1f2c43648b9917224240924cad935e32ae5008a229307) (ReplayFast.packedGroup 6 0x21f471e87e30fda11245778aeb15961d6464982269cff20643d34e7d958e2bec422807500e62b3c23d8dad143a2344507885b07c20fe41f48ac31a662b2a455cdf900ee01cc38086e10c9a192c5718e73158e399c57b8afb0d461a9c3338835115639f473f8499093e3a04422807500aa27ec4fe88d1118e2874508887910fa215c3f184490f622b2c1ec83db06321e9c13c4e7f8d4639cc5638e7d1bf2399c57b8afb0d4e199c73f8e81906e18cc5694e7f908a025404989fb13fa23444638a1d142221f442d843107c2129273ec09301220dcc1bc8ac30c7239ee06c81209cf3347c42d4e7790ae39d668f88789ce73984351863710821a8c6fc8afb1cce2bdc42285b90d4e199c1cb8391159e2b0c1fc885b141e234450e887d08722b2c738c313106539be37b885b1cdb34144e14e6b812602440798e69873a047a733c6a300ee01cc342868f0dc1398e18a88329c330be419446ff81a60d1a351c05700a61bfc35186c50d9e1a726f7c1f304a51a8e02b80531bde1a7432586ff0b822b8c57d86a315ae1a9c3338e19158e2b4c72889c111a228747318e6595de38f64258e3c9cc7398c3bb8ae69cc701d402a87cb0f5a20cc189831504ed386657d8ad70d4e3864412884b15de2b4c3168e511386231c4d285d90996135457387cb0e79386670c8e619bc62bca70cc09501262b4c72889c111a228746d6887d159e10c422488a11c3139463168e4f8b3a1bd26f7cdef0dfd39361ce8ac69c2f10fc6d6835314463546500895293b728044ed48cd81e60e5408f46a38dfe015c02986a50d761a8a37fcad70d4e199c03b807315b6393457d86e30dca1bfc33f864d119a354470b8af715e62b3c42286251c9e20dc4fd89fd11a2231c50e8a111b5a21f46f2885b158e10c421c8ac307c22b2c18583d89c9b015c0298e4d0d4a1afc3514e4d9ca239343248e5f1c4926ae2ce8601135623444e086f49cbf0ec472ecad31cb71e1455f4e5989da328a72bc055146a072c0fb4e55935a284c4f84e53875e20f2635c5ad09e613543008c6b0bb1394656b8adb0cce024c04886ff119a354457986251c9e20dc4fe88c7134a38c405f81189c9f024c0488373023d385e6a88af3119a024c0488e17023d393656b8adb1aa22bcc31288cd0cce024c048811f02320dcc05f8e4b906e26247184e4987c2216a6a8cd510e0220ea723c6231c6136966d28e309aa301dc039805700a61b8c3528c79912620ea466cad70d4e199c03b807300ae014c6a88ae30dc61a9463c8af31126233263ccadb0c42037c2d68093012231e430280bf135639244688ac313f6367456781211c2f0eac7234d5181be2b5c56d85ad0d4e199c04980911aa22bcc312860518f226ac05f88d113f6385c0904d5195ae199c3538701119b354456180930122014c51a88cd01d60e7406e8120919b037c56b8adb0b5a024c048807314f62b1c07d82f9002a02ac05980b502420dcc1d883af157e2b3c7258955119a26c4302862315a5392e03a805506ae0d541038431087e10cc5758afb1596222c1ef880304f1354604980911aa2392457983a902413926049809102420e94723cabf0f0e2b4a6a8c0df15b601cc53d80bf015603ec6a88af30c4a31e62d68c789c8b36844fd4e438e7a2b9a720c5ad0bb133c667883549c7f0254048839b1bb538f63f388789c77172409d4e39879604ea71bc397158d38d61f088729c670e9c41e4e318b5a176a717c2230ebd38b6111875a9c5719fc43749758a761992467c8cf12e938a635588789c4f16b433585db1ade217a712c8931079388e1d48ac29c430ec455f4e1f86020d5270ec39106160d0270dc43108923866255840b1595385e1b988369c2b0d4c709c22f091122fe2d988b48cf3014446f88bf136a19e2708c43306a9383e2d785b1189d383618783110035382e42387bb10b13826449886a99570d4c65589529c0f002c49288b7941622da62ccc5900e1381617c83549c070e9c1294e018d0a2b7a6ffc3e3091537f61c18dfb85f60f8c1944df98d9e2b7a6fbc6a70cbd236646c80509beb1f9c57d4df3812a024c1b98379094a115c5634df187f20e0c6f3885a98431ed44ffcc2113fd314e22e84aa984b309446d48b5916a314a6f7c6bb15bd37b627986009bd730844d34de9940a33442ed4de7942a23244ff88369bcb0fe442d4de38f022b4a687c5c11a1d30f6053812489d330f42914429897e15442744427885201642134361838e0d841a24de18b76197a6efc84510b6283c4688a1d186137761c98ddb843a094266ac41f19a937662ad85570e79375e11087589bab0e4c1b44dd397a637463bb8b8c9b9b37346e7c6930faa21aa6e6cd0d10d621b434a8cd49b97321c29c4dc99112223423389dc9b8f1e145c64dc58aba138a6e1cdc3160a1de45c34dc38f0a1ddc5874dc197521d845d54dbf9b7e29fc58280850ed620345884dbf8f0a2a4c042876d101a2e226dccdb50faa1f5c6dc4dbd805600b4526877f1b771d045304db998c6017c6dbc41f10dd36d6435886d083a318a6d9c5c10cca197430e80b30d1604ea631c68b18c536c6231888c9b47106c1a14d739ae60cb267ac63919e9344e689834e9b3b0e0c41b4d9b8c4a34526c8c2ed04a136063d8873c9ad30c344194d5583fe1d7a6a9c22306d9346e276875e9a271e045254cf38eb2))) (q (q (ReplayFast.packedGroup 6 0x287c50e887b087e3932760ca3514f6215c6f287b115863b0439f4ee7812e024c32387189dcb1f0426a8ee390ae3b866b785d8934f28044d34c3f8eae142400c85c70a6e1ebc3328c3f04ed3b7e44c8edd9006222274ecafb0d563942710ce9d1c4220ea76bce7b158538865778e9d1dae2bdc3da884712a62b7c35186671dba2b5c33d88411dbe231c44d8acb159e0fa442e8a11142625c47108ee11c993b7e5718af70f6a211c57d86ab1a6238f276ecaef1d3a3b5c57b87b500ae01543ef884715be01d40298a3514f601dc33385cd0d4a215c44c88a5141e2bec40b8acf143e1f9c50e887b087e10e45638acb1c7e0c4c55f877915ce1cfc41987591db7071c6324ed792a62b7c333867f15c620ec4498afb0fce212c35588791dab287450f89c11c9e2b4a768c839022d3a76768805300ae3a7438586450d493a76768805500ae20f43ef8adf00aa28d453d80571d3a3a6c573873d0e7e138c7608019097a07dc120875a9d3b179c39e8e9c9da3254c56f868515ae16b433f8ae30c3e2bbc03a80771cbe224c57d88170d561f9c425875710f213b46d44ec1866a07b4739cc651065397e72f883c92af0ec46e1495395b6378c579863f12a6378c5798c7915b6378c5798e6b12ad388e7608e231975255e57d86a315be2b6c6f18af312a6170430a86170d0a2b1c7398acf087e3b4443189571081388e261866492af2bec56380df0b8201d402a8a3514f601dc1b98e2306aa255c4bb8a291daa2bac40c87ed1d5e21ec4258aee9dab28d402b850515a6138c3bb8e429c472b1c17c8e229da3378c41d8af29ce7228441d495392a6378c5798adb00a6015c31b863b0d49254e7688ac715ee2b6c6f18af315be1704351805500a6199c30b80df1daa3b5c5618edb1ce62b2c21688491d0a285450089531dba2bec76f8ee1886210cc446889b159d3b7e17c8ed306aa2b3c1b9889b107d3b765658e85142a28044a98849158e0be404a809300ea01cc43a844908fa3b4c1aa8acf06e61292739c66715be2b1c3518adb0b82185c06f8615012a024c51a8a7b18ce130c25e86650be60f2c1e881011ce6129457d8acf108a10fc7694edb95be2b6c76cc5c110653b5e76a8de31cf62bca76ac6a315b6378c5798adf0b82185c06f86151da22b1c57b80970126014c02b86670d4a1c6444c88a515f62b3c422843f1da62b0c76a887b1442284c508892f1ad22b2a76ac5c10fda2bac2828ebe9da70be46f283751d993b4656d8de315e63b4431d8e6a9da32b6c6f18af300a6015c35286371cd5262e500898a9d9f03cc30b4ecd942a35441aa4ecb92ee255a757c8330f4e1ea429b81d11d5d3b26425887a9ce71a8c739888c9d8f01cc0298ec5817204ea761c7cb1d2132ee51a8a7b19753b06039805306260c5c09d4ebf946a29ec70688329d7b0eac2524e37863a20ca70dc095012610c470d8e370959386e04a80931c3538861b9848905ce3882727c6271c9d3aee10b87589d731f8c43d4eb78fc61fb43ac8aea9d6b0d8c4194eb389da1802758c9ed13d53abe6338276931326242ec4ead862220ca666c5b90c2926a64d48ccd06553aae21c887a9d531fb42798ea79b5221e22e5c0150032172a646c355191a0d4a474c8e900e13a9606f81169d47356437b4ea1912e36c274fc9c9138d231e56f8e87118d308642387b510ad232641b88471841231e57b8e7308da2b1c22e8acf0d46199c53d805700a628d435285bb10660bdc633830d07a22b0c33283f906ea14dc25f8aef108e216c5088a15118e23244fe8947065602fc2f9861f0c8a20dc5794e95802e04e44ba4e738d46015c02a80531ce63984449889b1132224456786a10d4a3a543ef85bb14f628d44198c671d1e3a765738e9b8eee2b4a74ac5bb15ee1a8c3338a7b00ae015451a8e9507ae0bdc1898c67061a2b1c7488ac306ea1ec43f083f909be218450a88c9128e3a661948e9783aa1d0274aca7b146a1e844198e9118cd3a4e68388609d2320c429b8c5107aa1992747c4df0e7939ce3518a7b00ae01540298a3510ce39cc4188c67061a0f2c217889b113a2bcc35086650a6e12fc3ef87751c8539ce7398e8791323982739c86700ae014c3528d930d4137e630f88ab873a2102351ce870d46378c5798e731bf222ac56d86a70cce01dc0398e8f0e02220457186dd0c963a443138ad29d233a4473dc09301220ea43228e7a9d232b3c57b8ac307f23a4450888c713861bd42ce8ad29d23216c43088470f621e9c5774e8f9bc62bcc74086a29d1b16ac4194e879bf2378c579889b1ce62bdc35186a70cce3a3422e8acb10923a3c742885b15860f841d18e869d1f284446389c3075e20fc30f864115a6393c5714e8d9bf2378c579889b012a024c1d784ac9d171ec439f4e89913602540498463072e12b2743c0950126129444284ae9d0b21241f7885a925f21244974e838ee62baa740c645107539f66d089c09ce722ac351807700e61a1434786dc9ccf19ec56f4c4d801631344874df991561a8c03b80730dc619ec37248ab91561a8c73088d18c6e20ea455ce731bf2399c35186a70cce01dc03987010dc2192c32688ab15e618dc46849e7943a287c4f348d195f62bdc4228e7d10820eb41d18499093e2b0c7408a1d11a2283c42d885707de1ec43e08acb15ce0f6472b873e9d032b1c03a8a7b10f2) (ReplayFast.packedGroup 6 0x2c0f088b3141224727c8c3131e513e3e3e6873e9f1b059c3528f8b80ba10ba05dc0bb1eed39ce283875e9c47279c43d4c678a6a1e9a632c1ab095d02ee05d8d0a98831d845cc40bb81763dda508c775173126be29a88050f4d02ee25080bb0932115c59e845d17462a5c56b845908b602142188ad5149e2a5452888a1114a2e845cb884513d63cc44208b230c3e388c50089af1ce621ec5108a131422310427685070a062e4c63386ab106616ac3004c41952e2b5c5288757183231042c38805173a30843338b9518ca1972739c0bb152e2b5c22c845b010a11745d184a1114222944f5849d092a29443f187e71e6e1d645ce857d0a06085c3d78f7b18ce006c73983d304da017c34d80c902d1388e4228a151446309443d49eb97321ddc5bf48e78b821852250cf2d173502ee54b8a5111ce2dfc3b58b9b1c460b643c08777173e2e641d6883d1082128445088a511362e845cb8ba30b3a18fc5c98c33144a27b44f588210f621cf439f81e7047e02ec7c0c4bd0eb5388e5bf8f811a162dfc7c08b7f0eee2e644738a9715ae29441d688a1114a226c5d08b97174621147c583e10812101c02f8d97172630cc5108a13142221643d88b950e7a1cfc26e81e71c453e2e4508ba111362e8c5bf83ad114a2e5c420861f0b3a239c25281970c7e2e4c3558c331f13356437d49e393da278a7c3c7b51e733ce441b4f858aaa19827c1c7a10e7d3e063c08b9e9eff28ac6194f7d8652251e50089469ef307c439f4f6b97f62e7a4efca1313bd3d6e11f875898e7055425448e798e62dfc3c08d0b173d15e62bc875691b721147b687fb00e2239c50588db1ed61efc3de805098e71f8c63984a11ef22e8c3f68b9b152e29443ac87571e8208fc5bf8777173202ec25e874098e73d6c3f18c7317461f9c5ce840915ae2944203805f16fe1ddc5cc8f7b8f9a1e9c2a8873c98e72a5c56b889b173e2fec4488759043631ca79ccf3913f93d6e3f18f7917461fb45cd8f77152e2b5c52883ad094a1d643ab8f41043602ec2818f5a9ef3226c7bbcb9f1eeb1e045bf4f73831a0f627b8cc3910d9328613683d6984b21143f987f519423d9c6128f6a91cb23940384ca1908a3d9c7b68ca09edf0a6c13c46c58d8a22327b6c6710802216a7b5c85910ae10041ff866f00a13da615f82bd06a53d9e2288f658d6221f2650cc2519413d8e0a8832a9b17362c0384f6183920f5a470c051137a23827afc8471ebb1ed442c4f5b834a02127accd05135902ee633801b07b202ec4194f578c7e20fa7aace3d1ea7347c6104f518cde215a7a7c84510b122de45b800a9e9b199c32e4c5585d2014462a893e92f727e44bd4f4b85620abc1a94f4984e60f5a7a3c0bf06553d16205886c9e8702b40ab80dc9e83073c0e683d69e7f09e41eb4f3d8fc63cee276875698e731cc5ca4f399426284442c4f378fc61d5a79ac7f710f13cce13a83d69e6307cc4774f2f8d9e2242796c76b16fd1f6e1ef83d702b2317a3ecc7d900ba1f6a795c847190925fe504897e9e5308741b44f27860211241df4f25986221ec791c43916713c8611183709e3f016c02c87dc9e3b16ec342886f1bc23c6e32e82a702b2321c02f4f19831e064c64d4f17906e39143044f15942a2714338885b02961bda789c4511e231ad443e4f0f85ce10e42444f0d88d62772785c6990d2e017a784c6930d2a017a783c6a90df615a4300449f893e12541b44f0580b601742124f03832611e2780c6211c813bfe2308efd81de0daa77dcb6107d22dda64ccc99005a1d0277cc37b06023bde21983529deb0bdc41949f193e220ba288c5110a1e1bd2779c1e70e7d355e01d8d569de311bc4454eef89aa2e0a776ca9f01093bae23a888c9dd30bec17c8b369dcf16e431b85f09dbf2acc0424edb831e187276ac017003238da263c65f0cc2131c29d4ec18e3a1c7c5ec4eaf82b2198a472ca0911c93a7625f853a9cab20bc72a86009cbf00a401685f49c9b2244444845d1161241603880e511d627944824e2185f60ca2706c46d06e1361642387bb10ad30ce4228e28943b211442b49c795d61dac56948c795a6231c4d2c76b15d5231e71086a3138e231c4498edc918f388456f89c7118e20c451a8a7b18ca193c32889a51596287457189530cce2bec355884d1daa32f443e8ac70862088c61949a584ea1eb443483dc918f2b7c4e38685118e28745718e2112a61a8c3338833134a14dc3328ec71d22218c72f49a595ce2b5c31085ad0bf229ec03b8ad30a1213543ab85d9100626946c28e9c987f28d453d8e0c938f231c50e8ae31c422b7c4a986a300a6015c3338af70d4a16ec4198c3f0bf201d402a8a3514f601dc56985090eae200c4e38afa987f015402b85370cca3b1c3f08e90918f388450e8ae315be254c03a8055146a29ec33388c715ee1a143e58ad70e7a1cfc2d68621099617644d28a13138630fc4018e9d15a5388e6338e72987f1d6476d8eae918f388450e8ae315be254c351807500e601540298a3514f6015c33388530d4a16ec4198ad3138e2bec401888911221d5c463889b1c4611da4e3c8450d56393c4e189c7142627245088a2710ae21e43d887e31d5d287656989530d46388456f8edf15f619fc57b88450cf62b5c2d685f900ea015453d80770cce188c61f87e31dca2b9c773870b114a21045678ec1141e)) (q (ReplayFast.packedGroup 6 0x24127fbc90311d13fd67cf8ff392ee288226bc2fb065a388406180c107c20fac45d886f11ba199c26b4fef8e461c8438e80350bb238c426a80c11fdd3fc60cf88c312293fbe27d800b13093fb67e78bc1176a2c2c5d28d6b1fc62dbc2d681dd0c422b7454e8a571fd228847f5cf9f19722d027f4c2fb199635144bb832d1c421c8439180c301820fac45a88d90cd2135e26b85d89fcf2f144018bc69fbb3f745de4fe5921e067a7f1c4391a4e287a7f0c90918453f767ee8b0a9fbf308c47b80c49fbb1df45db4fdb8dee35343348c589fb33f641c3838315f93f665818385163d3f5e7eb837f070a2c6a7ebcafd06f22bfa7eacfd31e45287e1f18a1e9fa721345ac4fd1909a3c8a7e7cbc1176a1aac5d24fcd86020d4a7e5c2670f553f2636b86d900253f1e3bc8b029f8b09d43ed4fc38b36165462c4fc193a627bc4d889ed139e302c6838e0a9f7f036c20c83429f7b2c343198b049f7713843a14fb9859e0b4c0e94fb784421d7a7dac7af053609da7d9c849108e2d827d8c5830afe13227d7c03d007218627d0c84717753c8e7918fa09f5b10e42248b389e4721f47cf8f229f572f943dd8bd69f533e7c71e8b489f4f1f943ca4fa5831a04ea7d1c07700e61b8a7d0cb511b5a2cda006c00d148a2aba7cfc44910f93e765af8b47060211241de4f9b8b0e206436fc07f0dc51b6e36f80810db53e6603e80790dc53e5e424884516cd389e2de88329b9b064407d4c8999122f1a696c7790f062f4a635c30f10652aee1a18349061e07e2021c09100852ade3da87c117a12ace5368af300bd2abe2dd84df0a6e17d43d3829b0cc61f345f64aab8f822eda553c01903a214e43d74aa3805a137c5414a9f8be605942f74a9b86223172522c6a30d06291254bc0f706d52a4e4248b58951f12fc26d8a7a946b00541888a3495172ca4592862916612a1e1f788490f82299460f885895070c7401c803b06dd29fe01e803b0ebd29ee3d3829b0fc129c63a18a0b8392282a532c1dd1949291632586870536017a51ac0d3068a0d0c15181f8943f0bec1c081dd0651284e219837b0911283629b84c885371e9c14d87ae94170a5c0fb4a09860210cc1bd820706a628064a7848893f3307427085390f4d27de3108e2693eb228c6e649f38c4631aa00dca55003527c652889f493df29244f949ed948227c24f2ca7113dd275652e89ec93a729b44f249d194ea27524e7ca6913a5273652689d0939328f44e749bd94ca27324d8ca611391268651c89bc92db29144d8408994b22682042c4571a5900de51a896c804f009c01b4043804e010a00fc089003d00fe044803e803f00bc00f403f805e00fa009c013010900460088084801f003c042401b9536006a4faca97003527ce547801a93e32a1c00d49ef956e006a4f6caa300352796559801a93ab2aec00d49d3955e006a4e8ca930035273e541801a939b2aac00d49c9954e006a4deca7f003526c6545801a93432a7c00d496d94f6006a03dc07b003501e603c801a807b00f400d403b8076006a01bc037003501f603e801a807300e400d405192da0142005c96d001524ae4b6892a80e326f403848c1937a230248bc9bd122d235e4de88d691fb26f447e48df93ca237a461c9e5118522f64f288bc91e727e447948ed93f223b245dc9f91175256e4fc895a923f27e448f490393f2240a47cc9f911f123564fc88d48e5f282c397498f9416263a499ca0b126523de50588f69237282448d4969941225a2498ca091261248e504892291ff282447f4995940226524bbca1313e11536509854c92bf284c4af493b943e24ea475ca1f11d502a64bb80a892cb25dc4b24575939215d2471c9c911c5267e4e489b0858327b416041c593da0712428ca0d10a120be4fb882e932f27d4417499593e620ba49dc9ef105d1cbe4e7872e92372734397491993aa1cba479c9d10e5d23c64e9872e8b6f26842db48ed933e16da2bac9970ae915364ca854c858324ec16041c592360712475c919038902a647980a891c723c4054407191da01c246fc8eb00e10146471805091bb237402848c391be0142005c8c300152306460800a917b22f400548bb9176002a64fc02d193d322e0198c8a9d2b172474a4dc9807a3722459c02311650d8618a8360997b213465e47538e4a1d4a786c03d1e193c8618a8f209dff0e5477f4d25861a34926cec7831b8d336e1bc8cda992f18a46ce4c31807a325a073c03101cd067e045819e8343022c0d040c78042031a4c6c84d18610ba604682e883c3008c0f040e580620392107c033041d0846019821089ff00d427f44fd806a13f227dc03509f5136601284d88b3f00944c64041811e167a00fc01f008100fe00f803e818b00840624f95908a30b27c9c84510f5310e4238c429e8b22847a24f31874623ba735c39f1e61371631f8e6a9aff00f46bf45a9805a37122d3c0970b4d143601e850c8a1300f4284450b807a142a273c02d09cd010e01b80428b4b025c2d445a3812e169206ec0970b4500a601480dc85e3025417842f5812a0bd24eec03d13b9089e01d822681f700e407d44e3805a138a179c09505e506ce04981b2845700ec1154229807608a2272c02d09c913ae01684ea83fb00ac0fe41f9805607e20fdc02b03f507de01581f69e8700a47a14e9d8aa23a72214c02d085122ce38e87270e52) (ReplayFast.packedGroup 6 0x129a787ca5115ae21b41f08cd51e1e2daa78dc86f10d63c6c32f4fdd94a22b5c17d8779173236e45b5843907c60e04819887c9f4702748174df79ffa1a243458fdc9a4f0bec1da85bb0d0a21bc43582a71d5e015c7d18ee71a4e2fb46fb4eaf8d0a21bc43582a70b76397c78e8eaf0f961f5402f909b82b2058c33185f5213315fc74e4fa38d0a21bc43582a707c20ed40298adb1f4610946f08e1b02463584849d045077d3abe342886f10d60a9c2dd8e5f1e3a3abc0b1805f190e198c7d2c0ad1f493abe15385bb0d0a397c2fa855f09ca017c25f8eae9a4f0a9c1f08e5f0c6e3b9c2f7883f017e058c2af8373084a017c1958e1b1a4d07160e28b26a1170a8c0fb41c5838a2ed26f4cde9106d421e3f3898ca08b25945144fff8fda2f1234ec4cb0bb907165e082fb208a07147ff8b0b210e0e1434e86b10d5e2e5452b8a9d15ba2efc3be862f176e20dc4fe89fb140a332c6a28cc31d3e422c61188e911ca243c8498977212a425c2ec85db096e030c0608c571176150c0dd86fd1bfa067a84bc66d0cd2315a84ac38520b70bec82d5093972a18bc56e8a9d14ae0e1417d85af0b6222ec0eb8dfd065a388406185d107d6067c62b90918b361bf234ecb0b070a2e54317883713f6330c43c877d176e2efc3f1869d1c7a2eea847c317106542363f6898ca117112c43d87e30ffa1a745dd4e0f83ae076c70750899846028c45b5087928a2ef2842c1c90e85420e2658740a10316bc2d888b4a0ff19a4838507d8d4e037c64d507b95d22aa462c50798b7218e47675045a08a2c2c83bcbbd0f0e2e0a83ac8e512f141ce31c85eea03f407c58650718b2e1bd2837c3e320c141b60ea873ea0d708d42444dc79b8e2c52834c3851fd5419e1c28836a0cb1d0439e9063854a07da830d0371629417e1738488a0bb03cc1b5505b87d641660ed8328a08b23440e244d78f96135c785886a9b9716745c544d78fae21b415182990e861ea43d684df0b02372a0e2c4d7038a41145df500b8c4216b45118a27134e369c8058994a0af21f47cf8439169a412e65c8b7aa08b2f045d28b271ffe3f3c8258bef208a0bec5ca8b0b177a2eec2d68385205220dc5dc89fb1b42330c3008f3d10f1328e65189faa0ab3a7c37a469d8f961e9c435886d190e1a72825d04b1781414e3f68d5b1ca1412e8258b26a0a321f47cf904f88722c6c826ccb9163d412e7e78b0b1faa20f2824c5dd065a411e2658e969fab0dcc17d83b5073a0ebc5a08b6f1faa3eb41f18a231452251c6a888cf1c2a3882822c7cb10d621b439e855d0d3b059c34e5043844e410600c903f838e326281ad035172e188c5c250358c42189c5bf41c5a06a071281ec8cf145140ee7548b8ea06b2f045939035176940e68098b3ea06f0b9c1c08488a06b2e9417d85cd1ffe2c2c8078b6f08720e041f18d612067288c5108a29128e257c467903186560efc2458141013a05b4817c125018e23e4485502d88920d52815c375065540a639287f712ee409e5108878a04b161428441c5977e2c9c5e081c5175e408e3c18b08838b0714810cb151fd71e045824f3b90fa10e45818fed1c7a2c4a0e2cfcf038a3cec5118d3f203e3fac5de501f8f062f227f5c3850c5220da7f3c931116a1cac1314fe38b7a137c2644f3b9ffe20a443e887908721f8c7f18385176a296456f8b6f0c523fb441b8bbb13f61c946d08bb91e7618020e2cb0b05f63ffc7f389770b6616d45da8a57153a2b7452c8adf177a18a41c28837140627ec661887d10f2113422584390fc62dbc7f68bbb0fee1fec5dc88e911761d640eb825f03fe07127f3ca2110fa10e43c18fe396f21b6e71e8fea89af2edc36d83b509ae3f8c7f3501d889a112c62c4feb94da2bcc7f68be09fc73f3c5d285cd1ffe2f0452b8a9d14b22c2c56f8b27177e3f8c0ee82fb16de3fb45dd871f1fd6288c4a38d51132a16cc2da9019168211241bb83531c420cb410083ed018e406e45e88faa03332e45b7501786023fca80ac64520270e7441f5011916e2404072500f8c8a4012806c8f911b94026047808b0df53fb67fe86990d2e3f7661c8cd510d9135e7ee84311fda135c5ac4fe7a0122c2a26bc4d7109e2edc5858b27177e2eec7f390098efa2ef27f3cc4905aa200c4048bb91dda119c23a8b6f20122d02776cadf1dd9135e26b8fe7176d402e74f860113ae1bd27f3cbef172a2e942d68fe7164e16b452b8a9d15ba2c2c5de81dd070a20dc7f489fc9fcf2c345e48b29070a0bec41b89fd12ee3f9c44444d79a76135a804c3e314130b9c50444d789ae2eda7fdc4d9001625f24ebc4bb0ad2176c2ec80c10a1e150c7fd44d7972a135c5d245d78bb213545c044d7886216b452b8a9d15ba2c2c5938bbf03ba0bec6249009127620bc4eb89a31286287c2eb8b6f0bb2118c2688b4106ee135c1008ecb06a5402638e871f1772200c5dd45d78cce21ac43787b107c21ce42eb832e9fcf1c7438f8fe69fdb3fb45ac500785f625da7f6cb951f9e3fb45d25005875e20fa7f6cfff0b5a2f045da8bb714b22c2c56f8b27177e21f43108fe305f6288c5b789a7132a1c7c5dd8ffd0cce3bbc2ec4fdd9fba22347f68b58a00722ec4855001873a20f27f6cfff1fda2c9a7ffc84d17813fb67f68b949ffb21ac437841f18713fb67f68bb69ff713644bc897f116a1ca427d4ff98896)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac435382fb1442257c7f38dbd0a9a231c56d886f0b820f8432f81231c360efa6dbc68b1b6d42c6436886b083a231c631908914a93f9e5118947213e28844af81db03ae008c17d8fe7089610e45248acf159a2a345b688e91846170478d903310da0f8419580c1213a1f0c45d4fe79fce42c45248acf16da40cc2e08f1aa16328a4467906b87c6417a7f3ca23128e427c510895f1aa20bec43683e106560efc06081251216240c07383551fce2db485e8b389fcf28a4467906a80cf147417d8879144628a44a388cf1966416c85b8067089a42bc7f38e2107c221bc4368667118e40cc85c900b216236e44a28a54a1632ea4844c3af1ead3f9e226887900d6019c0308a23128e416c84f82fb1966289c74f8a2112be35440ee81d7218242c443783e106560efc1de80c102da05d41aa8fe70dee187c8098ac721113f9e33485d111b23f9c4ca50b183ba21e45118d51118e42c2862c86b118e431a860c1d703ba28a446790af00ce0184511894720b6427c17d8cb3144e3a7c510895f159e2dcc86090330f9621bc5bb83e10f860cac1df80c102da22ec46e86690b361be2860ca29119e42bc510895f1446354417d886d21820f8459c83bf02ea0d5285bc51d216e11248628e1b2172432665c9088a18f21b4435841d18c600b43a28a60a18b112c43c8a231442257c51488cf05ba251c84f82fb159e3eb48628e2107c221bc819886ca18b2a345668a23128e32cc5128eb103ba43043d88fc3218708d441050c1951a288c4a38cb310d6199c80590bf96da42f631f9012a16f147443c8a231442257c51488cf05ba251c84f82fb196642f41f08e2106560efc0ee81d701820494485890d120e243c0cf90bf216e29e44638ae7117621ac3e187cb15dd42fe5138e9f159a230c3348d3b0ded42f628e8879144628844af8a29119e0b7485dc86f10da231c81990b90a9a36ee015802d1b7542e63988dc2a16f288c6a881dd216308c465c8fcd21132d145208db8a067292463187d70ef22dca16ec947213e0bec6598d5108720f8c2448e2106560efc1de82dd05c208bc0eb80c1024a3f34485890d126e098c3e188bb20022a123e1c5af0e56265228ecd6b157e28e43e186a70d562c242e08f1b18c61a2c34483b50a3a1f8c2e0863f0c2e185407880ed027619942be84c30a763ebc693cc3904d61ea228ecabf14721f0c35386ab1612170478d8c6304fe1a243588a7d146e2af428e8b0319aa21b41508d2710f62634218903315fd349e51c8abf0f861ac435386ab1612170478d8c6304fe349a28ec4390a3a21ea3e1ca7d146e2af417d87c3214e2c0c21c83e310fa288c5108da712be0efc1de82b9216a0dcc858883f0c3e18fc58485ad132a180430281c30ae212ec84450b59452233c510895f1446251c1f1843914fa28dc55e8e21215e42b428e50a794722afc3f390a6a16710e428e887c8f8735ac3e150b186e60bec1f183bf02ea20fc30f863f161242ae2d686048f8742ac22688791452233c51c8abf0f8642be1f1819b091542ae43c8a2112be288c4a38a39157e20d417d90ab009609fc1f58c6310d642b4710832f018242bc12d8b130f96370a857c3c1077a049422484391216256c1c450ad87d628e455f82fb03be0a0c58783bd1b7210e458150ab90f235ac693ca7d147228dc55f8abd0a3a1f0e581854d9b72370a28eca23128e427c510895f05f610e41f18d27077e0ef4710832b013a06e4092890b121a247c45d88c303c21344334851d0f86166c2a650a98b5a2652853cdf71625427e17d83ed1e1f030c1954d279452233c510895f1446251c17d843907c60efc1de832b0912027409282ad1fc11b6e0e283b50db6213457d8f0f17d51b6e0e28d270db6427a852c013001e00ea851c32b02860efa84fcb171e773cec5f350638e821cf40e39062a13b242449982630782426e04e8124a0af1f3c3a14f3b8f0e2e3a36dc3b50db629d457d8b1917462fa42dd868510de21ac78d82a70efa2f5c6dc87cb2136109236dc6db1cca2e7a78ec19f0df139963c18b068db716ec3428e5f1e761b6c1c2838115e62de46dc8d2c8db73cec342886f10d60a9c2dd8e5f076a415c36d86a71e3a378432e805700ee2bcc5f6877d0bea2b9c3e58e9c8db73cec342886b0b76397c1da887d0872427436d877d213e36e43e58e64a13f16ec3428e5f15ce3fb471e8bd0a13b1a14437886b054e16ec72f8acf084a3c6c0ac81630cc617d42bf8e9d0f963f1c5b950578d0a21bc1f085bb1cbe0bec5119031128e3f745bc8e2115e636e40ee8bd29e771a1443783e110d616ec72f82fb076a2afc58a8f1b1e76288c7ee8fd91f4b107c66a8c870abe198c7d285f49e771a142dd8e5f157e3c6c3538f3a9fbb251c69f832b106e02fc30f85f09a4f07146938ba117d63f7435588d117613f765d08b171fba427482b4fdd86ee3f7284ecba12062403c5bd50319452233c510895f1446251c17d843907c640c27eed0151699349e1da8d2715f63c3e7578ba29a4f0bec6938ad714a22c1c56a8a951fba1a9c35886af0d562e4c2e08f1b0d12318c84e8779173236e43eb8b6b08720f8c84f8f0f10f625cc4b8894712be0cac1df83bd013a050c850c2b91171427e1f182fb14462884514894712be233c19583bf0912122c04e814105ba031c47c88e8a13b0dcc7ab5033872e) (ReplayFast.packedGroup 6 0x326400b80190b8e38da170c62107c60bec4a1894b1a8a312c4ae8cd112e20d541a983bf215e122c24480e1040205041708dbd024942b62d68bb2a14f2df42198b4ea1232c6411a8be920c22df42199001169d26a64d48e30a0c32bec53a8db9206742e45eb4dbd9216243445d88c30cd2133a11ac7871721019e03382351b7a2afc51c8b151fb236e47f4c775161d36f611a8067070a0e046de8b789fcf170451982230c3a1b348524a338446141c85249d98fce2f82400c62d1719174e46288e9130a240c07280c109f613542ee423580ce0bec11a847f0ba627646de862f106e27f44fd8a051a8a330c74f8cb3213e416c3be8a3310020af4226844b1fb61abc7f34fdb8c5e3f6a15ec2fb0c5e20dc4fe8d45065a030482d909f1966281474f89fb1986280c465895f10f621f435886af057a3f9e4728c23121e236484b819f21210af615982b9057a08f41e181250f0e242c46a801e9b7b36f439c4e15877e383e091865e9b7b1dfc5c64a2d857231624ecc47f004607740eb81db0e7218bc41b89fd13f628146a28cc31d3e427c51988010b2e0c9c43b844d08963f6a11cc62f106e27f46658238900328b453c8db915490c9e317883713f6330c43e86af0d6221ec4fe8d45213e257c66581d700460bec4ec895f1996076c0eb81dd00460bec33490971c1e238461189770ffa200415c88f1096e0ef419385dc946728cc0438db915c9276670a89d90b5e176425b897693b322f445d890d11d204946de473994da2bcc6dc8bd28ba70bec55e8abf146e28e453e8b151b7218bc587883713fa27646a28fe7065a3fa441485d30e721ec46da4fe78c5e20dc4fe895f157e28e46dc8b0f14fa28dc55e90ad03b2429c2cb4dbd85720f0a2cbc62f106e27f46a2909f13f6330c665887910f61ac4357844b047323944748c2311b2425c2678e15117508d60338dbd046a40cc35386b10d5e1aac11c8b79159e2b34546862f0b2e21dc3be8a61106e27f46a2909f12be0bec436886b07c2199c1df83bd1c2a42822cbc62f106e27f46a2905b213e281474f8a47151a2b3443d844b11ca308c48788d9212e067c37e859716d138562d880c11bd1133e2d784cf0bb108e60338dbd20661aac353823508720f8c43d82391c2a1df450f8d4512e2418270ac3b514c2014c02a89531fcd08e621c83e300ce36f411c90cb1c4108e60338dbd20661ac435786ab087208d443d8e1503aa1a9c43586670471385617d83e31c2a371417d8ab115e242d44a18c4b12ba0d547fb80a3077d42d617d909f0656030485a4e1593f6281c62588cf1c2942d65588af11fee42d44a84ff786aa3da47fb80e68473173411c861f17de18bc2e090bb9d9e2d2a11cd0bb129a281c41b8239169542ee17d843907c6427c19580c104722d2c5428ac5106e27f485ac95f077e42841de423987c610e411c894d1a8a281c4b8883720c108e61f1843905f6427c195823912e6417a11cc1dd134e262c69f883715622bc45e98baf0b8203cc30e84ed171a08e42ec90b189961d0a11cc0231c1e174c2cb82390a3140ce11a887d089a112c21c8b79159a2a34523862f106e27f45028d451d3e427c82d8fdb9fb6067c487891111ca425c7e3cd490de908d65118d3f046a2de46e2c62f106d08d651189471452233c21c83e3091208d47104dbd85f62af453e8b15160618bc21c83e3216a20dc43d887d13fa1ac43578d4512be427c19583bf077a030485040679ad6019a520c9c31ca1175e563854d9b8a2b6a28ec6211c61019e28e80670a9a175c52086ab21621de485d4a41948242e485d4a4190da21ac1f0841d118e3884631894319863e7c52045d78a3a019c2a682fb076a43446de86a70d5621dc7e3903314c225844b990c110de0f8471083bf1296048c668865f0b5617045b6848b0dde1bac2eb50c18d1641ac8624fc7876a21b443583e10d1638842128d45053225c43f1905f0fce1ea45bb4dbd876a434428e854d218240cc511887d08723f1c6de8b729f8f14748198a2310fa10e47e350c5949230e452a5033928e38841f083e3206621ba860c3b510da0f847108943198643022a6c1d503ba153485d90c48a9b15340ee83b5218e1a9c35590d10d62298486450d180a601544638fe7884a21ba530ca611fce1f2c3eb8c631e3617043f38bac9fcf29845d485c11e361a2c7f350c983ba075486490cf8e7e2dca866c7ed16e9432643683e110ee4324865cd4512e2417a864c86d07c2076c0eb82fb213e0cac06082e70fce1fd4244897112be0efc1de8ca7824a329c13150c7876a43068008f229b7b1f2c71e8b768a9b077401182fb1b7a153422686b1218136f685d90b10d5636f285dca6121762b9c3e587e715dd298653087cb0fce29a285dcdb71b723f9e61c8e1b8fce2f426deca231b4e21ac85886670c4216b430080352015153651488cf1442257c51181dd05ba2dcc2a687cb14ab1f9c5bb454d83ba41b45b940678a3a019c35386ab0a9a3f9c43d898d086236f470d90c905f642c452a89432176290665c8a40a17742c46db8c3921763c6c2d585c112761c7c5d650bb90d2318c15090b7875e129a52ace2107c221bc1d784a70542318c52a90bd14813f9e51189471c420f841f190ba8a9b019c355851d03ba153443d898d1b7a386c8644dbd90f610e485f8f248a9b147403386ab0d5e)) (q (ReplayFast.packedGroup 6 0x2854507894712ba431c1df477f85f60fbc3358e85142a283c4a3895d19860efc1de887b10fa358415c86a70d621abc85d8fc70c3e1dfc55e8a7d11be243469190c68eff28541f7893706ee0e043bf8b39209f43245b649378572251c17d8e2120b60cac86381d70b9e24344ca89370f26098a7e3c66b1d0a283c661887d0d5e1ac443d83ef05f625741de82b9077e286474f8a15128e269c6828d0921223f1c55e8a7d11be308c486812501860cbc2ed81b911a53f1e4d3887d0d5e1ac4353887b057235844a382fb209e0ddc1c090b91f8e2ce285fc0c3065d42e684890bf21922b6446f8c23121a42e2864c5c10c7e3b3a85fca8d21122a62827c9a7212221f435886a710f60ae46b0894705f6388484f905b218e075c485890d209e24dc2e0863f04c60af430b87c301e62a1445d50bb8d5e1ac4353866b1d0a28544a389a705f60fbc85d8abd14fa2c544728c230c5e24744849091024a3fa402580c30e620cbc0dc81e0a17719ac7428a15128e17341f790bf0c3e2fbc31785c115622bc46118909218e0ddc85d50c785f6427c19590c18182049285fc66b1d0a28544a389a705f60fbc6848a3d070a2ac45788c231212424485cc125018642d619785db03ae234a848c5b10182176a51ec66b1d0a28544d38d0914323a7c5078cc31a7e251c17d83ef1b8a388484f905b06562ac457881d70182133a0ecc3b500ce3e5c2248439147a07645b8904b99722d0a695c6b31a550b763598da90ffd076621c844b089211341f7866b1d0a28545078a19134e251c6d38cc31d3e0b7457f81d903be29f455e8835046623944ac838883b310e4581844915fe29f451b8abd0896113417d8e21213e0cac06081d903bf187c80941d99986412c0ec81df099d0b7616e90011f590b7622482dd0c421dfe30f903885bb19ac7428a15134e0fbc6848a0f1986286474f8233142a369c4a389a708920bec82581dd0efe0cbc06090910d5616b4302900900620b72848d0891701412e82586ab0b5a181437a8601127600c44eb5061a07242fc7d65039a11240e2827ca9915b2133a825ccb91f8f422459f4a3d8872112c224844d0862214c1da8a3d161a2af453e8b1515fe2c0c335862f1d0a28545078a191a7e330c74f883706e615b435386ab16121704079836b0c3a0c5418b89a1160a14143b78b10947b112c2268a3d1542296c5708bc9070a3f1c41b8ff98c622e127e3c38505f60fbc4fe89fb1a0a35144af8e8510b24254710909f0656152c0eb80c10ba2236446e88bb1276241c498872b024a098c1e04a3d8872112c224844d0862214c1da866b1d0a283c50c8cc31d3e28f41b9838515622bc45bc8b4b10023e942b6c6f710f21bd40cb856d095212b4472829f121e10b409f819e9f4b29b421886a70d562ebc2e080f306d6187418a831715062e34282877317b528f63358e8514323a7c5078cc3142a34fc4a389a70896113417d83ef1c42427c82d8cb30656075c0608dc515622bc440084cf838a08ce3578fc6838b23942678c2280cf0ed40e28067166a2b0c59982331d5e2c8a4a5c68510d621bc2dd8fa51e3508ce5998afd12962cc45308233147a2caa7edc7ed165933ae3f38b2e947b1dfc5904233965228f45618e3707c236e458f884d19d621f45118a291aa2233c6b5848904663f348008b1a9c6f21bc43687d718c533ae5618a3d0d4e1aac59285c11e36318c3eb886d14eb0a8c39f4a618892413a4a5c84d16662ca457e862f12961df45618a3d16522bf45958db9163e3f6441b89fb140e330c467887b10fa35843538a6110da0f8482f494b96662b0c51e8439163e36e43be8b2a899f236426788b68db71aac8554067838a0ed40338bcb15c61b6c7578b968db72f345868ae115420ed42e686db16e20f8c1c0901f14ea287c7108bc303aa40044a54a7587020f8c21c884d05f6250c6a2895d198625c41df83bd10f621f42458179057215cc52ec14111ca243c0d048eb9c62151c2ee46db95c629746dc8779178508e63f38bc680cf1b6c033823917d5234e2d785b1116d165e4728c2311d222ec46c9097099d0ede0e68276864f22ec0ba890b02490b762268ff884732c5c11c838517ce0ddc5a68381209508e64268b1704722f9c1938b7b087225145d88d6114462884514895f119e42bc16e4327962e08e47298be6857b2544510835510fa037c6754239909a2bd455a862f106e27f46a2823916f610e41938dfc847318bc41b89fd1a8a29bc57a8ab508fe165c7108a6f15ea18bc41b89fd1a8a416c426847f156a165c15e844b089a27ec6618a051d3e427c7ed86af1846425c47288d911a608e42248b4d072a10c450188cb19960bec1f083b712ee129c0e082d9047a1764269801e8b2f18bc41b89fd1a8a416c84f8a051d3e27ec661884d03ae0c9c2cb844d089621dc7ed43b78b5a2ec4414847f0c5e20dc4fe8d4520b6427c5028e9f13f6330c4268a6f15ea2ad417d82bd08621134224844b076e3f6c5a686af072a03cc11c836f03fe23aa033c6db038a019c426884f17ca2c641da8a7515f637dc2e68b910efe2f5c65787cb1e0a21ac63182990546314427187429b7b0754170c7cb0e7d019e0338b1905c20e048308b7c85c3424458c823517d22be455c8a730b9a41845be83e3128a2ecc8008b4f05c238840ea8dbd143e2f5a6dec3b51297) (ReplayFast.packedGroup 6 0xcac21c84490e92286474f86f1119619c40a486f70d4e1aac3c6864520c1232e3a48a191d3e283c661894720b60bec65984390896113446588d78d5e08cc6a4866f1fe21bea465c94705f6416c65988df1846245462b819f0cde1e467e186fc8e930fbc4a38e2103ae0bec195905b196610e4225844d1d0a3db442c866f0a2e236462b88c31262244447d819f018e000405088e5132a1abc39783c112c6259474f8a291a951cbe3c88262842310e410886f1951a403c54a42118de2250c50a8e850cde199c1f788591eda288c4b08439089611344b588cb08aa21e4108872f201e291a397ce850cde0fbc42c8f6d0896113417d8c5711b60a1c3e483c1024a029c002800712761d2439742118872293c5b5821121122e4a465c4390896112422682fb07de1a9c35786ab18461e3446b8a472112294a3c6cb3d21922e4a378ca151d0a19bc33383ef10b23db451189610896113417d8cb31c42416c19588cb0a2e075c46c80bf152a0f044988ee704c62a643c68c32801b003450a8d3f0de22bc449588368de30fbc17d800d142a251c19580bf14323a7c5078cc312ba34fc6d3843908921bc43c1861f16962de40218b8d0c4e0e545d780f302391bc61f782fb065610e422483b5106e2d2c5bc86f10ce2052437b83951f491bc641b8b9f07de38840eb82fb0656416c37886670cde30f2378c44916962ac4225844d05f60fbc1198c23213a38f427ec6a70d5641e45d7400d8896113417d83ef1d0a3db442c86670cde246400689471b4e34fc6598e2120b60cac53281d718ae238446180bf130223ec61e861f0dd21bc43c780c7000e02844ca800109fa308a3c7cb9f0b7617c227ec6290c661dc427e88f111b61e3c43c8575144d30f648c82fb1966416c46188fb07de0cac05f8c570896113441b8b9f156216ec61186af0be225265cf80c70142026c31c8605175d246648c8af0925718cc56849198f0e2b42476c7a914161cfa46bcc57050e0f040918de09197288c4b08e850cde3db4225844d05f60fbc710905b0a2e075c62b88e10782308c49c86af04c6236c43c400d801a0bec35588d7119629ac659862919b1235e01a8031156218a478b48cb9d0a19bc1f788591eda0844314877d8c4e2e322dbce2120b608f60eb8c4e84231aac4b084390896113417d896b08aa315c82d828712860f046d08125003b16d40518604801b3a143378f6d0872112c226800d175e294c54c8bf9106e27f46a2905b18ae308c3578454801b3a143338439089210c41da85c1003a00345588a8d152a2a143be83950c7203cc552836b062a0c5c55185ee803b29ac5278a47147e1df431c839501e6297c1b5801d003f137c2f7400d8b82288c4b08e850cde0fbc42c8f6d0896113417d823d001a1ba443c88db003e0f0414385b6803f21e42258449089a0bec1f785171292250c465893b0b6e076c3e4828d11da04940028007187a1ffc478891911ae24ac108801e987b01c447488f111aa1d4400f48ed9216243446a892711be1ffc00f81c1042116de62b87f31845145e17d905b0656230c04e890d024900362e08e850cce112417d83ef0a2e113422584391eda25ac2e08a2312c20fbc42c87b11d0a19bc21882fb076a03cc691887908aa1f8c46d8c5720b60a1c3e4894d0782281c092883701322e7c5368b7917c22f4c31c9079072a1ea40068faf039a0dba11ece850cde199c1f788591eda112417d823d187a145e5a58b3d106e18e44fe8d451e8e17c211eca2312c23a1433783ef10b23db4225844d05f61ba443c88db047a0f0414388e1118624e41318009800a00242db423d8896112422680a7024a242c48688d5124e23b446f88c300121ffc0ed905b051a08444a488cb003f08f428b801e987b258421c844b089a0bec4b58d2308aa315c1438c3d0781115651189c5122211546114d238896113435386af20f2308c5cf8c5719b242524b5ca23138a243448388df121e1abc22acd49033e1bea0ecc2fb00ce0fbc1da8f9703b22f345398ab915f22c643358e85142a283c50c89a71b4e257474f8d2306ee0e141c08be916fa42245d986210b5a3c047189091132a12dc0618455077e0ef40e188bb12160494356816d0ded1156310845502fe05c437b44558c4238c40618f01096e42442d682fb08aa0adc1e081251216241c48188bb121e0394391819f0c0e275c37e445588aa25ac48b8071033e3c1a691c66b1d0a285469f8947134e0fbc6e28e2114ca2fa40ea8bd7128a2ecc3bfd0831e01076617d806707de0ed47cb81d90efe296c5708b0d203e348c035904b07022dc48448ba70b5a1ad485d887ca0970bec1f790b910fa288c51089471b4e34144af832b1d0a0efc2e885d502ea181482550b98d6a412e4a28ba69a47407c58690b920962b8452d82fb07de432c691887aa1970bec1f782b9077a25844b2894714363884532885903aa3a2c5e150b9a03e42e458650bb944628844ca8d0512be3a1442c83bd0ce619d43c881c3050e238449c8262a1732a8452d8ae11f8e412e1c08b7106ee412a3c9c2fb142a283c4a3899512ba0efc1de81c30f26098c02581db024a03041974fc785f60fbc49b8d351a47288c51089471a0a257c84f905b1d0a0efc33990c7120e236249bc2fb07de237c472890d126e3a1442c86730cea236465bd05b050e32dc4a1493785f6))) (q (q (ReplayFast.packedGroup 6 0xef4337828711ba23e448f82870efa031c19781b90de11df6002809d065e1bc639b81e08c130dcc3558b090c1233f458a46098f1e3f5a27eca37157a0bec1f7891909fa21f45118a21128e34144af8e2106563a141df83bd050606e404e866f11ba2384461891f127224340f081251c1615c6035826289fb246453e8abd05f60fbc35886af09fa2854507894712ba330c19583bf077a21ec04e90a089fb1aac58486af0d62246453e8a37157a0fbc74288590cde1ba427e883711a22c5227ec2fb13fa27ec6a2895f198638841de887b052228b225cc2fb07de0ed47cb85710c120dcc1bb8385070213f443e8a231442251c6d3895f077e0ef468282fb07de0ed47cb8e851eda2164333866f050e25ac5a58a6b15622bc45bc88dd118623e448686f1175e1df425c4a65865e1f2604e80c68de32bcc53685bb20f21bc436886cd08be3b7a3a4c01113a513f64b584fd169518262b885bb05f60fbc48c8609196e000648c82fb07de3a1442c86670cde23fc000887d14462884513894712be3a7c659832b077e02fc04e85f10c3e40243e440019d0a199c41a82fb07de1aac3a4834f00022b1456c86371dce0af405f8c70869f0d3c6598cf1147d000635883ef10b223fc742866f12320bec49588c3000200c4542890d06aa04944a8895f077d1d2635586a70e92299483c8ad894cb1aac3538919125641e454c491985f60fbc557460985f60fbc5328cb705f60fbc74288590cde23fc48c8c3d1d0a18243748a6b19b7336c51f4a6585f60fbc5328cb7942a283c4a3895d19860cac1df887d013a1ac48174a6585f60fbc74288590cde23fc48c8a65187b21f45118a21128e257c659832b077e230c04e88fb018d299635386ab0c121d2683c8a528c133a143748211125620dc55845718ae21d241bb838114ca2cf225cc01d018e0494197817503ae182430284b911751d2617d83ef0e922cf44658aaf9eda2854507894712ba428a465cad5149e0bec1f788cb10fa288c51089471aa234144af83551d0a0efc0ba866f0a2d232e54a8ad5149e0bec355892b172634142e0863f05791d26465861f155e35843a44aafa06232c45b54a6599722daa495c6af0d620bec1f78e8510b219bc47f8c5718461fd443d8a231442251c4af8517077d23fe17d8cb691972b5452782fb07de1d243558d61144628844a38da71a0a416c1958e851eda235c33787c9a01a031a3a4c34b0f1a2e4c353908910fa40c45b545718f062e7a108c2fb07de27f44fd8d051a8a257c6618e851eda0efc43e866f0d62145a006c1d9076a019c7cb84490872003457f8b03042232e458a44558cde41c2108c21106e63ef4583844915fe1e3c2dd8439160629f451c8abd089611342188853076a115450a8a0f1432369c6618e9f10f215b433386710de22c243a48d4d0ae2067c3048601121e16d447f80e48e9310e4225844d11be24540cf881f0df511565838aff0f1e16ec53e8a39146e2af417d83ef1d0a3db442c86670cde115443c8a23144e251c6d38e9f0de22c243a488f718ae0a44495474992022444611819f0e911bc631c88ca88ab1ec47b68aff0f1e29f451c8a37157e2af43f188db16261bc4584845518ae1f244c0c8ed161d115648084551846369c2b880a58c12180405280e48f1f1a9c35590791611084621c844b089a29f451b8abd1f7a0fbc41b89fd13f628146828d4519863a7c7428f6d10b2388433782910f1d00360ec83b500ce3e5c0068d6b042125ae3228842929302fc197492b865e031c46bc09b0b6a18123c7cc5711ae308a3a4c6fb1e0e15a42da80e50c11084603383b51f2e0764006838506e611242188b9f169613f4108892b141e330c43c878f12921d223c7c61f0b762d2c536878e92931f8c536907901e633d41b7836b062a0c5c522803b17c214143fb8bda9257187c5cf8449169616ec53684311d0a199c3c7c8cb0e931df45d7421180ce0ed47cb81d9001a0e145cf8449169613f421c8b7915e22ac453583730896113421882fb07de214c10889471b4e1d245078a1919863a7c2b686670cde19c43c74749876a3e5c1b98385173e08446d3894708922d2c27e84390896113417d83ef1d0a3db4333866f1256270c4e0895f19861d2443c492b870a2bc45588a6b0f1f1e3c5c6892b11ee315c4a4896383b60cba495c9111846067c2c886fa8f1f0e143c780bf11e308dc19748cb81e60dac67a836f062a0c5c2f784bd00751d261da8f9707de21643d88e850cde199c7b68b9f0422369c4a38449169613f421c8b7915e22ac45798a6d14d6112c226843105f61f8c46d8be10de22ebc4658bd30e921ea43d3804304aa282c29a83c10e86048c2f58de10dc606440d28116919707743e4832f18ae230c61188fb0ae2031c04d86088e932e7c2dd8af314da2f4c3c78aaf01ae03342f787a913a61384135805e8de341e407986d10d9a0dac1b783150f520b2c852421188922d2c27e85bb15e22ac45798a6b0872112c226843105f60fbc1da8961142a288c78a84551d0a216443c896b0cce19bc3d887e311b6315c5f082870f920f045e98123024a2abc6f0866301321ea42bf89d3039a09c41b780ef002100360068d3b087211241088acd19722b12108c6f104211486225844d05f60fbc357887711d2308c45d8c57213a14843de872b0f291bc64a383ef05f6) (ReplayFast.packedGroup 6 0x2554316905b213e3a7c84b8066814b213417d83b51f3e21f443c8f231c7a10c4226844b08721fcc3f68b6b14922b3c5668a8d16d22dd447288e9073a18b4421890f12062db42d68e0b138a269c6d389952156029407284bb000a174c4794e0b8b3a1bec705819ea03f0c5c18a89eea0331e9c431865c97db2fb45df892b001a407c51488cf203240be21c902d87c640da80fc92b109a0bec80f843907c60e04173887d09121a9c7e789731936354483c80df06aa2d0280fc00d125640664508b6ea01b10e443e4bed97da404a72fc6451c6b0ebc4204d278bfe0d4a5f6d00d12561734426800d11422fb443d8f1d1fcd2fb6342800d125622842dd85cd109a0bec1da87e3200a2fb45118f1d128e2b3c59c864506ee17c405f80d70656431471a4bed8b761a1472f887d0d4e191432e8de10be217bc2a884bf01ae03345f6813b00aa020403c8d271d39258e17d83eb12c54036006892b201a404e3c28b8ea01b10e44508fe6a00b19144554fe78f0a2da27f2c57d0a75352e6a5865c9fbb19ac6e28d071d093f5650587ac9f7b14144e94d8f9b1e2c527d2c5c9211d3d8e49882628adb1bdc37a816f0ad93c76426838120613c5e3138e0b8b3a393c0a686fa9b1f1db45ed4d6b8f063faa6a6c0c7000e026c27d860a9a3707fc68d4d4b831a198a69dc5050ead348e112875899fb3f0c78e4cf5833e237c48a4cf1862e0c5429b89ee996f08943af4c71843e0da261ec95f12e12b0e5b690791f59298617d8a60955f2ce483c8b6c95070bec19583bf077a03040bc90a094db1f2c4394a6187da3d8a51ec19f1f861bea4dac54b18ad253649982629257367481048438b8203cc1b5836f1e420c5c1128a831fce1414674479184aa1ea22b6c19f1222166c62b41d98b823b3a033c19f0f2100360068067076a3e5c59a81d916462ca42b6892b144628846a88d0512be25344da8b1b060211245168645108528b61f88859050e0ef2421c4490ce219bc5608a3b11b2241c421830106e60ebc1aa8b1f0f92363a4dad015164525ae226844b18452536682892f201e2c7a495c00d00ce0ed47cb8b3503b22c8c2b68b2920a21aac4688b2491730c04816456d801a08d459841d9964e08d459881d9165219ac5608a3b15fa15b458d837b163e22e45118a21144e269c6d38d051d3e216c42b83f107e6422459286ab0c4216b478086050dee15240718ff09173076457e8b29046a15b458d837b163e11245988d6121122c922b6cb310cd6298445c8a211a0a15b245ccd6110fa2c9435390c8846b1e0c57e41d9965207645988a61046a283c6828cc31ac221f459286a70b82432431f8b1b06020af211acb2903b208d459846f19586003c0098011139115b6497904c846b19ac4978b1f075e08d430f883e846b19ac42d83f307e224bc42b8a61158228ec11a8b250d5616b46b08a23144e269c6d38e9f1e02181437b8549118624540b7819e846b24bc8448b1e83b32ca43358ac1150228ec6e2862f13fa27ec5028d0519863a7c42d885704660fc41f9823510f621f435887f503b108d65608a811476113422581d998461f1462b400d801a07645e041df8c522eca0ecc00d16160764006806706ee0e140ef82351769133e6828e84846b0ed47cb8b41177a1bc426782110469077e0068bb503b20e041c2837706e6003403381df0ada1bc680a8b408adb07641c2800d1779077e225844d08620ed47cb8853177a08447428a0f1432330c74f8a9d15ba2d045b784cf03be15b2267d0bd1f9d08463358b9483b30034585800d176a00341da80671f2e133c52b8add04221bc45de81d91172283c6618d61128a2e9245cc64515ba2a7452b891912563f5441f46f1906e18cc5c144cf889210e483b9019168112e680482330dee23940a48fe483b30bec1f781d914ae2a7456e8b950cd63a14507895d19860ef443d887d1a6a0ae43588936846b3a1468f887c83b307645ca82fb07de19ac7428a15128e32cc710909f20b60cac0eb80c10cd63a1450c8e9f141e330c50a89a70896113454e8add1a76133a0eccb950896113451e862f177900360ec800d16322e8c11a8377070a2d3c80a8be8846b07640068ba30b762c6457c8a73179a0bec03383ef076a3e5c11a891909722fa43788943129a312c4ae8a1b077e0ef47428859050e19bc461890d0f920d5480a8b4e8f9305d405181248de32e8c25c8be9076a3e5c48c82fb07de0cac3788a15141e35444ae83bf013a2e8c0638645202623d45a7890706aa05d409246f187de0bec19580bf1d0a199c3c744b98de21f2425c8e848f930fbc17d832b20b62e8c1da8f9712322be453986670cde3f7446e896111f21f241df423583b2003458c823517d222e45d148ff82fe1aa461148b98c8a404c5a78433200a2df23c7c6450be11df60bb85168973285469f84b88de3253450384b9906e18cc5c8400d83b20ed40338f97001a2c345cb84b90de20e141c08bc9201e2dc2378cae114b62a8417d83ef0c122854507894712ba330c19583bf10f621f469a8143013a432c0bc88b88c130bec1f78e8510b2152c47f84fd028e05441df832b128e258225cc43916e211245a184b919722f2227ec677118626d225cc787170900360ec82fb00ce0fbc1da8f97001a12e45838abd146e13f4304887d144628844a38d0512be3a147b68859077e)) (q (ReplayFast.packedGroup 6 0x253606f823106ad25260008918926f420c2ec492b919e272a48ccb190f0a2e42478c72b1175234e3c18b1881cf026c07348cb8b761a142f8484394423414304479382f224da3c6c90d12721cfc0ea832f01821744092899500d61cbe0e1872e8efb251c19546ed944234144af8e8510b228b41df87c50b9f051c27e42e3889a112c47289990ce619d480e87c705c61e142b8c04110410006000806780ce2c32290c8e112720fbc17d877c80cf1e145c2400d9a6a21ec0eb81790572308c3f3894c800324ac42682fb001a214c1f78001157a29f40338b070cd63a1450a8a0f1432269c4ae8cc31d3e14841df83bd10fa358469a887b02f20ae43538b091846242458585c102462c1c32f8665160a154c352862d027e4244092452188922bfc29086a70d562c2c8648b088a43394458242598b5a3aca033c001001a24ac033884d161616ec53e8a37157a0bec12c887d1ac234d443d86a70d622c243fa87ed0c6e333464d88e91622141406f8927106602d44d081b5062a083c57f835b184a34144a84259961616ec51b8abd07de0bec5118a21128e34144af8e851eda21641df83bd145a199c33787b10f6a1f04091825511ba230c4708b13123e243449c87a91bc2198c2c08259024a001404e81e1065d09660b5806b0dc6098c77381b91291019e4958001089210e457f8b03072e0292000c00d12560004033884d07de0bec29086a70d621abc35585710cd63a1450a8a0f1a0a3544661887b0dda173c56e8ad904b2170431f837705791bb60188033153a2a641ad90c91509173e17d8a0f12ba0ef415c83bf142a251c818807111be308c49c890d0f2616c4469812503ae42fa2b8c5210d561a9c4268b950f1a0ddc48c88ca8a430fbc42682fb10fa288c5108a27128e34144af8e9f20623a147b68859077e28b4561866f0cd61ec446e88f90f822e6439f81d514c912e660f8e84896f238428b89390ae1019e1f7884d05f61134225843900ce2dac7d68a47159a2a343358e85142a283c50c89a7128e330c74f8df9046625ac85a84b90d4e1aac8278b6e80cf112442186a70d56258c3c6825900ce2a7454290c91531096656e8ac521922b62033c2fb07de3a1450a89472062283c4ae8a1713c63ac44d388770d5e112c226884d12d623a4484898511e2030406181250782019c3e382e304b2208446988bb0dda265425b85d880cf0bec7428a0f12ba21341f7844d01861abc4b58909018204941e0844b11be245450a89472062286474f8a1713c610e429080670386173c4ca498585f60fbc818884d194a0cac82d909f03ae0304290478d8f1a2e524b1c66b0f1a084247bcc1f0655210e1d78a3d14323a7c6ba8a3d14323a7c561884d141e330c43c8a151b4e251c21c844b089a2924025896310861fcc67a8e0a9087112c224844d08620ed4335821115ae294459e87f30fda25ac4628b9b11ee261442180c7172616d46a6862711ad292651e8a191d3e2b0c4268a0f198621e417d83ef142a251c818895d1492213443c82fb206210e4225844d1c7a1fcc4b588df1266245467e8a831c17207c37c4a498ce229226baca950cd639445484ac395aa19ac7e14aaf92d642743e188b6949319bc3f9901c947b10e4225844d07de21347428f6d10b219bc3358a4f15aa2a543e3901d11861fcc48a8879144e3a7c6ba8a3c8efb32943be8a48800300341f7892b109a0bec2e68e0b1e3a1a9c35886ab1586412c557891900022854507894712ba0cac7d183be955f0e041bb8aaea09716e42dd8fce958710e45614f1d8b9a2134825887d14423c746828b6f0c8a16ec6c18000a09740147d650378b661802551c6371c6929c62dd8b3f175a2ea44198317062a006c5518a7118a140c60108023065d404e3138b829f87023c04586f89cd33a1473686f49c17397c4954bed811e3f0a541c04b05f605240a0832f14930f040eb826282eb402467a86fa814b1914420400d9256213417d800d014a2c5c55e8a7d11422c0c21c83e314922c1c0ba86a70d5e1aac5858b090b8218fc864861715fe037c1ba82bd06aa35144af8ecb213e2a0c514887a82eb22845858b03109a10e443e82fb07c628844af83bd077e288c53e8a37157a05d45848bed0c7e0dcc1ba8aff219203cc3688043023a047c0ae81b297db0bec1f1884d087221f4510895f077a28a44678a23128e38848578283216505d66d3894707c60bec31085ad0c0200748558995097605d40e188b71176240448580e506ea431a524c92b014a2c5c1da8a490d4e1aac5858b090b761a1431b8c9b0cbe17c40c480b301ae04ea524c0a5001a24ac58b88a1160610e4426887d1616191417d884d07c610e4510895f077e048c2e685bb0d0a40c433185f10bde0dd425f80cd15fe398c4d040a5925600345f680a5202525561ce8d9691e716b430040a5909a0bec45080a516de10e41f1838105ce12244b9897112de251c4af8cc30656388482d83bf10fa21ec69a814303ae05e43fa87e7153a2b7484e8c22814b029451488cf205e3f9a2e9c0f30c7e39a2052c84d05f6029435386b10d5e1aac2e9843907c60e04173887b09121fd43f3897312e2251c4af905b065638841df83bd013a050c0eb8ca68ba7213417d8b6b148e2b345468b6d0b82432431f8fad1e4a2ce430b87f506ee037c4728c23057a0d544878b691a8a) (ReplayFast.packedGroup 6 0x34d43f187e7162613f450a8a0f128e25741de83bf02f20d3a27ec3ef109a21643d887c1130112de51b8abd07de0bec5118a21128e34144af8e8510b22b0c1de83bf0ce619d43d887c1118623843c68b0e869f308c484893304760cbc1f690c085c71894855423b83720a0c13141d9960e28dc55e83ef109a0bec37381d910fa21ec353823b141e25741df812319be2c2a11dc3ef109a206c42c41d987de0bec37641b5889210e457f8b0312364082036c7f309e23a9a034c1bb03c1013631285ad0c0a391441b4003801a25246ce84b7009a191c6c182e3036a0d3c1f7884d05f601a40ec81b5069e000c4b78943209e01b2001ce850cea2134561867311c224e41f788590f6a0bec4ae8cc30f260ef4686800304c501b60da8e850cea21345618a87069e19cc46189bb07de21643d8806905f61b9c652832b03aa17442ea806d0a2e41c435b83bf006a00c44b08da70c0d01b642681790d6a05f41df89611aa20d5411d90ce80d32134036806900de3f1a0dac34f05c606d21a7c83505f60d3c659834b1a8a423c4b8904e85c72a1c1f7884d15ca20ec4528acd209e25cc4b889471a0a329442c823783aa3a2a0dac3ef109a0bec37381b50c12076650a8a0f1436251c6a8895d1986233c652905b077a0efc686887b209e075c0bc87e704c624e4038803106aa42220dac84d108634d2026c647096e06d43738a7109fa285450b8eb1141e257466184390892422483b804d0f8e1f1417d83ef128e40c435381d90d6608da0ecc449087208ec7d68b6f03b22db211dc8a52071013643b884d04763524226844b118a26fc47482fb07de251c818887705c625ac4d3884d0d6e16b44ca8aaf0a8601342ef87c30e5a32c606088ba955f112c22688e513321e14020404d809e0132538c8770872112c22483ef109a0bec847908920ee13f450a8a17141e251c758895d1986427c652832b20b6075c0608a7120c2430a538c44b089a21346a48aae89fb10e422490772112423c35383ef109a3a1442c906f0cce1ed435984fd114a3f0a27ec4391f5a2ddc5b78b6d0b8220cc678865c836b360c25b843908920fbc17d8a871bf206d450a8947065602fc7f38b6f19622d020dac449087237e483b9089211e112c35383ef109a0bec3738e8510b22b0c33387b10f8a1ed427e8a61028e250c4ae83c114e21acc4b5893304c606d40e1893b0b5617c42f780cd21022dcc26f89eea10322948074df996d632c459e4a718872112421883b514e241e46808fac94e32db45d28b3f072e29c2304c84d0c1112de32384b69237229465c45218f0a2dfa25bc3ef109a0bec6fc852110fa288c51089471a0a257c8188e8510b22b0c1de83bf0f8a1f043da81472126230c47088d9096e243449c8377211242748508263210201ac4ca8125000e1db448d50a1928e075c0e1832f0ba2265284ecdf9028e424c84ac6e709f9424e6808acc896f251c17d83ef194a075c0a39031096d14866c1844b089211346fc83ef109a0bec84490770a422854507894712ba330c652832b20b621e471e81d70fe6308c49982630782050c84e5077959a32c45624521909a0fbc42c87b50f8a3a145618df90892423c844844b20ee40743f98879144628844a3895f0a41423e51f8cb1148d42265468cb1150941de4268a611286330c40d887899632294658507187de213417d8fc70a2e424c686479387de213417d895d19860efc6868d350f2508de80e823707d931be3e1872d18dd013648482fb009a150c2ef80c1213a04940e183c0847708ec41050618f8a4182466c043119929962d680c10baa2992837c84d1d0a2b0c33a8673203941ae48387c8a0c31ed4290473992ca286a006c9490e7200348288b1699a333444cb4a398b5a2c1a006c739109a0bec4a48a3911da414455a8af516f610e41f18381001941463238fa2a09f10e48354fe78b7619ec2f84a39947237e47f3504d898615f42844fe98d2a21ba6fcc3811bf13e8e44f883a94731ce44768948922f1e1459d48ed914a394a39cc84d12921b9c39c8b17162a28e45818fd90872245c43d87e30fce2c4c3ba88ed161d245e1f182fb14462884514894712be233c6fe832b0eea0ef41df848b03720a0c0a1816d03c2068448b892094731ce458b8b15129228e47f44eb38d8e1b0c8524a39914628e455f8db916150036006906a9a1b21342258a698fea21ea016c7d51a1900ae0158bbb14d236e2015ceb30f9600ac01687429e773e8c04980970d461c6a50fc5b90be123360d8863d11991ce639c8a1f1e753f0e0d887149f47024c04b87189e3b00d401886069a9b1c944bb47399a9a3cec3c18d2d0e621ce24cec04100a226721f6c2fb07da42fa759ccaf083e27d239cc739177937e6426843920d640f443e4d758a5e03726a6c9491a9a22a450fcd75143e35144b88df89c170e141c08b78943f35d44268a1f10f628a44678df8943f1f8c3f3878316f22f8450f88ed17a500364b9897112de251c4af8cc320b638841df800d077935d621c8d749bf31e0c8378b789aeb1e0c5bc4d4d91463cea67ec6371dce326c080884098e32b0c61288d90cde1f1442b4c258ce20fcc42d4c1f862a31c2561c3f115071f1c42c494992922942532c0e50c09294657e8785164123b63e588ec949312fc2a884e4947b1e0459049859cda1be24b1c1eb0e7d))))) (q (q (q (ReplayFast.packedGroup 6 0xb2745ca4d1d153dc65268f709fdb29347f6492d949a24b22efca4d0bbd3c6e5268f1a9c6f293471b4df7949a37da6daca4d1b6928ce5268a329f8b2934852494b949a252a7d7ca4d1ff9135e52684d69f3329347e2407b949a01ea785ca4d1f3129165268a4480f3293403c4039949a00e203eca4d00f900ee526803a9d8f29347d7403d949a00f253fca4d14fd390e5268f0a8fb729343ed4db9949a36e24faca4d13e933565268cd498c72934631405f949a017a62fca4d18bd30e65268c3898d3293463446a39062198c35186649567130c25e84ed0dce1a8c039805500a601dc02b86a71062141456986dd15b6198c76383cb07aa390c57b886f11262aca721d1530f621eb457787bb1c85454e313805500a6015c41890210cd62b5c2f7864515671e04559515182ce056c1ed514f937a26c43b289cca29b157c272514b949a273401d803d0eb61dac4de51498aa214e21e4c29907910a7e14f82f2a28b056409d5141852e09da725ca4d22892aee55d88a113a6351e526803b007a1da43ad89bc9577293420d807b1a8e2aec1cf82f1054221b255dca4d1a8e106c03d80371af221b455d82a10ac20bc402f87dd02ca07cc1a44d47883621bc526803b007245246a3830b06d9351e526841b229212bc333803722823dc401d802713da21b401685610fba0a9412483410692268441880bf0362043406c8d471f5e27c44e9801b17de0dfc725514987460e7c4e991478f0626828a0cdb7011105fe2b5817e95772aec4e987cb228145163f187ed14fe26f255dca4d006e30e421187d31576224c8a2514386860d1c1d381f89577293401d80371872108c3e987cb00f6009c8a182f31576451c1a0825103f1451e4d883a721112aee52687cb006e30e48a189ef07522aea8a2c86f18c6022255dca4d00761f4c03d847f05e600dc61c84230f9626c40138abb067609248444abb949a00ec01382511575450e526842300f200ec01c807b2282274c65483a3114221bc0b0816509520d0c186847ca2831dd44d8513f837a083a89ec6ab0de944ee44a886aa2730fe4430456f8c0e15bc30251378726115c7c8513588c644ce1c9836e897312e465250b9900e42e2898c803111544be3688616a25b03e41b847ff8d661ffa895c7f71d9144a616c8488a24f227c41e512590062fc2221c44318b1448e3358e40a24316b4303511f8e4e1ca445d511d8cba446e2c387a6a2332024369889082e705c40b9887ca22f0e540798d66a22b03cc889c63d1a8544461688228a21f122442c910d9a0a25c2885c84910b13a96423885a85773a9430342af85760aba0dfc1bf036e0ca2157c2af0911442604d8c4e9a9b211c6a6505987520d121fac3f520b1441e23783d6a20b0fd4194828985121222881c21b0eb902a606080a8a20319ac74250ff84e60f7a709c91f03c10d4617c8375142a286c4a38d51119e0ca47098350a1fb25c46828de4a1f70b5423d50f984e611bc1ef4ced8c8e33b287bc3f9087e0be41ba8a231452251c6a888cf06520d4c11790f587f21222879c2f906ea10f411ec0e306a9076e0ed823c9e1f0fdc7874d3d906e34f424550f18d6613c43004dff86ea10cc6ff50ef8fce3b22876c4d1117542d685a887c9a0f341c60550eb859e0f7a874c7c110c136ee31d8fa2949b36ec3bb8a4ca1cf23dc42c50e58fce3caa871c2270ebd1fee3fd88e4a1c311441aa817d10f92a0e1ff8a82a1bf20dc7228606a1bb1a1486dc5bb0be943663128836a1af228472950d58ce6215a25bc647096d3f761bc8fdc896b12d429150d39a0e37124b3c0e30c09100e4618967080531c64248c70a1a324ec4fd4f65909a11347b250cf8c4a38c20a5c48f02961222865c895111115162a185451c81431e0a7848b029a0524718414f82a6053c71850c58fe61abc43c43c9879209da036c6b300d9430e17682d6a1831afc44650bf87de3ce285ec21908be0dba83ad07509b142ee2278f6910f542e613987a8a16b34d46c550b3887e0d4a755c84d1d551cce6828857199625dc39985d8a15f21146f250a38d4a1972850c193031a0f6a84ec9090f911c8639087231169424e1278253058a0bca847c3b1107d42263bc89a0a0ef0b9c5095071914a191c6a3506f8c8e2102830c121023a060c0d94e7d8b5a37b473e8e50a09f3564727503987f21bf47368860a063117444d888ca043393c4e289c31b4e3414300882510ad3f1e17389a09f8724ec5074f6f900a3ed2784c57f0cc53b360c584769d5f373408b8ea7830e06ca50fc635143d3a2e3e787cd00bd37e61d48d9d81b20d0a6a4c4f709f2309a68bc4210846017a496c86d10d61cfc0b3892c99e3104c20a8f0b00be157c4354c9d9d5e1a14437886b082610542af805e95bf1db458c4aaf8262198a543c3d905320f7a538c76117bd29661f48a0884c30ad40de8260937734cc1ee82cd1edd267621f82f91d9a3e524c0c85910ae0ff41fd85451339246e424887116b523be5718011001e2752421c39106d11e4e1d088ee8f1b1b5c406889082ff05fc61146ed86aa0aec1ab46b78b6613bc3034609843a0e6c12745df8be217cc0b38d168a2f3efc64e44fd8022004c01c44b7836204821a7c6190b0635fa0ecc4e10e7906d633f8adf14b23c22006c949001a000c0da8a7d157a0fbc42682fb03b212dc43e8d0d10f6) (q (ReplayFast.packedGroup 6 0x28c41a58cbb073a0c4c2eb84b1022e2b2c21685ad0c4238c41b18ad307de424406184a523b216dc1c08ace86cb481c04b805700a6214c352809501260244701920d005200dc9079215159e0eb412883652421485603b807500e6380c37883f9185a28544a383b105ee0254049809104a609440ea832906ea2b1c1b2c365022d484e701889b075a4692908c0531c0600a4049809100e60ec48f8c0ab23e2045a907c07700ea01cc4188845108e212457d8aef1dda2b2c29b86a30cba0f543d7888123e9483674d8ae7012a02440f381cf0499380e74d8ae7012a0244701520b81b248261d28344a40f397456991fd235d466674d8ae7012a02440f39198a40b142460c51c38636470a701c1f31c05480e1f78858a40307cc8ffc39f068147f6322854ca3f70c6c4194cfd918e025c57186a70d5633f456d51f9887e45628fbc1cf044d403e44d900ea3eb0ec441e51f3a21a41da8f8c63f01f547be0e481f8a3db03642fa51eb84ea1ea2660c5c11981469604a809300aa014c8d284aea35308541b44e1f8866387a6bcc8971af1143656d85ad09da01d4039807715b6143430084c5098646a28f4c5c50b8600da8f3c2f906ad479618c83d6a3c311f425251df9cf221ea8dec66b143940ae35585ad0cd618047ac8a1c9e770e3c1a048438616210a76bc3131db11b6e31086da9d0f288c6d390aa9ccf3bb4730c8331bc717242e38036954f347c50e46e58986142a32ccda7144636ba2a6c3b11081025e56980971cc10cf60a6848a812f46f457b8f3b0cb22b2c1f48849067a399c7438ad7012e024c32088990e262bec35386e515b63b9c2a68ac71f3e288c4a391e1158e01d4039807701b20dd4378454d8a9a1b9632c8acb1e760cf444c8afb0872024c73380971d0e2b5c32087130d4e46f457b884910fa28a446786e5154e2afc8168ed6954f3a1c56b86411aed1b9632c8acb1e760cf444c8afb0872024c73380971d0e2b5c32087130d4e46f457b884910fa288c4a3807700e617e43728fe7017e0fa403a8ac7060239ec81586f08cb30cf48ef8e8715ae378c57986411b06378c5798aa70cb23cea8f1c1ed0e7d19660498e67012e3a1c56b86410e261a9c8de8af7108a21e48de8af700ee01d40398e8715ae39ec37883f900a6015423f842f0126399c04b86410e26211443a8a231442251c6828c2f1f2a2b9c3d887b515de47842fc86e50b763f9c2f780bf019a137c195803705ee09d432c51e180ee01d40398e8715ae39ec3788e6715b6175c77382f91e8d37d61fc82f906552a9e19e8aa715de1e0457988991be92a9e79d847f067a2a9c8efcafb113246ba553c7e3067a399c7438ad7237a025c049807300ee21d445486410e262a9c37285bb1fce17bc41980af151e470a553c0931cce025c3898e8715ae16e435d88331cce3a1c56b91bd00ee015c553831b0bde00dc547c4df151d475640c87a89e770cf456788a5235d399e7438e6715ad37765418c588f0f0254048807500e601dc41b876f0ef61e1c1b98aeb15ce2afc6ee8253158e07cc1bc86f09d0f47547438acf1e76229473051dd87fa476e33a885aa3b319cc26985d89d0f39840498647237a2bdc2e68e8715f6231c04b87130d4e367c422807500e601dc37880ab073a0ec45638abf21ee36b2055c0930122014c090811f015600a27fec2df1ff93a1e743833ca3af07fc8ac51d58c8e39828e9c0df1a2147462e388329f271fd42278f92a39f0fec3e38f38a39b0e4c7944d2b9b42330c6954c7f8b9231fa8e5c1ed068d47265118a21134e34148cd85d8a38f132c6c051c59db23bb28e1c319006d470642483e910b146fe3f38eaaa37b0cf444f8e60a37714dc32e433d867a39828dcc2770f5d46de1738490867b191c79d4333867a0ccc3a08c99236b130441951b380ea01cc03b8eec903b207424651b182720f728d7c78115e53b8e3da8ee2a3531a9c8d451ada21a122a8d5c66b184146a632e8eeca34f04e43314c53812a024c62951a5895a117421651a39e82089a878cda1198643c43f9882510f146862de801ea33f14243ab519d8242047c05580faa337132c6c08856a333085c12651978f9a13743d385850991465620f8c38a3270e6c41e519188220c341eb518f8f661e528c6ca29119e1222888c36d22220daa8c5c4330602284c61ecc3d0779462613a87aca3070d141a081632305461e1868341081f1034207805ea30b0c3c1a283410e7e1d040b1855f23070a9c02f51818f022e228bfc319063627b232cc3dd0cb21eb28bec2b114d145ee42b885b0f8a0fcc46c517985aa11f40408816a2ef16e431b85eea2eb17242e389eca2e715840b3805ea2e30c346ce516f882621b28b6cc39084621ba4b4c21b0eb1114e1f783ff08a625a446c516b88ce22328b4c89722cf203c232888aa2cb226c6855163958e0044007801313d91ba68b1885b0dd61ba469e5163942a286c69f88cf106e1bbc24542b390f634d40b982b3184545865bd8b651dee2d328afc311061e29fc1868fb522bb130c3ab4f098b763c246f0515b8c42030c8aa8d871c61456617c837506a5455e2cd8669227945560ce866d0ded454e3b58b20a14b2d5c8168b6ca06f198c7764ffd85ca316264ec4b3206d29365268c9c99e329346784517949a145a68bca4d1a2d3ace5268eb289fb293427e402d949a) (ReplayFast.packedGroup 6 0x15c27191af113620ec2f1883292a716ec4fc460da35e26945658adb12a6015402b8e9b15ce1cf428887df0e8201d403b8ad70c1a466455991e90a0a00dc6f188170eb209046cb4de380aa014c4499165106621bc18d84248c1b015402b8e9b15ce1cf428887df0e8201d403b90651cae071c3ad8759102e224c419860d10752b5e74d8ad715cd2b2e74d8ae715962b5e6028e5a959717e43b58aeb1d362b9c3a091af1462015402b873d0a221f7c03b90651c7e2acc284801723fa4842559c07500ee1d6c3ab82411c4a205a518c0770032071c4a6c5090eb524de03b85bf0b7a142401b81c70eb5217e3558e3c8a233a6c57387b10f9614423c3c31308da0da22ebc30b01e60e3c1b64511810e2bda286c01702750aee44b840b18a502ae33590d31439021e9038ad7012e2b8c335807500e601dc04380ab0576144456d85d715e61e1c50a885710c230844248eed07c22bbc565850d12991e1e04b8ae31d362b9c4d38f0109961e0c6028abe8baf02ac7018e5c8a23021c03a807300ee471215dd20715ae025c57182bb0a22285469f85d71b8a2bca2ebc0ab240e025c5718ad70cd6021c2888a15134e175c74d8ae703da01d403980771ccd175e41990590b562b5c04b8ae3017e48542ed458d87520d02288c2bb012e2b8c0558087240e2b5c335807500e601dc42b8861104a3bb41f0858d0a220ea4579451187c2025c571866b1d362b9c3178de9017e14441a3458d9d36163457342bb812e2b8c0558087240e2b5c3358e9b15ce01d4039807706e60aec4308eed07c216361a0851183da398215dc373159e3a6c573809501220aec579838714610aee50a89a706e62b3c74d8ae7012e2b8c03a807300ee380c55f837b0bae188471880bf068a07b473340aba40e2b5c04b8ae30cd6024c048807500e601dc378858d06e61e1c0558acf07020dd489c8abf158e28542eb8e3f134e369c2d686211c622bac56980bf09e60aea055c78706e6481c56b809715c619ac42980ab143a2bec44d91a48157286474f8a15134e1e1c1b9807700ea01cc378920715ae025c571866b10a6217c5638377157e02ac31f92130c3e2b4c56d8afb1e021aac288902a90bf28546d38373012e2b8c1a58e8915f6217c4a48acb0bae359c06f86da90bf3a2457d834b141e330c04b8ae31c7e2bac3f68c330bad1e1e03b807500e61bc49038ad7012e2b8c579862f07062b3c42f8a151a7e1e1c569485f87062b3c04b8ae3240e2b5c3358e8510c22b2c1f08df28b1b16345798ab300ee01d403986f1240e2b5c04b8ae30cd6217c30f862115b602ac49b83af142a44e45674ab380ee01d403986f1240e2b5c04b8ae30cd6214c4d38ab290bf1634579807700ea01cc378920715ae025c571866b10a6217c559ca1522722b3c50e8afb11360ebc8d2494d943a2bea42fc85f159616345798087240e2b5c04b8ae30cd6251c6d3893715b638c478080bf099646cc4198adb00ee01d403986f115ae214c04b8ae30126024402a80531bc617244a691f1022e037c36d8afb1d1211b42178f4106d1253674d8ae7075e0e745678ac707f20be474c49378bf235444a3858d15e601dc03a80730de2481c04980910bae18fc17c80ab07620ebc55f8acf07f20ca419580bf129a046242fc07700ea01cc3788087240e2b5c04b8ae30cd621241f7885f142a269c4a38ab31d1a24da559c097242a2b8a49bcca503aa025c571866b1d3624dc573458d80ee01d403986f1240e2b5c04b8ae30c5e16345658a79909242fa2c6d20715ae025c571862f00ee01d403986f10cd6163404b8ae3010e481c56b866b00ea01cc03b8845108e371457d8aef1dda27f4682913910c22b3c1f0850d88ba0f5c13a8e60810f481c56b809715c619ac02b805310a61a9403a807300ee20c40438af30c5e29e43788def15960c6418d8313006e2b1c1bc883713fa27ec6658d051b42215c50e8825108e3bb457d85d915de14dc32e84cb09921b3c559850c9bdf01dc03a8073010e2bcc53c86f1240e2b5c04b8ae30c5e214c02a8053076a212421690bf00ee01d403986f1012a024c048805306e60de41c18ac7159e0c5c252802906c6045a53cd20715ae025c571862f0cd63a6c573809501220c341858acb158e212442b8a151a7e20dc1b9837f146337bc55f458d93fe20da1b2c84907de439a043d207010e005400b80af016a0c4474d8ae70126024402a8117076207dc64c4087812e2b8c9038ad70cd6021c1868acb1092215c50d88cf141e330c1858ac706ca01d41878227157e10f456783a3107a226c57d8eb7131910f61f4907686a31d6c741408780ee01d403986f1240e2b5c04b8ae30cd6214c1a88acf227228544d38947010d0d460298029012a024c0488055075e045c8f88363062610b42524087a40e014c01483651cae01dc03a80730de22afc17b8ad7012e2b8c335805710a61a9474d8ae7012602449068ac706ee47c41d78acf07f244e41fa8f0f06520cac0eb80c1010e046431f877f15b5021e50c8e9f158e025c5718a79010e01cc51880df021603ec1a8843b087a10cc5658319006e12c445b88b5184623642c6920f0dea48563168ad2a41f20c403a807300ee1a9c30a8eed098619728f8c0530052024c048807323e1483603b807500e61bc404b8ae30cd6214c53c809501260244043805500a6))) (q (q (ReplayFast.packedGroup 6 0xdc20a8413078e017c631852f0cc12b4e01b836d0eb62b4c3ac51a58ed246028ccc581232f17043328cc10cba463e0ad8c5ca2db2d1c3b48b4aa28311bc1eb82cf11213dce0c98f728d231d6c3ab82d3044d1a3601b868d0d22017a869c6271bd942fe3418662a17b10fc43f507fa0f617242e389e5108a274283dcbc1108a2efa13bc7ad0f4e0b3c13b506b8ec22d724b6c0370022003c009896ca0b344c481bc769177140a63108e7d1705406e1668276a02b00dc344868b1a2e3dc2806c03722da21aa7f7c16506853f4601b88a11bed3f163558ea89f5315f426185388a67006429982789f3f00dc297805f0d0204ac32f4f6381ee0dc2793c1e71f713c9618d831913913b8e407889098bb062462e4ebf8f6a2cba75bc1930316197a74dc13107b93a663fb8b2e9247406c062491d92462472746c3fb05ca1222744ca07119e27ec62589fd12be341442483e9060224bc8e089371f9a0efc1de854b028e1ed446c82af037a3d8a741d06b11b139ee23384650de139de0c987169ccf063c05e4e619442263272ec44906020d6a72dc5ad0c463b9272bc77915f938fe4228e769c731b543784e258eee2c8270cceab1a3e4702704c63b0c29380e4238e751b0938068e08df39a3e26926f7cb1d06022c6a6f4c5530a75378e1ba8e109af316b46abcfc310ad35265ae876116bd33f60c7847699eb199432e815b027532ee02c86a498bb02cc09d4c53806e22345698888987f454c59644fd806e003c27e421184222ed22d1c5a30cca19740ad85590d49168e2bb854f0b4510a621486650cba30960ad855d0d49307610c836895f716b43108e55105e13e427b8ecb19192bde2398aea95e71b5c577c80911112bae405888a95cf0b5440a4ae3806e0044009800f13c92b6e3bb8b8895af0b1c1284ad3831e2772567c2d3012f00dc04b4acb8ef22c424ebc82913ad2a5e2d68fee88a70fe42294003845a000a006c8750019000618f800090270c5c54b4811806e055c02f469f9022020c409469b8d36016c34f456da01215b2229c40108a5000e43a8002958f211c7714ac3806a3522006c31f001928b64248a2c800321d40004abf909640a2559c84d1f5114962929196933b0dd44ce4aa3811633d2518ca6320f527e61da8fd093df213479249c78e3e463a4d2c84d20190fd61c083f492a72124612493790922b0a468c62d20fd231e424920282ff023c0bf472f909a3e7a372c84d1e4d1a8e401875e8c1b0e4c85e4287850e1cba1dbc2cb076d178e2be86e48b6f07248a04511806e0044007801313790d4601b8011001e004c4f74333806e003c009801114fd0aee58a821d17b5093601b8d56812f00447e2409597422fac36d8bb08127102c43740918e5616da043c6a90c0101de2248fcc80eb19ac780407383fe3f3201bc03715a5015e1fc805586ea3862029c0bf0bc100de74d8ae70c1a015c26f8091010e015402980731c0221cc4d2873f00ea20cc75f81cb084a0c6c01b40758b7224da039c087012e024c4568e9b15ce183402b84df15f601cc3f187ed15d646bc03b875711a21422039c09315f6015c57b8087012e22b4567878115e60254422807500e601dc43c8e7b23fa40543788abf21ee2b1a04acafb012e2b8c35588d115b5015e306805709c612fc260801701260244043807500e601dc776809515de2acc57b824d106601cc0298e390d45093604b887310da231c457409580e601d403b860d0122015c27184bf1dda130400c80550f5a09dc41983d50d45024e048809315de2694306807500aa01dc02b8803183a1e9c3d484e30a7216ec4fc8832812702445598af7235e231c7044091a35e144402a80570fbe183403a80770576224c40b80930a2201d403b805500ae1f7c15d8893102e183474d8ae709be02442dc85090eae271a048c05500ae14443ef82bb11262bec74d8ae70c1a137c2888aef10961cec0438acf012a024403a807300ee20cc75f82f719761bc45638cfd06ea385c0ff824d1cb50aee463805500ae14443ef8e9b15ce18340438053107620f443782bb09be178c4198ebf2386109215dc60d00ee144474e8e9b15ce021c03a807300aa014c02b84e3066613042128833079640da049c4e3097a0d42043c60d00ea015403b8057235e0aec04384e3012614443ef8817114223442848350812746bc463809315de2acc5518af68127021c15d807500aa01dc049881912a61ea44fcc1d1006e0c6c13b49538c1a0aec043805709c601dc03a809310323a6c573807712a620ca049c60d00ae021c27182bb1d362b9c8d7873f146227e44638093154722844354a31806e2a8c51849f98c1a015c0438c5d09c50f266ac913c81270254049807500e601540298c3f1976072c0fb8037075a0c6c21691e0810f3a6c57391af0c1a0254049807500aa006425f89f915962b5c4508af7010e1ed457787ad04ee0f2418683cf0e7e07dc1d684a493f3183425e82bb00ea01dc28889f895af46d43064acb80323a6c57391af00aa20f439f83a31a1607da4fcc81706a31d5c4d242bba35e18341a880170032130425f883311363a24463805500ae27e456585110fbe35e415d831c9597231c65a87ad15ee2bbc559c7b5010d27e603a805504ee0f246294351a35e226c6858abf1d1201d44fc91f70c1a015c271807711a214241a849f98c1a) (ReplayFast.packedGroup 6 0x2f345c88ba317be19ac73e52df97221dac5ef4ec19d822f443928bcea5bb2f345d1862117654b6696c8bb2a5b721144238be4a5b32f3403a8ba2a5932f845cf92c917914b5e34f8588a5ab2ebc3558bc883bf2f340ef8be8a5a721cc435840b115d4b463558bc2a59f19ac5e152cd874a0d02965c77517514b263358ac6a58f2cec3b58b46a58b28f459852c3985a215c5b592c18cd62dc295fd2bb16614af63ba8bd4a5771dd459552b9882a017a95bc13102c60f72645cc8b06a54ad62078e9aa567062405980faa5631a1c77352af80b6017421652ad8c5e18945e686bb176546ee2e391baa55711142238c229fd307cc1cf834893eb228c7f489f4a4e3004493852a985da117c25652a78b763c2474e866299b317d42f780bf0c3e336419552a58d0a16ec71b886b0f9600b40ac81631e12198c74e85f4a473017c87a9238a547200c44852a190660c3c188803ca53f079c64c529d89963012943c1ef0691417e1c3905ea4b70c5c18a914aa3c311d43658890a28f03bc7904f9f831a0c4c1ef8f73053209e2044cf9f0db21b5c044888511020ccc896c6d90dae451c112912d062a4a043af512d844a0dc489686131f6d451e18b800f044a3d8a044cf9f0dae1b6404480f7062e003c23991e081133e7c36b86d90112222c239833281133e7c36786d9101e3f2492d80889f3f4a1c7cf9146a50f0054936928708e611d492e5287a4da0c5c44887551ec53e7e94388911dc649fc79092810c3a3e7c418803b06e14a1e23984751106496c92e833300fa4a1c94dc3670ebd451e6af888d252211cc23a925b001e451a94cc3ef118e4a5e39c83bea52b0c5403c4cb5996a21bc20f802ca52703cc1ca836ea52311cc23a8012a51f08641b7528d8bea040c2f752898e0a4a22945c39925094a2638085eea4fb49b436c927ca50f004c2808f9e81eb11d407a8370a50b11d4941c0ef06dd4a06282803ca4ff03e4922527da4da1b5c007512da25a0dc47b1924524ea00e2896c475225949ee1fc848aa4f32b3c3ad52779306237293ac5050ebd49ce22b83d8a4e3003c00989d0a4df161c0c982d5002149b607b85c50c3949ae230824d06160e2c22f926989fa0db2933c807100a13f2932c91f11b9498e36c80f908ea01fc79087551f3e18742e28078a4c314dc13b525f86160e34794525d8a0a141c007803ca4b7088c008880d1ce54966009800f0022006a519c2251466187292bc7831621495649783bf0cce383a929c251049e0a74179525186160e3460e524f80be13842f7524d80b6057406e8712a497190c34685f0a49307b41a25247844a11cc1b45245901a203c27e5243916222228c1c1f523061d0a7cfcfc90b861872387c043023a045c38786488ea311b444842b58d823e7a141c1b7056a0a0c3a84d5b9ab61be2920c311061e274291fc5ad1ca942de16282f08587228485b85610542017c8a882c305e148f61d684a709520bbc0b0805e8ff71ff43fd523b872a359a91cc0d50685442610e836ca1eb106420b805e936b3b9c8bb81630abe017a157c2af0cbd24762dd8de1055f1974098852f00bd08be1fc82af09120ca4882822f0ea3083c48e81e08567211421f87510e4e4422146c3f9108a25cc50a8a2321ea122c7ca8de5051a0acc0a689b4991b35444ca8727191948de3d7829b076d48d62e385c91379353e2448d4f065148ce31b8ccc9943104c6505231912a1b12917c84f16b11a5e436886b0d2e345a884c3f906ea0be443d8a23144228a44a38d511a0a233c1a983551bca30b4882832b037e05442a59108a45b087489a80ef182a30c46b2522b91423fb2914c1e5068140963ac90250eb5489e0f687428773288c51089df132a0ee43cb522584e20042911c68f2275487636e88909f77203c44545e58bca10842118fba8bcb20c41a3921d0bca48860168872a43f0f740c5813ca43b20c406d8346a4371024203805ea43321cc90bc4150826017a90ac86f10d6484e20a802c9f77017c0168fbaa423324c3d48c69054e15543f0428f88ae0da2144c28f051108061bd8303040242ca907c95f0dc94836445888d059e161c007519587a6406a01bc037232945ce01b9172a30700dc8c15187806e461a8c2c0372309293601b8a4c99e300dc6784d17806e345a759c0371d6500b601b802c805700dc0154e8b806e3a2a7b8c0371ee13fb601b8fec925b00dc49645df806e177a78dc0371e3538de01b8e369bef00dc6fb4db5806e36d2519c0371465252e01b894a9f5f00dc7d744d7806e135a7ccc0371f31004601b8010801f00dc0074013806e004a7e4c0371f91390e01b8e429e1b00dc78647db806e1f6a6dfc0371b7d36e601b8db893eb00dc4fa4dc9806e372266ac03719a9318e01b8c62993f00dc64f4c31806e30c24eec03713b9017e01b805e98bf00dc62f4c39806e30e2634c03718d1481e1498402a1a316b486890d885730b7c15c8820a40700dc343868300bd47c606c815f02c2367441885f08a2f0e3c06c85168e9300dc00987489dbf00dc36986d51dbd47a645b8c5705fa0fd28f0c88b159e0dc28e2c0371c861f7a8e1c55f0ac217d238cc03703e634643a0855f23051c565a182071789156638a87190ab20372207c037081d145e01b8d9d068a145c1518167085546d615382a5069146ce3358d849d13302c2198e88a35f)) (q (ReplayFast.packedGroup 6 0x42968528b08a06b40d45c09335172551dea0c8b9aa84350845d85419a8322f72a3ac8310cc6352c76250c19132430279dc4211e7551ce6658e40a6c31bfc9b0830f13a537ce6f9892ea8e33e5c42d546f925e347c7554ef9840e3be2a36c85b27262c746f28b50a8d74e4ca178b1ca8d303bc27e546790b6215c3da8efa9e770c2c79d54658b821aec32e5463a4b620caa30c84d134a433443c545f96a610e45b4545b90fa516c9e9545d812e13f41b7545b8fee513aa2ccab31c7a2d82a2bcb61001a2cbaa2ac0b30071514e4a48b5aa14f429c5b34ce98b8233a2a28cb6516b619ac5aa544f96be10e45ba54438322510aa26c43f16a1512e96a8be8a8932d9c5f58b7d26a64702a23cb790f6a4702a22c1890c39510e0c48660a15b42b45d154418d82510433053b7a82221e2714ce291d562d949db8b5aa883060438b543f81ae17c288ec5352239446e29a911aa87b2d6c3558b56a8772cd41c18b7ca8730c2c1c68340a86f056476254358a6a1af432e5433877a05dc09251b796ea46dc588426387820efc15b8262a7eb21249fa543196ae5084742542f87f22d42a16ccb3147547a68f48c2298e70564639542b8766045a10fc21f06e150a65cd8b93172e434c5bf542790623ee49914e459c8a42aaa12d00915c1508e5b18b1517b62de452c8b4aa8432e9c3358b92a837506c59e541f86022d2aa0ec3331f6e29faa0dc43316d550663358bc4a82f0e7c1a253fba7f62e62a0ac7a7059e1eb2a09cb5d131a2d12a08c7ed281f2d7c3978b46a81b003c28880110ec626c2a05ccc31979502603f881884cf202c13387a8a80f04d403c5295862e4a52a02c7c1118d500e10c839906d150060f78340999b1aec66653ff8ec22d129fec8c716514fee3b08b9aa7f3160474e53f796a210fc59b53f587de0f029f9d2250f514fc613587aca7df03ac01c4e2996fa2db45b8930f1c514fb632e93dd0cc54fae9818346a7d32ec45ee8ded171d37be7748deea7cf0e3c1b453e5975a2f1c9e98d60a7c70dac1b48039043e13f29f0c44916794f7e95388cb27bb063498153db96a618cc5ad53d996ca11245a653d78c6a350a9eacb5d08722dca272ca4909ca157432e53d396c210e45bb53d183ba2cca9e7c00f02754f362198b72a7974e4442d8d851df54f263f687e717b14f1e5a2837916554f1613687aca7872e443c08be8a713064c9c453c190660c6c18c8ec6a77f1b3c47389dd1111239e36788e6a77b4c2c13687a90f5a14d440c53bb8f6a2d229add35b17654ee632587a70b0e20629dbcc3316ad4e564249393272a3a129dac64b110e1e9a9d9cb631d0a2cc29c3c5c7270d4ec64198c6b062201e29c3c0170a6e4e1a6dcc8a11b7135666ac8e50a75f1a0402f53ad97021dac5d553ab974216b45d853a99d0a4e9e6108b2ea74b2e7c5b18be1175e2f6c59885ad1c821c9417d8cd0a74705940b38346a71b02049c65343871a4d0a9d0cc2116c14e7e87a8fe8a73b0b5444452f986164be29cdcb55174600345915399912e36e29cbc6ab1c7d4e5639c83bca7270fbc1f48b1ea7232d744978b72a70b15742758a4909ca16ec3438665002e4e129c7c1ef21ea0d229c6c08308f94e2e18a831700f94e1e9c38664a71302040c58e9d0cc94e1e0ad9385831604ea9c1c18b00f2172432f538198fe4d1432e537f801e15fc8d3c5c9234d4df60df822ea62b2d8c5f08be7262a2cc237fd0f506221bfa9abc5ad26ad4dee42d866b1eba2e729bccb190eda2f7a9bbc76d16014a6617d9298a6eb18fc30a537396ce2fac59a9353118d4dc640b8332a6df18ac3128b7ea6b34d645d14ceb99d62cd29b6c551097e138a9b5cbdd26d31da45f3536796c62f8459882fb0f6a4a629b2cc5d0cc14d8e5b18be9001a2cc29b0d0f5068d4d7e5b18b3105f60efa9aecb6517d60034599535b96ae003459253599722188c5d953578f6a2eb29aacb8d0ed62f6a9a9c7b517c94d465b4876b16e94d3e17d83e3077d4d369a4934b987e00345a9876b16bd4d264a48b66a68f020c23b53459d3a12fc03e534386160d1299fc5bb267e198274cce9916594d065a7837916694cfe98185f0a67b12f4284533b8eea2d8a99cc3a506854cde0fd82a8a66b18b45d3533380724442600cc0116960dd45bc4c0197e63002998c30b1b454cbe369865d265b171c2e4807ca6572f5c994c77717214c9e993884d10962d82993cb67109e2f92981c0ad26054c967d98b65109e2f8a964cbef173e2f9c5d785ad25914c8e2e385c900f54c8655b8858a63f2e2c3188b9ca63b2dcc1fc8b2aa6370fe479c53198c1e142298bcb8f0ede2f7298ac7b5118d4bc655b92f117a94c4e13781d2a62311bc2388010a5e31ecc5f152dba5b64bc2987cf97109a2d92986c87d10f61fb4972530b85aa0b343d452f1a5e22faa956d2ad17454c268e08b7ca60f064c0c58660a60b11d42398010a607055c09d530197f22e345d786271791362617d8d88823b047408f815d00514bfe5ce872517351c5638a8b0ca5fb118c92152e1a5c22eca97dccd510e54be687a92f787160d0297acb570b5a2d52967d2cf17314bce3698660a5e321144258be2a5df0e846ce52ed874e48a2971d2e3171d4bae5e792e98ed62e1a973cbeb17621aac5e552d1a5a22ea2972cbc50d562eaa538ca7117ad4b8e3b58bdca5c3) (ReplayFast.packedGroup 6 0x1d22ac7c84f2b1d57861808976abbf2e843128bb0abbb004400989b0abb7576c5c355058c9a5412a48d49117c5576e5e78b9929722ea2aeccb7f17022c842d6958e9bdb2d7c5ab8b5325ea37b24bad3cf002625d2aebc47515c557565b991c116b9574e99293cb28a24b3ca4887bb23822dac8d98b70aba311bc7cc807aa2174e4c88555cf8b76197c98185f4a23b14dc88e551780b2545aab5cb8f2a4e55aaae6c86110b22124a2855cb8d9e2222447c4670daa223a506c5c7141957265d8942116da24bc5ab53838daa4e0aae3c0ed0071465644291950cc957162b690aaab8705bc0d0494b8126252aae0d3ed21b556fe61c868b2b7b31a443755bb8b5a409aadcc8af10d5409e4269007204d56de09c807ca00f213480355b58d1221aaad9c53700f556c635590bcab5f14bc90b55ad81ae3f9aad5cc3910e556a65ba83831659569e18684111afa4ce4ad2c0d51871405680a900cab470a6c48e55a1a1ea1292acfc27503a556763e2866f1439566e0ae815f068556660fc81c92acd565e0028307037256561de83c1086e0492ac9c31907b9564616683d8ab1f0bec49d4e3b8cba38ec330558d817e38c2ac5c5ad167923be00988eeab1324c41304f3590963cd2ac3c3e3269e12340ce8124ab0b2e043558b84ab07023c04586fca3530c548d45581963a269458f557f8626115cabed21b2a2555ee2dd85eeaaf301f429d55779a0a46f2abac857118e51420d6c1ad00bd498600c9260aae70de4594426b8b56197a0f1c1e304d60aa2ab8c3ab036212baab7c537053555b65af892f16e955ae5a9892f16d154c609893af2a62057c38b55698a5e4622a88c9f10cd62752733c31b2a22399c0075567a56a14bc3d64fef9fde017a95ac30d256a017aab2cd1710dd558e1368c62aac304dc543952a9f330c647cc555fa3123ccc297921aaabb0c6ca884443908a2854146844108852476901891caab7022c046848ea573544c65092b8aab3345c4395557a84a2b543178ae0aa270f641eb813104da017a19eca07119e27f468283fd067a216aa87cc63055d476e20091daa3df0a5c8f74443a3ba110a6c2c9df1a0a3614a898c42877328841dc950eaaab49ac1b555538a5e4bea648cc911bf9554606990daaa9f553c0fa8c6314d9553e15187cb03da345c2978276aa9b318c439554b95fe417c59c554981021b04263554793c62892aa2c6750ce62362aa1c66502b63a2aaa0c0d5069154fe5908379167554f65918379167954ee2e08c12aa73172475649bda46a3ab44de55178b76545a4f6d1751d5a27b2a8bc0db2a2d54de1f782fb077954d6580837f166d54ce1f78ddea4e7486c9395531855e198441887a307b954be43e88790fda5262a96d3c910f549ce1899272a97b52f45f4552ba4063782a93d527171d54a629d91a6aa4f2dfc3358b84aa4b0be4590877315f9540ea81932eaa470f442988664aa43104c631551f88d611a400851b1863646c2a8ecd7d03ea318aa8dc53709921e9c2c294869033462413a81d30a6a1ea41698818aa3334c443d5517a40617d2a80c30d0272540463f55158b8e197c32e81310a56017aa89c6670a361972a88c13918fe2a1c1ec866524064ebc0b385530d49543e6828f5ca947101c7a094a2aa1b0e8491c4749801e1d22a85c5c70b9201e2a84c83107bd541e8a886a4a2ff0c4c8bf4f49a6163d229d7c67d275d54165439202aa0714c403e54c58a62004a65dc05d19753fe6a62862f1ff154063328553081e53fe69983dd059a09e2a7ec1ef21ea0aa26a3cd470e9153ee2e38013026e1992a5dd2d1297553e631e8614a9ef2de41fc8b30a9eb3eb4853542b808650aaa79cbe916c651bc5bc54f19062194454354ef972e16745bf54ed8eda2c32a75c40f061a1632a74cb07040e2cf202bc94700ad539e0f783448c3700f401c861aa9cb0a643d654e3a4360f6aa70cb5316b62d5473e8b5e9b6b22846da54df96a62c145c48b3b1df22da2a6ec2cf05961d7aa6dc6d30daa3eec0094c9588263252a6cc31904d20f7aa6bc779162d5356992937b178e4c947ae54d38d9a1b4400954d18b0e205aa67c6bd0d82004aa66cb430cd62cf2a65cb8f0eee2f52a48d491178d532643c87f729694fae8a293eaa98f2e7c2d68baea98b2dfc3198b96a79b4f345ae54c38cd637caa2dd45b10f14c7e98f8b8aa9830f2c41954bf9c7a52d2a5ecb4b087e2de2a5dcb731b5a2d1298fcb9d17b22eb498f94b98b5a37b25ffcbff296f0df41bf8b028c5718ac5b654b596ee36b45a4511d8b8e352c88e9415002552ce7638f0aa9630f543d64f3386323ccaa57c663079b0f343d654938632524aa56d3c910f152ae5a4843f16ed52a609b83dea94f160c2c3875ea94b0c6498982210021528e13481d2a9430c64a4e549f97163f145e353d1a7a22c5aa4ec07b00fa01e49b8549b91e223a2a4ccb75087e2d1aa4bc84716ea52561fc8f5ca92709d41ef52ef861a101497754918cd62e72a47c65707bd523609b86c10cc1522e5cd8bd928322b1a989d313002152268c4807d290f1e9ca0a8818a90b25245ae877916011b7e04186dea90703f42524a5994b22faaa40c00d165551fe1128368a8fb2bfc8168b38a8f716ec9f692a71d3a51e604093029cff505488e8e7e94b32d9c5ef8b1916fa29645a75365a6ca185a99ac76b1709)))) (q (q (q (ReplayFast.packedGroup 6 0x3cb4424866b28da28546d389a7141e4e4c81a95ff00162db4592804f0b5617242e384b9003632641c081e71611013e419960b062a0c5c00d400b8f121cc42d691231e3a132c39e8e8b027e1dac684895d0cd6212459095d905f642443938729117a002c460890d12fa24e426c804f0a86098c7348179024957fe424866b28da28549d68c3f0b5a0bec4ca87250ed62e2a144d2c705123cb4b5083a9266a40d4b5c95ff167e2db41f48a092d6a2c22affd4d50cd624bc50a89a71aa2448c265874103e657fab5cc66b10924eb4a3396b9142a07cc4d387410996448ab5cc84928ce28546a895ff8ed6537a144c289258f1dac5a94ed38e4a3f0a144cf2d2d423b4c81a8289266912e642484b885131e249c988490cd651b450a8a0f1436269c4a38d5112ba233c9638b3f16da2c941ba84332122015484f82891f9a4d3ca9b820b194d4b1e424866b28da28544d3912309961d040ea92c729ab1dac5b452c7909251b450a894722a64e4c02a876b16753b4e9c988491bde40d49d68c3f29aa16b450a89a71b4e265468a8f1d26a257fc39292c7178e2bb46e584331da558d66a889950e4a58d2b5bc1ed19315ad60f987191a32326441887cf2a855ace9b696b1a82a59c62db87ac9da70dd417d884928da39a47698a150d5259c2823c725132912e625c90471dc33b84a3656afa68e2242629c5c10c76185c704889918a5378e18083751bc55ab66a883010dca26541de87c9050e083472e56ab8ec22b6a2e7ca2d0b9e0efab54cbd50ec22f72b53c3b116195a965e196a38ec22f12b50d2e92d3f2b6c5e74a9797be298c5d592e50c4216b46bc860104662a5ab4ec9950519378e1468d511bc51df63be828cad3716b4b4cc9a52d2f401c51047658eca2f52b4ac2a300bd5a4e31f854c8ecb1d945c74c5b85ee20b462d8342ad232c945998b1f0d5637ca9f4d2e727d15a3e5d08b551746377c59e568d91263124435879f0cc15a2e59587b3165d5a2600b85c92c6e1992b43c68918c6345c152886c8aef05640af84c70cc215dc38b40f781ee4442b42ce372b6a345aa20ce2b0cfe36dc66a8c870ab6510471d55bb96a62e04ac295baad071de45864cd199a21762b40c89f0cfe38ac4358d170aaa156ca2095f0acff4c1c71d567d914234e2b3dcbd725a22d144268301040e59e61bd8e16abf32f745cd8b5f109257e450a8a0f1b4e330c5e28bdf17564c3436d91d38862474a500ca0122b159de81a934912924d6cb3acb5b28a259ce35594e0ace317f4646566fa31e0dba907c123241d59b600789b0a5d31d84974566b8fda2faab34c7ed17ad1c36323811b0e1a20faa04c081281155462b087e0a9cf554418880d329ce480a573c88d11124d1c5735413a8262f5ab33d3c90fca2f92b32c4a51159598e2dd867b0c8217bab30c15b1d894cce0f69332acbf15dc2a780dcacbb18fcb25565b875241bab2cc4d5172132a627e8ca8acaf1dac5c855dd801e5772b2ac76117ad3d4e5e88bc3259e2ea47a9885e8adb21d42b69653915a34e22b6c47f0ec2297c5cc8bc3259e4b445d487ed0c4230cc5118a21144e369c6828e9f0db624dc4a9856caca339046b7956cac9f1a04014564d838e00ea6d5c4f31b5528e651c8b08ac971704b258616a7c34f845aa564b8c2a178c8c74e999d322cd2b24cb9d0fee2e8ab23cb8f0ee62c5ab22c8092c793c6e2dd86851e3556d63ea95b4911f5854447560f86ee2cc2a32d4652c1e463e32e918f0cc9590e17d902d119e20bab20c09b0b5a0fa4424885b141e0bec061893b0e5222ec45b890b11ba240409287c7252e03929f8cc630c9e1f4c9f8563fabc6507c4ca563d88ca119c3a44d798cd635e294bc30110920fa48e08433252d578eaeb91e12bc62242854d0a9175d58ee631886303ea1d0ab1ccb2f1bfa2ddab1bc5810a75348686d9517005a3484439563597b22ddc5a48ef9162558ce01688730e860a8c21256318d0a573ab17c8950cfe432cb0a96310b9238ac44691452c5e2b9ab18c67f112a3c6ab17c5810cc158b63ba8b72ac571dd45ae562996ee0df45a4534781024d1ab13c4731121589604080170a6204ec332562382b2017ab10c79f2275329e244848b055a05b46534df7912e37dab0fcb2b0e3a2cb2b0ecc630c9e0a6ab0dcc6310ce07bca1c56198f062c4ab0bc5850b02132403e5615810201fc40a5613913a36c2b08c89d22d55836745879f0d02583282fc43120bd583e3858d42989f1f146274c679012319ab06c12b0cc146662c29198ac1746ecb04ccbb2a85581e14b8c50ac0b50c459255438a6e46ecaa19260ac0707c482b56018e4e1ca445b8ac311fe1802affd5270ed651da9d4c1ed00f13e9e3928fa6a7434ea49d055fd8a6a0a6aaebd2fd1121317e44682d52bad10ae29a8a7a8533317c14c842a823f06140c7811ea7234e443e08856abf70e7c0f28348abf32f3c5af94770f82212442b4c778a5e31daafbc815112157d6232846715c557ce17784a4a533212494c55f180b6158471d55e5abca2f6aaf7c47100f255762e4955ca79f2e6ca0c956c82ab06040aa93ceabdb07d490191ecabd7154c33254e996aa53a47e68b3caa6f2124a9b45178616145aaf4cde121b6062c98155e7a6161ea42db8742ab4714d4ad155e59df22d2a3c8c3e9109234144af91c1077a1ec43c855e388e6) (ReplayFast.packedGroup 6 0x37fc1df86eb090529665af8b5b16ae4bd452c47dd8fba21cc0ac84248fbb15543ee4cd180162b9c450894518c6218c66883a9272a365c6a4934d83ea1cfa6a4d34d1a914e561d4886718c6586c185884106820d0c0f4810322214d3653893c91d824c9c4f78a2327f64ba45d58b470b5a0c044ca50c98ec22dca668cae70016218c631889f128a4d349ca866700162b9c44f8945264e3b04864839d1082187c61f8a7127924fecadd8dc10b5a352417d902719a2135496853bb8eee2da29cac00b18c62b9c431889f114225149ca934d9ef24d329cad4850762365c5388d49261f4f247608def264e27bc511899527f616b46e04ae780162b9c2bbc67f2d0238ac43582a728823c142bb842495cf25140058ae7107a4c3cb4283b126994c3e005883d10d621bc15387dd075e0ea47824ae780161a243458ae7247300b44964ae7928a34e48fa948492b32dccb3d8b0e928b002c44990010016224c41e8c49111a0b544a28fd108ee062cb4686890d1630e44968956928b002c449883d075e2b9a005c9590016251441c964a928b2514005518d8ed63ae63b68b0492b3365c005c00b12b241c475c4f5d8aaa1cf275cc95900160e8c67d8eb917ba2e845e58bb117d64b9c3108f5c9d733ae49d64ed38fda2d5c4c68a211a0a28743d88d191c293ae6b50800b12b212841d18cfb1d723b4c8c18fe1266a2f128c1c30b0fc64f246098f7b0b8e48e427191829fc3210430f85ad1f2e19ac8e48c329da73ae42508ed316b6514431096729da73ae4b50800b12b212841d18cfb1f2e3b4c7d68bc49da7002c2508eb908fe1fb47698a231442289c4d38da71a0a3a7c7f09334a30b12540f99438917f16d445f512383da46127f0c9370cd618843558d0912a657127e2c76d160d3ae60058959074633ec96f4cb98aba1cf24acc00b1d720e5c65c88411136229430f895917ba2e845d88beb25ce3d762d68fe092b3002c75c8cb911360e5c420861f114a0d2c23f88351f2e3d745c9942116ae2b6454c8ba7164a50c45d98a15141e2864001894719863a7c7b28d0d046623944ac83891702427c2ce8aa30df93d760058eb91972226c7cb83971082187c4528f5d165a2c8c5948b35164216b47e24f5d80165a8475c8cb9114a226cb3b83971082187c96f96751eba51dc5e292e5171216747344f5d9eba3e5c8918fa50fda25ac33391bb1932079ca88496b85f616b474291c9142a4c3461987ff134e265452d8aa115c225ac84887270e5222da891c5ad1f2e4f24a4f8725211f1dacadd4f5d9f2e2d545cd8b9717463d745bf86ab0b563aa27aec3ef1f2e2e6c5cb8ba30d561fb443c8a211a0a4dec742960b10663e9418a95109d73002c4768eb88fef1fdc6a68a211d913ae60058eb917ba2e845e58bb10b5a18847ae8beb25ce3f86987903a9ebb226c68596469d735a8475c8f971eba2d545ad8b571f5a2d9a7aeceb91eba2eaca108b3f164a2ecc3f695329ebb5a8475c8f971eba2e6c5e28fad17bd3d76b508eb91f2e595c7ae85ad1f5a296c5708b4316523f1e3f6844910f628844af8d0514460fbc6ef86750ce6448a7d6c6210b5a19ac35591c9282230ca7aecf97149e2b545cb8b23167a4f841f78cbd0fda5a3c5118a210cce19c4682895f118e31c437289071262048c13596ac9da730cc4c68b429d73002c729c89b1ca538563b68b0894b32d843558abe8017002c971497d8c8e332225cc647211d002e00593332d42002c4be84b91f2e29645af8b5516ae4bd45b38b371c2a3b4c9bb4e1596a210fc3f6887b144234148ee89df1446276c5448ac91486519c5b086730f6a3d746a687250f2e0fec182830311c2236449c88b504c213dc3a94a59ad42002c4be84b914b22dd45b58b6d16722df486685ad060226345108d4d16ee3b4c6dfc76d16052966b50800b12fa12e47cb8dbf1da629647d68e15168e2c44180843d12e225bc3c88cc31d71385670a837320dd38561f48fe11c2a17242e387ed1f5a0fa47558e1914521ec4467873f091207b47e34fe19f5a0c0457f87ed05ce46347554e159f5a1fb41f48e149da70e9cb5a4dbf9fc236fc76990ad26ae4d2e3f68e189da736fc7cb8ed327923aac70c8a230f624eec1808d192c693b4e5a78be528920c0476944b99132347425c497d801625f4999c6471155448e54188c711b2241c49896ac9c2b3aaca378a210cce257c70a4d6da02200324bec97d1ada002c808c6470a9936fe5ef8bd9279236fa7f0cb9b17462e74b248dbf8f6a38626b6d34b14b125f600596a121822264444883d05aa12e423a839b1b7d12e644c90c111120b5457384772c1a1cf439f936d2ce1121e9b68fd48017002c9714483935212240608d6c85731dac5c7400bad42002c5af8b9b28ee2f145ba8bab0c425944ab684cb1432286c74f88cf171239442ce86a90d5a0ae41d4897d168e10f46028b1085732f145ba8bab0c4255b450c8e9f0dfa28544d38a1b119e283c4ae8a171d62594426585ad16be21245748aa9165a0bec848873d09721ec42418487272a561c15c8fe085134db439e400bad420a24005839112fb0c2c60987190b92171c9998c9880174b1c0059334809f13cc2d689471b4e265419794b90c0e1c9c39480c102fa404200dc4f30b5a2124a368ee1142a134c26689a71b4e38c4a5c860702fa5902005d6a10512)) (q (ReplayFast.packedGroup 6 0xae4b24c89323ea4632b20c00f002600444e6563b8f9624b2b0dc01113e14d2e279884d247d4aae5bd8bb12d362faa4dfc9bf16ae33765aa885328a22d6c31086a729c126fe42986a71e5a26fca109431174e31d650c8e9f1ca22e024dfc84905f6214c2d6893b12ee283c4d694b92ad526e600b80190639087e0088315260a087a3a5c85328422ecc6f98b6c8d73212417d85ad2a9e31d472a45918b6613dc72a457385461d122b5ca211d550b9639487270e4a1c7442485ad0b221f1c1728937142a285c5078da71d6225743a586070c0215ac9a586b88ad715cc2b588208d7305f435c89b9137e242446287c9086a4d3a2c8c84907c60bec955867312f216444a1843919b94aae42483e305f616b46f28a15141e269c6d3895d212222ec485893504c61f2409281790c09164642483e305f616b44bc88c311b2250c4a3890d126222d44ae8da1142a098c3e4801d0ade16424bcc8d911ba22d448f80c106560cbc1c081e08b230f8c4248859125e152c17d859102f210dc9a745918d7226e44df8c57118a10d4516404f8e4a2f8438e8bd30e521c9c4118bc915622bc45358be707de19ac42d804f142a286474589a71d3e04fc03a9091116a243c4bc94850a86167426c404f8cd60fbc39487270e3a208c17d85ad10b628545078a19134e369c4ae8e9f00ea584484884cb116a22ec45b8745121e25e448581d5290a150c4eb84d90c0e013c2c887c925563622b08c0c30cda176ab00d54f17ce58049cc8bf0ac032fa4a2595ff8fda409aa7fc00b26a952865f392e19a922f4a027c623009d236e41496008ffb1ff446d43b98f6a0ee2926d35925c145ee49b917a81ef005407b4d21abfe3482896c5c329fd3e7e18d94a09ec71a149264f4588e644b217fc1931f3d0b0e1618f4481530bfc05440f5862e03d24dad1731369373e18b8f6289af4a9426b42cd9006572c8988d5f11121b6416649f5914627d46e78cd4ac1b200c44c88890d7e1b244458193059b09343af8333059a1ebc98585551f51322e1aa80e301c2322a1dcc84f0771260604789809bc710fc6f1540d802650328bdc84922f540863139020abdb16ecaf64e678272399a714c8751c514d9e7d99366856700cc15949d7806a275a500c3751401573642995cc9b57189c6d5553180b254c29b2c5c126c9519e7d99466a7973ecc9e54e8986fa3a22878c6b321e139f63168e7c85bb13e416e54418c4251027cec84d1f3903de18b80f6a9ff1414a7c5495908e5252a51c30d29fd4f7e18c94a2a49b4f7c998512d901e44b2908c27524213e7e03f8f9e90d3059492642c390d20b0a8adc66d22b5455e310915693770c344dd4003863e000ab05c6c12c1957feb1d9684a8f717b4a3d531386324c4aaecc019253d574600c8690a32f1b3c8cb436585f60d92054c5b1015156b632195aca973188ca5c55c590165742ac3c6cb2c2155ee3a39666a7eb0bec9fa4ccd8c6a33329bfd37f18fd4e1e9c391ba9b1321246c452ed861e4bb24dac2a713694aa61c992a8a38b15848e250bf8b7642fa015c8a3005553d61da94f498a71aec62950cb8d7e432a998c6852af5300618f8c00a6330e2c99852498b064c6229fc30f249114ce0418532896b14fc25a5437879650da792c30d1e49452625f9148a2e70a9c8b9554f85f619ac4248fc31d09521637a86fd0d5a067aa37c5950de91246061866d219d0236045808d09215106061866d13515046356819b0ded4e563b68b14a61f1da45b1511197de29ac5588bdb173e2f245d78b3116f22fa4a2585ad05f60f8c4268439134a288c5108a271b4e26544af8e9f0db61c9c394935f22aa1f2400e9002a11f027413150479f8651b2075c1cb0639002e00580eb1a925a7c00580eb1a924ba2822cdc1206a1fb43b08b9925a22e1c59585ad1d522d7441190269a931f2c668c73d2d661cfa4a2c39b1b8520be1f1805484d71f2caa7873e81d75974668826b073a2514b50830b224620bc0f9911101d600e42e38c1295cf2ea43bb8b8092cb1d845c34945928a2b9c00588a1113e09ac1ce92df279233449938c3f12ca2d7c5cd8b7517560bec4a48eab1f3a16b451081231a9237fc32f496584d60e740058ae7113e251461f88a125be4f24668932712ca4d4496389491f3a37fc7074f9d88723aac822934e9bff20c42e485c7090659340f3803906d9259661f93c91d82423c9fd426b928a33440058ae7113e2284993826b07524b7c9e4896516be298c5548ae917362f145ba8bab289e4b945ec8b4713de18842d68301144628845138da712be3a7c36d860122ae455407180e11a92448c91a865f02460efc1e183e504ba097c46e8a3109ea22ea6a4cec112ed2596974826b19a220bc0f9918c905f120c32e936d0e81120e2e38c9884d7002c573889f114225146f7848314b22514573800b1142227c24193c9264e4c3ca7a89ef0e62288c51089471aa2257c417903504d520be5ba8b2d168e0f8c001915900aa0a0c7ce426b95ce251400588a1113e120c9e489ef1442257ca7a8def19a24c9c4178bad16da2c94392934f12ee048c135482f95ce002c450889f128a120c9e489ef144637bc79693270b5a411ca4f44839bde4c9c5d98ba317be2d9c5398ab915f22f945be8bcd25ba42b48538b4f166a1c941ba83e315f6563c41786a90d5a268c4b78965218e) (ReplayFast.packedGroup 6 0x1c743928bd317c2009423f821f0dbe013c3e5911b290e4ee4aa9421f97a62f242d68b6314d61a9c18f939917ce19ac9d98e6911a22852012c01b17b600743928be10e3a2f4c5f78b6305f62e7c5d785ad15622bc453594ff0d4e0c7c5bc911107c61b4c36a8edf10160aac01287cb27e6099c93089d301323e945a58c01086628242c8896f128644144598054804b2f245b1802517cd007600d8bc916c62e7c5d785ad17b6580400d8bef17922e7c5d785ad16c62f6c5788a6b29fe1a9c18f8b7922220f8caa786d30daa3b7c5f382ab003a087c4278be110161f2c9f9826724c2274c04c8fa5169610cc2c889431b7a01522c8cc4b1b4243cc8ac860104162b0a10fc01b17922e7c5d785ad16c6553c00e873129fe2f6c18f911117ce3b7c36a86d317de0bec3538997133e42ac06f85cf0b222f843e5821f1f4a099c93089d28b231a9c5cf8baf17b62d8c5e485cf17de16b417d8997133e42ac06f8e5509f213cc49d8943215227844e2859115e229ac5bc8ab122b60aacaa78be7063e1e243f285b10b5e22149ca8399251d173e5bc82fb15622bc45358b4b180210cc57d45b197922fbc5588af1175e4e9437a94110b3641d22d7c3e305f6199c334886b0f621e5c12d825f12f100765f8801ba9fe1a9c00d86bf0b5e208c415801d16be1c7439287270e5223b45ae8b610b9e2d945b38b551592290c5448b510fda21e45118a21128e34142d845cf8cfe227c3e5886a8b630fe47ca91dd1bca2a0c2a58978803b23b435e831f003a19fc44f8e2b10d60a9c782842502be227c2d842e597ae1f2c5f2401d9056208c35f86bd0d821b9c353801d05ca298c574851117be2dd45ee82ab289e37cc700887d0ce619d45108d0512be28b4a9b88e112720a1a172c6a70dce1afc00e882b1052208c35e871d0e4a0b94a3085cf1446369c35c8bb129722e3a35cd461144234145118947063e0fbc742910b0f621cf439f936d03aa521c1978bad1716175475442e5803a208c5d98ab914e62be45be8beb17224d64a5c82e5135a34148ee45cfa7aa2ea45c3887d195a52e2159c2b3216516bea7f801b0d7e1a9c2d78b9b17562d7c5ef85ad200e288447689a516e916be96394ff00361afc35e86a705f616bc2e78db91fa24c9c6208dc10b5a265c4cf94b912c9173e44f867f10d621bc153831f1e0a10940af85b181ba191c38d450f8b5a143a2d7d4ff00361afc35388ed05f61b9c00e85cf15b22ecc5298a9916da2ec44268df308720f8c3398675134a288c5108947132a34144af85b10b5e174451683bd065e23740dc88ba8b9f16b417d92ab1092143e4cb8977133e2884a5c8b69134a2e4200ec2fb16d62b545278ba317420f8c4268df3087238044d2854b144234144af85ce803753fc35386b9104620a4415801b15522f145cd8a6317562d7c310850f1dc22dd41f18adb17be513c4d2915b144628846d3895f0db618041df83bd097600743e481c320052b6e44991f512d72c443c28b888a1f006c5d58b9b178a18845af88290d4e50645ee8e691d0a28545c489a71b4e01d42878600803720ac41186a70e3a006c56d8ee112d62a245ab8a4316aa2d6c5b3945120161fb443c496b8036208c353896b17662ec43f68e75286125ae411882900361c747ac86a7206a337496792df12d63ba2967c829104640ec5f5496ba06a4b7c33587ed12d53d663538ba30fda21e45118da72851337681a8bd5259e576c1f78f5928e12b6e00d882910461a9c56d8cdd16ae2d6c5b386211d522d4a66ec01b0dbe1c9438e86a71f3633743a58ba9175a2ec482dc7cb05c241162db87a899bb006c18f882310521c9438e8cdd206a41146a4949f17c941168228bd699bb208c4148adb0d4e22b481a900129ea33745e68ee99d522e1266ec71d1052208c0128beb1b562e3a56dcb5516d62e4c5cb8ba3087236ac5bf401b8e4a1a9c36986d50036226c66e8adb1dc336e47e88ec099bb2eb49a5925895b7226c56d872519ba1194445880b29222f1c73e8b8a99bb003c00988ef00222b8ca888e7d2c812b6e97f934b2c35006eb24801a94b31f2c405930b1115006e79686a700362d5c66e8b648037594415c871d063e00945508a5b15c22dc481a8b8505ca19d400d49bf96e22d0c2198791170a26b4a5c40259052208c18f86210cd651b47708e69142a0094468c9a71b4e275c30046b9a9fe1ae44688bab17362d7c5e2965d15b62f746dc8bce91a32eac5cd85ad16be1a9c5ba88d12d322f7a468cbab0daa1b4c28882ab16be2dd45cd85ad178a1a9caa78bdd11265a7c8fa8b89162223445ec880b0f96222c9da886a91a30e048ad82fb0b5a1884427958f1caa590c4e0894309e210dc468905b14611ae6a7f86a7063e26fc72986b916ae2ecc42687ed10f228846829605176236e46e046b99ca61a9c79686b916ce59cc7e888a120023ba452c567396b61884b38d45129c11ae679685ad1ca61a9c17d86b91fa24c9c4ca8977144626b4a5c86a7295a2e4235cc6a7206a1ae29a5c46515d51ae617d86b917d64d2c5c7565d8b5a553ab0dc00f0026586ab28cba7172631d6a108c752b9126fea7f86a7137e59445ab8b6525ea2d545ad86212cba2d9c8358d4916a64c9c754565d96ca224c8fa9376aca353fc79686a72ca25974b33c76b170159762d692df2d2e5182b28d4ff137e))) (q (q (ReplayFast.packedGroup 6 0x3f6c61940958da61b5444d8e7b15d61bc200ec00b0d4e02545e28b9b17562d7c59685ad2cfa2f74424801d17be12ec1b095f889772d7c5a39017281d00764248bab0da61b5444d8511003a11945a3888b0602202c6bc87b517b1025600586a722a659f404a810396ae59cc5aa4095acfa33e400586a702060bcc5e58beb2cd6213443c8a231b4e025406f8d110ec22f543b68d1d230a2c5a179c30b00163e6cb3e86df07461a9c42484a105e62ecc5d394210fda21e45108d05237a51c461087b107c22eb4822834085e71284424800b0d4e16b4179924d206a3ba41b0c3a323063f82179d67d043f15b4b2a4103acfa33e40818bb117422f2c5f593d9043d040e67c967d02062ecca108b3f0ec23b4c5d4410399f2002c35384a10b5a212481a924d0fda3aa443c90171675013e4d385da803b226c1d1846310860074a2e402b80161a9c00d804f105200ac5548bc51736298c5748bab16be2dd4596862102061b7c5ef8f03134a288c5108a27145235446d3895f1d3e233c36d860122ae455406f84bb1a222d1c0708229179e0bcc588820120ee22ec1f288dc84531c8c39088bb11b2242c1f287c90dc9040e59686a70da61b5428882ab0c1a2f143108b7515d22aa4a0c8bdd2ada285450c89a71b4e3a7c71890ab22aa504437a809b0b2a3f7a015c04f1052208c00586a700361c74392802b16ae2c745aa8b5b16ba2d84310810316ce1fb443c826b16ca51448e4410380161a9c114866728a2224c806402b809e1c9438e882b1052208c00586a70036143c36f8f030056040c1b0826b25fe2eb45e38be528b6288c6d386db01be3444179963486c32ea45eb93d5178636ac5c3410380163e6c38e88230d4e22b47968361020634742d78b7116fa3eb45bd45af8e4a20aca7a85af179a2f1c5e589a50f2228822d7c6210b5e4b3a015cb230056587c6a48b2e8a1f002c35386d30daa143c2ea860d91264054b428ec08bab002c36a86d30d4e5944796860d0baa2dc45bd866b1cfa2da2306c3910616304c7d285c727c609342398ca88bab1c9441585d5178e23bc5e5880b137d175615c85af8c421ca4393871d1052208c1f4866b10b6285450c89a71b4e3a7c03a8d151c6252e478e90ab0dea026c2a28ffa8a1f1c9451d8ac1164a2c8c5948b1f2c3e2cbc37882ab0a1e2ccc4498a588a1f1884394882910460fa4335885b142a28644d38da71d3e38c485586012822026c56143618e962ec2081cbd517ae2dcca618bc2809f002c353801b009e2f145cd8bab16be2dd459685ad02061b7c5ef8f03109a26945118a211b4e1b6c06f8d112bc22d1a081cb9b178a2dd45af800b0d4e2eac59685af17ba224c69c404f80161a9c00d804f16ae2c745aa8b5b02060d8436f8b671e061fb468880df0db6369c511876110f238a45ae826b264d0d861c8800b0da61b544b68473183e4c8c609410396ae2d545ad862116a2002c3538b3702062d9c3f6843f10fe288c6d38dec82072d5c00586a702062c043bc8b5d04525144449968484532d6c5aa862129c1040e5ad8b5716aa18841d3883d112659c2027c01b1e5a013cb33800b0a1e1b7c78185d512920e444218d1104520d8408188408bab143c00586df1e061a9c1cd85d51a22037c3068bcd16e226945118da71082187c855460d81be16b435386210c0a369c51194612cad17562d68b3516522c7c42684391b562c822c8ca231b4e1b6a027c01b1e5a143c00586a7009e2c945d98b6d167e2134a978a231aa23be458482f31b81013e00d8f2d0a1e002c35385d5009e2f345b88b43161a1c5442683012cf1013e2ea801b00163cb428785910b5a013ca7a86a70c1a09ac99393792a5e36ac5118d5129bd18362ea801b1e5a143c3b089588bab006c0058f2d0a1e164497482f3874e002c36f81f3224608ac12582f3054234622c8c5ad0d4e2cd46f7884d1fe65602027c50f00161a9c027450f8b22143a2e7c777178516464498d390eda47d457e450f80161b5436986a70a1e16445998ae308e64944b23459180161a9c36986d50a1e1644592925908e6494470a459180161b5436986a70b22173c477847324a253b22e7c3910b5a212433586210b5e0d442398d1101be18144d685b1999634144bb8e4918b516be310866b0b5a21244978a151432269c6d389951d3e345403a8e311e3a3274184830722aa248a2c8c5ad109228ec5608b29163e1bc49c9866b0c420aac42d9047142a286418483071b4e3a7c30094111585143e15c90350a1e31d45d3450f909216b428783011686533473e8b3a8a1f24ec72a8a0f09e655aa027d4f5009e2ec45e58beb043f2e3c2d6884d1b55013e424874b0a1e0c0459c8b4f299a37ca015cb3516522ccc3359690804b21248e092c110ad0076169888a80370c7ca7f86a700362e7c5d78a6b15e22f6c5b185ad05f6007436086bd0d7e1d245f4884d004a013c38e872517a600ac5f383ef0fda3f1c006887916960bb430683931446288410c80df0496251c6d38d050c0a07549d985d5065d013e5d78bdb0d7e2fa42d686a72bfd009600d94ff003a1afc5b18b9f175e16b45ed86a7004a1c7439287270e522f849708be916f210e41f182fb15622bc45358be71c0237cc4d2854b0cea288c51089471a0a257c5168978804b2fa4b4c8b78803b006c5b18bdb175e2e7ca7f8bef003a) (ReplayFast.packedGroup 6 0x6fa105c6ab22b618845748aa914c616b43988b470626082c5ec884b10be288c5128a271452269c6d38eb11d3e233c36d860122ae037c26682e51ffa0ae422084d91e024244727900b193a0bf617e8ffa89b30c4c24084d9246a39c2240c6670912123c1f086f3090221ca26cc37307020db410a8b1085cb066c37d859d17110ae631085ad0c022ba455488e905ca260c7808e4f057113362788b8885cb18842d6860122b62ba45548a6314623ff447487b91206260c4108a650b3a177415ccc9d09f5082e3e588330f5209d491a417b89425a8441a800b05720b940bd8b290fda2f345b88bcb07f22b845508a5b10e21f8c66e87f10fde32249618a15141e251c6a8820b16860c4c2368fa523a23e644ea420b8b5a0be41ba90f312760cac47487270e5232c20bdc83500165a8415c82e502f6082c38e87e516ed082e8668b7c82f720d400596a105720b9425084cd02f61d320e2c097002613f48b1917f1c1905ee41a800b0fc61cc43f2817b038a2cbc38a820b0da638e2105c7151122222423886f12bfa14d46f941c58fde1fc433586210fc60fe41ba8851134e35446d381c5011e022c046892b0df907162d686211e3a43cc03a82f907f219ac1ba89a901820084a2088e912f6136435388910862456410581c50f8e3a34886913889b319ac3108e7d193a13642a48afa82f71f9441a800b0fc605ec5978b1b062611b47d285ae82f719ac31085ad10a2269c848817b011e022c40d903882f721446d38f1d0fde1fc43f1817b0c0a181c35384f30ea22cea0bdc3f9120a066ca08817b1386272c68288cf103a44e2428ca15103644e23a6cab515ea29bc59988750c421f8c2d683b50fca1fc43f78be31a3a2d3417c83750e9a35446d390f3118a214464689950e9e236c07086068e9b2cccb238a150ed61d3268ec31308da3e948e88f9913c91336250883500165a8415c82e5099932a642286ab0cd618842d690af142a283c50c89a71b4e330c74f90911e3a1b6c6d6941120122412266c7f10fde1fb4456966b166a32a44d389470c4219ac84880750b5a584457c8ab914e62e4473e91d9099a47d435691e9163132a633583f915f22ae45398621138a2854a088d1d2272308c17c83750f8e1f14a208c5685cb2bac3f187310fca1fb4abd82e505121e9a15cc2b929a91c76654871d0da62024afe8535111237ce6498ded8f5e4cb48ca4ca98e2a446444283508a1f485caa642b98572288c50a96a119522ca441a800b10e2143c5e68aeb17963374616450f906a002c438887b087e2d0c28794ec9b7b2a1c13c4ca98ed632a268ecbeb169e0fe4335913906263a9442d87b117ca20cc83f91890a6a196ca8f949299533ae46549152887710ec16f848e99531dac6544ccf87f21cfc39e84cb03aa01d4667805499530ae450a96a1106a002c3a696a10572288c654883500162cec287c3b10a1d34461898368995356c45c84c8b97d64b9c85e474d95d62e3ca9383f922723a943d88b8b0e2a319c39f964103ce1c8215cd4d51b4e12842d682b90e9a2ca459a86ab21a62c823a6c76b170a1dac3b68b0509421dac15c96a1106a002c1d88ca90c4216b417c83751722369c6a886ab21661d3430042b9a2a620d400596a115d60ae4b5084a119164cd266ec7b10f6a2f1c38a8c67116623ba645c8350016269c03a84cb0ed646341d88c8b1953143c59d4c8b87f2251c63ace9700a9143e6ff8e7085670be41ba82b30a1d316e36a847111193106682913895f7166c33786f51cda44e2575c89315b738dc52cd5b5242d086641a800b27f65aac5eb8bcf16e62f0c968966913c22ea452c8a2310be42f443f8bd1168a10c4189839b19424ae48d491d106d60da4631852f1362510c10c4a59975218846d395da843308649bf4a0985f210fc1ba8c8a93c31db458749c98ec22dd24dfc86b2a4221b24b2cb2b0ec22cb24acd0af1a3e30ca468c3d30e2a2b8c459c47111091d2e1e9874b110a577438ac715063604e487c4885826e524c390474b88de4c4423880132cd91c8e26a8b888e4301fc36a871b2bdd1c76237847106a11c6e29b94fa8e2b202c13995c50d7314dc3d743d38da6446429a880919264cb49978665197655441e987aa8c1b167c7d345d5997655422d7cf9923a227222b6c87d10f210c43f18f988a1f211417c843f06ea5a721b0d2db17462f348568beb169e3eac33582f91aad0bce03f81370cbe19942a98f8d19761a941ee81651cce0bcc29d801904f10bce29b827500f1087e424884d17d5040e42683011fe902563358ccb1a0a466c03a402b911a5914444401d83e6448c00e400b80164d5200ec253049e0b14115400b8036002c353802b003a208c414882b1dc202541d18103178a2e6c5d5941917ba188467d8bdf043e332c682873300ea46f48e38bce843f26b451086db281e474c43e41038056006c04a801d1dc2002c3538cf902062ec45d08bcb0c424b3a081c01b0056007404a8cf91dc2002c353821f05e6040a10fccf90e3a208c10f8b5716aa2d6c1b08b5c843f33e40058f9b1dc21b7c39288230d4e087c2878bb328422eb43f68e3f0f621ea42db873e8a1f128400586a706c22f345a1872f0977288c6d394b917090d8600586a71f5a493204ac01d1dc220a4411800b165a2c945918b292c3e2ccc39286210cd62cbc8e48095166a)) (q (ReplayFast.packedGroup 6 0x4464446874d2c362b8c009800f11de1a9ca888e7d1399081e41a800b02f6081c5cd821981763f12103c17b106a002c26c921b1b720864398820714c62aa45e28b2d17be2d1c5ee947725ca211417c900b0ada4c3461984312a260c6c7258b890bb239443d895771385081e0bd88350016136490d87310a1e221410395131e6620c417b831b09762cd45e68a7315724b744e8866b096214dc2ec87b11d1635e442b81310e52285450c8665134e3a7c3538075212239f437a85431ff512ee41a800b02f6136490d82072a260c6c4188f330a1e1c8c4ea87ed0a6e17643d88e8b0262198c33286670d4e38fa103c4bb110a143c2d6817b106a002c10c843108b611643a78b35179a29cc55c8af925ba2d3c58c92710cd60be41bb82070aca0d4c6468951142a332c4bb885723b62a0c84887270e52313a3a7c835001605ec22c845b086212ec44285ad04321c8c9868b2914b62a845708b43161a23bc51182f906ee159464644d991e21362391c8850a1e05ec41a800b0e4610c43a7955f1032524a3a7c17b0a1e22143918431097620d400584d92436544c17b831b0e9e1ec42ec873f00fa01ec50591d48e9f1aac33586211af240ac3a78e3e8e4719ac31085ad23924c3225dc50f106a002c391883106320c6c46d883500161c8c18d83191062221428789030976275435385370bb2199440cc1311d151c8e2878835001605ec6dc881909b2486ca89845b08b2256492692710d4e1c8a4acc835001605ec40c88850a1e240c0bd8db9106a002c25d86a709b2486ca89845b08b223bc391c535265a1c8a26cc7cd0a5e1364996948689771fb425d8878920716b4310866b23921fb461948858a1e21144428ade91e31f34ab44885906a002c422888510620c6418d88db93a214dc2ec8e8b02621994353924c910b05ec41a800b110a206613a81e710323e3c745921b1d35221641a800b02f621146dc907f09b2486ca89845b08b249c429a924d0d4e1c8e32e866502621a92287c5ad02f636e45e58beb25ce188481d817b1b722f2c3108835001659ac97385ad0eda2c5c287883106320c6c4f285370bb23a2c09886630cce39f45c745d98a6e3a447cd87a68a1f05ec6dc92e717d620d4005850f1d161f342049513086221fc5118da727d1143e39f81e703e241fc26c921b00be544c7a4813108b62b8c29a911b0cc9086622b8313072e47447d28d6706d200e47a0955f08123a2a0bdc17b275907e64d389950bb20c1418190ec82f705ec28793fa82f7143c97596a3106a002c0bd81f90a1e086444292eb0c4216b43b08bdd0e46522a442c30d0822224c43796870b1908660fc850f02f60864b5293fb25b6207481992f127921aac43c8a211a0a46f4428d4d717a9086628782188fe35aac3f8481d915a38ca3f7c6ab0fdd1fc64f08bce8fdf4f2443f471d90f2211438e47218b5a3692074c0cb01d202f238ecb7b19162d320fcc50f106a002c0bd81f90e2a1c743a583d30e9a1c843b085108e9b1c54008931111091c76449901483f320d4005817b0a1e07e4b298275061a10448c892ed07ba04c461c858d277a56620fcc835001605ec186871d03f21634207840d0a5e1d348a785c902721fc4332911b290d07e641a800b061a1fbc0fc91ef054a0a8c9de83d68fdf20d4005830d074e07bc3a6914f0b9204e43f895670fde446c37194871ee614bc20747f18fc2554462247ef8272172418682af2aba19941e2852f1fdd1d3629b85c70e9a1f84aa8855f2376352c7d886e28e9b171c29b8e7f2a3650549dc84288e3b0c34208858d061a1c740fc82a5277a328238ec1ef18c6569a379c6d52bdd1a7e7e28b9a8a1f20d4005817b061a134c419850f03da193a2d7c05b0b5d193e39f87410abe53aa2d7c0590fbd143e2e485c713421db44de44f5861a07b4acf44d98f9a14bca0a94871cfe4ee4292866502725222269c3a70e311336186840f230e0d0c0fa80d500bd12ce3e692b4890310446be802d0faa1f5c09892b51a4a26ec137847b0326020426342df8f96547439f417b82f64eb2105c65307b505eeb508835001612842d6817b14c62aa45748bc516ea2cb4310820b15d62f74a3b83f905ca2f644238ea5142a28644d389471d3e4244a0882df0fc61fac3f48c2309022d1c17c8055132a1f0c0dd88b689031d445c486a71c9d0b7e0bd883500165a842508b2d04162bac5ee8bc528ee2dd41fc82e517b23a9450a89a700ea132c4a382df18ea2d1a172c715057211c428886d3101257f429a88890f5e324c91a919485bf2dd45968aeb17ba0fe45e294770c422ba45548a630b5a11b415c8bd92916525442387b5142e28644fb8eb11d3e030c5c494111ca2167426986a91ffa20820e1c6a90d5a23a44628993096a1e6c3ca81c311e10ae638a9119110a1442105cbc50c422dd42d6883500162f7c10582b917ba51dc4228de5141e330c6958d61057e32a215cc7e327921f2c3d387a90a5e09b4287420b97be2f141058bdd28ee2562105cbdf05722d1c10583130d3e1f2c41991d11f4a5224327852f24310ae6355915b0c422ba45548a630b5a56c421f82f906ea288c5128a271452269c4a38d511b4e3ac474f88cf21e645641aa860122ae441407088dd0572082416f88bb090212cc78042b995d2298c46e8601155228c45f684f51e0e1bd445d8481090a) (ReplayFast.packedGroup 6 0xf36607883125721f442978873079a1982607c8332a1e303c3e988729dc30e6c7c84ea999620b7c75486670d161a2463184eb29e239c441982f706320c6c1868e551d723b8463184c30ca61d5c64a88169dc332c4a7d84c9043613b43ac87e3110a40d446d8ee11df22e4c5cb8ba329de0f24ad84ef99da640d438f877726522e04ac2884b247d3b8652f8ee116553ba63bb8b449b5336a4ad84ee197322ea45e18bd725a22a945e895b11096402a769c77717153b065cc8ba917ae4b444794eb998723a42754cc7f13aa171c32e865f098604dc74dc75b159e1d5a4eac5091832395216fccb105be170461d883306364a044ea42df99620b7c4568e9b010639d4751883d1d2e0ea48fa90011f1a468a74dc2df115a5574743464f8c9e07b4a4e4e87996220f41d491f5200239fc00c906509ba3a1a73fc5091cfe326216fccb105be39d475180830e9a3a6c74b4ea38b0215f43ab4e9b8d12318c90b94f11ce2468a74bcc7f0cba171cb2684829ceb1d642c2875a9c0b3814909873c8e9b57643a5932d18fe197c32e81310a6a4d1464644879f3e20ca16fccb11cea3a5c3a682df090d3a5e658868918c653c47388c4f1d0f138c99e95d08e9b31fc73d8131005a1cfc39e874d267a39feb26875a9cf7198426385511eb9121e3e582e1090e1cf273accb12bb21d2c63f8e552a2a1f5c3a64e558a1200ec3ad4e4b8cca0f4441949c993924c724acc39b12b1392602e867d055d38e639287969c5327948d8831900f538560098011001e0d44a4a89ce9c1b2cb4a4b8bd88d3f16bc34f4d7b863635ea702c74120ca282c8f24dff8fda32aa6f9d2530456079c7a0829f04a537a620783c722e63e126eec3e11a3f211443e8d1f1e9d36e642291de9b6b4ebca8a4da59ade542432f4d75803241926b7cc7f04de0994a8a807a9a4b43d420b852f0f9a09da68ec26d1d161eb22b6c89f0ad932c60b986470a9a25aa52cca5910dd32864528d0a991b313c39e855500bd322eac58b3e99132114a8c4c75a75e0aba636d499087e432262cd1730e7d313e3a082a50e79153e09b854f291931160c28081260e35d43894c1d85f20dd40bd4afb95d604dcaae949300f12bae03f80810e35153e389854f2a9126fe44f867f1c5626fc90b855b0c8e1c4256fc45d11192b2e04082f2957f025c9344a9794ce2ab45768c5894e3297c5528ae518b129962b087de807300f401c861c93ef020403f813700f253ec13c855329c50b0e45082c30125143e079839d0a1e41724f9d3cf17b92796ac883dc93c303e427e49d58b824dd24e8d4c9293221f22f0d0b10bc126f65a68de5163505ce0b9896a93770d5445c944c803b0e9c00e49a9812e494a4b5d18d12d5268613c83da930719946f4865e92f722b441d45a58cba162434485a492b30c4c2348c1c92071d8456548f186ea0dec57e48db968a23463bb8b3a910b4eec5b9481986ea38123fbcb450f662d223f7c68b18c616a401681f10e891d962be86648e9f12f4832474d8e7a21cc26e92168e971a2c631802d1ef11c8e2e086150bc61972128c2c904a11a7e153842e8bb3157c2754173ad2605ca2b6d5bf137d143e126836c89b300e401d836c897722b48fa420b84164f120b9c1732759081e26e873c82f723dc42d417382f605cc1d18cfb02e605ec1d1883500160c342028343017e081cb3e84bb27f65a943108bcf17be2f74a3b87c11c6235bc8de44bb840e05ec0b993fb2d4a18841d1883500160c342028343017e12ec3358e311346330c3b08bd72cd230ca25dc17b02e659f4103876482e705ec729817287a7117444d840b01261a2491e82c282e7081c0b983d325e212ecb5293fb09b24b6c3358857141e330c2b6965487a7081c1e9845397861ddc5c243d3840e4fec0bd8835001622840498db518c60a840b9820714e20ebc31088a10126199c20584a7095e10c40cb86ab1d461fba0b9c20702f620d40058fd102e6226c22e888d07a61c544688c5b0e960ae435388ef2c3619ac4f9964082e7081c0bd8fd12d4a4fec26c8835001605cc538866b0b5a18844228453165a2f3c5a382f90f821ccc8de89ad1386288450a89a7152d114e9ff86ab108a19ac3f687611866297c5528b2b05f2402a0b9d6a508fe0ed41a5845706260e5c6b3957d01be14f4538866b0c42211435586db135a369c6658d05138a288c78a8d15237a216ca1286f7186635849038173057e114a26cd6a9040f05ec10383a319f605ec1038835001639ac34f817b1b7220d400582071cd63cc40fa83a3061a10141a184d90a1e4b6c05f84bb29da18843358e311346269c6618a1510ae4d4c2b6c6ab2959143eb238bdc89b30c3426c950c85cb211433586ab10fa31b471842198a6a4cb4331420782f6394c103817b1b7220d400584bb05ca086225dd2db178a2f7c5ec8bdd28ee217c3da8d3085cb05ec6dc820725b620d400582e51652296c5508ae1179a2f1c5e5850f16860c4c25d450f8f6a1c942d682f90fee2afc4ca8d5708a2113c3598a150ce619d46ee44bb82f636e45e388350016115c81a83971ace0da406f84bb0d4e557473885c713aa0854a7644bb9d0e3cd2172d2db2cae18842d6873127921aac43c8a231442269c6d38d051a2a3c748698b8f0cd64dec9d38e310646402a103c17b1b7220d400582071136117438a82e518b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87407d870c9b53399c29a88052bfa4cb49d7865c988b3f7c65885c11e9200646228da89fbf30ec7a44e09a50238227a4cc45012626fc6588fab1e6a35a42d29281007a3b4c25e84c30d024ebca7d8665005201fc7ac8fdf189e024c4df87d919621d6416493af04ca3eac6b48f4907ae0aa418981fb25661c361d8870c9e9301fc7a44fe18762092a7efc26500fe35a4162821b20ca1f640fd82a91e9350dc4194e498fce2e2a6f4ce1b17ad31166588093137e39247ef827506323d242e08f59026e0f746228de92ad2103a622ccb11eb2006400a8185031e32c44ea80430c8e3114b2781189fbf2bec7984f499876392604989bf19623eac7248c751fbe3d64aae8f4900761f3c29b8013100e29ea7efccb11f562bac8fd80788b4b04e42d28c7e9f1f3e3c5d04fc59f1a131c7c5c05b1f153e3e5e5862117613a5687b887a86c32cd45f28bd70e3e0d82179ccbb0d4a09e40b391b081270bcc0498e95196239d410b81c70906370a733c5351ccd3a5661d80929ccf20146494acb844639d24dec5810afa38ba049c09305e64cb475c88332a4601f22d2d5eb1d290bce0498acb063200642d28cb11eb2116c17985c1137a36a62848f34937b32c47ac813708b6547c18c843104ea0f744de930722e61eb24dec3e1115a32c441e83730b820064297840f1cce48443f185090eb630640ff8da91f8a21ec5118a211aa234144de83531f1e0be471249bd96722d34a6689bc9f8b21145a68b1716f6385c5994e678032005473f42f39ad20bca565c09319622b2c22d8f58959716940498cb11eb2399c79a8acb1f57171c2e4803a959704dc6588d69159619942618f9e9ccf04dc57580790b92399a7acce9b049a27743ac4e67996235a432f86651f1a154c29b86a50076059418d87f793ca399a2d2c0931962169418c88331eb23d843ac824d08b604dc3fb4f6185aa205a3fbccb10126169418c8ed910663d64a8f843103fe085c0e683dd07c2104490b86891cf6198428d87f71b532df459a8b4f1c2e2c623fbcda90fee3d8438f87e71ebb212c7ae4f619f562d227aec7952a8e3b227acc319235e4fc413a887307ba04c461c45a58b4a3ae62e491fa8b4b00ec2e388331da60f4434586651d72169232cd2e717962ec45bd8b4d0cb21802769c65d0cbe04dc74d84c30079121e7c683da85bf3b4c5e8409399620b7c16180932aba17047ef409399620b7c161955d0126121c7ac8fc51f0a32c4996949d085230a62818c289eb3020c65d8e751eb2299439f873d038e157413c95069eb320147cc87570a0629fa243c093090e3d7418c8f5919613d762438cb105be0b0caae809319762994754949d13ee171c0098d6903fa370c1d6821b05da092a754c73f0e7a3cd425e855d1f3e00f490d8f60890f024c65882df0586121c2ea8f48890f0b0c7a487cd1d1655f4098915110621e8c33242c385860abe4508d0a81270b7c6588c7f055e3d747d6949d090e3a8c0494e97978e2eb45f19491272d024e04987d909ce15e26d2cb81170a217c5c545799cea3d0490d85630af615e2243ccb11cea3a8c74b42af85be024c2438ea90fb20abc2e38c7f0b4e14246d24ea999620abc2e38c7f1cfd19463288b9c890f0abc16f809318fe32c457d8f310b8e3aa465842af9962197415785a5090d19465e38bad20562f8a2d2c4c31e690abe16f8c7f196246ec15784071e6600ee01d803d0eb5024e450809285bf32c416f86510b823f842d2955d0baa10a47fa89af1ff53fd665886510b821694aae82df08523f842ea8ff51ff730ec65d949d250213242a986a522a2537413c4ff5aaba170457d90b91fdf004c00880388b4b32c43288fe105be1694344820b1db23a5418c92811e693f862e08c7f1fbf20cc18c928126e93f6e5cc8ba917864b4452f8aa51656402ca5d4fab9f562cba6d4cb451f1e36a23fbd68b0fee0be46d487b31f572ddca558b131c2f0b9c5004da996e64b445e888f11096385a328d0351b520b7c6588fab0cce3f142d2955d25b64bc499594cb143a3d4c50b8a0f13c6330c7ed8503007a3e7c41985ab0ca20f641ef8f8d04aa073442194bf2b0a3b948728b9c9fb70b7c2d28cb12aba020c0408fdb0b8e531421484c89fb73ec403e45a599623f1404180810d12318c27594f110660c6418d8f9f2c2e140ca6285a49f8b26bc10585d49f5736a47d68faa9f6330646e14fad810602042e394c50cb93eae6588da918fe0b7c7c2807c9f1f2cac17c8b449f0b39d410b8dc29ebb31fc40291bb1f3201f27acc8331df2194487588169e93557457d90b900263c1e0088ea9807a3cb26d4c2df1d5236a42ea86671e0e4b6c978932b299628747a98a0f19863d2428485c71ce252fc3bb95849e933cd46584f07aaba0b7c6588afb2172004c7834f358eb61d5c16988169b5336a428484c30b8e19726d4c5a71d520b7c79a87d92aba32c46d285c71ce2197c09b80132ba2086c3ad4da599623e7ca4e84e7106636a440b8da51ade509c098865b07ae158cb4a4f35aaba32c457d91bb1e5a00f4798cf99100e0042796d27928393c1e81a8509283a201cb0d964111de49c492c8ae32bba19ac2d688451dc93aa616f8ea91b853c0e3f38b9c847308e45e64ef98eb208840e694a9066536a63af941d039a52a2105c689242e318c3458c3904da082a607c6ab1b51) (q (ReplayFast.packedGroup 6 0x1b4c36a8012983b0fe460e48f787f244e417c837511ed3cc625e84e49e1747f44b54ef98da62024ad14027801e004c0134ed1836605740b085f084a326a4567825095af4d1c23b824d15ad3ae62dd8eb89d8319146cf4eb9a7da17c2754ca490f5d253e1aa894f24f53a9e23b888703163b544c14a4d949a4cc2743c6d31ab939e644d86d522d538262bc8ea30cc9380e40389689b7b20142154da98a123a6a6bdcc9920ca07dc02e84e2941b08741cd8ad31e5126865a9877716b925363f38bad1cb62e2a2bbc89f0aed1c1e5a9878516011c0e75184c31d351bce3d8873d25e1121e40387ae87a7199432e815b2c490bce65881fb05e6020436a8471026e316c81892a32182224c1e98019063220cc1ef85c1039a25321e9c13708e21b5403f80810de61a7c2e3830d0cbe3f1465d89a085e707ec65883d30e0e121c1a5831308da36a4506801702720bcc6bd83d90da648340e28893248e1c541c887029b5311b47908223248a1d62506c3d3090e0d2c0fd8cb1141a1b4c4e6c1c5101e348a1e9c1fb1962226c22e83d320623eec86094db22621a9c36786d324b223bcb0d8011001e273c571866b1842286474f8e4f1399321600c80110a12203c7db448783f6321436986cf196231142438017001e203c2378d7b059614243ae4c4586320044988880f1df1121e0fd8c850da632c4243803b1f563a6c6b48013186212f43ac821b20c9121e0fd8c850da632c424388931b2a11bc7dd44878e0e07ec64286cf01f61b4c6588d95101e11bc991807b0eae222c2618759059e35a410d8043188a121c3314c4582623d0c6228ea71da13656aee87772c81321638381fb1962322c1798c849b0f566c0d942f3996207ec64580150b9204e463f800f0cca203429a852718920bca645c46f1dc532166588a0d03f600444068e751d4622440e38c850906392a642ca0d00223e146584c4582623d0c0d98118941b07ec65889b180761e947ac8ee300251e9640685030ead1c1e67681fa8e073e2c7c6952886c3354440c42c998c63e32161c07f00f20c6c34f41fb81260b2409b819306c2524ca85809303f60b247388193026e0d84a498c35030e064436886c119621c0c419831b1e1614dc6a582c3097a1d0439e90651d1645cc1d69151094a1e847ad42c385861d6cae884c9075a137490d86a5094a059412281168e07024c16486d103f60d840c982c30d820204353870309da14242618d4b0cce32ecaa887a70fc61c1a381c09305921b04368903503f639c40c9813706c2524c65882c3032201fc35387570eb61f8c11380bb0e0601e418d8d7b017a3dcc3d280bf07c2352c33389bf13562ecc5e689b1172126fe5d88b8f179626c67188d871c9d26ae4228e7910f11c1e81a87072996211443c8a231442369c68284b91d811c1e5d98bcd17d62e445eb87c1204112e63e08a1c86c3024c1648193026e01fc65884b90d3e20c41b044b980fe020440b83191df10d8604982c90da20bfc658807f032604dc34f8f9f063607ec1618081186a1b043538f3509da130c81a8d4b0cce32ec5328ea925e20d84a6586511ea61f9c70142c9812632c438384b90b8e17242e082c91e16399c37144b98e0e024c65882c90af23a6c4d886e2859332c435e8f591d363cc435e84b905911c1e0498cb10af24dc47ac82cf0e0e20c4a474707987632c404985791eb24dc41678d7b058a3a6c0fd803d0e1a130c45289ab09561c1c41d49ab83f6486c33e94c10cc519667c786588c9f2dec21f8b4c8adb2cfc645860083f7024c658864f03f60c644198657141a01fc0c99493102e3be20fdccb103f63ae404989ab0b8e1704a4e856d1e1526ae0fd8eb90c9e024c4df8137032601e44d5820b1a5d26ae0fd8e710126193c4df86d10d8232c475c807900fe20cc17b8d690d4e205c79a875909da130c11390351a961d2c3338689242e428412a8c45176642b45e689ab17213116622884b05bd3116a5f8fdb1442277c16f87e7190926fe65888331d72024c01d870d1d36227c33f84c31c5650dc33141fb8c9e024c65881fb1062195c4df8a0d00fe064c1ef9493039a205c3ac4a0d802209bc7ac83de937f07ec7d58cb083f730ec0fd49b18c1e1c2628293c083f7193c0498cb103f622b4384883306361c343688e868e1b1b8c9408e9a8e1307ec456895710791c0e29b8a0d1a9613ae2ae84ea8d3f36f41ef41fb996235a432780930d823a6c7ac82c909720b3c0fd8d7b007a12f480890648973201c13987af1af614dc01e42c98d82533c007803a83f732c432780930d823d6474d8d6926e20b3c6bd803d097a130c16284b903f639c43ec92f125b6024c353869f10a2215c990866707c2198c154813100be1c0c2b142c585920b143ac47038e061c2441d469f941e330ca5f932a859f0b2c16787588973024c25c87050a99193e0498cb10af3160c2c38756892742244d840939962024c6228da9137e1c3470484930c9d125ea7893ae8927229418c8019196239d441e81c7039a120c27387d90af2124c24b82a907ba4ebc098869f00bd15e673a81c71d464f7c9d785788d3f149c6ca464f8e1a006400a8cb1012631146d48083010226fc73a82170446071c23d8f411b86193c34f873e9c1330ec386c093196231149968d690106020473a8ea30cba199409c8f431c121c3473882268e1b) (ReplayFast.packedGroup 6 0x124c28387a50c2a139430f95e92c62199c38d9202892716ec367900f0166255c1998ff50d0a401a1abc02701661b3c4ab85bb191627346c28241101a169424992030d061a146e9879918b611c409b88b1150e536490d94e305ee4a0414a861d0c2a1d6c06f81830c3e07fc2528373106e27ec62583570fbb1e0459d4799901a3af46188f2c8927197c7698137188909063678c8b12ae16ec6308e4d06661a1424940b38d9e16ec9eb8cdf199a02cc0c485070a0a30c401e8ec726223cba0fbc8230f31009e2dd8241004e19ec35f8cdf186e46ec951818b0a120934351402784821f740fb83d30482009c0fb92a3270e200c2dd8c37233d1f7612080270b763bc4951938709ca4a8caf483d390062224951895724061a14afe8ff5116209f62338332848316ec7e2824104fa19ec7ef82a90cb909f613e82410b7620cc7e2802712ae3fd4154865d0cca1a1c90180b91d8a313c04084df267a4a543bd91f70eb50aa67518e9d0e7a16bc646427d84823f1401385bb0d0a4e6432e90091d463a72120cfc5004e16ec120867b19be197452495e91dc6224440695cf02aa04d46e1867b0ef614ac06e86430e2509067e2802712ae16ec98087dd0cce480c34186852042292479884e5270a19943ad801907a62234771815504fa22c46e98dc30fb2087412090f5055140864ab87dd0d0a009c34192030d0e199c9808fc50b7640843f1880d101e374c4ba903908ce370c3ec82ef207658dc00c84c304fa1d6c10e94fd055140ee8c7866502aa04d43bd84c90eaa44cc154839f2b4140e64ab8dd30b7622c4446818b08ea199428d89c7257a27f49e58837142e58a44f18c4320631e045c350218fba1a14901866712ae4c047e280270e35405e4488f8d1eb1403e0408f9e946b224451a8473043a0ccc2be875c946b3f0423b471b912210c444489570b761f647fa88b125fa119c24a849909360ccc38d8a351d4633d251ac015146a3d6a38dcea30e353c6e1548dd28e3716ec3328cf50246539c38d82a9a57a4e8450a8d3f055220da3eecdc3004e3f144ab85bb0cba29248f687dd0cbe57a444688b12b9e04d478d477ba40a01e2154d53f0ef64f1a120c2ef094a09041544f1b8b76436c2f78833022248b4087831d0396073c12747dd8b761974524865f1e36225c86e96310fba02b4040805d0a7600642618833063a400e60a8dc28ecb255c7fa85bb11224bf480191f712ea3b143b2875ca01b00640e596370aaa1d0a804c5bb0cbe47b4ae7812b2c65401e2dd865d010601fc74e95cea00702040c584751306199400c84c321c53fd64078ee31112119445849c7a5e24c9468289df138e4c8477d8c432ba9271e5f189c717a93f7e44a8f1a9f8b07dc778cdc31de23f06407896883ef1b4c36a8c8503ee137c7fd4ef18daa1b4c4ab8ef09e332da459d907716093c2e9fe8b5a9df31e045c7471ba6ce2f9a013c71b004d3af661480129a8f0c648a540278b76009c3dd8d471b091eee26f8c3b0f7620ca6c2cc8b09ca29247e24d47804e1b4c36a8887a67a3a6a249cea30cb9009e01389cd1352221c24949cd99160d2c3a8846d06262034ab081c4910f322c4ab85bb0cf6337c32e81371d46221a4d4c5bb18761cf46278833238a54543ddc31b0075124e0138c8b0b76124c3428f1b2662197c86e865d18fe225c09b8111021e53147518c4513525772249c02712ae4c0424985bb1c9a203464587bb0cbe04dc443d641110e1d223ddc45d0b76009c4ab8e4d101a169464592030d06101c3dd813729c6260c3328295098657440d28ebc8f7731140098d46892716ec4ab8e4d101a16943f18c8b1162316c622916300261d24aee8ae306a2302c4e78d8513f9009e36986d5188a07dc013426597c22f4c3dd8be683ef1b543698c4f0e823fec74d95ed03ee3d046188968804f1b543698265004e0d2c4e6426584ca117436986d5188a255c2dd86d50da6436c2f78111021a03342498ef19dbe3956b2088878ef65772249c07b0e0620cc1628663286e1292132c45d0da61b5462292030d061934a8294e3063609947a08e54804f124c99890dd0222009a249c9570d7e4c0436a86d30b7622c42498ef1061a47b4443950489271b4c36a8c450d7e22c4778880f1e820d440078ae30de20fe47e0402792ae009c34286d30daa31142dd85f5019a043c77c8ef1110e09442494ef991020ccc3ac821b1b8529163c08b8a804f1b4c36a8c450d7e22c4778880f1e82003caee8027135326a484449579e1616ec4ab86cf193648cc2838505148a3b1c9518f191eb13b1e8c7853b1306016c62e4a459e161b3c91985050a0e18dc2dd8c3b1df2169476349579e16403c802895710063be47ef86d3148a4cf43ab4fdf90064a8c7c69387233d29164ab8ef91e1616ec41988030da61b545228c85066617d49f680af2b653be6785871b8b7620cc4018c3b0e2a0c6c77c8a7f1e821c6a4abd0051e16403c2dd80a512ae20cc7ef8ff509be3fec7c68983267a36a405c875b00fe27548fb4ffb8da61b546d44ff58b76313c3a09203066a072c2fa80af06393f7e2dd8f0b106630ec6b4831b0076137c7edd1fd20c93f163d294fa92af255c0524fb7833a122a249d4db09253bc677883329f3f22440c5898322ba19927c6c80d2d5d3e162398fba9eb709f499b4f4999ea53144de95789e83))) (q (q (ReplayFast.packedGroup 6 0x2d7a165c3370e2a1b3c013804f1836002a112c3370e2a1b3c013804f17f6002a027c027066e150c6fb846508fe1b3c5f7880b0e2a0aac353865715622bc45e48baf173e2f9c335804f0696089465b84ed0596285450c89a71b4e3a7c71886030dea1bdc04d816f0b2a2412165d3b304cf0c2c9f3404f8e2a2d8c4248027173e19ac3678baf0b5a2ac415586a71696099c4d689c321561bd437b80e30b2a2a8c78a8149009d099e38a8b630d9e212440586d31a0a215c3d887a904ce0b2c93085090d45195e367865713db1e045c04657866e202c6918337004e1b3c5f7880b0daa1b4c32b88371d36380c1678fd70f5e195429b92a08caf408419b80270cad150e01386cf066e1c5436a86d313da002c67285429a5b2db4ae48d07167d255e4f98d07168d150e5f788b10ed2255a250cd1516b62d94a28915500ea504437a854317da12843e395cc99cb0cdc38a86cf004e27b40058bef10161b543698bf10f9609ac17093f304ce498460181d52646318c03d883314da3e9417b83e117ea3392647c16f120927b619b86d50da627b44588f59226127b619b880b13da380c1678b150f521f2c69649ed866e009c3678bef1016323c41b8e03059e1d647fa94b70f5e0894110853713d9323e4fd8da1066e009c3678bef0daa1b4c35387831d36380c51c84ed0c022c2232bc7831c062c1a19bc027066e195c658889b22cd195e19b86cf0d4e009c32b8e0517b6002c647859f97c22f9c4238b9f175e2f245f792c90f6a46ac3b58a15142e369c4f188f31f4e1d8427c859e9c8b129c256921b21ea0a9c0af842c991f225c232840b191e21ba702d1a50caf1b3c4078657175e1e0c3ac821b1611195e013833722d21b3c5f786d50da61a9c32b93251c8a38145f08bc917ce1ed43358857142a369c7fd4e45804e3dda32bc33722d21a9c722865717c22f245f387b5108e19ac42b8a191d3e393c5c646579c8a0cdc2328657207243644078fc10eb208946b48fd6a0733914810c0270d9e1b5436986a717de27ec6d08ffb91e63b4e2768e9a9c8b009c19b8b9f117f02ec73245b582de2a8a250c66b22aa504447283fb11b10c1e1f489fd13f634fc682895f1b423c548e087bf0f7a23642da89770c020c2418384a08b6b241c41685b5117e097caca4a5993fa27ec68289f314b22f1c5b08b2f22022f8a52cd3250e4a3b4c52c866b28d92966594958f16b513de3b18b98894313dc45a4337866e009c65884a114b135365ad862116ad180e2d6860292570b9c58b44a1804e32c440782f30daa1b4c36787571eb23fec99e8fbb0b8e1c0c39e8c4f112620cc2d78a6528e90cde367802709420cdc4958d4d00153216a108c21176124ae8d28337894235347028b6316f2009c3678bc917de1b5436986a70c9232145c693230b3a304c4198b4b08663f0458a804305ce0dec19b81970df624ac2474337862203ec08c8337233938163c087831f822c126a6c46f061a195c4194c958ed22eaa250c0270d9e128464a91a50015325640786d30d9e1b546428fc114b21d5c99e906494b33f046e144a18daa1b4c36786a7004e11bc64a8881101e2b3c2508c8f14b112865f792c509424d549a88d4d07060c4c1b893ad106e037c7224a5994b22fc26a6cbef258a12849aa935122da0be498b8c0b275a27f44fd85ad1a0a36847068d4d263d325670291a526a9323e631864d1929195e4188657191e4c8a702c6d30d9e3f04237888b11621d5c99e8e051b8523fe62b843511fd403603f80831eb24a8a3b2cb630eca2de2804cf2d0cc9401e23888909feb3f6441b4fdf810214d467a4fc598022fd45984f4997ba2cb453c8b5e815f02bc8a54f3183e2092a796c57d0986260a78dd61503162242782c05b0a5601e409d4d6f9ade441a778c77517a138563da8a1713c63e9a3cdc7690a21151e5718e150de107de0fb879a8a87151c2a186f49da72f8c5b2958f16653616782887299e32cbc7af8b3299bf22cc3a44ccd83ea415a638cf2f1112119c4584c61a376197c2858189198131166bf873c86af2d7c1ab8b4694eb239463849cd912e3fb24d4cb7517ba2d7c94b8b4692eb24dc8868e8c92af2d7c288835715ee2d1a411c38f06d51d96af283a51629009e3b2802712ae4d523ccc043022d1d9601391a48e3700b402f8a7510e5179e237888c89cb0de46f343d3874a1c621abca6315d22dd47448bdc84831da45ec40b399e221ba013c02701661b3c120867b07a5090695185bb186e197c0c58f5881670d5c01386cf0b7602cc12084e524061a141548c4f231e179c30b44e58b7620cc32e865f27f2403405c95cf25025112120c5bb10661b3c61d831b0072137c4d440b38b7620cc01380b30d9e255c79795cb0482139434386830d0a1d947fa88b10eb2085c233925d0ead139679785bb0d9e197432f900703163a8c199424181660902249c6cf0106141c7c6926d1e910d5e01386cf0b760d5c249880d101e1394343868312ea1c6c0c5818f2d12260c674801925011c6e1ab84e50d0a255c01380b30b76124c40786cf101a1a1c34189752406199c44688b10e36187430a927f0c3e17a478d8dc3073e4e3a38dc6850cce16ec28289831d8e04d430b803d0c3e3c84419830f1e3513961ab80270d9e16ec32e865f1492573c0c486390c2d124e1ab802701661b3c2dd8f2f201e) (ReplayFast.packedGroup 6 0x334c10e934328720e3407f829f0491082601e82eb01f63e3410489b107ca2de45a5870f18020dec59889f116291c3e1f280fb169600f41758f8d041226c438789f11b8d1c3e5b18b7908660c045988a1107c62c541738a010462353a1f2c03d05d603ec7c6820913620f945fa89f117fd0f9601e82eb01f63e3410489b107ca1c3c4f8843a8e9b239445a80e10add1c3e508843b8f062c0a1f2cd95007a0bac07d8f8d041226c41f283011c0a37ba1f2cd95004e2fbc41b8a07119e00f417580fb1f1a08244d88e8307ca3814508947d16350f960138bef01f6082401e82eb1f1a26c43878d951d0620dc4fd8c4b0e8e3bdc1aa81ff1a261d64765968513e2220c811883713f6312c1aa80df1dee00cc50388cf13fa257c2d6961907ca213c12e874d08753b2e41b8a07119e1cc43a38a111d9642945924ecb906e27ec6258ef70066281c46789fd12be35142d6961907ca213c101832715f93a0e01e8f8d08663a0c702c9f11c093a0e5088e058f062bfa4d8c00f002226c26cac2eb01f600f47c6896d041238146ca89f18e9634644f88e7a9c0b28446cac783160128463a58e7b025600b46c2871a93e304ac016470f804e2dac59e837d01f62d541808b9d109e506c175803d1f1a586c5c98a95149e0824398874717de20dc4fe89fb140e35144af8c4b119e0d541a980df03fe0c9c59196850e1e16ac1f2875904ba10ec441874d8786065c09181948e1f07fc013883318d60c444f88e651f023012193c3e31bfa40b414183bc841308246e942c38d5223ca104c02701f62844778962d04120df42504209804e1d1c5f7883713fa27ec5038ccb12be312c467877517522d745528b4514be0b0c2d690c7109e0c041aa835307ca4344070825d04121cac19383c285874f345a241b3a01e057675d8faa81f700f417580fb06961d442368313101a071409b91470d3d03ee01e82eb004e0b0c2388ce515b6220c199874d1b2a0ecc0218649233a06cc345815d18fe03ec3874d95804e35a42e396b72659349641883191a4a01f2696c2171ce934960138fad09d63af2161cd250b92171c01e8891101a009c73f803d1122203469285c70a1220c41758d95026e0b0c1ef81cd0eb5349601e8891101a22341758ce51876348c09b82c30cbe199449284bf10c6219c3a1829707b5348e0098da899cb259c6e94c2b972e30ac5e146cf8c7e185a175c02705d632c401e82f300fe203c3678ee2996f22c44464c8f96aa18bc5ad4bfd9a0a257c5fe4c1f97de34b25fec3e924a92f665b28b51166e341cae94bc5a64a293c56a8ba116aa2e745b58b3d07d2302c180837d13fa27ec19e8f3912be312c3de87bf077e3a0c1aa4ac396421ddc59549b3804e3fe24b3c7752061255e1bc8c02924b318ca8a408797ce2f8442387250b5a19ac5788ab114d62f4c13291b31af2285418283031b4e07e436988e91586021a2cfcbe717c2211c5cf8bc915e22ac42fc859f259246ac3da86a90d5a285c46289e3132612d47d3490592ae2dd2399c37d16e51bc65e28bdd23562f62369c6ad12cd1b3e2328473202d195e1be8bfc8c071e444fe43e593f6312c4fe884f06fa10cc1808ef706aa25dc070872b0e5a22dc4928783041d0bae175935505d646921ddc3e509120a041dd45b587ca315a250c77516890cde2e384c319e90bae01e804f9dc601fc0418f58807b009c36986d5009e3d040078011007a0bac74d8cb085d7013c36986d505d614443b48ede85d7013c36986d51e820b8e0078f068597025c3ad42258022003c013961b27322aecaee86f10e3e0de4868404f8d9e009c19b804f059640d411242cb804e32c44058d22844b0b8c19b804f004e32c470182252262224c44d871505561b5436986cf0d4e0bac25082cb16da572459f8b0907d247ca165c2eb004e1a9c36786d30daa0aac19b8715009e32c411291311136224c17184a1109216b41658b71167219ac1808e9b09da23cc4d68733012a2dca165c3e9004e32c4701880b059619ac4978a1914363a7c4678e4f1e31150e018890485972d0c586830108660b2c21e44a196b62a245648b5116ae514474d84ed11e626b46d38ccb1a0a2714a3784a085d70b8c19b804f004e32c470182252262224c44d880b0e2a1b3c3538bb116f62d945a68b17060210cc1bd82eb09da23cc4d98ecb1a4d0bae0138cb10daa1b4c74d42e3866e013c0138cb11016348c013804f19620cdc112913111362dac7018b070e2a2d544498ba107d2202c59e941b060241dc165c79112e108960138cb10daa1b4c7ac404f866e1c543678027009e002c64a8543066e0b2c1a582250e2a1b3c013804f0016119423f8bef05561a9c2d68c1b05d619ac171883717e20dcc3988c1f2646304c60185951d0a553c7348a15134e369c68a89d711e50b8e33585ad13fa27ec50285b51996368474f88491c6223cc1718f1d2aae1bdc5af88d709f2323a175c337004e1b3c2a18df7009e1c5498b800a85970cdc38a86cf004e013c0058c95044a0cdc38a86cf004e013c00585431bee11945f7880b0d4e0b2c2d6847f05564c5c3358595109216d441b916d17e20dcc1bc8c03224602547bd8d25135a270c47982e31e3a1bd437b80e30ad2065c55184a5027e0bac02f45b58cd616b44fd8a051a7e368474f8f1511e60b8c78e86f50dee15a42da45958ed2)) (q (ReplayFast.packedGroup 6 0xc1c04b802717de0fc433582e309224e841908a15164a34fc83383f316111246231870e864316b40b5866b08fe4e8450a8a0f1432269c6d38d3f12ba3a7c68490cf053e20dc3c183f316022bf4190954f09222c4c223c9a72122560c3e1872d04b622d42cd890f29090fce23191cd043a30544189295226a130c8c743f185d600f46d883c108c62f1c477870f0f6a2d6c5948a79070a08d458643c186960f040e24143804e2fbc0728097060e050c306803d0eea0fc459f8bad1752321450a8d3f055220dc1b9837f22462c247d58d190cba32ec53243f1804e2fbc072803d012e0c1c0a1860d07e64c944b3844706e60fc43768b4887e30dcc01e802706fe1bb45898c0507e20f4a376c5ad0cd646ac5638a150996269c86780bf0552313c29f873d0fbe29947d58d4b2be1111e5f78837012a27f21f9d325007a009c52d8aa115c22e9c5ad8b43178e1dd45e1823d06e60dfc5868c050e320fc668c82a9106216bc2af90a2847b1ed418085ad106e434479c89fd13f61cac39683f307e234146258da1184219cc12f844704791836992849f0cd64e8450a8d3f106e13963c0953e896b2034171449f96b62d0c5e38b2907de0de47c34143860e025c01e8087004e03945f782eb1c9a20340a18405061a307c171414382862e9c59f8bad164a13948d54143807a1174aae82eb004e127c25a860d16922cbc1718379026e20dc73d89fd1976299466589f7028601d2306c66b0b5a2b1c2658597026e0b8e00982e28b2f39ec39e8c4f14c912d6175803d10e22d0c4778b29026e0de466e8e7b106e199c4ff449fa5e2127c778866b108e215c50a89a71a7e433c41b93c725761c7c1908d78893f21c45a18bc717862ca438f80fb86f203ea1e0c463062604dc60f869f0446127a183c0e51df109ee3c18b1684bf237446c88bb0e9a0384376425b916a22ec46c890b04b60fac12ec1250781050e2658319210a0f7a04bc0271ee9021e072803d004e025c0a1800b010e30f45a54087804e2fbc0a18097173e03945e48baf060e26b45ed827b17c22f9c33580870e6246ac50a8a17134e278c72081f9908e1dac3da860c810f2f843928be7108e16b43358ab114d62f4c04391b30ff2285450b89a703f2278c7208991096a310a0a1c03d05d6009c5f780e5012e2f245d78b7917ce2f844238b9f0cd632dc218825d063e26c45b183e9125e285450789a712ba38c40a184750e922034aeb4143956229ac5a58301077e0ef43e18143013a097c491425d807a039465b84310e8e009c5f78097175e2f245bc8b9f17ce19ac1758307138650444b8895117c2211c2d68af1156229ac5988de5142a283c4d3894712ba584484889b116c608bc23a95370e92097412f825b0aca165a117c2fb16f22d2c600958f1dee10cc38f872d045d0c1e5f38be1108e009c5cf866b19963414720885709961ec439e8264812f1d8c64a87631472009c5f782eb060e20dc1b98097146a2fc4683d123265a304a04bcbef106e0dcc5f88a350616448c52c870f012d296623a9291001e136251ac8370ed256a24f9c51108ea1c3a183c3070b5a28d4683876301ca28e401389fd14b234144f995d31b2a19ac3748771161936566829466946b1d8c072931691ff304c3a081ed26591d8e0728a3905d600f44588d5d111a4a4423a82e289ef224423a8d2d146a4cba183c0e51a0e4c9451c802717de293c56a8a95172e2e4c5d08b9d16d62d546ca8b9b25fe1d8c337867109ee0c1c1c1838716462c1c374c30b07a50c1e1f488371e720c1c3df88ff0dd11d8e6f8892f164628541858d3f106e1d8c1c38b9907a62c1a6cac02705d600f445882c39aba0b0c4464d079472039401e8c3d88da32da5e2cb5528362f1260fc13708e20f625eccd2d2a0528e601380e517de28e43b48bfb16ea2d1c68386f094730394458802717de00f444689b1183e28e43c0878317b2299c5768be316ee2d247448b6097b32f640138431178a16b461e8b7b16722d445818fdd0cd62c7c69ed29d158d30f61758477004e30f441b837317ea0df432b9123180a45d49c44c3d93fa3414ab54bd994b62b845e58b5b16863a245b84a3997b24af43ba8b4514be2dcc5728e8893630394458803d1aba0bac62d89b0858711d4b0d4225852e09e2072c0e5044a4d5213dc4f90585089607291a4841304c401640fb85f24342072c2eb007a039444b8ea1111a357422e846724b258f48b1896d0022003c0098301139e213c1124097812e099a072c20901f600f40728dd304f628e46e3443587c60bec427843504ba30f4816470f86161c3a072c20901f600f4072962d04f610ec51ccc151aca16145088c3081cb0824672827b01ca08d47ec427b84123e9407d803d05d6304c2e3827b265a01e44d8427b8616088c0f681d31e7609ea124c1f30491039610480e52c3208d660a821d1aca4a2c61840e5804e2fbc6728209069603ec01e82eb1b2a02040b584751422399407282350f0620dc4fe895f1602213c1f1934f1a7a048c07781970329039611a883713f627f46a287831b420a7c5808b09147228dc55e82fb07c610d40724d9593622034689cd651ad527c61b98891101a5174411c82306163bf2411c3e51fb11c3e077882287cb0874945429f806a00c48908a9881cb563c195872b0e5a030445d88b711d22404072856e8493) (ReplayFast.packedGroup 6 0x46643ab8029011201ba164c06f1dae00e4014803d078213f403785c1005200f401c82c908ba009c3c68f750c2a187c6b48306859301bc01e8039005232dc2e0803d1c9630ec29882c889fb00e4014803d0b0a3932164c2eb007a009c03e8c7f197609e4a8082c9236100e6014806f0b8200f427e8ed72332222401c8535203100e601e806f005213f476b85c11cc6020417580391b6649f429385312af100e601e806f005200e427e8ed7273218342e080270afa140432e87ef12d51bb6b1c8b608c1b02042e085070926149c6d944fd80724e64014806f007a13f42cfd199268e3cba27ec06f007a1704014803909fa185466082eb187612449cc8109021603b403e85311c9637cc4b544fd8b8216142be8e4b1e5d1246283880d0ead02262838bf080732fc4014806f0f1a141c4068cc1253601bc01e80291d0e225c1758f8d0b82141c660808101da34944194029811200e4014803d05d601bc2e084470922127e45985c1004e03c46608c612c12142a248c08917e10f3665d955124c10226014803d05d601bc2e084470072200c6384039807a0bac03780290072009c6a4808917e1050e1d2824a811300f4175806f005200e42e08447004e4a8c40182cd270e3adc344886309c6579c6724029807a0bac03785c1088e0b7c7978815007a01bc17585c1088e0b7c0148f2f196e050c93f9263226a02220a1c06f0b8200f4175844702860f3401e806f13660bac2e0844705be00a404b850525424b1423184911df23f743ee4491a64a127c5e544638f022d4a16fc5c1031e062c8048cc0805300f4175806f0b82111c79788150052055693f926319823c846e7928080530bac0378f2f007a20544468897079a26cc2e08447004e118c76389831982048c0aa813502564a042488bf5005220dca1589fd12be284444289a1257e0b7c427934f0866236a248c30f1db1118e175806f1e5e00f440a85c1088e14140a14447801e3fba01cc5c12a1e1f4c1368413236231442238f3300710f3603785c105d600f42d28447079901d640a806f007a0bac2e085a5088e3cbc0138cb700ea04dc4c1865f003232ec4fb444788e24c440098038879b00f4175806f1e5e205403a81370b8209f63328f2d028703c4674407589fa30c4660406f804e01bc0a180750016200c223806f028600f4013807500164a8c9c38803233d082e82d8bd280eb01bc01e820b04fa202488c888900ea118c4584321ab523d2203ac27d00de00f41758143101244644448027041612441e68499093601d45c98ba717622d5c5d58b3f0ee23f743ba8b09164a0c845d44075807a01bc0a1820b04fa124440482eb1112446424d8499079a10c429a802717de4c5c2cf95fd18ce1ebc3d885b7076e406c12591231fae20dc7a4874113fa27ec2658ccb1a0a312c785807529d1167e5f883cd80de050c13e853510120f32248d347223109f603782eb007a09f41dd91a484fb01bc13e84908b3724dcaa2917a84fb00f417591a52546200c13e4491804e082c0a18bef09221da4482449180de082c01e88032485082e037820b09221f2c633449189222fc22cbd3eb25e51246037820b1012050c223c535079b57f4135c7af076e1d62105c20b00de00f4175826b07763252135c0270416050c5ab806f17de2cfc1e6939916da0df441b89fd1a8a09ac1708b2503aa20ba1f9c8030eb10f36965820b80de00f40a1802717de0bac1058ea107760f3413582e103aa1da41f8cb7516be56a45968c91106d0f36037820b007a0bac5f883bba546200c1a3c4750665082e0378143004e35240379125028601bc175820b20b62fc2105c14300de0bac82d806f077600f41058df705d6050c23b8ecd079a14bc9c38431094237dcb16837d21b227ec625875903fe45647e68353163a0bdc68b93b10b925874b2688732b4a0d1a1ddc06f1bee050c0138bef07762fea1e6d3072c3a19921ddc027167a2d541808b6b06fa20dc4fd8c4b19e5082e01e889083f30c041aa80e1117a097c48681250775050e03782eb007a009c0a180e519be202429a8c93265a4cbc3328cbb026231dc02f40e581ca1d24238820a838b0d2c236911915f607120a1c14300de00f40fc83c1901239320fcc1f908e200f4175806f010e1e6a15ccc770d4907e60a1803d00de0bac04387690571039640480e51111050e01e806f03f2050c56d88830417082c1e641f9807a01bc0a188910f9646bc3d4956314d9050e01e806f05d6021c5f840e58a6a324c996932f2a1e218c13687aa810f4a8c401847111120ccc29a8e672bfa37b2037c02717de0bac01e80e5010e11fc0a18bc9173e01bc0058b630e8e4b2426581f92bae20343a484911dfe0e5418a9285057608743bc906517a507e65f3866b175e2f848d58a1514323a7c507895d1b4e1ed442385ad156229ac5a583010da635e438f8bd303f22cc439e82a90e82313c53281ed1f5619720fcc9a70b5a5844223406f8286039401383c117b62f9c5f08baf173e2f24964859f235601bc50b89e30ec207e21e0c0e5007a021c22e814317ce2f844238baf004e2e7c5e482eb11222234964880d0f6a132c3a483c1026e2d2c61a8b3105f235e438f859717a5050e0a191a48643331c891822a860f0c1c41b895722d90c1e4fe8d050ed21bc20a1c0e505d6021c0a1803d1b62575c40683c1264a)))) (q (q (q (ReplayFast.packedGroup 6 0x9c0148895113a013c075815504160b2400d8b308593009c98b824104cf1ed43b48b9b17561894190420b80521afcb1382d308e6099a0aac0290d7e03acb1382d308e6013c44a889d06261e1c13383732806363c98b8c95004e2fec86c89fd1a0a0b22075c04f004e00a444a889d04162e7c5f08baf16962f6c5f38b790b5a211c39287b501d62d8c1808fc3238103ae027820b17b62f8401487e5112a2f9c3da8725108e22745bc8b4b004e2e7c35f846f2aba055417580eb2282285450b90a913c61db417c8795162a2cc428d840f081a19f46da865d00f60794a1342eb97b61c9442382f7061a42a45988a152929082e02780270052225444e820b059b32545fd86250ed20d5a115ce8916ed082e0278c95004e00a444e804f17f618940aa8bf104562fd441b89fd1a0a082c164c7691c1908ae6b4932303da509a105c029112a013c98b415588de00a435f889081d700a435f8c211ebe199c1f08d6e809f00a435f804e811316b425092f1264a4af403a83012c5501d603793211e722854b14837d132a1c7c5b9406fac560fa4b16403d8daa3baa014c027007a0bac0148cb105e601d495188031112226c0378155077633f404485c10d9d01be014803d004e32c403a88031112226c951806f05e60bac0728ecd0416170432f80eb0eb1082e013802905e60bac01e8cb100ea01bc072808881d732ec2ea83b70f51039695183bb08ea14d44d795f11b7902260138029007a32c403a880305e64a8c9c38089233d01d601e8029004e32c403782f300ea0aa407585c11066197433280e52cc1015e02b8a1481d701d401e802901d605560138cb10f4a39d40448c991f4a5932075c027005232c403a82eb1a4603942e385c91cfd03960138029196201bc03a82a9007a19743328cbb14ca04ac65c805e8113009c1798cb11d0e226c7c64075804e00a4658803d00ea02242e082df01d605540138029196200f403a80890b8203ac03787e311b639e417989a1110a08ac2198301024640243328cc10a36037c4e3875b12a207fc1ad4089804e00a465880750102082c013802905e601d401e80e5111a39e4040888908ea0222072c02900ea02040138cb101ca082e2e385c913aa370a072c20b11060b2407242cb89861422164c027005232c4801802900ea009c658803d0eaa40240c4894506dd0396037802900ea39e401382f3007a039433394510cbe048c115c22b11090396013802900de082c3f188db110640d403a8e7901020bcc9928cb1007a27ac07288850456048c80486650cbe146c4e38951130614ac18084330d4a1d6c0b081ff032a0ae606f835a84574bc446d92972995082e01480750102009c658803d01d6171c8cf40eb8102009c7cf8cb080eb009c01482f319620bac03a820b1136220c07580ed0665082e03a8029004e32c401e8d5d1eb103ae013802905e60bac03a889b08ee220c65880eb0b8e17241998acb00f903ae013802919620bac037803d08523af42d182f300ea226c23b888301d638bc10580f52716162403e85270ca61a940b2929b017903d6007898301ea33d2105c7d9004e0bcc32f865d01ea01f4293812f00be08ac6098427041508ae01382f309ee32c2105c2f51eb503d60078f050a7503ae013802905e601bc65882eb007a10a475e8075113611dc284857d1f4a33d2072d2f516ba2d947728b5280eb00a40138cb105d600f425a889080df009c0148cb1007a224c624888d1aba200c03a818b00de38dcada8e7b22e624b2037c027005232c403a80e50b92171c03c806f1f61039601e80291126223403a84751cf2009c6588c4910063574179808985d634e4753407580de009c0148cb1007a224c6ae82eb059501be0138029007a224c4468cb11892200c61882df031640246ae85c70a1100e64cf860680530bac01e806f005200e4072807501ea1d24075808881eb17040138081101214d46878c371fbe04bc35295f10f4d03ae07a80eb17e103d601482eb0e9203ac03a80e500de00f424f40eb80ea00a4072806f007a4a8c16685072c7a22c203ac0291792009c5cf80e517ce00e45b1884900de2f8407591970a3601d45ed8e15235501d601e806f00ea00e418380eb80de01d4014850726a90396072803900520bac0138d4917e2200c6e8820a81cb00a401c806f007a01d48cc8889112e18349aa4075805201bc175803d0e920b7c797881500ea03e49318cc11e4203d47de4075805200f403782eb0e920b7c7978815007237445e98ed900ea02260788cc080eb1704013850513063264950813501d500e601482eb007a00e403a83c119bd01d601c8029007a393403a880d26a901d601e8e4d05d601d201cc02900de374c01c849126a900e603785c1187600f4175802901ca1d242d2813713a619944928e9d189d00a6037803d005200e416491992bae0222076c0810b82141c2498527232d022601e802900de0b248cc80390b82009c0448d0f186e3f7c09782b8811300f4037802905924664444859f093a08ac8cb85310a4e170430a8cc101123cbc24d8499021203b4abc896b03ce094a24ec06f007a08ac1648029060f46643ab422b859200e4044803d00de00a48cc88890b3e3cbc24d849d0932009c04085c105d615f42838ff919ea19948c78015260608ac7ba81170086331c183408997e200a403782c9007a) (ReplayFast.packedGroup 6 0x3a245a48075070e08d4589407596c2299c014889d16ee2bb40138b9d0c4a3a2477d8853264a1afc86c8f39239e27f450392f10f821f146828d4512be233c8ee859b11ba241c498891f029e1bb403a9597101a078482f8890829f2d24014889d0492586203acefb16ee2d8442993250a8e1bb475f816b2b2e0bec195909b04c501be4f68029113a053c606804f03f2009c04b814f00de00a444e8b6b0c4a16b403a815506a220343c18d65160505561b98475104501d61b98029113a1ed40138b6b16a2214c99286bf17ea2ce418094b700ea3014154912309963eac7a68ac680df009c014889d16d618943da8a47151a2d445668853264a436479c823d13fa4e4c59c8d0528ce199c0378c0d005222740aa81b306a101be42993250f6a01bc79c4155913a11d492f843a81230becac7832b018202420a7c0970052227401381f910a6013c0a78373070e0554166826706161da45f88719162105560d38029113a1afc4068f8d0f023594582414f809e07e404b81a70f6a214c9928029113a053c31290d91e7227f41f483f902aa3414a3387750cce2d742ca81b3810200a435f8f8d18260c2c7d2932d03da26f42cb414f8f6a009c5aa83e9029e3ce20d3c0290d7e009c0d38373036622744298815059a099c8f0830b157d06ce44e8781036627c4441834683670df459d41a78f6a00a444e86bf0dce009c0e6862516aa586c8e081a7142a35443b4878317362c1c0d9823511062cf418092971c22048c06f8194839b1ed442993251e7220dc8e783e107fa0fa41fc89fd140627ec5aa8a4315122b244b692f502aa332c6828eb11b4205ac24888dd11b223e40e6856f0f061dd45808b5d03e6124ca1c82cc8927037c6698c05166e132c07080c50bb907363da8ffd11ca1fac41087811301025e04b81cd048112463e290d4839b025c0e68c95004e18945fd41cd812e00a444e8c0d012e07341c1837d070e301c189876917e2300c1e98b10839b013c0e6808103f220dc4fe8d051842199c9bf95030f6a211c79c83f900521afc7d68f25012e0f845f887690f06300c58881ed2599025e04b814f804e053c213cb930c622e020a7c02726dd025e0e6880d00521afc44884310ea2159444e802703f21b9c04b8b9d14ce2ab45768b49175a2ddcb1485ad181627f45038ccb119e431c0a791d91715053e6058a07119e3a344fd8c4b18ae2444213409780521afc0e6880d0ea222740fc8097167e2db460589fd1a0a3084333814f1ad5025e0fc81cd00521afc4068751113a025c33388c908520a7e1be87dc812f00a435f81cd101a1d4444e809717fe053e027808126fe2f6204bc1cd012e20dc4fd8da1053e013c0fc808126fe540c014889d029e10a63c08b68829f009c04b883713fa3414610867319963d7c0a78d9b140e233c4fd8c4b0b5a211c40680290d7e224421887510aca1b9c8e7955b292a315c48884270eea2c6c5a28c6b03da120a213d55b06ae038c7fe840d8342123a1abd0df1a360d620e6c029009e1afc0e68815200e1e6a0e6c029004e07e402786bf05c611c409b81cd0c3e069c2a784970cca214c1ab877505522ea21abc8530c4a1dd41548b98839b013c0fc82e310a600a435f8471026e22741ab83131ac639c41ef869f07c2125c0e695491cf61e1c7c592f106e6497c79c884707832f443bc8b1286af07e402782e308e204dc1ab820b1de10d5e238813707820d5c3ba820b16890f060148471026e22743ba820b16e50d5e60589fd1a0a0cce09b80290d7e3d7c61083e10cce307c418865e83f300a435f82eb03f21b1416f83078c7a4efa0fcc04f05d60c1c98b80272bbe2ec45d080290d7e3a1c444888d15c6317cafa847103f10c1e01486bf060e58bc1838321009e2b6ca0680290d7e223433f90cb0b024bcc1e38e2a860f0c84014867f009e1afc7438307001e38ac8a28661190e131a190c0290d7e223433f818b260e321caa443079d0e013c62d8adb1ca90bae01488951df109ee6b2827a83f316b45b293250e8e2f8c55a8a6f15ea2dec5a68f8d06fa4af4180843315c6436439890d102d627f44fd8a070e561cb46658d4512be312c6d088cf1c22458486380e1064e07e445a88f5018a23aa075c50701d5082e01486bf112a39ec15484970cc901ee01486bf21960b54446404f80521afc027830705a60bd4013820b00f63ecc1758b9f17c22ebc5ed801b16962d8c2d6872516620c0449d8a0f0f6a1db47af91c1162a0f845bc82ed073e1194253430788e6223217ad39d0d890bae02780290d7e0b4c1058853004e01ec16684651119082e01486bf009e0b4c03d820b26d50b4e4078888841700a435f90cb101e58ba03dc04f00521afc2f3404f80fe00a435f889d112a013c2e0807b17c22f9c5bc88470f6a0b24091820b16c6470494b8a171696278c23996271dc60b4c5ed8dcf1f4e146c67a42c98b8200a435f865f20121c2c30a420b80f600a435f8c8b26a901ee0278029222a013c0148895113a01ec77c820b04821ed43b485c100521afc1ab89a90c3e048c80488e68417170404180290d7e44b4763911282ab4e4c58e407b80521afc64582410ed200a444e8895004e1afc645804f08de557498b87b5108e17045cd8b4702aa0c348a0840d1b6a31ac03d415596ea0df459683f91e7218c45c440eb8b8200a435f94f8809f)) (q (ReplayFast.packedGroup 6 0xa444a889d01060224040911908ee03b498b40f5811200a435f880922324e1c9c585350102304c63395fd11fe172439d93af0b2d03b6404827a811314d440480290d7e324c9968c750cca55bcadb406f802601bc06280290d7e024444e80891819031601486bf012e02442e0808701f2111a044c0290d7e004c03788950112227406280ed0ed200a435f809701221b9c0138b9b0a222eac2d68625022a27f407a8d0505f6470459687b10f8203ac5e74115a1b227ccad440f582d62ba453183e9109227f45038d0512ee233c8e08937092247743d887c118ae23745e78911123e03ac1f895a9037607840d0822d236d03b601486bf112a024498b40eb9826171c2e493a90e7d03160488594812f202cb134091a54611cc1dd408980521afc38a81c480df004c0378c070052227460680270052227444a804f00e6021c06f85c106fa4c5c0448849060210cc70880ed12a102260148895009e1652043c0290d7e350c660870b2376142a039c789262e301c606807306021652039cbfb06fa025c50388cf13f6312c4fe895f0b2a21241f4843312ea3bdc708833d077a0efc0de80a3194d01be009806f0fba00a444e8895009e10a42e08ef506fa0bac01486bf254610c4401808908c501be0098029113a2254013804f0d7e4a8c218880300de01cc59f8b39166e2cf41f4808713fa281c6828791119e47046f7954b0f621f0468c8b44810f0a7c86c4073804e00a4009889d112a013c037842900521afc951843110061b9c013837d00e6209c416830105f20c141818def16aa290c5448ac916ae189486c91cf13fa27ec503833d1996341462588cf09220d5c62b88d911ba038c48888b511f20684062848f0bba0b9c26584d1160230145ae407386fa00a435f92a30862200c039808716ae02263c889510bfe3f32043c37d00521afc9518431100643644fd8c4b1a4d01ce1be80290d7e4a8c2188803004e2d543c883f312a201ca037c803169a2ec45bd8ba116ca0df418090d913f6312c2ff9160809f00a435f8715010e22cc3cd40138026013c0378e8726a901be009935500262f84014889517ce1ed444e8b79009e1afc4068891086201bc2368b6307d2470450d88cf01122c54173902d09122cc41b987791a0e2f4a044c80d1ac901d60b68a5c80df013c009806f1a5a371a037c04f0f4a00a444e86bf101a22449a38013265a274c09c8e08809f004c02780290d7e1d24037807505be1b1203ac013009e1d240378c5b16c600f45a5830106424c940138b9f175e16b45f0807517b61c944ca8a1517ce223ca234075804e004c5cf8baf0b5a013c3a4806f007a316c5b18b4b06020c849928be717c200a435f8747111a561c5bc83e90f6a216450a8a0f1436251c6a88995119e1c7c117907717a62cc458a83d3180a20c49c4406f809e004c3a48be100521afc44e889516f22f9c3da806f05920b7c0918f1b031204d409b8cc116c64a0494b8f21169501be0098be1005222545f388470f6a009c44e8b79173e013c35f8baf0b5a01bc5b191c1142a01d45ed88150e4a58fa03ac013005222745bc889517ce2f843da802700de2d8c8e08a171d62285450783e9173e2ebc2d68847009e1d240b58af1156229ac35f80752bc61f8c1f28b1505ce208404882fb128e563c3e1872d0111024600984750e1e2cc2044ce0b1e1e024419584350b1e030461340758e8e004c014889d16f222545f38be10f6a009c8e08a1b119e283c50a8d51128e2e7c5d785ad108e1afc5a5822f060210f494b8b31132a2c54091871f17a607cc15484830cc901be0138013173e2ebc2d6806f009e004c3a4847100521afcafb406f802600a444a8be7009e1d245f08333142e278c50a86bf08e204dc42388910fc6082c5e9871f1e56265412a82f707bd004e009806f1d0e4692037c013009e00a435f806f0b821b1416f844680df07e40378013009e00a403a8bad001e2d8401e95871692009c5ce862515da299c115407580ea013c00980ea80eb013c0098075021a00a404480f4821b00a435f9613007a0d4207ad2592b0e2db2044c0270052013c07a86bf002622340fc806f0112561c7ac40898c4a214c992835116a22b345468a471672022411e837317ea52dc60291231f564e2207ad61b2b0e2daa03ac013009e01d4075c0290d7e03aa076c0290d7e2ff2075c815111101d60fc806f0026013c01486bf111a03ac5298ad924b22d5c01e8185167e01d474440eb809e07e4013801300de03ac01486bf111a11fc373862501da00f49489305039a03d41b9883114b103b6312847f0dce0a7c0e640eb80521afc446847f10a6009cb0d82c3178a061403ac61f0ab101be009802918b601bc18386c480df01bc009804f18b6003c743824080df013c0fc801300de00a435f807515be303203ac02700521afc62d806f0f3603b403a80ea81db11b444640eb97f6302404bd0d9192901d601486bf13fa341461094951ebe199c1f08fad1e4a222401486bf0af61c5c3888115021a0d0c61f406f98b63a1c17140138026013c03782c90b8200a444e86bf00ea3c6c22391150b3d01d616485c10052227435f80ed088e0624889406f802600a435f804f0b820b2409b844701d64692009c1f9009e025c0378bad00ea0902007c013001e00444e740758052009c5ce889d16ee2d845338aed0c4a) (ReplayFast.packedGroup 6 0x1b3438687491db23d6416782c5002e02e410d82d70cc64264646805b2c6d01be5f48be110960be43e18da71aa22ac453586a70dbe2ebca6885ad215603ac4ca80e1033e1cb4626404f97ce27d423f85cd0b761a140448b3105f2013c30f801317d21a9c5f08e3d144e3a7c5128eb11442277c5118d5117921f9c5788a6b171a1dac2ce8bdb0dea1bec0a6806f104203a436f8baf29a203ac048819f05b60ab44888c570a8207da075c16b08a2038c371835b0b063552074c0130d9a183c79a4091971a2ac43538013175e2a8c2b284f10dc615d428d8d4a809f1a14009933111963d8c95392d302ae00b2015cce5001e1a9c009802b0d761af4360804f13ea2fac5f18ba11762577c71e8a231b4e1da44798ed317b9013e0278ef880573be40488ce50056003a04bc39f01d100ae04b802a81d3106c6028e6b1fd21d2c38c909910624fb204bc41b1ad6301473581f31fd24264241874b27d900ae3c0802b0d4e3fe404b40e5a15a1b4c5d940c582e205bc1aa40919df23394007807b234a1a9c04487810122025ea9f883713f6330c71e8b8a812316ec30f93310f763d8a044c6850b76106c690887309c2137c84c92a70e7600b437f8abb1a9604c418793ea810f1da45ef407b802601ce3c08b9080df1edc3dc8678809f228c33f894a807b3c4c41286d2801f003c9aa91a5001f003c014cef917cd003e67287470d4e004c014800f264e00f45358ab1173e2f845f48b4b297a2de45b194590602288c5108a29128e35444af88cf00de22bc37386bb0d7a1b045d787490b5a0aac039835501c2038c18087e719561f0c081872d118222f44948915041e0b9c0a5840c807b00a43c18781009e1aec35e86c10e8e1a9c03d94591446369c5b4803d167a2cfc3128ed30ad900f65118d3f06fa00f203dc013264e2e8c5398ab9169e429c5f28b7d16ce4ab45d9927106fa0c0441b90d1055627ec396872b18960d4c1aa820f01c2381a027c013264e00a439887470d4e22bcb428bf5009e51645118d3f1ff220da027cbf51bde2e8c5a790a716fa2f345b38b351b8a27f44fd8a071a8a257c62588cf009d01ce5bc8b4b18020dec5988b15110e3012037cb4b06022de400994bd0e6238dcb4283e116620ef483b8c0106520a0c8ac404f864e0d4a007cce500521a9c00983b515b622bc38086bb0d7a1b04240800f14d62ac45788b9f17c22fa45a594bd16f22ebc3a48b311c7a212c3f385ad0556300417c8a23144228a44ca8cab0f86251c6a889df119e1cb48828f0f103243cc07088c1116e22ec49c8c2311ba09843db851f03ed003e3538bf50f061e04015804f144638f4a5f8b9d16922ddc5d6800f1626209485e862521b21f8c4fd8e592205013e5fa8d3f007b2dfc86c8b808057004c5c84029802616ec9528685115e1c149448f6309c24a9c098871a804f2e8cb2c8bd68027013c00980290d7e2264444802719623a1c860802b007a2b3c4ee875a809f004c01486bf113222240138cb11d0e39e46e492788057009c0098cb10052226474386bf05a60bccb06857721823b3401580290026430401382f30d7e226465882d308ee3a1c629804f0b8e17243bd8dc2809f00a4013801305e61afc658960d218222641698ecd11123a1c4c1900900321d6c1138e331d4d00ae1548e7b0cca19f49d785c709c6313a009c0290d7e009c009804f0056020404188090a6a02244488889113a04d423b806f0036053c598406f8026013c015808916c600a440490cb17ce1afc0418889113a2de407a8a1b119e22440408477086203946b295fd162a4ebc81681b3166100ae027806f00521afc0098edd022a009c0158889111a202c3a4847108ea03b400d8be7166203a4a11406f809e00a444a806f004e004c35f80732bc6024404b80c50e92006c5988bf12c1603aa039c04f002601cc3a4807b021a03c4043410d8052013c44a806f17ce227403d94230d7e01cc3a48b6316960c045bc8433004e2e7c009801b166203a44488791270e3b3467e818512a21d94086865f270620c40f283412412058c14c410d975e22545f3889d16f2199c385892f0236285405f89a71c8e2e32074cbf12c16346203dc04f005222540378b63113a2de45f38b4b00260c0421988030f2225c421e8b1512a201cc35f92a31d9a4e1c3a4875903fe085c8ac8fab14fe2cc418880e880e7013c014889500de2d8c5a58301113a2de42198be7004e004c35f807f101622443c8824d058e25444b8843d162a01cc03d808701be38441b98ad70212592a03dc01b1662050c0f98bf080e700a400986bf201901be02780130e2a337a027c01300521afc0378aef002601bc01380290d7e3b74027807b022a055408680732696561c3cd410d95ee043208ac0290d7e170436282f5088e063c0c5811482ab01ec027847f00521afc76e802700e62bdc01e879a822b33042f18664809f013c03dc0290d7e432c03d8803111a1e6c076c0290cfe432cb10930680df004c0378535011200a409a889d01da0454606413580521afc2e0946481eb47043d88c6681db1da4009806f011200a444e80ed022a020c040911908ee2d7c5d5813505f62cb407a8775179d04d60138b9b002601bc0448b5f0052227404180811012446423b8431026a56a40a7c0f517e104d630190d8822b020c044808110124464689847681db))) (q (q (ReplayFast.packedGroup 6 0x47c1a0883103764ec208fc1a5019602fc1cf81e50676452c41991d10b5641fc2e18155094a1d6c121811f0c3e33944768fcf029e27ac4df8deb0bb5091e402880705c5050e0a181a5073e1b743768e8b236a57ec1238083100a457c8a18ce4848f380c1714143873e1b7437681430aaa0d2474591b52aa200dc3d886f705da08fc12387590eb639d408b81210fc6200c3d082a505c6510c308818f031241ec1ed8ce5096e2f040a78fcf0de221e455393d88def0e7c25295fb0dee0d0a37fc45b05c51bde218830d28ea406c3d787e310061bc44768ce48de341ec5e0814f2a322efa376c05b00b2106406a8fe90fc11b76b3e841b0dba3fa467246ddacfa03540168ce483534a043af81a904991b563ac8e75102d1b3e2e486c58b8e452a0d4c1931db5068e17187031edd00ee1878311293900de1cf80370076106c6ce40d3914606a473b84a8807700dc01d855f0ac2034c60281a3042e07940e987d90b6f1e843ac40d381a616fc2fa42a5a4d6497a0d1d14b006e389a01dc39f1f7e43d41524037806e0c44187803b073e1b146028f1f0b6e15840d146c5873e137c2af8f1f0b6f03640a141a3906247b201bc0d9006d03b63cf8756806f068c7018037238603b20d1c8310b7e16f4a0b81e5007503b61cf91b5273e1f8201bc39f236a1f2c61c80370fa2390c6d183492bf603b44188311229616dc2fa84bd1d521d6c402823f159e068c0b4818b0949009e01392d88d7f04ac331467982ca045a318d21b08b612aa30dceb30c3918364518cd50951180e5f389ab17d107e610e839b03f221022f3c0131779178e44e91668b6b006402e855f04ed16ce515872e8b4b0e3c82e45a3838e089a2cfc0d90c8613c22cbc84d07f916561db87ae8b1f3594249821d182a27740c7836d0a0a4a5228ecd77232621d410e8c15141a39d44188317062a407c28e84bd0986313c5b7858910c64ebc45645898cba352c382870c8afb480cae0451da03e1cf425e84df182a14722bdc0310066479c54242bf90f20afc43e45778c521bda115c22b005a1a5420a886e8aeb1f2c435873d0ab31574496451d99622dba23ac47505c513662af85ee87230e441a143478bde17c42af881080fb1a140fd4079861a10441d4917106820d0c17980d50196156414b805f00f221b42b0886e80f30c3420883a90686032c1a0917105e603542ac81c922960a5c02f889f1142224c26c857500f23f3c03e807f04f230e429687a70fc60d1c161887e868f10441d49171113e0d1c51189a7061a10441d4834301aa45c417980cb0ab20d040e482971142224c26c807d00fe09e461c8d7d0cce227c03c80bf0a3901f6186813d13ca11ec6994079861a0ea41a180cb22e20bcc31f857700fa01e4370861a8aef0c342e188328ab30c3420885588aeb224c1d4841122e203aa26cc3a908220c341a08343019603542ba84cd03da00b410384d88a3b2e5428e8ba48aeb10441d4917105e615be5db87771705156690f91908a9f0c34208886d10de32bc01687d702b64e8c0f694a28a8f4094262875a8a4f1084436451f8f7e0ffc7a745118f7a2872285c02d0fae1f2c20a8f3e8a030e0c14642e3ac820b8c3b5851089fb10fc1ba82f9041513de21f83f91c2d13c634785f089a3190c7f344c98b661cac4bb44c78be6157477344a18aae157438b449f8c86007a24ec37d1b89126e5d1866b17d5126630981911d35125e1d4830b0ba641740c28d8689273054282821d1cea35946e7803b062a3c8479389e089070c2ca864481a2e6059c2ae84bf29ca017a23bc5bd09be17d48b98742888f2b740098af888771aac5a78013168110d682a8a26881b19047f343fd96fa004c5b743f380b21a821f8c3e113550f9e1f385b487cb3ea43d343bba2ba3a8c8cf43658b8e3eac111902486b3171c2e4803b042e40921abd4cd16990d462dd9345296601e49c0933e869f004c5da434785e62ed219ec6ab1ac232b44794333a15a004c0b8432787ba0f5c0c590fa8643429ca7a93f682e305c45ca430790fa288c5108da71a0a180442e8bb0860b0b345118d5106b23974a2642f58aba017a175c365285e439a16fc96f198625cc6a88f2320fa26ea169d21704820f62166c9ef27ee21ea164c84b17750b0e5b7843f16810a96a00805e853f18dc2dc834f19350a6604081911afe48ca13dce6d1c9d099e6588bc084c703cc08e426183ea017a124c1c72049090618d8d46847b0754198422f81d62d9a115c86d10d6104c0da42118e5a25da105c3f90ef907e6884810924a507366f49412838b3a8c29d41bd9aca305423089dc837720c426441b386161c620d3c6dd00261b8a0d0c171029e176a0b8c5ad174905be87a95f300bd05b610d8d9082ab08fc3ad414f84222efa0a1d0f5250e017a09ad1fd0086036c1d4864523e2048208ac7851631043630b80f1088d03d63b48be881db0c341a1918701b60a9402f40eb85e62f02074c3f905ce43f4244409780262d62048cd51051902260e788311cea1d64403879f1a960042037c88111060652027c0130f5e07447da901b010601fc90e402bac0e4982007c00f19ca00ac5a58be713ea2f240278b9f10022d2c5cf801317d21a9c5f08e3d144e3a7c4fa8bc9144611fc5c6876b0f0a16747288bdb162a1bec333866d2bb2022403780971661022600985c10da2) (ReplayFast.packedGroup 6 0x26e464c81cb1af51776081853bad26370a081c2c90a76040c277c13b13d510963bb8b98827716b4573410380260b240fd853b13420b24658870323ea14ec03e801303f64cac45083210452236c3a88359206a172c5b98a5f154a2b945e18b99170e07345d492d10b3a0cf42c88a21020610d427684ef01c603844af872d0cda19a479a825b1586020470484251d5a04ea2e5c3210e3e3fcc2e54229a06a2ab45768a6716ee2f1c5b08bd116922e745c58dcb27ca2eb4355833d09aa288c5108103086a13bc4d38da712be19b433485dd0c0a235c114475191b60c044d0453b859232c438191f511420d641d8801303f6221caec8833063a02e4331850b0a751c0e00982c9196207ec6e1870712920ea4b42889910823eac3488ead2542130c28185888b9743bc9f2450b8aaa3612212c05b1e3e55621e0d1d122950d461a8915d03890d462c088172c6e01fc38142c985920d4219fc16305460cfc21242c9859251ec32288ca86a3191499842c98c8a1a142dd85ef254e04c42e596a10d0a16ec2f792a7026e142c44f8139002630ec9c08351097a0a9203ec2c900264c9c17986450592004c96d932700fa0bcc2dd85ef254e04c42e5854d0782212c81945cb89c200b490c4559965e212c59a450b85e6191452642c991ea0b2449688930ec647d4585850b0ef22eda285c751112601e442885cb104641941898f8508da142c2ac492d9f422efa428d2151c861f5c8b745c58eda2c2a164c2c917810cd65c183278f0a2c2a131cbeb17222f5c3168ee483bb077434d85c30b7224b20eed693066a36ec19a894b0b822c9c2e08b0b0086098c2e08b410b8225645dc85c116de21d41bb804304c616e42e285c30d3620c4173823126ba07744ab83e110a23264b2681c9064e1d620eec1d503ba32645ea4231887e0b9c1bb83f912ae08c450049598b8233bc5e042638c7e16e42e2839d04c5255e17c843f1a9d252e1d78d96928b25c4817492f90622832496c76b231a1d8494f8b86924b202440582e28fb34c142838e2e866b17045da41f98f965a4c6dd82e103f2249431b85b9108220cc19a81cb015e090446587d8924b1f2c39e82e11a924db403c8fd483f31f2c39e82e109be137425f8d4900f207e2491c76b17051d464498750922b0c2c18892810d2124169f08ba291ff02f48a5453b8cc6197c2bf8ed50a7523d69178bba8ab31564435446788ce0b8a477c4df0e8523ae18984a511d60a541eb48eb862642dc1b448e78ed22c42464cb19001a2c02460cb01237e2c4a45ecb8b28be43ba365c30f0d9522ce1d29540886b10d44d248b1964a2c9c3558013166916462c8885e84a70e9c0f98d1904a60a840f9909291330064b5b488f9ab25162443c1f31a3200b4432954091070c3c440c311229520be4178421084600b4440482f912a20ba423c0d5108d22060da913a90bb032c423c38f068520be436886f0fae06d2412c0cf22951b263eb934c86371b2418d4823a0ca1a446bd85032679172e2e58c3a902b13b460a480f8b0e069a400c9e71c79098613083408d970c341888277097e452a163c4a9095e0b1c17841f98f5a5ac4505921703f229b218dc6cb05c5074671489e503a20c6c8a540398072265a3fcc39925051fbe00c90248fc31a1ca1f47d98e7a1cfcb588a0b229216043d447d384ea1cf43be914923111eae61d883320ca0c6c26f914a8f371eec83247919cea1d6c812933d1ae91e3600c80152c9a1cfa1b8c69b1065061644f886a830706140c183708f0f0c341ee477d8f5216043d6477b900a39ca3b8c7a90f5e155429c469b8b8a170c8a5446988d243fa23cc081010611e2127c24f172d07e6b4982f30d3601e40fc8b26855f0f741eb818b08f507e6179869b23ea224c15786670ee20c4c4ac8b9503f23f3c5dc8ba520522ed23b8c2f3172a0bcc5a082f30cce0abc8fa869b112605c45da8fcf10c60be452b8add16de2e945e0837522b6188421f87711996351478084cb0ef6288c5138a291aa2369c74f88cf0c02327472791570dea44142b48a0924ee13ea3bdc771199636bc39e8b8318fa2eda3b8c9c30ecb393c5c1476397061d7e3b58bb88ea3357c3a8847108de0b8a3a8cd5f0ea11d561798b948ea322347dd86d98db20b8a157c2f3055e1a6a00fc641096e17c400f80d122951d3690d83d88e93102c1eb47158d6229d2388d1bb18fe452a387c3f913911bde2e38ce28de309d4ac946dd96861cbc5ad46a3a4a601fc1284611a9e62f9a16bc2e30442489440382d68bb308847dc87588adb141424cc6150d86186424c8614896f1a3492743078e7e1cf40fa84e100bd0a962bc8e9a82ab200c2ca86a28287020c40291b881db15547d480ec804f1b7401b839f0f621bb4745811f07c243d48b984050aaa055467b88412d2623b444d84950c3e497c15281711f9e053c83d80270fc61d5c2768bc1060e4f640a18a15141e369c66189a10e5e15b2013c14f177e3f3c0a189ab142a269c01342a5a8ea0d6441941558dba1bb47458ce482872a4c42c411f873e050c065811f22960c3c914411f823e050c2628155067620ca127d4ef0de9055608f81430dba1bb4745839f02aa1d54127810f199233920aac759023e130c00c821b23fe0c347da411f823e20143ab411f8eae050c01b86dd0dda3a2c2ec87b10f3e200c40382e3073e)) (q (ReplayFast.packedGroup 6 0x341450e91bd2ae60d5a0afc6a70262004c3d8927302be50ec10c884510fa199c698411d82620f843788013027e1ec408e927302be343c10c8bef0cce20dc4fe8d05143a2cd41fc8b7c823b0f8437880130f6213ac0c9811d04321b8c17185c11a5e074208ec19307c21a9c009866709f627941718d0f023913ee32586670d4e004c12083cf023a1ebc16a94d289d70f8435380130f620f6c1ec82730f4620c4120866329a6199c08e42f18f9a3a2c3e784b301261a9c3e58013114e0ecc0b38161026204fc3d8843105e20f841ed83d90f4620c418982410cc6199c275811d04e6534a08ecbef106e27f44fd8a05199634146d08e9f143a2cd45e68b4f176603943c083f90ed20472275c373086a2fd2178c7cd1d161f3c25980930d4e1f2c00988a70766059c0b087b109de28545078a191a7e330c74f84eb166a2ca4422866b0c5e0bc443c44ef90b23d3c430849b10e113ae3e68e8b0f9e12cc04986a70f96004c45383b302ce05843d884eb010e21147a78a0f198621e427780ab183513be1c18379219a55fc8b644eb88621a9c2778f4f141e28646618e9f09d513be00992ad106e419c1b993411f222c62275c84510f21e045c2866b0c5e0bc640f86f482c304c400987b116462e8c42283dd09d610c40b08f4f141e330c43c87e30f5e09cc2188013174621141788b6b07063fe479c42f1a43602ec0d582f10955058609883e107f20f6c1ec8b6b04e620c405d866305e2058425544eb80262e8c5918d1f07f222fc5b54497a92649bc64943dd8f6214dc3d1824107be0f742188ddc82cf3a2c09887cf02cd0ece3e5802882cf16ec90186630a6e0596120883282bf04c4189846905c63dcc235816707be1e8c35f91a70d89024e2598e8b0262004c3e787cd0f961ec4a9586f701260594a4986f108620f8490d816702c6057c32f86610b8214d4a8f84ef092e2d345bd8ba117622f9c973837d009a037c1d984ea89df3a2c09881650de2059c330853500261f2c3e7952b01261f3490d88a901ba54c2275c6490235125e5f7849717d24d045e6883709363a4a24bc8451a3e512c1148bf31e710ece94f83b282cb3a2c09886f704821f3c3e58711092e452c8b981650b921fda259ce8b02621f3c3e6840f09661bc43d184eb0cca1bdc2e4914a89d73a2c09887cd081e1bc418689e51ee613ac17144b38966559a275c30d265a20ca24bc711265a14d4332815b0272017c292914a88f316b43128d2a887718942d6898921b108f61f0823c886b158425484a702c20a8402f411d8c5223cc78085770dea32740cf8569121e25fc27d40f781e60e7402180f7092e0472210ca49151e45343d34091812245621e4c3c9082631a4721886a879321bc34c8f708783352401d43b98c8a00ec34288cb01ae56aa1a8d001107647d43228d390677208c8208790865335c41944317851a0fe47be41f983f200ea18ac0190a0a1a420d4c39d01e606a44188d530d3506a61ce863f1d9e305c0d48813067506a631f8c170a0e3b3c0c9850f13ba0c5418b81a886774a043098f20866f064c7ac42c998da1c3c68f429d875a22b20f4c39b03d10a0e58f843f166908a65a1843b167d07f68fe813a83f7170431f80f1225d04ee09d83b10076004c0fd883d266622b20fdc13b076241bc00981fb007601f44568f57045104eeb4988ed196201f4009803b03f608a410e87ef03fa04ec73a870d050508a699594cb1ea64bc4114871f29222e744a68e968507087409d875b066e4092114c75111b627ac5738d790b5a08e45ad8bc7077226320fec07f0102205c99594cb1ea640d49788d651e6a1d4446d84ed0ca21c7c0fe942128a21f9c4f5898d0b5a0ee20fec4ef1aad07a63048ddb053a07f209dc3171419040e18789148077142c670810318c604ec21082c9196207a4635801310663ab401d86c909d608a431f92810c2a192c0dd42298206318c09d86c91b860b240818c63027610840f4801303f61a2c65888330076199c33f850b05060cec1a483512c4a40d417b832100fa47d44438f35265613b421a8ae70b5a0cf411485cb17850d4681a80bf0d4e1b7ca68835123ea221c3ab932b09da10d43908ae686a31b7ca6891f70eb10cee09d810318c610840f48ead10660a0c285867f0d1607bc19d804320c218fc757850b02061a241648cb1002607ec1a88cf5231e19940c0879883d320c42e385c90b1a07a48a542838616387442e81e9078104ee081867f0d16318c33382c91962004c0fd807d0276255414187d70e7a0d942d484bd1e6a15e4b124283a06a4cac21a8283178e372c9f283c9175910d681a8b6b172653bc5aa8b970d5610d2141d32b206a22141418bc3170e2d74968859d08690a0e3f3871f0eee56ec590413b820619fc1648cb10e8e004c0fd807d08f208b4b49874b2656004c190813b173a2eb42d68228827737bc56189a10642236c44290ef144635448ac8a2112be251c4f583e3027601541de85cb0505142e081867f00260b240fd83b1075211e64a487068207414428582c9020625541ce8cb1002607ec41885c70b92452c111836d06d203bc2ee89bd08f2529c4508db72cfd17762848f612839142e08188330616040c1648cb11cc60e7400981fb1f4a338441e88410a1619742bc85888a17142c1a841038592004c0fd81030b825a4c2ee88331b32) (ReplayFast.packedGroup 6 0x51445a98143812a290205ac0930016004c3e58011009a087c3e787b10e62081405a8a6f17d62ad45e58be716ca2e84b4983b105f657644208f8f25ce2ec470183591066050c17181cf27b226e40ba887d0cce402a0bace8b02561afc32f879f24921d5a0a1c535028502d63e5822d00260044026821f1d1604fc3d89575142a28644d389471d3e02d455c8be916ce2f3424d8ba30a9a5a4c8fa861f17664b644568b912122132c23f859d1c9e1d04a4286fd0d5a1aa40ea890f12262a8c652890712b60e240928445253102d63d887cb009a004c10f80112aea1f3c745817517922e5cb4983b123ea576481a8ba706b222b441981ab041a1a9caa18c99204a452c12180c9016a045a106ca0f198628546d386dd102a23ca0bac7b10f960134009821f002255d450c8e9f141e330c745813f041a2e7c5aa8a952d2647d481a8b93115a53bc5bf8f651a1a1aac878847f02e908363d887cb009a004c10f80112aea286474f8a0f12ba285c7588a15134e3a2c09f820d15622bc45b18b8d0cd618b42ce8e5121221bf435886af04e21fd42258821055a54da138cc231546242421c8125269d083633587b10f960134009821f002255d450c8e9f142a269c398969323ea22b481a835908fe342441982f7041a2e04815913d13ae35e2106ca191d3e283c661804d1d1604fc2ce8e51227a1bf435886af15322d5c6868aa2840b004c59a8b3316622ca45919693237a19ac59288b104f62c82049ca3d002600443e5800b009a087c0498beb17962e849ae862f01ea30546b28e030b0a0b8c0e7cc1509da08741cc858f17620cf421887f881eb2d945f5821f27b22d341bc883713f6330c625887b1f9a1f8c2ff4093802600443e58835114e002c026821f1d161ec4aba8a151a7e03d4a288b6716aa2d6c6478df10156419c5a8837306f22c040d58093166d03d60088ff9001620d400987cb002225243d8804d114e3a2c53c83830f022da41b981ab2a7e024e0de821d0b1e4aa48d487f903464092005d1a500261f2c008804d0f9e3a2c0498cb100162e7c5f38be916c62f6c5e49363166217043f6866b07de18444d58db91bbe0eac35384311696204c82e95432526073c8a540938b761f843229354810f204c8d4914a803f04742dd8a9b18d6452a008c01f00224d5400891a48037024c00f80111ed6006c64a8bae80371ec43e58e8b027e004c026801f0022024c07a80330f9e4ebc373821f0f9a16b40438be717d229ac5788b6317b6006c3f68b311c322de40d790f5040a083443c8a23144228946d38d051d6252e4248893718ae24fc4cd8271008213e416e860b0c3e037c06a83a1023509c6410876d05d108365788a6b00262fa435386b50d6646ec472859b141e330c4c68b4b06160e2c1784205840a083458a8b4b03e64be2043c21f010e43644fe8ccb1b3627ec6618d050c4a16b40198d2b0ed22d7c5ee8ae91a1a124449b8a31203a3c420b3c12f229503d607a8011003e46045ed40f5803e01349878013003e03d43d887cb0026013410f801f26d2059c3e787cd0fda3864138887b144234143b488c716f2120c5984271803e004c00887b10f96013410f86e726d21fb470c8e8b02ce1f3c9d787cd089a112c3b48ab115e22de41388a0f198621e435391bb056a362c2fc801b16620c2c1c590f505e3448c4128342856b1f2c009801f009a087c3ff8093175d09c642c88c707c22cc4135c30b108d059e10f930f01ea1da45a583010892059a10fc21f1f2e2d920b3c7691bfe2fa2049c0110f9e4ebc35d863d0e450046008879f02ce024c00c903f0eb1004604987cf009a09c41358093100a582c008427184e2121a0b3d5ad1d15024e3e793af009a3a2c04985bb286a04748a5812f01a2198c50f82b51b5104762dd853709be15f2049c7cf275e024c8a591bb299e14dc08e415f82be2f9a049c7cf275e1724a1a8e8b025e007c331879f009a024a0b0ce0116f1024e09793af0b92197c36086bb0d4e024a0afcb3117d22d8c5a5844907de347a049c2e3002617247d288331d3625a418884ed26c64e6c9ad8fd70b5a189465190d8803f1f3c9d78e8b0126005400b85c9025e197ca1a801f0d761b046d48cb081271f3c9d780932296171c8dd8537299e007c658811d859e121a049c0930f9e4ebc0268e8b0f9a2044095840d19620224419865b017a201491b8e7481271f3c9d780930b761704658811d0cc21e7c1dd411d8d821af432a80bd85c6489424340938f9e4ebc7458663286a0ad43cf82e31bae56b4658404d809a059c179404d81261a9c2598e8b0262004c3e7811d0d764ebc36086bd05c609cc0af86550a6e1e7c12087db08d24adc126816117d22ecc9a082f1229602f406f804d09a22e8a178d31303ce234a0b0c093023a1b0435e8e8b02621f3c9d782e302be14dc12082730f3e1f6c12687cd03a2486c1f092b708d2195435d84b30f961a9c1ee8b3317ce2d345bd8c0102c202f48a5931303aa079c495895682c32ec406f804d09a22e820afc4972646198a08ec01301261a9c3d883b302ce04745e48be9173e46f43358a191d3e39445c6411d82ce0ecc00987cb114e12cc04986a70f9e3a2c3e687b102c20bc408e8d1f09de4ab450a8d3f0ed21e0c41b8bdf16324d0489b943a823b004c35381310f620f84378811d02be4d04422887d1442))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e458e81850772290c5648a891f462d9433a867316b2004c5b38d0116a24ccc59b83211bde125c1ba828d062e07fc0db89471aa2369c3ac902521e61f8c258825f10f640f488244b38d6634a207bc63f01ed126e01d8b5887732d7c1dc9376892f2d9c59b8a4315922a245a883210121120e14f85f287732d641d880a519610cfe322803b07721a1499888cb1d720cfc1708a4888d33b046584365933e42aa0c2c1b5030a0a8e1b288f4836b2d9410f801315250616234818516ce22540da8b6310d658343498b5f2c7641aa0dac18516ce225424181b50eea2d7465782a318b1120e0c28b6708d244ea0c2c4691fa619fc0c2846716c511a63e58b5d26761f2c5ae889f0ef247d45804467909a118a222c68525f656e201ecda1198600f2220c5070c290f762968276876717940f6812e87131fd4220887a86ff06f48e6436580264c9a183ce8b060d0d6646383578e7254da1a9c1f70f3a1fac3f4949a867b12dc4b180cc863b190c2f891a101990c460978832860b16745e5425b909e096a16fc34b05bd03de0d480f681230dd404842f190ea1962012c853004906862e681a085bb0d2c18242d785f2253a167c8750e390b16310833c834700640d142b58d36186a074c38101d1013e2e1804e853b17041b242838b820d6213dc6cf270109c67618240823b0c3c08e420d8b761f820fdc5c30ad905d62e38c2882c33a44120415f8616169209ec8030f4d04e67e8803a825f16f4097412d825a452a099c13322950326064914a819b03348a540cb8196452a09ac139229502e605c914a816302c48a5412f8b7e452a056c0ad229502de05b914a813302648a54017802e04f200ac0150279044e3b49256812700443b140898c9e2faa037c2831635015e0ea8b27177e2d045b780572271013e7e48614803f226c9a58889111a2024233401d8112024c186830b003e00443e78e8b12d60e9c00e81f3108238ccb4981130212043c1a491fd0e8205649b6804f101620240378eec823b07b40e940f59536389c8a5401f803e0c3404940cf8e2620e438b401f9d1604d400f408992fa25aa00fc7cb0022022406788ad1c66007a067c97d003d02263e58011177e024c18587cb00221ec41d1883d1082229430f8bc101125a4c4b540938022134c00f4089829e3f3c0b8907b01124edc8e4890481134c340a78d30803f17145dc40118f9e0134008800b0112024c00f8172812702240058011009a004c3e78e8b012654e40fd80cf004e0e8c67b884122463eac8a58c130a6e03d42c480431b9a1b8c0c38678819f1f3c026800b0112024c00987cb002202ae45683508113002c044830b0156304c2e485c7229607b411185b703a502ae3e5936b0022002c044953b26020c2c00987cb009a087c3e787b126aa04744fe8d0510ae02ac00f8025804a5142055ce8b009a004400580892a764d543d880130f96087c1859301023a27f4682885907c2215c4fd8cc3114e0e2c055959b261a10c42544025a38200945b540898016004402687cf01124d54067801f1ff1047641b83730f061c6447340cf819e170404483b30026002c3e58011009a087c3e7801f2a7231ac8a580f50d4e46945ed8be917922e7c5c6866b20a5034624d8bcc819f02241d9800b00261f2c008804d043e1f3c3d89355003e033c0f691230e820dcc265883713fa27ec6658d0519864b6442b930d28a211241ab40cf801654e4008804d00261f3c8a5853701ea3e6c36f8fb481130ecc009800b0022013474587cf0f9a1ec4049930101122fa45b18bc916964b543978a211a0a46f45cf811d2a2e036c39d936102c10226009808900e502ae0088013179a002c02687cf1d161f2c333849b0b760474a8b80db24821cec64f85f08113002c008804d0f9e1ec40678b5b01a202ac5aa85bb023a02249d881fb1b51034659b953506fa009c5a840cf81a20dcc3ee837f06fa002c008804d0f9e1e0489180cf141e330c39786a701ea452c2e480892b0903d62e39542819f002c00987cb0022013410f87cf1d161ec442c885707c2199c07a91bd019e452c08e8b7e819f04bc18880cf2b3605a207acb71023e2c32068c0130f960044026821f106e27f44fd8d05198603445a18ac5150a28fc8628d0d1eca29d2068c7b100261f2c008804d043e20dc4fe8d0510ae199c4fd8c4b1986002c3e78301089216cc4c690e1117234d41a986a71ed200c40ff91bb01a216ec044902481a3034452d8ae1172e23942cd40d18156293c56a871481271704044c0890a6e550c28294d329ba121a044ced918d62202005c0130f9601343e78e8b0016024c2dd811d040a02240af8be71666083407a40898016024c2dd87cf009a047410292030022004c745883303f6022418e812f01a254ac2f892b102ea1b8a0afc0930b761f3c026811d040a004474587b102be2d0c5ad8b2917920de453c820d8c3e1f820afc7cb012616ec3e7804d023a081400980111d161ec43f0861f0c7208340af84e504e1057e5f492d502bd09c641b8a7913f62cd4592940b163508362318b62840b3e94731914a839f06f424940b590820a7441d40938026004402680b528a602d40498013009a4d8c05a800b0f96004402687cf039e07ec7ac82e3059e0b1424382d70a6e35ea0fdc535100a165473a41cf802607ec9a4935d26b6087c35589492736) (ReplayFast.packedGroup 6 0x3448488e510c7e2f3457c8a7315722ecc96c8fcf05e6070c04b82ad05620d62118cb910f0a47f458c422f923216fc6648bc10076039450a86470c7e16cc4d3822f253a4b62117c3a7107a4b7c4568037806e3462072c91901ca47f45d140e5978203945e68be5235616ca072c5c310a617345e082f3289241c49b940cf814a039467685c710a608c42ec85c901ca33b4052807d019e2f943f587e90b8e172c1188b7d0b2a2cd4117897d163108be50d88cf01ca33b405285d90b8e172c1188b7d087a08ba2ecc0a501ca33b403e80cf17ca1fac3f485c70b9608c45be8595166a19046cf459599da2ecc3da8af9157252541fc82f906ea28548738d51017e43cc6118595081a2f022caca7315720ccc5d18c6f132908c606780a501ca33b42e5834b04621f8c84088a520e24cac3ab8d0b0eb2418c2ca80832679172e0728ced014a4ccc5a745c981d651222e3c0a501ca33b42e1cbc10b67004c01d8bea875b23cca3989ac869f312419b8c4681cb033c1d68013174a1f8c11880cf075a170c0098bbf069e0eb40098b830fc608c407283ad002616cc06785c30b8e189c03e8bbb0b8a1ed40a78335172a2b1c77284cb176e1d0460280568b8f033c1d68013014a0ccc2e2cb8323fa0c9a2e1cc49188e064c2bc81a68b671f8c1188d65075a004c19a43ad814a169407280cf04620294055932a81cb02940728e531231039605283ad0b66170c11883ad19c2033c72f9035014a0ccc23f87e300fa359467d8b4f17ca2ae45c8823901a22e8c5d98beb19d61fac3f4859d1842025450a89ad1386269c07286fd2c222a8a2e1c3ad19c2033c72f9035014a0ccc67c8be5265603445d18d3d17d516fe0fe8bc08b07160c624434f869e08e22d9ccfb2655033e4a580cf1b2d12663ab85070c2e22440c78f58819f02941d8863f019e31e448c40cf8c7e0ea41d880a5093240cc067897a8a772e3c277c785162d126600983b1066908c6052853b00262ee4052853b00261262052c8750b7e08c478180a50c8a20ec1d785c5115908c63f385cd0b8608c45d684ef0b8e0c7c2d994568b8f21d46cf8cea8b8b23b452a87e70b7e2f8c5768a67155a4f2443a87e32cb61d649998ceb03fe2d24a55809084631f9c2e18b130b7e2f8c9e488751b3218fc0d48ceb169208c471a8a548b875a4c3f38bad0a9a13be2e687e70b7e2f8c43a807d0c3e191c7248239292216743bb913d09de386a2d9c2f30b6516fe01d85b38fce2eea2d2c03b178114eeabd8bde89331f945dd447796862f3411c898c87fb220c76c439182063b621a2c34513ca197c331857f05c50d1609b8c828427020c109931283eb07740fa85df0be60d0c26f888283bb0d140ee834885d71aac1fe42df818e001484742219b260bca0f5c30b0721077623b8882820b245c57f40e99b3214ec067c6e703ba18ec676854d1a0636ec420883b26660dcc4b5849903f6141c2d285b320f6041406786670e021a3430b80df01e2571c171896303d608843d885d9294a1d6417b83210fc62944175802101d22df46448b7a81d3025c0748b19157a29f458b8de315fd03a6190809701d240b45f582df1699033e6dd8ced0c7621040fd85b320f61b9c0ee84990a0e0dcc9998d030a9a3b9c06780bf01ae033436384b705c6258c0f587b10bb2529417b8a5105d70c8404b82eb17d62dec58b8b4d05be40b2082c63b0a9a25ac0fd86e703ba35ec64c81cb1065033e31d8617020a033a2d9c63b0d76350c0828101019e3f9c9d785a9189d16966ec80dc8b2b410c3c8458d90ea25222c4c0972902003472b435786ae3a122bed1ad10b515de0098bba8adb1b5c36c456986362222292c1371869143e36186c705c5142e3148f7e89ab1b4436682e28607252404b421186060842230c39908810a9622f86190c2a03c4152445f98321a6a220c0f3182a4424282925a8773117c23082e283130c2caaa40158772062400a43b9a8aa062400b43698c6a11021b0cad306d106d61bc82f921c1061621f8500812f0ee40da8b370352025c5b38b5306c22d540c283b916ae188c2858b5b0d5639444e289c1134e369c6618f0111e6217c26a84ed16c22d743ab8d490fc630cc5b2450b836a4ccc59b44f9853a126e008820500561cfa0dac34b06c22d540c2849b163a366469c83a916ae21045a9861f0c8e2d6c2ce81b516a213e44498b670d5644f444789c5138235244d38cc316ba31f46d744f9812e22b20dac59d1082187c1b08b55030a338444d8b65036a2d9c72d913d16ba13be04a89c28937126cb498706893713bc5b2905116b60d845aa818516ae35345a9849b0b3a2d7426a8b591c82004c66584f916cd126e1b084ef16ca352424d44ef9342214c0da836116aa061427788ed075e2d6c5a98cfb1b2e18b42ce8b6716ae13ee04a84f9938644f2277c853036a0be418f836116aa06145a8946b06ea216c1948a1503aa269c3a084cb09de187c31f8e4116ad13be2a6870689d71f8c64444d18c8a17ba0c2c1850e0d125e10291bb0a6e15e46a581a6830b06148fe8b5486c347f438341858b9a0614373945116b200ec6a489a0830b2d6c0c2897d0e0d061658e8b5b0772290c5648a89030a2d5c31d8cef1b7607ec5b38b6516b2350c06f8d0316a2125c59b832106ea0d8414644978772496c5068706830b191c5a986230b5a)) (q (ReplayFast.packedGroup 6 0x3d7c022895f1a8a0bec8ed859b11c2241c498892103b60124195838503c20014092c1b928650126682884923b60fbc42d88c712be0bec2e880c112ee04940bb804884bb341442483ef00a2214c42d8667118e152c3d88a831ebe01144af8d4505f60c7c1da8e21065e0dcc1c2802102a23fac46188e111ba243447d893905be17440608977009210c407d8ab926e62f049a0911d24b63ca488f8bde81f7112c226828704b90126a9b8d8900920a1a028c04512be3514682884907de0bec0098051118e216c2a584cf01f632cc652832b14c20a4446188e1121a24e45b78f5f03b60274092806b086e08eca9b41db90920fbc17d83bf27ea0adc11d40fb87062dba028c013067a2ef41bf889d0bb2119418d85691b623b74028889d15e6561c17140519a8a0bec65988491a0a2a0c02283ef10b6231c2a58a6100a226dc1958ca506fe1b9c0098a9d0cee2d045d28bb9018203ec39381db06ed15a62b4857688cb15a40098bbb08ca0dfc44e801320b118263e08b988bb322741b983851fd6176418d846505da06c425645d986f222740098db1168115a61f78d051ebd133e19e85e689772ac45358c2687cb222c232856887031e045c1437f80260cf45de837f070a0de47f58b41046a40da1bfcd051092004c5da8f6d14ae214c1f7885b029e1734463854b008a257c6a282fb194a0cac14888e111ba24e447c8f5f05bd0cf611b8d05118e0cf45554377852249940344063867a01945e0833d1a0a214c6768062867b08dc0328d05002650145eb4237867a004c0328237099e214c322864701a10cf66828e8500ca08dc5e08ced10a619140a743378af20cda11bcd451a0a21041b988c7046e3292032c065067a4204032833d0c82011c6a28d05118e1f043d88b731b0612ea19ecd05280a341446387b107de019402383b5067a2dcc5b78f5f03962dda19ece5f00cb34141f783b5067a01941bb910117863d7c4638bc70f6233421bbcd052809019619e806510ea34145cb94051a0a21241f7885b0cce231c3d88f6d0cde293c0228d4505f60c7c1da8b990e7e0754197937b150644749cd88c303ce23ec04c80c6867b23b40238d05280a34141f783b516e6231c7af87b119a22dda032c0471a0a2dbc476885300c7053c7424061908217c41b98f46808f3414857895f087236240a38f950a9654dc17d8a2d008a351442483ef008e008404e88e111ba236449c88f9120e031c2e8812500d60a1c4bb404980d60492023c32b065e0e0401181b911c230bc2ec404587ca2b546828047158a0f9456a804515e2351468288c70f621f0457284bb06ee47f455e404790920fbc463885b1ebe2b743d8866715da16ec88e9462808b341402287b1118d011656e8049008a018c032804700c20cf453883e515aa3514682884907de231c42d8ab70cce44741bf85bb06f20814562437f8e6e329219ec3e515aa3514682884907de0bec56e8447118e216c3d88667067a000430584bb0b7617d426f806500c601840248045008e0de41c18ac5159a2b4492d837f0c11182e05f906d065d0cf6682884907de216c33388c70f620f9456a8add0b76190c24f95ad067a3f9a304c76f146112ee8368ca487cb3414742866b15c2111c1f28d6d15e10f9656e866b15c235141f782fb07ca16b42e88ad9065644541bc8ac487cb0f9417d83ef1a0a231c3d88add0cd62b843338d45199621244bb84bb01820cac197837903aa1cd45628ae5222a2b643a286250d3912ee42482fb12ee34144638add00c60184022895f0976242c49a8125050e4fd225dc84905f625dc55e87b114ee28bc0238d4507de247c0348e211bfa0de45668ac5097622ec396872915da2ba488e925b06fd12ee258872724b60dfc57440698e6a01a21f2c003088d02d60098a9c80f7228c7f6401b80264cac00983e5278601ec009891909764ebc33d81f1016a006c39f44bb802624643a584ba8bd342e417143e58026246400983e523fa4f0a1f2c0132786004c4769693012901ee00983e5002201ec05a8be887cb004c2f489190cce1cfc0f88c63275e480c5f583e500f62fa21f2c0130e7a0bcc26583e5142a269cb4992d88bd30dcc00985e90c1207cc48c460998b20d222f4c373002601ec5f48919107a332438585e902e634643a580b5004e22b213dc6cf04f6426433145ff9a96069c32e45e58e7a313c3ef45dd80221cfa2ecc92103c1172eade886a8b9314bc3e88689295d171ea3f946906d5170e33d81370d8237821f2c3e516cd072e39f802b0c8a16ec0098833039602bc465897a8b7f079c0f8805f02ce54aa2d9c6cf026a198cad78344843f41ec179821e8b4b00448f1853885fb289c74f8a231b4e269c78086211a2a455c64e909105fa402a29cc6cf10650f066a480b484c70bcc1e0409586662e8c5d98b91179a02d429c8beb01a2070c1318095138639447e7859585e6004466844f984ce0ccc5d18bb317222f3405a853917d603440e18263012a270c7288fcf05e613e20e1c1c31f2d1606831879083eb03640fa453982722f021f2ce8516690ac606685f084631ea43d685810a7102963f180a507ca1d5a0e1c2f320f504562a6935c816b169405a80e59722404408a40b597ca2fac3da822f166a039450c8e9f142e278c7588a15134e033c03e8bcd172216743c28821163202d430f82311746) (ReplayFast.packedGroup 6 0xbc0238ff685e300bc45b42eb805e22d2174c02f008e308a16fc02f008e23a216ec047005e239216bc02f008e2312163c02f008e237a038c02f008e01c215bc0471185097602388dc83f3011c62b41ef808e23620bbc02f2015051e023802f0ff905165b882eb16d904e609c833e827b1f8c1f84025804a215a092d41f16c502d644180b481d70694078811a802b005430c40cbab8e185a05ac0cb068500d61de83c3028a1f22019d02321b23992018c4af05420b1a017c02f028e2ac2017ca91005e47f40bb402f805e1ddc552402f81d62a6454a8623005e2a341d788ed154216740fc402f83de2a04019802f154233b4323905126662ae42a68ab5150a13dc53e402f824a2aa4075847f06a22a6454a8623005e00c401a86e70b3a04f428c84cb0e7a02d455c88ad0b221f2c556413d8062261c6d086db027907be0928aa901d62a6454a86232cb60ea4550859d03de07e654a80eb1532338467d8ab5043e2ae433584fa83df05dc0aac3a9108234e4b2d83d304a6301468c81f3110e0c34087936d0abe46d404688ad02aa1f7a0bbc78514f903ae0758aa50eee2a42075c0eb024a06a455440eb953a2a146cb8373024a2aa4019803100262ae40fc8ab5108a03ac1d183a702ee040c11082dc81d7049455481f9156a365c1b98a810af6254419e80970442090418c969301d505de3f18d3b07f9051e3c08a90827b02d455c4129953e12da092c76b152103ee185821d24be0e3456940b195262efa047d36f084d022e4588b2880f309d41368133025214b402f40658eae10ac1658a7a80c34eac178405780ae200c3ac82171c06019202bc8030762380c8b28d650eb2085c03091fd00f2004c676814f0eae022c7bd84cd1f5204f43d88057011b1d0425e8c988117004c0a78bbf174a004c5ca8875066640d44018759042e1d5c276801301161a9c5db92a308e20b8c75187a50f5e09040b283c501624ce47778e41134e28544428ac307f243a2045c601075a369c61589c50ec901e63ab8583069d019640187590eae004c7da80ed1f521ea402e83b680c3200c34d856d0c7e1262023c04704ba2bc418d8176808f111c43a8125157a0974578807915ea21140308ad9008e2b0466483a71c66187c0328ae101f622b40f7808f138210c4661925f1c7a21e45628aed0fc6112456487571ad20c342028f99098a02c41a1406584ba2bc40928abd008e25f45604047824a2af412e8af1008e2b146bb864704ba2bc40928abd008e2b146bb861f00c22b64223807915ea211443a8ae101f6023c4e1843100ca3b845644047824a2af412e8af123fa011c566806115b201e457a844704ba2bc456e82f315920cf45108cbd11da2b82023c44700f22bd412e8af1024a2af4045843f06ea49ec4b88047159247f40a34061824a2af412e8af100c247f456a4061888e09745788125157a0184570863b1aee2b146648ac100f22bd443a808b0b9a2b746a182f301be340c1908acd06ea0b5a030c25d15e218fc12e8af1024a2af40308d4115990186223807915ea21140928abd04ba2bc404582b71aee33245628ac105f210fc1ba808d07f225cc2be894715ba199c33585c100c22b5215bc25d0c7e2bc203cc447024a2af412e8af105be449c670884115c22b3430f82b7158201e45648439109a023cb498ad8811f022c04781ef1f12358215bc25d15e20b7c0928abd224e338418d8ad51082187c5668ae10116023c1748375158a18fc10e8ad115b207bc2d686fb138a369c15b86008637049455e825d23fa2bc2174c125157a097457882df1082187c6708acd224e2b84223808b011e0ba456c81ef0b5a1bec4e289cb1b4e233c300955b09da10fc60a8ac485d3049455e825d2d262bc216fc125157a09741d88af0856f13b4279875b15d104b6096805e851f035c25b41ef8d56111a0f2c1e503dd0a1e425887c84cf07cc0ed425d8f022b420f2d20b03ca04ba0f7c0d9241607bc925422f86260a3a0edc30b08364bda0e1c5b90c8a41e42e981871da102361fc808c82ef32c456e414785e62b72092c78515a103ee30f8ae115f25094355863f15b103ae3a795d081cb45f417440d180924f0a053c2ef00bd012607289190a9a19140538919265601245f580eb0781029e59a8bc11232006c65882f3045e0a0c70188331106025629b8d4b0345014629b82408093187c4298ba3038603440248b4f05f25a4c5d9809516fa0fe46f28375142a0ca44d381d521063902024c853073601242c782668093464c27c88ac808b190c31e94c6800b00142e68d0510920fbc028885b118e152c54180451a8a0c7c024825d0046029c11683851292298484a40a78092097468288c70f8221241f7885b15063d7c4af81248093341419e88c70f621f0442483ef10b600142e6854b15063d7c022895f1a8a0bec5358bd30e7e075419781511186238447d893905bd00166828045067a00145358051173e166c49889071092476c5f483ef10b6231c4af8d4505f6000c053832f0ba20304024897701f60efa002cd0500a2231c3e0884915060fbc7af885b12be09740028ba300060496053814727ea076c0dc8e131269029e0118d05118e1f0442483ef10b6152c5418f5f008a257c17d88c311c20ddc4868921127225dc0f081db014e0492002c25d0046341446387c110920fbc42d854b1506))) (q (q (ReplayFast.packedGroup 6 0x9d404980ed08ea200c3b84007800e11b45d24007814a01246768bb50142404c00340a1879e02940248893177e0fe407b8b41014228544a3805503aa269c6768bb50b8a1dfc5ca4007814228544a380f716820be41e780a50092224c5df8ced176a295c337814f0cd619c48fe8b0b07ea001a050c3cf014a01244498bbf07f233b442d85c5029d001e15b88fb05f20dd41fc89471aa2369c6fa805521e6031c0eb80070142097a07bc0a5009233b423f8171174a18fc6bb8043038603da0b8c171200a2e520b8c5f9079e02940248893177e0c7c6768bb50cd6379450a89a71e02132c5c1875f046a1602052c0a510ea11fc1e788ad02e211fc1e780a510ea22b45df8a570fc61fb45dc965b0eb24ccc59381ff16820b0c048417182e22c2c0528bbf10ea41ec23f965b26662c9c5a082c31d2905c60b88b271992029443a847f079e191c4564171a3fa2e540528bbf10ea41ec2a696930c3e191c5d28171176a053c7e78de5141e330c69582bf195102960528335074e221c1e740a5814a11b6b498334814b248c5dc846d0fc6033c7bd87cb014911b64918bb910ea0f3c44f8fcf174a2c9c5da847f066a0ec42a691fd0c3e05c42368d65182a087422e858502121a8a236c47f16820b0c17c8375217a303c51184ed1aa232fc3ad445d941a359460a821d062616141b78d491ec10f3e1e78bb9107618fc1a843cf97061dcc8fa8b0a853f2c2c83d80b1125a2efc22e847108de11b45b782e3168220241c08bbd19da015c48d80930f5234641e78275164e20cc188869b172a333c5d241bb83760902124c2490e7d0a6614c829e83eb19141d481f487e701741f944fd874a4a1a0fac0d903ea14fc0974475900a1eba239c08300fe36a2235c863287e30e222dc083106647dc73a4437852a518a196c5f509c243d217fc1a705c64e7444642cf931e0ba214ac12f0b72088c2a342878a0a3f8a0eec0d9074a07cc0ee427d844e04ba13dc785170109963c28b0c844f085c3f7420b83e633241d38c050bd607720efc47308e9066e06b8168831f066c1c641878e7617d208cc7e30f52044606789d8809b020c1c983b91b19003e2dd8d690416063c00c8137009a214c342803b1bc20bfc007404d841604440c78019009a170c09b807f0b76004c0ef8265050e1a9c0c9818703220bfc34f82f7052a089c5108d05023209ec2f74119a5b6199c27d827d0bda046408d83b10085089e009804925b6274416781fd044d0a5632281de844f089c673428780fe04dc10581df04ca004c08885c3009a063c00c80810b76378433290090cce3a74738831105ee09f4322801325b613ec5078cc3156e01242dd85f3017e0a1c1148145086e36bc47b8b28850f004c02489d103fa1a4213ec04917c64b9c599808916f62d345ea828706ea191451185f3128e02fc196854d27a109962dd84d5201248ca0efc20b026e01fc2dd81df09aa09f2105c18f0b762bac29b8d4b240609b49e282a72141077e0c78019026e01fc0ef831308d61a7a0efc01325b604442e1804d031e006409b807f1f8a09940ef869f03263784333820b25ce13f2105c4fb052a28520efc0130b86013408882651f8a4b6c09b816b010216ec17b845b0d4e4b9c11481451bc219943338e9d09f628544a38d3f285a20dc30f81df151617cc21f80bf0415116e13292db09fa2adc22d44fd966602245bd8bb117d62f2c43e8cc5192d116e1328fc525b6116c27e81df166a4c6c5be44fd9f8a4b6c16794b5050e01bc98088371e7227f41fc8d0516e2291c0a3445b94460a5669f9301106d09965f4849917ce0994a5e94f71a3d04460d2811084f32f8459783791691044622d81370222378434194e32a560a5427e80810b76199474e8407032a1294085c10b020217ca088c4fd08b614940c78019026e16ec0c385011a9609ec29585f50bde09e490d94e3052a04442524501830e116c09b85c30d0a480c341840729c60a543188187094a0ebc00988a689fb116c0c781370b7614dc6a590bf240609b4a7144fb956e215a217c0cd11fd063e2dd8164809b16ec0b2818f009a314488e826d2405063e26f8019031e04dc03f869f061a313ca958279803201fc2dd920304f2352c2fa90a10a56485c0b1921b085d13e62dd84df02c9063e09b81932a5613e46278137032654ac0c785bb2712137c026824112c623fa27cc13703263784a9585ed189d133e1da84cf0d9e2b6c4328867242e172439e827b09ba04d2267cb63099e079c6e344f78d9e04d433144cf95b6219439f44c582ee21f225dc85712a61efc3de81ee8933179ca2544659fae2c54b078b4a868b16ec1a2444b83da1e4a1fbc3f71f6d0ace1ba828d1aa20aca223c2eb03dd110e16e81ee886f294c5d884031649011e02384ba830b011c7f8402f805e011c0c242fd805e0bf2215c02f008e42d21a9c047005e0d4a048c02f008e024218bc047005e0c5a1f3c04707cd109e023802f0a01100e017804709f9082e01780470415096e023802f04b501d6017804700e9097e017804704bd0fc6023859a878b011c2a143c3805e011c4bc43c1808e31521d6c0471f8d0ace017804705650e3601780471ff90e16023840286ff00bc023844286ef011c0178d8a851b011c017828c869f00bc02387fa82ff00bc0bf433d808e425a199c02f15450ca60178bec8637) (ReplayFast.packedGroup 6 0x15c00ec8530b9a087c1799390800f114c00385cd0b2a015a003c00708a6043c02485cd00222f1c42987b51c7a015c51082f31a0a3c2c0a18066800f18fc71a8007170a214c0ae801d04c905760878bc310a62074b414007970a173c5948b710b9a214c003801305e601244568097107a00144b8902f2d4d053e2e680a0816324bc058413ba0a2009a099c9a31286412208cc2f300ad02ae0558056822b04cc1ec40ab85e632c41cd813b0462087441e93331c06053c0d188ad03220cdc8994027804e532a044c7f5040632aa030c3330df5009e0878119004e2dec03092e30156596c99991fd16661e448318b4d01122c5c0ff84df05ce28042398bbf07c647dc1108b6481572efc1798061021e596c323811480c3043c0138061169a0296456900080c3043c013811925ce2f2c5bd8beb17622e3c1a5843f01562ccc0528b1723fa4eac10f8dad00c236ac51184ed17ba35448eb875a8157043c0139652814b009c08c810f014a02ac5ee40a5845a591a013c0571cbe23b465882f3021e087c5d08beb02322ec45e580a5166622640ae93d9058a13b43488d19004e050a0aec0a516660e8c5c781b309dd02965c7811919620c1408792e717960bcc04b821f27562e8423f8beb001a0a0c05281bd1aca087424d87f922660aa4407918e814b025c17d8b8f02322ec4311810f17d601b43988a6f169a4f6465e82c5014a288c512817709da27046d386690cda1d6c3ab86fb0da607fc3f18333030a0b6c12b82c082335a4c29d40a19962015a045c08b08420a64492408b99da004c050917700ba154caa887a7282a20242b682e301e2326a00fc30f2395004642986a700ca002c00f8011021e3f3c0b982f30552046404583a319ee448c0a181610e7a1d042f285af0ac2198462e815d18ba05d4286818900fe168c36a416182e60e8c8918161197616a42ae84bd21ea017c135869082c3448c367865c82bb02b405a84a30f31050e0b982a905e634642698c050b5e220c26e86a528e9046600f810f1f9e0bcc04b801102e6002c42982a90092058403286a7000a28848438229072e046410e892f037a59ba08cc10f0092007c7e782f3001a025a008c01102e1007e760801e8023002c008401f80ae47f400980490b76002c4a48097003e0044076cc3b0f35007e07680131292025c2dd804925ca1d9c3d592d08023072c968400b80ca1a9c00f8fcf0092002c2dd81d7002217740a1802b2d6220cc04b852f110616fc4a4400b8d4e019400f8fcf05e6071c08c800b19a1046603286a7003e01247e782f3012e071c0458005144205cc41a885325a2053c0f49405141e25741188229131a05743f181190eb108c6497820482bb1a9c032801f1f9e05cc02482f3012e001451083ef0892263411a87e302b9071e3538065003e3f3c17980970092211442983a30416220c2d292d10f82071c1f0841921ea21642978a0f12ba08c471d86610102510c09181890dca08a2118c6a700ca007c7e788530416220c2d28049038e43d429783e102e614e417980970cce175463b89af0f5a1f8c9128ddf1dfe08a2105c2f3029e1bdc8dd8011184a1cf20ebd2d103ae025c43a8fcf10a61a9c2dd88330f82082c441830b0a6e46ec11486670d0611242758a7a84174b440eb91fd03d3163404b41d790ea3f3c35382f3123a16ec13681d70ec24b920ebc1650a6e11d424394fa839721d47e781fd0ef203b20e3c06510a61a9c0e381fd1b85071e0b982f30746053c4418341106614e40e38546829f0f348dd406580ca015a00ec20b003901960328853002622b2032c10f00c903b658681c31611019602480650f12033c0f48097029e38640a240658d4e05840e580651dba3f3a032c16100ca070c0f48097028a004c02481d725a210e41f48849107a0dcc07691f51611072e0b08065038607a40878fcf1b82072c658406582e207a443a8fcf00ca075e008873d03ae1cfa032c1e910ea3f3c0a78145012e214c70c87e31ffe1d641188064846b21d47e786a71c1e08d208cc5d519760edc08c423590923bd41df42318a5e48da0e5c011039507a602b8e8105e505865e381c31759053e35387b102c21ed43e08bc717861cfc39e814f03af075c35381e882c31ec435387b50f82070c5d68ba902c21cfc39e81d703d33f3c44496b1101245220ebc1cb2d65070e3558171821e01220b0c6a7175a053e0a18fcf111a2224238880905fd050e17985bb02c220ca087c01300ad01462dd86852b5604c45578051068901ee9158ce5139a01ec91587cb05c21cf427084df19aa11141188a6d052e390a07bc39927de0db2076c7c105ce443a05bc7f305d1015e02b856e8163398c0f440a59986368443f8f3d11e502862dc863722ee2a7c3504057866a5a4c02b4093889e29a202bc3cf00ae2dbc44d88a51f9e2e944508093029e2e545da8bbf20f6050c5c1409380ae397c5b740579706001c59381f5079e0294024847f1126001c5938327003b0e9c0f98cc904a6043c0aa92090692220c68c8741054e137400e87de800f0f3c052804919da2ed44498bbf000e01f405880a1172a053c19a822d0762576402b829f2d262e0c5dc8093174a39f439e8ccf045239c418984c1016e0daa050c3cf014a01244498007016201f418f80a100ae024c39f873d03ce137c120831081431eac09785bd0fa6)) (q (ReplayFast.packedGroup 6 0x35c925804f01e2161c37040158b7205942dc8c3b0116005402f819301d214b485f805681d302b4713852d2961005604585b9187618dc028826d002a17bc7738219048212fc9e2401580a216e431b808b002a104c136805d01d22a1c12093c518a2120426186a10c3218540858701107d03a602885b90c6e022c00a83cb1c4e4f0200ac26d07ae0f6c12093c518a2130c00a408b8b7230ec31b813500a2087c05582370f421e7c4da83111ad205941ed825300be30e474582a1004e0404333815d037617cc28280bf01d2022c1f9804912ca19344228c9b03a2042ca41415d8c6e16e425e80e90c2a19341f941018c6e16e42f78ee7097a03a430c8615020203f40ae9665107d094e02c9151068d04d60288f99026a08c402b42378ac2136211ac2c912c908c6139826d001e247490182e30afe3c2427b83d523a104d60288f9900ae04d435c8240826b389c09a83de8433389c05683de80a301441e882191c4e088609a8056843330ec104c5bb00ad0146028805683a330749a841938c6e131a028c5bb187601442dd81c7043214d49018665032657f2028c5bb1876003c0098431043e11ec87d80510cc614dc1044051802601242dd8c3b00a2009c42286670cf6480cab781d107c245cc42d8fcb141e192c661887d0022571c64d421fa00a0462104c12f0c8a0ac20e6c6a70dce48540e6805704120bcc01d904b04e220ca104c6a70932133c2e088730412197a0e6c1cd11262de2105c09716c508160248be88407104468b87d10545027e0798f2106e100ae04f802a83fb0e3c1858d1704d609820f5c1850df507a689f803481f308743bd83b9239a44cc92d80f924ce49d20f2c45706263ccc1b841d786661bf20c0c1810955073644b8cb481230fe404882f926f9072e1ca83130b8d064e16a81930b0e0b8a096c2f9217501e6139826d00f20b8c29485330259029e4518cd50c1a129c0d780a6838f116437f41b78f8a110a0d9c89d07ca178cac384b4834703640f288312496105c27e41a19a1a0b741f841918c4a19cc1c1843b106e152462089fc83130c64acf41398d361872082c36715a501461e4868500a209042d940f5910603d2028c68500a2219488e40ab820a19140558840820b2cec7748b3d000e2d341318b4081570ec457f83af16720ea458d8645107604e45a68b41002622b40098b4f0ef22d1408280ab012d04e6322883b16821a1409c41758be217bc06b84e10e3504e632285bb0be200ec235911d019a30ec09c417383e600b468b88b280af015c1c08bbc82e309740db8e1282bb202c2b6414f8756319209ec66f0a21043e8fe8b6a820f07f402b4105846e2512055c4f92cc501d621f8403056602fc2d585f080df10fc04840639d460b2a015c09b06a9001e015965b000d00ae037806310a617340038ced0156001c0318ced009200ac2c4406f800e23b42e68119000e01bc3238ced020901be0318b2b10a6001c67685cd0f82012458d806f163e2c8451d821f0dce03a45928b270b5a188c72d806d05e619d4339809728d6442c70c8e01252e286c3fa86b500ea233c1c6848c80c7015c0039333000e1734658806301d20cea031c5cd05e6001c650946b012e1654658885319da087c02480cf00c628841668eab0a39018e2e688531a0a018c67841058a9a025c0068048800f043c00340a59e8a15b2029c7d90a0e1a6c94d861c8057173408c40078b9a001c050401d944e3a7c7288b8105fa2c82003c02b00a600744298105000e02943c8835d06ce20f44568d67060502960038049003a00ac08288530b12115c0524007803a214c052801d000e0124029802b0cd600440828397029e088c4208949012e0c4c91d85c727de041c28188eb027a1d5a0a7c0491a2207a2082c8530736210410e883d115a06f41b78e7501de04240b682e28057014c00e80070092214c2e6821f0cd640d40828a231442269c6828a1d10b61ec41f081eb1c3a02fc2ed81a10b564d5c179802b0409041602985cd10a6053c00e830b0022012410f887d0862210c111853900ad014e2e680a1035200762e6801d00ae16541798cb110a60aa402986a70022041439e8c4f14ca16bc31f9364820b014c00885cd00ae0bcc04b8161000e012402980110d4e173400e80570b2a033c658885305520bcc04b815d043e050c44c83150d22138c2d485070a7a1984a0382e3055605c44c6810482e31ac435782dd0cd6288c51089a71a0a342450e885b12a612ec1498a9680a7173400e800700ae16540678cb105e6025c0ae804910a6087c335817128b226ac5118a2107c20fbc4d38d05274e2874a33814302061bcc1d183430996014a0b8c66b156628848e48d0526ae28720aec61f206a15346cc8948803b015c00e85cd05e6025c0ae817111a20124397894b002105c60ae8007009219ac5108d05097105762e682f3012e001c429821f0cd62e1c0b88a21144e34140318e9f09f62cac72886a702ba00420b8c049168a1734179809710a61cbc008816100920bcc04b8b450e5e1a9c0e6815d84160ff200ec0070092214c2e6821f0cd6057402b82f3003a025c1908d051ac205c43bb8b4516e62ea418085c10c7e0af41bd8375161e2074595417185e60c8404b804910a6087c59d8b6917020c042e0863f057a0dec1ba8b05103a2c820b0d693129105763358a211a0a) (ReplayFast.packedGroup 6 0x4d600394bc8233001ca7b4115800e4d7a087c0072629041e00393628203001c98040ef800e4b4a076c0070575039e0038e0a819f001c32440b1800e22a2056c007162902ae0038bc88143001c5354097800e2de203ec007115d01e60038be080eb001c5a54065800e229a031c00717cd01260038b8c8077001c5d7402b800e2e7a014c0071661009e0038bda802f001c5e94013aa26015a008c2bf0789003e1208114801b1ea403c87a68017015c0038013001621149e1400b8052001e0058ec1001e435c013800d000e2e643bb803a801b00ac0138007001a00ec00580570b2a050c3c28b068017002c008813b002e001c676800f114a342c9cd4011801e435c0858049002e018c0058097004e001c59194ef172e00145108065206a00445ca939b1c7a1cbc7348283173a02ac333849680cb5a4c00b8027000e042c005939a80c7015c0078e5f196100ee007801716fe001c86b80268057435c007401b800a288461940179cbe003e0078075021e00ec055801700fa003c5b6800b012e00340858049197a289c74f801b163e28845b4859d028a189c37d8f1712be288c6d38321148e37bc05685ad22ae1b4c036818506660fac12b83bc801f20d4028803b0156003c005809707c610cc03e801b1bde0034056802b12c2288c1de930d1d5609543f180cf1e6e018c3d7402b80fa00340508065004e21d47e780170d621abc058803b0156002c04b84331aa2003c1ba801b1bde0f8c4a3832b005622e419f831b01ce2e4c7ce89011e1e4272058c03b0156003c1ba800b012e10cc00b83e3197a28a4467848905b2251c7108d51003637bc85981ff03aa3f8403a40a1807602ac00783750036002c6f78d51216607fc4a3809707c610cc03a872f1452028446791288143002c04b83b104960754710400f80ea006c00580a1165647f45918007001e009a056c00b012e20d442680508143006c712407d8216006c006800b02c2025a01dc03b0b9a02b4050403b807601f480281a9173502b60d4803a80fb01d41cd803b0e8e33fc050403b80fa0284085801700fa02b45c981c316fe0034076800b012e0124000803b1aca03bc21240ad80fa006c0058007004e0e7408580ad043a35dc6b280ef0162042460a836f0b0a142419b8f61270e015a077cd77043a0e7422e8e75021203bc12840ed8216003400d8b2500fa2c8c58f80170016025c024884d0872252416284ed182a0282056c00b012e003400d894880fb47f403ac00d021601f400dc01b00e90256342805680cf06740c7401b80365a4c033401b8036025413d8b08812b006c760815515cd006e02b801b053a304a01dc049001a002c04b8027115a001c1a88b6b17321f04700401b9d82004c024800b012e21340068017038617e44fc8a211a0a006c01388ad000e00941a886088037005c0e180130092002c04b800d13f2289c74f8a231b4e269c76085f9206a00ec6a4801b0b561b3c30084ed1f61006e01d90150bf240d46358833110614dc04a8e030036199c6318867049e563427e40958bf240d4348845b09da17fc4798667049d005e006801708a5006e0058094802f005c00d800b23fa003e6a4800e80fb002c18140678722015a00dc00d00cd005e0068b71004e001c5cb86450036005c4b8807d115602aa03ecb0d001610f404b401b801a009c00391fd172d005e0068007172e19140058097000a367c594400da02204ec003800d0a422c1a006d1fd19da01240058097001a29440fa8dc2802b00144a8400b802a009c0058e5f0159002e00b800b003636fc5ba407588d2015a027c1c90449002e02787310016041c00d8903009f20d4027805182160812027c00b009e087c055843f001601f40768a23144228a44a38d511a0a233c056805102020be46f2837519660244333864500e9040610f80ab087e006c59691fd15fa23c4a928c7a80a30144056800b03ea2ada028c21f015610fc02880ed8036002c03e952c80a3001c3aa8a211a0a3d3c1fd8a1d02a60f84005807d185a277c51189db043e02ac21f8051061a37e2028c87500360144005807d076a3a645968b2f164a28ec3928e391eba2c842a084f303de56243a9405180a203b400d87f081db0144005810680a3014408c40ad800e1d52028c0510032137c0fa8fda80a316e461d805081171a1c02b4051ab8e014412085b9085d014631b85b9003601440569455090501462dc8c3a809f003c013401b809e015c00d8017023216ec076404f802e370a00dcec10231005e8fe8118802b002c007c03b00ad002e08c82091876002c110808a8017002c61d804e8017022c71383cb07aa005409a87e300a2087c3d8800f22a2158461c805f0542006c080800b081a22940c080168203009c333800b19da103402482c31911006e028808b1c4e0f540079151187215843d88015026a1f8c2f6800b2cc6015a005c0270cce002c3508e3f0035003e26887b11c4e137c0808c3902c620ec72f830d004e30ec09a821f01560574676804900ae003c388943505c61a9c403823482c730ec00a81350c82015c007880f0e210576456810b8026015a080c1350f3e03a65578056811704d4028816501161e841ed82a722e6134426d805f02c61e3a045cc3b02ca013e02b823118a1005609a85b9011600540b285b90c6e2a7c02c84bf097a505430c8615041a)))) (q (q (q (ReplayFast.packedGroup 6 0xb2205ac30500ea02d401482f902c2042c09a809700f2081442581710056000405087b10e6204640318299052e044487787b90f6e32ac51189470f863c3c0ed411980520be404b884b01421efc3de8119051a01bc20189470f8606fc06183c2816b1ec400080b506460a646be423d889e0b72103c2890595052e2618fe4816b02d4092820b054605c4015807500f2028404b8433029600a40b083e3060a1cc43dc87b70216081408890ef1956288c4a387c3213e076e0df83c282970c1403a820b012e10cc00086e700f21ec418180630f6e20bc10290ef144628a46a888cf1a3201d410580970866049405080ad05fe0b9c4dd8a130296123c1f389112b8505c605a8305000201e43d8830300c6488c3478205026a43bc51189470c86076c2709559060a1ec405a830300c6000434780792446081409a90ef1446251c03a80971aa2190c0ed84e11452233c510895f10961edc3dc8731005205848fc820909e202fc439802901420f8490b848b0912045419882e7028205c20edc5f70bde02fc1d9874310e600a40b0823c816b000401fc7b10606018c01cc8a30631004639284f3007100060288335002e1ec400080290022478c1344011866a004403c81db0056064c0008029040e005c18a803f016a040c0aa40b582061ec464080b484d30cd4008807903b600ac0008029062a005c3d8873d0996081c1348371016b00ec2d68e41016a268a103c87501561ec4333866b00c621cc20d8206862b00ac0af80aa800300fc0c981db005601e44258875066a1ec4000820b0606018c00e82751ce220cc18a8240838b06741648553038902d64258cc312761e2c43c4001800200fe19a80170f620c0c39e8f7900c621d401f820b01de1574160805e807f01e43d8833503b6064c1818063009e43bc5118947002e1cfc0ea873d1de61edc3dc8d19005200ac00880a107da02d412e897f11aa08b4055803f005601e48778a2310ea212c3e1898b09961d1c024936d0c5a167428c84ed1e6a15942bc8a2313160284316859d0a3213fc35581770cce0c9e13c82ca85eb087436a404f802e3de439f873d10ea10c41938083009e0bd4105844900ea087473a42f581de454417a43278862005c39e8875064e12f499e85a9092603bc03a844904150c9e43a8f34862702ac050803b02aa1312188c1a905910c2616082b71ef2017a103c7b1040d036606c921483b70c8c0ed8335002e1ec404a81d990e6076466a41db8606076c03142d180fa21420edc09510ea1ec40ed429787c20fe4439806284d30dc40aa423385820c9a103c66703b701f44354011866a0c0c085801103b507f613a883283b7018c00b87b103b600a403e854f0626082a0edc0630f620bec105807d01de036643682b7242d02d63dc87b703dd007618f8155015608140778e3d0cce0072008c335002e01e406c82070416049405a8063005602ac008815f8c5a0122008c10b040a02ac33582fb00520e541808309105a20ac17b88270b620a5c4d689c31eca0c44119801102be0b4413a81a90bae3bfc2188a332256009a008c82d104e00ec0aa80110c0902d6092820b05f600a41ca841b2632076c0fe81ed016a09e415d82b7061d081e134807505f200a419a8017074210143d8844b016a081c266426981b200ac19a80ab00f21ec488b815504d20c8e1818062852f20b44158827144628844d38d050b62176c7528323005109a60858205222e209c00b840b10e6199c15b81fd003a38f206cc269066a005c17b8209052e082c09282fb072a00a46ce80d906590a5e10492ef00520be4738807484d30bdc19a80170f620254161829725de00a413482f900e90a5e10581250a2e0bec014426988ae0b0c045921b24e6017c1eb829704d223bc11043358e620c12193c2b700bd0c66436886b056e3352188c0df01e60c42189c2fb005221b468b82b710d50c4636d803a861f0b2c9ee8056814b426474e94790591014e0ef880d014a014a182c0790f66005a181c7b500f10bfe32b807506f602b217ec22306c10b462eb82d102bd0bce42283ac84c7115c13142e585464f92006d1eb001904161af810484a31b0c12842e180b2347202bc66300ad0b2e32e80568593197c02b416782ce015a162c53100ad0b0e341805685831a2c02b42bf8ca6015a095c12b00ad04c60988056826f04dc02b42bb8a56015a15bc68900ad0ace360805685431af402b429f8d76015a14ec68100ad0a6633f8056852719f402b42918cf6015a141c53500ad09f629b805684f714bc02b42798d9e015a13ac5c100ad09c6429800b1ed90996429800b1bc9096e17d825a825b0de40964089889e0222124c0190491098e1ca88ea84c31884172410586c6041207bd25b01ed095e1d2888682df0e7c0b741cb8772072a129c5b904f9084e03f821284a316e41b4424fa2e610d211bc5510b6908d62de849e8463336c0504069852201a2112c7cf2699087ea9f804884334f1c00b420daa7a00aa101d341040907d69ed820a83a32fdc03a41c98406002a0e1ca3d070610a20ddc66100ad06a626a8056833b199402b4193804e1dac024418f909a21f20c0d25b110601d401481638e5e00145104007800e09e20b0c0071f890576003846482ab001c24c4125800e0492023c007008d01160038044828b001c3014143800e339209dc0072941) (ReplayFast.packedGroup 6 0x15542af834d0d4e1c4c024861f0c8618f4022803b0022045c01340d382c2057410f80590052042c10180350016018c05381b106e657cc0698e8b000e299406e8a211a0a05c408740dda10e05c410540d382c20dcc10f80290362057402c810b040600d40058063014e129403f87b101ba2884069863d0a1e21a407540d381a62634105829d02e1037606e802881a71fb4069802681bb34140028a1d0416199c0b840d38fc61d5c3ac933d047e1d02053c16b05f21ec421881c7041600141f788c725320d645108a1521de34d4686894700f20b1c1748e8b121a24cc09f823b00d7426c197403580b205740b08373005a1f5420f803511461a54ab882ed05c6037406940358f96042c02c806b1ec210c410180071096058401681ab0222107c3d8815d015621ec5118a21144a289c6d3895f1d623a7c024859d10421dac16c8027029e218c01a8d3b1eb21d640c58217019205a201ac0ab02c2071c105821f00520be4050803b02aa040489e86fb006a09340d3875d0a8e41341654035886205840d5813f08fe05ac0c5819f0336243c488820d120e0cf436d8281006901ae08582030f96001c0b0821f005a06ac088841f0faa05741b980a7094a02ac16c806b0b3a0122040c84b210e21e40e6820a80d7212c3d888210486388a02cc10b09ca012410f84e50052016437382030f6205740b0837300d63a2c3e5800b00c6019404086a702aa09d4141819d02b60b2a040c59d066204fc2b2847f01021fd40f58a1d141e28646618e9f1ece0ccc37c41eb8cce19ac141802b04a603a402b938d18e5020671f88790506199c3358a210056001412980e9041501ae02c84e50b3a087c01482f901421b9c10187b102ba08b40b0847f06e6001c088884b00c2018c032876b004e07ac7aa867100d602020f5c15d0f62016410184e50dce05841b986a702aa0cdc13a8ea30c7208343358c89019710c4041c24f059502064258e3d1eaa2884512866f1a0a3ac454183c1104101ae2ce82f901421b9c035844f10f632245118a21144e19bc6a88d051d3e0a845418155020207aa030c84b0b3a02843738565010602043d8847f005a1f5420f813f035608d4121887b144628945138d511b4e3ac474f88210ed60b6401384af094a218c23e81cd019620a439682a100760404030913d0da61bec30282db030a0ab4070854106a50a862838e750af2117c0ff82b90c390186373803b02021b4c03040cb9096032c28d89950b5603a2121c02d083e1f543d8847f0862112419284a904160b644318821039a200211ac9e313be28944f490ef10420b6419240cb90963d743ca832513be0b644f4882080b3139405580590326080c7458111000e00b4031800b02c2087c01481b105f2020c04087b102ba0dcc065805d05de3cc4153832503fe085c252887b191211f45118a210cce3544682835b1ebe1004121864304a608d415842438cce057410f80290142080c10682a10ce60a6c175803b03f60a5a065c15d1d1600b40b081b101060dcc02f8a650b4215542af80cb05421c4c31e811783764acc7a181170e82090c36a42ebabb209e214dc5ad05f203841a6887b144628843e18d0504220bac54181ee848b16b417c8e3d1eaa288c51086751b4e1f0c682821121562a0c07084468197190c12985ee80b302ac0b0821f005206c410180810f6205741b9805b00b2032c16c89f50fbe018c19d8245233a190c022820d05e60a6c01342f381420bcc14e82a105060cd2122c245009239d4198433b82c2057405589f500c6002c10f81b1040618f43618337004e1fb419d84310892082c90d8f3305690cee43d8c89144a199c75887130b16208219bc5070549032e0ae81610196228c20f814e8197016c02c87df02ba032c0c9829b8542201414d815c81971b0c0c9880501950cd60dd813104150c962188449094a486c10542618dce055401d887d1a3e28841f0832507de3414130820b143a00ac098866703350c9e53682cb04f63352182c05f02620b2214dc3bb044e0a6c13c82690595032e31e8d3b0eb2085c34d80ca843f087c3c08074856b09a413c828304a30a841654249a436190c12484e1025e079c3a14249880e102425b41fb8c7a07ea079c1310335014e13d82ca807f0a0c3d340018f62000401f83050606018c029802b0326488c3478873056a09442dc80f304910ad63a382b5015a03b473a81de856b21cc11682090493518c6098e63211623ba079cd651ec2124a029c1930f6200fc182805301e6012419681df982a4cf439e413984f220ca082c29910e503ce3d88305060600040318053032609247518579013f0a641934053800200fc182830300c6027c0ef85cd0f62014c6c080f30d86187408284c106690416790813880a7000404f86c3007e077c02980190d363ad430e4053860a000404f86c3007e0c0c03181df010617343d8833500a61b54716810505690cd639e936d09c616a42ab913b25ad077e2838192813f0c1401f87b103be0cd4622850524b6027a19ac03f00920cb40248c1506631dac01341df800200fc181806303be3d84024876b004e3594196c7850159077e0ef923085770aec25f857300bd0c8e779829784420b22144c0050ad509a6149829d00bd076e15982a105c502d610e9132807f000401f80b4837f071c2544171826e0acc08cc3d91062)) (q (ReplayFast.packedGroup 6 0x82c05486a710f228845128d051d6212441e0804b00022082072c64304a617c47bc828e8153199c02dc0a905d6081a022c76b004e06c4031800b06e62a0c3e38a15142e283c6d38eb1198621e443d898d0d4e10c41a6820b008a208416c80dd064a129413c805b01c901162c585150a261c4c022863d0c0e00ea075c09310f205fc43d40d38012139402480d30286080c2cc859309ca087c01480632a66082c0b086e7001600440ae83730096001c0008c211eaa322450a8a17069a113c2288da713c60b5c1bb89930a2a144c35b86070a4620a43ca40d389ca087c0148063040654cc1058161001206c4024801102ba0dcc3b58143004e034c003800118423d546448a170d4e10c4758882105b2129419282490812037414982eb01cb0b2c15d829681bb079c10b824a81a7018ca99804b041502de0f382170311012e0d8800d038e012c20395f2809706c4134803d04f6486c01a805e807b50548c482e304f20acc165400d85060b848c482b48013080c27280630016012410f80290022058423f815d06e602ac01e803b0012012c35386b10d5e09d400680b705d2113c0498a21000a082c0698c890002026419840d38cce19ac01580a9028502de0b0801109ca00a403182030156057410f847f001600f401d83730012012c13a800d0d4e028405b86670ce219ac33781f900562a0c5078cc302862634054820a816f058400884e50052018c10180ab02ba087c23f800b007a00ec1b98009009609d400686af0d621a9c024859d00ca08b43b58143004e54cc1058099000e00046108c89142e283c50c8431089e3ac46618e9f05ba208437e893d05b2187c18a80e5095a129c30b827f01fa177a04cd0b9001e20140e382e3034a03c409b8194801f42e48f587a7050609f413d81c705c6486c007400d8d621a9c3f1811110ee02dc3d387a9050609f413d825501320d5c105800d038e09043a640998142199c338866f059207e4091800d0f8e4a64105404b809202ac2ce80630016028402580690cce19bc13a809903f20ffc54187c7141e347c66184491c7a21e410580790fc61fb401390b9001a0c4204cc0ab00c6002c04c80d2816f1fd405b40d381263d9c05b887880d3012c37c8d5b138627043fa87f31a0a330c5418a1d1ece06da025c2710ce22612004c03b00ca02ac031800b05f208b423f819701a6012c2008271033205340a08149142a285c50789a7128e3ac4661895d065e1b941058009028a21f43f18111086212a43d3827b243500260ea8cc3012600ec024859d0d5e1bbc13a80711282039400488210ed6050c3f181110e8a009c3d387bb26d9002666180930d5e0b7c48f82c703aa1f04034801703c224ec2f0800881a702ac03180a108fe034c37586b10d5e0ccc3fa844f19121f143e3818481a702ac031800b08fe033404cca271d3e0262066c0931ece21e43f9833281330124055859d0286026430f83150b723a3c9e08ef306e2060410540998dea09d4333866b005618e474785f11de6033201ec0490b3a0be405085f90c4e1aac06e8143007a393c37d84550cd6065c069802b141e250c7478a831ef23bcc39f873d013209740c281d509c223e4228805f018e098442a832e807b1aac06e8627138627046828cc321e200f4541809318660ba440d8f5103f1037678b8e6d04e1034e3138cc321e200f40498332807f201401f40cb8f4e09ec02f40c98a1e0432054c2091d1e0c8a053c5b90c723de4721817480ff330c23c8f1305d10046008814280d7038c070804680b302a4178403582621bc40b48279019209f402b401189ca042c101821f00520be402c87b102ba05841b980350016018c00880ab00ca01fc0d281ab05c63a2c1768007014e283c6618f671c7a01ac35381551c8a093c13a85550595029e031800b10b2043c1f081c7094d01fe01a810b00220194031800b005201643d8816106e601fc5108d05000a216410583e1037d01fe01a810b0022019405580630016080c10f802905f201640ae816106e63d9c03f82ed05c601ac12784a9014e1124105840924363a2c2aa80071c7a1a9c0aa82750195029e877887d00f21a9c0aa8e8b04ea04ac164406b8f6210c40e390ef10f634d410580790fea0b1c17483ef118e4a641ac8e8b121a24cc50a823b027e251c035407f801612bc2569173054e10c40e3887d085a1a9c0aa815904ea0b22008c03500c6042c0058203005201643d8815d02c20dcc0d8801105c60bb40538a2101a61294218807e81a70dcc0b087b1005200d4005810b00c6087c0d8805900220b8c0ae82ed014e288410180d30416112403f40d3821600d410187b100c60f847a78a19141e28548b9837302c200a4005821f0362016400882e302ba0bb40538a2105560be4204921b1d16156c2aa800721de38f41a684510d4e1c4c30f86430c7a0114106803b1a5626543e1872d0376011c09180c111c5029e682800510b2082c1f08459094901fe43d87e30fda25a40134011843e00a40b081b1006a018c085800b04060be402c87b102ba08b40b580a701a60f847a78a15141e354466180110f9a3a2c90d8159041611241ac818f1a1a423469a86a705be065449380df227e0d6a008c10b006a080c3d8806301a60f847a78a0f19860a9c8b9807f043e00a40b081b100160be40ae8373000e1f7c8778e3d0ab6) (ReplayFast.packedGroup 6 0x1a9c13a80e5056e0b0491c4067828a289c74f809f01a204fc03c884b0222000404e802b0156025c0509035007605542d691570092289c74f8a251d621674036882100ce1bea0a2c173013e034409f811100f202ac42f8145007606060b5812a82e704fc0a5c0170eee01220a2c1351d9104fe8d2842912ce027c04e81451eea1e045c28dc5093a18bc0e18387027d05160a28967032a0a8c06889fb1986052c3f382cd02d606020a5c967032a0a8c04f807d01a24f4c0a58b60828b259c0ca809f17f205145118d3f106e1e0c0e1837d027f04fc01687d5084609ac0b98afe829721f413a86a701ca0adc160805f005a3de42938948828b03440a582e510be05120cac09f00fa050c06cd21501b20b04016418d853209d414f80e483170dcc0038719021906261be8b4e83031e0c460417f84ea0a7c30a41498382083a09fc781106e35ac1c18d191641032e61c80ca820b04c4378409f813e02740828d490285041604f81430f96003414c8105007a09ec90b409f813e04565228078813f034404f811502861f9c04e8149012e01241058eab0872288c51089471aa21dac3c28027015a04fc0b5cd6509260b5417a413f84160004151812500ea04fc013814d03aa07cc01480071bf504fe4ef813f1f4d0536150808d1e69052604e8d6b234a1e045b48b53117a288c4a381fb193207540f98dfd1641027e08a8143054602740a68001009200ac01d85ad0c4601b4196804900761f9c04b820b1d56288c3b580271b4e027401586232bb2052460a84ed209a23cc353809e82930274015814902c3301468c855f02e5053608a8143013a023c6b5878116d222f45118d3f106e0e0c1be8b210dd22cea09fc51b0299045604e8115027e050a0acd5d906e1053614f829904ea0b2a09fc29f053209d409f82c9078e04c4910413f84560a6413a811910e60b2c20a936d1919045604e8115027e000403c803b005601243118205109616b4036814902861e1405682eb1ce105262d682050fce212c01480970142001c09a807510f60be45118a21144a28a426489a7128e35446d382111d62233c863910521e6206412f806b0a8a3d2c410413f80e635ac04e808f022a050c1758e71000e20dc4fd8cc30f022da45c5813f1675046601688650262046208ac14304560454024878504ae02b208ac1430456095c6b540c784f20a5a04ec10b02b6050c04e807d09ad0276063809d01fb025431c80a4813b02741028097018e082c21c80fd00520f8c03c884b02b602ac0a1803b1ac228844af811502460254104814f0bea035cb19409d821602745b4809d018e2d440ad8b7116fa03f40e18633106e27ec6618597012a050c0ad807d09ae05643538148818f056c1688142813b03f40ad81c302861cc42e680d100fa135c42882a308c610e40b082fb07c6000c608814d14462884514894712be233c6fe832b220a4d3c1de83f70372078404e892111fa031a0b0c0fd02b6070c5908b290c6628ac0a6415d8262053c06b85f482b7190c3478143041205d20acc20901c903f608580fc814b082405285f0829f015c84c82c8829b02cc06840a584120c3c05285ee82972d6c11c8eaa8293269452a8878828b46fc5ab4141858a094209fc43f21dd04ae05681178f0a0122087cb7d070e2c62086c2ff17fe025a07ec209012a167c03e91ed0d2e157cab240f1906208546ea40eb8e7a3de42708e4325f502ce1048095016603ac66a840b08ce21f46b086a70596154413d85ef0c720432075c0fd10fa119c078809510e60824075810f2b561f4409880e904fa0b4a087c87f0f02392207ec09510e6082435386ab05960b242aa80fd02960434087802d0262055c23385f52a5a4fe43ab410f812a08241658a4920e504368778bac81fb025410495ab14da055c52485f481e302541048873059221d443e887f08ce04c401695ab0eea37a2075c4310166025410488750d4e21f423380ef038e15fc074802d028502ce04a820910ea01f4437886b07c20394353887d104e072423381c30166172c66c855881cb21ac43782a705960b24643962281a70a0c16540bd80ae0b2c0c68ec48153101401f90b9038e0b8c09b8d32801f1f8c08887ed001e009a01cc27d0f4d00460028e6080131df4025400789ca002400380ab02c2004401c405b807e09ec13b80570596063405e4007801213940088161000e00ac02d81d90285016e00484e5000e0254015400789ca0024024801102ba001c16082b700be1ddc7bc8016809709b49e281c7057e538a003c04b02160024008815d02c2016c00485cd0216080c27286e70092004410f816108fe057400381110eee005c39e808101de21cc175936d1442082c1f0920f00ad016e2e686e701de00fc2d3887319aa107413d856304ee08dcaec84e6809713940c9400982160022022c4a109c50026272821f005200440ae81610406002402287e302221fb4013804b0432018c3e087a904aa003c105844906b1012e3d3873d26da03947bc868c808b002410184e500c6002c02480290142004410f815d02c20dcc06986670ed6050c013804501ca083433a867303f2012c07580a910f5012e0ae801101ca083427280630016012401480a1043e05841b98a21144e0014105804b00b6001c353829f0076188c14d83648153018c33a800b014208b423f8449089e))) (q (q (ReplayFast.packedGroup 6 0xba4ace81f880ff46940a181cf01a201fc41b861f1ff216e43c08b3b0166030e17c80050892035203fd1a50286073c4fe89fb1a0a35140028cc3189600840728781170a2cec5a980f100fe09c4061812d05d22e2c0fc8e030f8a056a059c2750c3e07d438482a4813f1e0404f4023998602ca010c021004635ca025c40700963ccc06340fd81ca046c07e81f882bf1ad4226818e80a709d4029415d9aca30541cc8f0d1f2104f6047813c82330464134413f800a28844a882fb089200440758f69027d04f60028cd680ff27f44fd8d05198609c428f813d00fe07ba0adca1d0cce03a20a3c21b100e116413990c2816b0d3c16e844f016501fe0618147016a02cc357823c8013002403f40938012024a066c00901990566004824480d30024034414f80120c4a096c00902590536004821081130024044414b801212ca0a4c0091cdd00960048024800300042f24145801206d209fc009085504ee00483888273002423c413380021bb2090c0090599046e00484908213000415440ff800216ba07ec00923b503e600092ae81e3002486240ef8012462a076c009239d03ae00490e081cb002454140e380123ce2036c00900d903860048c2c81b300243e140d7801234d206ac0090579034e0048176819f00244ca40cb80123c8a061c0091ecd02fe0048f12817300246d740b5801221e2059c00910f502c600080b080cb000403240af80022d32031c00100c5029e0008b7a813f00045c7409b80120ef204ac00910ad021e0048796810b002442c408180022c5a03dcb57226e2cfa01fc03f0bd1002e41b806713fa34fc002800a80af00240e882f900ae0fe4616899d21ce2854507809b1aa201866618009087e36b443d8d3502fa17ec18d40578c562da202ac43f0121013e13e87ae807300242008675018605ea016c03f0072142492d8e2f0271009e14f82750c2d0076165827d018d002e2138b508013002c000c0870256021c0288143009e021c02a8001001201e4013807502c200a400389f505f2212c043803b005616b443a8731014202ac0aa903510be16445118a21198605dc07180e10f86257c10881330cd219b405f825b0416027c00e4027810e002403c80010056050c027803b00aa00b401381bd016a27d406f8591015500b6043800900f21c9404380550286099c01480090222013c01d8001005616b443a89f502aa0214813820a8013021c00081430e62214c004813a8003050c43a808700f601e4024876b00ae009c0b0800700ea094c088800100aa11fc0ad809501d602ac040802d0b3a288c512815d1aa23ac41058077104207fc16c83ab01ae061c1254057810e009c03d804f045a01541c980ed027e06f460a836f0a8e10dc08484bd01fe17ca027c04f02c2032a027c04f00aa228c0c6404f8216032c04380b3009e05ac0c9404f8196021c0598029000e029c0c9808700ea0be402a80492bb21a6c0fe83ab009e141404680af0172571c0f881c50466183c02b814f023606ac646404f810e01d4398820500f2212c08880ab00aa1d6c79a81ff00c2013c65540a78b72032c0598639014e05d43eb91c48197021c0a540b3819e021c06580b3020d033e6e180cb810e064c02a81430f963de47018ef30d3608cc0d48326810f042c04340a5874206ac06a8120813f036402a840b005a218c0d5813102d1027626f8166810f01cc6b5808702c2259a043c0a5013e259c04e80cb1446369c3c080871ff22dfc6b591a502d630545c0958504b1021e0598b53010e2522065cd6b013e02740528967010e46940b580e4810b01540428131005a0c24077408780aa1f2c05980f90632021c11982c110ce580c17781e326da16a413c8144810f01543e5831901f202cc536808719aa107420f849504f6032c13b94872812203c07880d2814b35ac0528007013e259c04e80551ff220dc4fd8cc301fa516435380cf04661f5c7bc40cf8756576417582c905963d0c9b68c8d0356059c4dc8159019e4acc08d40fd92ce036407e823310c63de207ec09f000e02747fc883713f6330c052896701de291406c8e3d21de1a9c21880fc814b259c04f80a481671f2c02a80b304660adc08c40a58012352204fcd6b12ce052404a896700f602740a680a50c3e001c515809e829b025410480ef02ba00b20a4c07b00aa469414a8c15037a03ac05a9463097a1f5c8e2928c828b1e9ca4394090b0e14340ce4087828a01541c987cb1f5e29b466a841d092a021c8d483dc828b015420581e481f3359407c880503bd04fe1c9816d05e90466025828305c103f64318118813f03f404f40e984ea06a40744105909a423403b88b9060211240f440e981a60b2409b82e281cb1e046d24009801202ce02a840b016656ac08282788013015416082b71872017c13680088167015420588732b5603a413e82830f4609040e38748813f0274a2c809f045202cca1e407b80f60152059c4490165027e23b8b5a813b01544fa81428007000c0a4807680ab042c02a407d85fa09e202ac055013e01f42ba814280cf08c451d4055827e064c09f817300ce060404f813f013a00ac055815f027e04ac09f8075026a027c068807d015605cc0338145144635445128eb101ca289c74f8947013a025c0888001005601240ac859d1ca20bdc41086fb0cce0534242886f03aa0ce402a802881cb) (ReplayFast.packedGroup 6 0x40a181dd1ad500a63c088bc804f1ec40134023a34a050c011803313fa34140144033800220dc6b5861f011e0a940f9808c805300a401980ff0f62008c0a191a5010a02541f086671ad600d600082eb2402042405e40338052050c8d2802f1ad500c600081af053a10641d0950d014a00c441888830e0a01a2017c0011d16106408f40298002050c013cd191ad5008e0008143234a00dc6b540218002082474580db0bea137c07a40118022000439e82250d96543200dc001000e09e411181ed0eb23e0c08e401580020e2c03e8c128023082402e82c300b5003e9848b66801b03ec000400b84ea001a004c001052208240d7841901b605a42fa801f0139001e6098000800b0c7c000c10b000a00a4000800901ce02b4003800d040900260028051000a0024006812a8013050c3988005001600ec43a8001012e00a4050806300061d1c03a813508060a344a38d51012243cc4b8896f1a0a330c070826501ca052c09d8008801b000c0028d650fc600340ae820a801b0004002809700520a24031400b90ea000400280970052028403180030e8e002c03a813500de0a340ff894702861cc43ac80550fc6008c4b7400b800a003409540098f8a05442214005947a027c008800b001e002400081c302861cc400187470f022dfc59d8a4b05f210fc002400b821601cc00580010386050c00780090f022cec52582f9087e00bc18b8d3f03aa20dc39f87b100ad002e0058011821601ca005c5b90016050c00180271ad5002e43a800f0002070c190800b0c3e1e0459d80c316a5003e085801511a600040e18011001e00540198d3f13f600243c1801b161228dc3128191027203b41bf4015802a0574001401b80221e0c00a800302ba2c1a00ac011001e00040e18781027a2d4a008c00f00120fe400180010386050c1048d6b1aca30542c2933d03be313c3d880e30c3e04a4080400f821609d43c18e71119200362308002801300042144005805e100c4a38d511a7e030402a8819106e01844b74003a34a064a000c005004206cc0a18009001a00840028003000e06c40008067020d003601080050006001c03d8142800b042c0018007004200240558029040a001401d801b0255001600481430042000c00381cf0029000e085800900920cb4004800d0076003c0108143040a000c0888005076a01e403183030052028489b807505f2013401585ad00720124311806d00221ad401a8093089e288c5108c891aa2369c06c8d05029a19cc072825e806b16b417c80a100c60ba448480fd024e285450d80d9019e1cb4035805880233d543398158801b003c0108143001208140018111000a0124196829f04ea00346968ea3225a08840ce400d84ea3cd428281c5026e088417181e70425001600482050052018c083820b002201d40e781b10001000e0a18021001e000c01e921b000a003401f81c7023205c2002c03d24361f3c7458269035e00d2001c009009600ec0108747040a00a40318107041608b417d800512a228840af8d0d029601c41638929121a014c03a81631172000c08285fd019e2582029cd65037a08743fc82468097050c010800f0dce0024102802900c617e402581070416073c09f8074807b0a4c3e6827b001a00f2025c29f00a6017417087cf04fa0a0c0e3804a80a709d414f826900a60c12034c27d0595003e004800f015a002408b4015a22e041a007c0090156018c007802b0cd600840a18731040a00a4050847f002a00ec0aa9035003601d417c814f0072034c2278451019a01a40a483ff065100560108143001202ac031800f005601941028029039e01d417c8039002a00240318029040a0044105866b08fe01242ce862d00ee0c0c8de8e3f1912286435886af089e3a7c0eb40778756051c07481a901321ec412784311911005601487e31d761a6c00a400f8012012419680090156050c01080490b3a081401480a100c611fc03b803b02aa040400d807505f2003c6198a231442289c6a88d051d3e09c407286fb08aa03140c2400f801200a40a1802100ee05540318205015600ec00d807502c6082c02487e302223dec90d80090052018c102816304161674050847f001e393c03489c31382341466182710199003e0888667001e3a2c0d580f28037018c89b8d6504161f8c00d407784a6081403181cf00ea0054008820b004f094c063810910660a1c120401580c61f8c69d875902ca07fc105801500ed00860c980098216027c51e8009000e009c01091a520d206c40008142801300246b54067872a06c46b381cb04c608bc90d822305264fbc13c8140801328f40398027234a050c01081b100020134047813d00ce20dc4fe89fb1a0a330c23180bb01fa1e0459d8b8101260022026c2530522089c18e4001a26e08746b281bd182a1fe48128e75097a091c171800101f20132013c0210c7a46940a1827502fe009c28285072b8e03246b583ab05da037203dc1cf1199008604f810b147a008400391a520d208741b9807f00ca050c3f78547037a305407b8e750ff2413425e873d034e020a010ca3d1ad6304403f8bf9106e27f46a291a501a2001403d802113f6312c6618d0501661f7203dc34b226e359403d8b5b0fc6142a063c27502ca09f414340b39f260514059407f9ad6469403f83730882001a03fc07f147902ce072827101e2)) (q (ReplayFast.packedGroup 5 0x3603480088003000c0048027002e00043e687cf00890026085806300ca002c1058017001a02b4102801b00ea04942248009012e04341f482e7087a0224077897312e225bc12a8d511a0a257c66182011c3e42cc37280d701d6037c0ff81230146068402d8047005604bc2588059085d00260088017001a010c004801f0f9a3a2c3e78030803f334400b4009802e002402e401180c6002c055801b00ea08141058049002200ac335801d007605548278cbc803b000c006805e8023000c00b80110f9a3a2c025802d0116007c010401b8006006c00b401984d2007200bcdc3001b042c00181430032000c005806302860154017809704160fa40068125026a01d41028017045a021470c92971c02285450787e30fea1fcc0bc8d51198625741638071013624344948255020a013c02c818a802f018c00587b10f82015400b405f80be07f2032c00b0141018e0058062809b26642b84019816e09e40334007800e09e4111804c802700e40138012801735ac0058027003201940a14069804e0824419400181520002033cd690001019638c8000803f007c0004037806e0002030c4cd0001017e081800080bb0c1c000405b823a000202cc8830001015e3c3800080ab3464000405382660002028c3d30001013627a8000800b00141c2404ba1ea0002022d50d000100e62078000806739ac000402d81b60002014c30b0001009e1868000804b1014000402383da000200cc3a50001003e1d080008017042c005400d8dd20002005c027004a002c006801917fe008c007810f0f062c0c1f48029144234147af801b162500a600d88c0804f0064006800b16a20e1c58040258032044a011cdc300330004006800b06e6009c190801900464694014802d03e61c6468c8c05011a20c43d8936d0eae1d6c3f1821b0242322451086671a0a00940ed82ca805b002c006802711b61dd43994029800207740a140278002002c1b9830b0e32050a006cd6b005200348d280270362050c0008d19180a07cc046802f0266157c3ab917902dd00a601381a30001009e000800b06e601948d2800d0286077468c8c0503e6326401781330abe12f402f90f50eae0bbc8bc84a6801b00348d24023814e0df4057401983122df2007c0a7070e0202005c09f021646940a18039006627ec66189fd1a0a008c058801900960254042800f0cce0f8401480010016048406587e30d4e009c3d381bb05963a2c0ab801f04f1009e000827b2cbe4db438b8ccd0359002e0008007001609e411185b70239006600080270285002e000830b000e002c0168279048e1e3400c92270566060c022404b804600947fc8de68073) (ReplayFast.packedGroup 4 0x216000400380630016081408881430006025c70c820b004e01243c280510159000e0058143000600cc05687850002001c004800b0286000c01381fd007600941028111000a285c50789e319863b2421883d704aa07dc043872b001a14f40078060800b0004005806300ca002400380110056000c01381fd00760ed423f820502223d7c61091ab0236054c00282850516004c0fb80870e5600345128eb11042159c2748040801b002c0068075040a024c0a580bf059e148a009c00100160024003800d00ea081408889e313be28944f4814b017e02d402640038002002c03180070012050c0068075040a04441059087089228846448d050cce3d7c1f080110256000c000805500a600d2008c0030016050c01b812a801b00040018143001a00a473882790046088c0e9826f0da90036000800700c6002c10582050222003400180290029003670c80968013000408a40078002018c00583028003042c00180010012009c00b8007001a1f347458039002604c44f286f100ae34dc13c87a303390036001800b001a00ac00b8009000e01d400e82050002025c013803f217204dc0248011007a076c01c82af0de209b413c80188023002c031803b0156055405c866b1ab1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h45 h52 h56 h58 h59 h64 h76 h100 h113 h120 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2824,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,Z3861,Z900,Z900⟩,Z1500,(R Z2191 u59 59)⟩,⟨⟨(R u71 Z312 71),Z3245,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z3947,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1590,Z2359⟩,⟨⟨(R u76 Z556 76),Z3424,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u57 Z1229 57),Z4034,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1783,Z2464⟩,⟨⟨(R u71 Z714 71),Z3644,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1386,(R Z4103 u100 100),Z1386,Z1386⟩,(R u71 Z2000 71),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u56 Z2883 56) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3882,Z937,Z937⟩,Z1525,Z2224⟩,⟨⟨(R u1 Z377 1),Z3303,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z3963,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1628,Z2379⟩,⟨⟨(R u76 Z579 76),Z3495,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1272,(R Z4051 u100 100),Z1272,Z1272⟩,Z1858,(R u57 Z2496 57)⟩,⟨⟨(R Z761 u12 12),Z3703,(R Z761 u12 12),(R Z761 u12 12)⟩,⟨(R u76 Z1413 76),Z4121,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2039,Z2730⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z979,Z3910,Z979,Z979⟩,Z1543,Z2261⟩,⟨⟨Z431,Z3325,Z431,Z431⟩,⟨Z1132,Z3983,Z1132,Z1132⟩,(R u65 Z1675 65),Z2412⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1317 u122 122),(R Z4068 u45 45),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1914 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z808 1),Z3758,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1453,(R Z4139 u45 45),Z1453,Z1453⟩,(R u121 Z2102 121),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3184 u58 58) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3926,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1566,(R Z2326 u125 125)⟩,⟨⟨Z490,Z3378,Z490,Z490⟩,⟨Z1174,Z3999,Z1174,Z1174⟩,Z1736,Z2432⟩,⟨⟨(R u70 Z674 70),Z3593,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1356,Z4085,Z1356,Z1356⟩,(R u70 Z1951 70),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z868,Z3805,Z868,Z868⟩,⟨Z1481,Z4159,Z1481,Z1481⟩,(R Z2143 u58 58),(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2846,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z3866,Z909,Z909⟩,Z1510,(R Z2195 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z3951,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1609 u64 64),Z2363⟩,⟨⟨(R u76 Z562 76),Z3443,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨(R u57 Z1235 57),Z4038,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1794 u100 100),Z2469⟩,⟨⟨(R u71 Z723 71),Z3653,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1400 u12 12),(R Z4107 u100 100),(R Z1400 u12 12),(R Z1400 u12 12)⟩,Z2005,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3886,Z947,Z947⟩,Z1530,Z2229⟩,⟨⟨Z391,(R Z3312 u120 120),Z391,Z391⟩,⟨Z1105,Z3967,Z1105,Z1105⟩,Z1636,Z2387⟩,⟨⟨Z609,Z3505,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4055,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨Z775,Z3713,Z775,Z775⟩,⟨(R u76 Z1417 76),Z4125,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R (R Z2063 u100 100) u120 120),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3112 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z3914,Z998,Z998⟩,Z1547,(R Z2270 u100 100)⟩,⟨⟨(R u76 Z448 76),Z3333,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u71 Z1146 71),Z3987,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1687 u113 113),Z2416⟩,⟨⟨(R u6 Z644 6),Z3568,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z4072,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),(R u52 Z2595 52)⟩,⟨⟨(R u65 Z824 65),Z3763,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1459,Z4144,Z1459,Z1459⟩,(R u121 Z2109 121),Z2771⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3204,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1035,Z3930,Z1035,Z1035⟩,Z1571,Z2340⟩,⟨⟨(R u76 Z501 76),Z3385,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1184,Z4003,Z1184,Z1184⟩,Z1744,Z2436⟩,⟨⟨Z682,Z3606,Z682,Z682⟩,⟨(R Z1370 u123 123),(R Z4090 u100 100),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1965 7),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z876,Z3827,Z876,Z876⟩,⟨Z1485,Z4166,Z1485,Z1485⟩,Z2156,(R u56 Z2809 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2853 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3874,Z924,Z924⟩,Z1514,Z2205⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),(R Z3955 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1613 u64 64),Z2368⟩,⟨⟨(R u76 Z569 76),Z3470,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R u121 Z1252 121),Z4042,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1801,Z2482⟩,⟨⟨(R u71 Z730 71),Z3665,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1405,(R Z4112 u100 100),Z1405,Z1405⟩,Z2016,Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z955 52),Z3900,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1534,Z2237⟩,⟨⟨(R u65 Z403 65),(R Z3316 u120 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),Z3973,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1640,Z2392⟩,⟨⟨Z616,Z3517,Z616,Z616⟩,⟨(R Z1295 u58 58),Z4060,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,Z2541⟩,⟨⟨(R u76 Z784 76),Z3722,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨(R u76 Z1421 76),Z4130,(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R u57 Z2074 57),Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3129 u45 45),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1002 u116 116),Z3918,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1553,Z2309⟩,⟨⟨Z454,Z3341,Z454,Z454⟩,⟨(R u71 Z1153 71),(R Z3991 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1701,Z2421⟩,⟨⟨(R u6 Z651 6),Z3574,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1343,Z4077,Z1343,Z1343⟩,(R u70 Z1938 70),Z2607⟩,⟨⟨(R u65 Z835 65),Z3769,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1466,Z4148,Z1466,Z1466⟩,Z2124,Z2787⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3208 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z3936,Z1043,Z1043⟩,Z1576,Z2345⟩,⟨⟨(R u76 Z507 76),Z3408,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1212 u120 120),Z4009,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1751,Z2446⟩,⟨⟨(R u7 Z694 7),Z3615,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1374 u123 123),Z4094,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1977 7),(R u52 Z2656 52)⟩,⟨⟨Z884,Z3835,Z884,Z884⟩,Z1490,(R Z2166 u122 122),(R u56 Z2813 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2857 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3878,Z929,Z929⟩,Z1519,(R Z2220 u123 123)⟩,⟨⟨Z368,Z3296,Z368,Z368⟩,⟨(R u70 Z1091 70),Z3959,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1620,Z2374⟩,⟨⟨(R u76 Z575 76),Z3477,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1260 121),Z4047,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1821,Z2486⟩,⟨⟨Z743,Z3689,Z743,Z743⟩,⟨(R u76 Z1409 76),Z4116,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u56 Z2023 56),Z2723⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3097,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z967 52),Z3906,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1538,(R u76 Z2253 76)⟩,⟨⟨(R u65 Z411 65),Z3320,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1126 7),Z3977,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1655 1),(R Z2406 u45 45)⟩,⟨⟨Z625,Z3524,Z625,Z625⟩,⟨Z1300,Z4064,Z1300,Z1300⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3752,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1433,(R Z4134 u45 45),Z1433,Z1433⟩,(R u121 Z2093 121),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3180 u58 58) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,(R Z3922 u45 45),Z1009,Z1009⟩,Z1562,Z2317⟩,⟨⟨(R u76 Z463 76),Z3372,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1163,Z3995,Z1163,Z1163⟩,Z1716,Z2427⟩,⟨⟨(R u70 Z667 70),Z3581,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),(R Z4081 u45 45),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1946 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z854,Z3776,Z854,Z854⟩,⟨(R Z1477 u125 125),Z4153,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2138 u58 58),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3232 u59 59) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z3940,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1584,(R Z2354 u45 45)⟩,⟨⟨Z519,Z3415,Z519,Z519⟩,⟨(R u57 Z1220 57),Z4013,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1763,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3632,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1379,Z4099,Z1379,Z1379⟩,(R u71 Z1991 71),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z894,Z3854,Z894,Z894⟩,Z1494,Z2170,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2843,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z903,Z3862,Z903,Z903⟩,Z1502,Z2192⟩,⟨⟨(R u71 Z313 71),Z3246,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z3948,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1593,Z2360⟩,⟨⟨(R u76 Z557 76),Z3425,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R u57 Z1231 57),Z4035,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1784,Z2466⟩,⟨⟨(R u71 Z717 71),Z3645,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1388,(R (R Z4104 u45 45) u100 100),Z1388,Z1388⟩,(R u71 Z2002 71),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2923 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3883,Z939,Z939⟩,Z1526,Z2225⟩,⟨⟨(R u1 Z379 1),Z3306,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3964,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1629,Z2380⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,⟨Z1275,Z4052,Z1275,Z1275⟩,(R (R Z1874 u5 5) u45 45),(R u57 Z2497 57)⟩,⟨⟨Z768,Z3707,Z768,Z768⟩,⟨Z1414,Z4122,Z1414,Z1414⟩,(R (R Z2060 u100 100) u120 120),Z2736⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z3104 u116 116) u122 122),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z980,Z3911,Z980,Z980⟩,Z1544,(R u76 Z2262 76)⟩,⟨⟨Z440,Z3327,Z440,Z440⟩,⟨(R u71 Z1139 71),Z3984,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1679 65),Z2413⟩,⟨⟨(R u6 Z638 6),Z3563,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z4069,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3759,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1454,Z4140,Z1454,Z1454⟩,(R u121 Z2104 121),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3198,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z3927,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1567,(R Z2327 u125 125)⟩,⟨⟨Z493,Z3380,Z493,Z493⟩,⟨(R u56 Z1176 56),Z4000,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R Z1741 u100 100),Z2433⟩,⟨⟨(R u70 Z676 70),Z3595,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1360,Z4087,Z1360,Z1360⟩,Z1952,(R u52 Z2649 52)⟩,⟨⟨Z872,Z3806,Z872,Z872⟩,⟨Z1482,Z4160,Z1482,Z1482⟩,Z2145,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2847,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3868,Z913,Z913⟩,Z1511,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z3952,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1610 u64 64),Z2365⟩,⟨⟨(R u76 Z563 76),Z3445,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R u121 Z1246 121),(R Z4039 u45 45),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1795 u100 100),Z2473⟩,⟨⟨(R u71 Z726 71),Z3654,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1402,(R Z4108 u100 100),Z1402,Z1402⟩,Z2011,Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3896,Z950,Z950⟩,Z1531,Z2231⟩,⟨⟨(R u65 Z396 65),Z3313,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z3968,Z1110,Z1110⟩,Z1637,Z2388⟩,⟨⟨Z610,Z3506,Z610,Z610⟩,⟨(R Z1292 u58 58),Z4056,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z777 76),Z3716,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨(R u76 Z1418 76),Z4126,(R u76 Z1418 76),(R u76 Z1418 76)⟩,Z2064,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3116 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z999 u116 116),(R Z3915 u100 100),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1549,Z2304⟩,⟨⟨(R u76 Z450 76),Z3335,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1148 71),Z3988,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1693,Z2418⟩,⟨⟨(R u6 Z647 6),Z3569,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4074,Z1322,Z1322⟩,(R u6 Z1925 6),(R u52 Z2597 52)⟩,⟨⟨(R u65 Z826 65),Z3764,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1460,Z4145,Z1460,Z1460⟩,Z2112,Z2784⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3205 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z3933,Z1037,Z1037⟩,Z1572,Z2341⟩,⟨⟨(R u76 Z503 76),Z3386,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1191,Z4004,Z1191,Z1191⟩,(R Z1745 u100 100),Z2439⟩,⟨⟨Z686,Z3611,Z686,Z686⟩,⟨(R Z1371 u123 123),Z4091,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1967 7),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨Z878,Z3829,Z878,Z878⟩,⟨Z1486,Z4167,Z1486,Z1486⟩,Z2158,(R u56 Z2810 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2854 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3875,Z925,Z925⟩,Z1516,Z2214⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3291,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),(R Z3956 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1614,Z2369⟩,⟨⟨(R u76 Z571 76),Z3471,(R u76 Z571 76),(R u76 Z571 76)⟩,⟨(R u121 Z1255 121),Z4043,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u52 Z1805 52),Z2483⟩,⟨⟨(R u71 Z732 71),Z3670,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1406,Z4113,Z1406,Z1406⟩,(R u56 Z2017 56),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z958 52),Z3901,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1535,Z2240⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z3974,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1644 1),Z2399⟩,⟨⟨Z618,Z3519,Z618,Z618⟩,⟨Z1296,Z4061,Z1296,Z1296⟩,Z1890,Z2547⟩,⟨⟨Z789,Z3724,Z789,Z789⟩,⟨Z1423,Z4131,Z1423,Z1423⟩,(R u57 Z2078 57),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1003 u116 116),Z3919,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1555,Z2311⟩,⟨⟨Z457,Z3351,Z457,Z457⟩,⟨(R u71 Z1155 71),(R Z3992 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1704,Z2422⟩,⟨⟨(R u6 Z653 6),Z3575,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1344 u59 59),(R Z4078 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R Z840 u113 113),Z3773,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1468,Z4150,Z1468,Z1468⟩,Z2126,Z2788⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3209 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z3937,Z1045,Z1045⟩,Z1578,Z2346⟩,⟨⟨(R u76 Z510 76),Z3410,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1213 u120 120),Z4010,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1754,Z2450⟩,⟨⟨(R u7 Z695 7),Z3616,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1375,Z4095,Z1375,Z1375⟩,(R u7 Z1978 7),(R u52 Z2657 52)⟩,⟨⟨Z886,Z3837,Z886,Z886⟩,Z1491,(R Z2167 u122 122),(R u56 Z2814 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 (R u52 Z2860 52) 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3879,Z931,Z931⟩,Z1520,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3297,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z3960,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1622,Z2376⟩,⟨⟨(R u76 Z576 76),Z3483,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1261 121),Z4048,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,Z2487⟩,⟨⟨Z749,Z3690,Z749,Z749⟩,⟨Z1410,Z4117,Z1410,Z1410⟩,(R u56 Z2025 56),Z2724⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z969 52),Z3907,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1539,Z2255⟩,⟨⟨(R u65 Z412 65),Z3321,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z3978,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1656 1),Z2409⟩,⟨⟨(R Z627 u69 69),Z3540,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1303,(R Z4065 u100 100),Z1303,Z1303⟩,(R Z1901 u69 69),Z2586⟩,⟨⟨(R u1 Z802 1),Z3754,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1449,(R Z4135 u45 45),Z1449,Z1449⟩,(R u121 Z2096 121),Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3181 u58 58) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z3923,Z1013,Z1013⟩,Z1563,Z2320⟩,⟨⟨Z466,Z3373,Z466,Z466⟩,⟨(R u56 Z1167 56),Z3996,(R u56 Z1167 56),(R u56 Z1167 56)⟩,Z1724,Z2429⟩,⟨⟨(R u70 Z668 70),Z3583,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1348 u59 59),Z4082,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1947 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z856,Z3787,Z856,Z856⟩,⟨(R Z1478 u125 125),Z4155,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2140 u58 58),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3233 u59 59) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z3942,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1585,Z2356⟩,⟨⟨Z526,Z3417,Z526,Z526⟩,⟨(R u57 Z1223 57),Z4014,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1769,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1380,Z4100,Z1380,Z1380⟩,(R u71 Z1994 71),(R u52 Z2661 52)⟩,⟨⟨Z895,Z3858,Z895,Z895⟩,Z1496,Z2177,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2844,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z3863,Z905,Z905⟩,Z1508,(R Z2193 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3247,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z3949,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1601,Z2361⟩,⟨⟨(R u76 Z559 76),Z3427,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R u57 Z1232 57),(R Z4036 u100 100),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1786,Z2467⟩,⟨⟨(R u71 Z720 71),Z3651,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1390,(R Z4105 u100 100),Z1390,Z1390⟩,(R u71 Z2003 71),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2924 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3884,Z942,Z942⟩,Z1528,Z2226⟩,⟨⟨(R u1 Z383 1),Z3309,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z3965,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1634,Z2381⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3500,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1281,Z4053,Z1281,Z1281⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z771 76),Z3708,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨(R u76 Z1415 76),(R Z4123 u45 45),(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R Z2061 u120 120),Z2742⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3106 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z983,Z3912,Z983,Z983⟩,Z1545,(R u76 Z2265 76)⟩,⟨⟨(R Z442 u12 12),Z3328,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u71 Z1142 71),Z3985,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1681 65),Z2414⟩,⟨⟨(R u6 Z641 6),Z3564,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z4070,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1920 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z814,Z3760,Z814,Z814⟩,⟨Z1456,Z4141,Z1456,Z1456⟩,(R u121 Z2106 121),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3199,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z3928,Z1032,Z1032⟩,Z1569,(R Z2328 u125 125)⟩,⟨⟨(R Z495 u12 12),Z3382,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u56 Z1178 56),Z4001,(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R Z1742 u100 100),Z2434⟩,⟨⟨(R u70 Z677 70),Z3596,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1362,Z4088,Z1362,Z1362⟩,Z1958,(R u52 Z2650 52)⟩,⟨⟨Z873,Z3823,Z873,Z873⟩,⟨Z1483,Z4161,Z1483,Z1483⟩,Z2150,(R u56 Z2807 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3872,Z916,Z916⟩,Z1512,Z2198⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z3953,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1611 u64 64),Z2366⟩,⟨⟨(R u76 Z566 76),Z3446,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R u121 Z1249 121),Z4040,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1798,Z2477⟩,⟨⟨(R u71 Z727 71),Z3661,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,(R Z4110 u100 100),Z1403,Z1403⟩,Z2013,Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3897,Z951,Z951⟩,Z1532,Z2234⟩,⟨⟨(R u65 Z399 65),(R Z3314 u120 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z3969,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1638,Z2389⟩,⟨⟨Z612,Z3509,Z612,Z612⟩,⟨(R Z1293 u58 58),Z4057,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z778 76),Z3718,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨Z1419,Z4127,Z1419,Z1419⟩,(R u57 Z2067 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3118 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1000 u116 116),(R Z3916 u100 100),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1550,Z2306⟩,⟨⟨(R u76 Z451 76),Z3337,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u71 Z1150 71),Z3989,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1695,Z2419⟩,⟨⟨(R u6 Z648 6),Z3570,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1328,Z4075,Z1328,Z1328⟩,Z1926,(R u52 Z2604 52)⟩,⟨⟨(R u65 Z830 65),Z3765,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1462,Z4146,Z1462,Z1462⟩,Z2117,Z2785⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3206 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z3934,Z1039,Z1039⟩,Z1573,Z2342⟩,⟨⟨(R u76 Z504 76),Z3388,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1194,Z4005,Z1194,Z1194⟩,Z1746,Z2440⟩,⟨⟨(R u7 Z688 7),Z3613,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1372 u123 123),Z4092,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1968 7),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z880,Z3830,Z880,Z880⟩,Z1487,Z2161,(R u56 Z2811 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2855 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3876,Z926,Z926⟩,Z1517,(R Z2217 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3293,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z3957,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1617,Z2371⟩,⟨⟨(R u76 Z572 76),Z3472,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R u121 Z1257 121),Z4045,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u52 Z1816 52),Z2484⟩,⟨⟨Z735,Z3672,Z735,Z735⟩,⟨(R u76 Z1407 76),(R Z4114 u45 45),(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u56 Z2019 56),Z2721⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z964 52),Z3902,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1536,Z2250⟩,⟨⟨(R u65 Z408 65),Z3318,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),Z3975,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1647 1),Z2401⟩,⟨⟨Z619,Z3521,Z619,Z619⟩,⟨Z1297,Z4062,Z1297,Z1297⟩,Z1892,Z2548⟩,⟨⟨Z792,Z3746,Z792,Z792⟩,⟨Z1428,(R Z4132 u45 45),Z1428,Z1428⟩,(R u57 Z2080 57),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3178,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3920,Z1004,Z1004⟩,Z1559,Z2313⟩,⟨⟨(R u76 Z459 76),Z3353,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u71 Z1156 71),Z3993,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1707,Z2424⟩,⟨⟨(R u70 Z661 70),Z3578,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4079,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1941 70),Z2639⟩,⟨⟨Z845,Z3774,Z845,Z845⟩,⟨Z1471,Z4151,Z1471,Z1471⟩,Z2130,Z2796⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3211,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z3938,Z1048,Z1048⟩,Z1579,Z2348⟩,⟨⟨Z512,Z3412,Z512,Z512⟩,⟨(R Z1214 u120 120),Z4011,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1757,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3619,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1376,Z4096,Z1376,Z1376⟩,Z1979,(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z889,Z3840,Z889,Z889⟩,Z1492,(R Z2168 u122 122),(R u56 Z2815 56)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u56 Z2863 56),Z35,Z35⟩,⟨Z933,Z3880,Z933,Z933⟩,Z1522,(R Z2222 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3300,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),(R Z3961 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1623,Z2377⟩,⟨⟨(R u76 Z577 76),Z3488,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1263,Z4049,Z1263,Z1263⟩,Z1853,(R u57 Z2490 57)⟩,⟨⟨Z755,Z3696,Z755,Z755⟩,⟨(R u76 Z1411 76),Z4118,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u56 Z2028 56),Z2725⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3908,Z972,Z972⟩,Z1540,(R u76 Z2256 76)⟩,⟨⟨Z417,Z3323,Z417,Z417⟩,⟨(R u7 Z1129 7),Z3981,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨(R Z628 u69 69),Z3545,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,Z4066,Z1306,Z1306⟩,Z1905,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z804 1),Z3756,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1450,(R Z4137 u45 45),Z1450,Z1450⟩,(R u121 Z2098 121),Z2761⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3182 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3924,Z1019,Z1019⟩,Z1564,(R Z2323 u125 125)⟩,⟨⟨Z472,Z3375,Z472,Z472⟩,⟨Z1168,(R Z3997 u45 45),Z1168,Z1168⟩,Z1725,Z2430⟩,⟨⟨(R u70 Z670 70),Z3589,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1353,Z4083,Z1353,Z1353⟩,(R u70 Z1949 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z860,Z3801,Z860,Z860⟩,⟨(R Z1479 u125 125),Z4156,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2141 u58 58),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3234 u59 59) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z3945,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1586,Z2357⟩,⟨⟨(R u76 Z554 76),Z3418,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u57 Z1225 57),Z4032,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1770,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z704 7),Z3641,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1382,Z4101,Z1382,Z1382⟩,(R u71 Z1997 71),(R u52 Z2662 52)⟩,⟨⟨Z896,Z3859,Z896,Z896⟩,Z1497,Z2183,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2845,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z3864,Z907,Z907⟩,Z1509,(R Z2194 u59 59)⟩,⟨⟨Z315,Z3257,Z315,Z315⟩,⟨(R u6 Z1067 6),Z3950,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1604,Z2362⟩,⟨⟨(R u76 Z560 76),Z3441,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u57 Z1234 57),Z4037,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1789,Z2468⟩,⟨⟨(R u71 Z721 71),Z3652,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1393,(R Z4106 u100 100),Z1393,Z1393⟩,(R u71 Z2004 71),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3885,Z945,Z945⟩,Z1529,Z2228⟩,⟨⟨(R u1 Z386 1),(R Z3311 u120 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z3966,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1635,Z2382⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3501,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1286,(R Z4054 u45 45),Z1286,Z1286⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z772 76),Z3710,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨Z1416,Z4124,Z1416,Z1416⟩,(R (R Z2062 u100 100) u120 120),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3110 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z989,Z3913,Z989,Z989⟩,Z1546,(R u76 Z2268 76)⟩,⟨⟨(R Z443 u12 12),Z3331,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u71 Z1144 71),Z3986,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1684 65),Z2415⟩,⟨⟨(R u6 Z642 6),Z3566,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),Z4071,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1923 6),Z2594⟩,⟨⟨(R u65 Z821 65),Z3762,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1457,Z4142,Z1457,Z1457⟩,(R u121 Z2107 121),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3200,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1034,Z3929,Z1034,Z1034⟩,Z1570,Z2329⟩,⟨⟨(R Z496 u12 12),Z3384,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u56 Z1181 56),Z4002,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R Z1743 u100 100),Z2435⟩,⟨⟨(R u70 Z679 70),Z3602,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,Z4089,Z1365,Z1365⟩,(R u7 Z1962 7),(R u52 Z2651 52)⟩,⟨⟨Z875,Z3826,Z875,Z875⟩,⟨Z1484,Z4165,Z1484,Z1484⟩,Z2154,(R u56 Z2808 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3873,Z921,Z921⟩,Z1513,Z2201⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3262 u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z3954,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1612 u64 64),Z2367⟩,⟨⟨(R u76 Z568 76),Z3469,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R u121 Z1251 121),Z4041,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1800,Z2480⟩,⟨⟨(R u71 Z729 71),Z3663,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u76 Z1404 76),(R Z4111 u100 100),(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u56 Z2014 56),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3899,Z952,Z952⟩,Z1533,Z2235⟩,⟨⟨(R u65 Z402 65),(R Z3315 u120 120),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z3970,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1639,Z2390⟩,⟨⟨Z613,Z3512,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4058,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,Z2511⟩,⟨⟨Z781,Z3719,Z781,Z781⟩,⟨(R u76 Z1420 76),Z4129,(R u76 Z1420 76),(R u76 Z1420 76)⟩,(R u57 Z2072 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3123 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1001 u116 116),Z3917,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1552,Z2307⟩,⟨⟨Z453,Z3339,Z453,Z453⟩,⟨(R u71 Z1152 71),Z3990,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1698,Z2420⟩,⟨⟨(R u6 Z650 6),Z3572,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z4076,Z1339,Z1339⟩,(R u70 Z1935 70),Z2606⟩,⟨⟨(R u65 Z832 65),Z3767,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1465,Z4147,Z1465,Z1465⟩,Z2121,Z2786⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3207 u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z3935,Z1041,Z1041⟩,Z1575,Z2343⟩,⟨⟨(R u76 Z506 76),Z3390,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1200,Z4006,Z1200,Z1200⟩,Z1748,Z2442⟩,⟨⟨(R u7 Z691 7),Z3614,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1373 u123 123),(R Z4093 u45 45),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1976 7),(R u52 Z2655 52)⟩,⟨⟨Z882,Z3833,Z882,Z882⟩,Z1488,(R Z2164 u122 122),(R u56 Z2812 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2856 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3877,Z928,Z928⟩,Z1518,(R Z2219 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3294,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z3958,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1618,Z2372⟩,⟨⟨(R u76 Z574 76),Z3473,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1258 121),Z4046,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u52 Z1819 52),Z2485⟩,⟨⟨Z739,Z3686,Z739,Z739⟩,⟨Z1408,Z4115,Z1408,Z1408⟩,Z2022,Z2722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z966 52),Z3905,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1537,Z2252⟩,⟨⟨(R u65 Z409 65),Z3319,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),Z3976,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1650 1),(R Z2404 u45 45)⟩,⟨⟨Z622,Z3522,Z622,Z622⟩,⟨Z1298,Z4063,Z1298,Z1298⟩,Z1895,(R u52 Z2554 52)⟩,⟨⟨(R u1 Z795 1),Z3749,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1430,(R Z4133 u45 45),Z1430,Z1430⟩,(R Z2086 u45 45),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3179 u58 58) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,(R Z3921 u45 45),Z1006,Z1006⟩,Z1561,Z2315⟩,⟨⟨(R u76 Z460 76),Z3357,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1158,Z3994,Z1158,Z1158⟩,Z1710,Z2425⟩,⟨⟨(R u70 Z664 70),Z3579,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),Z4080,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1944 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z847,Z3775,Z847,Z847⟩,⟨(R Z1476 u125 125),Z4152,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2135,Z2797⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3231,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z3939,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1581,(R Z2351 u45 45)⟩,⟨⟨Z516,Z3413,Z516,Z516⟩,⟨Z1216,Z4012,Z1216,Z1216⟩,Z1760,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3620,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1377,Z4097,Z1377,Z1377⟩,(R u71 Z1988 71),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z892,Z3841,Z892,Z892⟩,Z1493,(R Z2169 u122 122),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u56 (R u52 Z2865 52) 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3881,Z935,Z935⟩,Z1523,Z2223⟩,⟨⟨(R u1 Z376 1),Z3302,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),(R Z3962 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1626,Z2378⟩,⟨⟨(R u76 Z578 76),Z3491,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1269,Z4050,Z1269,Z1269⟩,Z1855,(R u57 Z2493 57)⟩,⟨⟨(R Z760 u12 12),Z3701,(R Z760 u12 12),(R Z760 u12 12)⟩,⟨Z1412,Z4120,Z1412,Z1412⟩,Z2033,Z2729⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3101 u122 122) u123 123),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z978,Z3909,Z978,Z978⟩,Z1541,(R u76 Z2259 76)⟩,⟨⟨Z421,Z3324,Z421,Z421⟩,⟨(R u7 Z1130 7),Z3982,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1673 65),Z2411⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,⟨Z1312,Z4067,Z1312,Z1312⟩,(R u6 Z1912 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z806 1),Z3757,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1451,(R Z4138 u45 45),Z1451,Z1451⟩,(R u121 Z2100 121),Z2762⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3183 u58 58),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3925,Z1022,Z1022⟩,Z1565,(R Z2325 u125 125)⟩,⟨⟨Z474,Z3376,Z474,Z474⟩,⟨(R u56 Z1172 56),(R Z3998 u45 45),(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1727,Z2431⟩,⟨⟨(R u70 Z673 70),Z3591,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z4084,Z1354,Z1354⟩,(R u70 Z1950 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z863,Z3803,Z863,Z863⟩,⟨(R Z1480 u125 125),Z4157,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2142 u58 58),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3236 u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z3946,Z1057,Z1057⟩,Z1587,Z2358⟩,⟨⟨(R u76 Z555 76),Z3422,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R u57 Z1226 57),Z4033,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1772,Z2462⟩,⟨⟨(R u7 Z706 7),Z3642,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1384,(R Z4102 u100 100),Z1384,Z1384⟩,(R u71 Z1999 71),(R u52 Z2663 52)⟩,⟨⟨Z898,Z3860,Z898,Z898⟩,Z1499,Z2188,Z2823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
