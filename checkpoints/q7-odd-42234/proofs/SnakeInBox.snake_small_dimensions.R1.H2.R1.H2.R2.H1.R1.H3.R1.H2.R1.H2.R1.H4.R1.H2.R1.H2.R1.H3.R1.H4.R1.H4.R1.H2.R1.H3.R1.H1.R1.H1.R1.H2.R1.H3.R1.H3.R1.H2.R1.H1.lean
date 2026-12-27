import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2313024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3293453) (lf 286725) (lf 286725)) (node (lf 30239321546787) (lf 139651399532616) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 6510321693)) (node (node (lf 647199) (lf 3195229) (lf 647199) (lf 647199)) (lf 129205167055019) (lf 56629748359235) (lf 9445746397715736690848)) (node (node (lf 118209782145171) (lf 12482723847) (lf 118209782145171) (lf 118209782145171)) (lf 417827) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 2080595991) (lf 126454038577176) (lf 2080595991) (lf 2080595991)) (lf 1116998273120665752) (lf 990910679573102740) (lf 62129856946257))) (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 136353804124246) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 69825498701855)) (node (node (lf 401425) (lf 57349) (lf 401425) (lf 401425)) (lf 7315365933) (lf 127008023044291) (lf 486445941139456036)) (node (node (lf 88520954929289) (lf 15435874311) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 14832771277) (lf 495455339820105770)) (node (node (lf 1318945) (lf 11275206696) (lf 1318945) (lf 1318945)) (lf 4362575931) (lf 122060287959238) (lf 16644866260))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750325256) (lf 128658162139236) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 10403094675) (lf 12885991488) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 3837319128084159971336) (lf 495453140528414758)) (node (node (lf 120407060603027) (lf 12886089792) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 13893198023) (lf 7584194661)) (node (node (lf 7084274890716363292816) (lf 105565599039546) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105565801365660) (lf 123709622509781) (lf 8523726942))) (node (node (node (lf 9887797121271134814212) (lf 3227973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123428) (lf 117111478853827) (lf 53332555800657)) (node (node (lf 47830433718291) (lf 15704563818) (lf 47830433718291) (lf 47830433718291)) (lf 62125695672361) (lf 8560226109437932765320) (lf 62129454243913)) (node (node (lf 10805813403) (lf 917521) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 123709085573325) (lf 62129856929871)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 136903761928345) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 3244303) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 15302557796) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 123709890977949)) (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 56630687883331) (lf 6778806339)) (node (node (lf 7896026202252887867526) (lf 13422362631) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405331) (lf 6241755211) (lf 136904835899593)) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (lf 270248416591036442) (lf 52232641470487) (lf 508967238281003088))) (node (node (node (lf 565253) (lf 3211553) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 15436824678) (lf 127005875298467) (lf 127005875298467)) (lf 106115557171377) (lf 123710025195735)) (node (node (lf 1450129) (lf 1187845) (lf 1450129) (lf 1450129)) (lf 15906218155) (lf 8486466154191170060422) (lf 15906709733)) (node (node (lf 7969714099905612644488) (lf 917511) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 15906611405) (lf 15839617194)) (node (node (lf 53328528777241) (lf 105565330604086) (lf 53328528777241) (lf 53328528777241)) (lf 4094124077) (lf 122060220711062) (lf 16712016057))) (node (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 128658296356966) (lf 92919941079177) (lf 92919941079177)) (lf 5033746499) (lf 9371954918371161194702)) (node (node (lf 1677893651) (lf 1736837) (lf 1677893651) (lf 1677893651)) (lf 4228243495) (lf 119311039013063) (lf 15571148998)) (node (node (lf 120409073901723) (lf 1736849) (lf 120409073901723) (lf 120409073901723)) (lf 3825655833) (lf 1712209) (lf 7584194605)) (node (node (lf 1335331) (lf 14631256122) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 136904298930391) (lf 17181958366))) (node (node (node (lf 1286277) (lf 3162439) (lf 1286277) (lf 1286277)) (lf 8560118009301034107016) (lf 125908377182403) (lf 436900847076114464)) (node (node (lf 47832446984211) (lf 16644087928) (lf 47832446984211) (lf 47832446984211)) (lf 91882494582086001678942224) (lf 1663051) (lf 66528037642341)) (node (node (lf 10805813397) (lf 17046683665) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 1008921229322190992) (lf 62129856897071)) (node (node (lf 3020234789) (lf 12885819456) (lf 3020234789) (lf 3020234789)) (lf 96114251527134608856825886) (lf 122610379350219) (lf 3260675)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 16644735096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588483047582) (lf 123709890928797)) (node (node (lf 1695879) (lf 3162479) (lf 1695879) (lf 1695879)) (lf 3020251173) (lf 113812943986883) (lf 6913024035)) (node (node (lf 13745439023113) (lf 14362001415) (lf 13745439023113) (lf 13745439023113)) (lf 4094107685) (lf 6241755205) (lf 1117020816129425608)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 423386749323591702) (lf 508966138500743216))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 17047437438) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197630113) (lf 123710025162959)) (node (node (lf 1812111379) (lf 10201636888) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 17046683655) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913847318) (lf 7449747535) (lf 1941613)) (node (node (lf 87046201075363972919820304) (lf 14631223350) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362575917) (lf 53332287348761) (lf 1153058409375531192))) (node (node (node (lf 6198790635083801870468) (lf 3162431) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 15704391786) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 9371954918370892693662)) (node (node (lf 117108257235091) (lf 1785989) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 128107132035269) (lf 127558852591782)) (node (node (lf 1286173) (lf 15033171985) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 2886000675) (lf 128655343566906) (lf 2886000675) (lf 2886000675)) (lf 35738356211743) (lf 136903762043033) (lf 141304358969569))) (node (node (node (lf 1679517) (lf 3162443) (lf 1679517) (lf 1679517)) (lf 10994736881380318609451) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 87421443301523) (lf 1105937) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 129206509478091) (lf 66527500738601)) (node (node (lf 14832345237) (lf 102264782405656) (lf 14832345237) (lf 14832345237)) (lf 136901614297257) (lf 5839151123) (lf 61030076833839)) (node (node (lf 88255274378863047984037892) (lf 117661166649416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405471) (lf 122060556427466) (lf 3178761)))) (node (node (node (node (lf 1335443) (lf 3162391) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 125358687682646) (lf 96218610196643) (lf 96218610196643)) (lf 292768064666533936) (lf 53332690001999)) (node (node (lf 927837191354318982) (lf 3342703) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094042157) (lf 127007486189767) (lf 1876069)) (node (node (lf 3246879176145877778440) (lf 15033171975) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 32989107339284) (lf 13758980293) (lf 1925227)) (node (node (lf 12819095703) (lf 123156577386536) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 122610110881991) (lf 6577340466))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 15033303136) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595480224) (lf 140202833862815)) (node (node (lf 5570224147) (lf 12214902838) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 48933166948361) (lf 1892455)) (node (node (lf 1270046982769180699) (lf 11275477032) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 104465954168998) (lf 7449862223) (lf 7315742821)) (node (node (lf 123708011454623) (lf 128655075131446) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 66526963769417) (lf 753724))) (node (node (node (lf 368657) (lf 3309887) (lf 368657) (lf 368657)) (node (lf 128105521225897) (lf 17046683760) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 53332690051153)) (node (node (lf 954848892909928580) (lf 15301910628) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819226791) (lf 128107132035209) (lf 66527500755045)) (node (node (lf 6241394717) (lf 15435874321) (lf 6241394717) (lf 6241394717)) (lf 8120705081) (lf 101553310987325458780586000) (lf 1067481769849749676)) (node (node (lf 11208532131) (lf 109964048269376) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 119311307448473) (lf 141304291852512))) (node (node (node (lf 385041) (lf 3342673) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 11274616839) (lf 118208171548823) (lf 118208171548823)) (lf 864788446912544912) (lf 120410416439491) (lf 62129453998121)) (node (node (lf 2214846491) (lf 117657945423896) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 14564368533) (lf 69826438291503)) (node (node (lf 1026913085091496068) (lf 126457259802696) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200686117047) (lf 120960977551514) (lf 3178765))))) (node (node (node (node (node (lf 548869) (lf 3326221) (lf 548869) (lf 548869)) (node (lf 56627600613411) (lf 14363033686) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 1567305453124812828)) (node (node (lf 647215) (lf 3277149) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 47834058006599) (lf 9445746396616225063072)) (node (node (lf 118209782210711) (lf 12483354682) (lf 118209782210711) (lf 118209782210711)) (lf 417811) (lf 1053955576194228418) (lf 136904835915977)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 1761367) (lf 62129856946225))) (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 139652339056726) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744825) (lf 69825364418639)) (node (node (lf 663569) (lf 1105925) (lf 663569) (lf 663569)) (lf 11879686315) (lf 127008023109831) (lf 468429893160960036)) (node (node (lf 119307817394327) (lf 15436144742) (lf 119307817394327) (lf 119307817394327)) (lf 34638441930775) (lf 15906513101) (lf 495455339819909162)) (node (node (lf 53328528793625) (lf 136350717116456) (lf 53328528793625) (lf 53328528793625)) (lf 4094124077) (lf 122060287959190) (lf 2039929))) (node (node (node (lf 1630343) (lf 3260715) (lf 1630343) (lf 1630343)) (node (lf 3837174995301750308872) (lf 15301738596) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 10403111059) (lf 13422362629) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 3837319128084159954952) (lf 468430992672604198)) (node (node (lf 120409073885339) (lf 13422362641) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 14966972619) (lf 62129722662989)) (node (node (lf 8264866511433774596240) (lf 109963645616186) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916332482716) (lf 119311441764553) (lf 8523726910))) (node (node (node (lf 1286289) (lf 3260741) (lf 1286289) (lf 1286289)) (lf 8560081976655523119240) (lf 125907571876035) (lf 53332555735073)) (node (node (lf 30238650343447) (lf 917509) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 8560262138234951729288) (lf 62129454243881)) (node (node (lf 10537361557) (lf 1187952) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 123709085573321) (lf 62129856929839)) (node (node (lf 2751766563) (lf 125357211287616) (lf 2751766563) (lf 2751766563)) (lf 69823216672815) (lf 9150593986187843240088) (lf 3195139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 15436775526) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833759) (lf 121510733455565)) (node (node (lf 1695889) (lf 3228003) (lf 1695889) (lf 1695889)) (lf 1053944578930204834) (lf 56630687948871) (lf 6778806307)) (node (node (lf 7896026205551489900678) (lf 13422878792) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4094107699) (lf 5436448837) (lf 136904835899561)) (node (node (lf 10805829787) (lf 100066832859176) (lf 10805829787) (lf 10805829787)) (lf 279255615845777434) (lf 47834326425623) (lf 508967238281003056))) (node (node (node (lf 1122437) (lf 3277089) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 15705260138) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728441) (lf 123710025195727)) (node (node (lf 1712273) (lf 1089553) (lf 1712273) (lf 1712273)) (lf 11879686309) (lf 8486466157489772093574) (lf 130307766132933)) (node (node (lf 7969822190145161576596) (lf 1106032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 53330676293661) (lf 109963377180726) (lf 53330676293661) (lf 53330676293661)) (lf 4094124061) (lf 1777753) (lf 16711884985))) (node (node (node (lf 79791760533807327459983364) (lf 3244337) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 15435956326) (lf 128104447402149) (lf 128104447402149)) (lf 5570617411) (lf 8265145767599913156766)) (node (node (lf 1946361877) (lf 14362001413) (lf 1946361877) (lf 1946361877)) (lf 7449468967) (lf 128107132035271) (lf 15571148966)) (node (node (lf 120409073868947) (lf 14362001425) (lf 120409073868947) (lf 120409073868947)) (lf 8120639543) (lf 53331750412361) (lf 7315693645)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 123709622509721) (lf 17181958334))) (node (node (node (lf 1417349) (lf 3211591) (lf 1417349) (lf 1417349)) (lf 1400875) (lf 117111747322053) (lf 436900846807679008)) (node (node (lf 47832447049751) (lf 17046683653) (lf 47832447049751) (lf 47832447049751)) (lf 91882494649641645491191824) (lf 1486230763086635074) (lf 62129454227529)) (node (node (lf 12684894365) (lf 17046839422) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 1008921229322158224) (lf 69826572574799)) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (lf 96114251522628260181950494) (lf 122610379350171) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 17047388286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371806279240076607646) (lf 995415378645057692)) (node (node (lf 1433759) (lf 3211631) (lf 1433759) (lf 1433759)) (lf 4094009387) (lf 118210990497987) (lf 7181459523)) (node (node (lf 18143619768329) (lf 14362402902) (lf 18143619768329) (lf 18143619768329)) (lf 4094107669) (lf 7315497029) (lf 1117020816129425576)) (node (node (lf 10671579287) (lf 14228455464) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 396364601467912214) (lf 811091))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 125359358771296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 140202833862871)) (node (node (lf 3422724115) (lf 11274616837) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 40136939708425) (lf 15906676933)) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (lf 279253416822489110) (lf 7449731147) (lf 62129722712165)) (node (node (lf 88521357631641) (lf 123157516910646) (lf 88521357631641) (lf 88521357631641)) (lf 4362575901) (lf 66526426882121) (lf 7315628093))) (node (node (node (lf 7379382255801213173892) (lf 3211583) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 136355146301546) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 9371950412022486253726)) (node (node (lf 117108525670547) (lf 15033171973) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 128107668906181) (lf 15503769766)) (node (node (lf 6241361947) (lf 15033573472) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 3422871587) (lf 12483166266) (lf 3422871587) (lf 3422871587)) (lf 69823350956087) (lf 123709622493385) (lf 141304358969537))) (node (node (node (lf 1679533) (lf 3342667) (lf 1679533) (lf 1679533)) (lf 102816082665643) (lf 7822338331541218279556) (lf 123710025113761)) (node (node (lf 100615582834835) (lf 1187975) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 120410282221763) (lf 57731139051561)) (node (node (lf 14832607389) (lf 105563317338136) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 1522263958621798418) (lf 69826438324303)) (node (node (lf 95119098552483) (lf 14631370824) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117051) (lf 999920078253801626) (lf 3211529)))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 126458199326806) (lf 100616656707747) (lf 100616656707747)) (lf 292768064666533920) (lf 69825498701911)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 127008023060679) (lf 57731139264549)) (node (node (lf 3246879176145877762056) (lf 15033491552) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 30789681315860) (lf 14832738507) (lf 61030211084331)) (node (node (lf 14966579351) (lf 125355600674856) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 122610110881943) (lf 2040037))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 136354475212896) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 5570256915) (lf 12482723845) (lf 5570256915) (lf 5570256915)) (lf 3288719403) (lf 3837319128084159971396) (lf 56631493189671)) (node (node (lf 102815008792731) (lf 12215001142) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168982) (lf 14027448523) (lf 59930565189677)) (node (node (lf 106113677893785) (lf 12214730806) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 53332287234073) (lf 7248511036))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 128104984289417) (lf 139654620758136) (lf 128104984289417) (lf 128104984289417)) (lf 55530505183301) (lf 53332690051105)) (node (node (lf 954848893111279748) (lf 15435874309) (lf 954848893111279748) (lf 954848893111279748)) (lf 855780697969082534) (lf 128107668906121) (lf 57731273498697)) (node (node (lf 4093878293) (lf 15436226662) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 101553901283135817486237712) (lf 130307430383788)) (node (node (lf 11476967587) (lf 14228652096) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 136904298930377) (lf 141304291852480))) (node (node (node (lf 647185) (lf 3162451) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 8412670172896167501956) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 11275395112) (lf 118209782161559) (lf 118209782161559)) (lf 864788446912512144) (lf 129206509461699) (lf 66527500509225)) (node (node (lf 2214846487) (lf 14630977560) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 14832804037) (lf 110620845065368920025317422)) (node (node (lf 1026915284114751620) (lf 128656283091016) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200686117039) (lf 122060489179290) (lf 3195149))))) (node (node (node (node (node (lf 286727) (lf 3162383) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 1786068) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 123709890978005)) (node (node (lf 9961593105864873607174) (lf 3211615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 837765199746654370) (lf 56630151028807) (lf 6913040483)) (node (node (lf 6715326495144419672198) (lf 12885426183) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 1679437) (lf 136904835915945)) (node (node (lf 4228112407) (lf 10201464856) (lf 4228112407) (lf 4228112407)) (lf 279256166205636650) (lf 48934106488855) (lf 62129856913489))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 15034171488) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744817) (lf 69825364418591)) (node (node (lf 1187977) (lf 1089543) (lf 1187977) (lf 1187977)) (lf 11611234469) (lf 7896134315035445444742) (lf 486444291670442020)) (node (node (lf 88520954912905) (lf 15704342535) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 14832738501) (lf 486447590205374506)) (node (node (lf 53330676293663) (lf 139649252048936) (lf 53330676293663) (lf 53330676293663)) (lf 4094124061) (lf 118761685827734) (lf 17249018089))) (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 136354743648356) (lf 97318121824421) (lf 97318121824421)) (lf 5570601027) (lf 140202699579599)) (node (node (lf 84672462880915) (lf 13422862408) (lf 84672462880915) (lf 84672462880915)) (lf 4228243499) (lf 128106595147973) (lf 495453140528185382)) (node (node (lf 102815008776339) (lf 13422960712) (lf 102815008776339) (lf 102815008776339)) (lf 4362543159) (lf 14966972615) (lf 62129722662957)) (node (node (lf 8265006124671624773776) (lf 14228602938) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105565801250972) (lf 119311441764505) (lf 8523595838))) (node (node (node (lf 1417361) (lf 3293509) (lf 1417361) (lf 1417361)) (lf 8560118005452542083208) (lf 117111747289283) (lf 436900847076180048)) (node (node (lf 47830836387863) (lf 1089648) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 8560262142083443769480) (lf 66527500755017)) (node (node (lf 12684861595) (lf 16643981329) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 123709085556937) (lf 69826572574823)) (node (node (lf 55528088969251) (lf 126456722931776) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 9150593986187843141784) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 15705210986) (lf 56628540137507) (lf 56628540137507)) (lf 7084410014100092207262) (lf 121510733455517)) (node (node (lf 1302663) (lf 3309933) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 98530627489893313900199942) (lf 7181492323)) (node (node (lf 7896026205551422750854) (lf 1736711) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094058533) (lf 6241787981) (lf 128108474212521)) (node (node (lf 10805829783) (lf 102265856147496) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 52232641372183) (lf 508967238280806448))) (node (node (node (lf 1220741) (lf 3293473) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 1785968) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728433) (lf 140202833862875)) (node (node (lf 1204243) (lf 1187973) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 8486466157489704943750) (lf 15638241477)) (node (node (lf 7969822186296669536392) (lf 16643981319) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945622) (lf 1695823) (lf 129758144315562)) (node (node (lf 53330676293657) (lf 14228570166) (lf 53330676293657) (lf 53330676293657)) (lf 4362575901) (lf 53332287348809) (lf 141303956185305))) (node (node (node (lf 79791760605864921497911300) (lf 3309873) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 136354877866086) (lf 101716705222823) (lf 101716705222823)) (lf 5570650179) (lf 9371954918371161194654)) (node (node (lf 10182728842672787832836) (lf 14362386518) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449600047) (lf 114912455614601) (lf 127558852591782)) (node (node (lf 837756402579759250) (lf 14362484822) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 62127843434569) (lf 7315693613)) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (lf 69823350956091) (lf 136903762043081) (lf 140754602934462))) (node (node (node (lf 1679493) (lf 3227975) (lf 1679493) (lf 1679493)) (lf 10994520702001000833058) (lf 125907840344261) (lf 436899747296051232)) (node (node (lf 84022336846697872777953286) (lf 17046741118) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 91882494649641645356941328) (lf 113813212455107) (lf 62129454227497)) (node (node (lf 14832378013) (lf 92369177608216) (lf 14832378013) (lf 14832378013)) (lf 136902151184567) (lf 1008921229187940496) (lf 69826572574767)) (node (node (lf 6778331173) (lf 139650862661696) (lf 6778331173) (lf 6778331173)) (lf 106115691405495) (lf 121510733373595) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 14631485526) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1581121) (lf 1008927826794610844)) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (lf 7315234859) (lf 127007083520195) (lf 7181459491)) (node (node (lf 3246879176145877778452) (lf 1785863) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4093943829) (lf 7315628109) (lf 1117020816129196200)) (node (node (lf 12819095707) (lf 117659019165736) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 423386749323493398) (lf 811059))) (node (node (node (lf 73735) (lf 3162407) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 123710025162911)) (node (node (lf 5570207763) (lf 11275378728) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 44535120453641) (lf 15906676901)) (node (node (lf 10404224882845128286226) (lf 10201735192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091751) (lf 6375989319) (lf 7584194667)) (node (node (lf 106113677910169) (lf 125356540198966) (lf 106113677910169) (lf 106113677910169)) (lf 499757) (lf 48934106505241) (lf 884828))) (node (node (node (lf 7379454313395251101828) (lf 3244351) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 139653681234026) (lf 128105521160357) (lf 128105521160357)) (lf 111063963566275) (lf 1843297)) (node (node (lf 117108525703317) (lf 15033475168) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 128106595131529) (lf 1908841)) (node (node (lf 2214830101) (lf 15301640209) (lf 2214830101) (lf 2214830101)) (lf 4362543145) (lf 62128917192781) (lf 130307833233612)) (node (node (lf 6644097059) (lf 136351925076026) (lf 6644097059) (lf 6644097059)) (lf 69823350956079) (lf 136904298930389) (lf 141304358772929))) (node (node (node (lf 918828892453732484) (lf 3178833) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361732267) (lf 8412634141899923931268) (lf 141302345490593)) (node (node (lf 118207768879251) (lf 10200743943) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 129206375243971) (lf 66528037642313)) (node (node (lf 8117414157133615939732) (lf 109961363914776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 14832836821) (lf 69826438324271)) (node (node (lf 125905424130211) (lf 123158724870216) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372719) (lf 122060556427418) (lf 3227913)))) (node (node (node (node (lf 1597603) (lf 3227927) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 128657222615126) (lf 127004935774371) (lf 127004935774371)) (lf 292768064398032928) (lf 53332690001951)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (lf 4094009381) (lf 118211393151171) (lf 59930162520101)) (node (node (lf 88520954929301) (lf 15301640199) (lf 88520954929301) (lf 88520954929301)) (lf 32988704571412) (lf 15906480331) (lf 59930565173291)) (node (node (lf 14966841503) (lf 126455112319016) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 119311441649815) (lf 2040021))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 3837174995301750325284) (lf 139653010145376) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9445602263833815416992) (lf 140202699612375)) (node (node (lf 3025491222364862709779) (lf 12483338298) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719399) (lf 3246987285079943315464) (lf 61029808136231)) (node (node (lf 120407194837147) (lf 12482723857) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 14027448519) (lf 7315742797)) (node (node (lf 123708011454621) (lf 136351656640566) (lf 123708011454621) (lf 123708011454621)) (lf 864795044787617948) (lf 66526963769369) (lf 2089087))) (node (node (node (lf 368669) (lf 3178821) (lf 368669) (lf 368669)) (lf 128105521160329) (lf 11953832472922519257092) (lf 53332690018385)) (node (node (lf 1237015) (lf 15436128358) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 6241361941) (lf 15704342545) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 101553901350691461298487312) (lf 62129856929895)) (node (node (lf 11476983971) (lf 117660629778496) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 123709622395033) (lf 141303889002688))) (node (node (node (lf 253959) (lf 3342675) (lf 253959) (lf 253959)) (lf 102816082649251) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 100615985488019) (lf 12214255623) (lf 100615985488019) (lf 100615985488019)) (lf 450611) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 4228128799) (lf 123155503644696) (lf 4228128799) (lf 4228128799)) (lf 1116998273120780456) (lf 121510330671253) (lf 110621361574202983892762670)) (node (node (lf 1026915284316102788) (lf 13422690376) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117023) (lf 1810525) (lf 3244301))))) (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 15034122336) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 123709890977997)) (node (node (lf 1302673) (lf 3277151) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 56630687899719) (lf 7181475939)) (node (node (lf 7895918115861830975622) (lf 12886007872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 5167996997) (lf 128108608430249)) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (lf 279256166205636634) (lf 52232641470535) (lf 62129856716849))) (node (node (node (lf 303109) (lf 3178785) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 15302606948) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744801) (lf 12913153249393488019486)) (node (node (lf 1319057) (lf 1106053) (lf 1319057) (lf 1319057)) (lf 12684992683) (lf 8486430125394151096454) (lf 486445941139210276)) (node (node (lf 6789122479188201341064) (lf 15704580202) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680279) (lf 15906480325) (lf 15839617226)) (node (node (lf 35736342732825) (lf 102266795671606) (lf 35736342732825) (lf 35736342732825)) (lf 499771) (lf 999917878962077846) (lf 16712016089))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 139653278580836) (lf 101716168335525) (lf 101716168335525)) (lf 6644342851) (lf 140202699579551)) (node (node (lf 1220629) (lf 1736709) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 110514274869385) (lf 128108608413863)) (node (node (lf 120407194820755) (lf 1736721) (lf 120407194820755) (lf 120407194820755)) (lf 3825655849) (lf 999913480378728646) (lf 7584194637)) (node (node (lf 8265006124671624741008) (lf 117660227125306) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564735) (lf 123709622509769) (lf 69826371108926))) (node (node (node (lf 1679505) (lf 3342661) (lf 1679505) (lf 1679505)) (lf 8560118009301034123400) (lf 125907840311491) (lf 436900847076180000)) (node (node (lf 47832447000599) (lf 16643981317) (lf 47832447000599) (lf 47832447000599)) (lf 91880723694654925561987088) (lf 8560262142083443753096) (lf 66527500754985)) (node (node (lf 14832345243) (lf 16644186232) (lf 14832345243) (lf 14832345243)) (lf 94300641436780481776779288) (lf 941365585509941392) (lf 62129856897103)) (node (node (lf 6778298403) (lf 128655746220096) (lf 6778298403) (lf 6778298403)) (lf 96111964126363120197550110) (lf 9150593986187708924056) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 1736816) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 123709890928845)) (node (node (lf 1433735) (lf 3342701) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 1253401) (lf 1736839) (lf 1253401) (lf 1253401)) (lf 3422855189) (lf 7315529805) (lf 136904835670185)) (node (node (lf 12819112095) (lf 105564391079976) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 423386749323591750) (lf 508967238012370992))) (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 16644784248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728417) (lf 123710025195679)) (node (node (lf 1543675923) (lf 10200743941) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 1646665) (lf 15638241445)) (node (node (lf 7969822190145161576584) (lf 16644104312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252231819058266134) (lf 6376005711) (lf 15772237994)) (node (node (lf 87045020344130017658339344) (lf 117659958689846) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 532541) (lf 66526963769431) (lf 141303956185273))) (node (node (node (lf 110512261243017) (lf 3211577) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 139653412798566) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 9371954918371161129118)) (node (node (lf 86321931657363) (lf 1785861) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 128107668906183) (lf 127558852591782)) (node (node (lf 981871590655615122) (lf 1786001) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023607) (lf 62128917192783) (lf 110016382146554406048989228)) (node (node (lf 6644080675) (lf 126456320278586) (lf 6644080675) (lf 6644080675)) (lf 35738356211759) (lf 119311441666201) (lf 17114579134))) (node (node (node (lf 1417373) (lf 3342663) (lf 1417373) (lf 1417373)) (lf 10994736874783114616866) (lf 125908377215173) (lf 141302345490649)) (node (node (lf 84023517546408279781031942) (lf 1187847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318524526761) (lf 120410416455883) (lf 66527500738633)) (node (node (lf 12684861589) (lf 100065759117336) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 5839151171) (lf 69826438324327)) (node (node (lf 6778363941) (lf 14228717640) (lf 6778363941) (lf 6778363941)) (lf 106115691405487) (lf 122610245001371) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 123159664394326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356260897) (lf 1826911)) (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (lf 3288703013) (lf 118211393167559) (lf 106993846205060452603936802)) (node (node (lf 3246879172297385738248) (lf 1785991) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 32989107339300) (lf 14027432139) (lf 1117020815994978472)) (node (node (lf 14966579355) (lf 14631108648) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 423386199232135190) (lf 679987))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 128657893703776) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545760) (lf 140202833862863)) (node (node (lf 1812127763) (lf 12214255621) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 44535120437257) (lf 1062977070777794724)) (node (node (lf 1270031589472165906) (lf 11274616849) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105015642742935) (lf 7449731143) (lf 62129722712141)) (node (node (lf 123705863954585) (lf 126456051843126) (lf 123705863954585) (lf 123705863954585)) (lf 499741) (lf 66526426882073) (lf 884796))) (node (node (node (lf 237585) (lf 3277119) (lf 237585) (lf 237585)) (node (lf 128104447385737) (lf 16643981424) (lf 128104447385737) (lf 128104447385737)) (lf 1613893) (lf 53332690051161)) (node (node (lf 702645114753925252) (lf 15301640197) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819226795) (lf 128107668971721) (lf 62129454243941)) (node (node (lf 4093911069) (lf 15302008932) (lf 4093911069) (lf 4093911069)) (lf 4362543129) (lf 62128917192777) (lf 130307833233580)) (node (node (lf 3615787041520735256611) (lf 139650460008506) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823350956063) (lf 123709622493337) (lf 141303956119745))) (node (node (node (lf 253969) (lf 3211601) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 8412670170696942895236) (lf 141302345441441)) (node (node (lf 100615985504407) (lf 10201653272) (lf 100615985504407) (lf 100615985504407)) (lf 797232803100295312) (lf 129207314784459) (lf 66528037642281)) (node (node (lf 1302559) (lf 14228324376) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 14564368581) (lf 69826438291535)) (node (node (lf 125905692598437) (lf 125357748158536) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372703) (lf 999920078253801626) (lf 3260681)))) (node (node (node (node (lf 873787397950718084) (lf 3277079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 14362214486) (lf 100617059377319) (lf 100617059377319)) (lf 292766964886405152) (lf 69825498701903)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 7315234853) (lf 127007486173379) (lf 486445941139456068)) (node (node (lf 101715094462613) (lf 15301927012) (lf 101715094462613) (lf 101715094462613)) (lf 32989107224596) (lf 14027432133) (lf 495455339820105802)) (node (node (lf 8191210140627843104918) (lf 128654135607336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362575931) (lf 122609976533143) (lf 1876181))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 3837174991453258285064) (lf 126459138850916) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1597507) (lf 122610245099679)) (node (node (lf 10134659219) (lf 12885426181) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 3837319124235667931144) (lf 495453140528414790)) (node (node (lf 102814874558611) (lf 12483436602) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 14966989007) (lf 7315742765)) (node (node (lf 123708011454617) (lf 139650191573046) (lf 123708011454617) (lf 123708011454617)) (lf 105565801365676) (lf 66526426767385) (lf 69826438225983))) (node (node (node (lf 630829) (lf 3195205) (lf 630829) (lf 630829)) (lf 6789194545579406164104) (lf 11953940561512599404548) (lf 53332689952801)) (node (node (lf 30238247673875) (lf 15704342533) (lf 30238247673875) (lf 30238247673875)) (lf 62125695688745) (lf 7969930299079227113608) (lf 66528037642343)) (node (node (lf 6241624093) (lf 15704662122) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 114912858317001) (lf 69826572574827)) (node (node (lf 93469629776035) (lf 14631305280) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 136904298930329) (lf 3162371))) (node (node (node (lf 385055) (lf 3178845) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 47833655337027) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 12214919222) (lf 118208171532435) (lf 118208171532435)) (lf 483379) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 6375612447) (lf 125354526933016) (lf 6375612447) (lf 6375612447)) (lf 1116994424628641944) (lf 14295802005) (lf 62129856946281)) (node (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 6510321741) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p2313024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb42308a6f09c52bb6451802116cd29be5958a6f11962d3c5a28b6311a616bc31988af009e0374097812d02d22b8c45f81b503422de45b788db15da19ac46b854915ad2b7e06e8ade96c718cc45780dd009e2d1409680d11656228c01086d516f60d2c45b8b6309c611845b3cb67003d2d8e5958633115e013c06e8b45025e04b40b48b6315c622fc0da86d516f22dcc46d4b7b8c6622bc02780dd168a04bc096816916c62b8c45f8adf95fa22dc5998adf11752d8e36a8633115e03740278b45025e2cac0db8b7311b62d8c5bcc8a91146126404c8b7784421b2a571cb2b06b2105445481c515fa025457188b696c7138c2378b6296e71b7c4714a6f8c6622bc0278b2b01ba22a445185cf168a04bc2d285a3092e064404c8b73117e29bc5bac34b15f92dce45480dd0c6622bc2e7804f168a04bc09681690b46064420a8af103892dc657e88b6968b0d0c5a24b6f8c2e06fc469861b0f9223aa5b6c70d0e0e2bca5a7cb4f118d2d9e10d833c96c7238c37488d696c31b945b64b4f96be2cac5b18b6116be0d0c5958633115e03745a788cb16ce1764461834b15a22da65b488b696db00a401184be96cf2cac5a788cb16c22d7c1a180dd069622dc5b388c316d72b445b4cb0111b52d3e06e8633115e17142d2847d16c22cac014802316ce230c25f86ef169d2d9e5af8b2b069622dc1ac88bf068618cc45780dd009e04bc213833a96c3231c2d58b5f165618cc4578b61119616bc2d988d311862d940278b6296cb0d0c5958633115e037409781bf06b222fa5b0cb5f16562d845b1c35d11652d8606e85ab0b4a168c2a28b5f06862cac31988a911462d8431a809906b20d2c45f8a6f916e0fd4537833e96c303742d585a50b4615145af8343165618cc45788a91146008446985b91186124c027812f025a05a40c880d1038a026400f842704320d2c19f88b696bf2d7c57e88b701ba009c012831f15be22ec59983af117d2b8e06e8ae296bf2bf445b8633115e009c012836b101f203c45f4b458c6622bc013802506de2d125aec47d0da52d6e0ff832a95a300a401186e515a12d661e987c296af07fc19e4b558c362ba2571cadf11762b8c19d4b538eca1f025a8c027004a0c7a574c3d30f8918ce57488e706be18ca57cc08507ce215e405889510ad2b6e0ff86c48c6718cc07388b715d2239c06e8adb117e231c56f88bb16660fb41b48341116607fc57c86f1169f1e7c46b4b2d8d1a1b7c591c4870d7d2b6e0138025101f0ebc18f463381ba2cb457488e711962b6c45b8633117e0d7c56f88bb16660fb41b48341118e22cc0ff880f15f118ce1af8027004a008c18f811b082e06b431988d295b72ba4473835f15f9203e37386fb101d221e2978b22901f2b6c46d47ef810a1fbc40747eb90161fac4438626969b0f1c5874b4b874e0e1a5a4c5570cd52d1e1e3833a968b2bec45b4b418c2e16a2596cb2d01ba232c5748b4111cd2d0e0a5839a968316f42d58af111a52cfe3bb87c08f8f187c3e34b3d8936169259dc76516731a1435f4b378d0a1b0a59ac6850eca1b5c3604b3387da0cea598c2230d952cbe2018394965b16dc595cae911cd2ca624d86c8964f0b6404c4b258c3e19ac591c5310f812c8658185a2963f171c2d14b1d8c52168a58dc3050655208644e882096330094011811a962f1f1429c87c2962b18f42fa4b138c8a0262411c89f10452c463a086d7158d2c3e30d87c4961b163c29b87c096171dac3e04b098d1a1b02583c3a10f712c1631d84fd0bf52c0e30b87c09603088c19e4aff8c2e1f1257ec027004a2bee17e831a95f3009c011823e8c67231c2e085a30c2e18cc3e288ea95ef13fc2fd4af58c0a17d2579c8d715da236a578c5a30c52233a577c7650f852bb63428029004e1a8a575c63d0b512ba63ce88c695cf0f1c1a04ae5913620e2571c8a9114610041ff809895c30214296809895bf0bfc56ec027004a0c6a56dc8c315b3126c5674ad788de139a56ac48b0b1e14e435f4ad389361b3a436c89b10d92b4624384be959f170c2d24acd8faa171c31986809087209444a884295970bfc1d3831695931a3c2b78798958f1a143504ac58e8e1d240304ac390e2227442e4ac185061cba55fc6870e661c8255ec6870e721c7a55dc1430296052455d801f04ee09f403a84ef01312aee0a1814909e613e403a827301312ae627f8283003d2ade28e82a900e92ad628e85f8956708243604ab181d603a4557c20d041e29e653c800a955b101c32387ce9557031c18d4aa9829617d2553ca9f0f9d2a96073832c954708241954aa18a521c9a54fc6430c82026254ec40507352a6e394872f056a147403a4a99900e2a5e03087e58fca1fea54ac75d0d811f7e3ef800a952713fc3964a91801601843ef889d0ff12a3e37486a095172a2c4024a8d85520e4a545c89d10e92a2627e8a878c8217c2542c3dd0f852a0e3a08a81875e1eda53fc49b0b4129f62488a7b89f2115253cc0850fc6227c4034a778fca29d6403808494e711443934a7189ca138c28f856894df087c04c80a5014e24d4536c36f025d29ae07d85a494d3282c36f8a0e94cf299c50b85b913e1299e2d785b313e929961a583591351298e5318a45149a1b5c52b4a6394c628fc36f8a4294c71b643748a4a94c328642d78a3294bf284450185af140d29760a6800d00e9) (ReplayFast.packedGroup 6 0x1d264fc04f037e17740974c9d9422280c2d58a5f0b6e25dc0278ae2990b321435f4c9b8d3e1e2422b8c958a92137a55ccc9b06d20ce41118a0b157232545084c9b957228443cd8a0f06d20ce40ff822314162ae45088c8d142631a45044c99873a1eda64bc7410f6d325650786d71921324e50487410f1532463cd8a08991f18ec50245b58b5616c42da8a0713de1f5c38787b0991b1f4c3e54c838776036255ccab914060da419c82231416323c4f786e506d20ce40ff822314162ccc081890f1292087c04c8c8d1426232410d8101003e127464186c10d0a1a345048a0d09f61c9c3598454991f2ae4501890f12920da419c821f1666040c04c88c90436040400f849d0446282c64786d91412118c22a84f91409323e1b483390446282c464890f04362ae45018949043e2ccc08180990202007c24e8c8f03fe32345098c830d81323e342868d1412283423184fb08a9320e1b48c830671323632287ce9917185c3e74ab99572284c1b48339043e2ccc6438c8983361f3a643c90f129202643e78641140932163c9859295730da419c8ab91907088c640ca0b18ff1d945074c7d8a92139255cc3690672088c505821b043e2ccc5348ab898f7118c2714ab9867207fc487894911921f0430b8a050d821b14342868d090e282450689ef18f602640a480fd07362ae42fd4c7b89fa17ec0a5801f08c629f263bc39b0726059454d4c5b9326088450582d503fe316c509876518ed316e4c9822114160b5415c81ff128e231c4868c770ece31ec50184870d8613043c987950b26316c19581850092021462387f098f70b6463ccc750f9d31de3c486c10e621a343948a0c98eb18f450247578d821b143ca858d065d1d563aa80730ead31ce1738c71810a311c4234c6f891a211c636c89d10d131ae35086a70d121172634c6850eca1b02633c223067131961118b5e98c708a41a04c61890e165262fc0e70b29055e30087b902ae199a62ec3e50c4a1f1262dc0e70b6a164a62cc5570eba1b8439a878898af1b643614c5587ee03dc19d4c5393a20e844f34b2780822c9a628c4050f95313e48b8098989b0bfc17e89a6989724bc04c4c498d0a1a1c5244c47913a2012622c4510a05310e4ab85fd17f2258a620c7cf0f920fcc3ee4891913a224261fc08501da202c44a881e987b0f1c3e74c3b85fe0c5a61cc403068130de0ff86c2986b1b5c34f4c338f3a2522618c5fd0f6929fe2e18a7e98230f1c6084c2f8d1a1dbc5594c2d85fa0d2c1964c2b878e1f0a614c01b094204142d44c27820a30960618394981b303418d4be58b5a2f92611c21d0d953086023823e97bb0d2c5ee893a97b30f1c1e68bd895af02ac0528ad6983f16b42438557097530761e687c298371ccc60cc6870d41305e19486c496d70d0c5b54c1590120212609c4870b252dfe1b28b7f12712ee600d814b1771304606e832c981f1d0434f4c0d83da24e2605c0dd0b2930261d787ba980f1d046014c05929218144a74c038f3e255a600c79d12cd2ffe1e38bfd873a10ca5fdc963129217f43cf895717f31d043da4bf787da24fa5fac75d0d1a1afa5f9c5570b7219925f8c2fd062d2fbe07d8a6e979f16f45e74bed83da2b1a5f5c1ed0d452fa6398869e97cf02ac052849b0e0617342724be58aae19925f1c1ed062d2f8607d836b025d2f7605380a506860d7c5ee4bdf8ebe1c9c4af4bdd926a2f6e07d812e97b30e5449f4bd781b603125eac12f12692f4e0f6831a97a30b941204bcf835a199a5e6c0e70b212f2e172878a979302a4052837116c52f1e3af87c0978b0f1c3e24bc3834619aa5e0c06109d621c43fc4b7f815202941a1835316fd2efe11486d2977b08a43674bbb8a0617c25dcc5030bf52ede05480a50daa1bc41348938976b1dbc35f4bb38c361f025d8c5570f212ebe24386c2975b02a4052822304bd2eae3b786c09753116c34f4ba78ade1f7a5d2c3c906592e8e39c87b697430d0c5cfc2fd065d2e7634387330dd21a7a5cdc1a7019604523f1c89f0fc52a6654c8084973311f42c94b97853a0a5c20f4b9581ce0cba5c9c5570f112dae05480a706b20d2c5b589409723032c18c4b8f873e106a5c6c35905fe0e7c18b4b8b8ff201825c4c37512712e1e1ce87b8970b0e9c3dc4b838e6a1ed25c0c3f308712dfe133822312752df639c87b494ef29dc3fd4b7b92ae2de63cf89488fc318b44a747df8fc21f7a5b9c3c7073a10e25b7c4870b1d2dae5b5893a96db1cc43da4b6b87f210ea5b4c3af0f712d9e042877b101a222444b4871913a21c21e0c4510a3211e21dfc3c100de0efa5b2c36916c7088c1334b61844e1b2a5afc36906712d3e25186c8968b149423c4afd808e046a578c49d08a92bb61fc87cc95c70dd40df812e901f2cac40788b306ba2d7a56fc4990d9129be2e285a4901f037456f834316560d2c45b880f118629bc46585b316d52b7e57e88b70c6622bc1b78b2b101e230c53788cb0b6603745b54a6f8c6622bc53785c5118d29be06e8af11656234c40788c30b722d1406e85a508fa2b7c1a58a6e95bf2cac40788c30b722d1423e8b2b101e230c06e8afd14df2d845b4480f8c6622bc40785d9118d203e4638633115e013c06e8b45025e009c0128a6f16ca06fc4074a6f96c62db406e8b450c6622bc027812d01a22cac097816915c622fc56f834b116e)) (q (ReplayFast.packedGroup 6 0x10541c18947118e24343de87d5140e2aac4bb85e301ce0cbc19682c919e632ac0d481a307d2214c42c889f11121fec4068ac5010a1e2c67bc5310f2133ce0ff87bd0e1a0e0c4a3890d19e633d63658a0a99e732d43c78c850a9211f42724cb599aa1af40c48594955726b417e870d121e23240278127018e0c6c0f08265151608cc5558aa7892a1b22545c1dd0725136e4348a0f05e60b740848ab9135a29c42c184af128e243465a84db193a33cc4bb80e7154e284c67886550e822fe43c8878b18ba143444385590eda2a2a678cc870eca33c45054cf3957226b4538810910d232d426d82f3193e2a9c3ec4aab9556007a678ca070c36339e2ca847d0d91136e50784310fa6284c26d8a0b19ce33be4bb86cb19db039c0ff82fd19d70d241974ce7809e17840974cb590d2283c179870704b6282c65a8aa7921e25245534cb3953e2812434cab9135a29c4434870d05fa339c1ce879b196533a617e8cc304d1339e55c89ad10d20bf4386810914e2160c4a388c71292232421981a10f36284464e834b195609a413381e103ee07fc18b831b065e056c07380e912ee03340dd881500ea226c2828ce58ffa0ed403046d18da2282a434c869194f0e746534cb394220d2c18b8cb303c207fc134832f009e32fe0738976994f282464b8a0e90d3282465f8109157226b45388583086606846728a11193a32ac134826703c2329c5098a0f03fe06842578235128e231c4868c6914160884673897701ce0d4c08c832f009a1e543cb87f10d4616442c9889d0c461104434848e99cf243c4a481b515be0262653c90f1292283c6538a0b04422a9e5538a0499cb282465f894911921f5c6448cc6997f283c65f8ce3873a325a65fcab9135a29c43878a110b06042464e8a0f0e0e282c21981a11956329c65accb5142532ae022804f12ee039c1a98118994f1d0456381e1121e252412f87cf140a329c54f4109957229c42c1890f021210b46554109957226b408482fd0e1a03745388583121e1e6c508834b065e07fc1338cb3009e10cc0c6810a82130424216890f14e2160c55c8cab984a32fc08641099412042453885831955320e05f8c8299c310cc612818d021932ae5048ab9121e232450787411912042c0c68c8b993210ca2dac8c90b6a25dc644c04f04d2099c0ec81fb05620a941c94c7b86960cba26dc7650fae321a26ccc8b0b21042653885830e0e282c5078109085a096c65a8a131572243c6128c890219042626c810914251366507870714162ae45388583121e1d946438c7b0e82042c0cd818d17f232ac2fe84d909b619ea63dca0f0e0e282c55c89ad082a251c463804f0bba31ea643cbb3140d0426507870714162ae45388583121e1d04643804f021232646124c878d0a1a840f08583121e097c3e7819b021a321c06182d50735333619780dd199929c65018a7119bf282c66dc707165132860ff832e964319d42194b1397462832538ca03157226b411a8947118e24344a488c914e22c8434c870d0f36284417e834b16261f2c5098b1f086a10dc16e82f5141e1d943c78549194225dc664c34b0eca336417e87c307ca0f8c6644cd9841a1a443604ca18e1a173c02781bb1942139a58fc94911923362589c79b157226b42578b1f05ba283c5898a130eca1e2c3c7850f197b284c4a3890d0fb219543e087c3110e15640c483e315152c4e487894916252c7e3868ab9135a0bf43cd8a11069632f466d8a0f0f36284c3b287d90f82185c58f4cdd8aca19ea66dc70d0f36284455c89ad06960bf44a488c90faa331c66cc39d07760ee418b807503c211b466bc7b70e621ada66ac7670ed2215e042885707d132f62e7804f025a04bc0638431063607841344b2194122c843e58cbd1425334e65183948b9b1c3c2e687b0964329c459087a099a31dbc3e04a8b95160212667c7410d412c4e1798aad16261f3a666c5a9191f243c4a48c8f013218fc5024ccb85060e4a663c395194610ca590ca030b9a1f4c5098a0f0eca2c82653c2d5072531ee3b28685095e08d465587430e8a31a459d81ff041e11f412f81e10d46115c220845d09be21842a4889b0f1e212c1734aab81820e52538cab9135a280c11a890f128e231c48689491192037465386990e1a0bf45388a130f362844555834b065a0cbc1f283e303fe083463d8977198e0b745078cc98eca1e2c3c78749110e0214403889f105f1fec4178ac503e2032c18d4cc7886a0984662c39d1987078418b4c7b8e1a03e42e7804f01ea099c13282f303ea026400f849718f52aae3868ab9135a0bf406e8aab12ee0d2419781ff1966243c6604aab8e1a173c027879b14220d2c17e832f03fe099c132843103c22aac0984a718f962ae44d682fd0e1a037448787d30faa28441a5832f03fe29c46598cc1984a041465fc193072932ce1ce842d196529c64a485cf009e1f3c322859f14e1329e5048caf1426329c65eca0f19771d9465cc7410f161edc65bc2dd073a10d265ac7650e8232aa653ca09194e32bc5018cb1141d32ce18b81e104c1309e0c6842f184d32c65098765167611f43ec87c10b8e185c2d04c7598ea1f32657cc79140532ae34286a10f161b040f08caa995b18f43e74cab85ba32a60ff825e994f280c38785cd0f621f4c5078a130eca1f0430b8ca58b4211f459d4ca3831605840e14ca188da) (ReplayFast.packedGroup 6 0x31dc250821d193e0e3c00f83bb17ad0936487894911921f4c5098a0f0eca282c38286c90d96128c2508221043a026400f81450f360e546718a08821304241bb8a1106ea25dc55c89ad05fa097411a8415095e0d0c3e58a13049a039c2db832d065e07fc48688c7128e0f8c1f285db06521f022edc61b0c4602144058805112a227441587f1009a045c08c80cb03610ca62db8c7f14161c1c434424d941e04241a18ab9135a0bf41ba825d163e280c1948a0b0e0e126c12685db0b8e2b82126c24d0d9d0ca61948a0e8bb7252435e4329940620bc11a8ab9135a12bc084834306ee28441ba897704ba1f2c50982fd128e231c4868cd919062c7c2ed85c710ca31a463e86bf0d1e1f0c19487e30342332416e84388bb71f2c5098a0305fa176c5a04b1f873a1edc3a08a090e1a2c7a2edc20f082a25dc3e58a13128e231c48689490bb6332416e86bc8bb7251c46386850bb62cea641cab9135a04241a1837714220bf41ba897704ba1f2c509882f0b5616f4503890f18fa28243868b1f0f82185c66085a298fb2cec634c47d15c32814538c6290b41176e3a087b70d3e0ed422085da90cb2c0c634482f84ba1f2c5098c7f19bd1f8e08c8115009a03243f986d18fc6002a35eccd30871176e3c5878905ce142c426845d1112219212ecab9135a042417e837714220dd44bb8343095e105411a8947121a0974504870d0bb616dc073832f065a0b243688a1307ca1af43e08623010a283c4028a71113a1d243a38847197a0b9c3c746bd83fe1af2368c10906862ae44d6837714220bf41ba89770bb6039c196832f0b6e160c12e8a09082a0e0c3ea8a0f140e178c57082fd01ce0cbc0ff8a090e1a33d417e80e7065a0cbc16485b714121c3411a8947118e243466c8c8508fa122424586d1179a15c4557817d190631f433546d18f7a251c463861d07d21b44429889f105d2b8650787bd03fe1c3420a8947121a32d467a45db82120ddc1ba8977157226b41a1825d14121c3450185db05fa08d45708a0b18f2283c257841519552d0619786c501ba11f45a087c09957284c5088cd905fa251c463890d19921f0c15f8a710e9220bc173889f109129c63c48a710f6931a619786c501ba11f42d34ae18e1a126c36781ff04423332417c749105d1b464a388c71955176e63c8a130bb6283a12ec10906860ddc5088ab9135a0bf41ba8977095e08d412e8c690b6e039c197832d05921b446578ae1141d32be20a8947118e1f545078a070e8232ae3c587890f6e15541db83b519370b9c3f2c0610fca2122368c1ff01ce326c50986bd8f7e165423e86bd0da1326e4a388c70faa1f3c5078a070c2e1d045e68793193531a66348a0e99371edc3da869f076e0ed4647c5ff088a31be030845d0ffa218644d886098d3280c12e810906ee2ae44d684af18f2284c2ed8ae18e821e245fc8a718a1a32f22edc7651652282a26dc2bf057a0caa12ec10906860ddc55c89ad05fa0dd44bb83830e0e09745058a0f0d0a136c073832f065a176c5098b3b0eca1f042c387988bb725dc50885b70b061a1420a8947121a1ef43ea8cb50bc632143a0847d1935136e5078707141604241bb8ab9135a10ac1ba84af082a08d44878947121a280c26d8a07195e284c6348b3b0eca083c23e85db14e2323c66085a894e31ccc506867185020e4a2edc685158e1a7c3c5878903de1104173854f18dd136e50787d51961042655c89ad0bb6136c4bb834905fa1c340848a710f3628443388c8303422c7c21b4671895e08d44a3890d118e136c4bb8a710bb604243cd8a110b6e2ae44d6834901ce0bf4386832f03fe09940f08317073a10dc0d08119009a1fc444e8805065a0b246558a0f05e60b7420a890f129219c45098cf107ca06e4570467192ee1e6c50885b70b061f3467986710bc532ae55c89ad0bb6136c4bb834914e21c34084843508760e740d08ce919061e6c5084c838b6e32aa26dc8c90212320c503804f157226b42ed82fd0e1a29c448789490f3628441a5883905e60bd45078cfb09b606ec0da8075013211b42af84e10932282c3e58a1319db1d945d944db886e136c662c39d1967031c18c4839886a331413448098c4a1efc0428331065a2024183889b1072084a654c89f10bd327e66984369907013c6418c9e8bb728240848ab9135a29c467e897701ce32a450785db142216dc1a98cb314161c1c65dc6cb0d9207fc23e832f0f2e164a659ccbb0f96284a2edc2f3157226b45388109121e252438787b10bb6281c6768cb3142533b65078ced17661d9467a4ca9957226b45388cfd12ee039c084843508760e740d082fd069216d450885b7062e0cbc65581e1195116d655c89ad12ee10d41a4843b03420e74073870f0b6a33a4022811899fb04242f087a0996732cc3e64cfb821217840278a710b06232406e87cb1426320c52f8c8719e21d943838a0a990717740df8131190610da2f0c70f0bc21ec2644c70f191121a63df886899f311f42ca4aab8182058c06c48698b2a11f436641db83b607ea26dc04f024d04260848ab9135a29c411a8947118e243443482dd05e610c42168a0f09b6282438682fd0f3628441a58cf914262aac4bb80e7065e07fc6648cf495572ae44d68a1106962aaa67ccab9135a29c4084886909b62824179842d0f3628442c18c9d06960bf4507843105ba))) (q (q (ReplayFast.packedGroup 6 0x2d0663c876514162ae44d6824d14220d2c0cf810918fa280c5a080fe8967282c2b0852d128e24343b6875f0f02283425984f1140618c4251854695772aec5074c47988e021255dcab9135a0934508810913de16e463c819f128e231c486855705fa0d2c55d87890f1e0b7426d843b034219ac30f8c5a95772ae44d6824d142204244f785b90aae31e40cf8947118e24343b6876b0ebe283455d82dd0f22316e2ed8c6918b52aee21d81a11575321e31687cc98f331e45094c83890e321263fca9f158931f617e890f1292232421a843b073a06fc18b897700a607840738ca104bd31e63e5819f833e283a63ac4c10986110422f4c698c020edc3dc4bd78f6e1ed41db83b50bfe01823f2c2cd05960caa2edc3e504b718843e2419f957226b41268a11021227bc20a8235128e231c486819f06860dd44bb82fd04b6176c50180e7065a0cbc1f183e503fe2f5c32a8a9f184e1f043f2862318b729dc5624c2787ca0f8c07385bf046a251c48687650ed6282c042886910161c0444a8a0910561d040d884b297af039c50885bf140e321c30d87650b2a2d7450545db84b6093408489ef033e0dd44bb8ab9135a0bf41a18415046a251c463890d0bb6215c3fcc7c307c60f943f28749153e2b143fc87fb113a227c4028849010a0b9c2a6878e953f032c1db831890af1d945eb80fe8bb71ef43ec425b849a284408489ef033e0dd44bb85bf157226b417e8343082a0e0c4a3890d14261f54503855718f2280c073832d065e0b2412d861d0c32215a12dc66b0b2a068c2418856833f2ae44d6824d1422105411a8947118e243454f8a13033e280c12d8c5d0f861f041f18623010a201c402889f113a1fec42385db158a202617e834b0cef0edc43287b884b72ae44d6824d142204244f7819f14062a7c509825b128e231c486894911921db43b5875f141a19dc32a8c5d010a201c44f87fb1102202416e82f5184e1cc43a08ac50e4e28240a880750a320bf41a583b719861ada613c7b70f221ed40af8c269013251c3b5890d0eda2ae44d6824d1422042462e8085100e227c3fd8765118e20240df843306960e743db87b9158a0bf4432c15d063120264f785b3046a243c4a3890d129223244bb805301ce0d4c133880903fe2f343cb832e8cef2a7c12687d88ceb19dc04c419f84b62a7c509824d0fb203fc32a858314222ae44d6810913de243c4a3890d033e0bf41a587c30f820f8c1f288650cea0b743c7854d0fd71fac04248658c2e1d045048731129223241ce83bb07721ee418b80750bfa078435b85190be228120cfc25b153e284c12687d901fe2ae4432890f193219d207fc90f129223243b28a0b0d921b2c25184a10442087404c801f0c6a06e40a280ff033d19de33b83949577243c4a488c90cd619b430b85fd140a17c42fa8abb18ed1d5e3a487b9062e0c640f8815d10661d5c56247e58f6e1e242ed83b7076a154c3f2480180c21d5e444880084b7093454f87d91426284455c89ad021227bc20a8235128e231c486825b140616cc62e8c5b0f861f041f18623010a201444e88470bb61d04504870114160bf41a5848715921d5c5588c8498b7317432a8415046a251c486876d0eca1dac50580850e02201c4058a09113e22543a0888110561edc3da839d02be06c42598977037e10cc16e8791184f154c30144b38b66039c1a98119101216542c884b30f261a7a12dc24d153e284c3ec8c2718b60b74218842d04b631a43808c9298d309345088ab9135a042411a8947118e24344648a0b0e221a6466489770b962b8c0988c250f1e1f0406c85490c2e05c433d4c5b849a2a7c50987d9184e284455c89ad046a243c4a388c70cea0e741a582fd0f6e1ee418b83190e821d240ae8a09158a1c043fe8a0b1136336441881f0984f1d945ebca0b16831c043d04677828a007a33ac4330cea19dc0df8c270b452a7e3ea8a07157226b41268a11021227bc2dc8557046a243c4a487cf0c2e19ac0d08a05153e0bcc219834b073a316c16d828116772834417c7350f6d09361268a0e8bb71e2c3db83b505cd0936464894906ee20bc5a08a1316762ae44d6824d14060424487879b0f6228243a085db1766281c2ef897700a60d245eb839d0f160b746744bd790ca10d22edcab9135a2cec1bb882f0f3628243a087b11682284c1268a03021227bc3b28a0b0d9607fc2ed8a070bbe2c7e58f89768bb7155c64c85db08692d0641787ca967720bc1268a03021227bc38587051412282c50784870f962cec509482f849a280c3e987d71426281c4178bb295c31d04648482f8fa6284c1268a03021227bc5078ab9135a0ddc3b2875f1416283438286c90d9607fc110821d163e25dc570882e963f0bf40738cea95c3283c1ce879b192e2822417c7d7140e283c2ab890f12922324417801f072a052c502482f893e114c04c8727036a1cc421985db85ba1e42126ca0f06ee176c3cd8a09049a04244f78741105e1ec42e48b93140d20be4878949021227bc12685db105e284c1bb879b14121d043828a0b15c2281c2e48c99086a10dc17981b9013218c46524ae18aae0ca2432c2dd0f1520be63a85db849a04244f787d7141e281c2ab85da8fc7037419745db99220ca63a08788849b0934507825d8f96284c1bb890f129223243b2875f1416283438287b10d921b2c2e485d10b3a) (ReplayFast.packedGroup 6 0x21640680848fff202c0424061900601823fec7fd00c11fb63ff806080171fb400547e98fd2002a3f3c7e700152d063b28cd4967716cc6304ab1806e2ac2557c039155d2cb600b8c28963f1a1462b4b1386ae2e6a2f0c75d16590dee1bd85e095a30dac62a4ac58dba2fb22aec5b315a10bae05082ea85d3028417442ed81420bb20d7c09f035d06c604f81b0819b009406642e781420b9a0f8c02703e103be01b80ee81db00dc07642138072084a108c0390421085601c8214842f00e410b448d80761232247c03b091d1176014845c88bf00a422f455981461562025c0230095012601180488ab7028c2ae42a58146156a026c0230099076e15281da95771c145e44ab980622d122b5c0ab0ad512b602184ac894b010c25244a9808612a2255c0430955129e02184a688ef00c423b4055807a01522b6c0ab0ad915a605585688acf02ac2b340d7805a035a06cc02d01b10bde05482f685f702a417d41c1814e07020e3c0a7038d014601e805080a700f402941c3814e070a082c03f0209041e01f8106821700fc0854231808208c2116c0410459043601f810c88e700c423940db805a036a17cc0a905f107f601781fc838b029c0e24233808208ca117c041045d11e6018847888eb00c423a447b806211ea0fdc02f03f507e601781f89557029c6514a77805a2aaa42bc51918890f0601883c08b9317242d04839835a0d5c20d480782e618543abc073078917de027812e86ef128c36940ff81fe17dc508837707da26b41e387570e020d2c17e880596b61b2a3abca0f01fe0fcc50983c70f8603fc1f98a1314121d043af8a0d01fe0fcc509890f12920fbc1f88099078e1ed43e285fd0c2e281435ec4fd0be119d627e87268bef1e6c07f83f314260ddc382890f12920fbc1f88099078e1f0c507875f0d9228342a085450e5e1c9c1c8827b0eb614a42fb8a048b6b2c3c501442989fa151a1bbca0b01fe0fcc5098a0f0eca30aa12ec3491549092659d8a0e848f0f8c3e14245809e04c2084cb13141103fe08480ff13de091435e8a10848b27bc3cd8a090dd6283a07fc24501fe042436a8ab9135a251c463890d04ba0e741238429141e09243e58a1306ee28445948a030f82188c3ab87b686ef17342f08cef1405091e12e83b9129223241dd8075048a03fc08486d5121e283c12487cb14260ddc50886e914122ca42da846d0d961b24110821d0932125404c801f0372051421d839b048e0a1c3a886b68b6b281c5d98a0286ef0ddc2e685b484bb042436a890f1292232433a8248848b042412282f3085a283c124825d13de1bd441c8a1084bb232448781090daa0924122842d100909265078109141629a436b8a76848b04241228a11100e2ae44d68245142204244a488c904ba0eec21583b9069601d45088a69073a1b5450786e914122cec236839d0ea21adc365824919d1097612e81091192243c36a8805929219d636582210ce909761228a1114d20422126c26b0e4109160848a0f100a0ddc3eb894911921e6c6448ca7198d03fe08486d5121e2524464824d01fe0bd4507825d142229a437a86e90f9627bc5048a130ebe283442b83bb00ea11b43a886b7048a1b2a42bc2f310ad097608486d5157226b41bb825d0f96280c509876514161e6c3658a0903fe1bac4f785e1163d29de6488a1081ff042407f8a0f0efe32622daca030f3617842da480793de1af637a8a0e81ff283c084824d086a0ddc50883750f96284c5348ab9135a0bf44bb83430daa252435e80ff140616dc073832f065a1fee0ff8868849b093450747f998d21dcc0428807113e1fec5eb873f0e7a0182126c1090daa243c4a488c90ff20bcc216824d14261d943af8a0b141a20e450886f510ae27ba42fc46308a919d636586c9151619d242bc393050619d436448398daa243c4a488c90d961b2454588050ceb126424a86748ff304243bf8c9902121b5455c89ad049a284c3b28a0b0ff203fc3eb8a031422215c1a1837512ee16dc41c485782120934509876514161fe43eb8a110dea27bc36a80ff14062ae44d6890f086633840df8c9d12ee0d2c41cc0e719751fe612687d902121b54487894906ee10cc36586c904421fe4402c9ef0dd632423fcc4990132062c1ca424d82121b5448789490fa6284453486f513de1f3c36586c90442126404c81bd832e0e520cfc0c902290426507810913de067c1ba8977157226b41a18c79082a08d44a388c7121a06f417e87f8837b31e41268a11021227bc0cf837512ee2ae44d682fd068610544a388c7121a2a7c0de8a07100a215c501480581ce0cb419781ff184d06f63b5876d18b6176c53b8bd6833f283c1268a1118f22ae44d6810913de251c463890d037a067c16e878f0f1615343abc34b05fa1f0c1f183e5010a201c44f87fb0cee2b12259c15d0f71067e0de8ab9135a0934508834b05fa2aec503819f021208d44878947118e2524464843508760e740df8053197220e43db8a090eae1c0466c8a0a837b2aec5038b4105ea0bcc16e8c790eca282c3b5876d157226b41268a1106960bf40cf810913de08d44a388c7121a06f43c087410e8e282438080ff140616cc62e8085100e201444f889d0ff6217c3f88c7f009231d20dec7650ebe2834487894911921e443db839d086e06840de81b9037e01d404c897709e212cc39387511411)) (q (ReplayFast.packedGroup 6 0x251a40fc79d192118ce30f8d43110e067e2ff8ceb0cd5008e01280230c66045a077c3df07ba0f8417f861f0c36196c3ff8a751632209440f8a97052a0e2409b80ef033d30a617f8add185235863ce890c917f03ec0964005800a1c6e1d389471a561e7c4aa400585fe2b7445f8b850bfe0e9c3db8c6907be0f8417f8c29006e001401a892d0b7a0e8c6af811910020e2432d88450f821c6c1374c29970a17fc63483df07c20bfc1d38c3b0746357c0f18a9710020e2453a88450c3e09bc3fc87c0917f0e9c61488bf12ee34ac3cf897e98530bfc30d8d6115ba30a26b0c03b006e24b42d785949853160c5c285ff18d2358452f85af0f3e30a26b0c61b079a0f7c1f08d609ac715c405b8590917f0e9c45f8a031a5634863cf8a18917f0f341ee83c7117e34844828d0b11f922fe45f8d0b116d34865c285ff074e1edc63483df07c20bfc69086570f821fe46b18389052a2a5c4008a75111a1dac48b874e9ac70f841d38d5f85fe0e8c18c87ed0162209409b4d2187ba0e9c6af83e107be0f346348b850bfe34846b0cd5d07462a5a6afc9ad1a561e7c4da4d5d9052357453a4d2187be0f8430b861f1a2629d45088d21152d357644381af0cd50b1e3e182ff074e0b1c1c24b0d8c462c326adc623167d35663a58a909aaf34244ca4d438c3e350a6aac68b0d121b42077c0b701dd354e0ee82849aa30de42e887b115a203ec2d185a506760cf431d86c707ea00541174d4f873e20e26a6c9ed079226fa6a5c0fb167b173c59e4d49826617d26a3c2c1059608f26a2c2c71531111e22387989a87221c3324d418eca2792421c137108609ba69fca430ebe290269ec9e70ebe27a269dc687143934e613c87289a6f0e7c0d2841a9a6b005c00980409a67011c1204d31904620f41378389016204da261c047098534be3a18d2d8aaa1e22695c1ed187534a60f686a69a4f150c42b4d258d1e1a4453c4d23946a1d9451c4d2186ba0e8e17f83a29a3f1d945424d1d8aae16ec3324d1b879a1f1268cc5570ebe1e2268bc95912422a6268ac1ad0231344e2e28d1181f6168a687c1af0cd93436103820314f115462a886649a170dac684c0fb06750e8e1d181e9062d341e12182410396085a682ca510aae27ea681c5ad13dd340637e86c899ff11a422a42df85be1e3a67ec3e107be2a623f4c0cd0fd2205a67dc0dd067533d640a87fc99e7155c2604cf18146027c3354c4f929e313a677c2ff0f3133ae0d78ce98fda20aa671c35906ba263a670c35d0696262a487c39f121d337e5188a250c36285266ac53f0a8a1392669c28318ed153e2aa854f1531333650e8a1f14361d743904cc991162e8c44f4cc793721ce44da4cc386ca011c1214cc18322070a65ec2270da532ee04b85430e5e240c1424cb98a8a150c22a4cb5808600fc2d2410b8336042a2b5c53f0ad532c62a284ac97571a345d549a9879a0f744d44ca39946295439c8a46995f26ec5e389b89957295452c8a4f194f1d7438f4ca5832e0532651ca551912291a650c08b010e194264fcc49193b1ce434f4c93913e222c644c6870d3d315662a8a510e72290a63fc3dd0f8931f602384c08c9b024c32846498c9a02543244c79812202343284c618336041a62dcc5b18c216e42df897c98c327d42de897498b728ec4c385bb13fd2d6e23084de92572d6c4954c578dda1bdc5224055814a015262ac7350e822902622c9a313aa30a648b8a44984f1d045134bed922e26d25f1c97b01ce26c25adcb5b142e16dc4be491397f6182c4894bd782020cea5e4c3a70f6d2e6e17b82af05461ca25adc5af0b7a25e25a2c8d10b5e23ea499c45108ca246a497c6cb0da6133c38b492b947628842d88986924f00b40188580924701c40a6491f80860104369491b8e4e240c3ad491783da2b2a489c5e90c1a240c03a490f85fe0d545f1490b87920d3420c490789fe1152481c72705521cba47fc30507920d3455141eb83d62b1a00fc8e5003d23ee466890291ef232447f48f3918223ea478c8b911ed234646a88f2914f23a447848a391da228a44fc8e1113d2276462889c913722c444d489591ba2252445c8d91115222645a8888910322f4440487d91a221f204cc8ad013121ee456887a90c722ac431403d805600f2019c8a50065216e010885a83b700bc0ed405580560152028c02b00a1014e0158052809702740254049813a0122026c09d0099012e01a804a809300d4024404d806a013204cc8a70131005e00b8098802b005404c40138026026200fc92b003d240e489801e91ff243c00f48fb920e007a47bc8ff003d23ce48d801e91e324bc00f48a39266007a44fc927003d2276485801e913723dc00f48959246007a445c91f003d222647d801e9103240c00f487d922e007a43dc8f3003d218e478801e811f023c00f408d811a007a021c043003d0106020801e807b00f400f40338066007a42dc8a3003d0246048801e807f00fc00f406190b60182042c8890109002e444800a905b222441647ff912a1ffa3f6c8950fd91fa644a87e890a3225443147f7912a1fda34bc89b0d2d1f9e44d87e69063226c418481d9136207240ac89b10291fd644d87f4907f227c440483d913e20fa409c89f102515ce44e8572906b22744284819913a20f2406c89d1069202e44e88188d2f222c34b457390f615ca401c87d0ae5) (q (ReplayFast.packedGroup 6 0x383e3ca83169c1b06440e04e0b8a0e1172468c953002a004c4684e098bea17ec0b9851b00e9380e1da874d0f6d376634583010f3112c634286d70eca12c435f48758076380a258c7650f8214d4258803b0f8638240c486d70d0a1d046ec8789188e1fbc43a886f0d3e14d4220850b091a186c2ac4e03952e380a258c7650dae1a143a0878909621a7a704c2c91669381e3cc832d06561a3c06f80e3155d38160c981049c0714d4700c18914e937fe19682c9065d37f62b7847f0b2537ee0648303063137e63868df7809e138a6faca55149e2a563468a949be7005400b803e9be306fc0984ded8a2a16d2261c5bf0985085e10b8dec85230734148826e9bdf1ba44cd41cf839e07c26f6c9a1074e1edc3a0899b0f3e264a10bc2171a5734ac6f5c79d141d366632a85b49b2f1d043c84d2b874e1edc3a0881e96330ab417b4217842e34ac69883a705fe0d7437b8b850f6e0ea46cc83171bae0e9439887470e6a078c58c83851b2e1f0a58cc3a505fe0e9c6cc87bf1bb22c626f4c79f1485085e69587c5042e0d74698ca11074e1e7c64b8a44988b18142c042178706085c62283a38f3e284210bc3df07ba0f843e08bc70eca085c1d14d2b874e295c1ae8d2b14862b2e3cf8a0e8f0717f45c243a38ed61d941d182ff15ba0f7c1ee83a70dee2e143db83a50e8e1e0c3fe8cfd15ca00d468342179596078c1d18de9042e20dc17f83a706322e141d28d309bd3027405089650dee09026f3c1bf0cf93796262844f08e9378e3768dde9bc3114c2a084a49bbf07b460d4ddd8f822f1c3b28a489bb71ccc3c4423f806a00e448e81ed047d376605180a10f1d375e1ef8dba9bab35543cc4dd3814e02ac5fd86829ba306fc2e58be09b9f1d7c3e14dcd8fe2012a121c2431b9708fc15e82ea9b93172c6884dc78b66340a6e2c82b0361370e4438535098137061ae835513d536fe2d684871b7b1afc3c9858e9b771db43e14db9988e36de1d48d8f171636d62ff87470f69363e30083ab0f7134762ab85bb1a3a154433586011b1d36ce43087fc9b63055c2a88b8a87530ea46d7c7490f6d36b61d487b69b571cfc3db4da9822609026d3c69104061b026d2c4510a3211d26d1c487097536862aa85130f11367e23f8d9a9b3b35bc3f44d958d0a293a6c5c2bf04812c664008845074e0bfc58c4ae185ce1e42002c0051b160e9c3db8ae1141d2c665658b191b29366e2b7858e9b330094013831c9b2f09ac3b6826f108a2004394895c8a9f028c2a74d958712078c1374d9399e21ffc3354d91874e2e1463487b70bfe1d345c54d8f83462a626c6c53d0ad1362e3ce80049b0f361c2f840058fb200126c4c81904dd33a6333866502f606bc2aa8ce897cb16b42ab8be502b219aa39bc5530e6e1e226c3c1970bf11ffe0d787ff10553616335850d0ccd360e37d80471abd360611586d29aff058c06080d69afb00ec01a8cf3121135ee066831a874b0bfc1d24d798dfe2ca26bbcd6d1aee143454b43a5874a21926bbc7bf1ada1e246bac515152d2e4617f83a5172135ce1c2826b0e510a561d487b7052a0e1216fc76d05bd35b61f083df14e935ae2a584830981357e4438537098107ae3a681ea9abb143c54c4d0f9a86311c31988270a1e343a6a8c5af144500160028997000a28143ce8d5106ba00145174d51800a265c0028a05074e34ac49bc79f144d001600289a5142624dc1ae8d508303060405b8136926f001449b4d578f3a284a49bc937134935463ce8a5a9a8b06140be8118897b152c24184bc9923062430c8a7498531a1436e86a29633060c6af493794260e9c69582c78f3e291a002c0051332281c163835d0f3a28ea2dac6030fda220a163ca07074e34ac077c79f1465001600280ef13260b1c2da87c48f63005444445b5992233841af87b112d90b1e3e2861f0c4231a447c88b3126e0e9c5c287b70bfe0bfc61d83850f860a7c6a240ef858e03bc1a3835d06b616d43e2471b802a229a2dac79d137a30a44c340ef858e1e742da871b01de239c32bcb75116d16d638d87c5170a185c30d86570cb603bc58c88cb1a2622ba163c9491aae0b1c1a3835506b626b44ed89771aa216d2163c90d128e231c3e28c690c3e18845c285ff07462a5c1638a7499eb33d40664d57928e231c508835d01df0bfc1d38b8518d20e1c3e285ff0c42357a002c005132603bc648c79d134515462ff855081df0f744c583c701de0d0c1af896d19220f741e683df07c2264c1d38b850f6e17fc634898b12da1ec447c88b3126e357454b874d0f3e266a681c5950b1e02e407647b18c2e186c689899481df0f744c588f9116624dc1e683df07c20f1c17f83a70f6216f45c28c690f6e30ec18c85ff053e03240778a970fda2e2c40087c114ea209440c888d0ff21dac09b874f0712079c13747b1931e23e4459893712da0dac3d88c918b5e355a3d8c3a7170a31a43db8c3b0bfe0a7c31940059ad61e74002835b06860f341ee8949135a276c4bb8d51140635b42d58d030f62324436a870303da283c5058d718e822b1a6b7c0af0ae21642319ca970c6629d26b6c61b079a251c4638d6107be0f841d38b8518d21edc2ff8d6d152e35726b6c74d192135ae002835d1ad328441d387b70f3e29143a08a56905320a453a81af1acf152c3354c298c2e186c6898a20800b00146148d658f3a) (ReplayFast.packedGroup 6 0x98c45a4e678c46120c2c74b8f868a0f245c74e4d9172160c17e800911820d14008800f001a03740868193065a06641e48e23872a22026b3c6890fcd31165e788b10022003c00685d71c8a249a5e7c011001e003440a88a7179e235462285fd11ee357446685b711722f3c46a8c450bfa0034008800f001223041a282fd102a229c47b8d5d119a039c1d78dfb062e2a7c1968dff065e0f440e585fd1aba233445588a5006200b401085810f3e174c46c88c503de1bbc6fe86d10fce29d43fe84831cf53576018802d0b821602664ce4d0f8931164648bcf11aa0044007800d11720bf400488c1068a22ac4528031005a008443e86050b020ebc2d585d30b821e7c46288cd11b2039c3dd8e23062e37ec54f832f1bfa1d2c0e58a90979f0044007800d102a229c45c8009118206b417e834511562294035806900420ebc54f83c5062e20e447b8b97078e0f241e783d111020e4c1ca8bcf0bfe21f454b81490f3e29d47368cc8979f06b42de88ab114a00845e787bb0cda14bc6ae48e58c32359a40ac79d11910026007800d0022002473b88e8900708b436940b58e72324a004c8b91cd623b47388011001e00340048889016a399a3fdc3950bea0e742b9c5fd0f7104d62a086d2816b07b4378834b05fa0e0c20a88ab0042380c18d8317076e04e454b8b8b0ffa21244108861089602d406481351cfa1e4c72086a30e82111422e8cc309b60baa225c3e5065a061c3e241398e9634a4088c5110f6902d60f680b50696380c01082fd062e0edc45587b50e961ff440a8011001e003439c889f0e620e7418d8415114a00c4016811111aa23dc06680af065a37fc43e83c71a1e1c9c1ca85ab0bda1602088c8b1006200b4008800f001a23dc2eb8c4510f902d6458834b03da0bf43788317076e0e7418d8e03082a22ac452802d005600440078021001a39fc3d98e411a521a1c345868911ee144444f87df152e02bc1968dff078e18cc53a8393072a23542968281037e175c04c81930251002645c834b0f4639c41c18e6b11da105445588a5006200b4008800f0042003411a8e750bfa1fec46288e511aa17fc30085b911ee1e7c2c088d90dde380c2ed8b8b104204e400488b10c6617141f18b0f1199002645588d50c0200842ff800f001a004447b879f11b2380c03087fd17162a5c2fe8031005a1604462810f0bca160c73e80b5000e002440140b585fa22ac45280210ae602d43f38445089612ec25f854b022239e22b9c793106e0bf445588a506321ecc34f84590ae6037c1978dff022a29d4109865b167d39f617e88a500421e646ec86890fbe037c06480bc91cb39d473588ed117239f44728e669cdb14b473648e591ca232273ccdff14e923963fd88c5046a1054008800f001a175c44d8e7911c93a1e1da8dae9cf31bd417e834b1d062a7c45588a500421d047018e790ed61f9453a8c47152e211c742c50d15c13a0e1f280e3065939ee22d850d097539e637a88ab114a00843e087c30f1206241f1854d0aa62a623fdc5fd0022003c006801f0ff639e473d4e8186ea37c273dc031005a0044007800d1cf539e62e988c88ff717f41a582fd006200b4008800f001a235447b879f0b0223642d585d90b8612c444d88cd11ba186c07387070f821f143fd832e9ceb0044007800d003e2fe47334e71917a39ac45c8e710caa23b473a8e789cff16ac73ec031005a0044007800d0bfa39ee2c088f69cf30e9c1ee8305115600843db8b85052a37b61d28dec9cef1e7447b4df1805a00ac6f84e75805a00ac1a18349069622c447485df1be139c673588ed117a22e40068011001e0f7446a83a7060a22ac01088f70f3a1e7c45388d906962e8c6c88819062e0e143e187e5052139ae008800f001a38b4735800d001e004471687cb0faa1f4c46a88a7003e393c3218641013239c44558011001e008400688f70f3e23643a086e917f21edc2ff8601073a0ed41c98b8b04d60a0443888e119261a1c3928abf0a6714cc739c44309d539c645e88c90f3e2364737c3a7192d39b614080989cd70fec1fe8e339c660262210c4210cf939a607585909c5b003c0068011115a01ac034806d0f9e0fcc1fe8a5d003e23dc3cf88d917f217f47164e6791b239963cf88c89cc70fcc3e64d378022003c00685fd0be221f21e5c3cb1a6d096e1f0825a8f8f1dac3e34e618ed6187c3e04b0b8c462c2a72fc2211cbb0bcc16d4e5b8aae19b272cc21f07ea0cfa72bca751cab0f8c3f287c29c93350c3e087c51156229401087bf059a055c72486669ca713f404c4e5185021ca2727c00d001e004443e4e4d962e1faa725c3d3065530663788c189c9305f454c4e478022003c0068e458c0a21f260cc1ed1831390e0df843a9c831bc40f686a09c7f03740d081269c7b068420d4e3b8d121a2c3ef4e3980d600ac017826504d20b4417c48bf805a00ac45f4e379c6e007a485c2e5121538de258889497eb121c5fa4e35826204b40c681c49b1b138c6c684e69c67190443e4e318e061292717c741003d38b62fa887c9c57150c2fc4e29805a00ac0da80f7024d389e0ca840c9c4b06440e24e238e9a0ec43dd4e2183de306270fc7530ea201d270ec2090d1e0cbc07487e68eb301c403787589c3712242458a789c33113c2564e17872a0a9c1cd4e15831619ea709c2c303a209b2708c50d0b69))))) (q (q (q (ReplayFast.packedGroup 6 0x23a261bc76f0f8522fe2e288be968f116434486a28e570c043ef453f801201ac00780970a7e14ec3e7872b08060a12487c00908020ffc04c48b998c21f320d3c1a5153100b6464879d11721954008800d001e229c016889b1cca23644608431115600841d7890f078e106c0d38b691502380c58ac74b0b69243e008800f001a226c32a8e6511b20024455802116d22a04701874b0b6a33ec58948e587ae2a6245cc011001a003c453802d1136230446a81ad117210c400483af168e106a45cc8d500220034007802d1136230445c83c7075e20e245cc009001a0044007802d0c3223ec081889b116b003c0068011118201ac03483c510fa0ebc46a8e6511b20044007800d174620e444f88b511020e4c140809909fa18ec69b8b68916b01a40068383079a2c1c0a688ed0bfa2c5230cc00f001a004403580690b06041c6308199032621f41e285f5072a17f45c288bc805b399446c800f001a00444608009005a00ac30c88dd116a175c2e288d5119a239409380f710fa0ebc5d1889f121e0ce411588b90131243e73288d9086200240158011001e003401783c7066e106416e825f1112243c4408b0f080623b2472c00900d2048c0e2818f067522d6007800d002201a4016802b11691866007800d002201a4016802b0c3222d6098812d124e063472281c48c33399446c86850db2230421888ab114a00b401580210bae17642e288d5118a23342438b1f0d7e07fc16588b5024e03746fe8b3b0b26187430c8571182a1f9c1d781d2916b00240348123038a063c19f44318022003c00688f70f3a229c4728011001e003447b879d114e0d0c1af88b106ba22d473288d9005600bc64888950db21a14638843104be07fc3618c370bb217144628487119930de73288d90022003c00688f70f3a229c64888950db20d0c1ae88b50d0a00ac017835f116231c4218825f03fe1b0c23e8c4511aa0024018802d026222fc49381a1119a17f4243866d192a2272218c02d005610c461b813099230d0c008800f001a23dc3ce88a706ba22d41af88b1188a00245c78c6698e30044007800d11ee1e74453834306be22c41ae88b5186e0034008800f11ee1e74453834306ba22d41af88b1188a2354004802d005604c445f8927034223342fe86670c2e186c57688ec986f0044007800d114e399446c86850db21ae4015802f0bb217144628711119a121c61b8264988b175c7404b8f87f200241f688bd11aa2e3c0024bcf80120fe46464b8f801238a40348011001e00341e383f907da0fd4476814d01322c3c3e188fb10fa03ec582833d11c2088c3b7889496ab03ec2e585a491cb0d6446048b989fa1edc398872690a319043e7417f82fa05fc3e242f985a60be2425c36b0fef03ec59947ab88061f3a2a5c731150113663e98e38897b0dac0df8432882f07fc1a041b9837219ea1e7c2c9079d074e0e981cb062d0f3e15e8418877b2b9442541ab8bde1c9a004ce8d119a311446a81ab11da00244608b55117108ee2ab878e83570024622800d0022003c1de8881035608ec5e788b1005a00ac1e781290f56049a11dc06b00d207140c787f683570034008800f077a22046228bcf116200240358069005a00ac0d5823b078e0f3c7118128879f002474688cd00d601a41e28e4c847722e46228bcf11620bf400488c1068a01a4016802b065a03745c781288357232445c800911823a344668c4511aa0044007800d114e16bc1a283d1179e22c417e88ab114a1764462823b079e13640d580070ae203a419785910b2618642438e75182906ae2d788ab114a105c3f98c9114ea01242a5848311ca35ac25e86650b1e06ac37785110ade205c428845e882f22ac4528813035623946388e3c835706ac20b80cd063138f6409805d019a0eb61d7831880bb01741d68319083e057472d82e889b3002446088b9001a0044007823b079e3a344668c4511aa229c2d783d1179e22c445588a5005a00ac11a837d09b2324453a848311ca38fc2ca44d9801208d41be800d0022003c1de888104760f1c6228bcf116201ac034802d0056136406e81271c4707143fbc18b1cfd13660068011001e08ec1e388b91d1a233462288d5114e16bc00488c1068a0bf44528021065e37f410086d10ae2136211dc8b9188a2354008800f001a229c00488c1068a2f3c45882fd00d200b4015832d01ba1fdc11d823506fa049c5c7c1a1038a063c0c58b8e8fef0eb40d5841a8477002446083af1d1a233445c82fd001223041a28c4511aa16bc19680e906560f445e788ab114a0c6411d8418877b22e474688cd188a23545e788b105fa0024460834511562294008800f001a0f241cf88f7077a16ac2ec88c5083606ac0d28c3b06322c6c1968419015e08dc11dc23b09b603344088817188e1fdc0248d6a877b0024035806907060ef4460839f11720f2474688cd179e38f44584b8f8012230445c83450022003c006841b171e0e747114e2580d200b401585c5025238942d14e8d979e22c400488c1006200b4008800f001a23dc2e28e8b8b023a262fe8b689cff0f141ca4e7d906207c273dc5350d7d39e616a87289ceb2b941094a9d85022a72738c5fd0cf938f61a2802d0056393471e8128840b08141954e6d875e1062735c2870731311662288c887a30bf41a283d101d60cb211dc2dd03fe00ac01786d50476) (ReplayFast.packedGroup 6 0x11046cd400980123822464c0091be523160048e1e9183002469a48bd8012334a047c009011d22e60048c78916b0024489408d8012023201fc009007d024600480908083002402048b1801232d2021c009008522ae004891e914b002463b483980122ada03ac00900e91bb60048a9a8c3305cc0b383968a971e643da8c69191d14fe293847489b31c1c36744318bb204a21c0c16502990cde0048336838705b40e1437b86962fc21b8c52f1c010cde3b2891f11290cd61c581d1042502662c985350b2101b60f08cd6805b0da41f68c6680570024020803f05fa0bfc4788c39110100860f38301063500461b4833e801f039c08a400d82060cea004c0210b560044007800d11ee249c72280090022003c00688d50f3a229c5a285bd116222f407d836b1c49008673288d900120044007800d005a0084458837306de229c444802b11c201ae34380698e723902015c00d0022003c73288d9001200b401088b106de22240f6836b11820dcc4538b8d110200ac46e8069066a243c369854100d901a60068011001e399446c8009005a0084458836f111207b41b588c106e6229c5c6888100d601a47278a810e6219d47288099029239fa036c54b0e4d00c63a683b10f6d008603680310041074e0c9810680630dec5404021801a00440078e6511b20024016843111e60db41b488a711121bc40f6802100620c5a010c4310022003c006802d001223cc73288d906d222240f681d30636032c0648011001e003447984310022003c006802d00120db44538e6511b20da444486f103da22ac4528021122e22041f683370d421a2c344813915210cde0068011001e399446c891711020e743988739113e0e541c982810e4e21f40a48e5283a70044007800d005a0024479836d114e399446c836911121bc40f680318f2a0cdc350402b91920044007800d10fa074c46a8011001e0034004802d07020dbc44d84d911820ebc41c83c70a7e1bb4466861900220034007802d00120e041b7889b09b223040d68e6511b20dc4453803100560d040ff8251163e11f427085490cd6185c30d87cf11d91bb646088d5075e20e41e38009116a170c081863f0b4514fe26c88c1001e00340088009005a0e040e988d506de226c1d78839078e1ae429f88b5012a040c31f85cd894e16a229fc8c509b22304007800d00220024016838103a623541b7889b1cca23641b888a7075e20e41e388cd0c32121c20b8b1e83a7399446c8011001e0034004802d07020dc445386d906de226c11a84d911821a142188321115622940108e471aba249c46685d3118a121c58f86bf05960ebc6fd81d3042220dc41d86d10ade37f456a8b6f030e02121c0c011001e003447b879d001a0044007853f11aa222426c88c10862399446c88ab00420e0408781ed158a0ebc3a5874d063e0c5c634830319e90e061c0802c8a7f0044007800d10fa136401688c90c0a249c2ea85d70701136673288d90022003c006802d00120db4453868506d22224720837b9cca236419bc011001e0034717406d9cca380c46c402f876e032c18f402d805a0024008800f001a0cdc01788ed07f20cec19c837b179e229c29f87cb03fe00241fc8e6511b200c40158011001e01b400687d509b222541178b1f012e11f42e644d9801208ac26c87ce8b9b15a427044d98022003c00684d88a7f00b4004802f11da0fe4008800f001a0dec5e7833b06723994389822b0f9e13660cd8e3286f70024016802f11da0fe419d8337001a14fc474870f09b20dec2e688b88a7f399446c8011001a003c0168009005e23b41fc8c67112a0cdc00f86d70d0a0ce40ff833b163e11f43608e650012087c035803100560044007806d001a1d743ad88f7113e1f3c0cd80990a7e191426f85d918c100be73288d9066e0044007800d0dda00bc3838e36917f12c400f46ed988a0044007800d1112399446c801f0dda1d0419b84af115600845fc87b702be22b670181391c8234a4030868910ce117240ace79045d00be73288d9001200ac008800f001a00bc132822303fe007c59a8894866f0cdc464459b850a1ca219bc011001e003440a802d001201a419b88bf0b360f1c1f683f707f2053447687c50c2e21f42ba85f48b3722fc2e088bd001201a419d81030b36070c3e78011001e003452e839d0f7217f443e88ad0be929763ec8436917f003c00680110012249c2fe8b8511020fb45998103001a003c00889270bfa399446c80690f721ed41ce87310e720e5444f814f0bda1c9a45ec8bf00110cde0168009066e2c5445e80dd171e0cea45ec02d066e00247148011001e003440a88cd118a22f447683f90672297443e4b158bae37c252ec011001e003445388c51c5a002430b86411676026411588dc917b37f408784311cca236445588a50022003c010800d10fa380c45e89270bae235430d8c690b2236c42a887ed0f2e15c43ef881703ce35ea45ece6511b217f430287b511aa1d2c30d8e48915b22b4034806b00da2974006800f0022399446c839d071e2e8c3db889f0e621ca219bc011001e0034466802d0012226c6388b15020e318419b8193117a1fec43e48bd917a0044007800d10fa1e0c2fa4b158862399446c802d001222ac0108b33067622f41e383f9172223b45878e03074e1ee458a8bc898e300240068339067a0fdc0834c45902a)) (q (ReplayFast.packedGroup 6 0x1f544b587d712ce12bc602894911de026c04480870116160c07085d70cde24d45b986230c4a313c1d587c30ebe1db43b2895f14ea256c2f884ff094a0d4c49d86d30d92088c3cf871686a723bc45480e706a637f4196830706121b421d5c949010e022404585d512821f544b58b73189e189431187d712ce03842eb89350cde258c37a8c050caa23bc04d83c70f7e0eac49f85f10bea0f7c0738353048e37f453a883f17a2257c5c187350e6e1edc0af860297a3052c47788a909fe21ec0e482830da20e4c1ce8dfa87bf17544a087d512d6258c4a483df171e301c3c543df91de026c57c43ab929225ac4b188ef013622a41ef83a9188e0eac6bb815f180e1eda5b9c5d512821f544b587d712ce03843378089010e022c62785d50faa25ac4b18c050bea17c45b98bc712be0224043806500c61ca45e88285003205325e8c14b18192dce4a4806500ce1e7c3ad45d592c602ac0538c050cfe323c316896b1292374c2e085d512ce174c4a285d7126a185c043806500c61bd43e087c50eca0f1c4ad8b7312820d8c57483cd127624fc5e88341078a30940834b738156029c602867f191e18b44b589491ba617044a686170bae24d42d587c5078e174c4a286550152026c4548b73087610e41a1839d0f6e1d1c3a485b502ba056408d8115008e039c49c836912752f460ff82231272011c5e84daf8f8a06142c84b738152029c3dc8b730f89366e1a783309af71d24171878a9abb185c3e442478eda091a1d8c3b11b5d34de07286250b2134d63bc87c299f731e46274c0d978e257c39484ff1819339e540894099af0e843db4cd38a5e14e43c44cb589fe17c2650c04d0235323e04480870116313a63cc0ab014e31e433d4c7b966224e263cc62901c22532606c28310f5300e07181a302312fde0d1866697d70d04128833a97ab052c1cc4b898e721a825c0c3a7063112ce1db84b3063d2de63148c4e95af16cc5b7458b829617e223fc0a9014e2e02193c43b07e60f0a191c2fd05fe2fdc49d41ab951608b2070cc0312b603842d785b31292254c4a281ab12ae310c64781e58dd2258a0d5c6ff15ad03865bc81e501ba029c05289571886335c3e283270f2e038419180e715d224d44a0812f02520dd40638c0c81c30794193858b0ade15c43c981ab0daa255c6218cd701c225144a487c50f820b340c2847f103b1dac4b1447f91de026c4548a75182a1b4440e81e71b8e1a8c1af84570042031c2c043279806256c4ab8c4319ae03844a281e50f8a1f04166818511de026c4548e670b1e29d460a847d08fe0c9c49d86d30446376449c87e706ba07b4057830306350c9e47788a901d20c9c6ea41ab81c2300c4ad81e501ba2f543de8583014e0294044808700c6022c5bc89571886335c4a486c908fa1294229858f0036113c3cb8581189e031c06b85f1025e328418d81ab03da2e225eac0a7014a31e20f2c1e51291253e098812f017e04320f2c0e1128a07944a7896283cb0794601895b19ae339a0f2cb7903c9253e2fe894f0c0a254c30d8bf283cb1b54601895b1886335c2ca859108fa1e4c3cb894903ca24e436981ff044631ec49d41e592ae310c0f28581018e2f161ae8bd283cb255c22b8bea81c3300c4ad88ef0156029445484af196a255c6218cd719a61b54383893912c603842ca85910f8211f43c985710ade1dac26f848f08ae21ac35181e50da10386601895b196a334c3838939014e029406e80e106860d945ea40e181ba256c4b1870712721b546218cd712ae23bc05380a5013622a407089350252031c5e2893b01d603a467d88cd0f821db43b58a7500421b4267dc0c719f52f1605280a70252031c38389390daa02ac5e284df08ae33ee0f68c9081c303744ad8c4319ae255c05580a501ce0394070893b178a33ec26f4bc58d8e2f141a04cfb92c61c1c49c86d508ae1f04477809b11521db43b58a751aaa2faa669cc03196a310c66b895712b6160c47780ab014a026c454806709ca139c23e844f08ae11e4669858f0b2a1e4c3cb85710ade03743e087c5078e0b340c28cfb126a317c49d8341044624e437886a303ca1b444b1876b14e933ee05380a5025204bc06380d111c20c6c49d81ed07a624e41ba894099af02ac05386170c3619ec4a94cd38152029c052808706862dfc49a812f026202fc086887b0452099c1ae8938996b300c4ad86ff15ae252263cc343025e2dfc49a4c03929231e46014c95830a3052647c583014e02ac33d8617191e06aa648c6a30f2a0c6a647c5b7126a195405480a7013622a44b187411c061f143db87b5078e0e741db84330b6a0dd409c893897b3139470c84e6835725043de80ab014e021c032806301160ebc5408b6917460f1439885fd12be19ec30b86530f8a06ac5ec4c798962258a59acb3512c531de399871e98e3269c4eb8c2f13a13116141872c91331fbc44c4bcf8c361f042c78537091d2ea620287ce971f0afc6dd43ab8f6a1ee43a383ab17152c56294817300e92b563a58ba8956f0e9c1da83e7106a2e2a54dc3fd0f99249e1fd87ca923f24ec00a8013002e23c2489c7b90cb7196c20d490f8f862c5c0bf82c114e923b601480270d4d238636588e10d9123a624a804291c312541148042911f0184447874e91bb1a7470748d99c5617d244dc935002a005c009889a91ab0bf41a2832a919b) (q (ReplayFast.packedGroup 6 0x11f436585bb0e0a31f449c42158542251410a8967157624e402386f306a6254c2dd81ff0da611f46798962842b08540ff823505421e8c34c87170d95085649c81ff019625ac10a8941066b0fe45af4215819625ac19a82a1128a1bbc190835312a616ec0ff86b911de026c45481ad0a260d0406e811502322c4c06488110592085441b883b101a2b946aa884710aa204c0c483eb010a0e7c5c685390a6a14bc20f8b9709760ba46d08a9690271bbc1a98953013622a43358d85096e1ff40f786a290230d4c4a981ad0b630ebc20d451386a6254c1e384031a9e24fa19ac34306ca0d8c49c894107f2319a150c1ff054224ec191c35312a6032c4b5832312ce16f4369833501ba0d041e3840307f224fc6a78940866b1a646218089010e0194045806708fa126c24a894d0b2a185c62785f50be2140c3ad87e10e510c8e38186ca85430a840ff80e7129a126c36942a1869207fc1a9895305421e5c19189670b7a1b4c23e849b0b262532191c35312a62f9c381894d0d9e16c45cc42a183fe252419683c71802032c4b5835312a616f43e786d30c2e11f424d8c5f129903863748c1a81971a6405480a51866259c06586d50de21b643778bd1126624e44ad8945127624d45bf82fd01c20c5c1ce894903920cb419783c707ba07fc49f826303b60e4a0e4c0dd01ce2b644a640e1819624cc49a8bd1127630cc4b386ef128a1b644ad86f112721b5405480a503c22edc13181ff1742039c594894c819730cc4b38c0d013622a4070893506be072449c81ed06461e4c3cb8e410d460c5c18d82a10a26111406580611002219c426845d0e82011c6e58cc28647072449c8c3312ce0c8c3ca8c8f1c810c8e454809b1866259c1a9895301c224d41af8e0318d2072449c81390ffa37640f688ef06361e640648d6683930d4c4a988ef013622a4191825b102207246c88b35188d07261a989531866259c191881101c224d41af8b9104b60bfc11a88ef0136256c0e4893b07ba2a141968b1b0fca29d460a882315ca060419a41c9981a25041a989531866259c191881104b60bfc070893506be1a6447780a9014a026c03288a906d22d945d6870703c207ec4a2896306362d1c0e48dd7019229e2408c3531022254a191c35312a624fc19188118c3e20743e043239866259c1a9895301c224d42de835f1c0631a411a8c0d128223bc04d88a9064620a43a5806110022a5c43c883b102624ec1b483ed1022319c1ce895b11ba2cd453a81a30c4219ac3e282a51a8a12dc25a86a30d86079c1084b358ef21f0c1648b7290270d7c477809b102520a61a9895318d20d7c477809b11521edc3da839d0bfe204454b893b10270bf47418e56864730cc4b3835312a60d7c7018c69181a25043de88ef0152029c04d88a90e822fe43ec87b70bfe0e7454b8811087224ec1918e83048e29d2408c0a9014e0da41f6843281c325246598c3312ce0d4c4a986990152029403280e10b8a17644a689450c36367c59a881106860d2c1ae893b127220a440981c90d1607ec5d6825f12b607fc5d748298ae235bc6b18b6f017a256c06e8b0090270d4c4a980e10b8a253430d8cb30bb225146cf88ef11521f7c1a98953013622a47018db090230d4c4a98cb301c217144a6861b0bb225146cf8b35021e2044409882912752cd61a989530c3623bc04d88a90f2e0c0c1808b0f0f822c342c887e7059a3252414c35312a6186c60689410f7a1a6405480a7166a20a449c800503da24fc18b83ed17f92cd64778065115207840fd8317063607240ad8d9c905302a40528bad04be256c0ff8b34902720446198967181a250405480a7014a0bf440981e103da24e412f81ff06560cbc1e380dd08663314093481385fa02a405380a506f60c6c1ce80c708663044093481186a6254c07085c5129a186c6198967196617644a28d9f021e30344a088ef013622a41ba836b127224ec0f682fd06f60c6c0ad8d6f019a204440987df04020cac1f183e510510386659810f1866259c1a98953181a250447780a7014a026c45480e1129a2fec5f08bdd12760bf45ff8375127207b41bd831b018e056c2c0812908ae03743538dff065a380c3d983e51a1d32ce6198967181a25041a98953014e02942d585af17f625244a68be117ba24ec17e8bff06ea24e40f6831b018e160422b86a7191f1d044b14bff8152029c052812f026203746598bff065924ce6198967181a250434c80650daa1bc449c837512662eda12ec2fd04b931ee0d68b4898f31454287866c984b0a641744c0d9506258a603c62107ae1f12602c15f152d2f7e36a86f118f52f4636a8c3312ce1bc436c89391662256a499c93303f52dce34286c096b708a44abc1fd03bd24ce05480a504d2076413347e1810e018c3f08019050605323f0c08900ca21ec0a58284894f114c253466f83961a82329c76d0f1d0d4e4a48c0112c625241a989450ba6301405380ab0cf619bc045808712d631e4329879f12ae185c052806500ce12c43ad895b09362d6c3e0850117bd19be0538c05015625241a989450ba61f8433d45d582b2106a1a9c96306a625243cf8a8312ad0f7e0ae85b486a717546028089010e022c4a087d50fae25ac4b383530b5633ea1a9c5d512821f5c4b387d512d630144a48089010e022c1a9894d0b8233ea1d5c46912650d4e2ea894112c6) (ReplayFast.packedGroup 6 0x17f45be4a9183b239740fe45978c4a1f140c2859694f31dbc59c496b844e077a4b3c6871939258e27f84a48db7121c36d8b3892bf146c281495b868a2e924a9c9cd03da26324a6cbed131525260cc840c928b17ec2f88167029925060378614927f274c3a089cc9277030c0a649398f3a281249ac05d00262322499c6851869133607a80d90261131e26384cd0a5523ce13e839291df23742fd85f102ce148430a48dd8a76145c2b448c1878217ec2f881670a4a1852454c21f0671071e0e281c702d2013c096489980ba0a04452489384f621ee0b783c490ab10243e5483b892e168241bc04f04d120a608185a2854301741504813875e204a411c719193d1cee39d8e20903b33c46744813876e2ada408c235042d20363758b928fff1b9c55947e18076386a37cc7bd00091bce01c8d0c8dbb027c3ff466f91b6345a329c68718ed15562d68d6a8a7b1a345da41eb8dba07aa1b8c0a306e1144e1b48e588887110c70544a785aa354a23fc541094d11060618e04887b138c29e84e687d7017400a8013002e22521a9c05d002a004c00b88f2864f2b7c19141d38186074a191c05d0026005c00a88aa85d3017459342a1802a230202ec05d16f508561a28bf083cb0e741bd40c981920c6a0e4cb8f0ca506a63708bf4822b186c5e340cb88060ce2054c75d0f11029e37c8d1881132a5c1b840658c3e2cfa031c29d053208f202ecc3300ca018c02e89350d320d4c04489630e821f74053834308460dd41b5842b127224ec0f6891705fa24fc56281ab12b6310c694831b125e115c06385811291029e031835312c61f743a080cb12d602a4053811507e6322a08ac9630e822f2449f40a585061ca2032c1e512cd018e4b38c8f19ce032c4b58b6b00ba24d40318375014a24e2031c0a9014e019403183270879029664780cb12d6245c05287b68227086c19c40ab8032036204dc7411589017602e8962811717bc1ca40878836107c15f82e880cf0fcc3e5405d929201744ad86850e821b5c34f8d7106a6254c477809b0f3a259c2de8067158a07bc3ee841518d2021c0458da10aaa14443b487670cda1e440d18c7280cf01744ad835312a61b5c34287410d3e35c470181e7015630242ff808b08b2019a055c35312a601744ad86d718d21d045628e030d0a1a7c065896b1282021c0458511170a1eec052c93f073a11fa045c35312a601744ad86d718d2380c34287410d3e026c454806110ce022c35f844108b9022e3a0805d12b62b141a989530b7a1b5c1af8c691152026c7018a970fe601340308867171620346b881e70d0a1a7c47787690ece311c0d1845d0232110407182110d85021e3a0835312a61b5c342809b11522b542ab8bb1152e1e24424876905cd019e1a9895311de026c4548357075e37ec6348a9080bb252408989450f3a259c033895f00ba0c8c11189390de2377c4b1405d8226251402e893b06920722033c79d12ce044c4a2805d06be04540338457010e072449d408786be044c4a288ef013622a4191822917be088c43d8939015a07b425986a30d4e380c34586891ab1019e3ce89670116021c1af835312a6032c4b585bd0226251402e80ab014a019c23e849b129a072449d83230d8e088c27389390af2245c0d4893f0c961eaa0e4c1c9173d06a636586991886088c4708939122e24fc554814b0c2e302c0624067822a032c4b586990112019404580670d921b4c383896312361d6c3a085010e521f846a981dd045a1edc1ce8b2e822b0224043808b08c2125422a84ff189d044e0898c3312cd044e1a9895312c61e8c2ab85bb019625ac0d4811312be105434c87a3095e085438b823512c61d041a989530aae04545ce878908b61d8c150879082271a643d184af042a1c5c4b1874106a6254c2ab8115019625ac171893b0f121e44160811285c70fe463241138e32258c3a0835312a6155c08a805d0d72032c1a4811306a6254c2dd84c10a6e300c171411386921c641a989530aae16ec35c8113173d08564b187410d320194033875b06a6254c2ab81150b7612bc62180cb12d6022c3c4879105821b2423e84c10976011c22d8215082a0a84337895e85430d4c4a9809b115203845be82970c02326a10ac35312a616ec4b18557019625ac3d181a992821f740d68d5d0cd50456375896280bb07fc02e86d50d9501760ff86d308fa1b2c10a893b06920d4c4a982a1128a16ec35c8699013622a44b1855707d6259c38b82350976116c08a895f0e6603843c487910a260a5c1658213106e203454b884705fa06a402e82e6822b0a840ff80cb12d61b4c34c8c430116019c08a87310cdf1c9c3948453094a140431e87e10be90456150894506a6254c2dd89630aae07fc369847d042a24ec1a483eb0976116c22c86990d961c5c11a86b911de026c45487890f220b2c08a81a90a26084c41b8a970da20a646fd45138d1619ba171c8ef0136144a08ac0cb0d720d4c4a982a1128a16ec10a893b12c6155c0ff896b0da611f41a484c10e321e2416581130976116c1718941013622a4335866d022a185c669815d0f9e1df41f98893127e36b454b411386a6254c477809b01c6044c3358cd30a2722643be42e38f2225ac38c86b906a6254c04d88a9035a0b8c335866d0c2e334c3e7877d078e224c602841a87d7258c1a98953054225142ab81ff0da6)))) (q (q (ReplayFast.packedGroup 6 0x27344ea8b9d13a538a671485f09caf078412f4e33818238ca729c6d30e25371e16c84570daa371c727cc4918aa1a7c5044dc79b8e1b4a726cc550f6d39162588a56924711dc23d801b124538b6268851f08f5371e262844f08ed08c61188b65002a371c7228b5b1c5939163588e449c930ebc4f14e2d9b8e08c442b85f10c2e2d9400a8405078e115c6ef4dc784622d9400a82d705d2371c35881de9b8f2d6c6e342e585ca278a6e3c09305b20b5c0ef81e1003208c442b89451c5a0f1c22b86d50c2e1f146e34e478f6e0e9c4e64e2d96b608c41448093003a00641e384570daa353c099814d00e211d42628cbd189238b2722c2d91c7f09f40ef4e3d880a101c00a4e298c2e3752712ca5b148e29545ce8a589b8f291c6e38a549c171f143e18df10eca37ca5adc2d70e510df60ce81950be50a262058409002908c622b82311c16389471484d3098a13442378675012a025c209840f00320f1c36a88d9029a38cc037816105121e745ad8c491c7a18ec315837c9c7b312400c85a10cf60df6651837d00d2086c1b48245020e0cf2034c6f9131a273403489d096b71c1c5ad4e39800a38de4eb89cd139e12c44e94e3382c60532714c6ad1c5116b653389ff144216b451d4e29812a08c400e801908ea01c40a688d89c4b382c118809500320f1c22b86d50c822a242f888d909de14ec099814d02c23894269846f0cf61e747148c491c3638b66268c5516961a7c4e64e2b85fe2d2a714c6d50e0e31545e4898d1a522732712c01d0d5a11d2705c6ad1c15388e39a878a82d304b4097816901b13886506868d1415387e34687fe975f2ebc4cc4e1b87f2304a706c4d3098a1682705c231012a0f0400c801d08f201c40a685f89c1329544118a4686fb294c61b8a4c84630df43ce82309c0f29e46ee8ca294f329645258a511486287c6b88a789c0b37cc2588dcb9b9628626f9ca350c36286a6f8ca59143e186c51c423186fa1e6c1184dd394b2292c5d58a509ae3292c24389fc84630df400e8479078211dc03987030e1e08c2624cc4914821a3451f4231988a17e41c881fd012e077c11883ed1ae90df6356837d003a23646f884ef0bde14ec23a84d31ba619e433d84271ae1374e1be88d907220e346f885410bde00742778475028601d426985a109fa115c6f987071ba53806510861b1475374e1e386d51baa315436a8ca31b3a186c6e9899903da28ca60cca511342290c60c8a569be30df422b8c451be217c26f9c71303e60adc12781de9be3185c1e38ddf8daa3752530ca611489354651e8d5114b537563e28ca29ba7328c3538dcb8c3628ca6e3c6870d4536ee5048a0d141e2e745084d9d9442286450f8b9d14390df61be879b06fa1e7432083c10be10df6356837c9b2326ac4dd89b9136e31644d94d8985fa2a8a1bec37d071a23621bec37d1aef19043e44d7598aa2a044ed437d8c820fcc2018095003a00643ee85f109de150429d83c108ea23642e985a10afe13541c881430cf6043403a81c1025a0df412c8255056d35c63d287da9ad71ab423c4d6786860d2c19e891e9a4b381c3cc83e31a493576557832a917f22fc4454d598326030c0864d538eba1a3436f86be8ee3081c3b886c0991700546454d4f91b2215c2fc4d498d921b4c380822c9a33211c1734d178e021b2a686c40b0c721f3a67dc197073606f4153828699e7266437b8a3896ff08ac1a08b7f0b3e32f2674c3a7105d014e029825e99cf21340434cc5835a0ebc54180869987087c1a04c9f86de327a659c2f304bd327e20580f7067d3276250804296ff0d045bf8c9d007d31d60238c74993b12843694c9586d22c02647c3ed0729322e0098017114531f641887fc98ef13fc3934c73802e004c00a88fa989717f46a44c4386ca011c08b4c2186ca308261ac6cb04560c9a619c22b1837102419c4c138fba1f22608c2d105ed30361b58b32981717d42f8814309ee01d2487c3af1cda106c5408b690536243c0ac8d7498130ebc20d8b69034239c21b1c98306c6279a602c6831c1a19e2601c6f70f112eb61e48bac84ff09fc00a4c018452086c38a4bff87760ee403a4b678dfe0c9a1a6c3ed06710c1e3e18b1716cd08061a683070402392a5fec27707252c5658a899b0dce28fa58ac6d90de2267202ec05d1629002602e80089193017446448c580ba231245ec05d1179005602e801480270174009401780ba005a452c05d114920e602e883880a30174028405380ba014a03ac05d00e91bb602e86ec97f701741c9839504f6050c03a4bf580ba0a840098017002a2fc602186cc97db1a1436c869e97b70dbc5ed4be780ba1834305807497c316cc6094b898d0e2e225efc2b103f52f761b78d0897a30d5c6fd471b80ba005c38d4bb780ba19043218c4a976b29641e989e8975f26cc1048a34975b0d3c1e74ba58cfa1a0429085668f63017400b87b09743059c49d41bd833a06f2308c05d0c1e184403a4b998b5a2dba5cbc05d002a004c00b888097230b5c1424b8d803a13ec1434ad38e0e2b4a5bfc101068124ee0c9893a96f7050c1cc4b6b84f61ca241dc63110752d960ce81950be92cbe0df8680879f0e841828b0719ae0ea458d8387070a14540a9873517160f3c0e88d88964f066406240f181e20232589c7a70f4a19e256fc19b033a0cea562c21f16bd2aee10e8264956f) (ReplayFast.packedGroup 6 0x3cc0294f1f89fa18ac2f841b98c5e06e278ec5f50bf2190442b4f1b87123c661c28183026d3c5e057848509022aba14dc78f05361e2278aca11140616dc4bb426f87120e1c162826e9e2704f403a4f11890e1b122cdc0130282166a776c3af13813b4e4d589bb136e26e42f089ae9b4726ac4d989af0aae368a127c24f0865368e4d58da3136d0f3e4a388c7138a283c4d689db1a720f3a4a8ccf112a123fe4ea89a3149a27ac47f89bc9d5710d421c8375155534e669c89ac85cb0b944cd4e15864632f44554d95817e00fa69cc3c913b50a9e1538ed31a7218bc23a85f509a6134470a4d399cb20a9c75580b50daa34e430b862b1e221c4c45f84570e520b546ca8b5f1dd93c4672c82a71d5634e4314862b1d1a3acc7888b97042e322a788c7291e1f0b543694d399cb20a9c76984750be217d426984d109fa13dc69c867a9de70d2c1af896e9d97273454289b49d573b4c3168a8908ea17c42fa84d309a213dc33d818b1a73058476a859b9e0601d2153ce59016a115c36a8ef31d663b2c7558f0f0336064469c859b0fb2185c39482a7054610e4776459b8126166a69cc61708ae34e439484a706823652776cc0f0f8a3bb468d893f15013c3e72c8ecb1d563c3c33a86509e1f39647798eb30e2213142698ecb1d56169430b84570daa3c3c0808d959b2a303c7888765137631fc4e94f11939e31fc4db4f0f9cb23bcc7598ecb1d5618ec78288be9b2b1f0460748bf802622fa607ca471b2a303a45fc3eb002a22fc6454ebd84ea3c3c0474eab9d9639647798eb30e22134426284d509a602d422b84291d7a190c755857f1e223c1c5db4f119e06190c77287270e521f2c04781fb0bde129c16787dd018a097c5af837502153c3e10c81de9e1b26ec1a583189e0f004c1f5801511163bfe00f874117d93b2e72c8ef31d661c44460846b1d9617c42fa84fd1dc63c1c77f80749e1707cc0ef4f09886204b41ba81c49dff39647818efe9e0f04f40a08eff1e0b3b94047427984f2077a781c2750e513c060a3808c9dff108477ec015172e222c737801e9d671c1c7594efb9dfa1f3a779ce590e2e1c4c26284570daa3bec7798efd8cea190c369872905aa0c8a77dc0b508ae1b543e78ef3800a27344a9893f0d4d3b467798ed09df3389477bcecd0f813bd662a869f1c8d3bce10f833906820dbc73f4ef184421b4a777c9b5096226ea776c9e51db23bae25889e89dd30bcc21a496792ce3892773c9c107a6269a551c3dd15453b9613f87289dc704f40a38ee300e90a1603a828501a6023a76fc5f11dbe17e2771cd3901193b861ee89ac9dbf065c7194dd5948a208c529496792ce375276ec22b0681331e4e185b91395259e66383dd12cd3b6e26984d10cf1259e4b389cc998f331c4da496792ce2742663c9b9198e322258ec5c116393b664e683cd13c53b5e0a3801288eb369423a85250be12bfe320864315fd3b56009814c9da7181455c4ed1854224d41a04ecf85fe0e9c1c44cbb99761ee45be8c529d9b3b343b2875f14913b36525876f14a13b2e292857b08f102d635680b49d930b5c16982b69d8f279c75dc73513d139ae1ff8e6a816b3aec53980b51d8b17f42094dbb88ae36ea761c4050c82005a760c34b13693afe13d872c9d7702d42bd8eba981f291c6078a589a7734ec50c4e8f802a3a3a214c64108513af631e85a09d7702d43568ab89d7326e439a89ba97971d745e54eb79d3a288a758c351154508c600d84ff04613abe30480749d332e1474c87b49d5b271410b8a12965f1f545974e678d0a303a65dc9cd160e278a57fc017002a399a118c2310bf5104e62a87b48463059c0ca814c816b1ab47578eb116ca104c75b8ead1d5202d411883c71976118457f4cbb9b4a32ea757cb6508263adc7568ea9016a08c422b863d0c8229cc74682e90da60fac44586851d5e222a75bc0b508263ad65b58c0a9d63104c05a83c119771cb41c885f888271ab420944218d7a004a209cead046202d47558b651d6215dc2098eb51976004a209c413081e17c427e82e9172e24d4645833d06d2108437c4eb58c2e08c405a8eab1d620f1c75984610f8a228a759cda50e4d3ac67568231016a2d941e38a89172e005c009802b074e35ca757c01700261b54717869e9d5b2d6c05a4e45948a296c7228a4c9d570f0439340b58d5a02d257fcaff11453a4e5548e930be13aa600985430b153a8e4ea8ea314a53a9e52a8a0114b2293c2f08a2298b329545008a59149e316451e4ea58b5216842e8844098e3273c638898c8843108c21044738a3211442394ea399d2295a750c9d5042e296a74fc7c313ae29546748a589ccb28e451a8a37136639944cc4e9d842e271a74dcc5914ad008e01188ae9d33274439a89d29d2f295439a8a589d2b27744ec89e5035227a26efc00513ad0df604b840c816b0df41188d4f02963a4c2f88b65078e115c6ef86d5080a2a1c00b80b49d27215c22880909d230d2c4df4e8f8c76005c00988b09d1b1314740c44f094939fe061810686fb0df43ce8e5988ae396473ccc55179139d60fc82b69ce322c445c4e298e0a200a6e3c013003d0df61188dc706fa0f041e384570daa38a2736c89f11162e7400f437d87820df422b86d5150e005c733c013016b227c05a888a9ccb082454a4e5b94ca26f41a289ea9bbf185c6ef4e5993a2)) (q (ReplayFast.packedGroup 6 0x17ac70b8be68117022c22885f10116114439382550036115c36a82f10d061ab4385846106e51c2e78e8ca500e21e7423d468385e2022c228872704aa1c2c3ce86830d5a248c38787031c711a0e3ce870b08a2006c3568e2d1246134c2fc8ca502c21e9434149238126248a385c6170e121e7453c870b0e0a3bdc5094a798c7618fc00b470b9bbe001474e8f291e5604544e547098c5618bc00b42f181161144393825505e21e743568d748d633a544f343738e06393a178c255016a32341b9808b08a217e40a18d870e4e095405a8dbb0d620bc43d287a91ec23dc2358c61708ae1b5400b863b0d621c3c385870514f11ac600e86b106da0ce4356822f0e0611ec03982871ec51ac6227801d08ae1b547148ef718b21c246514373811611446c3862b002e1c9c05a8255190e17e40a186b10f3a11446c3862b002e321c2fc81430c2e115c36a86ad1c5a1e9c6518ef706e62bfa358c61708ae1b5417886b10e0a37d2358c2f108ae1b5465182f118aa185c22b86d50d623dce6448d29133d3dc61c982cf08691ac65208bc714850bc6358846717fe0bc403a4f6f80e232942fc4dbb8f3a0952491c9230bf10956045845104aa17c2127c369049e2d7a4b3c9ef0b72281a12ac2550116114405a872712ce18b46dd8f6d8fba1f2a6ddc4511b0e190400b801d003617e4652806f051605841c08f5b0d5a36ec7b5c4610e2d2e564d68b9512ed259e04584510bf209543938d87016a1ab44b384570c2e315436a8ca30f6e1f146298c891db1259e00d8ca502c20e0430b845712ce3dac71249678daa259c3ec825892cf185c315801705e610cc1b489669ed73cac5e38f289eb70bcc219825105b539b6787828684ab022c22887271b0e113c12a8641002e1ab46dd84610e223826778871684ab022c22887270bf2361c12a8e0896431ab43d042558d5a1e843568c551932050c23280750d5a118438b8457016a09547128e6d0c2e2bfc1118f6684ab0bd4755862b002e0bc412a8b2108693aae3ec8eaa9eb30ee41784aff8f8a2bfc5e38bb485e309cc1784e09811611443938e08849709cc12582b69e17079c3514e7785460e4a736c017161309cc1c94aff93ce2ba44dc451985e62c22045c519011617c43568afe8117146405a808b08ef1e943e5408b8a32022c23b8e098c2e115c36a86ad1beb3bdc704408b81160a9c78586ad0a322bfe3ce83c081170a9c05a808b1eb217c2045c0b5054e332c28c808b1d2639da045c0b5054e332c28c86ad0116162c23b8f448a332bfc73682a7016a37d43568f5b08ae3c2c28c8f6b1d6a3a4c7694f6b988a17bc7a74f5b95fe0a9c05a87271eb314645fd4eb59e1617bc7a78617073609ec140807502de3d6475a8ea89eb3225400f8b5311453d0e04587269e1717e477cc38f0e593ad60cd80c49d27190c0a58a9d1d5137d657f8eb5054d349e783871a9613086416d4aff9cda1ab469382a715fe02d422b8b090c2e3be2584cdf504ee0e4c1dc871308ae1b546518ecd1e1607fc10d8b090f81349e1538aff0d5a39b405a87130e223c740a487cf0c82005410c81431b7611ac03a81f31eb52bfe73682a71d26185c693858b112a227c7a182a70d5a3a4c693858b011e115c36a8afe9beb17c42fa8519028601d26e9c6d504ee3d6c1c981ff18020ee45848dd31bba37d2584ce5b1eb23b343e18f5716123d964dc83d313cd3d664b488eb1262293c52a8f5916113d0e66888a29d6700fc020834306960cfc4784e6d854e02d473686751ca23acc14180151df705241cd4eb39cda1ab47598e6d1df61ab41538e5108ae1b547a186171eca052c2c58ea90782066c2bf80c49ecb007c45183370f813d0e554801f11123d0c4454efb8cea02d477d84c5195a12927afca531482267c4dc81ed06f539b635682a7016a3d7c6a78149029639b47b2870708ea08747b380151ed309f47b14f678a8a1b4a7b2cd4f02861c5c235807504ee3d8e1c98f61873a3932736c4571cd93d7e3568dba9ebb381c11380149cdb39b44534f5b84ee077a125c24b05b53d667ac8a591ea627b27acc75f0f7e243c4f44bb5976a26ea7abc9e507a626da349c82f17061cd40af878b0e421c8c14c869317813d564f28a4b1ea70ebc4174f4d9e9a007a5fec07507722ff27a8c27700e93d3e141839a9e9b178444f4f4b8432381a7a4ca37176628727a3c015044a381a769c8a7011e02440468f069c7f2cd454c4e079c7e0052702ced31379029e0538a408c9b025c3264a79994629e47028e069e8b023c048808d117d399e25889cc86e70dcc602c22b06710dce3d7837318090a9e1538e6708ef1bf4381879d08ed399e153879d1ccd3d0e3a08d289ccf115c36a86ad1412282c7338a0e9e83026c4c94c878fa2321a153c6ad054d3cfe3b48c469e7b1ee41d38b6913813bb61d38eec9e7703dc49a4f398f721ed4629873513a62c1c4f44f378c5217c279ac6f30d852a8e4e8899f154626e208fc339023e0d02799c159083d3cc61508935067d3cbe5e489ce9e5b20bc4dd4f2180463c82795c21713a53ca610b89d09d4f030c01f4d4d9a9a275a700ce0114b529767538a5a84b3297412c843885e30bc415b4aa3860a0d445514f2784fe077a008c03f00820042792c9cb0c36271a791c35913d935066a089e89e430e942da405386d2004c10f851305e6) (q (ReplayFast.packedGroup 6 0x1a7a2eac3b30baa1ee2088c74b02222fb260ec4f70a55305e0308a9710f229d41528c0182fe19aa5f4c6d508ae2fa404548759712208c5be8ba30a7a2cd461b829d0a22057c43a4beb831605840e04bb587da0e4a357c1ed1711093e00487a081fb25dc2df89ee80a7014c38f868d13f2292c5c98a3480a7294451b8d050f110026590824f176a1c34526800913aa295c3b28c17185631c43e18c1d078e27ac5e4873118ee1abc19c8beb18021c9c00884fd01fa014a638c965125a239c1a1836913d60f344874c2b849e00247514c17849e293452b87650012275454289bc976b093c004821713a92dd6079803e96d71a3c35f4aa3939e26344e88e1f134d093e004824f0e1a1dbe3cf8eac8e2b16a426785a2849f093c004876f14e61e7c3548c770e2a2a8c1e38beb16d6320455183c70f82185c5c285fd0be219d42fa84f71dc63b425b5c101020600fc33a8ee495470bfc551476f849e00243b7879f189a3b84551c3a717921cc46b9476f801229ca349c2e70f1d15362d98487182e320a127c0090daa1dbc3868aa30a9a1c3476687c10c2e1f0c60e83c717d61a4c3588b850bfa17d449d80c303260e040b0824e8d27185c1e38beb020604045c28bc90bfa17d449d838102c2093c763454d9d9a22ec480893d1386273c4e989d10bc21cd43e087891d3e155c2a9854d03121a4c16287ea95472a8c76683a7150a3cb44dc4b5f869626aa578c34b13592a8e7668901127a270c4e789d313a2269c2f087350f121f0474f85570a9a0f941f187ea8edf1b543b78321042e3ca479587351d9a22ec49e89cf131a1a343c487c11d3e06244178b830ee21434409455b8fde21e42ad4a95874e0bfc1c24a8d8d223872539c79f1389259e1038d8a8ab712fc260850b0ab51aae355808a8edf31c43b7881113391dbe551876f150a20444c540098d520022464cbff191d1c6e76687c28d070ee454645e997ce17d225ec5030b1511ee2f7847988aa023a178cea9155109de48f83eb0e3611ec3d8425988020ffc00a40098012029412c8c77114609dc33a82f116b6067464542598012096433a87270bd213fc1788b5b033a0fac7548015003e1d9458142f18e4e13fc2f484f71d6a3d0a12cc259001109de0a587ff155217ec5b58b5b09ee13f403a8d8900250966052825902961ffc55485fb078e2d6c2fe84fd0f86004c5b483f11a81096633a872709fe010c046808f007e225400f87290b521d9413d88fb18162ecc64688d080130e0c0048a55149e29643ae868d1d2e23ac4b486d5170620bc7438cab0e42057c2848801108a384c54a425189261152004cecd04ee30ac004424d8bea17c40a184f300e900260048a4d14a61a3452b87351d9a09341c98107873a20ba004c6af020e0024386879f0ff6050c0a4807504a209641c981df073a086400a84ef119109660a180750a0a0524766827d071e077400a852d09de17c42fe8c8d0a421a0c4b3854708fa1f0c0c48ecd0daa1f0c3ec8a730f721ed45b48b5f04b20edc1da8d9115562dd41f1810f0cde14f44ae82f084a3050c03a81490ffe09441c9839d097a11e404744bd88f22274048801f112a227c2e685e118e511e627988c884a3050c03a8287071e023c16784f30be217f46468eab14e5041e004870d011607dc6e98e17029605243cf8479073a0e3c1dc82ad020e09440208ecd097a087c79884f9119315cc2f841079d9a0b6c25e8beb0672232401f836f09f22bc408344bd8f862ed44178f6488f3385c0a4814b072609ac13982a31b762fac464803f09f217c422a85fd0d5a11e473f84bd14e536ee07f8ecd0f862ed47b28f570d1a1cd439047ff82962aa470b83950bf62f9c64681730a361852004c00904ef185c77b400984ee0024228c1490ff509de7668c2a80131abc3cf8a110e2a3b3404586d5185609dc004814300ea11443ff8e071b762a2a3ffcecd0abe13bc2958547191a11f424b8a0b0a7a3d22228cecd1856002422887fe801300241ca44518296050c047807509e617c42fe84508fff1ffc1438b4284ef3b346158715011609dc1398df489af19fc26b867c84ef3b346158e1702961ffc13b8df5872636ee1ce82488fff08bc53e83eb002e24d43d8889f06821a343ff891e94fb29f40484d89833236226d5c0130e3536260b880c49ad7005400b801318e616cc44e4d0f802a005c00988f6997732346054ca3868223c2646c6071d5d2cb623f85a88b9b005c49a85cc96431e7c5094b0d876a36aa175cc47108e0baa0f1c1e30602080c0eb494189f2005a356c07312811496586866e89a70ac41e2447b86a2362223cc5fb029609dc1398043093a0f0600b81490bf50a9e3a587b4816b16842e58b2c81173234153808b0a4a1ab423d8b2108f2006c2698e2d078202d42fe88c10bf618240a6818b0e4e1a043eb8cba991b0a9c04585250d5a0f0405a85fd1182182403a8ebf08252c861538b20935326a46a64c87940e155c4f74c59802a23da539c7b90f6a29cc1d78eba94f3264c10489ac94e72da44f34923808600fc2d340a7933627dc0538a328e1f2ffc1cb470b88721ebc21946838d063bdc51e8bf314011a0e77b8a58816b02d404585fd0d5a104a228ca0f170628321b9c9b70bb619ba178c925146e26e42ed8d0e816b29cc05a42a78af6022a05ac08b016a0a9c2928d6b04ab) (ReplayFast.packedGroup 6 0x7c3428e57199d3a165c382b69c0f0fec596893498a71edc629871f0eba274c66b89e88a97152c6bd8c551c0d152e6bd875501161c4400486d50a961f3a706cec50be1152e04a8dbb1892386c6dd8c55095e313477a80290f6e2f241da893d0a96272a6ddc60515ea174c6c5ce330b0135ee27e8675123614a42f84d6d880e1ffc0464277878e0fe41fd82769a8f050400984ef00e933f628d85fa99cf0e9c5cb424f89fa093a04ec959013a250a411c015002e222a13bc01304ed14ce5be882317461ce45c480290a220e740af829d07262e2c13588710e4214cc3924cb3955e1b0a641c62d0f912cb631e8199032a2cb42fd400f835a003a596c7151659305e1ba843a981f101445e808e98131cc45fdcbc9150227025ebc5fd1e7903d607a803e96e71da45b982bd0f1522fe1af8970914709ec5ea489385aa0774119487582960242349c34b13750dce27784f3095902262b484de80630944451814b1b222c141f883ef1915002601886d50012291c52c8a4f0d0a022451e87110e8223ac4b484af181e2c440f78162849f240c6b941df8506077c0ff821b137e3a4419583c71149058e3db830d0a95022632a803114b200245238741149e23ac4b486d5181e2c440f787b70f6a0edc28885b4806300240448163148628fc3b280311b961f02018c0890012058c51980310e221c4c5218a3f0eca24744aa88d7082a08d436a8e8718d21f0473087c30c2e18841e38373048e2e3c4da8e2306d2093c6048a4086e702142a7884d0d25058e04480091c8a1c4425786d502c621d41b9487f946a16bc50d487589621d044ac88db146a37cc50d87c10f8a39843da8c691c0616bc3b685ff171619bc63681850b2216542b7848e86e725844718929149628e46f88a1f0d0a16bc08881571b5a362c59a8c1682c702243ec80310012391438887130daa21fc0b184b10e8228d43e08e6110ea1ed46348e030eda0da42ff837282c712c40b1487590ea18ec31f87b70f8a0fac1ce83c71dd121fe51c8a4b0daa21fc52586851252238c4b0811117d2380c6348ef70f8a2cfc67e8251078e320c4e9487f9252238c4b0861f0c4204447018dba82c728d43a0861f0c422fe432c85ff0c021e443c487b705820a6433740c1896228e2044c0090182290c51f87650f82030400487130e2200c451f8a430eca24744aa88d70daa185c0b18a090c0a174c2fa8d7f0b02022c39887b501121eda0b1c7650f860f1c1ba85dd009e06fc098812f0c2e2824302816301aa01d417a84330bea2ffc0c98e32849f2f5c0898f44818300c40048e450e2603041278a4b0e82236c4ac86550f6a1edc7018bc91bba1f141ce815f139e0f1c2da850517f521d652587b5179237743e285fd139e32d41e38c82849f292c32a8415046a1b541278a1b0c4a188c3a088db124225643da87b702be02243b68c47108e21fc301805f1d09093e2c18a4b0e82236c49089590caa1b543da87b719a617f41ce80891d9a1db43df87eb1e6e061c5e48c2d09ee273c6a389b68113057c3c587890f860a645c7850d011106e610c8cb2818300c40048e450e221c4c12780c10ba61814258892911c625843428be919a23bdc3e28b3f1e3e0f1c6b689d3112622642b2816303721c2445f41638ba6181423585650b0219ec57a81bf1afd030630b85d30c0a12c447189610d0a1b5443a8a5117d23c7c65a858115ea17c40b180c11afe13dc7a28375037e013c03a812f03e6064c74e4c83917a36447a24c099c1a094226bc28303bd00c60048e450daa135c0188a43147e278c3b287c10eca28cc48e895511ae35ec3e183d51b6a31c2472c5ff0f6900c636a88e51496279451a8c090e8200c43da87c11cc21f142ff86010eda0f5c3374c09946a236c49089590e8200c43da86590bfe1e243b68c7091cb1b54258896111c624a44f48a3906b2320c088890f167e00c46348b3511c9135e3ed80091c8a1c443898e9509ae185c74f8c0916a6290a604c655046a12c44b088e3125227a41ac87c10eee1de4088890f0062339a26bc5d30c0a1b5476d84d70cf21604265856315ea031c2d0818b1d3e302446b8955123a290c4f18a190eca0d641d787c106321894487879506020c0c35f83d50fc1302625889e906b20ebc18c82fd181226ec1e38ed09d2b002474a8e9f949628fc54189e49d2b002474a8a089d3b32d475e88be9d2b12c45074e7f8962287a727c5fd0b012dee5bd81431c7f0b5c1ca48d1802e234271cc36902262f5c00849f193e2186c4fa4e1f8ae21e62043c159010d36b63a686a1053a1eda4a5c6050c52170470f409d814602744a584870981339e1d78ce6912716045fd88a517fe224a6b6c2ff074e04445c28dad0f8a35b467e883d02ba054c18e81e704dd339e5b483d70b6a02140ac8ce69c5b1cc45e442a78bfe0a9a6d6c74d1b59387e79b847f0b413876126889e9c2702442814e07979227126fac4ff1205374e49180f50b4536ee6348e3e964f1ffc59380129b23052c3ff8b05073618fc14080129787018454b88791785362e3bb848b0d7d2f0e53a82a517853626466845c9ae72f9c605425189fe09426a3c3ed17f534165ff8bfa9957057418f4c83822200c459a8c708f63004c3d8467197fe19c215fc005139d08f66a387c3057e0b2411e4c718c3e188453a8a970c020ecc3dc4c2b8a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23a47c68d74901b32bc5ac880c9f2b025c04a89410be132be4d789b30c3632ba7c7c2fd13693e365548cb5117a0242474c81f0ffe3b6c7c687031f1e201c1c983230d9209f44744f8f903e3e3438187fb02863b6c3ff83230d923d9424a80430726134c4b54f8d8f363e342fe8ee91f1e104a7c6c79b1f1a35d27c9c7ff1e8a394400b80151f23010c70a4f8f8ffe207c7a28e51002e3e2a7c6c7ff103e3d1465a8e15117a010a7c5c4a51c293e265078a131f0f1d7c5064efb8d96089c0ee8efb17e93e163698e1503ba3bea7c1c9991bc628ca7c0c5410d911f4631687d09eff05240cc87fa9efb34147bdc0730c0e302a390c68d0e413de600b801500260d4c00f8f53113d3dde53e846301213dd63178f4496132c2403a4f71991a09327b2caa904fa09cc126808e8e5b09ec462872c9cff39fc50d497f93022614258897e9da33b444f24f5782fe106a7a4c9bf1dde26da7a2ceeb02921ffc7a7808c9dd7024c04a8eea979731545e58a429e87025476d4f4180e201bc3ad492591be24944ae8a989e7b235c48e8955153100fe021803f0b513cde1f7889882130e740844f31843e099a71fce3f07313cb608189348a3f1394271851f0ad1257e2fd895f0be93a3e31d863f1d1d22a61ff88a8901b27a440689e285630ac40fe4f29856607f278ec5a108fe17c2784c2b51569207e3cd881f0f46357450580ff14123d045074bcb947e278c4cd8a410dc62f2a089c403022538765548e1c9adb2a7400a8e3d1ad92ad63ad8dc7156908ee370823a98730a8449a8c39123d3c1e70b828696d712245b54efd9ab204b2696c7471a593ad62038d6c981f3ad46b68823153b303c0a58a9c9adb05247a78d6c9d6b101471e8407002e3ad26b6c0930c8635b4775c4ff0781303e1408c0f09fe1cba774c6ad1b8d21ee0de8e1710f60312771c7c5078e22f2770c1c502d62dea76dc093029217d42fd851b100e1ab430a839902e22c9c76d8503003a0a1a76dc4ff0506023273fce7f14313b4677589e28fd301445ec43458026005c00a889c842b0d1410a831903ce1fa240fc81f141d38be2918568903f276c541881e83ef0bd40fb841e9c1717740db867c9acf11b403a452f8a7214bc3c64d5d9c5e28423fcc74503de2b1a0b1c02702c51dd63ba87f88a9b1b942a64cfb809e359a63dc7bd1c15166e0a3859a952324d454841db83b607ea2ddc5bb18f52dfe2048b7e988716fc6214c218df63082678c19d19f5331619680eb01d235725e1ccf117850d5e1ab8cc4979f16bc5e74d838b7e360a765c0171e0d2bfe3de8afe964f052c5934d678bb23c22635c8ed18d5022601e80888b3719d42cd4a918542359a0edc1db15212dce36b8b7285d7028417540b5894202d2763c3ef1ee133ee0498cfa9d871b6459a4aa1802e2a823b8c68d0ee13a4e3748cce92b70bf44ad45f38c7217ca653c6b9194d39ce7498aa883c71a440f14a718b8229c2118c23119692e360ce8ec293530e0c4d44837812e2e32283c5071ce5017615a805c84172a5c5c58a7504161f7a20fc375106d027e04f80a1083d082e3b4820b0d8102c6058826e9d771504272480d93c2279c4ec8733101932fe65f8a029c5f1e6c7174ba78ae22e9a1bec37d0f9d1f463e887c8818328cc51a80c11479014e029879b00a61e747174eb58026222a757c347122d399e7958a589c0f290c3b28a469b8f14a43ad4089808602440444d0d9d96291a653cecd0eba295262cc0151b8d312e28b8566987b30f44eb48238026208a61ece6713a52e865218a411466045450c43a38b46168423f825f8be22e842fd405380a60e8c12f4c2b8e8230c25a5ca1d154a260a551c9cd01c2274a007c9cb1382269c4e3800f12e10df604a837c908710243e74419812a006c27c814d0bf50aee20c841b057605e44214a9b8816316213bc5111855014e004805304ee1f243e787d5078e2a6c17f8e9918962d2a54dc9d313a23d4c4e047158e6a2cb2354c9cf13a6270c4e385e113a117ce3ea8a9a879f13f44818c8d0be109de004825f0d5219d4029879f0f9e1ca45ad826b00121f3c1e387c90faa09dc6868e5b079d09de54a8b9680a7002470d825f194e014c38682770be60e9c12445f39546273c4e9875d13a109de12f80530e1a329c0048e1b0be61f243e787dd07fa09da2f9c4fd0e5e1c9c1358731187a1ed42fe89c5135a17cc18281330715014e38a86d5194e3a642fe8a0f141628342f887350eba13a40294715994e097c35580091c0e1c5425589070d521f243e78b5b0fba0ff462c4eab9dca166c047471580121f2438a87dc9c0f13f43548726994f1e7c12f4b2d8d1a329a38accad1c0e2cb41fd87150b99240e27e89029c37386c3e7425f8012097c3e44ea9831e06640974e9f972e0d4c5508cd684bf097c717c9c5141e39bc5044dbb927e1ed262cc01318b12a8600980151c5e222a212c4f71541097e388800904be1d54045842515ea13446dd454b87fa1f3a26ac3fb0f9d097e2a587110e26002421287d50c0a17c427b8af504be13460ca87ce84bf174c3028dbb0116134426a87cf0e621d6c33d83c705d20abc15981a104be0d0c5e485b11381109600487130a961b5421287ce9d3b292c51f8e6f139d3a5617a84329caf005c0098efc884b1f741fd83fd084a108c00b801307d60a8400a888b007a) (ReplayFast.packedGroup 6 0x11542f784f30e1d093640f8105031e134c19182f107260e743cd8e4c83870bc45a1418f8a8a1b2206dc18f020a185c40f80db0f36070c3d4824d0292067456f8f4f1145093640f8105031e036c3cd81c30e0a185c00a8f5d04fa255c158839304b2228a0e1c1c3033a3bea0e1c1c31eb9036e40f818f020a0f3c37e847b01b6255c191814910f6023427f8d871dd21c9a06dc47b103e0f3c37e81050eaa022c678881f0e061c1402a818f020a1944191824d0b3232742cf814b018a1ea47708e3f02de04bc06d424d849a207a23dc81f079e1bf40c7810508f61b1c4abce5105021cbc2f78f091c7d1b1e317832288f70414317881f079e1bf40c78617064611ec36388a30f520ffc19c48a398aa2a0457f89ec88f70f3c40f86fd0eaa022c126c1051e1e09345a1847b07350f3e1e7818f020a207c45189570ca21b242698d911939255e45183cf103e04140a4819d10f6010427f8d87100e0e5243dc19b033a21ea45cc7b90e823922451c3cf031e041440f86c91146024c32682f109a62d0c64e48a3903e063c0828323029206743d3cf0707350f3e40f818f020a18bc36484d30ca61c243cd83ce8e130a043978b4309fe010a329c62f0e12004c02043cf903e063c082862f09a60c8c7b182f185aa1b2a0c7c81f020a15146808f67012e0254178851b045210440c742f1903e04142a28d010d92150c3158097012a1e9c1e7867512363ba429382f10ba239c21e7c63b0c56025c04a87550116174445c82f10d5a201c1438bd4831f3d845454105831e04144518653020a063c1e7879b1d89228e082881f031e0f3c3cd8b588fff3e1c50746538be214ec58945df83da26422e4cb95140515ce0a4895e8acf007400c83f11f09070e0ec86ca831f063c00e81050bbe207c3cd8c5512be05247ae81c30e0a1c0c0fe80730ace30c458941c3803a257c0a484d31df5063e08285df103e070c37e87550e0a194c0fc88ab0b92063c7b880731eb20ee41918149119215ca2e4cc9d0b91063e0c781c28ae7194c45587050dfa07e43aa85fb0bea114c6468e2904e63b241cb418f8ae6207c381870500aa04143d287a70f522e943ff818f14ee3bf45f5418f8ff638fc0c747ff8ffe228c3fd4573903e1c0c08287570ace0e742b98b1291470ce4602814905411ffe1ff818f831e0c8a0e1c5df020a207c36486530086070c22985fd191a0f043ff86cb103d1ffe13982d104421e6c3aa81f91d091bb669f8a468bbf041440f85df0dda1c0c45e8cbb0f4a1e9c5d2818f002a3d741598e508ddb177c1418105103e32ec03787ff09a6052437683988fff3d147c982b31eb9177e40f87ff0e061bf40828f7b1976159c2ef88ef1552228c009805d1ca123be4ab88aa8bbf32ec03780931dd63dd40468b27031e036c3d285df0d011ffe082881f1ef632ec47784d30ffe3e4c020875312af13fc48d48ef820a32ec037827b1dd6023437688a28ca7052c3298aa88eaf01c43ab480d8d5a1854143817317a91c2e5098a0f1b9e283228dc4fd15810416082880d0a3623bc385879b18aa2ee43d38a1312ae13a42a085a11742283c50686870ebe1c7a4abc81f0e0a1e6c4ab86c70a8d2ee640f8b599f0238324abc5f10bf61ab41c88956952715045df480d8a36025c082881f101a0fb45498f810a8238a2549c51b103e17c42fd86ad0286052c03a80910c32119c474c49f08a91c2e3cd870a901b041428d8097012a10443cd870b0c32052c55486ad100e39aa385c67509fa3ba42f8465399fa2ee228dc1050a36194c1f883ef0029194e40f86530dfa1c1428d870b003a207c76d8f5d03fa01cc3568bba8e17207c32986fd0e0a146c40f8edb002a3d747948e508ca7041440f84d307e23b6a28dc105103e146c1f883ef0645146e40f86530e061bf43858a13020a146c0a4814b06460ba41ff86d3193a3e24406451b903e0414329870b0bf617d428d86ad100e140c7358453049a38a2385c81f0e061bf408288e90292052c1c8870b196a3ba454948e9903e1c0c37e81050bf617d428d84ff1dd218545ad8171164e0234385c03f1f15194e082881f1e86134e17486ca86f31d7c329424d85b21b4a020c04117e1070e2f886c908a6010a082c81f020a070c2518b588387207c082879b038609343fd81491ed20c8a126c81f020a1ffc7c641c38ffe3e5c7748cb5117a00fa082c81f020a1ffc12686ad09a6025404b879b195e186447486cb0e0a0bdc084870b03860de453dc7a5086923a60848a8a8c33207c45588c10ba3127c53d44d389a609343cd85fd142628345be8ba089a7093440f810509a63ba47c944d39f261d44682424d820a207c554824d1f2a22ac2f880971f0213bc2a08bbf0e0a2ffc0d586d2849b0414554881f0be217d40a484d30646093445585031eba01cc3cd80ff03f909367b2824d07720e4a269c1051552207c65a8c0b0772332c4554105903e1e6c47484d30ffe3ba44608e6d012a128c33a85a10b5218642e881050f4e2ef2736c81f11d21ffc3cd88c109a63ba47cb86191db6201c47983228c331ab44558c9d08aa146c30a8e6d0c313e5e3ff8f451ca23a9600b8015007d134e55485f509a6128c7ca8ea5177e00fa269caa90bea050c0a483231eca0e4c2698f5d1f1b32745acc5a10f4e1b22474c8e90f362d642fe8413195f3ba433a4b598f36)) (q (ReplayFast.packedGroup 6 0x16b432186410c2e04d423b83eb18e6004c1a28015090e227c00f875d1b7904d63ce862d0fba1d5462a863d018615ac32084ab026a093c64c8e3e849f17bc0a5852b011e2ffc479413588aa17bc279810597fe0e52061c79f0186041431e87cf026a08c423a85990c0a2c7457a85c10332362a09ac63d1752093c556832281871e7c08280c3026a2d3c31e86cd09a632b2061c63d163a2bd453880c309461284021825f1c7a32b209acec50f3a1c5c082863d0be2369414587af0c7a17d46568135032a0fe471983230b02128c2e284410b510a2e31e870a820b0a2c08286050c5a2bd45448cb50f9e065425282e90da504163cf828b020a16662cc880d8f921f3c3ce8be712061ea43ee880787fa0c8a2ccc7cf151217d43d781950645041632086430b320a2c45a83c1020a1e7440384a5003613fc7b788ee900f382436447d78dea27da145c28b0bfa041474c47cd8f9e0df426946cd812a16ea29fc7cf0a7e10241118bf50a821b3229fcb7708190a2e29f828b0f9e17c47c087cc8dd71bac52247cd8bea0654269453f8f3e14fa2f2c019077e0a3229fcec50f3a1c5c14581050be217d42f28c550f9a14fc3ea81358bea17c43e78195081a088c09a83228f9b17ac3e745e5851617c46d285f50f3a1c5c08287af0a7e1f743e78e1b07fa108c2138d591c66160419185e50a82049c12986d28a7f1c5c6bb87cd032a004c29f47af8f3a1ea63e787c907f61f723acc08b1a9e1d640a6428b8f3e0a2a326ca451346275475789bc85170a2c3ce81050c9a11dc365822118aa30643d48a53148a378c4d147a998aa1d5e5e489d112a62a8a30ccbc913950a2e14584078bfa1e7c209428b85160f021c0c79f10450a2e3cf81050f3a18b432086430b321c5c62a8ef1094a114c00d85f9029a0e0403781610516101c2f5c3fb17f5101e3e58f5b0fb904160828a9d0782093c3e7840706450f0632086430645069e2e88016820b1e7c082879d0e2e069c5d483c10c0a2bd42f88aa9029214fe4a088ab0b32087409a43c18f3a31040d3c79f034d092e1db85b4834f1904082879d0e2e069c746808b0a7e3bc423b41a7820a1e7438b82350c5a16b432186410b32185c36a824b176e11dc61c8823002623441a28c73003e227c431885b0066155c0708bf30d0e1ccc13b87910f122f94335802b069607bc26d8761034e326a125c1050f3a1c5c320822104961294369424b8f3a18b420287cb0782041438b856b1de2114c2fc81430eaa1f742958bff05e6092c03a43c197ce182c2f582730e1e1f72082c1050f3e18645d484751b4a09341e04619820a190474086c8820b18643ab8ba90c0a2bd42f8814912823e0408247578c321c2e3ce8c408c331e7c30c470994a61ce452246738442345a30cc6190ce60fcc316856b0eaa193423b80db05e214ac363cbff072519ce1f982548c331e7432086430c5a1f7430c4653929a269a12fc25f0a06257c038893a8c9b1904082461998a22fd22ddc7cf032a257c06d85fa8acf024c3e7819512be17ec00e84531c5112de28584b708b912f62048edc851b0a3473a447b9c32147a23bc6410c86005a228caaf173d1066320824e86db004c00b803c85df079c5d34169989a271c4d38aa512e1042613a82ef05b5041625286c881b7114c36440678bf617c40b384188083036c0208643080e1142020c0db103e019c08481690642100c1b680410036052c23d83950c8230e454e810486db100c11480cb06da1b2a020c0db00ce05a42018321103e010425e8641187230cc1b6c7af0f950106020806781b61f4c033416981b60db4320856702d2004c20284768b33007400a84a5197905a606d836d0c7a043440f85670e061c1402a86410c2e042468784050f961eb43d78169141e281c4ed89ef0b7625da2b3c0db06da190440f85670082004c20281c28acf38f477d40418f36036c1b68641103e010454e8d748083005c020451b954e023a1b6c10901b62ea423d836d0f4a1f2225ec81f0dfa042423d881f01b62ea430c832288f7036c5d4801902962aa400985fb09fa13bc406436d8f360db400a881f0a362d621b6c0db06da207a1e7c5210ad10db6020824d09a61f3a126c49f0d9104263e880da820b1d5c40384bc81b71e6c082810901b606740a4824d1a0a385c27b8ab50e4d09360828109033a052431f809301b6207c3d38095003a159c7188efa83570a8c14341098212041440f81ab049a1bf44ab836d0a3600521b6c81f020a036c08481ab049a1bf44ab8d0f0dfa255c3828f670a8619d4481822d0e5e2e6c55a83ed06da0e3c53d424d831e134c3648651094216646c888b10f36255c00a41ab903e18ac0d586fd12ae343a0d5c62b09a61b2445e862b0e12194a084c81f049a1bf438280db020a0f3c3d287a908f6025c7b38229021206ac1e3870a88f70c8c7ae82b11d8d0f3e40f824d0dfa1d54045870501b6041423d83cf1156052c326863b0646042471f464d8ca219340848f67191e08b21e7c01b0ba2005c1e78c9d0ca111ee40f824d0e0a1bf40fc87550e06036c08286290c560c8c1f78f5908f622ac2528f0f168511ee64680db103e04143158323049a1bf43aa808b079e114c2fc814300ea14ac33980db103e0414315832307de1f5c12686fd18aa1b543d48a0f08760b7450987ff0f150f3e1f782599e1e) (q (ReplayFast.packedGroup 6 0x82c1c9842b026a22a460c80a9133d082e62a82d5059e098c60c8d53133d05e65318c4902f2303408f80dd03fe16543618a1a82f3298c4a8810f082a312462a8135072609ac16a82cf04c630647328ccd0cd619942ca8159101e05ec7438cea826b10ac217894e81871e742028f6c813b1014321864100ce1e743e587dd013e030c2818bff0139030e3ee807303b63d74047814b1ec238fa04fc461092a096204ec58b08ea023a033c79f00ce1e7452b809d13aa39bc522409d80ce027c3ce8a9d0832026e75a8daa80cf1e7c04e806715ea134404e80670c0a17c457a809b013e32d427b8a890f921f546048eab1d3d026e3ce80c30e22019c4a5809f013a181465a8a891ae62a747398d6d181e30e413d82a107d60d141b68c731542218c42d801f00561a141a5809b151e1ec40f082631d961b6c15684590ece0e4c1e38cc4817306545eb85f4815f32b43e483fd0fb9019e03380c3026a02741d180af0172027c65683fd0b9a15d45444067826a019c057809d0172152c0bc41a5974e1e620bccb9717921e7c5504067813a027c0618a8909fa019c30584a90ada10a209ac09d0e1502e604e84d5015f1e74609809d8f3a027452b879d013a27fc3168a3b0186293404f8bb7153a275431e8a2112ca239c2d682ff1592155c5c286010bfe1b8424384bb07522f243fe874110c2117a04ec79d0c7a18b42d6824f04be02bc32186410c2e027c145809d08ee23445cb8013068a005463985511b1e218c42d8033003e2cec5b78d9f041636fa04ec09f015e1e7431e862d0b5a093c14586430c82030c04e80b9118627f44fa89c31b6e363c1d382ff179220843988c771dca2274056872904d63c6a05cc6170c7a18b43ce85ad015e093c04f828b0572030c04e83fb073e02e43c18284817302741cf84570172232c4888a17143e15446c78557075219ac25d8a97090a29d40be81791c5502e604e855d090e2cec5b780b901ba1e4c0d28134850b185c31e862d0f3a030c2d6824f013e02bc145809d073e0a1450f8bc90e823482142c09f018618f432084ab120e185c316879d0b5a093c057828b013a0e7c2b58643167603745e487311dca30740478f030e523aac14280c4873f272c45d8901138e274c2a88487167636f45b78d9f17ca082e2ab87670f2615c43358e8702f6082a145c4150c5a190c320863d0c2e2a7423b88d100260d1400a8c73187200cc372801f090e2cec073855701d636f43b3876917ca364a127c79d0c7a18b42d680c30c86190430b809f13f2286c51a8a4b07d62fcc37a855705722a744e781570bfe0ea46cf866b11b625643fe8861074e0bfc5e487310e82117c25d8729090609ac337817d0709069620b86c2815f1e7431e862d0b5a030c04f80af13fe2edc51d8a4d1442295c54e84870dc2155c4ea84c10fba215447f8235137a0c144f583c912ca239c5c28e5b0bfe18041d48a970fe60cb40738048815f0a2c3ce863d0c5a16b4061809f0c82190c3ee80af034a0e7c30b8457049e215423b879f1d3d0a2e3ce863d0c5a16b4061809f0c82190c3ee80af0956241c3cf828b0f950e7e46189fd128627644e18345175a21544d5428b97f63a7c3988b5a834b292c4e783eb051621544db40af8c5a190c320863d0c2e2a746b6847711a2004c1a283eb18e60d4c431885b0066007c372848716760d6401583ad0aae2fcc057815d0bfe36f42c78d9f0ece19ac3c981a507a1093e372809d14ca313456e81350172285c4ee8a1f138e256c2ab83cb07920e7c25d88d51e2e0c6205cc6e5090e2cec6cf8b6f097636f405c80eb0f2614c465941359b4626ea04fc1350186093c30285f108fe29c4127809f026a1f543e443638bae379a12fc6df0dca27f20d4c7d51cc5027e061879d013e27fc5298a4d144206a452b409f826a093c04f86050be213a432a80c30d52097c2d585d706c6110467489fc86c71aa44ae8a5113ce0d8c1d88bc91e721d1c79044418d523d5434686e51e72314c39e873f013a1ac41ac8f2084bf04d430285f115ea097c203c4d11c650f461d8820a841b08345d3409f8f3a04d412786050be21eac53280c31c0a027c52488df12ba28744fd8a5113ce16cc1d782fd0632031c1e8825f0bae2d2c4c1854d01ce2f443b38dfd08a1097e302879f1b4a160204fc09f13fa3d4c4ec409f8f3a04d4127860515ea17c40a487ab0286052c32a80c304be0a3c04f43df8bae160204fca651c0a1ac45408b69075e3d4c17e873d013e3c3447183de84bf3dc41e2807509de11d470e8895003e178447d424f81861e7412789ff14a628ec74d8a4c849f101c06181350be211fc2fa879d049e3c742d485c51c361102127c0c3026a17c42fa86cd04be093c3cf8e790d51093e1f98aa9028605244a0824f002a13bc5fe425f818604d443d879d0bea04cc70d825e90f71e7409a8c408d9b04d426a81350f3a304a23cc6410c8611d42028e3f02960e541c985ef08f20a1a23ac01504fa38f41c941358f3e04d2145c8db12b22eb44f2425f8d52381435883c91c55093e44f801f11f622740d48894826b04d43ce80c30c7a31547518bc90d5104d6762879d018604d432186410c7a2e342028e3d176e0fac63980131e9a0d1209ac79d0186298c624863d0f9604d422b8c551b3a1a7c51f8a4313ee06a452041358f3a030c531863d0c5a) (ReplayFast.packedGroup 6 0x426235846108de022c389875b056601bc75e893519f502be52b8a4512662932044c6430c822a746b68c0f176e3bfc1f540538c86190470a83c1115613145b0400f801e02245f387af00a602743ce8c130f9e240c1fe801280a71e7404e800f011215d43d7860b00ce0424092805304a2248c057801480a702242ba809d001e203430587af0212014c03381250ad213745f38df50959049604a84fd1289042604e8067083235b475a82b0817f024c54e814c8113003c2fa809d0f3a1ea4044814708410226033800f0bea02246bf85810b861e7404e87a90be2237465a8a89017e166402984ad09c200f42688014817f003c385408980ce17d42f888dd013a13dc65a8a890bb204d42c0808901aa35b449d85990b46014c25684dc801f003c45a809c8153190c3208e56801f049432186410f3e395c3ce8067013a18f4092800f0f3e05e43218641017e042400c801b196205a4204885503521f7405481d31c5e20520d4c21f10aa0cd43ee4169813a1e7431e892b0c2e019c257810b018a17bc393873104163cbc4a886191792274c4e686851c062c440b18bec821301c465280d30bf21c4c02888dd05a21382038c07100de246c3ad84ff1e09034e65285f909fe13dc047807503e6086479340bf813a1e7431e8067024a003c3cf81790c8619042bc8edf09fe13dc46e82d109be1374054825704a63c9c6ca808f017e034c03a8f0302121cc41e383fb1cb62f240b441798bb2160476f84ff11ba05e206bcbc9134d02fe2048cc2801f019c04e83c10382049432186410c7a1e743cf81a903b617bc27b81f90b02031c06b80d3017e330403a8f0304ea1cc415a82af097a003c105cbc913a9003e495800f07f610cc16d822106fd003e6268a651702003a06bc0d7115601bc55a8ee483f315e413180c502163604115825883b73b7c397858105aa0bc4383892e838313fc12741a98bb204d42c0828501aa13fc27b88ab00ea09fc77282b312d504963218641013a1e7454e8d6d176e11dc150801311a2010c00f88630da6027454e83eb00ce12bc3cf8c0f15423b2c3428b111c06058a04ec0670f3a0274302862d0ba62bd43cf85f10eaa049422b846b10ae022c04a80970ac6150433c867b09ca1f540b081c100ea013c17d8f810f9e06a42f2814c8353298c6248c5518321d541c8838d056e2f2c0f08a8f1ba9049604e862d0c0a019c57a85d30b02101c033809d0c0a18b42e985f10b022bd46bf8125029206a45d48f78824b158c2a0867b024a137a04ec1db0af607e403381db08de115c3ce820b013a17c40ed88570a82019c237875501161b220edc79f03b508b62a0845312bd076e76281f90f3a3a8c04e85f109d207e40ed8e9d18aa2f244e8871513a5076e033809d0bea17c40fc879d0f52076c037838f1daa05342a08f810032386c369870704590e3e04e836d89a217d20edc79d013a17d43d485f103b6051c6a341db80ce02743ce85f50f5231542f881f906da00741c7850303b63e021c7c1f9013a17d403884d102990dce1ba85f686db29f417780751c2604f400b42ef80e213cc046814c8563005c04441f98e1602763cf809c813f068c2a7409d8f3a02745228a53156e1e7404e8ea30f3a0274529879d148a295c3998bb7080a0ac404f8a630f3a29145db84050d0e2594299409f8f3a2edc20286430c82019c3e581f9013e1f72158c6871686162c13584e90e4907e645381f908ea0ac47ae40c388862b0c283409d9d8a190c320863d0c2e019c257809d018611dc4688013002a31cc5cb8823003e227c42d8033168a1ccc374868701c21a7c466828b08ba217434382ef19dd0b462298cb085171444285866483f31c1c5bb40c3813a1e7472c81f90036006462a809d0c7a185c03384af0f3a04d4495828b1892298c65880c3189a10243e587dd05a2074e033879d06820cd40e980a911ba17e2145c4af0516102476e822b1b02365436584cf0b010a2e62a828b0daa1b2c11087568517313462a80c30f2634ec2c7847d0515030e77a80c30a223a620fcc09d0c86019c3ce81f908ae11843ac808f16c2082e6248a631de907e662a809d0c7a07e4630820b08120d04168c21f0ead082e3ce863d03f224ac04e8c550c2e019c2578c4d04160b446248a631d3218642ff80c285a33154321864100ce0a14281845305173bc43ab42859dbe16041278263811e38541138259899e1b2a127c49508a9082e6268617095e01c42828ca50bf213cc047820b1892298c06141f9813a190431e80670f3a17642c08edf01aa23742ec8755049e140c03a801d08a6137426f804f03f21c4c36982d105aa3d8415b424f91ba1764279808f02f2082e62a82270d96076e383875682f332c426e84df009e1c4a061cc551dea00a43cc844512a211744308e991c9a18643008ce481531c4c02884e0813b190c320809d08ee234400980151046007c44f86e90e66038464986430c8200540098477113e1a1c4318067095e1cec0b1409d8186101404e8bff16f62c2204ec09d0c7a019c039846b015217e41b98f6108f104d606885d90b0102a620280c300e6076c033846b0f961e7404e8c550eaa190c320863d0c2e17bc0a580a908aa11e4047839d071e3d1c28c8c19105e3d7a054c46b0a561524282807114c6312462a847d0996131c264858101ae05e4530887f1c82)))) (q (q (ReplayFast.packedGroup 6 0x266029809d0faa06a400780988353003c54e8eb51a1d027604e80d2833f005c0098015113d02760078a0d00a61f54007809d141d034e64180528133231c4a389c5135a276c5d68a0e811706d460b405380a61e6c029808b001e207c04c87c90fa61f3c02080d30352389c4a4819f0bea168c0e087ad0d95067e00780530082034c045881f01321f3c3e487d30352389c0cf87030d9617d40e0c6ad1dd2129c39441a99af607e20cfc00f00a6022c40f80990f9201043e78231033e12943d286c88133014c3cd8098833f003c0208d770fa60df2092c45309490266029809901161f3c2058095001e207c2b385ba8133067c00780530082034c04c87d3081a207c04588c1034e04942fe85f103522a4c14441a98eaa003c02085f50be206a404884ef028201d40e083bf03b507060078041103e1c140e041db85f60a320d4c01305de140a092c00f00a6010473c8dba8133022c3e740538116014c04c81e3001e06a45828a89024a05040ed40b98e2e1b22029c08b0132034c085805307fa32b2029c0530116034c04c810b1d6a02e43e740538116034c04c810b195a06640ca805315d5042e0098ea48133003c508808b0352078c04c885109fa240c3978b910032049205fc137039a0e2204cc08b01a606a4085800f03c6297c069808b017e080c4638947121a281c50189c5135a343c505817714d2283c6db80990ece3cfa04cc30519b22dac5d380990fbe083c1ec80e90665080e40387ce817f06a400781e30e3202fa085c00f03c61f3c1188a9a817f297c50380bf138a26b44ed8d390742042a0fcc7cf08160c8a0f9c321080621447a28c3883c7022c62041db884a18520ecc41f03b208ca0e9c34b135d07463fe8b8b0fce02640748dfe835306a40078a0d0116283c39a8bc9138a070e1f987ce83831f3c205853f150d06a63ee819f81161f220c0c2231a2d026662387df01d202620bcc6f50dee264209ac16914ae04d4521416998ae37bc4d1414d828e295c52186ef13f9051e0a386eb13fd034e00780d3103e022c02080930f9e1f2420483fb0f4a1f320a3c6e90fad042e1a78912821328d436f8a3881d7187473440d38f52022e32186410116003c68740af806e30fa045c08b015e003c40f80eb01a61f2c3e98a9d138a276c4c9810904561b2c37e8355122e2822084c00f015e207c04580d30f961f4c4ed8a0f01d6264c54e89c50742242c4d640eb8e0a2dda069c00f103e190c320863d05b20b5c26986d30e5e1c0c4b140af81162a7431e800f02123574057841514be0ae430b88c7128e24345038a03141627145078a6901a626b40ab8db7104203ac2458c47021616445d3800f153a27145e487310e5209ac0d481e31325042e0c081851c5503ae48688c70b1e16543c98ba701ba1b0c28982031325034e1828157075236dc069848b188e03ac1ed8591041a0cca084c08b015e003c20a863d14be2a7430b8a071406283c4e28157075204246c0847d0b2a037425e4109801e2a744e2863d140624344a388c70572185c4d680d308fa1b4c16a8e2d0e51034e2ca8c5f01d620742a7819e817f280c4ed89c5135a0e8469c834f060a175414a8385070e2c6c0e88d63057502be045800f153a1f743e58b5b0e62276c66b89c4811702bc04587d3124d022e0078a11001e18f4501863d0116003c52f8617001e231c4a38a07141a38845078a0b14d21d746de848b09121cd40ab8b83105e1c7c71185ff05322f02045c08b001e28345078ce91389022e00780af0c7a297c1fd82b90c86190430b8a11141a283c07f8993105e0e7423a80bf1bc6282437f808a817f1bdc417839d140e1cd44868947118e27bc6438bb10cd61e2416e82e103421d846d884331a3a311c4bb817b02fa0dac61689ac815f003c507800f141a003c04ecf5313b5022e0e1851a81133e0c51b407184be27e437a8a4a80cf013c2184053845a17ea015c5d91bed003e04e800f0c5a18142f884f715ea2a2401581411ce6051c76a808b0f9e1cc42f5402b813a003c3168af50f3e18145448cb500a61e74015845706da0a8400a80430da63b4a015c09d001e18b457a80670f3e18145448cb500a61e742e98581018e35fc2688935054236ac00a8a91005600f402186d309c60eb43898ae306a5014e0498071017d003e007809d0f3a014c044857b0f522a2476b85f48117166c78185e88113014c0568067001e11ac237809d0f3a18f432086430ad2004c54e85770afe246c2f780c501ba022c04480f303521c4c3f4408988ae11bc057857708d615a430b8c4d0216043c0448a4311ae255451989cd14c23b041d38bc902ae0c643a4874719e9022622b80af14c6115c74e868517d202240278bd88117034c045875b055e0aa416d81ff044208ac3268ce1021104d637889a08213313419786528117022c178872881a70ba42698de50da502265f686a303da1d044d0405380ce003c230846f08ae02743ce80530112034c2bd87a906da349a069c419024902be52b8a450e8202ba054cf130bd10226033846b08c211bc04e880d0f9e2a245b284d31bca3852029c067001e11842378457013a1e7431e86410c86014c2bd857701120424054807101a61c4c028847a82131e7404e800f08ae019c237846100a602242bf85770c86190431e810908f600f413f87290e6202bc74e8bed1c8d) (ReplayFast.packedGroup 6 0x26447bb899a83bb338c1a18ce106be0cc44d087d5134a085c4c6832d12da06fc19a839d07722ffc1dd8ad1181a0ce407981dd029e0ac4417899e8563323478f822f913200420eec39b03ba0b5411787a71d66004424f84f10ac20ac42a3852719710cd62198e770667304419c433192da06fc196843b086e0ab46088339065b0fe41f689a5042e2632192caed0be60c9204fc667013e1992192c63700210c8e31b863900210c262a2819b00210c16394872f0a3a140217dc36916650bde04a8097081d0bc636b87f885df27f44fb84b113f10b861e38c66832b0e641c9819508210b6e1e78bd885b3191c0084167872a1a0c0b3807485a318846dc42bb996a2aa404642b785060e6201ec3fd07f600f213fc9850b6e287a113c011044e09fc16d42b58942169414485a0831b063433d42b18e4e3944278801081fb03f450842af91da235a151c3f10021024651386e91459023e3af8a56811b0234048808f00210a5628b8726827b04f42fc4201837e17741b9406980d2377a0f5c00f1429071e0078a2c833f003c517415b85460bda010c1e7000e008418b815b19e9010e0278d1101f62f6c0c881c6806700dc01c8b9f11f9005e3e082cd0f890056527800f1451004e39e87b48023005400b801300223e441f54011802e005400989350542010c4788ae70562322c1578dab00221ec401e835306c2005c00a80130066218c42d890e80870abc6d580110f6200f41a983610dce0ac46458015002e004c021886310b600cc49a820907a608041988e4b0f2a0c2457482b30f861b0c30b858d030e1de46398a750b4e1b4424083450b8623da01ec017002a004c47b819f05fa0abc6d580110f621b9c1588c8b033e08241598351007a005c00a801310c6216c01987991d62112c348868f07c607ac60a82950fcd0ace59f87770a6a1b1214acc7300221ec41578dab002e004c00a820906a20cbc021893501be29bc44d41eb88962a346ad8c1483531e5418083030fce1bcc60a87790d81067e00b8013002a23c400887b10562322c49a82a1033e2044440419f87da0d0201fc7970f261b9c55987bf1d6100f63c982af1b5600443d886e70562322c00b80150026218c42d803d18e6356c2b8856f007e18942c38f34807f0ac46458b53035100f61578dab0562322c01e80110f62105400a80170026010c431885b006624d44588acf14de00fc2e083451136185c468804706ca1f043e287791a8a0a540f5838080bf08241a886e70d821e54197832b030a1a3c3628da70a9a039c07487e10fbe37344b34011856600441a98017002a004c49a82a100be005c00a80130066216c43182af1b5600441a9810b86b2243a02fc3c707a6328a008c05f002223441588c8b0f82185c30d810b18e5017e0d482b11916005400b8013066d007e6a186dd0ccd00460088c7316f2042a008c2b30022067c1a28655002a005c0098043126a0a843678c950e02247c00f8b0b18ba017a0cfc015002e004c02182a109b200461f58017002a004c00f82b7033e1d9400b801500262d4c3e18617078e21f4008891f150a0ad215bc2af1b561b7c00b801500261a345e38bab0a7a30dc2c383c70f320044192891e856b3df4440405f882a08d400b801500262a843db805f11e200b4673405f855e36ac55087b7002e0054009888b003e2fe40af86ef10c600cc1238a75188e20fc423860300be154c57042b399160ac60078c4e807b00f4157c79d1a1d00f600a8013002e16ac4588dab055e005400980170b5600f449a8c731ad62d142db88f711360acc15881bf0f6204bc218836b018e247c17e831b03da0e02159c2b3123e0d4c6d58c730b6e226c00a801700260abc2d5803d126a0bf415a8129034216c41e98c8b001e21f215ac0c707590ace1a98dab18e616dc44d8015002e004c47b8d6b0b56010c01e82b306de1ec43cf888b03da0ad42718457185223841f542b5802a004c00b80430542394a159cdab18e616dc44d8015002e004c15785ab007a24d4150812f067e06841e385b0855f0abc1ac8352855f16ac00a80170026010c49a82af11121694158c5ab002e0054009803d126a31cc5a285b715c6226a157c3430b56005400b8013008600f449a8365113604bc2d281bf16890a562a881571b6218cc6c18c46851b183c66e42898b3e1b22142c61b04eb26fc00789b084c727b400789de84b308a436542579426003c50242539a9a26a47734251944e1ce4515424b843e0cd2118c19b041d08b60fb8d6683f7099c13282f503f507661ba804f03b2099a107c64b001e1942106c1bb04890026007800884070bcc79841f984420bcc13341f38932157c27041e3812e024c179826705d210ca0edce7f144503261af83030191072e39d868716fa2e8c13b824a8383168c07c810a82f7072c15e829704260ef417340d3801e272204ec79d103d026e0be817b065902662dc89fc80a71bb4686400f80a61f4404e8099001e07044ea80530c5a1f243ea81db13d5003e04c809b001e357204dc099013a2a7404d409981a6014c00787d50132276a0edc1db19ad026604e80991502076e3988674838313f4029862d158232ec2fd8df510e902660078099141d06a600b8c588133014c00787d513b6027404c81a9001e27141ac800f128e231c0298655160e335c1d48dec8353014c3168a9d03e5)) (q (ReplayFast.packedGroup 6 0x2cf402a43c196ea04b21dec63510510b2e36182cb0d7d0ec61eb8f56875b034409642d98c8a0b621b1c61106c50ea619187c887470bf472a439f8a8a15042f840418f3a01021cdc6310c6a00421abc63f0c760042158c36f054b03ec58042798c4a36ba138c3f507ee0042129c5c1094616820d8cb3f0eee39ea069c707001102ce0bf81b080d327143cf806901a502a61a582fd089501a61cd80e513aa27144e4800f13ae02a432a85ff00d20d2c17e8e55120224f445d80e513aa003c4eb865500d20bf41a5844b0f3e27347018c691716311c73089d2815327143cf89cd01522a0c4e940a98bfa27244e589c50f3e273407289d504a6270c377893d1176072c4e88f1f1c06270413880b3054a269c626835703c202a42da83b710c902a607289d5001e275c2fe8f1f138209c405982a5189a269c225879f139a380c12989c30dde141428a850d05622e5c6c3862f015213fc2fa8f01043a09e2158c23505720ac44e9435786f6057c3d985b50a221a9a152c2a518c902ce3cf89cd1c0603944ea825313861bbc45d893d131a254c059813917160b561db8caa854b0fd41fb8b9684e303944ea834306ba22fc1a5898d134e319c56883f5172d02ce2fe80e513aa094c4e1879f139a1bbc45d8901131a254c5a382710f660c7c18b80b30e5509c607289d5117624047208d290f2a38ec22b831b0192031c1ef897084a712bc12982a5139e1bfc3838270854b039412986b900122722129ca7304a6034e4e780d31879094e5948a7301a60a941298415138e12bc4eb8c5d1b76275c49f87b702be03944ea89d3048e273437488bb127a24047018271046a0ac4286888715310ac63c487910ed60b9c16a884c84e3273470180e513aa274c374898d12a604e413842538642313406980e513aa27041a7832104a62012152c9a7138a1e7c4e684af01ca2754598898d12a61bc409c8e0304e3273445d893d127e36ec3db8c6b02be36ca115c1850f8908960df836b0875075e29c81d683fb155c5c9879119a6075e1608c46835b1e2c3c686f50ab1068e0888ec31531040e3b683d50f8501a6034810193aa03963ce89c480d3272c4d388bb127a24044e2879f139a0e6c2fe85ff0c02272400789d703ae16f41af8e03152e2e2c3fe87f310d621840808069138e186c5878017020602040d180e51a8a34dc33585950ade2e9c25a84b703ce0134614848e8207214c2de8a7507ce06b45924101801e275c45d893d12020f1c48787c30f8a270430b862107ea0fdc2f88775172e13f44e84069821e1e7c03481011dba08ac0818a7f0be217d46d28d7f0b02167436941038b3e1b4a080c1010c7618fc5cb41018be217d40818941172e128c54981010b51040e08185a918c612847804069927a22ec4e6800f139616f47018a9710920d7c4eb8901139e12c476182710be201a40fe8b9702ee019453a41fd801e275c49e89010a5a13f453a89d10c423342034c9cd139e1a1400789cb1c06025c049822506720d04034823506d20d5c4e040698bea24ec037800f00d207f465a8f27020108964e689cf0d0a089410f898d00d23904398881484e324f445d8a97001e275c48086170c7618fc3e28b3f1786004453a83d71a8a27040238ac51319075e4e589c9001e27143cf89a712e2075c2d7839f198d075e4d389cb138a0e6c4e4800f13ae25c41d186010bfe1e7c4e688bb127a24040eb83af0f6e1d340858a97002e1f041e383d7103629d459f8537139e340c4e380fb1a26171476e8e8e83af269c4e589c50736272400789d712e20e8c30085ff0f3e273445d893d120227041b58e030f8a005c54b8b8b078e18cc43b8339030a07fc0eb8d09138d075e40c80171c060ac43358b250b221e4c3cb8ba703ce075c7498271054a1bbc5c443a38c2e186c68989c6874318840bf8666873f271c6a58e36873727143da879f127d0e663108bf680870dbc2e78042872326d437489ba8063003c018414f8dd2376a0a5c5b9169104fe0cd8f7e811b04fc0464145828a0232080c1010119033e067808c81a3034404640d982960232056c0ad0119006e00d80d8803300640a7410d80320432192c7d510aa0c921c7c04f14d90e365168a31145233b450a416b82d6058415b436d803a12b21aac13b1e9d0c9e5bb832685a32d4c30f8dd705a1071e06e83728283050404641a7837e177433d40f3838e37c205cc9fd1bd6295c32a8583021e258449488e30172292c6b8836c817326ec1aa861b06d637ac52b85af034e03742ca80f308fa02e2079cdeb14ae16bc30d836b0b2a28b423e86c91b022efc35580f3034f2ccc79540f381ee03cc0d34381969a31921bec9fd1ae237ac52b8a4b0caa160c08789611252238c1b6ca2d001e29646f886e50b5e19542c18b6f1b3e16543c98571167e1b0c63d80171562061461f4355838e29621a9c07f01021dea1a8c6b901390d166d288570a76013c75d428593660a144d7433781ee2c020d3c1a701190cc610b89ca865b087456942d785ae3604092872e818b031404642d5927a240404242b18c362c3c00b817f07ce21644168157035d059e294805d02cd07760ee899906863384671835f12da265c00789a5065a00144c68d09132a186c4d087a316a626746028ad1181a0ce400880f304523acc2e882b10bfa3e544c9818f08d23daa158cbf317f2) (q (ReplayFast.packedGroup 6 0x1e645c87b480af015c6b2896480ef013c1ba81bf0402253c0cd819906c60bd4045405b811a01d202cc1bf06d217743868201009e09140fb80f707b201d40b7817103c600442b18cd5034d015e0fd805900b601dc03c807b00ae3cf44b086e90142028c6cb40bb971e0b9a058c00713ad002e22b8580800f0c541d48a59042e02ec1d38d2b01621ee45e4831d05fe0e0c11a800702a60e941c38ecf06860d7c72d8359078e07344b989db120a34244ee800b0f3e3b62003cbc9074e1ee428a831d053e009c16382ff0fda073c4128006817734ac0588bc9074e1ee428a831d053e009c1d482c705fe27ac1e68a951c5607340a988010fda223444180bf0f3202ec11a82f0817f0a7c34e871d0e9d02c60588d2b1ad1001e3cc80bb000e0734196838481770c745e4829f074e1ee428a82c7004e200442287fd10621fb441282ff03e22e8c13780bb026e01fc0c18290816302fc05883a9147224a41c183151cce2f241d387b90a2a0c7414f8027058e0bfc50785b502ba054c7868ecf07aa07346f4800b853e009c5d1869d04de1e6442285710ade002a058c3a9102228b41c183151cce2f241d387b90a2a17f418e829f017e043c01382c705fe31a450787ed0ffa20045c58817106221146f481e7174606940588f0d01f60e7a05fc31d004e0ea469582c7074e0bfc52b898510222f243dc835f153e37ec14f85150fda1ff42da8127104a20c45d181f104b602fa093cbc9074e1ee428a831d053e009c1d482c705fe0d7c54f87ed100216d44478825108a079c137825b026d0156093812b0bba0152196c38907c204da18ec2ff074e0c740128c3b075234ac1638a5717921ee41af851502ba0fdc62a832d0e320faa1fbcacb07530e9c18a87b91792145474382c707f20fdc01383a9046a0d7400283a51b310ea61fc83f717921d041d387b91d0e20bc1d443f99a5634c21d4c3f902a63b3c1d481cd1cfa21021fcc02717921d041d387b90a2a3a1c41782c705fe1fb440081cf104a20cc422879903e20ea405d81cd1e310fde1d387b917921454743882f058e0bfc61d831d06be00940ae83eb8fda200440b884501610a461488a9487530e9c17f83871d9e0b1414842898faa0a2218ac315001e0df649b8a04862b003c18a432d9c061d2452141cf853e31f40e743159cde28b2178cb69079a38ac0a98a810a2a1be432a8602834b07c40e787411252069450f42c780b6015c03c807b00b201dc0fd8f3d17921d044b04289924e0ea20fdc79f128d073e34e81ce83bf003c48a41d7888a111a0d7c07300de184a040c00f14b2003c0408c2b148d05ce72880108103003c590404d8e0e2cc2018ca1314b20b1c1f5874114b61ba420a8a3d12d223ac49880311402155c1be811b009a3a4c7208ad507a10136374874117620b04342868717f23a1c2ff8b8b0fda326c4488e3b105607b43be80c90102334c0d7814a806312bc52c82c707d61d0452d86e9147a25a4475811b006235440fd88ad134900c652c8741023612bc52d86e912d223ac0ef81ed03de26941448031009a288a08dc3b70c021eea026c8eb12d21ba43a084af03be07bc11a8bc913ae28c420a893105e21a7c19687bb062a0c44026850b1a5e0a2c3c8861d03ae0b0468c404d83c208d4257841512d223ac49887fd07a21fd4430804d08ba233430b861d0cbe35cc2a7811b05ea2dcc4c48173083d0cb62ff87fd07a2218432c8d8885e3079c0f787411792275c4b488eb12621e4c3ca86850d122fe43db8a4f0bfe0c4401689bf01d607420efc6a10d4e1ed43db86890c0217fc1da8c6e806329643a08bc913ae12bc5188a5b0dd207ec0ef898918d2380c14482f10d4e2b1c22b8a4f065a00c2178c235095e10544b488eb06be380c3a086e917f21edc2ff83150ffa0f443fa866319410a2652c874114b61ba434c89690511077e52c87411792275c2578a3114b61ba434c8969009e0dd43fb89bf1d220bf470182f101ba2e7c0ff81df051329547128b890d0e058a0fdc2350e822f244eb8a3114b61ba420a896911d616f44c4804f06ea1fdc4df8e9105fa0bc406e8b9f03fe077c52a87b518d22e242ff866107a1077e0ef8a4f14fe1c1c14441df94b61a6435c8b11001207840ef81fa85e31d04257896915b2293c58882f10d0a058c49943eb9642291a1edcd87041e17c2163c9ed150229645098741058d05ce3838a4e827b05cc0b7813d09fe031219dcc051e760cea0a0c1410bd10e7e1b4851306760d5c138839f0b510f662b2846d09cd0e061c9840107fe00421beca59172628f212bc2570f3a1ffa18cca2d0ebe28aa12fcca7149d02e604b8f4a808b0dac0228a1f17de344c2a282711a110116516800f14b202e40228a3907020df2022c0b9145a003c52c89fd1bd6295c2d9896112520dac32a85d706320374571804504be1f0400b87c51abe0f1c0c2833f0ab6088c6b8425f9bd6295c12f8b0114950c664fe8a570b662cec5258cf904461b4a05cca2d001e27f46f58a570b660dac19089a100aa02e451c81bf0bae04bc0988e6701ba031c1f6833506ba16441ce879706310f562eb82ad143d0cce3838b62855b03ec1de8d130a2618c4008422587f20dac0df8225086e0ab419943d18f121e4414b82c119350f2e30d8262819b003c4f640b1819a001c05842578f3a095a1e4c0fb1ba2) (ReplayFast.packedGroup 6 0x2a0c51c40c58252058406240d386de2dd419e408d8f4624ac52f807314ce11ac03a80d508c200d42d785ab13321e7c519804f011a019c01c80d306de0f02069c2331126025c15e81410609019e06a81b301e2019a046c1ff0b5e087410d8a3513661b6417e834b065e161459b4073806a16bc4cc8a2500e602043d1892b14ce013c52f85ab01a604b40468cd50d7902362d58a670f46297c495808100e6034c096800f0f3e00d42d783db09fe030401c808d027b001c034412d8f3e04b41ed850310ae114c015412d809e10f466a83450be102063d1892b01020dd40c940818f4600d42d78a5f027a064c2d58a670f46297c4958081006a16bc17a812d02da013c16d809704060762096c2f500e6013c3838333055636344d981ff0afa0bf41a587e30259064e01a85af1d1227820b6c0d3144904f65f38a24810303540b68244806b1e8c4958a5f14ce16ac01a89af05fa0d2c3cf8081132a28640c980c7027a287a0f5c153109904f637887411a52115c7278bf881031e7c09e8081038a1c1c0158495184603420e2c1eb03b502063cf8581038a39fc0408a14838b1604027870709ce10f41e7413d8f3e286422b8a1f07521d044e38933142a286c09e803883272f4c4ca418b8316064c097410b875e0c7c70780c70d46115c74540358f46297c50f803513ba1e7c5418a18806b071450c87a312560dac50b8a1f021600d44ca835d17f2198450f8a15122e1d0400789c70f6e1e443ec83ed196d07163d1879f14bd042e0858a14823f013c1b782030022087c13382f305a6047c71a410b8f4624ac533804f06de297c2d5838501a60714101810b00220e1e07b838e8407013c1b7820300ea10f423082ab04362dd41d642ab84ca0aac133420388d6157c27341c5843e099c169833882171e8c53380d30b56297c4958385009e0dbc085801104060712085c7a31256003c5118a5f119604f40da89c713ba0f34085419199aa08c41078191025d0e1630680d506f605840d985f511b2083a1bdc36f04890dc63b5819486d32fe4513436389b60bda1b0c79f14090af604b8093041d08460ae8ae504210a4e654819482ab018443340038dbe000c3b28cd30f81000e5e386df057a2bbc0c4815510e606543b28b2d0e421edc3da815f0526142409b800309d50af63b2878b057a2eaa12bc765171e1e2a047c257011d07a60f483b506f509560af81fa827f294c1a589b8827b023400e8149012604fc09e83f10ff609543d3413d827e023400e879f029204f40ce85f515ee3b1209ec1490126385c1ca87a7027a0f12046c149001e0d8c1b085f50bd217f470b827b07e22e1c046436186c606740cd825584aa0d846c34363812a15cc0de879f1ec1023e0478a5286c305241ca8e1709ee3d3c09e8074833f067c700434799c2268c1a389bc86a3056c095405780ae223a196c05719d50c9e02b8e10863b015c1e840338066015c66441fd8066015c0fe42d18066015c16843078066015c57c41a380ae00cc0d1402180ae008204fc033013d017e019805700bd06a602b80330351042e02b80330215072e02b81ca83a300cc02b81d0815f015c05742ff80662e9a10ac03304290bde02b8c9a82c7015c0b142eb80660baa178c03317850b5e02b80330fd50b3e02b803318e10b1e02b80330ab50a7e02b8033060d0a5e02b8033121d0a460198e3a850700cc02b8d2484df015c409426980660dc212dc0570fc1094e01980571a3908fe0198d5483f7015c2da41f18066015c31941e380661b720efc0330a9d073e01987e6834b00cc3ef41958066015c53a415d8066015c60a415b80ae00cc62341558066015c3f740858066015c042415380ae2002030c05700c104ee02b87fc826f015c54b412b80ae2e2a08ec0570de503960198057168102fe02b80330ee901f602b8aae807727841e589dc80731c1c1934037859e056a00fc033002e055c00f4035932a1bdc50f4033806a00cc6b0892d01ca24841ae834b11f2013447e4035921a1e7c01b813711f100ce4948909007223e401a803311e900e66b0892d017e24140728921006e0d2c47e802d0752240201bc0bf120a039409d89208067358449680bf120a1bd41ae8007120200cc08e8c0c806b015c6b0892d0dea04ac05f8039006a01f401b88a1007616fc1b28c43184209042608119052e154c0aa81528277001c480802d0065049e3188252822f1bd45c940bf9ac224b405f88fd007200dc6cd83d3024d02fe0938117017e23e209bcd61026e24b205fcd61125a0d8405f8137923a1bc411f4117817e3584496891d02ba242437780e51242045c47a836f023a2c0208bcd61125a24740ae89090dde0d643de8415121a00d401b803b026e16fc48c84bf0982045c08c84570a92031c0d0813b1222165430b89150c0a1f6c33f413b921a1704745411d921a35844968035006e00ec07d89110b6612fc260813b0b2a115c2a489190c2e24542eb86050cf604742c0415d81ca013449041538fda3712095cd61125a1bd4095413b806e00ec2ca861b024d04de01a80370b7a3452095c4af0b7235f2093c1df126103964868351125a00e401d879f163e247205fc79f1219028e17b82d7081d0286141827b028a04ec27a8074811b024c04a83810329022e0da80f106e501ee216826704d208745ef40418f3a34ac07280411409))))) (q (q (q (ReplayFast.packedGroup 6 0x24e40198165145228bc20a8a25119e28540058649057a083c065852d0a8a150c00389c907e628b400c8a27035e02441568e030e8208d408d82130072246c4f9850503d6063200cc54502ca28a46a48f6700322a2c0838a2a855b059451483f3019606bc4014295878e3192147c1df065a19aa11fc23f14090a261118377050f09c4632426b8d821b14347848c84a30b24183424d8bfe078c3364165945a28140b2824d0f6d0596126893700660592126c79f184d06ce1f18d3482cb06cc49940eb81d61ed43db8601053a074200ccccb1e9e065c0b28018847f00cc5128939145e16e40058a7f13e5084e5138a2b0d0e00cc51288cf04a21edc1ce815707262df413582870bfe1c94147812b10e213ac22684490b1d06be49c8033145e289c51288cf117a28ac12886871c82265c10e86cb145a02443838a8317f22a3c4f986010bfe155c18e40ef944e28ac62a8c88819700cc49c81af01de0af418a89c90806084c6328a05047e25ec1b58c0d02da032c184854304522dd43cf824d1ed6115211fc033144a08fc2ff8601140a0c544e48213145a100c6328997127228bc46789370497380c0f6812b01920a44749423f945a28143cf8368842724e401983151392100c7b641d78eca2c2c2438b230d8a1a4410841d58b7e2bf20d7c0070f562722019c033035b277c5168a8306f905b61b5833a806700cc516416b8dce1dc434681b1185e30dc6688189060d053e09c825480b7016c39340a1896607ea019c28914620284743803281430edc3db874106f900ce0a780330752272445e816b0e621c9c394816d0f720e741ca805b850209ec050801109e220dc02d416d919e1d1c32a81fa82d724e451784150caa1edc3da816d0eca1dac3b68a29035a143450281d5136202a4042884d035e0b9c0b58790835f24e40d78a2e83ab24e4517802d132e06be3cf86f70272289a0d6c655119e09520b6c939145e233c3e087c302da04dc0d7887701062e3c0d6416d927228bc286816c829f28ac1258e87105e0edc0a741af831204ac09b815b109209a42978c030175053e5158939145e1954467831917062814193814f126d0346123819480ab148c14a4033822628b402a8549127228bc1448a31078e195457783a913921f0c6e787c5162e0fb415183190eda26c42b1853b0ac20bf42258c2d13e6246c195815d0066163437a85b30d3216243cc84bb03aa075c34b405580aa0a2451881af1459015649c8a2f051228c41e38655119e108c2138a2d15de0ea44e487c31b9e1f1458b83ed06321db44d882fd089630b4195815d032a00cc06e81ff15ca2f8c07485890f32075411f8697042610fc11a8055018e0c6c50281e109ae03420d7c939145e0f1c32a83a913921f0c3e283ed0eda185c4d882fd089630b40198be3037e19fc15686810bae06ba151c3ef05450ab63e286170cfe1844502424b851228c20f7ccd305ad06362ab874106522ec416082e682c71a140d881a282270d0c49c8a2f06b20d741a5835f132e25ec50282ad127228944d889df145e044c2578a2d023e1c1c3868a29144e06343a08bed1d2607bc0b1411f8bb2007408f820d836a0e1a089c9b113be083451289b113be001c4e48a2d0fee28541f68939145e27cc37286b9183e0e3422b824b02262ccc568801116ea32e43e742ad940a24e4517835f12f60d2c4d8835d132e0d644ef8343055a285400389c907da319c5148a2d0dbe0d144f98487064a28c4585876516a61f0c59186c50c4a1a441648210868b24e4517835913be0d2c4d8834306ba265c1af897b140a001c4e483ed18ce28a451686df00b2063451387410d420c1618887b6855b175c15642db87363722106ca29005a083210ac2c90d89083600389c8839b1d045c18b8919121a1c3b185110256206443885070e4a073413641d984ee09520dbc50d04a906ce1d78685127228bc36f86a1127228bc3428a25076a0edc36f88cf16e606cc5d881628367390417b8ad502c5064e3c58da105ed0636342893682db1e24502816b8f3e02420b0c1f50e022aea0a8c19b031905161d08d43060d007e1d0801e82831a1459b82cb042104be1d98f3280c71d2403187b6825b0d946994129869e0f4c32d8ae8813b02745264125810a2132009c5ff002501f62b8807c821b3e0409240f1836e03dc09740ef96fe0b62062c145072902366b782908103005c0ca40738436135a033c55900c221e201acb19086d00ae41e8194803b0354015400b8f46297c01a85af01de00d42d78a39003a08d467987a314be16ac0f680670e822fe45e286a70bfa031c0054067806a16bc51c801d046a07b46798795199d007601a85af0f46297c3cf8a3314721ba400e8a3711a6072a015c3750419007603980350b5e16ac53387a314be2664040892b009e019c2c080d500ea023400e8a350e0e139c2918517188a034a00ec04f0f4600740b6843c803b1ae400e87a3095a05b4015408d8b02035403a80d109ea115424883db1449019e03980350b5e16ac53387a314be2664040892b08d6118403a80d5011a019c02780c501e204a2062c0c501e305ac069c007139503161bd82451ab204341ba817503320d541df406781aa05443cf8a33009e234c08780ad00ce00e451a868501a626cc17e80c51d4e03c4122817506ea0e744f087990ade0852078c1bb13c2) (ReplayFast.packedGroup 6 0x2764051847d090e2d544ee40a386be25cc6718353001e028c1b089dc81470d0c00783530696338c196835f0076279400489d9016e0ae44f486df01462b5c5f08617030e210c0eb89ec816f27a436f897305b627742d980a315ae2f8406e8011016e188c13140b7830e25cc05b87f1009213040768b230d8a1a440ff8211193e0b243e189ec81bb03740c3852d016e1fc402484c101da2d5c36240ed8c2e1d943c089ed0f562fea05bc0dd1016056c0768769060602dc36281ff05860b2419f838b0f86270420189ec81471e4c35f81650eca27b2004c35f12e6338c1a9803b001e0d0c051800901e20b6c4ee40f18bba013c0788011074627944f486df13b6059423789ed13c6350459c43a38b06158c26f84910a8232c44ed82ed86f60da2051c353001e0d7c4b985dd0686338c02780f1007611f41d184df1bf2158c00880a305d90e8e01d89e513b611bc4f1845713d224cc3a089e885db3b444f640bb81760bb2000c30100010cd61f6833480b7029402d40038e6a000a037c06f0e5900662fc8018874317d400c439f89f200621c8c60b00310e362f680188287050c00c4149829200621c4c62f00310e1e3158018870b18a400c437f8c1200621bec60700310dee302801886ef13f400c436f8c7600621b2c4ff0031008627b801880030004010435786960e8a102c3e3040901de2ec807680f710ac03d433586d60cd2101c5d9040504b637d812c83ab0d940ea433d8df6130a112c7d5044908b6386822c86730fd4562416d84e205b200ec5d9003902e604980b8851b174c14641f78e1a07da19bc5c710750be632b8b2a85c30e44136410982120c220e9c1d303990b4e45f810085972d7c0ef42bb9d8206ba152caf1031d0a86748811283bb331c080419d83ba0c52066c4631bf1028e1a98ce3043e0d0c60d400986a6338c1af8973043e013c01d834306720b4c004826680770d7c4b98ce306a60d0c06689d906860d4c671835f12e60cdc1a1835319c60594791803b1a7a0b843e1403b86860d7c4b982a5095e0594111803b138222a458086d31522378424f8ac116e900ee1c180a318cd003e671835306860d641af89e112e6003c4f280cd13b216e4152803b054a27741118b0101ba2d742ca40cd809e0a82021cbf3029618042ff8e87002e05fc0f8400f86b2067400782bb13b9003e1b7835913c2010c4ec86e51b7e003c00c877701990aee1ac835f12e60d5c671400f86de0d644f0804313b21b941af83530642121c59d8b9900321e4c2b8800f05963c8c11580ae833b0d6402186b906be25cc671835306860aec2a284ab05f222a45ee819d06790aee1b7835913c2010c4ec85b906be001c4e081651e46007c66885fd13be279c77182ba86df0d641af897306a6185c01d8d1313b50da62f8801886af0d4c1ab833c8013002400c404399c60d4c1ac835f12e6010c01d826316a627a217cc00713810a8638382f8833b06742a282a086af338c1a9821f01f616a4199c35700310be6111833305560be463343619b920e6c10f833d81f60dbc19e413f8dbe1b02020c041027d0d1e0208346826b010409a419f8082067a018c04100610536020814c81fb010407e420b8082082a0a3c041028d05a6020816886ab01043844009808200221a9c0411cb50d460208e44869f010478a434580823a8219dc04114b90cb60208dc0863b010462d4319808224aa18ac04113450c260208a3a85b301044f542bd8082178a156c04114a50a2e020837e84db01044de423f8082295a11bc0410fb1084e02087a083bf01044ff41cd808228820e1c0410bcd06f60208986835f010452241ad80821c5a0c9c04114c5063e0208a10821b0434364405b80b61ca20bdc23702f500d601a843a805700ac136418d82260596007801881b3036400c411b9dc63bda089cd5714b5006600c81ac820f096c1818e1e81df055c6c2812a819731e4472409b879a196c68d4091892e0042040c28b08b9018e18181ce8067018c30f81948033006400389c9038600cc516406b8c420d4c3e04033806628946da8165145200cc0358cdf144a28c43108939145e3a1c7308c69000e27244678137032a091c4d8802d1096265c4bd824b06f901ae49c8033145e044c0b28a29003208fc7438a2518d228c400389c9119e1f0400b806b0bb605fc4d88d850cd6052c502802d02761e143c389970fea2b943cf8d07144e092c025406b806605945148019047e28c400b8e87144a31a4467806b03be04dc2ff866480d700cc5128a311cc2020200cc3610031018e05f87c08033001c4e48a27003228b43a087b7073a06f200cc617127200cc517801900d628c4327852d00c6289c0488165145224e40198a2f144a233c3e287c1059a001c70182a718d227240a98137112e06542ed89b1005a212c4cb897b0d5e092c3bd4063806601ac3278165145214b404b8a310c2e24e40898a2f144a233c5b38f67031e27cc51681ff0daa1c040a58bf30f8a1f044cb815902fa17fc166806306a101ae0b28a290032185c49c8033022628bc20a8a25119e032c16c89b105fa01ac34c86731af2265c4f985b90df607a42a88a2d17e6155c0a58601013604ec196886118e901ae0038a2700320b641fd82b9127200cc5178415144a233c4e48a2d01221d0408d8899145603bc035873b03261d840e640198c2e)) (q (ReplayFast.packedGroup 6 0x23c10c872706ee00841198b850202016c151810484672cac2fe86010bfe0e8409b805b0e92082a116c23f03be0c242ab8b2b18d219a42ff822d1d0e04da116c23f04220c2210cc76d06e1084612385db06e21f020dec30918d206f20e0c79f08e506f6184823f021e10540de86210c3e091c0f141bd861208fc0878415048e176c3e0876b03c505d6336866b0bfa0d6a0b7c7b5070a17f42d083690cf6128c62540cd837e17740664077929e066c0cc828d00ea01dc03d8e9482670e6c0e0405d80ba024a05ec3e307ca07c2049c01b1de606f202ec05d02ca03b40458353012617140c740938eaa0d4404980bd0022001c08080e98546226205ec09709460ccc2d04093812603e4161405d81160594150801b01da0aec02e81cd047e1cc462e8247060a08fc585814d0e621a9c0ef873108b6380c0ad8b2b02de04aa02ec165068e022c0768353068602f402e8350817b0d1c00d80ed0576022c184804f095e0bf4595873106a21c1c66d81cd017a1e6470187b7054e31a42b780610622219c22e86a4817b073418482fd16560d0c3c986890d16380c3da87b7054e31a40c7813b0bfa0c4c2ec81cf03220e8407481330179017666d804f037e1774100894f1d52066c0ba805d1d2a371a0bac7070cfa19ec03d85651d2a1d6a067c143056e05d40678365003105862ab81170f221db45fc86010bfe0bdc14c87b6819b013c122837302c2365424a80cc83fb001c108810083a703e40e3c5cf06e506e61bb8368834f17f4115408b8696006e045801a830709b43e385570b7222dc0be8c691d0e1f0c310876d049a07c20bec26d0b7222dc021827482e30d540a5c37701ab0e1c1b440b5873a2ffc3dc85fd01b901062e582b48037006c165826d1de60d4c1a182bb0dde035434981650542052c0df8041078e10cc16e87411c0602d43df878a816b1d0413686ef116e1e442a98c97002e0c4c188830b076e09bc350812b030606143c980bd052101060b282a10f8a185c136869305761d040b28f4902960a8406a8ef306a6373c020817102ee18940e98bc90b9602d44d385a10b4603d425182a3199505c6136869302ca0a8400d82cb0576380c45b8347046a0d4c20a87c30eda2c5c0ad8847032a1d0437780bb0f22154c09b816f876e1eda0a5c26d0d26059415080d500360b2c15d86ef06be22dc1a3823506a60d0c4d9814b0f8a1d041538e0318d218840fe812a82970f1c2ab85b90dde10540a88bf3029606840ac817d08660b743c8878f0e8a1d0c3b6828e82a3188430f87bf0f1e0a6c5c78131824a02ea06ec02106d1035615d839d06a62e8c02080070f721edc4d385fd0e622ffc0108ef9003102562eb82a4803705941368ef3068e006c66d869306a602540da81bb136e0a843b28f490dbe3bcc2e78347009e0d4c1a1870d045a37e421e847d00220bcc56d8266803709b4779801b050a0d4c04a81b50d260594150834716a60b1204ac16502a209b4779801b068e336c14281d300160d4c04a847d135a16542ec81c6812b09b4779834719b61c1c00d804f06860a942ec894f012a147a055c3770e4d022e3cf89ac807b001c4d3401b868e013c1368353068606fc2ee801b026200f42b2808b137e1f5406e843705ea05bc5ff83c281171ef4045834706a60d0c2ee804f037e04c457180ab09b23d2438680cd04ca07d46ca40ab868e013c2ee834306a606fc136801b0aca04c426582ab00ea0354152408b868e0d4c1a1826d0036158c02785dd15c606fc055801101f2022c0dc836d0465022e1a3804f06a61774571826d0036158c1a181bf015600440a88707043a138c0458461054905467a480ed8f3e0a92055c04f0126088410c894f1e9202ac07a401b9de60d1c02783530bba2b8c0df834301da0a840a8801b0126088410c894f136e03d477780ab8926033200dc04f0bba2b8c0df801b03360e6c4a7401b8bba013c0df81310036069c0b881b904663d243cf80aa837317740df804f19b6087424a808b129d05462ee804f037e2b8c0dc89b70e0e336c155894f06aa0542076cef306a603b41918b2e8373177402781bf02620ea417a8eef0e1a0f64272826509ce01d40fa844f019d00f62ee8343068e013c1a981bf15c606644a78cdb136e06e401e8acd09ca0e9c150403d868e0d4c1a18563002200f417982a105d20ea613383a78e1a3bba00dc5dd009e069c27284df02e215f4386801b157106e61a3804f0bba0d0c1a981bf15c606644a78cdb136e124c24b80f5002200f40dc82a103ea3bba162c039136d0a4e257875f0f862f1c30b818914fe372c34387330d3e0de455f8cd308860b1414943a58dc61b7c18a419d86ba06721bfc37f06be26244c0898519da25f21d1c2ad047e067c5e3438b94a20ea44e8437f839a0d7c4bc425f84be2962006cc0500190d8606c83a086b7185c1b4435586fa0dfc03a400d801a00421a4c14907120e8219fc3e302b506f61a481bc866f001c080432d828601d2161c3330b4500ae162802a82f305e40d782638f3e063a115c4e906d106ae1f68393069a3b1c21a8a8b035508460a483948387070c2d0418786b606f20bcc69906a903c60bc89a10df627f2076c3470faa0fec17980dd8686390c77940b7800e0b4a051c78b0a1e1e3a01dc3370021003e312822b167500261af8973007627941a9800f0012) (q (ReplayFast.packedGroup 6 0x33205ec01d13d20ebc109837b000e1edc72689d30e6200ca052c0ab02e500e61a48038811b001c4e9406b80d6290a03dc007139901ae00e8213026a238c73389a113d207b41d78a810f721cc462a874d0e9617f416a8e510216383c18b823d03f604ec0da85ab0d46018c16788cd143d013e3da88ed1502380c3db814f131d00ce05580771ca2029406a8360803b290c027801d147201ac03d88e30d72001c70182a718d21ed44e981370bfa00b44dd85db06ae00cc14f8a51078e06d41408e5e80f71cc462a8007018a274a035ca3911c61054079800b143e2ecc00381571c060a9c4e987c5002e04ac01689bb18ba02f40ad853718bd0076109865506f6238c00e8179070a049c2e080db029a128400381cb13a6294415188bd06c10076471821306f6195450f80071c06274c01681c713761ed43db82fd1caa02a412a85050a12144403586d5029a00744c28aa5078e01ec52880c50d061d6a03dc687157a1a94392877303ce00aa035ce030caa238c00389d3038e1ed43db82550a0a0e7435c81cb14a20a7c06283c71e821d6c665807b055203641b2872e809f290c20a86b9009e04d44718e67134228e40f686af1c060204634823d14a204ac0a9813b11222134430806b048603143988d2918d612e404640f78bbe31aa075cf370369023602381f081030a9c09c899880bb1bbc3db87b502be380c12a812b0276186c6cf806300ba1a84046831a80bb2ecc58782cd03ce0bfc075827904dd009600587b70f6a057c70180250de222cc4ca899900ba0a9c0958c6d01021a943c98689179d02060f3869b061a0bfc3cc402580161edc3da815f1c060094040899503da04e40aa8c6a81031edc3da815f1c0601743538d290d3e079c18689990f261a241538b0f176609e40e882cd04dd01760af851104aa04ec30d8861119a0202027c655026a238c73389a103da072c701813914a212cc06281fb16d900761098375003a0804027805d03f203dc101801083a7262406383de838f1cc40628c548383057c3508277053a07ea0d2c23b04d5020e0418b8f00cd050600d804d033904764be884b139503ee07d851305b5012636c8ec30362380c243802f0ade15c459b8797001e068c0ad82c7023a19dc3f8835f009100062db800105fd02be2b7857100c204ac43381a508ba3c2a017c6d91d8606c470187991bb209e417e830304b6068c2c98141015e07b41ae802e837b0e142d1411f9bc60ab201dc5c7007503460798044801b09c4006406f81a20ddc03740918e0e047a020c0fb037a01042898090837b173c53541b98aae05420dac3330199030e4cc899f0ebe0de45ce87331cc2045c06140cd837203320cdc9850b7a28e201dc3bd00750666164812c80530ce44d04027978e0de430b822a804b00a401280271921064636a8b31026906365ce850706f1062e10b89ce82f3171c24d80da827f2f741ff82da821b047409f40ed8312094206dc3850b41028e20e8c250835019e051806681ab0e24008406780ce1e3a066c01102920e82031c30100c5022e27d808a813b0d94045400986b20022049c39f01a9022e230824e80f7006441c839680ef0d94393401b8116006c0c64041836a074a00dc08b0082024c1a3835306861ef400d808f01da0d4466d81cd031e01745d9830880bb176400e8cdb0e0e013c0df80770401006e076805d0bfa006c30b808b0f7a024c1a3804106a60d4466d819f040235641d0405d811608fc02e8bf90575017600d804101160174049834706a60d0c03d8cdb019a067a03dc79f03ee08fc3de8343013a1d945c281010f860f1c0b88237033e01ec0dd807500421c9a03dc4370776036a00dc08b047e01041a3801b19b62d4c04e401b81161ef404983470082013c1a98343021a06fc2ee8201129e06640cd81790bfa382c00d83510e0e01ec0fe401b8082024c045823f00ba006c1a383530686033404e8d1f045905e6049810d068e0d0c1a9808b047e01743da8741048a06ba086c08b047e1ef404983470082013c02e835306860a942ec879f05760d443a0870703f206443da85fd01560e840c5801081b7173c02784cd038d034613d8ebf05460e34387409580420062020c165011608fc02e8093068e0d4c15080d1012a023c3b2809d00820aec11f8741018a082a020c7010e4e070435b81f516ee010408640958542022c0ef823f00ba006c1a381bd012a1b54370814d013a1f0c1ee8101160617f43cf836908e61adc0fa80db06c102560de80d1011608fc13082a10bfa024c1a981bf0116017400d834706861f045428617020205e42a480950cf505e63c4817102f10986150808b047e006c15d87410f121d040ef8b2b0aa63a1c3db83b7026e093612387c104d21f0a0dec08b01260d4c068823f00ba0d1c1a181bc843b07d410e8260848b2e14116c171020101062e5839b0082374a0decb8502021ed40bc8741035e05c60df8171054606f41dc8e94837b06fc1aa872700422ffc067807482e30ddc0378170820b020c31340d18542022c11f801b01260d4c18481bd045a188430f80d106a6017404582a10612006c04981bd045a041411f81df0aae2cac12286010bfe04dc0c787490f121e7c0a6424581160c2411f8b2b0f6a1d1c3a4823398d204da062ce51014a1c9c1bb836500420a8c0088bff018904163108617047e) (ReplayFast.packedGroup 6 0x185c0148a330072278c03c8a810bfa1d1c17681fb019a0e841b2812f05aa036417281e1017100e651f8a430326291c703802914661f0430b800314822bbc1e38007139a00be1bd82ed019a0084338402995de1f040c48e8711ae01945d98c691a5a3cf4007c13b171e0b2443681a480030594000801d0062064c0608af3001e292c15380071c0631a43a08bf91cc238dc3db85fd073a009c5248029036a37cc0e2800b002e017401c8793015d00a604b82b9050219bc1c080a9136d003e00e819300022bcc06080310d0a06c40078ed1180e380c63481a2801f000400e803103262cd434281b115e6030408880071c0631a42588e3702c602a47a48029038a002c017800f015d00a60c986211dee1f14579884b12fe066c1cc82f11a8a17f402380290369012e3da85fd01d501262dc804a807309e42924025882a0c840a285fd012a2322000c1650caa00741098025046a064c579804d0072296402480011da100e63428e030e822fe40ec87b68003013432a819315e6072c0038e37096229441bd804f0326001c71b865515e6072c2588a510d0a076c00083b7101219dc3dc87b71e921e5c16a8731005e07842d5827f0b6601cc0df82ef071e01dc5ba4001896204443428e0302c604ac09d803900021e642cb848900c5013632a819315e6072c0038e371c0608d45258a4f14922a0c3a08bf91da21edc0af81fb03820c9c28287910176246c423836506ee0a4415188bd0159012636c8b3502221a146d6804902fe0f5c2ea81eb0145012636c868503622cd40b180850766213404387b88057170419c806a804b00740128a4f134a07b45888a58804b00747018b1515e6195402484b1022226840f680251da202845b440258426007432a8b15004a2bcc02484b11342001c71b804d0056076a027c385036a0da414083ef00421b1a026c1ed022212c40038e371c062bcc32a837b009a16ac2598038809b07b461484570d0a39043988581018e2bec18f8f49073a016c64740499c06292c4ce8bf903da04e405040398d0a0124057802e80570dec0754025803a195462a8c49162a390445981cb133d00760b286b9042600740128a4715061ba43a08bf913da001c74387b713ae0edc015850d0a2204e413b83290f221a9c4d28795058205ec01682e7137e211c1958b9f106a06141f4402b800e275c74388eb0dd200c432a81cb17f217f454189ed0e821ae4095802b134a00b44df82fd00720d8c3c5403982a6225c3f282f719ee1df2015c8eb03da34a472084570f2a0a445e280c903a5009600e8213004a08d40158039009a235c519804f0daa051c5948081001628645d9877f02ae06443da8e8705c217fc09b8210809f28cc46b80071d0e31a44e68e61013a27dc2ab81c9014e1ed45408bb10bfe0bda026c01d004a00ac11a8a830dd21d045fc8007055e3a1c3db83b7009a013c153816102a604dc4e189d9109a00b405d89ab0f221964108404f9d0e1d043748a83046a18644f08327005a0ca43c889b30eda1dac05d80a9024901363a087b7076e3a1c3748a83046a12bc3838cdb001601341538153027604dc095884d10c202ec63587910f16079c32c82190f8a08445988185135e0bfc2c8404d8e8207041938a170f260ca43c88b0b04f21db4098403998aa00e451986ed022e2ecc4fb8cdb143100e662a823515061ba45fc80890bfe180400382af1d0e39840a98061026e213443980bb031a1e444f386590422026a015c025003a0134015814700f6084c1bd80388057013446b802b04260dec32a8025046a00740038e87139a0d2405287310f6a2a043db89e3076e00b419389b51f1e1e240278790809b00ac32a8025046a007454186e90e822fe41578e870f6e07041db8255064e141428883290f221a9c3b6876b05ba02ec0f0891b108e0d941bb815b052205dc05480ad00223d741138eed07ea035a015c213003a009432a808911ae1bb405e814702f228645208c5506f62f1c6e78b0b0c2e1894026838306d213a438f87230d2a3a1c015404d809a014a05ecc550f6a1e242868e8704aa3932044cc55046a2a0c3748bf9000e0abc7438e4d038209540e587950a1a279c19487910136013e3b6876b0176112c0924025803a084c0b482171d0e013c0448025133628cc4e68c691cc202744fb855705be029c3da85ff017a3cf2053c7310e8e029a04eca33013a020400b87c51dc60f1c06c8395073a1ee43db85ff0e62029e79e81770149020630b8a7f1b950096044804f003a05a4743821715061d045fc808111da1edc2fe8255076e04ec09b8861004a03dc2dc8161022e092c10c86210085009604086b9095e31ac01281ed12a606d479b898e8113013c00e81691d0e084c62a808908260abc63485ff0276018443088730186290414980a6818739846348e87018606340f6823d18d6249405ec5570b721884600404f8426007432a837b017a19547438217009e235c4e68349014a1cc454087b50f6e278c12a850501a9013e32a81691d0e085c3a08bf911da013c3db82550a0a04e44c680c501ab246c3ad837705461a0a05ec1691d0e31547268413055e0edc12a83270a221e247b986ec8137274401689b880d70e6c2d0401d94b201ac00e88e313d20ebc05e8a390f7217f404d81290f6e0a5c4e989bb0e6231541e38223015639441a081b50462)))) (q (q (ReplayFast.packedGroup 6 0xfb4010c8990075007e0308a4b001e105401e801b06960d7c4c2801f00b201c400389d302ca212c52c8a1f1ab601cc0148a50803f00f41af89850036238c525800f0caa084c0c98a430bae072c0038a5113a60c941f68a59004208340178617003d00f6003809713a500a61ba81bf02e21d4c46283550776033a010c9d3082a0c8442583ed008a287c30b862300e600bc528401f86f63bdc0a5822e801f007c20a80211de600a400788d3146a28e408489b313322ebc4be82fd000e07a47588677065e038c06f80e51566336434781cf02761d1c3da850d1805003e014801f004210540b2803d1de600c400280a3001e0e943b28b5315de0be417e86210c3e0f8c33b81951d0e34b409b403d9de6292c47189bb134226140cd82fd03d200f40b28030807b082419780df01c63ac437382b307c60a0c0ad82eb007e36a4077402982ca00c411a801f00423bcc20a802906320be401e8d23146a28e408489b312fa285c66c82fd01ce091c741832f190a1aec083403d9de60c6400382f918d200f47438e61010a26dc4c08df3048e176c04f85ff0cdd00f618c82f9149626ec4c280f3143e019417e80e70bb62f34564807d065d00a60188235003e008477984150b0600a44698d23146a28e408489b30f822bbc17e818907c619dc74380410e8e07ba014c021082a00f401440858dbe1d9457780851a5a0f8c020403d803e00847798096805300c411a82f9007a001c4e789d30dbe1d940d98c691d0e34b4020402182ca00c4190801f082a00a40ce800500c2027418c8e8718f6008c0108d23146a04244cc897d142e1f043118b6b0c4a06a41838677014d008600f819d082a0c84000800f0316286c6f98020801f1d945d9800e813b00a40308237006202746918331146a1f040018617146e02d401b40a7971e0b240968082813b160c0148061003e0674000800500620c8420a800f012b1e7c505400f833a0e943b28aef0f82188430f809d1d0e31a46968023001e0c1a030c19d00932b2c00040298062007c024837f06be26144bf898112fa22bc01482d105a5012611a80310642007c20a804900c20c640038e8718f6008c0538d23146a042450b87c1012a188c31284af060e0b2404186c10f2a19da053c01f0632008c63d8e87082a001c190800118d2021450d8df3139e00865d98ef700423202042ce610dbe1d945a98d2d176618840dc8137060e21ac164826a80c300c4000801f00c2001c01489ca80c30124000801f00c2001c01489ce80c3000411a84150dbe000c3b28aef0f820f1c0038029037238e41c589c306ca0212024c001003e001c4e9802901e61f043cf8c8080530fb40148e3906de0e7c24e808519fe070a00fc01f021e10540308165000a00c402488d31a4628d451c8109136626645d787c115de017c0c480a187c60acc16b4049868e0124051876517660282051c9b7133a0bf4102867703d2176c7308db50cdd02861d2876515de1f04310861f18d23a1c696809d05f2003c0f8409d8c3e18843b285b90cba07240a8815d060e0824436826a80930d1c52588e31376268437382fd04123ac40f4867707ca0f8c159815d03c6065417587f5026e090402480ca80c3059400f819d0062007c0028321021e105403088d31a4628d451c8109023a26643e08aef142e1894311830705be081c4b38e8716d61b1425a81a90cee020a030c031013a212c005801f021e105463480a1141e3a1c0308a0a8143212c0058c69021e1054000801f01463a1c0308df30141018673083a50eca2d4c5d98d2d0c42232c4ca81f100c20b7c103886f0aae09aa051c00101e602860108ef6813b00c400f8f2b057e1d945778bb3078e342c75b4041826e0bdc126878e803f007c02080ff003e006c04dc79f0001025e01280008083006c000879f00ed007e0b2813d003e00963cf80fe803f00c408784150426030402080071c6e212c0ed8c7b0c363bdc08d8017003e00942fe814901b20d941d5845506d215141074041801616e402082ee812b31ec3e08df3031203cc4f881b9142e075c02ac487042900861f688a504f6023c3a8839108e2008402a852a811f0cb4464408986ba061a02dc05b109d021e00389ce810b124c42f408188da118c5ff88c9176a050c7a880d880f71ed40d3871e80f3264c0b58a0c80eb2ffc03a8273070101de00389c4807303fc09e401398d22c34009803880e730dc66880ed175500ae01583ed0052127471c406b8692087c10d80110f4e024c06c406386f60d240a580e9002101761bd814b050d013600081af009a0b64541823e80b7380c1538232809f31fc3e2829504d90136000804d039a044c18481af042608fc19b804f022a0ab2027c1cd033e044c184823f0e821ed42fe87b7073a380c59582a718d204dc1c1841504221f1400b8b0b1dc609b41e38307191e05dc44c80d9019a00441d58cb8809b00041a8804d0daa2ca40a6404d800206bc11f8213009e0c5408f823f0e8201340258100806f0fb44258c8f07262aac01b8438809f06bc1848351009a040411f87410226013c156808f178e185c53f8b9303bd013e3a0804f0f6a014e2fe81b4809f08841f782811cb90136737823e807304ac2ed80bf0f821f0c30f833e80530bec19c8f2c80030594000801d147e290c00389cd1d0e064c46b8213148e381c00187c11482) (ReplayFast.packedGroup 6 0x740018655140600944c989ef000a0edc33b84b30f7225dc1878020800b008c4bb8b0b008e0054002813700310096743834f00461bfc040802b004a1bdc4c94025895e0094014402b876e01b42594029961600a43b6808280530fb41908415060e06546e78137141a14140628683011d00960bb8c34804305640ea4019843206543e18b8f0331001631280048023000400e80111641005e0008b210039004e000879f003900460088013000606fc01e8001003a002c3cf8e8716e226b417e80a9048e003c5018b0b032a264c37b8677026e14143a38bff0f6a17f428687890ffe031406788c4802700f410b800100060034034400f8ede0072006c36b037e2ccc0b68335069a2ffc114837d01262dd2005c00b0686006c0ce80010006060410981270019002e0008003003a003c3cf8179001600445098e8705f200e407889ad0152091c40480fd12ee264c4f78047002604dc00ac7470aa61ed4288833c802708640ca8dc30f81003e00180010016004c00389d7001e26fa009c00b0006000400e85cb01b612840de80f5094604cc00981bf0f3e03e410b8015001e3ab200ac0db094605e44d38f5d02de1ad40528eb880270dd438082f30439003e2e580db037a128425180f901ea04cc151827d1eba0e4c0f081e4801700447438001003a0604001817900161e7c07e8023002219545098ead13260fb40108a0d0ffe1cd45c1882f036e300a005c181079100166a287c480070594001801b0002067401680b701a60004001801b033a00b41af8141000a00c420a8015000e003a001c0050002007400980170006002c011801d0f3e00940184017800200740018013000200c4002801d0016001c0c080510642008c20a801901e200a47438e6100561e7c017801f002e07242ab89f0805f01fc310825313dd00ae4ba89790c36010a014c98513fa26840798a1f008e1f1400b85551a8a0c1a00cc79f0dfe01dc15e80811b1a139c21e88dd0a420da400c8197041d004e000801d0062004c0018b71003a1e7c012ca0f005626b2009c0070002007411b836b0026272c599834d02da08a45ba849f073e115423386b317fe02ac0d54013800200c411b8005003a00f4009810f000e105400a8025001f22ec0074025800a002c00a836b0002007411b83ed16660d340b68c05045200d45ba81a1073e05d43cf8c86802b0344507401386d61e7c37f807707da2ccc0b68c0504b22dd401a8463024604840f98d8c801f002c79280431385001600a819d001e000400e80150062009418e80f1004600140098003005200ae12380a9003d00a67308e8712de262c01489aa8027003c00a80050516009418e80230002007434c823700621ae451c8e671376268463482fd1caa02a400981e9053e29441e3804b0e62015c72880cb034200d2002c0490056005400289cb046e00dc1ce87b9105e1edc2fe8a370e6239440da402b801e009418e8049004600540788001003a001411b8031005600dc3cf839d17fe09243dc87511ca2014a015ce611d0e25c44c689c30053155c16f801f0c42094a012c0011af20072007c015000a00c40878001003a10540148b711af203c400780251366262c4d5855702fa060c16f8189003d003e51c89bb001e268463482fd03d2176c72a81f10bfe032c6a181e28053043c000841510960474795898d11761bdc6a589c303ba155c02182df0c42007a00ac001002a006c01682b1016d00560188001003a06045b88011002a00960548024803f3a1c634801e804b091c74388090006007e73081951b6a04da00ac0070002060401289a680230004565801c801f026451c40038f3e281a000c003002a000c0078001003606741af898101f6286c190801f0022016403889f9000e273c1f688db005200ac5248ddd0e36388c39b882f0c4a2e3c13740118006003c000801b033a0d0c1098193147e00bc1bd801111b619540e58a48805f021c001c00106be067400d800f02ca00bc0018989027e00ec0148059067500ee0078001003600bc0ce83ed0686084c1bd803b00d60d32001c001003600bc0ce801f0686000c2588025001e084c520803b86f600464548010805f059405881650002007c36f801b001e1d94017803b007e2d4c3128623033a0c8420a8007016e01643e189c300aa0c1a01fc007138d00ee0038c3c805f006c00783851b9202da010c03b06aa0df40b3806e80030004010809480573b3444c88a5002209ec1aa402182ca00845908000804300f400f8021027a0004007876515de00ac17e8add0f3e264c02f8a0280570e0c32a84150f3e264c46387650f82062436f802b0cee280c3ca83031ab62dac086402b8eca1f040c48e87005604dc50187471ab6095c183402b8eca1f040c48853007e0f9c1648f11010500860108095000100860078385027a05940108001003e00f402089a5137e00ac17e8eb1078e00bc50940418dbe160c32a876515de1f043cf818914f202844d6403d812e04f2015c16504be3a5c52a868d00f500860008095001e007c09e802b000205943cf8021142500ee1c283a1028606d406e814b00e9008636f884b07da10543b28aef0f82264c010884b06420e0c20a8079007600f201fc18910a6221408283e6807b06244bb89ef008e259c6e1830680430e0c07e802100f100ae01580fe80230d240a580108077)) (q (ReplayFast.packedGroup 4 0x84c001801b000e002c1a18001037e003c1a2833502da0d345998bff04522dd423284ed11d1003e00080070006001400d400b82ca003c001801b000e00041848343047e044c11b800b039a001418a834501120fb40b68c05006a06ec08a82ad118a02aa005c001001e001c001801b03020c540058088801f059400080030036001c089800f033e00440448315005a013c08040118002003c08981af0006006c00383090686105408780110746004c0d683450d920fb4599816d117a127c5ba401386422cac11a805b06cd004600081af0426000c00d8007068608fc0488315068a378c1a68b3302da0ab4114808b16e9003e00080070006006c007808905120c52007c0070006006c00082b10017212c1a2400782ca002a001c165000600041314003800208fc1098003022606bc003810106f6018c01382ac801700040c780010f3e0d42001c0010006063a002c02d066d000e3cf804c80030594002801b000600040ce802d0302084c046805d000e39344e689d106220382002c0170002000c32a800b007a0044007801d082a004c1a78a0f1d0e00545018019132627bc0028809135900665858e87069e008c25786ff135a0bf4054824702b6209c4bb8993197e172412e8a9f0dee07fc0598869023208e40334015941e3a1c1a782170002) (q (ReplayFast.packedGroup 2 0x240028a0f1ea60ebc3dc8a810e622d442fe83b10206007c5068033140d001600089db00070004004809a80030004001801b0016001c00282e3062a08940444005800e000c00d8001000a00340448181062900360028001000e002c001801b030200341a240058002001c001801b001e02240028314801f) (ReplayFast.packedGroup 1 0x6098c001823f00020b6454181ae8007000c0b28005075e1ee42fe8a810e6204f4003803100663a5a003c13d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313024 : (runProg 6 (evenMask 217) (s2313024,get4 s2313024 0) p2313024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h45 h58 h59 h61 h62 h64 h119 h120 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z900,Z4112,Z900,Z900⟩,Z1572,(R u62 Z2345 62)⟩,⟨⟨(R u7 Z296 7),Z3743,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1045,Z1749,Z2486⟩,⟨⟨Z516,Z3951,Z516,Z516⟩,(R u57 (R u26 Z1225 26) 57),(R Z1900 u69 69),Z2677⟩,⟨⟨(R u7 Z697 7),Z4026,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1427 u90 90),(R Z2165 u105 105),Z2862⟩⟩,⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨Z931,Z4129,Z931,Z931⟩,Z1619,Z2392⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3895,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1077 6),Z1786,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z558,Z3967,Z558,Z558⟩,Z1322,(R u70 Z1946 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z739,(R Z4044 u120 120),Z739,Z739⟩,(R u62 Z1485 62),(R (R Z2217 u105 105) u123 123),(R (R u122 (R Z2998 u90 90) 122) u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z976 u148 148),Z4148,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨(R u65 Z399 65),Z3914,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1120 7),(R Z1824 u164 164),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z613,Z3990,Z613,Z613⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1997 71),(R u62 Z2764 62)⟩,⟨⟨Z786,Z4077,Z786,Z786⟩,(R (R Z1530 u90 90) u126 126),Z2250,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3635,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z999,Z1721,Z2446⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,Z1176,Z1848,Z2653⟩,⟨⟨(R u70 Z661 70),(R Z4007 u120 120),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,Z2039,Z2809⟩,⟨⟨Z845,Z4094,Z845,Z845⟩,Z1550,Z2269,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,(R Z4116 u42 42),Z907,Z907⟩,Z1578,Z2359⟩,⟨⟨(R u71 Z302 71),Z3756,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1054 u69 69),Z1760,(R u57 Z2496 57)⟩,⟨⟨Z524,Z3955,Z524,Z524⟩,(R u57 Z1232 57),(R u6 Z1914 6),Z2687⟩,⟨⟨(R u7 Z706 7),Z4031,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1453 u61 61) u157 157),Z2183,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3470,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,(R Z4134 u45 45),Z939,Z939⟩,Z1624,Z2409⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3900,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1093 70),Z1796,(R u122 Z2578 122)⟩,⟨⟨Z575,(R Z3971 u120 120),Z575,Z575⟩,Z1339,(R u70 Z1951 70),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨Z752,Z4064,Z752,Z752⟩,(R u62 Z1490 62),(R (R Z2222 u105 105) u123 123),(R u122 Z3093 122)⟩⟩,⟨⟨⟨Z162,Z3546,Z162,Z162⟩,⟨Z980,Z4153,Z980,Z980⟩,(R u1 Z1653 1),Z2429⟩,⟨⟨(R u26 Z424 26),(R Z3918 u42 42),(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1127 7),Z1830,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z622,(R Z3994 u42 42),Z622,Z622⟩,(R u26 Z1378 26),Z2011,(R u62 Z2768 62)⟩,⟨⟨Z792,(R Z4081 u45 45),Z792,Z792⟩,Z1535,Z2255,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3642,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1003,Z1727,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z490,Z3934,Z490,Z490⟩,Z1186,Z1852,Z2658⟩,⟨⟨(R u70 Z670 70),Z4013,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,(R Z2061 u120 120),Z2813⟩,⟨⟨(R u26 Z856 26),(R Z4098 u120 120),(R u26 Z856 26),(R u26 Z856 26)⟩,Z1558,Z2304,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,(R Z4120 u42 42),Z919,Z919⟩,Z1585,Z2368⟩,⟨⟨(R u71 Z310 71),Z3818,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1063 6),Z1773,(R u57 Z2503 57)⟩,⟨⟨Z529,Z3959,Z529,Z529⟩,(R u26 Z1280 26),(R u6 Z1923 6),(R Z2694 u120 120)⟩,⟨⟨(R u71 Z721 71),Z4036,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R (R Z2193 u59 59) u171 171),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,(R Z4139 u45 45),Z949,Z949⟩,Z1633,Z2413⟩,⟨⟨(R u1 Z373 1),Z3904,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1100 70),Z1800,Z2583⟩,⟨⟨Z579,Z3977,Z579,Z579⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1968 7),Z2753⟩,⟨⟨Z763,(R Z4068 u45 45),Z763,Z763⟩,(R u62 Z1496 62),Z2230,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z188,Z3606,Z188,Z188⟩,⟨Z986,(R Z4158 u120 120),Z986,Z986⟩,(R u65 Z1673 65),Z2433⟩,⟨⟨Z451,(R Z3922 u45 45),Z451,Z451⟩,(R u71 Z1142 71),Z1837,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z633,Z3999,Z633,Z633⟩,Z1384,Z2022,Z2785⟩,⟨⟨(R u1 Z804 1),Z4085,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1540,Z2259,Z3296⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3661,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1028 u5 5),Z1736,Z2468⟩,⟨⟨Z501,Z3941,Z501,Z501⟩,Z1191,Z1881,Z2662⟩,⟨⟨(R u70 Z677 70),Z4018,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1410,(R u57 Z2080 57),Z2819⟩,⟨⟨Z868,Z4103,Z868,Z868⟩,Z1563,(R (R Z2323 u105 105) u125 125),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z4125,Z925,Z925⟩,(R (R Z1609 u64 64) u160 160),Z2387⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3825,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1071 6),Z1778,Z2541⟩,⟨⟨(R Z552 u140 140),Z3963,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u70 Z1938 70),Z2700⟩,⟨⟨(R u71 Z729 71),Z4040,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),Z2201,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,(R Z4143 u120 120),Z957,Z957⟩,Z1637,Z2418⟩,⟨⟨(R u1 Z383 1),Z3910,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,Z1814,Z2594⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3982,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1978 7),(R u62 Z2758 62)⟩,⟨⟨Z775,Z4072,Z775,Z775⟩,Z1509,Z2240,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3611,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z995,(R Z4164 u120 120),Z995,Z995⟩,Z1696,Z2437⟩,⟨⟨(R Z472 u90 90),Z3926,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u71 Z1153 71),Z1844,Z2649⟩,⟨⟨(R u6 Z648 6),Z4003,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u26 Z1388 26),Z2033,(R Z2804 u126 126)⟩,⟨⟨(R u65 Z821 65),Z4090,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1545,Z2264,(R (R Z3311 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3696,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1037,Z1744,Z2482⟩,⟨⟨Z507,Z3945,Z507,Z507⟩,(R Z1213 u120 120),Z1889,Z2666⟩,⟨⟨(R u7 Z688 7),Z4022,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,(R u122 Z2159 122),Z2824⟩,⟨⟨(R Z895 u90 90),Z4107,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1567,(R (R Z2327 u105 105) u125 125),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z902,(R Z4113 u42 42),Z902,Z902⟩,Z1573,(R (R Z2351 u42 42) u45 45)⟩,⟨⟨(R u7 Z297 7),Z3746,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1048,Z1751,Z2487⟩,⟨⟨Z519,Z3952,Z519,Z519⟩,(R u57 (R u26 Z1226 26) 57),(R Z1901 u69 69),Z2681⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2170,Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z4131,Z933,Z933⟩,Z1620,Z2399⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3896,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1086 70),Z1789,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z560,Z3968,Z560,Z560⟩,Z1328,(R u70 Z1947 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z746,Z4045,Z746,Z746⟩,(R u26 Z1486 26),(R (R Z2219 u105 105) u123 123),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z977 u148 148),(R Z4149 u120 120),(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨(R u65 Z405 65),Z3915,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R Z1825 u164 164),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z616,Z3991,Z616,Z616⟩,Z1375,(R u71 Z1999 71),Z2765⟩,⟨⟨Z787,Z4078,Z787,Z787⟩,(R (R Z1532 u90 90) u126 126),Z2251,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3637,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1000,Z1722,Z2450⟩,⟨⟨Z480,(R Z3931 u120 120),Z480,Z480⟩,Z1178,Z1849,Z2654⟩,⟨⟨(R u70 Z664 70),(R Z4008 u120 120),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,Z2042,Z2810⟩,⟨⟨(R u26 Z847 26),Z4095,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1552,Z2272,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,(R Z4117 u42 42),Z911,Z911⟩,Z1579,Z2360⟩,⟨⟨(R u71 Z303 71),Z3769,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1055 u69 69),Z1763,(R u57 Z2497 57)⟩,⟨⟨Z525,Z3956,Z525,Z525⟩,(R u26 Z1270 26),(R u6 Z1918 6),Z2688⟩,⟨⟨(R u71 Z714 71),Z4033,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1454 u61 61) u157 157),Z2185,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3472,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,(R Z4135 u45 45),Z942,Z942⟩,Z1626,Z2410⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3901,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1095 70),Z1797,Z2579⟩,⟨⟨Z576,(R Z3972 u120 120),Z576,Z576⟩,(R (R Z1344 u59 59) u155 155),Z1952,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z755,Z4065,Z755,Z755⟩,(R u62 Z1491 62),Z2223,(R u122 Z3094 122)⟩⟩,⟨⟨⟨Z163,Z3547,Z163,Z163⟩,⟨Z981,(R Z4154 u120 120),Z981,Z981⟩,(R u1 Z1655 1),Z2430⟩,⟨⟨(R u26 Z433 26),Z3919,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u7 Z1129 7),Z1831,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z625,Z3995,Z625,Z625⟩,(R u26 Z1379 26),Z2016,(R u62 Z2770 62)⟩,⟨⟨(R u1 Z795 1),Z4082,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1537,Z2256,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3644,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1004,Z1730,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z493,Z3937,Z493,Z493⟩,Z1187,(R (R Z1874 u5 5) u45 45),Z2659⟩,⟨⟨(R u70 Z673 70),Z4014,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,(R Z2062 u120 120),Z2814⟩,⟨⟨Z858,Z4099,Z858,Z858⟩,Z1560,Z2306,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R Z4122 u42 42),Z921,Z921⟩,Z1586,(R Z2380 u126 126)⟩,⟨⟨(R u71 Z311 71),Z3820,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1065 6),Z1774,(R u57 Z2505 57)⟩,⟨⟨Z532,Z3960,Z532,Z532⟩,(R u26 Z1281 26),(R u6 Z1924 6),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z723 71),(R Z4037 u42 42),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2194 u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨Z950,Z4140,Z950,Z950⟩,Z1634,Z2414⟩,⟨⟨(R u1 Z376 1),Z3905,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1102 70),Z1803,(R u122 Z2584 122)⟩,⟨⟨Z580,Z3978,Z580,Z580⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1974 7),Z2754⟩,⟨⟨Z766,Z4069,Z766,Z766⟩,(R u62 Z1497 62),Z2231,(R u62 Z3178 62)⟩⟩,⟨⟨⟨Z189,Z3608,Z189,Z189⟩,⟨Z987,Z4159,Z987,Z987⟩,(R u65 Z1679 65),Z2434⟩,⟨⟨Z454,Z3923,Z454,Z454⟩,(R u71 Z1144 71),Z1839,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨(R u6 Z642 6),Z4000,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,Z2023,Z2786⟩,⟨⟨(R u1 Z806 1),(R Z4086 u120 120),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1541,Z2260,Z3297⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3670,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1032,Z1741,Z2470⟩,⟨⟨Z503,Z3942,Z503,Z503⟩,Z1194,Z1883,Z2663⟩,⟨⟨(R u70 Z679 70),Z4019,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,(R (R Z2086 u42 42) u45 45),Z2820⟩,⟨⟨Z872,(R Z4104 u45 45),Z872,Z872⟩,Z1564,(R Z2324 u105 105),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4126,Z926,Z926⟩,(R (R Z1610 u64 64) u160 160),Z2388⟩,⟨⟨Z315,Z3854,Z315,Z315⟩,(R u6 Z1073 6),Z1780,Z2545⟩,⟨⟨(R Z553 u140 140),Z3964,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u70 Z1940 70),Z2704⟩,⟨⟨(R u71 Z730 71),Z4041,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),Z2203,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4144,Z958,Z958⟩,Z1638,Z2419⟩,⟨⟨(R u1 Z386 1),Z3911,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1113 7),(R Z1820 u164 164),Z2610⟩,⟨⟨Z609,Z3986,Z609,Z609⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1988 71),Z2760⟩,⟨⟨Z777,(R Z4073 u120 120),Z777,Z777⟩,Z1510,Z2241,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3613,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z996,Z4166,Z996,Z996⟩,Z1705,Z2439⟩,⟨⟨(R Z473 u90 90),Z3927,(R Z473 u90 90),(R Z473 u90 90)⟩,(R Z1158 u119 119),Z1845,Z2650⟩,⟨⟨(R u6 Z650 6),Z4004,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1389 26),Z2034,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u65 Z824 65),(R Z4091 u42 42),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1546,Z2266,(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3697,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1039,Z1745,Z2483⟩,⟨⟨Z510,Z3946,Z510,Z510⟩,(R Z1214 u120 120),Z1890,Z2667⟩,⟨⟨(R u7 Z691 7),(R Z4023 u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R u122 Z2160 122),Z2829⟩,⟨⟨(R Z896 u90 90),Z4108,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1569,(R (R Z2328 u105 105) u125 125),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z903,(R (R Z4114 u42 42) u45 45),Z903,Z903⟩,Z1575,Z2356⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3752,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1051 u69 69),Z1752,(R u57 Z2490 57)⟩,⟨⟨Z521,Z3953,Z521,Z521⟩,(R u57 Z1229 57),Z1905,Z2682⟩,⟨⟨(R u7 Z703 7),(R Z4028 u120 120),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1450 u61 61) u157 157),Z2179,Z2865⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,(R Z4132 u45 45),Z935,Z935⟩,Z1622,Z2401⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3897,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1089 70),Z1794,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z564,Z3969,Z564,Z564⟩,Z1333,(R u70 Z1949 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z749,Z4047,Z749,Z749⟩,(R u26 Z1487 26),(R (R Z2220 u105 105) u123 123),(R u122 Z3089 122)⟩⟩,⟨⟨⟨Z141,Z3524,Z141,Z141⟩,⟨Z978,Z4150,Z978,Z978⟩,(R u1 Z1649 1),Z2425⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3916,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1124 7),Z1828,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z618,Z3992,Z618,Z618⟩,(R u26 Z1376 26),(R u71 Z2002 71),Z2766⟩,⟨⟨Z789,(R Z4079 u42 42),Z789,Z789⟩,(R (R Z1533 u90 90) u126 126),Z2253,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3639,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1001,Z1724,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z481,(R Z3932 u120 120),Z481,Z481⟩,Z1181,Z1850,Z2655⟩,⟨⟨(R u70 Z667 70),Z4009,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,Z2048,Z2811⟩,⟨⟨Z849,Z4096,Z849,Z849⟩,Z1553,Z2274,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,(R Z4118 u42 42),Z913,Z913⟩,Z1581,Z2362⟩,⟨⟨(R u71 Z308 71),Z3816,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1056 u69 69),Z1768,(R u57 Z2499 57)⟩,⟨⟨Z526,(R Z3957 u42 42),Z526,Z526⟩,(R u26 Z1274 26),(R u6 Z1920 6),Z2689⟩,⟨⟨(R u71 Z717 71),Z4034,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2188,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3473,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,(R (R Z4136 u45 45) u120 120),Z945,Z945⟩,Z1628,Z2411⟩,⟨⟨Z368,Z3902,Z368,Z368⟩,(R u70 Z1097 70),Z1798,(R u122 Z2581 122)⟩,⟨⟨Z577,Z3973,Z577,Z577⟩,(R (R Z1345 u59 59) u155 155),Z1958,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z758,(R Z4066 u42 42),Z758,Z758⟩,(R u26 Z1493 26),Z2228,Z3095⟩⟩,⟨⟨⟨Z164,Z3550,Z164,Z164⟩,⟨Z982,Z4155,Z982,Z982⟩,(R u1 Z1658 1),Z2431⟩,⟨⟨(R Z443 u42 42),Z3920,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u7 Z1130 7),Z1832,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨(R Z627 u69 69),Z3996,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1380,Z2017,(R u62 Z2771 62)⟩,⟨⟨(R u1 Z798 1),Z4083,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1538,Z2257,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3645,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1025 u5 5),Z1731,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z495,Z3938,Z495,Z495⟩,Z1189,Z1879,Z2660⟩,⟨⟨(R u70 Z674 70),Z4015,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1408,(R Z2063 u120 120),Z2815⟩,⟨⟨(R u26 Z860 26),Z4101,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1561,Z2311,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z923,(R Z4123 u45 45),Z923,Z923⟩,Z1587,(R Z2381 u126 126)⟩,⟨⟨(R u71 Z312 71),Z3823,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1067 6),Z1775,(R u57 Z2506 57)⟩,⟨⟨(R Z550 u140 140),(R Z3961 u45 45),(R Z550 u140 140),(R Z550 u140 140)⟩,(R u26 Z1286 26),(R u6 Z1925 6),(R Z2698 u120 120)⟩,⟨⟨(R u71 Z726 71),Z4038,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2195 u59 59) u171 171),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4141,Z951,Z951⟩,Z1635,Z2415⟩,⟨⟨(R u1 Z377 1),Z3906,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1103 70),Z1806,(R u122 Z2585 122)⟩,⟨⟨(R Z601 u5 5),Z3980,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1353,(R u7 Z1976 7),(R u62 Z2755 62)⟩,⟨⟨Z771,Z4070,Z771,Z771⟩,(R u62 (R u26 Z1499 26) 62),Z2232,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z190,Z3609,Z190,Z190⟩,⟨Z992,Z4161,Z992,Z992⟩,(R (R Z1687 u105 105) u113 113),Z2435⟩,⟨⟨Z460,Z3924,Z460,Z460⟩,(R u71 Z1148 71),Z1841,Z2647⟩,⟨⟨(R u6 Z644 6),Z4001,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1386 26),Z2025,(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R u1 Z808 1),Z4087,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1543,Z2261,Z3300⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3689,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1034,Z1742,Z2471⟩,⟨⟨Z504,Z3943,Z504,Z504⟩,Z1200,Z1884,Z2664⟩,⟨⟨Z682,Z4020,Z682,Z682⟩,Z1418,(R u122 Z2155 122),Z2821⟩,⟨⟨Z875,Z4105,Z875,Z875⟩,Z1565,(R (R Z2325 u105 105) u125 125),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3425,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z4127,Z928,Z928⟩,(R (R Z1612 u64 64) u160 160),Z2389⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3866,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1074 6),Z1783,Z2548⟩,⟨⟨Z554,Z3965,Z554,Z554⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u70 Z1941 70),Z2707⟩,⟨⟨(R u71 Z732 71),Z4042,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2205,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u148 148),Z4146,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1639,Z2420⟩,⟨⟨(R Z391 u137 137),Z3912,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1116 7),(R Z1821 u164 164),Z2613⟩,⟨⟨Z610,Z3987,Z610,Z610⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1991 71),(R u62 Z2761 62)⟩,⟨⟨Z781,Z4074,Z781,Z781⟩,(R Z1528 u90 90),Z2242,Z3211⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3632,(R u6 Z261 6),(R u6 Z261 6)⟩,Z997,(R Z1715 u42 42),Z2440⟩,⟨⟨Z474,Z3928,Z474,Z474⟩,Z1163,Z1846,Z2651⟩,⟨⟨(R u6 Z651 6),Z4005,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1390 26),Z2035,Z2807⟩,⟨⟨(R u65 Z830 65),Z4092,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,Z2267,(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3706,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1041,Z1746,Z2484⟩,⟨⟨Z512,Z3949,Z512,Z512⟩,(R u57 (R u26 Z1220 26) 57),Z1892,Z2675⟩,⟨⟨(R u7 Z694 7),Z4024,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u90 90),Z2161,Z2832⟩,⟨⟨(R Z897 u90 90),(R Z4109 u120 120),(R Z897 u90 90),(R Z897 u90 90)⟩,Z1570,Z2329,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,(R Z4115 u42 42),Z905,Z905⟩,Z1576,Z2357⟩,⟨⟨(R u71 Z301 71),Z3754,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1053 u69 69),Z1754,(R u57 Z2493 57)⟩,⟨⟨Z522,Z3954,Z522,Z522⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2683⟩,⟨⟨(R u7 Z704 7),Z4029,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1451 u61 61) u157 157),Z2181,Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3469,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,(R Z4133 u45 45),Z937,Z937⟩,Z1623,(R Z2404 u45 45)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3898,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1091 70),Z1795,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z574,Z3970,Z574,Z574⟩,Z1334,(R u70 Z1950 70),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨Z751,Z4063,Z751,Z751⟩,(R u62 (R u26 Z1488 26) 62),(R Z2221 u123 123),(R u122 Z3092 122)⟩⟩,⟨⟨⟨Z161,Z3545,Z161,Z161⟩,⟨Z979,Z4152,Z979,Z979⟩,(R u1 Z1650 1),Z2427⟩,⟨⟨Z421,(R Z3917 u42 42),Z421,Z421⟩,(R u7 Z1126 7),Z1829,Z2630⟩,⟨⟨Z619,(R Z3993 u42 42),Z619,Z619⟩,(R u26 Z1377 26),(R Z2005 u119 119),(R u62 Z2767 62)⟩,⟨⟨Z790,Z4080,Z790,Z790⟩,Z1534,Z2254,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3641,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1002,Z1725,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z484,Z3933,Z484,Z484⟩,Z1184,Z1851,Z2656⟩,⟨⟨(R u70 Z668 70),Z4010,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1400,(R Z2060 u120 120),Z2812⟩,⟨⟨(R u26 Z854 26),Z4097,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1555,Z2275,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,(R (R Z4119 u42 42) u120 120),Z916,Z916⟩,Z1584,Z2366⟩,⟨⟨(R u71 Z309 71),Z3817,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1057,Z1769,(R u57 Z2502 57)⟩,⟨⟨Z527,(R Z3958 u42 42),Z527,Z527⟩,(R u26 Z1277 26),(R u6 Z1921 6),Z2693⟩,⟨⟨(R u71 Z720 71),Z4035,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R (R Z2191 u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3489,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,(R Z4137 u45 45),Z947,Z947⟩,Z1629,Z2412⟩,⟨⟨(R u1 Z370 1),Z3903,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),Z1799,(R u122 Z2582 122)⟩,⟨⟨Z578,Z3974,Z578,Z578⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1967 7),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z760,Z4067,Z760,Z760⟩,(R u62 (R u26 Z1494 26) 62),Z2229,Z3096⟩⟩,⟨⟨⟨Z187,Z3582,Z187,Z187⟩,⟨Z984,Z4157,Z984,Z984⟩,(R u65 Z1670 65),Z2432⟩,⟨⟨Z448,(R Z3921 u45 45),Z448,Z448⟩,(R u71 Z1139 71),Z1833,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),(R Z3998 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1382,Z2019,Z2776⟩,⟨⟨(R u1 Z802 1),Z4084,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1539,Z2258,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3651,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1027 u5 5),Z1733,Z2467⟩,⟨⟨Z500,Z3940,Z500,Z500⟩,Z1190,Z1880,Z2661⟩,⟨⟨(R u70 Z676 70),Z4017,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,(R u57 Z2078 57),Z2817⟩,⟨⟨(R u26 Z863 26),(R Z4102 u42 42),(R u26 Z863 26),(R u26 Z863 26)⟩,Z1562,Z2317,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4124,Z924,Z924⟩,Z1590,Z2382⟩,⟨⟨(R u71 Z313 71),Z3824,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1069 6),Z1777,Z2511⟩,⟨⟨(R Z551 u140 140),(R Z3962 u45 45),(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u70 Z1935 70),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z727 71),(R Z4039 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R Z2196 u59 59) u171 171),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4142,Z952,Z952⟩,Z1636,Z2416⟩,⟨⟨(R u1 Z379 1),Z3909,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,Z1812,(R Z2590 u113 113)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3981,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1365,(R u7 Z1977 7),Z2756⟩,⟨⟨Z772,Z4071,Z772,Z772⟩,(R u62 (R u26 Z1500 26) 62),Z2233,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3610,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z993,(R Z4162 u120 120),Z993,Z993⟩,Z1693,Z2436⟩,⟨⟨(R Z468 u90 90),Z3925,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u71 Z1150 71),Z1842,Z2648⟩,⟨⟨(R u6 Z647 6),Z4002,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1387 26),Z2028,(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R Z814 u145 145),Z4089,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1544,Z2262,Z3309⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3690,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1035,Z1743,Z2480⟩,⟨⟨Z506,Z3944,Z506,Z506⟩,(R Z1212 u120 120),Z1886,Z2665⟩,⟨⟨Z686,(R Z4021 u42 42),Z686,Z686⟩,Z1419,(R u122 Z2157 122),Z2823⟩,⟨⟨Z884,Z4106,Z884,Z884⟩,Z1566,(R Z2326 u125 125),Z3355⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3427,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,(R Z4128 u120 120),Z929,Z929⟩,(R (R Z1613 u64 64) u160 160),Z2390⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1076 6),Z1784,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z556,Z3966,Z556,Z556⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u70 Z1944 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z735,Z4043,Z735,Z735⟩,(R u26 Z1482 26),Z2214,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z975 u148 148),Z4147,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1640,Z2421⟩,⟨⟨(R u65 Z396 65),Z3913,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1118 7),(R Z1823 u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z612,Z3988,Z612,Z612⟩,(R Z1373 u123 123),(R u71 Z1993 71),(R u62 Z2762 62)⟩,⟨⟨Z784,Z4076,Z784,Z784⟩,(R (R Z1529 u90 90) u126 126),Z2243,Z3231⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3633,(R u6 Z263 6),(R u6 Z263 6)⟩,Z998,(R Z1718 u42 42),Z2444⟩,⟨⟨Z477,Z3929,Z477,Z477⟩,Z1170,Z1847,Z2652⟩,⟨⟨(R u6 Z653 6),Z4006,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1391 26),Z2038,Z2808⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4093 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2268,Z3317⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3742,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1043,Z1748,Z2485⟩,⟨⟨Z513,Z3950,Z513,Z513⟩,(R u57 (R u26 Z1223 26) 57),Z1895,Z2676⟩,⟨⟨(R u7 Z695 7),Z4025,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1425 u90 90),(R u122 Z2163 122),Z2860⟩,⟨⟨Z898,Z4110,Z898,Z898⟩,Z1571,(R u62 Z2343 62),Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313024 ok2313024)
