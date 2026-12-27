import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2458344 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123157785346106) (lf 286739) (lf 286739)) (lf 3154468903) (lf 69825498701915) (lf 3211543)) (node (lf 3422773267) (lf 31339772715033) (lf 1071984270166769830) (lf 3342687)) (node (lf 2080595991) (lf 1135011022429847708) (lf 69826438324327) (lf 1089608)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 140754468700348) (lf 15033573472))) (node (node (node (lf 581639) (lf 737364) (lf 581639) (lf 581639)) (lf 26941189365801) (lf 141302345490653) (lf 3227943)) (node (lf 30238650343447) (lf 136901614297257) (lf 16712016103) (lf 3309933)) (node (lf 2214846489) (lf 105015911309471) (lf 17114718383) (lf 16912523388)) (node (lf 89464347790445215167578120) (lf 16040714443) (lf 70927023841377) (lf 10201235480))) (node (node (node (lf 1679505) (lf 126458870415456) (lf 1679505) (lf 1679505)) (lf 92484965266054652776169490) (lf 7181459523) (lf 3522869)) (node (lf 828746454143238280) (lf 104466222637226) (lf 109412288176132714901618730) (lf 3449251)) (node (lf 3422904355) (lf 6644392003) (lf 1153052362329948336) (lf 1106004)) (node (lf 102816082649251) (lf 6510256153) (lf 141304224751841) (lf 125355600674856))) (node (node (node (lf 1695879) (lf 139653681234026) (lf 1695879) (lf 1695879)) (lf 11437260579666835947558) (lf 1892455) (lf 3473729)) (node (lf 6241394717) (lf 4094074909) (lf 13429788191944845393964) (lf 3506559)) (node (lf 125905424130211) (lf 40136939708425) (lf 8389615707) (lf 10200743953)) (node (lf 90673421238059478307651620) (lf 51133398294605) (lf 3178765) (lf 138550545711156)))) (node (node (node (node (lf 10872733828) (lf 136351925076026) (lf 10872733828) (lf 10872733828)) (lf 7449468967) (lf 69825364451359) (lf 3162395)) (node (lf 46732801122323) (lf 8120639541) (lf 57731273498697) (lf 3424613)) (node (lf 10805829787) (lf 4228341791) (lf 69826438324271) (lf 1089626)) (node (lf 127005875314855) (lf 15906480325) (lf 14093889002893577404510) (lf 15436226662))) (node (node (node (lf 1630343) (lf 15704342612) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 1153045214564942032) (lf 3522857)) (node (lf 12282175639) (lf 136901614280857) (lf 15638241449) (lf 3342703)) (node (lf 123705863954589) (lf 140200551833775) (lf 140203773452495) (lf 10201653272)) (node (lf 97318121824421) (lf 8781650092566125297862) (lf 8658083937) (lf 126454038577176))) (node (node (node (lf 1679517) (lf 139653010145376) (lf 1679517) (lf 1679517)) (lf 11363464596172608782356) (lf 59930162520101) (lf 3473719)) (node (lf 50031738724379) (lf 104466155389082) (lf 1071986469458493610) (lf 3219847)) (node (lf 11476983971) (lf 55531042021443) (lf 1007667) (lf 15033491552)) (node (lf 837765199746654370) (lf 8120967241) (lf 3162371) (lf 138549740404776))) (node (node (lf 927837191354318982) (lf 104465954168998) (lf 61029808136231) (lf 3490115)) (node (lf 12684861595) (lf 68723570810925) (lf 15906726061) (lf 1106053)) (node (lf 125906229469349) (lf 58829979623499) (lf 8523833403) (lf 12080021521)) (node (lf 15906218155) (lf 68725718605853) (lf 3293453) (lf 12214501430)))) (node (node (node (node (lf 565253) (lf 737352) (lf 565253) (lf 565253)) (lf 16040468655) (lf 15101321375) (lf 3522845)) (node (lf 46732801187861) (lf 3825541145) (lf 57731273269289) (lf 3408231)) (node (lf 10671579287) (lf 8523341855) (lf 16040943847) (lf 15301910628)) (node (lf 127005875364007) (lf 6375989319) (lf 14093884496544365527102) (lf 16912449553))) (node (node (node (lf 237585) (lf 15033172058) (lf 237585) (lf 237585)) (lf 3959857203) (lf 1153045214430625952) (lf 3522861)) (node (lf 18143619768341) (lf 1116994424494424216) (lf 61030211084387) (lf 3424627)) (node (lf 1008894837821505680) (lf 1144019320927797406) (lf 17248936169) (lf 12080701492)) (node (lf 6789194545579406164104) (lf 6241820693) (lf 8658034785) (lf 139648178307096))) (node (node (node (lf 385041) (lf 138553766936676) (lf 385041) (lf 385041)) (lf 103916265447589) (lf 13134550210374361710628) (lf 3440955)) (node (lf 10404368998033204142098) (lf 4094124061) (lf 68726792478821) (lf 3441021)) (node (lf 55528894275619) (lf 13691822212) (lf 1693423836756508728) (lf 15436144742)) (node (lf 4094009387) (lf 52233044189259) (lf 3227907) (lf 12080185396))) (node (node (lf 1187977) (lf 1515577) (lf 13208364209916567142438) (lf 3424597)) (node (lf 14832378013) (lf 139100906021045) (lf 16980484325) (lf 11274616837)) (node (lf 8412526040113757855876) (lf 7315497035) (lf 2072701) (lf 12482723857)) (node (lf 12684992677) (lf 68725718556749) (lf 3244303) (lf 126456051843126)))) (node (node (node (node (lf 1613957) (lf 15704342600) (lf 1613957) (lf 1613957)) (lf 12819226791) (lf 17114587295) (lf 3277089)) (node (lf 85772108734596) (lf 101717107974313) (lf 66527500509225) (lf 3359083)) (node (lf 14966579351) (lf 69823216672815) (lf 17114718439) (lf 15704563818)) (node (lf 1384489) (lf 14966989007) (lf 1153061708313116862) (lf 98966247473176))) (node (node (node (lf 630813) (lf 16643981402) (lf 630813) (lf 630813)) (lf 3691405347) (lf 6778806307) (lf 3375413)) (node (lf 84626873552489231146975240) (lf 94905178115550791936065562) (lf 59930565173291) (lf 3252619)) (node (lf 6644080675) (lf 11806492702015303909408) (lf 17248886993) (lf 12483354682)) (node (lf 58827831861283) (lf 1630359) (lf 17249067257) (lf 11274879016))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 103366241058964) (lf 129757943210180) (lf 3350935)) (node (lf 2214830107) (lf 68723570860085) (lf 68726792478765) (lf 3383707)) (node (lf 55528894341157) (lf 56630151012419) (lf 16712007864) (lf 16644104312)) (node (lf 7315267629) (lf 12765696388745191309338) (lf 3449251) (lf 125356405981236))) (node (node (lf 1543675923) (lf 66524279136309) (lf 131407143297191) (lf 3440987)) (node (lf 1302559) (lf 139100905971869) (lf 16980484269) (lf 12214902838)) (node (lf 56628003282983) (lf 100344827939109294114947140) (lf 14020102025499227422780) (lf 1187924)) (node (lf 3288719403) (lf 139103322218653) (lf 3178773) (lf 139650191573046))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356808634426) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243499) (lf 69825498701903) (lf 3227927)) (node (lf 1220629) (lf 66524279136297) (lf 130857387475110) (lf 3514795)) (node (lf 4228112411) (lf 1135011022027194524) (lf 61030076833871) (lf 688133)) (node (lf 96218610196643) (lf 14832771277) (lf 139104060407996) (lf 15301640209))) (node (node (node (lf 1122439) (lf 15033172052) (lf 1122439) (lf 1122439)) (lf 3288719401) (lf 123710025212065) (lf 3408169)) (node (lf 10256524826167014998022) (lf 136901614297241) (lf 15638257833) (lf 3342701)) (node (lf 2214830105) (lf 140200551866551) (lf 131407411994799) (lf 17046683653)) (node (lf 89464347826474012186542088) (lf 14966972615) (lf 8658083965) (lf 10201284632))) (node (node (node (lf 1286277) (lf 128657893703776) (lf 1286277) (lf 1286277)) (lf 1482805) (lf 7181459491) (lf 3359031)) (node (lf 828750302635278472) (lf 104466222637210) (lf 131407411765419) (lf 3473785)) (node (lf 6644129827) (lf 11880144576919061954627) (lf 1153052362061512880) (lf 737287)) (node (lf 129204361715875) (lf 8120868937) (lf 17249050849) (lf 126455112319016))) (node (node (node (lf 1433759) (lf 138555109113976) (lf 1433759) (lf 1433759)) (lf 11437260579666835947542) (lf 57731273482279) (lf 3522881)) (node (lf 6241361941) (lf 8389107765) (lf 15906726117) (lf 3539327)) (node (lf 125905692565667) (lf 7047028807) (lf 8389615675) (lf 10201735192)) (node (lf 11879686315) (lf 68725718605909) (lf 3195149) (lf 139650057355316)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 12913153249393756454942) (lf 3195163)) (node (lf 29139004497941) (lf 31339638497305) (lf 57731273498665) (lf 3457381)) (node (lf 10805829783) (lf 8523341883) (lf 69826438291535) (lf 15033171973)) (node (lf 100617059360931) (lf 15906611405) (lf 14093889002893577404478) (lf 15704342545))) (node (node (node (lf 40134926082057) (lf 16643981396) (lf 40134926082057) (lf 40134926082057)) (lf 11879686313) (lf 1013431976714698912) (lf 3195179)) (node (lf 12282224791) (lf 136901614182553) (lf 136904835899561) (lf 3482023)) (node (lf 123705863954585) (lf 140200551833759) (lf 140203773452463) (lf 11274616839)) (node (lf 101716168335525) (lf 15101206735) (lf 70926889590881) (lf 128653061865496))) (node (node (node (lf 1679533) (lf 126459138850916) (lf 1679533) (lf 1679533)) (lf 11363446580124630417428) (lf 59930430971941) (lf 3522871)) (node (lf 50031738740763) (lf 1548349) (lf 129758144315562) (lf 3375485)) (node (lf 93469629776035) (lf 55531042054213) (lf 811059) (lf 15301640199)) (node (lf 1053937981860438178) (lf 6510157849) (lf 3187075) (lf 139649252048936))) (node (node (lf 139273) (lf 104465954168982) (lf 13208364209916567371846) (lf 3227973)) (node (lf 14832345243) (lf 68723570810909) (lf 139104127639781) (lf 1089553)) (node (lf 125906229502117) (lf 58829979639883) (lf 8255266907) (lf 12080783412)) (node (lf 11879686309) (lf 68725987057749) (lf 3326221) (lf 12214550582)))) (node (node (node (node (lf 1122437) (lf 15033172040) (lf 1122437) (lf 1122437)) (lf 11745452199) (lf 140202833862863) (lf 3178785)) (node (lf 83417800140907063963435012) (lf 8120639529) (lf 66527500738633) (lf 3424615)) (node (lf 12819095707) (lf 69823216705591) (lf 17114718443) (lf 15435874309)) (node (lf 6715398561535624495238) (lf 7449731143) (lf 140754603065566) (lf 17046683665))) (node (node (node (lf 368657) (lf 15301640282) (lf 368657) (lf 368657)) (lf 3557187619) (lf 6913040483) (lf 3178801)) (node (lf 2214797335) (lf 1531963) (lf 61030211084363) (lf 3473779)) (node (lf 1335331) (lf 4228358193) (lf 16040927441) (lf 12214255623)) (node (lf 1400875) (lf 5704818709) (lf 141304359002361) (lf 98967321215016))) (node (node (node (lf 647185) (lf 139653278580836) (lf 647185) (lf 647185)) (lf 103366442524836) (lf 13134568224772871192612) (lf 3506491)) (node (lf 102815008792731) (lf 8389107771) (lf 59930565189709) (lf 3473789)) (node (lf 29140078370853) (lf 1630279) (lf 17181909224) (lf 15704342535)) (node (lf 7315234859) (lf 52233044189211) (lf 3260675) (lf 12080283700))) (node (node (lf 1319057) (lf 3825655861) (lf 13208364209366475784230) (lf 3473749)) (node (lf 12684861589) (lf 139100906021037) (lf 15906676941) (lf 11275378728)) (node (lf 1368103) (lf 6241755205) (lf 68726792364093) (lf 589841)) (node (lf 15906218149) (lf 68725718556701) (lf 3260687) (lf 128655075131446)))) (node (node (node (node (lf 73735) (lf 16643981384) (lf 73735) (lf 73735)) (lf 16040452263) (lf 1843297) (lf 3178789)) (node (lf 98966516703364) (lf 101717107974297) (lf 15638257893) (lf 3441003)) (node (lf 14966841503) (lf 69823216672799) (lf 16040911055) (lf 16643981317)) (node (lf 26940786663461) (lf 16040730831) (lf 140203706269886) (lf 100065759117336))) (node (node (node (lf 9887797121271134814212) (lf 16912449626) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3691405331) (lf 7181492323) (lf 3391797)) (node (lf 101715631349911) (lf 94905178124557991190806554) (lf 61030076801067) (lf 3375481)) (node (lf 2886000675) (lf 11806492702015303843872) (lf 1153052362330144976) (lf 589831)) (node (lf 10994520702001000833058) (lf 14899789974) (lf 141304358969569) (lf 11274977320))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 129757943210148) (lf 3375425)) (node (lf 1946378261) (lf 68723570860077) (lf 68726792429645) (lf 3408255)) (node (lf 88253503491431971867082756) (lf 15503843527) (lf 140754200363192) (lf 16912449543)) (node (lf 4094009381) (lf 1810525) (lf 3482023) (lf 126455917625396))) (node (node (lf 1812111379) (lf 3825655849) (lf 130857454854342) (lf 3490139)) (node (lf 2214846491) (lf 851282596235411612) (lf 139104127590605) (lf 12482723845)) (node (lf 56628540153895) (lf 13758980293) (lf 14020088513050138345532) (lf 737297)) (node (lf 3288719399) (lf 123160135041180) (lf 3195157) (lf 12482838586))))) (node (node (node (node (node (lf 1335429) (lf 126456320278586) (lf 1335429) (lf 1335429)) (lf 7449468971) (lf 69825498701855) (lf 3277079)) (node (lf 29138736029715) (lf 3825639465) (lf 1908841) (lf 3375461)) (node (lf 6375596059) (lf 1564735) (lf 61030076833839) (lf 1089620)) (node (lf 100616656707747) (lf 15906513101) (lf 1153060608667254972) (lf 15302008932))) (node (node (node (lf 1237127) (lf 15301640276) (lf 1237127) (lf 1237127)) (lf 3288703017) (lf 141302345490593) (lf 3424553)) (node (lf 100615985504407) (lf 101716973658265) (lf 136904835915945) (lf 3285391)) (node (lf 6509830169) (lf 140200551866543) (lf 140203773485263) (lf 17046741118)) (node (lf 89464347826477860678582280) (lf 16040714439) (lf 70927023808609) (lf 123155503644696))) (node (node (node (lf 1417349) (lf 136354475212896) (lf 1417349) (lf 1417349)) (lf 33538661834789) (lf 1876069) (lf 3408183)) (node (lf 828750302635262088) (lf 855787295844155546) (lf 130857723322570) (lf 3539321)) (node (lf 11208532131) (lf 1613893) (lf 1153051262549885104) (lf 1106010)) (node (lf 129205167055019) (lf 5704851481) (lf 17249018081) (lf 128654135607336))) (node (node (node (lf 1695903) (lf 139654620758136) (lf 1695903) (lf 1695903)) (lf 11437233557518980268054) (lf 61029942616103) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 8389107757) (lf 16980484331) (lf 57349)) (node (lf 125906229436579) (lf 7047094345) (lf 8523833451) (lf 11274616849)) (node (lf 11611234469) (lf 51133398294557) (lf 3244301) (lf 102266795671606)))) (node (node (node (node (lf 172037) (lf 139650460008506) (lf 172037) (lf 172037)) (lf 11879702699) (lf 15101321423) (lf 3244315)) (node (lf 46731190542357) (lf 66524279119913) (lf 66527500755017) (lf 3539301)) (node (lf 12819112095) (lf 8523341879) (lf 69826438291503) (lf 15033475168)) (node (lf 127005338427555) (lf 1695823) (lf 14093889002893577273406) (lf 16643981329))) (node (node (node (lf 684626317392527492) (lf 16912449620) (lf 684626317392527492) (lf 684626317392527492)) (lf 797232803100295312) (lf 1153045214564941984) (lf 3260715)) (node (lf 819742003801809030) (lf 833265998702641304) (lf 16712016041) (lf 3359091)) (node (lf 123705863938201) (lf 860289795624386718) (lf 9372022478413690945710) (lf 11275395112)) (node (lf 101716705222823) (lf 15101206733) (lf 8658067577) (lf 136349643374616))) (node (node (node (lf 918828892453732484) (lf 128658162139236) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464594523139899412) (lf 13134568226422340206660) (lf 3359035)) (node (lf 50031738707987) (lf 4094124085) (lf 130857655943338) (lf 3391869)) (node (lf 1351717) (lf 55531042086981) (lf 203417839222834) (lf 15301927012)) (node (lf 1417261) (lf 8120967193) (lf 3195139) (lf 100067638165556))) (node (node (lf 270353) (lf 101167352037526) (lf 13208364209916567371814) (lf 3457357)) (node (lf 10805813397) (lf 103916399665325) (lf 139104127639757) (lf 1187973)) (node (lf 6641602578041397330052) (lf 58829979607107) (lf 8255266875) (lf 12214255633)) (node (lf 12685025453) (lf 68725987057741) (lf 3162383) (lf 123157516910646)))) (node (node (node (node (lf 1220741) (lf 15301640264) (lf 1220741) (lf 1220741)) (lf 12819226795) (lf 140202833862815) (lf 3211553)) (node (lf 83418980732527781374738436) (lf 8120639513) (lf 66527500738601) (lf 3457383)) (node (lf 14966579355) (lf 69823216705583) (lf 16040943823) (lf 15436128358)) (node (lf 8486285992611741450374) (lf 7449862223) (lf 140754603065534) (lf 17046839422))) (node (node (node (lf 630801) (lf 15435874394) (lf 630801) (lf 630801)) (lf 3557187603) (lf 7181475939) (lf 3309873)) (node (lf 2214797333) (lf 94905178124558541550665770) (lf 61030211084331) (lf 3506547)) (node (lf 2617548835) (lf 11806195463340117327904) (lf 17248936145) (lf 12214919222)) (node (lf 58827831877675) (lf 1531274456545656852) (lf 17249067261) (lf 100066832859176))) (node (node (node (lf 385055) (lf 128658296356966) (lf 385055) (lf 385055)) (lf 103366442524820) (lf 13134568226422339960868) (lf 3522875)) (node (lf 10604478619) (lf 33539064504365) (lf 59930565189677) (lf 3539325)) (node (lf 55528357437477) (lf 56629748359235) (lf 140754200363192) (lf 15704580202)) (node (lf 3288703013) (lf 12765696389844770185290) (lf 3293443) (lf 12080332852))) (node (node (lf 1450129) (lf 31339772813353) (lf 131407277777095) (lf 3359067)) (node (lf 14832345237) (lf 139100906021021) (lf 15906676909) (lf 12080021509)) (node (lf 30239321546787) (lf 7315497029) (lf 14020102025499227553884) (lf 1187912)) (node (lf 15906349229) (lf 105180088500219139439820828) (lf 3293455) (lf 136351656640566)))) (node (node (node (node (lf 188423) (lf 16912449608) (lf 188423) (lf 188423)) (lf 16040583343) (lf 6510338141) (lf 3227941)) (node (lf 1237015) (lf 136901614297269) (lf 136904835916005) (lf 3457387)) (node (lf 8191210140627843104918) (lf 96114251522628260181950494) (lf 16040911023) (lf 16644087928)) (node (lf 89462576903014139050622984) (lf 13893198023) (lf 2105473) (lf 102264782405656))) (node (node (node (lf 1286289) (lf 17046683738) (lf 1286289) (lf 1286289)) (lf 3959840803) (lf 6913024067) (lf 3424565)) (node (lf 6789122479188201341064) (lf 105016045559979) (lf 109412288176133265261609034) (lf 3408249)) (node (lf 3422871587) (lf 11806492702015035408416) (lf 1153052362330144944) (lf 1105992)) (node (lf 10994736874783114616866) (lf 6510256201) (lf 17249067233) (lf 11275026472))) (node (node (node (lf 1302663) (lf 136355146301546) (lf 1302663) (lf 1302663)) (lf 30239992635415) (lf 127558718357668) (lf 3408193)) (node (lf 6241361947) (lf 68723570860061) (lf 68726792429613) (lf 3441023)) (node (lf 88255274378863047984037892) (lf 126457663250566) (lf 8523849851) (lf 16912539772)) (node (lf 7315234853) (lf 53332555817045) (lf 3547567) (lf 128654940913716))) (node (node (lf 3422724115) (lf 3825655833) (lf 130857454854310) (lf 3277149)) (node (lf 4228128799) (lf 1135011022429913260) (lf 139104127590573) (lf 12483338298)) (node (lf 56628540137507) (lf 14832738507) (lf 140754468831452) (lf 1187930)) (node (lf 4228259887) (lf 138553297830044) (lf 3227925) (lf 12482936890))))) (node (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 69825364451407) (lf 3424537)) (node (lf 46730922074131) (lf 3825639449) (lf 66527500755045) (lf 3391845)) (node (lf 6375596055) (lf 4228341815) (lf 69826438324303) (lf 737285)) (node (lf 127004935774371) (lf 14832738501) (lf 2089087) (lf 15435874321))) (node (node (node (lf 1368199) (lf 15435874388) (lf 1368199) (lf 1368199)) (lf 11215841098488869093392) (lf 141302345474209) (lf 3457321)) (node (lf 10671562903) (lf 136901614280873) (lf 16712016101) (lf 3309935)) (node (lf 87046200935750735069642768) (lf 140200551866527) (lf 140203773485231) (lf 10200743943)) (node (lf 89464347826477860678565896) (lf 16040845519) (lf 8658083961) (lf 125354526933016))) (node (node (node (lf 1417373) (lf 138553498501216) (lf 1417373) (lf 1417373)) (lf 11363464596172608782372) (lf 57731139264549) (lf 3424567)) (node (lf 1269787) (lf 103366643761306) (lf 130857723322538) (lf 3187075)) (node (lf 11476967587) (lf 55530236715075) (lf 1007715) (lf 15033171975)) (node (lf 129205167022243) (lf 8120868889) (lf 1157564759124410592) (lf 136350717116456))) (node (node (node (lf 1695919) (lf 139654889193596) (lf 1695919) (lf 1695919)) (lf 11437260579666835849238) (lf 61029808365607) (lf 3457347)) (node (lf 10537361557) (lf 8389107741) (lf 15906726093) (lf 1089543)) (node (lf 125905692598437) (lf 1663051) (lf 8523833435) (lf 11275477032)) (node (lf 12684992683) (lf 68725718605901) (lf 3260685) (lf 12214403126)))) (node (node (node (node (lf 303109) (lf 688200) (lf 303109) (lf 303109)) (lf 12819243183) (lf 17114603743) (lf 3277083)) (node (lf 46732801155093) (lf 66524279119897) (lf 66527500754985) (lf 3359079)) (node (lf 14966595743) (lf 8523341871) (lf 13503516619794991923246) (lf 15301640197)) (node (lf 127005875298467) (lf 7449731147) (lf 14093889002892771967038) (lf 16644186232))) (node (node (node (lf 756683911430455428) (lf 17046683732) (lf 756683911430455428) (lf 756683911430455428)) (lf 3691421747) (lf 1153045214564843680) (lf 3309867)) (node (lf 1253401) (lf 1116994424628740264) (lf 1925227) (lf 3391859)) (node (lf 725166411895472272) (lf 1144019321196232862) (lf 16040960233) (lf 12080021511)) (node (lf 128105521160359) (lf 1008921229322190992) (lf 8658067553) (lf 138548666662936))) (node (node (node (lf 253969) (lf 136354743648356) (lf 253969) (lf 253969)) (lf 11363464596172608667668) (lf 13134568226422340206628) (lf 3391803)) (node (lf 10404224882845128286226) (lf 4094124077) (lf 1941613) (lf 3416479)) (node (lf 29139809902627) (lf 97926681079912863791333380) (lf 2039929) (lf 15435874311)) (node (lf 3020251173) (lf 8120770585) (lf 3219847) (lf 102266661453876))) (node (node (lf 401425) (lf 104465886920854) (lf 13208337187768711561254) (lf 3391829)) (node (lf 12684894365) (lf 103916399665309) (lf 139104127639725) (lf 10201636888)) (node (lf 8412490009117514285188) (lf 13826097355) (lf 8255135803) (lf 12215001142)) (node (lf 15906250925) (lf 68725987057693) (lf 3211535) (lf 125356540198966)))) (node (node (node (node (lf 1351813) (lf 15435874376) (lf 1351813) (lf 1351813)) (lf 16040452267) (lf 17114587343) (lf 3244321)) (node (lf 99516339658901) (lf 66524279021593) (lf 57731139051561) (lf 3539303)) (node (lf 12819095703) (lf 69823216705567) (lf 16040943791) (lf 15704342533)) (node (lf 8486322024707362447494) (lf 14027448519) (lf 140754602934462) (lf 92369177608216))) (node (node (node (lf 368669) (lf 15704342618) (lf 368669) (lf 368669)) (lf 3959873587) (lf 6778806339) (lf 3277107)) (node (lf 3825410069) (lf 94905178124558541550665754) (lf 59930565173323) (lf 3539315)) (node (lf 2885984291) (lf 11806492702015303909424) (lf 15906709713) (lf 12482723847)) (node (lf 58827831894059) (lf 1826967) (lf 141304359002337) (lf 102265856147496))) (node (node (node (lf 9961593105864873607174) (lf 136354877866086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101167217803412) (lf 130307497435301) (lf 3309887)) (node (lf 1286173) (lf 33539064504349) (lf 68726792478797) (lf 3359103)) (node (lf 55528894308389) (lf 56630151028807) (lf 17181909176) (lf 16643981319)) (node (lf 4094042157) (lf 12765696389844770185242) (lf 3350935) (lf 123157382692916))) (node (node (lf 1712273) (lf 31339772813337) (lf 128108608413863) (lf 3391835)) (node (lf 14832607389) (lf 139100905971885) (lf 16980484301) (lf 12080685108)) (node (lf 56627600613411) (lf 7315628109) (lf 14020102025499227553852) (lf 688145)) (node (lf 1433647) (lf 139103322218701) (lf 3326223) (lf 138550679928886)))) (node (node (node (node (lf 319495) (lf 17046683720) (lf 319495) (lf 319495)) (lf 1450033) (lf 123710025212113) (lf 3162407)) (node (lf 30238247673875) (lf 101717107875993) (lf 128108608659625) (lf 3178861)) (node (lf 1318945) (lf 105015911309487) (lf 17114718415) (lf 16912449541)) (node (lf 89464347826477860678582308) (lf 14966972619) (lf 70927023841401) (lf 10201137176))) (node (node (node (lf 1417361) (lf 125359358771296) (lf 1417361) (lf 1417361)) (lf 3959840787) (lf 6913024035) (lf 3473717)) (node (lf 720660063086346376) (lf 103916399583387) (lf 109412288176133265261609002) (lf 3424633)) (node (lf 6644097059) (lf 11806492700915523780640) (lf 1071986469257216176) (lf 688135)) (node (lf 129205167038635) (lf 8120967253) (lf 17249050873) (lf 123156577386536))) (node (node (node (lf 1433735) (lf 138554169589866) (lf 1433735) (lf 1433735)) (lf 93694038668630720082395158) (lf 129757741613220) (lf 3440961)) (node (lf 2214830101) (lf 4094074925) (lf 13429720636300764741676) (lf 3473791)) (node (lf 99517145063587) (lf 4899528773) (lf 8389615723) (lf 17046683655)) (node (lf 7315365933) (lf 68725987057755) (lf 3383707) (lf 136351522422836))) (node (node (lf 1812127763) (lf 8120639543) (lf 127558852591782) (lf 3318163)) (node (lf 6375612447) (lf 1135011022429913244) (lf 1957999) (lf 589829)) (node (lf 56628540203047) (lf 15906480331) (lf 140754468831420) (lf 15033171985)) (node (lf 7449485359) (lf 1826911) (lf 3277077) (lf 12482986042))))))
set_option maxRecDepth 524288 in
private def p2458344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a419589c38832165a4dfc157137e1df24e0c433086a21522f6c6c70bd926fe46c824690f31c4443c87d8937b221c2c087d30e0a21e24ddc231048d26e6191826e936f157c2688574936b15742ba49b380ee01cc21746718d8219c2344c6c10d11181e360860693630c344d5c22f133a09cc4d549af894e15624d6c43b0a02177a4d5c6d10c8e098a325c6650c9526a62b2858a8083176c03b8073007a01041fd899b07f9269e2da89a58a32164a4d1c2f1065926864c1858891db23b42a846cd8d9e1b344ce499f893a11f24cec2e30af1266e2e1842e933313c403b80750b7e129c2a249978616162a2f8c5f100ad265624d8458932713fc2a04991930e098a34cc699097d263e267845a931b158c16c857891eb158c47a498b895a154a4c2c54904c125f62bc81570daa19041234925925215e23cac0a90546030a347c22f048d190e321868f04c211b418284ff0b291df60ab88b28d17249432145db808200f42ed840f07f5176e3bc85db0d161e02356c2710aad1a2e1de87748ce701dc03a85bf0942150a2efc17b08d9176e3ca877907b610843be856712fa1e3c2ab855311c626143b584a70bb612b43b345db8f121e14219848502ae1dd41a588b50d0a1a2c2ef85db0d5a19cc2a683b5045e023c3b782a30ec5262613089878dba191e3608646930b24bc3b183c50ee9260e36e89818d821a4a4bfc157048e236445a497d8ef225ee1e1877492f3020c1da497789e2116a02dc2610d5e1b3c322405980b601641788901065925d6272854092e70b2c1234971854e1552449c893089d25be0c784828cc71b8c19c85dd8bba198a4b6c50108d525ae11b826290df21bc3444969853a094a4b3c50108d925960cd833692c70c1c13149618abe13442bb45cd8d9217322f1c5e300ad257e117826292671594280893292bb0b3419c495b851208c416682468bc3178401d49598926172e1a5844c8b93172c2e44957811e09224aac0570a1e17d433f86a685ff06d40dc83d707aa0324066836d06d2220a17ec2ff008e0bf24a9c51d031a11f24a8c8a106dd24e61ad8938929f0e1c1a8494d890a005c00c8701092e252e22e87109293251c40b84970f85251e244848b0f7125162bd89438d9625062ef86ad0a9924fe2068428927b159c491493b830a09b249cc51b08f524de0c7826c926b07c40264933861a162a498c17308f924be1548556925b0aa42aa492b8aea24a636b86ca924f144c45249258db21a12491c30d0b19234638988d10e1d24860b4891f8952116a43cc2f905ee21e22fbc1690952138c22d45d780ae175c2fb491d85b20ada48dc50b0b11246614e85588b070bc42c1491789e60132314c5dd0c5118963608624922b0a84489c4ad0ab12446487857891a3004400788d090f713dc43d490f90de18f2486c43308dd242e0c4847c92131a1c31149078a52164a46ec59511ba165a482c21900d1240e20385070b21240614e855691ff197431dc6cf0c751a1e36786868d7f140423945d98bb21afa304c6c70c1123f62c683950b15182e364860a91f70eac2a048f98826226a47bc4a70aa523d616985788c4f176c31348f38a9a18e436c86ac91e313f402648ef8af223b635e88eb8d9e1b32474c6d70c71239e2e2855691cb16ec207842f07760e5c1ae48e38942154a470c4ad11b5233e467862691bf13fc23e46418bba190246ec4190a4201a2337c6cf0cdd236e153855891b3225c31f48d78d761b5e36c86d691ab22dc35d48d387be15e2468c43308a1233e35586c28c431ae431048cd856a19362ef864c919708c4464c00f001a092a463c4eb0afd2316208842e918710ec2a648c1853a09b245fc5c50aa522f6307862d8d4a18b245dc23105b2091a45cc59f0aa122de36c868e916b0d2c22848b38866113a458c56b0a9922861be88a0816308bc36b86dd0bbe176431c865b0c8e092419c80b104c522be22e845b071213d402648ad88ba116c1c48350914f0e9445348ab838e1332454c59f0b151a6636586d90d31229e10e8068914b16e42c948a385c6168c2bb48a186fe15f21cfc39f108615ac418489f864e0c94034489d89f215fa44dc5b51133147c2c948938d0e1b3c35e488f84c211b4439c6490bdf1aac34a452782fa05fc261c87300050e7e2f788491122211c293888f098607143c0874911260c9c034839f0b6a164a449c527111e224442384c30b6a1652447c8310ac2211c449888e912f176c345489582f60982449c8310ace144c424488f89ca1312442c5130b29149e44282c70e921e042f78849111e149c263870d1116211c448c5611061223e2f78849110a0c9c164488b85ea13b2444c4c7099a07d41bf804c910b222c07487810e1a20c44448561110922362da857e9117222c06a80eb1062158442384e50b05222e4188561108e159c424870d0f02034c276888a911320c42b0884709961e0438680e905e601341be88889117144c26348899062158442385671092221e2da857c8bdf159c41845278a4e149403445e38bde173e01d85cf0bc5221627688468b9317240014883800600ec2e486c70bc12206130887f8d7621f636c864290f713e4026487989ee0132276c4ef09da013243bc3130b1521d6171857690e7015c2e686c90bdd21c62f7805690df1764368486d831211fa435c2930f6921a613f82890f99) (ReplayFast.packedGroup 6 0x9e013800880c301840044025804a002201dc6590075015e33f8056800719fc00145e78d4a179a2eac6a50ba9174e35285d28ba31ae42e8461d8d721872301c6b90c0517f635c85fc8c571b2431545fb8d9217ea30fc6c70c3d17d636085f48ccb1b3c33b464f8d9e193a32ac6d90ce9078633281e081cb199407246378cca19522f5c6830bd518c6341867a86f31aac1bc43438d560d0a2a6c6b70a99184635a854c8beb1ac42a645f38d6615321bcc66d06f10d0e33383428bd719a41a142418c6e09020f0c63103c1039630880e480af17d402b45e78be6015a01dc5eb007517962f2803a8bab179c01d40038baa000a2e9c5d3000517462e88002928b157c4a242ff8ada0bfa020c435008102c613b80b09153125c4bf4527803e149a3c4c4330f111afe21d86be910f00a4443477d89161df2051c01d0145089e0378226824f01b40934095801a025243bc56910ed056e007815a82bb003c0ae4181803e06021a7c011069d024e006809291471574451435d8aba22a202dc07700b508b600c894e805f00a41ae4023804600ba04cc0150131026e00a809a80eb01d4116412f80e604ba016c0230059229e01488a6815b00940564197804e065a0c9c02703250d4600c835082e3005c0b8413180e604c20cac027032905be00b816e82db005c0b649d9895615624ebc125050e0ce24eac04b0605230e256855a8d5f1b3c35788c2939f273c3d049d38a7a0e6c2a249c39386208a34ec6ab0d39107620e858893a3091c31ec6c10c79273e1e7880e939b045416149cb89ce13a402649c986b60ea22f6c5ed00ad271e207859693870f2440749bd88d209824dcc3ef04170bac2bc42098416082413049a3880a16324ccc0e3049117a601d867f0bd1262e1ef8820930b15742bb4971886620922e6c5cd000519ae35c866a92a3052416049478ac20f7c2ba49178a021622482c1c70581237616482c101d22222458c4f5122d22b60c482688d271b04349846c913f08dc18982b6911b063c137447188e21a5634986950d821aac36e8649130a162a443c321114d21e61fb83f900990bee024804b05f51e26243855111aa11ba297c25704a603cc04c43af85a6201a1c2c8ad0032117202dc385075d00fe2d7899c807b16e401e805b007e0094013805d00be1ba439888c1059e14bc4d18581111a13e443d80f509e21ba4003816f04b114be3c2803f0ea20094013805b0e62230439a85b9059e1cb40bd873d0922165427f85130eaa10ec23686950d5619241af852f111a0bc439c86ad84f60e0e11b830704c10d7e2dc8552859f12b44b8403f910e00f42dc88dd110e16e401e83830a42083c2c9840f133212b41c185210b72164c2078785007e210440b8059877a209a01fc5b9070614841948593081e00fc3f387ed077a1fa201fc5b9007a221c44f83830a42164c20789c50b7200f4443878500b60c1444f838303ee148410783290b260ffc2078999059e00fc2a084e5138208dc02c817b06be20dc13d856f04c2190e322838f8d9e1abc2a6405989ca133c02c435f8b721ab40bd87850706083c29085b9007a164c2078887133200fc2a084e51382133c242830500b6098432186450c921b6436786ab0d0a1abc34a846f071e26f438284cf10f603dc242858101ea1f4c407835f08aa053412c438f916211341a58810859f1214253803f0e2220cc3f7870f0e961e0c42588030f82150443d823704f605ec2b784e510f2035c130884d0b021914324843b07b61b3c355864f0cee1a541eb82ff07aa11b406582b5071e0da416785e2870700f4443878500d2106408b835d07750af60b0845a80b3252402c405b8f0a16e415e8383128e221c01e85b911ba221c01e889f00b51e162dc88e28ecf009c48242bd910e16e42728513111a16543c282bd12a213221c1c9c1110e16e401e8383099e22341658767113626e44e1875113161e221c1c8870b7200f402d8383113714841928594870726e41c189c2910f105c44d438393821d4439e87450eaa1d04244804080b716e43b3888d09e21394267803d11c6154c24284ad0a5e164c2ca840f082e106402d80690e7a221c3a4405b860a0ca4339805b07060b344e2c7fd11cb1fec1de880080b7200c166823100b51d9e3b380f7138a16e401e87850a3e14844dc85130a320b2c4e3804b11ca1d443aa843b0f12251e47b874c8f13251c3c448e580d210642cb810d022e23941fd47898e7a1e2439649c78ece03dc12182fa910f0ef43a047678b721e143b38886938b16e44c549b9846208bc4dc47858b721e142a949998a7a150c27b83ae8f0b16e401e85950b26105c20c840f0596121425084a7095a00fc3c2825b0652271403482310ea21cf43a6872d08661e26142897f0e811e1618282cb065a083c2a084cf09ca016c339c231045e1f9202dc383109621343f788330f8205ec21d88b104e6016a1c1c9c100b20a144df882712fe205a02cc9c10f721ef43e287bb00830d2c458844d112e1aca01fc537075e0e0c2be403d8b7200f401f8041110e160433987850b2a0bec02080590b011e162dc87668ce716e402085810596221c26782f10ed619cc3b3c52f0aa519ce4cc878500ee01d42dc85950ce6150c1918789090a12b43b78767045e09cc4df49b9938a270c012802713721cd24e1c069113e270a4e2c7390fca)) (q (ReplayFast.packedGroup 6 0x23fe1bb85ce879b08c447f42218366131a06dc2b304420f3406d87e30fae1f541ef8a0513e21b6a502c7d70faa100439849ff85b615dc0e982b493e323ac47a415589ba05523b5c23713e11d263ef89ff0fad19ee169812506710fb63b580070cf5036e11080db0f960a143e58749131a1b4431e88490d8e281442940db856608841e683ed050a036a4c5c3eb1315036e11082b3079a036c1f6c7bf07a71ef41858a4081b708c411082d905660f3406d883106160fb431c86410c9a1b5c36a82b70b1a0f4c4c643ed9426286206dc2b304420f3418580db14821c1c3a1877b141620e450d86390c821b5c36a83ed0b19286e52086c7143529061ef8401131a24a42c64a3f8f620f2c40f49b98866122c22848cd87ea175433e4405800e19a2201c0070d49036e11882d913721b44365863d0c9a036a1f6c403080a08c416c898d0aee0fb446685cf0bd221c43508a3f0b161b7436d863d0c9e228415b4a3f84620b642848205056a137c328863d0d8d233611888cc947b140442b4a3b897206f251cc0a90181228611888a10492175403d860f01a1284e3638a12931f08c416c850d040a210415a84a10ca218dc31e86d513761b1c2bb814d131e20fa51bc2310da21b2c31e85f50c9a0adc15a8143097606f401b815301a202241264a3384620b642f385ed0c1e28cc4c6857707e20fcc2f088cd9142074c4668638946708c436886cb0c7a193451982b6946b12ec0de4a338462289c124808901a128c621988a894530efc5144991813a2642340c2cd061615a411886390c9a1b5c15b82b50b1616340828205072a102e2eb8681081523fe16688fe945f0c1c3fc4a2d92821a142274a2b831e009a514c3bd1035069e035806f034d180e13182090c06028a45ec0d1117a06f24ebc4410be923fe04789d711fe0922513c23105ae2896048824881b7092406d82b69447138c510c49b08b5287e0ab8454943b13b42bf422184421f5c3e982ff877a1f42110c22105fe28664228823137f0f0c40942ff844226fc17f8a1391ee20fa4f5c6370dc50bfe3df82310d7218e44a0843313d508864df8221105e0bfc1df88648c0313c422f42ff8f960bfc47b885285ff08c42a986b90c7225042198a12844326fc300822105fe100450549f9851a228611889f885ff0efc300828d05aa1aec36b873085ab154424c880e844326fc110883b10c6100447488f710a108864df822105aa10044108839143610043bd87430e0e100c202823107821e8c2ab827105461fac4cb830b0d720b3431c887d0c9a25041318209056e10dc21c887100fe173216ac9bf0e61088636d86650dba08c41598a1910561c6c3ab878d10720f7420085f507ae0f5406480cd01960d9c474884f03c2217445084eb0afe15f426580f703ce085c1fd81c9070e051c22f41e186821b6c33286e305fe110c1b4836b096e17342e485e110e20b540a9822103c1286650c840114361b7431e86b8943723dc4194a1991d21b8c2ee86dd0c8e18f4118830b059a0a144eb83371376066c13085530aae129c36046018f7618041df87c68c031ef43dd83dd08021cac378823106160b342c686dd0db61b8c32385f50c9e19942ee82b7056a0f544eb80cd0196050c1a087970b9a18042ab80a304e20a8c13187b494230a3424a8a10942f1e1c3a785e2942b126440a4a138942216a508c5510d7a18ec35c4a0f9406116a506c83914170f244084a0591ee28144324a0988820e3a503c17902ee130a502c3c9103d280e0a6895a94030f2440e49ff87921f424fec2890aa101c6054807093f702a413549f985aa27de0a98246914313ac262857d0afe228407b83fa93eb177437149f3894e116a306c49d0aa517f62fe860c93e30c4c13149ef893611ea4f6c317062a178a4f5c8e3108127a6151855693cf033444149e589421552353c6a70a1d278e272857c93c318e435c49df8c9609824eec231071d276e2e8860c937f15a42b7883c8c07180c2f8497f871e1b6a474c30b0d7223a42c6496785260a243d946b9859a1ae24a7c5690ace1ffa46ec23704c122ce42283df10711d7618382d3066d1d660e388dc8eab1fcc26887ee8ea30f243dc474d822a03523a4c84907be20f23a2c2170436052a3a0c1c71396131a39ec5630abe201a39cc5610abe20da39ac43b12cd1cc6185858c8e5b218426888528e5310d422647218626163238cc8050fe208dc18982b48e13005c00a8256879b158c2ae880c80e301c41e683c9079e1e921e6c813079a1e7a038c8450f5a0f2c40d402380e2008a374c83f079a1e9a36cc5610ac61ffa367c1e3098d1b2632c83df0d5505b60a3816c8d8f055c45d46c18fde0a8c3d346b984620a140ab82468d6f0c1c13d833682db07940b6415582aa22ca35ac48b137d002638280088d671be435946b18e421ac2355c70d0d551a9638e86a48d071c64341467f8e0219fa33dc6f70cf519de37786768ceb1c5433a466d8e2219b2334c6f30cd1199e37e86668cb31c2432c40698dda01a2011c013004500b6009802c80d31ba40344007800e01a2004c74100111ace39a80088d631d7400446ab8e920022352c75900111a0e3aa80088cff1cf4004467b8e62002233bc729001119d63a880088cdb1d3400446698e5a0022333c739001119663a2800880bf017c004405d80ba0022014c0290011) (q (ReplayFast.packedGroup 6 0x4c49186dd0dc6191c2ee8263013a02fc08f842303c20ce200cc5c30df208bc05e872504e60c34034809d04c619141cd8005077219642b3838f003210cc21a87150d0611ec24184e50946064c10984c68033006400b8600855f00142d3871d0aa6238c2538a9c80d30e6c05e8725152a1bbc38280050df208bc1398043002a004c05f80c1077604ac06a8353055e01a4198835b072e19d423885a70e3a154c53282cb059a0b0c33344718e021be41868a950dde09cc02280050c4219a403a894d02f611c428089750d05188600282ab150e1a92157c0bd0e4a001432c85670df20c3411782730486006400b81f70dda1a9415785a7033218842a8848514fa252a310c6eb0dce1af435d838f0dae21f42c588fd04c20c6c23385f1027e18840c046ed80ce238c017439b8df202f4392830d152a1bbc382822f04e6010c00a801309fe0e6c05f80c107761bb408f812b01aa0e94034821715360b2436e86e30dfa18f432385dd059a26ec4ae8261066a169c0cd871d05561bca1cdc4ff0df202f4392830d152a1bbc002822f04e6027405382630c8e1b745348069073610bc05d85570cb21a942b385a70b1529a605e8a950dde029c53486f9045e1c94139830d013a098c32386dd09fe1c1410b8a9b8086001432c80d50ace0b242c586fd0b4e0b34536871c94d3087419840bd952a1bbc20785b70b26165c10e80bd0dda02ec0538a9b085d1bb63768015002602fc1dd812b114d02f654a86ef017a29a23a6c6f90086001418283070b2e16543338413082a1d32551c2e3061a08bc13986dd0dc62a8631e86470bba091c130819b144b0b8c2d1833685c30b84512495d84e60c1c4ae4a9f842e01a429281ca94fb001453e4a9d8e2210cc33a440b8b1a23f42054a9b873601a2364c0050d911d363a68069042e0b2254cc51303952a5e2ab8553095a0ab254ac705151300145444a938a0e17b2548c019002e121422e431b8636098c083858c951f136c50f83730ae92a3603d80ce81430c6c0508262951700140044a89878a19fa542c3c70e09223e0bd8a85111d2a1e1e18704950b09c413a87090ded268e2b4831713452a0e18c82090b152a060e284c68167047c04e8015002602cc05f86ee94ff0c341304a7d892619fa4cbc569132d1806300871094f715744ce4a798a3611f2449c49502ae224c2a840bd802a004c0958117017929de20a806894eb29a42c94a738d4a0f0c33f4a698a4229a2062c043002a004c0624a71886e10e42e44a6f8556155a51cc015002628e2536c55314cb129c5328710818b0314060810b026129ae10e832714d3147c0344a678abe249c3414a65800a128425686750cd228c43804a63812229861a683491105043e087813085f30bdc17c804c926b15fc2be845b01ee24d252fc2c303ce0b2252ec16908b5296e171828502ae1a2431e844f14b3152c1234a57821e04ba52ac3230581294e2f9844c8d571e0400386aa94a30ba426e8576949f10e4119838e949b0a741344a4b822202b2045c2e3050e18f4344824f048e022c042854b0466113c22884db09ba0d1c4414a49892a1542523c00700492916203891a94870f1440d4a418a2211f251dc499117128de1d58428927f0eac49f4a33880e1622514c4f11437170c2be4a19878e1e9a506c6bd0aa126ce09b82b493330ec41244137826e073c0de498f827205724abc43d0be91956365865507a923c62ec88b891430a1c4ab45f3912e17ca2edc819078620a227dc4fb11e101de0d381570f0501ce4d9807300ee176c21841e18596160206dc1e10fc61f5c06d88a108021f52450c30b0ad21f5c2c686db11d623d41f587d28e9312842ac43ef87de0b742bc43cd83ba15da06dc1e101b61f842df83cc8d0308fc15b4177887e05dc23643cd8e9207860f08849105e0ef440f41e18462036c2b481e1079a1d1c385877f0f7e16fc42382d906160a1441188a10b1a23f42c5898f13321a0436886cb0daa18f432685dd144e0adc19c810513e3283409346818ad21dfc14282d90e8e26342bb83e3099e1a0435c88bb107e05344f948a1850a0b6411886dd0db61b8c31e88eb0c9e1774513898d056e0ce41f183f101f622824ccc2d904620a2c4cc86390c82193436a82b7131a04141f18a328287050c51d43d38c7a09221e6c569079a27c41e94a0f91d619124f8c3cd05b215a4118830b1482283c1f5898d0d96193436b82b70b1a23f42c581050e861dec4f84a0f8ad2290441049f184621b2c32682b5040a015c2f3862f0c1e28da487c90f13192666145895691d3243c12443cd879a036c0f085bf0f910f360f080db0b7e20b41e6840110750f36142830b079a1ebc166856911d2163442886dd0dc6129c31e86470bba26ec19b819b11ba1fdc3a8c2a30ab1171e4158a2910890b56271845883c3036c0f085710b8d07864f886dd0c7a17640f088470f7e21141468551090a1254507883e83c327c416a87c7050a036c4f882d510561e343ab871b10c61f1c36d86650dba18f42b48231144e266441c83dd071e0f541eb8367019a032c0f088e910ba213c27584cb098a05b4298845a85ab1b742ec8751051a0efc16a4977893625da509c85d086a213a507c4f1141d28362f386189417062c1344a058c9e197216bc23105ad27c650c87311333100450647318ad21cc216bc2d71331) (ReplayFast.packedGroup 6 0x1ace3b780070d651bb62c588fd01fa07fc43846a38b5a169c43344558022003c22a403b80761a8c26f46eb8892296233bc763000e19da17cc22f04e60982002c00505f11b9e0028a4689f7001427d46cd800a2872364c00512691a960028a2a8d0700143a04669800a1d6202fc00500bd0176002805c804b00140124061800a0182013c005004d00a600280288ccf00144584659800a21e2310c005139514be002852e8c03001443d45b3800a22ba026c0050099148e002888889db00142764483800a222a238c37b06dd07260f281c8884b03ac06a442384aa0964153816e80170a844614005800a2a2c5398a8b000a108c33f800b078a28e437744239516002c00282a3151219da1dcc4ad117d0e6e48788ba8727148c54040e58946242a046c123011a03921c8c4090b190d1e28089a8855f0d1c21b845081ff0c442f140fd81fa03fc2c641fb8b3614c42cb41d58432065209ec577024323ac32e40b58abe15e200bc207002d02ce09e8135048d005e0fd8336802b08ec1c7401380f2220a005c0130dee1be4002800b046e199c00a86b1002e168c2ce85af0e4a1c3444d83910b2629ac2cb4043876a0f1c0494017800a004c37b86f9001608dc33380150d62010c38283e30cb1005600a801705e20962021c0050012002c2a480130dee005400b82af02421c3405a80130dee1be400a80170da21b5432385d90bba0ee438e804304b2075416580b304cd0abe00280b500261bdc00a8017055e1b442ec83b90e3a0e4c12b42af8016152400986f7002a005c090c57905960962005c0130dee1be400a8005002e002c183866702421c3412c82f10d6216bc36482af0242004c37b80050df2002c1838667002a005c12c82f10e0a1ac438685af04ae02d436885d907721c741c9c2a9078219da16fc5b90b2d0abe1658005055e15e2090c6f900160c3439285bd00161be41868725060a271a022c55f0d5d010e37c830d0e4a16ec3a6400b816a004c37b86f9008a010c00a8005002e002c2ce825704b2048438e82a70cd20b7c35883010b5e168c386872511c623dc4a6889b0cea1c44219888f09fe22941c8c41314ed0b7e090871d00261bdc00a8017016a002c12c82f10dfa001412b82a70cd2167437c88e311ee19d4388817b08660984322803d0e4a15a41c74121816a002c2ce85b10b4e1c343928705078e1bbc1cd840f14e902d600986f704e21c22005c0130dee0054002801705be191432486470c961a1c33785ef0cbe1b141dc871d04ae096415382a9059619a433b8339066e088c1128121024a048c38681d50b8a2534471867511ee1c4421980090dd61b9c005846f08da0e4c43885cf069a11341bb80b507690b7e00282df0cbe17641c886a50773004c37b8015000a005c12b8a850dde0a943348551092a2a44388439180261bdc00a8005002e095c1548a950ced0d061f185610af10b7e37c826300261bdc00a801704b20b2c05941d580261bdc37c8015000a005c12b82a70cd205ec38a811f8b8a238a087c2df13ed02f616f824700d3075419b40198b5e0fac4c64013952a1bbc00c8069014e018c37c8043002a004c00280bf023e043c0868109017a1c942cb859b0b3a0e444ae83410ccd0e460348a950dde029c0098015017e04340218019021e02f439285970b3a166c382870d000a19641ee810900c6197447583410dfa263435885b307210d06022800515320b2205eca950dde006403480a70e0a1c340028013002a02fc32c83dd023e03e437c822f04e61b9c00585a9061a159c20089230dba1b6c371863d0c8e17d433285dd05c2098c130813f07aa0f5c4ae834100fe276c067406980d21c9400280bd0ace196205ec0050df201a4392830d00321c342d4804302622a54377822f04e6005400980bf013a098c32386dd0b1a100432c4069952a1bbc00c8043026202f40344391877e1a9212fc1c5059102f600a8013076e02fa034c0bd00d103161c8846a817b00643868005007a02f2059c0b3067101a600c80430262090c02280050d620c0c1dc80190e1a2a5437780150026001406280bf013a01a405ec6a5077e0022034c2e300321c342d78a950dde1be400282ab0e0a19a41f5806914ce00fa034c22f04e61b4436a863d0c8e1774123896504bd006637c822f04e6001400c86b105c601a42ce85ad0e3a29b43824069808a010c1218019060601a4392840f152a1bbc1cd80bd07731be40228005060a0c1c33382c1153e166a1cdc015002604ac05380be817b001400c86b1017a0abe2b08658817b1be41178273000a006435882e3152a1bbc05e809d04c626ac322863b13321c1205ec2e3002a004c00280bf023e1c1432c833907c61b3432e4069800a006435882e3152a1bbc37c822f04e61bac373801500260c342ae85a300d2098c04e80bf023e0ce432f865b0c7a1b5c124858b11fa0c6c03c860280d3168c2ae82e30dd61b9c00586450c8e23ac31d865f0dba228c53d8247144a0ce42c6858b11fa07741bb80e103fe03fc2f14019952a1bbc00286f9045e09cc00a8013017a1c94186801907fe19642b380690b3a10944918991017d01a605e8725000a19642b38a950dde1be4186822f04e601a42d3871d0aae0aac47182af0cd219d40f0c54d02f6277a034c0bd0e4a001400c86590ace0ffc37c830d152a1bbc1178273002a)))) (q (q (ReplayFast.packedGroup 6 0x16962d280da948b19cc5224ae986261fa2573c30b10052b6e185880a936f2b6c2bc89b7075d2b963f782790fb12b8e57188470b62218a571c5ad0b5e2112440c28311012b86414882f068e209a56fc0f501ee096256ec29904ad2b6e47a88028c37087430d4ad98b4616a4423498384fe1542059c983068d005e059801686f70dec1a84ad792ce154256ac8090fbe08c415b4ad384620b3415b48cb91961bea196c0670659187e30f87da95a30a2413987f4959f0ef44244acd85c61f6235ac8530fc61fe43e5885b0e5a08bc13a82e30d692b2e1e587ae959307040a54ac78f82212c42687ef068e260c4d64ac5843a085426345ab86560ca400345a58b4a21942d58866923b08c448e4ac38182030c076809a957f10ec23646fd8dfa1efa2d5c5ab109116962d28abf10c516962cf85a5108d1a8e55786a2947b28f442e4ac1909a14044254abf8b42211255ec2a704a52aee42888590f921fdc3f08333845e0cca4d0c565134127064e0884d0876212a55cc55d0abe21821c0c38106a12ade08b811105912ad642c83e310692ace0ab828503452356243888b11aa1542282c1790a0a11b244ec2f711392ac62a0853b041a078c2548074955f16b42d1886481e712a40794a93893e195e0b08384863b195c18e49e7893e11f24e6c0c913cd269e20789a691ff045416489cd03ce072a469c88d004e09ba376c0a90776271c2c9832b114d19ee1e383c30f3d186e10785408b370d6c003802883df150c29d81ef00e9080630e85e4839f0b4c33d88d30cb9066e01180c283030c8c2cd4135826a08040e78180817b1424549401785c6005c19b8247017a066c0c0c1810c360572009c5a30aba0c34233843d0025076617185a30aba197c36886dd144a0ce4451899d03b21bb407088fe955b16dc4e34a5785421562218c43114ae10a2371c56d0ad61ffa009c2e304e608bc2c586dd0db61b8c31e864711d617741308263133a21d405e82490166038c1bb8012934314044d0873491a723ac46944f78b0215f427b800495571ae421988f28387070c0034aa9885614e421642f585ea0bcc0264aa786d2178a37bc5c30ded1a6621a896109a21a624aac58b11fa2552388c1df0e2101a60ed806882eb09ec11c817514fd234e36c88d28e031c043e0848f10951c0624384950f8501ce03987008def01cc37b46f380e61bca37cc0730df10016039800489f701cc27d46cd80e61b32364c0730d911a0e03986828cd301cc334400780e6001a333c0730ccd221e03988868cb301cc32c462180e61882300c0730c0116ce03985b2805b01cc01648a780e6229a026c0730099148e0398522890701cc2414425858e0b0408984249103123c0bd88810aa11c360398991000e00a4240445d8866121c2264403886a1c321c4c073080503ce039816914ba11741c480f2954b152c13246fd8fda05ec420461580e61bf22fdc5fb0c2913b603984ed098d10160398404941301cc136847f141211f24e6c11b13990cce13a817b091610cc0ab84510d0a1a3443e86290c8209840cf8333048d2a7e4c1888a953b2a74433856110792a762ae856710751a8e3518862953705ec248846e95330e741b74a9582c21d12548c3e313692a3624387da8c3f14043ee461b8c3e186a545c3d907aa04145464a8988262262543c3c30fa52a161e187d094fb1b6c43b4a7b8aba26d4494892294ef078c03a40818102033a53ac3bd0fa529ce4cb89290e4929b61e2879894d7064423e4a69871e299e36d859094cb24a43984a478a021a52522c7cf046e1f324b1c27312c528e64a18574945709cc14287b4943b045c19646e780e61b9a50bc98b10460f8c41846b180e6001c3584a09822e229a503c21b132301cc4c84025804a09ba502c49d070927fe2b189fe93ef007c5034893851a224a33dc5af0cf5277e3898a16821f0a1408743ef8ac60fba4edc56b141125b621d896c926b158c49a4155891605524e5c567148926ae2d18a7a8e4315a4390489f8ad2227a0a1c1d3028526661ce802e8393051c0e4467580e6001c33a476780e61d9a4c8c007004d25ee18988dc92eb0b8c347c2730d1d25ae123824f046a02524b2c0a9053609b24aec4a706bd09de0478277049125361548558929712ac46f493d861a02c4491493585b215da46fc2ab0ab1075e0ed81d7033d1e0624d847c8eeb05cc46f4705893a1562039c77500e61c143c0416f828e05ba487c1c7098d242e0c28268844f0c1c4b541fd86720cfc0fe822691af08bc13248b18a1a0d74103888a915f24942c5488f83ae089a445c43308d9222614e87489107134421a8961089e0b2c0a6825290f70a4c524469584f60c34219848b02f61a5423648798b520f7c3bc892913691de62d48401127901ce039877890db038419c478f85ce1dbe1f9857880e701cc4bd878e8ec709fc133475987aa15d41b384cf09891d360b282588e8314341ae40738b8a01ca392c56305a615da38ec49f10d91c5646b89a88e23076419b41af84de06bc135470d89a2113a090c12106711c264c1858a8e0b0ef43bc46b7860e08dc35b8a05056907d60e384ca81e7095c12980f303e91c0612986fd85da0bbc02646f984ae094c22d845d01e60e240fac1f500991b8631886e08def1bcc1fc86590c020bcc2bf46f38b0215f417a86008ddf1a2431e8a5908a1) (ReplayFast.packedGroup 6 0x2fae323895e92a7254c00349258aba24942c44be982de0b1a5f3c4cf14412f9618687f697c70e8c1d3847a94bf297c1644be1837e13a426349d5809227525efc3a1073a25ba503ca070ece229c23e4029804e00a423f4bdd8fb208bc3f74bdb97b620ba503c47f140e11ea5edc81f17b30f143d84b7b96f6205a5ebc5c514dd2f561d5842e97a710ec25f497f845e25fa5c3c949102a2e1c4254ac78b462b1a5e8c30d0ea92f062d18bc0979f20b440e83c50f5d22be2ae88ae83c701d40f181ed058126c62d189b0979b10cc5c44bcb8c721a3a495c55d125509de1178276979303f419c4b7996f2209a5e3c7170ea61e2c2f14bc58e1e1d2c3c185e2976b02a41518bb513f52e4e5c9880a978712b446f42118a8a14ec10880749783205440b8b7b0f721a543f34abb905a214440e834b15752efe26887dc8dcf02ac37349c38d961b5c4e14bbd971a208a5ddcb8d0f4a0f1440949c393862c6c2c64b8d971a203c1e0879e971b0ef41e587a092db0c34131427d8f4209f43f444ab89562e32059c0b312d92ee6139827b0f65257e139895e976f07c40b8493b815224ea5dac76704d926264c4858a91d323a42bc4abd82d22af25d9c16516c501ce30a807304aa05ac04b804c97630c142dc859494bf297c0e549d985422762009c22f04e6004c5c44baf864e165a5d6c7bb050a1fa4596822f14fd2eae2c68589060a13fc3344b898aba08bc186827317112ea60b98a4c8027004c53f4ba791421e9a02dc54300b614f25d2c5b90a42165233fc0070cfd2e8e166823111421ae43cb4ba183da15025cfc5bf11ed2d3e2d78822969717842f285c90c3a0224124824d050a0572184c30915a503fe2d180fe839f0acc0e749b78b3e2d2a47fc11b11fd22762d18b4e89ef170c44e865909ed03fe2ae80fe8027007c00941cf8b5e073a39ec73d136d27ae2b489ea935b0a144d641558b460552584c5a3161129962d18a6491ff018c47f4a7b8b4629ea458c487116105e624581788a0b10ec28246998abe1a6248ec56312391bb620786ec96630acc5984b9d80da01bc19f4b9b89d6116a5ccc4f10af92e5e03d81bc93d70c2c4cb89eb15a52e56124856d0c7122a6426881911521f125c9c7f70d5a1f2237cc1650df12e461c38458971f140402286db13512e360b482a70df10f4e18583d295df05941c241c995de072426543d385a608c41e94b8b846e190c3564b898bea07621e9c287011e0f4c0ec409981ce0262523c83f10921efc4218a470fd92e1e24887c0970b07cc2bf4b83905e16a44114101860e0402576caed10a5036e2d080da930f261c1334b81877a211a5bfc231059a22a2539c5a314e52ba657487fc96fb187c3f14b7b9032140440f4ac19582214a5bcc8290a0220ba5bbc651056d2dd627e816308bd2d364ad87dc95bb21543f986ad0f8922f60b48adc865b019419641f9866e0ce40fc80fb11790dce1b98b4c96e71f6421987da8d631ac42cb43018a46079c1804b5b96b6215a5b8c7fd165a23743f44b418ac62d025adc6ad0fe915b62b68b5a96df08dc1c746c7851a1b1a12ec46f04ba25025b6c6b90f752dae19485948d63148419586b096d31f0435687ee8cc7198c1a34b678ad227725b2c9810e692d8e0e3814a81df03b4077825496c31e7447a87ae91ab05cc46a4b5f8786207a5aec34b103d236622888d90d1d2d6e118894083c308dc0f0498587861dda48bc565122d07f61668289066d038607081fc911727f43e842079116081c2c542db89ba0b6c4c24b5994a217825abca870fa12d5640a83c3104903fe18780fe96a70c8418f838882ab05544378b4e96a301b4037833c969f1374172898482f305e4286888a969b0ddc226486d8d8a177435e88eb05ce21b42bc4b4b91d61a1c26d845d06e626d25a4c021003e11ba3b7c2eb0edd05be0f2816e81ff1e3c07f434d869a136c22648838d0e23ac4414b4782ae100a4e7c7c10bbe1fba33dc67b139d2cfe59f87fa968b0a4c14a879696872014280880692c7265c3fe4101846e2b4c4b1810100fe149a5a0c2d904620ad259fc3c30ff92cf605780a28247048c2f14b3b903e0f0c4174b15962a219259cc321063e001a4d6c17b135a08bc4398a7e925724ac2c54a818a2e2a0259bc2c3058e08540e54b3583e20c0a599c2e30fbd2cc61858a2e965f0f0c40e4b2d8f7605ec3f44b2b8ff61ee440b86ad0fcd2ca640b83c3104d296e52d86d095b32b6443385af10912c9640a8825078a1e9a4e1c5890a022c924dfc9bf13852c9e3e981570f7526fe1df89be90d709fc4354b2592461fca591c5b9113522162dc8884964301d42a04b1f8f8614043e24b1d90a61f2c3f183330ff12c6e18687f09633071c1644ac78fde0c345634ac9800e062c5644b17904e1eec4148a470fd12c5618687f495932b240034b1390061edc40283330fc92c463d985df0f992c3e42587c30d721f6a586c86f08992c2e12c825305520262532ca6511e92c2647a8929132d2c1e01783ba8d5b05ec3564b0585a60b8c3e74b0386161fea580c827077e2102517ca2f10192bfe1f587fc95fb0c2c4024afb83ce052a57cc2890fc52646137899115ee009a0dec2b9056e080c0de4af7831609ba57ac20102b52bce18387e895e308dc3fa4aef898a085c2654aed900621dc3f741838306052a575c30d0fc9)) (q (ReplayFast.packedGroup 6 0xc3417c884d0c8e278c27286dd0afe1de42c880f7107e13fc32c897383ce148a31fc5bf173e236c24284ad094200f429289730e261f6c3a788350fe21f0c42d856702ae0c3402c8805161e18fc31c88970c9a0abc5fb80cb019a21f44afc30d02ea257c2ab85d3055a181459e405991b6128437b8059108125ce01e897314ea10cc2df8b9f11b612b4250852514d21ed43f587f90ace2a6c00487e49537236c25686f70fda0ef45d64a6991b612b4515803d173e29a452e8b1c94d308bc46d84ad061a22543de8567153613ec3e2850114d12a6e46d84ad0f7a159c3df85a912fd29d62df8b9f11b612b425085250f661f3435687cf0dee29d43eb49738866236c250803d095a121432486470bde1b744b987e30faa1f3458887790c3e13ec3eb49738c8a1a1c21985bf173e236c24284ad094200f429289730f6a055c45a87e892e7191c36e803d11b612b424283610f7a1f2c18685670ef2164428087bf09f61f121b0c6490bde189c3228687086605ec54d815715660d844dc4525902a1f443dc87e7102e207c117815704ea05ec1868a7f0a4a1914267863b12e615fa52bc8210ade295a5dac8150fa21fec3dc8009102d295e41287fd0f76209c00487d293c315b44f048f991f22ab45b586ae8fff0c2c3ff46e38dc6201c2b78836874f291431e83a7161d1ace359857c818f158447586650af20f5c16580c70589292e3e284d10f8118c615d863107b11b8637083d493e307ac03a44fd8a3e001a002c5c30cb208442c283ad0009105627e89f08827104c20a49f38b76154a329c4e313e5105620a80068c6318c4329487385561d223bec4a314ad145e28a8517000d1a2e086810b04dd07a603281e88a4b08bc3be868b11290e8643985de873b08dc32188dc86ff131c1d084ca8133026403381c505820874089c4c7099a0dfc1b740998226094c12a816f01320b1a089c29d0226071c02f411385820b1c19881131496001c20b852507760e74266497f92fe248a5d4c5930b2a226c08d800684bf0c7c12f4331858e0b040898330974f143418a858a974710f41c74a898b7a2a2259bc86310ca2c244044a43821610aa33dc67b0f5a290c4154adf8802208a568c853107e10044194a0f982e283c3924aab89ce0eb429d418789461444013c47d030e009a54ac1890946290253cc82b07c620e228ec51d0a36001a492c863124a2192512c29b13f527de2de840f0b311c760b987808053279c01481890e3a229c08b826c93eb106420b8006911b007400f88d70e651b361e2879a8d670e1c36446af8656001a2c0c58107f21b32211c243059a091c2118ba3164d17f63de86b9106513ee2e084e513c60fdc1fc857f0cb2079c29184258a2a0dbc2654423974e20921d3c6470bea10cc568432d865a16541d3859680c316fc03041e980ce0cc2030c2f10afe16041c584fb084a07a402685fd01ea051c211405f80c2017c02e800689f70bc42bf8581118e13ec27e80eb15be059459b46ab88021cc233fc40f181919de24a8b468ceb0fc426b89b48cdb152c11982350ba227dc2f8850d08d913be2b586ae87db0fb4179448387b20dc42ba4405851207621f6c48309dd0e262c589f5144900261188aaa800f001c004800707121aac2e288bf11c619fc25384ad0cea0f1433684050cee0d2c5da86b30aae0aa419983ec8d571aac1de867e87130e24003867f07860022373c2a70e91127e1828ba881df0aa43ca89fb021a03ba014c189093e29e44f38029111a2a543734c1d885210bc078812e8a070dac28184bc91df23bc2a84be987962042598c40114c92bae57584a1129a2e32575c4a1023e2534379cbbb104518062df86f305e215fc3008adf01d62fa2517ca2f16622baa3aac7550fed1cb63968866983720cc41d84d1106d306640e834b10a1305618687ea940b30540b28a04982f2cc446e4c15894200a25f5c923061a2fac36e4c0b8fda10043f54a3f932e2bac2c548db8b7e154a277c58109de19623d8c0a915850d5e1aa835709850f7650b883b108e0f7441642f38afe15f417986588aab110c1c74547894a1552091c3370672088c09142458d0e100c475843512c209141c7413180ea083410782c0811f0a9c3f1882f05421fe411782ab0f6220f451f88490262219c54e82e3114218e44a088db05421fe415582710aa6151c3f1822f105e1ec4047859d147e21242e0886705c60f8c4744aa185c60c344d581d915421b525aec64703b11c561868715130529764178b5d10a51b3e605882a89d313a4367853c93e305ac22d40fb893e297206cc0fb01b227c2609c4d709b21792608c3230b2d303e25c82b4926324c41304c0d938e08742c9452b8a56164a5b5c52116d52c2e31e868e8bfb2b7c58540938bfa024a27ac4f50a7d064e0a4819297f3034415c41e583ca072a4f3c18913cd02960528bf89817206c1a5884e9813209c3f48825090e260a603ca030fb5059e2d98167009930165fa88170926212a601c3c30ff5284650887ba98031c042a84bff86522bda03bc76900ee1d92568cb69100521a656888690fbd2ff60b2845e97f7217c21a885097f30a6c1354bf78fb62b4c4024bf397e61f825fac487091a20525f9cad310152fc642e884f09a2218a5f7c493092a1ee24f2c5b913c92fb628c88a4961f2c3c40241318b82154a077c0ef0261) (q (ReplayFast.packedGroup 6 0x70c401880d0f0f12741af474995d61bca3a2c6f3023e20040158aff10151ce602f80ab12a5177e44a854b0bbd1bce4e286f30e17129c45f46f38de61e743fe83c50ff51bce379880d0ffa200c38588e5100a10cc37d87710e6e00ac2e2880b125e2e243e7470b8fca27a45e185c50a491bce3fd87fd100620141e2879d0056202c2dc835f0aae12b413882a905461edc3e78b05148a28c2378ca5b10e90fe635a83f90dc51ad636c880a87f3253c40685b70a26278c1fc865912e61602355c39503fe17b2341c3c70f3919d63c786750bc203fc05e858a8cd3143433445e3936e22c42f14669861e162a125c2350112092a30fc4130b2d048e148812289f709cc27d46118b0e2f021b0c49706c118062b48ba68a0710ec28145a98b521aaa2f5c7a10f460d043d745bf97ca219a2d5c9f50a8f2ebc00341cf860e073a0a5c165029514ae41688210ffa1e840e7882285170a2c3fd418382c2060a292c0a90546008c0778ac2876f09ec1db44fb96ba0be221bc27b045e10da276ca63049d10de0ab8396885308bc0ab89411795105e117815714590ede171822f12f9091e4888246872f076417189d086df0a8c054893700bd0b7e08d8a06817700ac05d41e98556151a097c597120e14ac193800681771ce416f885e809300f45e1802b025e0edc20b846103c200f445f85c5094e155c20c80490f961bc439587b30eca1f245e687c0809305ec2308419153a09c402f80bb0fc21f8c3ec8b730b460c3434a839d09fe187c3e786830cd222ac02481e906dd02ee2308419153a09c411783970176145c299812b118902ee138846108322a741178397017600bc08980a708220eea05dc27108c2106454e822f072e017c20681e9017619a45da439782f611844e0838f0c8a29fc35a8aba8177118420c80bb077600bc1cb8067074a10bc214812d07fa012c1c58b20817705ec1388485013a02ec46b8aa906c20f6c42988510e1e1d2c3c181c288332a24207867f005e001c05383ba882f1c2c3bf87471046204c3eb83dd108e1efc117827303860b8c518884912ba20fa1dbc1e1007a02bc01587e70f9a2f0c3da8a2b0fda1fa43f587f707c6158417188bf0b8a121425385570d820d2c0ab86ef0da226ac2bd87f90eaa103c49341e1807a017c15181e11276008a097c03d178600ac09783b7023e1f6a1dbc3b7023e1f0a1dbc03d0046078445f85c5023e12142538827102e216442587130f0e1d3c3f88ab505c60d2c0ab81c311b2216c4e082ad8a260876207859283c30a8c3d841c3845e0a14550412f807a1c2c3bf87470fae21043df82850e920a8c3f6822f00560f7442388e30b722a84424403d807a04065c686f281e305c45db8b84807b22fc25680f1081a104400383b70386017c01584a1094e171454e8a9713222ce410e803c81e303c41dc82ad11cd03c608f85c50056070c2ab82a10aa6105c1dd80ab01e2129c003805f153a04bc02381710e8a2b2401ec113138204040f08bb5078a00f43ce412f825e2aa421783ad07f903c651b80f1025e2f52078c0f117a9105e017839700ca30720e1c05f038616e41d385ab152d04064138101102d0e9e20b889885bf15ac41d41c38386105c16f41c385be10645d280068227017c0e1811281a7034c16440618b560d6c4b7405986d62a9a015c02b0b7e2404030805911b612842568b9f03c10a2e3ce83cb1001078652b87fc80c316fc01589e900b21bdc5de403d8f4e1e5c004879880570184015805911b612b42428b9f0b7e209440787bb0fd200f4497882f0fa60d845d6402b8056018646d84a100b2209a015c02b00c2016446d84ad173e209441087bb0fd21e843fe8b2d08660a042b7839d007a18fa015c05911b61284256848503c2203c41087bb104e1fa43d087d3164e2cb4219828b005608bc0d18623071e00f42b38bda83c301645cf882482031f6c42587c3100a0a145bf40f7860e0e7202cc03d01ee2eec46d84ad00b21ee407b879f0522204440f85670942205c5cf8815086616fc37b87fb16062ed448081e10fcd03de46d80591022207c2b384a1173e12b42df80f70c0227a429240f7925e2ed202cc05909ee2eec02c85bf125d01665cf85bf00b227a459285bf00b227a446d84a1020203dc1e287a282030f143d440f791b612b42df805913d203dc1e2879681ef16fc02c89e917b6159c53683c500121e7437b83bd0f4901665cf88db090a12b42508a7501ee16fc08087130fb6212c3a787f10f86216c58d822f069601640ab856708122c4c1d38b0f059a194431c88d9056e21f421b80cd12bd04065cf88db090a12b42508a7501ee0ffc2df81010fb22f743e087ef15a2214c37b8567061a26b41d388030aae213432882cd055a278c15a83f9036613b429985170256266a080c8db094212b45cf834b02021ed43e687f91816159c37b80091625040621988db095a2ee408087e30f66159c200830d02f61f5c1ce86f70f9d040646d84ad177210cc1a584a1090a2e7c1178a9b0de21d943e58567080e1004186854d0c221efc32586370dee098458982cd020213ec454835506da17aa54dc22f177205ec1b08a7f163929d641987bd0fd620d441e87d5045e05ec13d836114fd29a656f88208c7f2ba441740f791b612842568485173e16fc01e863f0fb21f043f788331096214c0bd89ad0ace) (ReplayFast.packedGroup 6 0x2d040d9872d088a00f400c83cd104e10cc1c740198c7623ac16c8231003222841a0863b11d60b642b885fd10622f5c2f5472d91d6228c118864f0616168c4ff89ab06ee1c2448e80dd0c761cb446485e90d42137c5a084b90e73158c4ee472d84e20a1439689af0f811cb613889128e3b1e4c086877e8e131ddc384878d07861dca384c7090efe0ef43b9470991d61c2408689ab0f251c261f1877a8de711244c746ef87d223ba0eac96503aa27ea360c8ed0ae91a1616988ee8c2f151c3e5828d10c9127e3a6805e887310e411e894082f305e4286830f0e110d3626d849f069917064948a9089db055c14282e3133a1bc412386d109ba08d4119863d09da1bba2a3c82f103e2b3c2e288e30b821f8c0158a9d10b617143e5870b10a629745ed8157086626e434289e90a8e1fe22e0c82f0b8a207c4978bd88b77185c0934425884a131a2cdc2c106420c7c0034547845e25020c6c05f08f6063423e449f90de26d2090c29d091604821f6c5c107d90f3628884c687130d2422842e985d20f3452c4223850a088c1878509071111de1db85ed017a28ca209c09500022e5a1e4c4ff0e3906360c6859a864b164c2ca832513e90e86209854686b7261c3bc42778c2a0262105c93b00bd07de3fb88590f9210cc1d086ac821b16ec0fb89f3081e148428f8533000e10bc08689c683ef16ec10e419194d61662090c8830d221b6c39a849f068d00f64008571007a210c5f840ef86222f22076c1210af103062dc8b23074e16aa01ec03d118a1e9201ec03d0f6224bc2e280ee807b00f406080ed0696204a076c2e3032200f406084890ae203b43aa89c111b2055c5e18a4a81df20641de881281db078448088e10b8a008c40c80ef01d9073e1f4820a832300f43ca40db845e23cc13b403d8ae206445f884a101b61464396803d0b4222fc40c403d8ae200f43aa80db0a321cb427f819117e202ec186858b039e1ec41718aa30162292c43987a4839f15c40c88aeb17e1036e2b8819117e202ec01e875501b61cb40fb85c51032306c1ef87790db623ac01f81ce83ef15c40c888e317e1073e57587b081b715c40c88bf10942133c2dc8c1b0a7607dc40c812f0516036c3d889e5125a073c3d2412f8b7204bc1cc8ba8839f09c42b8803d039e1d520fbc5710322047c5f841918ae200f43aa83c910320644396851908ea07dc18383c9103215c40c8872d0a3211d40fb803d0eaa08dc2d6827f06b6197c32385d913061214498435b903215c460d84750b5a09fc1ad84850aa21af4475873d07c6204a23ac5bd1136104c2c9435b8b7a133c29e853b043e0eac3ae8ba903ed06462d68571007a1d5413f855d17a20644436835a8323064436e85d906b720042d68571007a1d544c1848504fe0f3c51d88a91495064601e8bd10ae21d542ae85ad124623f40c8835b1132102460d435b807a2f441ae85090bb507de40384d11005064626d84d7109900f601e8475100215c4352826f0e7202a425086c10f4900f623a835b007a20042b883050322001c19583210e5a2ae42d181f70942128c23b8bf114961eac42a8a3b04461af436288eb0bba1bcc2b9833683ef1a9401e847c83230c1401e857103ee0644194831f0e5a2ae423e88558ae2128c42a84a117e121562b887ab1496168c01e880114761af435d86c510da23ac36b85dd0de623f42b98377179222623e6c40d0822001a360c3cf17e111d601e896f00bd00f601e851d0d82206420880ab077500f62b885190e5a00f45f8859f0a3a02ac27f880108ea11e4136826f04e20c141ae86dd0bb2154451d83cf092622a43e046c18ae200f41e48bf0807b0dbc444803c87930f24400452d8a7a274c29640db8d820d7c06d46c18d82292c11882d905661b8c2b887ab0b5e306c1ef824702ae128440080c101d91e5642584d110a9036e2b886c10486106c06d46c190022f0c076c3cb0f49036e40c80db0e5903062a787830e1e1d2c2b889c101da1d5406084ad14de16e43968b89129a1ec2076c5710546204c60d83e30d8203b456688e10f991b0615188da81db15c43968ac10b4622bc18289fa8183292c2b8884b0eaa05ec2b88bf11096213436080c105460aa45ee804481831b042b88bf11096213460d84ef0182235c4708bdc818302a45e180230f2a030407687b301351b062b88bf10d821b6c348857117e2212c42688df17ae29bc2ce85b90e5a2b4448b48df909615c45f8884d170e1cd446f46c18d22191442589c1015e0aac15186c105522e1c4e787b109fe2b045d882f891af15c45f888d711bf1cb446dc5b90aad235e2b88bf1158e12142ac473986b61ce2462c3c51025155611c855491531e942b8884311be2fc2421c8431001206640c883e9133212442684dd178d212626c84d11789210e1e188129033134442148139052134441248019032134440a47ab8f5620043e4829304f60a145f887550f9a1f82400ca4b0f560a4c13d828517e21d543d887cd80461ece49785c501dd1eae3d58a4b05221e923d8cbbf0fb11eae3e482910f5d1e963d584d10f4d166620985988e93044406a46f38f021cf2062c91b0a16031213cc279045e0c6a202c30d08090ede20483110b190a2e1db86f3023e0a2a1dbc6f306de1bcc1db87458b3a238a1dbc6f310e61edc3a487cf0fca1d1437d87710e6e00ac40586b5076e))))) (q (q (q (ReplayFast.packedGroup 6 0xc143b880330eda0c340608792806725a45268145032a019c109859a806301dc3b4813d009e01440198053006200d404289df00de01ac32f865b0c4a1b5c022848509161e0c1af8793010624640a6876d02f60672041c04f00a200cc0298031006a02144ef8653178e2464499876c808b18943038769009e01440198053006200d404289df00de01ac03681a7034a05340b9817b0eda0a744608257013a020c05c804480ef04f402780510066014c0188035010a277c0cc8243050a0b8c5ce865f0c4a023c5e2848b00ed023e047878b05c60a1409e8b9d0cbe189402780510066014c0188035010a277c329814d034e12443b9408f85c60a1409e8b9d0cbe189402780510066014c0188035010a277c2af8139099e21242538773092206cc0d34085810a1e440198035009e0144029803103922f140e9878d092a038c0a68199011e1da414680dd0b3a03c2047c1c903a61e34071814d011e00cc01a804f00a2014c0188bc5092a0a4c06e4085806600d4027805100a600c40e48bc503a61e3424a80e3029a02145e3806f00d606f420187690d1a18a40d381a105060a5c0b980450ed9074e0428033006a013c0288053006207245e3802b0f2221240158791010a02ec57581390ed10726014878d093a22fc014878d03ce038c0a68787140a1da40e481d283cf2814142876883a71dfc3c387930e8a021405d806f00d606740b9899f09fe28143b4802b0f220b8c5ce865d0cb623ac36b841d135507263bf879300561e4431188eb0ef60f7c4d541bd851a055c24a86771212069a071c0e3029f00a43c640e381c6040e015879081c7021405d80e30ed200cc029803500a200c40278bc7020604e61718285027204f62d785a30e3904e609e8b9c8207014c028804f006a00c42678849093a116a071c02915d61e32047c5ad0f2216c427b877e810b023c09c81030f1a0a4c042878309c628840a680dd09321dca06ec0e30aa1021603781030f1a0a4c0358495010a023c09c80dd10f5040e575810282731e442d685af0f1a047c3bf4103820604e4511878282731da4288808f0f220214520817302720b8c313866100de01b41428b9d066a16742d183050b2a1e4a0a1c28d0b3e292209cc15700de01ac0d084970ee5040e0cc816d020605c40f983cc820706640b6808505aa115c1e640e3919e069a047c08f0f060214275845901c6105408182f10b060e1c32c83fb01ea127a081cb9b09d611641bd81c881c70664042808f0f0613ac5cd816d0799023e042819900561e3424a808f0b3a0a4c042806f00d6154406ec6c30c4e0694068c1731481023e28884e5098e14f4274820d00e9021601484a10f1901560f38658808b25943b04029930a1dca00cc547095a023c2ac40038032090c2b8804500aa219401485a5083618ec16c82310c2e092400187cb029e27e4363875f001e1c244758563155e24d42bc837701c6175401d867d02721ce41fa8441169500a60228019033202145578028810b011400c8aaf008a015400c88650c7623ac2b182d9048615e457c82d680ab23ac00c8045155e24d42b182d90af20ddc00181dd001e1c24327823106162d0448e80dd0bd21a841c781dd089212e426f40298ac608c43848003001e23ac16c8579126a0ddc100838e8007011400c8aaf0c7608c416c824d001a26ec384864f11d6158c49a857906ee038c001844500aa175401d860f0bfe00a4147838f09720ad415c810300f606f406840298e1223ac2b182d90af224d41bb863b046209340068003088a038c02a803b008a0064327886500521fd41c78313010900a6022801910ca1c24475856305b215e449a83770c7608c4126800d000611140718055007626ec138830b050a2e3c3e3802910ad021625c8b4080ab18ec4ad88eb003208c432789ff008a0c2c43240038c7608c416c824d11d6158c2bc80e3126a0ddc00689bb00321c241c78003051e02143ab884f14e22d62001c56304620e3c4758935007a12bc31d82d9049a15e40718377001a26ec02280190e12193c1218055109e1d2c429803b15ca074c4ff8967152a0ae4425807b087e10f42e980030c1e17fc3178143037b0d0404a405591d6158c16c857901c624d41bb800d0e12193c1188a51149e17542f4860f0bfe18bc20981bd07c623ac2b1876f126a193c1188089071e0344081805482870c5418b814317f101565a0891d00aa050a09cc8eb0ac60b6449a81390af106461a0873e82730ddc384856305b208c4110838e808b23ac2b182d90bd615e400c8a7911d6158c16c85eb0af224d41bb855b0b7a1c24327863b04620a244ad838f1192092416b82e90dd604e42f2803b095e011422084b9007a0ad415c8305060e01ec2e8874f0e66146424d81908443158c22184d9044117ae00c82310bd617f428c85ad008a215a261c7570e36130a2fec55b0b7a08722f5c55b0b7a006415685ad10b9156e00c857115c6156a110c64f13b612e4110455b91d6158c16c8a170af108864e682b88403077410086f28033006447582d90442151c41e882f06821674256808f0ab508862f5864f11d6158c16c8571021a0f742bd898d099e00f42ce85130b2a0c141108b4085bf2f8c16f45eb8c7623ac25385530ab2167413889351176133c0d9c14d08b5015602a80d08033193c47585630462168c451830b099e) (ReplayFast.packedGroup 6 0xfd4473883082df171449740e784aa094c0b782c70066039c06a412188061f5441b83bf10760fd441880190b46048408f883488070efc1b78c1b106e20ec00c83cd0f7a20cc1fd8b47112e1b4c45143fb879a1ef41b78833092e20421f6c01901762a741f6894e87eb0f2c41043d386de20cc1e687bd0e0e1fac60a828282430f343de836f1066140409086950fd50f361e68bc30f450f365f483b910610f2e1de881087932a7c2c5436f91ee0dbc2dc801886df23dc2ce87070b0e0efc54e883b079a1ef41e584a707ea0f4c50287d507920dbc3f543c995460a041e4858a87a7129c1e583cd0f7a0efc41d8835129a15643ea82a307a50fd63a88c1487a71c1c3f58c1502f60a021e6c94b0797208447b87a30782171441843bf8a9e00c20dac297027101660db81b500b10e860bd889514fe0c144428018872f0b4c35b435b808e13d40f585b286530ca4357435781b20ce219dc48f0f710cd649c851d14d6001a198c7230e26140438b43158e021b02180c03d0ae90bc64318961109d0ba6035894085af136426b813885ab001c3b3821502950aee4b88826857322dc43e85de84e709cc0ec8647002506ce0d98138805300a4261403b805200ea00dc01b00521012155c01b0052102a153c01b005211da150c029003613b202cc0290036016214bc02900361aaa147c0290036178a141c029003610da140c01b005213ea133c02900360e5a132c01b005219d212cc01b00520d5a12bc029003619b2126c01b00522982091c01b0052048a06cc01b00520362110c02915e9082e0148c12840300a400d8b888027006c014801283ef006c01483d281ff006c01480fe83e700a400d895483cf006c01489cc83b300a400d81d883af006c53840bd803600a405e408b803600a404541d38052006c4f641d1805223320e4c01b0052180a0e1c01b0b9906f600d85d08367006c2e441a7803600a443841a5803600a42f841a38052006c2f641a1803600a42eb419d803600a42f34057803600a402b4191805217520a7c0290bd104f601485ce827300a42f041038052149a078c02900361f4440e86ff0f72070c3f340e397de28543e040dd8786205205cc40310a220b45fd8c1908a1020e29089f680ff150430d807480df07dc428406d80561fda035caf11011008603586b4803f00a400d864f046e21dc39083130ed62a0c18d83950c06015c03f862f071e227c15d81d11469007601e894680371cfc00d875707861cea00dc0210e9e238c015875b00421d3c2dc8aeb0ebe1cbc3a1855d0b8a1d1c2ce806d0e9600843a7801f003600741ef840113562fac36887330c4a1df43958ab3092e1cea036c06f010601b4010874f06de1c9c1e5873a80df0084306874e80db1d0c399806f04e200843a7849d00da1cbc05c875f111a191c36e85530b8a1de43a340b980421e1c3a7406f80421c143a7406d804228143a7402180de008403684850aa501b6037802100da10cc47b874a811f16542c98ac513e901b600f801b16921a5c314808f0e9602e403680b916921a5c325806f0042230c13882a1111902e603780210e5e0b3c037872f16921a5c010872b0172240439940b9804201bc49787270c96007c00e828104ca099c11b828b061a03043af408f80de008447b406f80de1d5a042c29f127501be39d83c30e7d008604280210b861d6a010c06f0eae167400f8021011e02e43c4408f80de1d5c04780b984e20a54149827f0e4e1cac1058732811f1cfc06e802901721cbc3a5808f0e661cfc03787570b3a007c00d86e500421d7c2ae80e30aa21af4361866f11d6189c2f7878f0d7e1d4c27189210e861cac1f183411522068c0eb82cb0076053412c837512f1038e05c872f00de1d5c247872b02d20a64105852e811f01bc3ab808f00de1d5c2ce801f003a154436186bb0bde21f45528b4881bb01bc3ab85bd077e1d1a042c0850e8d02e604287470b8601bc3ab859d05121d6c17180b90d7a23ac0c88742817301bc3ab859d0aa2023e246873a810b1cfc03783bf0ead01be2dc875f00de1d2c2ce801f004217143a3808f0a021d4c042890d09121cea042c75f0bde1b7c04287370b521d0a042c02b0eb6157402f80851755023e015875b0aba10cc00f802108e617bc36f8589010b10043a140778a46071c180406f810a01dc037802b0eb6157400f8021094e023c35f875309c60b54329816d098e132c28a8470811f129c45f87470e5e1d6c34888eb007e0fac39f407780ee02162dc875e80ef01dc041c5c50e8d01de3a1801f003a129c2ac891904e21ccc186835a80df01bc255872e80df00ac3ad85b90ebe1cfc3a183e300561d6c2ae801d13622764399406d95661caa035c6d90ade20ea019c06300ca166c1984031805620e2014c0290f1a040c018876500521e3403682a70ed20a843b6822f05561d84138806b05c600cc32f863d11421dda036c0290f1a00c4489876480d700a43c68103005204f43c6405380be051422d40518b1a163c2a489bc809f16f423a889b0a3e0e82022c3db0716264c4574035891e1542018c14f0062040a019c2e3173900c6037806d027a01dc3b48031052209ec3b0876d0eee1dec01983410daa177419d8305144900ce13d876d05221d84138808503320b2c4b481d5028a2592018c0770ed204f4042819900622e745a882cb05a6)) (q (ReplayFast.packedGroup 6 0x1b63f4802f00d908561d3889b0b5500162788977093605ac002420594f215ea0f1c5610cf21b4424141a18526123c0bd855110fe1d8a0cbc0130171025e04b85b282630da41f083d4810b021402f412187862dea089c7a10fd229a449e408b85c6168c2ae86d10dba26ac2bb810b07d20b5a009c70b077200bc08688251042004c1f383e90032209c17185a30e06157412187bb164e2524142817902aa203c0c881390bfe042c36e863d011625aa085c3b71396068a009c10d003200bc413882105c6168c381855d048626ac36886cb0d12260436b83b71396042c2e2880f0912004c00587bb164e0a1412382af04ad004e086801913561b44323802f0e06004c3f4410b805e1c2c412409d861a1fa2047c5a3003100be047810d0032168c017407980f2098a024c4e3032d00be047870b005e012404785c5059e047c5c3892f021a0064480810b075a0eac00380f902261a240d0809d04ee270456385cb0c210276047810d0092047c01885c51202042c1d6802f0756001c07c85530226068432384110a6e155c13883e3125e0b3c2b88a9d051628bc59586cd046e04c411b8263013a04841dd41a18226191c024808f023e00c41f185c5125e0b3c2b8803d04ee2cac0d086db11d60f145b041a1811e04345178571153a006447e8a3f0516012404785c5059e047c2b8810d153a00640d0850d03fe08143e183970fe1068601e84af0226023c02485c5125e0b3c08f81a10d52143c323808f021a15c454e828b16562da421983c50bea08dc3cd41138092023c086803107c6171449782cf0ae22a74368834106020b2c04c82d30515042e0178049011e047c2e2892f015b02b40328411085e042c58340ad800e103460e402f8092023c2e2803107c624bc2b8810d153a0064031802f09fe145c18086cb0dae16241ff88bf0a663072017c049011e047c01883e30b8a24bc2b8810d153a0064480806300ce02b401783bb02260ffc0f141e9898e29dc2a041e18696125c3944049811e106c024419780be071c5d984c70436065a0cfc011001a0ed2047c21f033e095413a826703d2087c0f083eb011e0a5c0608672811f16e401885611382249c28983ff13ea0c940478595042a2c1426784cd0af60d9c32a4297806215840f083eb0bea1b4401f427585fe0782133c785043d09564ae821f81e207a60f083bd07822454292879e81e307a400c81e107d615c425383bd171a252c4a680f083d307841e581e900320ef43bc87e683d300c41f58019080229941458571153a0fac00c85a10db623ac2bc82cb077a0b8c1e087d10f3e2f0c073c2a901cd078e4e1830083c301240f084a7129a04020f0c8910ae220fc57588410866067c56c8bbb055224bc5e1894d0a4a1efc2988a470fda1bf413d80f70516039c177807700bd067e2dc892f020102e6015805b80b602e414b80230f662f3a05cc1e100b720b440e8bcf053a016c3e481e90b8a2e0202dc29d00b61fdc0f1882d1832207454e8851092e099c1178157077a211c05c85c5094229040b9819e8173214442f8bfb0be602e20cfc1e310a2055c13a822f00b6219c54e8a7f0c8a1924343838f0c4e287c5fd819f099e087c12a426784ce0a7212fc25f024d0a765e787f703c620b460c881d10a221641de8847052e1f24199816f0fc10a5e40e882d077a211c5eb8bce84cf2bac3f041d783ae114212fc19d0c31078e25388bf108e20741de882c8327084c0c9406f828a065202dc5b90f0a016c27f851f0a42001c4fa85970d620c9c145835f090a12b4253806e80b71e1442c85b9103a043442388a5074e165419289f50652083c3fb805b095a129c3e48b9310a20d843f0892f159507462798b90838b18ac0d341bf81d21d220a7c089012206ca098c9c11471048654c802f074a1312088c14f0c69011614b833c80630fec018810d10620f343de836f106600ac41d81110faa16bc02280bb18361bc2022c3cd0f7a04443ea828506de20cc0ab802b107600c42dc810d1062144c4938595008a0a2c44d8ba906460e643f581ef045e25d42508639106a21f41d04045850a16bc0ab898b073500c6022828b00320f343de836f1066153c383803110761ffc08887d502ae08c41428266822320841fa88310b8a24bc3d183c5102101161fa883107da00641e687bd06de20cc1df883b024201143ea811107a6168c2e283fb0de2133c0988321063e145c00383ab174201fa098c3f510620fb41df883b06de20cc00c85a3008a1f541e687bd07f61bc4267811113aa0484098804d037e1092098c3bf107600642d18121079a1ef41b7883307ea20c41f680450faa17141fd86f1099e04441e9813104aa136c26e881102ae1c1c06b80e91632097c0ca826905461e8c04586d113560f140e8413183da078c18180e904bd044600c83bf107601143ea83d307ea20c41fd85c5079a1ef41b78833008a1f540ab8121077e20ec1f680190e0e168c14282e310221bc42678111060a0c8418f8517000e0eac2a0821f066e197c4f4808b0f4504462e2890505820b0c0df81c5026209540ca826f0222145c47d800684ab1284288853c808b04841b783cd04aa0aa404c801904aa0a743f5836f079a0fd44188121182a0aa41df883b0b4620cc3de82cb05da0bbc30a85c5023e18841d6883508621a54022837d09fe01d40e284c884ab) (q (ReplayFast.packedGroup 6 0x4141de80e6855315ac33282a906da0f52154c665071e0f5c11e81e6854f0f8c0364061865214a4030805e843b146410e4295852a1f4214fc5ad0aa10a5654380c0810319942b5855509de08ec03c808085230f8c47586650eb10a2e4a1834084f721ac078827b02190a061188b948433259410c8a24826315ac098427d85c615c40108578848b157c12240598ad60162139c30d04e5097645b825c8103152404042778aca0a9a04cc0990365042e2b3810a84eb302406842718b4e1c520a7c02117e501b62b1806c801b00340a741d585360752126c567076d08862d3866880230044126400f801e088212dcb4d0201089e2b58502843f14643c042138b6a23e2106cb3f036508162ed810083f7259c08641f9852a1e644b38085039507be2b4858c827704ec0fc400b801608120f2c00b1479072e0058868838b002c174406b801601aa014c00b005106ee0058a12835f002c59b41ad801624920cbc00b0cf5064e00586ce8303002c5f8416f80162d4a0b3c00b16b5051e0058b14825f002c599412580162b5208fc00b15c5045600586a28227002c158410d80161f1a082c00b1089040e005871a8203002c42e40f180161fd2074c00b10c5039e005881a81a3002c41540c180161f7a05dc00b0f5902e60058856815b002c4274099900a1e24401408187aa0f64082808080e31c0456b405b80b626fc005805b0b8d01b62d6868480b716f41564049921e017a017c00b0b8d007600e80b90016007403383230206085c0c0840f00e10076191801d00b6297c04c8274803b00744fa800b009e2b8c191826b053e0a64137818904e201b4159825b006200840c084ff0a3e001c07c802f007a0b1436885d9015a2ccc02440ad8aa21ba42438b00805f214401788588093002c57180310b0e0084431885d109e2fc442b884511661eb42bb8699024a1b4c076869d0406140c10f401d80160c8c135827104de05cc0368031015a06544e0814912a2012416482cb022a013c0c08c1109fe167400e885d109e215c3e382f109161a4c368401d9382300438086bd0d8623ac2f7846d10b2007442040ad8646234a036c06d064609bc05d895114aa084c0e5804b008e0c8c13780ad035e059a05dc32300da09bc05d814904260afc52f40bb86460b24074806d04de199c05d89f503f6014a05dc06d01732ffc02f40ad832a14644f7849b03020e8c47f870c80db01b402f409994be072c023874880db0c8c02dc06d0382016a036cab70091016e4fa8181015613f2024c2c105520b22017c00b09fe218c358826b04de167413888d48043002c018856110c6008454e804f14020e7a015c00b0e36202442e80cd019201e200cc2370c86089a009c7dd0d721f12005c02b00b600bc024806d0032004c145854f0fa60f745a788f5046200c4368863d166201f42dc80ad01321e84143895d0016108a056c5b90056016c0178013051625745378b6d104901264708aeb0091026602d8099005e09f202cc4bf00b212f204cc05b005e0064009828b15e614aa036c0b9003200bc41140498056016c01788270056016c017801900260a2c4118b4f0f76262c47a86d10c8e1ab4080806c803301241dc80b9005e00643e9811f032d006605c802f0f7605bc3d0829100260a2c169810d00320c2c381856315d61c2c17f8827104a01b40188b710d2a05ec0aa86470a16283c32f86dd09b60edc091408f828e0792024c10d011e02e201fc1c50375004e0568049002600ac02d802f007e0c74060801901322c5c41240ad8056016c060808e813300fc176809901a202e204cc2ed0062208c0098049063a01b401580c100b6006401e887880271c2c009803f00920c7401580c100b600640788b8314d220a441387bb101e2cb424889a08027026401f804901760c742a7802b0956016c01787d300260b8c5a78113015902663858099017102b6060807c8133252c017831d007e209c59687bb101e00fc0178827092201244148b4f0182006453489a0807f0bb405c803f094214645f685b916462ea409781ef13ca150c1d181ad090100fe2b88049006202ec18e806d0032047c41183dd0ef21b6c4758aeb007e1f4a024c0490e16012405c802f013202b4068c0130b8a0b3c3e940ad863a01b4024810d003202e40178099061a1c0c25286e70fa603441404099809202e4017831d0132209c28885c509422aac23d80e708f9026602480b9005e1eec412831d00da043400c84610b8a004c3e985a30d2a24bc27f809904ee0bbc27383ad08621504056820d0649039e0c98a9909990126060802b00b600bc5a783dd0062158418e806d003229a449186db11d626743e9857905962bac02488e101ce0262024c31d157a0122192c38b06fa1322162c9470aee0b8c3eb416d82da2cd4162431d922a00ac02d810105ff00bc2e2811f1202004c3e941018a4a0402176c02f01710b1e11880cb0bea2dda0d9c28b101101f600c886480f30db41b481b2803f01f403c400191fa08dc00f800103910b0e11a81bc855f0c643a041c780be071c1bf42a981d20352151ca8303e506fe12c846e8207166c0df82c8802f0b8c140822f002d02863b580a1013e040a14ec4db02790a5e21980c5051d09d60df82c0806300c441c881107862082133c5bd0dd9098e21f81bc84ab0464521421f80ae0c720f1c3e703c5) (ReplayFast.packedGroup 6 0x94182816f0b1606cc36e86db000626040608921021a1244059850502ee0964018823f09dd0096029857d022a01f40f280b90202009424284a900ea05cc0ca8735029217bc36f899703660b24084842c80eb1a2c21640258a5a116c0f580750352058401240538b7a01365448b6b0652187a00fc01f0302031c026816300bd0136267801f030200bc002849b018e034c06a8995009a005c02984790d16020c16f842a80a7133c00f81810936014c23f404d899e00bc002801f0302126c06380d3075a013409480d50a6a005c208842c81ab126c069806301ca01d429f83ad06a22652069c51d01ca29ac00383ab13e214fa063c01f17ce0602041c38108f20954137407f80ca0bf4181816f01a500fe128826a803f133c00b8a1b005d005e002802f002e0eac00f851b00ce1f344e48bdf00bd007e017803f0062034432c85c30202007c03e8565002e0eac1c683db099e02e40f2843b00fe102407386f703660c2c04182cb05ee07b4060854504622d9c24285f50d2219442358ad3056a0d5406682b08107133c017803f0b8615fa03fc43b039a040c02386f70365011e2b2830b0b221b6c3328131055100fe0178017075600142678181008e103401f404780ce146c24d89e70a7e0d6c03a403f805e04040028017003e060405c807d03ca011c21380e7087603a426b84d9022a15941c683db0206034404080310bea00fc1e280bb010a0a6c054819a80e70a6c039403f81d201f458481150aca030409789ab046a08cc0d688af0da61024187869d007e00a41b684c0808f0f6c03e8115035e00c4023838d01d201941ed84cf01061b6c47589ab01820eac03281970152021451283bb114e01fa041c10301d2133c1268347060a0c3c0d182d701ae0ff41c38197010a289406a816d08bd020636886dd01fd007e01780170756019c00284cf0b7a084c28f81810b3214ec254804700fd005e0178017083e10841ff83db000a040408184cf0062103c3e684110ad601f430d80810cb20734114854109fe147410b821b017210ec13782690152020c05684d3003d020e05a805e8103133c30d807d000a04040c080e9022a020c05c81e5122e06bc36d80c7042e2ac200fc08103660c2c1548a66802f0f6c002802f0202040c267801f030202b410985c30062134c26a807d0ad61bdc27b857f03660304165830b046204d400b404b8cb2170c02f857f031e07c457d401f800a133c00f804b01d608b44ca40eb800e01860558b068097001401786590b86133c0cb80a900be01845ba83810c35007e00283db005e012c0038083003e01f40f281af02de01840548196816b052c0c1811280c309bc0c5805e809700bc267800501d20f6c08080630156012c03083fd070e02d42de83290b2d02d605c80e9020201f408a81e5035e05bc137826b02e603ac05a86d113022afc242805281d704bc14c806f08bd018607c83db0206035c09480eb05ae04740b7832b036601f405e8b088097001405580f9005e03a41ed81010206012c06b812901d60b5c08e830502de01840d9807d022a0b4c05e88ae8097126c0e883fc808f012c02383fc8107126c19a401f8652020a002c031000a007c07480818dee00ba00fc0fb03b201f406883e3020200f42b8856b000a0acc08184cf028e045413d801f03ca12cc4ca834501020b5c3c782e70da203b406fc67101be0ed2040c5090ad602f413b84090dc1007e2b88115028e01f41f184d90ad603c408184cf010222bc4d480b905ce1b7436d899505ae19c432386650aaa0d1430483b5003e01e454540fb83b201f401e80f10202040c26781dd03ca12c407d82010181077601e81d900fa03441f18571099e077407d8147022a04bc45741dd83b203441f180050566040405c808180fa13642b880f10206051c08a88af13520b9c36d82d70c1202020ecc005009e00ba0b5c07b076905761da8343001904d64eb85f5088612e425b81e70c61005e32886dd02d5001600281cb018203c40d9830701a2040409a818101d21114001865d0db6005c001864509b2111416680f1060e040c17c8173043e02e40b3843b02fa15b41408639012205744ba401781d203c4081807d022a07641a3863d002d04d601881b3000a030416681cb01e20c1c03586e301a2040408184cf041604d405c843b09de071416382810bea0e743488639012219440bf817d0d1e0ad40a681dd096a0b3c269844b001a04e4235835903450b3e48f80ac826b082c0cc81b3000a030416681cb01e20c1c03586e3005e04040818461134e01f41678b670ada17d41ce86db0c72194434782b503ba04d4269816a859f06cc00280c1059a03c4183806b0dc604040dd84b912ee0ad40a68b0b0ca1082e0d9800501820b34078830700d61b8c080810d0422082c05c8977029a1a3c31c864d181e15b2108c10d03660b3437180f1015a06ec2144005805e001427b818082d70adc15a80cb019212d40db81390b22101c0d1400583661b8c08084cf000a28841678921021900160b4810d02d601ac0d986e301a200bc08084cf059e126c002899501d20b4c01883e3070208442ce85bd051612c40d742cf81e202e4105c43b171505760ae861d04150b1614d86f903a90b06086849101cd00fe101803e81ff03fc1a342bf845e06cc00e80f08067018c0478032856306dc0dc8028855b)))) (q (q (ReplayFast.packedGroup 6 0x2c2041c63b11961a1c03383c71006121c2198083071e055c1c48256818f031c44540d7813e004a058c231059a26cc4ad40a58b4e2bf440287db03e6162c0ff81fc80b3015427b87d30b4e0a244128059104e0aec24385510d7a1bdc5b387fc80b3015441284f70fa6029454a8a110ff9004e59d801300b21bdc2d380b109ee0f0c5bd820d132e1b6c40b87d1040a10ec5b340d3900a12343fd40b18b4e004c02c86f7104e2de44b186dd0bb213dc3e982890aa212344074035852600d202cc49b0b8613c406b401380321bdc27b86e30b4e016405180e315ae1af435d864f0dae004c42688030fb22b9c4cb82cd04622d9c25d82b4802718ec6018013086a15b454240a3810a065a02cc5a7105220943fe87d3101e10d414484930aa22d9c35e401f83fe036200cc01f00fa051c02c805501e213dc060822f039612bc06880ad013e02e421986f70366019c16680310bea153407b801901b60b1c328864102fe049415a89bb019a028c09b862d0c09016600f807d0b8604040158b99003e06ec03e81010aca0014078814701a2040c37b81b300d600c41c789410a9a17d432286390c6e1a6c27b80c103960b345138ad300a6228402c80cd0a0e072200fc01f00aa02c459d405589ee13942e186f7118e015417d8424816302c40188567003e13dc0e584af0dee28bc52280d301961fbc3f884331281034e2d381cb0d7609d42a883c317ea205a065c5a70ace1b5c43e808f147e25b4130846908ce119412e40b1803e027e2728511098e01562e189e300aa1602047c5a70dae21f412682a2803f2cec06986f70dc628bc00f87f30fe2169c21d83470dba17d427b8a44803f03ac04784f101a600c437b86e3145e106c2d384f7148a027c2a88485003e0f0c5bd8989147e1b7431e85f508c6116c6038804803f1b8c38188290ffa209c3e98b7915c20b344f580b113121b7433180c9019603340be801f0b75027e2d386e30d7a1aec04f863b0dae12a451f845b1686280c5be409f8b4e1b8c51786bd0d76039436b887d0a96093451f88fd12da09845418b430662000409f81a515ba027c22081bc81d702d406980310dee13dc52281cb13821b8c51785a701ca09d41e18551078e031c3fd838f128225fc16686450db618e42038409049228fc04481c881cb1b8c35e86bb0dae28fc5b78b4281a71bdc5178b3b0b86034c278849b01af1acc4ca40d3806213dc05a85a7148a072c37180d30aa2121406b863b0aa21b8c06a83c3071e205421a844704b6201a06bca450396191436d82610eea28fa06ac8250926203a069c27f0b4e118437186bd0d761b5c43e824d01a6152c54181f3086a2d52069c6e3071e08dc10640c7951a1f6205ac7e707861fa2052c51109ca170c1c98be10cb2161417a83ad1556128c0f4408f89ee072a045c287050a02ec042810c81071edc042879c81031ea404287c280ff0cf4447833880eb09fc1c140678ad20fe2031c7b9010a1f9a02ec2330585014e2b780cb0611012e02b86a6808f057c0c2890b04da06c408b820f065d00ae023802b0172196427c804a808f00ac05c865909f20fdc2e1804709361b22023c05d005602e4018865909f2170c2b2805301a201ac25781bb128218e42fa869b015a03c40d980050206090c02381cb144e018c27f851d01f20162031c4f90b8614f4115821080bb196427c85c305e5011e24284a3082e0432015c501087600c40688659039a0f6c2b284af000a040c02e85f50ca21a6c25e8bd306da1bdc0d9830b008e06e4204802a80831224020405d8cb213e42e182f30cb206cc118805381820bdc2bf402b8366040400284bf036e12f4081805906d600ac1688681005100fe1f18a3880670c64286817f079100960018a7c803f255c0de401784860a340fd400d805e060400b84cf1435001600b802f099e286c0c0802f003e0014029807d03ca00fc00680830049003601f84cf002e00bc00280530066040450d80e909ae136400f807d03ca02e41d5805d001a116c22f8531071a019c21d810301a20dec040898108d60d4c3e683a8801b133c0178005002e007c0808a1b01d2136426b805d00a600cc03e81e50172017c0a6805300fa04cc0b08165021a0304097828501a20e3421d8103010218f44c0824f08d600341aa80e680bb02e4242805f057a0b0201fc4cf002e00bc00280530066040450d80e9003e01f40f2805d127e00962678017005e0014029803300fa007c05c8101007e009202ec05300fa019c031403f87fe001c08d811904d609bc0b989a1090a116c0d5806e806716742be8114804b007c017800500a601f40f281010aca02e400b8103099e00942ce85c301d2020c00380b50066121429c84a9021a01d40d9805d0182088c01f8ab704de00c40b98b65011501760528196807f00fc0a4805c807f1a2c215403381d2014c03e845b011e01d40d98033156e07c401f807e816b014c03e816f0169020e2e180e90b3a014c03e8083063e02d603a81b28107170c074859d00a6020c03e4025803e00bc002805300fa079400b8101099e15f40748115004a018e031808380ea06cc02f81c115ee062c50580a9016901d616989970db623ac018834101a1018e031805300fa1594182831f0b1606cc36d800301820b5402f402580a615f408a80e900fa079408085650172040c00380f901ce) (ReplayFast.packedGroup 6 0x69c1ba83710c1604c41da40378e061eec171848f006a054435e86bb0d8a0f9c31d86d70bba058412680370121006e381801b0fd100ae032841100c1000e0c0841b00060304037807c800700c40098445022a000c37a87e301f61f6c3e787d1091a0c2c45c806d0d7a1aec362813507ce009647586d70bba062c3924003822a009442d80eb101a207c001848d1419009608a8031004a044407780b102660394118848d0aa21af435d864f0dae04dc02989cb0c02033401581a4804b045410681971652000c35e88b9091a123c012806281f30f3c07c406f817203440d980e900061b6c32e82d90462040c08a806f03ee0c2c4cb808306720474286825e83171c441a3803a830b201401a87b680cf019c07b4183891e12343dc4181937e00ba0bfc2d702720f9c06d417d8a6a10aa0bcc40903dd00960018645004a11944bd40218042240a015c0210055023e010808e80670084019403f804200fa0bbc021051501de010829080030084000400b8042002a004c00900ed05ce01081c482e30084180416f804210e20b6c0210d8103b601080ec82cb008415540c5804203120b1c02102f10586010822082bf0084123415d801216fa0acc02104c9055e0108ba282a700240d74151804223ba0a7c02104b9052e0048c188287008451f413f80422f4a09bc009029d04d6010886c8267002456d413180422a2a08ac009022904a6010878e802b008400a412580420c6a08fc02110e9047601088fc823700842fa411980420e3a08bc0210e31044e01089228223002438f410f80421622084c0210b1503fe01082b681fb00243fb40e9801203a207dc0090fc103e600487ae81ef002441640ef80122162075c00910cd0396004881c81c3008415a40dd8012214206dc0210ae9036601084be81af008425e40c7804215da05ec0210af502c6004880a814b137414e40578012047a00ec021090e154435d86d70d8617bc00e86bd136e10cc34388eb013e1b142ee805701fa0c44436811100fd015e01084870866031400e801700ae0b9c31a80e111dd027e01084dd0aee076c22740958042121c45c86bb0dae1b0c2f786bd0b3e025416e86ee812b0084475859f05b6121c21980c5136e0a3c0e983908123008445c86bb0dae167c085813905ce1bba01bc03702a60894087824f067e08d409385fb012902261268277017a0c3c1ae4083804203ba00bc021052d004e00b80d100260ab200bc9bf0027005c06080130116072a02ac009004203a4229886f0015004e02a80170172034406080ad010600c402d80050202020400940838012008400b80ad00aa02e421980d1018203a408180e7032e122408a8083045e03c40428031021a0f8c15040838012008406080e9022a04bc04188f30491020e01083b1128609f2040c00904620afa03cc3f1069901be01082eb07e60244474401d8042143410340178012015400b87d3104a20b415d8827090e007441785bd00de0854106800300e31af414f406f85121f4a00ec8270fa60a240048021105a167c243870311721af436186bb11d617bc36b8a51018a0074038828e803b00840e78030802f00240108055002e00c402d89c100de214401e801d0b5a00fa00ec009052a2f74118801d100501be0108055002e016c4e085bd052a3014033803d032e08143768215039629141068a5305b20ecc140401781ba019c00b859f16bd005e02a8a85180a019c03c89fd0d7a1b0c35d85ef0dae21f40cb83c3103e0084475876f14a2301434388d10866031414782790fce0214018801700dd01e61e1881680e30934018406f80420f8c2cf88b9062a1af436186bb09ba23ac2f786d7018a09343c7828e80ab00240108055020603a405680c101a201bc018805b009e0f8c0028101037606cc073819305b215ec36886d30d1219c4229844d076a05440ac836506c60244044807906f20572037c0210012015406880c1015a03a40cb807101e208bc0378187000a06ec0188115007d01be0568071021a0024078807d01d2040c03740718012008407380e9020602140868031092e0f8c08a82a080df051c141405580b20152033c009165d015600480670fa62094417882d0512167c407849311721af431d8245000620a43fe818700aa2c9c4ba87e880cf00240338a8505120f0c0c3881d102a207c37f87b90042167c24a815702861af434388eb0c76293c528876f151e092c09c801103ad019e0048021032e2a141e1881d102a081440f803d086a167c44987b9010a1f9c117803f006101662de821c80ab144454a8be100be05c40c78b62804300240104041843201bc4b2401990061ff44ac87fa8013002400c802e80572e8c131838e803326fc004c0090426006400485b70dee103c556867f065a28745834019934e0022009c04101cd002600980d100120ab2009c9bf00130064009807d01a200ac02a84f7015a030404f80b908661bdc0d9806704620b34004854d021a190404288a1017500ae009807d020200ac00c86f70366065c27b80850182043402c8a290159016621a89e080272cec00c801300b20f0c06b83c700aa13dc2d3808300e2031c0cc82890aa2020404284870f4d020e00c801300b20f0c06b86f70062169c033805509ee12bc35e86c30d761b1431d864f0bde1b5c2ee824d014a08844e581a70c561f4414480830616)) (q (ReplayFast.packedGroup 6 0x227400e8187007a05c4102845507d202240bf401d96aa22e435e86871652234400e401380060a942428c05115a06245044001832e0004028886b006a004a028c001010a00e2021c0470005004e0098042805b13fc0134013800600b40008013168a011e3528964805b00b4021c001007309fc05a402d800226fc0518021168900ae14987ba8043000c10c8a2500560cba009c00305320214016804700bd000603380130002007e24d800300332bbc02f40138026000402c89be8027004c01e81150032197435e86db0aa2038c01c8043032e08144df80d50e4a02bc042803108360f0c3658a2f103e1f9c326833706720084084801f113d006601e868711d6031c1d782d3100610d400c404385a600e63fd84931005004e02d80310072038c1068013054e20ba009c03100b6045401c80e30aa21af4475820d0e4a1b142ee86bb0dae12bc000846111ea004c1f1857312c60c2c3988337072a07fc0254039830e0002003c0c907ca0b44046400180ce00042428007008600e2000c1970002001c0288b290062083415387bb0fd22bcc2d682371101014625480438cae017a000c001006b099c4df402581e6000a003cc0500e2000402d803d11d608342d687248003019c0018031022a0004003885b101a0b4c01287f9145e08dc44087cb0bee218421d8177105d009641783e300da1214247805d0f95001e018811500a228bc00388050fe20b4c11b882707c60d040bb8b090d96193404784bb022d001e0288a2f00620454000805705a6009400388b900861b2c1a087e9105208dc5c7402580060b4c22284af0bee009401a87b50f7608dc1a080cb0d95015e02887e500ae2d0c40380d304e1015e00180510fca1bec5178031022a00042fb81850f6e00e43fd86bb1102068415c86d70a9608e411d814f0a1a093412c4051800600c40008051100a209c1f1806d090a0f1c02e82c50f51014601881150002015c0288007117200d4242805d163e1eec1f18b0880bb000c0b488bd012e065a028c00300021ff40288169117a12a404b8682800f0c2c35e86bb0d8a001c47586d70bba1c9447a89cb068e004c300871106ee2f1a02bc003006204540008445095e138c2fb8051004a22e401a84850f76116c1e380410f2d009618582d30d7a1b1400388eb0bba0d0439288f50e060092028c031022a1bec3fe81850f6e0f8c35e86bb0bb2123c0a8816d0cde1b5c17282e7139609340b08091033a078c1ba860f02d6033a021c6d710fa050c1a38465168601d43f940398306205c24c87c2804b1c441bb803a800f0c2c09a400180ce00042cf8b3a8003010c01c8a2f0002212c42988030e1e209460280248003010c01c8a2f0002216c417880d0ff210cc24382d3046e05dc2a886bd0d761b1409a868711d6193c00a887d0bba027c4b080e101fe04ec46e4001808600e4517805100021c4c0324001808600e40288a2f090e22e435e86c30d761a1c47585ef0dae21f446882db11620004003806300b9014651788050df61f942438057117205540bd81a10d7a1b0c35d8135013217bc36b887d002e041c028405d8fd218fc11b812502c9010e08a805d00730374077848701ee03ac05885510d7a1a1c09980390296117201cc01b01ba03bc24385510d761b5c1a384330d8617bc06286010d8a177435e866f0d0e03dc08887110062004c085816f0232069c2fc869f047e070c270834900720dcc021405d822a0174425885310061c3c5738825004a1c040428a18804b154403686bd0d761b1409a83f10049017602e885b105e2034243806d07c600c202ec11500ba1c4c4028afd00cb209c602806385a6154403686bd0d761b1409a83f111d61b5c2ee82db0e62265c04181b5066d017608a8433090e154436185ef0d761b5c45886bd0d0e23ac04f88d1136e02440184001802602544e587ef15da08dc189897b0002055c0504057900a1bec406801d1005006e121800280270c5c0bc40038006072c009808b0181004e001828903f1001e47583ef1346005a001c1970026001c24d89390006146402b89f70036281a02bc013000e000c24d805d01d204bc02d8295010200c402b810507be057c0a68384800f065c001805d01d204bc02d8005020200c403185bd009e1bb400383e301a1018e001805b00ba040405c843b01d204bc14a80810062015c0bb80d080bb000c4df85bd081e26940cb8003137e16f420c400781d202f436580b9087605ca001c0130006060400381970037104424d812b014e017c54983850046051405f8781013603d40be842c800f004c24d851d0319000e01881810026000c00d80e9018201f408a812f00ba138c05c810301d209cc078802b1502071c003405d8172040c0748101000a079421d811f0da61b2c34e86d7027e089c06b824d122e0d1c101836d07a2069402e894480c31704087403781560c84135401b822a00c400d885b01d61f8c171881f091a05441f1882e80372d5c08a8031003600dc07788170f860b8c24c815107c6209a01bc01b006206040338197022a106c057803707c60b8c0a883c30675006e59481150062060400d80e5091a154435e86bb0d8a18ec36b85dd02c2093408586130c6603e40cc8115083602bc042815d01fa03dc03f822f05c2049a00dc197010a006c1e186ff04e61f9a00dc80f0036123447840538122) (q (ReplayFast.packedGroup 5 0x4b41a9800901660402007c001022a02e4056807d033202140788031001e10242038001006e0344056843301ce064c2448033034a069c30e8011161a2a42008c039006e1374052812905ce1b440bb86890472005c45a400f806e000406883e3010a03c40cc8433022629ec36e86db09ba136c344811b11d6005411c8129001e0044073848908a1001e0008037007200a405d80ad00fa02e4003810d02aa122c0d9830b05a6045421980d100f200c41f1834102a6299436a850b0812177409140298002001c0c0841b03660454056807d015e008401b8001017204340b1830b05a603c413d81670d2a1914323850b0c9e197c1ab889e800f000401e80b9015a066405d8031006e00e400080d100fa06cc18582d3022a10cc0bb83e3068208fc11e815314ca1b4436a850b0a1a102433885dd000e06940d380290c3a02941a48055076a005c05b8068807b000401b80d103660b4c08a80b9015a10cc042806b02ee00c201dc001006e01f400281e514e500e60008102806f0004074403580be071c01a847103e90006000819680070104001403597fa000a016c219000500ae2fb8002804b0754001401b944a000a007c01b001d007600d82408033094c00140178036056a009c29b000500060008013009e26fa009c0671676000c0098017090a006200bc0030026005c24d8018802f00c4009801d088a0454012886b0aa21aec43e86d70d8617bc00b87030f76203c3f48827013a0934157817b02ea22542a5823b037d009600180310002004c00e8115053601cc27981d5008225944fd803704a62b240a4830505960dfc01286dd0db6176447588b9068200aa012c10902422b8200ec003054a009200bc01b0aa21aec36b86bd0cca23ac33785d9015e000415983e3033e2a441a081df049a04a400b811d02b200ec0f1837506e20ed4098807b0125005e2a886bd11d604a435d86d7049a2a441a081df07c619bc0cf866500020acc1878b1b1396014a009c0671676045400980e3003a21ac2a886c50bba1aec36b86c30bde1af447589bf08360004018802d02a205b40b884cf03be005c2888048802f2d5434388d11652093400b402d815e0f8c1f483e70e0620943f4889d049a064409c830d022618640848127008900764df801300622cec08a801d0086000c14d800103aa27ec0548219008200dc18287cd04a60eec1658999114e22bc4558b290a02081200ec003022a011c38083e307ce1c0c3dd88250056209c0aa81630121005e17380168027019c0188115167600742428c05002603541f183c3030e1f9c01e830d005a24aa00ec085033200e445c86bd0d761a1c47586d716aa) (ReplayFast.packedGroup 4 0x6007c0c0800300b200dc0008005028e045403e800301e2034401883e3015a039c0c9800714f6036c495840708121b4427f86890c8e002408081e10e520434242802680130004001819301ce001407880ad08c212bc0c3804b021a09ec10484970a961132003c001006e001408a807d000603c401880ad099e00342688511030e09ec0038407081201240008037000a045407880d100620f8c0018461036601ac0a988f500961b443238208800f000401b800901a100160018043032d000e01b8001000606042de821503660b4c05c805b020210ec002800b0d9601340b94003800200dc08a803101a20f8c00382b30006111403e80b9001e040400281e508760184548892b007e102420386d10da60c140a3830d061e19c434e801b034a067406c80d7017619ac0a0836906da007404383b5078a0d3a007c0070006138c01a4007800200dc0188003036603441f18115007623d4015802f0da2043432381670042065a001c197000200e401b8007022a02e4056843300fa0604007810d091605540b180d100f200c41f1800301e209ec0a3869509fe07942858193002210240d3813d02520b9c36880df01d90046000803700fa002608980770db5000e00080b9002600b4054801b004a000c01187cd01860eec18288870032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458344 : (runProg 6 (evenMask 217) (s2458344,get4 s2458344 0) p2458344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h96 h100 h105 h107 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2458344 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1122 7),Z2385,Z3424⟩,⟨(R u1 Z385 1),Z1383,(R Z2645 u123 123),Z3757⟩,⟨(R u7 Z697 7),(R Z1531 u96 96),Z2817,(R Z3916 u100 100)⟩,⟨Z921,(R u70 Z1944 70),(R (R Z3207 u122 122) u125 125),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4114 u106 106) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1164,Z2464,Z3501⟩,⟨Z480,Z1410,(R u120 Z2678 120),Z3816⟩,⟨(R u32 Z745 32),Z1572,(R u120 Z2841 120),Z3936⟩,⟨Z974,(R u71 Z2000 71),Z3267,(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4141,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1237,(R u57 Z2505 57),Z3570⟩,⟨(R Z577 u108 108),(R (R Z1476 u89 89) u125 125),Z2726,Z3861⟩,⟨(R u1 Z809 1),(R u1 Z1659 1),(R u120 Z2909 120),(R Z3958 u106 106)⟩,⟨Z1041,(R u44 Z2236 44),Z3302,Z4041⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4161,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1344 u59 59),Z2594,Z3617⟩,⟨(R u6 Z648 6),(R u32 Z1493 32),(R Z2777 u56 56),Z3885⟩,⟨Z875,Z1803,(R u57 Z3111 57),Z3979⟩,⟨Z1079,Z2334,Z3372,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4087,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u7 Z1129 7),Z2398,Z3441⟩,⟨Z431,(R u32 Z1388 32),Z2650,Z3778⟩,⟨(R u71 Z714 71),(R u32 Z1537 32),Z2821,(R Z3922 u109 109)⟩,⟨Z933,(R u70 Z1950 70),(R Z3232 u59 59),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4118 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u120 Z1193 120),(R Z2482 u108 108),Z3515⟩,⟨(R u107 Z510 107),Z1417,(R u120 Z2686 120),Z3825⟩,⟨Z769,Z1578,Z2849,Z3944⟩,⟨Z978,Z2005,(R u32 Z3274 32),Z4026⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4146,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1292 u58 58),Z2548,Z3577⟩,⟨Z590,(R (R Z1480 u89 89) u125 125),(R Z2750 u125 125),Z3868⟩,⟨(R u65 Z830 65),Z1701,(R u57 Z2925 57),Z3964⟩,⟨(R Z1051 u69 69),(R u44 Z2240 44),Z3317,Z4046⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1370 u89 89) u123 123),Z2613,Z3629⟩,⟨(R u70 Z667 70),Z1499,(R u120 Z2783 120),Z3898⟩,⟨Z886,Z1860,(R u57 Z3118 57),Z3983⟩,⟨(R u70 Z1093 70),Z2339,Z3378,(R Z4066 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4104 u100 100) u109 109),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1146 71),(R u107 Z2415 107),Z3458⟩,⟨Z440,(R u32 Z1392 32),Z2657,Z3786⟩,⟨(R u71 Z723 71),(R u32 Z1544 32),(R u120 Z2833 120),Z3926⟩,⟨Z942,(R u7 Z1976 7),(R Z3237 u59 59),Z4011⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4132 u109 109),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1223 57),(R Z2487 u108 108),Z3534⟩,⟨Z528,(R Z1427 u96 96),Z2701,Z3837⟩,⟨(R Z789 u96 96),(R Z1585 u96 96),(R u120 Z2890 120),Z3948⟩,⟨Z998,(R u44 Z2130 44),(R u32 Z3283 32),Z4031⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4151,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1306,(R Z2565 u58 58),Z3593⟩,⟨(R Z602 u5 5),(R u32 Z1484 32),Z2758,Z3876⟩,⟨Z854,(R (R (R Z1741 u97 97) u100 100) u106 106),(R (R Z3074 u58 58) u59 59),Z3968⟩,⟨(R u6 Z1065 6),Z2278,Z3321,(R Z4051 u100 100)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1375,(R Z2619 u59 59),Z3710⟩,⟨(R u70 Z674 70),Z1514,(R u120 Z2790 120),Z3905⟩,⟨Z897,(R u6 Z1915 6),Z3158,Z3987⟩,⟨(R u70 Z1100 70),Z2346,Z3385,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4108 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1153 71),(R u107 Z2427 107),Z3472⟩,⟨(R (R Z469 u73 73) u106 106),Z1403,Z2667,Z3801⟩,⟨(R u71 Z730 71),Z1552,(R u120 Z2837 120),Z3930⟩,⟨Z951,(R u71 Z1993 71),(R Z3261 u125 125),Z4016⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4137 u109 109),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1231 57),(R u57 Z2497 57),Z3563⟩,⟨Z548,Z1453,Z2707,Z3854⟩,⟨(R u1 Z802 1),(R u32 Z1610 32),(R u120 Z2902 120),Z3952⟩,⟨Z1022,(R u107 (R u105 Z2211 105) 107),(R u120 Z3295 120),(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4156,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2588 u113 113) u122 122),Z3613⟩,⟨(R u6 Z635 6),Z1488,Z2762,Z3881⟩,⟨Z863,Z1758,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3974⟩,⟨(R u6 Z1073 6),(R Z2301 u41 41),Z3333,Z4056⟩⟩,⟨⟨(R u1 Z370 1),Z1379,Z2639,Z3737⟩,⟨Z686,Z1526,(R u120 Z2794 120),Z3910⟩,⟨Z905,Z1926,(R Z3181 u58 58),(R Z3994 u106 106)⟩,⟨(R u7 Z1113 7),Z2371,Z3412,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1124 7),Z2390,Z3425⟩,⟨Z421,Z1384,(R (R Z2646 u113 113) u123 123),Z3763⟩,⟨(R u7 Z700 7),(R Z1533 u96 96),Z2818,(R Z3917 u106 106)⟩,⟨Z925,(R u70 Z1946 70),(R (R Z3209 u122 122) u125 125),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4115 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1168 32),Z2465,Z3509⟩,⟨(R Z496 u43 43),Z1411,(R u120 Z2680 120),Z3817⟩,⟨(R u32 Z751 32),Z1573,Z2845,Z3937⟩,⟨Z975,(R u71 Z2002 71),(R u32 Z3268 32),(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4142,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1269,(R u57 Z2506 57),Z3572⟩,⟨(R Z578 u108 108),(R (R Z1477 u89 89) u125 125),Z2742,Z3862⟩,⟨(R u1 Z811 1),(R Z1661 u41 41),(R u120 Z2910 120),(R Z3961 u109 109)⟩,⟨Z1043,(R u44 Z2237 44),(R u120 Z3304 120),Z4042⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4165,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1345 u59 59),Z2598,Z3619⟩,⟨(R u6 Z651 6),(R u32 Z1494 32),(R u120 Z2780 120),Z3886⟩,⟨Z878,(R u44 Z1807 44),(R u57 Z3112 57),Z3980⟩,⟨(R u70 Z1086 70),Z2335,Z3373,Z4062⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R u7 Z1130 7),(R Z2404 u43 43),Z3443⟩,⟨Z433,Z1389,Z2651,Z3780⟩,⟨(R u71 Z717 71),(R u32 Z1538 32),Z2823,Z3923⟩,⟨Z935,(R u70 Z1951 70),(R Z3233 u59 59),Z4005⟩⟩,⟨⟨⟨Z161,(R Z4120 u106 106),Z161,Z161⟩,(R u120 Z1202 120),(R Z2483 u108 108),Z3519⟩,⟨(R u107 Z519 107),Z1421,Z2688,Z3830⟩,⟨Z772,Z1579,Z2850,Z3945⟩,⟨Z979,(R u120 Z2045 120),Z3276,Z4027⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4147,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1293 u58 58),Z2554,Z3579⟩,⟨Z596,Z1481,(R (R Z2751 u113 113) u125 125),Z3873⟩,⟨(R (R Z840 u89 89) u113 113),Z1707,(R u57 Z2927 57),Z3965⟩,⟨(R Z1053 u69 69),(R u44 Z2241 44),Z3318,Z4047⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1371 u89 89) u123 123),(R Z2615 u59 59),Z3635⟩,⟨(R u70 Z668 70),Z1500,Z2784,Z3901⟩,⟨Z889,Z1866,(R u57 Z3122 57),Z3984⟩,⟨(R u70 Z1095 70),Z2341,Z3380,(R Z4068 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4105 u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1148 71),Z2416,Z3469⟩,⟨Z442,(R u32 Z1393 32),Z2661,Z3787⟩,⟨(R u71 Z726 71),Z1547,(R u120 Z2834 120),Z3927⟩,⟨Z945,(R u7 Z1977 7),(R (R Z3258 u123 123) u125 125),Z4013⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4133 u109 109),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1225 57),(R u57 Z2490 57),Z3545⟩,⟨(R u44 Z534 44),Z1428,Z2703,Z3839⟩,⟨Z792,(R u32 Z1589 32),(R u120 Z2891 120),Z3949⟩,⟨Z1004,(R u44 Z2132 44),Z3291,Z4032⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4152,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1317 u89 89) u122 122),(R Z2566 u58 58),Z3595⟩,⟨Z609,(R u32 Z1485 32),Z2759,Z3877⟩,⟨Z856,Z1746,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3969⟩,⟨(R u6 Z1067 6),Z2280,Z3323,(R Z4052 u106 106)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1376 32),(R Z2620 u59 59),Z3712⟩,⟨(R u70 Z676 70),Z1516,(R u120 Z2791 120),Z3906⟩,⟨Z898,(R u6 Z1923 6),Z3178,(R Z3991 u100 100)⟩,⟨(R u70 Z1102 70),Z2348,Z3386,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4110 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1155 71),Z2435,Z3488⟩,⟨(R (R Z472 u73 73) u106 106),Z1404,(R u120 Z2674 120),Z3805⟩,⟨(R u71 Z732 71),Z1553,(R u120 Z2838 120),Z3933⟩,⟨Z952,(R u71 Z1994 71),(R (R Z3263 u123 123) u125 125),Z4017⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4138 u109 109),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1232 57),(R u57 Z2499 57),Z3564⟩,⟨Z559,Z1454,Z2713,Z3858⟩,⟨(R u1 Z804 1),(R u32 Z1611 32),(R u120 Z2906 120),(R Z3955 u100 100)⟩,⟨(R Z1025 u5 5),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3296,(R Z4037 u106 106)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4157,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1322,(R (R Z2589 u113 113) u122 122),Z3614⟩,⟨(R u6 Z638 6),Z1490,Z2770,Z3882⟩,⟨Z866,(R u107 Z1789 107),(R (R Z3104 u108 108) u122 122),Z3975⟩,⟨(R u6 Z1074 6),Z2329,Z3335,Z4057⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1380 32),(R (R Z2641 u113 113) u123 123),Z3739⟩,⟨(R u7 Z688 7),(R Z1528 u96 96),Z2796,Z3911⟩,⟨Z907,(R u70 Z1938 70),(R Z3183 u58 58),(R Z3997 u109 109)⟩,⟨(R u7 Z1116 7),(R (R Z2377 u106 106) u109 109),Z3413,(R Z4078 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1126 7),Z2392,Z3427⟩,⟨Z424,(R u32 Z1386 32),Z2647,Z3775⟩,⟨(R u7 Z701 7),Z1534,Z2819,(R Z3918 u106 106)⟩,⟨Z926,(R u70 Z1947 70),(R Z3210 u122 122),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4116 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1174 32),Z2471,Z3510⟩,⟨Z506,Z1415,Z2682,Z3823⟩,⟨(R u32 Z758 32),Z1575,Z2846,Z3938⟩,⟨Z976,(R u71 Z2003 71),Z3270,Z4024⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4144,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1274,Z2541,Z3574⟩,⟨(R Z579 u108 108),(R Z1478 u125 125),(R (R Z2747 u113 113) u125 125),Z3864⟩,⟨(R u65 Z821 65),Z1693,(R u120 Z2911 120),(R Z3962 u109 109)⟩,⟨Z1045,(R u44 Z2238 44),(R u120 Z3307 120),Z4043⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4166,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1346 u59 59),Z2601,Z3620⟩,⟨Z656,(R u32 Z1496 32),(R u120 Z2781 120),Z3895⟩,⟨Z880,(R u44 Z1816 44),(R u57 Z3116 57),Z3981⟩,⟨(R u70 Z1089 70),Z2336,Z3375,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4089,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1139 71),(R u107 Z2413 107),Z3445⟩,⟨Z434,Z1390,Z2655,Z3783⟩,⟨(R u71 Z720 71),(R u32 Z1541 32),Z2824,Z3924⟩,⟨Z937,Z1958,(R Z3234 u59 59),Z4009⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4121 u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1210 u96 96),(R Z2484 u108 108),Z3522⟩,⟨(R Z521 u73 73),(R Z1422 u96 96),(R u120 Z2691 120),Z3833⟩,⟨Z778,(R Z1581 u96 96),Z2858,Z3946⟩,⟨Z982,(R u120 Z2051 120),(R u32 Z3277 32),Z4029⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4148,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1294 u58 58),(R Z2562 u58 58),Z3589⟩,⟨Z599,(R u32 Z1482 32),(R (R Z2752 u113 113) u125 125),Z3874⟩,⟨Z845,Z1710,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3966⟩,⟨Z1057,(R u44 Z2242 44),Z3319,Z4048⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1372 u89 89) u123 123),(R Z2616 u59 59),Z3675⟩,⟨(R u70 Z670 70),Z1512,Z2787,Z3902⟩,⟨Z892,Z1869,(R u57 Z3123 57),Z3985⟩,⟨(R u70 Z1097 70),Z2343,Z3382,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4106 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1150 71),Z2418,Z3470⟩,⟨Z443,(R u32 Z1394 32),Z2662,Z3789⟩,⟨(R u71 Z727 71),Z1549,(R u120 Z2835 120),Z3928⟩,⟨Z947,(R u7 Z1978 7),(R (R Z3259 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4134 u109 109),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1226 57),(R u57 Z2493 57),Z3550⟩,⟨(R u44 Z540 44),Z1450,Z2704,Z3840⟩,⟨(R u1 Z795 1),(R u32 Z1608 32),(R u120 Z2893 120),Z3950⟩,⟨Z1013,(R (R Z2142 u41 41) u58 58),(R u120 Z3292 120),Z4033⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4153,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1318 u89 89) u122 122),(R Z2567 u58 58),Z3596⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1486,Z2760,Z3879⟩,⟨Z858,Z1749,(R (R Z3100 u122 122) u123 123),Z3970⟩,⟨(R u6 Z1069 6),(R Z2297 u41 41),Z3325,(R Z4054 u109 109)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1377,Z2626,Z3733⟩,⟨(R u70 Z677 70),Z1517,(R u120 Z2792 120),Z3907⟩,⟨Z900,(R u6 Z1924 6),(R Z3179 u58 58),(R Z3992 u100 100)⟩,⟨(R u70 Z1103 70),Z2351,Z3388,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4111 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1156 71),(R u44 Z2436 44),Z3491⟩,⟨Z474,Z1405,Z2675,Z3806⟩,⟨Z735,Z1560,(R u120 Z2839 120),Z3934⟩,⟨Z972,(R u71 Z1997 71),Z3264,Z4018⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4139 u109 109),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1234 57),(R u57 Z2502 57),Z3566⟩,⟨Z574,Z1456,Z2721,Z3859⟩,⟨(R u1 Z806 1),(R u32 Z1612 32),(R u120 Z2907 120),(R Z3956 u100 100)⟩,⟨(R Z1027 u5 5),(R u44 Z2234 44),(R u120 Z3298 120),(R Z4039 u109 109)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4159,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1336,(R (R Z2591 u113 113) u122 122),Z3615⟩,⟨(R u6 Z642 6),Z1491,Z2771,Z3883⟩,⟨Z868,(R (R Z1795 u97 97) u100 100),(R u57 Z3106 57),Z3976⟩,⟨(R u6 Z1076 6),Z2330,Z3339,Z4058⟩⟩,⟨⟨(R u1 Z376 1),(R u32 Z1381 32),(R (R Z2642 u113 113) u123 123),Z3746⟩,⟨(R u7 Z694 7),(R Z1529 u96 96),Z2797,Z3912⟩,⟨Z913,(R u70 Z1940 70),(R (R Z3205 u122 122) u125 125),(R Z3998 u109 109)⟩,⟨(R u7 Z1118 7),(R (R Z2380 u106 106) u109 109),Z3415,(R Z4079 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1127 7),Z2396,Z3434⟩,⟨Z425,(R u32 Z1387 32),Z2649,Z3776⟩,⟨(R u7 Z704 7),(R u32 Z1535 32),Z2820,(R Z3921 u109 109)⟩,⟨Z928,(R u70 Z1949 70),Z3211,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4117 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1186 u56 56),Z2477,Z3512⟩,⟨(R u107 Z507 107),Z1416,(R u120 Z2684 120),Z3824⟩,⟨Z761,Z1576,Z2847,Z3943⟩,⟨Z977,(R u71 Z2004 71),(R u32 Z3271 32),Z4025⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4145,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1291 u58 58),Z2545,Z3575⟩,⟨Z580,(R (R Z1479 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z3866⟩,⟨(R u65 Z824 65),Z1696,(R u57 Z2923 57),Z3963⟩,⟨Z1048,(R u44 Z2239 44),(R Z3313 u96 96),Z4045⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4167,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1347 u59 59),Z2607,Z3627⟩,⟨(R u70 Z664 70),(R u32 Z1497 32),(R u120 Z2782 120),Z3897⟩,⟨Z884,Z1852,(R u57 Z3117 57),Z3982⟩,⟨(R u70 Z1091 70),Z2337,Z3376,(R Z4065 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z4102 u100 100) u106 106),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),(R u107 Z2414 107),Z3446⟩,⟨Z437,Z1391,Z2656,Z3784⟩,⟨(R u71 Z721 71),(R u32 Z1543 32),(R Z2829 u56 56),Z3925⟩,⟨Z939,(R u7 Z1974 7),(R Z3236 u59 59),Z4010⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4122 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 Z1220 57),(R Z2486 u108 108),Z3524⟩,⟨Z527,(R Z1423 u96 96),Z2700,Z3835⟩,⟨(R Z786 u96 96),(R Z1584 u96 96),(R u120 Z2886 120),Z3947⟩,⟨Z986,(R Z2059 u100 100),(R u32 Z3280 32),Z4030⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4150,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1295 u58 58),(R Z2563 u58 58),Z3591⟩,⟨(R Z601 u5 5),(R u32 Z1483 32),Z2753,Z3875⟩,⟨Z847,Z1716,Z3052,Z3967⟩,⟨(R u6 Z1063 6),(R u44 Z2243 44),Z3320,Z4049⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1374 u89 89) u123 123),(R Z2618 u59 59),Z3708⟩,⟨(R u70 Z673 70),Z1513,Z2788,Z3904⟩,⟨Z894,(R (R (R Z1900 u69 69) u97 97) u109 109),(R u57 Z3124 57),Z3986⟩,⟨(R u70 Z1099 70),Z2345,Z3384,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4107 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1152 71),(R u107 Z2425 107),Z3471⟩,⟨Z459,Z1395,Z2663,Z3792⟩,⟨(R u71 Z729 71),Z1550,(R u120 Z2836 120),Z3929⟩,⟨Z949,(R u71 Z1991 71),(R (R Z3260 u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4135 u109 109),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1229 57),(R u57 Z2496 57),Z3559⟩,⟨(R u44 Z543 44),Z1451,Z2706,Z3841⟩,⟨(R u1 Z798 1),(R u32 Z1609 32),(R u120 Z2897 120),Z3951⟩,⟨Z1019,(R u107 (R u105 Z2209 105) 107),Z3293,Z4034⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4155,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2586,Z3611⟩,⟨Z633,Z1487,Z2761,Z3880⟩,⟨Z860,Z1752,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3973⟩,⟨(R u6 Z1071 6),(R Z2299 u41 41),Z3328,Z4055⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1378,Z2630,Z3735⟩,⟨(R u70 Z679 70),Z1525,(R u120 Z2793 120),Z3908⟩,⟨Z902,(R u6 Z1925 6),(R Z3180 u58 58),(R Z3993 u106 106)⟩,⟨Z1110,Z2369,Z3390,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4112 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1163,Z2463,Z3498⟩,⟨Z477,Z1409,Z2677,Z3810⟩,⟨Z739,Z1571,(R u120 Z2840 120),Z3935⟩,⟨Z973,(R u71 Z1999 71),Z3265,(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4140,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1235 57),(R u57 Z2503 57),Z3568⟩,⟨(R Z575 u108 108),Z1462,Z2722,Z3860⟩,⟨(R u1 Z808 1),(R u32 Z1613 32),(R u120 Z2908 120),(R Z3957 u106 106)⟩,⟨Z1039,(R u44 Z2235 44),(R u120 Z3301 120),Z4040⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4160,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1343,(R (R Z2592 u113 113) u122 122),Z3616⟩,⟨(R u6 Z644 6),(R u32 Z1492 32),(R Z2776 u56 56),Z3884⟩,⟨Z873,(R u44 Z1801 44),(R u57 Z3110 57),Z3977⟩,⟨(R u6 Z1077 6),Z2332,Z3341,Z4060⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1382 32),(R (R Z2644 u113 113) u123 123),Z3756⟩,⟨(R u7 Z695 7),(R Z1530 u96 96),Z2806,(R Z3915 u100 100)⟩,⟨Z916,(R u70 Z1941 70),(R (R Z3206 u122 122) u125 125),Z3999⟩,⟨(R u7 Z1120 7),Z2382,Z3417,(R Z4081 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458344 ok2458344)
