import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2475463 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 11274616839) (lf 548871) (lf 548871)) (lf 6715398561535624495238) (lf 129207314784459) (lf 8389615707)) (node (node (lf 1302673) (lf 136350717116456) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 120960776315028) (lf 3227913)) (node (lf 12282175639) (lf 12416639157) (lf 193520355377184) (lf 3391803)) (node (lf 12819112095) (lf 17248542909) (lf 68726792429613) (lf 3359091))) (node (node (node (lf 73733) (lf 16643981319) (lf 73733) (lf 73733)) (lf 8560118005452542083208) (lf 14832738507) (lf 139104127525053)) (node (node (lf 1319057) (lf 128655075131446) (lf 1319057) (lf 1319057)) (lf 3691421747) (lf 136354006204568) (lf 3211543)) (node (lf 119309428007063) (lf 12416524441) (lf 1603340847750594596) (lf 3490121)) (node (lf 725166411895472272) (lf 5570601027) (lf 17114718443) (lf 3416479))) (node (node (node (lf 1630343) (lf 14227767313) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 14966972619) (lf 115457101795695841518534718)) (node (node (lf 29138736029715) (lf 139652204838996) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 139103053766869) (lf 3277089)) (node (lf 120407194820755) (lf 4094074925) (lf 16712016041) (lf 3490133)) (node (lf 15235113123) (lf 55530505183301) (lf 202317522141232) (lf 1089553))) (node (node (node (lf 1679505) (lf 100065759117336) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 5704933395) (lf 3187075)) (node (lf 117108525703317) (lf 846777897163456660) (lf 8523603999) (lf 3260715)) (node (lf 10805813397) (lf 4228309039) (lf 1071985919098699946) (lf 3457381)) (node (lf 810740302977712260) (lf 1695943) (lf 8121147447) (lf 819205)))) (node (node (node (node (lf 9518817198302440767492) (lf 12214255623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 129207314768067) (lf 1040507)) (node (node (lf 1433735) (lf 12080185396) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 14967054487) (lf 3260685)) (node (lf 6715326495144419672198) (lf 12416639145) (lf 6778806339) (lf 3547567)) (node (lf 14966579355) (lf 17248526521) (lf 138554371817644) (lf 3252619))) (node (node (node (lf 1122437) (lf 17046683655) (lf 1122437) (lf 1122437)) (lf 3154485291) (lf 15906611405) (lf 139104060407996)) (node (node (lf 1812111379) (lf 14227767368) (lf 1812111379) (lf 1812111379)) (lf 450611) (lf 12765696389844703002698) (lf 3424537)) (node (lf 7969714099905612644488) (lf 4228358187) (lf 15638225095) (lf 3244363)) (node (lf 6644080675) (lf 13356277955) (lf 140203773485231) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 819217) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703013) (lf 16040845519) (lf 140203773386943)) (node (node (lf 46732801122323) (lf 138553095848026) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 139103053717709) (lf 3195173)) (node (lf 1286173) (lf 8389107741) (lf 61030076801067) (lf 3440987)) (node (lf 55528088969251) (lf 97926681079912863791333380) (lf 974931) (lf 11274616837))) (node (node (node (lf 1417373) (lf 10201366552) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 1744981) (lf 3260675)) (node (lf 7822122132367603810436) (lf 11437512780695877238806) (lf 17114587355) (lf 3211569)) (node (lf 14832345237) (lf 8523341855) (lf 7315742797) (lf 3391851)) (node (lf 30239321546787) (lf 1477224663142154248) (lf 25233924214) (lf 16643981317)))) (node (node (node (node (lf 1204359) (lf 14227767303) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 1679437) (lf 2072701)) (node (node (lf 1695919) (lf 128654940913716) (lf 1695919) (lf 1695919)) (lf 3288719401) (lf 14899937430) (lf 3211535)) (node (lf 18143619751945) (lf 136901614297257) (lf 1925347) (lf 3162439)) (node (lf 8191210140627843104918) (lf 1153025970829459632) (lf 8523735147) (lf 3449251))) (node (node (node (lf 1105927) (lf 11274616849) (lf 1105927) (lf 1105927)) (lf 7181000739) (lf 7449747535) (lf 69826975227999)) (node (node (lf 10134659219) (lf 16643981384) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 122610379350219) (lf 3195163)) (node (lf 7969822190145161560200) (lf 4228276267) (lf 15637995687) (lf 3457359)) (node (lf 87650737709102135901454371) (lf 15235375299) (lf 7449976913) (lf 3441023))) (node (node (node (lf 368657) (lf 16643981329) (lf 368657) (lf 368657)) (lf 7315365933) (lf 5436465225) (lf 1153061708313116862)) (node (node (lf 46732801187861) (lf 16912449636) (lf 46732801187861) (lf 46732801187861)) (lf 99517816152213) (lf 1135028616763703452) (lf 3309863)) (node (lf 2214830101) (lf 12685058205) (lf 131407546245323) (lf 3440993)) (node (lf 55528894308389) (lf 116561454579844) (lf 1007667) (lf 12214255621))) (node (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 4228243499) (lf 1531270608053633044) (lf 3416479)) (node (lf 30238247673875) (lf 105015642841239) (lf 17114587343) (lf 3424565)) (node (lf 4228128799) (lf 12819292319) (lf 59930565189677) (lf 3285391)) (node (lf 100616656707747) (lf 58829040083011) (lf 141303956185305) (lf 17046683653)))) (node (node (node (node (lf 1597587) (lf 819207) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 7315529805) (lf 1711436586065690684)) (node (node (lf 270353) (lf 12214403126) (lf 270353) (lf 270353)) (lf 11879702697) (lf 16711885013) (lf 3326223)) (node (lf 1261025489527668744) (lf 16711622837) (lf 15772442787) (lf 3375433)) (node (lf 10625473221738958618640) (lf 1153024871049330848) (lf 8523735087) (lf 3187075))) (node (node (node (lf 581639) (lf 12214255633) (lf 581639) (lf 581639)) (lf 129204361715875) (lf 7449731143) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 14227898452) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 999920078253801626) (lf 3490077)) (node (lf 6107160603) (lf 11585104751533025017882) (lf 130857454813350) (lf 3375445)) (node (lf 15235063971) (lf 55530236715075) (lf 202317522370640) (lf 1089543))) (node (node (node (lf 630829) (lf 17046683665) (lf 630829) (lf 630829)) (lf 11879686309) (lf 663629) (lf 17249067257)) (node (node (lf 117108257235091) (lf 139653681234026) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163571364) (lf 6376087631) (lf 3457321)) (node (lf 10805813403) (lf 139100905971885) (lf 1071986469458690250) (lf 3195235)) (node (lf 99517145063587) (lf 1468216364241534982) (lf 13651140118577370775602) (lf 14227767301))) (node (node (node (lf 385031) (lf 116559507521576) (lf 385031) (lf 385031)) (lf 7449600047) (lf 121510599237781) (lf 3547567)) (node (lf 100615582834835) (lf 855785096552530070) (lf 23623090256) (lf 3359031)) (node (lf 6375596059) (lf 140200551833775) (lf 7315693613) (lf 3441009)) (node (lf 12282306727) (lf 12175256455500821782594) (lf 140754200232120) (lf 1105937))))) (node (node (node (node (node (lf 286739) (lf 11275395112) (lf 286739) (lf 286739)) (lf 1384489) (lf 120410416439491) (lf 1024123)) (node (node (lf 1433745) (lf 138549740404776) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 118761551593620) (lf 3178765)) (node (lf 10671546515) (lf 101717107974313) (lf 23622975520) (lf 3440955)) (node (lf 14966595743) (lf 17248542905) (lf 139104127639757) (lf 3391859))) (node (node (node (lf 172037) (lf 16644104312) (lf 172037) (lf 172037)) (lf 8560118009301034123400) (lf 15906480331) (lf 140754468831452)) (node (node (lf 1450129) (lf 136351656640566) (lf 1450129) (lf 1450129)) (lf 434227) (lf 1794139) (lf 3227927)) (node (lf 88520954912905) (lf 16711622825) (lf 1603336999258325028) (lf 3539273)) (node (lf 1335331) (lf 6644342851) (lf 16040943823) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 14228267092) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 16040714443) (lf 141304358887647)) (node (node (lf 46730922074131) (lf 14630551642) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125476) (lf 121510733455517) (lf 3359011)) (node (lf 86871888846994) (lf 4094074909) (lf 16644907176) (lf 3539285)) (node (lf 8338730055520019054755) (lf 55531042054213) (lf 202317387923504) (lf 1187973))) (node (node (node (lf 1286277) (lf 10201137176) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 6107586627) (lf 3195139)) (node (lf 117110136316053) (lf 1499191) (lf 69825364451407) (lf 3309867)) (node (lf 12684894365) (lf 4228309023) (lf 1941613) (lf 3506533)) (node (lf 810742502000967812) (lf 1477224663142154308) (lf 8523800631) (lf 1089636)))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 1333091880732508196) (lf 981897982156300482) (lf 8255266907)) (node (node (lf 1695879) (lf 116560312827956) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 14564253847) (lf 3293453)) (node (lf 1253401) (lf 12416639129) (lf 6778806307) (lf 3178821)) (node (lf 12819095703) (lf 17248526513) (lf 130307833036972) (lf 3375481))) (node (node (node (lf 1220741) (lf 17046757502) (lf 1220741) (lf 1220741)) (lf 3020251171) (lf 8707854109071898132676) (lf 1153060608667254972)) (node (node (lf 5570207763) (lf 14630469704) (lf 5570207763) (lf 5570207763)) (lf 3691405347) (lf 12765696389844703002650) (lf 3490073)) (node (lf 7969822190145161576596) (lf 4228358171) (lf 15638225063) (lf 3260747)) (node (lf 2886000675) (lf 13624713411) (lf 17114718415) (lf 3359103))) (node (node (node (lf 684626317392527492) (lf 1187940) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094042157) (lf 1712209) (lf 140754603065566)) (node (node (lf 29139004497941) (lf 139652607492186) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 139103053717661) (lf 3162407)) (node (lf 2214830107) (lf 68723570810925) (lf 109412288176133265261609034) (lf 3318163)) (node (lf 55528894275619) (lf 97926681115943859833552900) (lf 974899) (lf 11275378728))) (node (node (node (lf 1679517) (lf 128653061865496) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 46734814781461) (lf 3293443)) (node (lf 7822230220957683957892) (lf 93696104730988573316399126) (lf 14967070879) (lf 3309873)) (node (lf 14832607389) (lf 69823216672815) (lf 7315742765) (lf 3441003)) (node (lf 30239724216359) (lf 1477224663142137864) (lf 25233924214) (lf 16644087928)))) (node (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 5436448843) (lf 208915598884972)) (node (node (lf 927837191354318982) (lf 136351522422836) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703017) (lf 14497136790) (lf 3244303)) (node (lf 1261025489527685140) (lf 136901614297241) (lf 1859779) (lf 3211591)) (node (lf 1318945) (lf 1153025970829459616) (lf 7449960527) (lf 3473785))) (node (node (node (lf 73735) (lf 11275477032) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 5302214727) (lf 69826975096895)) (node (node (lf 10403094675) (lf 16912449608) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 122060556427466) (lf 3244315)) (node (lf 1269787) (lf 4228276251) (lf 15235342503) (lf 3162451)) (node (lf 11208532131) (lf 1017924579749298371) (lf 7449976881) (lf 3473791))) (node (node (node (lf 630801) (lf 16644186232) (lf 630801) (lf 630801)) (lf 90673421238059478307651620) (lf 663631) (lf 140203706269886)) (node (node (lf 83418980732527781374738436) (lf 17046683748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101716973625493) (lf 1135028616763637916) (lf 3375401)) (node (lf 4093911069) (lf 16980091061) (lf 130307900137643) (lf 3473761)) (node (lf 55528894341157) (lf 954875284410613892) (lf 811091) (lf 12214902838))) (node (node (node (lf 385041) (lf 98967321215016) (lf 385041) (lf 385041)) (lf 7449468971) (lf 1531270608053633044) (lf 3449251)) (node (lf 30238650343447) (lf 100617327796375) (lf 17114587295) (lf 3473717)) (node (lf 6375612447) (lf 17114325175) (lf 68726792478797) (lf 3342703)) (node (lf 11342766243) (lf 58829979623499) (lf 141303956185273) (lf 17046741118)))) (node (node (node (node (lf 1597603) (lf 1106020) (lf 1597603) (lf 1597603)) (lf 128104984289445) (lf 7315497029) (lf 1711436586065690684)) (node (node (lf 401425) (lf 116560447045686) (lf 401425) (lf 401425)) (lf 11879686313) (lf 14564368537) (lf 3178773)) (node (lf 88520954929301) (lf 101716973658265) (lf 55531981545509) (lf 3408201)) (node (lf 10805829789) (lf 1597507) (lf 69826438324303) (lf 3219847))) (node (node (node (lf 1122439) (lf 12215001142) (lf 1122439) (lf 1122439)) (lf 95669055742114) (lf 7449862223) (lf 14093884496544902398014)) (node (node (lf 12013756563) (lf 128657088397396) (lf 12013756563) (lf 12013756563)) (lf 819754100241744018) (lf 120960977551514) (lf 3522845)) (node (lf 6107127827) (lf 11585104750432842235930) (lf 127558517047462) (lf 3391829)) (node (lf 11476983971) (lf 46734412128323) (lf 202317522370608) (lf 1106053))) (node (node (node (lf 9887797121271134814212) (lf 17046839422) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 663625) (lf 17249050873)) (node (node (lf 99516339626131) (lf 138555109113976) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 8523604059) (lf 3506473)) (node (lf 10537361557) (lf 139100905971869) (lf 1071986469458690218) (lf 3375461)) (node (lf 99517413499043) (lf 13893165251) (lf 1859763) (lf 14228168788))) (node (node (node (lf 647175) (lf 119858042454056) (lf 647175) (lf 647175)) (lf 11879702695) (lf 119311307415701) (lf 3383707)) (node (lf 10268893331) (lf 828762948696850582) (lf 193520355377184) (lf 3408183)) (node (lf 6375596055) (lf 140200551833759) (lf 8389501005) (lf 3457393)) (node (lf 11745419427) (lf 12175328513094859710530) (lf 136904768684216) (lf 1187975))))) (node (node (node (node (node (lf 548883) (lf 12080021511) (lf 548883) (lf 548883)) (lf 26940786663461) (lf 129206509461699) (lf 8523833451)) (node (node (lf 1695889) (lf 139649252048936) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 120960574849172) (lf 3195149)) (node (lf 12282159251) (lf 101717107974297) (lf 1859683) (lf 3522875)) (node (lf 10671579287) (lf 17248542897) (lf 139104127639725) (lf 3424627))) (node (node (node (lf 303109) (lf 16912449543) (lf 303109) (lf 303109)) (lf 8560118009301034107016) (lf 14832738501) (lf 140754468831420)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 52232909905995) (lf 3277079)) (node (lf 119307817394325) (lf 16711622809) (lf 13134568224772871192612) (lf 3162443)) (node (lf 2617548835) (lf 5570617411) (lf 16040943791) (lf 3473789))) (node (node (node (lf 79790579942186610048679940) (lf 14630469649) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009387) (lf 14966972615) (lf 141304358887615)) (node (node (lf 29139004465171) (lf 128657491050586) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125460) (lf 139103053766861) (lf 3457315)) (node (lf 119857371906203) (lf 8389107765) (lf 1925227) (lf 3359067)) (node (lf 1351717) (lf 55531042086981) (lf 1007735) (lf 10200743941))) (node (node (node (lf 1417349) (lf 116558433779736) (lf 1417349) (lf 1417349)) (lf 8707709976289488486564) (lf 6107586579) (lf 3219847)) (node (lf 117110136348821) (lf 11437512784544503578662) (lf 69825364451359) (lf 3457325)) (node (lf 14832378013) (lf 8523341879) (lf 7315742821) (lf 3539301)) (node (lf 1368103) (lf 12101424440460528091144) (lf 2039929) (lf 15704342533)))) (node (node (node (node (lf 1335429) (lf 589831) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 1053955576194228418) (lf 1007723)) (node (node (lf 1433759) (lf 119858847760436) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 14966907031) (lf 3326221)) (node (lf 18143619768341) (lf 16711622839) (lf 7181459523) (lf 3227973)) (node (lf 14966579351) (lf 17248428193) (lf 138554371571884) (lf 3408249))) (node (node (node (lf 1351813) (lf 10200743953) (lf 1351813) (lf 1351813)) (lf 7181017131) (lf 5436465227) (lf 2089087)) (node (node (lf 1812127763) (lf 819272) (lf 1812127763) (lf 1812127763)) (lf 417827) (lf 12765696389844702937114) (lf 3522841)) (node (lf 7969822186296669536392) (lf 4094058523) (lf 16040927431) (lf 3342667)) (node (lf 6644097059) (lf 15235326147) (lf 17114718383) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 15704342545) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315267629) (lf 5436465229) (lf 140754603065534)) (node (node (lf 46731190542357) (lf 15704342628) (lf 46731190542357) (lf 46731190542357)) (lf 101716973740181) (lf 1135028616763703500) (lf 3211559)) (node (lf 1946378261) (lf 68723570810909) (lf 109412288176133265261609002) (lf 3375457)) (node (lf 29140078370853) (lf 117111747289283) (lf 1007715) (lf 12080021509))) (node (node (node (lf 1679533) (lf 136349643374616) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 186922681647172) (lf 3326211)) (node (lf 7822230220957885309060) (lf 105015777091751) (lf 140202699612367) (lf 3375413)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 68726792478821) (lf 3457387)) (node (lf 10846892702916925472774) (lf 1663051) (lf 25233924214) (lf 16912449541)))) (node (node (node (node (lf 1597575) (lf 14630469639) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 5167996997) (lf 1711436586065690684)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 11215841098488869093392) (lf 122060287819926) (lf 3260687)) (node (lf 1261021641035644936) (lf 12416622761) (lf 1859747) (lf 3227975)) (node (lf 2214846489) (lf 1153025970829394080) (lf 7449960495) (lf 3506553))) (node (node (node (lf 188423) (lf 12080021521) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 6375989323) (lf 69826438225983)) (node (node (lf 12013707411) (lf 17046683720) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 999920078253801626) (lf 3277083)) (node (lf 50029859676187) (lf 3422904347) (lf 16040648871) (lf 3195219)) (node (lf 11476967587) (lf 1613893) (lf 7449747505) (lf 3506559))) (node (node (node (lf 368645) (lf 16912449553) (lf 368645) (lf 368645)) (lf 11611234469) (lf 5436448841) (lf 141304359002361)) (node (node (lf 83418980840616371454885892) (lf 136355146301546) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915996881045) (lf 1135028616360984732) (lf 3408169)) (node (lf 4093878293) (lf 16980091053) (lf 131407411962059) (lf 3490145)) (node (lf 88253503491431971867082756) (lf 116561924366468) (lf 811059) (lf 589829))) (node (node (node (lf 647185) (lf 100066832859176) (lf 647185) (lf 647185)) (lf 4228243495) (lf 186922681532436) (lf 3482023)) (node (lf 10256524826167014998022) (lf 105015642742935) (lf 1144036915530023070) (lf 3506485)) (node (lf 2080595991) (lf 17114325167) (lf 8389501029) (lf 3375473)) (node (lf 100617059377319) (lf 58829979639883) (lf 140754200363224) (lf 139271)))) (node (node (node (node (lf 873787397950718084) (lf 15704342535) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 12249124497688531386436) (lf 141304224653533)) (node (node (lf 663569) (lf 119858981978166) (lf 663569) (lf 663569)) (lf 797232803100295312) (lf 16711884953) (lf 3227925)) (node (lf 101715094462613) (lf 136901614280873) (lf 59930162274341) (lf 3424585)) (node (lf 10805829785) (lf 4765294659) (lf 69826438324271) (lf 3375485))) (node (node (node (lf 1237127) (lf 589841) (lf 1237127) (lf 1237127)) (lf 128654538801323) (lf 100949364644900102929465414) (lf 14093884496544365527102)) (node (node (lf 801725406134829203) (lf 136353669906516) (lf 801725406134829203) (lf 801725406134829203)) (lf 1482805) (lf 122060489179290) (lf 3178785)) (node (lf 10404368998033204142098) (lf 11585104751532353863706) (lf 130857454583974) (lf 3424597)) (node (lf 12013854883) (lf 55531042021443) (lf 1657385143260282928) (lf 139269))) (node (node (node (lf 1286289) (lf 92369177608216) (lf 1286289) (lf 1286289)) (lf 15906250925) (lf 6107603027) (lf 141304291885304)) (node (node (lf 117110136283283) (lf 139654620758136) (lf 117110136283283) (lf 117110136283283)) (lf 828761849185206420) (lf 6376087583) (lf 3522857)) (node (lf 12684861595) (lf 1135011022027194524) (lf 1071986469458493610) (lf 3391845)) (node (lf 99517413531813) (lf 13893165251) (lf 1851570) (lf 14630469637))) (node (node (node (lf 385055) (lf 11275108392) (lf 385055) (lf 385055)) (lf 12819243183) (lf 121510330671253) (lf 3178761)) (node (lf 100615985504407) (lf 855785096552431766) (lf 23623090208) (lf 3424567)) (node (lf 6375858207) (lf 1144019320927797406) (lf 8389500973) (lf 3482023)) (node (lf 12282290339) (lf 120410416455883) (lf 8523849851) (lf 10200743943))))) (node (node (node (node (node (lf 548899) (lf 12080701492) (lf 548899) (lf 548899)) (lf 26940786647049) (lf 129207314800843) (lf 8523833435)) (node (node (lf 1302663) (lf 100067638165556) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 14967054535) (lf 3244301)) (node (lf 12282224791) (lf 136901614297269) (lf 7181475939) (lf 3350935)) (node (lf 12819095707) (lf 17248542881) (lf 138554371817676) (lf 3473779))) (node (node (node (lf 565253) (lf 16912539772) (lf 565253) (lf 565253)) (lf 1400875) (lf 15906480325) (lf 140754468700348)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 52232909905947) (lf 3408153)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 1603340847750348836) (lf 3195211)) (node (lf 2885984291) (lf 6644392003) (lf 140203773485263) (lf 3506557))) (node (node (node (lf 79791760533807327459983364) (lf 14630920282) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234859) (lf 16040714439) (lf 141304358756543)) (node (node (lf 46731190509587) (lf 136354072559706) (lf 46731190509587) (lf 46731190509587)) (lf 1387137825643986964) (lf 139103053766813) (lf 3178789)) (node (lf 119857371898002) (lf 8389107757) (lf 61030076801099) (lf 3391835)) (node (lf 29139809902627) (lf 97926090784102505085681668) (lf 974947) (lf 10201636888))) (node (node (node (lf 1679493) (lf 119856968712216) (lf 1679493) (lf 1679493)) (lf 3288719403) (lf 12470404363979179180050) (lf 3227907)) (node (lf 6641530511650192507012) (lf 11437512784544503578646) (lf 14967070927) (lf 3178801)) (node (lf 12684861589) (lf 8523341871) (lf 8389501035) (lf 3359083)) (node (lf 25841275035683) (lf 1477220814650114056) (lf 25233924214) (lf 15704563818)))) (node (node (node (node (lf 1597573) (lf 1105992) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 1053962173398221003) (lf 1007707)) (node (node (lf 1695903) (lf 12080414772) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 14899937478) (lf 3162383)) (node (lf 18143619768329) (lf 101717107875993) (lf 13060772240729089523746) (lf 3342661)) (node (lf 14966841503) (lf 855787295642878112) (lf 1957999) (lf 3424633))) (node (node (node (lf 1613957) (lf 10201735192) (lf 1613957) (lf 1613957)) (lf 7181033515) (lf 6376005711) (lf 69827243532351)) (node (node (lf 5570224147) (lf 15704342600) (lf 5570224147) (lf 5570224147)) (lf 417811) (lf 12765696388194831515674) (lf 3162395)) (node (lf 7969822190145161576584) (lf 8254890027) (lf 16040927399) (lf 3457357)) (node (lf 6644129827) (lf 13624729795) (lf 1144045712696787118) (lf 3408255))) (node (node (node (lf 237585) (lf 15704662122) (lf 237585) (lf 237585)) (lf 4094009381) (lf 5436465225) (lf 140754602934462)) (node (node (lf 46732801155093) (lf 16643981412) (lf 46732801155093) (lf 46732801155093)) (lf 103915996995733) (lf 995415378645057692) (lf 3227943)) (node (lf 4093878299) (lf 12685058221) (lf 131407546245347) (lf 3408225)) (node (lf 55528357437477) (lf 112163408068740) (lf 1007699) (lf 12080685108))) (node (node (node (lf 918828892453732484) (lf 138548666662936) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 186922681647124) (lf 3350935)) (node (lf 1237015) (lf 101717107859607) (lf 140202699612319) (lf 3391797)) (node (lf 2214846487) (lf 12819292335) (lf 59930565189709) (lf 3162479)) (node (lf 10846928735012479320070) (lf 58829174317131) (lf 3080313) (lf 16912523388)))) (node (node (node (node (lf 1335443) (lf 14630838362) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 5436448837) (lf 208915598884924)) (node (node (lf 139273) (lf 139650057355316) (lf 139273) (lf 139273)) (lf 11879702701) (lf 14899789974) (lf 3293455)) (node (lf 1261025489527685128) (lf 12416622745) (lf 15772442819) (lf 3342663)) (node (lf 2214830105) (lf 1153025970560958624) (lf 8523735119) (lf 3539321))) (node (node (node (lf 319495) (lf 12080783412) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 7449731147) (lf 14093884496544902529118)) (node (node (lf 10403111059) (lf 119860995244116) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 122060556427418) (lf 3440925)) (node (lf 6107144219) (lf 11585104751533025017898) (lf 130857454813382) (lf 3227987)) (node (lf 12013838499) (lf 46734143692867) (lf 7315529777) (lf 1105925))) (node (node (node (lf 368669) (lf 16912621692) (lf 368669) (lf 368669)) (lf 15906218155) (lf 5436448841) (lf 17249067261)) (node (node (lf 99516071190675) (lf 138554169589866) (lf 99516071190675) (lf 99516071190675)) (lf 6936804533563976614036) (lf 1826911) (lf 3424553)) (node (lf 10478020867438799962132) (lf 16980091037) (lf 131407411765419) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 679987) (lf 1089608))) (node (node (node (lf 253959) (lf 11274879016) (lf 253959) (lf 253959)) (lf 7449468967) (lf 121510599237829) (lf 3514795)) (node (lf 10256632915856606773254) (lf 855785096552530086) (lf 6376005665) (lf 3522869)) (node (lf 4228112411) (lf 17114325151) (lf 7315693645) (lf 3408241)) (node (lf 11745435815) (lf 58829979607107) (lf 140754200363192) (lf 1187847)))) (node (node (node (node (lf 1089541) (lf 15704580202) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 13758980293) (lf 141304224522429)) (node (node (lf 1187977) (lf 12214632502) (lf 1187977) (lf 1187977)) (lf 1466419) (lf 136903762026649) (lf 3277077)) (node (lf 119307280507029) (lf 136901614280857) (lf 1603340847750594628) (lf 3457353)) (node (lf 10805813401) (lf 5033730115) (lf 13503584176538449985582) (lf 3391869))) (node (node (node (lf 1368199) (lf 1187912) (lf 1368199) (lf 1368199)) (lf 128654538793122) (lf 13893198023) (lf 14093884494345342271550)) (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 121510733455565) (lf 3211553)) (node (lf 120407060603027) (lf 1548349) (lf 130857051930790) (lf 3473749)) (node (lf 12013887651) (lf 46734412161093) (lf 1657385143260282928) (lf 1187845))) (node (node (node (lf 1417361) (lf 98966247473176) (lf 1417361) (lf 1417361)) (lf 12684992677) (lf 5704933443) (lf 3162371)) (node (node (lf 99516339658901) (lf 139654889193596) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 8523604047) (lf 3195179)) (node (lf 14832345243) (lf 1564735) (lf 1062978719843958954) (lf 3424613)) (node (lf 774711505958748292) (lf 1630403) (lf 8523817079) (lf 14630821978))) (node (node (node (lf 9961593105864873607174) (lf 128654135607336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 120960776315076) (lf 3211529)) (node (lf 10671562903) (lf 855784546461073558) (lf 193520355377184) (lf 3359035)) (node (lf 10805829783) (lf 12819341497) (lf 68726792429645) (lf 3539313)) (node (lf 12282355879) (lf 120410282221763) (lf 8389615723) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p2475463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c33086e7052907562f085e70f2a19dc355878f0ce61de43c5867b0df21d7428381d505520ba20eac51d04061fdc3df8095034a20fc47983c108b6210c2e185b909360924136882f03da1b2c33086830d8e016c0ea80cb032e044a486c90d00fd29be06582c494db15944794a6b89ae12da534c68300b523be477878e94cf0d1430b4a6583f2290a531c0cf08dd23ce1e1851e8d0b23cc3424a61868a1852484c6611211297e2f380cf14bb1e543a0846e94b7033c1624a598a3e295e477875e94ab147c529c97908d90fde1168231095612a409b813b07ee0fcc4824a5192da1482527c5cb019e29360e882c68e4b1e643924a4b8756107c1e941b383660bbc16e4a498bfa185c3ce867b0f5623e2523c0b9021129160fc8222930b0d5c4c24a4386120bda520c64b0c9e0ddc48f4a3f884a0f4a51ec3570c4d28ee311862506aa243a51cc043023128de24c88c0946b136c4634a33897a12cc24b80b7098e050a487c4c7121d28c61b9864e945f0d4c16d4a2d8bbe179a4b3c9670ddd28ae24d84929453286c238498193021f42513c29b044928962f0898694471df438f4a21930618da50fc1e50a7d28760fe82fa943728642f74533892e14cc2ee4a1992e21e3250bc4d709f9285628281e50a71284e24e8a11864a17e2507c31f0bf1283624e85f89417184c504c9690f39262624e85fa92cf1e8436a46998f5a1d6a1f2c69907ca1fa42e289668d330f943f48699004a008c4c485cb140f0b1c4f1c6ef13a719c44d3c78d0bdd26264c489a69303009401185e10542260234cc3e50fd2274c3e880ef0f9a265c1b987f10bbe0d7c01180210bd61e2c3c987950cf619d433b87ab0e3e1aac31d86990231276621789d893a70f943f489c313a61e4a4b2c3650c751a66013802109ae13dc24b83d713c519be03f866f0d31255e4fa8636927b1eb438c43e581de0f944b289570ba224f2502c2b3140714542ee4a01939e0faa4ffc73b0f421d3a1f2c3e512cb12643ec87d512ca27ee013802308e9259639d86710e3625924a1c45b09f10f961f280ef13ae1f344a387d1054224f649e86750de6250a49ec49307ae009c010893c87cb03bc0138023004227ec07780270046196c3f683e50fb211d439e86730f46184c2ba87e087cb009c010892b0926135c1eb87d508b60f9438e867313fb1d4427c49fb89321f643ea845b08ea1cec338871b0e9e0f9427c83d713f3135c24b49f7856224423cbc3530c4d1b763cb820d0cf319e436e46d78f221b5a4fac9690eb525be2a0896e93e725ec49849f189be18fa4f7c373132d27b647686f093d723b439e49e9939a1b524f3c4f113cb16ac32549e387ca1f524bfc1f912fd27863ca85ee850f0a1c04949df8ce61d424eec3070bf1276e26f850113b310c431b49d7863217e24eac7a10ddd274e33a871f0faa2596013802112c9250e0128023128617e24dec9bd0dd9274618c89a2939f1c6c4e6c7a10eb9272e3ca89c98eae1aaa4e3c6730f1d1abe3cc86ae938b19cc3c785e8938717842f549c186be2642348c07f027a1a44358c79b0d6125164a283ea937f17ac4b5863a937b19ec3d5863a93770d4c180839293730ac418382f88db319d436c49b789ce101c25e49b58cb226ce2a083230bed26c6358879b0d4126be18482fc935b185c4d5c78d13531e843cf49a78dde25324d2c4990bf5268e24c85f89343126419185fa931f1be433d898e933f0c642fb499d8cb217da4cdc4db0c75266626b8490932b2654377499785620c0417c49958ce21b54106499386120dcc17e499185520b924acc9590db1263e369820c931b13ac24b498b8b1e14e24c4c671130f1e342f546f78cf21bda4c2c35500dd260e4b585ea930317b43c687a10dde0b1a4bfc2b106060bea3a0c6770e8125f632d85f892f711c44bcc7610efa1cfa4abc6590cb6255a4bbc2c712eb1d043ab86f492e71c6c4b8c7a10e7525be18e85fa92db244c379496b8f1625a63d687aa92cf009c01087d50bda1e4c33a871f12cb116c1f549638a4624642f649618f1e257e3c8877892bb13a424b495b8e3e25663be879292af1fc42fe87ec92ab0ae415b801c8d9f1e2436749538cb6254618685f68dff19ec37f494f86020bea4a6c2a31297009401182c69293196c4a3c30d0bf1251639086da92870c6416387cc9283165c31c47218cee1c8249fc6930e2b1e2438a493d8e3e0f9c3ea493b8bda245e48b86ee92730d4c1cc493785620c1c17d493586a61892370c7710dc124ce1518345058524c61e18522925f05ac26984210852157a496c57b0afa016a48dc421123524ae24c84909253043417349278e4a1e64385491f888e247a492c5070aca1532491c5df0c712486283856d0a951d9e3d68766923f0a2c049491d8a2a007248dc4230c4524663ae89178f421e3247ac8f5001124563c9851f122719d43b049118a221772481c00903a6240a487c4c500dd2436348890b80b6199633286849213197c00449078a2e146400e49058012240e02d865f0f321a0a480c78b11ff1eb437c48fd8b0a160c03748fb880e13b425948f98bc60d9431c48f788060eca47ac07f0cc61e6c34848f38cca23c6348807e91df184c476c6730f4523ae1d683ab0ab123a6080849291cf076416e48e581c6120a471c143001601ba470c02b0166056c0a1808100dd) (ReplayFast.packedGroup 6 0x214c57285e88ce3277c56c885710b617f457284d7014602843c5878d0cf619c43d5879f0c76185c1af833f071e0c041a288368e770f7c249461993be216c56c88570bfa2b9439d84d70ff61f0c24c830d0bf22ba415885dd15d60cfc1c089b9020a241c42785671566282430c4aeb8bfa1fec3e182db05b203740e289071096255c4274ae990ae17f441b8ae90f5619ec3ce8a6695d3215c2fe80a30142017c02e863b06be0d741c74ae593be2b6426b85c515ca20fa573c9a90e9d2b9642b845b09f21d3c571c6710f3e184c570c57510952b76050809f02020c4c0974ad98e76021404084c109e9277e39d806100ba13a42698add15b220ec26b89df10a620fc56fc9430ea219ce339878f0bdd277e32a84990bf20c444ef883295b3178456c885295bb017403084e909a61cec26b8ad910a62b2c41f4adb923a177256cc655093217d453d89df8caa12642fc805d0f8620fc425845b061a275c192883b106e20bc0e882a10086277c37786710e360fac1f483b507ae120c24980b101cd277e05180a100c2017c3e182c3058e0cfc05f8625072a120c2c58649079e0eac488801b13bd2b5e3a787510ce219cc377871d058e0fac569c0bf15a519d63bd86750ea613e256ac3730c992b4e1da84828d331a6437c473b80c2017439d84e9099d2b4624e882e941f12745074abd93062aca39dc85b00c2017426784b109ae210c39d883e95671814559473b92861d343a7867b0ce21eac39d875d15792b3e2ef8aca957b2af442786050b2218dc2e4846d159b0f0c4254abd8c12212c1e1846d0b92174c31b851f0b1e158c55e493f927e01fa565c94315930ec42f34ac78cf61eac4b24ac5819e0b1a561c7910df92b060e882c312da24c255fc101061604ba52eca5d0bd92af6288855895770df41ca4ab9820204ba55bc06100ba13524efc5db0106017c11d8560923b1fec3e1851312390ec64ef878e8383020c02f864b0c460ec411d81bf038217721d8c08500c215742ad84b10762102a55ac3c308d92ace2c8863692af141c2b2859112ae148230dc30d1075149630d852495630c742fb4a5794ae1482557c7a30c252ab60bd8500955712644294aa9945a214a551c1fd0a7d2a7e0fe853a8ec311bc3b0873e953b1eac33d875b0a412a662f5878d0ce21d742904a978c3607544278a938a0e1482545c40d09791496292885303aa2a2a3b0c6750ec21482545c84f0a0e2a1629089d393a61d72292c0bf03aa213c283849914ea210c30d852514ef1d8433a873f08e9186e2b2884e83ab19dc42981d506460c6441981d1106d075642781d50ce219dc42987770c3617dc32c885b0aca16442dc845b107d186e42781c503aa19c433b88530c3629dc41981d1106e18343d787770df6028c05085f107320e5c1a9835f10ae15b441f8a850b22216c1b9883b05520b941028682950b0d7c542899110760dcc31c885a950b08142dd4a8385520b9a53bc0a3013e2a0a30dc67710a6071442780a3013e186c41b81d114ee20ca541c5410449186e2e285070632127424c8a75150a0cfc1a988570ada147c30d88ed91da1d7a53ec30705620b6253dc5411065285e22d85b88d07116c2e1467793a60752330c0a3013e07e410f465f8782147a0eac1d51066074441b8a8b062e1e7c4278a97038a1d743c1879f03aa20cc0e881cf03922a0c5458677108620bc429873b109e0214030805d0f8629ec05f80e900320294059840d150e1fdc3df80950bde1e3c339875114fa0ef4004865f0cc21a0c02d819708de11744238a17097929ee427875d1506075441981c50f061e7c0e881cf03922a2c33b8843105e1cec53d83b514f929ee3ae8a8303aa20cc0e287830f3e07440e781c9151619dc41b8a7b06a6018402f8a8c94f7075441981d1106e071404280810ff6018402e84cf153a12c420683af06a60b7c1588a47092d19de417883310a620dc54f883b0bc220fc021884f154629ec23d847914e60f041dc867694f7213c28382df14f6173c54c8a9310ad2a9e1da84849533213c2838a99076a11dc28f8aa58ac618a254cc08500c2121454c84c1081d2a8e19f835310ae2a862ff856d0c292a7e1808836953b2a6454dc35305bd2a663fd87c30bb60acc15a801d0d570f7c1d946778fee1efc04a8485017e17bc3ca86770d56046454c819712092a6608a830101e220ea545c79f109e2a2c54bc857152b17fc549c56d0c252a3e19f861a9517075441981d1106e1cec0e28a8b105e126c41f884307862a3c05f84749523117c2308904951f0d4c1704a8b83aa20cc0e88837038a2a2c1a9806100be0b8423c8a8d8b1618a2545c10b03a220dc0e2835315092a2615982b500392a1e283856f078a147a542c05d0f860b6417082b501d129f6283851f08ea11b42b78a7c95071d74427850714ea29c253ec45f14f92a0605f82dc94ff12644214a7d8fee1efc04a80c3019a241253dc29f0c1a176253cc6550c45257e4af86a883ab0714051809f03aa214c53bc5410646089253ac499107e0f0c42141d583aa213c3ae8a738a0e29c62b2851e83ab071442780a3013e075441d81f90d8f0c2410f41d58a3a080c3ae85e10bce1e3c339877903aa20fc22d86c70b85198e3cd86628d8f09242f085e70f1e19cc3bc851d0a0e1fdc04a88f308b6210c2dc849b0b26165441780f300fe)) (q (ReplayFast.packedGroup 6 0x2cb620283b2965726a43bb4b2983ca03bc17e45898ac6156a2c3c58700da1622593c5ff12491c463cc8710964b07e417b4b2385520d9419c4b2183fa0bfa58fc06b00d2162a58ec4c10c4e2c6e25b84b304c6057448d806e962f1e8c3a8861702a613f2570cae111f12a7e28a8a9e962717142e88aed8bd6245c1614adb899613240374abb87120e0417b4ab785ba0b640b380e895170dc407e82f894ab117452a47838f061762544c3c311550a1e01f828694eb00ac01784829467117455a49cf893212024bcc4f30c9d24f60c58496923b057425d468f8f321a3a3d5c3ab08191dbe015802f09091d7e3cc876e8e7b0a8c16146fd88da25e429146998caa192a33dc5fd0c2519de3e187fb151118662ba83c30c2627ac23645558f221cf20dbc7910ebd04860db861901021f0c3fd812110a6155433d849d0d32125c33b85dd148e0bcc519853b0be22c4a33bc619036e1a6424b808500c219dc48e46998242214c33d883f07ae1a642828511109e212c22d8a750aca0f8c4e7851e8d3306dc30c85dd0d322c6425e46998c3206dc2aa812110a6177437e883b0cf6028c05080830102017c0428061075e10343d58a8b0c42187434c8aba8f5720fc22d8085075e018420683d70b1e168442d8609109623e453a87ab127a0f8a33dc1b70c32123c248867b020a1bf456d46a98f221aa237ecb170dfa255233dc619036e048442985550cf6124237ec3af097919ee04087fb010a018432d85f9064a0424523867a8aab1554090885300ba018424c84d48aab2bb442b812110a606dc30c808100ba0214030849101de155441b8ab70172050c15d84bd0036103437e885b161f196434c4b0d8cb217e237eca670f461e4437e883b0542178c579c36505cd2ade0db8aed0c32124455b80fb15b52ade24880810ff602140308109092219ee2ee86778a2219da2aac1b7156e0484429861909222bb404087fb010a01843388109148e02dc33d885b0bba19dc25e85550cb2192a33dc83b06ca123c41d85e310ae17f457986390bfa19ec4254af38e3e0f7c5864aed90ae0484429861900ba018426a8499091e12641868ae910b617f42fd8add105e0f5c2a0883f109620cc22d85750086184c575c3e90f461c763c8871c95c70d7c5764acd81ba0b6a545c5dd0ab606fc11d475d81de125a33bc019016e2a2a090c1b70242130442b8677109e2c0c5784677836e048426088570cee216c2ef85fd0bce2b8c3c646778a2206dc57581210982215c24d861901021fec2d0865306e620ec58885e10bce1e343d08b0d0f3e2c3a299c6050c71048657585331076178409085e70f1a1e843ae884b0a2219da38fc5910df3144442741218e3e177430c85331076178455b8aeb0bce1e2c3d686f91076125c07787fb0102291c090829f0bc20b9c1b28af30cae216a38fc5331076178442183d7107e116c2f387930efa1c7c5664b198102017458ac0bb028514ce0db8619010a018458a8101092e0f7c4aa85330bba12f4288840c92ab1f0c3fd89548a67040458b853306160bea58bc08100ba0ae40a14b1595d617942504a33892e041415b8a3308120072589c083010a177417982f10a7e193c2d748ef8bfa23ba588c01907be042424b4aeb95d618642488105091e1f0c3fd83df123a007415b85dc95d72bac42b8619107617842f4848f07be1e343d0879f15e2213c2888b0d161f299c41b4b0d8f861fec54485dc960b0c841c74aeb8c3206dc26088430bde1e4c3be871f091e0f5c41f845b159b2b341f146ef86fa0e3a34cc5a10c9506de02e8061099e186434c884b160a214c051809f0f861fec030848f09220f7c1e784830bde02fc058878d123a00743d085dd0dde0a7c0de82b7056606dc08e8837043e2bac1634b0b8c0e2882583caed09212c1658286990c322c1c585885b0c9617e4327805f00c216842c5837f0c492c2e5828b070d321864585461b814602841af83650c360e5a585c84709b6181c49c88370bf20c3441d85e305420d9431d87b10f221bf41738b0981de24aa583c65b160b017403084d2960726ac2f74b018f1e299a57fc59115c22aca57ec7b30b821dee3be877a95f7116c1f14af988b62b3e2dc86730ef128662f38a1908d9286e50d846e952f168454b4aab8aca2a4a49cc0a301420c6449c4677909e159433b8a928d271a4c03f48ef91de179a541caf10f1f26ac2f34699908e017403084cf09a6126c34c8aab159e216c41786190bde1e4c3c7878b0efa1e443d6871f0ea21be441f849708b60f5c32b850307d2193c087835f15ea20ec2f08a82959f20fc2ef84db15951a6634c885b09b6126441f885b159e214a34cc0ef0c32126c24c88530cae193c325835f15f2177428285a1123a213c42581050aca19dc41d85210552178434c82e695f302043fd82f1148d2bde3a8850295eb195c5184af3814602841af83968eab1d5c3aa4af18bfe159c3094aef8aca1482576c0ef05cd2bae0e888328ce3028404f831f093e19c2574c659014602841b9830d072d2b96301861694cf180c5334ad981de02f2563c5e90aea23ba4efc319106d19ee3d5867b0f3a15d4309411d81021fec08e80b10211186630c89df15b22b9426b8ac695c316e43bac7ab0f5a1dd2563c83b10b6215c2fe8ae10c262b1c3ce490786be0cfc1c7467181c604c230cc6710c32) (ReplayFast.packedGroup 6 0x116c1f44bab86ca22843e9883b174d2ea604e80990a012e9e5cd84cb09922e9647e8ba3930a18925d0c847002a00440098732973f1f7440a884510f6231c0e885eb17261e32394c72907f50fde372876707ee15325cec6090c1e232a5cdc6230c4e0d5c47e4b998d461a4a5cbc1e5041d2e560cc866d0d811cae0cc83fb0e561b025c9c2a312e2275438482c70e7a142428580d101920d044848a6917230f142364b8f87f6199c3944b8d8ffa20b45c4886697171af40cc4b8988ba13e427e89d90d121b040cc814b02a212ac23785550e912e0631d8b890ea21d3c378870517021cf25c4c63b06ce0da415184f909fa27640c988f107261c9c19f89850e7a104437686e50d8612a4284850707f52e1e40087c91062177c31d836906ce179c5c2c78d0f2a25c438287090eaa11bc25584a90a12142c27c80a9085a23d25c1c72707f52e0619584aa96ff120c1d4849296fb13c4279801496f71fa4410885110da13f427c8197032a2de622c845312192dde072835105b52d965b2887096eb22842b6889e96e7179c2ef85e1114d2dc602182108307060c0d041fb83f614fa5b7c8a312ca23725b6c09108822dae2b0825704752da6222844107652d9e020803d09252d964b2886096c718042ff88c496b72d6c5b0c8d90ada234a5afc965156622825aec18902852d6e46c8b5311a52d66292884a96af15b428f4b558eae1cdc5a9c5070a3d25962f1896496a321c444288b51683116c02183e89057112427a818d0a5a124a413c02d00560b72411c5190566177240fc5170bb9206e289853683730acc2ee81b905b100ee04f803a902f159c2ba88cc90271fac429806e901f002c00682ba9017120c0b4847e900f0ad42ee4803820a0be23c8c3ab079a1e423c3c017056a1e1a3ffc60314ce184c3fdc575111d1fe62a185388f770d1430185750f1227b430a47b7857600f401f82fc8f5b12ec3c887a180d6050a3cdc02d00560b823ccc041007e14fa3c8c55904ae16323c4c1d112651e1e06e825f85ba0b6c12f81de8f0b0f3c23f478388120eca12bc55904ae158200ec7db00391e063e987808efb1fbc3be47718fd61dc23acc7f30eb11d5e3f387568e971f5c3a547478f9e1d1a3a2c7c70e891cde3f187368e6b1f2c39a47338fbe1cca049c7c301251cc63e187308e5f1f0439740318f7200c2383c01f0e0d00ee014803a809700a40254047812e011a022c0970089012604b8048808f00cc023404580660112024c0330091024e3dd8092802b005404940138026024a008c01101250076409801c8f03202c00e477d904e00723b8c82300391d66415801c8eaf207c00e474b901e00723a3c80700391d163ff801c8e6f206c00e473590060072399c81700391cc63fd801c8e5f1fe400e408981120072043c08700390106020801c807f00fc00e403180620072383c7b70039022e045801c807b00f400e405b8e0e016a004c707001101fe3a5807e8cd71d2c33546898ee21a22336c7710cd919a63b886688e571dc439546b78f121ada333c7890ccd1a8e3c486a28d3b1e2434e46818f121a02287c79b0a1d119e3cd84668e4f1e6c39346df8f361b7a364c79b0d911ae63cc86b88d971e6436545d98f221762384c7a10f051c163d087468e031e8438046c38f5a1b0a34bc7ad0d2d1b963d6874482af1c240ab46c58e121c12356c7090d591a563ab8694887b1df421e441d8efa1072129c77d04a506c63be81b08bb31e142ec46c38f02176235dc7870bb1143e3ac850e88cf1cd423346b98e66119a35bc73708cd10f6398843c883b1cbc20e42538dca094a0d8c6c503611a5e36181b082af1aec0ab46958d72055a346c6b702ad01fe34b807e8d131a5403f405b8d1a016a343c68700b519b6344805a801319b4004466b8cd60022334c6690011199e333800887ef18341fb49578c0a255a52bc57514ad276e2ef89da9617177c5854b11802a2c42520c04114812c862f18b4083670adc0d941c18caa070256ec2b716412a2e1858a8a81eb00d407a419981320662069c02301a5035601180d491f3182447c429581360a520ebc02503ad03de01a80f683db00dc0f641ef806e07ba1ecc03907b10f2601383c8878f009c1e343cb804e0f2a023c021008d011601080448093008402449218bfe248249cc65b1271291e24e8adc947f00bc51f43d1807a291a026c02f07a100ee01d804c81cf00ac07340e9805603a2075c02b01d50a76051829c809700ec02541a18142068248fc041123d042601e8108840300fc10040ed805603b21e9c02f07a50f3e01783ce87ab00bc1ea41e3805a078a0efc02d03bd078601681e08f57107c3d54a4b805e292a5a7c3e10a7d2d3620385110b4615625a5c5110a7d1db63be876c8f3f1e7c2f54b4983ca0f5c29d46f18f221bc23b4c7a10ed11e7e3cf878c8d0b17f42cb85990d0a184a347c68f00fd1a162fe8b41069a1a125a3c38f0326140a5a2c3e907d60e741e5434d869a185a5a1c27904ee0b925a0c36d125b138431d46858d0a24b259fc0cb069a0b12345c05b0e961a2a59ec5d30a3d2cee2ff85670c291d763ae82e88dd317f430a46638cc60022332c29500b61994374470d8f121c3259cc26b04d20b9259bc33f017e0b1259ac6010c251e7e3d0879f0c292cce2d086529663163c3294b0b89b62c2a597c4e90ca5))) (q (q (ReplayFast.packedGroup 6 0x179415181d1173e1cae163846b8ba611ac291407b8c760d9c1b48ba90c6e1c144b882a308ba2d945c48709095211b423784fd000201ec2a3841501a21caa195c43d116e22fc2f4878d0f1627344ea870512d218ec45c81d10e7a0cfc19586250ac612ac2e985208b672e742d988bf1192236c26d87df0c7625945b288a510de211e1868a0c8fbf136c22e87ed104a0a8c3d887af0f6a15542ec87050eaa298c25484ab10de04dc09d8139093a2af442345b3973a1f7c2d984db116e231c56b88c297d7010c1df845507d52f060e381cd15212b5e26d82a315ae074406782c70dea1d045448474976b25b416345b385462e744b285b3116e231c44e830d0bf2127443388ab11862eae06781d107862e36163897508e916ce5ce863b06ce0da42d988bd1042214422e8b65171222c43a8855508da25de1e188ce8b672e7431d836706d20a8c2d9845d12ee2d945c0c847093a21a25b2c45d0546033c53187390e861b9437b84ab06560b124bbc1d112ee12744b38b8d10c61d441e1855508d925de2fc8967128e0c945b24967819e25dc53145b392ca210c3ed88411022226c18685f9093a21944548043117218ec1af863703a22e042e985b30ea213f40c9839707260a3c19f821112ce1cf22d9c1d1036e1b5c29085b304211f7e3da87550f5e1c143d8855505461f7c45e87e91042231c22e84db0bb2298c25584a9026e2e1e09d8139119e2af61d385070a16198c00486bf0e5a066427f8413085a0fea3efc7df09b62af23efc7df157b22dc55e88c29613117c2308908957b1ec42aa82a3157a174c5318ad79426219a55ec1d10f621ebc38486f1036e148c23582c68fbf1ed43aa87b10aaa1f7c45c845d14c6211c24e84f908b6218a423c5f9064a21a23efc1d10f621bc439e833f0fbe1ec4378873d06820d0c15182c712961ed43aa87af0ba6142c2848847093a2ea456b80cf15792b5e5d4881110ca22a4060866709f2115434348478ba61ec437882a3058e252c3da87550f5e17e442380cf064a20b455ec7fd1725211e4a188a88fbf1ec40db8ad70a4110f6151887910f610f444089830fbe21f2415cab310fd1f7e26d845d170d10f643d84db10f2117440087c910620a8c21e87390dca25a436184ab095218ec31b813b02720e9c1b384370d2621f42858666887b1f7c2fc832508791f7e24e843d88de033c42e41b189ae2c22055cb9d036202ac44787cf106e2254446843d174e224221ec4db10e610f455e88928b371194333443d89b620d440287cd093217e455987b10f5e1ecc561895703922844186885f110e0aa41b282e713222f8407780f301e207ac33384930d260f5c1fa859b087a116c44440ab83622e740558bc11056211c3ef81d1054617a43c689d505861e543aa89c90f1625a43c986d90c7625941af836906ce0cac5d588c9176a0a8c161833f093621bc4598b71051e0e545e7c19309f92ed638282310ba612aa5d5c1d113aa0b0c19f82c71756126c5d48bcf176a010c5b880c1041a0a3c01b83950326276c08b86930d4603da5d5c9d5058e02fc4e68483076a149c56bc5630c4920ae415884791a2212c3f18ba7119920ae41587df89b61f7c42388c9174e2312415c1d1054620ac46d8499142222cc437845b00862b5c27c482b977a2e740e882a309322f1c2fc882b0f5e18ec1868baa97d3010c34983e907d61c545bfc39d07b120ae24c89d504620b1c28280bf139e120c26483cf00360ea45bf848f031a20ac27a853f01220bbc1004bc18156220c41987cb174e21fa57fc5e9110102ae0d880ab10fa21ec26d88770d73159422d8afe815706c405588c911a2136c35c456f83a2141c2f4878d0f1627344ea89690a422f0439e40ab854602ac2b784db1186231c28381d1093208c43bb88ab0aca2f9e22d85910b712f1e24c85f48adf02ac2b786b983a2255a2b7c8cf09322f1c3d887b30f6a1bc4561877b0eaa22b42fc82a308b616442e0830d1422227c434836513220b9c1028501021a0b1a055c2a308d22e7455e84db11861f74422850703a217a43c689cd13aa1c24290852305860b1c055856f0ae20e841a186b914d106c65ce88df1196225c0d884d709b213745d782a311a622140e8850717ce237424c848f07ae08c438d8a1116a12f9e4698507054622140e8885910521fc42f4878d0f2627344ea82310db21484161849b0ade15c41a18871116a29a40218b710d1e09a410641b1912e237c44288d3036223745d788b503a20a8c24c85070462113e3a78942846327344ea852315a60b1a0d8c2a311a622140e8885910521fc423485e90f1a1e4c3ca89cd13aa1d5416382c3175e0d0c1a0850717c2148438485230ade11943438a690cce1a74386823109f213f406983c70362113c0ca81e70d1d2f9624d8be3820212425f0c50d08c61c225efc1990a052f7656588b496832d044374bdb88aa13e25ecc10105f12f5e1a081cd05852f56186889897a7116c4574bd18eaa13e25e7c8af0fae20fc5d34bcd95662ef25e5c45b17930a442e04bc78fc62f164258ba7156623325e1c52111e215bc4854bc18c7618dc2cd856f0ae20d0c5dfc36906ce24325dec7eb10a62e9c46a469f8cd21a7a5ddc49f17730c4c2fc4bb782762412508c49f14212ed6435882f0f8e2e9a5d9c28f1763064c1cb4baf8fe6216c5d388d8975b) (ReplayFast.packedGroup 6 0x11d25f6c2a30f621ecc378877b129615bc195873d067e18945f687b10de21cf419f86250ac6189c09081b7098e0a8c195856f12961ecc3bd87af0a42141c5fc87b90f822fca5fcc56311fa20744268bd697ef01dc27084d708e60a8c01281d1039a2fe431c88f906be186c44f830d0bf22ff45ff8627067e2e0406782c50de61bd43bd89c9157a002c006800f17ee065c51c874a97ff28f431083930722097414e808d093a06825fec6250c460d545fdc7e3121d2fe623981cd03a2009403b84e105461ec43d986f10ef615bc5f68bf4947b131c51e4bf78ac61ee43e08bd697eb1894311833f06aa0484162890f17e3033c5f7ca130f8d01de23982a30c6e1ec43d781b70de2252c1958bef00e201dc5f8873d058e0cfc06786250ac62e045f9c5210ba62e4a5f8c1d10c6e1ed43aa89431159211e3e388470fa52fbe23986370f621bc45f7833f0e7a07441aa884b03a21ec4378856f0546252c3d9877b17e207443f14bf197da243c3114bef88e618dc3d886f10ade0a8c4a5862517e20b1c06785630f6a1d543d881b717de149c1e28ba9172a13f25f8c7b10de215bc151894b03a22fbe3d9877b17db158c40c884917af16ec2dc829116f12f360e88520978b117c28685d888e7255c239482b893a124424780ff01f6050c25e843f075e10345b388fd0a3208dc2ad447390661f2c41584d7157a243c26289850c4a0974239863911f20d7c58d887488e71f2c419882b09ae2af4487824110fa13144c286250b0a21fc28385630f6206dc37885210ade11ca415c82b12af1f2c419859112ad20ae31b87b10de220ac1a0873d137b074c43e4957866621fa415c6370f621bc43e588330ade11cc39e833f0c4e189426388fd10fe255c43e456f85460d0c06882c488e71ecc3bd87b10546155440087c9106221f40e58ad714d21a1c58485d90a12146c33380c908e502ae03d80ab0c12216c4de88de815701ec055882b0ade237a5d2c015002200fa2b7c56f0ff31fe445f491d858a053419c446788ce1c223fcc4df09c2135c44188db0bd21e344ea832b0f1623fc3c986d9139a1fb442a8825054623440e88b8f06862e942c78635123a235c28885dd178a229417281e50ff12f164598be5056e0ae4437877d00860f7c5e1ca1f04192e963c589690f261dec3f68855104a18e41b388f115ae242a2b7c8830ade23425d1c6b10dbe08cc19d80a902792e7e22a8b1d80860faa2b7c8db0bd21e2c4b48965114a18dc2c787ed10aa20942b788d70a22177415b82b90efa102412b8561047607fc470c3df0a7d20ae4158885118223742608627067e2e3c469482b9056238445e4ad78aee11642dc491d8a0e16745e148e190f21f6c42188e109ae17a455e878d121e27341aa86251172158c2c281d1123920ae41584c10c4e188c19f876f15ae2e7c26b8b1d10a62e3c4254b9f90561304313833f179a2e3c260876f17892e3e0e8893b0e792e160e8852695af1304313833f0f621bc44e2873d12530744467482b9102260c260876f10662af426b8ba7105502ae03d80ab117e220c46f892909ae138426f8499125617e40778ad711a217e43f68855104a0a8c0e88a11061a21bc452836511f20b9c37d89d504620b1c284850b0182198c2cc88f095af0a8c3d88ac3061a2bcc452492991a2220c45f81d10546126450885f910de0c34452896506ca22cc3d887b508b61bc456187550a0224a416340ab8156216c4dec139118102ae0558879137a22e2348c2730d2126f642187db11c2135c55e890f098e13144de87b115ae098c47e825d1176164431c88f906be226c58dc30d07212b5e3ed884317452af63138b1b0c4526f60e887db108606dc378873d067e18943138563098e23f448eca931175238645c87db108607444ab88bb06672e6c26284c71749094e47e862481570a8c26086270c46098c09c8061139e02ac4708a6a82cf11043d541398982189c31182630ede2c7409c816700de246c25d80b316b904e613184c10ede121421383cf00de0eac48e40ab84c60cfc3b78499139e11fc05f8167084e01bc162861b137901ee5ce80ab00f6225c44588730f9a201441a888d04a6224c447845d09b6179c3c6878b0e0a25a4255863b02720d9c1998b8484a7222c4468253111d0cd63da8755065b250c444425388ba136c41a880504a611bc39c89710dca25a43a784ab09522acc31d863709f204e421b83670666104c33786c30e5a14241fd425388ba136c41a88050f9a2af4129863b066612ac3a4855508da0abe1e1888884a70abc156845d0f621ebc3d985550e0a11b425583bd078a0cd409b832d121229a40e785790526094a55ec45d09b620d440287cd157a18ec4b2863706d20d9c443830d0bf2127442f888901860f0c23687390dca1b0c25485090a1610dc47a4abd88ba1ec43d787b50aaa1764382875508da14242858507095612a427c83c5027610b45c7443d8b2223e203dc0ab173a01ec3f8882910b2221446088cb08ba10f446e85eb0f1a234c3efc1d1172510f6460845d110a10f446945b388ba0a8c4b38a63038e073439c89710dca1b0c3a784ab095213e409b813b074e104c482443d854607444b38a1310e101ee0558b9d087a16cc03d84db0fbe22da195c2a317ad01ee21e832b0bd61e343c5879512d21d5403d87df918617ac3c689d5139a)) (q (ReplayFast.packedGroup 6 0x2b407b4bb386be0d94452830d1166010c51c8bb30421082e1058b2983a22342105c0cf05460b1c37a89c90e821bb44b488ff0de61b641a08343067e18243f68855104a082c31d863909c2137c59488a505ce0b945a180f1181f07a4606c68f0d26199c1dd8a6896530c344598043147208440c9828f0731082e1af8365114a0c341c88393051e064c1058b2902252fde06786090fda215441282a3094617b43c689d50ade0cac16381c7137a2fdc1b483670b2e2e4a5fac1bb0475291e37689d512d218ec26b849d09220ca44ccc101114906b62518883035a284c46d43298df61ebc104c2e70c7603bc4cc41ad8bd61e344ea810b0fda21544128a510e7a1fb442a85eb0f1a27541958609104a042c5288c0906ce0da43c589690f2a1d542b78a4709be1a3c534867d17260d94452830b06be1e4c36c897105460cfc1948709072206b4147820908da0efc0234a518bd61e344ea832b0ade1e543aa878b12d218240e389bd17ee0da41b38635148d0ca62e985eb0f1a2754195856f0f2a1d543c58969021618243f68855104a0a8c604835f06d20d941b38329148e229426f830b02022e4c17e81e50d2d01de055807b00ee182430688d90fe6216c199407780ee22145fa88dd0546216c3f98a3d142628ec46988710ac623f40e880cf11b20b1c2838a5097eb216441487f10bd61e345f688d292af0adc15c8758902707bc0fe849709ce2e920f7c1fd07c22e9203bc0770546255c5fa81ef0bd61e343c9878b0f2a275436c89690eaa252c2b7832b058e033c4098849103230241b48367148e137c6034a47948e066427e4c09854617ac3c689d5058e033c195856f12961e543aa878b12d21e4c36c89230c76138426f8c03180f1a3c35e8a691803066422c850290270a8c4ea894b0fbe2fb4019803704191f7e04b809b042107be3ef835f06d20d941b38bf51802301c31b859717ea30046038637119e214441084a30d1e204c37986ed0dea244c36c874113921d5437f8851104223c4358807f0da21a4c3f482a31812015c1a081ef08be118409e8667181708ac19d41ef8d86142c0f7829304153026347867d1812301427c80470b6a0842409c8131145301e45188511042137c34788130de61bd44898741180d302606786930d462fe44b3819708c203dc0894c07980e233a409c85110a61fac3f482a30ade0cac39e82c714d20cfc067841110da0c2c1c98391033e204c12e8a3a8fbf2fd4600863b0c72135c26f84e1119e1f7c37989130dea1d04603c8b1180b0f0c23685d312611f7e467885110421fa4151856f06560b1c06480cf10da1f7c36a86fb0e362e644518101092e0f5c45883c307c6115448588f1180709b413b820a8fbf233c42888210fd2273423587de9803233c42888210fd20a8c3d887af036e1bc439587de97eb128c01281d1038e073446785eb0f1a1e2c3ca89d512d21d542b7884910322fdc4de863506d20d9c4158b938bd61e344b88bf4937b17ac3c589690c76137c27086390f1a27542b7870112e2071c01282a3173626f422f846d07461c224dec6690cce1ad4349813d1801255e15188310f922004440887d0bd61e344e689d5172621f440087c9106226f40e5895717ed3006139833c9633072c2f5878d13aa15bc38082a3173630041608b18980317ac3c6897114ba11d458483c514d12fe63478a69078a11d25fbc5eb0f1a27542b7878b12d225c431b863909c2137c1b38bf58d1e1a4c53483bb1736199a5f6c9d5139a0a8c0e88b938e562e4a5cdc461019229721ddc45f077611b258dc2a31042214458d86ed11fe1bfc1738b99015a0ce258dc2a30ade0b14064882110a22e6458d86fa97330b9c5a18b9901e92c6e3808b1986721a4419b4a478d7a1a3c415c9d909f1186e41d8a47105d11ce509886a80ef11cc03b8bf70c36135c27084df0c6a2c6c41581210e3e12dc58c85dc90570a8c4158627067e1cf437686ff180120ae5f685631056284c5cd87c690572fb42b18a3d10562e6e0678967058e174c528482b8b1e1644262890f11fa20ac4354b1b854618943118bf5067e0d5409086ed121e23fc37f801f0f721f0419c833704e61a2434986a517f20b9c17280ad01ea07a4333845f12cd186e6018bed1636048430d86270c760cfc3d886f10e792c6e60185631636189c19f873d0de6244c6028b9b17f61f5a602c5210a4e141c1e188ae9637300c602863b06be259458d87d3061a2ffc2fc4b1b8c4218ec1af8a3d121e23f412e8b1b16bd30162b18a3d05461ec43d787b5036e1bc43aa894b0a42174c2838ba917261ee447e881c98070a8c3128623067e0d54090873d121e1bb44b4896517f32fe43f14c01867204cc25b4bfd8a22156a5fdc3c30a4d2fde0e88bed0c4a188c1aa812117f52fb63f1884b147a23f4423c591119901de23982a300ee135c27084df17ee2fb431c88f906be0d9c30d8847113e0c342fc8b81019e0b1c379877b17fa158c5ff8c031579211e1518bf90ac6211c37986f50ef627246008c03801600340078a170e9530065fc8abd0c42243c12e8391072a0c346008193101220e4067896702261a2423086a501ed211e151873d058e0cfc067862718020e4412e8847121d3006192830d10c12fe6312862317ea0d5437a890f0e82002c006800f0fa60c342fc849d0f8e1d2c0678bf38786) (ReplayFast.packedGroup 6 0x9c4119850d0bb20e945a84b9f817e230451b8483076a2e7c45a4c1782ee30a235bc7a30d23271c51640018862128c03b8603182e000434846b380261cd2348cc59123a200441882a3068a138426f8a670f461e7437886ff12d20b1419c83370c7202a434840018c06000234ec0130ee115264518c4710d9000625182a3068a247453387a30f3a1bc437f89690e7a0cac162878906720cdc31c863b038e02a413984e1027a1acc35a869d0dc2034c11985490bb21adc000884918a5247615183451239317e25182a3068a299c3d1879d0de2271c37f89690e7a0cac1628339066e18e431d81c7015209cc270813d0d661ad434e86e101a608cc2a485d90d6e000462985ed10a124761a687a30f3a1bc437f891c98bb3164408884109460a8c5338c531352219462dc49d0651316631d8c57989a1eba62ac34d13da2cfa629c4df09c20a8c1a28a670f461e7437886ff12d20b1419c83370c7203043484c51917a313e6278a2c982f10c403b8365182e21e443a8b01187a2202627c78d189b26a45334c17886201dc3018c169897242c03d88f0989307341644c4789ae2f9260bcc2f06ca305c4208c3d1071305e1b2835f094630d435486d7182e311401a8033006e202408b830d03260e5c147820e988b0d1415186f1058a030459f873d038e0cac4a58a670f4a1e743d3876d0dfe1d541f8857386ce0da45ff43f186ce0da4151834509be18d434988f10cce242c5d183f10ae614342a54c438b2e18da60bc6f1068a0a8c162836514ce1e9c3aa8c3b1886054427e84d7186e126460b4c4394ce1e9c3aa879d12d20d9c1b4807b0de20a8c195894b180d31063608c3f83322de42814021804600841f28114987b12644a34c3b902228443fe4c39800a143c3614c3791362f144324c358f46299a617ca670f46271c6178a2d10a130be53387a30de21e9c3aa879d12d21bfc3d2876d138e30ba619c101025930be1a282a3058a0d942f588a3185e2cfc0a8886d09fa30c6185882a985f17ac45e83450e7a071c15182c50656252c2518365114620841b3836905460d1403d869311e2242c5d185731566208426b863517ca21b406086670a1a0fc42a54c2d87d620f24ecc36706d22762615c73d0656071c48249d98bd61e344ea832b121623c426f89d898530a8c19582c50cda02a435a813c93b31ec43a886bf13b223c249dc93b065527664ec81990a0110c603b8431184f221453387a30de21e244694bb1877e22d2218c0770c0610c45d84c2585461e8c3ce86f10bb21bfc19c8337035e15241198057039a04f406482c8983f0d1434486b514ce0a8c3d1879d0de21bfc60f833897630a8c1a28a670f3a1bfc4b483370c7218ec1398bb115fd308e2a482329763299c3ce89690c76137c2708639068a0a8c37f833704e60ce43d387550f461bc42aa89a9094627ec60d8bb11062200434488f10d6a04f406882c908de069c5d94c1381a20b225e2c49d17c52ec62aa8c1b0c76138426b863904e61bc425182a30e7a15bc19582c5183e071c06786b30d6a2ec4370849d04660ca42488bc5020220243334aff89c2299c3d189c718262bfa610c8f10d62307e151856f058a032409e4c1d838e2eca60dc461019211ba609ca670f4615544fd87a70eaa1e744b489c70de20a8c1a285e70e7a15bc19582c5104221440e380c9015510c603b860308620d1453387a30de2304c15182c5019e284c42e4c1394ce1e9c3aa879d12d21e8c378855506ce0da4151834512961cf42b7832b058a071c06480cf1825305e509894710c1304e5098bb1905a1ff40554431855e2c04440425b89fa18dc27c819308620e4c1cb868f04b61af41ae8149033120ae3f5835f09ae167608082f9092e0adc15c83df0f6d0abe53387a70eaa1e744b487a3138e1bc42aa836706d20a8c1a2873d0ade0cac4a582c5038e03242f3882110a202ae606807b89be20aa03bc07b00ee225c41b8895015604e444540ab912a21cc2ce88931762223c30480ab0c761ec40db82ae97ff2de427c42af906e1f3c51d83330ac6224428382af0a3d02ae30480aa957b164444840ab906e1f3c26b8abd121e09042708835100a1f3451d83331426158c448885f0b2218e43d887b3036e1aa43bd80ab0b722f5c2dd820709ee033408c4bb18c1220dc3e7835f06ca221c1868a3b066617e42b188910b222ffc31b87b30f6a1dec3aa85bb051e2ec427e4bff8f9e20dc51d84d717fe2af22cec88f10e6304c44a8c170392167260cc26d04ee083c02188888b3b18242f3878b12d218e441b87cf183216741998890983318242f3878b12d218ec2708639087620d440287cd11e222241e18bb31431305e2f3878d139a02ac44a4c159516125c17d836f03dd304e44a860906d20d9c2f3878d0f1627343b4896918250eee34788f107762ecc52e43bb819a030c53483bb0cc5304e41b87cf111e20d440284a314760ccc2b188910a0e16445398a870a962acc1de843507f21c9c478420b848e0cea0d6c50b0a12198a055c8370f9e223c51d83330ac62a4c448407780f602ac03b888311be06b44378b2904152fde5318bb388be1184331420b819e0a8c2518bf711b6082c16286f513921bb44b486ff0de61b643048855104a2ecc19c83370c7618e40bc827309be23c43588c13147222ca609c179032e04f423089669823)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3e304863b06d224ec1d885eb0f1a1e544ea8755129a13f427c81990d7e116448540558546015445e8865020217a43c6879513aa1d5401d88a90616116c2818193024e02fc0abc2c703a222e202ac6090002015431c81570d6f027404c88510b3b2b24281405580aa167404e809915ed055e35b86f10ade1adc4e385eb10da135c08088b1092e0f5c41087e90aaa306c38e84df09c2128c30482a302ae1d3c380859908b623c41f186b1077e04f4485834106711ade2c784d70c120a8c38186b706860ec419b833911b621b41138133020212dc25e84970c3a13141d7843f17fa103235bc4a30d6e21b43e287fd06691ade3a8815789be138426b84a30202125c1eb86b7104222c42cc845b0d1e055a35bc5eb0f1a1e4c4ea8a23129a0cd4348c033175a203219ac60914a2302202ac59d066a01522cec9c70bd630c4436433587620cd443643b18bd6245c2b7433581a20d0c1af84d700760c2c080849702921d4417c82b7057203ac09381930a061a3409984bd075e01de22d874a80ab1d4403b893b104221b4185805900aa18244ec882a80ef01dc013802308ea25d44a6407786ce137c270807706161ff460341578d7a2f7a03bc35f09ae01dc3dc859d0ff901de1b384df09c2301a000c0770c06000444b815711160cd41d88b8b111a136c35b43b191260ec434887b08763224c3c7888d09b6224c41a88050f9a185c1a48a2d07621a6a19ac077066a2e2e5c587ae848f0d1c30a8247066d2e7e1b4836711e12e2e4d487fe866b000403b8603112e0cd40ab888b0ffe1e8c5618b8b0d6f259435b4b8b89ae126449585f901de0c344438af385522bca35bc499128e221a19ac001112e0cd43d889c7145a224a1d2c36f17710cd6000889300ee180c44b8835100a1f3419a85eb0f1a1e544e389a90eaa0e9458b869b8c760d9c1b486170c2613e403d8347083224321d2c4df09c221cc2f5879314461b643c689a9106a20143e686170c260d1c1a483a50c723064478890b0832106c58e8888874b137c2708835100a1f3434d433591261adc42f889302ae222c41b87cf0c2e184c19f834706920cd44b2863b110e0d7c5c5433590be20d440287cd09ae13845f28887055223e42f5878b0f2a23fc3aa8b43173d0cb626b8bc482af20d440287cd10e60e94449832d066a1e8c3ce87a9135206dc2aa86a915861c744b486390c76250426b84e10e76217c0ab888705520b9c4c88b4301e207a447886931766199c44483b708d9055e2708835100a21cc17185990d261a8c4478c1702ae13844398835100a1f342cc88f112162fac444473b978a127444382a906510cd61d28893065a1cec19a863a977320dc008801500261d1a39dc873074a224c19684df09c2184c30b8349068e20d440287cd0af6242c47885990c721ecc3bd8bcb11110cb64398bb90f461e943ce87a70f521aa43bd89690eaa1cec03d832d100a0d9c1b488350d261a8c1b28635183e2eec0abc349019a065c0ab8c110225307e444845b0526170260bc1cf180a22225ddc805106a23c43e6890b0af62f5a5dcc365110e0c341b3836906be20d440287cd0c2e184c19f834706920e4c0c9857b121623c426f84fd0e9a25a4621473b9426217a1d2c835100a1f342f3878d0f161e544d489690eaa185c309807b068e0d2439d86390c7613842cc83a4973f01ec3478c4b0d7a10645ef4b8b82020c2c1c9839105fa067413d88128e7720d440287cd06d21a6e1b383a591e215ec485400180ee0004613425b82020be415b82b90e761eda000c001054601dc1a2860304b620c43e4880110f6136c2188a6706d20d941b387a30f3a21d437889c70dca25a439e82c50c6e17ac440830d074a268c43c43a588ba03242ec84a90352034a12dc00100ee180c12d868b08621e24461425b8d160e9412d836706ca0da4151834512961cf419582c5038e1a6c26d8a670f3a1e9c37289690eaa2e2c62a80c109b62ea42098c3d10112e2e53387a70eaa1e744b4846918762d465d4807b09fa1a3c0a88b8a8d370d9440a8845113a30d45dd8c4510cd096e1b3836506d20d7c15183450c221a6c53387a30f3a1e9c37889c70dca25a43aa894b0e7a0cac16281c7145a2084428825b146b3154060841389b601ec27c88f11216198c20984630951096e45188511042136c436830b04b51a6e62788c6874b0a8c1a283a50862205442288b714ce1e7437f8969066e18e431d894104e6138460f443189b631621d3c7a30f3a271c4b485e7146a18ea1d2c3a514ce1e8c378878911710e96151834514ce1e8c3ce87a70de21b944b4875512961cf42b7832b058a071c06483a509b6117431b84a90bb210dc2a383a708620fec396805b0fea0022218c41309f10e960648a670f4e1d543ce89690f4615541b38369102a211405542af855e3142069c437074e23d2000c431000222142518077074a034c345c6f70f52299a0bac175015a04f2069cb0111ba180c48e88590fe20a8c1a282c514ce1e8c3ce8ac30e3a1bfc19c80d3173e30a40ba82e7114e0c3451b85f881a702a4460887101a6127c5dc869b114e1abc173817502790e962188001110a128c1518077068a180c58088dd14ce1e8c3ce86f10e3a1bfc1628a1310e22e7c62a82a30de20b1443880c1110a1cf40e3832b0e3a216441487f1182e1a2c615833b0dc6) (ReplayFast.packedGroup 6 0xc00381af08cd143e1f48b7f07d50cd649d85eb0f1a27543e2894d0f26288c3bd84df09b618d419a850f102a2e7c4858ad71185143e3e2894d0c6a0d9c1b284df09c216745cf8b7917ae143c485841b163a22622cec0390d21143e26b84c1096e1dbc31a84df09c22e7c5eb890b0ac610442878629107e2612287c10b00861154286c3e907d60f5c1da8497090a04140ad80e6818b13043b7847f090212dc25980bf02b602cc0a183ab083e0b140478081067e103447e8628800b015426f84e109b6135c30482a3066a031440a887b10ce2f942f5889d0f1a1e2c1b2800511f1031626b82a3018a21bc2f58be509361e2c45288ff06ca2c1a062c33509ae130425b84b30266031219ac09d01321672062c4df09c2135c30482a3018a1f24400885d0bd62f943c6878b0f2a21d438088ff0eaa23e45a18b230d120d0c1a08c40818b135c15185eb0f1623fc0628035006e1ff4174822b97ca2022062c5eb0f1a27544a687950eaa1da4380893b09be138430482a3018a18e419c833d068609cc60340c589be138430483670c6a2e7c34486c10dbe0fb43b782a3187e0d0c39e82c50676071c05f80c5046612143318545083e1eac28680850a9607364c28aa480ab1824151805500f218ec31b836906ce0734418880110f6220443c845d1566165c5cf872714be143a0e6c6090c760d9c1b483350456182431d8b6503990cd619a8ac88293182431d836706d218dc2cb86890d820a8c0a48b5106860b1219ac6090c760d9c1b4863705460cd4463882110a22acc2cb8b9f0b7f1c9c287c45d17121d443a785550bb21c1423684a9074610541fd43358bd61e3c3ca8755175101e626d84e109be1f7440a884510f622dc4638079127617ac1d883350f2a0d9c3aa8c06829306645bc850082270f5c1f440558946182402a811312ca2dbc43a889b107216fc3c741138546138426f811310621f24400888110f221d42f5836511f22e6c3c6878b12e2275447f8b9913222d0c0678a6311e20b1c0d28bb28227137c27084a30c120a8c08981491082204445e889b0bda24ec1b288f90f1a1e2c4ea870111fe1f141738991168603c40f488f10d621b7c2c8813d04660cf20a4c4df09c2128c15180cf0d4e01e446d87e91042228c1b2814911f101e626f84e114a20d9c03c411389be138430482a30226210440888bd11360d9447c85e90f1a1e2c002c9d511fe2e641738b430006001405380af11e20b1c384859103a2143a089c6b709be138425186090546044c3f4882111460d9447c8b1b06860d042cc868d8d1e2de435e81990a061d442aa8ac318362e62089c2a3076217ac3c588ff02260cd401a803705d6202219ac5eb0f1a27544a68334822717ac3c689d5129a1e543aa89c709be1384304836506ce202434789d90d7a300202ac4a30c120a8c02a81130c760da41b385bf10621f24400888110f217b4067878d0f2a27543aa856f058a13e41a08b788b7f182431d836706d20734115c7d91082204445e85ed12761e343ca89d50eaa1f145ff41cd8c1218ec1b383690c6e0a8c06786a70b7e1fa44108597173e1ac43468341039a0cac4b386ed08c22ecc37f822b0676015c09e468d90421fa4067810b16f61a343a845bf819e1a9c30485ed14a21e543aa807a8227128c30482a309c2137c08988310f92200444088790bda033c3c6879312e227543bd84750ade0b14163834102ae18e458c887c82af137c27083670c6a2e7c3478b7912161b9c20d82950b7d044e26f84e10946182415181130fb2210440888bd0bda24ec3c687930f2a2754380877b0db21d543e287030c7216442cc88f116f21ac436f850302ae0a8c0608111027a0ce419e82c1046606ac10647039022210426f84e106ce18d434787028f8b0a8c1a18a6e8e0721043ec8a6915ae22e2089c4df09c2128c30482a3019e1a9c089863900f2236c3f48821029316640a485550de2306c195856f058e071c60641498c12135c25180cf0d4e01e43f487eb10a6208438184e109be23c45dd858f0546164446a8511171a05241a188fd0f8a0cda5c6c821019e1a9c47887030fd2128c15189bd058e1bd43a08bf9119d26f636f86b1054607440e3823317662fdc19e8739187204f203cc0cf09be138430482a30bda29443c6807913aa26f416346a7813a026404b850302321aa43a8411386ce033c26f84e10546294446d87e910422e7c089868d8aaa1bc45318c1d058d044e26f84e106ce294441086930d46033c17186a70686065c2b7868d0dea30444e481128d4f182426b84e109be0d9c52887e90fd6214c4108b9f0e062eec3bc87510c6a033c15180ab0d4e2e325ddc2a304820d040e6890f12ce12dc5d9813318152e3641087e9019e042c4858b79171603bc08a85c117ae081c20d8b8c9717128424840ab8c120a8c4b889d518360cac16381c70155294606782a30bda24ec3c6879512e227544e4894d058e071c1dd80350066045202ac60900aa20cc3e5888110ba2e2c528863a9717217440088310c12135c27084df0202125c1eb8877171618e422d85990bce1a3c3c9867d144601141f44b8b8f9620cc528c35f1055015602a8a51159322f456588a894a329444288ac917512946304863b06be1e3c3f5885310da20ae18587b782020be417e8add057207fc3db881307be26323e2c2270ab5)) (q (ReplayFast.packedGroup 6 0xca438d89d50e021c0a194c0430ff102ae26f84e10fda215441283670c6a2e7c459845b015501e642b87ed0fde215441286090c7625941af88a500f222cc19487b710dd16fe30482a30c7618dc559836906ce2d942cb85bf11e12666080849d025d24065d987088ff32c741f483b707b11c0e06782a30ade0cac4de82c68a1b156430e84b281571c0c22d80cf0ea21de42e082930a06065c055890b0e361432194c45b0c1218dc2cb8b9f06521c0e378871d146a14361df8b1c86531d444a1412986521fe446484db0fde0014000850d10de127c19287030f621ed43788ac30eaa00ec459845b149a22941b28b2910de0a8c1638129017e0b9c4cc812c8e07001419487f911921434437832509b61c0a286c4db0a1a1c3e4a688b28a1b136c3f68855104a11a4304863b0c6e2acc1b483670b1e165c46b866f173e144438788b30086116c4808a350de61b6451183e90a1a2d1251ac7c50656242a480cbdb0ea21c7458e83c111a104a607782a3058e02fc094819309fd14361eb81d117850ca600282a30a1a1fe419487b10f6a1bc4561871d0eaa28d4437849f064a29bc45282e701de00ec096890111a129be196849f007622cc22d84ff03262ae251ac4991166010c22d894307d2135c494c3d7091d0ca63f68855104a1824151863b0c72250426b84e1093224a44378be5114a0ca45238701065616642c888f111a21b7c0e88231058e142c0d6823301520cf2494c609093218ec26b848f125618e415183d701de164446b851107be177445980b90086116c1f4877d0e320adc47f82e711491fe6002865b00011bb622d88b28b670a8c1a08c488a1b000400285b30f6a1d543d886f106ca196c45280790a1a135c3fc8be510dd1436286886f06ca229442b87ef0dd9143642a882506560a8c4a5850c8b670d9430489290b66135c32d88a5178a21ba494c3650c1216cc26b87f98216196c45284991256123c08286b7097e130c07384830f5b0ea41e746b7939e073425b45b38c6e163c2d984bf0242130c26087ef114a01bc55988d70a22177412b82b9056e10243be45b38c6e163c32d88a51566235c28885dd05720adc3be84090f5a0abe35b84b280f30c34003c65b11490016002807911020d1430482a3000e0abc45e8a670f3a1bfc4b483370c7216cc31d400790a220843f48881068a18241518007118e136c2188a6706d20d9c3d1879d0f4e1bc437289690eaa24cc162832b038e28d45a845b384e62bfa157c609055d01e66278004800f11a43048c2f123a11a43048c2f18bd00160038005130622f442888210fd222043da87550f5e1c143d886f10c120a8c2b787f900f2231c22e85b30e1212a45c384aa8ff3001400389830546220445e87b113b21fe443684d710a220843f48a511146040418588530fd624a460a87b694a3137c27086f10ade0cac561855505460d9417281e903d6306c606492982020ae415b849707be1dc23fcc7b10de2033c49482c6818b0ae42ee4007800a1ec438e86090546294426b84db0ff2220446d88c7000e130406284b70216073424283b51162297e22d8b1c94a300143fc89d8949b126c185810104b60e1c0974a3991aa141c46749d9916225363da87551285240605f8a4c8ff3260c00245498982126c24080d901c211fc3b78be509ce040424983a90a9201022b4c9010bd1115e22b85690b711f6615b85190bb91e3e5c78b85067e2a920a4c137095501561f48b7f1639001600280550c122dbc31b8ab311aa1fac2c785110bba0ae415b81490f311c0e3048965114a1fbc31d835f04b51bb61af87b6841719740004055800a015410546b7831212ea105c609156621fc31b896510ea163c28885dd05720adc39a814987be150c29b405580aa1824002863b06be259410585e90f1a1e544ea8755129a0cac0a486918f721ff4404830b04b7126c12d4149975205222b9c1990d121b022a4cb5d056e12ec2ee85190f55143e0ff853e841717b43c689d50f8a25343ca87550f26288c49d8609041618ea286c7c50ae5119e077811488232f9444c42c1905a2f9441c422b84561ff2105c59d175215ca0e6c15b0166039a002c0550c12135c26d80051102236c46387eb10a6130425984b7000e18e42c888d5080210244c2862911fa0f3c0ad8484818b136c46384d70a9221b424d80c513aa0ca2003c4d709b6231c26084b70266214441084df09c218241b283670c6a2e7c2a488a3000e0a8c1a0829306561bcc376877b0dfe082c2dd40078982214441088530fd61fa400386f30dea1dec4e481cd0196065c51c88b0839b242c5eb84110399001e08584c1096e214441088530fd61fa43e2890b16f210444588985008618a42b18bd70ef21c74286400580aa11a430487f9000a17ac3c689d50f8a25343c9877b0e02137c27084db09ae015430482a3000e20c4400887b098212dc0998877058218e419e8339048a09cc19f88f100fe18a448586eb0ac6115419ac2950b850b06400883109be13841b3863500fe1bac22d85b90b82093414a4007800a17ac3c689d50f8a25343ca89c90f26288c36c84df09c2136c02a860912760cd431c8007102a21142cc8b790d261c5445581af8086143a003c70109ae182415184c1096e04cc19e8339000e026404b811905821f7a003c27309be138426d84690b22167447886df0466) (ReplayFast.packedGroup 6 0x1e60108895112e000403c82c1038d0cbe15482e7173211840538a5c8583224c44588730bce1e2c4b488ff0f26288c3c689710c122b2c26b84db09c2137c44682c110be0cbc49185911122163c42f8835100a14442868407066a221c15482e717321184053846e866b20dc3e7830b0f6e0dc41d2432f906e1f3c1af83651056221a160c45b0216010c250892907d1090623f822b8756079e20f83ce838f008444440798042224c44b8609106a201443988890bd61e343c587950e0223fc4b4875500f601e442f845b1596140c26b84db09c222342a484c1096e221c09982a911f22d0c59181530ae501e62f587931446225c085845b15962c7426b84db076a223426084b7008f07342424021800a008434580471182299c3d387550f460a8c1a2888514b615bc499860310b220a43f88079038e155415182c5019215bc42c88290fe211b42ec83a3176230aa03cca6700f21e9a023c8850076011a05ccae70a05011e58088dd068a0a8c16280bf116a11a422d8a370906299c3d187a70e3a1d5405c850310e2064c19281308043001400088df0cb60014442885910521fc415188dd004223042f4878d0f261e2c3ca893b076227344ea86d90eaa234c0e88b8f17da0b1c19785cd019e032449885210a46106c1de86870cda1a0433386c1008e1a5c10881e70b6e30fc27c81730a05071e0e38bc11612116435e850302e60662055c45d08d901e63aa89431169008600288df110a237442c88290bd21e4c3ca877b0db21d5401088d303a22e3c03c83430982232c26c84dd116a116c28180ab0ae60a4460185c08043001401088dc80f317a43c689d50546074416380bf139a01e20bcca7311b104a60ca84fc81730ed452f88b48157001446e88850bd21e4c51186d90f1a27544e6885910521fc415188d303a20b1c05f80ab1196136445a845b16e22c7414883c1146a23c2055c4c100f32a9c3c7402197ba00160028609054601e41a280211062200405c887914ce1e8c3ce87a70de21bfc4b48755015610c419c83370c76250431c817904e63082055c2a306ca21d405584d7178a296c42e40b9804201e400281290c1220043e488310546315c31d89410c72135c27085990b221264247892b0d2621fc1ef80ef0d9e14442ee80b90e6a068c15b81ed10ea0bac34289a90df504a60108801106201e4304836906ca0d9c43a812910ba311c53387a30f4a1e74378877b12d218dc2cb868f0dce21dc43e893308b615d40e9833482530084002836706d220043e58833106201e4085812909ae136c26f863510f61a3c37386b7097e130c533806f0f4a09043bd82950b82116c43b412994ce1e9c3aa80aa804301e40028021025218242188345054608ac16084d709c2137c1f88a670f461e744d48ac312d218e42d98411105a316c20945b3806a00dc3fe82eb0b651046151879d0dfe0cdc13983390f461bc42df807f0d1223c437186b5184a11845d9813d038e304a1f8c22b0582135c3048431116e30dc48e8c5c8583182462c422b8c120d141518c570c761044160860905463154218881118a504a61b2822b09ae04a461b841307e21ff42d9cbc51011104e4168bc510710fc653387a30de21e7437f87a50eda0a8c1a285bf09b6182449982c5065615bc0e380c907e104a61a282a3058204a44088411819e299c19dc9ed05890b0642080cf0d4d04a630482a318aa136c1a28a670f461e943ce86f10eda1bfc2df8933058a0cac094422b8456299c3d387550f3a25a43d182c112862032160c34505461bc4162860906ce0da45a8422b86ce0da41a286090546315453387a30f3a1e9c37886ff0dca25a43aa85bf12660b141958637038e033c060884110222acc2cb8b9f08262e8a010c00500f2008427084db068a1824151833b082208ac533891d0f461e743788ac30dfe0b141738339015203d44d881748457137c27084db09ae0d1430482a3058208ac53387a30f3a1bc437f896906720cdc31c85990b2201fc34486e30d6a16cc09e8057029a08cc0e382c88b67000c05485b30465104626b83650c6a299c3d2877b082215d444f892b020221a2208c4d70b72116c20888628b7f008c01282c88677138426d83450c120a8c62a833b14ce1e8c3ce86f10dfe0b14499832b06720cdc06081c7027a1ad437089690c7216642c88232867718241518c55068a299c3d187a50f3a1bc438e877b0eda1bfc4a582c512660cac06081c70b3a18d41b384e109b6182419483f1065b026c2e041298182071c1f8402180f2315c03c80210c1218ec4b2835f0d22182431b85970c760d9c1b48ab300f200841a28a670f461e743d386f10dfe1d545d481288043315c304863b004220344a18ae714cd00861b383690c120a8c62a8c350d521bc4010832b0652299c57384f8865302745bc4129973e1b7c09484fd00ae0a8c0a8814b05920cec0e38232825315cc27e4079800a000403c865b110502ae4a1887680f3001400081290cb622fc03c88c909b61c3c26d8855104a16fa03cc7ed10aa209403c87b10aaa1bc438e870f1166116c055886f065a294445240ab8546033c3e28b1d058e0efc5e08a6280f3128c3f68855104a1824151807909c2137c055886f065a22941b288f9148e1664195856f0d1902ae26f84e10fda21544128609015618e42cc859111e219bc38b88b308b6))) (q (q (ReplayFast.packedGroup 6 0xb1a58dc79b053e1ee400f81ad0d8614840e58bb28c93003c006800b01721dc426b85e115fe1e2c4b486490fe62c6c5b8c6090c752c6e5b886499332003c006800b0bb6019432485630fc615943ab8b1b0c4624ec2ac855f0b5208ea49dc00f00ce24ea58dc00f0bb6019c3218559088213a4205493b888212c42054649971a24ec3248b1a92772e34007800d001602e43b885e115fe1e543aa87930ef6135c171864d0b1e16ec1478bcf133224ec1ca4b8d8cae2666007800d001626643be428d83ee0a6414649998c062664007800d001602e43b88b7f9606184a3cdc00f001a002c05c87710f361e0415887470bde1e344d48b7f1713299c3be4b7f801e0034005879b0f022e245bf8af49713002c007800d0f361e045c382b10e8e1fcc002800b001e00343cd8781061202e43b885ef0f261dec2ed8065005200b40fc821f051e0a643f187d70476116c2e185c10ac615942c7855b0ead2dfe005800f001a1e6c3c08b8701721dc42f7878b12d20ac43a385db09ae2dfc3f980050c1218dc31d83090b1e0d7c0fc853f091a0bf25bfc00b001e00343cd87810562195c5bf4b878562003c006800b01721dc42ef87f30cae2bd45bfc80f09e613c432685ad012529ae535873296f71f5c5bcc45b0a0507d60fa836f05f91e6e007800d00161e6c07887c716f2007424d8a7496f31e6c05380af001e003400580b90ee2178452e4b7186ca1fca3cdc00f001a002c05c87710bc20a7c3cd8b070f1623fc17387e30e96003c006800b01721dc42f0845b16e21f6c23083c314312dc61af800f001a002c05c8771160e1e543aa84f909ae193c3f98ab90c5e2b1c3be479b801e003400580b90ee217843cd87f316e2195c3be4b7195fe1e344d4899916df180c309479b817218b432e800f001a002c58387950eaa1e6c5b5c01d15722d964a1874a8f37003c006800b01721dc42f082e30c5a197449d846114ba032406187cf0f8e0c5c3cd4b5186d62d0c4914b4589361f1a594c4c109092c6e537864a9633065c2814b07801e003400580b90bde1dc2407c373101d2bfe007800d001602e42f4877095fb074454c4acb8316049a564c0cf13c60b1255cc02f0056003c006800b1557121426084db0e652a9e33987b094ef0dd432640b981721f3c53b879b067e0ac43e1800f001a002c1a9877d0c06185c3d38755154e1fcc37086590fae250c26b8a410c9e125c1bb83d0954f02e43e7800b001a003c53b879b06a61df4301833f1266185c3ce86ff12d2019c03184d505621f4c4b28b2309ae136c09984b70e6529de05c83190f9d071e0e887c10f72007c0e38a47126126f6284850b121102e6005800d001e02e43be865b137a17d4007800b001a12743a285f712661f6c3f180cf0fae0f0c53b8aa70f960af418882ba954f1f5c14f85b383a216ca4dec7e30fae24cc55587da8b670f0c49882c70ba616ca3a1c3270bf102e6007800d00161d2c55389bd12661f6c14f802b00521f8c55c85f30e86033c3e38131032619643f985fd0aea116c05c8612957324cc3ed87e3137a2aae14f8bef019e1d0a553c9bd12661f6c14f800f001a002c24e87d70e8a033c3a187e294df193451ac4f309e20dd40494743878611d43a186f7058e074451a4a51805600a46194a358a821f2a4dec7e312661f6c3eb83c3137a1bd43a08a3508e929362e98470946b24cc51a87da948f14242858904937b24cc3ed89bd146b033c3e389ed893a0c942fd49bd8fc624cc3ed83c3053e00a401682c703a21f2c1918225051e11d42ba873f0ef61a0a37ec3c303a21bf24d8c3c5077a24124ccc5750fc525d62d186bc929b110425d40fd805600a40ce80fd024d252e015802905fa049c144819d012524ee006800b06a60aea499c49914e924a60e98a92923b038c16d491786b20d6c037490389062302415c5b912c217a23fdc9cd0eed1fe60db86f10a421fbe2ea82c28a1b0f0c22e850d0a3d1ede0e589028f530d2c2c086148f1f142c15287088e770c1c17b470f868a1c36162897508dd1c0e27885ab0ca51b8632c8a128dbf0614084427585ce09d417446c583f20c4411046c181820a9c16246bd8bb62daa35dc013002a00f235bc09d012e30b2353c45d09551a5e05880e68d23074416380bf09011a36067868b8bda245c1624685834e090c11946818aea170a336c5750b7117663ce86e5095116fe36287a88b6f074455545b392ea11c22beca730a9327d4559450d92261aea20dc033006e20640e8820c865b027419643678c120d9c209c5990c7110463ef81d11091071e1e285771709015603c80010042225c3048835100a1f34439805509ae138426f888908b610440e3868f0cde0fc438b87a313521c740d7873b10bd071e2cc8291038d104622d84df09c2182441a88050f9a0d9c31a868f07e21e943bd87fb0b710fc619a83b1874629a41d2c57b0c250e8e1a4861680ab008444b8609111201544a6863a80ab008444b88890c1201544a6863684b70f2c386868680ab008444b8365110e0d9c1b4835f10e6000403c88890076116c41a88050f9e165c337871704b6217c02187ff00aa1e8a12dc30d093a04044cc82f9025a096c0cf82b901d50d0e14985c2866b0d1c160c57d0c29082e27c8ae70c2501e60008611041500060108001112a196c03c41c795fa18e202ac71d00a9) (ReplayFast.packedGroup 6 0xd722f6c33f001e0034005807715ca1df22b4c57507dd118625984490ab1117e2d384ed0ca505ce0b881730c75115629f848d0ca510c617a8496883b07e411043ef8c0618521b6c3c3149a23ca197c6010c2d0b0636781ec84df1644299424f8676185209cc7e3001e003400587e70ada2d52096c5e306da0b9c0bd863a81e30d2c16040d381e60b9a017c02f00562ca205cc7d30172093c06980f10f8e1fcc007800d00161dc43be812d0c120d942f187c10f7217ac3c5896911fe1a9431c8941065d04b6006800b001e01dc3a387f306ca0aa42f1802b00520074002832102720b9c077849b025904e63f985e30ad103c6007800d00161dc43be80f102720072078c00b001a003c3be8077001e003400587710e8e1fcc3f180cf0c120d9415485e30f821ee400f85ed0f1a1e2c4ea896911fe0b1c4b2863912820b9c17281a502f62d0c07888f1035a240209cc7f30c12178c017802b001e003400585ed0f1625a4555896481a7002c006800f049e1df405c87f30fa601dc3a3813904de034c0d4c9330039034e26d860906ca0aa42f187c10f72007c22e8a6312ce1ce44b488ff0dca1b0c32082e7095206a45a180f301e2034a137c00b001a003c127877d0cb62fba09cc00b001a003c127877d0cb61f4c05c87c30e6604e43ed80770e8e2fc432d87f317de196c006800b001e01dc3a3860906ca0aa42f1800108620b1419f86250ac609bc53187390d8609ce28285dc84df0aa41628341058e15bc3eb826f0df625c4139426f88c2117c15487c10f72007c17382e501e606945d98b090cd219ac53486b50dc60efc22a817508ea1ce439f86ff083a0cf4137868507de23c2218c6f50e821f5c139c47507861f8a127c0b90fe618243e983650552178c3e087b9001e0034005824f0e8e10c41a28a6714921e8c3ce86f1158625a437f8b2112820ce419b827311e21ac4387476f8a8217ea387c2c505ce05340ba424f81721fcc3e986090bc60004015800f001a002c016824f05be1dc4324c33f135a17aa05cc649146a02e20fac39f07f102e6005800d001e1c3c3be80b90fa61dbc3b885e10f3607d458087468f3702e4326476f8cb21932387c0b90c92195c5374649817219243e9462188ba1882324c64b001a002c00786490e8e195c32c877d0ee217845804649800200ac01682dd05be07d41bf865083eb0004015802d05ba0e2416f40b98fa6003c006800b017219243b885e106ee13cc327865703ea1df2346c049022919261bb865912f11886067870e849f0004015802d00cd07d62d08a830fcd02e62d680b882af17a4361878a817316ac0494077800200ac0168a9a80cf0c6416e4001960e1e543aa800f001a002c05c877100ee1e041588747133201945c380010cae2bd4407879b09ae13f40c980670e6a03f41ca833f171e1f8a07ec27f0539019e58387950eaa093c005800f001a01dc3c0899900022bd426b84fd032624ec158880f0cae19243c9877b0bb601941848393072e188414782990b7608ec3f185650abe1d5a000c00b001e003403b878113322e1c3248b070f1625a43c9877b0f1a27544b880b90ee20ac43a38611053e1f043dc801f0fe6000430489231616080c31b873309ae2ae43ed80670e8a033c3e2868d08ea0d040ab406786121f0c032806300ce03f408088e303ea125c25e843f012519262c78b070f2a1d54007800d001601dc3c082b113321dbc3cd87f30c922daa3b7c00b001e003403b8781170e2662127c00b001e003403b878113322e1c12787c70016003c00680770f020ac44cc876f0fe60404496830b15ea203c224894a925b002c007800d00ee1e04158879b9332195c407864c8edf093c3e3876f0fb62c1c3c58969001e003400580b90ee201dc3c082b10f86019403180670c5a0154304830f01fa238c3248b0b14d618da324c00b001e003403b8781160e1e2c4b486a50c120d9c15887470f1a27544e686488d4b18243cd424f8ede1f6c583878b12d21e344ea800f001a002c03b878105621d1c4cc829f019e1f1416382c5067e093c3148627170e195c3f986090d4a1e6e1b4892c8d4b002c007800d00ee1e043048b070f1625a41b385630f1a27544e680b90ee20ac43a387b9003e0ca441586498b2e2c6c3f1414b88ba11ba03bc29f001e003400580b90ee2178457f878b11fe2e6c17387c31332192407784970f361fcc352816f07ae01dc17289690f26288c4f8814b021e2eb43eb479b8cae2902352c29f001e003400580b90ee2178457f878b11fe2e6c17387950eaa25a43cd87d713e2116c55686a493e3165c4f8479b8216192414f800f001a002c05c87710bc22bfc3c588ff17360b9c07784910f2a1d544cc87d70942116c55c85008d4b0a7c007800d001602e43b885e115fe1e2c47f8b9b05ce1e4c3bd879b0f821ee407a8b990d4a1f5c344845b168b2ce42e0414b8f8e1f043dc802b0052064c2b9812703d60c843e54077801e003400580b90ee2178457f879500ee054c3aa8b7a80ef052c007800d001602e43b885e115fe1e543aa80770a05052e007800d001602e43b885e115fe2e6c3c6870112e205440a58ba3003a29d40cb8b4497470a7c23785cf06712e6e1b287f3133219241af8b8d8cae193a58dc7c10f7223c4347879b053e1f043dc801f163606b42bc85770d8629a45d980d10396)) (q (ReplayFast.packedGroup 6 0xc8c419454f875a0f3a1bfc1210c4e17e4311805f00c2162c2a7837f0c9923f61d686c491d7017c2888121067e01841a28a8d10ad238e0718480904f148c2ea82c690270d5c33f480f8aca152a3f9c5cf1569079e47581e68ee7006407446a78cde1dca135c26b0825199e145837d011e16ba2cdc4eb028212da156c49908fd05ae214816b00dd09e6231859a82ef1c1430384a90d4e18ec21b8177015209e434988f10cce06b415687088fd719fc1ad86268fcf07dc29c47e38afe197a3edc65713ce1f2c3c087d789e61f3e1bb864e8f97195c3e3c5ad14ed0fde30583f68f0320ec0098011002a1e023e1c2b30d7a108c2c647c18bd2246453947b986ca23e4172858f143d1ede4a684b68e8b20bc009801500221d123cdc33f06be028c04f837f06e620ec151873d0bc20b940e281d103ca087c419400b83a6002a000c001122d1aee00086ba84a70004129479980022e9a199c00106651d1e0008a3a83df00040f7473580022e92399c001102502260008088810f0004043403d800200f2045c001011500fe000803e80830004020472f80022b6a394c001156d1c3e00089848e0f0004487406f800201ba33fc00111f9012633f80488d8b109c1e7468588461032334c001007a01042e887710bde1e543aa849709ae2d922e8c0010ba117b60008b668ba312645b341eb82ba050a0f4c58f0a7d00c6000803f007a07ac0f480308b6700043cc4489800200f402084968743095411d4031800200c432b865b0ee21e043ac86090bbe00f402085e90f1625a44fc8964835300040d441eb8062195c3ac865b0ee20c043c085ef0f1625a4000803f008223e42c7859116961d5a018c03106a61e5c312807704ba10a42c5403186a600c431341e985620bea018c00106a600c41cc873103d2094c04386250852162c13082e1034204945b3403180020d4c39881e904a61d5c244835f00621cbc3838319062a0c5c18087710e6a1d143c086250ac61cdc30682a90a0e17842f4878d0f261e2c4e687090ef623fc290851f074226441738205039207ac07980af0b76199c2c9869283d30004244835f06a61cc4018872f0e0e01a451e8733095e0e6418c8315062e0c043b887350e8a1e042f087970c4a2b6c03b801d0eae11742f3860b14ba1e343c58795018623fc3aa82a913220b9c5f081eb03d203cc086866709fa140c2178692895f0d4c257448986a60e441ca8317091212be0b286268913000404381a085af05940d042cb8bc20a8457641a98112022c2d7879880ef000439888fd00ee000401f8041027314442d0853e81730b6c16f831d03bd024e22d8ae080ef00041ad8759010e00fc01e808900ee1dc449b83190cb6189c0b2837d072501de000803f007a28b403b87810562253a03bc001007e01043c5896911f2163c5a54065867a018e0d581ec805b0f141de87b6803f073c0e48904801f033c01640018172007c00083010f9d00362d0864c80171ea41a58b128003003c006800b003e02e418687710fc60c2439a85ef0f1a273400085b712221d5a017c9d50f1100b61e1897b005100ae08382fe803f1f5c00f87db001e003400581a90ee202e40178a510e8a1f8c1e185ef0f1a25c4007800d001600ac3be80770e8e033c23a402b935225c43f180010056003c006800b005a17b45f982d7019e1d1a017c01f035202e4000802f05f20404250402f8fc61f5c3ed83c3001e003400587710172018c1b7837106e6050c04987f30bbe00bc3be80770cd21282017c5ef0f1a2734007800d001604e44db873308ba286200fc01f001e003400581a90ee217bc3ca87550f1625a43c689d5135202e4362874700ca0d7c1b987f30c12177c31d84db0e6600bc5c4406594ea003c005800d0f861b143eb80b90002018c17c81070912068403287f305961df40178733083b136c4a142cb8fe618442fe81c7067e185a0e3c65d0725019605c800105ee0034005800f0e8e1f8c032806315ea1df41ae8789071e085c3e541a98fae003c006800b03521f8c006800b001e1b143a383c30d0a1cd41658a530fc60f0c0148b8501a203242bc81c6805307442d985d51261007e00f80290fd50b2e3f1800d0016003c36287470bae2eac3cd40298016003400786f50efa1f8c362870f0e8d007e05c8029005a10743eb82030fc617bc3c6870513aa2734007800d00161f1c00e86c50e8e07442db87e70ac615dc2ba85790efa00bc00f82a587721424291401f8016003c00687330e8e1ee400f87c1101e0b1c16585d10bae0a9c152814f095612bc33384350e51203e0aa873c8f83002c006800f0efa1d1c3e0801f14d2209c161833f101e18942ef86570fe5209e3dc801f054e0a94484480f80160034007877d067e189432b80548fcf003c006800b0fc617bc3c689cd0d8a1d1c0e8800104e614823e3c7e30bde1e344d48971139a0004015800f001a002c01683c30fce2e143e7807705ae1df419f87c68fcf1f8c1e1800f001a002c2ba85790efa01dc3a381d11262174c23880c901a2071a20ec41d0f951f4e0f282208f8f23cc2e686148e1f1eec387479b8f361f1a3e1c49b14a202e23cdc0b9093a2942334c00d0016003c3a3866900411c3e34287ca8deb196c2fb46c58002209a342c0b9005200b4335c5410d8919a605c8001020219060fc82fa8bdb17b403280630c22) (ReplayFast.packedGroup 6 0x174042807b03320a7c158895505722ee40738bab025e210c3798481090a244c54b83a90a7d06664d3807b010a020c04081e50042216c1b982f706022ee409089d5025f0744010885b0f121cf442b833f0cae189a03dc1e50146027c02f883300f60ac415b81e30d8d01ee41981e50042216c1b98a4280f302fc19f82da80cb141c2b28a988043119c42980850106020403d8bb90bbe18b4010846710a6177c2f5878b12d204bc03c882f0f1a27540428083010201ec5dc87c50d4a0a8c304820311fe1c043fb8095033220ec1b2896511f20b9c4c884db168623c434986b10d9e05d4032419988ce214c2ef85eb0f1625a409786a5010a020c040807b17720a8c03c882f0f1a27544e687f7012a017c3df83090cc207140f1883f058e0a940d18367018223d2097c60901d7137c62140798c120214041808100f62ee409782a31086042c2f587950eaa1e2c47f89690f1a27544e6846710a6177c3fb80950f7e01e441d8b2101d60c8441981d1058e0344064846b0e1206b435086bf01ea066413a89db11e103ae2338853010a020c040807b17720a8c2f5878b11fe1e344ea85df0146028404f82c5038a0744419821f03ca0b94174835f01de0e3c59b812680f301ec23388530bbe18b4050809f00be01741858101024e03ac00b807903c61982097c49b025d0b1615080a30142027c16582c7067e02fc1c78ae3024d04be2f5878b11fe1e344ea80850106020403d8bb908ce214c2ef80a1013e048455f883b054204bc1908691106504be05180a1013e04bc09880ef058a241c173407b88ce214c2ef89871352119c42982cd10ae17f42ef867b0c2e15fc2c0833f0bd61e2c3ca896911fe1d5403d836d060220ec2fe8b210fee02543df83a311f20aa45348b430d1d0db6233885306da210c16688570bfa177c31680a30142020c040805d010a0e3c1af861b0c760b6c09084d709b603745d08143096d0db623388530bbe260c030805d059a11a426a885708ce214c2fe85df014602841b6883b060219242c7863906be0eea324c46710a6177c2fe82c90fee02543df85eb0f1a1e544d487550cf62a541d18563109e1a6c4a6855a8bd7119c554436d88ce214c2ef86a50bfa23e44b284df06d90eee324838e86db0d94154846710a617f42ef87f7012a1efc2f5878d0f1626a438088ff0cf60e8c1238b430afe2432166c12106a618a423388530bbe0b3442180a106a6028c338838f0bd61e2c4b4878d12e20c0441d831510660db441787f7012a1efc33b81cf039223e435283670b2e0eea33bc56308ce214c2ef82cd108617ac3c689cd17f620fa338c62d0592186c2ee436d859a210c1a981210c5a028c0508317071e186c16d80bf154a119c42985df0bce1e344b889cd06da20fa30dc0830102186a166c3530c5a028c050808301020b3418b891d071e186e158837c859b0d4c090862906a6048431682c900be01842c5861b076a0b3230dc46710a6177c090862d0bce1e2c3c689cd00be01842c5861b06a619c428f85270baa071433b82c9059b201c16688230e610b3605180a10106020440f848505620b34377467791fe25a41a982c908f60b8416f83010cee20ec1d487b88ce30484552461b824211fc03083cf075202044bc849305620f42233c9851086048402e8061143e1e1424089f90cb6119c42b8575010a020c0408bb900c204843c280a1013e01744e782ad017e039c1da810b157e186c08e82a1106607445da8b8488cf20fc22d8061024226144218a1f063219c42fd882f0a8220cc02189cf055a02fc1da83cf163a0f7c39184930d5a119a50fc98514fd263e4c782e893f328444eb80e68f0b00643c249eb8242017403089cf09320ab450989d7079e277e00c80e6935b251c5098108930b261442b85750cf61e8c0db8555107e0f0c4cccb3d08d9261632d89b310660214041808112722ee431680a3014226141cc82a3067e20fc02a85c7158126161868325107620bc1508bab107d25e616485dc929b020c040808509ae136c5d08933926612da39dc2b10e75252e2b685071542148419f81c505b124ee2bc8a689267020402e89330106017c11d411d824201841568499139e0f3c1d48493023a1dba162c0bf058a038c41b4933802e050a496c3bf08d9245e254861307da158c2ac490f93d6052a482cb030c2910be217843b0b71240620484b28a4b177c5b842c98592214c2928843109620fc288884f0a0a15944e988f291d70f0c4b1474181e6065408b452580c2153c090884b090a11fc28885248e3f15b4290457d8bbe15f237cc57516fd0dfe2ba8a588593212c164883706fe04842ed850500be018424c883f1086144428a884f0b162d6437c85650172244c2fc833f0f4a1c7c550885b14f2215a164c37f0a0a0b2428886f9909e075457742c9907e0dfc568806102420dfc37c890110860f0c3b286f70ec61d0406784710bae144447581d5059124062a784848df30dfc2888b5886ff04841bf884308fe0eb403083ce86ff212c1bf85050df220fc1e1851f12261e94288884f0bf21c7c42d865515e2215a37cc84b0aca1be21bfc12100be01841bf88570c4614442c545f988b60f0c2dc87fb0a3d0dfe1bf885b0e3e212c090850500c215d42888513109e0f3c41f847f08b6210c2dc87fb14d90dfe2fc89df10960dfc42b85f90f76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x843b884f309e200423b8c02109e613c40098b7d0ee1200e326869b05fd1fde131826105c11ace01080150d651a9e01082fb0a761a9c29c47eb965616e23dfc4430f7312f44ae84b302be02da3cdc0b102111e4614482008edb12fc25d46958d2a237c30088ca8d2b17f430388c88477157c2ac8285047515762ac855d0a3213de141823a87f300843f5862285d710fc1d7840a84cf150429c4243820a0bfa0d3c5ad0ca502de0c280b68293141c0ab413b86ca0aa417541038206050405e40c7952a1e943b68b2712421e74372877b0f4606dc3d3856d0a0e17fc1bf8a870a4216e42dd83bd034e090c2298267065223c43938bb30cc60fe409d80c702920d2427b86948f0b111413b477d83fe0c3417b47418a0e2d5a39ac2a9110d1cc6210840c8de712f4259815f02851bbe03484d4816f02dc0a146df8042193c353864a8d9b0f0c57d46cb8042004435d46c7949612f4259815f084a1352360c4f10b4e192a2d4c5a90c991afe0108013002a00443be46a78316247a34dc289049f00841274691804213cc5be801300221e0401f803d05fd19c6154867087e3180c1f8466184061982002c2bd000919de2b8892889a30ae440144cd899a01ac26846718bc61ee2330c62d00a9007e012801e805b00940164649857a0152123c603048d001631680048c4318245af461b854618822b9c0990ae517ae1d687908b67177c31b446b8a0e203a1d1c60307450cd630183348293183c0a444678c162f8222ac44916d90f8e3018a608777141c53641fb8a2a07ea1d0c60912c90db63048b22859b0a045fa41b5836a0e82164c0b70dbd0a960108011002a004c2d9428783f2220213bc021050d093e009873483e3278c16141d586020dcc17b41ad86ca26420d1c65b178d066626d84f8825f0ac4080830505f5039e00b80e68043008442540eb8bbe03aa090c4d71285028e3018345049d02863018b7e810b07944c5407b8bc60152017c65914210086010885b005e196403d4083864e1dba03dc02f00f620bc192802f00f62834417408183a22e1402fc96d0e7901760da81de805f008442d802f0cae01ec41780830102021442b812f1772017419087bb106501760428083010204bc5dc88570aea214c010885b0146028402f805d06ba180c1a28121071d04be42b8853025e180c563412f80f620bc010885b0bc220ec08089ee80c302fc170402f90a601ec417802110b6028c050806110ae15d4017831707320e5c301833f02430dcc30a883b0f4617844e2402f810a020c0408bb910ae01ec417812106420c2c419883b005e2892090c0a30142017c02e835d073104764b889cd133102960f882f680c30484429805f00c2188c2c585ef0f1a1e2c4ea88ff0359027e32b879680f701ec41f409587860dfa03dc07b0aea027c42b407b812a214c08e88330042216c32c81210146028404f88570c06029409788370632275c1cc833f0c2a1e8c0db86d70e3a2a5c03d411d804226d442d407b813e017c030858d0042216c04a88530cb2116c03d81210592020c021812f041a0fa441b83d713ae14fc0ea8bf50ab5029630186f1155d027e010885b012a214c03d8121010602040428939136a2ee4419804303a22654097409588b601ec010885b012a195c2f7878d0f261e2c4ea877b11fe02942dc858f0c9a0d7c1b9809e814b021404180810042216c09086570f2e2ee42b185650c56213c3cd800c813f20ec2f08990812b179404a85430042216c051809f00be029441d81f906e60c24532821f05620adc0f140a5814a213c42b89c30f1a03ce4d48a94814b179404a854310ae15d422d802110b603cc41d85e113861e4c3bd882b0b8609b405240f38b420b240fc837308aa264a052c5450aea116c03d80210bc2270c3c9878b0f2a288c47f89c90eaa02941f484390e820a92052c54508b603cc174829f1221025642b857500be01842c6845b0242008442d82c9010a17bc3c6879313521dec2dc858f0a6e2a54052884e80f70794164811d0a7201ec41d883f08b606643bc81a310a6150c2f085ef04061e344e68095109e1594032882b0b860b141248277059707b4365810f8dce0a5204ac1e50592008442d811d0a7e04840428061012a158c052c5590ab60ebc20584e91265025641f845b03ca0b2408e853f07ae01ec41d81a310a617bc3c98a2307c60f041dc878d13aa273429c8543040617840cc87790fee02543df882b0b8609dc087819707be0b140f686cd1216198c12580a50d821cc44118836858b142c0d28520854b1fdc04a81c0821f20fc22d819915ed03ce3fb809501e6043c280842f03831a9c2cf41ad8042216c09080830102021432b800d0f2e189c3cd8bb8834706643bc883f08b60794164811d0a7e0f5c29c85411066010c1f4871b139a068c0d6802110b6158c2ba81c110ad06b6010885b03ca0b2429c8541106620fc22d85c3040a2fec32c89eb1085068e22d804307d21c6c4e6884f0a0e15942e182050a41066641f845b03ca0b2408e853f07ae14e438e89c707d217bc0218a7b10a50476010885b00f620fc090858f0b42213c22d85070aca16e43bc81b7138e066453685ef1066210c08e88528333141c22d81b70e3a271c5368b1d0bde210c1da82ad10a501ee010885b00f62ba4429407b907e0794090802110b6042c16480830102) (ReplayFast.packedGroup 6 0x25944ae46438b8e2f32291c2b9056e19a205ec0bd0bc20b4e29184f309e21914323864304861a442ed82a4848713cc278824303fe0b4c2ed82b70a0214fa169c1ff05fe0b4c24681fa84870ae400881ff0485191629184f109e6191408282b900220de4401464595aa148c27984d70b5a210c4c185ef0f2a1d545b245238c8a148c5184645802e0d24322837906f62612322c3490572194c29a82428a47148c329812f15ba140424b452386f20dec3228983130a1aec04585130a460bd429f46bb8d7625e22dfc34507c616fc19c45238e660052280c3df00810c2e2b285f8825f041c09742d380560bfc121812f12ca238401e402b86f600aa0c9c10706e20bfa07cc3e106e20dbc4f140bd81f2177c44b80bd002e041415c884b105622d44428193130a2a2c1b8887105fe079436e81d111a5064e2ef88b503260d2205ec5df017a255c1ef82d30bbe255c1ef85db020e0bcc29f858f1386236445a85ef0f26116c3bd85b90aca234a05ec5df017a2714169c497048f22d40c9c4d715bd051638a8686817b177c05e814510e20f5c1f083df0eb222d40fe85150bde1e4c511819314860bfc44280ef0916010c49c8ad307cd064e1b8836f107e0a920a2c10114560c2c48140bd8bbe230448f80bd048e255c1ef814510e204041858497116a135c291803b08b6049c2f781930f2a1d5428041458bbe230407c8145112d091e07c85df112e091c080810712ca21c43b3888503f229941b788b50d760f8446982d30a7d091e2ef882b110a1d9c438830b05f6091c5ec476781f2177c44b85ef0f1a275452788d2817b177c07c8897017a21c40a2c0cf101d02f608282b91056212c05e8019002e0c2c545803b028a1d9a48fc0bf0bbe203c460490387be255c50e8758901f172450d4523861604040fc8641135e203c15b89570a462382425c2b903fe0dbc121482b861219023b3c9570ecd203e2ed85150a261d9e17d81050eb10bbe082896485db1a9c53242d3878617240808107138621c446c80cf12f60eea123c91f13b503e612380f907c227ac246899681f3177c42582d305da03e43ac8105132d03e642585df05a60bb44c38885048e03e415885130ece03bc0c688b5101e1b2c224853f05de097c43880bf1271203e15881ff13311d9e4cb82ed8bbe03e442582470ece0bd40fc82ed05a6148c2f28493129a206c3ac878709411d9e2ef884b048e0b4c29182b10a7e144c3ac8105129d148e0c78449051610c600880150eb10b4e12381fd0a2a0b4c4bf8987091a10c429f42d38bbe212c28a81fd048e03e443882b10bca221445a80430ece0f5c1f08487091a0bfc17d818f00260a0c0e181c505a6234c29187630e420f9c1da83c31205148e2e3852312620ed448147678a862a7a218c449031e0a2c0094247932a091c1f089ea848f2654158830113d6091c1a48a9f0116144c21886a6848f091c22bc20312990d260828496848f212c2ef82b1132a0c041b889eb06de0d7c07c888503f225fc08289650a7e163c4e1844311b2091c04581d9101e070c14d823c848f177c4698565116a21643f885cb0b8a006c1d9882b076a28bc53988df0eb6244c4e687670dfe1e943bb8925048e185422b85bb045e0d2433249eb86e209dc158830106de1b2c17d49e3802626124edc1fd0eb1272e08289c592ca17724e1c5a50b461b2a4cac5df109603e4158899513330c0417b499590e226544c38885056207944aa82ef13320b740e286dd11692666077888510e202fc49c88b4932b041c4cb484b9096041c4f7499389e6041c29a84969317102411d498785620c0c592498587be0f840088040930707f428a80130b562d3a4bcc83b054a14a424b484b909627ba4b6c4f1049d25560ff81ef092d05a60b480e890970414097895512ca14fc1f0848d10961b2a4b2c5150a2600f24aac12f020a07fc0fc81fd03de00f44a6881a8e531ca4074806903bd25362f285429273010c2f789cb02291b7602186dd0bdd24ce2b385ef0f1a24a64d48b349243096414e40f9820203e2097c5ab0b5a1b2a07cc0f9025e0c1415882fb05f207fc0fe837b007e09dc399c3dd1086125a07cc305056203e417d82f9025e0dec13b837903de13c424b412f860a0ac45ec812f020207fc0fc81fd123e00fc06b80bd0076061c0a2c1270e66067c0a2491f8bbe04042e4851307be28ac24b88c1116a135c0c7827716d20ed42368971089d241e13d829c91eb037c16d485b86a20d3c03748578932123a429c6250c461324000484f8b6e25b43c4484b86f2069a2d9c65b0f310ec60ec82d8866b177c307878d0f1626a44b4836710960cd42cb84e30b650cd61b483350c1e0ec2425c78b12d20d9c3c689a9066a183c31d894109ca0ec634783b0847308e400948138b5a19321f9c3f312190086010881282d700840b540018042000235dc0210d75094e01082528f3300843cc433380420cca3a3c0210e8d07be01081ee8e67008439940138042004a008c021002100560108014908700845be472f80421cba387c0210e1d1c1e010870680970084025483f8042247a037c02100dd19fe010867e907700841278011002a004c020853c906f008426184bf00dd20ce24d8482905f038c0b284808e3f141c38f482b816200f424783b308f60f5403580e8901f0084025821e8d3b008400a869c8ee3)) (q (ReplayFast.packedGroup 6 0x159446a88cf0a922d4a181c2af0606292c00a4aa5888a112429f4a8d951a220a0aec59111bd01360ae8aa500992a2e54585e3123222943cf8886954b08ac1e7842509322a3e5558480949f1ec43d787b3036e26a43bd8a4f038a2a3c16c4a8b8c4211843d881b716a600144474a8383fe0bda040c8d311be221404088968bc32aac2f087ab14ef023c4ca40818aea0202537c2df05b20c7c074497b89760abc58a45238a461772311c95b163911860028890843b063410e43d3830a125a10ec1850969071e0e3821d07290e2607084808607101c23042ff85620c0c16c424d8b8209342dc415d85fe2a2c0ae808f055e1eac200897a86ab02c401e415d87a60bfc545804d0c522ae42f0862302ba2c540a1854306a60d541c4838b002e078c24d85dd009614ac10f4a61862a0b72525c559050a157a524c8f9113d0bfe1e982fe947f1ebc1d049e38282021a3b6c57507c50f4e5a6851107a608ac1e78a970ab21db403585a503122a0a1e9c511169a28fc1e98a4b00da157c157823904751e7e47683e28adb16b40fb853e85ff079c2a18a6f13c60ed402687410bc22ae426b818908f60f3c03580b7162a0bfc2b6879e8bcf077416c456d8afa29642b68a490bce1e345528a60949328d452449e393c6109453b87ad14f12ae63a085e113ea1202510c0bd14412ade1ca8391062e0b5a556c493016217b2555c4b313ea12ea39ac2a30e692aa61b2889a93eb06244ca42ff8bba14ac17f456d919e235446d88a30ada0e844fa8b52954b27344e94a9986ca22924e9c3651531266646e89d313312a8646988d911be26644768a9495332a6444f479f91ba1e7c4cc4a9991422dd45a94a9784560f3c21284b2951b074444a4a8b898228fa541c011028529ee42b8a7b092529b646788d50a0e29b253fc8af163a21aa53dc4e70d9529e6274848e94ef11dc51f4a7585b20b8415a80e894e3177441182b5010d0bc600c840905e128c65338af111210246047809092db0ac44b641e794e2063c0f38a3108ee10943d684e704ee124c365828b0f5a153c29f4a7183ce28c423b84250f5a123a048c09106f929be21283ce897327e425c42f185e212f2536c8cf06fe236a535c65b142528c60f38a1d884a0f5225cc9cd1352184c51842f182be061c0a141e794da0bc450e874109720064008844903cd12e625c82f1143a08ac25d814300d601a42a7823a83cf079c53583ce94db0bc428889ee94d701b42ae49db94b2276a164c497091e12741644a61946a1e343c589a912d218ec46f889716c20f8a52eca2512d6188252cc0bd143e2372529cabd112d16fe46a88930546159c2df4a4d910602f43304a3b91ba001444945e9817a0152178c2f10c520e0431142f19476287425c89e305e20df45268a1d0bd2273c4ca85e09233171c2f1851f113d17a626b82f1076a0d7c48c8a1f0bd129462808492923323740bc879f92322dca178c2f1143a1e7a527c527138b22b45f388cc8f3f0dbc3cf42f186de28744c2849706920bc44e2479f949e0dbc51a84e70932005400886bf13d62ee439b869d0eae0d1405e856d0f3d293e27389850d96124a526c0910f5612ca524c31505b60b7419f81c5102e28ac3d181b7138e149c5b988ce93c713a43a0c22b096507860f082648bd3212c4f189990c761ec44e385e90e8129061588a2e947728ec0c387a0947728ec5258a410969290e46988c111b222d446f8507012929060c784e7002a013251ec6090c1a23620bcc17911a5265605989949477023452587a1097528d6301860d11ad28c64688a7111ad28ae40b8614944b02f42f3499996b6237a3d0c04d07aa00643d044b9897228744cc8012943b063c0c384b69333287425c87ab00360f3c035899893f3205c4fc88d081272894293889f119a22b42c88092944b1d6c4e689690eee18ec2f1889917ce2282500c0431401287e05e85e31145287628c89ee93f3159446b494f817a234c3e088d89097212c4a749ef85160a0c2ad494f929e237a4f1c75b122625a43c9863b13b717a446e49999332063c0c384b49333005c0a184ba932b056c0a144b9811e006c00b83cf00d6107c25c498391a229cc46b4081868a02020dec53f037a17724bdc70f0c5125b642d895786020b6225cc14309ce12e23a0c8d5119e1d0446d494f8bfa181446b494d862e247248fc31d076123d618e82d8909717f42ff88d890870b6416f831b01d11ede28389628afb237c46d88d70afa234209dc5e302751aee26189ce86c30d841b188f082f7065427e817b022d10c600984308d1702f42ba8a988bc31edc3d584ba8bbf02f424280bf0d1502f605e85e10bbd19ce037885b11e9177e42588a50bbe229c35d891f0ce60ddc59988a10ace2bc433986bb0bbe229c48f88990f4a1dec22d8377166216e2339c5df114e1aec48f884311361e041f087db114a125c247849b113e0f4448888a10ce61e8c54a491f89e213cc3c049038bba0acc15a80409097177c3ed88a69087177c45387db114a171c2e2889f012a2262407c2b505661402401c49b0d22038c24084250e5e00043b3c1dd05c11d6624d88e28e67250c44c46bb8bc202f444c86bb0bdd15ce0a885728d7702f42f085df114e16b435d87950eaa250c26b86528d77177c2f080bd06ea229a09bc137176d1a4607188328c8f13cc4b646458a7e) (ReplayFast.packedGroup 6 0x1e4c4d4877b0c26285c4594bad91ae01944684ba986ea069a5d3c9990ca52b3e2b28ace8b7f16fc46d48f78a2623dc00a4b898a262e22582c19d16092e9632981870e6212f45d1c3af1035239615b8a0283c308fc0f0452b8a560bea15dc01900360aec40f477d893e238c071831f0efa127c18f88e5009a17ea47ec22b11fa15823e7c6590f9e13b627689e48f9f19643e384ef0f9d29ee2c3804c8f9f004c00a8011008229ea277c65909de1f3a3f3c5a50fcd0bb60fc831105d92e865a583af16a92e6e58d804c8e531ca412f4b938b4a15825c7c041007e02245b2853d0a2216ba185c50706152e262d583dd0a6d2e1e04a889e96fb116c3ad4445888a112429b4b7b8b2224925bac591115d2db642388d296d7110c21f8aa296cf2d5413b883f0a712d9601f80410a752d5e5ab88cc91ef0f7447b4b618cb626ca244c015002612225afc5130a2a12225aec5d306fd0a2629d8537051216ba5adc54103ee14ea5acc59111752d5e36688ae96ab14ec34d85369697110c21f8536888f14e4223853a967b012c1124b378bfa0a5a52dc2a114b52cc63a58afb0afa1d145dc8bab0d8524363f2881d109a2432594c7e1103221244864b27912a22941508895158a21ba589c10106262c4c5ec4b2385422eaa10ec8bf10de087444a88d1110622cc2eb800e9313041c3654327864e2622398c4bd0e6212da58dc42707a92c4e13b82fa807b00f401f82fa86770cec30b4197832e13f2583c081158d2c06301860911bd2bfe0ba836c95cf2b9c4a145a986ea16a257eca0907412bee008801515f51d2e008801500261d2a57dc01300392bde068846e82ef11740bb4af3817a2e4a121c3790485266e05e899a90070c6c401430388120c0a521c5a111da144400689e70c9613cc13b853f054a0a0c2b089ef08460baa0bbc02302ed055e05e81568b7f180c2df484b9096290a570c60915c11ede05e87b6848716b412141bd8a2a06f250cc0bd000925e6365897892c702f44b14661857a1982359c0bd143117fe2ff86b28bc311f42f0499b8c0e266a3dcc4e90f71028e15180a280cb02f403247c1817a1f02475c0bd11d52bbe05e8afc95db02f458046bb85361aea181c51706050bc61788900923f0acc48f4ae988ba298a551c515154512e62f18af2895f0e1c25741ef83fe07ba20ac415097129061808a4083eb10540fa416b84c605aa571c4230b152b4656888d28eff0e2c11246798cf21dfa56dca4b036a157a3e9c1c50fa52b5645c888b0f7621e2569c0950ba61862059c0b302b603a2568c897116a22145d588708667196c1994a478192291a563c4290b1903f61d582b501ba03f441b4a4986322c324f9ca4911a523be1aa825e8fd70f0c45a475b8fd6184a361c01111dd01861e189f3053e1b0c3ad87391262018423849f387860b6c16c80bf038a27ca4a5c9cd1352252a560c019021100b6068802c957b0dd41bb80929523110c2064a798982262a53ac1dd05fd29be22384430766022a3dfc4470f7d29b604084b6949f101c12b4a2b86e6194a505c31503b20b8235fc37506ee1afa4e9c29b071d1d063a0898a935b10a42594999896e12140c38994931712dc4ca8484923318343a348ef8026005439b48ed89d2192a3d0c0fb007900b6064802c8f070c541a984c10e0e131c0ee8a748efb1fdc41b416182c2058c16d474785461b0a395c0b7092d1bbe4e689d50e561c22374c01701d11aee18a81dd043d152604e80990a05029615b80a4868f0d1c2a446b38cee23b43d4457f8afe19ea2c0c47508da034454843478b020d1c374469d81161032030c1c500c119ce00d8517131513fe0b984fe8afb0044359454987462efa287c5170f05017612a805c878b0f142bf851e897310d40fa44b593d60be21d5c0dd09090e565e985b8808f0e5441b8046872b20dc25b4297941618e20a1c3170ce5024e008869c810301b4377404d8126020421287ad009a00641d584bd02be02dc4c6814283cf116c45440fd83ba0b72049c093143a0202049c081098220dc261847701fa13ac27484b1084a079c1da87ad079e153c55e84930032006c2ee8a4b0a8226b42f9829702b227e44258aa10126216c15d850f0b1e01542e384b90eee16e44e2837f0dd9024e4fc84d7071e09940c181c50202024c54c867b11da274a142c65b0e8d071e1ca85f3071d03f604080fd1439056614282810a7d03f607e804d0752020426b83b508ee130451a8a6d017a29e44fc89990afa23bc2a440fd809a0eb404084b114962b02040c04d00320eac1d480fd02b2020425a86bb038e1e8235dc3a910ad087610e8894810313a426b804d07560eb418180fd003600640f38ac10d760ed41ea806b12f61504036806b03be28d452181eb13f21df40408a6f06320cfc48c41eb93f207aa48cca4f145618843d181b712311aee1d580190d752a2e4e68777142d02064fc8a8b01012b0627384eb00292af62758a7b893229ea483c4490b5d1aee25d8aab0d762d7210ec8b3117e220c4688bab10dd07ae46b88b3117e2af446840fd809a03f41d584b2838f08744c640fd809a0eac00c80fd02b312ec15781eb0c5103f6274804d075612ec15781e700322d740ac806903d60eb41d480fd0cba071a07ec65d072a03f4483853e957f159455ec5070b2217e255cc88b03a221e22a4c8d5119e))) (q (q (ReplayFast.packedGroup 6 0x4c00880150082093c2e8801d072a12743a5874508b600f43c083bd0a821cdc2be83c313162c741cb8719027208044b4843109ae0e821dec011002600542e88041049e2e3c29e85a10b1e166a01ec6cb049e24dc1ca849d0026005400885d1061a00f417e829f06e62e3c2a08b30872b005400880130bd90d0e23f84b107650ca62418425139d02ae49d80ab1191097e2f18004832f15ac1a1411188ba283c1ca81110fc2212445688d310d221f422d860709b6010c4a187510e9e1d4c2aa871d0e0a1dec58e83e909520efc1db843307b21c4c39383fb17ce15ac48580cd08dd044622e8a0f02220f0c4c6846d10e225c426d844e822311745078863116a1f5440688770c0e136c4d684fd09f2065c0ca845908a60c64088889902ee0d7c07c825f0f621ebc2aa89a908de02fc4cc425f856218ec31e85c70b1e16642d88aa30652097c0e780bf0ec105de15883190e76265c0fe87288223136c406883d0faa28fc2f1819509b611744b8846d08de0ef40618111003e05dc3d886d7042208341498291181d05de3038176935b136c303880d107a11743a8874f0e9a15544d4896908da11bc1de80bf0632266444c85e302ef05dc31b49998562290416d88b3067e0cba4c6c45d0786116c236873f12e2288c3a78b1d083a22124c5c3c308b628041dd484385620acc1e88501108504c632d81308bef0c742a085fb093222ac2fb86f512f322dc464869515a517de2a0831d0bee22ac2fd84990caa238a177c541056225fc17782ec91c722dc1e188c90c062d7430c47918f2214ea269c8a7008e2272098c49f02621df434888e3084a134a4bbc8df09b6232241dc515176a0bc4045883a8e53097c058872892bb1c7458e493b91660f0c46848fb958604ea476c4db1139210e0c6848e905f196c41741b1836212e23f5c493091e06343f545e78bce01ba417c541178d1fae3cd81090902006426483ce8f9f15dc49d458187fa234c0db88c10aaa216441487f10b022fec49885770af2174c57b8a4708e116062aa81b710b220a43f881cb03a6160428f85d315ee11c45c88a468b03155442c88290fe215dc2c047bf8bd223723dcc16b10a51e1e288854105d91d5e5b689f28de72d2c20646ed8446088414d81e28d3b176c1d9403181ae00c22d3c429099d157619080df023613ba296c1d905660d4c42144ef90b6274c03744e983ee0a6411144d590b61d9c037431f86322dda098c0e5063e127c417813088bf117446542cb86a6196c312426986461dba0d2c1a504d2092416543e387c62232201c3e3110d091e051889282e3091c02388dd14b2135c0b888d485cf011c2738487051105c64ec8ab282df05c40b782e6848f100c02382468807011c26b8402882f17bc3c689cd02f30ff40bc440394b229721fec8c10fd6234a1d7c567150e14b45a94397802a0044009875681f71c2450a82e4808f13a407d8b0f01f613bc02343958a822ac209fc1fd153e17cc17b404781f61964023839709d22794325858f0de503ee274869d01f60e5c1ca813f01260ebc4ae818b166504fe023845f0b4e101c4db88fb082e04fc04084d5135a15721d7c0fb072a13a459983e1157903ee27483af0dda1ee41fe87bf080603ea376c3e1075d1a7634e86ed0d3a0e542748abd16651a7627483af0f7e195c32543af872a13a41cb8093075e2cbc2c788d5119e011c45e830b116113b64c9802a872b13a41ca87bf165e13b4023869d080e23ec0408ac70ab91a761ca84e90f7e1e1c3dc840307fa03ea322c8bf0df222e207dc48f12ba011c25080fb16be191434e853703e6150a3c3c3e107291bb620383e10f7113b61ca865709d912260408ac70ce50e562748397072a08041bb8b3285a70b8c169439589d20e5c10083af09122cbc2c789f9144a1e343c989a90ef60e542dc8af10dd90ebe0c58187075e2572244c4e9171908060088488837706ec1004149817a05223a0c51504bd1cc62ca8bc88de700442cd44478a2a07cc22346c3878628a22dfc9771161166e57d801500261d2c361830b0ead0e5e2748ba886bb0f5c36642638a2215043f3416387220e5c42d826302c60d72296c3bd003e1c7a1d7c3af097910fe41a84111061105e04784070de50ebe21f83af0e610f4e20b84f88707235c28388d085e3144c28a8088854b1a3c1f841e18cae1e62023c04709d22ccc1788a97054906f6468889515de220a07ec1410e61011e02384c1146a1f3c4fc838301f9011e07e84e9096612dc115898b0b3606145af898d09220f7c020849b152201b42ee82b3008d03f60de84e9165e07841e98b89152e266453c80fd106d0f4e27481e1175225e20dec7cf07a613044fc8a35037a0e0e2c78bb0837b130451a87cf09d22ea42c38837165e23b4515837707020e0c1c2897907c2125c247849b08f20f440de82db0bba08fc28285be87a713a425984b704561e1c29683d30e811e1e2748ba6854b2ccc4cc85a11666144441b8a4f17520ddc15241e1811e2e9207ec65306be192c3e7858717520ddc1c08383070a23dc41d80fd03c21bcc04585151695078600b878703c103f62c38a3501fa2d2c28285db0a2a179c11f85bf84ca07145db88cf14ae236a07ec587097a1bcc099801701fa08fc13281c50b7e2ede5d68b0314612ed62898515010d2ec65d88a2511622df446d4bb18f1a) (ReplayFast.packedGroup 6 0x842b1835110b605ac21180db12f6177206dc541133e0e044c3833f062a17ec32c804b02e2071406d81270bee051c09184db146d051e26d88b4824f234c26d88c2824717dc1e1845d08da1cfc4898bfa81b7036c46588c1116a093c46940db81b6048c1f787a30f4e15543aa83a1113a227c44c812708ba226a093c4f9156a079a091c8b311a2232412788be81b71ec43d7855513520fbc05588be807f00fc048c541064d00fe01f885b084605ac19f8021006202442b1812312f6158c06d812703362aac0a3419b91b6234449d819f144a174c48a41278ac6036c05f814711b622cc4688a250f1a273409341478ac6036c30186150f4606dc4e38a25119e22c4093cbfb038a298206dc8bf0c06036a091c33f024622dc45f860101b5048e0918a250f1a26a41f788c912761174359412391b6231c301845d024d036e45e8905117d00fe18a80db01ae00fc04382b3076100fe1ef80db01ae008458d8511062a048c2d181470a7e07cc01f84050d3a0b62091c0310a220c540cd85370a7e15040fb82170246004c0ce83770cba0e620cfc8db117e24ec514419b81b6008458d85510b4a004c288831503360b6434e8a70833714440cd41858b46169400940db862a00c404884d50846008458d831501b60ad416d41478a6e085429f4127919e186445840db862a282c16d8213010d0246035807780d21632018c31506a601dc01880910b0619fc2c2819f01be050c1708a0b14820ad404380db0cae18740b68127071e13dc0c3837d028e10245c941278532086c10c8221030a049a06dc39907260a6410d821915960882048c31506a6008406d865701221fdc16d8a0b15c62c6c15a81a90427140434e41258a0214dc53782888123008403b80df1636035c296808701b6195c18a8031012214041d9842309de15740928492824707dc10b8b050025024606b81230cce02440dcc5010a7e0e5c13b419b85a21772091c10112fd036e18a807700620d4c010812301b60ac40fc897f130e290417f811b0d4e086c1cc4123808e027c2148b1f099d036e03b8353062a2c7c3cb842909aa01bc14d83990722048c0ce809104ee1aea018c5db0a2614540188a2e80ef008403b81f912fe261c52080f9011204144b280e90a7e168c58f40778306008406d8077094206e203bc07706a6008418a8797085205a417082db141613542ed850102ca14ec109839881b701dc1a98315056a28bc16c80db04c201bc214879680ef060c010831500ee12840cd81b9002e006415a8a2f0bba14a455641b986a60c540dc83ab05b2076452843ab856629420dcc353062a04240c5817f071e086c42182d883370ac44e5897e80ef195c1a9831500ee06e40cd85db05620ad40d485010512023c2228b1083370d4c18a81b90c3a195c0c180210ac628bc16c85dd017e071413085050a262b8c1aa8aab10562e2c26b819b0f6215544e38a25118e052c45e419b94b21d5c3108a8511b901de28885dd0cfe18740cd80db0a22160c01082b300ee140429b855107aa0eca1cbc18f1279066e28887e70cfe0d4c18a82e105b6282c15a80770a02088429d819b04261712110c51100262e844ba41a98bb60acc15a81a8830715040b1c65b133d0086010808b084e10a41d58a030042022c213842302c6021a0b8c3150a821dfc4cf408993d6261a043c0870111058e289817081170c545bb885b0bcd00860108221062a058c58f808b0b16135413080e30a6a162a0b1c315084e2c7c2c584d504c2038c2e8402185620c540b184270f5a060c0108b1f09aa038c23d87ea80430e5c0104183884e0f3c2c3858d0bd6008429780e300961aea0b1c1630117108c0c14089811602240094183856a0acc2ed866902e314041d941638a820ad415882b3062a216c0b18587163e162c33484d50536038c02586bb0a6214bc34e81830b76103c0b887830e5612da2ddc08f012206841c741838bb6011c32b840f16d2192a0b1c85b0a820ad4159831500420394071867f00de012c14d86bb03ee14c401f869d080a004c0b1865d06ee2ccc0c1838e82c70e640c081628443008416882b301ca19fc07180dd0a220c545b285d1044216ea2f6c5510a6d174621385bb80de14d60258a26844314443f3806d08461f0c1d9853500960882010c5110b761f9c01085d0836b0c543fb858c804316ec18a87f70a2219fc010872f145e0b8450582b50cd206d424283a911fa14ec2d182130d36066c2e2c16d030e0e3a2ddc3150fee16ec2e285d103c219fc010872f14820b840b6821b071e061c1be45bb862a1fdc2d281f70b761fdc28885830e5e14fc3d684848b8b171418a80130b4617440108a2f14160ad433484050d79174618a87f70b772b1c2dd858c8b8b0c543fb819b0cfe135456385bb884e12122d4c5ef11b9057e4db840709ce12cc0af85a30a222d3412b867f158d0eb61d6801b00da109c11d459b954e0e82228c30517b1034e15485b90b76114459c836101a623c22bec2cd0ac115ae15c82b70a0112c62a0800486f70dec009444f863225f2218c3c310c50ef618382da872f039433f43958c7e171431e435986be2f62127c943040327fc51940118cb216a436087d70021024e2ba8b3480830d64312403d915a1594457401d8cfe18a200ac45d12cd004e0088093144a1e543aa874b08b6080426b84f88023)) (q (ReplayFast.packedGroup 6 0x14f2214c4eb09ce004a20cc36f06e2004a206c2b109690ffe26d859a872729a43e781d30a4d0e3635382f6808b0f0c2e9896311e607440e981cb161219f4534841908ea0fac0678044871728944d5834c870b02f45a840c58a2203121a4c3970bb90cce36f8856824f049c3dc83f8863b07145404313893e17ea173c1cb05ce1e3a188c579039e2fea178c4d7091a07a431b417389c205cc27e412989c204a2176c3c302390b9e2e785d30bae1bba16ac5130a2a0d52164c18d13850ade32a864c822311a408842218036088209fc2b7027d0ae61cb88ee80ef168403b40df8562037a15ac2b108a10426199828481bb0adc084408781ba021a082c105010d036606c808681af035c04340bb8176021a05ac0b5010d042615c8086802f005c0844289820601a6177806884fb220c36e88b284af21bc44189391165094e0678a28844711741df86b2832321c443181911285078e5958682837319644a341a9900e207c043419189b6219a0a0c39902820e4a062c0c50fb2021a052c4d1014a021a0b8c42907260e440b2825d00dd01de288825700ed050613e892081c303842618480827700ec098c131141d04ce11585eb0d8a1562093c6270996094a092c6550be9040e189849d17c623a41f08103031e04942ed8b12820713440814125893a23a41f08be3031e2c4c41f82b7057206e206dc0f906e214ec06d82f512a9040e280848d15b903f60c78b6681db0f0c52a40e98bb62b3432340b9948a0e144c340b3803202c62a089a0811f127c041401981220062034c54106222394025866b148a09640f1401981661504191808f01722cf41918019002e02c42a0828503c601b40348081081a03b44bd804b09d2040c00940b9811e0c8c05980170162150414284e707c20d24164804b044a29b40f1408f864602cc00b80b10a82011c142829913660e341c280b90bb62c94047884b009607ac32e8013130a1bb4273849703ca03bc51888fb0f4502e60598541008e02e43b782e701d20a24009848b02820642074c047050a212c32e85e303d627e421383e10a6e163c093408f89d6023a05cc54105720bb2047c019011e03f2059c0470166006c32385410a0218f45ad853b03f21632059c647010e011c2a0844703e614e42d7827f00960c8c11140b18a8225bc058864705ce02c405c80b3097902e62a0804705e202e403580e9026502ce02380b1016604cc00d86470a820a143638124826706a431f80868173011c1ff82f081630a14023884b09e6005c15a8133017202c44bf865d09e6005c15a8133017202c44bf828513f2109c0f58aaf050a07ac4fc804702761ebc4d4867a82770d942f187570c4223e426b8b59092e0f5c3254133850a011c2a08ab1056a05c44fc831d084e0cfc16a838b0702261c425804b03d6088c30a81e50f461e7456186ff0cba0db409d813315b105c647a804b02e113ce18e806d03ba13cc15a885b11e913ce034806d01d21352218c5db07630acc1d8428594d610c426287070bc2011c142865b0e1e09744d982d7061a0c64279852a85af0e641c8818105ad197632e88a0886329ac218465d913e226c55f88988c971c745ab86cd04de178c44c452b9182236443888b511a6262c44244318bc2011c142865b13662c7c31387970e1e246c25d897b016e17742958735086213ce02a85c90bc613ca295c30d0a562542279c4f3113d191e2898515010d18fe18e88e685e30bc45d1883b0de518f61ef881a85e3110c2d78a91011a0bc45d045e1898218f42f089ce8c7b13041564427884e011c51e45bb96c616ec46b46198b8e178c44c8b87114917de46f88b50c32234a2f6c5e3096117663fd85208ba3298c2368405880a21a22e2c7bb112116ee30588c88b4f18045be458d8b1a16bc0478b108b1b191c48343b185620ad428083b08b171ebc38d845b13e22fa21f9c3f507e5160e26d88b68afb22ac22e88a88abb21ec22e88788a6b123c24987eb031a1e6c241452d93a2223227bcaa9118113ce443887511362184007889889df227446188ab10f622344338b23116d00560e8801488f70a8c5d5445f8c9a063c325443195a22302213c60d0c1e2312211c45f1181103e15882f9137605fc0b04405886221921f7c59115c10ec63c8853687570f7c481435b8c4e169c312421986b608621cbc2b3056a021a06fc0df060a0b6a1bec4db15650bfe5078864853b0e4c1cc827d05390abe4ae875081ab045c08c80a701a907b628581ec854b156c221855e852f168c5a740798ea21d3c2aa89a9029601e4197426192f2230a10ccb1f0c49085e4f3864f1026085627980128427138415241f7918222dc0f38198836b243c33d416182c206820cfc5d91669066e438859110d5049e1b28296824709840ef40db888a2d5203bc5110b4215f409c403f807e150406d891f024601dc288842305d617b203bc03f01b6247c0918541133e19642888031004201dc2138127056a1aac043412780da1a5448f85410a22158c05c82ed017e049c45b88bf1182226c309816989b62bf2093c69502d2117423787390aaa25a43d181270cf622940b5c4db074105a62fb88c280ef00fc06d803100420c540da807705b209842c64077856a01dc07441278c26237a091c54104c614440188021100e1774043822108120abc21481690369036e01f85110062) (ReplayFast.packedGroup 6 0x3c4d0405b8b222f4c02d887f012a066405988c4812b16444268599103a165c02688d7084e003c025899f0632016c43f80b911421d344b48b210d1e1d3c4d487e507e1016e101800f0c5a066c18c85fb0b222dd45e98043012a1c6c38c8a23135225a43a98199118a26945ba8591009a235c316842716b22b4c02d8756812b16445e98b75001e18b418c858f028e0fa41eb85371036176c28a874116da021c1e18b58809b0a1403085910c5a003c32d86f502c625444d9832514a6228443f819b054201345ac8015108d01360d1800f812a1644026809502ba003c24c89491142178c0a2415d809a0a1404a80610b9211745ac815d028b12642a0844f08c101862c888c4801f02545ac819702f605140ae886b012a18b45b688af0a8221fc2ea8197009a109c0078a5305522284183835300c1065e04a862d16da013414286310b22231412788ae82f702545ac862d16da057445783c302f625c4236417b812a150443f88af028a21ac021862d16da0f0c0268285118a109c36a871b07d60f9c2d883d70a1a14142c6415d8b2202520a2c0950b220134085865b08e50256026858f012a1a640a0c7cb0429033622d85b70ec61d9439086f7163a06bc19580cc812b025446c8b6d0a0e159445a804d050a232c0768a371291044e158840f02820dc40b0409591b22db42838565116a15040268285119603b446088b508b6221424c8095112e16dc3b1872114d621c429a80430225025624c844e809b02540268591012a011c5b688d70a8222bc4fc804711b2166443f884d103a109c30987a713521d540a2819b128604a431a86310b1505162138ad31176184c3d181b7008e236443f877d1122190c230409593f2150404a88d710fe23342e288c5115e051446c814b8cf6136c5734145918a109c52486130f4615545198499117502564fc8541012a23244688383116605742c9845b01da22fc0618779005e21bc44188d110aa1fb40cb8499149206e444a8a8d0e6a16dc11887650e361bdc58e81af019b1f141e081448187220c46881b70b6e099444a409593f21504213817b01861f24418887b10ee21f42838093012a116c3d287a710f2295c1bf877b0eaa00bc1e0885d163216d2061c17b0cb227e421380c30ba6141c2a388c3115a212440c819f0b26165459a845b09ba1e8c337871d0e2e06bc5c040c382f60a0c40688ab107a22b404987a3036e15542db888914920acc43180c3093222a2061c14b018603341d742b38cb2283a141c17b13f2109c14185930b2a0acc22d82ff103221a4017861311721e8c3d385550eaa13e4281814b09ba15ca17fc65901da295c0e882ff005e1264524885e85ff0bfc44542b39186219c04a802f116d0a0e32c85930b2a08fc461884f0a5a238a11fc04308b62bc43d187a70e3a1d541f48b1d0b3a250c2a4839d047e0f62132c499149105ee2c88b6d0a0e27e42a084271052216444288b50b2616544258a951542295c22d87a30f4a1e9c1da81d10d521c743bd875514a61a0c348820710e206bc0bd893e83c7078c578423f89ba24fa026c23f050a161c02682ad055d08fe02388b516da236428380b3110a0a1446f89f90b0e109c1578837152a116c52b87a50f4e07140e8877b0eaa294c341834f051e0c6416c8265056608fc1418b46855f011c12dc285109507de1a28a5a828f21fc5e98a7e80b71844309861513f100261e98499093a00240c884050932127400481910c221a541fe845b09b606643a8874f0e9a155438e89a90e0a25a430b861315e2024c128857b00b61724231855d08ba18dc1e585970e161c440d7405b867e009c25584a9029e0e7c02d884104b5016e22d8ae9029602fc1de883510e6016c021872d07d210cc1fd40098c22133434a8147116a15f4454886303ee00243a8874f0aaa26a4574814b0c2e222405f85ce80130b8c5ea84f908a61164225883d0faa20341da82af0aaa2ba40a58889017e030c15883bd05ba0cfc42d81c5065e1e744b486e509520fb421585630012164455985c707ed00261cf82af036e0f241fd85210e5a142c00442af8e921e8c5788093079107de3088695032220340a387d5107a22d42be88a908da1ce44b8855512d21b943a787a3162e12a427c86170c260e9421685b104a22efc1ca4191832221940f38879055e07da0c8c45d08da1cfc4b88a230e9e064420e8a5f11090f4e4558611093209821e4c4db095206644a183d3073e10b41e4892707f5185624c86150912031230ac61b0c2a169421489010189186e24c8b9b018a0f7c28746158a2214e431e853703fa121c0f785f593c612da2f5c5110691178628885dd072e0ec420483df17361a722e7c33f077916e6302859108d505061a9814105b116d62dc85c3049209b433240cb822a045c065819507e5039e58e83e9076a0f5c40580e70905138e303859709c628822d7c82303510ef615883bc8b1b163c2da8b970a7d14f62bc8520889b136422684f881cf277c0738aac8a4f2dec46b45018f362b041e7848289e721cc43d88790c362172278c8ab111222a430d886289d3231445d886b0c36224225ec4bd0ffd134620c8bd8897b1e9c3aa87a50ef6223c2ba862d00aa222450b84b58c62250a246c4d710ad122e4d4861288a30c1448e421589e20852223c0bd137d0bd6551810505ea144c29f427784ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce027883103c621442a086f5009e20c40f1832310a101c642c81e310a2013c4da883080cf0c8c4ce405385620d4c4ab405185620752027c18b00a201d40298073009e01c4042890d012e019c42880a31079019e04b831700ce0ac441c805100ea014c039804f00e20214486820f10aa0d4c04c835f06ca216404f865702e2189204cc0bd013602741a980990c4a158c0c040998cae21642c8826f0eea0cb204bc0a710a220b4033839713c21d544e480970132027408b80ef07be125c26b84fa814f20b4042800f00ce0e5c1cd82bd00a201d40298073009e01c448687f50136025c04c87bd013a2ca441e8565023e16f40e48779036e1aa41dd8119022e0354053869e8147284c04d865b0146215208fc05100ea014c039804f00e2243404d809d0fbe1b5c3bc800f0aca16f2033c067038a021408f8851001e082c3ef411f823e019a105c6790659019e033818b906a014403a805300e6013c0388085121a01d4039807100a6013c0288b29082227a42db406784162144033820b10a202140c5800f0659062e10c882d017e025c04c818a84330214105885100a201d40298073009e01c4486809b013a038c41e8841001e17043bc81b707762122105c20b10aa083e028807500a601cc0278071010a243404d809d0ace0602105c20b017e025c04c8a250f2a272408c882d06a60c5c16c420b810a082c54d88548417014403a805300e6013c038890d144a1e344d482df067e2cea093c81716fd0216042812710a9078e51287950eaa1522093c09b013a15243a9877b0b8615d4424411f838a28944ac87de810b212408f808510a21bd42d9810912a6058c1928841108a20e441a882d05420052042c11f0a22026c04b8a250f261dec36c832d010a083a08fc45710a220f4028805300e201cc03a804f1652080c08f8835087e1b5436d89d50e421adc1e188410f1216cc42a411f88ae214441e805100a601c40398075009e2ca404d8097013a047c0f2820f0db61b5c39087790d6e0f0c42085b30d02215208fc83d0a22025c04e811f0db61b5c390877907d20f5c0f1411f88ae214441e805100a601c40398075009e2ca43ef81c5023e20e41058911107a0e5c10c871b0e3a1de412d8855024e17c40f441278c4a049c2b182ed1081096e04d809d0d01086641e8511012e027435b83e90a3a0f5c29f81390166163c570420b907a144404b809d12220e5c167820b0d6e0fa41da83c307ae143c420853f0766121424185510aae17c4429892e84170cfc38d89a906a615a442a418b92be046208fc097013202741588a7d0e760c1c49b818b05ba03bc0dc83d707d21c8c3568117105a047c55d894683d314441ef853f091e0b2424941e383d20cb20dcc5110a7e270c17d41af84d60a520d0c397011506460598190826b09242da82950dce1c9434783fb026a137425640b3834209a405941a1834202cc5b088c11602237c45a8ad311a5068e31185ee834311a451b40fd888a03f20cdc5ef0f1a25c460d86b315ee26c20ccc0b30f7d065e22984d909f1064646f88d30aea16a43c9877b11ba22d450b86830f1a26a451189cd0322173437c419184da116c46f857510b21fc4345851f0fc609241dc83a307e21994388820707d210e41ec4181944a25842e1417b88a6164c567415582a6055408c415d90f61984446414781b2120a00dc01b0a3202e20a2c0dd0bb9049610c835a822b0d7c0bb40cb8f4606dc32140b38166032c53588de819700ec05980cb118204c46138896819711a406583fd1542237c45a811508461a542fb41158bc2225c53385810f45032e53580b3916a221443880cb118202cc08488cb08b6234c1fe8a3312e62c72079cb0101e502ce06583fd016503ce1a2833a8167032c46f88c110e203cc059889681e7033c23a8555186902ce06588b50166064446540b38bc202ca065c0cb01e6215c26b8499116a251c32d88df08b6234c2ba8b01041503ce06583df01ba244405940cb893203cc0658857092606343cd8328819703cc44288d310e222d402183d701960ab426484bf11be232c22d8aeb0125032e1eb8499116a21c41da842507ce273c3918a23017e1ab43a980ca81e703cc24c88570926063428040f3910a21c424c88b500860f5c22d83e90e46288c356875307be0f3c24180bf019704540778121092102e62ad855f0886102a059c8d9016602e446f800f11a622d42b38a1701e61dda05cc2851196230442c87f11052236400784270346150444288b511a6116c2b2865b142221c402180b90ed61de423585bd051e0a4414980ed112e16dc3b189c90e42032c1f480ef07ae28dc24940ed8cb60c641a983910732060425781a0817322140db85b7112e28dc22740b388d2096c46c88cb11a6141c2b280ed1169028e2b381e280b7021c16d404d8bb6145428980870e81003e026800f01460c64191805b178e196432d8b6d11be225c3dd888480b7028c192800f061a0c8c18c804d0b1e0abc29584ef00b6087427984f109d216542c9823f10d21eec42f40a3801e269437a804d133a212a02dc1250caa1a6415b845f13ce121c13b404d801e016c0268b59012b0c94189404d8b22013446b862d084e2dd45698b6c80b7164402688d70c5a066c04a8b5900b6294c067881701450256316805b14a6164402688d7012a21fc3dd8b6c812b) (ReplayFast.packedGroup 6 0x30e452886f04d222cc46880ab117e24ec00688df1106010c591889503d6116c1f58a230ea6178406640ab8162030c18689a501560f7c07c853101ba0bda055c00d01b2030c08d830d134a12644a3886f1166116c468848f092606340a2813f020a144c055801309ea07fc1a181e914f502ae289888300862a945b481e5076a2514055414586de0bd40a3841882370c3424c82b1009a0bec08381610236123c0a2836f05ea27ac0a3c5a3120d051624c81070236123c158831f061a26944a38a83027e004c0828b69079a25b442d806f04b2071a08dc0f903de1cea061c0d91166116c441849910de003446f88a501860c6407083d705fd03862478493031a005a061c0c31149021e502808681b3023c08188a50276030a068c8a50de22b0c59387d3132103364bb89428187003403d88de80ef0a040dd4017802e2b0415c400d8022003c46b842700ee22cc006886f136a220c4688047006e1fb4061876b08d60fd424c8a49019a2252055c883151a083203bc8b3001a21bc22d8047117e02ac49d873f14462c744da8882801b22cc0238659005e22fc46880ab0e7e244c51183bb0d9a235c1eb8b0f001a01dc35f40b98912240204dc0c901a2013a040cb0701020b341564099944a25ac04d401b8f3207842d9849b059e051c00d805514b2051452c83df11d1006e0a3801b0c5211fc240870f079a107c06c855f037e177200dc321028e03840f087990e5e132400d861f0536026423e80d90172060c00984f513de292c4e982eb023612520c1cb0506e20aea05cc3db165902661908833013202e41d488e9057502e63d080b9046a004c22a8490828f145c28c80d905d2051a070c4c101c22a3c00e84010e1d04c61a980310c51006e264872f098208dc00d406783a2281a01bc03b002200ec09888c90caa00dc3e3821505d900de01d81311192195401b805f867e189458f835a806f230c033803b0262232401b888d00be21ea01bc2cb04ba00dc0514131807600440984077888201da098c00f118a230c0988329116d04c601d813104ca2232098c8c5118615d4033887b0f3e16da02fc8c503a2017c2db403b816618244618183119215d4059806710f600ec446815d01960f8a01dc8ab00ce00ec0c188c902ca22dc461857500ce21ec098886709160982195c597023d0986021845b0e361d3c1f483d7091a250a0c1c165116e196c2d988c5001e2744033887b1186223418b88aa82cb0984234806703060cac01bc65b06320d4c01b83f902ca0d6a195c8c3118a003c194c30b11550a461ae8670830702cc033818305210986464860311862b4c455418388d2060c13088aa8307060c535830702261bd20c1c88d1156019c43d88c308f6040c433406780ce02c445b406780ce0244433406780ce2234194818311910ca645588c30c2211a44da897880cf230c06788ab17e62d8446485410aaa1e8c46185750cf6019c059431b86d6104a18bc565151616da148c89d0bc60572116c6570f96279c3b88abd0c9d086e117822d0521044e18380530cb603b410d811286271c5408c42ff80860fa438c896911fe06c60d883a085f7124449b89b90926063c3c2425d8cb6284412e42ed866624aa16ec0e30e5e187c16e42e98a9e1324240425d81da1e5c12e872e85bf0ac422842dd86361d9a16dc52907550b6628885a30ac10b3e30e83890cfd0b2622d8675142d0af6393811e856f0de41bd42b3831a0f42121c24304290abe28c855e855b163c5fe8135801e164446a404f824a02b2014c029009e04d20cdc029009e066a14ec04f17290116014804f00890a4e0278392819b013c0664291809e00a41f94285809e1f3a109c029009e084a069c04f0052034a0e0c04f00520702141c029009e26c213cc04f0cc909de0278029068d00b602780290059096e027802906c104de014804f026d08c601489bc8433013c0148334818f013c01480c6841f00a413c401f8052013c00f420b809e0fc20f1c029176507560148b08833b00a40278af28317013c0148bf882eb00a40278b9e82e3013c0148bbe829f00a40278b98825700a433141258052242208fc029009e23c208cc029009e1a4a08bc04f00521a3a07fc029009e1a2203fc029009e01fa06ac04f0d0d02be027890a815b013c53440a7902e184a051c04706a6195c092409d9136160c1d0409b8c1202f431b88f911d902660ce80ff0255010602780290e0202f415488f907420d9425c8385025a10ec5cc807f015e02b4371870906da0cf41228c22806f0d4c14e80370081021619b833d029e05d201cc45d143500de1cc825d053900d6040867280670dd40094029805202144104029813226cc04d87fd0132203440c803300722004014849910220f0c23d83e7100a1c6c4e683bb103a290c2f08111102900a604c880d1032026c3fe89d7100a106c36a89cd006a202418689a31022033c0144035901a206404d87fd08361b4c47f86d503a200dc01a82a116460ba440885c70461026e04c880d103200dc0198035020612745078809100a0a843a188010836074436a898f142227342e389311021026632d8659105220942fe88190aea1674245871a812f159c2d340858bde256c2ce40758c06183c464407395a62262038c0931159013e038807310aa17f4027883103c621442a08323134a210441e8ad31091)) (q (ReplayFast.packedGroup 6 0x3f2040c063028200dc46388cb000a0362031c0511196001401b88c701fa00dc463802b00a2232c05e80551156018c461400589ae01444658037118e00ac05e88ab1186001444e805500c700dc4638031118a018422d8ace800b00dc463802b111a135c512878b11fe25a43c6870100a2232c26f84e1017a0a84304800506ca06b425c83850406047c08c86b10d9e0166031808480a3195c3e5808c806314440fc8297083229944d780dd020e270c470402b80622324015889d00b201444628511006e231c0158a250f2a1d543c588ff113a22ac4a184d716660ddc061837503ca0a5c009405991961a5408a402b806203e434a88cb006e231c4648a2d0f1625a4075878d135202f43ee802b00b100c602888c513ee020401b88c700a2231404f851100622dcc3ca87550f1623fc4b4878d0e02227446580bd1156250c27084df173a02641b382a906ca163c08f855b0d62089c04284b8813f00dc4638051118a020444e85ef0f1623fc4b48511119617741d882db0ce1020602888c5006e231c0f08657116e24d451288c30ac61e34544811c80a301440668081013e232c10a8657011b193c1bb89e50025020604f8051019a023446583750101027e01b88c70a8a027a040c657010209fc326409f919216ec2b38b7e81030d4c04f8657156d01460288545113a00dc46380bd01f207e40ff88cb0102014c1a98921024e0d7c553826e824f0ac418082b5132e0e3c0838160810300dc4638427024e2322028c89d060201444658037118e04a420c835f0562064c05e80810f1625a413788c507c206e2094c30105620bda08ac2a906ca00dc46380bd0fba166c1d38a2509be1e2c4b488ff070a084a07ec59b113903e61218af5006e231c4d388c913520dcc5998af1118903665ce8a2081a30a2c0c784490025033601b88c7018f28b44b5843c818b1e3404040c3806e231c05e89c081730c041588419071e05840bf840c80b30d9c02c40ab96062b92054c1530a050256160811881070b1415582e4810300dc51288c6809b013445080071146011c44e89330fb6229203cc39703510136023889d000e228c44f85ef0f1a26a404981e11149001e003889b00122294084889d0fb6226445388ed049e227a003c07910ea001c443804d0f76227a026c88700f221d444c88a50cb61e64450800f062e227a003c31900f2001c24c80e1009a0eaa03cc5411342226c0048b611149001e003849f00f202042f9876f00f2020c4438007005e02042f9849f12fa229443a889f0aea192406584028107001c09d800700f202042f9849f0edd020604a800680f32844003c325141a226c004800680e717bc46d4059822e082a01fc2a104e900ee02c844d15ae15dc22c818109f209b426e8295006701fc375402b8f2a1d543c5896902e5005e21684370eb5002600489b5001200ac01d8659002200fc00b85ab0b5a1f5c00940179492196401980170f8e085200bc3190cb2194424b8377002d00ce1f084870ca20ddc019403f902e11a40048047006e003c2d384f080771b84004402b8012090c015803b0cb21942015c5ab0b5a04bc0098993005615ac24b403b856e00661f082f5092d002600c803f060e0ac4059846905de040c0398081006e00244ee803b00f213e40bb835f07020e541de85b1017e06d2040c019020611a430882ef01662c042f0800f014e205c3d287a705921dec3aa89c50faa218c4578129018d01ce00c810308d2184401f82ef01662c0426d81650bc2029c3d180810aaa17240394081902e003c00c80b308d2045459b407393f611a417785e1001e138426f84db060e0ac4236846f076a02fc1de833f0c2e1e744b486ff00e618e41af89b90e762a0c08381b311ee0412039c5cb0c660cdc19c814d015204f435a86af01fe08bc11488af125a02b201fc0b3007e1ffc3d1855500aa172425e8019020611a42e840699112033c431403f803201a40818019803200dc05984db0c222c0430c803b0c7600fc3d3875512860d9444c403f812602cc3088b0109b618ec1b2889e80771ebc3da89a90eaa250c0384019816618442348b01003200ec0408035001e23e403940358bc2144401f85dd072e00d4181408180320204059861116021864258807314ce1e8c3788611160207dc4f68ad310c502063088b0115a6222201dc01901661ebc4d485750cf500662348611160222b400c87af0f6a26a46268755014e223c288894309ae02e41a440198166227c2f184690c220064447805514ce12c43d186f1064e07dc43440198166227c1d084d70eae02e42f5400d916602ac00680190076033446840198156020400c80830206087200cc019018a07e42a087870a22098c05c8221031a03f44d7408381020ac4055800d11be07ac3c385e08103020c24e88d1116602ac45f88a50102220c4378b23112a003446f80f911a222cc05588bf0102220c437893b001a00ec519873f1446297a040c8b3015623440068081019a00ea040c0ab0186012c00c815f04c6004c21480ab003214442ee800d11be2a642a088a50bc622fc2f2832301720e5c06887b111f2163c13381f3010217d2061c49d0107030c06c80831105033606688be81b30364101800d11be22942f1864881b3080c055800d11be225406c88c901f317840f540d9801a02ac45988bf11a2128c066c2010199) (ReplayFast.packedGroup 6 0x10c42ee415b89b2056a007c8c111a6117400788b4804b00940b9816100dd07864e681e10cee25c428380bd05ce075438482a7021211c415f87b6839f141c2b881cf0a41078654381e0836b034402a40278f1a1e2c4b488ff09720104077810b01cd00960ae81b48047009c0118025104e1f32079c0f30f9907ae023830b00d107a63b489cd14e607d42dc41e786fa22420f0c6770159067e008853881f70b9438480fb03da080c008403d8a4223ac01e40b1913222841dd889a810302c4103899107d20d8c18983d880fb01f42ca8080825f067c121801901ba194c1ef812f092d06fe2bb865e82ef07840b98177093607340df41e1848205da0b3c1670901071e5b582d882cf069c0b3847e82b7137408f406b80da01ac33f85110025021e05e899b02be056c38783570c1218ec26b817702e6107c043415b8a4a266c0af862909ae05dc0b9815b02be05cc0bb8b1f0456021e23f80870909056e0af801d02b606fa0c3c15f06be02f4304863b09ae05dc0b98187132a06fe115848480b7176c28c851700b506f656d81a705c10626002817703122c520a3c14b0a2e1562009c14f028e08ec00281770312004a0dcc60709b611744a187510e9e1d342aa870512d211b42548ab30c6e06e41df83b7086e2e0a0ddc599065506e618d8b21065618da0a7c5110b46053a07cc45b07dd004e009823901f106be50b8068829f053c2ac403389c2137c31786350b8209341358033035d06d60a381768367183c30484d283632a0c4c482f8835b144c355419f8032067a0a6c161029906a61f68176829b057403740b782a605340094087816e126c24b81cd07be021a0d3c17713ea00120b3c1670f5629dc0b94019856e16ac1218018834b02442b28014833f090c3818653034e13b4009413b827621ba0c9c60b0291063e22e89a90e0a245a0c6c035144a223c047878d00a226a40498894830714540fe838c805300a42e14115801204520bfc4a3099d001625d800482ef12cc0024173896e00120b2c4bf0009058e261800482c3131c002415f898200120aec4c50009054e2758004829f101c002414d89ce00120a5c4090009051e2008004828b184400486f88053009401440818c1602020a0c601033d04fe2bf8276827b0024293413b84fa01d208dc25700e90456322804682272eb403a4111837a01d2086c0cb0c41026e011809a8213009c1414001860a0002083c51311c1040e2f181ac8203107c1d640fd862a135207cc5111725034618780d081e7260404b40d1820201ce0fc864105fa176c06e83df11c2034424b4007800e01ca076c0070459039e0038b8a81c3001c51c40d9800e091a066c0070b7d032e0038a1e8187001c52c40b3800e276a051c0071475027e0038286813b001c5de4099800e220204bc0070fd1024600388d480f7001c4514075800e236a034c0071161018e00384a0808f001c45e4035800e224a017c00710d9005600388ce8023001c2a1400f87861aca006c00711b6235c46888bf12761f02004c075008e2c02003c02f000e12645248319134a01ec4b780cc800f00445358011001a002445c857503ce00bc04c86e10166040c0038ae1001e00d43098a090139004601780150012003403180110145018e0178069002b00542f2806300c2011c0028011001e22ec04b80c280c7079c0178063001a04240b180ed02260a3c04e87b30ef6170c2b182ca80c700540318005029615d445c40638c22079c0178099006a003c45d85670eb500be0178015019602cc04881090cb62d840028a6b00aa17242f18007061a116c26d809f111621e445c88651572010c4fe85cb036e1b5c378864304220b0c2b1828f067e018a04fc4db12861d442aa8a330ba2223a048c00d005e00244458c4d0e9e1bec15181e7019602cc04f809105122194003850309720434079409f805e027a065c02f136a014404f40c380a20032058c2050349018e16b862a80bf176450b402f893200bc006882f1292001c031805182820142017c02f008e00140088817001e169c00a402f8166005405880550bc6001c08184bd189a1c6c22d802f0186017c43440c38eda15d4065405f8932005402180e6805f005422d8c4d0eee1d3c43e84b50cd9005602f8889054600bc4548009001a0424002865b16c221dc50988ad002a218a02fc05f005e22a4034c009001a0424002865b0221017e01788a90012003400880a3002200bc45480090dc2030c154800d021215f432d888900d2017c38640c3805e22a4004800d000e0dcc32d8216813f00340048ad4805f12640178b0d064621dc00888af0cb2292404f814105d9027e444800d109e22b2017c0c30166027c18c89a50932150401780cd82360b6c07040c589be084a061c0b3013e178c00382ef0206046a04fc889013e196c00680c3134a17b40038289115a1eec43b40c39112027c32d800d189a1ebc37d81b117a9027e4448499128e268c003832304bd00be017807b00a902662f2860f0c1200140238060811f011c002408d891e0acc24940818a9a086c2a5407b811e04ea031c07b0165018605988dc80030ac400080df0bcd010605e894105520104001814e806f174c28d8a28805718a419f85de800b0014464802b111a3134062400580c605044658037118e00ac05e815d00c605044658005006e231c04080610062))) (q (q (ReplayFast.packedGroup 6 0x40028031033100160008897114e02cc3c6878b0f2a23fc3aa8033129e001420b88d311b2042c1da89cd0b6e15944ea82a10fe200fc0af85df116a116c1e080a9004d00fe0bd89cd0aca2a4c0e582a1017a119c0c98465007d0016000889711a600cc46c80b30f1a27342b28a93039616dc3ca89c913aa25c445387f110e2001446083bb14b601ac57b815503c60122035c60d03c100160008871112e234c01988d901661e344e685651526072c4a783b50cee16dc3ca87550f261dec45382a10fe211a4022815f0056121458f81cd13be05cc00284410d09011605e84670076064c232820f024a03543858b1908b60f1a019c00111a600cc00d88c1112e02cc3c98a230f1a27544b889cd114e0a843f8856f116a1fcc022815717220812019c00103320004438889701661e344ea87c500660176460879314461e344b889cd11a61fc41fe88b5008a094a019c001006615145d7802582be069c288806b0e1e05dc314801d016e121c2ee82bb004a16940fd4033800221c444b80b30f2a1d543c588ff0f261dec3c689d5114e0664000820311a600ec2a282a10fe202f445a845b1632009c2bc80af128603d40cb815b01362d12013c45b054202f457c8181168609e40e9824b0585000e20c81b08003009c05e800305620c04000805d006623342f7878b12d20d64137403380060d4c013805d05be000402981c5148202fc51280650f1a00cc45d408784f6248202ec02700060ac402e8301010e00440c14087804e0174001805306a6077c12c80b907c2009c001835300a601740ef8259024e0d7c00082b1084e0c0451284470f16135c4b48497010e1ca202ec001004e000c0298a4103b2261c4bf808903f2109c1af82d506aa0f7429f858f154e248a000c0270006014c1a980a5004e014c52082b106a6037c16f867f003a000402e80b103b60abc21081428163017406b81df0a2e01b42af817f029500f601e84d080030d4c01380df003a19fc0298a4114ea00040ec842101ae145c11d40a58162015618082b1007a106405c8a83124100f6288805d054a071c09140038006009c05e81b48007009c1718055007a21a444788b9144a1e544e4878b12d21e344ea8971019e02f4304866106ce1a943e282a301d6047c08b811915922b14364867d0d460d040eb8b29000611d407b83bf0d1900f602a803d144a1e2c4b4878d017a109c07583670d4a047c39380e7017a28943c589690d4a03ac1b3811f0e4e1e344ea8971139a008c063856f014a078443540e7817a22440f381e8818f22ec5ac8b0b03d10296151856f019e2b241a0818a80ab02f402a8609004e07e41848073144a1e2c4b4808706be299405285db017a0bc4083858f161606a2058c031004d00f601380bd00620152013c03d113e0d94304802702162894223878d0f1613844b488ff008227ca01ec027017a00f4063842701ce28943c687930f1627345118969016203ac08681ff16420c6c26b8119087a1c545ab83d707b2281424b839b0f41039e0638027154e043426d8152818f009c01e80bd144a1e343c5879512e225a43aa80c70c1203ac07387d1113622641b386a50786116c08b811d08ea140c0a8828481cf28943c589690c1223fc3c6810b1642039a063c1ef0f320b74098403d804e1cd4512878d0f1627344ea8969004600f4213810d09b6054c10380c71432080c0ac88a10ade07820a9c15f0936059a01eca250f1a1e2c4b489cd13aa008c05e803d02a606cc443889b0ade0d9c35280eb05ce06741a081d30e79054e05e8055144a1cd40a982030c120566512878d0f1623fc4b48701017a03ac02cc31b025a047c08c86b10d9e01620a9c78b12d205aa073c365008223e201ec01b004d00ce4e688af007a174c3614027806608040198427017a28943c6878b12d2043407584db004e228413781e90e4e05d2013c033144a1e2c4b4810d09c20d940438026806700cc0f785e881771774031c01108610166304810309720aa41b28058806700cc512878b12d202ec031810d09ae136c098816102ba03f43b986e906aa039a05dc0bb00c600cc079c511026228742ee80b5072d02ee51287950eaa1e2c4b484db07421cca05ac14b0d55018e019873501e628943c588ff12d21e4c511878d13aa25c44e68063017a182410486a5004e227c44388611132033c361856f0089009e304878b12d2166c47c836509ae009a012c585017602d4012800502da02dc2a98551070e0a32019c203006614440ee85ef0f1625a42ee829f02e2061c0af851102ee069c0a98487016e06140ac828c82e317bc3ca87550f1625a43c9877b0f1a275407984e307fe227c443886100761f14043817103a60d040f841a788fe120411581a683bb012c18a81310e5e132c264829b0d76077407e822508f214c429a41a982be05da019cb73040602f43c687930f161da43bd8969021a1d5c04384db00662f4c0af81a8841313dc104889a840f02f455381fe818f2244063888681930324238420587861b0c064c293019208c20a4c0bd0b221814137892506620522100caa70ead07fe45d84f704dd07f628381f792321e2a0d4cab30b72135c0d441f58d2e277c06e882a807f04ac01f80f589ba05bc27e403f8d42047c07a803e838309b40e041f3857e28a204dcb43038100de04d8037058d07be00881ed8a22) (ReplayFast.packedGroup 6 0x19e000811480cb000408940638002260a02fc00113f101760008a9880b700141bf4059800a04b202ac0050e11014e00087ec80a3001419c40498002235a022c001114900fe0008074807b0004437403b800222fa01bc00111bd009e00088b2804b001419e402380022342007c00111050036000800f001a009c0c6400f801a0634512878d189a0004512878d139a275401187950eaa1e2c47f800d031a02f40038469004a003c09788b3114a0a8401983e10d7e048459940338a2204e42b681e5042a1d72007c001040628943ca87550f1623fc3c9877b0f1a273404780bd13f20e0c46b89830a42003c33b81cb0bae011443780d1007e2292012c001144a1e344e68793144600340c6800711062a342db88d70a2200940888b850baa0ed403380bf002220cc01d4025800227340c688830b6e235c2d085110ac6156c1698077033d003e00081f711ad0036000800d001e0094019800d017a28943c6878b139a1da44b48039006e00040028203144a1e2c4b480eb11fe1e3438080bd00622294150805880770004459888302762d245a040398002234446b8983027a16e4559826f04e210d420a817d057900de0008a4c8067003401b8005144a1e344d4834d01e2024c0028a250f2a1d543c589690f1a00cc05e87e1015e136c5858929037616c427f40378002136c56f88b2806700142bd8b7e805b0004468878b12d21e343b480bd11ae16e455984a502910096576800c803b00141b281031282020c04a400f95da237a006c897111e28943c6878b135225a40008005112a1f3405e8367018a03ac09f8b70800f00040028007002a01d40238ad300d1002e00280e10e8d00261a581d30ff1001e0068007111e00040134007800e002c00e40078002001c3c687ed003a003c0478008801f001405e82e713aa273422e80390d66066c016853d06821fba004c005000202f400e80070f1a0b9c3c589690fda06440758009114a0a84590831b023e078c49d800e8013002400ec001000a1be444a400d80020072004ca250f1a31340008a250f1a25c44e6800d116600c4004401d91162bb445f400b944a1e344b889d51352002c01289cd00460072012c5d50049009e57688d0803b0014512878d017a0b9c00e40258ba6142c2848b91006d00760028a250f1a26a43d489cd07160f1405681d502ae0a9c08481f312c500260008a8d180900160048001800a000402880c300a6071415880bd00c2171c00a803b034a04d40134005800202f401a8015003a02640288061000a04d4048831700d10006012803d00020144030803300f6069400d8090807b00740f74025800203b4012403380a2000400a801d00c200941a98053038a00cc09a81a50122038454e853306be049c04381288067009400e805306a600f2012c0010146007601280bd002a171c028801d018601840298031026a07140d2802780be01a2012c0490002009c048802501da018401980150d7201a2019c4db006501260008027034a0384076801500c204d402385f900d1009e0128049100600c40134049800200c403d8047004a03b40308069037203ca012c051003b00040308005026a024400a81eb0002005400280e1040601840488605026a069400e80cb013e0c24068807300d2012c02f8a17038a1de43bb821f036e1da414d829916a6152c397823d076a0fb40d6848501ba041416a81c2803b000403080050122000400a80690d72135c26d81a8803703e40344005800a000401a801b003a17242e38001008e026400a86fd00d1007600080a2803700740028001006a006c28889110a460f7c00880250a76135c1798496804b0264017801503a201a4008845b008614ec0f2820d17a21b6a00ec001000a030c05140058062001400080350a22000403d82a10186011c0308097002a01a40668609003a27344ea82e7001e15bc2e981d5050a147a00ec6fb0e361ebc148400f939a25c43848b9115ee0322002c001006201ec2a2809d00d20094000806109b6116c1d08bd10f690006028800506a60004469800f1482014c05f81c5003a230401c806511b2012401ec301056200f402a404986a629d40a68130803b014c0e2830114820d4c16f80e500ca236402d867f003a1cbc12a8259054a02e2007c0010092230446988a7001e221451287950eaa1e2c47f878d12e227343f880bd07fa22d4188845b03460aa408e84750a0615dc0b7815105390126000800f000a0d4c024887100c62532024c001114e234c0078885144a1e2c47f879314461dec00280bd116a004422d804308620fa40d1839d007623642b2806502f61cc40408180807714442d7400f8002001400780330bde1e344b88131118205840ae80fd017e0ff423a403382be04c2007c001001e0004002803310060012019c20311a61fc443885ef0f1a1e4c3ca87690ef61d5401d88b508b62c6401388d90a0e1594032818100fa00ae1248278804f0d4c18a80e9104604c42ee80790992132c1ef80fd08f20232002c001000a17bc3c689cd004e05e2002c02b000a0004469889700662364283856515de03444424033803600ae000889710e217bc3c6802b13aa1f1402e402b8002225c43885ef0f2a1d543c9877b0f1a273400288d30fe202f4234802711b2253c2db867700ca0ed444281cb03fa175c022815f0056121458f81f4804f)) (q (ReplayFast.packedGroup 5 0xc0028027000201141548203004628943ca87550f1623fc3c9877b017a116c5bc800b02de0024024805f00ca05ec2e181170492043a004c0070066203c4884001800e00644c3800706020ac44cb8129056a03bc0f2806b063a0002002c003006e014c05e8023145a1e343c5870112d223fc1b38009008a0174154843d074223e408184b900b227c42c780ff00fe046435a86d10dc6003400284a7041e06ac012400d855201f40d58233048a015c57f4009800600dc5168009008200b2004c003006e28b43c589690f1a1da44e680bd008200e2001c003102e0282001c007144a1e344d480030a2200340088431002e00242d08539006a2cd2004c007001a00442188009002f001c28883010306036c4cb81b1020a168c31e400d944a1e543aa878b11fe1e4c3bd878d135225c40018511017a00c400b80090b4201c459a800d00ce02ac15483a3010a088c128819709ba28cc22d800b1651005e00380310a2202f4512878b11fe005c2ee8a0500f20a7c1ef80330099005e0188009944a1e2c47f8969000602f4040801d001212e400b83e5043100a60038397029600a41a88188800728943c689a90006158c5b74003800e144400180ba801b051444f40038a22000c00685eb000d003605a810107a9000e00383150006144400680130bba216c0d083df016a00a423b808c808327dc003403580ee1622009c51100da05940094003800e0c04158814f000500a6003814b037900763e88218802f1e2c47f89690f1a0d9402088f8801b001c071875902c6059407e400986d20022005cb43168900262728b70800f0024006803f003a0054003800b01061e8c0db86f1006a002c0d285c7007e02442ff85cb006a14840e5851f076a00fc04b80d9017e20cc0178069167e03043f183b9009d002e2e485c7007e023c01a85450aea024c3d187a5036e1dec321800b00d215d404987a3036e14843ce86e50f4a1dec02d8a170d0609b4014400b885e005c0a04009801a00fc00a80350aea007404780930f4600243d2877b036e1e7404b80870122002c2db871f08ca118c0e581250dce01a450b86830b2a0a52043c00d006a00742a2803f002a15d404780930f46002431680690f76024c3d2877b0aea1a0c50b826d0f4e1d5414a86e70ebe065c2cf402988b606fc1dc8028803b003400a8035007e15d4030876d189a1eec3d186fb0eee1ebc04c81b7003a00c409a81ae803b018401f8575018601ec35283670039001600280fa8003000409d4085800a063a020c0050081005e002801681070014053408180020642014c005005101f6002808480eb00145694073800204ca035c0010235) (q (ReplayFast.packedGroup 4 0x343d387550f4a1dec3d181b70b2a164c07080150e3e2d4c1da8019005e01a43f1845b047e1a0c58c802a801b0004013800701260052003c08f000200140168061000e006c03d400b8b4e01a2004c7a3036e0eec0344007800600040028027002e00540058061026a01a422d866d003a1dda002c00300020242001c0030022001c001c02700020054001804700ea01a2001c001004e000c2d0851100e601a400a808f0c5a00b42a2809308b6169c00c87a50f4e00bc3bd87550a061a0c0cb81950381000e0008003002a0184020807b004e05a4049400380060004013806900620052001c009000a0084001804b0026003c011802500de00340a3829b003e14bc112403180ea011a016c027000215d400a40298002025a013c001007d001e0f68006804b068400340218042001a011c08b000d007e35d8006803b252c00340198d22001a00bc301000d003e0728006801b0b44003400b8562001a004c315000d001600380e30007001c01085110026022c07e8163005100060038003004e008c512879513921e2c47f87930ef61e3438089cd000a000402282a9011e014c05e8009001e0044218800b0ba611742328463037e00ec488804900be019403181cf0392007c1da812b026e1a4401e804301a605542c9825b00a1002e13980548013) (ReplayFast.packedGroup 1 0x2d004e0004003800b000600040138005001a011c00a8009010500360018001000a009c01680070052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475463 : (runProg 6 (evenMask 217) (s2475463,get4 s2475463 0) p2475463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  intro h28 h29 h32 h44 h46 h48 h52 h56 h58 h64 h96 h100 h105 h107 h112 h114 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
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
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475463 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3945,(R u1 Z11 1),(R u1 Z11 1)⟩,Z945,Z1886,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z301 71),Z4045,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),(R (R Z2166 u105 105) u122 122),Z3353⟩,⟨(R u107 Z510 107),(R u96 Z1402 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3591⟩,⟨(R u71 Z720 71),(R u96 Z1617 96),Z2771,Z3833⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3973,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1001,(R u70 Z1940 70),Z3204⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4072,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1220 57),(R (R Z2275 u100 100) u112 112),Z3424⟩,⟨Z563,(R u96 Z1418 96),(R (R Z2563 u52 52) u58 58),Z3658⟩,⟨(R Z787 u112 112),(R u1 Z1649 1),(R u115 Z2843 115),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3993,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,(R u71 Z1999 71),Z3237⟩,⟨⟨Z424,Z4122,Z424,Z424⟩,Z1286,Z2361,Z3472⟩,⟨Z619,(R u29 Z1486 29),(R u115 Z2682 115),Z3713⟩,⟨(R u65 Z837 65),Z1705,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3901⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4017,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),(R u57 Z2074 57),Z3318⟩,⟨Z460,(R Z1321 u122 122),(R u48 Z2392 48),Z3522⟩,⟨(R u70 Z670 70),(R u29 Z1545 29),(R Z2752 u125 125),Z3780⟩,⟨(R Z895 u114 114),(R u115 (R u107 Z1789 107) 115),(R u57 Z3003 57),(R Z3925 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z972 u28 28),Z1895,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u71 Z309 71),(R Z4051 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),(R u107 Z2203 107),Z3376⟩,⟨Z521,(R u96 Z1406 96),(R u57 Z2496 57),Z3620⟩,⟨(R u71 Z727 71),(R u96 Z1626 96),(R (R Z2801 u114 114) u120 120),Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3977,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u29 Z1006 29),(R u70 Z1951 70),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z373 1),(R Z4102 u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u29 Z1229 29) 57),(R Z2297 u46 46),Z3434⟩,⟨Z575,(R u29 Z1430 29),(R u115 Z2623 115),Z3665⟩,⟨(R u1 Z802 1),(R u65 Z1670 65),Z2847,Z3879⟩⟩,⟨⟨⟨Z164,(R Z4001 u114 114),Z164,Z164⟩,(R u6 Z1069 6),(R u71 Z2004 71),Z3257⟩,⟨⟨Z431,Z4138,Z431,Z431⟩,(R Z1294 u58 58),Z2372,Z3489⟩,⟨Z633,(R u29 Z1491 29),Z2713,Z3737⟩,⟨Z849,Z1716,(R u57 Z2921 57),Z3905⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4025 u114 114),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z2117,Z3323⟩,⟨Z469,(R Z1346 u28 28),(R u107 Z2420 107),Z3546⟩,⟨(R u70 Z677 70),(R u29 Z1550 29),(R u56 Z2756 56),Z3803⟩,⟨Z900,(R (R Z1824 u44 44) u52 52),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z977 u28 28) u52 52),Z1905,Z3158⟩,⟨⟨(R u71 Z313 71),Z4058,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u56 Z1170 56),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3384⟩,⟨Z538,Z1410,(R u121 (R u115 Z2525 115) 121),Z3642⟩,⟨Z735,(R u96 Z1635 96),(R u56 Z2808 56),Z3861⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,(R u29 Z1022 29),(R u7 Z1968 7),Z3228⟩,⟨⟨(R u65 Z396 65),(R Z4110 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1246 121),Z2304,Z3443⟩,⟨Z579,(R u29 Z1439 29),(R u115 Z2630 115),Z3684⟩,⟨Z814,(R u65 Z1685 65),(R u56 Z2862 56),Z3883⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4009,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1077 6),(R u56 Z2017 56),(R Z3262 u123 123)⟩,⟨⟨Z440,(R Z4151 u114 114),Z440,Z440⟩,Z1303,(R Z2378 u112 112),Z3505⟩,⟨(R u6 Z644 6),(R u96 Z1519 96),Z2729,Z3760⟩,⟨Z860,(R (R Z1743 u100 100) u114 114),(R u57 Z2925 57),Z3909⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4031,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1124 7),(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨Z477,Z1360,(R u107 Z2425 107),Z3566⟩,⟨(R u7 Z694 7),(R u96 Z1566 96),Z2760,Z3823⟩,⟨Z926,Z1858,Z3095,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3965 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u6 Z1921 6),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4065 u100 100),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1194 96),(R u107 Z2252 107),Z3390⟩,⟨(R (R Z553 u28 28) u44 44),(R u96 Z1414 96),(R u121 Z2532 121),Z3652⟩,⟨(R Z760 u32 32),(R u96 Z1639 96),(R u56 Z2815 56),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,(R u7 Z1977 7),(R Z3233 u64 64)⟩,⟨⟨(R u65 Z408 65),(R Z4116 u114 114),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1258 121),(R Z2326 u125 125),Z3456⟩,⟨(R u29 Z596 29),(R u29 Z1451 29),(R (R u115 Z2642 115) u123 123),Z3707⟩,⟨(R u65 Z828 65),Z1696,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3897⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4013,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u56 (R u48 Z2025 48) 56),(R u96 Z3297 96)⟩,⟨⟨Z451,Z4161,Z451,Z451⟩,(R Z1317 u122 122),(R u48 Z2384 48),Z3512⟩,⟨(R u70 Z661 70),Z1525,(R Z2747 u125 125),Z3767⟩,⟨Z873,(R (R Z1772 u43 43) u51 51),(R (R u57 Z2929 57) u58 58),Z3917⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4037,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1130 7),Z2156,Z3339⟩,⟨Z503,(R Z1371 u123 123),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3572⟩,⟨(R u7 Z701 7),Z1578,(R u56 Z2766 56),Z3828⟩,⟨(R u115 Z933 115),(R Z1874 u5 5),(R (R Z3101 u122 122) u123 123),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3946,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,Z1889,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u71 Z302 71),Z4046,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1150 71),(R (R Z2167 u105 105) u122 122),Z3372⟩,⟨(R u107 Z513 107),Z1403,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3593⟩,⟨(R u71 Z721 71),(R u96 Z1620 96),Z2787,Z3835⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3974,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1002,(R u70 Z1941 70),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4074,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u29 Z1223 29) 57),Z2276,Z3425⟩,⟨Z564,(R u96 Z1419 96),(R (R Z2565 u52 52) u58 58),Z3660⟩,⟨Z792,(R u1 Z1650 1),(R u115 Z2844 115),Z3876⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,(R u6 Z1063 6),(R u71 Z2000 71),Z3245⟩,⟨⟨Z425,(R Z4133 u114 114),Z425,Z425⟩,(R (R Z1291 u28 28) u58 58),Z2362,Z3477⟩,⟨(R (R Z627 u69 69) u93 93),(R u29 Z1487 29),(R (R (R Z2699 u100 100) u114 114) u120 120),Z3715⟩,⟨Z840,Z1707,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3902⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4020 u100 100),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),(R u57 Z2081 57),Z3319⟩,⟨Z463,Z1322,Z2396,Z3524⟩,⟨(R u70 Z673 70),(R u29 Z1546 29),Z2753,Z3782⟩,⟨(R Z896 u114 114),(R (R Z1820 u44 44) u52 52),(R u57 Z3012 57),(R Z3926 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z973 u28 28) u52 52),(R Z1900 u69 69),(R u57 Z3122 57)⟩,⟨⟨(R u71 Z310 71),Z4052,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),(R u107 Z2205 107),Z3378⟩,⟨Z527,(R u96 Z1407 96),(R u57 Z2497 57),Z3632⟩,⟨(R u71 Z729 71),(R u96 Z1628 96),(R (R Z2802 u114 114) u120 120),Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3978,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u29 Z1009 29),Z1952,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z377 1),(R Z4104 u100 100),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1231 57),(R Z2299 u46 46),Z3437⟩,⟨Z576,(R u29 Z1431 29),(R u115 Z2624 115),Z3666⟩,⟨(R u1 Z804 1),(R u65 Z1673 65),(R u115 Z2849 115),Z3880⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4002 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1071 6),Z2011,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z433,Z4139,Z433,Z433⟩,(R (R Z1295 u28 28) u58 58),Z2374,Z3498⟩,⟨(R u6 Z635 6),Z1499,Z2721,Z3756⟩,⟨Z854,Z1718,(R u57 Z2922 57),Z3906⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4027,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),Z2126,Z3325⟩,⟨Z472,Z1348,(R u107 Z2421 107),Z3550⟩,⟨(R u70 Z679 70),Z1552,(R u56 Z2757 56),Z3805⟩,⟨Z903,(R (R Z1825 u44 44) u52 52),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z978,(R u6 Z1909 6),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4060,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u56 Z1176 56),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3385⟩,⟨(R (R Z550 u28 28) u44 44),Z1411,(R u121 (R u115 Z2528 115) 121),Z3644⟩,⟨Z739,(R u96 Z1636 96),(R u56 Z2809 56),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1027 u5 5),(R u7 Z1971 7),Z3230⟩,⟨⟨(R u65 Z399 65),(R Z4111 u100 100),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1251 121),(R (R Z2323 u105 105) u125 125),Z3445⟩,⟨Z580,(R u29 Z1440 29),(R u115 Z2636 115),Z3697⟩,⟨(R u65 Z821 65),(R Z1687 u105 105),(R u56 Z2863 56),Z3884⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4010,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1079,(R u56 (R u48 Z2019 48) 56),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z443,(R Z4152 u114 114),Z443,Z443⟩,Z1309,(R Z2379 u112 112),Z3508⟩,⟨(R u6 Z647 6),(R u96 Z1520 96),Z2736,Z3761⟩,⟨Z863,(R Z1744 u114 114),(R u57 Z2926 57),Z3910⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4032,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),(R (R Z2142 u46 46) u58 58),Z3333⟩,⟨Z480,Z1362,(R u107 Z2427 107),Z3568⟩,⟨(R u7 Z695 7),(R u96 Z1567 96),Z2761,Z3825⟩,⟨(R u115 Z928 115),Z1860,Z3096,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3966 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z990,(R u6 Z1924 6),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4066,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1200 96),(R u107 Z2253 107),Z3412⟩,⟨Z554,Z1415,Z2551,Z3653⟩,⟨(R u96 Z768 96),Z1640,Z2820,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1051 u69 69) u93 93),(R u7 Z1978 7),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z411 65),Z4118,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1263 u93 93),(R (R Z2327 u105 105) u125 125),Z3458⟩,⟨(R u29 Z599 29),(R u29 Z1453 29),(R (R u115 Z2644 115) u123 123),Z3708⟩,⟨(R u65 Z830 65),Z1698,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3898⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4014,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),(R u56 (R u48 Z2028 48) 56),(R u96 Z3303 96)⟩,⟨⟨Z453,Z4165,Z453,Z453⟩,(R Z1318 u122 122),(R u48 Z2385 48),Z3514⟩,⟨(R u70 Z664 70),Z1526,(R Z2748 u125 125),Z3775⟩,⟨Z876,(R u107 Z1783 107),(R u121 Z2943 121),Z3918⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4039,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1142 71),Z2158,Z3341⟩,⟨(R u107 Z504 107),(R Z1372 u123 123),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3574⟩,⟨(R u7 Z704 7),Z1579,(R u56 Z2767 56),Z3829⟩,⟨(R u115 Z937 115),(R Z1875 u5 5),(R (R Z3102 u122 122) u123 123),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3947,(R u1 Z16 1),(R u1 Z16 1)⟩,Z952,Z1890,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z303 71),Z4047,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1152 71),(R (R Z2168 u105 105) u122 122),Z3373⟩,⟨(R u107 Z516 107),Z1404,Z2488,Z3596⟩,⟨(R u71 Z723 71),(R u96 Z1622 96),Z2788,Z3837⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3975,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1003,(R u70 Z1949 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z368,Z4075,Z368,Z368⟩,(R u57 Z1225 57),Z2287,Z3427⟩,⟨Z566,(R u96 Z1420 96),(R Z2566 u58 58),Z3661⟩,⟨(R u1 Z795 1),(R u1 Z1655 1),(R u115 Z2845 115),Z3877⟩⟩,⟨⟨⟨Z162,Z3997,Z162,Z162⟩,(R u6 Z1065 6),(R u71 Z2002 71),Z3246⟩,⟨⟨Z427,Z4135,Z427,Z427⟩,(R (R Z1292 u28 28) u58 58),Z2363,Z3483⟩,⟨(R (R Z630 u69 69) u93 93),(R u29 Z1488 29),Z2700,Z3733⟩,⟨Z845,Z1710,(R u57 Z2919 57),Z3903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4021,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,(R u57 Z2083 57),Z3320⟩,⟨Z466,(R Z1344 u28 28),Z2398,Z3531⟩,⟨(R u70 Z674 70),(R u29 Z1547 29),(R u56 Z2754 56),Z3783⟩,⟨Z898,(R Z1821 u44 44),Z3052,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3955 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u28 28) u52 52),(R Z1901 u69 69),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u71 Z311 71),Z4054,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R u107 Z2214 107),Z3380⟩,⟨Z528,(R u96 Z1408 96),(R u57 Z2505 57),Z3635⟩,⟨(R u71 Z730 71),(R u96 Z1633 96),(R (R Z2805 u114 114) u120 120),Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3979,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u29 Z1013 29),(R u7 Z1962 7),Z3211⟩,⟨⟨(R u1 Z379 1),(R (R Z4106 u100 100) u114 114),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u29 Z1234 29) 57),(R Z2300 u46 46),Z3439⟩,⟨Z577,(R u29 Z1434 29),(R u115 Z2626 115),Z3670⟩,⟨(R u1 Z808 1),(R u65 Z1676 65),(R u115 Z2850 115),Z3881⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4005,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1073 6),(R u48 Z2013 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z434,(R Z4148 u114 114),Z434,Z434⟩,Z1298,(R Z2376 u112 112),Z3500⟩,⟨(R u6 Z638 6),Z1500,Z2722,Z3758⟩,⟨Z856,Z1724,(R u57 Z2923 57),Z3907⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4029,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3327⟩,⟨Z473,Z1353,Z2422,Z3563⟩,⟨Z682,Z1553,Z2758,Z3806⟩,⟨(R Z921 u51 51),Z1852,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R u6 Z1912 6),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z315,Z4061,Z315,Z315⟩,(R Z1184 u32 32),(R (R u107 Z2221 107) u123 123),Z3386⟩,⟨(R (R Z551 u28 28) u44 44),(R u96 Z1412 96),(R u121 (R u115 Z2529 115) 121),Z3645⟩,⟨(R u48 Z746 48),(R u96 Z1637 96),(R u56 Z2810 56),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1034,(R u7 Z1973 7),Z3231⟩,⟨⟨(R u65 Z402 65),(R Z4112 u100 100),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1252 121),(R Z2324 u105 105),Z3446⟩,⟨Z584,(R u29 Z1445 29),(R u115 Z2639 115),Z3699⟩,⟨(R u65 Z824 65),Z1693,(R u56 Z2869 56),Z3885⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4011,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1089 70),(R u48 Z2022 48),Z3291⟩,⟨⟨Z446,Z4159,Z446,Z446⟩,Z1312,(R Z2381 u112 112),Z3509⟩,⟨(R u6 Z650 6),(R u96 Z1522 96),Z2738,Z3762⟩,⟨Z866,(R (R Z1745 u100 100) u114 114),(R u57 Z2927 57),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4033,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3335⟩,⟨(R Z496 u43 43),Z1365,(R Z2432 u112 112),Z3569⟩,⟨(R u7 Z697 7),(R u96 Z1569 96),(R u56 Z2764 56),Z3826⟩,⟨Z929,Z1866,(R (R Z3099 u122 122) u123 123),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3969,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,(R Z1926 u46 46),Z3198⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4068,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1212 u120 120),(R u107 Z2259 107),Z3415⟩,⟨Z556,Z1416,Z2560,Z3654⟩,⟨(R u96 Z771 96),(R u1 Z1644 1),Z2821,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3991 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1054 u69 69) u93 93),Z1979,(R Z3235 u64 64)⟩,⟨⟨(R Z417 u105 105),Z4120,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1269,(R (R Z2328 u105 105) u125 125),Z3469⟩,⟨(R Z602 u5 5),(R u29 Z1454 29),(R (R u115 Z2645 115) u123 123),Z3710⟩,⟨(R u65 Z832 65),Z1701,(R u56 (R Z2882 u52 52) 56),Z3899⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4015,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1099 70),(R u57 Z2070 57),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z457,Z4166,Z457,Z457⟩,(R Z1319 u122 122),(R u48 Z2386 48),Z3515⟩,⟨(R u70 Z667 70),(R Z1532 u93 93),(R Z2750 u125 125),Z3776⟩,⟨Z882,(R u115 Z1784 115),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3921⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4041 u114 114),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),Z2161,Z3351⟩,⟨Z506,(R Z1373 u123 123),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3575⟩,⟨(R u7 Z706 7),(R Z1586 u93 93),(R u56 Z2768 56),Z3830⟩,⟨(R u115 Z939 115),Z1880,(R u57 Z3106 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3948,(R u1 Z17 1),(R u1 Z17 1)⟩,Z963,Z1892,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z308 71),Z4048,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),(R u107 Z2201 107),Z3375⟩,⟨(R u107 Z519 107),Z1405,(R u57 Z2493 57),Z3613⟩,⟨(R u71 Z726 71),(R u96 Z1623 96),(R (R Z2800 u114 114) u120 120),Z3839⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3976,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,(R u70 Z1950 70),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4076,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),Z2289,Z3433⟩,⟨Z574,Z1421,(R (R Z2567 u52 52) u58 58),Z3663⟩,⟨(R u1 Z798 1),(R u1 Z1659 1),Z2846,Z3878⟩⟩,⟨⟨⟨Z163,Z3998,Z163,Z163⟩,(R u6 Z1067 6),(R u71 Z2003 71),Z3247⟩,⟨⟨Z428,Z4137,Z428,Z428⟩,(R (R Z1293 u28 28) u58 58),Z2365,Z3488⟩,⟨(R (R Z632 u69 69) u93 93),(R u29 Z1490 29),Z2712,Z3735⟩,⟨Z847,Z1715,(R u57 Z2920 57),Z3904⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4023,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1113 7),(R Z2086 u43 43),Z3321⟩,⟨Z468,(R Z1345 u28 28),(R u107 Z2419 107),Z3545⟩,⟨(R u70 Z676 70),(R u29 Z1549 29),(R u56 Z2755 56),Z3801⟩,⟨Z899,(R (R Z1823 u44 44) u52 52),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3956 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z976 u28 28) u52 52),(R Z1902 u69 69),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u71 Z312 71),(R Z4056 u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3382⟩,⟨Z532,Z1409,(R Z2511 u51 51),Z3641⟩,⟨(R u71 Z732 71),(R u96 Z1634 96),Z2806,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3980,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u29 Z1019 29),(R u7 Z1967 7),Z3227⟩,⟨⟨(R u1 Z383 1),(R Z4108 u100 100),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u29 Z1235 29) 57),(R Z2301 u46 46),Z3441⟩,⟨Z578,(R u29 Z1437 29),(R u115 Z2627 115),Z3675⟩,⟨(R u1 Z811 1),(R u65 Z1679 65),(R Z2856 u120 120),Z3882⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4006,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1074 6),(R u48 Z2016 48),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z437,(R Z4150 u114 114),Z437,Z437⟩,Z1301,(R Z2377 u112 112),Z3501⟩,⟨(R u6 Z641 6),(R u96 Z1518 96),Z2727,Z3759⟩,⟨Z858,(R (R Z1742 u100 100) u114 114),(R u57 Z2924 57),Z3908⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4030,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3328⟩,⟨Z474,Z1356,Z2424,Z3564⟩,⟨(R u7 Z691 7),(R u96 Z1565 96),Z2759,Z3818⟩,⟨(R Z924 u51 51),Z1855,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,Z984,(R u6 Z1918 6),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4062,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1191 96),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3388⟩,⟨(R (R Z552 u28 28) u44 44),(R u96 Z1413 96),(R u121 Z2531 121),Z3651⟩,⟨(R u48 Z752 48),(R u96 Z1638 96),(R u56 Z2814 56),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R u7 Z1974 7),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z405 65),Z4114,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1257 121),(R (R Z2325 u105 105) u125 125),Z3454⟩,⟨(R u29 Z590 29),(R u29 Z1450 29),(R (R u115 Z2641 115) u123 123),Z3701⟩,⟨(R u65 Z826 65),Z1695,(R u56 Z2875 56),Z3896⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4012,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),(R u56 Z2023 56),(R u96 Z3294 96)⟩,⟨⟨Z450,Z4160,Z450,Z450⟩,Z1316,Z2382,Z3510⟩,⟨(R Z656 u46 46),(R u96 Z1523 96),Z2742,Z3763⟩,⟨Z868,Z1746,(R u57 Z2928 57),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4036 u100 100),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1129 7),Z2154,Z3337⟩,⟨(R Z500 u43 43),(R Z1370 u123 123),(R u48 Z2444 48),Z3570⟩,⟨(R u7 Z700 7),(R u96 Z1570 96),(R u56 Z2765 56),Z3827⟩,⟨(R u115 Z931 115),Z1869,(R (R Z3100 u122 122) u123 123),Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z3970,Z35,Z35⟩,Z998,(R u70 Z1938 70),Z3200⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4070 u114 114),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1216,Z2265,Z3417⟩,⟨Z557,Z1417,(R (R Z2562 u52 52) u58 58),Z3656⟩,⟨(R u96 Z777 96),(R u1 Z1647 1),(R Z2832 u51 51),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3992 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1056 u69 69) u93 93),(R u71 Z1997 71),(R Z3236 u64 64)⟩,⟨⟨Z421,Z4121,Z421,Z421⟩,Z1277,Z2360,Z3470⟩,⟨Z613,Z1481,(R (R u115 Z2646 115) u123 123),Z3712⟩,⟨(R u65 Z835 65),Z1704,(R (R u56 Z2883 56) u64 64),Z3900⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4016,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1100 70),(R u57 Z2072 57),Z3317⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R Z1320 u122 122),(R u48 Z2390 48),Z3519⟩,⟨(R u70 Z668 70),Z1534,(R Z2751 u125 125),Z3778⟩,⟨(R Z894 u114 114),(R u115 (R u107 Z1786 107) 115),(R u57 Z3000 57),Z3922⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4043,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R (R Z2164 u105 105) u122 122),Z3352⟩,⟨(R u107 Z507 107),(R Z1374 u123 123),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3589⟩,⟨(R u71 Z717 71),(R u96 Z1614 96),Z2770,Z3832⟩,⟨(R u115 Z942 115),Z1883,(R u57 Z3110 57),Z3944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475463 ok2475463)
