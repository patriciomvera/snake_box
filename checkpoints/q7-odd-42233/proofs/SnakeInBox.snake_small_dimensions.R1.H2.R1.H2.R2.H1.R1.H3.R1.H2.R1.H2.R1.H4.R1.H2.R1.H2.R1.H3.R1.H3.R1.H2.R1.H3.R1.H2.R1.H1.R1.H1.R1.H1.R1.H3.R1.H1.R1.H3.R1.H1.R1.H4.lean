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
private def s2474097 : Store4 := (node (node (node (node (node (lf 155655) (lf 104465954168998) (lf 8389615723) (lf 98966247473176)) (node (lf 1450129) (lf 1153025970829394080) (lf 3162391) (lf 1450129)) (node (lf 237589) (lf 1744981) (lf 3318163) (lf 237589)) (node (lf 8560118009301034123400) (lf 1630375) (lf 14227767301) (lf 8560118009301034123400))) (node (node (lf 1351813) (lf 16711622837) (lf 2089087) (lf 136350717116456)) (node (lf 46732801155093) (lf 13691822212) (lf 3227941) (lf 46732801155093)) (node (lf 14966595743) (lf 16711885013) (lf 3408241) (lf 14966595743)) (node (lf 15906349229) (lf 68726792478797) (lf 10201653272) (lf 15906349229))) (node (node (lf 368669) (lf 8389107765) (lf 17249067261) (lf 12214681654)) (node (lf 10256524826167014998022) (lf 58829979639883) (lf 3424565) (lf 10256524826167014998022)) (node (lf 2886000675) (lf 8389353501) (lf 3187075) (lf 2886000675)) (node (lf 3288719401) (lf 8523735087) (lf 1106026) (lf 3288719401))) (node (node (lf 9961593105864873607174) (lf 12819292335) (lf 3383707) (lf 139652204838996)) (node (lf 6789122479188201341064) (lf 100949364644900102929465414) (lf 3342663) (lf 6789122479188201341064)) (node (lf 30239724216359) (lf 17114587295) (lf 1105925) (lf 30239724216359)) (node (lf 1387137825643986964) (lf 679987) (lf 1187912) (lf 1387137825643986964)))) (node (node (node (lf 548899) (lf 104465886920854) (lf 1040507) (lf 10201366552)) (node (lf 5570207763) (lf 5033730115) (lf 3408153) (lf 5570207763)) (node (lf 10805813397) (lf 1531270608053633044) (lf 3514795) (lf 10805813397)) (node (lf 3288703019) (lf 16644907176) (lf 819205) (lf 3288703019))) (node (node (lf 319495) (lf 16711622825) (lf 14093884496544902529118) (lf 12080185396)) (node (lf 117108257235091) (lf 1468216364241534982) (lf 3424553) (lf 117108257235091)) (node (lf 12819095703) (lf 136354006204568) (lf 3539313) (lf 12819095703)) (node (lf 7449485359) (lf 8389501005) (lf 12080701492) (lf 7449485359))) (node (node (lf 1679505) (lf 12685058221) (lf 3187075) (lf 14227767368)) (node (lf 12282175639) (lf 5167996997) (lf 3359031) (lf 12282175639)) (node (lf 55528894275619) (lf 1024077) (lf 3416479) (lf 55528894275619)) (node (lf 797232803100295312) (lf 17114718383) (lf 16912539772) (lf 797232803100295312))) (node (node (lf 1433735) (lf 17114325151) (lf 3260685) (lf 138553095848026)) (node (lf 7969822190145161576584) (lf 5436465225) (lf 3457353) (lf 7969822190145161576584)) (node (lf 12282355879) (lf 6376005665) (lf 1089553) (lf 12282355879)) (node (lf 103366442524836) (lf 8523800631) (lf 14630920282) (lf 103366442524836)))) (node (node (node (lf 9798992004) (lf 136901614297269) (lf 2072701) (lf 139648178307096)) (node (lf 10134659219) (lf 46734143692867) (lf 3162395) (lf 10134659219)) (node (lf 2214846491) (lf 118761551593620) (lf 3457381) (lf 2214846491)) (node (lf 3288703013) (lf 13355992209000642732074) (lf 16643981317) (lf 3288703013))) (node (node (lf 1368199) (lf 11585104751533025017898) (lf 115457101795695841518534718) (lf 12080463924)) (node (lf 117110136348821) (lf 12101424440460528091144) (lf 3195179) (lf 117110136348821)) (node (lf 2214846489) (lf 14899962058) (lf 3252619) (lf 2214846489)) (node (lf 7449468967) (lf 16913375436) (lf 1105992) (lf 7449468967))) (node (node (lf 1679533) (lf 16980091037) (lf 3260675) (lf 16643981384)) (node (lf 6715326495144419672198) (lf 13758980293) (lf 3391803) (lf 6715326495144419672198)) (node (lf 55528894341157) (lf 8523604059) (lf 3539325) (lf 55528894341157)) (node (lf 3557187603) (lf 1657385143260282928) (lf 10201735192) (lf 3557187603))) (node (node (lf 927837191354318982) (lf 17248542909) (lf 3211535) (lf 16912449636)) (node (lf 10404368998033204142098) (lf 663629) (lf 3162451) (lf 10404368998033204142098)) (node (lf 26940786647049) (lf 195720318328900) (lf 11274616837) (lf 26940786647049)) (node (lf 1499191) (lf 25233924214) (lf 1187946) (lf 1499191)))) (node (node (node (lf 303109) (lf 136901614297257) (lf 140754468831420) (lf 116559507521576)) (node (lf 1220629) (lf 55530505183301) (lf 3178785) (lf 1220629)) (node (lf 4228112411) (lf 14899937478) (lf 3441003) (lf 4228112411)) (node (lf 11879686309) (lf 7315742765) (lf 17046683653) (lf 11879686309))) (node (node (lf 756683911430455428) (lf 11585104751532353863706) (lf 140754603065534) (lf 12214403126)) (node (lf 7822230220957885309060) (lf 1663051) (lf 3211569) (lf 7822230220957885309060)) (node (lf 10805813401) (lf 745549) (lf 3449251) (lf 10805813401)) (node (lf 12819226791) (lf 8523735147) (lf 14630838362) (lf 12819226791))) (node (node (lf 647185) (lf 8523341879) (lf 3449251) (lf 14227898452)) (node (lf 1261021641035644936) (lf 7449747535) (lf 3547567) (lf 1261021641035644936)) (node (lf 94569275629700) (lf 17114587355) (lf 3441023) (lf 94569275629700)) (node (lf 29140480991253) (lf 974931) (lf 12080783412) (lf 29140480991253))) (node (node (lf 401425) (lf 17248526513) (lf 3326223) (lf 17046683754)) (node (lf 237595) (lf 5704933395) (lf 3473749) (lf 237595)) (node (lf 1333091880732491784) (lf 1603340847750348836) (lf 12214255621) (lf 1333091880732491784)) (node (lf 93696104730988573316399126) (lf 140754200363192) (lf 16912621692) (lf 93696104730988573316399126))))) (node (node (node (node (lf 286727) (lf 104465954168982) (lf 1024123) (lf 100065759117336)) (node (lf 1204243) (lf 1153025970560958624) (lf 3211543) (lf 1204243)) (node (lf 499741) (lf 5704933445) (lf 3408225) (lf 499741)) (node (lf 8560118009301034107016) (lf 16040648871) (lf 14228168788) (lf 8560118009301034107016))) (node (node (lf 1613957) (lf 136901614280873) (lf 69826975227999) (lf 138549740404776)) (node (lf 46732801187861) (lf 14228693124) (lf 3309861) (lf 46732801187861)) (node (lf 10671579287) (lf 14564368537) (lf 3441009) (lf 10671579287)) (node (lf 1433647) (lf 68726792478765) (lf 11274616839) (lf 1433647))) (node (node (lf 9887797121271134814212) (lf 8389107757) (lf 17249067257) (lf 136351656640566)) (node (lf 10256632915856606773254) (lf 12175256455500821782594) (lf 3473717) (lf 10256632915856606773254)) (node (lf 1351717) (lf 696397) (lf 3219847) (lf 1351717)) (node (lf 3288703017) (lf 69826438324303) (lf 16643981319) (lf 3288703017))) (node (node (lf 1302673) (lf 12819292319) (lf 3178765) (lf 14630551642)) (node (lf 7969714099905612644488) (lf 14966972619) (lf 3375433) (lf 7969714099905612644488)) (node (lf 10846892702916925472774) (lf 1144036915530023070) (lf 1089543) (lf 10846892702916925472774)) (node (lf 11363464594523139899412) (lf 1666398940255895602) (lf 14227767313) (lf 11363464594523139899412)))) (node (node (node (lf 9518817198302440767492) (lf 12416639157) (lf 8255266907) (lf 10201415704)) (node (lf 1812127763) (lf 5570601027) (lf 3424537) (lf 1812127763)) (node (lf 12684894365) (lf 119311307415701) (lf 3375461) (lf 12684894365)) (node (lf 3020251173) (lf 61030211084331) (lf 1089636) (lf 3020251173))) (node (node (lf 581639) (lf 16711622809) (lf 14093884496544902529086) (lf 116560312827956)) (node (lf 117110136283283) (lf 1695943) (lf 3457321) (lf 117110136283283)) (node (lf 14966579351) (lf 1794139) (lf 3359091) (lf 14966579351)) (node (lf 3154468903) (lf 8389500973) (lf 12214255623) (lf 3154468903))) (node (node (lf 1679493) (lf 12685058205) (lf 3195139) (lf 14630469704)) (node (lf 10671546515) (lf 630853) (lf 3408183) (lf 10671546515)) (node (lf 29140078370853) (lf 1024029) (lf 3441021) (lf 29140078370853)) (node (lf 3691421747) (lf 202317522370640) (lf 17046683655) (lf 3691421747))) (node (node (lf 1695879) (lf 140200551833775) (lf 3293453) (lf 139652607492186)) (node (lf 1269787) (lf 5436465225) (lf 3490121) (lf 1269787)) (node (lf 1384489) (lf 663585) (lf 1187973) (lf 1384489)) (node (lf 103366442524820) (lf 2039929) (lf 819217) (lf 103366442524820)))) (node (node (node (lf 1089541) (lf 12416639145) (lf 8389500989) (lf 98967321215016)) (node (lf 10403094675) (lf 55530236715075) (lf 3195163) (lf 10403094675)) (node (lf 2214846487) (lf 14295793812) (lf 3506533) (lf 2214846487)) (node (lf 4094042157) (lf 1941613) (lf 16644087928) (lf 4094042157))) (node (node (lf 1630343) (lf 11585104751533025017882) (lf 141304358887615) (lf 136351522422836)) (node (lf 6641530511650192507012) (lf 1477220814650114056) (lf 3244331) (lf 6641530511650192507012)) (node (lf 2214830105) (lf 14899962010) (lf 3375481) (lf 2214830105)) (node (lf 7449600047) (lf 16913375404) (lf 14227767303) (lf 7449600047))) (node (node (lf 918828892453732484) (lf 1564735) (lf 3293443) (lf 16912449608)) (node (lf 1253401) (lf 15906480331) (lf 3440955) (lf 1253401)) (node (lf 88253503491431971867082756) (lf 8523604047) (lf 3359103) (lf 88253503491431971867082756)) (node (lf 450611) (lf 202317522141232) (lf 11274616849) (lf 450611))) (node (node (lf 1187857) (lf 17248542897) (lf 3244303) (lf 17046683748)) (node (lf 120407194820755) (lf 663625) (lf 3195219) (lf 120407194820755)) (node (lf 1333091880732508196) (lf 195720318328868) (lf 11275378728) (lf 1333091880732508196)) (node (lf 11437512784544503578662) (lf 25233924214) (lf 16643981329) (lf 11437512784544503578662)))) (node (node (node (lf 565253) (lf 136901614297241) (lf 17181941948) (lf 119858042454056)) (node (lf 29138736029715) (lf 55531042054213) (lf 3211553) (lf 29138736029715)) (node (lf 6375596055) (lf 14899937430) (lf 3457387) (lf 6375596055)) (node (lf 15906250925) (lf 68726792478821) (lf 17046741118) (lf 15906250925))) (node (node (lf 237585) (lf 1548349) (lf 140754602934462) (lf 116560447045686)) (node (lf 1237015) (lf 58829040083011) (lf 3309873) (lf 1237015)) (node (lf 725166411895472272) (lf 1024091) (lf 3473785) (lf 725166411895472272)) (node (lf 16040452263) (lf 7449960527) (lf 819207) (lf 16040452263))) (node (node (lf 385031) (lf 8523341871) (lf 3482023) (lf 14227947604)) (node (lf 1261025489527685128) (lf 6375989323) (lf 3227973) (lf 1261025489527685128)) (node (lf 98967590576260) (lf 14967070879) (lf 3473791) (lf 98967590576260)) (node (lf 33538661720085) (lf 974899) (lf 12214255633) (lf 33538661720085))) (node (node (lf 663569) (lf 855787295642878112) (lf 3195157) (lf 138555109113976)) (node (lf 4093911069) (lf 6107586627) (lf 3490133) (lf 4093911069)) (node (lf 128104984289445) (lf 1908935) (lf 12214902838) (lf 128104984289445)) (node (lf 105015777091751) (lf 140754200232120) (lf 17046683665) (lf 105015777091751))))) (node (node (node (node (lf 548871) (lf 101167352037526) (lf 8523833451) (lf 116558433779736)) (node (lf 1543675923) (lf 1153024871049330848) (lf 3227927) (lf 1543675923)) (node (lf 10537361557) (lf 5704933397) (lf 3440993) (lf 10537361557)) (node (lf 3020251171) (lf 130857454583974) (lf 14630469637) (lf 3020251171))) (node (node (lf 73735) (lf 136901614280857) (lf 69826975227967) (lf 139649252048936)) (node (lf 83418980732527781374738436) (lf 1630279) (lf 3162407) (lf 83418980732527781374738436)) (node (lf 12819095707) (lf 16711884953) (lf 3457393) (lf 12819095707)) (node (lf 3288719399) (lf 8389501029) (lf 11275395112) (lf 3288719399))) (node (node (lf 1286289) (lf 68723570810925) (lf 17249050873) (lf 138550679928886)) (node (lf 10268893331) (lf 13826097355) (lf 3506485) (lf 10268893331)) (node (lf 29139809902627) (lf 1024085) (lf 3375485) (lf 29139809902627)) (node (lf 11215841098488869093392) (lf 69826438324271) (lf 16644104312) (lf 11215841098488869093392))) (node (node (lf 1695889) (lf 17114325175) (lf 3195149) (lf 14630600794)) (node (lf 7969822190145161576596) (lf 14966972615) (lf 3408201) (lf 7969822190145161576596)) (node (lf 11745435815) (lf 778321) (lf 1106053) (lf 11745435815)) (node (lf 1387141674136010772) (lf 8523817079) (lf 14228267092) (lf 1387141674136010772)))) (node (node (node (lf 1204357) (lf 101717107974313) (lf 1007723) (lf 136349643374616)) (node (lf 5570224147) (lf 5570617411) (lf 3473689) (lf 5570224147)) (node (lf 12684861589) (lf 14497259716) (lf 3391845) (lf 12684861589)) (node (lf 4094009387) (lf 59930564976683) (lf 868357) (lf 4094009387))) (node (node (lf 1122439) (lf 136901614182553) (lf 14093884496544902398014) (lf 119858847760436)) (node (lf 117108525703317) (lf 1477224663142154308) (lf 3522857) (lf 117108525703317)) (node (lf 14966841503) (lf 6376087635) (lf 3391859) (lf 14966841503)) (node (lf 4228243499) (lf 68726792429645) (lf 12214919222) (lf 4228243499))) (node (node (lf 1417373) (lf 16980091061) (lf 3219847) (lf 819272)) (node (lf 12282159251) (lf 7315497029) (lf 3424567) (lf 12282159251)) (node (lf 55528357437477) (lf 12839492371139302883356) (lf 3473789) (lf 55528357437477)) (node (lf 434227) (lf 202317522370608) (lf 17046757502) (lf 434227))) (node (node (lf 1695903) (lf 140200551833759) (lf 3326221) (lf 868452)) (node (lf 6107144219) (lf 663631) (lf 3195211) (lf 6107144219)) (node (lf 26940786663461) (lf 193520355377184) (lf 10200743941) (lf 26940786663461)) (node (lf 101167217803412) (lf 25233924214) (lf 1187940) (lf 101167217803412)))) (node (node (node (lf 73733) (lf 12416639129) (lf 1711436586065690684) (lf 100066832859176)) (node (lf 10403111059) (lf 55531042021443) (lf 3244315) (lf 10403111059)) (node (lf 4228128799) (lf 14967054535) (lf 3539301) (lf 4228128799)) (node (lf 7315267629) (lf 7315742821) (lf 16912449541) (lf 7315267629))) (node (node (lf 40134926082057) (lf 11585104751533024952346) (lf 141304358756543) (lf 138550545711156)) (node (lf 7822122132367603810436) (lf 1477224663142154248) (lf 3309867) (lf 7822122132367603810436)) (node (lf 10625473221738958618640) (lf 14698496154) (lf 3408249) (lf 10625473221738958618640)) (node (lf 11879702695) (lf 15906472108) (lf 14228185172) (lf 11879702695))) (node (node (lf 253969) (lf 4228309039) (lf 3350935) (lf 17046683720)) (node (lf 18143619768341) (lf 15906480325) (lf 3522875) (lf 18143619768341)) (node (lf 88255274378863047984037892) (lf 8523603999) (lf 3383707) (lf 88255274378863047984037892)) (node (lf 417811) (lf 202317387923504) (lf 11275477032) (lf 417811))) (node (node (lf 139273) (lf 17248542881) (lf 3260687) (lf 16643981418)) (node (lf 86871888846994) (lf 6107603027) (lf 3227987) (lf 86871888846994)) (node (lf 1333088032240467976) (lf 195719848296484) (lf 12080021509) (lf 1333088032240467976)) (node (lf 11437512784544503578646) (lf 3080313) (lf 16644186232) (lf 11437512784544503578646)))) (node (node (node (lf 1122437) (lf 12416622761) (lf 16980476092) (lf 11275108392)) (node (lf 46732801122323) (lf 55531042086981) (lf 3277089) (lf 46732801122323)) (node (lf 6375858207) (lf 14497136790) (lf 3285391) (lf 6375858207)) (node (lf 12684992677) (lf 59930565189709) (lf 1187847) (lf 12684992677))) (node (node (lf 368657) (lf 4094074925) (lf 140203706269886) (lf 119858981978166)) (node (lf 30238247673875) (lf 58829979623499) (lf 3375413) (lf 30238247673875)) (node (lf 2617548835) (lf 745501) (lf 3506553) (lf 2617548835)) (node (lf 16040583343) (lf 7449960495) (lf 1106020) (lf 16040583343))) (node (node (lf 647175) (lf 8523341855) (lf 3514795) (lf 136353669906516)) (node (lf 1261025489527668744) (lf 7449731143) (lf 3162439) (lf 1261025489527668744)) (node (lf 1368103) (lf 140202699612319) (lf 3506559) (lf 1368103)) (node (lf 1387141674136125476) (lf 1007699) (lf 12215001142) (lf 1387141674136125476))) (node (node (lf 1187977) (lf 1153025970829459632) (lf 3227925) (lf 139654620758136)) (node (lf 270365) (lf 6107586579) (lf 3178845) (lf 270365)) (node (lf 6789194545579406164104) (lf 1908903) (lf 589829) (lf 6789194545579406164104)) (node (lf 101717107859607) (lf 136904768684216) (lf 17046839422) (lf 101717107859607))))) (node (node (node (node (lf 286739) (lf 855785096552431766) (lf 8523833435) (lf 119856968712216)) (node (lf 1812111379) (lf 4765294659) (lf 3277079) (lf 1812111379)) (node (lf 12684861595) (lf 46734814781461) (lf 3490145) (lf 12684861595)) (node (lf 10994736874783114616866) (lf 16712016041) (lf 14630821978) (lf 10994736874783114616866))) (node (node (lf 188423) (lf 12416524441) (lf 69826438225983) (lf 100067638165556)) (node (lf 99516071190675) (lf 43435608825923) (lf 3408169) (lf 99516071190675)) (node (lf 14966579355) (lf 136903762026649) (lf 3482023) (lf 14966579355)) (node (lf 4228259887) (lf 7315693645) (lf 12080021511) (lf 4228259887))) (node (node (lf 1417361) (lf 68723570810909) (lf 3162371) (lf 139650191573046)) (node (lf 100615985504407) (lf 1679437) (lf 3522869) (lf 100615985504407)) (node (lf 55528088969251) (lf 696349) (lf 3391869) (lf 55528088969251)) (node (lf 11879702697) (lf 17114718415) (lf 16912449543) (lf 11879702697))) (node (node (lf 1302663) (lf 17114325167) (lf 3244301) (lf 136354072559706)) (node (lf 7969822186296669536392) (lf 16040714439) (lf 3424585) (lf 7969822186296669536392)) (node (lf 12282306727) (lf 778273) (lf 1187845) (lf 12282306727)) (node (lf 103915996881045) (lf 8121147447) (lf 14630469649) (lf 103915996881045)))) (node (node (node (lf 1204359) (lf 101717107974297) (lf 1007707) (lf 138548666662936)) (node (lf 5570256915) (lf 1613893) (lf 3490073) (lf 5570256915)) (node (lf 1302559) (lf 14497259668) (lf 3424613) (lf 1302559)) (node (lf 7315234859) (lf 13355992209000642732106) (lf 1089642) (lf 7315234859))) (node (node (lf 1237127) (lf 4228358187) (lf 14093884496544365527102) (lf 12080414772)) (node (lf 117110136316053) (lf 12101424440460528091144) (lf 3162411) (lf 117110136316053)) (node (lf 1318945) (lf 6107586587) (lf 3424627) (lf 1318945)) (node (lf 7449468971) (lf 68726792429613) (lf 589831) (lf 7449468971))) (node (node (lf 1679517) (lf 16980091053) (lf 3227907) (lf 868424)) (node (lf 12282224791) (lf 893005) (lf 3359035) (lf 12282224791)) (node (lf 55528894308389) (lf 1826911) (lf 3506557) (lf 55528894308389)) (node (lf 3557187619) (lf 1657385143260282928) (lf 10200743953) (lf 3557187619))) (node (node (lf 1695919) (lf 1144019320927797406) (lf 3162383) (lf 16643981412)) (node (lf 6107127827) (lf 5436448841) (lf 3457359) (lf 6107127827)) (node (lf 22542605918217) (lf 59930162274341) (lf 10201636888) (lf 22542605918217)) (node (lf 103366241058964) (lf 25233924214) (lf 868369) (lf 103366241058964)))) (node (node (node (lf 172037) (lf 16711622839) (lf 17181941996) (lf 11274879016)) (node (lf 84672462880915) (lf 46734412161093) (lf 3277083) (lf 84672462880915)) (node (lf 2080595991) (lf 14966907031) (lf 3391851) (lf 2080595991)) (node (lf 7315234853) (lf 8389501035) (lf 16912523388) (lf 7315234853))) (node (node (lf 684626317392527492) (lf 11585104750432842235930) (lf 140754603065566) (lf 139650057355316)) (node (lf 7822230220957683957892) (lf 1477224663142137864) (lf 3178801) (lf 7822230220957683957892)) (node (lf 10805829785) (lf 745557) (lf 3424633) (lf 10805829785)) (node (lf 12819243183) (lf 1957999) (lf 14630469639) (lf 12819243183))) (node (node (lf 385041) (lf 4228309023) (lf 3416479) (lf 119860995244116)) (node (lf 1261025489527685140) (lf 6376005711) (lf 3350935) (lf 1261025489527685140)) (node (lf 99517413531813) (lf 14967070927) (lf 3408255) (lf 99517413531813)) (node (lf 1482805) (lf 1007735) (lf 12080021521) (lf 1482805))) (node (node (lf 270353) (lf 17248526521) (lf 3293455) (lf 16912449642)) (node (lf 119857371906203) (lf 5704933443) (lf 3391829) (lf 119857371906203)) (node (lf 1333091880732508168) (lf 1603340847750348836) (lf 12080685108) (lf 1333091880732508168)) (node (lf 11437512780695877238806) (lf 140754200363224) (lf 16912449553) (lf 11437512780695877238806)))) (node (node (node (lf 1220741) (lf 12416622745) (lf 140754468831420) (lf 11275157544)) (node (lf 29139004497941) (lf 97926681115943859833552900) (lf 3178789) (lf 29139004497941)) (node (lf 10805829783) (lf 14899789974) (lf 3375473) (lf 10805829783)) (node (lf 15906218149) (lf 59930565189677) (lf 10200743943) (lf 15906218149))) (node (node (lf 630801) (lf 4094074909) (lf 141304359002361) (lf 12214632502)) (node (lf 30238650343447) (lf 58829174300739) (lf 3391797) (lf 30238650343447)) (node (lf 2885984291) (lf 8389353549) (lf 3539321) (lf 2885984291)) (node (lf 1450033) (lf 8523735119) (lf 868359) (lf 1450033))) (node (node (lf 385055) (lf 69823216672799) (lf 3547567) (lf 138552693194836)) (node (lf 101715094462613) (lf 7449862223) (lf 3227975) (lf 101715094462613)) (node (lf 30239321546787) (lf 17114587343) (lf 3539327) (lf 30239321546787)) (node (lf 1387141674136125460) (lf 1007667) (lf 589841) (lf 1387141674136125460))) (node (node (lf 1319057) (lf 1153025970829459616) (lf 3277077) (lf 139654889193596)) (node (lf 4093878293) (lf 12470404363979179180050) (lf 3342685) (lf 4093878293)) (node (lf 8560118005452542083208) (lf 15637995687) (lf 1089608) (lf 8560118005452542083208)) (node (lf 105015642742935) (lf 8523849851) (lf 92369177608216) (lf 105015642742935))))))
set_option maxRecDepth 524288 in
private def p2474097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae1ca85f088c7074c0fa407380e617d40a1808100fa1dac2ec814f08c617523b5c221064207a42f2824d0acd1a0e341850e8ecf0bcc1e5476185e60f52039c6e900e5054e14c837080e7054c2ea814f0bb21dac10f876b0ec2054c2ea8147029a053c2a3850d00e617943b38567868a17e2039c5d10baa17d42ec85e1006a17c42b3876d06160dbc14c829300e51db62f8876d0bf20e6c1b8828f06251db6189828f06e216761c9841c8acf08ec12685f9091f10041cd841488bb09340f740738b3a159c039831301320fd429e845d091e03743b681330d1d1db606c820b017a17723b5c1530baa053c2ec8547028617c43b385f908020e6c20a823b03d11da617b82f90d1d1d9e0a985d5029e17641268049008e1d961da841c8ec70e7414e83708ec314342f8844906dd1d7e04c81ec8d930c842f244c9887e105a24fc6c90915054e0a1808100fa054c2fa8463870e08a40c144498642178414d85e482a7054c2f8850d06df0e541b84153828617c4040807d02a617740b3821302f9054e1b7816b0a1a0f9c1f6853708b2148c0a985e105e611241ea444b8a86112a224c19107ce0fb429b84590a460dbc2ce80730eaa0bcc2f283cb06460eec1de85d1017e01842378449096e07120a9c3e707da14f422e848f0a6e1164291853308c21324286815303a607da0a9c36f02d616742b38073027a17843aa829905e617941ea83cb064606440d485d102c612942248463093e010c0a9809f0266035a349c69300c11d7604f81de8eb70e543aa4759869e0cca3abc46300851d2e0b3874a8eab0a6c1b8475384821052223c449088d1d4604780f08e9f1b641b9474d829e0782373c1670301094612886e68e97084c1004749886e10ec13481bc8e8f00d406e4745864219823a1c26508751d0612681ea897f0f941f6442f885e12fa39fc32306391c86390830886d30da42bc44e98a4e13a2397c6e508511c861fa84f70a690f7e2c882d90ada0f7c389c3250d8308ac1fd4225844a0fea1efc5910d820f7a369c15d04091b4619283fc885f152425343df885e164216cc2d907be16441eb86d285b30f7c2c882d90032005c36883db03c21bfe25f86e988ae1b8e29a83f48da31ba437f43698032005c1f381cb0dc50b661ef85910da215e405d85750dda09942cc83e504a6005c00a83f10a6614ec29e846108b611742a984e9091e10b41b480dc85af0b5c16c46d187be164438986d10a7511e612c842c86d3006c00a834f06d20c7c152872e88ab018422a84788d770bcc1b645618e7610a21efc0bb085e1b0435d86c107be1582354c721056d10be21786a90d770c842c0801b0032005c1a285950836105c11d824d072615d40f284c30b12116c28883768d5b1304119845909a51aa621780bb0d510dae1b582b68d531c9c2ba86af0af2072c2b0c56108b6130c3564561863a0a9400d80150d5110be21783210b0211141a28594885f10bc05d84450b2a1cfc2218599088a16542b385610d420c74172833b0b0a0d6c03882590af205a435d442f8176111422185950b3210bc190873e8afb0d3c18f442f8afa10bc39fc3450b0110be179801b002a1a8418e834f054a0abc27184610aa610bc1dc858c8e7b093420d44ad8a7e05d422fc45f095912a629c84a88e771b54285473984ca1bb239bc68309811cd638f84a68e670d7c398c3c7086d1cbe157857c8dc3059c370472d8032005c00a80dd03ca1cae3928488837306e4038472986a60db416cc2d908511c9e11083fa8e4b152425f46d188b613a42be801b002a1b42356c019002e1ab41fd470d8e1a12f2391c2210df51c86272871f8a92143238ec3f101ba1c6e29e87198a12123a38bc4590a6d12462a084908e2b116429b83ee8e270f9c1f8471180c203c423884938a86124a387c3f10dae10b2386c4610aa610b2385c24d041609fa255c45b09551c262218707870e08a41fc44838926150c24147058426081a381c5350e0315242a346ff897e1ad237ec32107f91bee19083fa8df30c8411483fc8def08841fc46f58d1212f2379c44307f11bc61a8842c8ddf0d3c18d46ed8416080a375c1d303e51b0e36184aa8dd3115c29a83f0898f117c26346e7849e014a372c6d707e11b8e1f985350a9212fc0f046e1841a081227dc45d09f51b7e22283fa8dbb0c24288852709f11b0622184450d8113de2a484f68db707841ba86d98d2e130a36bc5330dab15542a946d3803600542be83f30a76116c27486d185e60ada367c3750d9b1a6c1f946cb8a6e1b2629c85228d8f0d6418f46c589d21b0e293853a8d8316641ff85948d7f085c1fc46bd8462133e23084ce8d77159c2b08217040e098c13080708d73082c10246b78882105a35ac1cd0d67006400b81e08d631114357c21707f51ab611081e10ae91aae1df842a89d7117427544df8a62137a354c4e9056615f2353c3f30d331a6425f46a5839a09040ee46a385360dd2350c32106350b9e06a81f4837b0b9c0de4391872a0e4234fc3e5085506f60de80708d3b0b4c20b469b8a1a1a662a485348d2f116c288469588ae12fc0ef468d80160544346469388e21a46021844d889a1192223c44700151a3e005868d8086111c2a084628d1714cc344c55509911a1e1f4825908551a1623880608d0711642a5468181920c72031c01f0126041407a806300a5) (ReplayFast.packedGroup 6 0x8fc23a87568fcf18dc33f86250ce61f9c33e8679029e07341ca83730a2a131c3f5c1e10fd302643c745618e3e1c941ba856103c11f9e0e686730c4a053c1f785350e3e1c940ee823b0fcb0dcc20fc393083d1f8e19187e181920c6a3efc2fb09b11f7606482028fb708f40a581dc8f8f0cf4348814b0f8d1f6610b86388faf08ec20f47d588b6196a3e9c45b0ce91f460e083d28f9f116c33647cd86e61a141ce86908f9710b421483c3073a0e7c11f87c984ba096c34940ef81de1a3a360c3270d811f1e19e83390eae08f43c547c5837e04bc14147c385e60ad23e0c2590c811efe03d807706d917a62f4800f09ad1ef633383f10f6614d23ddc409081e19aa3dcc48508e51ede1c984168f6b04d4229849c8f67073426c477b85520d0c34947498676199a39bc2f105da1a4a058c0b1049607aa394c641073618fa343c3ed07ca0f9c32345cd806a05e22e4c33b0cd51716019802f0639170619d86648b6316c42dec679073619ca2dcc47908b619022dac12701e916c61b886728b5b01142f645a987360dc22d2c37109e111e61f484788b430bcc01a82b480fb008400f81ec805b01f40164597872e0e9433645878b2617d402945478a8e0e942b2c33b0cc5155620185468a9303341014547882a09042a1c33b0c59039605780e48a830cec26b45398482100c1d285310e6e1052298c14f0d4914be055819d83da07ac0ce81588023160c008452d8af614b2295c5970a55149e2c985268a3b166c28e451b8b1e146a280c57f0a0113d62bb84f489e715bc27944f18b1613c2277c57309dd135e2c384d680e315ac038402d803a00b201bc01d006d01c62b28070801f003c03840118b6a0042296c5ad002114ae2e480108a4f1714008451d8b9a004228dc5c1002114062d8801089eb16a400844f38b420042278c5bd002113be2d2801089af16e4008406980d20042033c067002100ce0198010806300c4008406b80d60042017c02f0021010e26b804280c31404030400b8a02002a234c51d08d1114e28e845288a31474228446d8a6211b2227c531089d128629884a0890b14c4242447d8a6211f217fc54305fd13b62a184ec8963150c258447b8a8611ea23ac54108e912be2a084ae894b150425244818a8212021f1c53907c513662a4852c89a3152426844778aaa11da26ac4d909a90b8629382e087c714bc1f144778a560f8a17fc4f305fd11d627882fe88db13d417f42e189de0b82030c47700c111a623a8060808711b4021446788ce010a229c4690085002e229800a88a31144005444f889e002a22bc40508ad0aa61f2872885470f943bd429f80661d22063c215018d030601380c0826b01dc09a40a5802e02920e4c4090d0d071603c81c482ab00640aa40c3804e030a0b1c02902c504ee01582a88073006c14f402380460a8a016c02d007102ce00f80b2816b007c05a40818102072201bc02d006d01fe03f813a837b00cc0de40d1805e034205cc01f01710a8601182a082b700840ad41598042056205bc01f016d145e16882c48983149c28d44718a8e0fc2232c53909810e8e2a48516848f0ffc1a583c300c211c42a18465048e0e8c1d080428a8f151c29a47b18136035a237c46f00c11ebe15a82b7050e0a7a123c415048e09141a48042836706cc0d881f28f5b0d5421647ab813e091c0ef41018202077a235c0430a0211aa3d4c401072e10523d3c33b0cad12e61ff84148897112c005444d838a010c22684b889b714c426d41a7834e06940f947a58132077a3d1c3950cb502de0498105016d151e2a4854708291e861db843c8ef70d443bd479f86b210f21d9c15d0176081a1d8c3b100a20eca3cec401072113762a084dc8f37059c100479983a609641194797809e01341da47958836041e19983310342041c34e80528a3f147c343479383da07a408680b4818f098c06382028a5b14b41f141b9806206e23c8c01f00460c42395c72b03bd1e3e190830e88df1504237478d803e008c189478b839a07723c4c43f086d143e29c850e891714e4245478788860fea3c2c25903e91e0e0e681de89cf14e42734781815607aa3bfc40508551df61dc85f08ef7101c397476d8eda0c6a224c08100fe094c12c844905051de605d86a08eef0ee428f845a8eeb156c1e985258a4e14923b9c2f30ee30f2c22c852288e711cc030450988821d0a283c5090a0d1dbe1ca83728edb02ec0fa46f58176025a2a9c2210bb1147e1e585530aaa147a29bc50508b3116429b83f48ac302642b046e984ca10e22b0c28f0621144619285d0844b0c94112450d8dca116e202845a899b14e426644f98dea07d222dc3b90851115e1ca83b90ac20dca224c2170bb9011602285d1064a17d403980450ba20c8c2f280990bc20a6c351850d0a22115c22d853509f20c241ec83ec808b01cc3b5804506ee11242fa46c984460fe2224c5f9068a1b22022c76b008a01cc22486e906ee17d2374c049008e10fc1da841888930114224841a88c3154c230850b06e51b361f8853508ae14341b94449889211142fa44498bfa0f9436681e58ed601cc1b940458be211241cd85f9049a01142fa823b013201cc2ec86ff03c9112602285f500e60dde1b980658dd21432022c0d3013201cc0328049008a15ac19084490bca02d404982c50ed60ddc288845b09f20c2417a83350bd1)) (q (ReplayFast.packedGroup 6 0x66e0cd8642820f0d3c2fa8593020d066e2f98591039a028c3e5878b03c21d5c11d80a1058e183410a827f04fa04e42c3819b082d204e40787c1085a10ac1a7835306aa204a40bc1a9036205ca409c5f30b8616440e6834706860ccc0758813097a133c1198239047a20560d78692902717cc2e1859110231f2c27fc7db09fd1f0633781cd0f81203e0a7866f0bd616ec406c3f10a6a1c940518019039a0d0c246c48d09b11e560e686210c3a0fc429a871f0e4a0c1c2d185710ba61e543fd83f10a661b54214842b06aa0d4c12d880b8fb61a12404c7250e3e07340a78307860e1eca3ffc1cd0b8617cc3ff84bd0d12133c0fa87b9011608ca3ffc1cd0146077c04e85c30be61ee43ff84ca8f7307d40d987b901811ffe26882330e2208c2182c7db093506860d083050ffe112420b8393083608ec3a7878a900303ac19947ff829e11261dc866c860b0c141a787ff100210ac224841707261d642618525020e00343b38500900f08ac10b86029003156423287588fff0c141aa834f0342073400c814f02961ffc2158449082e106c11d88010142077c26184c50a4a1c64083800d100e04cc3a385008fff06840a5814f00320c141aa85590ab6119429280a30ffd201e1c985630ad21ff2402c0a110071c4c2b748018e261822182c4290ab211940e6841b0476077c18283e28fff105c1c985bb0bd61ff61e683cb03821cda2b9c14f06e506862ea8573060606843fdc3b90c3d0686214855908ca068411e878b0f2b054430e41a18852156423280a303421d663c5828b8476106a051c1cd047e028c0ef41a18ab614942ac81cd0b4615c42e9861d02921e543ab87df07c5018e06a8063081217f43ac867e80c7035403181a1051619fa3fcc00f00610a2e1e2828a85ff0bfc26c43c586a60d54311867b07de14d439287cb0e3e16542fb85c70ce2053c3fb823f0ff20f1433b47f98a661b5429d85250b2a17dc2e3842b04b61a143ca86908517188c14586708fe70efc34247cf892612c40c38237010e03c23e6c035056d0a2e33d85950bee171c145867683430684312867d083608ec173c7f70ce5068617381a08f2b0e9c17883ca878b0f143e642e785ce106c20b823b0f1a1fcc3e7834f0f2a17d43fb85ec8f9f0b9c20d823b0fa61f3c3fbc14f0d4e1e2a3fac14f06f11fce20d823b0ab2119438a878b0fe3053c33742e78c421b943c685d5020e0d3c286406381aa018c32f86230cfe0b9c1a783210d4202ec33883fb039a053c10b864504b207d42b084ca89ff0f0434242e78ce2188c173865e8087010c27f834c85cf053c0e683210d820fec30782170c8a11e412c86530ab215741798465099a141c1b682e703c1018e03185fd0eb316d4330406380c606860d086188e2306bc38841a18bca160c0d08303869e041e20d8107082d068632c814f08ae196a031c1cd0836105c0d085b500921e3c18180630eb116d620d841703421e343ca87f1021a014c34e8335012616d23f8c3130e1b0b541504303834208ec3c683210f1e0c3404c810d05aa014c0ef84490e19035606a83030c560cdc31647ef853618a23dec3b903910c0e06a83030cc21da619b866a860703543dd841f06061da41a887bd0cad1fae3e587db868e0d0c34847cb839a1f6a3b4c41f0ed20cdc3dec66307e214d4392871f07d607340a783070f791da620f87690cb11de619c86908ed316cc2f185810516196a181c3030db7197c19b866886071eec3bc87eb06a2195c33383030cc512360a2814b0ed11226274848c86070c0c1a883670f9602843d984890e8e192a181c1cd029e0c1418186da8fd71fac22d86648fd70cdc3ea47e78cba1f9619b86668f8f02841b387468ef31de432b87c70cc51f7e17b82f9088d1f1e0e687c68f971c4c30347c7829e1f062ac855709b21194287830786ea0c1c0f047798ef20cdc32c4779829e1564232878b0476156428787e48a1b116c30f441f8c360cdc30c4281869e1de206ac7bb0fce0354317862d0c620d4430982810a1a18ca154c2fd089d0a061a885d70b4e15d419083fb08b615642ab855b099a115c0a386c1042e180431381d304b207d437587df017602fc05e8161089e0c7423982a505820f0c17082f30c5103563f387bb01aa1f2c3e0866d0fd6053c0e683ef0a6a1c9429e85070e3214cc36a853b095610b423c825304ba096c20f86690fde17dc2e381cd03ba08ec35a83230c1e194c2e681bf050204bc154836d0d0a11bc17787c68fdf1c940f08099061d107e0a7872503ba08ec0f0841f06461efc327860b006a173404d8175037e00a4140812f0552036c23984850185107e39281e101321c7c188828f083e0de23e0c66d0f821fae1a886648f8319d43dd814f039a0c841fd87eb0aae10b410b87c08fdb0a1c09d47eb8e4a1faa3e5c61f01ab1f9c06a861d0c360d4430b8777872a0bcc3bb40d581aa1f9a145c14f07de14d4299871f0e4a1b541b987cb0f1503560e6828b01aa0d443318667029e0c842b085210c960e5423ac2f307720f2a1cec32107ed035614580d5029e115a06ac66f06421f3c2ac855b0aba119426685250a0e19341fd81cd05e60ee41e982170d8218fc30482590dd607d40b6836d01aa0782145c1cd06021eec28683510cc616142f3814f07de14d438f872509b20dcc1ba81dd03c202241ce839f0516) (ReplayFast.packedGroup 6 0xd241aa881882ef0354031840304b205dc30c8615071a1ec4310438d86560ba62d185710ba6096c12e824105d20fc429a85330a7a1c0439284d10daa1c641a584150f160d240cb84870d221fcc21442e98b4615c42e9824107e214d4299853d0e021c9436a8507069610543c58349032e0b5a0bbc0d500c6100c0bb42d98132078a16bc69105ae1a1215dc14b03c50a0e24d8685026a0ba41b64137826e0382123c34f0fc505de001825902ee178c3d885da82ef0964129832b05b2122c2548499048e009c01280290b56036c10b812f050606fc0bb42478482073423281df01361eac3c581450f961acc12d825d048e15342a284c1099e1b5415d8429069220643ab8237095e0abc23742bb84b609740e6824106a6109c2398685089e1a443e782bb07420e3a123c241039a11940ef809b0f5602643e5878b0d66096c12e8415069220643ab880f08de0d4c123823709aa157c170c3bf0851091e23286b30f560d243ab846f06a612bc0a2818707c6091c1c6828d0852156c17082e90f1e192216bc35305ae0d243da836c8933090423281cd03be1f2c359834b0692114c23f80a501120f8a16cc32b09a6152c2ac82a7097a131438c849905b2009c01285b30fd2036216cc0150692090420a834b0656121c35e4015802e005416c80d88d7b10a419583bf0d791ec619086ae8d7b096c12e84690d0a125c411448784b6096412e81cd06a60d9c23486850e5a125c2438691031e08dc07888170f61126624c85b30d82167a24cc32b054e12f42a58349048210541a584d304b6097424c88010d7a208441186c10ad9208e1a48241082a0d2c12e81cd0d22063c11b80f1011e11da410c7130c09200612d825d039a09041a783530d0a2004389856c903f18ec1818604854f152c12081cd0d66077c40e80990f1e16ca001c0030a96119438b84e7054d1d4606480e6855f0f0c0c342a786960d24153400386960d2429f800308ca139c38b82a78a7e073435987cb0482077c04c869104b609741f8865d0b861a141878313051e19441748751013600d440782a7055d1d4632e83230c1914fe0e682410be6178c03a807b07e214d429d872509d2077c04c8313051e0e2e15b85de800707343a88003002e005416c86b3098a1c6406c40038ea215642698349048210541a5825b04ba0cac0e6853f004e000c01285c307e214d429e87250e321f2c40c80db08d608dc1b384b508520e2c0c3453f86562074263853f0ab2134c120841506920d2c12d825d07e2207c21482470ce9206e12d825d1035207e12d825d039a09041a783530d0a2006348818f100208da40ec55909a60d241a5825b04ba0734120878b0f9620640a2869108d608dc34284b506a6061c12384288ea30d241a587510c1a167c2b687f784b609743fb480f8f161f2c0a2868e8fef0fc429a87250f961a4434283530d791d46120880f0ea2170c3fb85ba901f16443fb85888ea30cac3a8880e90371a443f94819839a1f2c0ef8453010e125c078480f84b20734120881904ba096c1a58349039a203c35e86910f9611dc25e47518692090420a834b04b207343a888198c8618ec1f883230a6a1c943d2830e8ea3134c12d825d039a126440786bd0d22063c3a882368d7b1564282849b0d7a1a12407c25b04ba0d3c1a987e30d0a197434887ef8d4e1f2a24cc5590a0a125c248846909320d4c35ec2d7026a0db222bc7cb031e1af425e4303864a1f8204ec1cd0146077c04e80f081ab0d14031c0d500c618dc2ec8635060616d431543038c6a115c3178409060610b42ac850f082e0e4c3f783708f2b0ee431844578812175c2d385750c26097420b862f072618c41dc83030852115c2ad814d0a4a0d1c3fe43038aee176418141b1835206c40bb80350c51118e063831f040a09840d0417388c6189a083c18f046d018e03181070c4619fc3ca860f076605ca3e2c2f705f2112a0b9c0a1039a203c33d817303be131438c84bd0daa130c25584090f8a10b41b387470ca5205e04580c28f8b094c12c8645042e194c01a87470f8a05e2409c4c50e32130c27480a1006a0a6c1b5c36b0e8d05ce0b983b3829e19c20b9c0a1039a07842628719097a1b5434484c3095608f411d84090b2a17dc2e38173085a10ac1aa8353076619140d9880a8767085c32980350e8e05e409781bf050905ce12982590c8a085c13e827f037e04bc0b983b301ad203e05084090bee171c0e683f30a6a2036392880d03c1202625e87250daa10b41a7832506361bbc3e0c0c90c891e5631187950e2619ea377c4cb0aae07d421680bb0ddd1e562ca85f707e214d439287cb0812171c069877b0336096c12e85330daa14f428380a306091dee204880c820f018c06a81070e9f10242068678820f041c312877b0cfa073438984170ce618441c9814f01421d3c0f0477b87e214d440486728b0f068418f83570ff1068615587f8820f06840e68795101e041c1f885350a6614f439286d50a0e1acc05187cb03c2028440485eb0b76066c12e825b060b0c1409a877a833707341f885350e4a1f2c35985330daa14ec255869f085a0d541a988171015061603a807902f1041e409825304ba096412d880f0f82041c21483bf101e17cc2e1832b08de066c25e84cf0be6170c342849308e616440e6880b008208f423b82f705f203c42278185046d))) (q (q (ReplayFast.packedGroup 6 0x1f2c26184bd098a070c29284cf0e32121c1e840b786a60d541a78409039a066c2f185b30cba18143f783f10a6a14cc19984d10d1203ac05b84470c7609640e486eb036608e41dc815f0d0a12c40c3419b86ca0d3c19581cd03360f0c03a85f30bb60fc412c853b0a6613a434481f50176122222bc2a505690f0e1a9835508120f0c2c885c30c8609640e487ff047a13fa1e1c353039a1fbc1f885350a661c9434486b50fb60f0c12c85ab01bd066e1b2834f08ae0fc40cd853b00ea173c27480c909130c7c15282b50bbd115e3068333016e111e01680c9042a038413a87dc83370d4c3f783f10a6a1c9435a87db088e018c015819a888f094c06f84138d2a167a1e1c063004e00a40fc85aa857f073411f875c80b702841a98355081207341f981b10a6a016c40642ad86520c6a0d8c0a107e61fbc29a853d0e4a1c6435a880b004e009406c419b87e214ec274806301af00943e185ae80c710243bd819a800b018c00280d70a8505de0bb855881af001403184030c6e0d142eb85a70aea184c19581b101ae15642ab84cd0e0213441d1834906960ab431381d304b2063c3488757092212bc22b81f50dd602fc05e80d502be05841198239088e1a14209818707860afc1c7418f848610540c78230855b1ec4315423587821f4206fc25d04b61a1206bc00500c6100c31b83450c5606c411a834f06ce0d9419086a10f1e0c641fd830d0176026415280df051e180431480d709120ab211ac47904691af60e98784846b0c8435786268363001431b81b10ab21c5c0eac4bf0c6506c6002863300c6100c31b85d70b4e15d430986bd07e214d429d8701095606c4216834b04ba096c1a487110c6e100c17041b18c260fc429d84ab0a6a1344380832b0bae169c2ba835506a60d241a5872b085606c434284930d22090c20a818f046208d40ea80f08e57175c2d3857504b61c463428691048610540ca81970b9a18a235ec6010c660d14315855f08f210b431386a784a61a5610a87dc8abf0d3c19187e30c4e074c12c83f10a661a243b6453f869e0c0a27cc303064a189c0e986ee8983176400784f4892b0ea43fe44578e261802002c063000a1724002806308ae121619d861a88af00140318403090a0d2c19d85850b6e179c24a84bd098e1b542a884570859125619d85310cc5121608b825908fa0cec3d8863c88fb0cec227c667089e179c2db85850d4e05dc40e436b868a195a08bc3450f4d035608b808b01e10226120847c800b035400280630cc21894044867d048211f426184c509d21c6433087130c221d14187830d01320a3c32a803506d511f60e6846d8fd2077a146c119103102261a583490d4e090433081cd0bf6172c2cc84030f96077c233809908fa0c4c14783f10caa14d429d84e901120294407803505660a3426c408981121362217c0f9046505e60a587cb032a10bc0bc444f8a9605de38b84be800b03541958063080605dc00286190ae2174c0e682410696113c21685590aae119438084d10f16077c1198231031604fc043834908ce11ac22984a1096a125c0aa80f1091e017c0c3444f8696168c2e981cd04820d541a9844f0a96151423284cf0daa077c11982310856021c388444f86a60d541a7834b0b4615c42e981cd048210541a4836507c60fc431083210f1e0c3418c8099051e0a940ef8617098613a415643e3839a14d4299872509a21b543c582310856065c40a400588060012088c643048e1832002c11106560734120834b03e20f7c2a5854508ca133c36a86b303be14c4119842d010e0d54078849508fa02941f1846d000a17ac24c43df8696073412084150692113c000842d0ab2155c2ae846509a2141c359878b046608c40a287bf06d311ac242400187d60734120836907be00042ed83210f1e1bbc04c869487bf0f7c35984f90af100061aa8241082a113c1a4834b039a115c2298001004e16ac24b81f501e2132c268823286d30d9c1a781cd0482157c1b480750fc61e3c35085cf013202ec39580da86d30d9c1aa834f0482105422783490696073422b84530002009c01284970fc603c42cf823301b6122c26941f18656073412081f106d2152c2a284650e2e133c36a86b303be08cc216808706aa03c424a847d014a0f8c236800509320fcc2f943698656073412084150692113c29f83690f55121640c84b50e590da626083690b2107c619581cd048207c435e854b0a8a122c23284cf0daa1acc0ef8233085a021c1aa80f1092a11f424280a501860f8c2368005093201dc03a80da8d7b0cac0e68241082a0d24227853f0d7a1eae21685590aae119426886b30f1608cc1188757028a2064257872d80be0e5c0c346bd84820d3c1b384c10abf1cb43f1856c89830e3422b83f10b85044608883a08953178c2c0832b039a0904254842d0ab2155c23284cd09a207d4119811706922062254c5b30bc6160419581cd08ae12643808605064a1bba088c5b30bc6160419581cd048220841a58499085a15642ab848b08ca134411983491032045c08880db006a192224cc35306aa073412084570a96151423284cf0daa077c11982310856026c388445786a60d540e68241082a0d2422786910d0a0f0421585590aae119426888190465113e0e684568743178c2c0832b0cba12fc1c6c1cd048214d4299872509a21b541a58233085a) (ReplayFast.packedGroup 6 0x241a284090152000c19d83a10cad000e2048117068a000a054c009081202a41a880e3089e12fc2c285e70719038e1a583010812000c0f840a986021024216800308f9002605480090dca19743f2800901521b940e686210cba156408780e30c1a0d3c2f985c30b22048432180c9042a17d42c984630fb904861a9835508ca1f2c26681cd04b207cc0b0880a821f188432e81cd01c6183432e86210ab2119405187cb0be617d42c985910aba141c26681cd0ca20bcc3ed836d093604d4087825d022607d432182150fba032413085870409038e2ac846501421fc40f040a98012057c0b781950c1a156426681cd000a0c8c01681af0c8609640fa80bb06360c7417283630242038c0548526835f0c8c10a80c90fba09d407441958c42156423287cb057e199c2f98591039a19440c6c3010ab2139c232803505e60ce43e68467051e136c18987af01321d320b7c6e50011057e004855909ce133423281cd0dca18840c6860d02be190c12c81f503e602ec32882f306461cfc187830d054a026414782b102de07820afc0090dca06340af860c80870b3c021418d80121b942ac84650a1e188419587cb057e17cc2c8830100860b2c16787f50cdd057e191830f01521e3406480330639044634583ee804f0ad43f687cc8013002401387d2816f102423c8645085a027612987dc804f00242868409001210b41298479013a0fbc29a853d0e4a141c35a87cb016e1efc0134107826a11a424e40ad85961f3204ec3f30a6a1c9435a853d0a0e14ec27487ef081210a421683bf01ae1efc39282bf0e3e096c12e80df0e6e1a4416582cf0f9a1fd4326409b8b9e1f8c2ed406380c6167a02dc105012602ca013c40908520efc216825b04ba11a404e849d0825002602d84090012188433d8027085601861dc867480bb1c943774027869e0d44333833301d617cc2e1835306aa102412c825b084e037c0888643004e073411e81c30f96130c25e8525099e041c1e640278be6170c2fa85930b22009c26184c50a4a1c6402e809f02661d1c328405d8d221ff4163805c804f034c19985f30b8617d42c98591057e1a4439b82c70ca2094401a841d07261ff429184e70159002620483c5004e0fc429a8725057e1ad429d852509a20d4c1aa8351069e10240e680090ba6168c30d833301d6185c04d842b047208cc0c681af04761a14030841d0d2212ec1c982ef038a0f5204dc5a30ba60d4c1aa825b084e018425d82f307960f4c0ca81c48013009c1f885350e4a0afc35a853d0e3214ec27484ab06a60d541a8805b08121fbc04d842b001216dc2f383c10e6e11cc26f864b018700d4061400989a20d3c20481cd066603ac11c8233001201dc03a80dd03b60612004c1af06a60d541a883010772035c34284b1030e001c00482fe81870ad43f682b681371fbc1f885350e4a0afc35a853b09d214941a9835506a20c0412c809b018616dc06f869105e2057a061c2bf0d6a06c204dc3f10a7a1c6403b803f00ea037406d834d013613f424080c28363109c12d825906a60d5406b80df0e6e1ff40d88691059a1f3431c40d78056035a0d8c34f06661e34213835306aa037c3fe869107260b1c0d8841d0bc209420d8c0d3006a0bbc056c2b5056e0a94147831f0626033408280b2804f016c1a9835506a20d3c20481cd004e16dc2f386070fc60fc431e85350a6609640e486890f7207d4046c08d09b1009e0e680ad07e2009c29a85cf0e4a0c8c187809903c204060a785ea815b0d3c19983310bfe0c8c186830f05a202b405480f500da0b12013c34f039a0fc42998689004e0fc429a8725013a1ad429d852509a21fbc1a7833301d60d941a98355060210240e6815f085608e40d7868508f612c41dc8187000e051405281e0813b07340804027804e00a42cf81f700c71f8c2d5405d84a2167202dc05b00c6107c204842d0852027402e85810bc616cc32e865707e61fbc29a8725077e0afc3bc80de80bb0cdc33383470686017204ec409085a10a404e85810bc616cc32e8657077e12fc06f85350e4a1f2c19e8778813b10242168337068e0d0c2c285b70bce199c1f887170fed018e1a883530b0a16dc2f3861b0cae199c3f780630fb6037a02dc409000a0cac02d842d0852097412d81b10ba615c42d186210c320efc34284930fb60fcc34c823d039a0fc43c5809d0a6a062c268823683630c143ea834706861f4c02ec0a1081210b412d825d039a0fcc29a853d0e4a141c35a81e10f7e06c402e848c860b1024216825308f20c1430286950c75040611f8100882704d439b836c860b10242168479068e0c1432186a70c190c16204842d04b6097412984790fde0fc429a853d0e4a141c35a87bf060a02de20985aa80b710240e6834f06aa0d4c02d85d30ae2168c3108619066603ac05b85ff07e6028429a872509a2077c11e87db01be0f0c21540b78b4615c42e9835306aa102405b842b07861c5426943c3847208cc0c681af101502de12c86a70c29016e1b28353081202dc02d85810bc616cc32e87ef07e214d429d87250a4a0afc0af842b03370ee432d415f884e037c1e582cf0d21016e1b380a100b601d438e85f280b70d4c1aa834f065610240e6805b0b22170c19980eb02be10ac1e086850fb608f435687ca82bf016c2e1859106860d1c1b283530812109c06f87db047a)) (q (ReplayFast.packedGroup 6 0x19e2004c0990625001e23384db0f5d000e000867d000218941738001047618941f785350e3e19fc339814f083a0e4c1b940018012000400183450c31000e000800900060054204833b000e1fec21540078ae2174c12081cd0ab2155c232870109a20d2c20a82330462063c1a48397074a119c229846b0942125c25a801701e2001c043815503c5005e02f81870f1e04fc16c40158002002412082590c2a005c2ff82470029005e00080030012034c00b834f06a2043c30d40178482005612d825d0b4615c42e9840906920d2c28685570ab61c04292841507561f240d8846b077e12ec0e283d2800300240018001002a0d1400b8043069e102419d8657103e0d2c25440438482102421685570e0210541a283970cb5005e204833b002e10b41a2806308120d2c19d85810b66126200bc063039a0d2c12085590aae119438084d1002e1a943e58415046608c40a2834906d1005612c8015069e010c1a2881e8087018c042834b084e0d4c1a4834506ca16040544015802a010c03185450daa152c23287cb00ba02161a285b280c70d142f1405d8696102421481cd0482119400b83491035010e12d825d048210241a5841506920d142c085e30b660eac3e48453077e1274214855d0a0e104a00ac25b04ba090420481cd069600542a5854508ca133c36a80170d4a077c3e58429028a02842f185b308b60efc06f87c9067e1f3a00ac409039a0d2c12d8241082a0d241a2833b0b02178c2d9839707561f2423583bf096a10a42ac855708ca1344352828d031900060018009048210240e68015069e0d4400083210086181c3f1830f0c7a026412c805d03bd010e1a885e70b6e16141a9835508120d2c24c8427010a037c2a5854d08ca149405287cb092900061aa8351048210240e681350086018c000834b0a96151423284cd099e077c0fa8233010e030424180d480c70c841a7806301360d4c1aa8241081207341a4834b061e0264071842b0ab211940ef40e3848210240e683c10d0a048420a854b0a8a153c23286d50a0e005c07182d682430eac1d285890d21010e190834f04b2201c0318042802f005c00c81e280870964129812106ca0d2c1a4834f0136109c1a980df0f92010c0bc40b780f20f4a054c0df0f920294021c1c30756130c29283d0802b002420480a9002a155c3808546802b102421684790006002405480150086094c19d86070fba18f2042c34b0aaa0d2419d83ab0b0a179c3e4404384560cec30340158482073405b8409060210b421483bf002a0cec2db40158086122c23280150676179c04240438676010a054c00300120cac05481950aae1c040d7840906560f7c204825304b205da0d8c07b0e6d06be204880704b20f7a0cac409085a11e41298807032a167c3ee85aa832b102423c8807085a094c21483bf064205dc2a58465032a173c3ee85da832b094c06f834b02f1063611b8145030d05e61a4830f02420264071869082ef090420a83a50c121f7431f41218af21f742b640e98f7e041c1b640a98006002412081cd015202de2ac846508d902a600480a90a7216ea054c00300120cac2048429077e14e421683010086122c23280150bd6021606f83490149010e12d825d08120d2c12085050a961efc20a846f054e0d241d584c50eae1c6400a40098006001400484450c45002600180050086111432f85950bee171c00485590916021432987c70c1e14fc0908644810b1574283855b0a4a156426685950bee171c0e680850c1e08ac0ca802d0ca60bcc1a183d306da0d1c0e081c3025e1a44141825d02260c9407480c902ed02162ac8465039a02841d981e0801316542fb85c708120734004835506a60214307853f0c8a09640e48809102102161a983550b2a17dc2e38409010a10ac1e0868508aa138432982f30152139439287ea815300d405b408586a616542fb85c7084e037c32982f3015100262ca85f70b8e1024216847904a619140048653010a1f74307416f81920c9407441618f8a136205bc7cd056a0a4409d40a981520bcc29183d303861f6a042c2f3006a102421483bf01be0214054c46509ce029414b87cc810b0bcc29187db038605e41ea4043808605bc334800306020014054860f064e08ac05b855908ca133401681af0c8a09641d9860f0b2a17dc0e687cb03c2021404c81f50f82039a05bc003008605bc33480a90c1e08ac1a880b6815316542fb81cd0152156423282bf0f96063432940a986a202a2052c2bf0f961a42042c1cd03c21e2c042823f014a11fc19c8452815b04c43494043815a05bc0d885570ab6149426885950bee0cac1808409039a06540b0865305e60f2c021823f085d076e1528318836310242158195877219da0bbc1f50c8905be0018445000905860e183d302bf0bcc32940e3839a08f415d40ad800a000c071855b0a4a1564273846504b21114004832b015a183c12c809d0c8902b62fb85c70f960734359825d06020afc05680430ff902b62fb85c704b6097439b83bf01be1a44056865281c709640af80e3069e111432283030c1d057e0718135869e034c087c78f00b60cca071c4450153116c33b4009842e111432240038012000c05483450cb902a631080e30e91000e0bb8009000612142d185710ba6102419582e9085a1aac1aa84bf08120d2c12085350e0210541a483e28007) (ReplayFast.packedGroup 6 0x91e1ca838e848b0d6c0798332844f0c8418641f385f60aa20f8c2f50575076e1d681528363110439981ab03420d840d7c269087506ae22083c903e106862ee800f0a59063e00d801906f106361f7869b06dd061e0c38332821b174400784f2816704340594003800606820bfc0030ff105ce001858680d3000c03440678006019a017c003005d01ae001806a8063000c0184033800600ca0b0c0030f250506001825080a7000c029406d80060c842e24041800600c40178041040a01b203ec003005e00cc18f406d80061cf422084450a4e14b428e840907ca00bc01983ef0a661b542be847880831cf4220851d088a149c105852d07ea14cc36a81c90772146a00ec1eb03de088c0ac4013853a0a540b9400d829a051c347400b8142004a001c00b000600341058576801b0034001800b042e149c2c5821309de0fd429a871f016e146a009c29b0dba073a001c57f0f1a160c006801d0a4e002c001818f09e6162c14d83f50a6a13dc38f85690ac6004c00683450a560ac427a80a10eaa0c24167834703621a8a001c78d003a002c001820301920ca2001c58b0afe160c14d800d0a4e002c132859b07ca010429582b100060ca2020c3f50a6a1c7c036401d8afe0034020858b001a01f427a801d09de053c0a08515098e0d1429584450eb105060e7858a823702ec3694003801a13d408d8002804311141fc401d801600740108121870e048208dc00b02230324073c167040903562508154817f0ee43bf40bd8142076a045c3b90f3901b62c5800d0b1e0e6c2d2405d87d2097c0fa811b0859012e122805c803f02fc0fa400b8af6012c0c6800b00da15bc2cd800d0a4e14ac00f840904b20fa42b4856300260fc429a853309a21b54344825d08561aac045401f801a0ac427a859b04b2074c1f4801f003a00440008227017a07d405d832301cd02f62cd83e9022101b6006806d001a14ac158800d0a4e13d42cd80a1081209640e983e90ad2158c00983f30a6a14cc39286d50d12078423c842b0d5607d40f9813d023606cc0b08684801700340058337008305fc008400b801a063429584450af6012c2b584d70b6a160c15884f5100a11142cd8803088a003415884f503a606bc222840904b2074c1f484bd0daa1a2426781f503e602fc05e847705160bdc20485690ac6004c1198231028206ac3e2845100161a1424b84b506a603542188041055d06561c383fc80e30a24161404b801a091c025807108820652038c04b04b610da036c78d0021012e006807104d201b41b0843b0882012c295429f86ba0cc2025c04b058a0a7a038c3c900e10aee1f784770a6501c61e380708563007c010845c854f08840f6429f801a0cc42a0425d881209743d6429788820a7a148c1a707a50a36220843a85071024216425b88820034123c18d0a5508fe0a786cc8473028437f81de831b1e340c641f788b215620f8c2670871076e0a7881303c1073e0a786a283630be417b8172835f0a2c0ef4197845a0fea0cac43906c20d7c1338070831f007c00e8750831b0d142c1418b853a0a54347418785c60cd20bfc3210f2105e60a8837282ef02bc0f541758e3e14820b9c1490d1905be0e784d8828b110c389413582460342090c167043205fa087c28f0619041e03d80750715040604880b281fb0fcc34c81de81d304fc0c5818681c70e941e540c189aa154205bc14f0edd02b61b7873b08b500a601280290b76053c0ba404380f602da013c40904b60f04215401782020612002c017000a000c31b84090bae169c2ba8613004e0d3c1aa83530c520bcc056804308de115404d84e10a961c0427380c309f21802021c3c10382010a056c2f306a60d5420485d70b4e15d412d842708de026c2a685250181026e02f809a804f001400180170c6e102431482f3005a009c216855b0a4a02b4060c3cb074a18ba056c409085a155c380805f0aba141c2ac84cd0c520bcc2eb85a70aea0f041df80390c0208ac30085d70b4e0db41a5812f020e05bc089817280730bcc1a4836d069602b2013c0030c6e184c00280170c520bcc20485d70aea094c12c8627042e009c21485590aae156c27387010a4a017c1e583a9074a00e43ee860080730bcc01a87cd056a0a1c1a583450072136c2334027800618dc12c862704b609741298613000a005c31482f30bae169c1df845509c2038c30080350182009c2a540e3842e1f72060c40900be096c2d385d704ba0efc2378575013502a60e183d4814b0d2c3e4409b86960d243ab405f848601761d58414800b000c0028635088a005a021c7750855009e2738026802f000c31b804300be18cc315861307da14cc36a853b09d210242eb85a70aea005c1a7805d0c02026c3ca869e8117074c0fa87b901160f0a04dc25304b21a54313405d85e6034c01a832903b60ad200bc2f307da14f428385330daa14ec255852508120d0c2168429068e005c1df87c9038617340cb83d48087000c319861300be0fb429986d50a7613a4179804305e618dc06987cd051e026c1a7835100b9026e22d8630810f0c34042c2d10541017e00186288087000c1f6853d0a0e14cc36a86010b4e18dc021801680bb18b4199805b0625010e001855f0c6d005e204842d08520db412e825b077e03f407440038002000c31285390ce5000e00080050cfe1114001401586de)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc31b85bd058d0c6e00182550cf90ae63ca863684df19f400086328297000c002406f80de1074138841680df008c15c8215063609bc03782b902961e3c04980ee82970d3c18d828f04a60d1c12a814a868f19f400a83438d361a1a18dc3430572098418d434384c20ae4178833f863e0bfc017431b8636098417383570642003c0de82f7098213c4293851b0482000c1cd847086370d5c188c2f105c20c72037c06f0a2e0cc2182c21d03d607b411d81430b2e0b942a5850f0e2e0de4343866e842b0d640efc0850661052e0a58215059610b42ac871707de077a07ac661068a19fa00ac0150ce5024e04980f485cf100c206867685cb165c20a42d980060fb2165c5b10cfd0ae60968125824a0cca154c397058d06ee2cb81bb0ce10a7e01a86a884ab000c1f4864283770e5433b418d800619cc0c686788297052c0dd867e842b142c34b86d50a7610b4082c3ef0cf903d608280f483ff19c41b7867683f3082c0f441e1868a19620efc6750cde16a433d41bb87fe101433b41b1843e05da0c3c22303d1052e1ff84010cf101ce33f867b0cee01cc3384139868a18aa099c3e903f103f612a82570d0903de00183a50d9903be0c38517066903860018313013203f2001c00307ce03dc32283e50c8e038409980ef04d219041cb863907ae04e421e833b0a420edc31e83a3071e0ae414f413985e609a43d083ca81df0f9432380e1026603bc31d81a1055606c4322831f06320c8c09a833b030e18f2099c35f06c2068207bc3e50362191a077c3e50c8e06c41a2864481db0c8c12840e187ce000c1f286470362191400183e707ca191c1e480e10f3e0cec31e40e187ca0f9c00182670c8d03361c48384818f03b40774013815e0b9a001c00307ce004c1af80c7086a0b64004c1690011031e009835f06c2031c066800f04d606ea063c6e900260d641af8361076e0f241fa853b0a4a1404179854107961edc0de4013818e004c3a140c785fe031c135826d05e1031e17f843d07060b92009c0c7087a004c019831e818f09ac136843300d600bc1744097872a0a22009c0cf0271002610482e5005d001e131826105e1000e00982a9019a07fc0fd800305e2098c1c082088007000c1f286370c4a033432a83010bf616641ed82ff0e7e0d3c30883f5006a14d429d853d05e61c942748507056e0db41478133059600240a5814f000d020e26f846680270f9433081df05520f9400186370106025c30880a107ea14d427b87250025025e06681fb03fe025c10a80c7005a038407b40138b9617ec1ed83d90025077e1f286610b9617ec001863707b60f6404c82a901060fd429a84f70e4a004e18481e103be040c009867285530f9428e4111842a04420ffc16904c20b920fdc21301cd03de10280cd0a39000e00180f705560bdc18b86ec81ef0f9415480f70a3a033437640f787ca03dc154830503fe059c0fd83eb063a14742978328860b0f94154851d019a1ae2181c00f0a39000e001830305560bda181c00305ee01ac17fc0cd063d0be60b086e085ef098c0dc820b04c20b84102400387ca0aa407b800303fb082c10040038c220bdc106862502ba000c0fe82f903da050c0b9865485f302ec31286110132092c32a42f7819e1bb2106c20d0f350bc6155800f00650ba6174837b063d0aa60b08738800705a4001831e82c3033401740b582c202d40268158849700d41fa871b01b105ce01a84ad07e902060cc808082730f1c1e482e081ef083c3ee82a9019205a40b38031014e025c016812501c303840b9813901ed0926125824900a50bbe1908318857b02dc36c8530852f0af43494045808a0a5a001c045000505ce0228172801f01140074141808a050201bc045006d014e022805285d301140bf800f00660e12173c323062106ee21c81bb0411034604880d085cb03341044123879210f204ac1230129032e065806683f309640e981f881e7032c079809685c7074c3134095812a03d2094c045087604a421b42e1808a003c01741bd808a003c2954129825206f20ddc1bb02ff01140bf42d9808a0d8400781a1006200bc104409b8806026a168c16b05a100060eb800082f30e7c0bc42d782d60012168c4210009003600c800c80270064009400188420002166c4090b71017e201805e858f100c3a942c5881211e2161c4090f3104d604a8134837301140dc400980120782132c20b04ca0802158c44507390abe222841685530324107820483c70f940f1429d87d2001214ac4430d810656116819484bf1b643c5425b88821cf20b1c163094a071625b81c483cb0e5436641e386a60b82032c39b091e0dcc11d814303d1011e1f28282808b011c2fa80450bca17b42f085f1072a01943aa404985361b3a022c049054217b41898045061902b61cd837280e70f9405640478bda01cc2ec825f008e012419085e10bca17c41da85ad03ca0e5400e8697051208ec2a6877d091e17f426485f880e7097c0f285e104be1444024825f052a0a742f2829b0a2a131c28984fb01420c241f0825b00e6078a14ec2a106250a562d6825f84be179418680490541097e2f6825f052a1784144877d0bfa10fc2b342958ed617b2144c2f305360f2c0ba837084bf0fec2a985ed04be17e41fd85390452175212fc417008e01241da425b808e08ec02482410eca17e2128c0af061d) (ReplayFast.packedGroup 6 0x83407a8037049e060420a815d0a96151426684cf012a0b0c09980eb0de901a60c3803700d1055e02881570492061a04ac1a70c81002e1a6800a8023004404a41a78c7e18ec13b86388283198433c86110caa19cc1468624812b1984165863b03360ea2005c12501260abc22287070f2e106c39e81410d3a0cd404a820505c6069c00283d907d2002a102c217040a1afa005c00b0c7d06960d280930e9d00061f4800082eb05d41b9429780220f2a136c2c1052d08b61a88656840f1c8c316400b8c4e185431d8603001618e20f8c63d0cc6192c30d862d0c0e02f432b41bd887204b421b41a7871219820d2c40d081e19920d0c2030e16047c03f419f87720ea20c7c35108b505fe1b0800e82130d541be407f821201fa0b1c387045904360c7858880a7087402981a50e81014e029873c81630cdc31e4053849a087422080b100a60e4c3a081e90286067c169817d06d207ec156834f021a156438b82d90fcd043618d80ef059a0ddc33e40b1870e01ae22286f680a7014c16a834300cd01a610e8387071a1bda033c06700d1014e10e80b10492014a034c06b00d2003a062c3f50cf902ce0fb82c480fb083c3ee401f83a60f2c1e682eb034e03f400f868480030e1c000406d84da003a020c2210dbd00be32683950c9d00463d18658801f0c1c0178303001e024c0b1801106c6003c062806d06160b6429a871f016e0104260402f80da0c2c00883630006003c017825305a2096426082070a5900be036830b005e06f416c85330daa0ffc03e402f80220d8c036830b0006003c02082d109810046036830b00220c0c16c85330daa00bc0d081c901660b12017c06d06160044181800f005e094c204807c81670edc1a782e8802301b418582d9012617a40078535067614ac02080930bd2003c062840b00da0c2c00184c1039a07c426c8011021a150429584410d6e106c38680b2821b003c01982e105ea1cfc008406d801e01b40088311064a0eb4086817f070e13c41b1828d018905fe007806d006605fc1c283b707ad01f6001800f085a0d3c03e429f87d20002054c39901510a3614d82f3053e1d6a05ac19d012202d2140c445051904ae140834681a30c7418c812b01a1014e1828052851b0e1c1ce40d181a20c3a0d7c1170db503be1e280ee834b029c02041638a8214aa0afc165038e060209ec24d088a1062093c13d034a06440b141258642049c1134115858e18b2089c115022607d200ac3f50a6a1c7c00a81238cc20d9433940c5801e146a049c0c5035e0314221809302460d643988437076e0f7a062c359018a0aac0af835902460c2c092879f076e19d433780930cba025c328415f86b2057c062c3190d8e024c19480c500f9057e155835902460f94092828d075e1e7c1db81bb05b214ec29283cb068a057a146c35905190f96007807c875f024c32f865b06b20e5c09183af04d210f41db82cb0ee10f8e1de87d087bf003c1ebc3af075a0c1c04b851a82470d6409143d181b6173a1e3c3a50c450df6237809a856f1b1415b409386b20cc40428093048a01f2133c67703ca19c2091c26702450d761ca8770840b0df410240b381660c4a0d7c44306ba06ba05ac0b503390e461dc8390878b112433943c3888a1c1a0c1c03703050ed62c685bf0bde1a4a1d9c5890b7617ac34940c98192086c1d987dc817b072c05e42898cbe183c14486350ce2188c32983e1001508b611686d0876706e410243af801e00421d6c00f0a01002613580088737000c1cd42bb80060aea0f8c00303e10ea6204851e85d30b8417443a180061b3a168c1d705a1081e03582068737101c37841e580060792024c003009108fe001823e83bf07340ef434787d21af213ac2750e790b261648346871f082c3a04071859201c2169c2d307690e261c48672871b09e40c1438b88be14a21c4c6370caa189405e8610870708843c340ef81de19ca1c0c17d03390d9614d8654860f003c27840658e3e1c040324231880608c2049c33301260c4a0f5c40d060d042e02786768213042408581ea860f073423b42438e3e1c9418340a5814a0ebc12184b886c7003c277434785b601c217bc2f704050d0e0558312840f019c034820b040d08c612081cd04610c2e007852685970bcc3244289851218d2128c32704a1093e0dd824e85431c7c29087668513194c32f86230ce202f4307424f8cee194c32f824f0ce109de1ca824f87720a2211bc62b029e186210ac3630c4508261dc867e809f0d1432d4023809e008c042832106d20c3a103c17f05c2081a08cc6c50f9900c60008630805f00bc018870481e308c408c80f083bf100c11b417d812200ba027c04f00461074093841707120934127827704f2056c191803706fa05f2077c1c90c7d01ce1d282c680df1a0c163404f80de0e2410a828f0046077c0778127069e0c2c150804f012a082403982ca860b055c0f4407380e60c6c1b2830507da14d41a18346860b0b9c182412783be03bc093830e86f3000c3974237848208da1b4c331024e0cd2171c1cd05c5049e093809284130df410443658cde19d433d864307360b1439d837086871c7c12c83650c7d0b2e33e834305950d96394837086c7053c31a435b841607aa1a6c4450e250aa633a867b055218ca082c31b020904d618f8319064a04d21a3c2e70a6a14cc38086d5085a)) (q (ReplayFast.packedGroup 6 0x10e2d785bb0086167c01484a7029e072c05e85610b65010e01f85af0b760c9411285a7032e168c014814f094e1b0438f86a30b6500fe22285af0b8e16ec1d280d709ce148c0118766807b0fd436280d68043100c2078668802f00842fb80170ba600f42f9838704521bf40314021802e174c01e85f3070e008400b85d3007a08a42f9403d807a0d3c16c853b09d214f438c85eb0bbe01d403b807b007e0ad42f182a506320c8c18f80bb07a100fe03a807b05360adc16c403d80ee01ec29b836c807709340fc4017802e050c01e85f3004600ec0c2403d81ca005a01dc38b0085005e03c85d7007a016401f8057007601541da805900ae015401f803b007a0ecc00b8735016d01e607485f3054e03a42f980790046010a03cc0790b9e026403a807701a901e607485f3007a016401f8057007601541da807900f602bc2ef85e300460f4c291850f0eb617aa074c0e90bee00f402c803f00ae00ec02a83b500f201ec1cb80aa81d303a404c807500ee0b6429e871901ba173c126821f03d103a6074845d0bed03a601e8059007e015c01d8055076a0b6429a870103de08ec3d440e582860b64361818481ab127c06e40c5806e0312047c04b0dc5022608c83f480971c94120878b011e0cac044804b00061d22025c08f09a21c0412087a90806012c16382cf01ca0d0400c846b096a03a419787b2811f1c0404480730822075c06a82d70296075c208870101120b1c1d284030482035402587a909a2023a06ac0030551023e04780f903be03a409f80d50965023e00c8701058e0e942018241059e012c3d480e509a20734229846b092e128c25a84d902aa03a4047813f01e103a62018241039a08cc0ef81ad01d101ce04985650e0201ca044c0f50e4a022207ac3450e0201cc32c40e581ca02641a285e301ea1e3c2f940e58e4a039207ac725048207343d283450bc60c4c14782d90a7613a408340e584821e0a062c67f0ce60e94062853b0a4a19f432a87670ec214d438084e90e3e06a4179867f074a17ec2cc80f706e2076c0c882930696026c22684dd02e20ad416e813a81570b6436583d4813f0bb41dd835c812b03ec07f80dc8083152c2878572806f19e404a80410cfe008c339833b0cd600dc3128655072e1d9c29185210a1e02dc31b822100c90106005866b0cc217ec2cc85cb0cf2008c0d282b1070e189432a867305e60e5422286c10c2200d402085190a46091c1e781bf0382070c0548637016e144c38c84eb013e0ad405d82a50e8a0c72054c4450442093413e827505090106312850f016e18dc3a28040812b0c0407287688063019c0ce40238062008c0548221045202541ce8443088a0f1433f86370a72189204ac0a90456008c10b8229044200c41db8131028207c404a833b051102a601186fd004200c437980f4812b025421f8789015606f4399831502ad00c61dc80310216108405482b9077200c433b81810c3e14e41e2418180461be2054c02304421bf405440eb83860eac3b040a98772042c018c00b02e600c419b819a80630ac4011c0a90772008c05480eb06421ac432083e906420e1c020803082e70ee433240eb8152066c054802300160ee419b86648153008c1db80a90f1203460d5815e81070bcc05b85130a2a13ac26387cd01861f2c04140a98152008c005866b066e1d1435840b9834202e4131807e815319e41e283870046002c33583370cc219541798625064202a431b80b70a2613ac1a6861101a200d422b40a986420102011c0a902e60ee405486770762008c113804e815302a42e0867681530e1c0c086690ca608241dd82f3066e197c0c38523052a183c31186710bee16540548321070603ac31a821505c602dc2b0851509ca131c3e680c301070afc14c8082830f188c338850f016e060c31a4181870e12140c084430676198c15e8207035d060e190838283030ee42e4417380160ec401182270263024c072c00b01e90046008811681b710141dc82468173093405c81e881b3087c072409f81b2036c04f813104d9043e08787cc82971c94352411b8496046c0b94125872219da064c125019210840a58632824b152c38b81d50842049414e8626824b00cc300854f0a0e1534292854b0a1e18bc30983a50842175c2d38575000a18a41b98767029a0f041df84230071032631783a506760324092862c82ff0d3c17741778e3e0dc4147822682df083c0bb415f86be05fa0adc0030e1d055e0dc838482730984131800e826b0a6c1d0875502a205243ef82cf0ead04a609482ee8267050c3af412d829205bc1ee83e10485030616380c1046102ae21f843880cf02ac03340a7814e019a00ec03305f20072090c62302e6194a079c60f0c46092c32940a181421c82075c4430d5d02e614280b904fd03261638138817306dc0404095887e0fda019c21b064a1f8434082ab006604b406440338a9200ca048c78100cd00de01b8069870e1be2026c327032900de0b18010803b0e1c10c803702421b9c0cc815a8023019c1c3822900d200740c1822900220e1c0ad804d017200dc0af80f3001d0076033835705560bfc00e40698452019c0e3870704e61e6c122800f05e20d5c00ec13506650046033800b012603d40ab8069003a0244370800b049e024c1a2801080d3002c04983870d9201a40dd8223034a08ec0f3827904e2) (ReplayFast.packedGroup 6 0xcec31a40018022017c000834d0002001c1a28659074a0b2c0a28037006600c401183a8800301bc1f58001007e024c010833b00f5000616580110002001c005806b015202e40df802b0ab614941ea83930279000600080110442196c1cb84750a4201940f040118072000403c8011001611141e18021000a0bcc19b862b0c32196411b80830a46008c14b408387b6143c232857303ba0e4c3eb4011800e00e404181630021020e01c8007068a18ac30c85390cb101e6049807900f7003c00340798072045a039c16d024d01060ba876680730c8401c800705021ac40188041001f03440074039807201a6049833b004100e601b800100d200141f480310066032402584e505e600e429c86090642043c000403980020bcc02585210a0610442b885ff0c3a038c1e383c1084610941df80c107aa062401c400180021924037c345000e002c19b802080030c8400087870452185c3278443070601bc068807a80df18a400382bd0c99000601b800100bf088437e8321070e0dec072401d86a6031a000c62900be1114003806f0dfa0004018801d0c9a14e430b406f8c52017c22280070096155c26580d50fb1017e31483210d5e1bec0188229053d0146049802080830a7401b403f806e19f2016c41d04760382010c02d0cd20084316804b00a100b601680d10cd605cc01680d10082199c33580d7069e00b6007866b0c96198c02086670cca05cc179835c801f11040d5800e804319940108083007e00b4335815f0882003e21d82690e62003a016c0410cce00b401080030b0a19a41cb806f010614d429d85330a7a19ac0d787010a4a1a24283815f01da1ea418f86070176192c3b3876107760ef40c981d300f200e40fa811d00a900fe02086670042000c2c280730cd2017c1cb806f02ba14ec299834b0692149434481650c96186c0758767007e0eec04d86ea80e70084041825b0cd5017e020802d004219a40378535035e1c043d4823b010619ac1e480cd008b0874048402d804200b4041866a805b096c022864b0cd200b4020866705b214f4283853b0a4a14d43808315062e0d3c0d185850d760e5c3d487670ec204bc0d783bb0326036401c8606808b00b40d18585008a19a403783970a6a14ec380852509d206bc1a5834901da181c325807900be0bcc3b3876109ba02bc1dd80c2805b0aac2f4864b0196033c30d802d00e6087c053813680e7010433382a507ea14ec2748072819f087433180cf0082199c33482d90a6a019433140cf8082199c126874103d2019c0a180490cad01ce2d086068043037431e80410cce000c039816702d219ac010803b049a020403f825303ee02fa03fc20b00fa1bb413d80cf00fd0086010866881bb18f4132866b0082199c0fe8253000601bc29986d5017e1992039c0090a12010433386e30cd203740b380730c5a0086010836a81bb0104333850904ca19a4047862c81af1eec1bc40838082199c25f86d70f79014629a806e8043008407686068043186c325802102860144124835b0132020a028c61b0c9600840288158804300d4020866705b214f438c85330daa082c208800303da008404c824b01ba02ec1b387390cd610b412982028163082c09c827b00fe047c17b40838082199c105811a80df010416c8666806300c431d83450c8a002c05840318062189c03786150c72190401180df0c7d00c6110803100df0e1c37c863b068a0f0c322404d85560cfa003c00700de093c33f400780d2013410b86fd0106001c1bf820081070134190816106390136026865305e6188c190860f00de19fc32280830442039415280d681cb0e0418e408381061912026c04d00661914128808380de0a7433f406f804619dc0d280e50ca601bc30787090c4619c404980410b2a061c28c824705820c841c180830c69039604981ae80df024c14a81ae80a70934029841c808301040378669087e0a2c33180e5008201bc334825b0c5a03c430d406f80461994331806f01d2195a037c04100de060c316406f8cca198c1d280e50c3601bc05b40f18cca053c12f80b68083198c07a8669074a039430d80f10c5a010408a40f18c9600dc07a866901e2195c33183a501ca186c2c282510c0e05dc01a82f309ca140c29082b50ece03ac11a82a505ba05fc01c40f581e2195c222866500461c8c072861b0cc618b406f864a81e3198c332802301d3025c32540e5878601a40d740df872a0a8405b40b9842200ec22280a902f602e202bc4df00ad035e01a82b509c61b5434480d582560b1203dc1290d4101b6276805880c309ac03640098012057a021c02300c1009603d833d0085005e01280170269020e00b8082818f009400b8108803f005c012801e817b009400b818a815f005c22640a5802e0094052409b802e009407e408d804a005c063407b804a07ca006c025002e003203cc017013500e60128017007101de01287de80eb005c012880a80c7009400b80de80bb00942254059804a005c3424057804a005c2394055802e00942374043802e119a01fc0170d2100f600b8756805718ec11682c48053005c012800303a607241628259068e017416f808d0f710096012803d0b85009601f87070b5e16ec012802b0b4600a419085b305360acc272871f0eb616fa014c03f0b5e16ec39385a70052129c38f80430b56085c37d81cf0b65))) (q (q (ReplayFast.packedGroup 5 0x3c00b80010ce6006c01d814303ca19e200dc001002a000400b824d003606c4308401b8002191c339801b0c4a0b6429986890a7613a429280030caa0bcc01a82b501120a1c33c839503ca027c1f180570155006e0298017802e006c00086730c6e19e41ca823f0222189200bc0010c6e18441fa8535005a1c9415f8016805b000431b83f50a6a1c7c00d8673000619e40c680b7051e189403983e1005a0c4c3cb80708037000431b864700d614d42998689031a00543398679051e1c7c05b83950e4a072c2cc80e10caa0a64081801a804b0ce401280c0802f198429a871f0ce616640918655002e028200dc2f30396000c3b980ab036602bc0a8819303b900060008003000a082c00d802f0cda0fd429986d5013a02fa017c005049a000400d816f0076050c16c81e50a6a00bc32d4029836a020200dc0010036001401d824d02b2066405882ab00020014126803b003605640cc807f04a6069410582d902b614cc1a786d5063e011c05a401b800200141c7817d0dc1001600280010006006a002c00500521824317865905b214cc36a858900061024013825d039a078c03a4029800a0b6429986d50a6a000c0d281e3004e097402c84ed0092000c16c85330daa09740f1802700b213b429a87250e3e006403d80a300ee00a43054049800618c4024805a80f7196c0cd82a300b501de0e68075847208f403a40058006001400082d90a661b5402382530e95018e11780be805f1c7c017400180ee069400182d90a6a14cc36a808303c60d440008641017e016c276806280030b6429986d504b2011c20480b3069e000203bc1f701dd01ce0f5853280e304040fd40298e3e00a40bc84f7000604b403b84d903a201ec18481d9074100f61cf814d06e500a63b1803c8037044400240018a6a14cc36a8689068e00a405d80d30001006600d801906e9008e01180970055016e1d1871f06de01c406d4049831e18c201ec179007900be1b98049005d015e03981710dd60ad412b8057027501361d381528043013405c80210646016c063404d810e0082023c04707360d3c05c8021010a0c340268312818f0214189406785e6067a030c76700550136191806700b5002603080090099030e01b83950015029e053860e8183102c15d40bd865a1aea003c051001e001a010c331004102e61998020814b0d2405240a985ce0492053c1210061024e07980308123099c018408380f20b3203dc01b0179000600082ac80f3000412a406f80020c6a035c0010209017e000826e807300043104037800219d2019c0010c8500c6000867a80570004328402380021972008c0010c65002e000866e800f) (ReplayFast.packedGroup 4 0x12e034802880230014005801100520e9401f804b0a42010c03040018002029a02cc0010189015e000809280a700040484049800207fa023c001037501060d282e48077069426c403980021652018c1a5046500be0008676805b00043224029800200c2012c0010c1d0086000865e8037000433f40198002194a007c0010ce1001e0008622800b000400c8005001e001a00cc005000e0b6429a804b05b214d438f8019000a001c00082d90a6a1c7c0288003037619dc1b9801b02f205241f08024803700040398676800b000400d80050041008e011800305b214d4299871f07461b5400086710cee07fc05480db08b602fc0d682db0592047403640238676000415182090ced0086047867e803718dc31782d90a6a14cc38086d50002069431a85750006009c00e81e3014a0a0a007c08f0ce1000600d8001001e01bc01d8143000600fc00580c30086008200dc00100060044005801b0072003c01f8043006e037c01540018002003c01f80230066030c00b80368047003c000800b003600fc011824d0076050c02180c3006e11843bf825300fe00a40fe40238002006c02f4021808200aa00dc053001e000401f8043006e002c0118001007e006c03c821302c2039a00dc001007e00dc000800b00561ddc1a783510041005e033802a8003)) (q (ReplayFast.packedGroup 3 0xd400f80950776026c01840098022005400c8001005a074c0b5800f05b214f428385330d1214ec292853500a2000c01d82f3017a016c089802f008e014c04f83d500aa06440e24001800a0024106800504161bb40fe807d0176057402b813300010056008802300350046034800300220b6429a87010a661b541d18041002900462cb82d90a6a1c7c380810d0a661b54008823b00060164022804b0106009c00e4045802208ec0228004809700140b78005041607e41ad81430132012c056864d0c3a046c304404b8c9e182c08d861e808301040f0804f00c6022a008c2d90e060102002c0050096004202dc1b30521) (q (ReplayFast.packedGroup 2 0x1c001800b007e010c01582f301c600142904009800200da003c0010051001603280048007082c0024001800a004400c800f05b214f438c85330d1214ec292853509a21c7c00a8001005a074c028803900060024003803b05ea0bf417d804d004200bc0238053009200f40a3800d051e01740468013004a) (ReplayFast.packedGroup 0 0xe0cec02880010012011c01f8003002e00ca001c0010012))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h28 h29 h32 h44 h46 h48 h52 h56 h58 h64 h96 h100 h105 h107 h112 h113 h115 h122 h125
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
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u110 := (R u46 Z2329 46)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2474097 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1370 u89 89) u123 123),(R u57 Z3110 57),Z4016⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1637 96),Z3422,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u46 (R u6 Z651 6) 46),Z2117,Z3756,(R u46 (R u6 Z651 6) 46)⟩,⟨Z1002,(R u115 (R u113 Z2636 113) 115),Z3917,Z1002⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z1414 96),Z3211,Z4045⟩,⟨Z437,(R (R (R Z1742 u97 97) u100 100) u114 114),Z3491,Z437⟩,⟨(R u71 Z721 71),(R u107 Z2252 107),Z3827,(R u71 Z721 71)⟩,⟨(R u70 Z1103 70),Z2761,Z3944,(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 Z261 6),(R u29 Z1488 29),(R u96 Z3294 96),(R Z4072 u117 117)⟩,⟨(R Z496 u43 43),Z1866,Z3566,(R Z496 u43 43)⟩,⟨(R u1 Z804 1),(R u46 Z2339 46),Z3866,(R u1 Z804 1)⟩,⟨(R u56 Z1170 56),(R u56 Z2815 56),(R Z3970 u117 117),(R u56 Z1170 56)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z1565 96),Z3341,Z4122⟩,⟨Z574,Z1979,Z3651,Z574⟩,⟨Z903,(R u107 Z2427 107),Z3896,Z903⟩,⟨(R (R Z1293 u28 28) u58 58),(R u57 Z2928 57),(R Z3992 u100 100),(R (R Z1293 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z1374 u89 89) u123 123),(R u57 (R u29 Z3118 29) 57),(R Z4025 u114 114)⟩,⟨(R u1 Z377 1),(R u1 Z1647 1),Z3433,(R u1 Z377 1)⟩,⟨(R u70 Z670 70),(R (R Z2141 u44 44) u58 58),Z3763,(R u70 Z670 70)⟩,⟨(R u6 Z1060 6),(R (R (R Z2699 u100 100) u114 114) u120 120),(R Z3925 u114 114),(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1419 96),(R Z3232 u64 64),(R Z4051 u100 100)⟩,⟨Z451,(R (R Z1772 u43 43) u51 51),Z3510,Z451⟩,⟨(R u71 Z729 71),(R (R Z2275 u100 100) u112 112),Z3832,(R u71 Z729 71)⟩,⟨(R u7 Z1120 7),(R u56 Z2767 56),Z3948,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1518 96),Z3318,(R Z4102 u100 100)⟩,⟨(R u107 Z510 107),(R u6 Z1912 6),Z3572,(R u107 Z510 107)⟩,⟨Z854,(R u48 (R u46 Z2343 46) 48),Z3875,Z854⟩,⟨(R Z1212 u120 120),(R u115 Z2850 115),Z3976,(R Z1212 u120 120)⟩⟩,⟨⟨(R u71 Z309 71),(R u96 Z1570 96),Z3376,Z4138⟩,⟨Z578,(R u48 Z2016 48),Z3656,Z578⟩,⟨(R u115 Z942 115),(R u48 Z2444 48),Z3901,(R u115 Z942 115)⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 Z3012 57),Z3998,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1405,Z3158,Z4031⟩,⟨(R u65 Z396 65),Z1695,Z3441,(R u65 Z396 65)⟩,⟨(R u7 Z688 7),(R (R Z2167 u105 105) u122 122),Z3780,(R u7 Z688 7)⟩,⟨(R u6 Z1069 6),(R Z2722 u49 49),Z3933,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u29 Z1450 29),Z3237,(R Z4058 u117 117)⟩,⟨Z466,(R Z1822 u52 52),Z3519,Z466⟩,⟨(R u48 Z746 48),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3854,(R u48 Z746 48)⟩,⟨(R u7 Z1129 7),(R (R (R Z2800 u114 114) u117 117) u120 120),(R Z3956 u100 100),(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 Z279 70),(R u96 Z1523 96),Z3323,(R Z4110 u100 100)⟩,⟨Z521,(R u70 Z1938 70),Z3591,Z521⟩,⟨Z863,(R u48 Z2385 48),Z3879,Z863⟩,⟨(R u57 Z1226 57),(R (R u56 Z2883 56) u64 64),Z3980,(R u57 Z1226 57)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1617 96),Z3384,(R Z4151 u114 114)⟩,⟨(R Z602 u5 5),(R u56 (R u48 Z2025 48) 56),Z3697,(R Z602 u5 5)⟩,⟨Z963,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3905,Z963⟩,⟨Z1322,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z4006 u117 117),Z1322⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1410,(R (R Z3206 u122 122) u125 125),Z4037⟩,⟨Z421,Z1705,Z3469,Z421⟩,⟨(R u7 Z700 7),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3805,(R u7 Z700 7)⟩,⟨(R u70 Z1095 70),(R u56 Z2757 56),Z3937,(R u70 Z1095 70)⟩⟩,⟨⟨(R Z190 u100 100),(R u29 Z1454 29),(R (R Z3259 u123 123) u125 125),(R Z4065 u100 100)⟩,⟨Z473,Z1852,Z3546,Z473⟩,⟨(R u96 Z777 96),(R u48 (R u46 Z2331 46) 48),Z3861,(R u96 Z777 96)⟩,⟨(R u71 Z1153 71),(R u56 Z2808 56),Z3962,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 Z287 7),(R u29 Z1547 29),Z3333,(R Z4116 u114 114)⟩,⟨(R (R Z551 u28 28) u44 44),(R u7 Z1968 7),Z3620,(R (R Z551 u28 28) u44 44)⟩,⟨(R (R Z894 u81 81) u114 114),(R u107 Z2420 107),Z3883,(R (R Z894 u81 81) u114 114)⟩,⟨Z1277,(R u57 Z2921 57),Z3984,Z1277⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1628 96),Z3390,(R Z4161 u117 117)⟩,⟨(R u46 (R u6 Z642 6) 46),(R u57 Z2074 57),Z3712,(R u46 (R u6 Z642 6) 46)⟩,⟨(R (R Z977 u28 28) u52 52),(R (R Z2567 u52 52) u58 58),Z3909,(R (R Z977 u28 28) u52 52)⟩,⟨Z1348,(R (R Z3100 u122 122) u123 123),Z4012,Z1348⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1371 u89 89) u123 123),(R u57 (R u29 Z3112 29) 57),Z4017⟩,⟨Z368,(R u96 Z1638 96),Z3424,Z368⟩,⟨(R u46 (R u6 Z653 6) 46),(R u46 Z2122 46),Z3759,(R u46 (R u6 Z653 6) 46)⟩,⟨Z1003,(R u115 Z2639 115),Z3918,Z1003⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1416,Z3228,Z4046⟩,⟨Z440,(R (R (R Z1743 u97 97) u100 100) u114 114),Z3495,Z440⟩,⟨(R u71 Z723 71),(R u107 Z2253 107),Z3828,(R u71 Z723 71)⟩,⟨Z1110,Z2762,Z3945,Z1110⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u29 Z1490 29),(R u96 Z3297 96),Z4074⟩,⟨(R Z500 u43 43),(R Z1874 u5 5),Z3568,(R Z500 u43 43)⟩,⟨Z845,(R u48 (R u46 Z2340 46) 48),Z3868,Z845⟩,⟨(R u56 Z1176 56),Z2820,Z3973,(R u56 Z1176 56)⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1566 96),Z3372,(R Z4133 u114 114)⟩,⟨Z575,(R u71 Z1999 71),Z3652,Z575⟩,⟨(R Z921 u51 51),(R Z2432 u112 112),Z3897,(R Z921 u51 51)⟩,⟨(R Z1294 u58 58),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3993,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1402 96),(R u57 Z3122 57),(R Z4027 u117 117)⟩,⟨(R u1 Z379 1),(R u1 Z1649 1),Z3434,(R u1 Z379 1)⟩,⟨(R u70 Z673 70),Z2158,Z3775,(R u70 Z673 70)⟩,⟨(R u6 Z1063 6),Z2704,(R Z3926 u114 114),(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1420 96),(R Z3233 u64 64),Z4052⟩,⟨Z457,(R u115 (R u107 Z1789 107) 115),Z3512,Z457⟩,⟨(R u71 Z730 71),Z2276,Z3833,(R u71 Z730 71)⟩,⟨(R u7 Z1122 7),(R u56 Z2768 56),Z3949,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 Z276 70),(R u96 Z1519 96),Z3319,(R Z4104 u100 100)⟩,⟨(R u107 Z513 107),(R u46 (R u6 Z1923 6) 46),Z3574,(R u107 Z513 107)⟩,⟨Z856,(R u48 (R u46 Z2345 46) 48),Z3876,Z856⟩,⟨(R u57 Z1220 57),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3977,(R u57 Z1220 57)⟩⟩,⟨⟨(R u71 Z310 71),Z1578,Z3378,Z4139⟩,⟨Z580,(R u56 Z2017 56),Z3658,Z580⟩,⟨Z951,(R u48 (R u46 Z2450 46) 48),Z3902,Z951⟩,⟨(R (R Z1318 u89 89) u122 122),Z3052,(R Z4001 u114 114),(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1406 96),(R u46 Z3178 46),Z4032⟩,⟨(R u65 Z399 65),Z1696,Z3443,(R u65 Z399 65)⟩,⟨(R u7 Z691 7),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3782,(R u7 Z691 7)⟩,⟨(R u6 Z1071 6),Z2753,Z3934,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u29 Z1451 29),Z3246,Z4060⟩,⟨Z468,(R (R Z1823 u44 44) u52 52),Z3521,Z468⟩,⟨(R u48 Z752 48),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3858,(R u48 Z752 48)⟩,⟨(R u7 Z1130 7),(R (R (R Z2801 u114 114) u117 117) u120 120),Z3957,(R u7 Z1130 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1534,Z3325,(R Z4111 u100 100)⟩,⟨Z527,(R u70 Z1941 70),Z3593,Z527⟩,⟨Z866,(R u48 Z2390 48),Z3880,Z866⟩,⟨(R u57 (R u29 Z1229 29) 57),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3981,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨Z315,(R u96 Z1622 96),Z3385,(R Z4152 u114 114)⟩,⟨Z619,(R u56 (R u48 Z2028 48) 56),Z3699,Z619⟩,⟨(R (R Z973 u28 28) u52 52),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3906,(R (R Z973 u28 28) u52 52)⟩,⟨(R Z1344 u28 28),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z4009,(R Z1344 u28 28)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1411,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4039⟩,⟨Z424,Z1707,Z3470,Z424⟩,⟨(R u7 Z704 7),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3806,(R u7 Z704 7)⟩,⟨(R u70 Z1099 70),Z2758,Z3938,(R u70 Z1099 70)⟩⟩,⟨⟨(R u6 Z255 6),Z1481,(R (R Z3260 u123 123) u125 125),Z4066⟩,⟨Z474,Z1858,Z3550,Z474⟩,⟨(R Z787 u112 112),(R u48 (R u46 Z2332 46) 48),Z3862,(R Z787 u112 112)⟩,⟨(R u71 Z1155 71),(R u56 Z2809 56),(R Z3965 u114 114),(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 Z293 7),(R u29 Z1549 29),Z3335,(R Z4118 u117 117)⟩,⟨(R (R Z552 u28 28) u44 44),(R u7 Z1973 7),Z3635,(R (R Z552 u28 28) u44 44)⟩,⟨(R (R Z896 u81 81) u114 114),(R u107 Z2421 107),Z3884,(R (R Z896 u81 81) u114 114)⟩,⟨Z1286,(R u57 Z2922 57),Z3985,Z1286⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z1634 96),Z3413,Z4165⟩,⟨(R u6 Z647 6),(R u57 Z2081 57),Z3713,(R u6 Z647 6)⟩,⟨Z990,(R u115 (R u113 Z2623 113) 115),Z3910,Z990⟩,⟨Z1353,(R (R Z3101 u122 122) u123 123),Z4013,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1372 u89 89) u123 123),(R u57 Z3116 57),Z4021⟩,⟨(R u1 Z370 1),(R u96 Z1639 96),Z3425,(R u1 Z370 1)⟩,⟨(R u70 Z664 70),(R u46 Z2124 46),Z3760,(R u70 Z664 70)⟩,⟨(R u29 Z1009 29),(R (R u115 Z2645 115) u123 123),Z3921,(R u29 Z1009 29)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1417,Z3229,Z4047⟩,⟨Z443,Z1746,Z3498,Z443⟩,⟨(R u71 Z726 71),(R u107 Z2259 107),Z3829,(R u71 Z726 71)⟩,⟨(R u7 Z1116 7),(R u56 Z2764 56),Z3946,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z271 70),Z1499,(R u96 Z3303 96),Z4075⟩,⟨(R u107 Z504 107),(R (R (R Z1901 u69 69) u97 97) u117 117),Z3569,(R u107 Z504 107)⟩,⟨Z847,(R u48 (R u46 Z2341 46) 48),Z3873,Z847⟩,⟨(R Z1184 u32 32),Z2821,Z3974,(R Z1184 u32 32)⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1567 96),Z3373,(R Z4135 u117 117)⟩,⟨Z576,(R u71 Z2002 71),Z3653,Z576⟩,⟨(R u115 Z931 115),(R u48 (R u46 Z2437 46) 48),Z3898,(R u115 Z931 115)⟩,⟨(R (R Z1295 u28 28) u58 58),(R u57 Z3000 57),Z3994,(R (R Z1295 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1403,(R u57 (R u29 Z3123 29) 57),Z4029⟩,⟨(R u1 Z383 1),(R u1 Z1655 1),Z3436,(R u1 Z383 1)⟩,⟨(R u70 Z676 70),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3776,(R u70 Z676 70)⟩,⟨(R u6 Z1065 6),Z2710,(R Z3929 u117 117),(R u6 Z1065 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1421,(R Z3234 u64 64),Z4054⟩,⟨Z460,(R (R Z1820 u44 44) u52 52),Z3515,Z460⟩,⟨(R u71 Z732 71),(R u46 Z2277 46),Z3835,(R u71 Z732 71)⟩,⟨(R u7 Z1124 7),Z2770,Z3950,(R u7 Z1124 7)⟩⟩,⟨⟨(R u70 Z277 70),(R u96 Z1520 96),Z3320,(R (R Z4106 u100 100) u114 114)⟩,⟨(R u107 Z516 107),(R u6 Z1924 6),Z3575,(R u107 Z516 107)⟩,⟨Z858,(R u46 Z2354 46),Z3877,Z858⟩,⟨(R u57 (R u29 Z1223 29) 57),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3978,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1579,Z3380,(R (R Z4148 u114 114) u117 117)⟩,⟨(R u29 Z590 29),(R u56 (R u48 Z2019 48) 56),Z3663,(R u29 Z590 29)⟩,⟨Z952,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3903,Z952⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z4002 u114 114),(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z1407 96),(R (R Z3180 u58 58) u64 64),Z4033⟩,⟨(R u65 Z405 65),Z1701,Z3445,(R u65 Z405 65)⟩,⟨(R u7 Z694 7),(R u107 Z2201 107),Z3783,(R u7 Z694 7)⟩,⟨(R u6 Z1073 6),(R u56 Z2754 56),Z3935,(R u6 Z1073 6)⟩⟩,⟨⟨Z161,(R u29 Z1452 29),Z3247,Z4061⟩,⟨Z469,(R (R Z1824 u44 44) u52 52),Z3524,Z469⟩,⟨(R Z760 u32 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3859,(R Z760 u32 32)⟩,⟨(R u71 Z1142 71),(R (R (R Z2802 u114 114) u117 117) u120 120),Z3958,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 Z285 7),(R u29 Z1545 29),Z3328,(R Z4112 u100 100)⟩,⟨Z528,(R u70 Z1950 70),Z3596,Z528⟩,⟨Z868,(R u48 Z2392 48),Z3881,Z868⟩,⟨(R u57 (R u29 Z1235 29) 57),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3982,(R u57 (R u29 Z1235 29) 57)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z1623 96),Z3386,(R Z4159 u117 117)⟩,⟨(R (R Z627 u69 69) u93 93),(R u57 Z2070 57),Z3701,(R (R Z627 u69 69) u93 93)⟩,⟨(R (R Z975 u28 28) u52 52),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3907,(R (R Z975 u28 28) u52 52)⟩,⟨(R Z1345 u28 28),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4010,(R Z1345 u28 28)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z1412 96),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4041 u114 114)⟩,⟨Z431,Z1710,Z3472,Z431⟩,⟨(R u7 Z706 7),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3823,(R u7 Z706 7)⟩,⟨(R u70 Z1100 70),Z2759,Z3940,(R u70 Z1100 70)⟩⟩,⟨⟨(R u6 Z256 6),(R u29 Z1486 29),(R (R Z3263 u123 123) u125 125),Z4068⟩,⟨Z477,Z1860,Z3563,Z477⟩,⟨(R u1 Z795 1),(R u48 (R u46 Z2333 46) 48),Z3863,(R u1 Z795 1)⟩,⟨(R u71 Z1156 71),(R u56 Z2810 56),(R Z3966 u114 114),(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 Z294 7),(R u29 Z1550 29),Z3337,Z4120⟩,⟨(R (R Z553 u28 28) u44 44),(R u7 Z1977 7),Z3642,(R (R Z553 u28 28) u44 44)⟩,⟨Z898,Z2424,Z3885,Z898⟩,⟨(R (R Z1291 u28 28) u58 58),(R u57 Z2924 57),Z3986,(R (R Z1291 u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1635 96),Z3415,Z4166⟩,⟨(R u46 (R u6 Z648 6) 46),(R u57 Z2083 57),Z3742,(R u46 (R u6 Z648 6) 46)⟩,⟨Z998,(R u115 (R u113 Z2624 113) 115),(R Z3915 u100 100),Z998⟩,⟨Z1356,(R (R Z3102 u122 122) u123 123),Z4014,Z1356⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1373 u123 123),(R u57 Z3117 57),Z4023⟩,⟨(R u1 Z373 1),(R u1 Z1644 1),Z3427,(R u1 Z373 1)⟩,⟨(R u70 Z667 70),Z2126,Z3762,(R u70 Z667 70)⟩,⟨(R Z1027 u5 5),(R u115 Z2682 115),Z3922,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1418 96),Z3231,Z4048⟩,⟨Z450,Z1747,Z3509,Z450⟩,⟨(R u71 Z727 71),Z2265,Z3830,(R u71 Z727 71)⟩,⟨(R u7 Z1118 7),(R u56 Z2765 56),Z3947,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z272 70),Z1500,Z3317,Z4076⟩,⟨Z506,Z1905,Z3570,Z506⟩,⟨Z849,(R u48 (R u46 Z2342 46) 48),Z3874,Z849⟩,⟨(R u96 Z1194 96),(R u115 Z2849 115),Z3975,(R u96 Z1194 96)⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1569 96),Z3375,Z4137⟩,⟨Z577,(R u71 Z2003 71),Z3654,Z577⟩,⟨(R u115 Z933 115),(R u48 (R u46 Z2439 46) 48),Z3900,(R u115 Z933 115)⟩,⟨Z1312,(R u57 Z3003 57),Z3997,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1404,(R u57 (R u29 Z3124 29) 57),Z4030⟩,⟨(R u1 Z386 1),Z1693,Z3437,(R u1 Z386 1)⟩,⟨Z686,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3778,Z686⟩,⟨(R u6 Z1067 6),(R Z2721 u49 49),(R Z3930 u117 117),(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u29 Z1430 29),(R Z3235 u64 64),(R Z4056 u114 114)⟩,⟨Z463,(R Z1821 u44 44),Z3517,Z463⟩,⟨Z739,(R u46 Z2283 46),Z3837,Z739⟩,⟨(R u7 Z1126 7),Z2771,(R Z3955 u100 100),(R u7 Z1126 7)⟩⟩,⟨⟨(R u70 Z278 70),(R u96 Z1522 96),Z3321,(R (R Z4108 u100 100) u117 117)⟩,⟨(R u107 Z519 107),(R u46 (R u6 Z1925 6) 46),Z3589,(R u107 Z519 107)⟩,⟨Z860,Z2382,Z3878,Z860⟩,⟨(R u57 Z1225 57),(R u56 (R Z2882 u52 52) 56),Z3979,(R u57 Z1225 57)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1586 u93 93),Z3382,(R Z4150 u114 114)⟩,⟨(R u29 Z599 29),(R u48 Z2022 48),Z3684,(R u29 Z599 29)⟩,⟨Z954,Z2560,Z3904,Z954⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z4005 u117 117),(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z1408 96),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4036 u100 100)⟩,⟨(R (R Z417 u89 89) u105 105),Z1704,Z3446,(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z697 7),(R u107 Z2214 107),Z3803,(R u7 Z697 7)⟩,⟨(R u6 Z1076 6),(R u56 Z2755 56),Z3936,(R u6 Z1076 6)⟩⟩,⟨⟨(R Z189 u100 100),(R u29 Z1453 29),(R (R Z3258 u123 123) u125 125),Z4062⟩,⟨Z472,(R (R Z1825 u44 44) u52 52),Z3545,Z472⟩,⟨(R u96 Z771 96),(R u48 (R u46 Z2330 46) 48),Z3860,(R u96 Z771 96)⟩,⟨(R u71 Z1144 71),Z2806,Z3961,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 Z286 7),(R u29 Z1546 29),Z3331,Z4114⟩,⟨(R (R Z550 u28 28) u44 44),(R u7 Z1967 7),Z3613,(R (R Z550 u28 28) u44 44)⟩,⟨Z882,(R u107 Z2419 107),Z3882,Z882⟩,⟨Z1269,(R u57 Z2919 57),Z3983,Z1269⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1626 96),Z3388,(R Z4160 u117 117)⟩,⟨(R (R Z630 u69 69) u93 93),(R u57 Z2072 57),Z3708,(R (R Z630 u69 69) u93 93)⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z2566 u49 49) u58 58),Z3908,(R (R Z976 u28 28) u52 52)⟩,⟨(R Z1346 u28 28),(R (R Z3099 u122 122) u123 123),Z4011,(R Z1346 u28 28)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z1413 96),(R (R Z3210 u110 110) u122 122),(R Z4043 u117 117)⟩,⟨Z433,Z1718,Z3488,Z433⟩,⟨(R u71 Z717 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3826,(R u71 Z717 71)⟩,⟨(R u70 Z1102 70),Z2760,Z3943,(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 Z257 6),(R u29 Z1487 29),Z3291,(R Z4070 u114 114)⟩,⟨Z480,Z1864,Z3564,Z480⟩,⟨(R u1 Z798 1),(R u46 Z2337 46),Z3864,(R u1 Z798 1)⟩,⟨Z1163,(R u56 Z2814 56),(R Z3969 u117 117),Z1163⟩⟩,⟨⟨(R u7 Z295 7),Z1553,Z3339,Z4121⟩,⟨Z556,(R u7 Z1978 7),Z3645,Z556⟩,⟨Z900,(R u107 Z2425 107),Z3886,Z900⟩,⟨(R (R Z1292 u28 28) u58 58),(R u57 Z2925 57),(R Z3991 u100 100),(R (R Z1292 u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1636 96),Z3417,Z4167⟩,⟨(R u6 Z650 6),(R Z2086 u43 43),Z3749,(R u6 Z650 6)⟩,⟨Z1001,(R u115 Z2630 115),(R Z3916 u100 100),Z1001⟩,⟨Z1365,(R u57 Z3106 57),Z4015,Z1365⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474097 ok2474097)
