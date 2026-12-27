import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304359002361) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 917511) (lf 12013854883) (lf 12013854883)) (lf 17114341567) (lf 990912328639266970)) (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 15704850472) (lf 129205167055019) (lf 129205167055019)) (lf 14430101703) (lf 140202833862863)) (node (node (lf 47830433718291) (lf 3424599) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466515) (lf 14630649946) (lf 1466515) (lf 1466515)) (lf 7449747535) (lf 7449927751)) (node (node (lf 4093878293) (lf 1089543) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 990910679573217428) (lf 1144045712696787118))) (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 1572881) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728433) (lf 68725718556701)) (node (node (lf 663569) (lf 3260715) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (lf 118761216065732) (lf 53332690051153)) (node (node (lf 31337759301653) (lf 3490145) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973625493) (lf 139653278580836) (lf 101716973625493) (lf 101716973625493)) (lf 16040845519) (lf 7584129065)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 122609976533143) (lf 1720498))) (node (node (node (lf 1122439) (lf 3227913) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 917521) (lf 127004935774371) (lf 127004935774371)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 14631305306) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167016493206) (lf 5704933395) (lf 68726792429613)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 15101272277) (lf 2072701))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168319113) (lf 125354526933016) (lf 101716168319113) (lf 101716168319113)) (lf 117111747289283) (lf 69825498701855)) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914660876304) (lf 136353669906516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7315628109) (lf 1876069)) (node (node (lf 102815008776339) (lf 3375485) (lf 102815008776339) (lf 102815008776339)) (lf 12416524441) (lf 1744981) (lf 69826572574823)) (node (node (lf 8264866511433774596240) (lf 1572871) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401697964) (lf 104576584825608357357961242) (lf 69826438225983)))) (node (node (node (node (lf 548871) (lf 141304358969537) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 16912449543) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 53332555817037)) (node (node (lf 1695889) (lf 3359011) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 87421443301523) (lf 3391835) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538930286643) (lf 125359358771296) (lf 33538930286643) (lf 33538930286643)) (lf 7449731143) (lf 15973802182)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550665770) (lf 1761367) (lf 7584211025))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595545760) (lf 139103322218715)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 117660227125306) (lf 15906250925) (lf 15906250925)) (lf 118761216065672) (lf 12986944728738600452128)) (node (node (lf 10330428896601853558792) (lf 3228003) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 828761849185206420) (lf 138553901154406) (lf 828761849185206420) (lf 828761849185206420)) (lf 62128917192781) (lf 131407546245291)) (node (node (lf 4228112411) (lf 14630821978) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 999917878962077846) (lf 17181909208))) (node (node (node (lf 9739988966106397196292) (lf 3244301) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 16912449553) (lf 11745419427) (lf 11745419427)) (lf 13624729795) (lf 9298167940976811344028)) (node (node (lf 12013756563) (lf 3162431) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 1917120) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 9445746397716005191888)) (node (node (lf 7969822190145161560200) (lf 3506547) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 6107586627) (lf 130307900350637)) (node (node (lf 53328528793625) (lf 17046741118) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 14564368537) (lf 14020088513050138345532))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 828759099802173576) (lf 136349643374616) (lf 828759099802173576) (lf 828759099802173576)) (lf 15369609413) (lf 69825364451407)) (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544912) (lf 123159664394326) (lf 864788446912544912) (lf 864788446912544912)) (lf 15906480331) (lf 59930162520101)) (node (node (lf 837756402579759250) (lf 3473789) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 1531274456545771540) (lf 69826438291503)) (node (node (lf 1335331) (lf 14362001415) (lf 1335331) (lf 1335331)) (lf 9298023808193998979228) (lf 122610379350227) (lf 14093884496544365527102)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224555201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 10200743953) (lf 55528894341157) (lf 55528894341157)) (lf 17114325167) (lf 68725718605901)) (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 117659824472116) (lf 7315234859) (lf 7315234859)) (lf 14027382981) (lf 140202699579551)) (node (node (lf 118208171548823) (lf 3178845) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661720085) (lf 136354475212896) (lf 33538661720085) (lf 33538661720085)) (lf 14027448519) (lf 130857387475110)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 12617996332616565440534) (lf 1007715))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 121510733455517)) (node (node (lf 3422724115) (lf 3424565) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50033081278531) (lf 141302345490653)) (node (node (lf 84122774184073) (lf 3424615) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416606359) (lf 16913350780) (lf 12416606359) (lf 12416606359)) (lf 123709085573325) (lf 130857723322538)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 136903762043093) (lf 140754200232120))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 92369177608216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 1826911)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 17047224446) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 9445746397715736690848)) (node (node (lf 50031738707987) (lf 3408249) (lf 50031738707987) (lf 50031738707987)) (lf 1405189058262794264) (lf 14295916739) (lf 139104127590573)) (node (node (lf 106113677910173) (lf 10200743943) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138605) (lf 136904298930329) (lf 141304224653501))) (node (node (node (lf 253969) (lf 3424537) (lf 253969) (lf 253969)) (node (lf 1342097980676988962) (lf 102265856147496) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1630279) (lf 105784551419033653416149022)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 14362214486) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 15839568068)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 119311307530437) (lf 131407411994799)) (node (node (lf 2886000675) (lf 15033171975) (lf 2886000675) (lf 2886000675)) (lf 1432179320012783646) (lf 121510733439131) (lf 141304358887615)))) (node (node (node (node (lf 1204359) (lf 1157564758855778496) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 12080021521) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744825) (lf 53332555767837)) (node (node (lf 1187857) (lf 3457321) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 126455917625396) (lf 7315365933) (lf 7315365933)) (lf 14027382921) (lf 9371954918371161129118)) (node (node (lf 14429708439) (lf 3342687) (lf 14429708439) (lf 14429708439)) (node (lf 11363464594523139899412) (lf 15705342052) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 8121098343)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 12617996332616565440534) (lf 811059))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 10847144904496058220550) (lf 15435874321) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 3422773267) (lf 3178809) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 129206509478091) (lf 141302345490641)) (node (node (lf 119307817394327) (lf 3285391) (lf 119307817394327) (lf 119307817394327)) (node (lf 12013854871) (lf 17046683760) (lf 12013854871) (lf 12013854871)) (lf 1728595) (lf 1941613)) (node (node (lf 10671579287) (lf 1917061) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 123709622509721) (lf 8389615675))) (node (node (node (lf 368645) (lf 3293455) (lf 368645) (lf 368645)) (node (lf 2751766537) (lf 116558433779736) (lf 2751766537) (lf 2751766537)) (lf 11953940561512599404548) (lf 53332690001999)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3506553) (lf 120407194837147) (lf 120407194837147)) (lf 16711622837) (lf 14430134419) (lf 1135037413930401964)) (node (node (lf 106113677893785) (lf 12080021511) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472861) (lf 52233044189211) (lf 140754468831420))) (node (node (node (lf 385031) (lf 3244315) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 12027736546106338197510) (lf 123710025195679)) (node (node (lf 7822122132367603810436) (lf 3490133) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 123159932829786) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3506559) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 121510599237829) (lf 140203773452463)) (node (node (lf 11208532131) (lf 15435874311) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 120410684874907) (lf 140754602934462))))) (node (node (node (node (node (lf 286725) (lf 141304359002337) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1106032) (lf 12013887651) (lf 12013887651)) (lf 140200686117039) (lf 999919527894007962)) (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 11275206696) (lf 129205167022243) (lf 129205167022243)) (lf 15503843527) (lf 140202833862815)) (node (node (lf 47830836387863) (lf 3473751) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 136354072559706) (lf 12550824099) (lf 12550824099)) (lf 5302214727) (lf 61029808365639)) (node (node (lf 6241361941) (lf 139269) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 972894631594852500) (lf 1144045712428351662))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 1573009) (lf 125905692598437) (lf 125905692598437)) (lf 141300197695649) (lf 105180088500219139439820828)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 139650057355316) (lf 15906218155) (lf 15906218155)) (lf 972891882010476680) (lf 53332690051105)) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996881045) (lf 15705358438) (lf 103915996881045) (lf 103915996881045)) (lf 8781650092566125297862) (lf 8120999977)) (node (node (lf 4228128799) (lf 14362001413) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 999917878962176198) (lf 2039929))) (node (node (node (lf 1237127) (lf 3326217) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 1187952) (lf 11745435815) (lf 11745435815)) (lf 13356277955) (lf 139103053717661)) (node (node (lf 14161191059) (lf 3506491) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 15033958496) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 141302345441489)) (node (node (lf 7969822190145161576596) (lf 3359091) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954029718) (lf 6107619411) (lf 13429734148748914294828)) (node (node (lf 14966841503) (lf 16912449541) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 136904298930389) (lf 1711436586065690716))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 126454038577176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840311491) (lf 52232909938767)) (node (node (lf 86321931657363) (lf 3195211) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783081) (lf 138552693194836) (lf 106114751783081) (lf 106114751783081)) (lf 14027432139) (lf 7315693667)) (node (node (lf 120407194820755) (lf 3391869) (lf 120407194820755) (lf 120407194820755)) (lf 16711622825) (lf 51132995625029) (lf 69826572574799)) (node (node (lf 8265006124671624773776) (lf 1572999) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401697948) (lf 104576584825608357357895706) (lf 1720444884832075870)))) (node (node (node (node (lf 286739) (lf 141304358772929) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 16912539772) (lf 55528894275619) (lf 55528894275619)) (lf 17114325179) (lf 68725987057755)) (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 140202699612367)) (node (node (lf 10268893331) (lf 3440987) (lf 10268893331) (lf 10268893331)) (node (lf 31339638579221) (lf 126458870415456) (lf 31339638579221) (lf 31339638579221)) (lf 7449862223) (lf 15973802150)) (node (node (lf 12684861595) (lf 10200743941) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550665754) (lf 52232641470535) (lf 7584210993))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 119859250413626) (lf 12684992677) (lf 12684992677)) (lf 118761216049288) (lf 1585320401457250336)) (node (node (lf 10330428900450345598984) (lf 3260771) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 846776247694688404) (lf 139653412798566) (lf 846776247694688404) (lf 846776247694688404)) (lf 12396644407632502292496) (lf 130307900137643)) (node (node (lf 6375596059) (lf 15033171973) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 999917328870719638) (lf 17181909176))) (node (node (node (lf 9740061023700435124228) (lf 3260685) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338427555) (lf 16912621692) (lf 127005338427555) (lf 127005338427555)) (lf 14161600707) (lf 9298167940976811278492)) (node (node (lf 14161240211) (lf 3277119) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 1572976) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 8302034753247350751392)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 6107586579) (lf 139104127639757)) (node (node (lf 53328528777241) (lf 139271) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 136903762026649) (lf 14020088513050138345532))) (node (node (node (lf 1679517) (lf 3326231) (lf 1679517) (lf 1679517)) (node (lf 828759099802157192) (lf 138548666662936) (lf 828759099802157192) (lf 828759099802157192)) (lf 15369674949) (lf 69825364451359)) (node (node (lf 117108525670547) (lf 3457359) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 7315693605)) (node (node (lf 981871590655615122) (lf 3506557) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 1531270608053633044) (lf 13503521126143398363182)) (node (node (lf 2617548835) (lf 14362402902) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 122610379350219) (lf 1720444884026638398)))) (node (node (node (node (lf 1204357) (lf 141303956119745) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325151) (lf 68725718605853)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 119858847760436) (lf 3288703013) (lf 3288703013)) (lf 14564253893) (lf 9371954918371161194702)) (node (node (lf 14429659287) (lf 3277149) (lf 14429659287) (lf 14429659287)) (node (lf 11363464596172608782372) (lf 138553498501216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966989007) (lf 7584145509)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 1540282755446358038) (lf 1007699))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 15033573472) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 1812127763) (lf 3473717) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 15704997946) (lf 1433647) (lf 1433647)) (lf 1486230763086635074) (lf 123710025179345)) (node (node (lf 101715094462613) (lf 3457383) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819308711) (lf 17047568510) (lf 12819308711) (lf 12819308711)) (lf 15101206735) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 119311441764505) (lf 140754200232120))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 53332690034775)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 117661971955796) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 9445746396616225063072)) (node (node (lf 10404224882845128286226) (lf 3424633) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526453) (lf 14295916691) (lf 1135037413930598604)) (node (node (lf 123705863954589) (lf 10201653272) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 16711884953) (lf 141304224522429))) (node (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 12886278184) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 15839568036)) (node (node (lf 2214830107) (lf 3408255) (lf 2214830107) (lf 2214830107)) (lf 106115288604825) (lf 119311307530389) (lf 140203773485263)) (node (node (lf 6644097059) (lf 15033491552) (lf 6644097059) (lf 6644097059)) (lf 1432213954964602910) (lf 121510733373595) (lf 141304358756543)))) (node (node (node (node (lf 1335431) (lf 1157563659344150720) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 139273) (lf 3162411) (lf 139273) (lf 139273)) (node (lf 90673421238059478307651620) (lf 15704948788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564253833) (lf 9371954918370892693662)) (node (node (lf 7895918115861830975622) (lf 3375457) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608667668) (lf 15301738596) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 7584145449)) (node (node (lf 8117414157133615939732) (lf 1572869) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 119311441748167) (lf 679987))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 15436226662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 5570256915) (lf 3227961) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 123710025113761)) (node (node (lf 88520954912905) (lf 3309935) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819161239) (lf 138555109113976) (lf 12819161239) (lf 12819161239)) (lf 5839167571) (lf 68727060930661)) (node (node (lf 12819095707) (lf 917509) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 16711885015) (lf 8523833435))) (node (node (node (lf 368669) (lf 3326223) (lf 368669) (lf 368669)) (node (lf 3825606697) (lf 117657945423896) (lf 3825606697) (lf 3825606697)) (lf 13758931139) (lf 69825498701911)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 126458065109076) (lf 62125695672361) (lf 62125695672361)) (lf 7315529805) (lf 6913024067)) (node (node (lf 102814874558611) (lf 3539321) (lf 102814874558611) (lf 102814874558611)) (lf 12953526441) (lf 14698569923) (lf 9298226494919463764140)) (node (node (lf 123708011454621) (lf 12080701492) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971885) (lf 51133398278171) (lf 140754468700348))) (node (node (node (lf 647175) (lf 3277083) (lf 647175) (lf 647175)) (node (lf 129205167038635) (lf 123156577386536) (lf 129205167038635) (lf 129205167038635)) (lf 13893165251) (lf 123710025162959)) (node (node (lf 7822230218758660702340) (lf 3539285) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (lf 5436465227) (lf 1892455)) (node (node (lf 2214830101) (lf 3539327) (lf 2214830101) (lf 2214830101)) (lf 9150449853405299277976) (lf 119311307415701) (lf 1144045712696983758)) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 999920078253867210) (lf 1153061708313116862))))) (node (node (node (node (node (lf 155655) (lf 141304359002305) (lf 155655) (lf 155655)) (node (lf 801734203301724323) (lf 16643981319) (lf 801734203301724323) (lf 801734203301724323)) (lf 140200686117023) (lf 1810525)) (node (node (lf 1302673) (lf 3293473) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 15503909063) (lf 122610245099727)) (node (node (lf 10256524826167014998022) (lf 3490135) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 13208364209366475784230)) (node (node (lf 85837127663781805736280084) (lf 1187845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064487963) (lf 990909030104334484) (lf 7584211053))) (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 7121298999747529801888) (lf 123709890978005)) (node (node (lf 1319057) (lf 3457325) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 12886425658) (lf 11879686309) (lf 11879686309)) (lf 114362498449544) (lf 1585320401457348688)) (node (node (lf 31338296188951) (lf 3162467) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163571364) (lf 15435956326) (lf 846777897163571364) (lf 846777897163571364)) (lf 1712209) (lf 8121098281)) (node (node (lf 6375612447) (lf 14362386518) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 999917878962176150) (lf 25233924152))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 16643981329) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 9298167940976811344076)) (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 15302393956) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 141302345441441)) (node (node (lf 7969822186296669536392) (lf 3391859) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465551376534) (lf 5839151171) (lf 139104127639781)) (node (node (lf 8191210140627843104918) (lf 16912523388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 123709622493337) (lf 1711436586065690684))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 792726454291169416) (lf 15704719384) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377182403) (lf 69825364451415)) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 139652204838996) (lf 106114751766697) (lf 106114751766697)) (lf 13758980293) (lf 6778806341)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (lf 16711622809) (lf 51132995624981) (lf 69826572574767)) (node (node (lf 8265006124671624741008) (lf 14227767303) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401632412) (lf 104576584816600607743361050) (lf 1720444884832075838)))) (node (node (node (node (lf 548883) (lf 141304224751841) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 17046683655) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 53332555816989)) (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 12886376500) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 140202699612319)) (node (node (lf 118207768879251) (lf 3490139) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661834773) (lf 15705309280) (lf 33538661834773) (lf 33538661834773)) (lf 100949364644900102929465414) (lf 15503769766)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 94905178115550791936065562) (lf 52232641470487) (lf 7584194641))) (node (node (node (lf 303109) (lf 3293443) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602264933327044768) (lf 121510733455565)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 1585320401323032608)) (node (node (lf 10330428900450345582600) (lf 3309923) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 846777897163456660) (lf 1917040) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396716465226540220432) (lf 131407411765419)) (node (node (lf 4228112407) (lf 15033475168) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 123709622509781) (lf 140754200232120))) (node (node (node (lf 11342651529) (lf 3293453) (lf 11342651529) (lf 11342651529)) (node (lf 15503515811) (lf 17046683665) (lf 15503515811) (lf 15503515811)) (lf 14161633475) (lf 9298154428528259072156)) (node (node (lf 7748434236364146507923) (lf 3309887) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 16644571256) (lf 11745452199) (lf 11745452199)) (lf 1053962173398212802) (lf 9445746397716005191840)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 14430150867) (lf 139104127639725)) (node (node (lf 10625473221738958618640) (lf 1187847) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021037) (lf 16711950553) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3375385) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 13134568224772871192612)) (node (node (lf 981886983818403986) (lf 3539325) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 12544200348022960848916) (lf 140203773485287)) (node (node (lf 2885984291) (lf 14630469639) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 122610379350171) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335429) (lf 1157564759124410592) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 11274616849) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751483038) (lf 53332555767885)) (node (node (lf 1695919) (lf 3260711) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 123157382692916) (lf 7315267629) (lf 7315267629)) (lf 13356277897) (lf 8265145767599913156766)) (node (node (lf 10671546515) (lf 3342685) (lf 10671546515) (lf 10671546515)) (node (lf 11363464596172608782356) (lf 139653010145376) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040730831) (lf 8121016421)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 1540278906820018198) (lf 1007667))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 15301640209) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 3422740499) (lf 3506485) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 12483166266) (lf 4228259887) (lf 4228259887)) (lf 113813212455107) (lf 141302345490649)) (node (node (lf 119307280507029) (lf 3309933) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819259559) (lf 16643981424) (lf 12819259559) (lf 12819259559)) (lf 15101206733) (lf 129758144315562)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 15101272279) (lf 8523849851))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 3288670245) (lf 102264782405656) (lf 3288670245) (lf 3288670245)) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 46732801122323) (lf 3195205) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 6913040483)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 14698602707) (lf 1135037413930598572)) (node (node (lf 106113677910169) (lf 11274616839) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472885) (lf 9150593986187843240088) (lf 139104127525053))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 138552827412566) (lf 1482931) (lf 1482931)) (lf 15906611405) (lf 15369535652)) (node (node (lf 1946378261) (lf 3441023) (lf 1946378261) (lf 1946378261)) (lf 136902151184553) (lf 121510330785989) (lf 140203773485231)) (node (node (lf 6644129827) (lf 15301640199) (lf 6644129827) (lf 6644129827)) (lf 12953575611) (lf 122610245066955) (lf 140754603065566)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744801) (lf 68725987057693)) (node (node (lf 270353) (lf 3195179) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 12080513076) (lf 11879686315) (lf 11879686315)) (lf 14564237449) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3408225) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 136354743648356) (lf 103916265447589) (lf 103916265447589)) (lf 14966972615) (lf 8121016361)) (node (node (lf 1302559) (lf 1572997) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 119311441748119) (lf 1666398938913718322))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 1916945) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 14228652116) (lf 7449468971) (lf 7449468971)) (lf 129206375243971) (lf 141302345490593)) (node (node (lf 101715094446217) (lf 3408241) (lf 101715094446217) (lf 101715094446217)) (node (lf 104465954128038) (lf 139654620758136) (lf 104465954128038) (lf 104465954128038)) (lf 6107603027) (lf 68727060930637)) (node (node (lf 14966579355) (lf 1089648) (lf 14966579355) (lf 14966579355)) (lf 11658617006051033448476) (lf 14564384921) (lf 8523833403))) (node (node (node (lf 630813) (lf 3195157) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 119856968712216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14295802051) (lf 53332690001951)) (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 15705210964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 6913024035)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 12953526425) (lf 14698569875) (lf 1135037413527748780)) (node (node (lf 123708011454617) (lf 12482723847) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971869) (lf 104576584825608357357961290) (lf 139104060407996))) (node (node (node (lf 385055) (lf 3490077) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 14430036163) (lf 140202833862871)) (node (node (lf 7822230220957683957892) (lf 3359063) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532083) (lf 126458467762266) (lf 1532083) (lf 1532083)) (lf 5436465223) (lf 7449927779)) (node (node (lf 4093911069) (lf 57349) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 121510330671253) (lf 1144045712696983726)) (node (node (lf 12013838499) (lf 1916935) (lf 12013838499) (lf 12013838499)) (lf 12953575599) (lf 999920078253867162) (lf 1153061708313116862))))) (node (node (node (node (node (lf 286727) (lf 141304358969569) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 53332555817045)) (node (node (lf 1433745) (lf 3326241) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 140202699612375)) (node (node (lf 10256777031044682629126) (lf 3359067) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 131407143297191)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 34638576115739) (lf 990910679573102740) (lf 62129856946257))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 118760544960648) (lf 1585320401457348640)) (node (node (lf 10330428900450345598996) (lf 3195235) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 846777897163571348) (lf 136354877866086) (lf 846777897163571348) (lf 846777897163571348)) (lf 62128917192783) (lf 131407546245323)) (node (node (lf 2080595991) (lf 14630469637) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 972895731106496662) (lf 141303956054201))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 16644186232) (lf 15503532199) (lf 15503532199)) (lf 14161584323) (lf 8265136760400524181660)) (node (node (lf 14161207443) (lf 3277117) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 15436611686) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 141302345375905)) (node (node (lf 7969822190145161576584) (lf 3424627) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 5839151123) (lf 130307900350669)) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 16711885013) (lf 1711436586065559612))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 828755251310133384) (lf 10201464856) (lf 828755251310133384) (lf 828755251310133384)) (lf 14295867589) (lf 52232909938719)) (node (node (lf 117108257235091) (lf 3260747) (lf 117108257235091) (lf 117108257235091)) (node (lf 797232803100295312) (lf 119861129461846) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832738507) (lf 59930162520133)) (node (node (lf 120409073868947) (lf 3441021) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 1531274456545771588) (lf 69826438291535)) (node (node (lf 8265006124671490523280) (lf 14228185172) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9298010295745849426076) (lf 104576584825607806998102042) (lf 1720444884831944766)))) (node (node (node (node (lf 548899) (lf 141304224751809) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 17046757502) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 68725718605909)) (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 4094009387) (lf 116560312827956) (lf 4094009387) (lf 4094009387)) (lf 8486466157489704943750) (lf 140202699579599)) (node (node (lf 10671562903) (lf 3539291) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286613) (lf 15033303136) (lf 33538930286613) (lf 33538930286613)) (lf 14027448523) (lf 130857387475110)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 94905178124557991190806554) (lf 1540282755446358086) (lf 13577312605488510795824))) (node (node (node (lf 565253) (lf 3326211) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 14630920282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9445602263833815416992) (lf 139103053766869)) (node (node (lf 1812111379) (lf 3391797) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 50032947060803) (lf 123710025212121)) (node (node (lf 88520954929301) (lf 3391845) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416606375) (lf 16644915320) (lf 12416606375) (lf 12416606375)) (lf 14027448525) (lf 130857723322570)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 14564384981) (lf 16711876792))) (node (node (node (lf 6198790635083801870468) (lf 3326221) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503581351) (lf 17046839422) (lf 15503581351) (lf 15503581351)) (lf 945866985711370435) (lf 9298167940976408625308)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 16913006716) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 9445746397716005126304)) (node (node (lf 50031738740763) (lf 3375481) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 14698586323) (lf 139104127590605)) (node (node (lf 10625756950164884652048) (lf 1187975) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100906021021) (lf 15101272217) (lf 141304224653533))) (node (node (node (lf 918828892453732484) (lf 3408153) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 98967321215016) (lf 32438613270563) (lf 32438613270563)) (lf 8412670172895966150788) (lf 69825364418591)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 15705227350) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 130307497435301)) (node (node (lf 981886983952621714) (lf 3359103) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614280873) (lf 1531274456545656852) (lf 131407411994831)) (node (node (lf 6644080675) (lf 14630838362) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 121510733439179) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 1157564759124213952) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 11275477032) (lf 99517145063587) (lf 99517145063587)) (lf 141300197744829) (lf 68725987057749)) (node (node (lf 927837191354318982) (lf 3408169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 125356405981236) (lf 7315234853) (lf 7315234853)) (lf 14564335815) (lf 9371954918371161194654)) (node (node (lf 14429642899) (lf 3318163) (lf 14429642899) (lf 14429642899)) (node (lf 11363446580124630417428) (lf 126459138850916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13893198023) (lf 6913040425)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 1540282755446259734) (lf 811091))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 15302008932) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5570601027) (lf 123709890928845)) (node (node (lf 5570224147) (lf 3522869) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 123710025179297)) (node (node (lf 88520954929289) (lf 3342701) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819259543) (lf 16912449648) (lf 12819259543) (lf 12819259543)) (lf 1008921229322190992) (lf 130857655943338)) (node (node (lf 14966595743) (lf 1916933) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 136904298930391) (lf 8389615707))) (node (node (node (lf 237573) (lf 3260687) (lf 237573) (lf 237573)) (node (lf 3825541157) (lf 12886147096) (lf 3825541157) (lf 3825541157)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 6778806339)) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (lf 12416622745) (lf 14430134467) (lf 1067481769849749676)) (node (node (lf 123708011454623) (lf 11275395112) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 1794139) (lf 140754468831452))) (node (node (node (lf 253959) (lf 3195163) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 117659019165736) (lf 102815948431523) (lf 102815948431523)) (lf 12027664488512300269574) (lf 140202833862875)) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 139652339056726) (lf 12550840499) (lf 12550840499)) (lf 8707854109071898132676) (lf 129757741613220)) (node (node (lf 4093878299) (lf 3473791) (lf 4093878299) (lf 4093878299)) (lf 136902151184537) (lf 121510330785941) (lf 140203773452495)) (node (node (lf 87650737709102135901454371) (lf 15301927012) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405487) (lf 122610245066907) (lf 140754603065534)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 141300197728441) (lf 68725718556749)) (node (node (lf 401425) (lf 3244331) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (lf 14564335753) (lf 1843297)) (node (node (lf 18143619768341) (lf 3440993) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 138553766936676) (lf 103916265447573) (lf 103916265447573)) (lf 16040714439) (lf 8121098341)) (node (node (lf 2214846491) (lf 14227767301) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 122609976631447) (lf 1728691))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 1917073) (lf 11342766243) (lf 11342766243)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 14362869846) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 141302345474265)) (node (node (lf 6789122479188201341064) (lf 3457393) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954128022) (lf 139654889193596) (lf 104465954128022) (lf 104465954128022)) (lf 5704933443) (lf 68727060930605)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 106115557187765) (lf 136903762043033) (lf 8255135803))) (node (node (node (lf 630829) (lf 3227925) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (lf 15369543875) (lf 69825498701903)) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 14227996756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315497029) (lf 13060754226330580041762)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 16711688377) (lf 8043744303020015894674) (lf 1957999)) (node (node (lf 7084274890716363292816) (lf 12483354682) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084401006900703232156) (lf 104575551798932480008470554) (lf 2089087))) (node (node (node (lf 647199) (lf 3178785) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 126455112319016) (lf 129204361715875) (lf 129204361715875)) (lf 15503777987) (lf 123710025162911)) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 15705260122) (lf 1466531) (lf 1466531)) (lf 6376005711) (lf 6913024071)) (node (node (lf 6241394717) (lf 1105925) (lf 6241394717) (lf 6241394717)) (lf 34638710399027) (lf 990910679573217476) (lf 1076488969238724782)) (node (node (lf 11476983971) (lf 1917063) (lf 11476983971) (lf 11476983971)) (lf 12953575583) (lf 999920078253801626) (lf 140203706269886))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x309641c88f8982320244078c1098470c5c610c8f9183f248c45a4c1d92ca23d260dc36f0f5d30664a78c1792e225ba60ac6870b55304e45081549803182c3e3423b8462049407f823b181626fc6008c0f981e266a608c9c70f6a270a607c35f06821eac17e880f132e1ee44e14c01846230044cb82fd06820d7c4cd4c0198023036456883d117a266c5ea899305da0d7c1a183eb0f560e2440783b31385302e39289ba981325fc0138c0786020bfc0124c05901e300e1af87aa98032f545fa899297ff0bb418b4bfd87122fee41e88bc97f30bf41a2898512fe1024203809697ef20143eb4bf585da2fce016802b062d2fc61af87ac97df12145ec4bed88d612aa5f5c7450fb108ee11d871b13752fa62e387a897cf24044aa897497cb215446ec94d11b92f760418bdd10a52f8e23586f68cc7150c33184750b1d2f861a98bd684770ae402c800312fa08ec5ee889097bf163c238870c97bb208c44e827097b714f42b54bd98a9a16bc2d34bb1976222ba5ebc3d5085d228643d882b114209c25eac2f506b20d025e9c3d50fb12f46242870c979f0bb41d98312979b13c40374bcb8332192c27384f50e692f2639e873f00c12f1e0768580978b11b42bd832b07a60f440374bb989ce2ee25e1c54d0b6216925dec51f17792f063bc851f012d2efe1418736977b0b5c04b439b87362c325ddc345067a0d9408d4bb989d21f5a5dbc79f072e17f25dac273074d2ece2b3847108a2113a5d8c96512a12ebe52f80db152924ce4a089329733033c2b4439b87362ebc58a4b878626081c37b4b7d8aa61e821cdcb9916260e6c5be8281050609ec51989f3135a1eec5c38af9098e131425f8b8d004a025c0378167060a18d45d64baf88162df41cd8b9916261cb43fb880515852e661cd8b7d05020a0c13d8a3313e626b43da87b7162a2be426384c5097e2e34012809700de2e640b38305081e06641d24bad874a070c2fe4b9987362df41408283146627cc4d687b50f6e2c5457c84c7174e00945c7c1670bf90e6e5be828313e626b45cc839b0f3e2e3457c87bb162a2e3c5cdc40b07492e465d088fc971f26b44f98b7d05060e6c5c68af90f6e2c4c5c7872f161e1d145848a3316ee2e64065815717221c7c5884b8f935a27cc5be828307362e3457c87b716261eec58a8b990e521db43ec8b0f17362c2a1cdcb7d07360e843d0439b971e0e6c3018af90f762c545d5c40b0ffd2e3e4f98a3317320e6c3018af90f762c545c1840f17510e6e5cc8b7d05020a0c13d8b8f15f21eec3db8b1516262e7c1cd8bab0fe61f6a5d5cb9917530bf41d24b9f8e521fbc3ec439b8e5e1f3c3fb839b0f412e3e51989f3135a18045d38b150f6a2c4c5c7863500dd2e665be8281050628cc4f989ad07322e6458a8b9f16261edc57c8b8d0c062e9e346868b012d2e7e5cc8b1516fa09ec51989ad079e2e545cf806e974b208c06a882100212e7e397876d161e2c2c5cd87d709e22e7a5d1c0d50ad12e8641e88f2973f1c4c3788b08973b20f447e858e9737200438c8b1097332df41cc828304f628cc4f989ad0f6a1eec5898af9079e01bc5c7c6330c022e362ae855b00492e16319806e96fb2df451989f3135a2e1458a8b9917061cdc5c683a9074e0c0c1828b8f00492e364f98a33170a2c545cc8b830e6e1cc45be89ad172a2e3458987b715f2131404b840d17160eaa5cccb85162a2df451989f3135a103c1d383ab0f3e0c0c1828025171a1cd45ca8b130f6e2be43468602972b0f3c5bb4b8d946626b426384bd15f21edc58983cf079a01ba5c2cb7d146627cc4d687b50f762c4c57c8b85098e2e1c1d48b8b86060c140124b878f6a2c4c1e78b86970b1cd45bb83cf0c6a0ea43cf860096fb28cc4f989ad170a062c5be816517122e0c58a87b5170e2c4c5bb873497131cc439b82af09d201ba5becb85031628cc4d68af917121edc5be4b85970a059c1828af907461eec2058b14970b28cc4f989ad172a05940af8b85004a0c0c1d18b8b0e621cdc5bb84c51626025c3da8b8c972b26b44f98af90f762c545ca802506062e5e20583a2972b2e5417e83a317162e3c39b4b9595f21eec58a840f17270bf41d14b85946627cc4d6816502be2dec2638b770e6e2c4c3da8b8497232be40b587bb0f6e063458a8b1310021f6a5c7ca3313e6131c2618af9012e1eec5c6c40d16292e2e0dd8a3313e626b416b80970ee6146c58a87350f6a1eec5898af902be2dda5c4caf90f6e2c4c3dd8b150e6a28cc4d6839303160f3403784b9171206f4398876d161e2c2c38c8b1110021fe25c4caf90f762c5451989f3012e1dd43984b87946626b43da87bb16262be41e684bf00dd2e1658a8b838eea1dcc04b4b8190a62dfe0308823108d2df65bb8b12903b20740084b7b898e1cd25bcc01100c220744ae884496ef1d343a5806e96eb131434585fa96e70bdc1df83a496e312142d14b6f88f62db6260844e96d70044041882112be214a5b4c85301052d9e3e18b65906a259a5b1c4450e5d2d861218097014602945098b5f86c2051a5aec5570ab200925adc2410e192d6608985a696af12145aac2470e192d4e5638b518e322b2a5a7c2250de92d3654c871915392d2e56d871915bd2d265a18b47963a2d16593871316692d0e5a18b170e322c6a5a1c7150e3e2c925a0c033017e06240b4808500dd) (q (ReplayFast.packedGroup 6 0xdfc1f58401138e196c63a89bf0fce31f64b7883d11e60d7c62e8c7b933e31e62e387ae98df31bc4564c758cb631e2639c55108ca12d4227437f9356266c0a5802d00560dfc4df835f18a60cfc4c982eb0f3e0bf460489970cc6270c1d9831718d722c441a89670f8e181430589a7136e131c300437f933600b401580290f4a25444ab8833106e22bc44c837f112a264c18d83ad085210ac1ad82d918cd0dfe4cd89ab06fe052c635899718db0bf419f841f074931ae63989c286ff052c1bf8c6b132630cc17582ed132e0f141d24c33805a00ac619437f80ae260c016802b000225f440287a5138e26ec4a789510cb620f4419896f115e1f9c3f182c30ec6020c42988951046264c43b831706360dfc0a94c5f9336071c02b898300021a7c0e7887f103e21d40a9815518da10044e3866518f626fc4098c75138600b462f8c5b179e264a63ac813005a00ac63a899305da317c18b4c7b8802271c1f58c798f4a30643f34c75902226141fe83d505ea0d4c217832506820a9412f82e698db266c016802b18da26fc1af881318a610a44c983ad18be0c6a636cc6d18ea270a63bc58f0a121f8a63ac99b18e700b444a899318622f3a638c7630fc531be41e896f0fcd31b64cd802d00562044635899305da30ca635c3d506a610a2634c2f5067e0d545fc4c6784ba263a632c3cb0749318e17e833e98c30c8c37b4c5f916a20e447c8c5d133e170c3d44c5d805e00ac62a4c5b86b21eaa62cc2250de5315e236806e98ab14ec2b54c5385ea0d6419f4c51906e22625cfc79d115a25c44a14b83986e26ca11cc2391346071c0a580ff130a25fc4cd8b9f1706271c3de87bb132e269c4db83f907ee155404b8c4f8d0a13143014b83930a25fc1fd8403080a265c04b87b90d1e270c4db880517061fd25cfcb9f138e1ef43da899713862ffe1e28ba8973f2ffc4d387bf0f6e265c4e189b7078a20141d387f9173e1fda626c4610afd0e1e3a8806e847308e41f589a3024a069c07f8057005a00ac000897d070e266c083835f112a219419f899310460bac18b8877116a055441c88f917b61fb44cf4c4b8c2e15ba622c3750f55310e41e896f0fc50e1e11c83eb024a069c07f8057005a00ac000897d137e266c083889510ca264c411887702a60e1c6194bff930a25fc2aa86870bfa180c2d581c50ffe112427385171706132a44bc96512c5224e2db883b90261ea211cc9a3112626fc0018125034e03fc02b800112fa041c431886510ce207c411882710fe229c43b885502a608e40aa47ed8b621eba3c5c363188508e602c8057130600b401580291076263c5ff89b31336073c11c89c70cae31144c982ed062e22b4457883d106625bc44b87ed04ba1e2c15b82de988b08e44e3898512fe260c0168029004e25f45ea8895049e09341ff8b5d012e13e424680830b4e16c44cf8bdb11e623d441e883312de225c3f682b704b908e61af880908020cfc1a1879f049e08e25ffc98f023a01644c1802d005600a437d8c45138e2ffc4d586571336312c4c982ed062e22b4457883d106625bc44b87ed04ba1d843b482de98970d7c4bf802705ea2f5444a82d304a2007c0fc832506520f4c20b80f9189316c43d64bff805a00ac2db8bff188f0d643d74c45838e25fc4cd835f1012100419f8343085a0bfc163825090770d8c41d89b31887091c1a08c0909162d5241dc057130600b4015897d1886271c4cd81cf0cae31144c982ed062e22b441e896f0fda1d9c41d4c45930a25fc4c1802712fa2f5444a8243047e0ffc5ae809709f2020c3b487ed12de20f44798bdb133e2f0c2d8851d0b4d2f6e017802b17b52ffe4c98bff115a20f44b787e50ec226ea621c3631336310640487aa987f0dac3d54c3d8a9a169a61cc5bb0f51303e1fd8b72912704940d380ff00ae00044be810710ca208c43b8153186e224c4d94c0d8cae1f9a449c89317f3302c4c7489585ea0d4c19f4893848e309c4c982ed005a00ac1238c0c91231c744c747fd8d1216aa15fc98312fa1e944a7883d12de1f9c3f2850b107508ee1128324847326144bf82390d1e1a4404b4239930a25fc2d5848d0e0e025c20287fc800704940d380ff046208ec0018239057e303c4df42bf8f2a263c1188c3c846f153c44a4003931e08c402b8003000225f41f582bf046e2244411887702a60e1c1c1834306c626fc0168c2713260ae66188312847303fc0d38125047608e44c78231005a00ac5fc89bf06c62f541a1834113260bac17e87ab132e224c18d82b9115a26cc41e870b12de1d7c3f887e5138d2fe607f81a7024a08ec4c78c3f05d608c402b8983000225f4613834513260bb44cb815317f2102c43b84f9138e208c42987a50106253c1608c38987f049411d898f046203fc61ec02d005630366138c34916f131c30148938766270c4cd8663901e1eaa15cc057130600b40158003000225f418d88ad107a22f447e8389057208dc44888931046209c43b885502aa198c04148958c4a17f241dc769010520ae41d88b6847308ec4c78231024a069c07f8057000600044be810710ca21a461388231056264c43b889502a6055411b82390f7e0ae461b89bf181a2fd261dcc2f11e930e641e896f0fc930de38c89ba986b264c619c317186322bc617c833185b25443d24c2b87ae01ba614cc190f49309e17a83550681) (ReplayFast.packedGroup 6 0x334c4c980ff005a00ac3d28951106622bc18b82eb18d60d02671cc670002262c1b08bf899c31ce43784cdf849a0d0266ec6530d4d336e31c8cd988d6161a669ccd318ce00044c58cd90f4a254441988f518ba17244cf4cd98002262c2de89a299ab30744a84cd399a6319c000898b01fe0bd419f8cd513461e944a8883311ea31744cf80f3028610744cd4cd581fe0bd41a0833f05a6319c66a899f187626144bf802f005615ac5ed8539134e169c2d286890a3a025a66bc2ab00dd3356000898b01fe03cc2a681450b0612542d34cd380020d5c4c54cd186ca1eb2667c3710f5533363e18cc3982e258265bc3650f55319e4df80011316174c3d7800106ca262a61acbe70b1d24be4aa890091972e442c7489992e223f2448cba10fc51bb61b882bf8ba61eba02bc5bf0f5d000607f8001137e32dc4488001137e03fc02b87a50dda271c15f899a8ddb1e543c8802d00561ef43da87bb132e270c4d389b7186a00bc01683cb0f4a254441988f5125e31744cf862f0fba1ce43a286ed135d21ce04183f110ae24e446548378c821f7202bc891000226fc08180ff1336015c4e387a5057f100444a8993005a00ac4a88833115e0c5c175833f06b62fe202bc99b005a00ac01480270f4a25444ac8833107222bc47a887318ba04b44cf805713260c5c5fa82eb132e2e6c1fa835b068a263c38e8723136626bc126846b0dea1bc4156822880af1e944ab88371132253c41e896f1336015c4c1802d005225f417a889506a60fac1a087e70fca1e2c118866d039e21fc40f8851057e020c4d982b7048e319a649c2f70f41224607f8001137e268c448899b069a30bc017802d005622bc47a8bf5062e265c3cd8b9b0ad60d6c4cf8c93131d32ae431895d10fd324e38e8cc2912300044df899301fe26ec38c8cab136513fe27f8c92857f0bd415f83eb067e0d544484cc397de26ca631c2e30849312e017802b1895304617b83bf0649216e48c8831810620c442d400180023044631486d971a1e82000c0ff19860004092886d1945330620089c7196b0fac3c54c6987660e2a436c347198e31a44c9899b1026203c5cd89ab1386265c1d9886c98d3331c62983eb1336204c40788091356270c4e3865b0f1625bc41e891b18d21a9a436ccb510d922f62a787a08003330c07f8001117a318a63ec5430ca6178245ec8bd1356204c4cd48bd99821e9c4cd880f10122e6c4e189c7132e196c45e8993112a0fac63e878a917b00b417683b3179e22b4458883d106a22f44b78967071a1f8c3e2826d0ebe1ce439889b696bb08fc5ae4c8d8aaa3232608cc111335332e17c87a0999323d44b2891c998f0d1c3d74cc591620e2c41a88c09987268c2dd8cc18ece266a5aecb5d0f4132fe2dd8766997b0f2c3ee4cbb82ce0eaa645c3d50fb51d9e1af87ae80071d9c3f1400181fe052c0008ba71335000600180ff0002322c4df4cb988d61bc2645cc8b196f0d3c1a6898f132631ee6138c6b848e2e0a5b2c401112900060a580ff00020fac629899313360d7c5cd833f132e0bac3cf8c090f5600b40158813101e26ac4e183b318d60c62411cb65116100060008003104631ec4e38ca31012266a65ac617193a3172659cb6511ed31ee00180011046328c41183471336204c40789ab1386196c3f3896f107a246c353861718f531a630b886d8b8e267a411c02b005204b4436883d12de208c631cc0313352e6e1fa8c6290ef091c385482785fa2e6a411c99b102620244d589c70f17196c3f340018006069c07f8057000225f44d1810710ca219c411882710ee21540aa878b18d226144bf898312fa322c1a7834d131e264c4cd8c27048e090c44a89b308020ffc4e3809709f2020c3b487e512de20f44798bdb133e12045ec4cb18d1e32be3bb87f498d30fac6348347069a0cfc17a899298d3000402b81a712fa041c432882310ee054c1c183eb000603fc64f8c69132532b62428708991700ac0148c8a99571c944c78c9b848e309a3c5c057034e00044be810710ca208c43b815502a6268c00180ff137e326c1f5838318a6264c64f83470692263c4cd878b13661eac409880f101226ac4e189c71376195c30587610d4e1f8c654cc171235327e016802b005204b418d886f991e21ba64dc9bf00ae069c000897d020e2194411887702aa054c433882710aa268c00180ff19360d1c64f87aa994f13ec2594ca585a6025a651c3470f55328641a891e993f260c4be899b1026203c40489ab1386271c4dd86570c161a9c48d883d12de1fa43b187650105327647c87c7107225aa5d0cba112dd326e017802b005204b44378871106620d445788f5123e2fd44c98c53193632642db85b11356267c303856e9937266c2008813101e271c4d589c30cae182c3534c9986b21eb264bc65f192b1aac649c5010fc532461b587ac991f25944574c8d8ce61692645c7a5025a32264ac8c87924621ca642c46b0de9320e24285a89903119c2bf4c7f906a254a43ac95d10e931d63f3850b0fc9317e17b83a486ff020c0aa88530473257c43b4003834e052c07f8125000608e44cd837f174f2e9c20083f5138e1ef44cb4ba7930a25fc62f89c30f6e1ee43da89a7132e271c17e83ab18da1fe41a282cd174d317e4c2897f17fe265c3de87bf138e26dc4d388050fee1fe43ba8ba686ff266c0e38c5f1356))) (q (q (ReplayFast.packedGroup 6 0x14f43578d6f1436288c3028d671aea284c6bcc0db1aef30ec2b44d75814a028c6b9c11306ba051a6b3c0a501460d1c1a68d669ae31cbc51f4d6f8d6217a45d98a229acf284c5f0c113028d2ece05380a517c117a60a0806700c6193c339864c8283022404285e902821a6a2f4c06700c617a432786770c9917a6042808902821a542f58a27145617a46b38d6f05fe291c3288605139e2624180802517661e945118347100a347a5d9c53b129e254441e883311fa23d45d9858e9adf342440087aa9adb11c45ce4d6b80ca26240fe82289ad30bd450d4d678bd21e826afc8ff12ca25125c8c58f1722159a6adc7131485050635781411445326617a87a08283357c5138a2b1ab6291c64c86510c0a05045098d67014e028c3d28347069a0d3c50d8a171a7e09ac51d82250e2a28da6b3c0a7014a254441988f512c6350406d8a1b06a610b421783f5075a0f5450f8a4b1acb1ee43e34d5d814e02941a38d0a828314ec05480a5014605040678d4111e620f447e8d5c9abf0224042806700c61ac434d864f100a288a650cca112a5356e044808500ce018c6ad86b10d3620043274d5b9a121eb26acc3ad0f8d354e18b88b5107320e447c8d409a130d7c5114c99944e181432880ff145614ec2c988fd107a23cc2b384510152028c25545e99456181405480a3011202144e7806700c626242f4864d0d3a191c6a988030d5e34246ad8c989aab22644a74c998152029405189cf1312326450981410186356264cca271aaa357c6a080db1932286a6afc8f3107a23f43288d5f144d355605380a5085e288a684c5e900ce018c32386af0c9a0214044869d1006354c3cf8a271456194430287d51aaa284c0448d091abe23f441e88f31aca343c50d4d65810e01941e582850e6a28fa64ccc9906aa291c50b8d638e4a290a6afc53b1abd35860428063019605aa6afc0a9014635762c784710951355e04289cf018e046a6aaca270152029405189cf131235546ab81411ab7031c6acc0250896111c2514d55945602940518d5506ae05226aac53b014a028c0678d41063e23cc0a3883d01fe35526abc0631312030c07e4d5591fa164a6a9c023003e17a403380630c8e19f42af4d519a121cba6a7c0ff18a535361d683129a9714ec2b34d01814e028c1b18d009a9315740b44d4788e212926a2c3630681350e1b787aa9a8314ec2b44d3f814e028c1a38d009a7b09343884d3b849a1c3269cc6290fb534de26586029a6b196c3f14d338a76185c2b48cb30f9534c61ac82f5064934be1a9842e9a5b151440e4d2b8a7e15045bc4d2985f20bec0124d2780c62624192832d05f603e2692c0cf065120864af882097032e040414d23814e028c1b1826a9a430dbc1354d1f814e02946858a229a3b035c18a4c5581b6315268dc6510bf9346642280609a2f029c05283471a2b0fd42124b6796ce254a689c3fb085534462dd85d31456284c687c53b103f036c2b4481d903e2072686c71f1485342e200842c989f036c18a493b8aaa313a3b5c0830ed6216448b893a9a131e842268cf30bde1f5a683c95d11c10f8e22284e508dd0f861f1806907c134162a785fc9a070d6c680c24704d130ae1ec8c2a99ff13bc27586f099fb092c3854cfb86b60cf267accf519f318f43a787d699eb0e1c67a4cf783b618fc3664cf58fae1f6431f8c2a99e72ee42644cf18e361214593475b89ea01bc31f875a99df16ec2e68ae899db13c42374ce9814a02a45158a330b6e1b42672caeb0e262bb263dcc370e9e1d4463d4cc18dea26c263dcb8500de30f61ec87da986f1f5c3ec83d71709302e2aa86030bf616ac062863502d12e1631a8b8497f310043fc4bd986e607740a34b8387aa0c9a5b0c4830e112d0e2d98c3c92ff25fc4c78c0b18cd25fe016802b18f6264c6338bd9134600044c5897f0b92267c62e88f9107222d407f8b6117f2173c4d5899b1736265c1768319075a23cc41e896f17060d0c19f8427048e097c6048b43174f117c37a4b8387d610044e387bd0f1525fe63d8bd913462fe4000898b009a03fc0138147028a063c4bf899f01fa317406080bf11e620f44b7899b03ba03fc4d5899b067e2e9c660497f8002262c07f804d17f20514073897f004e2e0c253845d004a30246754b8398ce00044c5804d01fe2fe40a3899b03aa2e0c4c2897f0906025c122826905961c2a5ecc0ff0002262c2de804d17f2051c0a2818f004e31ec5ec80fd0ab2169c24289b3186e319a635c3eb067d2f6607f8001131601342de8bf9028a051c4c2897f004e2f642a680e7090211f42d28025036e025c11e899b05c6098c0fe834097f300041b0898a96c3319c5fc8c6716c2267c635834701fe31ec4c9899b1736265c6748ce5134533ae11f834099d30bb4016802b18ba14ec47988f9107a20e447e88b506320ecc4e18811100a26ac4e389bb0cb61c644d98bdf848e2f7a672c00113160134635899b068e03fc2de814719ca10742d38cd38f3e0cfa63dcc6701fe31ea5b0cc6b068e319c000898b01fe334c000898b0b9231ac4cd83470002262c07f897f009a051c0ea841d067e0d0c3cf8c0916c2117423d84a30a1e113a673c2f506513396635899b068e00044c580ff009a11f40a38c09083a0cfa671c67b090216a2669c98f0696264c4cd82f5112a03cc20b832698d7319c5fc8ce318ce) (ReplayFast.packedGroup 6 0x15542d281170b46362e4c489cf0916362a326c989139e34a43d041778c9a28dc0bb8d0d9a1a291a6b8c0a90146273c04484a90956117424741779ae205dc3d447f3814e02941f587f29ae335c44078a229b4b02a405184a89ae305040548177014a018c033864b0da2193451786051ae237145234d71946e35c45218a2b0e2636926e2c64d1b87343451b4d7f9afe259a6b8c54314961edc51b806500ce201c521875d149e1cec33287c312c225c4483896f0bba1f8c256875f1ae136de120870a9b630fac19e4d7f92aa24042c74d579aae1e82423c4710e1228ea326c17700c6019c4238bc90c99356e05480a30e3235fc2544bed844a286a5e4c0a901462fb2423c847179228fa49fc941127d2f2604480670e8a1cbc26484450de1211e0bb808700ca018c4c489cf0112019c4238a471ab636c437886f30f522f24406864708ca15d426487a10e6a2e2c1424db1810e02243c08dab90021ea26adc7cf0f51211e0bb814101520294051806300ce211c3e786d117da191a5c8c1491425211e0bb8a2f0152028c30288471476356c5278cb9144e14f43788451095211c42428a2b0cca2e426adc6f102ee019c03180a5015205046ad846b0c8d356e40186d0983f36c42c74bd785f61e825e4c08900ce008c0fd84c90e692ece2a685a282ef36ac0bb85b5145523e647c8c1f06292616228856691eb356c51d48558e8a28fa0bbc177148e17346d54853814e02941b58bd68abf007c011855e82ef28bc6d586bf028205dc3328a4f0fea36dc51d88478e32290a422c855010505de6d58a2f0a86273404c89850c0a211452787bb17661e944a88953129e25944aa897111ea258c484897511fa17742f087e30fce163c2c982c30a1206b421d808310a6257c42388e31b86289c31c8a4b0f861f1c52181771791370e2b38da389a612ca5d9c845149e36ac35f8da31b860d345118bb31435368e1a38dab0d7e18145258da3144521166d586bf108a35766ae8a229b87173c50948459b5628bc2a186050f4a25444b288f5108a18e4513856708a2253c4b888fd0b1e11c405480a3094921165178543129e25c447e858f12a225944848963013226143028a4b0f6e1f0c3e385dd0bc213540bb82990a0610ec030884511c3257447084b29b5728bc03180670c8e192c2e48daa9b83020c42b893910d204126d5cdab0b8e291a6c0cb8b1b0136ee41a8a229b5736ec52781411b5536ee2bc86050b5e28cc32b8a131456150c6e08955123e25d46dd4dc18152028c6dfc9011a8e163a6ddc7bb0f16195c3f182c30a86273404c86a70d4a072427f808310a6257c4718dbb12a2253c4b28971121223f42ee858f09a210ec2594dbb814e02943c58db907d6286c51183d506a610926dcc34d0f4936de3b68a3e9b5b247c3564dab9b1a288a69fc34f1a7e285a6c6c80517f124864918920872f102c1cb4d618a9a2dc21cbc39705fa0e946b088bd8be21e821d0c79f098e2dec1d08602872f05044e7806700ca018c4c487d3117a1e7c5c582f7072e0fa4405864b0c06131c51f48bd8fa6019c03280631b1a0fa440588bc9b1b0efc51148bd8c9e22f432541418282288a6b0cd610f4135962e38d1f86ca1eba457c5390f4105066d58141106a291a41ec7390de520d640480a7014a10043f9c35f085905065218dad149636ac6c68605010a273c51187f30282284c41e8953106a259c5b2811b018a029c052840106a62dcc2128a1f075a359241ec0a701461e941a78db8906736dc50b41418fe6288c0a080a5014603cc1b485c902911fce50d87f3144636ac3028dad149636ec4a8883312c636f450f83fb0282029c05286250d6228bc21587b71ab11fce5118dab0c0a36b450d8dbb12a220cc4b187f312a620d448f88af129e20f447e8d8d14561944044808514661a5435385ed1496286c6de8a1f1a3e0d745098827075a1f1c3c987950b26047c18a4dbd8f720ecc3e34d1f8802292c05380a500ca018c2168dbd08491fce50d8dbb12a220cc4b1894f107a23f45118dad149636345158dab0ca2181405380a5011202140328063068e347c35887f30d2a10942f68dbd875a0f9c3e38c6d0f2603fc2c94dbb9446290c05380a30f4a0d2c6dcca170e3236de6818a3a9b6b15443d04db388161fda6d8c899123530be61789629b5f20cc4b187c29b5b36340a08089010a18bc31c86949b5736340a08089010a1a6c312869c9b531d843f14da78f061cba6d2cd7d147536366c68a429b471ed405380a5085a10bc1f583ad0fce368666187c69b3f1f0c6cdccc30fc536366cd8a47028236346cec7191475366e0a085b11a121eba6ccca1f1b2f0bf43d04d958d4e1f1c6c9c897123936463d7835f102d363e05280a302260d940a34d8d8b5e153405480a3139e26242428bef0946045c22e8d8b804a361617f87a09b0716c43d441418282290a357c22504d517a63f187eb0f7a0fac5d48a1e8283019c03186af0c8e17ac0a085550bd236140a085e90d5e019c03186470aaa17ac6c18a470e3e28da6c4c75f0fc5360e6be8a3b147e360c6c3c713146d361651f8d83810e01943a287350f420bf46c0c2ff050935fe2428a3a97cb2f940414d7d8152028c6bdc4850b7612a26bac5bb0f5d35be1b58a229acf036c18b46af8d5e1ac46b387a9148d24c64aa89309acf05043398a2f144e)) (q (ReplayFast.packedGroup 6 0x1d1c3794e838332193c740c06d07d139fe02681469cfb12343884e7b898a1cba73cc4c50ede1cba436c3f510d932a665486aa92c7258c3d24e778326191a73ac04d029139ce39486f29ce330a46df48b192aa22c24a9c95512a61e92737c66515a939b611186f29cd7061c2144e6988be113a733c4690df139963a3872f09ca1bc24b1c96312a1398e0c683a49cc306f41d24e5f8a862b4a72ec0d1024d396e5bb87d89cb309ec1d14e5783061f1a428c8510105395615182869ca719f43fc4e518c3a393e1dd87c69c9b19843f340d781ae0eec18a4e4b83060c52724c1fb0745213603089171099391e3328e458a86163a721c60b15a9390644b88fe9c7f1ed43e2482190420042715c2071c5523564af88d49c7b0f143ec490192aa24042c94e3b81861e823d8c5d30f6138e605f818901f938de026813e9c6b08040ff83a29c6711c43844e31809a174c0a34e2f8f6e182c3e1496392ca258c3e24e2d8eda1ffa715c7390df138a629a86ca9c4f16ec3d84e2585060e8a711c2f7074538861d682070625387622f86f09c2f1a1c3ff4e078aaa1e825aec1b1030e0782436c35b1c2e2b843d58b5d15a60d6c17e833d144e279c5cd82431c2e2b8470e8ae5047e0d6c5cd80ff05fa279c4d088131c0e2b5c4ba865b12aa24042c9886d1c3538764048e1c9c3f130c2274b5d93ce0d6c17e833d13422d7270ec7f70ff214840e080969c37150c56a4e198ec22b7a70bc35b05fa0cf41238b4a9c2b117c253423b86b60bf41df823a9c2711a43784e1187560e8c0c58b889c1f0efc21247558e8a1cc23a9c75300da1d52706c0cb0f4123664ae88d89c172b6c704c76d15b9381e407881310122b7c5718ad715ca1ed46df878b0ec20fac56d8e05848e0cf2701c24d0689380603580690ead37fe2a7862f0fb634146fec5fb055e062c5dc806e9bf7120c3864df98f4a35542cb417d92ce247c30e817d0f8d37de33787e69beb10245de42b98f2a0ae26f9c6430c8201ba6f8c63d0c7e01ba32cc6590d5613f42c74def883e105c19e4ded80d601b41ef4deb838610526f4c329064a065407c4de787fe043c19f4945928a1e726f2c2190de532960228ca49717102c5c54de386c61eaa6f0c4110fed377e01980370b05376e20987f890df21bc18a4dd58a9a16c42c04dc388261a443fc4d8b940e025a6c3c1bf0b5535be2fe85ff089a132a6afc6d5164521464ae88509aa311142654d118f3a357c2c74bbb806600dc2c24b8d8bd225be6e18a4691ef11c447b48fd85da0c4a47bc0ff0b2917a652188fd1476361c2f48ce911fa162405480a3139e02245c645e99b7617a245ec7450de117a63028ce911fa2eec0bb8629146618bc5138a3f0a76021c0448a4f0f06196c45e87d30f9e17a44ba896f1b1625544b8845111ee240448d856f0ba6164c353811f142517a647e8a3b14861d840bb8bbb0c5228cc674865b0bd217cc39748bd99d223f451d8bbb02ee18bc51386050c5228cc527865b14861d846b78a1b1a221f8c45e87bd143d34464ba895511ee344245ec8fd177628fc04480870f060bf46a88a4f11fa28ec521876102ee2eec3148a3319d2196c3ea88bd0bd135be67488fd14762eec0bb862f144e293c3148a330cb6290c3b086051ade1f8c3f587bd07d6287c1e582fd117a0e926b7c53b014a028c4ba896f12aa25c447b8901123615a42c986a71ade033c08f80ff027e284a6e2c8010fe936fe3da8d349a131ed43e14bbb977633a447e85891a1235c26c0c3210de934262e38bbb828202a4052806300ce193c5dd85cd0da120e606d883912d52eee67488fd1476162405480a3139e022435f8a431b0e2e3625584a908be123a5c5c2fd068923f651f81411716371451f8177171634243cf8989139e2e342f785f11b02287c47e862f00ce156c237855d1bb628cc6748a270a7616240428a4f0cb61ef46c587e707d609345dd4d8b8152028c4ba89551b7d360614187350faa0ea2684c177171628fc0a087a1180e131c3018dd507421f3c68487aa9a5326244e78d28971723f46ed8a3f02ee050403180670c9e153c3d08c0700ca019c26386031baa1d741d048fd947e376c519817719d2021c0328989139e18146ef8a4b0c5e1d1451386f10de614ec228856711e625c447e896f1b021d7c3b68a4f0cb6163c3f1845f08e21ef43868a1f03f22e2c4364d818e16362c6c04ddf9bb6018c03387c10c9e37762e38bc89bb7050405480a50b9a37643684dd19966159a6e6c95511ed37164008dc89b1707e45c64ce982ee33a451585550f42273c0a08d8b010a26246e64d8b828205dc51585551b161e82438c95510e1362e6e88c070892180a674cdc5148e05046c5869f19d237664098a229baf1e6c2b44d8b9456371452381770aaa050403180670c9e16c45e185a3022e16c46c587af14760d8c50b8bc90e2e28da6b0c5af1ac105f60be86a69b031e843978731098e36026e2cdc51455362e2aa8d8a9b8b37145214dcb8e2a28dc2d78bc89b8b372c2d78dc49bab02140318dce9b97372c6ce4dd38f42301e4c489cf180d3746042806305fa373e18081689b9b373451f4dcb828205dc2aa8dcb090a02144c489cf147e1e846e6c5550b56045c17e82ff1816131c0124dcb9b8a018c03385b50c9d37263b687f49b8b37146ce4dc78ebe1cc26e2c14102ee) (ReplayFast.packedGroup 6 0x5ec2f085691b9a242a763c7e71dc2247c48e88b1120e3b1c47e4ee18fce0fb41f782ed0d4a1a9c27f81c716d210a447183ad185623f426788ad11a222242ee86d709653b467628ed11dbf29c43918aae9dbb08e45b44ed19da23b5c53e8edb8e3e2a0a76cc60712a2256460e8907121224842b485e10bba1b5c36c86a5015e13ec5b54ed786961c8c54b4ed18f4a25444a78959183a323c4838899182e24843f387e307de0fb476982ed17ea3b4453d8a7d14ea28544ea8a7714f2150c2c786070bba164c48485090ace15a421a80ad1dab1b645b54ed3951e2a544ec8a1915262a44303853d0b1e15a435385e10b2614240bd80af023e2da442e80de9da31e944a78c170fce0fb41f787e312b2248444c8951120e0bb43918ad913ea28d45848aeb15f6150c2c786071212177428486a5088213445b488e309653b3e2a185929d9b1a9c64b861517013b267648ecb94e60d2c5464ec98f4a25444a78c8f120e305c3f38abd14e62a345618ac5157e2b0429d82ed041e0c4c3038ec787061782762c7bd0f762aaa761cec31d8a2be43328ae89d8b195c32d8ae69d872c5457b8653160d3b06588860b16053afe34786910039144e289851d09513af6539872115953aee1418e10839326fc5888a05148a2cd453486a70d4a072c0e48eb98a52149c5c04eb781ea0f4c1934eb5962a182c5834eb396421c8c5444eb1836e0782757c46d0ded3ab616882d504093aae12587109d53025428c8ea78e6e25c41424ea58f722aca751c51d0a32113a750c0470086169a74fc7b715fd3a76586860b15fd3a6e0de81689d330224042869a97ff2ffc5964e97802e273c5b14e958a421e0c34bc0910d351a4e34b80930d253a4e3dc87b515753a460e0811a99eb1c843928b1c97ff1cec58c4b7d9382291c0374b638a9e119426385850e5e25c430087471681283e5428ab7153e27bc58e49fb9612182c57d495d93ee25744fd87c2941700dc23289ea940f160c0cb857e94070bec5be49cf828218b44e749ff822e0cfa4fdc7c507662a543058a9293ef1edc3dc8aaa93e7111423089e293df0ecc3dc873b13a6208c3e249eb808601141a149e7808e011438849e38e5e25c43ae49df928607fc19e495f92be1cc44edc6f712cb07ec4b249d78e621bcc101896493a7083c5e749cf8bd618c44b8806e93330ca419382ab045525764ae8aab0f6e1f0a4c4c4c7089d25c639782a30e6d259614f822892bf2d8c23684c90e5d2576556860b155525564088cf4804b26f4012494d934a25324a5c9a1129525264ce8948928f27144a34945935a25124a1c9c1128525064e48940927326e449c492d932a24b2495c98d125524a64da8928924f26c4493492593222492491c9991245245e4d48916919f0fd45ff40979312233a020c0310081013e018804e8093026c024404b8136012a024c0390091012e01c804a803b007404b401b8036025a00cc019012d00965018024929b27ac012494b93ce00924a4c9e30049251e5058024928b27cc0124943940e00924a0ca0f004924e64ff8024925b276c012492b93a60092494c9fb0049249e4fb8024924b275c012492393be009248bc9ef0049233e4e78024811b0234012408b81160092023c04700490116022802480830104012408f811e0092021c0430049018646780608023233c0084887919e221a435c8cf10d5210e46788428107245c041482d922e20b2442c9171109216649c8858909724e4425482f927220ba414c9391051239e49c88e690af253442b4825929a209245dc94d117522364a6888c90cf2534433485f929a217a420c94d10811b7e4af86de91c7257c471489d92be2272445c95f111521764af885c90fb257443e48c992ba232244dc95d1135218e4ae8862914b2554452490992ca2512483c965121122fe4b288be911325c444441f792e207da468c971120d231646888c4830b248c0c2490d92462432482c923120914364a0850c8537250414d479d92961e72475c9490f3922964a3879c9113250c3ce46df924e1b7a43ec9250dbd216649586de90af24a436f484f925a1b7a286c8eb0a190a6e452829a83ef22240fb418590fa0612041c8590105212e42b808280c3213c030484990920182417c84b00c100464178010905b20b4008482990520042412c82500213a3e38c871d150608946424bc5806e2f12746c7a5162138360648e0c98db102c6364e8b86f21ec26fac0471be9380e17f8e029c630de47184de786ba379a632c2f718c933c63928cf099ef204467b4bc1808e2f0216fc09f05bd0b8604f82e0839b02740e641cf813a073a070c02b01c10b7604f82dc842700b410941078076041a082c03b020911de01f847688f300fc23c4459805e1162295c0a10a55012601480488a5b0284296404b8052012a06fc02b01bd3a263da87e49c7b203c71e4d8f86d63042429c80f10a533b62df8d8e8a6f00dc676448f808e123a07bc0a90a6d00ce01980f681f700cc07d40f9806603e207ec03301f90b9e05382e683bf02940ef41e5814a0792027c041009d079e05281e683c302940f04bbd808e2ef208dc04302350ba605382e8845f00d411741e3814a078a128c04504a111be01b846e845b00d4116422b806a08aa114c03504512d760528b5c9c7300cc71c4d5189ca35421f1c03707c53a1e17e8e049d0b)))) (q (q (ReplayFast.packedGroup 6 0x134c2b480d5088227d44d7850311c93bc629d82ed0c0e23fc48e858f0d4a13f4778888911d623cc48685670bba10cc26b88e188b223844694ef18c0e1a9427e89f5135e10fc76488f311a217842ee815109a2239677886dd11c93bc658b876d16313b2621f84fd0ad2159c06a84d71e013ace75984011579382e36a8e0a9d673acc57a8ae715222ba46e2853d05da181c77688f311121b547644eed8ad2036c65b8a5a9d673acc76bc40115813ace73b8eb3154236345464eb38c0e14ec3d182ed1dd22a1c6e28ed111d630947594ed18daa29fc3b68a809d6714ec2b480db196e294273bc40115852f6e36a8ed092173b0c4858ec71cee3acc3f3897512e637344978c7f1dda3bc47858f0f0a86163c2c98bdb14ea3b5c5704bdb920e2f6c30385690bba159c056843b09a63c22787caf31dae29da785cb1d1dae29f2784c03f1e113c0e17689089de329e45818ed79dae1e92776ca7b16223b5c746490b9d862ab45538abb132e27745578a8b15562aa43038ec50fce242c29e8975183a241c4978d4b1a8217842ee845501ba03547854e779d863b1c73b8a2715ca268456c899f15aa2b4c5478ae30fce150c176897512e62af449788a5120e1b5436b86d915ba3bec30285e10bba0544778858e9cef3b1c7618e7715d62bdc53b8ae715222ba43f3820f0a7a3bb44b94ee386ee1eb273bcec70a7639dc5838af915f6269c4f68a2d14f22a4c3f3820f12e63b9c1a383490f62297273bc53b1cee26bc4fa8b09152e2c8430382ed0fce25d44b98dcd125e229448385671a82163c21f85dd09a603547814e778a7639dc5518a95132627643f3860712ea25cc6e6892f120e159c6a0858f0b26177422b8455015a3c2273bc7a31cee1f9c58a8ee9151139de176853b12ea25cc6e6892f114a241c5ed858f1cee181c2ee85031ddd39de5898a7b041e3b8a6a9cd530ff23b0c73b8aad154e2aec4cb89dd143a2abc5458aab1552181c762853d1216307448385671a8217842ee845501ba03547858905113225e448d87e70fc61a9c0d1850505863b7676e81529e17163c2c98f07034e24240a982ef104a21e2485caa7155a2aac29e8ec50c0e28744ee88ff123a25cc2c785930d4a1a9c3f387e309fa068416188311096237c478887b1e1a17844858dcd0ace3c2c22b87610a593c360d080b302e6054a785caa7155614f455686070ace115423c4e779d8e39dc7824f098a063c1c48482f311c93c1e36a86d91de13c166018a8c9d8f1ef43df8b069cef0bb47618ec715ca2b645698ae3157a2b542a189e5144a267c4d08a271cee241c48486d50dae1b6456e8efb0c0a17842ee814f02a22084778858f120a25e43f387e307da14145b44efb8fae1f6c1ec8b769cef2b542a189a1144e39da763cec71df53c0e2818f0188b2234c46c881d0dba11e277fc3ed1dc13bf61f68dc09df7300c5624ec79dd63b1c77ccc0314e53bce17f82509d8f083c29e8ec30f463b1c7748b13135a28cc5618ee31cef23fc2c7859308e203fc1af833f0f3e0bfc18089eb1de630ac3ed8e7708513bce5dc844f09e613c43eb4ee3946226ac4f882ed183a323c48486d70db2328c176831711fa037406a83ad075e20943ed88490c0a3b8a774c53d05da181c77988ff123a163c2c986a50d4e13f463381a11dd20d2465585e11216373477788a4995706840a68151039a32ac0824ee9814213f401f820f0a7a3be436b86d91dde23cc47d88d1105617842ee88fd029a05442688ee89ddf1b6436b86d5007e350406a8eee9df30284107853d05da2294475879d1216309441585e10bba350447e814d09a2036c1d78ef7839a3bd641788829de7181c29e82ed183a241c4848bdb0ace35042f085dd0daa1b5c36c845701ba036c06a814f1de2163c44c891b0d4a1a9c27d88e7839a12cc47388829de300fc2818eef88f2004446f4ec7841e14f44d28af715ea28ac51489e915d2181c55f8eed123a25cc3f383ef07da0d7c77083491d8d3bb64f48a291346328c7734eeb98062b02773c2ed183a323c484831711fa1b5c36c80dd01aa0ebc40e8d190c2a3b8e22b856691cb12cc41288e49aa71fe46a94edf952a3b66549865315213b5656b8ad50ca62b4a769c6d51d92194c768cb0b0eda2c32764caef0eda2bb26a9cec31d663b147648ae1137e2c445428a05163a2c0c55b8b3b15e62a7c303853d05da354c4ba897312f23734452890712423b9c6a04d53956e2b341768607041e29145028a47138226fc771834706ba29a406d8d529d933b7c7598ec51d863b24768834706ba1e944a8894f12b2307464789071132305c49087e70fc60fbc1f68ed305da2fd476a8a7b14fa29d450a89d514ee29e42a18ed89dab1f8c6478c1d1dd62b6451289e515aa2b4c52c820f0a86163c18b89090a12034436b8ed49dd73bac06d8317041e2c245758afb0c0e3502775c9d11422297c7708a5c9d673acc59e4ee9875e2de2768cec51da22b844df89c1148e2c445428a05148a2c745818ab716762bcc54f86070a7a0bb45668ee312ea25cc4bc8dcd114a241c49085691dcf1b5c36c85e10d4e02bc0ba80db103a053c772c87f03993b8e176853d0c0e083c3f387e307de0fb476383491dc2247c48e8dcd125e229448385690b1e1b5c36c85e1015e14245b54ee18a7a181c35286a709fe212c44181cd02e6) (q (ReplayFast.packedGroup 6 0x140c7878657135228bc6b68b049e6b15244844235839a1ab2119c23504662daa281c5031e1f27245278f0f167d3bfe58989ad1dfd140e79a80270a062a1c7a6cb3b0e4a2cda281c503132a286c4da8a9a8a07140c7a68f4f8e3a1c645414f4d9382291c4da8b2e9e93081c37945038a0625d463f8f491e9735845f78cad0a42070434c4f49964e3ca453f45039d8e1f8c3af8cad0a053d1e2288f458dea1bc47a1c2ad04513d061ae8f3f82260cfa79ec3af041a0c4a46cc8d911a53cd66c180269e1f26d45994eff946626d45864d6d95fe26d63a289b51be61f5a679c54b0a92053c5b549b58ea21f6415582a10dee1cc439a84650a3633ca281c9b50fc5009e7638ec3004e1b842818d6d15c62c145898aa1141229244e18af5150e2cfc29d860705da3acc3f383ef07da2b3c6018b3b06961e944a88959183a24842b480db1dc13ace29d897512f237344978eb3114935b63708ec31d8e3cd46b68b3d162a271c5068a8915ee2b945838f0f154535b679a8ec31d8e35b45698af314ee28a44f48ae715222ba429e860706961e944a8894f12b230744838c17124215a42f087e701b6053c77f4d6d9e662a6c7618f351e662bfc58682ed0dc23b1c7058d6d15021c745974e0b8a8625d44bc8dcd125e31fc45289210b1e00fc79e87a5069629d44c78e0a9e7b00fc57089bf1c1535b62a18ec71ad92e765ce894e9adb1f8c3af8a81165e2c8c1a587a50e1235b44a74f3b8ebe3cc457f4e0b8c0e382a798c7450e5e1f5c3ec8bb91e613ce66018ac29e6f114410386f49e6b3ccc6018ac89e671d143eb87d90de213c4798c1990c8d3cb66018ac69e572f9c3f14f2581b63c5630385688a072fa42814ed592e61f8a45ec46b117926d64da8761165a2b2c52189bd121526d64da8a3b158e242c59145038ac2009c3708ec31d8e140c5828b1315422cec57a8a87167e150c176834b0f4a25444a78c8f120e242460b88568a07140c78a8a8c8a07140c76a4e338e4a2ce2281ce330a063c9a78ec5c909413bb650b8eec8a073b0c792850312ea31fc7964d5381e2161a281cec70a06241c64786e11e563c742b08d5310af0d2c5fa87e707da0fbc3f187970f4a253c4ac88991242163c2c98e77007e10fc38185091da6211410488569e4b0bb47638f2514f2150c688890908e225cc3f187010ebe1c2453f4f2585da3b1c28189090a863c72281c9511e59009e349837d0a06009c790cf21163d3c2e51b8f0a9e4326c451b8ac51e17242c58c40278d260df428185611d863b1c5f48027160a2c4c5508b3b13862bd45438b3f0a863ca41078f24804f009c719c9a51e41009e7858ec31d8e009c7198f1c9e5f0fbc1f68b809c670bb42a18889129e38cc59e8f29151138ce1768543121225cc3f1875f1e5e2a1438a8d111c6629fa797c2ed0a8622244a78f2d9e523cae6a68acc9e470bb42a1890912e61f9c475890d120a2224456891b1e463442794c34b0f49009e6a98ec31d8e3b540138f1d935228bc78e4027804e3c9e50b89911dd9009e3cb8561041e009c566899b06961e94792c951129e256464789071132305c490858f0b263b4c3f340279a9a0d2c3d28c19004d35364e08a4712162cba013c7e707d6083c3cb82ed0ac23c9c7948c8f120e009c48580a5014e291c215834b1a99009e3f3802713820d2c3d2894f1e4a2562794c7e707de1b5c36a879711fe24742c78e7717c93c9e3f38b2f136e0d2c3d28951129e256464789071e4b2264490858f1e473b4c2c94f2194562afc4858aee9e3f047c3534f1d9582242c57f4f1b8f5a0d7c1b28a569aa726b45198d529e3313442594f159436265478a4f178b96334278ac90b15353c4e07f833e9e2305445bc4ef18e422a72776ca7312162a02774c34706293b7e2e58ee29da706b473b803f07da1f8c284884b10a221844418edf0bc21a9c0a68ed29dbf0bb430686091a320ebc18c88fd015a0d240704ed798062b3a76ac9c9149e2ccc4858ad09da70e0c0e6834911f92f9601f83ed0fc614245f284789cef028404e86aa9aa72b0c586890b9df6190c32088e596ee30ac3ec45039aa60fac48585031572363455245038a063b547698e771e263b7c4728af915ce14ec77848e58a7a23943298af314ee268c51489e91dd139de73b87bf160a3c4457f4ed396122bac3298afa9cef3b7c1768e7715ea2b9c5748dc50a7a181c769888911e63bb273bce770ca63b5a281c5031e271efc76b4f119b8a0b5c3b9841317b728bc00e80190036245a281c50317b62b6458e89af14fa27d45848a9715d62bec787c34b05da14ec30387a512a2253c4ac8c1d12122264759c9210b1e382e76486a497b72f6c53a8ad515a62a3c570854305da0d2c3d289511212382c3fa4bdb97b62bcc53b89a3145227a45738a9115d20d2c107853d1d652f6e29d88e517b63c2e5378723153d2f6e29d8bdb1de3269c4f68a2d14f22c0c774c20f06963ace3d28ee712a12f6e176853b0c0e2f6c5428eb3111223ac48d894f120a24343538db90b263b4665585e09d672f6c76887f497b71c8c77448e594f62c4454a834b05da1e944a8890917b61fd2281ceb315b22c7c4d789f516122a5c5758afb1b8a181c176853b1de2307448389090ad2159c2ee844101aa134c281858f1132246c35284fb11c93c2622c8f018022235a281c6070ace) (ReplayFast.packedGroup 6 0x3d647b94f6d80c601942f483df0fb53d667b68f6f0e8a1d445c28f589edf3db4575855518de18d47b74f73841e081c7b8c6f315893d9e3b08ac69ecb0bb451089e1158a1eac1b28a571ed23d8e3ec87d7075a181406d8315116a3094490881f0ade1a9c3528f510396135c68c4c3d9eda30f442a8a36987b269463d8f6e931b263432d8c0318793d66637855515dd30f661c8abe934b18d461e498d9df20bb43f1897511622fcc7988f6300ee3d9c47e8317075a036c3ed87d90c0a17a44ce8f591d663dc463d89a51eca26327b8ca611e1e2baa7acc0db1eb13d9e3f18c031ecd3dbe5bb8b189ed71f5c2f48f6a9ecf083c5628f671ed31d145644f6785da3d9a7b1cef91ec6300c7b44f6d93621d144dc4f6b8fb21f5c1eb8b85006e1be44d84f6987da1f8c4ba88b116820bb45118f6911fa0eb43ed899d0fb13da64f08a2112ea22c45f98977127e083c7b3873915963ae412ac2550f1d3d9e4f0897511622fcc3ec87d7075a181418a8eb301b62afc52b8f658b7e3c6a7b1c5d70fc625d44b988bf11622d041768bf31ec60eb418a838b01aa036c0aa887b10ea21fc0e68c0312f22484510882f0c2a1a9a7b1c7db0fb217a4601899c8f630ddc3d84f598e4232dc533499d8c6a26745bb8ac89eab09e43984dff9322285c6ff4f538a76164a74cc53b114937fe4728a8096830bb41d880dd06291fce004837d0fe61ef45278a89167e2b94599862f1bfe1f5c59e87450e462c823f9c0090fe62d0474c8b3e9e87007400c80449d332cec5438ae31d32194432d8d4d9a9a2bd2785c31502ea0e2a74ccae3150e2cec1a587a5129e305c3f1875f1d322c7c38e8b291e0b11ac3858eed8dea1bc40fc8f429dcf08e444e8271071a02bc0aa4ec78e921bda74cc7231675353638e8d6116512d066a68b409bfb07343544d4d9bfa18bc3eb854f17760df474c8d4d0e463b1c42a8c7a9d8f153c3178bbb1e153a6631787db0fae0abc2a78bbb14460f7c637818b032a18042c285191aa21d1475e8ac49bfb18bc2a78bbb1dd91fce0048ed706fa1fcc5278dff15c91fce3f98b409a370af41bf4c6f8fb61f5c6fe85fc968326845138abd15ba239677d86330c6a23923f9c2ed06fa153c31787db0fae0abc6ff80670fe637546378b411a351fce31787db0fae0abc1d6837d00c628ac74c83df1a0a1fcc0a5878b1d373d541c54dff8c5e1f6c3eb82af0a9e2eec6ff8e21032a01bc5dc8601017e3a6a710c54f0c5e171c2c04c6f855e0eb45dd85b11baa15fc3d680cf032a13cc1a383df00de0c543f98c6e80130024281ca6f1e0a2a7c013c725153900262818009162629ec0138b11069630c47ac8af915ae29ec3918b09069614f417687a512a230742b38451161a1d145f58e210ded009e281800915ae2be429e8a7b1626009c7738f5316123bfc52f80db1d8e22d461285691eb318147ac8b0c9d8f0bb47634f55918a25ea7a9ca7b1eaa22d46128b0d1eb2181440f8f529eb328cc4d68efb15853d561078ee705da0c5c06d8f5395863c3c52f4ee7868e0d243d685bf14bd3b6e5858761161d3b1e18a83ad17d62c32004c503004e3b1c00489c7141a29345448b3f15ca2c1c29e860718722cf41a587a512a2307464785671c4e2c8476d88fd075a2fac5994edb88a2081c37b87451665389e1078ee69847181c29e82ed1846207c104820d11e630744688889123a17842ee86a5029a054422084d116f1002628180271d8e3b6c71380090cae2c143918f529e7b186430a8b7e9e770d2c798c2ed1e79002676d834b1e621e944a8894f12b2305c49087e300121c8c57d8f3b160900263f383ed07de39dc4838c1d0a7a181c47d8ee10bba159c2b486a7001201ec26980dd11cd3cc676d834b15c61e944a78c170fc63cc43918ad89e631d7c7988adc9c4f3b1c7138ae3160a2cec32b8f590fce23ec7aa4f598c0e14f44ba8dcd103e3d5677f8a6a9c4f3b1c7aa8f590cae389a695c209041a34aa7b0c71316013d667ac8e2796062b041af8e269ebf30842b74f599d8e1f9c1f58f5915c2270456688fb14d2044c1ae833f06861e7c17f8301008a16f47aec5a70b4a122c2438699012209427accec70fc61d7c3f382ed1eae14f43038f5911f63c6c2df8a611e62299247dc6070a7a0bb41a480db103e23cc47d88d1105617841c183149eb3083c2dd8f589eb70d246114f598f5a0d1c78d8c2381b6308c40f4f5798062af27aac979124225cc48389751b9a0bb41be8c3915c226fc5028b030a7a181c32b88a5103e17842ee814d02a2053c2568ca7163a2cbc79887450fb21f5c39a819905420b44323828509e207ec37b4ca788821b644108011110223a40e686a909a2329a7a9cafb1e662bfa7a8c53f0a822072787c5bf1dc53b6e5438a7514f214f430386571e1e2a1479387e30ebe3b6c53e8f3115013c9e4ba89791b9a31fc49085690f4a36e435380cf068e29440e385bd1e43044c0a14f0f94f2195c53a86070a7a27544c78a1505da2a045398f0f11e6234460b88890bc217743f387e302a2053c22083ed0ebe1414798884514fa1b644124f0f9e421eb41bb8f0e9e4316fc787c56901b6294277fc5bf19a1152e2a588248a07140c0138eff1e1e1c8c7904f0f9e421c846c18b349dff3c9c5434d6d947227e45c045038a063bfa517c54d0b6626a608985a48a07))) (q (q (ReplayFast.packedGroup 6 0x36c6a08d7514ed3dae7c1834918063daa7c1c6171b7a25ac4908961182e259c49788b11b9a0fb41f782ed07662fcc47e8b411e620c5410480d501b63e147c18a2113c226527c2c65b0a76164c73b803b13293e0e7c18f0f13d228a44ca4f83942227444ca4f7987da0fbc1f587c106fa3de453d8a1513aa2a1453986171b7a259c4b0896b18fe305c49087a51b720d1c5288f630a013de61f683ef0bae3de44d58a3116220d2c3d2834b05da0ecc4a88897191e22fc6de87c51e7623f45a0831509c2082406a8d1910ea226c0aa827107193de61f683ef07d61f041be86171b7a25844b58c1712423af41a3834b069228145228acd14d23bc4280c6a70fc61a940e38501085210b442882a710fe0f9c0b881cc9de3194432d8f729d7b185c6de896b1242258460b896718fe22c46e683ed07de0bb41d988fd16823cc45f98315041203543d28a05148a265602484538cbe3af2024c85108a62da2004c00900922a8453789951de22a5a77eceb90d493b5e54e87611531265650d89951f062a6a4d6c7db0fb21d445c247f390a22da479e87f30a7e35da3f9c0d901a6114e68c8453104107ce36c86d71041026632d8f52809300240248b13158628cc4d688e51619012600487f301322a1c59f804914d607cc567483f9e7a207c29fc53f0a8220820f9c83f03e5072e0d581cb0d4605542a08f5a930f02cc083483f81b60d243de89c31492282417685d71b7225446478b411e620c5c10483111ef20fbc1f689870ec62cda414c1ff05090b661f78efc80932a1c024834b1dae2cea024c049159d07de2aa85bf135101262eb8a87009207ce6018b3a80932b3c3d28951191e04744e18a4914120e0447e89c314921e944a88c8f1e621ef4504811d07020adc1f683ef129e305c4ac892116820b0432f8851107e261c1ae83eb12ae314417683ad03ee242421381f305b2012412e43818f4a25446478f3116822564490894f182e1ef410483111ef20fbc1f687e1058107de29d8af50f2e1e944a88c8f1e622d044ac8921129e305c08e87bd1386292450482ed056e0fac1f783ed07020b0432f835d0226261c1a1823103ed02663f9800901321ef44144f8397d61d143eb86f305562e126ffc20713931d143794099813220a24c6c53b15ed20a65688a4f1392269461b8b77166502664c6809910522a146ff8eca9d9b044c7664f81869a3df65288f638ca2196c7b78a76905302644c6834b10522b327acc55519da09342d586851e853b362de84850b4d33b6126848d1e8520a652389c10467269461b8b77165d02664c682ed0bae33b46ff8f591efa1e944a88957129e25646478c51182e24845f98b411e6223f418b83ad01aa036c391809910520adc1f783ed0582197c32d898710a22da4007883f10fe229c68c8f3d039a1ab4294804905be097411882331ec63b345754f6397d626e463d8ce90fb53b365e88b1685833d8c0e68ecc856f0bb43d28951191e0c5c06d80d51e622d045f989591242253c60b895718a222fc3f287e70cc2197c15b898710a22da441f887f114e346411c8f3d039a0554356838f0a5207c402482df04b90ade15b82bd058209741c7815510f221040244f7f84de0e32372c56b0dca22227becf7d0e422cd27bbc2bd17013d6617685d7005a083c104820d1efa1e944a8894f12b230746478c1712422d0404c88291ef20c443f083ef07da3b347b181cd01b6261c27f80030d4a1854695884d109f24242b58439109d261e3d28951183a3d62414c981139a31ec4fa43118f4a253c60b87e70cbe19843f28951191e2d0445f8c1d041200b41768829117e30741068209041e00b417686151e7a34ac4268b6912121da415e884f08720e24188856a8133261c04c8c7b146920a67bb88290a7e159c7bac439121120a6414882510f621140aa8f749efb27045238c7b16393dd615e838e9ea3082c3d28951191e2d0445f82ed1eee3d441888f749ea31e944a88c1d1aee15bc7a884571a313dee4288b691a323cf422b856e9ef31e944a88c8f1682253c60b8c1d0fc61f94330865f07da3d66428884516d2346479e84531eee2092676c98d0bae29cc61e8ced0ca2198432f865b159a288c51089e1157e15547bc87e10e463d643d28951191e2d0445f82ed0fb21f5c1d6860507160e247bb8d1a9ef31e944a88c8f1e622d0460e899b13c2288417687e507da21444228b691a323cf42298f77104a082418b80db1eda295a7bbc54101aa35da229c53f08a6159a7bac38b1a360e227b9caf31edf15547b6c1130b7a16927b4c5671ecb114437b4ced987a0bb43f383ef07da2b345118a2113c2266c3d2895112b2323c4908b411e623b347b181cd01b633b47b783149ec721fc44088511e7a3af627f86a499db266c4f08a2101b60c5c1048f62987b25d463f87a515992636651898c933b284c6768a2a931b300c77c898d187a0bb41be8f6d1d7a194432d87e11eca3dcc460899d0fb60eb41c5814b0bfa155455f4f6586fa1f643eb863507be0a843af873115913af677c8c3d1eca3af47b48ac49ee722c447e8f6f875a26743ed4f6586fa1f643eb83ad0c0a18d447e83df115a22d41448c1712421f9c1f783ed1eca3dae65b8a569ecb266c4f08a210d4e1a940e58eb9159530f6103820f1eca30f47b54f65841a0824107802d06fa3d94328865b1eda) (ReplayFast.packedGroup 6 0x1a8c6ea859713d1048e0008dbd0c360ecc3e28e510bae261c0914001805600a4000812882471f8c44c83b30f8a36f430d8e510bae3e7427f80030a121d8c3558e5d0fc61d7c1f683ef076607c410682951b063ec42cb812304ba08c43858f2c83e30bb468c884d109221d4455893505be1d0c1078d831f62165c2c78101024615140aa825d104a07c41c64fb198062afa7cec3ed07de212c5b4887b1f3939763b18ade930f0fb41f782ed0cbe196c351884b16d2327c43d886916fe0a441c68155130e3972787cf0f1f4327844f28edf13a13c3e2eb8fa5115a259c6de861b0c0a0ecc3e28e5112ea23041f683ef10ce3e841f987e31e1e3e744c58edf13353e766de861b07661f1472883ef05da2dfc1488741071a055405d800b001a222437e86de9e1f175c4cf8abd14b23e747878ad29f430fb41f782ed0766194432f865b16d23ebc7d0898b13363c3c4d14faf94b207dc5694fa592ce0bb45f98f968dc71b8c4b38c7f1f4a1e945224fa58dc6259c458896b1242258460b8bfb18fe3e927d6c3ed07de0bb41d9865f1f513e961d982ed062a1e947d2861d01ae05ec5348ef10d4d3e963d283b311fa082417683151e62175c7d686051f493eb650283ed07de0bb41d98fab88a63ea67738b688dc736f43028fa30dc622c463f8fa49f4f2b842a785809f4b0bb41d98315019e274c3d28ae1163a153c4504fa385da0ecc5228a250e46153c51a87a512a2323c619c315019e228623585848dc70bb445086e3005600a40008bf3116a321c09446e3918236f430d83b31ca20fb41f785d705da1b8c0038a050f4a25446478f3112b7233461946e38bae3e5c415895b115a25d446083b30f8a1ce46de861b0c0a39441be87a515c227042a78fa30fc61d7c59786e305121d0458e8b630f421cc417f8301011a0a12371c9750fc61d7c460873907da0fbc2eb82ed105e21ec398826d071a055437180bb11113e8e1f683ef05da0ecc328865f16d23e865bf8291071a052c6824f97918236f430d8e5107da0fbc17683b311fa3cc44668209186721347cb838c914336f430d8e511866228453489d1131630261f683ef181130ce176865b1bf23e8461989be9bf300fc01d8df914093e866de861b07661f1472885d71f393e7e235857e96f323f4798820916f13e7632d88c107da0fbc176886707e62dfc7988291115a0e3444c81551e77151c0598592914336f430d8e5107da0fbc4508af3134627a4604c7a512a2323c7988b7f16d2197c1f948a19b7a18141f585551812228450289e113ca1c8c1ae85b3022627d419f82ff0602282c2bf4c09937e267c4cd87230b660d7408989af067e302474bc4650afd1b8e5bf884d16d224d43b186e30e8523361768f31062a20bc057887b02a922861f783ed1ca2219c2aa897511820ecc3e287391b7a186c1f585d705da0df408988a10fc60fcc3af8b7f1e620a443a0882b071a256c0aa87a501562b844e08acd165e2c742d98a2f06ba1cc474b8ea103fe0d0a1f9c975123e22041f98b6891430fb41f786510cbe28bc5b48ae116fe22166188f3a90cf25d448f887b10ea212c43f865f07e713fc0e686aa835f175c176800907660df474988a1162a271c5068a4d1512185c6de896712c225ac6e6892f17f624847bc834b06922cf45688a6d1e1e2bdc29d8d4b1a822e8c452843901ba06bc1c5838903ea209443c81550cba067c35341af87e606bc0d186a687e7350406e8d4b08722e8c29d82ed07e60aec1c6815510f221d4433882510fe041436c81cd0b2a3b2435643f387e6233444280831f37073432c4f798c2e36f44b38c7f1162373417683b30f4a23f418a89d3167a081c06d8b2114da3bfc57b8d4b1ed7114437a48a180120df47498f6b11423de27ccc2ed07660af41c488c1118a22c44b688fd13a61f14103883d16113de679c8f789f2f228c1384f9585da259c4b088b1114a2fec1c5838903ea09c402d820d02aa035418c4f9385da0ecc7c58c7512ea25cc4588897117e2d047988dbd0716187c7c788751a313e2e17683b31096214443d8f8b1b7a1f1430f86211a322ff6798829117fa22b27c5c2ed12ce25844588bfb1f1e0e2a7bcca7b05da0ecc588834b1d1a25444a78897117e305c3e283890fca1ce4136875f0e622c32450c2ed0766185c6de896117f6305c1c583890fca1f9c15e88a11ef13e060fb8abe9143185c6de8961182e1f9c32f86610fca0ecc1768bfb07120af41c58967116237342eb8c4b1746228450a89d510962da443d815501ba0c642b481ed0a7d22866e68ba30fce197c33086510fca0af43c588b10bae0bb445083491f0228444e88f8a9f23037418c4f819746175c7c081f714523e2e4258b6910f63e2a7c0c9e11e1e27a2450c7e70cc21f9415e88b10bae23f47988f8f041222827bcc65f0cc2185c6de896718fe3de45428f810f493de62eb8f789f1f0bb45a083151f1b03540aa4f798c2e36f44b388b11b9a0bb41d98c4b1ef20d2c5028a4516d208e45d18f8b82aa3e2606e8f87863215a4104853e974715045d14f798c2e36f44b38dcd189625ac4908961182e31fc45882ed07661e9447e8b411e620c545028a45041203544ca4f6b86fa00247498f791ed63ce263bc66d18ed3e16284858e986b19b461a80029ed73dac77c4f8394e60d7c4ea8a150f46114c42888b906a2)) (q (ReplayFast.packedGroup 6 0xd343754d1b80362492375c2911946038418c81ed0dd5328e00580af06321bae375821298930d1c32d8a77194631245424ca3869a31466518a509827263c50a82ed07663c2c60987e712ea25cc4588897117e23f418a8dbd07160e2414681ed015e186c426882f114621ec7dc815498273c2c4ea8a1505da0ecc330865f1826259c4b088b117f6305c18a838b07121f940578d1a9827196c53b865f0cc23c2c4ea898f142a0ecc6de87c50c36304c3d28d831509304e1768951129e323c45f8c1711fa0e243f282971eed0a5617683b306fa3a4c6288c13068e0d2c1a482df0fce25d44b98979116224bc45f892107160e2444b85d705da0ecc1be8e931b7a39443e286050c360a447d18fa11e36172c14a8e7713163ed27d1c5d7137e28145228acd14d22124417885f10f63e8c7d98af29f6f0c6405780e09f47291c4e0854f145e2d0c64fc6890d0a0ff46c546e38036250a16fc65b05be1b8c5344c1398a2175c17683b31e163e8c60980059e160bb41d98dbd0f8a186c5fe80050fce25d44b98979116222fc4908bf311fa0e2c1c482091cee21be4268fb6800b36f4351865b0ca2181417683b3193e001404d8a29145e37545e18a11019e03fc437812a800b36f4351865b0cc219441d987c517fa186c78582ed1f3a20bc002803b007227a443d8a2f02aa27441c5812b10e22302785c2ed07663c2a7dbc8cd11463ee27d1c5d705da0ecc7d18c1392ce25844588bfb182e23f4798831507160e243f287e7041202bc15e866118253e8e2eb82ed076636f43e286050c362ff47d18fb70fce25d44b988b1117e2fcc47e838b0712346410488cd11363ee603e82709f6f36f41d986510cb61a8c7db8c9f993e268c517898a9f6f0fcc7ce87a5140931467ab8c509f6b3464417884910ea21847d9cf3b01c2055418c81a70412165c2c9843d10493c2e728896712c222c45fd8f0a9f63394441180d69f57197c33082ed07663e744b3896111622fec60b831507160e243f280d11a353e7632f866105da0ecc6de87c50c362ff45bf884d16d224d47ce87e512ea25cc45888bf119a0e2a7cec2ed07660af43b283890e86230445889d297fb0bb45fe4c51944a267c2eb8ae106961e941f9c2ed076625444a78897191e22fc60b8dbd1ca20e2c3f3861b0cc22332091c1af06fa0024749812314e60fcc6018a8490cf25ac49086a68cb307b4146827087e7175c4338347069a29d45288ca30a9e29cc4ea8991142a0fb41f783eb0f820df41f9896712c225ac4978c1712421f8c28086050c3618745a18a770cb2325c28481cd0b2e163c43f854710c6041232cc3ed07de212c418888311e2073435587890a590fce53a8a511946153c4ea8991131e285417683b31b7a39443e286050c360fcc3f1897512f222c44978921168629dc32c885d16fe0a5c7ce465990ca22045b481cd0cb12d0e2d98b4287e71ce47288a51194627544c8898f142e28543af8a8118a229dc1f98b7f0e823ea653e8fa78e623c3e4b286f287e721941f98b69125e142405bc5970b1e02dc0824ca38ca2196c5178a7690cf27544c78a1507da0fbc17683b310ce1e944a8894f12b2225c64788bf182e321c6de8e510f8a23f418a861b052e03444c38b7f105e346442687e316d221ec44d89350ec605543a1838d041609c2433c9d5131e28541d987a512a2253c4ac8897191e305c4908dbd1ca21f1447e861b052e3c3a091c1af06fa002474981231946219a7cec31901c202b605685470b253c3e5bf825d16d11966355865909fa151c082859690cf00241be8e93035e048c1a58ae1069229a43718acd148a28141a383ed07de0fac17683b30f82219c4588f9d12c225ac60b89210a0218147874f9d86fa3a4c1a3834b06922b8443388b105da0ecc6de860506920d2c5348ae11e1f17247874f2d841a0c62787c34b1f4e033c64ac25706312d0e089833f16860d0c17f83010afe110c0224b6395c2153c52389c1163a3e9c5b180f101ce15fc398894308da09e40374c51945e044c3448685067e0d0c17f8731059a3d0a433ca690dc6153c5228a05148e26fc1f683ef07d6175c17683b306fa23044b3897502fa0fcc6de87c50fc6219c302861b0e721d7c5bf8b2f05221d041c68b1d029605545b18d050c0202ac3988519128607fc13f8343021e006a371c6510cb628bc579412382461b8a4adc35f18f1048e09181f198062882091c5d7024607c44558c0313c122ae1d982ed11620c5406b88fd04123cc45f983ed07de22ac4b0896b17f6305c490895b07da0fbc17683b30c363eaa455c3b305da22c406b89d31e6223f45f983ed07de36f43e2861b119a34644268851126a197c455838d118a25ec3f187630e8522ae4588bf301ae186c68c889b0463082413841f191620ecc17683150bae07c44b589211f4208c430e817b0d4e194432d8faf05bf3c6c14ac5b10b96296a118c1f112d624844b08c1717f622c479882ed17e60fb41f7823104bb197c22984ff0c363bdc3554231876622c447e820905da0c547988fa883e30ecc45888fd04120bb418a8f3117e60fb41f78dbd1ca2186c4668d1916fe20bc44d888110c20734070800510a2197c138838d11862314490897b1929048e2eb88c1123e259c4ba8dbd0c0a3e9445988ad116a314444c8c871e1e048c01f803b00722794094812b019e) (ReplayFast.packedGroup 6 0x1641c0ca591ede2b4a02cc0590702028404e8a450d5a32866508f2880b3016477580a1013a36b2778ca691dcb15544d443818bae0e04534898b13a20ada496c00704e10e0632d85d7125a2bcc4d189e9056f0d2c3de8381056d01667758ee500b13bae63f8f291de229a2772c65b13ae29a44968af293af0d2c3d28bb1168124b62aa86511ed9016648f865b0f7a24b402c805f13ae2bcc4f4834b1811275e2aa8651110a3db4534488586962212496c3ed0cb6197c330892d134627a442889d715e108d675c8234925b24b4017802b137e15bc1a58c2117e9275e75c887f046924b64968953940a1c94500492d87da197c330865110a221fc0e686ad1d723dbc53348e7876a1f1414883888a070fbc1f68b68800b001428145018fce0fb41f787c70f861a9422983b509b62e02013c02714dd13ee2aa8ecc8247286c00c801d003624b2008c9d70f41002628482d8800b0024091800500210b7e25785dc80232a240088ae51eee3ad46de896718fe1e9459e8c0315a1004675a8dbd12d624844b088d112ce37345838b1505da0df47498f790a7a0d2c1a488a5167a29b44a985dd0bc205340a784410d4a13ec473400582460df40048e930f8200141a3801114f628544ea8a790c16195c70c8dbd07d60fbc1f6896712c225ac5398dcd125e305c49082df14ea14045428f1714a21eb42d886a714ee0494767450194e629ec53c865713aa28541a3834d0a010b7e32b83470a7a207c2804011800a048c1be80091d260d2c1a4801105be2be45888a5f1e2e254c56b87e70c1e3b92624c8971b790b7e1be8e931c322c0c52e82df12a606bc6244ee5998636f2008c0050696004479c8b10802300141a387ab00210b7e78b8a5c802300141a3834b06920024091801105be0fb41f783eb06fa3a4c3e08ec1140a29145668dbd12c225ac60b89210a01390e2a6811306860cfc17f83011eba27aa008c3ed07de0fac1be8e930f8200440d78dbd12ce25844b588d1182e248472186570fc63b9451289e50a022af2772c6571b9a0fbc176853d114a17742f0850508820534473c5670d4e1a9426b88e69c8727b45168ac114ba14044a9ceff1d8506be30b8e4280230fb41f782ed15c22c0c7608a05148a14f432b8dbd12ce25844b588a511a2305c49085dd0bc21f8c2828441029a20c442588e9110612cc0e684d10d51001609182ed00120ecc1be8e93000a29ec50a898f13aa29e430586571c3236f41f783ed12ce25844b58a73116224bc63f88d1182e248447e83150fc61e94542835f002229d478b87ad14a216c43538a77023e3b3a008c53d01aa22942ee81ef035d00160918009000a2b0c6018af906fa2c443918b090022254c415896d12ba3a3639c8cb892a70ecc588872316122be400888fd1157081c64243f3917e2442008cad70c1e36f44b38c7f1d190016091837d00123a4c4558f0b1c32269c4f68a2d07e61e945818005115a20ac60b896d1f3a1f9a002ce19145a27b44d38f0b00220bb41d9837d11fa3cc4104800514ba3eac3f38973112e22fc4ae8dbd07160e24270886e800b38640028961182e1e2c77f8ae6800b386400248ab92a622ac415896d1b7a182c77548ab8022254c1f683ef05da0ecc5f988fd1e620c5410488ab0c16195c6de896712c225ac49788d1182e24847728fb101a2195c73b86a71d7a047c01f85971b0627a2772cdbd12d624844b08c170ac23e84618ce7708a61a9c428817b1dc922ae4f68a2d1f4a3c5c4558a5c92a70fb41f783eb05da0ecc3e0837d12a6182c6de896712c225ac4588c7f11a2305c4908bf311fa3cc418a82090f4a28145228c311f62034475e4f578a9a160a75ec65708a61a945b48b7f104213442a485dc98632b345228a050cae29a41ae850092a72c0c6178a2d134e30c44a98f9680230bb41d980111c32269c4f68a2d15aa185c6de896117f6305c1c487e50fce31d415e86611f1538663058657189336f466187e6802331240088f56932b386456d401185da0ecc30b8dbd12ce25844b588b111a2305c4908bf311fa2d047988315041203544ca86570a7a1f8c2ee88a50a0a110475e84b311d201844e580109d7b1344352499581aa185c6de896b1242258460b89671b9a0fb41f789ed145a2652624cebd15aa2b843058ef8835f14142208b6a824706bc0918a8915ca31247bbc34b06923ddc59e40b3834e02cc0aa4f779e2e29b277ccc2f1b7931260d7812300122b94544854f18262cf45f48ae4986706a44664c13985e36f43028c3107662b943918b2105da30ca488c0af071a0a5615d8270824706bc2eb837d00123a4c0918a7b15ae0a541bf834b06922c444888ac286ff28c44d589f105da0ecc5fe896712c222c45fd8c17062a0e2c3f287e718ea05d40578f9903560dfa5fec2ed076636f43e284e117fa21640bc81830716245618a88b111810a5656b8ac3052a0d2c1a48b1112233b7c52f429595860fbc14a8c0316212166311882f12250a5661783b30e4628c44d582ed1b7a1f144a988c1052a060c375cc3106290a5627082ed0766188c4888915122621d40308f31052222b41c681550016003405d871d10b22222091c1af0bae0bb400483b306fa3a4c091829514ea28544c78c1318921f9c4ba89731162225c45f8dbd1ca21f141c583890c360a44424885f111a1bac77c8a848dd7))))) (q (q (q (ReplayFast.packedGroup 6 0x16458841298226334c4d4409b94f601663928b0e80731ef4176805900f21f9c3f183ef07da00e450a89d514f22a1453a853d0c0e2a0c3b1850311c604a41a68d7880731ef43f383ed07de1f8c04d83490072267c51289e515c22b546dc888512a2256456f8c8f12421d8c0e5850316fe3ae430486a480731ef43f388fb06222c0c30c86150071026e7ac87bd0fce026c30386190c2a269c4f68a2d16060d2c7948c7f1811026e3de87e707da0fbc3f182ed01362c0c5028a45166a1d8c281828f91c604a629e8ee1123e24746e688a5120e159c2ee84391b45026e7948dad12b2248473b40798cae198432f89a713da28b453c8ad5160601e44428f2913ae04a44ac83ed0a0624844258f3d110607345808eb90d5901663de85d700b2026c3f387e307de0fb41478a15131e27545428a750c322a0c3b18b6904723cf4372834d1b722ec414d46e58f7a1f8c3b08a7f142a1f9c1f683ef13aa1d8c425888314e6264450b875f07d629440e6835d0ffa29dc29d87890e121aac2388c1e85370ebc17687a511fa3e3c4a8828d117e0e32147c28f05363d62351c7450fb90a6e1a487bd0fce0fb41f787e305da186430a80db00722cec4df8a05148a2cd43b18b2f16d23cf41d7820d05b63cc445988ad116a3094351878505351a8e50289bf0ebe09b413787310a7e1d143728b1c8073036c1a487bd0fce0fb41f782ed1b7222144a88959183a323c4908bf5062e39dc10782090072213403d80031a56213a147c28f1eb10e3e1d88e4a8703073475c86aa851f1ef43f1875f0fce0fb41f785d705da18641478b3b137e28145228a69166a1d8c3b08b2f16d22c9c11c8f3d0fe60ebc1068af30a760b0418c80d502aa0b642c988ff117e24241c681f304da3282160c7bd0fc61d843f383ef115a226444482b78b1e10fc5f2428f8f7a1f9c1f683ef07d61f8c1a588851e5225444ac8c8f12422fd473b82c1130227346fc89d113d227841ae8a010ffa1d844fc409b8c0a1ef417686510cc2197c32d809b142a263c4ea8a8514ea29dc2aa85fd02963d8c528834d1b72036c4a88c8f117e0c541d78f3d0a061f941c7838b051e0af479e8b6881370adc7ac83490d46036c1c0809b148a04b46448f2887030d2432d865f0cc2194430285d70f7a0bb403c89bf140a2bcc2aa85fd02960e043f28b350eca2da479e83af198a3cc21c0c079140a26fc30a861906921a8432f87bd0fc2140c79e83af1e622cd445988ad116a0b6c49f8bfb190e261c3c742b78cb619441c0865b0ca2229c15b8a111ede28a2453cf7314d11fce52389c107d61ff41ae8acc856f196c32f86510c0a175c1a588851e5225446478bf51e7a0adc09489d11ede27a215bc3eb0a0627844c089d113d20d742aa81130bf60cfc2d582ff0602112402340798cbe198401c83ed00f104a61a58f2912a2323c5fa82b680b3175c3de82ed00b204a43f383ef07da1fcc50a898f13aa2a1453a834d1b72036c4a889591506323c4908b41062a1a941d78eb88fe71ef43f383ed07de0d24188899f144a27945708db9110a25444ac8adf191e24840e58efc86230d243de87e707da0fbc3f182ed01b6302c18889bf140a2cd43b1850304721fcc1d7820d1e623d6c45685410a7e2fec137838d00b605523f9ca05137e0d2406d8c0b023a072448f8dcd116220fc104831686230d2406d8c0b0f7a36e401c89591242114a094c5d70f7a0bb4330865f02522a1c50a898f13aa2a1453a834d1b72036c4a88957183a323c49f856f16820c5418b8451075e081c54183110fca3d445408a7d0e8a1bda188c65f0cc20fb43f0850310a23ae45bf88a709be0b743c7412982523d620e5c2ed07623472094c3490cbe19842eb87bd05da036c60581290fca01e459d89bf140a2cd43b281cb1b9a22c45d18f3116820c5c104804883971ef432885d70692036c6058079137e27045238a051182196c57985550cc2197c5b487f30ebe0bb43b08b2f039605c41d88b771dd60e220e5cb2f140a0d2406d8c0b16d208e448f88c1137e175c1768eb90d5a0c4418b81cb116a0e3c612826d1ef63286398874516390c4644e823905da083c10482710a7e20fc1c788f302aa222400686de80f3036c1a4865f0cc21ef41768db90072254403c8c8f06220c5a605c0a1013a026c356812d10e2247a094c3ed0cbe198401c8b3b166a1944330865f07da00e432d8af306fa04a23f9c2ed05120ebc1068b851eb617f429f814b1efd04a62aa8129023233c46058a4713821c6c59387091a761c3416a851b1e8504a667885aa8073036c1a482ed1b7222144a88959183a323c6438bf5062e08243f9803b007204a202cc7bd00b22a1c50a8a171322275453a8a511efa1f9c3f183eb07de0fb43af8a7306ba2a0c3b187611502214453f887f0ffa3c2c53b8dcd125e14ec5d182d90b25016602c8ca11eb32b8479cc72515bd328679c8a45194239da79cc7bd0fc61d7c3f383ed07de0fac6d68b3b1382291c5028a69159a0d7459a87630ec22cbc4288b2710fe3c2c6e6892f17460b643fe8f5315e51ff62aa8113067e0d0c7018301049e27ac7ac848b0ff93c2e17688c1123e1a9c0e68171076205cc5bb8eff871a3bae13687309b5b1ef43f383ed07de0d2c44289d71e5225444ac8c8f12422fd416086a70d4a07344408a010a522dfa02cc6510cb6) (q (ReplayFast.packedGroup 6 0xbb4579853b0b1e3d4c484843f0dca08e405984fb075e08341c6831904de2e9227dcf3d09f104ae14d80390c1a2b845228a05137e2cec5428979124225cc4838975116237343de82ed168204ac03c8b030a7a181c61189090bba17842568151029e329c5978b1d0e8a1cd44b28f68825700e414d860d05da2a1459d8ae112ea22c45a08c3d09f604ac534865b15e619440e4890f82260d742aa8a471382243c3fe85ab1bce0d041fe8cec921f044c18082ff0b56122c4a144fb89f6072659a81c91509158e69585630a521a9227dca8515c225d44588b4105da04ac5708a8514d21bec3de897511622d047988a45140a26fc4b982ed09f62bcc29d8e2712ea24bc4b9853b0b1e3acc4848f3d087e1b9644088db0dca11e2095ca45140a26fc4ba88b11b9a036c18b8207041e2c74431845102561bda431c56f0ad61854695460d92ea31fc6dc892f0f7a0bb47948a7514a22a0c38c871f14fe29f4306807914f2382c29e86071e4e29da306c4fb14ee196c29d858f08e234ec7a2845f124a0ade2ae83010f410a6e14d82b7167502de30680b68dcb25e44908975125e01fc7cd44f98d4e1a940d081cd0a523bd215bcb35150a33d4235812b0de10a6e01c897518fe0a6c7948a86853700e44ba8c7f1b720a6c00282b709f22a0a284c71914fd13e64c88a170e3e29f42e4846b0dea1bc415687cf0e9e354c03742b7820e00e214dcf2914a1072638d8b2682571d14597410792ea31fc794403980720162064c12b01a2041a05bc14d0bc100e601c85610f7a0df437287e70fc60fac3af80b7150a2cec4df89c1148e28145228acd166a1d845978b27019229a41ae81c916060a6c579854309f20ada160c2ed191e241c18c80e1001a054425985e6856f1ef43f387e30ec6150c28188e310ba0bb415b82c100be0ebc106831901c200340a880ad096623fc48385e689f30bb40b8860d076205345bb85e10e62243c13688c507190ade2a183ef07da212c44185030f7a0e045bf891f123a182449789070bc2164c0a882d88393153c31787fd09f21e8418082ff10c6279a064c37d0f7a1f8c59a8761164e2cbc4e08a850ebe158406484f9160607242a687a106020bfc4eb89e683930d243de87e3166a1d8452289bf0fce0fbc1768af30a8614240e4820d1e623c8c4568899056d142617682c1039507265798543023a1ef43f38a05148a1f8c59a87630a061d844df83ed07de2dfc30481c9123e24bc15b88a489f3153c31787a10bf60c0417f84c713cd032627c86930a9a032227cc54f0f420c0417f84f913cd02de00280b7102903263d0830105fe178c4f340b78f7a1b943f1875f0fce0fac01c837d016e29cc5418761150229fc2848a5106ba3024064871f0e1229f4241874512bd30264c88c0905361a4a604c991142e153c31787fd0f420c0417f892510c73aa4263869b0fe706f430045098f7a2a0c54087e30ec229fc50a875f05da0df46dc8951129e226428480c914f2302429c854d121229dc3f9886298131ef43f1876114fe28543af87a106020bfc492843110c629dc4ebc48b0b560ce43884863929e22643de87e70fc61d841f7854317ca163a064c54f0c5e17ec68287a1098e032417f89248a131424349854d0f420c0417f89250bc7122c38445098a9e1e8418082ff124a13e6263873712e20a1426cc24f0e1502de39280b687073ae46fe429b8b66390a05bc0390dca0a6c1c187bd0fce0fac5338a01016e1a4c580854d0b66377c721835d1442266c1a587bd0fce0fb41f78f2912a2256463f8c8f1242260460486090d4e114c268c1cd1096220a05bc54f0f7a1f9c500834b07da0fbc7948951129e256463f8c8f113224845fa89811cee302405b884b1106073435584d90d4d02de3f184f90a12325c0e6887f10c602dc578868919410e0e1a587bd0fce0fb46dc888512a22564647890712422fd40e58e770e4a28044eb8b0119a6140c5bf86090d4a13442ee85e3070633cc10488fc99a71a4c27c80030d3207045f78b2499431d7c0018ca0998b0c0417f84c7129132865218b250f420c0417f80250916007460fc24f0e21275e317854f069636e44a88c8f05da27342358585019e0c541d688578d462cb23f9c43f0b1d0a6e1a587bd0dca1f9c01c856105da1fcc4eb872505362c043d2854312a2253c4ac8909191e241c44c892110ae2fd42c78593041e3b4a4ebc725160215844eb8af11ac2307a628c2490679307e38e8b2493af36e44ac89211cee253c44c8951120e323c3de87e707de1f8c17685431212163c42b86d70e062f923f9c54f0c5e34143f9872513ad2eee3848aec93af04744c3858508d627363918b1a930f062405f80328fe71c941a582ed06fa299c3d28951191e17243f949818f7a1f9c1f683ef05da0ec41c78c3106291b9601c86e5150a194432d8af3166a229e67885af17651b9632d865100721b946a68a868dcb1b941a687a512a2323c32d86570ca200e4176837d114e29e453b85af0fe5229e3728039069a1e944a88c8f0cae229c3928b00914f0d3432882ed06fa1fcc32d85af109f1c9457847f38a9e18bc5dd857f0b0234142fd80cf031202fc0b4844509ca0c540498085075a132c5bb87dc8dcb00e4628865b0ca21c9414d438f85da0e3a188ca57145e2afa118c23107190a6e5338a2f15e100e601c805994f6) (ReplayFast.packedGroup 6 0x9be2a785810afe1e8407382ff141502de4078ac280b700e43de82ed016e1f041d9805b142a27544eb8a750c2e36f44b3896112d63734458892f17f6305c490826f1c320e2c1c487e70f1631d43f281ab057a194453b8b69047229e42aa814b14ea17f430184e70c9e05c45d1815484df1ef417683ef07da2a0c12e86510cae196c53c8a7703ee294406d8f83062909763f1875f0ec229fc6568a7710c61c2202dc0b70072275c02d87bd1c320ecc12e83810ca2198432f865b0fe6185c6de8961182e1f943fe826f0a830bb44b08bfb07120af41c58967116222cc041884b16d2228c43d8f950a8214fc0aa82091f211fce12e83810cb619443de8e190fe50e061d987bd05da1f9c4ba897312f222c444b88bf124222cc6de8e510f8a0e2c4738ca70c36185c39c884915be217c39d8ad90de6081c7db425d8f7a38641d982ed04ba1f9c1c08617046a1a864118dbc87030d241c087bd05da3ec470c899f13ca3eaa12ec34907020bb47d883b312ea25cc4588897117e22cc5e78f311b7a0e2c1c482090c3621ba02dc3b30f7a0bb41f783ed00b62af44cd8a2113c2185c6de896712c225ac6e688b1182e248411a8a5708a6140c7c38c310ca2195c32d8f81158108d61a48c4e80b7016c32886570cb6097435087f304de08d43fec9ed13a207dc4f4426f945a28440fb8a28846b194432b865b13020bb41d98dbd12ce22c4459896117f6373432f83ed07de1ef4281884504721ff406a80dd02aa0e3411a826f0a7e209445284390acd08d61768dbd07660fbc06e865f07da212c4418967116222cc4b58921046926065338ba516011ff64598f868fe73ebc56a46a18c2e3ebc0d7425d87660bb41a4838104ba279430b80db1b7a0e0e41183148703289430b80db181509763de82ed06923ec432b83b304ba36f44b3896111622fec5e783151e6233c212ec7bd05da0d247d887e10cbe186c30b86a1133e1fcc56f405b98660d7c4c08ddf070225ac4908ca70f7a258460b87e312ce24bc45883ed07de097402d83af18620fac30b81af144e268456f8a590ec61d842818adb10ba1ff407080ad15a509761c0896b1242329c3de8961182e1f8c17683b312ce22c44598bfb1b460e0c12e80dd192909763de82ed076622c445983ed07de097426886a687071ef43f182ed11660fb41f78adf0ec6140c425889d11060e0c0b987890d51368e30e8da293030e044b58921194e258460b896711623cc44c08ddf857e2742653ca250c2e329a6d6cee70a0526061d982ed11620c5445989810f7a1f8c1f683ef1862368e30d86171cba3cba1c0c3ed07de0ecc3de8dbd1ca21f1430d8617133e28944f28adf0e7e3cbc417876311061f8c4bc8921070130ce1f683ef07661ef417683491f6230cc4b3896112d622c45fd88d1182e24844598bcf062a3cc43f1820901b6034451289e515be1d8c2818f2f1dce184475e4c338f7a0bb41a48fb107da0ecc6de87c50c36185c305899f144a279456f873f1e5e21343b188a30fc625d44b988b1117e08c65e78c330461275e05b87c1000a275c40b4d538a9a153c7614d4d88d6160a68ec5450b1d072e0e58ec293b7153c5778aeb0f420c0417f894d1416276c5bd48b3805600b418c47f38a063cbc3f982db0e7e22cc49f878e99e308247d64ca7814202743544be58f7a1f9c1f78be505b216624e2cdbd1b261a9249ac60b1b7905ee49a874282e7016c176817b02e608c418c428f8b961eba0e5c35f0fd902de01c8005016e2a1c4078a7283931c4c53e40b7807200140e480b715c62b3c14781cb14d6243e1bb82be91f703fc7a9486388e2158e29d858e839725d44588dcd1386292450482ed0692036c0e58317040e083c4318f6b163d0a3e147865b197e2bd2147cb370f7a1f9c3f183eb06be1d7c3b08b2914962714384870b08fe120c126824f128e3d0c1808115067d02de407856315961ef41768abd1582266c4f086570a7a181c147897512e625e46e688a5120e248440f80b70bba17842568151029e329c564890f15890a3e303865713c228843de82ed0fce1f8c1f783ed11f61d8c1478b688ac7158c669ca5706ca0afc52b4ca1887e11e2604c365057d2e960fb8af08ac70bb41a48acb174a25d44bc88b11242072c55e8c0901b60d244588bf313c228846e6831710c6083c5628315075a158c40f86050d462b2264fc30105fe252264bc72f187b1f3c2fd4c238b762dc25d2c7bd174a3026328865b157e15542dd85a3090a1c6c5634ba58fc61d7c3b08ac70e161c24126847f056e25220e4c1c9159e275e4ad80388fe70d240e58f3116fd072601c80050fe6203c0e447f3800a00e4407811d1446013c2e38acb0e422b1423586e589561bc425384ef0c1b144407b44fb85fe251a1d7c2ed075e3cb214dc95b159d07266b28a568257171c7cf40798fe617ea01cc00500721f0440a40598c2e3be201cc05900720a6c3068a85167604ac1a38349159a29a427d865b00f22bcc37281c889f72cd427d81c892bf1bdc4b2873489f72b8450289bf12f224844b989070f7a0bb427d8b030a7a181c48480b70bba17842568151029e329c5978b1d121f1d14787873489f71bec5348acd0bae1b945798ae112ea373427d861901ba3502372ca471382243c64f87fc89f72b845228a05137e2a144bc892112e622fc4ba892f1162))) (q (q (ReplayFast.packedGroup 6 0x1772431c3ed1e620bb45f987bd10c625cc44b88bf0e4a36f45228ae10c4221be30f823090c73be446187bd0fc61d8c1f683ef179e082479882ed07660c545f9850310de23fc3928ae11682218c7738dbd118a25b2437c2ed07660c5444b88bf1b7a0e3c773485d87661ef417688ad10562fec60b896d0fce1f8c6de87c518621c943af8763165e1ce439e89bf140a291479781791dfd0af61d987bd05da0df45f98315019e390c15e87e712ea25cc44b88bf0e4a36f43e28389071628145228a0f160618141c786110e7209b40a885db0b02161c5978b79114a154423686db0e6a1cc4593876f09910af617683b3062a033c1be82bd12e6225c3928dbd141e181466c42bd87da2f3c1048f3105da0ecc18a856113de1ef43f187610ec621bc15e854310ba230c2818ef98e4a2812461c7251489217642e889d04e23bd41c688c11186229448686df0882179a77ac151029a0382437c7bd0fc61d8c1f683ef179e082479882ed07660c545f980d701a20af42a1886f12c223443928a05148a211479788250c220b7a437c3b30f7a1e143e242bd8e4a2c0a004cb3500122bc44378adf057a0d2c1d982ed062a08d40678a671dd70774770c35d1e4121be1a583b30e462c6c176854d1dc20c540678d4c80130d2c5208a0107661ef4176886f15be14ec7948951129e323c44c8c17062a08d47a980ad0b1e1f9c00487e290df1c8c58d886f1dc31ef44568c170fc61d7c38e8f05164921be1a5872310de2c6a366c1dd0d993af67058ebc9da70abc1ef4e438a9e18942c0485b90b619c2083c107000a390c75ecacf1d7317347254e5d8c7e1f6a725c80d0f51390e0838e27800a382e40985cd17e1041e0838a73020e2a1c0028a811022264450b8dfd9df618fc6fe4df988a2033c2b54d2b8f7a0fb467bc7650fc90e1e3a783869373336c57f89b918f5336e6958745006a00dc37b41419bf2029405481410da5273631c82338a9a16020e5c1dd19b5041e62881cb000a041c32889cd0e4a27045238b3b04662bcc2da8cf71bfa2cba119ca47138219941198b029bfb3bec72d83d71be137e605280a90da1377e01f803b0b2927363288b35166e290c4de89cd15e216d467b872312aa2c6a6d1c717164927364de8a430cca2c0463d89cc820f072c0838f4d000a1c9452389c119ea34ac5974d9380c223c21d8c2ed07623e42695cbeb07b22552678c3ad0851041e59a8b370f7a33c408387e299e31d7c59689811399336e2dc8d72839700140e58c50994f0d2c5664c5195961c945664b718b82336a4ebc5c1138f18942a78f9e908316d45b841cb90223d32002c841138e1f040e58aa3152a001440b89d70cb632fc548461b9862313c68c861b0e7a1f0a627c61d076e1f1a619c2ff18a1275e00289c70f82205c0e58a9d10822a8c4eb8a9498630ed4609c73f0f89302e4978dcd1ea6047c6a049d78f7a0d7c63c82bf1aea2a3c5298a910c2e275c3f18ba592ea25e4505cdcd125e24846a08f1f1ea5275e3c487850d4a364c3e149c7839600145508841101e2a324d0c1050b2526063a28fa69083072c0138a9e862f1c9453741f78bfa261c2c241cb8072072c5448841167a07dc1a48a6d068e0afa0fbca8903ee2c844f78b3883ef2a244208b3d03ee20ac4b683171b79245610e86f2862f3ad458a861715ca153c302812a83ef2a244208b3d162a21bc57286171b7a259c17683b3151208d45368bcf040e0c5c32881f71b9a239e7b58566862f2a2430b8dbd12ce37345a08f3107660bb44b58921125e08d452689c715a22ce418b84f91ea62bda433c8671b7921be4558bce90830d2c77c8b15069601645728eb50a9e304a0e5c039000a2cfc1bf81ca83ef14ec29e8af703ee2c1a411c84110910dfe4078ad0862f29b45268a0d138e1a9c35281c70a5216f41ae81130286033c18b8d2b0ad10af65d88f28839700e45448e33167902de235805b8a9a16bc2bf403980b6001401c80b716260ecc53d8a31135627c43de82ed102e2c3c15e81cb15ae0dfc3f38c750fca1d944118a5f06ee21bc4b08bfb071606ac2a085d700ae3b0a437cb0d0ebe0ecc3de87c50e721cec7d38b0890470ecc1768349046a22b44158bfb12da0e2c6de81ab0c1e3e2a1bfcad7076628c44d582ed12ea25cc4588897117e36f43e2838b0712239c307861f0c421ce439d882f109a2c24160c87b11461bcc103831901aa15940aa88a500fa0a3e0fa82708397072c1a38349051d072e16085610f7a0dfc2eb81ca8ffb0bb430285d91baa0e2c0678914858315841d98a3113561ef417687e712ea25cc4588897117e36f43e288e707160e2439c873d0e7605e442c8849109a018458485db10be228c47488a503ea09c404086f3040e2f3c1a482c0857b001401c805b016e205c5878b1314f60d7c15e8ad7104621bc3fe42db87de0fb442888ed0c3e1884797873f05b614ac3c7486f876628c44d589f10f7a0bb411a882b12da36f43e2861f0c421cfc797866d1aea2ba2411c05b0072001405b88231625218e17683b3046a187c3108f2f075e035416c8f5290470bb41d98a7b15ae27c44d58a310fe608d43fec2bf14bd08c642688a307660bb411847f387661ef4456882b182e25b43f18dbd0f8a1d8c30f86210e7e3cba1c0c3ed07de1ef46d6428f851e297a15ec039000a016c05b895b102d) (ReplayFast.packedGroup 6 0x26083800500120af4392814f04de217412b426f8e4a09bc5228a05137e0ecc17686650bb22bcc4b385b90b5a22c4534823515c1095e392826f148a28144df838112c20a2412b43818e4a09bc5228a05137e0ecc3de82ed0d3e36f45fe86210c3e0a244568235075e29a433785b915e509be137885d070109be332826e8703291450283b305da12bc4b3896111622fec5e783151e6208242e08ae1046a2d0453485b915e619b41c044af948a28144df82570dbe19b4137c5b515e5095e2e08ae0829f0af43928a470ca2053c25783470692329c53482570cca2bcc09489a902260ffc1fe85590aae16a44a184810035095e15e8725069229a45228a050ca20ecc3de82ed16063b94579866f0cda095c4b08bfb182e0e2c3f2814b0a8208dc57042579606291450289bf07661ef41768dbd0f8a30c439e873b163a09bc310882f16fe21ec5b48d2b04ae25d44b988b1117e0c647c6838a895f053c15e8725148a28144df83b30f7a0bb425786690cd617644b3896111622fec60b8bcf1e620e24695820917b91766335866907661ef41768dbd18621764308861307162dfc4628b6912f634aa257c2bd0e4a291450289bf07660bb458184af12ce25844588289062a2b840678e42895f0af43928a45140a26fc1d987bd05da1a7c6de87c517fa1cf43108289115a2b3418a8235019e29a40ee83af0cde3b8457943af87661ef41768f93119a3a6c695428987661ef41768bfb182e0e2c6958c7503563e2a0a7c2bd0e4a19441f5814f068e0d2453483af12ce04a44588af30cca0af4392834914d20ebc4b08bfb12d224fc4b38acd03ba1f845228a05137e19441d987bd05da2c0c7728af30cda188c257853b11120a2412d873d0e7e21f6797825707610a2629d8a05148a140c5818dcd07da0fbc4df87bd0a4a1b2c315862716fa0a2402e850305da3e24797405d84720bb402e84d70ada0354773815503ea0e3212dc25b0f1d188e5228a05137e1a7c16d84af84de33d21d7ca45140a26fc1d987bd1b7a1f14618873b095e2c745228a05137e194413789110cda3b94579414f857a1c945228a05137e0ecc3de82ed06fa283c0a788ad10562fec4b68dbd0f8a30c439e83af095f2c0c3348862875f18141f68a45140a27044df86510f7a09bc31089111a3219b444d8af30aaa32342d185fb0bfa045c224814b00860e340f4827084df271c570414f8e4a2b3432883b305da1a7c5e783150412033c0a78961075e199457988a715c208d413743af97f60bb418a80cf1e622b341f683ef148a28143de8b031c862b8411a8b4114d207747708af30cda36b20a7cf31148a28144df865107661ef41768dbd0f8a0e3c39e882f1e5e244c334866d0c462c0c57982351de1002608383b30f7a0bb40028c5100120af439289bf140a291425787e712ea25cc458892f112e22fc6de87c518620e241c587390e7a05e45bf8d1910ca21d41d7834914d216e42e28af315c2053c0598f52895f1c94257885d8692173c53444af8e4a21742e083b305da2b84257823515e616e453442bd87661ef459a89bb14820d2c3918f29110a254444b8c8f1b7a1f141c784e102f721340bd426f9dd629a2004c10707661ef41768005001209bc15e87e712ea25cc45888971b7a1f1439c873b075e0d2c1a48af3163a29a40ee81131dc232340678b030632183c1038be315c10ebe1be8bcf0e4a081c3798a0e857b0fac15e834706960d244e08af314d2044c19f83430f3e0bfc18085a708fa011215ec3ed07661ef4176885d17e60c5479880cf057a25cc44b88bf0e4a36f43e28a4515e618141c7873d0462183c1198ae0857b1ef43f187610ebe1c945798cad164d09be002810700120ecc3de82ed0d3e0af41a58349137e28145228a6903ba09bc3f3897512e624bc44b88bf1b7a1f14618838907161ce439e873b04da05e45bf8d19165e219443a889b029e216405987310a76166439a851b114a10fc0fa887d04e21bec1598782829f24bc2a1814f02a2229408281f50b3210fc40e426f857a0d2c1a48a69148a28144df83b30f7a0df413788ad10561fcc60b896d0fc636f43e28c310ebe1d8c59786050e721cec4318b63160509be1f782bd06960d245228a05137e0ecc3de82ed04de2b841d7897512e624bc44b8dbd1862188430f882f10d232544d0c53b01aa26821d7c53b0f7a0bb43f187610ec60ebc06a82d90dbe259c49788a50b3210fc5f246df8f7a36f46188910875f140c1d987bd05da0ebc18c8209041e24446de89671b9a22942b684390dbd2446310861f1e5d09be1f582bd06960d245348a45140a26fc1a383b30f7a0bb42b0826f16063be44b98897117e36f461886110c263464417889b10c2095c18c80e10016244277cc5430f7a1f8c3b087631df2033c0a180ff0b2623fc44b8dbd1862218a77cc50307661ef417683af0632082410788631b7a259c4b088a511a21b7c22085dc90c718443098f2e84df0d2c1a48a69068e390c31280cf0632083c1378b1c857b0ecc3de82ed10ba2fcc18a8f31057a12bc3f3897512e624bc44b88bf0e4a36f41c58a4515c2188430f85650c1e34642c98875016512be77c88630a86230c2578973112e1c946de860f15c112be3de87e30ec62f3c1048f3105da0ecc18a8bf30a061c945708b4101aa183c79788211b7a12bc5bcc96111a2)) (q (ReplayFast.packedGroup 6 0xecc3de82ed0d3e29d40648a85024201ec4b98d2b0fca31d43af8a810022259c4b088b117f60e241c581ab0106228c32c8bcf068e1eb44098a72802327544c78a1507661ef43e285d90e721cec53c8a7d0a9e0042090ca7513aa263c50a83b30f7a0bb43f3897512e622c44978897117e36f43e28c3107120e2c30281790e7a1cec42c882f109a21242ed815110c2223c45281f5042620945e78319087e033c77a8dd50242165c53b40c994ea27544c78a1507661ef4176869f00ba1f9c6958c750ca203244b3896111622fec1c4838b029606ac422888d02520d345288a2f14ee199411b8a7882531c7c18981ed051a084a064c9d5131e28541d987bd0f8a176439d8a79138e29f202ec3b305da25d44b988b1112e22fc6de87c518620e241c5873d0e7605e4417884d10b2218444785db114a07d4109831306320d3477a404994e6382c5418a850092017410485c114ea27544c78a1507660bb43d28951112e323c36f83150cda036c53b85b914a101763f0865107da0fbc1f58a8313aa263c50a87bd05da1a7c02e8347069a29440948a770cda19944188a7911be032453a853b0dbe259c6e6892f114a1c6412a8ba31a960b6421c84790b29095636f896117f625a449f896711620fb41f7883111e2140c11c83b30f7a0bb430f8621122214ac39f878f05260a2c118c3191f1a0e32064ca83138e05ca02ec69f00ba30bc32883ef13aa263c50a87bd1b7a30c436f860f0c3e18843368a7916fe29dc44085551dca16940e78a5101fe036c6dc8c89024d01761d982ed14ea017453a89d5131e28541d987bd0d3e36f43e28c310e7a1cec2578a7d0c26271c53c4049950a2a0c02480c904130d340c2c5cf14a103261d987bd0f4a25444a78897182e09bc3e24049950a2a0c3de8049069a03240c2896712c224bc60b825c830b275450a898f0fe629441f783b30f7a0bb46de87c518621b7c307861f0c421cec3b18a7916fe21343f18865111e25d40c281ef94ee19cc7724185925e14ec4d088a5063205fe0f7821281932a1454187bd14ea03244b08c170fc61d7c3b08a7f1e0a05ce38f8a7c819329d454183b30f7a1f1439c873b197229f2024ca7313aa263c50a83b305da012453a87f3062a033c06d8a5106ba0774770814314ee03fc040c53b0b2601fe6aa87a480930ecc176804900bb259c45883130e3e081c6428a7c80930ecc3de82ed0f8a1ce439d8a7d0f0a1f8c4ba88b11e920c4a004c107000a002415e825700921734663805c80f70ecc3de82ed112e22fc6de87c5186217641c5873d02f2216202ec3f300ba0ebc1d987bd05da01ec064805d075e0204456807e810336f431087bd1862187c42688a30766183c1768bfb182e0a241c48d2b125901fe02e87bd13de0ecc3e2873905da08d45e782070a823dc203dc7bd00fe01ec04086691f2501761d783f300b9017e103883c80bb0ecc3de82ed0d3e017402f80c992ce25844588bfb182e2f3c7988389071634ac10481ab04e2228c1c0808280bf0ecc3de8dbd17fa19942ec89e50ffa27a202ec7bd0cd231d46618bfc8093173415e825701920bb41d982df12ce22c44598961182e2fec4b4893f12d601241a483ed0f7a1a7c1c083f30c46017439e873f00be05fc33485031e5e227406e8173029a06120bfc69f00920b7c4b38969127e25845fd8c1707020fcc02e873f0e7a0bb41d988b111660d24328817f0cda21f20bfc6230a822b047728abe80bf0fcc1c087e10ca21a7c302860f05b619b40bf825880bb0bb41d988b1116637343f083ed07de1ef412d84ff05b62144476805d0a7a14ac26b856680bb0fbc1f6883112320bb41d988b111661f8416d85031b9a1ef4338853b114a01741f683ef10a223b4295405d80be0172024c7e107da0ecc3de82ed075e0e041f982df12ce25a44b088b1127e2fec60b8b41179e0c54798820901aa0c4402482550e7a3cbc3348230809337341f683ef0f7a13fc024431191623cc45a0860f10dd0b7e1f98381075e19446de86df0c0a183c336883b04b32b245608abf0aaa1e8466285fa8193331c064417f90261b32064c2bd07da0fbc12b865107660bb434f89ef07020fcc286817f12ce22c45e78315019e390c16f86690cca2144425887f10d20c4406b81cf04b20322188c5410621032643880c885bf20ec560417f8a1a0fcc1c083af07da19441d987bd05da1a7c6de87c51862181439c873d095e05c4309838f030605fc0bc88ad116a2fec643838d096219b4281889d04e207a40fa88890a7216342c0857f024e188c07382df158a11944a4462394ae15064098f1a8a1b20ec55e44b187d612c46ea8bc3017a28bc01944b1957e2b9c1af89da895f21643348f2e85bf204c78b42578b9a095a15ec5cd07661ef412b82bd0fce25d44b988970f8a1ce439d8cc711622f3c10386f30f52204c56242bd84ae331c1f683ef07661ef41768381075e0fcc15e896712c222c45fd88d1182e2f3c18a8f310fc608243b18b69113a09c41c68175015e2dfc77388210c2233cc16f43f39076288215ec7bd07661f1439e8dbd18620ebc1c083ed05da0af47978849109a1d8c45187e312ea25cc4bb88b1117e2f3c18a823104120fcc41285490962229421f878d0a190ebe41d899a870320ec4f042bd8f7a0e3c4568c1704df1e143f1425790762b2a0a7c2a705cd) (ReplayFast.packedGroup 6 0x4e00982f08623004c18841078026041a1c3c013070d0ec600983b09cb7004c72d490b8026242a138c01304e10b7e00982de82a3004c0a84c6f802631ba4d6c01313592d0e0098b4291cb004c4724c37802630da676c01319d938460098f429be7004c77d49b5802626d26f8c0131d750236009808c939f004c4e7408b8026022a021c013008527ae00989ea811f004c0474045802601126f4c0131d41011e009804693cf004c4f34dd5802637ca651c0131be131ee0098e1098a3004c6f4475b80261d6a615c01318f5255600989549843004c6154b8580262e12037c01300dd2e260098b8896ef004c5bb4b9580262e525f9c199031a0e9a20fc013008a011c6288927083e1c3449485c717e5107e009841f012e3084009841f0f3e328c2bf84f30b02011c02081950fb612a4009808f004a03dc4068dd498a3314420f4e4d8f7619943f14dfd8b9200ca651c013083e025c3e787d50c86328a20fc025083e3756660894299e7004c3cf8cf2883f004c20f86390c82023c07b80470082171c2544dad89ca13221cac2a10729355615382e89983004c02280470e32330220fc7d70fba107c4a44cf38b623a8220fc013082e107c4f54cd7831605a2663c75f0e21331614f828498d7004c6354cc18e1a24a2651ce5b127132560c981e0991306340b5492580261d140128927008a010c3908c27124931ae3af876113ce24a262bc32706560dbc115499180262642628c745127130865bb8938937b196c35249b190061f5a4c8c8111bf921be1ad83f51d0d1ece20086a186b60d0a338c3630f6501ee409807a806f1a845e740318ee219c200bc76d0fed00560dc811a8027004c4de80370e4226c2009c031002e0054009899106c621ba609c5430ca6163a5fec0ff06892f762388bdc97f71afc2fe4bf38e2a250a5f2c119068923c631487d68a1b19b400140318062005c00a8013124a00dc4d88721004900d64788250806300dc4d88031002e0054009803504ce0094123850c83df10040f748f185aa23c25e6c543179921be437894297bb14942524bcd8cca164a5e1c0ff18d52ec63dd86650fcd2df62a186530b252d8e30b8d4a96831c4c0124a0f8db61b7441249db8bf6271e290872e834b1dcc34587fe8347068c0d287e693830b2417449a186ba044c5cd499b822616e4646498f868a25ee1ae811a85a70b4c1284037806e00d437a49778f721f12437c86f004925b61e5832a92d3183c3db87c6925b14f430785689233185c6de49138b663d5a488c281075523e6446821291e30b3439848ed850210341d548cd85a20eaa463c0db11f2343a45ac3830f8922ce0578152914f0ee4609489d8f4a35542ca488b8c5e22162a7858490fb195c3dd87e70bc20fac0a583a490e3187c3e148698a7a21a21dec82f118e0ef2437c037006a1c7c660461b8f72186a434c0db04a921961e283a290bb0efc1d147fd85960b9a3f9c4010fed1f863de83ef1c9903261a680c88f5b200c3fa478d8ec6197c3f14395872a0a12373c6770ff11b7e40887da8db30ecc4b146cd84860ff41a1467185021cc2311c8970f86307448486e70acd0cde19b813e8bb3070c0de83a68b1b1b5c36c881c8a8317443d7450d8e2624a227fc5cd0f5112c640687aa865f0cbc38544af894e1834255443f87f620243fc4439911225821f9c5190c0108ce2d6823287631d243a3806e875f03cc193431388961444247431187b60f7403742f18fb21f5c1ed83dd17990b7e3ec87d70de6066466b42db8a7a3c9216cc53b01b623e42b542c18886123a15ec3a505420eaa149cc5f07520b3c72a428d836e077a145c35917aa0cf405e840902350a261cd87bf155909c611287490e8e0c94194819500dd09be3dc839b15590976519801b0032251212dc3b90e821f1212cc6d905de242212bc359067909561d9860f062a30842b4420986d230420fac68f0eee1ffa0f7c80b1ca50616123836304cd034606882f1062905462c085830332315a094c04d094d0486233805a820f006c00e8042816719a400140839eca15aa03dc5c317e1017629e85e0809302f40194011800a041c0048a15131e2754541804900220174041807b0b9a2a12041c3b30f7a0bb44a8894f18fe225c60b8dbd18621f9c30f862116fe048203dcdb9030901764ea898f142a1ef434f8a750b8a170c5288a851b7201744a8807b0fcd00464ea8a1507661ef4176801101662a1409487e71a561f9463a875f150205444b3896111622fec1c4838b0356020c4518659198e2f3a0a8c3b30f7a1f1439c873b1f5104a64c78a1507660bb44ba89731162225c45f8dbd0f8a30c41c4838b0c1e187c31087390e7620bc42682c114f902ce00889d5142a0ecc3de82ed016605444b3896111622fec60b8389071634ac63a81ab16d208e4445889d02521964765834d06320ec452880cf01aa077477081550cca29da0a8c65113aa263c50a83b30f7a0bb46de87c51862176430f862114f220bc4268b7f10f6223c09088b118fe1e941a68a511dca29dc337866d16d234ac4b988bf0716328c0aa41218f7a23044ba838b1a5631d40d58b688193036c6dc8bb1062902ce008898f142a0ecc3de82ed0fce25d44b988b1125e225c45f8dbd18620e241c5860f0c3e188453c882f109a21ec44780b302520d345288f5303dd00464ea898f142a)))) (q (q (ReplayFast.packedGroup 6 0x372a5f6c8f5146e11946b18b4f11ea28dc232855117da16142bf802100c637f25f6c8f5146e119469f8d630dea35c42e48a1317da0e5c7d78966872f18146848dbd0f9a293c5118a1f075a0e5c6894faf98fe36e2690c2251a413d961d987c48b97172c7d34d3f9ac623d451b8087010a02246ee8bc908d63d9452385c90dea2d3c23f8a13040e08640918d3f012e36e42a98951191e2f3c50f8fad860a1e826b1ca171f5a358c5234fad91ea377451b4fab84021e827d4c8090f513b7e4048ede9f4f0de43d74fa583f608aa7d1c5c90b013e861418730982b155460a4f57814e029403280631eae10ba7cec23f067936663dc8d989f370fec3fb4f999002316a7c5c01f1f15322e4028c8a9f1707e46284f818ab2155c04b4f7b880233ea68ac0a7014a0d6c68a484786a6211a7aec02100652fc64078bf09c8336843f24dd38c2e34226e5cc990065343632d853b0c2e163c7208d0891eb343447a8d01142e1c845214da5845e08126bec2f504ad215617e8e068d3b1e840e5c55d0ab6025a0bbc26b04d207e411641418396289c052817701521704365814110aa291c4038089010a377451b8a430e2628ec6be869d0a9e028c255845d1ba521560e58a270b8205dc05280a90d9621540448085149e3dec34e8da5090a372c51d4da58396289c2e08da490ab02a40e58a270b82028c2558141014a05dc05481cb144e170436586770fde2154044806708d6117426489e3147d3d362e18ef386c61eba707c54f1b2d37662a68d968c23184c3088b7e93e711944f941418396289c2e0814082ef072c513862502ed2e363f381ad0b25211e1fa8e0e8397072c2e788468397288c5c68a4f108e028c0a08813148e11bc0e58a2a9b3b1ed44798dcd182e259c3f187851a11357631087c68293029405180630292051c05e80fc9a3f174468f4d5b867e3bcc1a14b8d971a201c5238a43108e1c643928a3b1e9a285a5c6c8470b9e050250dc5dd0f8612b439c872e908f211c5278dd914363e045238d5d0f49286e6ec8847149e286c3288b8c8c47188c22c4b8d8ff210045114a1b929e22644a88c1d108e293c6ec8d5b0a76284c05480a50b2603fc5c686cf0c0a286a5c6cc1d108e293c5098d5b10aa292c7ae8a1b9a1e286c5b28a22908f290c42a8a4b0f6a356c6ec853b142602a40528f81148e36744a8894f183a225c60b8899171a1f8c2c7875f0ec2211a5c6c6510d9e18145c68d091f16159a7c0cdd91f013e5e2ad87a09bb320cc6ec8a469f2b0d647c84f9386c63e462e687ae9067288c4198a429f1f040c33785929f0b0d6c7024833814e028c38c87251065142e2858f8498ef226460b8c76971f15745c74f59843e0caa6cec7a51a7e36726adca2b1ab6291c6ec8f589f1b25d44b98dcd112e2e442b34f8b88a233827c4ccb312593e1e60385669eff28fc2fd84c70c992d9e5b387a49ab7290c51585b51ab53df63cf855901f20caa693ca13068e0d341a78a1b142e089469348559efe21524b7c4c70bf5215642a8f8112dd215642a8f7c9f07111c3d04f818b9a05027becf7d0fad3dfe4088a229ef702a40528f7b0d953df631481769ef719cc2378a2a9ef3381c5ed4f778b3e1e827b9c113027d3dc619480bd18a13dbe072813e9ed7200c3ed4f698c5e05da7b2c0a9014611ac2524f6382ce0ea272bc0a501460d1c085813e9b2736fc52742b9991e225c1dd831b0572395a296cd930a593d7604380850112185c3078a330cee2f6a7adc1670c01344e05380a51a253d662db81409eaf10b41fd83e69ea318146bb4f4d814e028c123836104d13d0e2a88e96980f11443784b9188a233843e1446f9e862e445c68f51146e28ec05480a300ce12a42558471088611bc7a687a5129e305c44c858f0b2e1e4c07f87e707d6301c1a282470e46285a7a8c0a9014a194432d86cb14653d3605380a50146021c0428089068e34fc5098147029202f40798097049a048c134834b142d2e467a18a3b015202940518bc9095212ac513847108a214ec7a688ff120a30744ac856b0f4a033c1a38d3f17213d3629d8f43147602a405280a30b1e1654328865b01fe28cc36586050ace30744a887a5068e051c69f8a129e87162437d80a9014602247964f3d81e61602796c4a9058212aa707c0a7014a383a793c74708c61cbc28f844e9e470fd4790818916e53c861a983269c470f2c7114f1b86820b4c19f4f17804203e2785c2830e6933061948325032a3302782c2f7064a0f1e1e383c900dd3bfe17c8329064a1bcc37a819509e63306157806e84e328ec37986f504e22c9417c82fb08be330267bc28107460b5c39842b5856a33da77ec7c30f8e1cf41db8d189df70dbc1b8804e921b24344bc4ef98a9a16c42bf454b89ea066403745498a92152a425c2f7075d0bce0c3816a83e7241c3dd85dd00ba1f9c28281a9015e05d4161884b108a2da443d882503e6054c17989089dbb179c2ee81a902f23b7277acb7707ba1f6a464c2450e150fc61d983b907e2232468c4ef1880a1fe2775c8051dcf1de420187f69dcb1c2c384847f049a011a770c0ed01ea05aa1f9c54f07e63412664ccc91a813aee0638e909257284c00d801d003224aa294c5290c2a26f2750c79f067a0d040df811a862712ac18984a69d37030c07d4d1d832a00ca219c32901863142178c4331a39) (q (ReplayFast.packedGroup 6 0x349439c88f30de6226410f81cb11ea28dc6ee8a2700c60d1c6ba8a2b0a76050451987ab1446214c404884714963d4c5278e930c2e03fc7c687e707d62252031c8f5146e05045198a2300c63774429836b144e292c6ba8a2b1a4a14ec4798c17113202dc2c7846f08e21c243d5875f1012364a237c8f5146e018c511836b1aea28ac4298a4b1a4a23cc44c8ddd144e02dc7a980ff02921ce4379821f0cbe021c1288bd4816f23d451b80631446214c52581490e721bcc10f836b1aea28ac2f481ca81530bd41a984010679018e5238a2311ea28dc0a080b71456018c527846f147e11ac22f8a270b361754694853b012e0da43d2821f19aa349a031ca47016e288c47a8a37028202a405380a501460194033806309561bc419c875919160f547b488050baa0da42174063816e28ac51180631916292c61d8d2480c723d451b846b08a2050403180671a2a193a2cdca47144e28ac511814114660294051846f0f4a17544a7836901ca22645b3813e816f23d451b859b08be34a43d0859b08a202dc51381411466021c04280890a7215545ed860719d330ec2b3459b8152028c2cd40b78b1233a447a80b7146d193606783268b3712ac252859b08fa1932692c1490e7223d451b86f11a4a11ac5134d2791ea28dc37a8df90651349647a8a37028228cc0a486170e72301c6a54d23803e087c6284d2186061e8268bc54d0f4134563028ce91ed21e9451389511a2730746a54a3f91ea28dc51f86f0839705045198087010a0224328865317b6072c7bf4d01889a132251fca3f067323d451b87390e8a0ce25f6c2fd08160cf24cec2f502260d5c1a048af82260d746ad469d803e00ca1cbc2f518a23dc400f8f1a8673052452543378c2e30bc6844149872e289c0a08a330c2e021c0428089066e0524511869d145626745238a4317da259c3e18e2f0f9a1ee45ed83ad147e287c19c88ae97db23d451b8dcd1a9611443928b4f142d282e7c68dbe933b1a745158a2302920dac1cb8a27028228cc30b82bf14261eac4048a4f1a12196c47bc967141625aa34ec397144e0504519899d148e0524511836b066e185c34e89671b9a23dc3d0499d82920cdc1cb8a27028228cc30b88f5146e02a4051869d12ce373463f87a5133a033c2b7845109561bd42de83231a4d26761a388f5146e02940518329044a285c1a78f73142523de47a8a370a723e042b4821f1a491a7619b81411466021c04280891c5e3de20a4c69d144605241a38397144e050451986170f8223dc6848a4f10123d5a47bc149072e289c4b3892f068e02240438085024605045198835149e23dc50b80050692287c4ce8b9b16cf03fc04c48f7906a293c3da8a4312c2305c4b388b11b9a05045198617014e02946808d231476081c3b087e51b7e0fac4ce842501b6207c1d6879b063105261a38089010e02140918397144e05045198617015202940518a47069a284c0a48b6712ce373449785bd145614ec6a08d4b019e114409f88f709492d9e511814114660e5c51386171b7a1f3450f83ad1a2d228605380a31a051a7634e8a47114237344b38b671445228634e8a470112021c0428123066e0e5c51381411466185c3e088a112ce288c6848a4f10121e847ab853906ee207c5094b67872e289c0a08a330c2e20d4457cd09149d22864508a1f0d3a291c0448087010a048c19b8397144e05045198617125e22bc5158d0f1a82352c50980cf08a22d9c3d08a2b144e1f040a08a33014a028c032806303960d9409f80ff0132293c41a840b07d238d419e4b67945623d451b8141146602940518087010a02245ed8b7d01fe04fc1bc8f4511cf157c3d048af8112021c0428123066e0e5c51381411466185c47388af103d239e2c4869d133a291a450c089010e02140918337072e289c0a08a330c2e1ee41d987cb12ce373445888af179e081c0a08a330c2e23d44738a368d3b0224043808502461a7450f86d98f721b6234ec397144e0504519861716ce05045198337072e289c30b8087010a02243da87b70f4a293c51f8bdb12a2225c3e68a23075a0ce61fd83a305061a7219bc8a10112021c0428339148e0bd40918bed14260e5c3e0806500c60df43dc83e70db2029c05280a300c60d1c5118301084a03f419b4bed9ad20e5c51381411466185c1a680db0f4a35dc4a887931b5d2f263dc83b311690ce618082f5067205045198397144e185c47a8a37010e021404481231ad6302450980db0dea11447af8339142e30245098397144e0224043808502460bac5f6823486730e5c51381411466185c03180a7014a028c04380850112197c09180fd1792288c1ba826b04d2081c3e1896711620ce417580db06322fb61d988a08673284c19c813e97931ee4450c2fd143d0e5e47a8a37072e3774523465f91ea28dc05380a31a410e5e042808701120504519839714262f240918db912a2225c7178bdb0a9e36641cb8a130112021c0428bc9024636e44a888971ac61f147b283ad143e345451140038cbe000a1cbcbed1ac623d451b88a10432025c2a980e71cae0e5a450cd6306c2344a1cbcc2f0112021c0428bc9024623d451b83971141344e6b180a7014609aa5e4c8f5146e344c5e44d3f86aa0c92689cbed1a2615c43264d1391ea28dc5a78d6297db23d451b8063004211942a88bed0b1233a42bf85850b66) (ReplayFast.packedGroup 6 0x1ba7f8c7371fdf25c419c4fed86ca0d8c0274e59879a39627b5c6391ed5394e4018e528da7171c779428d8da60a343644feb9d4208fc0224fe98fb21f5c32083109fcf10446cc4fdf84321bd263ac80f1215218e10b83248cd7087c37b46698a9a3f7c57846118f7e25444a78897182e34ac308866b0ec619a43f1466b87de20a43df886310a23bf2308c94f182e34ac4a8889710521efc3f38c750cd621445b486111df93f9610f86f29fc71dd45774fe1809e128a7efc54d0aa615444a6871f0e4a2bac6428a769fbb104400d4fdb84fe006a7ecc79f04360f6c1954fd38ef21fda757cfd307b60f747574fd38f3e0cac7e98577070e1f727ebc3a9037605aa7eac40700353f4e3cf80f506553f461e183c100dd15d637b846d0aea3f3e3ee8fcd879e0f340374eaf80de0e1c7574fcb875606e41a24c85843232127e4c7770ffe3f1e28e87109f8b0fd419e4fc382d601bc0dd83cd04ee0e8a7e0c7f70ff20b4429080189803175c4fb8c008a972c7c3918a8680c7018c2a54efb80c63bea660c06319813c160318f049dff018c77f499180c62642009c06300250c460318310870f018c1c349b980c626e21d8c0630761396e0318e5a9217018c4854cdb80c6336a16fc06305bd0546031815098df018c63749ad80c626b2472c06311c930de0318c3699db018c6764df380c637ca4dac063136937c60318df08037018c00d401980c6006200ec06300393afe0318ebe9bab018c6ea4df580c637d2651c063194531ee0318c7a8eb7018c3ad4c2b80c630aa4aac06312a930860318c20970b018c5c24bc580c62f125e0c0631781013e031804e977b018c5de406f80c601ba5c4c06317112dde0318b76972b018c5ca43bd85320ef2644c3a9074606ec6444fbf89061c3a5f0c36117c13ef603186310c5a01ba116c2ab04593eee1d58fb9831605aa7dbc06306221f64156832a8dc7018c00e86e29b17018c345868d1b153ed63fb89ff06893ece0318dd50eb13ec6031822518b21bd42798cc09f5f30a45d843c780c60f1a7c0c19907c93dfe03184a50942174c0274f7d80c62ddc3984d1b80c6007468d4a1780c60d043868a170e153de628d85550c0630542fd8f73831a2d9a7b7c40d07460b443ff4e61838639827b4c0630c6e18ec0374f659eca2cfc3db8b069ecb1ed43dd8b049ebf2cdc3da8b389eaf1cd439782d105093c9e031801b003200744914f07859e0a1277acab50f7e2c02764c0630c6618d41888e5a9d53018c77a87d69caf065c1934e1980c6203c4724e1180c611ac7cf86f10dea281c27a82ad00dd37e628b84490991377601184c3050d372e03184bf00de18ac0ac85fc9b77045c1a24daf84323ab26cfc021023536663bc87fe96cf06e45b34d938c1e34226b8c15f075135b624085a2916717942ee81ab11651d062028403024514b60df80cc88af185c32d853b0f6a25d44b989791b9a24bc44b89211a9635042c78d090f8e26f422b818108ea1d042964d6b86f239d26b4c1090115358e3da8d9e9aaf090c67d41538172054a694cc0b0d4d349e12082669a4b0aac1d1476b982e23443f387e30bba0b0c282876a9a2b1dd454d4cd589ce132a662c6530d4932965638ac315962b1455e8abf0daa185c39d8c4f8a7610e43e14c3b8c0617ec0c68168986301a43274b97956a1cec5574b67818a05a2083c0630032041a0d7c1af15ae183c57c4499892a126427b4b619686180c2fd818d09da193a5a1c50f09c603da1f1c3e30c0617ec527c18d09e2193a525c2430679078e0f181e5031e01340a24a47832a0fa2521c363075607fc1284a3f838227fa51dc411145528de3478a338ee61fd2515c7750fed289e16b877e94471dd45984a1f80c6006c00e8019128d285e0df8bbc942711442534a0b809a09aa4ffc2d50111273608c85a48113018c0444949835e1f0a494c72114fd23d63cb8ec88013094c00442558a7a0952008c7df002100e61838038914315347be477d860227fa3bdc063031201ba324c77b012a1df2322c64500d6192227cce7709f10fc61dd83f080131f7c004425585da0952008c307002121a63dc8e1880731f7c01c4853896a3c9a423c2ed10d10a2e17e828a89a302742684835936635b2419c7b9189d20a63dc8c308d9b15345a1444188823c1a357c5211d51197e3dc8f6481671eec05945e98eda1c422cdc35b0d9911be2d689cc872b0bf45cb428f85220a3a19cc2cd1051080e1018394839707ec6624149894e1444255414180c6006c00c801d125102de031801b003200744a440a796c2029200ac0c5002902960318019003a006c4f340a3950a091c593409780c63292044c01b1c21021e11486f6810b1e0477240639066291c511835f00c5019e1e287da80c7019c5118833148e35d450b8089010e02140318123106a293c00482bf143e0bf46ab8b9a80cf23d451b8833148e37745138a23028228cc1ba8d75145614ec0338a4f18062284521880f1476292c3b086170f6a282a033c8331b76291a032c7910fc5018e51188f5146e018c10f806480c7018c47a8a37012e117c51f4063816e291c03180a7142e0d3c5098347014a028c0858f6e80cb018c17a834711ea28dc0328067064a1bcc1ea83390eb1029e031834711ea28dc05380a30d5d02de031834711ea28dc2f48d751456288c4298a4b0292))) (q (q (ReplayFast.packedGroup 6 0x3c42c049db898a276a4e3c4c5138d3d9e7b38aca9a7f0bd469f43e7854e0f9a8b2c7030fc5458e26286750bf525ee3cf911f12f6456a8b0c9ff0685457e1c6915d871206a40aa515b8f3e0d1404491510089456656b8ae9152a315452f4295871a0a541c551298f7244a28abcaa9229236f28aac35b13d539ae0c58e6aa2a72cc45778b0d16c62b728a8c79f229f09241a2514d8f3e3ab485c514b9cee28c28a4cae90c2e2b4a8a3d0e716193aae0528eab13cd451605e8042a26719e489951438c2e2c2a8a0d12d15b1098e39782d10e69085610a8262924f00640a0801b124d44fe892808ca27b2bd45718aa118aa29aa89dc0910f0544e63e687c70f722e5a89bcab51b7a2a7213ac77504ea1cc2831c30120c544d639d865ea26717fc36581b102d14326121833d068a0d84864513184420c92897c713159544b656f871315b544ae28d8d50a2530ecc1c65127868e0d0a892cfdb0e613d560ac81631eaa01ba69acad1157e2b0c8578d34a24717ec88e86009eab3d5404551218f3e0d1419e83571d75447e19f833d00860924083511d837a42926c4cc171b11446e00c8168a2330dac193511784f61cd2879c1c321e543b617b90eca22b1cc439a9113898a1e0a888d0d115ed443e2f5872f0a421e0a886cab71b7a2a7a615c80f1855442e315806ea2132b8c29d8af4a20f36f454d5105832e06641954ce786aa339a881ca9b1b7a2aca72ec3d11cb9426617a9098a2032a9c5728011151d43fe4028c2aa1fb196c6b150fb87662a3287cc3d1064d43de1238710a1eb007485ec01b217943ce04981bb1aa2180a878c963166143be4a888970f862cc21c8c6a3079a0f3c1c8806f09ca1cd2876c3c70655432e5c790cb0bf543ae00c85191eb715747ad50e996461d8459650e78f8e439630b8adca1c7433c59950e18f020292869d0d31571437e5948b3b21bb1c6459b50db956243663b08ab4a1af2adc59e8011153d435655c8b3f21a7004455050d195520044548498b8002262a867ca9b00222aca866c00515752fd65fa8996a1973544222808ea193031408d50c7803200925c1c2f51705431634590c38bf643062ad855d011d42fe00e90bd803224e285dcb330f7a2aca852c0bf21493a967528b30a173156c2ae808ca16f2ffc3e243e580d601b41f250b5838606ec68250b384fa0812858c40d081e006a849cbff166142268449092a15f3a4c3de8ab8a15b1f9c3f2908b0ec24232855c2d7059e1cc2849d093167d42a60e181bb0bfd3f762098fdca14f00145578ab10e262ad2852c18902d1428e0028ab898d30bb46344fab9f561c420a3c145028e063c07e50a195be14ec578500b8802402a84fc5550b4542760028ab2a13730843ee509987a2425e1a98324a12b2aa429d8aa6a0fb41f456c50938f6a2cc2431c36f10c542461b78324a11f2cfc57a865b162541fe83f8aeaa11b2c2c32d8aeca1172ce4578865b161d357e6af8b18a10f421c57b50898f6a2cca843cb1516c62b92842caf30cb62c42841c7dd0fae0f1440c5081847e081283fc65b161141f630b8b08a0f729945778c5515b941e630b8ac296830f3c03749279682249a6b8c3c71ae141de0df81b9075541d6594860f15f925be2ad896e9cbb08941b3832c92ab204472e8954a06f006c81b507385c60ff42165071970a0f5c31a8629119e0fd40b2842708560d740f0496d85ee25b21f9c54f07e6354430046eb8b0a033c375506f88b61294271844e9fff01bc1e88ffe9a4f085c6934f1184420cb20a6c14d1e2141ae348906aa0db35845f786910d1e041a835c68f011141a620986830ffd419e0de82fd075639841508286a0831a443479067049e410417f90450e2141061278345208216847555067860200641278dbaa0cb0cec388506385fe022a830c14b104d2fde5fb87db07b20e1a82fc11306ba0d0a82ec2cd068935b62d78d6ca0b71044209801c8067160c5038032a0b3090c1a150558d6a415282bc47f16a9412e1b0904aa0ab1ac42bf50538d021eb2828c2e304c5413e2098115068941363bb8fbea097104c824c10f0685411e06d8aa504aa2b3a822c48b008d410e08c900ca0832f941a28dbb201a40ec0214be588262f9281fc9ff0e1940f608c83ff068940a624683ff07fa40a281dc48b0e2140e61fa83a4a06f006400e8940a06b14840e182d7003540ce1ff809705ea0d4c1fe8107068140a600d9028a0631dc43b78106a05f22344244ebf8d22046420980911c061c1c75f85ab0ab2022a816c4c71ead40ae17a83551c0940a6245848d0032011a813c24d00361ddc73e494d803a006400d894c99db093c67685aaa04b1c9453f502390361fe2810c26904ce0a94174501f8ee61ffa80ec2f506aa292a80dc06f08da15fa80ccc5101f208ae034822aa02f225c71750158e16093c0535013854a0b9a808c21f0651403e1278411067940363bb8779020d402e40d87f49d7f3afc2ab85aa9b9719e46e5500985f60be44a04d118a763442803c2c705cd401627a880f200a10ac213819306ee01bc15183a707462d740d883050c5205aa802c4f5055201bc5f982c505cd400e1ba842708520b940c9806ea0030d745cd4fff81de0c9a7fec24706813fee30785e487a30f4c1e8806e9ff314f43038d769fef03c40374ff39fe617f27fac54f1a0a3fce2fd815f097e) (ReplayFast.packedGroup 6 0x36fc1f5875f1fe2095a668c5d119a14aee0fc8044a0670bd4819911ea573101487a4c6f8a9e18bc63752538e9e494a935d2a124d53dce2fd8f730c050ac611182b0a56f100c20286e2989f185c62751dba4fa41a48ed87fe9d333a6457952b58ea2087437b4d67957a2a346b38a56a567146c2654c6198c21f72958c3870fba1bdc15583de99cf089467351cf8aba156c86091cea55f10443ff52ad8126008426081690c054aae35185fd25530aac0c5806ea427484c91752a78232041a472c80511c948b65c287d324594a963928a80a5470d5c08d52a1812602443bf529f90163bc294dc3b10e4e18ac94d529d90162fe273dc7731cf5372e8858dcb0bf54a6e0ac85fe9ef3147c7bc52998db6116294bc96f1862480294ac29f16f54a4e8ab8a90a403131c4b7920120594a4610f808aa51f18c47de83b11d8e0a7c398528d898a25c293ac3b124e94a2e56287c30e762b2a87cc36721f14a265928b171562462c39d87b90f854a1e1ad906306794a162018405143d4a0e1728424a50301ac27a8d48a4ff2b8c57a8d0f154149f680587fea4f7104c3715279881e022c910c55d244149de09183b31e4d47ee3dc91faa4eb42ac39881cb0ded17b618285eca3b7104437149d38696274a2f6c5ed23b5446e8728b309a6f446c00e8d36a4e710346f8808c92ef43ec4bb52718a9e17f48528584a377131c8dd4dc780d2371a937c7cd0f8a1ee48b6526d8d0e1fd2935c4050d1a1fea4c4c55b131104360868042a4b313e47a9494184f649645bd8940a4d3448c44252678b7a35ca932cb770c6a498e5ca87daa4c314ec76a48439086235a92fc8190fad49765a180f70a2a1cba92dca8b069a295292cc27b1ec5495e3198fcd0fb13b563de8ed51e071ef478152558b9215fa929c6330fad49462a78fa2a49f2ddc3ee524d8a361e0a925c5551fd5492607b84a29d933b247545247875a40e284fc713161d414684f847d06b61df47ce9196847b08f48284feb8ab615747f55245850608120c7c18f03220c9a921c71315bd49063898af0a47f0d6c1fa8342a47b225c8c2523b877e40e279ec5c91e7948e618183a89fc30b3c1d248c785da231a6a4c5fb1a9217fa35bc6b703ba3f8212ec01d04b948de00f80f8a2ab0d6c7ce877d22a948d655682ed152948ce050809d0d593e7617f8f9ca4633f448ef522f8a9e15fa916c2211a7d48ae04784caa4531f0c32f916ca05b008c8165227897e3c2a8f3c94b0c2e2512296c30523ce14b400c52259ae212fc39a4d7185ee35c40374df1860637c2911cf0b1c4a12fc7e85221860a479a7facfbd1fe948767e883f52439487e4d08a8aa43b0bf48ef4d1b8032346a5a0d1df1cb22d0290dc3110fb94866381858ea42f057c8f951df874a0e8c0af827b00dd3e965c28ff29abb12fc27b458b87763572283c54f0b82477a23bc29f1f4910f6283858b087a11da90ac1b1030e077a909c8850b92261a908c11708fa011a907d033067d483625f909aa41703b44425209a412089c5c286a2a4130aac3a2821f062212fc7ab5207812619e46b752058c42187c68c52038efa27aa900c603031a0ec2889d1130e6147f60858042a22b00d48fe8249222947fe64788970cbe38ac5e751e98aaa32626e3c54f01ea47a2460c8c112ea0e243f2826d1b8d47f60ff8034a3f70ecc1768388a3f30d2c1a78a52a3ef43a43f251f587820a8c1d151f39fa240e617e9038a3e33ef468251ef89963d6a875d0eb171d47b61ce84c10c053f562048fd49ec70c147b151eb997a089c5c251e99f7a161225dc55b0bfa17ec0af84bb00dd479e0b38b8f057a0e943018fbd22160664273864ea3cb153c7de85851bfa15fa5b7cb6f011d3ffe1b48ffe8dc7006437151e38f3e0eaa8f0cbf30c9d442e313910a9a4b349411451df8c4a15fa8eec3b90f8d476e15e8fbca3b3130400e4c3180da30c28ebcc5f07520b3c14351d585560fa28e9c55b003a059430151d18f3e17c415e51cf811a1dfa8e6d0e91665472e1e382f7230d47261508734a38f2a0c59b8b1b156a2a74533820f069200da8e2cfd1074d30de4078c36a3871a2c3468fd300392ed61e68bb4a3831c8454351479d4a451a8dfc5210f0146f633a8679003943968728b0ca377156c03c89db04c60072712c3031c4946e61cc8734a34b0c0c8d251b7a1d21f8a893c043008a449a8dac165075546ce1e687dca363147469e51af8a3a148438851ad860642cc125801aa3570c0c8d4c08d011e022c8705189a3122b7a8d1c79f2345469e13b806ea34b0a0c1d551a3803608f485951a182ca19e42ff50b3a166006a8cfcf0b011e467639782630f05466e04c8aeca33345ac08d4697812a1a5a8cbc08d011e022c49351958e262aba8c9c24f0679464638b8a88a31f153c89183f31aa2024c8524da784c6276c6d3518d8e2e29d28c5d14315b545268a48af4a3132cdc30b8b0ea287450c594518786560c941b880f89b9f1e7c30080791b9d1b9e40386e6a30b3a4c3e3518386b6109a8c0c7c722ff43ec552494385f6250a8bec10f020d45ee3de8f670fc504ce19e8133068945e60448107068545de2aa86730bf545d61a68a64a2e715748ad5171956a004454e516f818a010a8b6cab9155a185c553516b838245aa842d085167945ae0dc85fe931b263457251698cf217fc0d886cea2cf)) (q (ReplayFast.packedGroup 6 0x37142098bbd0f563fb465b8d8d0f5216ec5138515094a114449289ad075a2afc55288010f560d1c56e8a9b05da0b62492cdc50a36249431a92d680af2d8402b85550b76169419887a096c335d402b4a53902630fa1f2c4e90de1015e1f2805712630dac5b04891844a34fa419c5471a5914fe10f8efe89f720a430b865b189620cc92c443d8cb634a219ac2251f621bd422f900883d713c4378405787ca015c370835f1806202440981eb15722ca44e18a0915c62c4c57a8aa121462cfc84792c905da42bc3f18b311d66302430282b71fd61e844b784fa83d70f94601880910263a4c19a8aed22922aa45788a2913d22ba4548915715ee0bb41d9876112ce25844b58dcd116224c460b8921215a1f843f18d2b08a6140c42288dd181227a44d18ad314b6036c40f83190f2e10f429f81eb0e090cd6604833488370bb429d8dbd1f1a259c8568dbf0a1a373445289ab13e228c42818ba30db61b74410433587ca300c4048813066a2a3c54a8aa314a63b5c30b865b21f10cd61f28c0310123a4c409833515622a9c556916d212a2aec55a8a550cb6207c3b08890866b0f9402b8c031012204c1af80051fd62fec6b592970f420adc17f89eb066a010420d8268a1cb462c41c8a629ad729948728839907236f227cc4f916652fee1d98e9315b62b5c5728adf0cb61d843f18973112e439c6de92970f420adc17f91e689f3001458a8ae51546185c6de89671b9a421c6878d4108a229b406786f1076207642e98d6a85b30b6453243e589f2451c1ac82f518b6347c62887af07ca2fea8a3d14715493cde06d8dcd1162315479b831aa28f451c27c8a8d15a23e4c008514789f21b9c40387f505ae104c05b8773159113e627c8acea1f7205c62d50a984c63bbe0e5873489f33bbc3768eef06b20bd462883e509f217f2777ceef154a001440b8de29ddf2a9402b87b9231a43ec55e8c091dde14e42ae855b2152451c95d8ea11fda3e043d3831308d21bbc92e8e7b091e12a28a3c6f50de6114439c8dd124de185c4b38dcd22b142a68a389671b9a464422886f50de20ab43ac84e909ea4a0485492c0a3232bbc5b191589ddf3bbc94b8c9f0f413bbe87d914712ce373488d8a9b1dde29928c6c35916c30afc5b04f81a5b21fd26e8cdd123013bbe6878abe88af0de415f405780ae382c22b4ee390261744771445788ae2b1a72bc35916c1115e02b85cd0f52201c22b87ae842311c429284a080af015c8198211194b2c7c8ca8b28842308441ac87af0ba608446ba8b6198a2326227cc6031862139c7c08e570c9d08461088ac709f215541f18b61158e13e42dd88c79fda12aa27ccac309f20d9430b8347154a2a3455f8a5721f6231a27ccad906c64632108cd7515862b1c10887b915490846108879919490846974821109f20bb46a7ca9d107f1c4c54b42118c2e4b7a02bc05704222b1c22bc35906c6464202bc39700ae205c3d543979612427c585421186d60dd48534057872e2ca456d8b1723163a4c592873b2512259c6e6892f12c2305c4b5892108ae2a6455882ed1a9e0ecc4588b2b147227e44d987e11a56015c53180db08a60c645b48211041620fa6a7cb2b13662bb4846853b189e163c2298eee88af3a4c6ba8d4e872f0e5c22b5051967e2bd48479260872f0e5c97590a70aaa16ec2d285a320a20464240847d07fa249a975c4f91d264bac5728b3916422bdc551873b0daa0bb462752eb857e4ba430b84f925d64904389865b153a299c89b88671816259a1cbd1e9072e115e8ca8b1e872f3a4c66792e9057e4bac9208713072e196c4dd8a4118a20bd422b90ad236e0fac4b78ccb067e17f40629196a5d7185c9638aeb14c241fc87ccba51b7d0e5e17a82bf18a230c496284f9199e4ba474992410e26196c4dd8a4108ae42b48db83eb072e332c816833f228a3dcc27390f8a5d3490c56c52a99e0625ca1f2d2e7064e0ca41f292a898a30bd42ae855b1d424aec62852e7817e062407c52e586b235d2971c5bf1f4d4b86175879b17320c9a96fd18112ce229429d8abea5bb2a5c96dc72114dd4b663fc841305ae1dcc05b52d78a6e156c95652d5804215749598602924b20043fc87d71c022492287c18b032235bc2ff850f0d9d45a669c8629134a30845dc84ef22d23522969c00515614b4640686291a721f5c18884e909de45a49404d5d9aba486a492d0a91a91095e70c8ec905ea32642ae855b04ae24943a58b770fa2330419381f901de3a826a7cb0b16562bb4856809907d6353a966c429085e0ff41735191a59e13e4966919116414b3e8b88b38a59b1c4c965c011152d4b2659b8761167d4b1e58d8761164144ee049913aa4ff49fc53552c589ea1d72961c08b011e023469b52c1a5421ffa924c047011e492295fc54f0c4a170c2bf50c78036431a691c2f91a454af68a28998a22b041c5ea4dcb80d601b425f86271b96352212bc2f5222a2f5412b81bf215610528cac713166d333e6678b20a06720245fc4ccf8e262ce227cd19515690e5e3ef84f9102e32641ac8ccf0aba156c1cb8ea103f2465a27cc36b193215742ad919709f20e5c0fc8ea089f3156c2ae82f506d604746f39033098a4af44d78b1b15b22c2483e907f15d61d846df897512e625e4497889712420264414883309f14af617a87df215e49049218713137629045878457215a) (ReplayFast.packedGroup 6 0x23ac48e897312ce309406e88ad2286140459448ad9c322c8a1bbcaed0d1a1a2c56d8b0b156214ec21c8b291002050451d8b22852308c4328830705220ddc4568aa915ee2bc43de87610fc625cc44b929315ea30ac67248ad86ee19444d288ad121e2aec52a89851c322aca4c2caad0a7645b41798984915b26941bb8651180a14ec51188ad161e3b5458a4a23a59241424d2c3770ca22a9c56f8ad715ca1ef43b087e312e6225c4d288bb944622ec34d4a238f7a2b8c1d9865f21ce1ce44e348bb95ca194456f8761154e1ef43f18973112e070c0e088bb134b386456e48bb95ae2b9455387bd060e2b8c88083b3230a197c1b190e7067e181439c91bb20c50dde346868b06ee3c9c40484030fee1dd4559479d99661f0a1bbc68b0d1a2d141bb879c9057253420188ba86ef0ddc62047f3880628aa3cec8090d1a1a2c32883070f3a38644d28eb110561dfc3f9482b986e30ac40484030fee0b2c216842b06ea30841eb8063045e13a48a686011c1a335a3cec2ed10121e745748af52292253452d83b30806036c6de88670fee259c0e382cb11623ba4216479d90121e7450f928514461fda3cec53b05da0ecc3dc89090f3a23fc4158f5301fe22b452f825d046a166c53d4b45901226e640e84030fee1dd456e4985903e23cc60b889911120d7c3c58f5305d62f0a469cd0f14d922b629d8438903b006400e881c85232a9455e8291115923162e9804d0a261a6c0e081b71c612306954917a915b2b4456587611dfd0a4611882910d1a1a2c4568ace91773f8c3fb48ad900202dc51d8ac890ff28ec532481d8036252a30cc71715010a46552829115790b6656f8c0905b1143e27780f685b31a3434583070e262b6415b8e9105b2006c17f8fdd229d0b664a5845f003a416c7a2824306c60d0a148c7b905da1f0418382910a76452496f429188722b0a118c057164e0b642878231166a2adc2eb86d5163a26e459d83b3165e1b7436d879105da2bcc5708a05148a26fc183929d167a435c3b080090522047430c87390cbe259c4b088b1182e143469587e507de140c4228821117603541a883148c330ecc30c896f03ba0d6c2e7804d0d9639d45ec8533021e4514083912505fe36ba30cc53b0c0a18ac88587c70762088c4b386f91b9a2612148c30721ae0d6c55b8af314d2492c41c8dcb0c0a25bc8b185fd002a166c3c186e31eaa05641d842318a1e0b6402b8619163a255402b850f05b22adc1768af315c214ec5938b3b0f720ecc444879d114a258445688c5165e4a7459e87c50e7208c211cc2e504461972118c975156e0ecc3dc82ed140a29144df83070bae1f14886858b0a1a230430f8f2f0a060fbc14b8291047208c230cc05716890b6602b8ae1156e2c9c57983070c321b5458e8b2f05b2073487f874513920014378846904462e1484d41cd962228144df8b3b0c2e0ecc36e86db0daa1e4429d87c712ce25ac6e6892116c603745d1881d10fe234c0e684d708b1186602b8ae1156e45a416c40dd81ba18642b4516996222bcc29d8b2708722cec59a915921fe2d228accb3d210a3b563b08ed4a28f239459741f38a7a07ca77ec8291df942b63ef90ac87231d141c84fc3803e3f0a628c55518a1413e18291aaa08310448205005838640123eac7d51c793cce29e8f329cef0c048274dbb860236ea6eec3c91bb933e63b6926d002e32c43fa86911ced2556408895519f23082899c76d100e1fd433b86810fee070c73bc0970e2202941678737215613a46fc45019cee14020f9c02b03e51dae3dd876a91831ef44604efd8f723bf2296c1670a5944a68d091329a6b1f7c69a48f5807e23d287cc04124913f0e7e1816c84e308941384c358b86392a35dc47518691ade35d86b6a19318bc90950b385ee475a833c0912191249e00e8926a0831de482050058122419a3eac7d520093ede0368fb685270bdc1494009860e0022857c6792535428e1ff928696df43045b750738afa463a808c55b22e53fee18190b2981b1eec6064f338f6e3fea662c60719892f261768bc8936b26d47994feb8eea49ca7d9c683253d3c8e37d91cc9d930bb48944c698f7231a2431c2f910c535b62a68d6c9d770d6c8394ea189ea3eca6eec2f51e4526e640889b89b5b18bc9174b8386a62e0a66dc2f92021327e04a8ddc9417204466d42f38fbe42ba0d8c1b105e5167e2cf8eba8d5b11146d64063855e018a21cc2ed0c2e1ee421c8dbc8cbb0dcc50541cd8a76207c35286ad0cba0732287c05715990b6602b8b531599095e5858719161d02be057829480af015c75c82570aaa16ec2d287af0662381a12bcc9f0dda327c02b850f1d920b641ac82f518a2095c91685fd0bf64b9c25f8311064d327e02b850f1fd630243aac7450de211a492e87450de211a416f86f308be386415b92bb193e1e847508fed06c61e9c4b284a90eaa147c1604feb80ae143c70c8f81958e2b2c3898ac49dff2b0c55f865b24c1399e3a292090de5395e3e88e67062135ae6b587dd03160f7a6b5c4e90ead34fe11386f29a5b4b9472b4bfb800a2ac455a8b618e3629c2513c5bb0b4a48442d14925924a2ce2287c0570a1e203c564450f85b2015c2878c5b0f560d8c84e450f8c524b4469c87d7055e45a46f6850f07bd2496590871316550b6602b88010f560d6402b88011b1a3e0402b88010ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225c62e8ddf1662185c8738a9b1a820c347594ea794461e8c73382309a6b3a9c69a4eb182be0ec269ac747097e34d4860919c9d4f1d1c9134e6787ea0bf41af8f97056e2e6c19e80431c6a488c1e183b09bd708948484dd188ae00526e5c8171a8524c64988b8a9b4f1a3493c4d5f80d6357a6b8c6f30dea13cc8e58d5f80d21d626acc2f7043e49126a7c3c700de057c8594d4586e2345269ac747097e098c8ce8da7221e214c3018167233d34a61b78fb09a2b0bdc1e38f05064e089c077806e99cb1d1c6b84cd78e8a47ac3794cb38be60e9a511ca23158d30961778f08971702240838b8a97870af41434b9185fa0cf2511c7a30462288c539871b1595210e025884308b12d160af83aa94871a3420787f894571c6c53a4a2388ae365c1b1924a9387494c7e649b98aba365a4d2c71b14f926169208aec92f70bf46a24977a4ae1f5a4a2cd4f153123b620789448e671ccc182816711d925160b291a51261250e8978ac69263024434692791203131c8e948eb9812299a399c77505023fac2638736873f1a2c0d284c50ee62efc86090c50c0630c4962839f0e65231661892c491830bf419f8a43068922ee3f387e307d61d7c6f848ad812205942fe860309ce3a0c618864f0752065c296882b0996008c143482b898e0a0c04547919c162a341ac8c991a3e314227dd24115d50dde3dc87bd167d08c60e6823115c22bcc5938ab7153e2c4429d882b167a42143de83770daa2c745978e671676185c3cb8f8d11fe48643f14377846220ac59e8af3156e073454f84fb210a2c445a483770f7a2b8429d8b271676185c1a9879112e61f8c3b08b34905713ec11881cd153e2cbc20082f506a6326415b81a50ab625ec6f38c508f2f185c60e889717222d8a3a0c2250dea14fc7d8845f128513ee1188acc86ef399c5974231839a08c41bb893115310dde498837689f31c6c543437780ae19445458a91152a2a741bb8aa30f7a1d843f1897512e625e444b892109f238644078de321c513e64978dcd151e2a8427d86171a510dde02b868b0d1a20243a081231a2a1fda118cac704621b540e68377151a43ec5628e6715910dde54680570d1a1a2c1ac82f519320adc2ad911f012e104488a4231958e015c32881cd06ee2aa45458aa7155a2ad41188697157637ac3b08c5301fe026449789750e261f8c69a8aaf1cce42ea118c35900ae1a2c34682311e4d0dde02b81cd09f20ddc34b8deb10562a44578835918a60704083871315d61c6c62d853f14ee205c860879690570ddc02b86971bd62a3462980ff0a7619442c9892f12ea45ec568479783821a5c08385191a86231491680150c010dde02b83771f321a2c3468801024628ec54d437780ae1a34345879715420ddc50f47978f2e2afa3cccc0914b51e5e02b868d0d16194454683590f2e08c412e479786b214ec3dc8617016e104462980ff0b2623fc3c8cc1d112e24246ac92e08eab0c0408d46718f7241e43e144f980ae073454784f90d2e37ac9218ad906b20bd46048d7d18a614fc12882251ee113e602b868d0d1620741bbc3590463104461990b919310736118865102022b845798b27156e14ec0e686790cea19dc3718b3d0f7a0ddc59a876100221f8c2cd897501fe24020e6c101156e2c9c5798ae1046213e436a8b1d165e0ddc3388697039a1d144e3919d221e4832338cb1d162214ec55b89bf0ca20c1c87f8b3b0c2e44344e288ad12cd13e60808b11156e2b84579853b164e0ddc27c9159166913e68a38af30a7610e459d437782022b32148c36120b10406118810105220ddc16c441b8c5220343a287d686ef382c75c8ac70ca219dc18383e10f3219d42e68ad122f600444ba89731162225c1bb86bd0d621ae420d8acf060e0ecc4bb87390de21bcc23482c108be081c111821909520c640378041019e05740cd441b8daa2b121bbc5cd0ce10a46080829105b3382c55242918462040433b86511c162af455f853b11822b42080c2310522040416c8985158d0b660808aed15b62ac41838b29158e0b6496988c521c90b665948adb15da20243d890e482031e643c886510daa0b641bb8985020227745548997154e2ab455d916d1d6643643f1410185b21e44328810115ee2bc457a87611b36455a080c79105b20ddc36a8307000a1e5c74a86970dba1b6c3cc8651118a0c1c002837502022c3415b924b0f420bfc75384c71289040618387550836270c5048b3f259229ac3f189751d6637344978615227a026422c81011e01106e18384f90c2e20e420d876114cd1e5e3288ad715ca2b7c3b087e312e6225c45d4755963e41f441c8a6086ef0b6436a87990f2219441838abd06ee27745548997155a2aec5578ab3156a1d843f18eb318121d548b64377957e0b6418380050daa0ddc4628307158a1d545644377957a1b543288acf0f2e2b0a16cc68b0d1a0b64404882b11d60ddc4c2cc2b1c32357a475cab30fe63c9a1bbc80913720ddc20187f70eea2cc488d8839196e29921bbc019003a006c50f91e7107232dc49542d98d1a1a2c16c88010daa02dc5648ac50e8a1dd485587f685b30b645528c0906ed1e5e3cb8791060e185c8c08dd1138a259c01788ad9b9a24bc47a858e86ef2b3c55f8ac30c2e20e452b42918462194414889f916162b6c4d98aed156214ec1768ac706ee2cac3de8f03114a) (q (ReplayFast.packedGroup 6 0x2dbc0118b5b0a6e3dfa5b7d0c107c62dba796cf2d21c144560ff8d7c944739e451188c4a1c312ec8709113812a024c2ad91d90bf5438602b84bb171e023c5dbc24d1bf523365c7876f12de37c404744bb976e48843c880570976231481f90cb08fe413c8d487a121b217c44668780a07f48844bb8031003a006c755c0471d5512ee5db9221102e015c81f87ab219611fc82791a90f4243643c0914d22ae12ec0af83a3063a4752865c70d0e120b543c0503fa442015c4bb896f1d56011c7d2cdf10ee2006a755d03f1d552ede79690cb0f22015c5c78bb71f4a1e7c2ad91a921b21e0425d914d07460f34711822ea1b31c2c12581ff236a0292511c6331f9a2e1431a8b7704f6288a865d0c300ad40463d7849b04d13e963d085fb0bfa40448274bb7976e1e7c5a0874b097e1f748dc85fe976f1e847d28bb70e9a1f72861c3631d0d42fe5bb83a0a02311240b287d38e1a27fc384479190aa015c3e992210f2237ec12691628f23015c3e98817196e1e426b8cd71043e46a23c8d2210f223b9404889770f0132ce23f845f13111f4e02b87d3012602546fd88c10906029c28a8cb31e5a3dfc5c7846922c63f3471a4cb39cda090486148c18a36145c38447d380ae23046598cd70fa532ce6598b851a72474422f8d35a09e1e82659c3e502be0e1c37890110fb91f4e69a8745139242fc3e9896519661cd2460ce6d217e0f940b2815f21c20e1c46086f11a42432a85fc74520f71a8c378901188d23f32796d11517090f962ff8d6f09ca0f92080d0b1217d015e1cf81010cee3cb402b4f95881e10345c54f2d88161b9a4bdcd1f12f53ac600a833e92f7041c4bd4d1f86c6292a415c06d0c4e3fca080c39f020219cc86c4101873e1e8c080839f1c1620aa5a2c2c5074520ae4158f95073d270e23484a09183024404a90b90432468a415cf81073e270c46085cd1de620ac203840907d62d148448b33009e47dc4ba8dcd153643d429984ab08a241ea5a2c2fd1f2e0adc5a287492216347c33a84c51d61347e0a0801b1a361c6c0124b458de6467c4b291129387347c1cf4927a5ba2a72415c9c3073e20ac0488d1f124e0adc08d4927812202548088d969183173440686290fb60f3c7e68535051920ae2e68ef305fa347c5a2882b124e19d42999221023623041a2815f242a094471a83e9222a1b2a5a2c6cf0cea19e48a48d9693870e7c2e689c3181245cc02787a9230a025479686c10d722e3c5a2518598120e7c4e1882b230a488433a8018a30b270c41585cd1b2e046c4609011242a17c42fb85330d9520ae33c882aa2e73e4c1cf51699abe363a8b1cb6f08be023a5a2d163060609f41d183ab168a057c6c786f299770c1465d51639e8a117c04649c38c52270a5a2c965168a47528acc3ad19871ed43f38cc31c7d39063da8e40a2af12ec8f185fca29f024404a82d113fe0eac1d1826502be475225dcb8f04fa09cc25d808ca293167c8084791a442365c08d9010820304043c8514784f60ec439a497b85fa0d8c4bd8097067d270e40689c30fb544f65318a6714c31c4c5304eb192de2e3c8cf8eb10bfd44be8858ff2a22b47446cb4d398dea0ab437849779202059491091a5011524060488093120120ae0b2809105fa102446083ab057a48841d2810f221612ec8cc808b105607fc9038d7d00d60fa2367c80d0c5234e44bb8067079e3f342778bb90d9e1b248d085d103bd186630c8b18915b024c456510f9002439620587f8873f0e7c615868721b3215402b4c2b985632fc1cf50c581b60c625c0c06b00d21d724fec2d50e6d26de4db89fd147a2e024d7c9af13ea28d45c0509189ea1d6283cc047008616aa838c22f1d591f5640787d500cd333e0898365199e3cfa82dc24304d13f867f083a8a0b3036c09650518952129c27580f69fd716ec7794fe381124082615cc2b073e16ec7798555193200145524f55850e0e9a66ac60319aa17f230cc6191645292e17e840714953bfe3ee84f71f9939b631a8b85070e39b276ac2ab045d3a9e156822e9ccf0b2c1344d8f855e0fa2675c11319d533de1558cf69a6b49944bb4ccf812e0d02652c043008a0d02615c855073d288e659911687e306440f0439f873e0fc44c2c98515d5249623186f087e30e7c51187a307e208c21c1c3830f8d0fc67338aee873f288c3d18231073e0fc440483fb0ff249ac3fb868b13fe3b5240ed0030fa90fc640e839f07e2424c5918397228230ac84486170f86258460b8d35199d0fc651187a30462203c0338c37170a0aa4838439f903a288c3d182311c320fc4404839f0e663bfa1f8c81d144638648a08c2b0f4608c41cb837d07ea0bf41af8b9b246203fc26789250c2e1ed432d809911fe24bc60e8897123e25d40be8c5d1ba61f1c8a586a71b7e1e2c1de81a305860fc2615cca5103b288c753836b1882288c753836b0f4608c417b83bf064e363c113821f1856207456e8a2318561e8c1188ea71b1e087c113836b05ee0efc193881d166242240678b0d0c2e35044798c17166634d632d91b6903b033c1df82f71a6a477c037877b07d60fe41fb81971e02287c81b825d103a1ed430b865b0fce2e846a04f01898a43043004eff94862e2a753ca231d4e3ba64048c029dab0d7c5f64ea79d4e2b745118c2b1d4e2c348448b330a761b84874865b0fc625d44b98dcd125e) (ReplayFast.packedGroup 6 0x42fe59790bda09e2cb2848c36d1f6141e654c83b31651413e38c8b22918f006c463503f80662d22769ce011da540ce7aa90bca033410c2d550118eda1fd471680331f7a18bc9468fc1103610140524fe3966e1c7c58f4fc18ef236643fa840310353bc64018c6e92731a2c34680a48bdb10342f6808c918f3d5449c432f9fa20e8a019c0330a9e31e4463876d065e1e82463c03318f23bc44638777209a0ccc3ff48c79de200cc2a785c70f52201c63c88c708ba33547e081631fce00627e0c5c70a9e36145134ef18066153c2e387a9100e31e4345868d0fde0294463845d056e02343d08b6784021c2a463c5c70a9e15fc31680f7118d289e513845d0082011c8284a278a9e15fc31690f901ee11fc25049319ee6132c66a806b16cd20fe122870e887f112438440338a9e00cc3438d85144d00ce5f48801100e10fc2a785c70da63bc47e08931193231e41a383651fda00cc1608b750c0a471c567883f154a2b144f7c9ef14e520fe41f8a9885830b04828403398f20d940194fc18da6171c5f48801087e153c63c836506b200cc6cb90730b0218148e38b190e262b1a7d2c015068900ce15b85c70a9e3d8c019493188161ccc69081a512613d8e2a78c989eab1a2c346801c9e5b1d243794e679fc627fc7334ef18a9e3b7e2e38e109d57171c60d4d1d9a3a0e9a741c68b195d10fe21f8e498a9e361221fc2b71a66153c724868b011e130421f8c3a9c933b7c6998809206610041af86870fee3a448b04da788020d7c6ad4d3390121a3477848c98ee223225b7c24706c6285c7024a43918211243e947d5a0322662373c7390de2424a1f1c7710e6d040602b80850202024c346840f02ca290c21f8e2d0dce20041f18303074a0eac88a8b6e87c70594207868d0122024c6d386cf0ab60bdc2fe8b6f18623d52080c08500ae392408082fd08163a0c699802102ce0f8c65d83a50d163f045c58801201e1ccc1ac87d49d07102c701824d201a1c2a699c08500ae34cc3458b8b1d031de426c4e49810a015c40483fb087e3f4c8e180170d1642f26d0c089008e35c62f48938896f0dbc80843e380ae02146b7801f0aba059c5c780190c061ddc26284b71b8a0f8a6b7c40d1b3134ce0428057008a2f0c4668d9900392f0e3bb88d389121c22080c08500ae44cc40386770dce32bc20681008fab193c74191ee8bef1ed46d087e287930fd43ea42618a3a148438440858792021402b8d970f3e17dc13088d30122070c1d591a503fe24063c0870a91a7006c13e88cd075520ae39d8ac48d9f2f0c1d546b985960b1c38546b38d661ae43d4452d859a0b4438543c9810a015c8d78d97049a4302042c3c900ae2edc04243c9810a43046cb439d95ca234c57b426180ae288c6cb4085873a382c29683031056015c0428261235a02440b28781075207fc3854261860607e40fd870b09320e8a042c057073a14b441590cb0b9a1ebc00f86cf120202141e383c9063a3bec3138535235a44a46a884aa810b007c1308ed5235a0244042426186060904385878105963ab424c8261229d24061ce85cd0046007c36780571ae245a437986f1043a4754248910b03221b2a296c82b00ae14b46cb482b80ae0e7441586cf1faa24025f9c4910d9524064bb8fa490570e743678057144620ac8978901119a488481f80450e92131c00e877113c5240602b8a2312023eb40454b6f9d0635bc327c06b1d010f8e618864f050e06647b1439d87c6015c5db839c915b09dc1d443e387c622b41ce49b98912113a456d0c113721e848f6808e873b0f8c7ea83e300ae0e741fc88cc8a5b156c2ae91a8873b0e741f18057119a14b486588ad1447156c2ae8044915b059402b8c93115a180c224904e8a5b0594480808b0aba14b2466c7d3012e2ef4385452d80ae324c2fe86031d06139c263864f008a065c18284bb9fc214b21cec3e300ae3f541ce449985ae1e021cec9b9008a156c3d08499073a18d430190bf20f112662fd85fd02ca1f4c224804687c7215402b84bb0faa488424c88cd16de288c1f18dfb004614dc71a82411fa213b45b6c4831efd0f8e02b90c123520f8c2448b6c96df02546188dfb16de424437986f103f213c414391e096df1dbc6f887090912279a466c8cd00ae12ec3ea9221093230c48488b6f2126432c2388f2d16652dbe37986f12196110c278904f008e3f4472448cd8932015c25d87d5119a231481f48cd8faa40fc3a383b12462057c5f9879f0e56180a3eac7d5101e311224cc4bb00ae2e3c5b78499012602544669113235234cc053875f1666424c5868aef1662446c87e4d358a36145c69e4d33a2262e3c02b8dfb257638d437a84691fa1126625d8b6f171e015c69a879f0ab63aac8d48d330ea6432c86c87070f020b2c8a682d122ae0e8c2fc83bf1fa20f0424c822f06ea09a2699c0571a6a156c5c78eab235212ec5b790890f3e35c41f290cb21b2243c0af84710f024534168821d074601bc1d684690de21ce47968ae515ee2c545518b3f14da036c69950e1903e2a42796d0e115b93aae69a84bb16de2e3c02b89771f4a156c75580569a6b015c2fd8f2d20f234d2870cb0d15de343459850798892432a796c4bb171e015c4b78ff307823894022c045008e1c325b7c80f00cd1e4600e801b20f112ee25d809501261e4402b8483014e14548708f2d2442))) (q (q (ReplayFast.packedGroup 6 0x22400c801b008e23946b8805691cb047c345868d00363d5400c8025023e1a2c3468d8b11ca271638c81409273048c6138d1a91cb047c7aa868d0d16006400d8da0823f24e408f803316ce015a343c03b1b81047e49c87330d0e00cc5ba8231023e0ace57682758e322bc208fc275127230ec399868700662dd411884030566194429d825711ca185c08f87a516920d1c3708c33217232645a68d371b7a10e44e289671b9a24bc62e88f50ac534de55a84758e322ac208fc6170a7625444a78959144e307444c89210f7235042b18f531bbe452c3538ab1015a11d40d0811f1b81239649c80330d0e09d44728b750e6608c466acb3718df1c645944a278c2e14ec4a8894f12b231fc60e8899124205f46a085631ea6377c35286a709fa289a61dc9390e661a1c0198b75169608c213ac939225224e43998b750eea1a343458b490e8a449413a902d056e02325bac93916cf1dd426c4a278342047c26849e78c2e46024f1caeb0e4229da49cc93900663a0402b49cf86b20bd48074939965e2cb4740904e910b1f6c76987d68ebb2b5c7a98ae88dd72b5c6a08ae88a0f1c545944237848e41320b4cd4f0c05058e14383948277104412482ff068900ce0b18677046e170401980bf1c8500ce09d81630cee08dc4eb8ef10a9e18945ba896f02d200cc2838e490115141e044801b008e17a45a4416981221dd4375816882c70adc0b1441f8eea4aba0fbc7231505058e019816308d607dc5a4813b0a9e40447168b75216a23320fbc0330276058c235845d16921db449c8cfd13cd058e0fb8fbd1a7207dc09d8163006640445a441f782c604ec2a78b7512de17f40fb8dc7241605a487e92711996022a0b4c0910e6605a20fbc1f702c704ec345868d083e058c2f585070eba3d54044801b0032011c2f4903e8ebb04ec3ba89ce8a0f3ef4318928f07623b1c3ba8eee82c7107c09d854f0a0e058c6e38885224612fc0379157207d1bae035806913c61d74263913e82c7107c0b1868d0d1600cc2a7857f0b92289c6c58a1f1e4e048c495927705da1baa513c13b083e153c4429123098e1e84060916092632ca454c86d91561141e09d876d1272107c09d876d0a9e22143d091230182131c5b3808c883f1a34345912f0275058e09d854f0c5e222c8759123098e36143d080c1083d04ee2a781630c4a19dc2e082370bf6141c6a880930a66145c36486cb0952202c0c381df0276390a283c50702c517b629985170d9604ec25141639ec6289c70785ed0066153c637816324fa0adc950912b1875058e6b5863118de289c233845d1c1e17b4019854f1f8249f43bb8d3719aa24c487981631c064b0a6b5c54f0bda17ec513803321f231be513846b1c1e17b42a7862f0bfa31bc2fd8d511ad6024c0348e0d02d1289e2f68a2703ee34e47de4d4f8a2e112466a4a2780662d242f6854f1cfe180c0198d4f0c5e18b47488a2725aa49f2748c02309964acc28b8faa944f17b42a78e7f0c062d0c7078d4f0c5a18c491592ad08fe415c51385c91e7939fe0198d4f0c5e17b47e08e7f02c600643bb927c9cff353c2f985ed1c1e153c61d87a1176a418a6a7c5ed03ed3476950915e918f0dcc73f41f78a9e49540fb4753965a1c7c58c45ed80662cbc3a98fbd0bda11ac69c47538a9e32642f6846b0a9e3e7c2e488c70ea62a6c5988ab314ca0bb41d986eb869a1baa65dcb37153a0ecc55a4c6da0f22ac23a9c5ed0a9e11ac4428f9f0b92261c3008cbb118e1a34345840d0ea6347418280bd18da3ed268ec46b110a153c7cf85c9130e353c8f947538066206c3a94cbb8d1a1a2c7aa80191a9e132a3a9c46b081a1d4c16887f6918f17b487f8ac88ea732ec3a945ed80662cbc346868b206600cc2f6877916911d4e2a7857f110a17244c38d1c8bdb1d4c317868b0c0a1a3401988c7003e008400c85ed16923a9484984110602093c877833c918f1a3434588c7006613645a447538d1a1a2c819854f19321d4a26ec4dd09ae1a925dac47f089d1d4e3a980330a9e2ed474890730b02124c60f8b489f5b1c7c5964e918a9e221406087a09bfb2a7438f8a96976b1d4c019854f176a1174839808d0b02124c7d58b48976b1a2c6a780f70ea61a1c019854f0afe22145da85c9224606547008e91099611243ee8f3d0822166c6fe4f3d809e12926a7c06b08ce2ed23a9c68d0d1640cc346868b081a3eb417b8753078e42c41d182731a9d1d4e01986870a9e3cf417b8753081a1a34345846724163a445b2881b1f693eb682e854f21923eb4345868d1fa242c4046845d242e2ed2864c46700da01ac2a78fad23c941760198753081a37f640d87f6976b153c2bf8dfd11091d4e3a9840d197a1f747e683cd079e119c8f28bb51116007c1828cbb228a41723a9c40d0d0e153c3a98e0121923cf417b8e2318ca005482e50c9881a1a343458bb52192132c7e68f5b21620232864c54f08ce13a48648600976b008422e91e521922ed2476c8ed0dc545866c2808ca2bf06ec3ff5157844e3b1a0fbc54f03ed20ce4198908a29f18bc3a691b2a29b2014485514984da457a897c733171544a640d8a3aa22b0d5c19f50eb8c5e1a342a7873321d634847aa841f0f41444e38c8b2ca1df0d1c87787a4a1fb05945c550f9a25649f286cc38700de1f7415586f298df201463750b18606006c13e90b10745) (ReplayFast.packedGroup 6 0x30ea09ac373009a3232097c10906e6013407280ef025e097c8a28135094e11ec0838c8d85c6416a12fc023187504d68a2845b07a201bc1728c8c82130dcc02685d30b9e04d42e485bd1aba349c72e825f01263a941d683d5077e04241e8425f809a0dcc6ae8245026a041c2418ddb07a2340c12f832c9bb735740268e811d21091612282e304d1042607f8109011611fc837855b1bb53a9609a8d5d06e601346938139065a30f40838109037e022c212847f04bf097c3864e9189063a0e29784a49d0335741b9804d1a4e116c8fe4e5d9cba11a45a74ddb9bb6385e58f8b370e3e2cea6edcddb12ce24bc70b8e7f0e3e2c0c5798b7d162139fe5808b0f16fa2bc270bcafb16122df45754ddb835e44e26aec13519ce35462e98b489a6706bc3038b04991b09a419d8424987b025404882e304d2025c21244eb86e6013473a84a9094e076427583d11e2201ba61dc043042e08fc1334c158e3e2ce25eec951129e256460e88991242352c60986a508a22f72368c5150a421b424e2c53d160d23b640687d90fae18f4188433586de0cd23f7cef30da617342dd805715ca2c5457b8cc5160d1e463318ad08e670bdc1938f0501ea0ab4037468b84021e7c6fd870b0ee21c9c03c801a8cef2adc5e48a9e8af71fbc3f881c4884715ec0c4898716ee35720b4d295205904c609885a8823f2ccc019c169023e19dc403803300ae3a0c3459133187505a621181690e66047c3b986770fea202c566473382d21ccc08f867708461fd43fc877524f51cce0b4811f10061ccc01984230cee476c052841f0f221b8c0e68a9f169242bc61e473382d2108c39988ec82d3108c08f8677182a28cc2118c15138a28ec0b48c96938b108c60a811f0cee372451d81691389305608f880b1596108c646811f1016305404a80930ee6029a646c11f101632345654c97803a431a646c423023e19dc052880b182b1c645634791823e19dc20f8555182a04643c84939820e022449c4c3d9932156c2ae92910de5029671684110149305608f85b51919108e5978c1508463a0c85e4423982a108c61dc16921e9305608f880b15912f06539834f14ad21c639e887096eb2cb458c872115011a3643b8725150d1a2e3bc87f488472dd485f41698d1a376a08fc033023e1a2c0b4805708461db438480a50066120c02b4b8b814e2f043e9442382d2108c6998ac88b4b44148c34423884605a401980570d16047c65790f48847108c0b4803300ae1a2c3f880a6884705a401980570d16047c61d87fe834b3afc5f24169834a047c0b484230b4a3de493e48e595be1c7c56c45a590aa0692211c169034a155408f88551ef21fd46a884c5192d05a60d285550d16047c3c881691716239420981190ff2408c60a85a5169211f42499063067e0d141ad842304a207140fc815907621be2618c4510add2e6661892c520592e2e08f81a50aaa1a2c3c88413023e1a2c0d281690aaa1e4470b87f917162e643788e0708be418a5ccc8e516912e2e3938c3c91cb047c34580a502d3047c0d2868b0aaa1e440b488e4931f2ad44bbc71f155d05a62aa81bf037605a460a48e5823e1a2c0d285550f22385c3bf90431d7e30547018dbb20891e4600c8790834b00cc4c78977034a08c43b68e7f11c92d0639b83391f7d23964c78977023e00cc0d282310d1602920d2c98f023e2e2c472877320160692472c033171625dc4c7868b023e2d040528e9108020acc5a58ea521ba095c69b88e51d02185c29d8719169a44dc41c896714ce37345cc8ec691cb23948bc8123068e0162763c35d021e075471b8d5a9d4b14ec5858b2923162ac40a08b250f723a944a887a5068e1c9453f827118da2a643e3883912ce298c6e6810f03aa15a40678e369d4b1ee43cb438d82aa07b41c64e91823e1a2c5c59023082602da73dc829240a3bf25c5c98f17163a443a28e7a9d232d244c78b8b0ee625dc73fc4c5251a368639b83390e1535c638c8aec9717263c08f868b1b1a02945a0874513920adc378845f158e1c6438e802504322a0a5a0c98f023e1a2c5a480a59c5a1db420980a492ef263c345811f1682102c0d2897717152d064c7868b023e102c17e81a51cb22d045c58b85097e05942ff498f965e2b246a8868b023e368420087ff0efe146c577898f16462d2473f87a50e320d1c38e8d7115060cfc7ce91cf1ee539fe0198ea515ba254460e889716622c3488d90e7220635041d6835305ea19324c7cac91b42047c20087ff25423544910898f0d161dfc5a48b230e321c748b1823f1505263e17e8401131e2fb26d0cb2d1aa21a2c564811f17f249f43bb8da11cfe43d2740c3531a36314464c4e7f8e4a2a042008f85048e2d543cf90630f6611247b94da19716100417e81651b421b3c1268dee9c9305541c64e0d96161c545844ddf85ea0d547d84da182ca103c1d24d8b843e288a6a8cb2f1aa22cb26b8c2ff0602458a6a8cd51209d35ae14f828686db08941b683249aa31a2c08f8ac9100a1fe465792b891cb006404488e49a370bd468d4d4f96aa091c43b904b1781346e087911498771ddc87a4c33848237ea5b3c173166a07de0fb8b1a82e733d40b98a848d1700cc5b3868b00ad2d9e08f8b671866100c3ff8775165d30ce5668b67823e107c34590bc91cb0bd419e92a306891a2e7f3811f80661a2c346811f1eaa)) (q (ReplayFast.packedGroup 6 0x36063b787710031359e3078ae699930fe400c408da08a1c440468096994b1c2c6fd878099131574635c55b0115023e76287e2811b070c6c3408b8116023c046801898bf1c9c38444e389c61cba62bc1590c012fae0ee85cf118d2f9e570860f16052f6e04a8093179b1dbc0534bbb967617dc59e43e7885210b473583e6837706ec5844b9fa3822c7a5c5c7af1fda144a41fc68f0d22121441f801894670a74173495f8b823e7a364cf110d9125365d88be71799252e3de87bf128f2b440198ac0846f104420982370031249619c873690c70d1c52b84eb069a2a32425c8771b5e091c5aa8bbd037e0d0424590628fdf00cc3f787310e5e3c1c0368df88fdf00cc3a387491bf23c1c39b47eb9f7a49a2399c7e305861f9a27dc0190d0228ca1b8cc7908d62fa477d84ab0d8236042c342df8e8a1f5c37884f105bd0a8e5088a151d162912145c4130031083e1838ac5157a083c29d8b9f1acd07ae6ea85771fb105be0b781e5033503e61e582f701f20d6471d832683771c8453d40f985462004406837105ee0f2c0f58cbd037604043998359064a0c9c06780f925ce38041d48c5f0e520a0c395847707d6212c204897b1b2e155c225828b0d26148c123852509f62cac57e8adb1776218c58544fb9d8613ec3f58ae5162a2c1c3f7860719911fae3f58b01161e2b7c431c86317611fae3b087130fd62b645848afb10c725e44908cc48e671ccc0f58cbd0ea21d141e581bb06e24b9c85983591a451cce1e582f70b4b0d6419341bb83d632f415183cb03760e1c3a780f50e6625b43d386ef0b0d06ee2d281eb197a0bdc1e581bb0b8e218c037875701ea0a0c62b486386e213cc2778dad10c636ea0ddc1eb197a0bdc1e58e23075206ec1ac83270e663b8427989238b8e36b22d2c1eb197a0f2c03683590e6507ae151880106e20bdc1e587cf125632240f58dd5053e248a0f5c5a503f60a7c42581eb124a1b8e7c186f083d703e403781eb18ad0a8e1e587db0dc60a8c019892b8c5e0212371c3cb0fb21f6c27a86e305ee007c4928e5b00de0a4c05f8fb6924b01a40cb8c5685470f2c3ec87db09ea1b8c17b8c890546375403785a5032e07ec62b484b811e0234045804486e30bdc1e58371064e0394077884b02020c9449581fb053e3294037845708ee0e1c492492b85ee0f2c7eb8e2290c70bdc1e5836f10c644c4193873301da03d43a5829302d602440dd82871c45248e1ac8324922f0d6463c487d8b6212146b087e98a2641423d9cc1711a221f2371c2f707961f643ed8beb070e1d440c69105043e42ca12ec73b1c5d050626e856682471d144af4047829a0a5200cc01b003a006402380248113114c26886a6808f0114371801b003a006402380890e321c340a040b7816e05040228f790dc502de00d801d0032011c5aa4045816e0114020883b04b9041e5e686651e55011602085cd04b90106020804517160502022c041020e022437d80b70f66369a020c01b003200740129037008a05043b087e90d3e1a5481b8019003600740228123129a196c3f189751b9a0102091c01d003600643da87bb0f7a251c48b90f51246015c2a7862f229e3fca020c10701122f54091869f0036007400c804700823024828892b0b8e252c02b82db17b5287e20083428fd316ec05b8fa9003a006400d8de90aaa2f6c81b87bb004a31ac02381070b5219448ad83eb0fd2007400c801b1bd215545ed90370f76011c08385a90d3214e47d5894b008a392c50f91970c1e3e327d5c5b10a9a37a27becf6b0c720abc4d84f7b8c7216027bcc719192d38a6034827b1ef92f1e0e0811b0b3e2f1a641c5b5190518de31b8e289ee72b9430b8b3e9ec716840e087d283e71eec0f987e29eab0eb44b44f27890a35ec6568515219536ee02784aa9b5f2d5424582471bf621dc6dd804505fe380c6d792a69e23064c0ef493785ea3ffa3a1c063033213c422291c900dd188e2a884650b0a018c37b418180662c0206fca2d00662932058c897183a1edc29e89690f86159c14c818109be3464417806110c2235c49b80b101be0c343a189088163003405886229e0b170c7214efd849a1c2a778c65715fd344e68988fe9d6b3ad459f47d595d22bd43058ae6817b266405e87d49ddf14646994e1b8cb61e2c5f38562931b2634019812f9c3604bc5694ed38c1e2b7270dc12f1c353b1e567860f15793a967b28b3f25921f8a523c2431ef50af615e8a4707493a0e2d88ef29d031eec57f48ad860622b272ec22700dd0a265878b0b15f20a246d48b149bb72b6457d8607161135760d78b051626181c57147438b1a1d0a6a8c0631fd1284e2388a128997230426549fd867227f2699c1c10d2920c641888df0a763d4c2c78dc1001a11e2693c87716aa0ffc5de4d0388fe117c252423d80de0e1c70941098212326c11e4c8d8f3e113a5ecc805080a10a232ecae315ea2c143038cdc88b7116c00e847b1d0508f61b9823d09d70bd47d8423d9aa204240268bd909d6414408488c7009a0dcc0a280e509d6075411e8c8d008d13ae68184eb009a120c254852f00de0884172865c9a073bcc5a4869b85ea424211ec217047a006a34ac69500661a6a646c59b003930ee27a864689d70dcc077825f83b239d209ac12f1a6615a2097c53d0a762b9a084c10f02120dcc026812f09d604d4083847b0216) (ReplayFast.packedGroup 6 0x18cc3148b8507be00cc0428c37101e30841548c45036a0dac87141b5885e109c0da8c9484cb03dc314826481ef03dc66880f704cb0f7c01980850dda115c84e40f7856e30141ef805707e600cc042843f01ee0e1c6e790d90fba1bcc3d08d8b1bd903de1ef8057087e0fcc24a8bb707be015c1f9843f04ca013c0358eb901ee35ec1ef83f3087e015c24a919909960f940ac88cd1c05132e1f983df00ae10fc24a8eb900661a5c77244958116288c30080790bf6062c6d38261135a122c24a426587be015c0198b5704ca288c30080790bf6062c13089ad092b203434a4265843230cc1208b5b1fbe1c2c24a87810d72099221fc3df00ae0fcc019808509962214406843f1c021f740c585ff0c0215542ad8697011646fc6db909c887f00cc1ef80850996221440683f3213a0f7c02b8033010a373c70387a1087e288c61982411201132e1ef8d2c887f00cc04886971a910fce01983df00ae0fcc21f87dd010a30dc6968dec887f0f7c02b803309d20fce1f9843f09950fce28d87812566024452143df87e6248a191c19505560c8c1ef43f39c1e41cc710406780ce00cc85d81010b8e019c0199089217624ac080854f0afe0fcc0af8e3d1de62dd271ec46d070e3f3a033cc23103a3a040338ac8903b3a7c59840679002019c71e83fb09ea2072062c2fd081643943fb852125421dfc7da82d1072a0eac1e780c502d53a067408b328da30eac7dc83a28d931b4428a86c8a1eb1e7c5b750f394ae2a341a48a72a1df27dc8c050eb94d6207c5715047957a295c546904715813ede64d8fdb1f6d439e3b98775003143767ee848d1a79432e6e690c995ba2c345328aff05b62a6a792ca6315fa2c2c7928a9897a309045e84cb1900232c2863d06b237d279e5678e93157a279c56150bf802e1db46e481c30d2a46c435750b58032043c1ff8d5aa00f0b6c52d420f951a29cc55f8aa505da083a066c0cd01153e6e3fb81c30fe9045655d82ed1545010e08a80429c472e8440f4c2395661efc57f49c5938a2b925a2c5bb090a308c2908e2294fb20247cd49eb8ff2101400c42a78a86194c3df860b10ce36f44b38961125e23447688b7c817f0a9c1a38ecb14de0d3452880bf006642d40028a7105fa2a0c38c8a7f2326379c800833d0032042c126871f22c629f205fca6f216a02fc79f877d0f3e0bfc4f587fd88fa16f45ac40bf94de42d454180bf06020bfc4f5871f14fa117c7a240bf94f629e453b865314de42d43fe891f168a2a1c7cb800514e20f1405f4f97900a36346f381b1a0361fda05fca790ca6233c14e81c703621a9c06580bf0c0a181c7d18a74968b259c48f860b0f6e1a9c3e38dbd038e0eb414e8a708ffb24bc7898b7c854f29bc7658347069a0a9c4058a89002229c485a8a5105fa077414e83c11fa20f0c6f39001067a042c3fe816b168a0bf47cb911e968b442c298867511a7173c36547fd875607fc16682510d9e449c00c903111a50a7617e84250ffa0a741d147fd85fa2d1417342a794a2077453790b5085a10a485a82a70ffa401c85f87f7151142fe85a8011172229c285ac40107ea2a240088a70a1632fe47d990b08d0310046c68fb30fee1a041658018888b0be422250b39932107c64d912098771f6c61d87d8a1631a0400c509193222c6283cc4c70115370e51b8a3b1b86006276cca911db2196c0198aa2a0bb11c482e506f88a21b9a831c5bb1af61214656851520a1243648685e088c7118c03746e382161b8c045505d8ebe1c2281bc55f199523b640688ed206e416e1ee8386a09b326c6cb42fb85f20bec045504ba09a0f6c1ee8387209541364019036a09303bc824504b994626c2824c357064d40fe01988030c8d40de3ec87db0ea2328a819c0e9011540b63a88d3e8d071a0434150238ff21fdc950901b8a421a52808ce5d0649340e681847f01ee1454384444585ee0bec7ab844501151a0e3418018860b0c14045500b86c24122801c6ad0a361cc27f9c35f15a13fa6712818b234933464068cd09dcb007c69d8ee50a3e1e027f3cc9b0f412de65bc87c29fb30d8c7ebc7ab0f5e173440b4fc185ee0ea27dfc7310a361cd273ec76f1cf93ede2ab85551c631cc439b84e90991326e2ac8557011527061ad8b9a9223101c48847918126025420a41e386c61e420a3c5d3009a051c718802103c6024c2479050896f1bb417a8c9b2056091c7b881bf044210544e082d7096e1c3a7d5c8f30ad13e0e7f581010c8a378c4008f8301f2181422b8ad1151a2af45608abf1f5625d46e68d0f14ad3eae7268bb107d6430c7b34f958ec23932473c30311cd32c66588f9519621fe47e98f898d2200627c1c1010c8a0f1471e880f09ea0fd4801481d9fa2203c40e4d638cae358a74bc5c31bd2160474b80eb81d6022a5c7c96f171e022a752cea516513de61ac853f044a3cd417a8f1b188e046c2ce8c989ec73e246c94f3585ea0d6478d8091037e09446be4f2b8dea1bcc2798cc09e23401c21641e1831e078245bc55b116d3b8614192389d171da41f687e49cd71b6c79a4e67a04202447334c858aa61544642808a9c9711fc22e84a08497092c756870a9c77122c2d1867b1c47169c7b185a29bd33da480d4dbba0621cbc01884b90031369e13087d288671e7c21949258eda24942f44c5f89d237e462f4d878ede1c221fcc3f90745)))) (q (q (ReplayFast.packedGroup 6 0x5643458b27185e00cc00d8745165206b40ac8b2706ee1ce43e28c6d158e1c9453f836704e11a2e00d81590d162d2c570468b82b206b43458719156d1a2e01981590d161c6459e468b8e721d1401981ad06ee056434583b10e92442c3a387610eba1f944b988970e321f1432f8acd075a2a7c17a83531ffe14fc1938c5101d241e4891475d82b200cc00d87390e8a175c0d683770d3e1a2c3b083b10e92442c3a383eb07de0fb438c8a05148a2b343ae8961182e1f8c328896f0f12216c2c481cd153e0bd41a983d10fd714fc3e6d033064d1e263a4910b0ec21d140198159035a0ddc3f1865112de143438d8af3150a09fc1ad92028ebb29144df8a0502e221c4414865f1e5e2a7c8f48af30a761aea345c71916750dde1bb8e93157109fe17f8e068037006c3938efd0d15006e3458749035a09fc6d0868b0ede42bc00d427f84fe0f8a35ec54f098e11943f5468b8e92442c0d682b7011625bc26391bd13fa1dc438544bb8a762e743d241598e92442c0d683b10e8a05642ae815d0bfa2f5c3d084ff0182204c35e839b87c2066a0acc74922160564045855b12de131c8de8e9700ae14b41f1415989761d2488581ad07621d1c3bd81591e0a015c34587a10bf20e6c3b78ff11bf512ee3a4910b076236142a78057097617fc26287270e161c2467e85cd03f2006c37a81d317e512ee33c86750bea0e6e0228fdb07c506b60d68b45020106b625d83b102be1d240d6910b0cf219d400c839b098e0c14488439b96ea42e430041ad806612ec1d887470e7226b45a281ad16222cf45708dd30f6a258460b82fd0ca2057c3f388bb07d625c48ef81991e0106b64d68033097619441d887470e7206b41cd8cc316721c643928b2b151221bc568439b82be0eb4770865102be00cc39c91f312e22b4478087b50fce181466641ad8762057c1f581ad075a2ea20d6c747125612ec3288745006626b45a28b8f0e720e6c4b3896112d631fc60b8921035a2a745518a950f6a185c3ae87e287371f1471f87cd1ee60e6a0d6c747076212ec3288745006626b45a28b8f02e21ce40d68789177b2ce45dbc71916551e263da8e3f12c2305c3f1921d1ecd06b61f586510f121ed471f896712c225ac4978c1712421f8c3af81ac8f1300cc3d28f29068e3a1c54441ad9b721ed43f18733035a280458791890d4e114c0d184d0835b452c3b181ad0c2e1d763c486a4835b1bec6dc89f1195a2ba43ae81ad10612e3e90e8abc96eb469481a8bbe96b70fac8ac4b458762057c3a48b44935b1d141d8874713592d162a78fbd0c02131c513c3050f4126b60af91f3159d25c60af82fd12220064730840903320eac3958c571eb631aa25dc3b102be12ec8d28ee1033217fc492c4c51fa912ee1d8815f116e0c143a48745171e24940458063032e157425d492b8762057c3a48747078e25c4770872b1256180c45b855d011524ae1d8815f0e8e0f1c77082f71fc23984495801892e33394912492b85ee43043d04925971e43042628603031a059c03788530115248e29d8c76920314ec674430586060c12153c5cf0b7a2c3c1538af091a7077446948cd979a0062442c5b519c520364c88b2c858f0cf416390b0855313d4214842703260aa403741818b121a7c329818121150fce4b889248593322c27a87d881fb172456f80fd129e226440680ff12b2248460b8951120e0a9c2c490a10d3e0d741648109153a221459c908b07e6158c3508247164a2cb44668ab5078a233c71c8e37038e07643538605249d233678187bd22c922161ae80ff0b12428456f811d006636345808b9b0ca2181c55a8ef51da21a9a406c69f0b12026473f803316710fce1f583f50f161ef455a42c9950603f44a88c1d054e172456f8c09166a1c8c38e8b1b164a042c16483f31602194c3038bdd093a126c69d8f4487e700cc967815f119d0b261c3823d0de201b42288d4b0c0a426a085c2f507aa40b4824823c81fb0a9c6048b350f4a0d1c07e810905ea0f545419049064a1c8c58d8227047903f654e8c09166a3ca4541804d0b121a7c2e482a701fa1e941a382c9021e042c1f98247048a37ec64b43f396922cb44e4874504321bc422f808a859330245cd859b05922d2459689c90e8a072c854924d0e610b261238d27068503f66048b350f4a0d1c40284011b1a1fdc7cb852105ea0c0434a8d33153a07547948bd915060f6407e8e36854f172456f8c09166a1a7c2c4811d166e0b240198b0107e6194c47f89511ea61e9407f834716ca2e6c1538a9c85931a7c2e491890b7e2cdc2c490a115be302459a811d1482280459c908b102a1e043d28347101a23cc4b0891b0ad21f1c35380cf061e0eb40e38a9d1a5e0cb421481090592404a406cc17113231dc6df87e70e66158c04c81ad0e0220c23c0c94f144e305c39946b985323bda34bc74f08da190427b45bf966e1edc0c08f5e89d3182c6b142a7854e2ad2265c495079a2e546ea87d6892b1f6c3218e5a887f243c40b43f395be2c0459b8b0f0c16290450089bb183a02c409a408d86ca044c046879f19be326a046c3650b7e26a45ac808d0efa0fca046c5bf16b212344d481c3199e2ef417f8301011910be81483ff0e1a369c19d8cec87e741142d08e0287cb070c46643df890a34ec64d81b484cb0dd440b41b5968a32b207bc81318890216564826501ee) (q (ReplayFast.packedGroup 6 0xc4a160c8090fe61fd43fc8773080a011215bc745016e0adc2b5864501d20ec41608c090b763ba42b78f4508be022c18087a11d36032c0638f1b0f4e28ec12883451cee102c0f2839a8583302402780b70ad60cc42b7851f058115be2af8d8485830adc07487491e8a0b0404a87730d5e0a143ff87370fde2d0c254451f866215ac15b80e9016e102c4738f4505822e2c80f43319f5215ac15b80e9016e0ec43a283311936302428f840b1fd1147e2ac80fb009e14e4322873907c205bc049850f095611446ae84f90a3e259c6e6856715790cc607487a11b0a0c040458f4508861ebc19885a68ad70ec42aec55d1a2e15342d882ff0602281c2328cf289f32cdc27c8b288abb30242e3846b009e0c4c76f451f93ee45fc3e442b7900e0adc27dca3b082613ea074c2f501d1142610f8204856f201c118c7f90fee1dd434141cd940636d404540e981d21e8469487490e8e0d64660853f1e6a3c6c0638f790116351422681cd082227f485941cd850a01143b9873681d30bd4074415994be195c52e40e98e8a1d241d8874706b2330409483d11ffe0c9c0748f7882530d647eb40b78e9200cc0d6801b004a02dc0ac81291855056605b802502b20dac29f8a231931056601280b700661d1400d90fa816f009417a80b7193215742ad808b043e093410287290e1502de3a290df003600948f482f500661d140d683770e920ec43a3873902b207344a888970f8602dc094823122d902de1d881ad003600948f481590e7200cc3a283770e8e1d2417a81cd12a2225c3e283ad0f86253c60b881506a602dc0c790ad07d610a2118c671157907363d28347039a1c947d8850882e33dcc58a4159846211ac6e340b7803600cc58a8025035a1d241d887450c0a3dcc2a786bd1b8e03d480486ef178a1602012c1ad0e9200942a786bd00830adc0ac4025804a00cc3a2801b035a0ddc39c80b702e2010459d8ab716222a7c5708a6907660bb430b80db107222d45668af306922a140e8cd271b5d01060198745035a010486a87390e8a00cc0d6801b02e201041bb851f22da2a9c5458a550f86036c4b38dcd103e15bc29c81d08a3f00cc00d8041000907466c28f46830b185c40f40418e8a00cc00d80250e9206b40e8873902e2061446480411966147a132c7af04ca1ea228fc24721463f620c2caad152a2c4c91a8a5f15ae197c1d980db12ce2f244588347069243143d78a7b040e2d5424d818482e302dc3a2801b035a05c419bc033066e11d621f8cb6866f00cc86b41d1898a1dbc5a04171816e009412986fb181232cc02683610146232446690a3204102de0128033003606b405b8a8b000a32cc1298a8d17b6091c46490a3127102de019801b0e8a1e8c40a8025035a0ddc1d88171167e2c4c55c8ae321aa0bb45aa88771192147c05b8337159e29ac69381d106b633c4064433796aa11c4123836110962bd470d83eb201505c6019801b0e8a1e8c40a8025035a0ddc1d887392452259c63f847515762a9c55683371e522a9492d817114e111d639c80330036009400284750db2091c43188c9119a32cc8514475804a1e8c01987450036001439c881507621b641a3827102e307640b8427190ee091c0268dfb1ccd05c669382471d76402c466402580661d1400d81ad06ee1d241d88739004a05c41388a0114822cdc59c8b0f164a2ad454e8cbb15be4624967865f05da259c4b0896b01922b2c6e6892f182e248453381d9054e01345d18e8b0fc2114c6b98dc101322bc2138c73904e21c645318a99069a24c2138c3770e72047438c8ab115b62ca459589f91472450c5858a9925a6374c4b38961158e37344978c1703b22e8c695878d0fc201346e0809924ce2bb20b8cfbd02e231bc23a827107cf1c6454c42718cbe259c63f82710e3209fe6dc8a6282e32cdc55a8a9d0cbe259c63f8db904e2299a012c033003606b43a48171166a30ac2a786bd1b0a0adc012417180661d1400d81ad0e920ec40b8827f00ae08c45708b3b167a2adc5938b1121ae2a7c2aa87610c2e0ecc56685f71c820dcc32883eb0efa3cfc900905f0402022a13fcfbd04e303c4928417182e200cc3a2801b035a1d2439c805704622b8459d8b3d156e2c9c58890d7153e29a42aa87610c2e036c1d985f71c8219dc32883eb068e48040c3c77d1f3a022a0b8c0330e8a006c0d683770e920ec439c8fbd02e2205459d8b3d156e2c9c86b8a9f0ec2197c4b08acd182e1f8c3f2865107d634141ad818707cd05c62a7812a82b33614045401b93ae006a094c6bd0a9e280c665808a803709fc0ac803300361d140d683770e920ec43a3873902e204a459b8b35164a2ad457890a1039a4b3c54e865f069a0bb44b38acb14ce24bc45281db0dfe16542e780ff118d07361a381cd09d62a0a0e6c34f159624dc533412982e20d1c13f8159003606b40948b27039a2a7c38d8741150904a60b8834704fe006c3a281ad07621ce438c8ab115b62ca4576853b0e4a29fc1388b4d158e197c1a681db12ce298c6e6892f0b9e231c73a80ff019e16542b5847108a204a20b8c27f02b200cc00d8745035a0ddc1d881710e721a2c4dd8a0114822cdc59c8adf166a2c9455a8c2f0f8a34241da861f1a321e944a78c171d162bc44918f2f1bee214213fc74922160ec42aa91770ce609fc2fe84c702bb0574045468b8036) (ReplayFast.packedGroup 6 0x1e616c89dd157628ac4038ab900f2108c3cb8b970f8625ac4908967181229545538aad171e16ec21e8aa88f2f1e5c403c807101e2a92403cc03154913fe40384fe8f2f1e5c55d89dd9dd22a923cbc4231572302452a8a2b154e01e450e89dd0fbe0b645568b8f0b762aa484a87970cb63e3447f891d0f161ccc7c7845310e52e3e6c887a890970d8c4254b8b99f242fa5afc0b7008205a437947cd981240b417a835909d608f429f804f00d60f7468187cc968b0dd43d74b419aea418c1ba804e95571e5c48e4a2b92b62a92511cc851c21280e1ba8c7893fb171c23584a70956120c47b49df837e26a607d8c98837f0d6417a824d067a2f540b6c1bf023501e60b68aa700f201ec5524079954a01e455c880f0c0a37cc5594079954a05b4553835f0fda05b45538aad0c162aac2a78605156601046c2896f098e1abc03c8694845307e4114416d8ac226a434f860722da2aac0b68aa4935b0c045b749a985b22ab24bbc66d18e125c66878ba11f29144625584a70a2223de2878cb8892b12546a88ea891e3194c30788f704b9222e5be80ff1ab51b0e0ee835d08590bce21182f309f713ec611442395720ddc01989f685e70bcc1188aba85e70bcc21188f11d89108e2118eb9156d108e3a2898e85e70bcc3de88111549006e3de8ab50fbe42ec76282f30a9e18bc4b88aad1322006c3ee87d7084625dc4e4846d25560c8c35a8f7a884718bc2a7888b1b5a41542e286c3084617f200dc01b12ed25c676282f30c5e153c3de8ab50fbe42ec3d1869f1352222c89184bf12e225063178940935318bc55a90bb0f4625c43ee87d71032119c6104971816e25da4a0d09b24bd24e61238301068924de17d832a926312f47ab492b8802460a488c22319452406757821f01f5188631080d91aed2326126804289bf1e944a888970c3e240426f8d088b4319442d08cc70fc5198633081a30d4d22d66938f8481633074058892c89f700cc85d4231900613ec11848858d061fe22dcc5b91351218e40087f690b703ec3d045018f6a1402107d0f3041d031601980c4896f1b4c25b41358ac204d2211c62f084520a60198940903f03b43d047ef837a34723e4c2fb25790fce3b683f28f5b0bfc675450985f214223c4c2f520911df62ab8e3a8ebb153c62843a187420c122a9c2fd1221106e3b6872e810b106c0424301a0ae03b20b6ce19010903ee2a8816c81db0bfc07d408b81da022a0adc15b011505860b0808a822f045c04540e381c6022a073c0e701150396072808a82cf059c04540c18182022a065c0cb0115030e061808a82db154c04540fb8602022a063c0c7011502ae055808a8043008407d416b804205aa00fc01f02d91bfe00f816a8237007c08d46bd82de3262322ca5914ba25a4535455994f2183c53a42559d8e2b020b7cc9b0f3e09541a081ff067e3f740b7855908022b222acc3b11f7d05be3cf8255067e104c2ac803308160d0464d813b20d63f742008557257607fc11f824d0a9a1bfc1928d75110a12042d485bd1d3605bc87986450f821af456687418f4a254460e90c88dff1e7c12a834119360cfc7ee840b080215642ab92bb03fe08fc126819506520f843e086bd0dfe35d456646ff965a1b6638c90248d7b19c47df4255993615643cf8033023209542058bed03fe3eec71a425584aa326c2a681131a4614e436c925b14aa2a2c55380db1aee153455380331556044c2cf81190b3a326c307860715722ab44aa86bd1fba394a36cc1190ab2044c2cf8c9b0a9a155c3cf86d90ffe3e7488f900d0ee62a6c53282ed1e9e2b6c56380c91b1a31b236ccc9b080210448138b528da3298c364c71914cd1af640186c90f5909562ce8c9b0a9a044c69187af0b3e04642ab85590f3e29a45708a9f0d7a2adc06d803316062b346c6840116763e7412a834915091af6019840b13be1b42345c5330902128233bc09501221a5420f46718e8a02b486f463b9016157651d90b0857f03c431d8cd881d301345af40ad816e1d1439c80e9056e15743388f9301590a265488ae715ee19dc52d41a78e721d1405b80e9056e157433880ad100e378a056c289015a2b043db8ace815b0a2455e8d5d015a069c3e189671b9a115c0978569175e3b6440f8a5b1db2207c3298a5c834f2c14589865315e902b61448d5d015a1f0c56740ad9aba04bc4b38dcd015a2a8422b90ea815b259c6e68289159635740978569015a2a5406d845714bd02b6097896b12421a9429389671b9a159c4b5892109ba1a9c2b4896111a224bc5608abf16f217845be80ad05e2302c25981a7020a21ac474428986ea31047b28d5d05121a2c15f8a6a8d1723ac3e182bf12c2298c52e8a5b14da305c7ca42899d863d946ae812f023a1a2c3e18961182e0a2456f8ae51b522b6a345d27f17423a92144cec312ce0a246e68c0b21c119c67f582b68abb0adc6428ede856f0ec42ae82b68b2b2a4c0088aaa89f31f8c8bd90da856f1d1427c80e9056e2a7454c871b14dd0ade20282b7016e1ce460485950d1619c4533867716011a2e57e867714c519c605b87450ec20044345867106be1c6c539468b8a7214f46cb8aaa8cef036c7b146719eca35d47c88ec31aba3e343f1459595be15ae5158ada8a3f033c4964405856e2ce4595871b15110a264b0896b182e2484353828887373c9456d4331809e))) (q (q (ReplayFast.packedGroup 6 0x31b460480850156015c080802516be0f8437986f11d3632244b2821d215211a469d873100de17e42f784930ee2066c5c781d3119902ae6368265015615b66088078815702147b28c0918da09946cb82fd0abe11d47a28739015a0ec4228845f02b602ac0638553119a067420483ab074a1ca41d681910e1207142388651025e43cc465856d15422a44549860f188115b609786450fc61ccc2b648cb95c62b4c6bf87c48adb232c3e28967125e15b45088a5b14ce16643b186868adb373406d8f371ace15b2465caf514d6232c62a464592ea25cc44b87c50c8a2b8c79b8af498db02140944c25816e3f942c84321864240cc1d886f2975b14d423484aa938b39bc56948ed856e015c23ac8ed0de502161328475010a302475c894906cb019c1b28b0d219625d477887e2929327243a288ed92ca1bc480187348423352c22886a50422158a294c979124225d44978dcd1a96317429482f117463094759408588ea021464b4475a05a08f41ee8d31205a08f403586ed009e087c23a88ed1a060bd462383591e6a3c6c2dd8d9e88eb40b410f823d07ba0dfa202c9c90e8a42a437886ad08d2117c04a81cb196d0dfe81985a484cb31b4599826506fe0b7a132cc6d1666101437982070de2117c23487a919fa2a2459f817108ea2a8c4b2826514da0d2401b8079020232da132cb3319fa1bc422f846904ca32da23acc6d080a1bc422f86f305f6087c23a859199121e8223ac7a918da2ccc67e8ae5080a1bc422f84690de6089c037821f20662cfc19b817108a227142b38dcd12ce2eb2202c7a918da2ccc67e8ae5162a1ce42028745016e11d459f8171138a3d940278a6d1292418c4b3896b15ee3b0c6e6892f124206148438aa308a2316c2c8881699fb22f421f4cf988120062679c24d01f506d62a681b499e3203c5c748f191e22c1a648cf8b01791f261b583ff1922367c3e44c9185ea0dac1a08f1b1f1607e42e38d31082e32423e4c11b0f910cde19b8e92865303cc1944ceda0664462675c0cf0b4933a66de8aa28f971ce43e54cd99fe61eba5d6cbad0f8d2db66cb82fd1b6a03ec1418cb71f7e2db2115c35905ea06fc1154b8997123b823d4c5cd0f52204c5684cb78e621cd428d84c896db193c4fe4b19a58e2c5a4fec3a30812101c00c433782023d92132c5d30f4604043768265066d10fe5f4843f17d231e440b83751193013c28847ed88d61fb409e8912823f2c6408f89fd046f08dc1b183011c09211e1af8f7f16da11fc5ce80ed23260cf419f88c9003116461af86a50a4a3dfc5b6847108fe2e742c880ed1e25047e1b2811f19b20d943af8b33159229f4404878500f22fa465b8846987330e43854ce5812a024434a8d6e8827104420980a699b327f43af8b1916822cc2667c2372055310668985629873171c708846b01f607e437a4b419b8a218c400841103861eac00c83331f8d2c661b28b3294cb200461c4a039bc22f724fecac906ca3ba4667478586d631021b2cb2d13fa1ebc1b2878493fb174c3c248558b9a306a3c2cac90f0a382c586478599b22cc4033869f1592339454d89fd123a225c3c287c30cbe38fc74e8079075a0d7c42a8b9b002a40e24fed0e919b22cc453289fd15ba1a7c88d8ce315de2d0456449fd94062a040278b190d3e27f48744a0394062b22672ca6515920dac3d7869f19b22cc42dd85c715de2b7488d8ce3123e24746e6889722a641bc6e94ce38cb626f435387871816259c6e94b198e422c6266ccc051591334675c8b0c999f3c8c5954ccda5922ca2665c07900ce1f1c56483ad2232441a630c6f107a60ec22dbc5b70b623fac0d7810100f247a40024bad875a1692517ca2f1fc217f43008519003128be0b28bac926f01ec59a85c515e219a449b49478f3e15fa49bc1130cfe28bc2cd867b003122164058ee7110915f6707810086530ca411381510b060c9c23282fa86530ca42be832c81c3194c32d8946815f038400580ae8a2311ac2e385108b4b0bd42d246238e220d143bb828a8afb188c17d432b8afa37541ed832a8afb24042be838701ea0f742c286ef08ca24da2becccb0afa3182665c9010b0a15f6236921a8657190c6ea8387044e15f419582fb198f119437b457d9baa089c32183870afa1bda660c2f712021e8265dc6531e3e2df2659c60b23b9021e036874f010d325e002810100f123ae58088eb05b62a72638c71b150124a6389892898db2c8459c8721151131ae7698afe831306244ee4c578c262122628c0cb0f4110363fb87f5081a1a0a622d0531f36378400c422b8f42266421980c304563c5a423caff15ba299454d8a810692211a61bc59f0f4130ce7e9888498571f7c0024c23a2e201e4965801125b530460088a8c8ccf0bf46cb803101f63c2c1418d351faa006483b8e028207150c33381030b2502c630780b0939b19ec6b6467f8cfe27321d7c357075d0516073814497bb1a3c7c44bdb8c26393a5ecc6830fe92f5e28e85170bf52f5633d867f00312f363d28c191c991c8e540872316311a16344868500312f16002807897530d840898b551ffa2e8624580ec971b19bc5c64b9d87fa0ffc00c4b9785ea483a515c3bf05ee37741a983f517360cf44ee83a7059a07fc6b58c1093bb27740dc86fe93bb45bc0dc816a900f202c68547978b5a12342d1443d942e0cf216cc1a3039d) (ReplayFast.packedGroup 6 0xbb42b280d5121205540d4858c8cb3225c3dc83b3008e1f1c302865f09c21ce44538083117e323c176830711fa0c641a3834b069a00ac0c180bf105e2134424887b10c2228c057856501aa24242c683eb051e28345998b07237603b47028a0f16550a3e1f683ef051e39222c6d1fb18d223641474403912e1ee41d9805f008e1f1c32f84e1114e020c45f8c8f05da175c4b4861317ce2b944cf89e5105e21344248861114600241c488fd06320d340574389912e1ee41d987c70c26197c2708083117e0bb41c484028abb19648fd42bb960225a456f42558f720ecc176838b1d920aec32c4047912e00cc02387b907661f1c32f87390f822b2c12a873b19722b12201c5711211011e20180471016017c2ae8b2e87cb202c3b683e48807011c40590b1191e0ecc17687b9112e011c2018315019e2f3c10380330b1a42dc3e387cb18d51636023880b1475100e4058307068e0d2c1a680bf253a1a0c20182e3085a077443f4549940a26fc5b543e58fee100c5ec43898bb615240f68ec8808f0ecc44b87b90f8e197c6478047179e081c0198389107a27ea023c3b306fa225c1f28c01135627c43dc87c70c2600cc02f8ec10f823574302865f09c2020c45f82ed060e0d1c1a5834d017e2b0c52f8d4f08021b345858b0f0faa39ac39f8543109a242445186dd008d0f9601988970f720ecc3e3805f1d820c1c1f2834b069a02fc52e8d4f15fa1c6458043e5912e1ee40198af91ca2269c3e083b30f8e35741c489fb0ac2197c2708739010622fc64782ed179e0c5414b884d10923464451885f10ea2bfc05780d123fe11b42329149196d0e26019889707660df432f873b116903de2c6890880bf03dc02f88970cbe0f9427f83890e762c2449a8afa84b7096c39f8b1a8ae30a5c817817e87cb00cc07bc05f10f22c8444b91351671017e2b8803310f2017c62487c10b8e09940b880f715a1098613083e48ae3017c43c889707661f042b88b0711da25a42e18ae48ae3017c44b87b907661f0427f865f0f8e1ce46ae86f108ca15c440f48b5961e30045804389961e24d4580426d84da07fc6d8838880bf323c44b87af068e197c02f8bce90f321e445a85c31de6004246cc07d02a922d643c86d3007121e6647889707660bb41838879116a236448a89191612197c39c86f3040e0c644878bae922b22d444b91350f8246246de48d9846a1f7c02b830706fa26b488048b59c1621e63ef88970f820c1c1be89e710f244d45654879991e225c1d98ac50cbe1ce4379820711fa0d1c7c84235991e225c1d982ed10f22b5456088b510263b8c52e82351bc629e245ac7c11aba36f243cc8970f720ecc183837d10f22af43ef87c10f8e440407b8d5c90f3225c1d989689067084c0bf873b140220cc578408380aa0144039807500a601c404189af112e197c39d8a408ba3033c7a483188107225c32f80831d1a2892041c8971b7a323c30b860f1462037c0418a4510f2036c50885d11f4e004243cc3b305da0c541a388790a82284243cc349142a03dc51040838c1e28b430b8a3107660bb40648a11010614ec4cd8a288107236417683b30c1e225c32f87390c0a323c60e87b9121221e406a8319040e1ba40418a3490f31ee41768909112e197c516807300e2014445f88b510f2227c0aa828f1d9122d63dc82ed1212285439c89cb1306288448a88250dba28f451c91bb01da22d248ac4310db603b445a8a3882ff1ba40bf48d98c1e002406f47cb88d617042c386050f961bda423c03313d910de21b8f748d7f2044485465588b2236423c457999363b32169c2f5133a0b4c79f42ab88ba3d742c141158c0a00cc1558b3f0caa09946f18ef30d7e2ccc05b8c590de215e408a482986c20052018c031003104560198ae50de6081c55186f10202114403c81150766211c4b38dcd1162421c86292e314d919560198c0285572e143a88915006618a43798e6d205a0aac866882916650c361868dd68a4f149c32a86a498e30f5417a90969883307444b858b0f260372601cad116722cf438c872516562a245ebc30111692f163788d390eb12e1e05b86f296bf305459e4b1785d62e1a515d2630fad2696417884910f6209421a88b291db3d9475a87c7167d232e8c9917d067d211e6748aba8f93008c65b46458432088c037815d23e117be1ad859b067e1a145ce8bd70b5504a622281288adb269458b44758e261cec83a8d08888b02141b58d750f5e174c22282f50f9235f46488c52888b02141b587af0ba635d411543659eca04041bb408584ca021401281d300ce30241b2836b1aea14fc222812f06fe294c6ae8ec3236e25d44b9892f112e0bd479a8a2b1e36367c07f91450b26332c57a437f804a0d9404281d306fd11161b28025010a074c02b837f85ea0dac795822706fe1bc442384ef0eb10d960128475004a111440981d318120d94132449791d62c3a222cc030049074e012844503a611d60808e2700f1074e01281d3088b0dac29f8475056e1bcc378822708d2117c22283d119da01ba23ac2f506d63cac1138a530f5e0dfc3788847092e361c287437f86d614fc234845f07a20dfc03741d3804a0f844878c0306be0f7c4098bc5173611d400a874723e50096636802503a60f7c47643e1856e11d20e9c0251812013c7938b2d18e22c8a012c025159102ae2b68264804b)) (q (ReplayFast.packedGroup 6 0x13473a8239021e2eb40378195032e30f400c85330a26234a105c6530cb6037a0f6c1ed144107f61128c7083db290402f8a150e322f5c51c41e385ca08520e9c0ed08ba251a0c1c2fd1f89017e038807300a601d4028805500be20d438d8a4080bf01d4039807100aa0144029805f136d05fe22e857e82f72004042409f946229348a592330cb616dc514405f813e017c0bd8a4514a6060a04fc17f013e060e0c18a4900be290451882530e4228d437682f5009e418c5148171144a309430b8a2d24661edc555417198721db467e409f80be094c27f8a410e4228d463685cd06e1017e03a807300e2015402880531482017c39089ae80bf017c0b8817b148a027c37981d305420ec43858339078628820b8ca4102e2230c04fca4100be060c524809f0142078c379875f0eda1ce405b8a4d145a1e3c49e88971b2638bc5108a2500f628c20f1c05f0de602dc62f873682e3074c38581711441074e02f8e7282e314b402f81ff02e209ec81c81d30ede1ca44ff86f902c2055c23141d38e12074c1d8815b02ae122400c41d38df21cbc22184e502ce37e20b8c1ff1e5a0a1202fc07500e601c402a805100a6017c0b889ae80bf28845208a1904a625940e981831492027c0508725148a3d143788eed03fa1ce43858dfb0ebe1db43b88009008a1e3c49e889700be38fc50e83ad07f1074e3778a410e4a291412981ed0066011c5bd81e30a9e074a0f1ca2703c507b639887350ede1ab20f1c0111439060e0b88a3505be2884407817f948a05ee3928a4082f327242028cd7241105c63908a4082ab046481840f793da39344f440d7856a0b72068ce33151102ee17a8f20815f0454041cb2100fb00245af40478012300a016cc151641002e0378f69190100263d48cd90b8e174c2dd8009164209940f18b3f14da2c5459c89ad15ee2b9402b88f0801309940f18b3f00120cd455140098f82171c2dd85d315ca0cdc0b8898d15ee29b441c8ad1073a2aec4798dcd020223444b38b071d861784476814b248d001e023817f1672225c3dc800704a600b42c5800a800f034444b87b9076600243e38c8f060e3b2c01c8183000d00b606888970f720ecc00487c70c0a197c39c80af117e323c1768253001618740bc838f0c260e2c7648347069a2b041f581ed14ae2af44f08ac30b8a1b3455f817b04162b12005c8970012197c3dc83b30f8e13840578297005a020c45f82ed105e15c443d890901760fbc4f080f700fa002c1c640bb912e1ee41d987c7015e22fc8fd8c6903da02ea068c05f00122b3205dc5db00fb02bc44b865f052e1ee41d987c709c2020c016884d114620bc43d88bf05da0a5405d815500fa06a42ae4009912e197c3dc83b30f8e138406880af005a05fc04182ed1402002407b8b0101ae2c3c10985610b1615c4484899b2141084e0bf8b0f160228041be8047060e4b3c44b865f0f720ecc3e384e1015e0a5c39c802d010622fc64782ed15be21642e281791d9224dc0f6817b1636082e2e88e4282f70a5c01688bf0f721ba414a89091146151c2a2882c81af05fc0048a0101ee2c043e0837d008e0c1c96788970cbe1ee41d987c709c2181405782970e720344016808305da1a7c7289189109234642a7888d01ae1b8410590b7106646ec07681130bdd035e39c82070de62c6a068c17f00be323c1d982ed166a2804533800901ee0d3406480d1112e197c3dc83b30f8e13840578297005a05fc04188bf191e0bb41a680d7105e213442c817b10f6228c6dc820b052a253c0aa8c170fc1001e1c787b905da020c057802d112e0ecc3e3865f09c215c44848297109a228c34f88bf191e0c542b2885901ee176c0038294830702bc44b865f052e1ee41d987c709c200b40bf8083191e274c1a5838f02f503de05788970cbe0a5c3dc83b30f8e138401680830712315a057cc8f05da0ecc18c802b11fa05fc02f8083117e225c3dc8b351402197c3e3834d09c2060c1098b1b04b620bc4268d1910c2228c057856501aa03da109c17f0766323c47e805f166a0d345338acb05da0c6444b87b9008e1f043e3860506fa0c1c96780cf068e22fc109918903ba0a9c73a42139f461e7c07d821904da42020bfc05f010622fc64788970f720ecc176865f0f8e229c39c84e10e76084c2b084030c2605fc47e8319005620bc4268861114602bc1a6828e82ff100c45f88970766017c02387b9114e1f1c32f84e10106184c016884d114609542ed888f05da0c1c1be890902fe094c39290d68807084c2b088970f720ecc02387c70cbe13844538083191e0c1c2018659005a1634129834b000a0e3c34f88588b1b100c32c88970cbe1cec3dc83b30f8e229c45f87ca8807225c02f865f0e721cec109828f99722c72109c8970106017c3ea89bf008e2b8473d889b10ea1ee42c58b3d08060ecc3e3865f117e323c176800904260c642b280d50b1a2424147838a8fab100c44b80470cbe1cec3dc88a707661f1c45f86590faa2b9400487cb842605e4764825503da23e444f4213805a225c32f873b0f720ecc3e384e1114e020c45f82ed105e21342b8887b111e228c484821304aa02ec3e547d58cb200b444b865f0e761ee41d987c709c2229c04188bf191e0bb42c58e7b109a21d444d888f04aa163418a834b0426002c3e5c1ed22b9163644b87b90b160ecc3e3865f117e) (ReplayFast.packedGroup 6 0x1d843798011011e081c97190c502b118361308ac11026203c404843e894f34e437884ab094e33fc3ac44a78de212ac25387470c19009601285c708d616dc25586c11df11ba64b28d24856f0adc5b646cd85fa216a288cfeb0a220092130cde30d9a2bfc1308afd1bc629e438d8b0084c3372413080168d9b2fa404246b9991a0c12355c2f710b91aa604a80910d290b9e59788050fb61f6472d874d03261004214842b14760d6c17346879b92005c1fd92b70a3214741f9465f832e0f741934659920e23fa326c13d0ee60a2a0b6c2ff02d916de23583131c2110562db84b2827b44ec20a412b88d631e409583130b0e321409e45d18bb21a62288ce831d7214442e8804e83d707ac07d461d8a9a326230dc79f100a10045fc8f970b3e380a309c40b1f4a209a045c08b0b010ca6079832919b603ea308c76f0e6d17be3e7916716ed06060c08af08bb70f5436f45838b0e160c6ea92b501f517463f685108b9724a46d18a828b6f238c1b8413d827a013a0b8c17100f62b3a208ce5d21310a2e208828a8b3319ac07d4597a1521bda191c3230ded16362e485868ae3047c59745658ebe21dc874455d812a0d6c5ce8c628a930bf400c84090d9d151e13d91c48a8b2ffc3e145418a9e119451345339912059c300452996222bcc842865300662c0a104c21f0411022648f80888a2710fc04245038c82375461087510fb1140619a82a689cb3f44213405180a2152201dc03b00a22692270c03b0a5102c601d80510161135e01d805110e507ce01d805103e5134601d8051106112c60288e7a88c70144343442380763c220a6c03b00a20532210c051007618421dec0510779100e01d80510ed50fe601d80511db90e76028861a871f00ec0288502871b014401d8f2e871700ec2684389807614021c0c03b10410de601d882486e300ec0288b68866f00ec0288844866b014401d885085bb0144417406180a20182162c05110910ad60288b7e854f014468c42a380763aca070cac301c22afa14bcf0b09ce1f2214ac5cf1e7905b61a0816d067908ce7b48232851f1cdc28c8e30850b0d9c13240a18142108a136c9dd0b4d09ae1628a3283ef1e8c0b981f6811300ec399817d011108b6580860f15bd08ae4278a7684173ce453a41f18f6a1e020f6c64d125901fe17d87ea807b01fc609403b8076275401e89f917ae278201dc03b12a501de2428cad0eee1c3475f87d2807f1004442403b80ee27c401f889903da00ec4f440778b9a0e0201fc9e11c16278447989f1007e00cc3c2880913da27645f489e505b61ec44e8403f93e22784506803f13b20dac61f8c790416279201fc9f113c207c4602805113ca23cc0f689e90a760374506865b1236258403b897d007e28241b2861716c634340c289bd0f8e1a9c26b86b8841707b44f4865b007e158c497897513c2246c4078a011412185c6868dbf0f0e26f20f8cbe90b8e33c201dc03b007e165c5be865b108e28320f6c03d07be27e20aec67b0b7103de1b087ac80cb16bc6a6403d940201940ae803d1fd627a201ec03d141a03dc0f6880913c107b607b8de302bb275438d8a0082af089400986f881ef281438c8a00807b00fc01e89ed0a8600ec3328599125e25d42c480f70ec2280201eca01007a019638c8a04807b1bec02b854f007a170c3128a010e263e7c4fa403d806628344f8865b02ae240c497893312ea280401e803f0ec201943824157806628344f8865b007600fc2cb40bd86b21e7c11580bd1e35051e644815d0199037e17a824720560d5450b40a193ee1efc582409f9db22a5204ec6f1169101d6141827b02c2055c25e806e80e707546b488c680e31084134826b048208b202fc82b1a1101563b6887680a701b419c404b85fa2dba014c0510052208c025405180a6014402a807100e601d40f68a45013e20d402f8a2d00ae02744eb826c813b027c02f81f11492037c14a8a2900e201cc029807500a2015441a8a310416452c48d8c171b7e1d84520405f828e07c45248295145207b4522805f142a027405085d70f6e0a14518820b0c161aa448f891d1b9a225c3698a250f8e0b6c09a83ad19d62862142c1ed148a17340f68a4500be3bcc50a414783da291402f8a1514220de40a385411461051e14a8a2903da291404f8a11050a015c5168147149a199451281f11492017c50a80a1198a247c6e6892f0ba601345b18a130ac5051e5088285144a07b4522809f00ae28b402f8a1506f20a5451480a109fe28c41058cc5123e0a8c49785d3183620240a3428583da291402f85cb142907c60f68a451442203c0f8414791f6051a136c9af0e26290204fc26d00be28541428a490f6a0a54514809f14320a5c518828f07d640aa14bc1ed148a017c50a809f10aa286204fc05f142a07b45228ef30b9a07b4522805f142a3bcc14a8a2904da0a1452487b50fbe28c404f828f123a0fac43c90c314390a5602f8a1503da3fac522428f813a02841058ca90f150a161428295051e289214ac1ed18f22912147c05f142a07b45228285096228c404e80a1051e28a4105853b0d56247c4978bde851f07b46ba8a44850b017c50a81ed06c62912136ca4d04da017c43b8a1484db01d4039807100aa0144029876d136d09961128325174e0bea12dc007185909560ad806e842b0cf44148344842707741ad85cf17d6))))) (q (q (q (ReplayFast.packedGroup 6 0x46dc3f180ad1dae08ec3e38919075a01e47b382fd0f4238941af8b9b0513031c22386f08477158402b89671b9a23ac3b08c091e49085e2b08057025e023c00487c106ca185c4a2898506fe085c3f187330476259c4b08dcd125e31dc47582db171a3e54268423b8ebe185c68487c712321ce41d680791ece1cc417e8e2506be2e6c0c18281074a374412842178ac2015c00487c106ca185c4ba89731b9a225c475847509c1067e004838d026a158402b8397008206bc3e083650c2e0fac856897512e6373444b88eb08ea067c4a284e11309067e00487c10ac20d941c6813507d642b40bac561071a04d402b812f035e1f041b286171f1904d62b083a1010a04d41f58561035e185c004838d072e0e843e0836518460fd4565805f12c2305c3c58abe826b15840d7861700120e3402083a10f820d9411d8085042e023c0978acb00be259c4b0896b1b9a305c4688921026a17843538527157e05d40cf8c0b0e660e2a11dc7c10ac200241c6839707420d7c14f824d049e0d94042890f042e08ec04780ff076e010c23f87090ebe041c57882890e762baa1dbc0a7119a1d7c5ff810705110a7e0048b91053d0e863e08363048e1eac40b8d27060233ea1cbc39701be15843e08128872f1f042b0812906b213ac1c68041035e185c4c28457227a2e940d787c1130a158402b812f011e010400483650c2e42b46df83eb18a603fc04c81f316310e363e0838c86ff047c6cd85448163036c058426fa196259a0dfc265169e11a41e841af835e1584137808508ae1f045878de3037e205a160c03307c109be7748ac2837f2f5c16041af872e2c3c584873b04de15841bf81af074233bc2e98a5f037e2a543ce8d0e837f2c3c584873b0ac20dfc0d783a10b76174c13787c105ea316c1ac81bf0f86259c6e686eb019e16944cc82372056105c6e543a1961e2c243908ef314f50e362dd8b8e86ff1f0401980090ac2085a1baca7d10120d7c87281831736148451f42c185823ba458a42c194be2c2c2b08057011e183c3e087df1db60214160837519de01044b885f7152a0eb414243758b1233bc5a2436b9c4a413217dc3b70719085e08082fb0252308a0b8cb3702e22c7c10b8713135a2ca20f9c8ff125e30744ba8d4b0ad211540f942fb935a015a152c87d1ac21acc6bd4217966e2e7c0b8c1710b76085c2a68e10842f085c0b88d7506c602120b8c2a5042e0bec7f6836b0b8e11ac21f8bad02e22f121b5c2fb06c6085c1bf82a485f7085c1528fd705f30d7c5eb8c7901090a9610b8b3f15ea30245358acf06be382c63c8ccd1626423c02b8ae306ca1f8c152897512f2302c490865c8583382c5a28512854b18146ae812b8b8e04aa134c1f904a109862058df0829f053c21442179dd22b3a0b4c091081e1b3a0a1c5571925043617c8f588083050c070865105823b0c00480410a9e09a405b8b87021a05a485487a100f212fc17d86450009010632880e105823b0c1cf804117ae0212020c0e10ca20b040048ec30202085c1cf87c104c20a7c87a8040842f194407082c11d8604043e0836b054a0bec612821707a60f4425f83751a92024c8b58b9686eb194407082c11d861f0415282fb184a085c1e884bf073e16443d0836b0202231473c90a90e6a10cc6f38fda854b040413088b712de02dc52786f084d31f7c761854f0f420bd483f82690da60a7e615807884d31f7c761865102023fd42a7827b04d24234389908a84d3289c263861107c6474a10bc0e10f8219440a1803302020dac13082fb064a164410b844484c32e644b7418183022c3a12fc18b13b906262d2840b104e062462942459b3e45120a1cb0d15de04c632d8653001200cc047410d8202153c1d087a080e3242c2a685b30bde453435f8c7500e2420c1e28dd50c8218bc130827b02620c14073810d0746107420c8142826316cc2a6845d08fa0914489925d0ba204c42514245890e387a0f1c0f104bd01ce6b084850d12369a038cc7500e62d9c1b981090b9201c2039d14d0d7e31d43a289c90de211b42328c21128232dc351829f1ba901c602686bf121631d45a4824500e209a42558e4b0952119c241801900e6075412081e31fee39d2134c2690922120c257850f106d09a65a190510a2a18447f7870e84cf19046ea862f1f9a3f0c45642618c82375431782790f91097e1b9825e829301341b081450032090c133806f08ce12ac276857e81d3043c0744145809a0d84130806f02921174133823f23fa0512133c267054a09a2130c4670a5e12aa0acc2fd01f2199c42d874d049a0a0c6d2408f82b229e40478afb0e422c0211dc009173611146114159935a2bf40478f6115f5023e370826115822024407881300123d945828b0115f2183456a8d5d011e05641ba823b1526243c6ba8a5d15ce3b0c68784e10fc608d660e891d19c505661308ac110121834042408f9582023c1b58d7504c22b0440788130c1a3574582880900123b0c2228285044a0eb41e885f71d0a047a047c07904c22b0440788130c1a357456a8af9160a20247b28009152636f411a896712c223fc4b98dcd011e2b9c761812f1a1e02643998c77171a2e8c231408f82b2212c0478afe82b3098456088090b2a0022047c2611582203c5828079102618346ae8a931b7a259c4588809001208d44b982ed07662b545808afd015a) (q (ReplayFast.packedGroup 6 0x20146e144b199360a0c7df42678c86099a255c18b0dfd06f6290913b0d3105a60de8168894f10044028a1f038206c2251c27b19450a7e14f85b882ff17141ab832881d703ec0bf80ea89330a0463d449186ae3194973896c891b0bf44fe825f84be0eaa23ac2b70e8a384a047c08f158111161ae82fd1195023e580808f16061c9438c844514f1095616b81c30a42006203ac28104f601d400c84b9193e095222ac4ef09c50fde1fb8cc883c70fd40f14367a5ce40e20dfc367037d0ab6408899117a6176c156875a83c722546ee89dd16e5052607d8c4d011505166958335096103a62e481e301d201340a481450aa215348288bd7091d03a60ea80e8888b2f5c57e44418d06206a21fc3a307560f3c4ee441d85fa0b4416a85530746097c1a2441984be0e8a206c8030462103406287f90ef21a0a1bcc6dd06f10f86595803315f90ede57d803316410e5e3d2894f0f6a31dc26f8500827f0dcc071813e86070c0c922429b993616aa01ec229007a0c043d0422988d608a417a82ff1e8908a63d0803d8f3e0edc1a3829b190a11ac69c86f5072e08a438684711bf625942a6854f01f6081c65c87390832013c20e85c70b820dec5ce8345023641dc048803d0e8a186c772403d81420f8459d8af5160a00f458943e187c23b0454f8037156d10762358d390b06161c7b484a688331e7c1db829b190a11ac69c86f5072e08a4385875f1bf6259465c8d650b920d742c185870c0a3da475080630eda27f486a8d53180645fc2fb429b990a11ac69c86f5072e08a43858dfb0f3e32e414d80f102660ec4145849885371e7c65c8c8508d634e437a839704521c2c2b983b70aee033c38684711bf625942a680fb0a72013c34e8987095606541d488f7053630d436f837a85370d1c39c8d5f0eda106441d829b00f22f245464419868e0dec86b8b9d22220d14207c0ff11390f863d2896312a20eb444b83a312b90ede21e846b1a721bd4123824d135208a21d0c4851936046408b845f1486113a1cbc46b01f6087c37a438d8e6a1cc489d851b13fd03ae07d857f0b02119c075806e811703ec045438b92b22484137845309ad022663f826f01110e263da891f12ce25d40be86a50f861f1c1c484db077906c60d88bf886ff359c569436583ba0d5c1df83f505390b061c380f10b050ade7e686a31222272214fc0f7193509be4ac8921129e305c330423784462f8a02fc3070f8213fc004805f0b863e04779801100f208dc15b8ac8804b170c77984ff18f22fa47f68024848b0a0c712864f0f9108de2a092be842f01048a0405f808244b427f804115b2173410b40418ac2010427f85cd00be085e779808480bf010427f805f00f2002410b80111f26010210bc0410ac21f0427f85cd042e3bcc493405f8082382c02085cd1de6010427f87c10ac208dc2e6821715960bf402084ff00121584080808f0c1e14f43e0836500be258460b88d113c619945d88e4d06fe17742f083eb0ebe12b40a5872f074a2e046c7423787be01044498f80842f306c09442118d4a2afc2928d470ac506a62b18ba3088208ea09ac96702fa229c92c40b98a3a1c22020cc09017204d402081a9035f41045ee41a9826a02e402081af03521ffa0d7c7770ef2410c14580191c063afc64d8be5174216aa0d4c28b034f43742468c9b20ca16aa0c4c76d0f4238b486e8c9a808302e409a8033011e1edc0d786171dd201044b487c3075a1ce40d389cf1a6206240e58ac90eda1cc20d3c1af0c2e04d477480410066023c3db87c30e7225a41d68acb071643bc12e8363072a3c3c5624041826a3ba40d7861712d624840208abf0d4a149409a8967017200cc047853d1b9a159c228892f0ac611c411b8f7e817304d40d786170352010414f8ee90172069c4b3896b12421a9c55f8acb1816298453141a7817204d47748033011e1edc0d78617251502e605c82c10f4e0a7c0d481350066023c2b081a705ea348c1088969075a0c9c6f58f1b1e6a0912108c6e1026a06a477480410066023c0d789671b9a2b2c1088216834f02e416087a7026a06a414f8ee90066023c29e81af0c2e0e2c4b3826f1b9a069a1c5c03312d243bc1d682fd08163ac441342c1826a06a414f85611dd200cc3e087ab068e0d641b1838b0582411c205902284df1584137438b826a3ba47c040bd817a326214fc5d30171085e3db853d0c2e25a44b3896112d6373446889210ace177429384dd086a238205cc0b903520eb409a8fa9008200cc04787b70a7a06bc30b821111e623442f0814b104e311c8bf4211875a04d4019808f0a7a06bc30b821105b6334a108c56919d62a3205cc13503520104019808f0f6e14f40d7861712d2259c4b0896b1b9a24bc46889210bc2085c14f888901720e2c623821087171b8402081350066023c0d782db05de1e6462e8b6305e21374211429f842e1b8409a81a90066023c4b4896b124206bc020861712ce24bc6e68c4704220b6c3cc823b8ac6317447a8cc4842308445484217826a3ea47c041a9826a16ec7d48f81026a35d4774835906c60b0456441a78ace069c6034175982e23443f381750fc5067e32b8c1711a21f9c39980030bc206a426b41758e6617742f081a90a0a135a09ac1af071a01041cb8135033e085c0ba81af071a01041cb8135033e085c2b08057025e00243e083650c2e) (ReplayFast.packedGroup 6 0x5860b8815980822af2098c0ab0f9a245c55e86ed004a2b140988efb009e1eac40084b6826305640478589122e04bc3d181311f321582098c12b0c0e04c42c481f302c241742c741598dda0d643ae8c9882572b0c055cebd00822af47a685c30f5e0d6427f80250155047e0fd8d6a820f171c2db41018a42145436540f984f60e8c1d38305222e2dec224826c811b153c1fb8f01098a3ef43018255251900962be802480bf01a40c58162808b3b3c55f4025808a1b3402f8025081613fc02282fd04ce023471282831795017e012840b06ea0bf402f808d01f2098471291a50506439c0c5907718a6363c12240f98d9a0112056c1ff04be38d2046c02506ea2b2202fc40b09fe01144008863221e14942658d830eee406c6998e032009009602282fd10b600940b8804505fa099c02f87a10a9a00f4095405f808a00940b8808d1a42056402f8ee51bf6101c296848d22a1023602f8045011a3a0c1b18d6502d9023602f802502e2023408080ac811b011417e826701f21f74046874d045e0c0a080c2fd079e0e4c4ee8344818b22ec8db40ad80be00940b880f9011a3b84053ced5060502362bb804480bf093411f805f00f7172c2b68b1a80bf009402282fd02e21e842a6824d04ce04aa025c975125e2df455f4025808a256c02287c1004a205c5f44025808a01ec0258025158a00f4022402580be011403d802480bf011403d805f0096170c6238a968097011403d85c3011e2b2c4a18ef30096023402782a4809701142e18ef30e7601ec00482fd157e19946cb80fb049a012c54689df1afa2d6c1d7404b849a1b8402283071592199c7538302808b040405381070ade012c0b88041008a2af41af8183018a00d40569140818b040405381070ade012c0b88041157a0d7c5cd80c523fa0bf43d0844b1bce40c438440c5809605c40208abd06be2e6c1fa8101020e15bc0628009138a04bc04787b7008a0bf41be801520720eac1d687a1018e09ac6cf81b3085a204c6ae817512c21f1a083c04b02e2010465f8abc818b012c0b8804106ea2af2053c04b02e2010456e404b8f823af40538b0d014e2b7402580a7020e1f0475e811f00ce03e40228101011e181c0b480c500123b0c3f18b2315de1c4c2708085152d05a6053804b0f823af408082fd02ee06ec400840b0fee443c0b4901a8377164400441778202239a083c3c91595029e080804b0f823af41e48045011e05dc05381071812072443180091d862b2c02781bb042206f456d42119ece05820e4c04501f21f0475e8101025e023c1f5840b00123b0c3dd87e712ea37341cd82890e3607220b0c583157d041e0228101009615bc053816104a205dc17e8c09009e041c3d084091bea006428a84a9094a111c06385371e361e9c5154161880e1072083c2fd068a040420e80451812013c053804b05fa00548d283a504223f343d080c70b3e111c22d831322761e9c87240a78202012c3e08ebd0792023c17e87a10abe0a5c17480090d261eec60480a70ebe041c1e487c11d7a0bf43d081010096157c14b82e90d263024053876f008a013c19f83450e0e41443d38a2b051e3f3427684f11efd029e17e84d90e12029c23f8161018e0e940e283cf03cd0ba63b68b40852f102420388cc851f398c61d4289892e2b7a108c04502020bf421f8b91050209420f2cb0b23362b6a0deca750e2e2b620bbc0f9008a04044a4404b81f20114080804b129205dc65880c482ef0f24288804b808a0f7c30c85bb07be1f0475e80f9008a04040258d970962326c1418fa11faa0a5c20e85250f05012e3a68b95045e365c64d855705060c0c7128fd5072a0cec24085a9037a0a3a022c3631aea126c3e08ebd1f06012c080852504220bf40f280450f42239c3388288808b126c22b81e5002a03fc3e08ebd1f06012c080852504223bcc29183c901f2347c1b1808f05fa0e441f58f9d1cb20e9417481771f9a2e5424e849f079a3bfc02284bd00850e4600487bb215a25344ba897915e22ba457689210b29079624d84570f823af47c1804b0a4a040476182111de6023c291853d00121eec1e480f91a3e0d8c17e833f07d61024856897b03ca25d44b98dcd120e0e6c1c883cd16ee2e5429785690bc2033c0a5819a8a5f023c303909f1bb50f363ee83cd1f9a35540bb852f0972127477f43918f8219c41c886f08a4b200451580c48a47126c1e48abc893705c4020886d1579084604780090f761f041e48ebd0c923bcc7f588e71d861a4c09791b719a22b744bc892112e6241c4ba892f1b9a347c04787bb0c0e17842ee85670d4a052c25684510a4a1524108849b0a45165600486070cae0d8c22b8d750d4e2afc6058a608b2301040b8811f07920bf475e808f0f7630241ef8ec30b220d8c7fe810781fe041c55f45918082047c75e804f161a2bbc2c1c6071c9a25d44bc8dcd125e24846a58451042115de5968b230e361b4c54040c5900203120acc04b02b115ce03c8ab68ac72a341958abc8ac3002459e40eb9baa03aa2a9c6ad0de1146e39a87310a3627f22a0c35705ea0c443c490108287050c8b7451d85ee0d5c2058789104e277419f451389020062287c3fb1c5914167758bdc8a0720147758caf13d514061238e7d173a3e1435080ed023240c481d44ef900a140c271c80517ed13760cb8b8289b70d4c17a833c89a3))) (q (q (ReplayFast.packedGroup 6 0x2bc1688bab020e3ddc3544107808a00cc4ee818d22de052c17e840b015e0b345f6834705a236cc5d586511662023c3ef801d0d6a19f47a19067131a019c3d28951120e178411680cd8e4a156205bc4470ded02be367828700d22772022c40b05fa00cc055827d008902ae83b80788143209c973810c808b0114341929d1591011600482fd0066102c0568bed068e011487280a10226206c0f180671a2e00cc3a040a185fa00cc20580ad17da0d1c03387a5129e226457780ff0066023c5be8b0c808b002417e8033081602b45f6834701fe19440e08bdd02360d745668033011e1e944a78899008901e61d184ab0755007600e881d0066422200ec009003a023c7b287b7167601e43b68b290e3216fa03cc009003a023c3db8b3b00f23f8a046c73100ea1cba03cc01d01423d945d5801d00f21cbc28c855280f3002400e808f0f6e2cec03c86710d1a16fa03ec009002e110471640798012007404787b7163e2cec2838009003a023c3db8b3b10ee152a00ec03306ee007403e830502ce0a0c03c8737124a31ea03cc03306ee00742df80ab0bae01f418281670f6a02bc03c871f011902be0b2815f022a02ba055c01d00660ddc03e8167060a05940af80ab016e02be0d68f0b0bf202ba05bc0331fc60232057d22713b601bc00c8cf71d59023600485610f6a2cea03ec03306ee00742eb808d00f201f4004803306ee007404687b51c2d01e658f87b5076d0076019801d020e1ed42b0855b098e0334300401d80660ddc18280b700f23b846448a2f003a00cc1bb830500f23b846448a2f0f6a02ba03cc0790f6a00cc0234079959e02dc01983771fa212fc5df8078816f00cc1bb8305016e13143968727075642ac67c40cd822a00b205bc03306ee02dc30185ff19120a0c39a80631dc102de0198377060a02dc2908b75191214cc302910b1f7a09541d582810d0a34cc06681290f6a011a05bc27b07520abc39a40ab80660ddc055810702cd02ae00485f300660ddc59d82830e6a02dc7f1401d820e00cc1bb801d02ce17cc5df401d80660ddc0838305015606640cb86311dc2051c00e8ace815700cc1bb80ab05062e22083c00900660ddc083808d1c2d041e01180ab80f22b3a046c16502be156c26381ad228e098c0378853003102160048e1680f300cc1bb8079010a023400e408599123c0430083f7097e131c1829230803b2b8c0198377003a0fd4004803306ee0c143ca8b3b16e60e9455083ad019247f4535401d80660ddc26388b7026207041fb813d003901e60198377015602340428078811b3ef4046862d0a8d021600480cf0c0a00cc1bb879316762b8c09785691aee24ec60e83f712a22dcc0834079991200cc1bb808500660ddc17e8078827b0a0413184f5238901e60198377015604c41fb88b700f20eac140868480f300240558c8915ea2b8c01983770f262cec06684c7116e194409883f7074a2dcc3a18079089e24142388959020e12ea098c8b70cea271c05b88c4825f00cc094c00915c62cec57a80cf1a8230744a883770f2635dc083923b159d041e004837716762a847948acf017e21bc66a40ab991200cc1bb8601097e131c1828a2f1fa22b3a042c305019901e664486510bd6163c23889890d720332033c009165d015e2e485b68097091c180843c8083053c21640258a0a140a004c0091dd2012a004c0ab00ce012c004802500f20d7c17c8c051aea015c0428171011e01045698adb15be3e544b984eb000e2a3a033c0ab00ce012c602810680cf012c1af866300ce037c094406780960d7c3318171008204c456b812f15a60024033802500f22a3c0028007048e0c044b98cb519f504c6705804a825f16ec0258bf107be041e10b81708157171c3b3804a80f7001c4b98dbe80cf009403c87a30f7e1ef4083404b80ce02ac0128079009616ec779800500f601040b88a65009504ae50187f4820f023c019856080f7012c03d810707be2b6a083c07b158e06d4025407b80962af42d88ef300ce01ec37d8107004a05c409580ab214e00cc047860b1aca2b1438991c6820f012c2d880ab1de63024464407b80963a0c2d8813c8097302403d80ab004a01e40988057011e1efc097810705da04ac3d1815900123b0c55e917b158e181c4ba804b114a319c36a82a3157d056603d813102b2378c400816082b3009403c8057011e1efc0338159158e2b1436a820e82b3056402081711002015c05589b5159105662b58aca827b36ac09e413180f605640b8813110020024012807900ce26b4608413180f6378c01280790f46019c0ac8171182215841748ac8820f019c546407b8da635940278131020e01ea098c131027b009403c80ab00ce0012098c067004a01e46048be9045243cc400817115962b144f78a8c817b00cc047406780ce02f41ac8c5b18f205ec0b040bd80ce0dbc7558d4304ca089472b816080cf04c405e8b23026205a409e807b06b201040b8808f025602f40338131015600946f18d7510023b0c00484f912ea25e44908595159505a609880ab122e0e7a09ec91715ba02f617a8359004a01e4098891700ae023c3df86ed025602ac0b092e502d202f46f1880100123b0c27c804b01fe309c62982430f2204f43d0843304420ce41c6874b1a021cda05ec057206e02f20b4c0250809058e2bd90e682634b9455f89170262) (ReplayFast.packedGroup 6 0x36cc205808d18ca06ca029c76d0e62106c17a80bd171606cc3d08189089a073414580a5075e014c89041cd8eda1cc420d82f50a32407c25c8d351e0e486c0e68069207d06ce09e81b316ca2f7477740178e721db4398841b05ea00fc00b90690d0601f400c8bab0a2e34d478381cb0e220a841998324812f2a74108809700aa2a6a18bc6510159025e18b812e802f1db44019053012e005a082c4fd0a8611e446d88df11c621ac0828f3b1e32177a1cec4851a7615e20bec03d151d02b6307853d112e241c50d409f815a027c54e40ad8c762a6a04fc409152a264c05e8a91013e150c2028951129e256463f83e7112e241c44c8921003a2a8405685dd182605f471787c70a4e10ec26a83bd0966341c1ce4405825e10143928211068e10360258a6e881301dc10843e7900a04bc2008a9b002e0f9a202c7a5025d0b86126843c853f2f5414f403b8ca600ea06bc0d705c10b1e1a982c6815f1e6c05741f18cb607c214ec3f505390b4628c82d0811b3e8404643fd8816103213ec67b04f9099e402826687d301a48a343df8bae192a1e6c5d70c8d007e2eb801e8793175c37f416b8bae05aa1dac5d70abd0ebe2eb84c88753175c266408f8c02023a1d3c5fd011d059e0b3808e873f1304047439b8c5a023a1ccc631011d0e4e31a808e872317cc047415f82be023a0b2c165011d0dfe2fa808e86f717c404743778c5e023a1bac633011d0dbe33c808e86c719d4047435f8ce6023a1acc62b011d0cee314808e863b189c04743138c4a023a17fc4c5011d0bee263808e85f312fc04742e99912023a173c555011d0b5e2a7808e84771f0400e87c68077181c11d402b805600ea163c2f5058d02be3ca80ae853b0d7414e42d38f6e2de2168c5cf0bd90b261da82fa836310040d8407380e63d2a15fc2fd0c250af616b864c8557154415542bb8f6e32ca157c35d21690aa64c78572854b0a2c7da400b8b82002a019c0330a3906260d78188852f00f42db429586ae0b4a148c295094109fe13f8114851f34dc2b9402f805e108a144c3fd1aad033617f80cc850f2e74222427d8a9a1e5a136c353172d099e1ea82c884cb018c154425f8b920afa12ac5b50d15091616a90c68487200c34042378b8218da032c54d00c901d6141807482431904090422b845604ea117c7491a7d08b64018c448453239409842219bfa04ba10bc25702e1026e04d8170842b2d2c0984211969a04ba05fc0bf02e9083e7658347151a0d3452b8b5104e22b1a0fdc5fb011d07ce2ff808e83c71ef43f341c982260a420e1cb3718de051a004c0090a51070600482e6837b002434340518012014204ec009013906ee0048bba82e700240b941b580123a620d9c00924f906b60048b468357002488641998012435a0cbc0092105028e00480a283170024653417b801233d20bbc00906f505d60048a8482e300245884169801226fa0b0c00915990566004881882a700242ea415180122cd20a7c0091029051e0048b3a827b002440d413b80122bca098c00915c104be0048a9e82530024534411580122c9a083c009163904060048b48819b046466f40af8bba17940d58152815b2a843058a9481571c545634097806637240e18683012e0b3c2f483e3089238c2045c6832539017e20582fd0066017c048808b068a04ec16683a3020e0eaa045c05f012a102c019848d04fa41340048b2f008a017c0198095081612341688bab0d52424c04586b50d6219441668bed068e03fc17e801d01560d5c5e38613075a02ba055c05f015601140198095081612341688bab0d52424c045880b0d6a1ac432882cd17da0d1c07f82fd003a02b483383a5057a0eb42c080af95ba258c0408af4815b011439140ab808a00cc04a840b091a0b445d582cd17da167c1b080788117024404a840b05fa00cc6d98fb505a2123202fc06705fa00cc205805f011602b45f680ab074a0eb41a387a1015e011400e81010a9502ae17e80330816017c04580ad01561e8405781fb008a06e47fd8fc90c3102be01980cd104e02bc4ee40cd88163e741a38045075a019c84980cc82032ffc4b140cd803a43c2057c00908163e741b0859f21ca2eac17e8033015a33ec05581fb0372085490a818d1ff61674080881a81171b3c057841880bf102c17e8033068a022c123823f0d9e1fbc628805f02d5022e022807980122d9a022c40b05fa01141a280791c6a0e5441382cd1caa047c3d086f7088e032a03cc2fd081601141a2807903fe0b341cc86ce80f30bf42058045067e0d1406682af0eb213cc03c8e03048e022c37a407980660bf420583ab0fde01e4083c18b02d63142066c2fd08160eac0c583ad008a0cfc1a38b31003a03341aa89c107d208dc01980670f4a254444b8c6b0f8d033617e840b0756011419f8033020e1fbc03c80cc820f0bf42058045067e380c066c6f301170c74374404588160bf4019804504be0e8a022c00905fa00cc2058045015e0b446d982cd020e0e946f783ad17da0d1c5d5865104e603fc59887df003a206c35886b50cfa022c80e8361057a2cbc2cf8151131a1e944a8894f112e22643e3859306fd022e00483470066022c8fe8f43165e00743d28951112e1f1c06682ba811700241a3809101fe00cc047801d1b3e0dec0458b2f0f4a25444a7889711321f1c767837e820f00cc17e840b008a)) (q (ReplayFast.packedGroup 6 0x3c740bb408380ce365c2a6801b0126083c3d2894f113219a400680bd01f62c345be80ff0f3e020c05e840b068a07fc71a83ab079e1fbc1e44083841e1e944a78899017a304c2388b7d01fe3394126862280931db4130402d89860f92006cad10126006c016816105ae1eec6a980fb0f3e083c334800d0f4a00144a78c1711321f9c76783eb047e2ff2016c161005a024c00d8049010602d45468ac5154a0014055897518fe36e438a809081571eec3f1875f195a02aa05ac6510cae3584706408381060122048ca5717522b1a041c37700b6117440f40498126006c107802d0f4a25444a78c17113201243dd8a8d02c608cc5628ac305862a9455f82ed07de304c2a1850b12120cdc36a88dd194101265648ac501561e8407682fb07c900b6041801b005a024c00d837d1b2e354c033800d85ae1eec07d81e90a72083c33487a512a2253c4838c17113231dc39987e70fc62e347238ecf06e20cdc006897f0702237405a84790e062422006c00d08760fe2016c1590995006e049863900363dac1fe8f7d136208c46f6806f0eae06545b8401b8c72006c2a6846f0b5a19fc2bf804916b20574221801901da039c1248133059e00b4078821d040900b600d8049022600b2024c01b0c7216b42a68f9f003611bc2d6854d0cfe024c31c857f139a074c22e8019005a012408b8069020212145e890711a7900b65f78100803718e404985c103a6077c07d801b08d6161c95a802d04be0b04958806f0aea14d40fc869702660b447ea402d8b82006c511804f052d006e0b081df01f618e408d809103be19a404980fb05ae031c3d2894f182e226400d802c8123077c04880fb0c72046a0b6c36104e1046e2e0810103a601e41b082e08123077c33480fb05ae18e42e081d3012600b406387a5129e305c3dd86651176024408040c7868e05b47654091804609340638177064a0244203811a83bf18e42e081d30f41006e00d81df1c8e19943af84711a7a13e20efce4d157d03d60ef8bb11ae103ce7df83ae812703d4188864101e6024a0f5cac502931c7c565409381ea024c18886410646048603c8ccf0201024e04984951591024e17a80f5062219041ee83db0242119c2e0800b012605242c38db50e960c7c063824d03fe0e320efcb3917622bc2049c3110c820f741ed84670b82002c29a814905ae0a3401187d109ee0ea428c809303be08da07ac0f505ea07ac3d040f59592493c35180f5092d127e1d78736893b34d4308449785ea125a24dcc29046739343f1865715d106261cf823282c730345d88ae8803f0bd40c48163003d125e193835500f112560ac849486470c441e589010e9e11b41918584811f0be404740f381e6119c2c6416d847e05b2246c79f047e33ea232cd6120da1de441f445b8b5e288a1f2c45d17690f0616b8d9686070bfc0fd411183aa044209ac8f3183a373444c891d02690b9613d911707ee0e448e24241828e04bc2b983b3017a019c60083e502e1086610c824106050ac617283c104f60ac222bc1dd088e0fdc22b83c12505115e0ee839304c60be47e880e300dd098e1318f0b00320ba41b781fa888f0bfc1f48f0b088d10ce3b78432889b1cbc17c806e8897134403340e382be3b840cd82e901c60bec0474111822216f44634449870e0f640e0444787260ba41b1c2ff04670d8c0fd40f19bd203c4119444587820f0c6f44441929e305c32b860b011110fe17c81fa887b0f6411e443385fe1cba211c15f011d0ca601e8347069e298c2e48328883b1c6c38c817488330c4c16b895e86970c1c1a580be88270d3436844058422101413f4409881200f45914409a226019a202c34d0d91015e01e804d00ad046e08d8e0287a316d41e8429b9c060a6a1f3d193254e0cfa1e8cde51936169c70e8116877b059c1d343a584d21bda1c9c31d06b201ba1c4c16506de0e943cf83a6869319441d34245900a3634200812b048a417a1a0c4690621029609e80a4827f117c11e81d9027d0c961238ca480ff11a422f83d100fe10420f3c39303cd071666083cb064e0c9497381c48667195c1c442a185ae261c2c284651a42059a13cc8f30cae310a0fac79b0f2a195c48687e283cf0dd403741cd82d60f2407241c59f823f8408f41b38fb21f5c1ba8c20834f0d2409441a583f6447404741638122025417a87751f6e1e8200fc61d0462370c5ee8d8d05ea02f40d2877321ce1fc45f28d1b02320cfc1aa826904a2124401181ff0e6a0ebc03581e7003e058a0d2cbdd05ea1ffc5d5828b19323efc64d872f039609e425c806f220a486a009c01305161ddc209413d85161ddc0d781a6802f200c6194013812e004c81580788027005c04b87390026201417a80a51932240405e83b50a721bc42348451088e486c18880c30c0a0c9c1a381610f4a254460e85670ac502e652f8b7d14b5004e00986f0802f025c17a8017017230cc3fc87f7205602943bb901b193234cc68d91211c06013c38380fb02a6414205cc28b0eee02e46574017802e1fc420940c782da031c1a04017812e0bd400b80a5835e07d43ff8d99034a006200bc097002e0294126824f193206cc341813d16ca031c5e18d32836702941268c9920561ffc3bb870713fe1b9c68d8447009e010c0658b65038a04f436286c70951029626d8ac8802f025c3b684d90e72106c3b6801700a6) (ReplayFast.packedGroup 6 0x5720e9c6051861071645e8b2c83730b9417f83e8835f014c52f8a9515ae2ab406d853d1ea2065a0d0c7bb046505e621e86a282bb050403c415b801a140408040f9973a232a066cc9b01f203346c04157801a0fd4432411190de01e207bc11301ee04442cd851282871c1c14d40f781ee16f464d8b5880eb00341e283f5119e0bf47128e5910ca0a0403a8142829b45d454d414382ca057c174801916ee01bc3978521029904f64678987027905060808bd7001903ae2a685af1b0a03ac03482ab103d04f617e800d119e0fd41e28e251cb203ec6ea924f0b0a11740ad411f8a7a181c3d941038206135a086c303074e059400c40e7801a0f14086924f01ce0ba2086c00d078a1f74927842305f60bfc395830507ee2192061d1f9017d02de3d282130809014e006895500a502963928a7081431eec3328b8d17621ccc1f584d71f0a0042029c00d21221c7c02940878a7a397a029c80d0019007e1568c70802f2554006c16116a6005c37d801f010e083c05086e1017a1e944a8894f12b2307444c8921001a14f403b8ac3159600cc55f400d801a029456e8053010d0296043801f001a005c56b820f0f4a253c44c80bd0fbe263456986530b1e11c47048708802f005c04340a182c2040456280871f5a1db40dc4053827a06bc716404b9cd60de448440338c0e149c2b3865318260bc40a08654803f058404380bd001a057482582f500961d143d0801f076a014c050803502f20f2c01982be8143339c11280b70185014e00f867705ea1db4029841b17560f2c28c8e610d29012e02580a5010e0574050904b017a254460e81ff0a7a2c3430385690ace033c228810d19363262070c3550d79028602580a1014b0bd40ae87a5068e14fc0ab8bc11e3615043a786e281432564490894f113225444838c1d03fe003404387df131a057405084fb209602f40f586070ad22a940708abf03a63d4a050c2f5010e412c00683cb081600cc1ca882701420714248811f1ede0b3435481430689012e17a808702ba412c05e87df001a1bec052898d0436068402587a4834325444a78959183a241c44c8921161a181c0708abf1d9e1a9c0d081058c0e159c2b4865318262df46628cbb05e2041210dc00d15790436086905b0cd507ae043815d20962c320e9c6a700ba32ec655415d8242021a00bc22d002e1ddc14540b38cae14f43dd8951129e25641378c1d120e305c20189210282159c2ee8733016610d420a41418c2a05020acc2e105d105361ba843e810f021c0b040f99dfa326a043cac9010e056416f81ea818f31744d140b58e322c2a051c16506de0e9a043c1d3016a031c0c580670e8a053405180870331028e3a2814d014611d407c414d82ae0532063c0b503a61f04063815d0316086c338814d259e2edc38c81e99562004454c414d831607a464c8c9b029a0d04335421b82ba031c10d90e2831716d43be80ed0315086e0ae80b505ea062c0fcc6d9032907a62a082950e9e11a433541959e9e2c920aec0c7016a074c0ab8ac90e8a028c07cc9c907a20574854847d090237b41d740c783d20652043c1f92276021c8558d9709621e0a043c475018e1d142da80870d463894651863f193603e2043cfcd079e11a404383c92349065605a82fd031642f20c8c2e71b2d062e2428d3b1fcd05763ee89110de502d60b081d302ba02d4564820f03221d141a3815717821504035863d0a6a11a433584f7006a12f48fe8343057a49d20abcce7044a22440ca8e57070e055a025c34700963b2c5e0902d0a8201ac11e415d816a074c564874508ea057405f8ecb031604ba05ac0b502c1046e20e8114816b074c05a8b390236086c5db8191843a064210dc0b51665046e05a81e9166502d60e98ac90436046c05a821d0f4a253c60b84f90cca2afa10ec7450de22724234845f215223041d740b58436074c5648745067602d40bb83ad06221e944a88c8f151a2a946ff88fc83230cec3a28177016a1bc44e490d908be42a40c880ed0f420ba41bf8d3b09262fca10dc1d315920bf406387bb03f21d7c3d2894f182e39343f283eb0456396411e806b056d08161258ee483ff003456e41778a6a11a40bb41f98e8a38a4651907a83d3074c3a2815d0de22724234845f1f9a0adc18289650a35077e173835f0b4505560ef81550ee22f520aac1df02aa320a0efc4851a7a307c64d8bd51081074e0f58160837321dc03c417785f213da0b1c2e71081057617b83cb197a128c28d414d99361f74651863f04362282051c2e701460bec40f413382be01ba08dc7bd05e503c65bb844c81cf057c77040c78e8a111c19d80b504c60be47e640b586761f72055c2e91931028e1af833b05ce07ea049d23725ce0a4a048c2e90779020e45e8066801b0034235803d01061d1404e40838812003202ac2fd1f95003600681008093002409d86fb017a028c2f4801b88e23912006c01b001a041c0a8806700aa1c840ba401b82022b1400687530eda024c00d820f0092025c05e80830f4a25444a78c8f120e22645fa8aa5157e2b0c070894b05da150c6098259121211c436b83f321ee12b453985e70bba3cc4304814c8107153405281af027a03b43ff848b203101260418d9701f615343cf800d0036012414180230126102c1308395234a439c3b98fcd172a06e424784671e160d1419f8b43047e)))) (q (q (ReplayFast.packedGroup 6 0x14f4025401d845200740458a97158a029c0068017163e41f45848ac516361e9402c89510552225c62088a710e215140598b21076e143c3b683168167003400b8b1f12a2225c3e383ad0a8a253c60b878d04de26bc39986570165022e073808b014e083a045c085003a039c07580bd01160522075c71f13762c3c3d28ff901622542045c0e700f22d5c04540e78e3e2a7200ec229003a2b1400e8148810b003404240b39b2e0ba47128283093a3f5200ec101007e007408040ab802e0b6200ec221014e00740068b1f0f4a25440038111155d029e5eb834a803b0884045800d003a1e944a8889702aa424c5998d931661022e3d28951129e022c00380790e3e025e4378ab48117005c0068899182e2cfc8848af512462cc45eb90d305fa0fd46cb80a105d209340538e248107005c30b830b061232746eb40638226166c14f404d800e2aca00fc0170f4a253c44c8c17171a0e5a00ec35f02c5005e00e800d82ba005c00f800d00cd009609d854302e23c54098400d803e0094031856102ba00346388227043e2e0c067835305ea0f540b886a3065618140f38131035e14f408f8faa804b057400f804d001a009440284e3038230845dc84f10246019a012c01f00ce007c097815d009a00940418199003e15843dd8009027605743a286e102e205a400683c507ea233c17e8e590fba02340a586051baa1d7c0fa8131054608ca041c01f009a02cc0cc407592e60282038c65b09761e94238894f1b121c22026c00d003e0504026856109c611240e08c21078a139c278859700cd013600f8067003e00340268bd7022901360a0800d14160134038801f001205c409886e1027605440fe812f02f21eec30384e11f2901c60a0801f0105018e00f800d07aa0702029c1d707fe10b2026c00d009a0f54142801f02b6019a026c04d001a264400f8066809b007c006844b003e019c012c025003e05c40268131003e1584097800d03320f1417e89a100ea047c09488f305b50136012801f001a01c40298198804b007c2b08171025e054400680250a0204543b0815b03fe15cc3de80f7003e04c42b0812902f209e416d4025801a01c4075401f801a00940268955003d0136006804d004a099c64580bd03d613741e64025809a03c40128063001a2554402840103621fdc16f92a080c7003402688050156025c045834b01e2138c4aa84011b1a09140958bdd0d1e1a4464a82cb0f4a10ac4a883ad1842018c64784f1162e30dc1524025809a0034078895509de025c40280bd0fbe3bac0128503131a100407381b1033a06dc020835d0136054c027834b0df61e944a8894f12b230744838899124203cc082900681e71944569858f08e21fa2078c1f70117003402688050802039c045824303de3ecc523859b0d861d52073c00d1b1a201420087f70a42039c07892a10efe406c0e482e31d760fc449540f1801a20141ad84011b1a1fdc2908dc31476439c6f98d33036e099419f842904061cd42738c2081cf00341ad8d8d004a091c25340ab946e1fcc5ee89ea809b02ac02680d08157013459c800d17ae2eda029c13d00190136006815d0156042c055815d009a014c5968745016603cc8b84053809a057402980e712ea31fc0b280f1000a2a2c7948a7081e3014c0ae80ab009a064c0068745016603c40798bfa81cf01340ae805302ca039c0c640f186ba10cc3788b9d1196117c07640e780a60574026816501ce02ac006823903ce03c42b284fb0fc6194432d8aef05ce3db2078c00d0e8a06cc5eb80b30d46086c61083d707b2105c17c80f11eae467489d901b091a0c0a073c053001a07145eb821681671d1400680e703ce0dd40dc404d809a2cb4029804d161e07ac56f8607153a02ac0ae874501663ca40798a82809b07ac055815d00a6013409f90cf001a0f1417e829d02ae07644b28387032e1bdc23483cc827f01340ae813f0db10716029809a827f1d144c086f113921dbc234845f12ca0ebc39a404d83d61eec055815d0dc2014c006813f0aca2c3432b87e312ea25e46e6892f12422f5c02686570e322b6c29e860700661a9c57681c70b7a2f8209fc0ab02ba1d14079c00d047201346f286f1027e117c8fe40ab82ba003405580f307aa31c411381c503ce215a0e2c0ab14ce057400680f303fa2a0c1a78b83019e014c5878ff906562b7a079c0ab02ba03cc0e2821d22e1071605580f302ba05e459640f380a602ac5878a67153a36e44a88c1d02ba0b6c0e28ade8157057400680f318e2087c055800d03d603cc5c192e7119e05746388227043e0d4c0fe82f500a64a940d7c00d07aa1d143518f570cbe139c1e64165801a233c17e815702be05941c3819703ce0e441bd827304ee00640b3847b1cd103ce0e581af01e60574867821d801a233c17e815702be25941c386f2839706bc07990cf03d606bc06187a5129e03cc00683c505fa072c08f8adc8397014c0798b0c835f03cc0c9c00d17ae413a079c05302ba03cc03a8179031b00140524179801a272411181e702f103ce0ae874500a607ac3dd80f3018600143d281af129e195c60b87e30ebe2602079c15d0e8a00344e486f1044611a422f843d047a1a8c0c68193119e157485481cb01e5086e0ff800d06b61d146f986a318420f5c20b81871f3a24c20ffc00d078a0fd41b541eb83d610240ae41eb917a) (q (ReplayFast.packedGroup 6 0x4fc53387a5129e226460b8a9d12a2001c0858b2501d62bc40cf819301e61da45e6419388320132075ca9d0f4a25440038ab501d6013209fca9d0f4a25440038ab5021626ec026813f10da02c4596818d86e6077422b874907620e4c1e180e2827f042c02685c51445031633783ef03c50136140804d03f102d633487a0811308f45be8f0d19b90136044809f009a104c05a821680bf0d6c525805f080201c45ee901e816b022404f80bd009a182c05a87a512a2225c0038e2f04761ce41d680c51382005441340c5821632e40e440b582160d6c044809f009a05bc05a827f12a2001c6cb8ab0816b1c64044840106b63e7404f80bd161e26ec30587a512a2225c05891370d9a21b2044c211008e02240028195018a085c02680c30f4a253c60b8239021610740f48aed211a02d2062c2170112065402680c3029e011c20e81e9048a0eb412f8617011f376456d4089809a104c0238089011e085c3d2894f182e096c11c810b0e322bb48468ab1016b39c40f881d90ebe0a144ca408f808e022405a80890216013438c827f04b6092c0418ab08113042c0268b0f14ce36e412d824b129e2ad460b808303022bc40e381d9018a080c0b281f104620ba404789950c0a0a82041c3f500e20b9c8aa839f04dd0136041804d0166107409f404d810602240ae804d042d0576200835d00be268417e8bed0cee379c12890e71be101360418089013e0d2c20080bd06ba05743d28951129e013400388990cee222c554415d813e0d2c085840106ba05bc79f87fd01d90226041808906962d32044c217008e05744d087a5010604740c68089083a2b6c0f88aec8113253c60b81cb030202220c6c9a10f4a253c60b811d0482042c0418195083a2bb48468e7103b21d7c142415d808e020c002917116c24b4a04cc7a512a2241c60e853d1ff20c342b381bd044e12ca041c37301061f7c05e809f08023e7407b809900be0bf452590011bce47f487380190ffe130c328872f0e72063400e886d131a1d1c8f9814b0ce2183c08f896111a205720c6c0fb03250266140810104ae182c3708057131a085414780071b7a10e447f891d12ce373401d82b281072d3410b81c3013226840808279008e0df4370805710da185c041819713662c94576908d031a36740e381b70406350426b830f034608a20cbc6170e3226ec0c08af1031a36fc38086fd038102660808047023a03dc02b8257042a0a3c30b8007123223fc48e897312ce065c3f081c71b9a0fb45d1846303ca026413a4279808e09e414042398472092c76d428587ea0bf463d827b02661d1c1cd846d05f2115427b4133826647ca13cc27913421e94074886d042e07c41594281827e1c64059427981d203dc01c87a4834f47e40d3812e84e70fd4272410d983a031c058403992a2001c0868aac800704740b88147134215cc01c8869000e094c1f683ef12e60d440018335117109c623e8481173a45520e4c1c9154e295429e8d7884df11f47344267810e04ec0918a9114b62b4c132c60f1af1097e617823a841b083418d40b1983a02c4496425d8f4a30640b242598a7a183c26f87a51f5e06744a882c92479059e234845f1fa247cc121815f234e059a0dcc1b907250436553810d03e22aa2125c94f182e195c3058c0d040608c2026c04d12a103ae07583f500e2121c8aa424387ea2e4a0bdc2d70626028c1b182430031012603980bd021605c40838147003a054412e8967125e01e40bd810108ca01240334073821605840858561025e041c0a38073001205440d680790e76016602c81470766330c1f5824986023e120c9c1931d4501ce085801d00e606b2122c3f505fa268481c83a316ba09ac215424385020f8c17d8a2680e30bf44e08289254d005e00b8070826b005c09a4241802e110211ec01718f9003600682408473005c24d4237802e2f6a056c017015908ce00683de838700340e1405f801a017a022c00d008901f6006807c818b005c0624089802e0222118c017071508b600b89768453005c6ca4227802e10da06bc01701ad00ae00b802a8443005c2704003802e000a10ec0171719086e00b85a0837700340dd4203802e1cca0ffc00d221107f600b887083ef005c1c141f5802e47da0f7c00d1abd06d600b81b483d7005c62741e7802e162a0ecc017236d075e006908e839700348c441c9801a45b20e3c0172159071600690d48383005c68841bd802e22ca0dbc0170f1906ce00b8c768363005c7c641a3802e068a0d7c017114d067e00b850c80bb005c02e419d802e1aea0cbc01708a5064e00689f2831b005c1514179802e1e2a0b2c0170fc5058e00b87e482bb005c2f0414f801a053a0a3c00d028d056e0068ace82af00345504149801a29aa0a0c00d15c504fe0068b28827b0034589412b801a2cfa091c00d15e9047e00b87c28227005c3e24111801a2a1a086c00d1571042e04b810082070c4c085810d05f60be4140810282170b5c18981fa820b005c305819e811f005c4a78c170716181404791f282070c1419740eb8b5a0bf414480ea81e7040c5d840f190de2aa2075cbd51765025e04b871f158a2f5c0b98096806310cc01840978f4a2b2c0598dfd12a2001c04b80788167003459b401d803a02cc0d640e7901606f403340b3803a0584045cbd700f101664378572803b0074080404b802e) (ReplayFast.packedGroup 6 0x183c2b08165037625cc1d689072072052c02e4017802e00140d6801100c701c41fa825508be455200bc00500f604c42b08151022a1d84008812f028e06642b9800712e605940b1806306b619441f58129030e3e7406d8c9b002e1814307806705f607ea03dc00502a204540088045083901ce002811b02a101160028193035900e63a482b08023004403986e1029e00140b88561028e01140988039033201ec09d800900ce007c0488dbe803f04ec0a3856102a2007c097409187ea0bf400281470c2e0544097875f18f609ac0488129046a343a048c2fd06ba40046f382730e8e36ea03dc005007206640228131029e05c40978147134204a402383ad0489011e06d8617047607dc4b3879b1b9a0612022c011007a01ca01cc00502e201cc0088561025e074409d8029828e21bc43b85730ebe01ea008c00502a20454008841c804f26840cc4011800a15840a881150ec201cc3708171025e051c008813b001236fc4b980070ae6007c0988409190a32e439c83b109d20f0c0af839908460e9c17f872b0bb21a5200fc61704410046002811500e605c42b0812f028e0044098861701ee04a406d80170ae6020c16d853d020a23ca00bc2ed076607da008c45b00e500160088005007e0112008c0110166011c01940118022005c54e80470e4a02fa00bc0eb0023011c0688047004e00440238045012e00e404d8017007a099c04387a5129e06cc17e80a0802f00e402380110136005c3d28951003e2564643894f182e011404b80050d3e08ac44b81af1316059c048872514a229d40cb84df110200a405590588123225c1dd82b91c56044a00fc7a512b2321c4c5894f182e25446478c1d008a025c37080050d3e2bc45338a8321422b7c6bc8c5501b6137c310860507ea027c00f82b500c2080c44088d70ca202ac09380ff1c0611642188090813f0ee41064011808e009c023801101a102062e281dd06ba0a740c18cf3088900460408047013e00140ee8039008a0d7400b87a512a2225c0d7801105fa2e6c14e8de7075a3f444b4811315ba1ce46dd40118f4a254444b8237129e305c00890d1132e199410180a48103027c00281dd008e011404b803915e24b3c332835d17360a1c14e818301fe3f44126808123fa2b7c2448c72813f011c0138047013e0342052d0d12202425400f409f808e00440228005013202da04dd1710022029204cc35d03ba2e6c143829d03063f44126831d23fa0ba40c4404797ae011201cc04501ae02c41ce80c2802f011401e8096800b00e409e8157008a005c0a4834d1b72025c4a88c1d000a02f416d803d0281001601c813d02ae005c0a48db9129e226460b80450166011c0db80990246075c0bc820317ae071400284d701e608741e081fe813300e40598157002e0524022834d012e0744019c7250221005e01c8157008a029c0228039016604f437d80970dc20e7401e81230f4a05040ff8951129e256400b8c1d11322484095803301790226717811f0c1e2b5a01cc0390802027c022808904920d2a044c0990072027c05e8045012e1e945eb803d12a2253c4ac80f1183a225c483800711322484044809a813300e403b8044811308dc30582bb1c5e08ec293873d0112312c4cf408980c20a9c47488750132022456940f1821a2b7a01cc0f1153a00e41a380450e4a1032078c03901d7029c022403981d6011c02280970f4a00e454a8a9103e205f2050c899182e01142a180a08073011402380eb0f4a254400380f1013603d4022804701d6025c3d28951000e03c4027824b007a00e40a981670dc903d60228047029e03ac04b87a501ea0d7401e803905fa0fd45cd828723260b848fe804108be04e409b8e91095d03d607587a512a2001c022804701e321bc43b80f1155a1d7c73840eb8162001406b834b243e030a06bc7a5129e305c0228097008e32b43af8e8902ca0fac32884851a760e8414d40b7814a45c2058c04501622ea4280814c816301140e88096809b16d413885a2808b0a0409f804d008a2a641a5834d01d6298a047c5b504e2077a022c211032a042c026813f011e0114595408f81ae023c09f8aed0cca097405886d9027e02c404780d7032a0df43b187650fbe2bb42a1810b009a02dc4a78c17113203d410e84d681af02c436c804d0216065409f83e105fa0fd40c8808f15da02c412e86510cde19b409680b712a2225c0d780d703ce2b6c16b8103164504b61fa82fd07c2133c26f8fd102662b6c121822323ea0c4c13b8cc70121035e12983e105fa0fd40c889b30d3e0b7415a8883115223bc0e78213005214ac5318db912ae253c4ac893f182e321c06b812d0f1e036c39c8cb915b506463af90e91be212641748c7b014609ec1c9408f832a268409f8a630322023c29e8264832f06bc0fe81e705690656108813f04b62ac209fc7190161028e0518363003102c60ca8a9d009a02c41a68a6701d7084c08040b184a626ec54e8b25009a1a7c08587a50dc225444a78959183a225c0038c171132321c55a813f14ce03ac43680db0162079c05e8b39032e2bc48508d0f09be3154302819f08b2210c46b812d110e02aa0cfc43108e60bc444e865101fe024411f923e832f0b9c1ad83f5030e01c41cf8189090e074c22740eb953a1e944a88007156a042c02680eb008a2ce20c9c5c11445011631d804481d7))) (q (q (ReplayFast.packedGroup 6 0x1c002800315190016002800302b50016001820f02160014565803d157a1c94539800910ee2d545ab816d08e22afc52b853b113a032407f917f1bea24e2004c0031596001410782eb0f360bb4552872514e621dc1238b5516ae37d41a28471081e2afa002c005000f000c0b0400580062b1c38c8acb0007000c004803f001200340028011001e0014003813b0012000c5eb81990102014404c400f800a0024006800f0023069c5eb8174801f0074006800900060d1c00281dd001e066414e828703062e6c7e8824d23fa118425a80fb1371003e5eb8008800f00240068005000e0e740e88010800f00142b0800d0012000c1a3812f028e00742d6854d04fa19fc5ce83e700320bf4076824f0ae6122c1a180070b4625cc10d4009800600140048005002e04a40978003001a069c0ba801f008a04c409d811502a215843b0800f0dc200842b98091013e00e2010c115027614ec0ce876102d2051c1768007107223fc4b9861f043a058c0a2838f12ce23546e681b52532315200fc005001a005c0d38175022a05442b08761001e0034002856100060d1c097814700c6064c04785730262183c1d981bb1c8219441f5804d1f3a326a00bc003001e084c039400f800a06b2004c63b00cd000e006800500062f5c0088005025e054400b86e1003e02f40018077023a00f40988009027605c40a3860b02d204d4007401f802e0034001800502e20d1c0978561029e007c09d802902ea06640d383f505fa060c5cd8287232609348fe8041091204e409b8e14803f001400b8003001a07440ba8027034d005e001801700f20c0400d4017800a051c0a881070e760034001812f0ac2005c004801f034e01640ba401f800a00740068003068e03a40cc818317360a1c033824d01f600b48fe4017803a000c2a6800d000a2d5c7668011834e05d2001c00502e200340a8812f02d2051c00180bd0c16040437080110276002400b8131001e23cc60e8135113224745be81250d4d003e098813b0a8605c40a3800f000e10e447f891d0075005e0808005000605c40a380bd0c16004409d8067001200341a3812f002e04a40d381751972008439c8573202e219c47f812516f9005e33b840100ae0abc0ae8773203e1abc28c802301da3fc419e4011800602f40028011026214f400b802500cd005e0028171028e02f4305800d025e04a40d382db02ea373402f896703550046002814702e2000c05e860b001a04041a3816f1b2e06ac4b388b1025e15cc1d982ed00ca11ac2d780cf00b6281c18c8233040e13d437b4003800a04540b88151028e15840d687610e26004409880030276002400f8dbe80070014008813102a215843b0800d025e005c0b881470c2e000c32b853d0252388c0b24017800a05c40a380110262185c0a885610ec200341a3812f05ce005c2b98199076639041f5818704de0bec0334017801a00144d081a7010605d2008c00502a215843b08171028e0044235801719c213a200bc005028e04bc2b0813b1b7e25cc0038573081201c43a38cb8802300146ec845b033100360028011002e039c006401b88023e12006c00500ce004400b876d017a00140a3802f026200342878651015a23fc6568709003604ea006c011017a001401781310a7a005c02486e1028e05c40978573001a001c21c896711fe24746e6803b005500be00b803d009100ae03b813a804b02f4002814702e2182c20080f720be3d0445782cd0402107c3ba80350ca2015439b4017800a019c008863b02021b840028011017a05440978169028e05c43058017026200c41be80370276002400788f3026a2344023823d075a4182007c009027604c429e814702e2182c0b48b63004a03745d1800f202e0b4c47f891d09a606a421a81eb05de00ba007c73d0e7e018446b8459001e0bc432c802a806f001408a8151006e107202ac4ad0e720b4a01bc03100be0042018c011017a001400b81310a7a051c0b8860b02021b8408a8151025e15cc0d58007076610e44b388ff123a011c6e6803b025204ec07b841c802f001403381010022005c6ec846b07f600846cb867701f609841418e2521ce0f0c02a83b1074900866428d96802f040400880bd000a051c0b8860b025e15cc45580368023001400b801100f6008409d803100a304c40028561028e054403386650a8604bc17e805d0ebe1d8c05688ff00e900c6028803d002d0086002807b0022005c09780311bb204c4033856105fa0fd4010805d1b02194408c8143207900c60028561002e004403d812f0ebe15c4010c1471bb204c4307853d073a04a406d8f630ad21ce46e6808d12ce3d5481c4011800a019c0288017002201ec0bd80971fa20084223803107ee06e41c44021812e3f443a483b10726076c0af819b01c6008203dc005002e2f5c0cc4051800a05440b98bd7002f00142b08151025e04543b0807b0262005c09d80510ae6026c04fc66500b9026e002812f02a2158403d8131002e01442b981ad0022019c0388097863a1d1c17c844704c50246002806680e33f44099827b048501be18e80708073063401c839300e23f4403781db02be066c010cee11d3600840608fe1014501c63a3817680a304ec08a8169028e0bb400383b312e60314695822d028a259c45881b5062a1b6c36e80d500a1005e0028151022a005c20e405d828e) (ReplayFast.packedGroup 6 0x1c08a81ad00161072003c00102a1001600080668007051c000c001000a001c05980850e4a044400b80130052011c27980030065001e002800d005e01140038bc10f4a254460e8897003202f400440198c1e008408f4009805e00dc01a8001004a002417480190409001e01d8006808b00ec006820a807700dc01e802f801a01e2001c02f08be00ec0f78002807700040098037002e00a42798033004a011410c803a808f00f401b400d801a00da01fc76d004a126403e40358002007e00482e9049a00d2003c001003600141b3803e800b001400f8007000a05b2003c049008e001a024c0051f01000e0498002808f1a6c00140459f62000a020c411000500fe05d800280770c84001403984da000a01acd59000500ce8768002805f0f1c001402d9bba000a015c53f000500a65a78002804f0d4c001402585ee000a00dc3bf0005006610f80028027089400140058006000417b83bf06d2001468a820906da0c9c03580e5002602f460783fb02d61aac0ea826b0849004e001800105ee0efc002836d06ca000c00082f7077e00141b68012800b000c000800506ca0004002801300060da41df80bd181e0fec355847704d60cb421280ef03aa0732009c14f00060da41df83f5084e09ac12140058212000a000c005003e004c00083470055004e001812100310016001801900020d1c00d80a9004e0014405803f0a7e094416a8de0800b00bc001800500020d1c00c801b0072009c05e802d004a182c02086bd010e00a447f8c1d112e159c71784510e72004c04e402f800200e400d8027006a00f436c40298006000400d8039004a00645b280ff017a2df405c834f14ed009e03c801b8006377c00c800305ea006c08040198032007c0018ddf003200347c04019800600041a3802f006600c401c8029005a00d46918041003208ac39280270cca183c6ce8d411a962a04067845118c202ea00cc03b03160062020ca75069e296200cc003000200bc01c804f006200cc1a3814f0022104401d801902a611a437240198006348c00c8c9b085d00ee01c8001005e1b6401a4039800600c401c82f5005e00041a3803701f200ec298848308d20a4201dc00305ea00041a3803701f202546f38031005e0e7401d8725119a2a0201dc039161e2bc407e8cff0906270a01cc00305ea10440348ffe806f00c40178007806e001c8124037800e2c9201aca67069e2a0a019c003000200bc018803d1d1e0ca453f403180f200be00680031bbe0402016c111069e0522015c4eb000500a6544834f14d9009653d834f14bd008e00182f5004500060018025000202cc6ef8032804f0ba400440218e720082011c00306a60b84066842f112a0f9c08b876f0bc5003e00180bd0eda08bc732870b0e120ce4241847f093d0006000800f001a007e565872514e50076001800905d2093410f870b1ce61422007c003004e0004007803d037e0bd4002800300260d4c200900f1e56404c05e87a512a2225c0898089075a202c213400f8002009c01e802900461ce43d2800f12a2062c60e8897003e047c307801c8053000c00082f500060d4c0ac8c98804f022c000401d95ca007455340258002003403c4023800600041a98bd700f201fc378401d88422b7a007c00f0f49003606f800280030a0400681010046000405e87df004a2b2c00e898d0f4a254460e8897120e007c013860f1aee159c4b481fd1592295c563811f01b2034c228873905320b74162859710f6012c2568f33070a02ba013c02304290076001800102020384006801c804b003401180010f4a254460e8897000602f417a8357157a25a41d681ec801b00940808023001a0004001880b05ea0d4c20080a916ca004416386bd1ee210444038053044a09a42348d9f012a0b5424786b70ff500960068001000607741b4880b08020b1c4034023820200340c986d9000604047478b24801b0a040018001017a040410b87a512a2225c60083ad1122003400e401798b2000a006c0030202000405e80230f4a25444a78c1d112e2264006801715ad003644b8c1d000602f41a98b650d7a03fc0064023820211ac011800305ea0d4c75b8b0d076216643d040238002000c05e82f516ca03fc3d2894f11322df405a40218a7a3e1a006c00318022df41d6800d15a50076563871d14e5003e4a888970111002e6ef8002800300045a9400780061c7438c8ddf150500061408bbd000e000400e8d370202002c3d28951183a007c2108b2515e2096456f400b80060d4c17a817f1d6e1044036846d0016064c2e08330800f000c000810106a61064003806b00d20f4c1ac87890176348c3bd90330f4a0ba44a78c17001e0bec0d2400f86920762003c003020234dc00e8001082201bc20c8c2903b207d41f787a512a2307444b801f15de19b4596814515b9000600e87a5129e256463f8c17190e003c0d08edb04820004003400f800600743d2894f182e053c08083530022104401083b1001e0be4397866b19b644ec74a84f1214a07ca010c1d9211a1c640c0401f818e267a00ec10100060d4c29f8c9b0011006600182f506a60044208806d09b63d0444a81191ee207841128f10802f25a41d6800c8023000c1a982f500d20f4c0c788912599003e03683b105f23d5a003c005000d003628f80ba8013326400140078c160cca002c3070007)) (q (ReplayFast.packedGroup 2 0x1c0048003003600c400f8d97004e00b41fa903917363894065816b021e0052004c023000d000e0038031001e000600480010006001c2b08031007a00740aa81310a7a183c09d8161004e00ac005875f03623932005c0070e124054241847f008600e2004c001029e0584018801100820ec470940078002) (ReplayFast.packedGroup 0 0x5000e0004001840b007e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h32 h44 h52 h53 h58 h59 h64 h91 h100 h113 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3291,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),(R Z3971 u120 120),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1567 91),(R Z2327 u125 125)⟩,⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,(R Z4043 u53 53),Z1045,Z1045⟩,(R u100 Z1777 100),Z2416⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4136 u120 120),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1968 7),(R u52 Z2600 52)⟩,⟨⟨(R u6 Z650 6),Z3897,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R Z2166 u122 122),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z3989 u32 32),Z882,Z882⟩,Z1628,Z2348⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3522,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4061,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R u100 Z1846 100) u116 116),Z2437⟩,⟨⟨Z530,Z3762,Z530,Z530⟩,⟨Z1309,Z4152,Z1309,Z1309⟩,(R u71 Z2004 71),(R u52 Z2660 52)⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,Z2214,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3353,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,(R Z4007 u120 120),Z928,Z928⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨(R u65 Z402 65),Z3593,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),(R Z4093 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2475⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2074 57),Z2771⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,(R u100 Z2260 100),Z3158⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z991,Z4025,Z991,Z991⟩,Z1724,Z2392⟩,⟨⟨Z443,Z3661,Z443,Z443⟩,⟨(R Z1189 u32 32),Z4120,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1925 6),Z2541⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,(R u91 Z1409 91),Z2117,Z2811⟩,⟨⟨Z787,(R Z3953 u32 32),Z787,Z787⟩,Z1529,Z2299,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3297,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3975,Z847,Z847⟩,(R u91 Z1572 91),Z2331⟩,⟨⟨(R u71 Z303 71),Z3477,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4047,Z1057,Z1057⟩,Z1784,Z2421⟩,⟨⟨Z501,Z3735,Z501,Z501⟩,⟨Z1270,Z4140,Z1270,Z1270⟩,(R u7 Z1977 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1450,Z2170,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3995,Z892,Z892⟩,Z1636,Z2358⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4080,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R u100 Z1850 100) u116 116),(R Z2459 u64 64)⟩,⟨⟨(R Z551 u44 44),Z3769,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1319 u122 122),Z4156,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2025,Z2730⟩,⟨⟨(R u7 Z700 7),Z3922,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),(R Z2221 u123 123),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3375,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z935 91),Z4011,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1679 65),Z2378⟩,⟨⟨(R u65 Z411 65),Z3606,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),(R (R Z4097 u32 32) u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2482⟩,⟨⟨Z579,Z3840,Z579,Z579⟩,Z1389,(R u57 Z2081 57),Z2786⟩,⟨⟨Z746,Z3938,Z746,Z746⟩,Z1513,(R u100 Z2264 100),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1002 u116 116),Z4029,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u100 Z1731 100),Z2396⟩,⟨⟨Z453,Z3670,Z453,Z453⟩,⟨(R Z1213 u120 120),Z4124,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u70 Z1941 70),Z2548⟩,⟨⟨(R Z627 u69 69),Z3877,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R (R Z2140 u44 44) u58 58),Z2824⟩,⟨⟨Z792,Z3959,Z792,Z792⟩,Z1533,Z2303,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3306,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3979,Z863,Z863⟩,(R u91 Z1578 91),Z2337⟩,⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4053,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1826 100),Z2427⟩,⟨⟨Z507,Z3742,Z507,Z507⟩,⟨Z1286,Z4144,Z1286,Z1286⟩,(R u71 Z1991 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,(R Z2192 u44 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3328,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3999,Z898,Z898⟩,Z1640,Z2362⟩,⟨⟨(R u1 Z376 1),Z3566,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,Z1863,Z2464⟩,⟨⟨Z555,Z3787,Z555,Z555⟩,⟨(R u91 Z1351 91),(R Z4160 u53 53),(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2039,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2252,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z4015,Z947,Z947⟩,Z1693,Z2382⟩,⟨⟨Z424,Z3620,Z424,Z424⟩,⟨(R u71 Z1152 71),(R Z4101 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),Z2486⟩,⟨⟨Z599,Z3859,Z599,Z599⟩,(R (R Z1400 u27 27) u32 32),(R u121 Z2098 121),Z2797⟩,⟨⟨Z768,Z3943,Z768,Z768⟩,Z1518,Z2268,Z3199⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3434,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4034,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1746,Z2404⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,⟨(R u57 Z1226 57),(R Z4128 u120 120),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z633,Z3881,Z633,Z633⟩,Z1417,Z2145,Z2845⟩,⟨⟨(R u1 Z804 1),Z3963,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1555 u27 27) u32 32),Z2309,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3315 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3983,Z875,Z875⟩,Z1620,Z2342⟩,⟨⟨Z315,Z3512,Z315,Z315⟩,⟨(R u6 Z1077 6),Z4057,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1832 100),Z2432⟩,⟨⟨(R u91 Z519 91),Z3757,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R Z1294 u58 58),(R Z4148 u53 53),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1999 71),(R u52 Z2652 52)⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,(R Z2196 u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z922 u27 27),Z4003,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨(R u1 Z385 1),Z3581,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1881,Z2469⟩,⟨⟨Z560,Z3823,Z560,Z560⟩,⟨(R u91 Z1362 91),(R Z4164 u120 120),(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2064,Z2753⟩,⟨⟨(R u71 Z723 71),(R Z3930 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2256,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3388,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u52 Z967 52),Z4021,(R u52 Z967 52),(R u52 Z967 52)⟩,(R Z1716 u36 36),Z2387⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,⟨Z1163,Z4116,Z1163,Z1163⟩,(R u6 Z1920 6),(R u57 Z2497 57)⟩,⟨⟨Z610,Z3863,Z610,Z610⟩,(R u91 Z1405 91),(R u121 Z2106 121),(R Z2803 u120 120)⟩,⟨⟨Z777,Z3947,Z777,Z777⟩,Z1523,Z2280,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3445,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,(R Z1769 u36 36),Z2412⟩,⟨⟨Z469,Z3713,Z469,Z469⟩,⟨(R u121 Z1251 121),Z4132,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3885,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,Z2154,Z2850⟩,⟨⟨(R u65 Z821 65),Z3967,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,Z2320,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3293,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),(R Z3972 u120 120),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1569,(R Z2328 u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,(R Z4044 u120 120),Z1048,Z1048⟩,(R u100 Z1778 100),Z2418⟩,⟨⟨Z481,Z3721,Z481,Z481⟩,⟨(R u121 Z1260 121),Z4137,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1971 7),Z2606⟩,⟨⟨(R u6 Z651 6),Z3899,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,(R Z2167 u122 122),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z3990 u32 32),Z884,Z884⟩,Z1632,Z2351⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4062,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1847 100),Z2439⟩,⟨⟨Z532,Z3763,Z532,Z532⟩,⟨Z1312,(R Z4153 u53 53),Z1312,Z1312⟩,Z2005,(R u52 Z2662 52)⟩,⟨⟨(R u7 Z694 7),Z3919,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),(R Z2217 u123 123),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3359,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z929 91),(R Z4008 u120 120),(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1670 65),Z2374⟩,⟨⟨(R u65 Z403 65),Z3595,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1130 7),(R Z4094 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2478⟩,⟨⟨Z576,Z3833,Z576,Z576⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2076 57),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z732 71),Z3935,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,Z2261,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z4026,Z998,Z998⟩,Z1725,Z2393⟩,⟨⟨Z448,Z3663,Z448,Z448⟩,⟨Z1194,Z4121,Z1194,Z1194⟩,(R u70 Z1935 70),(R u52 Z2542 52)⟩,⟨⟨Z619,Z3874,Z619,Z619⟩,(R u91 Z1410 91),Z2122,Z2814⟩,⟨⟨Z789,(R Z3954 u32 32),Z789,Z789⟩,Z1530,Z2300,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3300,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3976,Z854,Z854⟩,(R u91 Z1573 91),Z2332⟩,⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2422⟩,⟨⟨(R u91 Z503 91),Z3737,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1272,Z4141,Z1272,Z1272⟩,(R u7 Z1978 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3903,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1451,Z2181,(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3324,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3996,Z894,Z894⟩,Z1637,Z2359⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4081,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1851 100) u116 116),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3771,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1320 u122 122),Z4157,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2033 u36 36),Z2736⟩,⟨⟨(R u7 Z701 7),Z3923,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1480 u125 125),(R Z2222 u123 123),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3376,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z937,Z4012,Z937,Z937⟩,(R u65 Z1681 65),Z2379⟩,⟨⟨(R u65 Z412 65),Z3610,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),(R (R Z4098 u32 32) u120 120),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2483⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,Z1390,(R u57 Z2083 57),Z2787⟩,⟨⟨Z752,Z3939,Z752,Z752⟩,Z1514,Z2265,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3430,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1003 u116 116),Z4030,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u100 Z1733 100),Z2398⟩,⟨⟨Z454,Z3684,Z454,Z454⟩,⟨Z1216,Z4125,Z1216,Z1216⟩,(R u70 Z1944 70),(R u52 Z2554 52)⟩,⟨⟨(R Z628 u69 69),Z3878,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1414,(R (R Z2141 u44 44) u58 58),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z795 1),Z3960,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2304,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3309,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3980,Z868,Z868⟩,(R u91 Z1579 91),Z2339⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4054,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1827 100),Z2429⟩,⟨⟨(R u91 Z510 91),Z3746,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R Z1291 u58 58),Z4145,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1993 71),(R u52 Z2648 52)⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,(R (R Z2193 u44 44) u59 59),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3331,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z4000,Z902,Z902⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨(R u1 Z379 1),Z3568,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,(R Z4085 u53 53),Z1110,Z1110⟩,(R (R Z1875 u5 5) u53 53),Z2466⟩,⟨⟨Z556,Z3789,Z556,Z556⟩,⟨(R u91 Z1353 91),(R Z4161 u53 53),(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u100 Z2042 100),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2253,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4016,Z951,Z951⟩,Z1698,Z2383⟩,⟨⟨Z425,Z3632,Z425,Z425⟩,⟨(R u71 Z1153 71),Z4113,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),Z2487⟩,⟨⟨(R Z601 u5 5),Z3860,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1402 91),(R u121 Z2100 121),(R Z2800 u120 120)⟩,⟨⟨Z769,Z3944,Z769,Z769⟩,Z1519,(R u100 Z2269 100),Z3200⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,(R Z4035 u32 32),Z1032,Z1032⟩,Z1760,Z2409⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3882,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1418,Z2147,Z2846⟩,⟨⟨(R u1 Z808 1),Z3964,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1559 u27 27) u32 32),Z2311,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3316 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3984,Z876,Z876⟩,Z1622,Z2343⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3517,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1079,(R Z4058 u53 53),Z1079,Z1079⟩,(R u100 Z1834 100),Z2433⟩,⟨⟨Z522,Z3758,Z522,Z522⟩,⟨(R Z1295 u58 58),(R Z4149 u120 120),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),(R u52 Z2654 52)⟩,⟨⟨Z682,(R Z3913 u32 32),Z682,Z682⟩,Z1465,Z2198,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z924 u27 27),Z4004,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨(R u1 Z386 1),Z3583,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,Z2470⟩,⟨⟨Z564,Z3824,Z564,Z564⟩,⟨(R u91 Z1365 91),Z4165,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u57 Z2067 57),Z2764⟩,⟨⟨(R u71 Z726 71),(R Z3931 u120 120),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,(R u100 Z2257 100),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3390,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u52 Z969 52),Z4022,(R u52 Z969 52),(R u52 Z969 52)⟩,(R u100 Z1720 100),Z2388⟩,⟨⟨Z437,Z3644,Z437,Z437⟩,⟨Z1176,Z4117,Z1176,Z1176⟩,(R u6 Z1921 6),(R u57 Z2502 57)⟩,⟨⟨Z612,Z3864,Z612,Z612⟩,(R u91 Z1406 91),(R u121 Z2107 121),Z2804⟩,⟨⟨Z781,Z3948,Z781,Z781⟩,Z1525,Z2283,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3446,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1039,Z4040,Z1039,Z1039⟩,(R u100 Z1773 100),Z2413⟩,⟨⟨Z471,Z3715,Z471,Z471⟩,⟨(R u121 Z1252 121),Z4133,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1962 7),Z2594⟩,⟨⟨(R u6 Z644 6),Z3886,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1427,Z2158,(R Z2853 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3968,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1564,(R Z2323 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3294,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z840 u113 113),Z3973,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1570,Z2329⟩,⟨⟨(R u71 Z301 71),Z3473,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1780 100),Z2419⟩,⟨⟨(R Z495 u27 27),Z3722,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u121 Z1261 121),Z4138,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),(R Z2620 u59 59)⟩,⟨⟨Z656,Z3900,Z656,Z656⟩,Z1434,(R Z2168 u122 122),(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3993,Z886,Z886⟩,Z1634,Z2356⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3531,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),(R Z4077 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1848 100) u116 116),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z533,Z3765,Z533,Z533⟩,⟨(R Z1317 u122 122),(R Z4154 u120 120),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2011,(R u52 Z2665 52)⟩,⟨⟨(R u7 Z695 7),Z3920,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),(R Z2219 u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4009,Z931,Z931⟩,(R u65 Z1673 65),Z2376⟩,⟨⟨(R u65 Z405 65),Z3596,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),(R Z4095 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2480⟩,⟨⟨Z577,Z3835,Z577,Z577⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2078 57),Z2784⟩,⟨⟨Z735,Z3936,Z735,Z735⟩,Z1511,Z2262,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1000 u116 116),(R Z4027 u53 53),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1727,Z2394⟩,⟨⟨Z450,Z3665,Z450,Z450⟩,⟨Z1200,Z4122,Z1200,Z1200⟩,(R u70 Z1938 70),(R u52 Z2544 52)⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,(R u91 Z1411 91),Z2124,Z2815⟩,⟨⟨Z790,Z3957,Z790,Z790⟩,Z1531,Z2301,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3302,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3977,Z856,Z856⟩,Z1575,Z2333⟩,⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),(R Z4050 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,Z2424⟩,⟨⟨Z504,Z3739,Z504,Z504⟩,⟨Z1275,(R Z4142 u53 53),Z1275,Z1275⟩,Z1979,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1453,Z2183,(R u52 Z2871 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3325,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3997,Z896,Z896⟩,Z1638,Z2360⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3773,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1321 u122 122),(R (R Z4158 u53 53) u120 120),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2034 u36 36),Z2742⟩,⟨⟨(R u7 Z703 7),Z3924,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2250,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3378,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u91 Z939 91),Z4013,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1684 65),Z2380⟩,⟨⟨Z417,Z3611,Z417,Z417⟩,⟨(R u71 Z1148 71),(R Z4099 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1904 u69 69),Z2484⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,Z1391,(R u121 Z2093 121),Z2788⟩,⟨⟨(R Z760 u32 32),Z3940,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1516,(R u100 Z2266 100),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3432,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,Z1736,Z2399⟩,⟨⟨Z457,Z3689,Z457,Z457⟩,⟨(R u57 Z1223 57),Z4126,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),(R Z2566 u58 58)⟩,⟨⟨(R Z631 u69 69),Z3879,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,(R Z2142 u58 58),Z2843⟩,⟨⟨(R u1 Z798 1),Z3961,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2306,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3311 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3981,Z872,Z872⟩,Z1584,Z2340⟩,⟨⟨(R u71 Z313 71),Z3503,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4055,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1829 100),Z2430⟩,⟨⟨(R u91 Z512 91),Z3749,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1292 u58 58),Z4146,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1994 71),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,(R (R Z2194 u44 44) u59 59),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3333,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z4001,Z905,Z905⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨(R u1 Z382 1),Z3569,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),(R Z4086 u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1879,Z2467⟩,⟨⟨Z557,Z3816,Z557,Z557⟩,⟨(R u91 Z1359 91),(R Z4162 u120 120),(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u100 Z2048 100),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R u100 Z2254 100),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z964 52),Z4018,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1701,Z2384⟩,⟨⟨Z431,Z3633,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4114,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R u57 Z2490 57)⟩,⟨⟨(R Z602 u5 5),Z3861,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1403 91),(R u121 Z2102 121),(R Z2801 u120 120)⟩,⟨⟨Z771,Z3945,Z771,Z771⟩,Z1520,Z2272,Z3204⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4037,Z1034,Z1034⟩,Z1763,Z2410⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4130,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1951 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3883,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1419,Z2148,Z2847⟩,⟨⟨(R u1 Z811 1),Z3965,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1561 91),Z2313,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3987,Z878,Z878⟩,Z1623,Z2345⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3519,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),(R Z4059 u120 120),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1840 100),Z2434⟩,⟨⟨Z527,Z3759,Z527,Z527⟩,⟨Z1306,Z4150,Z1306,Z1306⟩,(R u71 Z2002 71),(R u52 Z2656 52)⟩,⟨⟨Z686,(R Z3914 u32 32),Z686,Z686⟩,Z1466,Z2200,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,(R Z4005 u53 53),Z925,Z925⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),(R Z4091 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1884,Z2471⟩,⟨⟨Z567,Z3827,Z567,Z567⟩,⟨(R (R u91 Z1370 91) u123 123),Z4166,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u57 Z2070 57),Z2767⟩,⟨⟨(R u71 Z727 71),(R Z3932 u120 120),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u32 32),(R u100 Z2258 100),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3413,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z4023,Z972,Z972⟩,(R u100 Z1721 100),Z2389⟩,⟨⟨Z440,Z3645,Z440,Z440⟩,⟨(R Z1184 u32 32),(R Z4118 u53 53),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1923 6),(R u57 Z2503 57)⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,(R u91 Z1407 91),(R u121 Z2109 121),(R Z2805 u120 120)⟩,⟨⟨Z784,Z3951,Z784,Z784⟩,Z1526,Z2297,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3456,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,(R u100 Z1774 100),Z2414⟩,⟨⟨Z472,Z3716,Z472,Z472⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4134,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1965 7),(R u52 Z2595 52)⟩,⟨⟨(R u6 Z647 6),Z3895,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2161,(R Z2854 u120 120)⟩,⟨⟨(R u65 Z826 65),(R Z3969 u53 53),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1565 91),(R Z2325 u125 125),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3296,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3974,Z845,Z845⟩,(R u91 Z1571 91),Z2330⟩,⟨⟨(R u71 Z302 71),Z3475,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2420⟩,⟨⟨(R Z500 u27 27),Z3733,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1269,Z4139,Z1269,Z1269⟩,(R u7 Z1976 7),Z2639⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1440,(R Z2169 u122 122),Z2862⟩⟩,⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z889,Z3994,Z889,Z889⟩,Z1635,Z2357⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R u100 Z1849 100) u116 116),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3767,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1318 u122 122),Z4155,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2019,Z2729⟩,⟨⟨(R u7 Z697 7),Z3921,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R Z2220 u123 123),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z933 91),Z4010,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1675 65),Z2377⟩,⟨⟨(R u65 Z409 65),Z3602,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1142 71),(R Z4096 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2481⟩,⟨⟨Z578,Z3837,Z578,Z578⟩,Z1375,(R u57 Z2080 57),Z2785⟩,⟨⟨Z739,Z3937,Z739,Z739⟩,Z1512,(R u100 Z2263 100),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1001 u116 116),(R Z4028 u120 120),(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u100 Z1730 100),Z2395⟩,⟨⟨Z451,Z3666,Z451,Z451⟩,⟨(R Z1212 u120 120),Z4123,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u70 Z1940 70),Z2547⟩,⟨⟨Z625,Z3876,Z625,Z625⟩,Z1412,(R (R Z2138 u44 44) u58 58),Z2823⟩,⟨⟨Z791,Z3958,Z791,Z791⟩,Z1532,Z2302,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3303,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3978,Z860,Z860⟩,Z1576,Z2335⟩,⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1065 6),Z4052,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1798,Z2425⟩,⟨⟨(R u91 Z506 91),Z3741,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1281,(R Z4143 u120 120),Z1281,Z1281⟩,(R u71 Z1988 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1454,(R (R Z2191 u44 44) u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3327,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3998,Z897,Z897⟩,Z1639,Z2361⟩,⟨⟨(R u1 Z373 1),Z3564,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1857,Z2462⟩,⟨⟨Z554,Z3776,Z554,Z554⟩,⟨(R u91 Z1350 91),(R Z4159 u53 53),(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u100 Z2038 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R u100 Z2251 100),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨Z188,Z3380,Z188,Z188⟩,⟨(R u91 Z942 91),Z4014,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1687 u113 113),Z2381⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,⟨(R u71 Z1150 71),(R Z4100 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2485⟩,⟨⟨Z596,Z3858,Z596,Z596⟩,Z1395,(R u121 Z2096 121),Z2796⟩,⟨⟨(R Z763 u32 32),Z3942,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1517,(R u100 Z2267 100),Z3198⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3433,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z4032,Z1009,Z1009⟩,Z1744,Z2401⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,⟨(R u57 Z1225 57),(R Z4127 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),Z2586⟩,⟨⟨(R Z632 u69 69),Z3880,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1416,(R (R Z2143 u44 44) u58 58),Z2844⟩,⟨⟨(R u1 Z802 1),Z3962,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2307,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3314 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3982,Z873,Z873⟩,Z1617,Z2341⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3509,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4056,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1830 100),Z2431⟩,⟨⟨(R u91 Z516 91),Z3756,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1293 u58 58),Z4147,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1997 71),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3335,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z919 u27 27),Z4002,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1649 1),Z2366⟩,⟨⟨(R u1 Z383 1),Z3570,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,Z2468⟩,⟨⟨Z558,Z3817,Z558,Z558⟩,⟨(R u91 Z1360 91),(R Z4163 u120 120),(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R Z2061 u120 120),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z3929 u53 53),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2255,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3386,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u52 Z966 52),(R Z4019 u32 32),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1710,Z2385⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4115,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R u57 Z2496 57)⟩,⟨⟨Z609,Z3862,Z609,Z609⟩,(R u91 Z1404 91),(R u121 Z2104 121),(R Z2802 u120 120)⟩,⟨⟨Z775,Z3946,Z775,Z775⟩,Z1522,Z2276,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3443,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1035,Z4038,Z1035,Z1035⟩,(R Z1768 u36 36),Z2411⟩,⟨⟨Z468,Z3710,Z468,Z468⟩,⟨(R u121 Z1249 121),Z4131,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1952,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3884,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1420,Z2150,Z2849⟩,⟨⟨Z814,Z3966,Z814,Z814⟩,Z1562,Z2315,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3988,Z880,Z880⟩,Z1626,Z2346⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3521,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4060,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1843 100),Z2435⟩,⟨⟨Z528,Z3760,Z528,Z528⟩,⟨Z1307,Z4151,Z1307,Z1307⟩,(R u71 Z2003 71),(R u52 Z2658 52)⟩,⟨⟨(R u7 Z688 7),Z3917,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,Z2209,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z926 91),(R Z4006 u53 53),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),(R Z4092 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2473⟩,⟨⟨Z574,Z3829,Z574,Z574⟩,⟨(R (R u91 Z1371 91) u123 123),Z4167,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u57 Z2072 57),Z2768⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1508,Z2259,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3415,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z4024,Z978,Z978⟩,(R u100 Z1722 100),Z2390⟩,⟨⟨Z442,Z3651,Z442,Z442⟩,⟨(R Z1187 u32 32),(R Z4119 u120 120),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1924 6),(R Z2511 u53 53)⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,(R u91 Z1408 91),Z2112,Z2806⟩,⟨⟨Z786,Z3952,Z786,Z786⟩,Z1528,Z2298,Z3211⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3469,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4042,Z1043,Z1043⟩,(R u100 Z1775 100),Z2415⟩,⟨⟨Z474,Z3718,Z474,Z474⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4135 u53 53),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1967 7),(R u52 Z2597 52)⟩,⟨⟨(R u6 Z648 6),Z3896,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1429,(R Z2164 u122 122),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z830 65),(R Z3970 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1566 91),(R Z2326 u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
